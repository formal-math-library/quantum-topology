import Canon.AlgebraicTopology.Spectrum.Equivariant.Diagram.IsoCat
import Canon.AlgebraicTopology.Spectrum.Equivariant.Diagram.Universe.Sanity

/-!
# Tests of the category `I_G^W` of linear isometric isomorphisms
-/

noncomputable section

open CategoryTheory Module CoordinateFree GInnerProductSpace MonoidalCategory

universe w v

namespace IsoCatSanity

variable {G : Type} [Group G] [TopologicalSpace G]

/-- A space with the trivial action. -/
abbrev triv (G : Type) [Group G] [TopologicalSpace G] (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : GInnerProductSpace.{0, 0} G :=
  { carrier := E, act := 1, continuous_act := fun _ => continuous_const }

/-- The sign character `ℤˣ → O(1)`. -/
def flip : ℤˣ →* (ℝ ≃ₗᵢ[ℝ] ℝ) where
  toFun g := if (g : ℤ) = 1 then 1 else LinearIsometryEquiv.neg ℝ
  map_one' := if_pos rfl
  map_mul' a b := by
    rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
      refine LinearIsometryEquiv.ext fun x => ?_ <;>
      simp [LinearIsometryEquiv.coe_mul, LinearIsometryEquiv.coe_neg]

/-- The sign line `ℝ^σ` of the group of order two. -/
abbrev signLine : GInnerProductSpace.{0, 0} ℤˣ :=
  { carrier := ℝ, act := flip, continuous_act := fun _ => continuous_of_discreteTopology }

/-- `-1` negates the sign line. -/
theorem signLine_act (x : signLine) : signLine.act (-1) x = -x := by
  change flip (-1) x = -x
  simp [flip, LinearIsometryEquiv.coe_neg]

/-- The trivial line as an object of `I_G` on all representations of the group of order two. -/
abbrev oT : GIsoCat (Set.univ : Set (GInnerProductSpace.{0, 0} ℤˣ)) := ⟨triv ℤˣ ℝ, trivial⟩

/-- The sign line as an object of `I_G` on all representations of the group of order two. -/
abbrev oS : GIsoCat (Set.univ : Set (GInnerProductSpace.{0, 0} ℤˣ)) := ⟨signLine, trivial⟩

/-- The objects are the members of the collection and nothing else: if the collection consists
of the trivial line alone, there is an object, and every object carries the trivial action. -/
theorem act_obj_of_triv :
    Nonempty (GIsoCat ({triv ℤˣ ℝ} : Set (GInnerProductSpace.{0, 0} ℤˣ))) ∧
      ∀ (X : GIsoCat ({triv ℤˣ ℝ} : Set (GInnerProductSpace.{0, 0} ℤˣ))) (g : ℤˣ) (x : X.obj),
        X.obj.act g x = x := by
  refine ⟨⟨⟨_, rfl⟩⟩, fun X g x => ?_⟩
  obtain ⟨V, hV⟩ := X
  obtain rfl : V = triv ℤˣ ℝ := hV
  rfl

/-- In a universe with trivial action every object of `I_G^{V(U)}` has the trivial action, and
there is an object of dimension one. -/
theorem act_obj_of_isTrivial {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (𝒰 : GUniverse G U) (h : 𝒰.IsTrivial) :
    (∃ X : GIsoCat 𝒰.repsCofinal.carrier, finrank ℝ X.obj = 1) ∧
      ∀ (X : GIsoCat 𝒰.repsCofinal.carrier) (g : G) (x : X.obj), X.obj.act g x = x :=
  ⟨⟨⟨_, UniverseSanity.triv_real_mem_reps 𝒰⟩, Module.finrank_self ℝ⟩,
    fun X => UniverseSanity.act_eq_of_mem_reps 𝒰 h X.mem⟩

/-- There are arrows from the trivial line to the sign line, none of them equivariant, and
conjugation by `-1` moves every one of them. -/
theorem nonempty_hom_triv_sign :
    Nonempty (oT ⟶ oS) ∧ ∀ f : oT ⟶ oS, (-1 : ℤˣ) • f ≠ f := by
  refine ⟨⟨LinearIsometryEquiv.refl ℝ ℝ⟩, fun f h => ?_⟩
  let e : ℝ ≃ₗᵢ[ℝ] ℝ := f
  have h1 : flip (-1) (e 1) = e 1 := congrArg (fun k : ℝ ≃ₗᵢ[ℝ] ℝ => k 1) h
  rw [signLine_act] at h1
  have h3 : e 1 = 0 := by linarith
  exact one_ne_zero (e.injective (h3.trans (map_zero e).symm))

/-- The conjugate of `f` by `g` is `x ↦ g • f (g⁻¹ • x)`. -/
theorem conj_apply {V W : GInnerProductSpace.{0, 0} G} (g : G) (f : V ≃ₗᵢ[ℝ] W) (x : V) :
    GIsoCat.conj g f x = W.act g (f (V.act g⁻¹ x)) :=
  rfl

/-- Conjugation is a left action of `G` on the isometries from `V` to `W`: the unit conjugates
trivially and conjugating by a product is conjugating twice, the right factor first. -/
theorem conj_one_mul {V W : GInnerProductSpace.{0, 0} G} (f : V ≃ₗᵢ[ℝ] W) :
    GIsoCat.conj (1 : G) f = f ∧
      ∀ g h : G, GIsoCat.conj (g * h) f = GIsoCat.conj g (GIsoCat.conj h f) := by
  refine ⟨LinearIsometryEquiv.ext fun x => ?_, fun g h => LinearIsometryEquiv.ext fun x => ?_⟩
  · change W.act 1 (f (V.act 1⁻¹ x)) = f x
    simp only [inv_one, map_one, LinearIsometryEquiv.coe_one, id_eq]
  · change W.act (g * h) (f (V.act (g * h)⁻¹ x)) =
      W.act g (W.act h (f (V.act h⁻¹ (V.act g⁻¹ x))))
    simp only [mul_inv_rev, map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply]

/-- An arrow `f` of `I_G^𝒱` is `G`-equivariant iff it is a fixed point of the conjugation
`GIsoCat.conj`, at any universe levels. -/
theorem isEquivariant_iff_conj_eq {G : Type w} [Group G] [TopologicalSpace G]
    {𝒱 : Set (GInnerProductSpace.{w, v} G)} (V W : GIsoCat 𝒱) (f : GIsoCat.Hom V W) :
    IsEquivariant V.obj W.obj (show V.obj ≃ₗᵢ[ℝ] W.obj from f) ↔
      ∀ g : G, GIsoCat.conj g f = f := by
  let e : V.obj ≃ₗᵢ[ℝ] W.obj := f
  change IsEquivariant V.obj W.obj e ↔ ∀ g : G, GIsoCat.conj g e = e
  constructor
  · intro hf g
    refine LinearIsometryEquiv.ext fun x => ?_
    change W.obj.act g (e (V.obj.act g⁻¹ x)) = e x
    rw [← hf g]
    simp only [map_inv, LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.apply_symm_apply]
  · intro hf g x
    have h : W.obj.act g (e (V.obj.act g⁻¹ (V.obj.act g x))) = e (V.obj.act g x) :=
      congrArg (fun k : V.obj ≃ₗᵢ[ℝ] W.obj => k (V.obj.act g x)) (hf g)
    simp only [map_inv, LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.symm_apply_apply] at h
    exact h.symm

/-- `I_G^𝒱` is enriched in `G`-sets: the identities are fixed by conjugation and conjugation
distributes over composition. -/
theorem smul_id_and_comp {𝒱 : Set (GInnerProductSpace.{0, 0} G)} {A B C : GIsoCat 𝒱} (g : G)
    (f : A ⟶ B) (h : B ⟶ C) : g • 𝟙 A = 𝟙 A ∧ g • (f ≫ h) = (g • f) ≫ (g • h) := by
  constructor
  · refine LinearIsometryEquiv.ext fun x => ?_
    change A.obj.act g (A.obj.act g⁻¹ x) = x
    simp only [map_inv, LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.apply_symm_apply]
  · refine LinearIsometryEquiv.ext fun x => ?_
    let f' : A.obj ≃ₗᵢ[ℝ] B.obj := f
    let h' : B.obj ≃ₗᵢ[ℝ] C.obj := h
    change C.obj.act g (h' (f' (A.obj.act g⁻¹ x))) =
      C.obj.act g (h' (B.obj.act g⁻¹ (B.obj.act g (f' (A.obj.act g⁻¹ x)))))
    simp only [map_inv, LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.symm_apply_apply]

/-- `I_G^𝒱` is enriched in spaces: composition of arrows is continuous for the topologies of the
spaces of arrows. -/
theorem continuous_comp {𝒱 : Set (GInnerProductSpace.{0, 0} G)} (A B C : GIsoCat 𝒱) :
    Continuous fun p : (A ⟶ B) × (B ⟶ C) => p.1 ≫ p.2 := by
  have hAB : Continuous fun f : A ⟶ B =>
      (f : A.obj ≃ₗᵢ[ℝ] B.obj).toLinearIsometry.toContinuousLinearMap := continuous_induced_dom
  have hBC : Continuous fun f : B ⟶ C =>
      (f : B.obj ≃ₗᵢ[ℝ] C.obj).toLinearIsometry.toContinuousLinearMap := continuous_induced_dom
  refine continuous_induced_rng.2 ?_
  exact ((hBC.comp continuous_snd).clm_comp (hAB.comp continuous_fst)).congr fun p => rfl

/-- `I_G^𝒱` is enriched in `G`-spaces: for a topological group, conjugation is a continuous
action on each space of arrows. -/
theorem continuous_smul_hom [IsTopologicalGroup G] {𝒱 : Set (GInnerProductSpace.{0, 0} G)}
    (A B : GIsoCat 𝒱) : Continuous fun p : G × (A ⟶ B) => p.1 • p.2 := by
  have hact : ∀ V : GInnerProductSpace.{0, 0} G, Continuous fun g : G =>
      (V.act g).toLinearIsometry.toContinuousLinearMap :=
    fun V => continuous_clm_apply.2 fun x => V.continuous_act x
  have hf : Continuous fun f : A ⟶ B =>
      (f : A.obj ≃ₗᵢ[ℝ] B.obj).toLinearIsometry.toContinuousLinearMap := continuous_induced_dom
  refine continuous_induced_rng.2 ?_
  exact (((hact B.obj).comp continuous_fst).clm_comp ((hf.comp continuous_snd).clm_comp
    ((hact A.obj).comp (continuous_inv.comp continuous_fst)))).congr fun p => rfl

/-- `I_G(ℝ, ℝ²)` is empty: arrows are isomorphisms, unlike those of `L` or `J_G`. -/
theorem isEmpty_iso_R_R2 :
    IsEmpty ((⟨triv PUnit ℝ, trivial⟩ : GIsoCat (Set.univ : Set (GInnerProductSpace.{0, 0} PUnit)))
      ⟶ ⟨triv PUnit (EuclideanSpace ℝ (Fin 2)), trivial⟩) :=
  ⟨fun (f : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) => by
    have := f.toLinearEquiv.finrank_eq
    simp at this⟩

/-- `ℂ` (trivial action) in `I_G`. -/
abbrev iC : GIsoCat (Set.univ : Set (GInnerProductSpace.{0, 0} PUnit)) := ⟨triv PUnit ℂ, trivial⟩

/-- The rotation path `t ↦ (z ↦ e^{it} z)` in `I_G(ℂ, ℂ)` is continuous. -/
theorem continuous_rotation_iso :
    @Continuous ℝ (iC ⟶ iC) _ _ fun t => rotation (Circle.exp t) := by
  refine continuous_induced_rng.2 (continuous_clm_apply.2 fun y => ?_)
  simp only [Function.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, rotation_apply]
  exact (continuous_subtype_val.comp Circle.exp.continuous).mul continuous_const

/-- On the collection of the trivial line alone every object is a line: subspaces of members,
even invariant ones, are not objects. -/
theorem finrank_obj_of_triv_line (X : GIsoCat ({triv ℤˣ ℝ} : Set (GInnerProductSpace.{0, 0} ℤˣ))) :
    finrank ℝ X.obj = 1 := by
  obtain ⟨V, hV⟩ := X
  obtain rfl : V = triv ℤˣ ℝ := hV
  exact Module.finrank_self ℝ

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] (𝒰 : GUniverse G U)

/-- `V(U)` is recovered: the objects on the collection `V(U)` include every indexing space of
`U`, with the action restricted from `U`, and every object is equivariantly isometric to one
of them. -/
theorem objects_of_universe :
    (∀ (S : Submodule ℝ U) (hS : S ∈ 𝒰.indexingSet.carrier),
        ∃ X : GIsoCat 𝒰.reps, X.obj = 𝒰.subRep S hS) ∧
      ∀ X : GIsoCat 𝒰.reps, ∃ (S : Submodule ℝ U) (hS : S ∈ 𝒰.indexingSet.carrier)
        (f : X ⟶ ⟨𝒰.subRep S hS, UniverseSanity.subRep_mem_reps 𝒰 S hS⟩), ∀ g : G, g • f = f := by
  refine ⟨fun S hS => ⟨⟨_, UniverseSanity.subRep_mem_reps 𝒰 S hS⟩, rfl⟩, fun X => ?_⟩
  obtain ⟨V, S, hS, e, he⟩ := X
  refine ⟨S, hS, e, fun g => ?_⟩
  exact (isEquivariant_iff_conj_eq (⟨V, S, hS, e, he⟩ : GIsoCat 𝒰.reps)
    ⟨𝒰.subRep S hS, UniverseSanity.subRep_mem_reps 𝒰 S hS⟩ e).1
      (fun g x => Subtype.ext (he g x)) g

/-- A space equivariantly isometric to an indexing space of `U` is an object on `V(U)`, whether
or not it lies inside `U`. -/
theorem exists_obj_of_isometric (S : Submodule ℝ U) (hS : S ∈ 𝒰.indexingSet.carrier)
    (V : GInnerProductSpace.{0, 0} G) (e : V ≃ₗᵢ[ℝ] 𝒰.subRep S hS)
    (he : IsEquivariant V (𝒰.subRep S hS) e) : ∃ X : GIsoCat 𝒰.reps, X.obj = V :=
  ⟨⟨V, S, hS, e, fun g x => congrArg Subtype.val (he g x)⟩, rfl⟩

/-- In the trivial universe `ℝ^∞` of the group of order two the sign line is no object. -/
theorem signLine_not_obj : ¬ ∃ X : GIsoCat (UniverseSanity.trivU ℤˣ).reps, X.obj = signLine := by
  rintro ⟨⟨V, hV⟩, rfl⟩
  have h := UniverseSanity.act_eq_of_mem_reps _ (fun _ _ => rfl) hV (-1) (1 : ℝ)
  rw [signLine_act] at h
  norm_num at h

/-- Direct sum makes the category on `V(U)` symmetric monoidal: dimensions add, the unit is zero,
the symmetry exchanges the summands and is its own inverse, and exchanging the two summands of
`V ⊕ V` is not the identity for `V ≠ 0`. -/
theorem directSum_symmetric (X Y : GIsoCat 𝒰.repsCofinal.carrier) :
    letI := GIsoCat.monoidalCategory 𝒰.repsCofinal
    letI := GIsoCat.symmetricCategory 𝒰.repsCofinal
    finrank ℝ (X ⊗ Y).obj = finrank ℝ X.obj + finrank ℝ Y.obj ∧
      finrank ℝ (𝟙_ (GIsoCat 𝒰.repsCofinal.carrier)).obj = 0 ∧
      (∀ x : X.obj, (show (X ⊗ Y).obj ≃ₗᵢ[ℝ] (Y ⊗ X).obj from (β_ X Y).hom)
        (𝒰.repsCofinal.inl X Y x) = 𝒰.repsCofinal.inr Y X x) ∧
      (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 _ ∧
      (Nontrivial X.obj → (β_ X X).hom ≠ 𝟙 _) := by
  let 𝒲 := 𝒰.repsCofinal
  letI := GIsoCat.monoidalCategory 𝒲
  letI := GIsoCat.symmetricCategory 𝒲
  exact ⟨UniverseSanity.finrank_orthSum (𝒲.chosenSum X Y), 𝒲.chosenZero.finrank_eq_zero,
    fun x => UniverseSanity.braiding_inl 𝒰 𝒲 X Y x, SymmetricCategory.symmetry X Y,
    fun h => UniverseSanity.braiding_self_ne_id 𝒰 𝒲 X⟩

end IsoCatSanity

end
