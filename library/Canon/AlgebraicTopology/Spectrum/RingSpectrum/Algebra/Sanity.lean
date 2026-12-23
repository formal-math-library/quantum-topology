import Canon.AlgebraicTopology.Quasicategory.Algebra.Associative.Sanity
import Canon.AlgebraicTopology.Quasicategory.Operad.EkModule.ConeSlice
import Canon.AlgebraicTopology.Quasicategory.Operad.TensorProduct.Sanity
import Canon.AlgebraicTopology.Spectrum.RingSpectrum.Algebra
import Canon.AlgebraicTopology.Spectrum.RingSpectrum.Ek.Sanity
import Canon.Lemmas.AdditionalLemmas.SmashUnit

section

universe u

open CategoryTheory MonoidalCategory Limits Simplicial MonoidalClosed CartesianMonoidalCategory
  Opposite SSet

namespace AdditionalLemmas

/-- A product of little cubes is a bifunctor of ∞-operads. -/
theorem CubeProduct.isBifunctor {T : LittleCubesTower.{u}} {k : ℕ} (P : CubeProduct T k) :
    InfinityOperad.IsBifunctor (O := ⟨T.operad 1, T.proj 1, T.isInfinityOperad 1⟩)
      (O' := ⟨T.operad k, T.proj k, T.isInfinityOperad k⟩)
      (O'' := ⟨T.operad (k + 1), T.proj (k + 1), T.isInfinityOperad (k + 1)⟩) P.map :=
  ⟨P.map_proj, P.map_inert⟩

/-- For `k = ∞` there is exactly one product of little cubes, the smash product of pointed finite
sets. -/
theorem nonempty_unique_cubeProduct_top (T : LittleCubesTower.{u}) :
    Nonempty (Unique (CubeProduct T ⊤)) := by
  refine ⟨{ default := ⟨(T.proj 1 ⊗ₘ 𝟙 _) ≫ Preoperad.finPointedSmash, ?_, ?_, ?_⟩, uniq := ?_ }⟩
  · exact Category.comp_id _
  · intro e e' he he'
    exact TensorProductSanity.isBifunctor_finPointedSmash.2 _ _
      ((T.ekMap (k' := ((1 : ℕ) : ℕ∞)) le_top).2.2 e he) he'
  · have h : lift (𝟙 _) (const (finStarVertex 1)) ≫ (T.proj 1 ⊗ₘ 𝟙 _) ≫ Preoperad.finPointedSmash =
        T.proj 1 := by
      rw [lift_map_assoc, Category.id_comp, Category.comp_id, ← Category.comp_id (T.proj 1),
        ← comp_const (T.proj 1), ← comp_lift, Category.assoc, lift_const_one_finPointedSmash]
    exact h
  · rintro ⟨F, hF, _, _⟩
    have h : F = (T.proj 1 ⊗ₘ 𝟙 _) ≫ Preoperad.finPointedSmash := (Category.comp_id _).symm.trans hF
    subst h
    rfl

private lemma fiber_vertex_ext {X Y : SSet.{u}} {g : X ⟶ Y} {y : Y _⦋0⦌} {a b : (fiber g y) _⦋0⦌}
    (h : (pullback.fst g (const (X := Δ[0]) y)).app _ a = (pullback.fst g (const y)).app _ b) :
    a = b := by
  apply SSet.yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

section Families

variable {E C : SSet.{u}} {p : E ⟶ finPointedNerve.{u}} {q : C ⟶ finPointedNerve.{u}}
  {A : assNerve.{u} ⊗ E ⟶ C}

/-- The functor of the vertex of a curried family. -/
private lemma homOfVertex_curry {X : SSet.{u}} (G : X ⊗ E ⟶ C) (e : E _⦋0⦌) :
    homOfVertex ((curry G).app _ e) = lift (𝟙 _) (const e) ≫ G := by
  rw [homOfVertex, ← SSet.yonedaEquiv_symm_comp, uncurry_natural_left, uncurry_curry,
    lift_whiskerLeft_assoc, SSet.yonedaEquiv_symm_zero, comp_const]

/-- `homOfVertex` of a vertex carried along `q`. -/
private lemma homOfVertex_map {X D : SSet.{u}} (q : C ⟶ D) (w : ((ihom X).obj C) _⦋0⦌) :
    homOfVertex (((ihom X).map q).app _ w) = homOfVertex w ≫ q := by
  rw [homOfVertex, homOfVertex, ← SSet.yonedaEquiv_symm_comp, uncurry_natural_right, Category.assoc]

/-- A left module over `A(-, e)` is a functor `LM^⊗ ⟶ C` over `x ↦ x ∧ e` that restricts to
`A(-, e)` on `Assoc^⊗`. Would fail if the functors were not tied to the algebras. -/
theorem leftModuleFunctors_functor (v : (leftModuleFunctors p q A) _⦋0⦌) (e : E _⦋0⦌)
    (he : (pullback.snd _ _ : leftModuleFunctors p q A ⟶ _).app _ v = e) :
    leftModuleFunctors.functor p q A v ≫ q =
        lift lmProj (const (p.app _ e)) ≫ Preoperad.finPointedSmash ∧
      assToLM ≫ leftModuleFunctors.functor p q A v = lift (𝟙 _) (const e) ≫ A := by
  have h := congrArg (fun φ : leftModuleFunctors p q A ⟶ _ => φ.app _ v) (pullback.condition
    (f := lift ((ihom lmNerve.{u}).map q) ((pre assToLM).app C))
    (g := lift (curry ((lmProj ⊗ₘ p) ≫ Preoperad.finPointedSmash)) (curry A)))
  have h1 := congrArg (fun x => homOfVertex x.1) h
  have h2 := congrArg (fun x => homOfVertex x.2) h
  subst he
  constructor
  · refine (homOfVertex_map q _).symm.trans (h1.trans ((homOfVertex_curry
      ((lmProj ⊗ₘ p) ≫ Preoperad.finPointedSmash) ((pullback.snd _ _ : _ ⟶ E).app _ v)).trans ?_))
    rw [lift_map_assoc, Category.id_comp, const_comp]
  · exact (EkSanity.homOfVertex_pre assToLM _).symm.trans (h2.trans (homOfVertex_curry _ _))

/-- Universal property of `leftModuleFunctors`, for all simplicial sets `K` over `E`. -/
theorem existsUnique_leftModuleFunctors {K : SSet.{u}} (g : K ⟶ E) (F : lmNerve.{u} ⊗ K ⟶ C)
    (hq : F ≫ q = (lmProj ⊗ₘ g ≫ p) ≫ Preoperad.finPointedSmash)
    (hA : assToLM ▷ K ≫ F = assNerve ◁ g ≫ A) :
    ∃! φ : K ⟶ leftModuleFunctors p q A, φ ≫ pullback.fst _ _ = curry F ∧
      φ ≫ pullback.snd _ _ = g := by
  refine ⟨pullback.lift (curry F) g ?_, ⟨pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩,
    fun ψ h => pullback.hom_ext (h.1.trans (pullback.lift_fst _ _ _).symm)
      (h.2.trans (pullback.lift_snd _ _ _).symm)⟩
  rw [comp_lift, comp_lift, ← curry_natural_right, hq, curry_pre_app, hA, ← curry_natural_left,
    ← curry_natural_left, whiskerLeft_comp_tensorHom_assoc]

/-- Conversely, such a functor is a left module over `A(-, e)`, once it carries inert edges to inert
edges. -/
theorem exists_leftModulesOver (e : E _⦋0⦌) (F : lmNerve.{u} ⟶ C)
    (hq : F ≫ q = lift lmProj (const (p.app _ e)) ≫ Preoperad.finPointedSmash)
    (hA : assToLM ≫ F = lift (𝟙 _) (const e) ≫ A)
    (hF : ∀ a, IsInertOver lmProj a → IsInertOver q (F.app _ a)) :
    ∃ v : (leftModulesOver p q A : SSet.{u}) _⦋0⦌, (leftModulesOver.proj p q A).app _ v = e ∧
      leftModuleFunctors.functor p q A v.1 = F := by
  obtain ⟨φ, ⟨h1, h2⟩, -⟩ := existsUnique_leftModuleFunctors (p := p) (q := q) (A := A)
    (const (X := Δ[0]) e) (fst lmNerve Δ[0] ≫ F)
    (by
      rw [Category.assoc, hq, ← Category.assoc, const_comp]
      congr 1)
    (by
      rw [whiskerRight_fst_assoc, hA, ← Category.assoc]
      congr 1)
  have hv : leftModuleFunctors.functor p q A (SSet.yonedaEquiv φ) = F := by
    rw [leftModuleFunctors.functor, ← SSet.yonedaEquiv_comp, h1,
      EkSanity.homOfVertex_yonedaEquiv_curry]
  refine ⟨⟨SSet.yonedaEquiv φ, (EkSanity.mem_largestWith_zero_iff _).2 fun a ha => ?_⟩, ?_, hv⟩
  · rw [hv]
    exact hF a ha
  · change (pullback.snd _ _ : leftModuleFunctors p q A ⟶ _).app _ (SSet.yonedaEquiv φ) = e
    rw [← SSet.yonedaEquiv_comp, h2, ← SSet.yonedaEquiv_symm_zero, Equiv.apply_symm_apply]

/-- Evaluation of the functor of a vertex at `a`. -/
private lemma eval_vertex {X : SSet.{u}} (a : X _⦋0⦌) (w : ((ihom X).obj C) _⦋0⦌) :
    (lift (const a) (𝟙 _) ≫ (ihom.ev X).app C).app _ w = (homOfVertex w).app _ a := by
  have ht : const (X := Δ[0]) a ≫ stdSimplex.isTerminalObj₀.from X = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  apply SSet.yonedaEquiv.symm.injective
  rw [← SSet.yonedaEquiv_symm_comp, comp_lift_assoc, comp_const, Category.comp_id,
    ← SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero a, homOfVertex, uncurry_eq,
    comp_lift_assoc, Category.comp_id, ht, lift_whiskerLeft_assoc, Category.id_comp]

/-- The forgetful functor evaluates a left module `LM^⊗ ⟶ C` at the module colour. Would fail for
its value at the algebra colour. -/
theorem leftModulesOver_forget
    (M : (underlyingCategory (leftModulesOver.proj p q A ≫ p)) _⦋0⦌) :
    (pullback.fst q (const (X := Δ[0]) (finStarVertex 1))).app _
        ((leftModulesOver.forget p q A).app _ M) =
      (leftModuleFunctors.functor p q A ((pullback.fst _ _ :
        underlyingCategory (leftModulesOver.proj p q A ≫ p) ⟶ _).app _ M).1).app _
          (lmVertex (LM.ofColor .m)) := by
  refine Eq.trans ?_ (eval_vertex (lmVertex (LM.ofColor .m)) _)
  rw [← NatTrans.comp_app_apply, leftModulesOver.forget, pullback.lift_fst]
  rfl

end Families

section Ring

variable {T : LittleCubesTower.{u + 1}} {Sp : SmashProductSpectra.{u}} {k : ℕ∞}
  {R : (ekRings T Sp (k + 1)) _⦋0⦌}

/-- The colour lies over `⟨1⟩`. -/
theorem ekProj_ekColour (T : LittleCubesTower.{u}) (k : ℕ∞) :
    (T.ekProj k).app _ (ekColour T k) = finStarVertex 1 := by
  induction k using ENat.recTopCoe with
  | top => rfl
  | coe k => exact T.colour_over k

/-- The functors over the colour of `E_k^⊗` lie over `N(Fin∗)`. -/
private lemma lift_const_ekColour (T : LittleCubesTower.{u}) (k : ℕ∞) :
    lift lmProj (const ((T.ekProj k).app _ (ekColour T k))) ≫ Preoperad.finPointedSmash =
      lmProj := by
  rw [ekProj_ekColour, ← Category.comp_id lmProj, ← comp_const lmProj, ← comp_lift,
    Category.assoc, lift_const_one_finPointedSmash]

/-- The `E_1`-ring underlying an `E_{k+1}`-ring. -/
private noncomputable abbrev underlyingE1 (R : (ekRings T Sp (k + 1)) _⦋0⦌) :
    (operadAlgebras (T.proj 1) Sp.proj : SSet.{u + 1}) _⦋0⦌ :=
  (ekRings.forget T Sp (k' := ((1 : ℕ) : ℕ∞)) (by simp)).app _ R

/-- At the colour of `E_k^⊗` the family of associative algebras of `R` is the associative algebra
underlying `R`. Would fail for a product of cubes not tied to the inclusion of `E_1^⊗`. -/
theorem algebraFamily_colour (P : CubeProduct T k) (R : (ekRings T Sp (k + 1)) _⦋0⦌) :
    lift (𝟙 _) (const (ekColour T k)) ≫ algebraFamily P R =
      T.assSection ≫ relativeFunctorSpace.toHom (underlyingE1 R).1 := by
  have key (r : T.ekOperad (k + 1) ⟶ Sp.tensorCat) :
      lift (𝟙 _) (const (ekColour T k)) ≫ T.assSection ▷ T.ekOperad k ≫ P.map ≫ r =
        T.assSection ≫ (T.ekMap (k' := ((1 : ℕ) : ℕ∞)) (k := k + 1) (by simp)).1 ≫ r := by
    rw [← P.map_colour, lift_whiskerRight_assoc, Category.id_comp, Category.assoc, comp_lift_assoc,
      Category.comp_id, comp_const]
  exact (key _).trans (congrArg (T.assSection ≫ ·)
    (EkSanity.toHom_forget T Sp (k' := ((1 : ℕ) : ℕ∞)) (by simp) R).symm)

/-- Over the colour of `E_k^⊗` the left modules over `R` are `LMod_R(Sp)`, the left modules over the
associative ring underlying `R`. -/
theorem exists_leftModulesOver_colour_iff (P : CubeProduct T k) (R : (ekRings T Sp (k + 1)) _⦋0⦌)
    (F : lmNerve.{u + 1} ⟶ Sp.tensorCat) :
    (∃ v : (leftModulesOver (T.ekProj k) Sp.proj (algebraFamily P R) : SSet.{u + 1}) _⦋0⦌,
        (leftModulesOver.proj _ _ _).app _ v = ekColour T k ∧
          leftModuleFunctors.functor _ _ _ v.1 = F) ↔
      ∃ M : (T.leftModules Sp.proj (underlyingE1 R)) _⦋0⦌,
        relativeFunctorSpace.toHom ((pullback.fst _ _ : T.leftModules Sp.proj _ ⟶
          (operadAlgebras lmProj Sp.proj : SSet)).app _ M).1 = F := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨h1, h2⟩ := leftModuleFunctors_functor v.1 _ hv
    rw [lift_const_ekColour] at h1
    rw [algebraFamily_colour] at h2
    have hF := AssociativeSanity.toHom_vertexOfHom _ h1
    obtain ⟨M, hM⟩ := EkSanity.exists_leftModules_of_restrict T Sp.proj (underlyingE1 R)
      ⟨relativeFunctorSpace.vertexOfHom _ h1, (EkSanity.mem_largestWith_zero_iff _).2 fun e he => by
        rw [hF]
        exact (EkSanity.mem_largestWith_zero_iff _).1 v.2 e he⟩ (by rw [hF, h2])
    exact ⟨M, by rw [hM, hF]⟩
  · rintro ⟨M, rfl⟩
    refine exists_leftModulesOver _ _ ?_ ?_ ?_
    · rw [lift_const_ekColour]
      exact EkSanity.toHom_comp _
    · rw [algebraFamily_colour]
      exact EkSanity.leftModules_restrict T Sp.proj _ M
    · exact (EkSanity.mem_largestWith_zero_iff _).1 ((pullback.fst _ _ : T.leftModules Sp.proj _ ⟶
          (operadAlgebras lmProj Sp.proj : SSet)).app _ M).2

/-- `R` is a left module over itself, with the underlying spectrum of `R`: the action
`LM^⊗ ⟶ Assoc^⊗ ⟶ Sp^⊗` of the associative ring underlying `R`. -/
theorem exists_self (L : LeftModuleMonoidalCategory T Sp k R) :
    ∃ x : Color (L.proj ≫ T.ekProj k), leftModuleFunctors.functor _ _ _
        ((pullback.fst _ _ : underlyingCategory (L.proj ≫ T.ekProj k) ⟶ _).app _ x).1 =
          lmToAss ≫ T.assSection ≫ relativeFunctorSpace.toHom (underlyingE1 R).1 ∧
      L.forget.app _ x = ekRings.underlyingSpectrum T Sp R := by
  obtain ⟨v, hv, hF⟩ := exists_leftModulesOver (p := T.ekProj k) (q := Sp.proj)
    (A := algebraFamily L.product R) (ekColour T k)
    (lmToAss ≫ T.assSection ≫ relativeFunctorSpace.toHom (underlyingE1 R).1)
    (by
      rw [lift_const_ekColour]
      exact (congrArg (fun φ : T.operad 1 ⟶ _ => lmToAss ≫ T.assSection ≫ φ)
        (EkSanity.toHom_comp (underlyingE1 R).1)).trans
          (congrArg (lmToAss ≫ ·) T.assSection_proj))
    (by
      rw [algebraFamily_colour]
      rfl)
    (fun a ha => (EkSanity.mem_largestWith_zero_iff _).1 (underlyingE1 R).2 _
      (T.assSection_inert _ ⟨ha.1, AssCocartesian.isCocartesianEdge_assProj _ ha.1⟩))
  obtain ⟨x, hx⟩ := EkSanity.exists_fiber_of_app (L.proj ≫ T.ekProj k) (finStarVertex 1) v
    ((congrArg _ hv).trans (ekProj_ekColour T k))
  refine ⟨x, ?_, ?_⟩
  · rw [hx, hF]
  · rw [← EkSanity.underlyingSpectrum_forget T Sp (k' := ((1 : ℕ) : ℕ∞)) (by simp) R,
      ekRings.underlyingSpectrum, SSet.yonedaEquiv_comp]
    change Sp.toSpectra.app _ ((leftModulesOver.forget _ _ _).app _ x) = _
    congr 1
    apply fiber_vertex_ext
    rw [leftModulesOver_forget, ← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
    rw [hx, hF]
    have hc : T.assSection.app _ (lmToAss.app _ (lmVertex (LM.ofColor .m))) = T.colour 1 := by
      apply T.colour_unique
      change (T.assSection ≫ T.proj 1).app _ _ = _
      rw [T.assSection_proj]
      rfl
    rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, hc]
    rfl

end Ring

end AdditionalLemmas

namespace SSet

private lemma of_mem_largestWith {X : SSet.{u}} {n : ℕ} {R : X _⦋n⦌ → Prop} {x : X _⦋n⦌}
    (hx : x ∈ (Subcomplex.largestWith X n R).obj (op ⦋n⦌)) : R x := by
  simp only [Subcomplex.largestWith, Subfunctor.sSup_obj, Set.sSup_eq_sUnion,
    Set.mem_sUnion] at hx
  obtain ⟨_, ⟨B, hB, rfl⟩, hxB⟩ := hx
  exact hB x hxB

section Ek

variable {T : LittleCubesTower.{u + 1}} {Sp : SmashProductSpectra.{u}} {k : ℕ∞}
  {R : (ekRings T Sp (k + 1)) _⦋0⦌}

/-- An `E_k`-algebra over `R` carries inert edges of `E_k^⊗` to inert edges of `LMod_R^⊗`.
Would fail for arbitrary sections (the inertness condition dropped).
Catalogue: ht-def-ek-algebra-over-a-ring-spectrum. -/
theorem ekAlgebrasOverRing_isInert (L : LeftModuleMonoidalCategory T Sp k R)
    (A : (ekAlgebrasOverRing L) _⦋0⦌) (e : (T.ekOperad k) _⦋1⦌) (he : IsInertOver (T.ekProj k) e) :
    IsInertOver (L.proj ≫ T.ekProj k) ((relativeFunctorSpace.toHom A.1).app _ e) :=
  of_mem_largestWith A.2 e he

/-- An `E_k`-algebra over `R` is a section of `LMod_R^⊗ → E_k^⊗`, not merely a functor over
`N(Fin∗)`. Would fail for `Alg_{E_k}` read over `N(Fin∗)` instead of over `E_k^⊗`.
Catalogue: ht-def-ek-algebra-over-a-ring-spectrum. -/
theorem ekAlgebrasOverRing_section (L : LeftModuleMonoidalCategory T Sp k R)
    (A : (ekAlgebrasOverRing L) _⦋0⦌) :
    relativeFunctorSpace.toHom A.1 ≫ L.proj = 𝟙 (T.ekOperad k) :=
  EkSanity.toHom_comp A.1

/-- The underlying left `R`-module of an `E_k`-algebra `A` at a colour is `A` evaluated there.
Would fail if `underlying` forgot `A` (e.g. constant at the unit `R`).
Catalogue: ht-def-ek-algebra-over-a-ring-spectrum. -/
theorem ekAlgebrasOverRing.underlying_fst (L : LeftModuleMonoidalCategory T Sp k R)
    (A : (ekAlgebrasOverRing L) _⦋0⦌) :
    ekAlgebrasOverRing.underlying A ≫
        pullback.fst (L.proj ≫ T.ekProj k) (const (X := Δ[0]) (finStarVertex 1)) =
      pullback.fst (T.ekProj k) (const (X := Δ[0]) (finStarVertex 1)) ≫
        relativeFunctorSpace.toHom A.1 :=
  pullback.lift_fst _ _ _

/-- `E_k^⊗` has a colour. -/
private lemma nonempty_color (T : LittleCubesTower.{u}) (k : ℕ∞) : Nonempty (Color (T.ekProj k)) :=
  (EkSanity.exists_fiber_of_app (T.ekProj k) (finStarVertex 1) _
    (AdditionalLemmas.ekProj_ekColour T k)).nonempty

/-- An `E_k`-algebra over `R` with the underlying spectrum of `R` is connective iff `R` is
(`π_n R ≃ 0` for `n < 0`). Would fail for connective read as coconnective, or not on the underlying
spectrum of the algebra.
Catalogue: ht-def-connective-algebra. -/
theorem isConnectiveAlgebra_iff_of_unit (L : LeftModuleMonoidalCategory T Sp k R)
    (A : (ekAlgebrasOverRing L) _⦋0⦌)
    (hA : ∀ c, L.forget.app _ ((ekAlgebrasOverRing.underlying A).app _ c) =
      ekRings.underlyingSpectrum T Sp R) :
    IsConnectiveAlgebra L A ↔
      IsConnectiveLevels (spectrumLevels (ekRings.underlyingSpectrum T Sp R)) := by
  simp only [IsConnectiveAlgebra, hA]
  exact ⟨fun h => h (nonempty_color T k).some, fun h _ => h⟩

/-- Non-instance: an `E_k`-algebra whose underlying spectrum has `E(1, 1)` disconnected at some
colour (`π_{-1} ≠ 0`) is not connective.
Catalogue: ht-def-connective-algebra. -/
theorem not_isConnectiveAlgebra_of_not_subsingleton (L : LeftModuleMonoidalCategory T Sp k R)
    (A : (ekAlgebrasOverRing L) _⦋0⦌) (c : Color (T.ekProj k))
    (h : ¬ Subsingleton (π₀ (spectrumLevels
      (L.forget.app _ ((ekAlgebrasOverRing.underlying A).app _ c)) ((0 : ℕ) + 1)))) :
    ¬ IsConnectiveAlgebra L A :=
  fun hA => h (hA c 0)

/-- `Alg^{(k),cn}_R` is the full sub-∞-category on the connective algebras: a vertex lies in it
iff it is connective. Would fail for the wrong vertex set (e.g. all of `Alg^{(k)}_R`).
Catalogue: ht-def-connective-algebra. -/
theorem mem_connectiveAlgebras_iff (L : LeftModuleMonoidalCategory T Sp k R)
    (A : (ekAlgebrasOverRing L) _⦋0⦌) :
    A ∈ (connectiveAlgebras L).obj (op ⦋0⦌) ↔ IsConnectiveAlgebra L A := by
  change (∀ f : ⦋0⦌ ⟶ ⦋0⦌, IsConnectiveAlgebra L ((ekAlgebrasOverRing L).map f.op A)) ↔ _
  refine ⟨fun h => ?_, fun h f => ?_⟩
  · have h1 := h (𝟙 _)
    rwa [op_id, Functor.map_id_apply] at h1
  · obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
    rwa [op_id, Functor.map_id_apply]

/-- An `E_k`-algebra over `R` with the underlying spectrum of `R` is discrete iff the
`E_{k+1}`-ring `R` is discrete (`ekRings.IsDiscrete`). Would fail if discrete dropped connectivity
or `0`-truncatedness, or read the levels of the spectrum differently from `…RingSpectrum.Ek`.
Catalogue: ht-def-discrete-algebra. -/
theorem isDiscreteAlgebra_iff_of_unit (L : LeftModuleMonoidalCategory T Sp k R)
    (A : (ekAlgebrasOverRing L) _⦋0⦌)
    (hA : ∀ c, L.forget.app _ ((ekAlgebrasOverRing.underlying A).app _ c) =
      ekRings.underlyingSpectrum T Sp R) :
    IsDiscreteAlgebra L A ↔ ekRings.IsDiscrete T Sp R := by
  simp only [IsDiscreteAlgebra, IsConnectiveAlgebra, hA]
  exact ⟨fun h => ⟨h.2 (nonempty_color T k).some, h.1 (nonempty_color T k).some⟩,
    fun h => ⟨fun _ => h.2, fun _ => h.1⟩⟩

/-- The levels of a spectrum of `Sp(S_*)` are read as `…RingSpectrum.Ek` reads them: on the
underlying spectrum of `R`, discreteness of `spectrumLevels` is `ekRings.IsDiscrete`. Would fail
for levels read off another vertex of the grid than `E(i, i)` (e.g. `E(-i, -i)`).
Catalogue: ht-def-connective-algebra. -/
theorem isDiscreteLevels_spectrumLevels_underlyingSpectrum :
    IsDiscreteLevels (spectrumLevels (ekRings.underlyingSpectrum T Sp R)) ↔
      ekRings.IsDiscrete T Sp R :=
  Iff.rfl

/-- Non-instance: an `E_k`-algebra whose underlying spectrum is not `0`-truncated at some colour
is not discrete.
Catalogue: ht-def-discrete-algebra. -/
theorem not_isDiscreteAlgebra_of_not_coconnective (L : LeftModuleMonoidalCategory T Sp k R)
    (A : (ekAlgebrasOverRing L) _⦋0⦌) (c : Color (T.ekProj k))
    (h : ¬ IsCoconnectiveLevels
      (spectrumLevels (L.forget.app _ ((ekAlgebrasOverRing.underlying A).app _ c)))) :
    ¬ IsDiscreteAlgebra L A :=
  fun hA => h (hA.2 c)

/-- `Alg^{(k),disc}_R` is the full sub-∞-category on the discrete algebras: a vertex lies in it
iff it is discrete. Would fail for the wrong vertex set (e.g. all of `Alg^{(k)}_R`).
Catalogue: ht-def-discrete-algebra. -/
theorem mem_discreteAlgebras_iff (L : LeftModuleMonoidalCategory T Sp k R)
    (A : (ekAlgebrasOverRing L) _⦋0⦌) :
    A ∈ (discreteAlgebras L).obj (op ⦋0⦌) ↔ IsDiscreteAlgebra L A := by
  change (∀ f : ⦋0⦌ ⟶ ⦋0⦌, IsDiscreteAlgebra L ((ekAlgebrasOverRing L).map f.op A)) ↔ _
  refine ⟨fun h => ?_, fun h f => ?_⟩
  · have h1 := h (𝟙 _)
    rwa [op_id, Functor.map_id_apply] at h1
  · obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
    rwa [op_id, Functor.map_id_apply]

end Ek

section Comm

variable {T : LittleCubesTower.{u + 1}} {Sp : SmashProductSpectra.{u}}
  {R : (ekRings T Sp (⊤ + 1)) _⦋0⦌}

/-- Agreement: `CAlg_R` is `Alg^{(k)}_R` at `k = ∞`, `E_∞^⊗ = N(Fin∗)`. Would fail for `CAlg_R`
as strong (not lax) symmetric monoidal functors.
Catalogue: ht-def-e-algebra-over-a-ring-spectrum. -/
theorem commAlgebrasOverRing_eq_ekAlgebrasOverRing (L : LeftModuleMonoidalCategory T Sp ⊤ R) :
    commAlgebrasOverRing L = ekAlgebrasOverRing L := by
  have key : ∀ {C : SSet.{u + 1}} (q : C ⟶ finPointedNerve.{u + 1}),
      (operadAlgebras (𝟙 finPointedNerve.{u + 1}) q : SSet.{u + 1}) =
        (edgePreservingFunctors (𝟙 finPointedNerve.{u + 1}) q
          (IsInertOver (𝟙 finPointedNerve.{u + 1}))
          (IsInertOver (q ≫ 𝟙 finPointedNerve.{u + 1})) : SSet.{u + 1}) := by
    intro C q
    rw [Category.comp_id]
    rfl
  exact key L.proj

/-- An `E_∞`-algebra over `R` carries inert edges of `Comm^⊗` to inert edges of `Mod_R^⊗` (a lax,
not necessarily strong, symmetric monoidal functor). Would fail if the inert condition were dropped
or replaced by the strong one.
Catalogue: ht-def-e-algebra-over-a-ring-spectrum. -/
theorem commAlgebrasOverRing_isInert (L : LeftModuleMonoidalCategory T Sp ⊤ R)
    (A : (commAlgebrasOverRing L) _⦋0⦌) (e : finPointedNerve.{u + 1} _⦋1⦌)
    (he : IsInertOver (𝟙 finPointedNerve.{u + 1}) e) :
    IsInertOver L.proj ((relativeFunctorSpace.toHom A.1).app _ e) :=
  of_mem_largestWith A.2 e he

/-- `Mod_R^⊗` is the module category of the `E_∞`-ring `R`: at `k = ∞` it has an object with the
underlying spectrum of `R`. Would fail for a carrier not tied to `R`.
Catalogue: ht-def-e-algebra-over-a-ring-spectrum. -/
theorem commAlgebrasOverRing_exists_self (L : LeftModuleMonoidalCategory T Sp ⊤ R) :
    ∃ x, L.forget.app _ x = ekRings.underlyingSpectrum T Sp R :=
  (AdditionalLemmas.exists_self L).imp fun _ h => h.2

end Comm

/-- The level-wise reading of discreteness agrees with `…RingSpectrum.Ek`: levels are discrete iff
connective and `0`-truncated.
Catalogue: ht-def-discrete-algebra. -/
theorem isDiscreteLevels_iff (K : ℤ → SSet.{u}) :
    IsDiscreteLevels K ↔ IsConnectiveLevels K ∧ IsCoconnectiveLevels K :=
  And.comm

/-- Degenerate case: the zero spectrum (all levels `Δ[0]`) is connective.
Catalogue: ht-def-connective-algebra. -/
theorem isConnectiveLevels_point : IsConnectiveLevels (fun _ : ℤ => (Δ[0] : SSet.{0})) :=
  (EkSanity.isDiscreteLevels_point).2

/-- Non-instance: levels with `E(1, 1)` having two components (`π_{-1} ≠ 0`) are not connective.
Would fail for connective read as coconnective.
Catalogue: ht-def-connective-algebra. -/
theorem not_isConnectiveLevels_bool : ¬ IsConnectiveLevels (fun _ : ℤ => EkSanity.boolSSet) := by
  intro h
  have hf : ∀ ⦃x₀ x₁ : EkSanity.boolSSet _⦋0⦌⦄ (_ : EkSanity.boolSSet.Edge x₀ x₁),
      (fun b : Bool => b) x₀ = x₁ :=
    fun _ _ e => e.src_eq.symm.trans e.tgt_eq
  have := congrArg (π₀.lift (X := EkSanity.boolSSet) (fun b : Bool => b) hf)
    (@Subsingleton.elim _ (h 0) (π₀.mk true) (π₀.mk false))
  rw [π₀.lift_mk, π₀.lift_mk] at this
  exact absurd this (by decide)

/-- Degenerate case: the zero spectrum is `0`-truncated.
Catalogue: ht-def-discrete-algebra. -/
theorem isCoconnectiveLevels_point : IsCoconnectiveLevels (fun _ : ℤ => (Δ[0] : SSet.{0})) :=
  (EkSanity.isDiscreteLevels_point).1

/-- Non-instance: levels with `π_1 E(0, 0) = ℤ/2` (the nerve of `B(ℤ/2)`), all other levels
points, are not `0`-truncated. Would fail for discrete without `0`-truncatedness.
Catalogue: ht-def-discrete-algebra. -/
theorem not_isCoconnectiveLevels_zmodTwo : ¬ IsCoconnectiveLevels EkSanity.zmodTwoLevels := by
  intro h
  refine EkSanity.not_isDiscreteLevels_zmodTwo ⟨h, fun m => ?_⟩
  have hm : ((m : ℤ) + 1 = 0) = False := eq_false (by omega)
  change Subsingleton (π₀ (if (m : ℤ) + 1 = 0 then _ else Δ[0]))
  simp only [hm, if_false]
  exact (EkSanity.isDiscreteLevels_point).2 m

end SSet

end
