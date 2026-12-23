import Canon.AlgebraicTopology.Orbispace.FormalLoop

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite

noncomputable section

/-- `ℤ` has exactly one finite subgroup, `0` (a nonzero `x` has infinitely many multiples).
Catalogue: ht-con-formal-loop-space-l-x-of-an-orbispace. -/
theorem AddCommGroup.FiniteSubgroup.subsingleton_int :
    Subsingleton (AddCommGroup.FiniteSubgroup ℤ) := by
  have key : ∀ H : AddCommGroup.FiniteSubgroup ℤ, H.1 = ⊥ := by
    rintro ⟨H, hH⟩
    rw [AddSubgroup.eq_bot_iff_forall]
    intro x hx
    by_contra hx0
    refine not_injective_infinite_finite (fun n : ℕ => (⟨n • x, H.nsmul_mem hx n⟩ : H)) ?_
    intro a b h
    have := congrArg Subtype.val h
    simpa [nsmul_eq_mul, hx0] using this
  exact ⟨fun a b => Subtype.ext ((key a).trans (key b).symm)⟩

/-- The whole of the finite group `ℤ/2` is a finite subgroup of itself.
Catalogue: ht-con-formal-loop-space-l-x-of-an-orbispace. -/
theorem AddCommGroup.FiniteSubgroup.exists_top_zmod_two :
    ∃ Λ₀ : AddCommGroup.FiniteSubgroup (ZMod 2), Λ₀.1 = ⊤ :=
  ⟨⟨⊤, inferInstance⟩, rfl⟩

/-- Degenerate case: the dual `0̂` of the trivial subgroup is the trivial group.
Catalogue: ht-con-formal-loop-space-l-x-of-an-orbispace. -/
theorem AddSubgroup.subsingleton_dualGroup_bot (Λ : Type u) [AddCommGroup Λ] :
    Subsingleton ((AddSubgroup.dualGroup Λ).obj (op ⊥)) :=
  ⟨fun a b => by
    change Multiplicative (CharacterModule (⊥ : AddSubgroup Λ)) at a b
    refine Multiplicative.toAdd.injective (AddMonoidHom.ext fun x => ?_)
    obtain ⟨x, hx⟩ := x
    obtain rfl := (AddSubgroup.mem_bot).1 hx
    exact (map_zero (Multiplicative.toAdd a : (⊥ : AddSubgroup Λ) →+ AddCircle (1 : ℚ))).trans
      (map_zero (Multiplicative.toAdd b : (⊥ : AddSubgroup Λ) →+ AddCircle (1 : ℚ))).symm⟩

/-- The trivial homomorphism `Λ̂ → G` is continuous.
Catalogue: ht-not-connected-components-of-the-formal-loop-space-indexed-by-hom. -/
theorem CharacterModule.one_mem_continuousHom (Λ : Type u) [AddCommGroup Λ] (G : Type u)
    [Group G] : (1 : Multiplicative (CharacterModule Λ) →* G) ∈ CharacterModule.continuousHom Λ G :=
  ⟨⊥, Finite.of_subsingleton, fun _ _ => rfl⟩

/-- For finite `Λ` (so `Λ̂` discrete) every homomorphism `Λ̂ → G` is continuous.
Catalogue: ht-con-g-space-associated-to-a-torsion-abelian-group-action-datum. -/
theorem CharacterModule.continuousHom_eq_univ (Λ : Type u) [AddCommGroup Λ] [Finite Λ]
    (G : Type u) [Group G] : CharacterModule.continuousHom Λ G = Set.univ := by
  refine Set.eq_univ_of_forall fun α => ⟨⊤, inferInstance, fun χ hχ => ?_⟩
  obtain rfl : χ = 0 := AddMonoidHom.ext fun l => hχ l (AddSubgroup.mem_top l)
  exact map_one α

/-- A continuous `α : Λ̂ → G` depends only on the restriction of a character to some finite
subgroup: it factors through `Λ̂ → Λ̂₀`.
Catalogue: ht-not-connected-components-of-the-formal-loop-space-indexed-by-hom. -/
theorem CharacterModule.continuousHom_factors {Λ : Type u} [AddCommGroup Λ] {G : Type u}
    [Group G] {α : Multiplicative (CharacterModule Λ) →* G}
    (hα : α ∈ CharacterModule.continuousHom Λ G) :
    ∃ Λ₀ : AddSubgroup Λ, Finite Λ₀ ∧ ∀ χ χ' : CharacterModule Λ, (∀ l ∈ Λ₀, χ l = χ' l) →
      α (Multiplicative.ofAdd χ) = α (Multiplicative.ofAdd χ') := by
  obtain ⟨Λ₀, h0, h⟩ := hα
  refine ⟨Λ₀, h0, fun χ χ' hc => ?_⟩
  have key := h (χ - χ') fun l hl => sub_eq_zero.2 (hc l hl)
  rwa [ofAdd_sub, map_div, div_eq_one] at key

/-- For `G = ℤ/2` acting freely on itself, `X^{im α}` is empty unless `α` is trivial, so
every point of `⊔_α X^{im α}` lies over the trivial `α`.
Catalogue: ht-con-g-space-associated-to-a-torsion-abelian-group-action-datum. -/
theorem MulAction.FormalLoop.hom_eq_one_zmod_two
    (p : MulAction.FormalLoop (ZMod 2) (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))) :
    p.1.1.1 = 1 :=
  MonoidHom.ext fun χ => mul_right_cancel ((p.2 (Multiplicative.toAdd χ)).trans (one_mul _).symm)

/-- The action moves points: on `⊔_α X^{im α}` for `ℤ/2` acting freely on itself, the generator
fixes no point.
Catalogue: ht-con-g-space-associated-to-a-torsion-abelian-group-action-datum. -/
theorem MulAction.FormalLoop.smul_ne_zmod_two
    (p : MulAction.FormalLoop (ZMod 2) (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))) :
    (Multiplicative.ofAdd (1 : ZMod 2)) • p ≠ p := fun h => by
  have h2 : Multiplicative.ofAdd (1 : ZMod 2) * p.1.2 = 1 * p.1.2 :=
    (congrArg (fun q : MulAction.FormalLoop (ZMod 2) (Multiplicative (ZMod 2))
      (Multiplicative (ZMod 2)) => q.1.2) h).trans (one_mul _).symm
  exact absurd (mul_right_cancel h2) (by decide)

/-- The topology is the coproduct topology: over a discrete `X`, `⊔_α X^{im α}` is discrete.
Catalogue: ht-con-g-space-associated-to-a-torsion-abelian-group-action-datum. -/
theorem MulAction.FormalLoop.discreteTopology (Λ : Type u) [AddCommGroup Λ] (G : Type u) [Group G]
    (X : Type u) [MulAction G X] [TopologicalSpace X] [DiscreteTopology X] :
    DiscreteTopology (MulAction.FormalLoop Λ G X) := by
  let _ : TopologicalSpace (CharacterModule.continuousHom Λ G) := ⊥
  have : DiscreteTopology (CharacterModule.continuousHom Λ G) := ⟨rfl⟩
  exact inferInstanceAs (DiscreteTopology (Subtype _))

namespace SSet

variable {Λ : Type u} [AddCommGroup Λ]

/-- The transition `Map_OS(BΛ̂₀, X) ⟶ Map_OS(BΛ̂₁, X)` is the unique map `φ` with
`ev₁ ∘ (id × φ) = ev₀ ∘ (B(res) × id)`: precomposition with `B(res)`.
Catalogue: ht-con-formal-loop-space-l-x-of-an-orbispace. -/
theorem Orbispace.FormalLoopSpace.transition_unique {X : Orbispace.{u}}
    (L : Orbispace.FormalLoopSpace Λ X) {Λ₀ Λ₁ : AddCommGroup.FiniteSubgroup Λ} (h : Λ₀ ≤ Λ₁)
    (c : BinaryFan (hoObj (representedOrbispace.app _ (L.classifying Λ₁).1))
      (hoObj (L.map Λ₀).obj)) (hc : IsProductCone c)
    (φ : hoObj (L.map Λ₀).obj ⟶ hoObj (L.map Λ₁).obj)
    (hφ : (L.map Λ₁).isLimit.lift (BinaryFan.mk c.fst (c.snd ≫ φ)) ≫ (L.map Λ₁).ev =
      (L.map Λ₀).isLimit.lift (BinaryFan.mk (c.fst ≫ Truncated.HomotopyCategory.homMk
        ((L.restrict h).map representedOrbispace).toTruncated) c.snd) ≫ (L.map Λ₀).ev) :
    φ = eqToHom (congrArg hoObj (L.diagram_obj Λ₀).symm) ≫ Truncated.HomotopyCategory.homMk
      ((nerve.edgeMk (AsSmall.up.map (homOfLE h))).map L.diagram).toTruncated ≫
        eqToHom (congrArg hoObj (L.diagram_obj Λ₁)) :=
  ((L.map Λ₁).bijective (L.map Λ₀).obj c hc).1 (hφ.trans (L.diagram_map h c hc).symm)

/-- A map `f₀ : BΛ̂₀ × T → X` represents at most one `f : T → L_Λ(X)`.
Catalogue: ht-not-a-map-to-the-formal-loop-space-represented-by-a-map-from-a-f. -/
theorem Orbispace.FormalLoopSpace.isRepresentedBy_unique {X : Orbispace.{u}}
    (L : Orbispace.FormalLoopSpace Λ X) (T : (finiteAbelianClassifyingSpaces.{u} : SSet) _⦋0⦌)
    (Λ₀ : AddCommGroup.FiniteSubgroup Λ) (c : BinaryFan (hoObj (representedOrbispace.app _
      (L.classifying Λ₀).1)) (hoObj (representedOrbispace.app _ T.1))) (f₀ : c.pt ⟶ hoObj X)
    (f f' : hoObj (representedOrbispace.app _ T.1) ⟶ hoObj (coconeApex L.cocone)) :
    L.IsRepresentedBy T Λ₀ c f₀ f → L.IsRepresentedBy T Λ₀ c f₀ f' → f = f' := by
  rintro ⟨hc, g, hg, rfl⟩ ⟨-, g', hg', rfl⟩
  rw [((L.map Λ₀).bijective _ c hc).1 (hg.trans hg'.symm)]

/-- Every `f₀ : BΛ̂₀ × T → X` (on an ∞-categorical product) represents some `f : T → L_Λ(X)`.
Catalogue: ht-not-a-map-to-the-formal-loop-space-represented-by-a-map-from-a-f. -/
theorem Orbispace.FormalLoopSpace.exists_isRepresentedBy {X : Orbispace.{u}}
    (L : Orbispace.FormalLoopSpace Λ X) (T : (finiteAbelianClassifyingSpaces.{u} : SSet) _⦋0⦌)
    (Λ₀ : AddCommGroup.FiniteSubgroup Λ) (c : BinaryFan (hoObj (representedOrbispace.app _
      (L.classifying Λ₀).1)) (hoObj (representedOrbispace.app _ T.1))) (hc : IsProductCone c)
    (f₀ : c.pt ⟶ hoObj X) : ∃ f, L.IsRepresentedBy T Λ₀ c f₀ f := by
  obtain ⟨g, hg⟩ := ((L.map Λ₀).bijective _ c hc).2 f₀
  exact ⟨g ≫ L.leg Λ₀, hc, g, hg, rfl⟩

/-- A point of `L_Λ(T)` represented by a map `BΛ̂₀ → T` trivial on `π₁` (a constant loop) lies in
the component `L_Λ(T)_1` of the trivial homomorphism.
Catalogue: ht-not-connected-components-of-the-formal-loop-space-indexed-by-hom. -/
theorem Orbispace.FormalLoopSpace.Components.eq_component_one
    {T : (finiteAbelianClassifyingSpaces.{u} : SSet) _⦋0⦌}
    {L : Orbispace.FormalLoopSpace Λ (representedOrbispace.app _ T.1)} (C : L.Components)
    (Λ₀ : AddCommGroup.FiniteSubgroup Λ) (e : Edge (L.classifying Λ₀).1 T.1)
    (c : BinaryFan (hoObj (representedOrbispace.app _ (L.classifying Λ₀).1))
      (hoObj (representedOrbispace.app _ finiteAbelianClassifyingSpaces.point.1)))
    (f : hoObj (representedOrbispace.app _ finiteAbelianClassifyingSpaces.point.1) ⟶
      hoObj (coconeApex L.cocone))
    (he : Nonempty (Homotopy (kanComplexNerve.edgeMapOfEdge e ≫ C.toNerve)
      (L.toNerve Λ₀ ≫ nerveMap (SingleObj.mapHom _ _ 1))))
    (hf : L.IsRepresentedBy finiteAbelianClassifyingSpaces.point Λ₀ c (c.fst ≫
      Truncated.HomotopyCategory.homMk (e.map representedOrbispace).toTruncated) f) :
    f = C.component ⟨1, CharacterModule.one_mem_continuousHom _ _⟩ := by
  obtain ⟨α, hα, rfl⟩ := C.component_represented Λ₀ 1 e c f he hf
  congr 1
  exact Subtype.ext (MonoidHom.ext hα)

/-- Every point of `π₀ L_Λ(T)` lies in exactly one component `L_Λ(T)_α`.
Catalogue: ht-not-connected-components-of-the-formal-loop-space-indexed-by-hom. -/
theorem Orbispace.FormalLoopSpace.Components.existsUnique_component
    {T : (finiteAbelianClassifyingSpaces.{u} : SSet) _⦋0⦌}
    {L : Orbispace.FormalLoopSpace Λ (representedOrbispace.app _ T.1)} (C : L.Components)
    (f : hoObj (representedOrbispace.app _ finiteAbelianClassifyingSpaces.point.1) ⟶
      hoObj (coconeApex L.cocone)) : ∃! α, C.component α = f :=
  C.component_bijective.existsUnique f

/-- Test (π₀ half): if `π₁ T` is trivial there is exactly one continuous `α : Λ̂ → π₁ T`, and
`π₀ L_Λ(T)` is a point: any two maps `{*}(-) ⟶ L_Λ(T)` in `h(OS)` are equal.
Catalogue: ht-not-connected-components-of-the-formal-loop-space-indexed-by-hom. -/
theorem Orbispace.FormalLoopSpace.Components.subsingleton_of_subsingleton_fundamentalGroup
    {T : (finiteAbelianClassifyingSpaces.{u} : SSet) _⦋0⦌}
    {L : Orbispace.FormalLoopSpace Λ (representedOrbispace.app _ T.1)} (C : L.Components)
    [Subsingleton C.fundamentalGroup] :
    Subsingleton (CharacterModule.continuousHom Λ C.fundamentalGroup) ∧
      ∀ f g : hoObj (representedOrbispace.app _ finiteAbelianClassifyingSpaces.point.1) ⟶
        hoObj (coconeApex L.cocone), f = g := by
  have hs : Subsingleton (CharacterModule.continuousHom Λ C.fundamentalGroup) :=
    ⟨fun a b => Subtype.ext (MonoidHom.ext fun _ => Subsingleton.elim _ _)⟩
  refine ⟨hs, fun f g => ?_⟩
  obtain ⟨a, rfl⟩ := C.component_bijective.2 f
  obtain ⟨b, rfl⟩ := C.component_bijective.2 g
  rw [Subsingleton.elim a b]

/-- Agreement with `colimit.desc`: on the level `Λ₀` the comparison `colim K^{BΛ̂₀} ⟶ K^{BΛ̂}` is
precomposition with `B` of the restriction `Λ̂ → Λ̂₀`.
Catalogue: ht-con-comparison-map-from-l-x-to-the-fixed-point-orbispace-x-b. -/
theorem formalLoopComparison_ι (Λ : Type u) [AddCommGroup Λ] (K : SSet.{u})
    (Λ₀ : AddCommGroup.FiniteSubgroup Λ) :
    colimit.ι _ Λ₀ ≫ formalLoopComparison Λ K = (internalHom.flip.obj K).map
      (nerveFunctor.map (MonCat.toCat.map ((forget₂ GrpCat MonCat).map
        ((forget₂ CommGrpCat GrpCat).map ((AddSubgroup.dualGroup Λ).map
          (homOfLE (le_top : Λ₀.1 ≤ ⊤)).op))))).op :=
  colimit.ι_desc _ _

/-- Degenerate case: for finite `Λ` the subgroup `Λ` itself is a terminal finite subgroup, so the
comparison `colim_{Λ₀} K^{BΛ̂₀} ⟶ K^{BΛ̂}` is an isomorphism.
Catalogue: ht-con-comparison-map-from-l-x-to-the-fixed-point-orbispace-x-b. -/
theorem formalLoopComparison_isIso_of_finite (Λ : Type u) [AddCommGroup Λ] [Finite Λ]
    (K : SSet.{u}) : IsIso (formalLoopComparison Λ K) := by
  have ht : IsTerminal (⟨⊤, inferInstance⟩ : AddCommGroup.FiniteSubgroup Λ) :=
    IsTerminal.ofUniqueHom (fun j => homOfLE (show j.1 ≤ ⊤ from le_top))
      (fun _ _ => Subsingleton.elim _ _)
  refine @IsIso.of_isIso_comp_left _ _ _ _ _ (colimit.ι _ _) _ (isIso_ι_of_isTerminal ht _) ?_
  have key : ∀ {A B : AddSubgroup Λ} (h : A ≤ B), A = B → IsIso ((internalHom.flip.obj K).map
      (nerveFunctor.map (MonCat.toCat.map ((forget₂ GrpCat MonCat).map
        ((forget₂ CommGrpCat GrpCat).map ((AddSubgroup.dualGroup Λ).map (homOfLE h).op))))).op) :=
    by
    rintro A _ h rfl
    rw [show homOfLE h = 𝟙 A from rfl]
    simp only [op_id, CategoryTheory.Functor.map_id]
    infer_instance
  rw [formalLoopComparison, colimit.ι_desc]
  exact key _ rfl

/-- When `0` is the only finite subgroup of `Λ` (for instance `Λ = ℤ`,
`AddCommGroup.FiniteSubgroup.subsingleton_int`), the comparison factors through `K^{B0̂}`: it is an
isomorphism `colim_{Λ₀} K^{BΛ̂₀} ≅ K^{B0̂}` followed by precomposition with `BΛ̂ → B0̂`, the map to
the point (`AddSubgroup.subsingleton_dualGroup_bot`), so it lands in the constant loops.
Catalogue: ht-con-comparison-map-from-l-x-to-the-fixed-point-orbispace-x-b. -/
theorem formalLoopComparison_factors_of_finiteSubgroup_eq_bot (Λ : Type u) [AddCommGroup Λ]
    (hΛ : ∀ Λ₀ : AddCommGroup.FiniteSubgroup Λ, Λ₀.1 = ⊥) (K : SSet.{u}) :
    ∃ g : colimit (Monotone.functor (f := Subtype.val (p := fun Λ₀ : AddSubgroup Λ => Finite Λ₀))
          (fun _ _ h => h) ⋙ (AddSubgroup.dualGroup Λ ⋙ forget₂ CommGrpCat GrpCat ⋙
            forget₂ GrpCat MonCat ⋙ MonCat.toCat ⋙ nerveFunctor).rightOp ⋙ internalHom.flip.obj K) ⟶
        (internalHom.flip.obj K).obj (op (nerveFunctor.obj (MonCat.toCat.obj
          ((forget₂ GrpCat MonCat).obj ((forget₂ CommGrpCat GrpCat).obj
            ((AddSubgroup.dualGroup Λ).obj (op ⊥))))))),
      IsIso g ∧ formalLoopComparison Λ K = g ≫ (internalHom.flip.obj K).map
        (nerveFunctor.map (MonCat.toCat.map ((forget₂ GrpCat MonCat).map
          ((forget₂ CommGrpCat GrpCat).map ((AddSubgroup.dualGroup Λ).map
            (homOfLE (bot_le : (⊥ : AddSubgroup Λ) ≤ ⊤)).op))))).op := by
  let t : AddCommGroup.FiniteSubgroup Λ := ⟨⊥, Finite.of_subsingleton⟩
  have ht : IsTerminal t := IsTerminal.ofUniqueHom
    (fun j => homOfLE (le_of_eq (Subtype.ext ((hΛ j).trans (hΛ t).symm))))
    (fun _ _ => Subsingleton.elim _ _)
  let F := Monotone.functor (f := Subtype.val (p := fun Λ₀ : AddSubgroup Λ => Finite Λ₀))
    (fun _ _ h => h) ⋙ (AddSubgroup.dualGroup Λ ⋙ forget₂ CommGrpCat GrpCat ⋙
      forget₂ GrpCat MonCat ⋙ MonCat.toCat ⋙ nerveFunctor).rightOp ⋙ internalHom.flip.obj K
  have hι : IsIso (colimit.ι F t) := isIso_ι_of_isTerminal ht F
  refine ⟨@inv _ _ _ _ (colimit.ι F t) hι, @IsIso.inv_isIso _ _ _ _ _ hι, ?_⟩
  exact (@IsIso.eq_inv_comp _ _ _ _ _ (colimit.ι F t) hι _ _).2 (formalLoopComparison_ι Λ K t)

end SSet

