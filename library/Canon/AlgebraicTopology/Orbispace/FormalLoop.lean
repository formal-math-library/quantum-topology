import Canon.AlgebraicTopology.Orbispace.Quotient
import Canon.AlgebraicGeometry.Spectral.PDivisibleGroup.Splitting
import Canon.AlgebraicTopology.Orbispace.Basic.InternalHom

universe u v w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite

noncomputable section

/-- The finite subgroups `Λ₀ ⊆ Λ`, ordered by inclusion: the index of the colimit `L_Λ(X)`.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Construction 3.4.3.
Catalogue: ht-con-formal-loop-space-l-x-of-an-orbispace. -/
abbrev AddCommGroup.FiniteSubgroup (Λ : Type u) [AddCommGroup Λ] : Type u :=
  {Λ₀ : AddSubgroup Λ // Finite Λ₀}

/-- The Pontryagin duals `Λ₀ ↦ Λ̂₀ = Hom(Λ₀, ℚ/ℤ)`, contravariant by restriction of characters.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Construction 3.4.3.
Catalogue: ht-con-formal-loop-space-l-x-of-an-orbispace. -/
def AddSubgroup.dualGroup (Λ : Type u) [AddCommGroup Λ] : (AddSubgroup Λ)ᵒᵖ ⥤ CommGrpCat.{u} where
  obj Λ₀ := CommGrpCat.of (Multiplicative (CharacterModule Λ₀.unop))
  map h := CommGrpCat.ofHom (AddMonoidHom.toMultiplicative
    (CharacterModule.dual (AddSubgroup.inclusion h.unop.le).toIntLinearMap).toAddMonoidHom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The continuous homomorphisms `α : Λ̂ → G` into a discrete group: those killing the
annihilator of some finite subgroup `Λ₀ ⊆ Λ`, i.e. factoring through the restriction `Λ̂ → Λ̂₀`.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Notation 6.4.2.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Example 3.4.5.
Catalogue: ht-not-connected-components-of-the-formal-loop-space-indexed-by-hom,
ht-con-g-space-associated-to-a-torsion-abelian-group-action-datum. -/
def CharacterModule.continuousHom (Λ : Type u) [AddCommGroup Λ] (G : Type v) [Group G] :
    Set (Multiplicative (CharacterModule Λ) →* G) :=
  {α | ∃ Λ₀ : AddSubgroup Λ, Finite Λ₀ ∧
    ∀ χ : CharacterModule Λ, (∀ l ∈ Λ₀, χ l = 0) → α (Multiplicative.ofAdd χ) = 1}

/-- For a group `G` acting on `X`, the set `⊔_{α : Λ̂ → G} X^{im α}` of pairs `(α, x)` of a
continuous `α` and a point `x` fixed by the image of `α`.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Example 3.4.5.
Catalogue: ht-con-g-space-associated-to-a-torsion-abelian-group-action-datum. -/
def MulAction.FormalLoop (Λ : Type u) [AddCommGroup Λ] (G : Type v) [Group G] (X : Type w)
    [MulAction G X] : Type (max u v w) :=
  {p : CharacterModule.continuousHom Λ G × X //
    ∀ χ : CharacterModule Λ, p.1.1 (Multiplicative.ofAdd χ) • p.2 = p.2}

/-- The action `g(α, x) = (gαg⁻¹, gx)` on `⊔_α X^{im α}`.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Example 3.4.5.
Catalogue: ht-con-g-space-associated-to-a-torsion-abelian-group-action-datum. -/
instance (Λ : Type u) [AddCommGroup Λ] (G : Type v) [Group G] (X : Type w) [MulAction G X] :
    MulAction G (MulAction.FormalLoop Λ G X) where
  smul g p := ⟨(⟨(MulAut.conj g).toMonoidHom.comp p.1.1.1, by
      obtain ⟨Λ₀, hΛ₀, h⟩ := p.1.1.2
      exact ⟨Λ₀, hΛ₀, fun χ hχ => by simp [h χ hχ]⟩⟩, g • p.1.2), fun χ => by
    simp [mul_smul, p.2 χ]⟩
  one_smul p := Subtype.ext (Prod.ext (Subtype.ext (MonoidHom.ext fun χ => by
    change (MulAut.conj (1 : G)) (p.1.1.1 χ) = p.1.1.1 χ; simp)) (one_smul G p.1.2))
  mul_smul g h p := Subtype.ext (Prod.ext (Subtype.ext (MonoidHom.ext fun χ => by
    change (MulAut.conj (g * h)) (p.1.1.1 χ) = (MulAut.conj g) ((MulAut.conj h) (p.1.1.1 χ))
    simp [mul_assoc])) (mul_smul g h p.1.2))

/-- The coproduct topology on `⊔_α X^{im α}`: the subspace topology of `Hom(Λ̂, G) × X`,
`Hom(Λ̂, G)` discrete.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Example 3.4.5.
Catalogue: ht-con-g-space-associated-to-a-torsion-abelian-group-action-datum. -/
instance (Λ : Type u) [AddCommGroup Λ] (G : Type v) [Group G] (X : Type w) [MulAction G X]
    [TopologicalSpace X] : TopologicalSpace (MulAction.FormalLoop Λ G X) :=
  TopologicalSpace.induced Subtype.val (@instTopologicalSpaceProd _ _ ⊥ _)

namespace SSet

/-- The *formal loop space* `L_Λ(X) = colim_{Λ₀ ⊆ Λ finite} Map_OS(BΛ̂₀, X)`: the diagram of the
`Map_OS(BΛ̂₀(-), X)` with transitions `φ` precomposition, `ev₁ ∘ (id × φ) = ev₀ ∘ (B(res) × id)`,
and a colimit cocone with apex `L_Λ(X)` and legs in `h(OS)`.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Construction 3.4.3.
Catalogue: ht-con-formal-loop-space-l-x-of-an-orbispace. -/
structure Orbispace.FormalLoopSpace (Λ : Type u)
    [AddCommGroup Λ] (X : Orbispace.{u}) where
  /-- `BΛ̂₀ ∈ T`. -/
  classifying : AddCommGroup.FiniteSubgroup Λ → (finiteAbelianClassifyingSpaces.{u} : SSet) _⦋0⦌
  /-- A homotopy equivalence `BΛ̂₀ ⟶ N(SingleObj Λ̂₀)`. -/
  toNerve (Λ₀ : AddCommGroup.FiniteSubgroup Λ) : ((classifying Λ₀).1.obj ⟨⟨0⟩⟩).obj ⟶
    nerve (SingleObj ((AddSubgroup.dualGroup Λ).obj (op Λ₀.1)))
  /-- `toNerve Λ₀` has a homotopy inverse. -/
  isEquivalence (Λ₀ : AddCommGroup.FiniteSubgroup Λ) : ∃ g, Nonempty (Homotopy (toNerve Λ₀ ≫ g)
    (𝟙 _)) ∧ Nonempty (Homotopy (g ≫ toNerve Λ₀) (𝟙 _))
  /-- The edge `BΛ̂₁ → BΛ̂₀` of `S`. -/
  restrict {Λ₀ Λ₁ : AddCommGroup.FiniteSubgroup Λ} (h : Λ₀ ≤ Λ₁) :
    Edge (classifying Λ₁).1 (classifying Λ₀).1
  /-- It is `B` of the restriction `Λ̂₁ → Λ̂₀`, up to homotopy. -/
  restrict_toNerve {Λ₀ Λ₁ : AddCommGroup.FiniteSubgroup Λ} (h : Λ₀ ≤ Λ₁) :
    Nonempty (Homotopy (kanComplexNerve.edgeMapOfEdge (restrict h) ≫ toNerve Λ₀)
      (toNerve Λ₁ ≫ nerveMap (SingleObj.mapHom _ _
        ((AddSubgroup.dualGroup Λ).map (homOfLE (show Λ₀.1 ≤ Λ₁.1 from h)).op).hom)))
  /-- `Map_OS(BΛ̂₀(-), X)`, arranged in the diagram `diagram`. -/
  map (Λ₀ : AddCommGroup.FiniteSubgroup Λ) :
    Orbispace.InternalHom (representedOrbispace.app _ (classifying Λ₀).1) X
  /-- The diagram `Λ₀ ↦ Map_OS(BΛ̂₀(-), X)` of `OS`, indexed by the finite subgroups. -/
  diagram : nerve (AsSmall.{u + 1} (AddCommGroup.FiniteSubgroup Λ)) ⟶ orbispaces.{u}
  /-- Its vertex at `Λ₀` is `Map_OS(BΛ̂₀(-), X)`. -/
  diagram_obj (Λ₀ : AddCommGroup.FiniteSubgroup Λ) :
    diagram.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj Λ₀)) = (map Λ₀).obj
  /-- Its transitions are precomposition with `B(res)`. -/
  diagram_map {Λ₀ Λ₁ : AddCommGroup.FiniteSubgroup Λ} (h : Λ₀ ≤ Λ₁)
    (c : BinaryFan (hoObj (representedOrbispace.app _ (classifying Λ₁).1))
      (hoObj (map Λ₀).obj)) : IsProductCone c →
    (map Λ₁).isLimit.lift (BinaryFan.mk c.fst (c.snd ≫
      eqToHom (congrArg hoObj (diagram_obj Λ₀).symm) ≫ Truncated.HomotopyCategory.homMk
        ((nerve.edgeMk (AsSmall.up.map (homOfLE h))).map diagram).toTruncated ≫
      eqToHom (congrArg hoObj (diagram_obj Λ₁)))) ≫ (map Λ₁).ev =
    (map Λ₀).isLimit.lift (BinaryFan.mk (c.fst ≫ Truncated.HomotopyCategory.homMk
      ((restrict h).map representedOrbispace).toTruncated) c.snd) ≫ (map Λ₀).ev
  /-- A colimit cocone of the diagram; its apex is `L_Λ(X)`. -/
  cocone : (coconeSpace diagram) _⦋0⦌
  /-- The cocone is a colimit cocone (an initial vertex of the cocone space). -/
  isColimit : IsColimitCocone cocone
  /-- The leg `Map_OS(BΛ̂₀(-), X) ⟶ L_Λ(X)` in `h(OS)`. -/
  leg (Λ₀ : AddCommGroup.FiniteSubgroup Λ) : hoObj (map Λ₀).obj ⟶ hoObj (coconeApex cocone)
  /-- `leg Λ₀` is the class of the leg of `cocone` at the vertex `Λ₀`. -/
  leg_eq (Λ₀ : AddCommGroup.FiniteSubgroup Λ) : ∃ e : Edge (map Λ₀).obj (coconeApex cocone),
    leg Λ₀ = Truncated.HomotopyCategory.homMk e.toTruncated ∧
    e.edge = yonedaEquiv (lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from Δ[1] ≫
      yonedaEquiv.symm (nerveEquiv.symm (AsSmall.up.obj Λ₀) :
        (nerve (AsSmall.{u + 1} (AddCommGroup.FiniteSubgroup Λ))) _⦋0⦌)) ≫
      (Δ[1] ◁ (lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫
        uncurry (yonedaEquiv.symm (coconeLegs cocone)) :
          nerve (AsSmall.{u + 1} (AddCommGroup.FiniteSubgroup Λ)) ⟶
            (ihom Δ[1]).obj orbispaces.{u})) ≫ (ihom.ev Δ[1]).app orbispaces.{u})

variable {Λ : Type u} [AddCommGroup Λ]

/-- For `T ∈ T` and a finite `Λ₀ ⊆ Λ`, `f : T(-) ⟶ L_Λ(X)` in `h(OS)` is *represented by*
`f₀ : BΛ̂₀(-) × T(-) ⟶ X` (`c` an ∞-categorical product): `f` is the image of `f₀` under
`Map(T × BΛ̂₀, X) → colim_{Λ'} Map(T × BΛ̂', X) ≃ Map(T, L_Λ(X))`, i.e. the transpose of `f₀`
followed by the leg at `Λ₀`.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Remark 6.4.11.
Catalogue: ht-not-a-map-to-the-formal-loop-space-represented-by-a-map-from-a-f. -/
def Orbispace.FormalLoopSpace.IsRepresentedBy {X : Orbispace.{u}}
    (L : Orbispace.FormalLoopSpace Λ X) (T : (finiteAbelianClassifyingSpaces.{u} : SSet) _⦋0⦌)
    (Λ₀ : AddCommGroup.FiniteSubgroup Λ) (c : BinaryFan (hoObj (representedOrbispace.app _
      (L.classifying Λ₀).1)) (hoObj (representedOrbispace.app _ T.1))) (f₀ : c.pt ⟶ hoObj X)
    (f : hoObj (representedOrbispace.app _ T.1) ⟶ hoObj (coconeApex L.cocone)) : Prop :=
  IsProductCone c ∧ ∃ g : hoObj (representedOrbispace.app _ T.1) ⟶ hoObj (L.map Λ₀).obj,
    (L.map Λ₀).isLimit.lift (BinaryFan.mk c.fst (c.snd ≫ g)) ≫ (L.map Λ₀).ev = f₀ ∧
      g ≫ L.leg Λ₀ = f

/-- For a colattice `Λ` and `T ≃ BH ∈ T` (`H = π₁ T`), the components `L_Λ(T)_α ∈ π₀ L_Λ(T)`,
bijective in continuous `α : Λ̂ → H`; a point represented at `Λ₀` by `BΛ̂₀ → T` inducing
`β : Λ̂₀ → H` on `π₁` is `L_Λ(T)_{β ∘ res}`.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Notation 6.4.2.
Catalogue: ht-not-connected-components-of-the-formal-loop-space-indexed-by-hom. -/
structure Orbispace.FormalLoopSpace.Components
    {T : (finiteAbelianClassifyingSpaces.{u} : SSet) _⦋0⦌}
    (L : Orbispace.FormalLoopSpace Λ (representedOrbispace.app _ T.1)) where
  /-- `Λ` is a colattice. -/
  isColattice : AddCommGroup.IsColattice Λ
  /-- The fundamental group `H = π₁ T`. -/
  fundamentalGroup : CommGrpCat.{u}
  /-- `π₁ T` is finite. -/
  finite : Finite fundamentalGroup
  /-- A homotopy equivalence `T ⟶ B π₁ T`. -/
  toNerve : (T.1.obj ⟨⟨0⟩⟩).obj ⟶ nerve (SingleObj fundamentalGroup)
  /-- `toNerve` has a homotopy inverse. -/
  isEquivalence : ∃ g, Nonempty (Homotopy (toNerve ≫ g) (𝟙 _)) ∧
    Nonempty (Homotopy (g ≫ toNerve) (𝟙 _))
  /-- The component `L_Λ(T)_α`. -/
  component : CharacterModule.continuousHom Λ fundamentalGroup →
    (hoObj (representedOrbispace.app _ finiteAbelianClassifyingSpaces.point.1) ⟶
      hoObj (coconeApex L.cocone))
  /-- `α ↦ L_Λ(T)_α` is a bijection onto `π₀ L_Λ(T)`. -/
  component_bijective : Function.Bijective component
  /-- A point represented at `Λ₀` by `BΛ̂₀ → T` inducing `β` on `π₁` is `L_Λ(T)_{β ∘ res}`. -/
  component_represented (Λ₀ : AddCommGroup.FiniteSubgroup Λ)
    (β : (AddSubgroup.dualGroup Λ).obj (op Λ₀.1) →* fundamentalGroup)
    (e : Edge (L.classifying Λ₀).1 T.1) (c : BinaryFan (hoObj (representedOrbispace.app _
      (L.classifying Λ₀).1)) (hoObj (representedOrbispace.app _
        finiteAbelianClassifyingSpaces.point.1))) (f) :
    Nonempty (Homotopy (kanComplexNerve.edgeMapOfEdge e ≫ toNerve)
      (L.toNerve Λ₀ ≫ nerveMap (SingleObj.mapHom _ _ β))) →
    L.IsRepresentedBy finiteAbelianClassifyingSpaces.point Λ₀ c (c.fst ≫
      Truncated.HomotopyCategory.homMk (e.map representedOrbispace).toTruncated) f →
    ∃ α, (∀ χ, α.1 χ = β (Multiplicative.ofAdd (AddMonoidHom.comp (Multiplicative.toAdd χ)
      Λ₀.1.subtype : CharacterModule Λ₀.1))) ∧ component α = f

/-- The comparison map `colim_{Λ₀ ⊆ Λ finite} K^{BΛ̂₀} ⟶ K^{BΛ̂}` of the direct-limit description
of `|L_Λ(K(-))|`, induced by precomposition with `B` of the restrictions `Λ̂ → Λ̂₀`.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, p. 71, prose (immediately preceding
Proposition 3.4.7).
Catalogue: ht-con-comparison-map-from-l-x-to-the-fixed-point-orbispace-x-b. -/
def formalLoopComparison (Λ : Type u) [AddCommGroup Λ] (K : SSet.{u}) :=
  colimit.desc _ (((AddSubgroup.dualGroup Λ ⋙ forget₂ CommGrpCat GrpCat ⋙ forget₂ GrpCat MonCat ⋙
    MonCat.toCat ⋙ nerveFunctor).rightOp ⋙ internalHom.flip.obj K).mapCocone
      ({ pt := ⊤, ι := { app := fun _ => homOfLE le_top, naturality := fun _ _ _ => rfl } } :
        Cocone (Monotone.functor (f := Subtype.val (p := fun Λ₀ : AddSubgroup Λ => Finite Λ₀))
          (fun _ _ h => h))))

end SSet
