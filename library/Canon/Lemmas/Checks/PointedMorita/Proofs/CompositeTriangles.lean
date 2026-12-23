import Canon.Lemmas.Checks.PointedMorita.Proofs.CofinalComposites
import Canon.Lemmas.FurtherNotions.GluedExcision.LocalizationColimits
import Canon.Lemmas.SSet.CofilteredNerve

/-!
# Composite algebras over the triangle

An algebra `M` of shape `[2]` in the monoidal infinity-category of a symmetric monoidal one is
composite if its value at `(0, 2)` is the colimit of the tensor products of its values on the
subdivisions of `[2]`.  It suffices to test this, up to equivalence, on a shape that is cofinal in
the simplex category.

## Main results

* `Checks.PointedMorita.exists_isColimitCocone_longMorphism`
* `Checks.PointedMorita.isComposite_two`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open Checks.OperadicExtension ComparisonTheorems.CompositeAlgebra

namespace Checks.PointedMorita

variable {C K V : SSet.{u}}

/-- The only morphism from `[1]` to `[2]` that is not cellular is the active one. -/
theorem isCellular_or_eq_longMorphism (ξ : DeltaN.corolla.{u} 1 ⟶ DeltaN.of DeltaN.two) :
    DeltaN.IsCellular ξ ∨ ξ = longMorphism.{u} := by
  refine or_iff_not_imp_left.2 fun h => funext fun k => ?_
  obtain rfl := Subsingleton.elim 0 k
  have key : ∀ a b : Fin 3, ¬ (b : ℕ) ≤ (a : ℕ) + 1 → a = 0 ∧ b = 2 := by decide
  have h' : ¬ ((ξ 0).toOrderHom 1 : ℕ) ≤ ((ξ 0).toOrderHom 0 : ℕ) + 1 := fun h' => h fun k i => by
    obtain rfl := Subsingleton.elim 0 k
    obtain rfl := Subsingleton.elim (α := Fin 1) 0 i
    exact h'
  obtain ⟨h₀, h₂⟩ := key _ _ h'
  ext i : 3
  fin_cases i
  exacts [h₀, h₂]

variable {p : C ⟶ NDelta.{u} 1} {q : V ⟶ NFin.{u}} {t : C ⟶ V} {M : NDelta.over.{u} DeltaN.two ⟶ C}

/-- With good relative tensor products the value of an algebra at a cellular morphism is the colimit
of its values at the cellular morphisms through which this factors. -/
theorem isOperadicAt_of_isCellular {I : Fin 1 → SimplexCategory} {M : NDelta.over.{u} I ⟶ C}
    (hp : HasGoodRelativeTensorProducts p) (hM : IsDeltaAlg (NDelta.overProj I) p M)
    {ξ : DeltaN.corolla.{u} 1 ⟶ DeltaN.of I} (hξ : DeltaN.IsCellular ξ) : IsOperadicAt p M ξ := by
  obtain ⟨M', hM', -, h⟩ := exists_operadicExtension hp _ (isDeltaAlg_cellular hM)
  obtain ⟨G, k, x, h₁, h₂, h₀, hx⟩ := h ξ
  refine ⟨G, k, x, h₁.trans ?_, h₂, h₀, hx⟩
  let f := DeltaN.ActCell.cocone ξ
  let c : Limits.Cocone ((DeltaN.cellular.{u} I).lift (DeltaN.ActCell.toOver ξ)
      fun a => a.2.2.1).op :=
    { pt := op ⟨Over.mk ξ, hξ⟩
      ι :=
        { app := fun a => Quiver.Hom.op (ObjectProperty.homMk (f.ι.app a).unop)
          naturality := fun a b g => Quiver.Hom.unop_inj
            (ObjectProperty.hom_ext _ (congrArg Quiver.Hom.unop (f.ι.naturality g))) } }
  have e : nerveCocone f = nerveCocone c ≫ nerveMap (DeltaN.cellular.{u} I).ι.op :=
    (nerveCocone_comp_nerveMap c (DeltaN.cellular.{u} I).ι.op).symm
  rw [e, Category.assoc, hM', Category.assoc]

/-- Constant diagrams whose shape is cofinal in the simplex category have constant colimits. -/
theorem isColimitCocone_const_of_isCofinal {X : SSet.{u}} [Quasicategory X] {L : K ⟶ NDelta.{u} 1}
    (hL : InfinityCat.IsCofinal L) (x : X _⦋0⦌) : IsColimitCocone (const x : K ⊗ Δ[1] ⟶ X) x := by
  have h₀ : Limits.IsTerminal (DeltaN.of.{u} fun _ : Fin 1 => ⦋0⦌) :=
    Limits.IsTerminal.ofUniqueHom (fun _ _ => SimplexCategory.isTerminalZero.from _)
      fun _ _ => funext fun _ => SimplexCategory.isTerminalZero.hom_ext _ _
  have := IsCofiltered.of_isInitial _ (Limits.initialOpOfTerminal h₀)
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  have h := (hL.isColimitCocone_precomp_iff (comp_const _ x)).2
    (FurtherNotions.GluedExcision.isColimitCocone_const_of_isContractible (K := NDelta.{u} 1)
      isContractible_nerve_of_isCofiltered (NDelta.corolla 1) x)
  rwa [comp_const] at h

/-- The two-sided bar construction is cofinal. -/
theorem isColimitCocone_barCells_iff {X : SSet.{u}} [Quasicategory X]
    {h : nerve (DeltaN.ActCell longMorphism.{u})ᵒᵖ ⊗ Δ[1] ⟶ X} {x : X _⦋0⦌}
    (hx : ι₁ ≫ h = const x) : IsColimitCocone (barCells ▷ Δ[1] ≫ h) x ↔ IsColimitCocone h x := by
  rw [isColimitCocone_iff_isColimitCylinder, isColimitCocone_iff_isColimitCylinder, barCells,
    comp_whiskerRight, Category.assoc, isColimitCylinder_barChains_iff,
    IsColimitCylinder.precomp_iff_rightAnodyne hx _ (rightAnodyne.of_isIso _)]
  rw [ι₁_comp_assoc, hx, comp_const]

/-- **The value of an algebra at `(0, 2)` as a colimit.**  Let `p` be the monoidal infinity-category
of a symmetric monoidal one.  The value at `(0, 2)` of a map `M` from the objects over `[2]` is the
colimit of its values at the factorisations of the long morphism if it is the colimit of the tensor
products of its values at the subdivisions of `[2]` that a cofinal map `L` counts.  The family `W`
of triangles consists of the tensor products and the maps from these to their colimit, with the maps
of `M` as composites. -/
theorem exists_isColimitCocone_longMorphism (hq : IsCoCartesianFibration q)
    (sq : IsPullback t p q (NDelta.cut.{u} 1)) (hM : M ≫ p = NDelta.overProj DeltaN.two)
    {L : K ⟶ NDelta.{u} 1} (hL : InfinityCat.IsCofinal L) {W : K ⊗ Δ[2] ⟶ V}
    {h : K ⊗ Δ[1] ⟶ (underlying q : SSet.{u})} {x : (underlying q : SSet.{u}) _⦋0⦌}
    (h₁ : AreNaturallyEquivalentOver q (K ◁ stdSimplex.δ 1 ≫ W)
      (L ▷ Δ[1] ≫ barCells ▷ Δ[1] ≫ nerveCocone (DeltaN.ActCell.cocone longMorphism) ≫ M ≫ t))
    (h₂ : ∀ k : K _⦋0⦌, IsCoCartesianEdge q
      (SSet.yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ K ◁ stdSimplex.δ 2 ≫ W)))
    (h₀ : K ◁ stdSimplex.δ 0 ≫ W = h ≫ (underlying q).ι) (hx : IsColimitCocone h x) :
    ∃ k y, FactorsThrough p (nerveCocone (DeltaN.ActCell.cocone longMorphism) ≫ M) k ∧
      IsColimitCocone k y := by
  have := (hq.of_isPullback sq).1
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory C := quasicategory_of_innerFibration p
  have : Quasicategory (deltaUnderlying 1 p : SSet.{u}) := quasicategory_fibre p _
  refine exists_isColimitCocone_of_restrict hq sq hM (L := L ≫ barCells) (fun {k y} hk h => ?_)
    (isColimitCocone_const_of_isCofinal hL) ?_ h₂ h₀ hx
  · rw [comp_whiskerRight, Category.assoc] at h
    refine (isColimitCocone_barCells_iff hk).1 ((hL.isColimitCocone_precomp_iff ?_).1 h)
    rw [ι₁_comp_assoc, hk, comp_const]
  · rwa [comp_whiskerRight, Category.assoc]

/-- **Composite algebras over the triangle.**  Let `p` be the monoidal infinity-category of a
symmetric monoidal one, with good relative tensor products.  An algebra `M` over the objects over
`[2]` is composite if its value at `(0, 2)` is the colimit of its values at the factorisations of
the long morphism. -/
theorem isComposite_two (hp : HasGoodRelativeTensorProducts p)
    (hM : IsDeltaAlg (NDelta.overProj DeltaN.two) p M)
    (h : ∃ k y, FactorsThrough p (nerveCocone (DeltaN.ActCell.cocone longMorphism) ≫ M) k ∧
      IsColimitCocone k y) : DeltaAlg.IsComposite p DeltaN.two M := by
  refine ⟨hp.1, (forall_isUnderlyingMonoidal_iff hp.1).2 hp, hM, fun ξ => ?_⟩
  obtain hξ | rfl := isCellular_or_eq_longMorphism ξ
  · obtain ⟨G, k, y, e₁, e₂, e₀, hy⟩ := isOperadicAt_of_isCellular hp hM hξ
    exact ⟨G, k, y, e₁, e₂, e₀, hy.isColimitCocone⟩
  · obtain ⟨k, y, ⟨G, e₁, e₂, e₀⟩, hy⟩ := h
    exact ⟨G, k, y, e₁, e₂, e₀, hy⟩

end Checks.PointedMorita
