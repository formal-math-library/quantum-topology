import Canon.Bridge.Proofs.InfinityCat.LeftModuleFamily.UnderlyingColimits
import Canon.InfinityCat.UnitTransformation
import Canon.Lemmas.InfinityCat.FreeModuleArrows
import Canon.Lemmas.InfinityCat.Proofs.UniversalArrowEquivalence

/-!
# Free left modules over the set without points

Constant arrows make the left modules over the algebra in the restriction left modules over the
set without points with the same families, and are an equivalence.  So universal arrows to the
underlying objects of the former, and free ones, give such arrows to those of the latter.

See more: Lurie, *Higher algebra*, Proposition 4.2.4.2 and Corollary 4.2.4.8.

## Main results

* `InfinityCat.IsFreeArrow.of_comp_whiskerLeft`
* `InfinityCat.leftModuleFamily.exists_free_universalArrow`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed (curry uncurry)

namespace InfinityCat

/-- A free arrow into a member of a restricted family is free into the family. -/
theorem IsFreeArrow.of_comp_whiskerLeft {A M S T : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}
    {v : NDelta.{u} 1 ⊗ T ⟶ M} {w : NDelta.{u} 1 ⊗ S ⟶ M} {f : S ⟶ T}
    (hw : (NDelta.{u} 1 ◁ f) ≫ v = w) {x : M _⦋0⦌} {y : S _⦋0⦌}
    {e : Edge x (w.app _ (atOrdinal S 0 y))} {e' : Edge x (v.app _ (atOrdinal T 0 (f.app _ y)))}
    (he : e'.edge = e.edge) (h : IsFreeArrow p r w y e) :
    IsFreeArrow p r v (f.app _ y) e' := by
  subst hw
  obtain ⟨W, ε, π, α, hε, hπ, hπb, hα, hl, hf⟩ := h
  have hL : lastValue ((NDelta.{u} 1 ◁ f) ≫ v) y = lastValue v (f.app _ y) :=
    Edge.ext (congrArg (fun z => v.app _ ((NDelta.lastVertexEdge.{u} 1).edge, z))
      (σ_naturality_apply f 0 y))
  have hF : firstValue ((NDelta.{u} 1 ◁ f) ≫ v) y = firstValue v (f.app _ y) :=
    Edge.ext (congrArg (fun z => v.app _
      ((NDelta.edgeOf.{u} (SimplexCategory.δ (1 : Fin 2))).edge, z)) (σ_naturality_apply f 0 y))
  obtain rfl : e' = e := Edge.ext he
  rw [hL] at hl
  rw [hF] at hf
  exact ⟨W, ε, π, α, hε, hπ, hπb, hα, hl, hf⟩

namespace leftModuleFamily

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
  (A : (algebraObjects (associativeMonoidal q)) _⦋0⦌) (h : IsCommutativeModule q s r)

include h

/-- Left modules over the algebra are left modules over the set without points, with the same
families, up to equivalence. -/
theorem exists_isEquivalence_fromRestricted :
    ∃ Φ : restrictedModules A h ⟶ (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u}),
      (NDelta.{u} 1 ◁ Φ) ≫ zeroValue q s r A = restrictedFamily A h ∧ IsEquivalence Φ := by
  obtain ⟨Ψ, H, hH₀, hH₁, hHr, hH⟩ := exists_toRestricted A h
  obtain ⟨Φ, hΦv, hΦa⟩ := exists_fromRestricted A h
  have := (isCoCartesianFibration_toBase A h).1
  have := quasicategory_fibre (toBase q s r A) (NMarked.pt 0)
  have := h.isLeftTensored.isIsofibration.2.2.1
  have hL : Quasicategory (restrictedModules A h) :=
    quasicategory_leftModulesOver (restrictionMap h) A
  exact ⟨Φ, hΦv, hL, inferInstance, Ψ,
    areNaturallyEquivalent_fromRestricted_toRestricted A h hH₀ hH₁ hHr hH hΦv hΦa,
    (areNaturallyEquivalent_toRestricted_fromRestricted A h hH₀ hH₁ hHr hH hΦv hΦa).symm⟩

/-- **Free left modules over the set without points**: if every object of the restricted module
has a free universal arrow to a left module over the algebra, then every object over the set
without points has one to a left module over that set. -/
theorem exists_free_universalArrow
    (hfree : ∀ x : (tensoredUnderlying (associativeMonoidal q) (restrictionMap h) : SSet.{u}) _⦋0⦌,
      ∃ (y : restrictedModules A h _⦋0⦌)
        (e : Edge x ((leftModulesForget (associativeMonoidal q) (restrictionMap h) A).app _ y))
        (e₁ : Edge x.1 ((restrictedFamily A h).app _ (atOrdinal _ 0 y))),
        e₁.edge = e.edge.1 ∧
        IsUniversalArrow (leftModulesForget (associativeMonoidal q) (restrictionMap h) A) e ∧
        IsFreeArrow (associativeMonoidal q) (restrictionMap h) (restrictedFamily A h) y e₁)
    (x : (fibre s (NMarked.pt 0) : SSet.{u}) _⦋0⦌) :
    ∃ (y : (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u}) _⦋0⦌)
      (e : Edge x ((underlyingMap (q := q) (s := s) (r := r) A).app _ y))
      (x₁ : commutativeModuleRestriction s _⦋0⦌)
      (e₁ : Edge x₁ ((zeroValue q s r A).app _ (atOrdinal _ 0 y))),
      (pullback.fst s NMarked.cut.{u}).app _ e₁.edge = e.edge.1 ∧
      IsUniversalArrow (underlyingMap (q := q) (s := s) (r := r) A) e ∧
      IsFreeArrow (associativeMonoidal q) (restrictionMap h) (zeroValue q s r A) y e₁ := by
  obtain ⟨Φ, hΦv, hΦ⟩ := exists_isEquivalence_fromRestricted A h
  obtain ⟨ε, hε⟩ := exists_restrictionUnderlying_iso h
  let G := leftModulesForget (associativeMonoidal q) (restrictionMap h) A
  let U := underlyingMap (q := q) (s := s) (r := r) A
  have hU : G ≫ ε.hom = Φ ≫ U := by
    refine (cancel_mono (fibre s (NMarked.pt 0)).ι).1 ?_
    rw [Category.assoc, hε, Category.assoc]
    simp only [U, underlyingMap, Subcomplex.lift_ι]
    refine Eq.trans (?_ : _ = lift (SSet.const (NDelta.pt fun _ => ⦋0⦌))
      (𝟙 (restrictedModules A h)) ≫ restrictedFamily A h ≫ pullback.fst _ _) ?_
    · rw [restrictedFamily, MonoidalClosed.uncurry_eq]
      rfl
    · rw [← hΦv, Category.assoc, pullback.lift_fst]
      rfl
  obtain ⟨y, e, e₁, he₁, hu, hf⟩ := hfree (ε.inv.app _ x)
  have hx : ε.hom.app _ (ε.inv.app _ x) = x :=
    congrArg (fun φ : (fibre s (NMarked.pt 0) : SSet.{u}) ⟶ _ => φ.app (op ⦋0⦌) x) ε.inv_hom_id
  have := h.isCoCartesianFibration.1
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have := quasicategory_fibre s (NMarked.pt 0)
  have := hΦ.1
  have := hΦ.2.1
  have := h.isLeftTensored.isCoCartesianFibration.1
  have : Quasicategory (NDelta.{u} 1) :=
    inferInstanceAs (Quasicategory (nerve (DeltaN.{u} 1)ᵒᵖ))
  have hQ := quasicategory_fibre (restrictionMap h ≫ associativeMonoidal q)
    (NDelta.pt fun _ : Fin 1 => ⦋0⦌)
  have hG : IsUniversalArrow (G ≫ ε.hom) (d := y) (e.map ε.hom) :=
    hu.map_of_isEquivalence (isEquivalence_of_isIso ε.hom)
  let e' : Edge x ((Φ ≫ U).app _ y) :=
    Edge.mk (e.map ε.hom).edge ((e.map ε.hom).src_eq.trans hx)
      ((e.map ε.hom).tgt_eq.trans (congrArg (fun φ : restrictedModules A h ⟶ _ =>
        φ.app (op ⦋0⦌) y) hU))
  have tr : ∀ {F₁ F₂ : restrictedModules A h ⟶ (fibre s (NMarked.pt 0) : SSet.{u})} (_ : F₁ = F₂)
      {c₁ c₂ : (fibre s (NMarked.pt 0) : SSet.{u}) _⦋0⦌} (_ : c₁ = c₂)
      {f₁ : Edge c₁ (F₁.app _ y)} {f₂ : Edge c₂ (F₂.app _ y)} (_ : f₂.edge = f₁.edge),
      IsUniversalArrow F₁ f₁ → IsUniversalArrow F₂ f₂ := by
    intro F₁ F₂ hF c₁ c₂ hc f₁ f₂ hf hu'
    subst hF
    exact hu'.of_edge_eq_of_eq hc hf
  have he' : IsUniversalArrow (Φ ≫ U) (d := y) e' := tr hU hx rfl hG
  refine ⟨Φ.app _ y, e', (ε.inv.app _ x).1, Edge.mk e₁.edge e₁.src_eq (e₁.tgt_eq.trans
    (congrArg (fun φ : NDelta.{u} 1 ⊗ restrictedModules A h ⟶ _ =>
      φ.app (op ⦋0⦌) (atOrdinal _ 0 y)) hΦv).symm), ?_, he'.of_isEquivalence_comp hΦ,
    IsFreeArrow.of_comp_whiskerLeft hΦv rfl hf⟩
  refine (congrArg ((pullback.fst s NMarked.cut.{u}).app _) he₁).trans ?_
  exact (congrArg (fun φ : (tensoredUnderlying (associativeMonoidal q) (restrictionMap h) :
    SSet.{u}) ⟶ M => φ.app (op ⦋1⦌) e.edge) hε).symm

end leftModuleFamily

end InfinityCat
