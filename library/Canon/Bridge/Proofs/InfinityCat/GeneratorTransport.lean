import Canon.Bridge.Proofs.InfinityCat.Equivalence.ColimitGenerated
import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.PresentableGenerators.Detection
import Canon.Lemmas.InfinityCat.Proofs.DetectionTransfer
import Canon.Lemmas.InfinityCat.Stable.StableEquivalence
import Canon.Lemmas.InfinityCat.Transport.Equivalence

/-!
# Detection and generation along equivalences and adjunctions

A set of objects that detects invertible edges gives one in every equivalent quasicategory, and
so does an object generating under small colimits and fibres.  A right adjoint is conservative
when the values of the left adjoint meet, up to isomorphism, a set detecting invertible edges.

See more: Lurie, *Higher algebra*, Proposition 1.4.4.1 and Section 4.7.3.

## Main results

* `InfinityCat.SolvesBoxes.of_hoObj_iso`: invariance in the object.
* `InfinityCat.IsEquivalence.detectsInvertible`: detection along equivalences.
* `InfinityCat.IsEquivalence.forall_of_generator`: generation along equivalences.
* `InfinityCat.Adjunction.isConservative_of_detectsInvertible`: conservativity.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

attribute [local instance] TwoCells.homCategoryQCat

variable {X Y : SSet.{u}}

/-- An isomorphism of the homotopy category is the class of an invertible edge. -/
theorem exists_isInvertibleEdge_of_hoObj_iso [Quasicategory X] {a b : X _⦋0⦌}
    (i : hoObj a ≅ hoObj b) : ∃ c : Edge a b, IsInvertibleEdge c := by
  obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq (E := X) i.hom
  refine ⟨c, (isInvertibleEdge_iff_isIso_class c).2 ?_⟩
  exact (congrArg (fun g => IsIso g) hc).mpr i.isIso_hom

/-- Extension of sections of slices passes to isomorphic objects. -/
theorem SolvesBoxes.of_hoObj_iso [Quasicategory X] {a b : X _⦋0⦌} (i : hoObj a ≅ hoObj b)
    {e : Δ[1] ⟶ X}
    (h : SolvesBoxes (altSlice.forget (SSet.const a : (Δ[0] : SSet.{u}) ⟶ X)) e) :
    SolvesBoxes (altSlice.forget (SSet.const b : (Δ[0] : SSet.{u}) ⟶ X)) e := by
  obtain ⟨c, hc⟩ := exists_isInvertibleEdge_of_hoObj_iso i
  refine solvesBoxes_of_isColimitCocone (isColimitCocone_constEdge_point hc) fun v => ?_
  rw [ι₀_constEdge, const_app_vertex]
  exact h

/-- **Detection along an equivalence.**  Objects of the source detect invertible edges if their
images meet, up to isomorphism, every member of a set that does so in the target. -/
theorem IsEquivalence.detectsInvertible {E : X ⟶ Y} (hE : IsEquivalence E)
    {S : Set (Y _⦋0⦌)} (hS : DetectsInvertible S) {T : Set (X _⦋0⦌)}
    (hT : ∀ y ∈ S, ∃ x ∈ T, Nonempty (hoObj (E.app _ x) ≅ hoObj y)) :
    DetectsInvertible T := by
  have := hE.1
  have := hE.2.1
  obtain ⟨Ψ, -, ⟨a⟩, -, ⟨ε⟩⟩ := exists_adjoints_of_isEquivalence
    (C := (⟨X, hE.1⟩ : SSet.QCat.{u})) (D := ⟨Y, hE.2.1⟩) (Φ := ObjectProperty.homMk E) hE
  obtain ⟨adj⟩ := (Adjunction.nonempty_iff_bicategory Ψ _).2 ⟨a⟩
  obtain ⟨h, h₀, h₁, hh⟩ := TwoCells.exists_twoCell_eq ε.hom
  have : IsIso (TwoCells.twoCell h h₀ h₁) := hh ▸ ε.isIso_hom
  obtain ⟨η⟩ := AreNaturallyEquivalent.nonempty_iso_hoFunctor
    (⟨h, h₀, h₁, TwoCells.isInvertibleTransformation_of_isIso_twoCell h h₀ h₁⟩ :
      AreNaturallyEquivalent (Ψ ≫ ObjectProperty.homMk E).hom (𝟙 Y))
  have := isEquivalence_hoFunctor_map hE
  intro p q e he
  refine hE.isInvertibleEdge_of_map e (hS _ fun y hy => ?_)
  obtain ⟨x, hx, ⟨i⟩⟩ := hT y hy
  have h := adj.solvesBoxes_map y (SolvesBoxes.of_hoObj_iso
    ((hoFunctor.map E).toFunctor.preimageIso (X := hoObj x) (Y := hoObj (Ψ.hom.app _ y))
      (i ≪≫ (η.app (hoObj y)).symm)) (he x hx))
  change SolvesBoxes _ (SSet.yonedaEquiv.symm e.edge ≫ E) at h
  rwa [SSet.yonedaEquiv_symm_comp] at h

/-- **Generation along an equivalence.**  An equivalence carries an object generating under
small colimits and fibres to one. -/
theorem IsEquivalence.forall_of_generator {Ψ : X ⟶ Y} (hΨ : IsEquivalence Ψ) {z₀ : X _⦋0⦌}
    {z₁ : Y _⦋0⦌} (i₀ : hoObj (Ψ.app _ z₀) ≅ hoObj z₁)
    (hgen : ∀ P : X _⦋0⦌ → Prop, P z₀ →
      (∀ (J : SSet.{u}) (_ : ∀ n, Small.{w} (J.obj n)) (p : J ⟶ X)
        (c : (coconeSpace p) _⦋0⦌), (∀ v : J _⦋0⦌, P (p.app _ v)) → SSet.IsColimitCocone c →
          P (coconeApex c)) →
      (∀ (a b z y : X _⦋0⦌) (f'' : Edge a z) (g : Edge z y) (g'' : Edge a b) (f : Edge b y)
        (h : Edge a y) (τ₁ : Edge.CompStruct f'' g h) (τ₂ : Edge.CompStruct g'' f h),
        SSet.IsZeroVertex X z → SSet.IsPullbackSquare τ₁ τ₂ → P b → P y → P a) →
      ∀ x, P x)
    (P : Y _⦋0⦌ → Prop) (h₀ : P z₁)
    (hcolim : ∀ (J : SSet.{u}) (_ : ∀ n, Small.{w} (J.obj n)) (p : J ⟶ Y)
      (c : (coconeSpace p) _⦋0⦌), (∀ v : J _⦋0⦌, P (p.app _ v)) → SSet.IsColimitCocone c →
        P (coconeApex c))
    (hfib : ∀ (a b z y : Y _⦋0⦌) (f'' : Edge a z) (g : Edge z y) (g'' : Edge a b) (f : Edge b y)
      (h : Edge a y) (τ₁ : Edge.CompStruct f'' g h) (τ₂ : Edge.CompStruct g'' f h),
        SSet.IsZeroVertex Y z → SSet.IsPullbackSquare τ₁ τ₂ → P b → P y → P a)
    (y : Y _⦋0⦌) : P y := by
  have := hΨ.1
  have := hΨ.2.1
  have hcyl : ∀ {J : SSet.{u}}, (∀ n, Small.{w} (J.obj n)) → ∀ {h : J ⊗ Δ[1] ⟶ Y} {x : Y _⦋0⦌},
      IsColimitCocone h x → (∀ v, P ((ι₀ ≫ h).app _ v)) → P x := by
    intro J hJ h x hh hv
    obtain ⟨c, hc, ha⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ h) h x rfl hh.1
    rw [← hc, ← ha] at hh
    exact ha ▸ hcolim J hJ _ c hv hh.sset
  have hrepl : ∀ {a b : Y _⦋0⦌}, (hoObj a ≅ hoObj b) → P a → P b := by
    intro a b i ha
    obtain ⟨c, hc⟩ := exists_isInvertibleEdge_of_hoObj_iso i
    refine hcyl (fun n => small_of_injective (f := fun _ : (Δ[0] : SSet.{u}).obj n =>
      (PUnit.unit : PUnit.{w + 1})) fun _ _ _ => SSet.stdSimplex.ext _ _ fun _ =>
        Subsingleton.elim (α := Fin 1) _ _)
      (isColimitCocone_constEdge_point hc) fun v => ?_
    rw [ι₀_constEdge, const_app_vertex]
    exact ha
  have := isEquivalence_hoFunctor_map hΨ
  obtain ⟨x, hx⟩ := Truncated.HomotopyCategory.mk_surjective
    ((hoFunctor.map Ψ).toFunctor.objPreimage (hoObj y))
  refine hrepl (a := Ψ.app _ x) (eqToIso (congrArg (hoFunctor.map Ψ).toFunctor.obj hx) ≪≫
    (hoFunctor.map Ψ).toFunctor.objObjPreimageIso (hoObj y)) ?_
  refine hgen (fun x => P (Ψ.app _ x)) (hrepl i₀.symm h₀) (fun J hJ p c hv hc => ?_)
    (fun a b z v f'' g g'' f h τ₁ τ₂ hz hsq hb hv => ?_) _
  · have hh := (isColimitCocone_of_sset hc)
    refine hcyl hJ ((hΨ.isColimitCocone_comp_iff hh.1).2 hh) fun j => ?_
    rw [← Category.assoc, ι₀_coconeCylinder]
    exact hv j
  · obtain ⟨q, q₁, q₂⟩ := exists_square_map τ₁ τ₂
    refine hfib _ _ _ _ _ _ _ _ _ (τ₁.map Ψ) (τ₂.map Ψ) (hΨ.isZeroVertex_app hz) ?_ hb hv
    refine (NerveSquare.isPullbackSquare_congr (τ₁ := (unitSquareTriangle 0 1).map (q ≫ Ψ))
      (τ₂ := (unitSquareTriangle 1 0).map (q ≫ Ψ)) (σ₁ := τ₁.map Ψ) (σ₂ := τ₂.map Ψ)
      (congrArg (Ψ.app _) q₁) (congrArg (Ψ.app _) q₂)).1 ((hΨ.isPullbackSquare_comp_iff q).2 ?_)
    exact (NerveSquare.isPullbackSquare_congr (τ₁ := (unitSquareTriangle 0 1).map q)
      (τ₂ := (unitSquareTriangle 1 0).map q) q₁ q₂).2 hsq

namespace Adjunction

variable {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}

attribute [local instance] quasicategory_obj

/-- **Conservativity of a right adjoint.**  It holds when a set of objects that detects invertible
edges consists of values of the left adjoint up to isomorphism. -/
theorem isConservative_of_detectsInvertible (adj : InfinityCat.Adjunction F G)
    {S : Set (D.obj _⦋0⦌)} (hdet : DetectsInvertible S)
    (hS : ∀ t ∈ S, ∃ x : C.obj _⦋0⦌, Nonempty (hoObj (F.hom.app _ x) ≅ hoObj t)) :
    IsConservative G.hom := by
  intro a b e he
  refine hdet e fun t ht => ?_
  obtain ⟨x, ⟨i⟩⟩ := hS t ht
  refine SolvesBoxes.of_hoObj_iso i (adj.solvesBoxes_app x ?_)
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  exact (SSet.isInvertibleEdge_iff_isIso_homMk _).2 ((isInvertibleEdge_iff_isIso_class _).1 he)

end Adjunction

end InfinityCat
