import Canon.InfinityCat.PresentableTensor.Proofs.UniversalArrow
import Canon.Lemmas.InfinityCat.LocalObjects.InvertedEdges
import Canon.Lemmas.InfinityCat.LocalObjects.InvertingFunctors
import Canon.Lemmas.InfinityCat.LocalObjects.UniversalArrow
import Canon.Lemmas.InfinityCat.Proofs.CocontinuousEquivalence
import Canon.Lemmas.InfinityCat.RelativeTensor.Invariance

/-!
# Local objects and adjunctions

If the value of a right adjoint at an object is local for a set of edges, the object is local for
their images under the left adjoint: by the unit both conditions say that composition with the
edge is an equivalence of the same mapping spaces.  So the values of the right adjoint are local
for the edges that the left adjoint inverts.

See more: Lurie, *Higher topos theory*, Definition 5.5.4.1 and Proposition 5.2.2.8.

## Main results

* `InfinityCat.IsLeftAdjoint.isOrth_app_iff`: orthogonality transfers.
* `InfinityCat.IsLeftAdjoint.isLocalObject_image`, `InfinityCat.IsLeftAdjoint.isLocalObject_app`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat

variable {P Q : SSet.{u}} [Quasicategory P] [Quasicategory Q]

/-- An edge is orthogonal to the fat slice over `z` exactly when its comparison map for the
identity at `z` is a homotopy equivalence. -/
theorem isOrth_iff_of_isComparisonMap {a b z : Q _⦋0⦌} {e : Edge a b}
    {φ : SSet.mapSpace Q b z ⟶ SSet.mapSpace Q a z} (hφ : IsComparisonMap (𝟙 Q) e z φ) :
    InfinityFoundations.IsHomotopyEquivalence φ ↔
      IsOrth (altSliceOver.forget (SSet.yonedaEquiv.symm z : Δ[0] ⟶ Q))
        (SSet.yonedaEquiv.symm e.edge)
        (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) :=
  isHomotopyEquivalence_iff_isOrth (SSet.isFullInclusion_id Q) hφ

/-- A map of mapping spaces homotopic to a homotopy equivalence is one. -/
theorem MapSpace.isHomotopyEquivalence_of_cls_eq {a b : P _⦋0⦌} {c d : Q _⦋0⦌}
    {f g : SSet.mapSpace P a b ⟶ SSet.mapSpace Q c d} (h : MapSpace.cls f = MapSpace.cls g)
    (hf : InfinityFoundations.IsHomotopyEquivalence f) :
    InfinityFoundations.IsHomotopyEquivalence g := by
  obtain ⟨k, hk, hk'⟩ := (MapSpace.isHomotopyEquivalence_iff f).1 hf
  exact (MapSpace.isHomotopyEquivalence_iff g).2
    ⟨k, (MapSpace.cls_comp_eq h.symm k).trans hk, (MapSpace.comp_cls_eq h.symm k).trans hk'⟩

/-- An edge of the source of a left adjoint is orthogonal to the fat slice over a value of the
right adjoint exactly when its image is orthogonal to the fat slice over the object. -/
theorem IsLeftAdjoint.isOrth_app_iff {L : P ⟶ Q} {R : Q ⟶ P} (h : IsLeftAdjoint L R)
    (s : P _⦋1⦌) (F : Q _⦋0⦌) :
    IsOrth (altSliceOver.forget (SSet.yonedaEquiv.symm (R.app _ F) : Δ[0] ⟶ P))
        (SSet.yonedaEquiv.symm s) (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) ↔
      IsOrth (altSliceOver.forget (SSet.yonedaEquiv.symm F : Δ[0] ⟶ Q))
        (SSet.yonedaEquiv.symm (L.app _ s))
        (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) := by
  obtain ⟨η, h₀, h₁, hη⟩ := h
  let e := Edge.mk' s
  let P' : SSet.QCat.{u} := ⟨P, inferInstance⟩
  obtain ⟨ea, hea, ha⟩ := hη (P.δ 1 s)
  obtain ⟨eb, heb, hb⟩ := hη (P.δ 0 s)
  have sq : HomotopyCategory.homMk e.toTruncated ≫ HomotopyCategory.homMk eb.toTruncated =
      HomotopyCategory.homMk ea.toTruncated ≫
        HomotopyCategory.homMk (e.map (L ≫ R)).toTruncated :=
    HoCat.square_congr (X := P)
      (HoCat.component_natural (C := P') (D := P') (f := ObjectProperty.homMk (𝟙 P))
        (g := ObjectProperty.homMk (L ≫ R)) η h₀ h₁ e)
      rfl heb.symm hea.symm rfl
  -- one composite edge
  obtain ⟨ε, hε⟩ := TwoCells.exists_homMk_eq (E := P)
    (HomotopyCategory.homMk ea.toTruncated ≫ HomotopyCategory.homMk (e.map (L ≫ R)).toTruncated)
  obtain ⟨s₁⟩ : Nonempty (Edge.CompStruct ea ((e.map L).map R) ε) :=
    (TwoCells.nonempty_compStruct_iff _ _ _).2 hε.symm
  obtain ⟨s₂⟩ : Nonempty (Edge.CompStruct e (eb.map (𝟙 P)) ε) :=
    (TwoCells.nonempty_compStruct_iff _ _ _).2 (sq.trans hε.symm)
  let a := L.app _ (P.δ 1 s)
  let b := L.app _ (P.δ 0 s)
  let eL : Edge a ((𝟙 Q : Q ⟶ Q).app _ b) := e.map L
  obtain ⟨φ, hφ⟩ : ∃ φ : SSet.mapSpace Q b F ⟶ SSet.mapSpace Q a F,
      IsComparisonMap (𝟙 Q) eL F φ := exists_isComparisonMap eL F
  obtain ⟨φa, hφa⟩ := exists_isComparisonMap (G := R) ea F
  obtain ⟨φb, hφb⟩ := exists_isComparisonMap (G := R) eb F
  obtain ⟨φs, hφs⟩ : ∃ φ : SSet.mapSpace P (P.δ 0 s) (R.app _ F) ⟶
      SSet.mapSpace P (P.δ 1 s) (R.app _ F), IsComparisonMap (𝟙 P) e (R.app _ F) φ :=
    exists_isComparisonMap (G := 𝟙 P) e (R.app _ F)
  have ka := ha.isHomotopyEquivalence hφa
  have kb := hb.isHomotopyEquivalence hφb
  -- the two composites are comparison maps of one edge
  have hl : IsComparisonMap R ε F (φ ≫ φa) :=
    IsComparisonMap.comp (H := 𝟙 Q) (G := R) s₁ hφa hφ
  have hr : IsComparisonMap R ε F (φb ≫ φs) :=
    IsComparisonMap.comp (H := R) (G := 𝟙 P) s₂ hφs hφb
  have hcls := (MapSpace.nonempty_homotopy_iff _ _).1 (hl.nonempty_homotopy hr)
  refine ((isOrth_iff_of_isComparisonMap hφs).symm.trans ?_).trans
    (isOrth_iff_of_isComparisonMap hφ)
  refine ⟨fun ks => MapSpace.isHomotopyEquivalence_of_comp φ φa ka ?_,
    fun k => MapSpace.isHomotopyEquivalence_of_comp_left kb ?_⟩
  · exact MapSpace.isHomotopyEquivalence_of_cls_eq hcls.symm
      (MapSpace.isHomotopyEquivalence_comp kb ks)
  · exact MapSpace.isHomotopyEquivalence_of_cls_eq hcls (MapSpace.isHomotopyEquivalence_comp k ka)

/-- **An object whose value under a right adjoint is local is local for the images under the left
adjoint.** -/
theorem IsLeftAdjoint.isLocalObject_image {L : P ⟶ Q} {R : Q ⟶ P} (h : IsLeftAdjoint L R)
    {S : Set (P _⦋1⦌)} {F : Q _⦋0⦌} (hF : IsLocalObject S (R.app _ F)) :
    IsLocalObject (L.app (op ⦋1⦌) '' S) F := by
  rw [isLocalObject_iff_isOrth]
  rintro _ ⟨s, hs, rfl⟩
  exact (h.isOrth_app_iff s F).1 ((isLocalObject_iff_isOrth S _).1 hF s hs)

/-- **The values of a right adjoint are local for the edges that the left adjoint inverts.** -/
theorem IsLeftAdjoint.isLocalObject_app {L : P ⟶ Q} {R : Q ⟶ P} (h : IsLeftAdjoint L R)
    {S : Set (P _⦋1⦌)} (hS : ∀ s ∈ S, Q.IsInvertibleEdge (L.app _ s)) (F : Q _⦋0⦌) :
    IsLocalObject S (R.app _ F) :=
  (isLocalObject_iff_isOrth S _).2 fun s hs =>
    (h.isOrth_app_iff s F).2 (isOrth_of_isInvertibleEdge (hS s hs) F)

end InfinityCat
