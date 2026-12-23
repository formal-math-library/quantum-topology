/-
Semistable bundles on a curve through their adjoint bundles.
-/
import Canon.Lemmas.ClassicalLanglands.Semistable.Parabolic
import Canon.Lemmas.ClassicalLanglands.SquareRoot.StackConst
import Canon.Lemmas.LanglandsSpectral.HK.BundleSectionsBaseChange
import Canon.Lemmas.MainEquivalence.CurveClasses.ConstantDegree
import Canon.Lemmas.MainEquivalence.CurveClasses.LineDegree
import Canon.Lemmas.StatementNotions.RankOne

/-!
# Semistable bundles on a curve through their adjoint bundles

The criterion for semistability by the adjoint bundle is known for bundles on the product of a curve
`X` with a point. Semistability and degrees move along isomorphisms of curves, so it holds on `X`
itself.

## Main results

* `AlgebraicGeometry.SchemeTorsor.isSemistable_hom_iff`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands hiding associatedBundle
open ClassicalLanglands.CurveBridge LanglandsSpectral

namespace FurtherNotions.Semistable

open Scheme.Modules

variable {X Y : Scheme.{u}}

/-- The inverse image of a locally free module is locally free of the same rank. -/
theorem isLocallyFreeOfRank_pullback (g : X ⟶ Y) {M : Y.Modules} {r : ℕ}
    (hM : IsLocallyFreeOfRank r M) : IsLocallyFreeOfRank r ((pullback g).obj M) :=
  isLocallyFreeOfRank_of_frames fun x ↦ by
    have := hM.isVectorBundle.isQuasicoherent
    obtain ⟨U, hx, e, he⟩ := exists_frame_fin hM (g.base x)
    exact ⟨g ⁻¹ᵁ U, _, hx, IsFrame.pullback g he⟩

/-- The inverse image of a submodule along an isomorphism is a submodule. -/
theorem mono_pullback_map (g : X ⟶ Y) [IsIso g] {M N : Y.Modules} (i : M ⟶ N) [Mono i] :
    Mono ((pullback g).map i) := by
  obtain ⟨e⟩ := Picard.nonempty_pullback_iso_pushforward (IsIso.inv_hom_id g) (IsIso.hom_inv_id g)
  have : (pushforward (inv g)).PreservesMonomorphisms :=
    Functor.preservesMonomorphisms_of_adjunction (pullbackPushforwardAdjunction (inv g))
  have := Functor.PreservesMonomorphisms.of_iso e.symm
  infer_instance

end FurtherNotions.Semistable

namespace AlgebraicGeometry.SchemeTorsor

open FurtherNotions.Semistable

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]

section Iso

variable {K : Type u} [Field K] {X Y : Over (Spec (CommRingCat.of k))} (p : Y ⟶ X) [IsIso p]
  {f : X.left ⟶ Spec (.of K)} [IsSmoothProjectiveCurve f] {g : Y.left ⟶ Spec (.of K)}
  [IsSmoothProjectiveCurve g] {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) X}
  (hp : ∀ (L : X.left.Modules) (d : ℤ), L.HasLineDegree f d →
    ((Scheme.Modules.pullback p.left).obj L).HasLineDegree g d)

include hp

/-- The inverse image of a semistable bundle along an isomorphism of curves that keeps degrees is
semistable. -/
theorem IsSemistable.pullback_of_isIso [IsAlgClosed k] [IsAlgClosed K] (h : P.IsSemistable f) :
    (P.pullback p).IsSemistable g := by
  refine ⟨h.1, fun H' _ _ _ π R q hπ hq hact d hd ↦ ?_⟩
  let n := Module.finrank k (HopfAlgebra.PointDerivation k H')
  have hR : Scheme.Modules.IsLocallyFreeOfRank n R.adjointBundle :=
    R.isTorsorAction.isLocallyFreeOfRank_associatedBundle _
  have hR₀ : Scheme.Modules.IsLocallyFreeOfRank n (R.pullback (inv p)).adjointBundle :=
    (R.pullback (inv p)).isTorsorAction.isLocallyFreeOfRank_associatedBundle _
  obtain ⟨d₀, hd₀⟩ := SatakeTheory.MainEquivalence.exists_hasLineDegree f
    (StatementNotions.isLocallyFreeOfRank_one hR₀.isInvertible_det)
  let c : (Scheme.Modules.pullback (inv p).left).obj R.adjointBundle ⟶
      (R.pullback (inv p)).adjointBundle := pullbackComparison (.ofPullback R (inv p)) _
  have : IsIso c := isIso_pullbackComparison _ _
  have := hR.isVectorBundle.isIso_detPullback (inv p).left n
  have hw : p.left ≫ (inv p).left = 𝟙 _ := congrArg (·.left) (IsIso.hom_inv_id p)
  have e := (Scheme.Modules.detIso (asIso c) n).symm ≪≫
    (asIso (Scheme.Modules.detPullback (inv p).left R.adjointBundle n)).symm
  have hd₁ := (hp _ d₀ hd₀).of_iso ((Scheme.Modules.pullback p.left).mapIso e ≪≫
    (Scheme.Modules.pullbackComp p.left (inv p).left).app _ ≪≫
      (Scheme.Modules.pullbackCongr hw).app _ ≪≫ (Scheme.Modules.pullbackId _).app _)
  rw [hd.eq hR.isInvertible_det hd₁]
  refine h.2 H' π (R.pullback (inv p)) (R.pullbackFst (inv p) ≫ q ≫ P.pullbackFst p) hπ ?_ ?_ d₀ hd₀
  · rw [Category.assoc, Category.assoc, P.pullbackFst_proj, reassoc_of% hq,
      pullbackFst_proj_assoc, IsIso.inv_hom_id, Category.comp_id]
  · rw [act_pullbackFst_assoc, reassoc_of% hact, P.act_pullbackFst, comp_lift_assoc,
      comp_lift_assoc]
    simp

/-- If the inverse image of a bundle along an isomorphism of curves that keeps degrees has a
semistable adjoint bundle, so has the bundle. -/
theorem HasSemistableAdjoint.of_pullback [Algebra.FiniteType k H]
    (h : (P.pullback p).HasSemistableAdjoint g) : P.HasSemistableAdjoint f := by
  refine ⟨h.1, fun F i r _ hF d hd ↦ ?_⟩
  have : IsIso p.left := inferInstanceAs (IsIso ((Over.forget _).map p))
  have := hF.isVectorBundle.isIso_detPullback p.left r
  let c : (Scheme.Modules.pullback p.left).obj P.adjointBundle ⟶ (P.pullback p).adjointBundle :=
    pullbackComparison (.ofPullback P p) _
  have : IsIso c := isIso_pullbackComparison _ _
  have := mono_pullback_map p.left i
  exact h.2 _ ((Scheme.Modules.pullback p.left).map i ≫ c) r (mono_comp _ _)
    (isLocallyFreeOfRank_pullback p.left hF) d
    ((hp _ d hd).of_iso (asIso (Scheme.Modules.detPullback p.left F r)))

end Iso

variable [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **Semistable bundles on a curve** under a connected group are those without subbundles of
positive degree in the adjoint bundle. -/
theorem isSemistable_hom_iff (P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) X) :
    P.IsSemistable X.hom ↔ P.HasSemistableAdjoint X.hom := by
  refine ⟨fun h ↦ ?_, (·.isSemistable)⟩
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  have : IsIso (fst X ((Spec (.of k)).asOver (Spec (.of k)))) :=
    BunG.IsRealisation.isIso_fst_point
  have : IsSmoothProjectiveCurve (snd X ((Spec (.of k)).asOver (Spec (.of k)))).left :=
    C.isSmoothProjectiveCurve_snd k
  have hp (L : X.left.Modules) (d : ℤ) (hL : L.HasLineDegree X.hom d) :
      ((Scheme.Modules.pullback (fst X ((Spec (.of k)).asOver (Spec (.of k)))).left).obj
        L).HasLineDegree (snd X ((Spec (.of k)).asOver (Spec (.of k)))).left d :=
    Picard.hasLineDegree_pullback_fst hL
  exact .of_pullback _ hp ⟨h.1, (forall_parabolic_nonpos_iff h.1 _).1 (h.pullback_of_isIso _ hp).2⟩

end AlgebraicGeometry.SchemeTorsor
