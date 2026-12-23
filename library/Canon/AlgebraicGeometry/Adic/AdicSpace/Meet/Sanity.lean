import Canon.AlgebraicGeometry.Adic.AdicSpace.Meet
import Canon.Models.SheafyHuberPairs

noncomputable section

namespace SpaAdicSpaceChecks

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry SheafyHuberPairs

universe u

variable {A : Type u} [CommRing A] [TopologicalSpace A]

/-- ROW (d): `¬ |1(x)| ≤ |0(x)|` on the stalk (H12), for every Huber pair. -/
theorem row_d_not_one_zero (P : HuberPair A) (x : Spa P) : ¬ StalkValuation.stalkRel x 1 0 :=
  ((StalkValuation.road P).axioms x).not_one_zero

/-- ROW (d): `|0(x)| ≤ |1(x)|` on the stalk (H12), for every Huber pair. -/
theorem row_d_zero_one (P : HuberPair A) (x : Spa P) : StalkValuation.stalkRel x 0 1 :=
  (((StalkValuation.road P).axioms x).total 0 1).resolve_right (row_d_not_one_zero P x)

theorem killer_not_one_zero : ∀ x : Spa huberPair₂, ¬ StalkValuation.stalkRel x 1 0 :=
  row_d_not_one_zero huberPair₂

theorem killer_not_one_two :
    ¬ StalkValuation.stalkRel padicPoint (StalkValuation.germ ⊤ padicPoint trivial 1)
      (StalkValuation.germ ⊤ padicPoint trivial 2) := by
  have hxp := StalkValuation.mem_rationalOpen_top padicPoint
  have hs := StalkValuation.H_isUnit_s_holds padicPoint StalkValuation.topPresentation hxp
  have hψ := StalkValuation.H_psi_continuous_holds padicPoint StalkValuation.topPresentation hxp hs
  rw [(StalkValuation.road huberPair₂).stalkRel_iff padicPoint ⊤ trivial 1 2
    StalkValuation.topPresentation (fun _ _ => trivial) hxp hs hψ]
  change ¬ StalkValuation.vK padicPoint (StalkValuation.psiHat padicPoint _ hs hψ 1) ≤
    StalkValuation.vK padicPoint (StalkValuation.psiHat padicPoint _ hs hψ 2)
  rw [map_one, map_ofNat, ← map_one (StalkValuation.toK padicPoint),
    ← map_ofNat (StalkValuation.toK padicPoint) 2, StalkValuation.vK_toK_le_iff, vle_iff₂, norm_one,
    norm_two]
  norm_num

end SpaAdicSpaceChecks

