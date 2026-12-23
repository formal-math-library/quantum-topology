import Canon.CobordismSingularities.Collar.Proofs.Double
import Canon.CobordismSingularities.Collar.Proofs.Phi
import Canon.CobordismSingularities.Collar.Proofs.ProductStrata

/-!
# The products with a link are bordisms of the datum

For every label `x` of the greatest codimension of a singularity datum, the products of framed
bordisms with free boundary and exact collar with the link at `x` are bordisms of the datum, and
those of framed bordisms are bordisms of the shorter datum.

## Main results

* `CobordismSingularities.Collar.isProductLabel`: every label is a product label.
-/

open CategoryTheory Bundle HigherBord
open CobordismProgram.Fold (FrGraph)
open CobordismSingularities.Test (IsCollared)

noncomputable section

namespace CobordismSingularities.Collar

variable {n k m l : ℕ} {K : Fin n → ℕ} (X : SingularityDatum n (k + 1))
  (x : X.Label (Fin.last (k + 1)))

/-- The products of bordisms with free boundary and exact collars are bordisms of the datum. -/
theorem isTuple_phiGraphs (p : StableFrBdryTuple (n - (k + 1)) n m K l)
    (hc : ∀ β, IsCollared p.1.1.1 (p.1.1.2 β)) :
    X.toShape.IsTuple p.1.1.1 fun j β => phiGraphs X x (p.1.1.2 β) j := by
  have hx := X.isLink (Fin.last k) x
  have hn := X.length_le
  obtain ⟨r, D, hdisj, hD⟩ := exists_doubles p hc
  have hbox : ∀ β, p.1.1.2 β ⊆ {z | z.1.1.2 ∈ boxFamily p.1.1.1} := fun β z hz => by
    obtain ⟨hI, -, Φ, -, -, hG⟩ := hD β
    rw [hG] at hz
    obtain ⟨q, rfl⟩ := hz
    exact hI ▸ (D β).subset_box q.1.1 q.2.1.1
  refine ⟨fun j => ?_, ⟨fun j β z hz q hq => ?_, fun i j β => ?_⟩, X.isLink, hn⟩
  · induction j using Fin.lastCases with
    | last =>
      simp only [phiGraphs_last, Fin.val_last, Nat.sub_self]
      exact isStratum_wallPart x (k + 1) (wallCoord_injective k) p
    | cast j =>
      simp only [phiGraphs_castSucc]
      have hj := j.isLt
      have e : k + 1 - (j.castSucc : ℕ) = 1 + (k - (j : ℕ)) := by
        simp only [Fin.val_castSucc]; omega
      rw [e]
      exact isStratum_linkProduct (X := X.toShape) hx j (by omega) D hdisj hD
        (wallCoord_injective k) (linkCoord_injective k.le_succ) (disjoint_range_wallCoord k)
        (fun q hq => by rw [Nat.lt_one_iff.1 hq]; rfl)
        fun q hq => by rw [linkCoord_of_lt hq]; omega
  · induction j using Fin.lastCases with
    | last =>
      change z ∈ phiGraphs X x (p.1.1.2 β) (Fin.last (k + 1)) at hz
      rw [phiGraphs_last] at hz
      exact wallPart_eq_zero_of_notMem_stratumCoords (X := X.toShape) (x := x)
        (wallCoord_injective k) (wallCoord_succ_mem_stratumCoords le_rfl) hz hq
    | cast j =>
      change z ∈ phiGraphs X x (p.1.1.2 β) j.castSucc at hz
      rw [phiGraphs_castSucc] at hz
      exact eq_zero_of_notMem_stratumCoords (X := X.toShape) hx k.le_succ j
        (wallCoord_mem_stratumCoords (Nat.le_of_lt_succ j.isLt)) hz hq
  · induction i using Fin.lastCases with
    | last =>
      obtain ⟨ε, hεc, hεp, hε⟩ := hc β
      refine ⟨ε, hεc, hεp, fun z hz => ?_⟩
      show z ∈ phiGraphs X x (p.1.1.2 β) (Fin.castSucc (j.castLE le_rfl)) ↔
        z ∈ X.toShape.coneGraph (Fin.last k) j (phiGraphs X x (p.1.1.2 β) (Fin.last (k + 1)))
      rw [phiGraphs_castSucc, phiGraphs_last]
      exact mem_linkProduct_iff_coneGraph_top X.toShape x (wallCoord_injective k) rfl
        (Set.disjoint_left.1 (disjoint_range_wallCoord k) (Set.mem_range_self 0)) (hbox β) hεp hε
        _ hz
    | cast i =>
      obtain ⟨ε, hε0, hε⟩ := exists_width_linkProduct (X := X.toShape) hx k.le_succ
        (disjoint_range_wallCoord k) i j
      refine ⟨fun _ => ε, continuousOn_const, fun _ _ => hε0, fun z hz => ?_⟩
      show z ∈ phiGraphs X x (p.1.1.2 β)
          (Fin.castSucc (j.castLE (Nat.succ_le_succ i.isLt.le))) ↔
        z ∈ X.toShape.coneGraph i.castSucc j (phiGraphs X x (p.1.1.2 β) i.succ.castSucc)
      rw [phiGraphs_castSucc, phiGraphs_castSucc]
      exact hε _ z hz

/-- The products of framed bordisms are bordisms of the shorter datum. -/
theorem isTuple_phiBelowGraphs
    (p : StableStrTuple (EuclideanSpace ℝ (Fin (n - (k + 1) + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n - (k + 1) + 1))))
      (n - (k + 1) + 1) n m K l) :
    X.below.toShape.IsTuple p.1.1 fun j β => phiBelowGraphs X x (p.1.2 β) j := by
  have hx := X.isLink (Fin.last k) x
  have hn := X.length_le
  obtain ⟨⟨r, hr⟩, hdisj⟩ := p.2
  choose σ hI hG using hr
  have hdisj' : Pairwise (Function.onFun Disjoint fun β => (σ β).M) := fun β β' hne => by
    refine Disjoint.of_image (f := Total.toInf) ?_
    rw [← (σ β).image_graphInf, ← (σ β').image_graphInf, hG, hG]
    exact hdisj hne
  refine ⟨fun j => ?_, ⟨fun j β z hz q hq => ?_, fun i j β => ?_⟩, X.below.isLink,
    X.below.length_le⟩
  · have hj := j.isLt
    rw [show k - (j : ℕ) = 0 + (k - (j : ℕ)) from (Nat.zero_add _).symm]
    exact isStratum_linkProduct (X := X.toShape) hx j (by omega)
      (fun β => (σ β).toPBordSimplex) hdisj'
      (fun β => ⟨hI β, fun _ _ p hp => absurd hp (Nat.not_lt_zero _),
        hG β ▸ isFramedPart_zero (σ β)⟩)
      (bodyCoord_injective k) (linkCoord_injective le_rfl) (disjoint_range_bodyCoord k)
      (fun q hq => absurd hq (Nat.not_lt_zero _))
      fun q hq => by rw [linkCoord_self_of_lt hq, Nat.zero_add]
  · exact eq_zero_of_notMem_stratumCoords (X := X.toShape) hx le_rfl j
      (bodyCoord_mem_stratumCoords ((Nat.le_of_lt_succ j.isLt).trans k.le_succ)) hz hq
  · obtain ⟨ε, hε0, hε⟩ := exists_width_linkProduct (X := X.toShape) hx le_rfl
      (disjoint_range_bodyCoord k) i j
    exact ⟨fun _ => ε, continuousOn_const, fun _ _ => hε0, fun z hz => hε _ z hz⟩

/-- At every label of the greatest codimension the products with the link are bordisms. -/
theorem isProductLabel : IsProductLabel X x where
  isTuple := isTuple_phiGraphs X x
  isTuple_below := isTuple_phiBelowGraphs X x

end CobordismSingularities.Collar
