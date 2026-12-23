/-
In a pointed diagram the domain of a class determines it, outside genus two with one basepoint.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DivisorAvoid
import Canon.Lemmas.FloerAnalysis.CLS.DomainDetermines.EqualClasses
import Canon.Lemmas.FloerAnalysis.CLS.DomainDetermines.OffPoint
import Canon.Lemmas.FloerAnalysis.CLS.DomainDetermines.PuncturedDisk
import Canon.Lemmas.FloerAnalysis.CLS.DomainDetermines.SphereCase
import Canon.Lemmas.FloerAnalysis.CLS.DomainDetermines.TorusDisk
import Canon.Lemmas.FloerAnalysis.NICE.PuncturedSym

/-!
# The domain determines the class

For a pointed diagram of genus `g` with `k` basepoints other than `(g, k) = (2, 1)`, two classes
of Whitney disks with the same ends and the same domain are equal.  Indeed a disk with constant
boundary that winds about no point is pushed off the divisor of a point off the curves, and the
symmetric product of the punctured surface has no second homotopy; on a torus with one curve in
each family the disk lifts to the plane.

## Main results

* `FloerAnalysis.DomainDetermines.homotopicRel_const_of_hasWindingAt_zero`: the disks contract.
* `FloerAnalysis.PointedDiagram.eq_of_isDomain`: the domain determines the class.
-/

open Set Metric HeegaardFloer

noncomputable section

namespace FloerAnalysis

namespace DomainDetermines

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [ConnectedSpace S] {d : ℕ}

/-- A disk with constant boundary off the divisor of `w` that winds zero times about it contracts
relative to the boundary, when the symmetric product of the surface without `w` has no second
homotopy. -/
theorem homotopicRel_const_of_hasWindingAt_zero {g : ℕ} (hS : Surface.IsOfType S g 0 0)
    (hd : 2 ≤ d ∨ (d = 1 ∧ g = 0)) (h : 3 ≤ d ∨ 2 * g ≤ d) {x : SymmetricProductSpace S d}
    {w : S} (hwx : w ∉ SymmetricProductSpace.points x)
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))
    (hu : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → u z = x) (h0 : HasWindingAt w u 0) :
    u.HomotopicRel (ContinuousMap.const _ x) {z | ‖(z : ℂ)‖ = 1} := by
  have hoff : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → w ∉ SymmetricProductSpace.points (u z) :=
    fun z hz => by rw [hu z hz]; exact hwx
  obtain ⟨v, hv, hvw⟩ : ∃ v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d),
      u.HomotopicRel v {z | ‖(z : ℂ)‖ = 1} ∧ ∀ z, w ∉ SymmetricProductSpace.points (v z) := by
    rcases hd with hd | ⟨hd, hg⟩
    · exact exists_homotopicRel_avoid hd hoff h0
    · subst hg
      exact exists_homotopicRel_avoid_of_canPush
        (fun ρ _ hρ a b γ ha hb hγ => exists_homotopy_into_tube_sphere hS hd hρ γ ha hb hγ)
        hoff h0
  have hd0 : 0 < d := by omega
  exact hv.trans (homotopicRel_const_of_avoiding w
    (fun f => nullhomotopic_punctured_sym hS w hd0 h f) v hvw fun z hz =>
      (hv.some.fst_eq_snd hz).symm.trans (hu z hz))

end DomainDetermines

open DomainDetermines in
/-- **The domain determines the class**: outside genus two with one basepoint, two classes of a
pointed diagram with the same ends and the same domain are equal. -/
theorem PointedDiagram.eq_of_isDomain (D : PointedDiagram) (hgk : ¬ (D.genus = 2 ∧ D.k = 1))
    {x y : D.Generator}
    {φ ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    {f : D.Surface → ℤ} (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    (hg : IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f) : φ = ψ := by
  have hk := one_le_k D
  have hdk := D.d_add_one
  have hd0 := D.d_pos
  refine DomainDetermines.eq_of_isDomain D.isCurveFamily_lower D.isCurveFamily_upper D.crosses x.2
    (fun v hv hwind => ?_) y.2 hf hg fun _ _ => rfl
  obtain ⟨w, hwa, hwb⟩ := exists_mem_offCurves D.isCurveFamily_lower D.isCurveFamily_upper
    D.crosses ⟨0, hd0⟩
  by_cases h1 : D.genus = 1 ∧ D.d = 1
  · exact homotopicRel_const_of_genus_one (h1.1 ▸ D.isOfType) h1.2 v hv
  · refine homotopicRel_const_of_hasWindingAt_zero D.isOfType (by omega) (by omega)
      (w := w) ?_ v hv (hwind w hwa hwb)
    obtain ⟨p, hp, hpx⟩ := x.2.1
    rw [← hpx, SymmetricProductSpace.mem_points_mk]
    rintro ⟨j, hj⟩
    exact hwa j (hj ▸ hp j)

end FloerAnalysis
