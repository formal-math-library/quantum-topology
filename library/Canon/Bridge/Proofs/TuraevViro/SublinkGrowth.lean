/-
The SO(3) state sums of a link exterior bound those of the exteriors of its sublinks.
-/
import Canon.Bridge.Proofs.Knot.Sphere
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.UnorientedExterior
import Canon.Bridge.Proofs.TuraevViro.CircleTubeValue
import Canon.Bridge.Proofs.TuraevViro.LinkExteriorStateSum
import Canon.Bridge.Proofs.TuraevViro.LinkExteriorValue
import Canon.Bridge.Proofs.TuraevViro.SublinkBracket
import Canon.Other.Proofs.Lemmas.Knot.BlackboardDiagram
import Canon.Other.Proofs.Lemmas.Manifold.OrientedSphereThree
import Canon.Other.Proofs.Lemmas.QuantumInvariant.WRTEmptyDiagram

/-!
# State sums of the exteriors of sublinks

The value of the SO(3) state sum of a link exterior is a sum of squares of coloured brackets, so
it is at least that of the exterior of any sublink.

## Main results

* `Knot.Tube.exists_invariantSO3_sublink_le`: the comparison with a sublink.
-/

noncomputable section

open Set Metric
open Canon (SphereThree)
open scoped Manifold ContDiff Real

namespace Knot.Tube

variable {n : ℕ}

open scoped Classical in
/-- A sublink is, up to relabelling, one in the order of the link. -/
theorem exists_orderEmb_reindex {m : ℕ} (f : Fin m ↪ Fin n) :
    ∃ (C : Finset (Fin n)) (hc : C.card = m) (σ : Equiv.Perm (Fin m)),
      ∀ j, f j = C.orderEmbOfFin hc (σ j) := by
  have hc : (Finset.univ.map f).card = m := by simp
  have hmem : ∀ j, ∃ i, (Finset.univ.map f).orderEmbOfFin hc i = f j := fun j => by
    have : f j ∈ Set.range ((Finset.univ.map f).orderEmbOfFin hc) := by
      simp [Finset.range_orderEmbOfFin]
    exact this
  choose g hg using hmem
  have hg' : Function.Injective g := fun a b h => f.injective (by rw [← hg, ← hg, h])
  exact ⟨_, hc, Equiv.ofBijective g (Finite.injective_iff_bijective.1 hg'), fun j => (hg j).symm⟩

open Canon (bracketEval) in
open scoped Classical in
/-- **The state sum of a link exterior bounds that of the exterior of a sublink.** At an odd level
both are sums of squares of absolute values of coloured brackets, those of the sublink among
those of the link. -/
theorem exists_invariantSO3_sublink_le
    {J : Link (𝓡 3) SphereThree n} {m : ℕ} (hm : 0 < m) (f : Fin m ↪ Fin n)
    {K₀ : Link (𝓡 3) SphereThree m}
    (hK : (J.sublink f).UnorientedEquivalent K₀) (T : Tube J)
    (G : TuraevViro.GluedTetrahedra ↥T.exterior) (T₀ : Tube K₀)
    (G₀ : TuraevViro.GluedTetrahedra ↥T₀.exterior) {r : ℕ} (hodd : Odd r) (hr : 3 ≤ r) {A : ℂˣ}
    (hA : (A : ℂ) = Complex.exp (π * Complex.I / r)) :
    ∃ x y : ℝ, G.invariantSO3 r A = x ∧ G₀.invariantSO3 r A = y ∧ 0 ≤ y ∧ y ≤ x := by
  obtain ⟨C, hc, σ, hσ⟩ := exists_orderEmb_reindex f
  subst hc
  set e : Fin C.card ↪ Fin n := (C.orderEmbOfFin rfl).toEmbedding
  have hJe : (J.sublink f) = (J.sublink e).reindex σ := Link.ext fun j t => by
    show J (f j) t = J (e (σ j)) t
    rw [hσ]; rfl
  have hK' : (J.sublink e).UnorientedEquivalent K₀ :=
    ((Link.Equivalent.unorientedEquivalent ⟨σ, by rw [hJe]; exact Link.IsotopicB.refl _⟩ :
      (J.sublink e).UnorientedEquivalent (J.sublink f))).trans hK
  obtain ⟨k, hk⟩ := Link.exists_isotopic_toSphere J
  obtain ⟨v, hv, -⟩ :=
    Canon.SpatialFramedLink.exists_framingNumber_eq_apply k.toPeriodOne fun _ => 0
  let F : Canon.SpatialFramedLink := ⟨k.toPeriodOne, v, hv⟩
  have hn : 0 < n := Fin.pos (f ⟨0, hm⟩)
  obtain ⟨t, ht, hcore, hval⟩ := F.exists_tubes_so3TuraevViroSum_eq hn
  obtain ⟨t', ht', hcore', hval'⟩ := (F.restrictTo C).exists_tubes_so3TuraevViroSum_eq hm
  obtain ⟨D, hD⟩ := F.exists_representsFramed
  obtain ⟨D', hD'⟩ := (F.restrictTo C).exists_representsFramed
  have hq : ((A ^ 2 : ℂˣ) : ℂ) = Complex.exp (2 * π * Complex.I / r) := by
    rw [Units.val_pow_eq_pow_val, hA, ← Complex.exp_nat_mul]
    ring_nf
  have hη : Canon.LinkDiagram.so3Eta r A =
      ((2 * Real.sin (2 * Real.pi / r) / Real.sqrt r : ℝ) : ℂ) :=
    Canon.LinkDiagram.so3Eta_of_eq_exp hA
  set η : ℝ := 2 * Real.sin (2 * Real.pi / r) / Real.sqrt r
  obtain ⟨Te⟩ := Tube.nonempty_sphere (J.sublink e)
  obtain ⟨g⟩ := nonempty_homeomorph_exterior_of_unorientedEquivalent hK'.symm T₀ Te
  refine ⟨η ^ 2 * ∑ c : D.Component → Fin ((r - 1) / 2),
      ‖bracketEval A (D.coloredBracket fun i => (c i : ℤ))‖ ^ 2,
    η ^ 2 * ∑ c : D'.Component → Fin ((r - 1) / 2),
      ‖bracketEval A (D'.coloredBracket fun i => (c i : ℤ))‖ ^ 2, ?_, ?_,
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _), ?_⟩
  · refine invariantSO3_eq_of_circleTubes hk rfl T ht hcore (by omega) (fun G' => ?_) G
    rw [hval r hodd hr _ A hq hA D hD G', hη]
    push_cast
    ring
  · have h := invariantSO3_eq_of_circleTubes (J := J.sublink e) (k := k.sublink e)
      (by rw [Link.toSphere_sublink]; exact hk.sublink e) (F := F.restrictTo C) rfl Te ht' hcore'
      (r := r) (by omega) (A := A) (fun G' => hval' r hodd hr _ A hq hA D' hD' G')
      (G₀.mapHomeo g)
    refine h.trans ?_
    rw [hη]
    push_cast
    ring
  · have : NeZero ((r - 1) / 2) := ⟨by omega⟩
    exact mul_le_mul_of_nonneg_left
      (Canon.LinkDiagram.sum_sq_norm_coloredBracket_restrictTo_le hD hD' A ((r - 1) / 2))
      (sq_nonneg _)

end Knot.Tube

end
