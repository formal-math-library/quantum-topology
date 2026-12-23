/-
Framed links of placed cores with placed constant fields.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.CarriedCores
import Canon.Lemmas.FloerApplications.HaydenSundberg.SelfLinking

/-!
# Placed framed cores

Cores in the region of a sheet model with constant fields nowhere tangent to them become, under a
placement, a framed link whose field is the derivative of the placement on the constant fields.
Its linking with its push-offs is the linking of each placed core with its placed parallel.

## Main results

* `FarFloer.HaydenSundberg.IsSheetPlacement.exists_placedFraming`.
-/

open Set Function
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {S : SheetData} {ι ι' : E3 → E3} {n : ℕ}

/-- **A placed framed link**: cores with constant fields whose ribbons lie in the region become
framed, and for every small `ε` the linking with the push-off is that with the placed parallel. -/
theorem IsSheetPlacement.exists_placedFraming (H : S.IsGood) (P : IsSheetPlacement S ι ι')
    {K : Fin n → ℝ → E3} {ν : Fin n → E3} (hK : ∀ i, ContDiff ℝ ∞ (K i))
    (hKp : ∀ i, Periodic (K i) (2 * Real.pi)) (hKd : ∀ i t, deriv (K i) t ≠ 0)
    (hnt : ∀ i t (a : ℝ), ν i ≠ a • deriv (K i) t)
    (hregion : ∀ i t (s : ℝ), |s| < 2 → K i t + s • ν i ∈ S.modelRegion)
    (hribbon : ∀ i j t (s : ℝ) t' (s' : ℝ), |s| ≤ 1 → |s'| ≤ 1 →
      K i t + s • ν i = K j t' + s' • ν j →
        i = j ∧ s = s' ∧ ∃ k : ℤ, t - t' = k * (2 * Real.pi)) :
    ∃ L : Knot.FramedLink E3 n, (∀ i t, L.toFun i t = ι (K i t)) ∧
      (∀ i t, L.framing i t = fderiv ℝ ι (K i t) (ν i)) ∧
      ∀ i, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
        Knot.linkingIntegral (L.toFun i) (L.pushoff i ε) =
          Knot.linkingIntegral (L.toFun i) fun t => ι (K i t + ν i) := by
  have hK0 : ∀ i t, K i t ∈ S.modelRegion := fun i t => by simpa using hregion i t 0 (by simp)
  have hinj : ∀ {x y}, x ∈ S.modelRegion → y ∈ S.modelRegion → ι x = ι y → x = y :=
    fun {x y} hx hy e => by rw [← (P.map x hx).1, e, (P.map y hy).1]
  have hd : ∀ i t, HasDerivAt (fun u => ι (K i u))
      (fderiv ℝ ι (K i t) (deriv (K i) t)) t := fun i t =>
    ((P.map _ (hK0 i t)).2.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      ((hK i).differentiable (by simp) t).hasDerivAt
  let L : Knot.FramedLink E3 n := Knot.FramedLink.ofContDiff (fun i t => ι (K i t))
    (fun i t => fderiv ℝ ι (K i t) (ν i))
    (fun i => contDiff_iff_contDiffAt.2 fun t =>
      (P.map _ (hK0 i t)).2.comp t (hK i).contDiffAt)
    (fun i t => congrArg ι (hKp i t))
    (fun i t h => hKd i t (by
      rw [(hd i t).deriv] at h
      rw [← P.fderiv_comp H (hK0 i t) (deriv (K i) t), h, map_zero]))
    (fun i j s t h => by
      obtain ⟨a, -, b⟩ := hribbon i j s 0 t 0 (by simp) (by simp)
        (by simpa using hinj (hK0 i s) (hK0 j t) h)
      exact ⟨a, b⟩)
    (fun i => contDiff_iff_contDiffAt.2 fun t =>
      ((((P.map _ (hK0 i t)).2.fderiv_right (le_of_eq rfl)).comp t (hK i).contDiffAt).clm_apply
        contDiffAt_const))
    (fun i t => by simp only [hKp i t])
    (fun i t a h => hnt i t a (by
      rw [(hd i t).deriv, ← map_smul] at h
      rw [← P.fderiv_comp H (hK0 i t) (ν i), h, P.fderiv_comp H (hK0 i t)]))
  refine ⟨L, fun i t => rfl, fun i t => rfl, fun i => ?_⟩
  obtain ⟨ε₀, hε₀, h⟩ := exists_pos_forall_linkingIntegral_pushoff_eq L i
    (isOpen_Ioo (a := (-2 : ℝ)) (b := 2)) one_pos
    (Icc_subset_Ioo (by norm_num) (by norm_num)) (c := fun a t => ι (K i t + a • ν i))
    (fun p hp => ((((P.map _ (hregion i p.2 p.1 (abs_lt.2 hp.1))).2.of_le
      ENat.LEInfty.out).comp p (((hK i).comp contDiff_snd).add
        (contDiff_fst.smul contDiff_const) |>.of_le ENat.LEInfty.out).contDiffAt)).contDiffWithinAt)
    (fun a _ t => by simp only [hKp i t]) (fun t => by
      show ι (K i t + (0 : ℝ) • ν i) = ι (K i t)
      rw [zero_smul, add_zero])
    (fun t => by
      have hs : HasDerivAt (fun a : ℝ => K i t + a • ν i) (ν i) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (ν i)).const_add (K i t)
      exact HasFDerivAt.comp_hasDerivAt_of_eq (y := K i t) 0
        ((P.map _ (hK0 i t)).2.differentiableAt (by simp)).hasFDerivAt hs (by simp))
    (fun a ha s t e => by
      have hmem := hregion i t a (by rw [abs_of_pos ha.1]; linarith [ha.2])
      obtain ⟨-, h0, -⟩ := hribbon i i s 0 t a (by simp) (by rw [abs_of_pos ha.1]; exact ha.2)
        (by simpa using hinj (hK0 i s) hmem e)
      exact ha.1.ne h0)
  exact ⟨ε₀, hε₀, fun ε a b => by simpa using h ε a b⟩

end FarFloer.HaydenSundberg

end
