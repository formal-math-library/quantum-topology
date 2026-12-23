/-
The colour `r - 1` is null in the state space of standard handlebodies.
-/
import Canon.Bridge.Proofs.Export.Invariant.ColourNullCurve
import Canon.Export.TQFT.StandardStateSpace
import Canon.Lemmas.Skein.Cable
import Canon.Lemmas.Skein.CableBands
import Canon.Lemmas.Skein.Embedding

/-!
# The colour `r - 1` in the state space of standard handlebodies

A threading of bands of the handlebodies pairs with a link outside as the threading of the bands
of both in space, the outer ones once.  With `S_{r-1}` on a band this is zero.

## Main results

* `Export.unionRight_threadFamily`: the union of a threading with a link outside.
* `Export.threadFamily_mem_radical_of_orderOf`: over a field the threading is in the radical.
-/

open Set Function Polynomial
open scoped Manifold ContDiff

noncomputable section

namespace Export

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {o : Manifold.Orientation I M} {R : Type*} [CommRing R] [Nontrivial R] {A : Rˣ}

/-- The union of a threading with a framed link outside an embedding is the threading of the
bands of both, the outer ones once. -/
theorem unionRight_threadFamily {n m : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : Skein.IsBandFamily I b)
    (P : Fin n → R[X]) {j : M → EuclideanSpace ℝ (Fin 3)} (hj : ContMDiff I (𝓡 3) ∞ j)
    (hji : Injective j) (ho : o.Preserves (Manifold.Orientation.euclidean 3) j)
    {V : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hV : Disjoint (range j) (V : Set (EuclideanSpace ℝ (Fin 3))))
    {c : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hc : Skein.IsBandFamily (𝓡 3) c)
    (hVc : (V : Set (EuclideanSpace ℝ (Fin 3))) = Skein.bandSet c) :
    Skein.SkeinModule.unionRight o (Manifold.Orientation.euclidean 3) R A j V
        (Skein.threadFamily o A P b) =
      Skein.threadFamily (Manifold.Orientation.euclidean 3) A (Fin.append P fun _ => X)
        (Fin.append (fun i p => j (b i p)) c) := by
  have hB := (hb.comp_append hj hji ho hc (hVc ▸ hV)).1
  simp only [Skein.threadFamily, map_sum, map_smul]
  refine Finset.sum_bij (fun k _ => Fin.append k fun _ => 1)
    (fun k hk => ?_) (fun k _ k' _ h => ?_) (fun κ hκ => ?_) fun k _ => ?_
  · refine Fintype.mem_piFinset.2 fun i => ?_
    induction i using Fin.addCases with
    | left i => simpa using Fintype.mem_piFinset.1 hk i
    | right i => simp [support_X]
  · funext i; simpa using congrFun h (Fin.castAdd m i)
  · rw [Fintype.mem_piFinset] at hκ
    refine ⟨fun i => κ (Fin.castAdd m i), Fintype.mem_piFinset.2 fun i => ?_, funext fun i => ?_⟩
    · simpa using hκ (Fin.castAdd m i)
    · induction i using Fin.addCases with
      | left i => simp
      | right i =>
        have h := hκ (Fin.natAdd n i)
        rw [Fin.append_right, support_X, Finset.mem_singleton] at h
        rw [Fin.append_right, h]
  · congr 1
    · rw [Fin.prod_univ_add]
      simp
    refine Skein.SkeinModule.unionRight_mk_of_coe_eq hj hji ho hV ?_
    rw [Skein.coe_cable_eq_bandSet_cableBands hB, Skein.coe_cable_eq_bandSet_cableBands hb,
      Skein.bandSet_cableBands_append]
    rw [funext fun i => Fin.append_left k (fun _ : Fin m => 1) i,
      funext fun i => Fin.append_right k (fun _ : Fin m => 1) i]
    rw [Skein.bandSet_cableBands_comp j b, ← Skein.coe_cable_eq_bandSet_cableBands hc fun _ => 1,
      Skein.coe_cable_one hc, hVc]

/-- Over a field in which `r ≠ 0`, with `A⁴` of order `r ≥ 2`, bands of standard handlebodies
threaded by `S_{r-1}` along one of them are in the radical. -/
theorem threadFamily_mem_radical_of_orderOf {genera : List ℕ} {K : Type*} [Field K] {A : Kˣ}
    {r : ℕ} (hr : 2 ≤ r) (hA : orderOf (A ^ 4) = r) (hrK : (r : K) ≠ 0)
    {n : ℕ} {b : Fin n → ℝ × ℝ → standardHandlebodies genera}
    (hb : Skein.IsBandFamily (𝓡 3) b) (P : Fin n → K[X]) (i : Fin n)
    (hP : P i = Chebyshev.S K ((r : ℤ) - 1)) :
    Skein.threadFamily (standardHandlebodiesOrientation genera) A P b ∈
      StandardStateSpace.radical genera K A := by
  simp only [StandardStateSpace.radical, Submodule.mem_iInf, LinearMap.mem_ker,
    StandardStateSpace.pairing_eq_unionRight]
  intro V hV
  obtain ⟨m, c, hc, hVc⟩ := V.exists_bands
  have hV' : Disjoint (range (Subtype.val : standardHandlebodies genera → _))
      (V : Set (EuclideanSpace ℝ (Fin 3))) := by rwa [Subtype.range_coe_subtype]
  rw [unionRight_threadFamily (o := standardHandlebodiesOrientation genera) hb P contMDiff_subtype_val Subtype.val_injective
    (Manifold.Orientation.restrictOpens_preserves _ _) hV' hc hVc]
  refine threadFamily_colour_eq_zero (fun x hx => ?_) (r := r) (by omega)
    (by rw [pow_mul, ← hA, pow_orderOf_eq_one]) (fun x hx => (mul_eq_zero.1 hx).resolve_left hrK)
    (hb.comp_append (o := standardHandlebodiesOrientation genera) contMDiff_subtype_val
      Subtype.val_injective
      (Manifold.Orientation.restrictOpens_preserves _ _) hc (hVc ▸ hV')).1 _ (Fin.castAdd m i)
    (by rw [Fin.append_left, hP])
  refine (mul_eq_zero.1 hx).resolve_left fun h => ?_
  rw [sub_eq_zero, Units.val_inj] at h
  have h4 : A ^ 4 = 1 := by
    calc A ^ 4 = A ^ (2 : ℤ) * A ^ (2 : ℤ) := by rw [← zpow_add]; rfl
      _ = 1 := by nth_rw 1 [h]; rw [← zpow_add]; simp
  rw [h4, orderOf_one] at hA
  omega

end Export

end
