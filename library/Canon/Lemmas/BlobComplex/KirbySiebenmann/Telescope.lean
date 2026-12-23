/-
The coverings of a homeomorphism of a disc times a torus are joined to the identity.
-/
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Stretching
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Unwinding

/-!
# The coverings are joined to the identity

A piecewise-linear homeomorphism of `[0, 1]^j × T^q` that fixes the boundary need not be joined to
the identity by a continuous path of such homeomorphisms, but its lifts to the coverings of the torus
of degree `2^(pq)` are, for all large `p`.

The proof is by induction on `q`.  A homeomorphism with a small displacement is joined to one that
agrees with the lift to a double cover over a neighbourhood of a point of the circle, and what is
left over belongs to `[0, 1]^(j+1) × T^(q-1)`.

## Main results

* `KirbySiebenmann.exists_isJoined_one`
-/

open Function Set Topology unitInterval

namespace KirbySiebenmann

variable {ι : Type*} [DecidableEq ι] {S : Set ι} {i : ι} {f : (ι → ℝ) ≃ₜ (ι → ℝ)}

theorem toCover_wind (hf : ∀ y, y i ∉ Ioo (0 : ℝ) 1 → f y = y) {c : ι → ℝˣ} (hc : c i = 1)
    (x : ι → ℝ) : toCover c (wind i f hf) x = windMap i (toCover c f) x := by
  have e : update (stretch c x) i (Int.fract (stretch c x i)) =
      stretch c (update x i (Int.fract (x i))) := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp [hc]
    · simp [hj]
  refine (toCover_apply _ _ _).trans ?_
  show stretch c⁻¹ (windMap i f _) = _
  simp only [windMap, e, toCover_apply]
  ext j
  have := (c j).ne_zero
  simp [mul_add, mul_sub]

variable [Finite ι]

/-- A path can be wound up. -/
theorem IsJoined.of_windMap (hi : i ∈ S) (h : IsJoined (S \ {i}) f 1)
    {g : (ι → ℝ) ≃ₜ (ι → ℝ)} (hg : ∀ x, g x = windMap i f x) : IsJoined S g 1 := by
  obtain ⟨F, hF, hS, h0, h1⟩ := isJoined_iff.1 h
  have hF' (t : I) (y : ι → ℝ) (hy : y i ∉ Ioo (0 : ℝ) 1) : F t y = y := by
    obtain ⟨e, he, h⟩ := hS t
    rw [← h, he.2.2 y i (fun h => h.2 rfl) hy]
  refine isJoined_iff.2 ⟨fun t => windMap i (F t), continuous_windMap hF hF', fun t => ?_,
    fun x => ?_, fun x => ?_⟩
  · obtain ⟨e, he, h⟩ := hS t
    exact ⟨_, wind_mem he hi, fun x => congrArg (windMap i · x) (funext h)⟩
  · exact (congrArg (windMap i · x) (funext h0)).trans (hg x).symm
  · exact (congrArg (windMap i · x) (funext h1)).trans (by simp [windMap])

/-- A homeomorphism that is wound up has coverings joined to the identity, if this is known for one
circle direction less. -/
theorem exists_isJoined_one_of_windMap (hi : i ∈ S)
    (h : ∀ e ∈ torusGroup (S \ {i}), ∃ p₀, ∀ p ≥ p₀, IsJoined (S \ {i}) (toCover (twice ^ p) e) 1)
    (hf : f ∈ torusGroup S) (h1 : ∀ (x : ι → ℝ) (n : ℤ), |x i - n| ≤ 1 / 10 → f x = x)
    (h2 : ∀ x, |f x i - x i| < 1 / 10) :
    ∃ p₀, ∀ p ≥ p₀, IsJoined S (toCover (twice ^ p) f) 1 := by
  obtain ⟨e, he, rfl⟩ := exists_wind_eq hi hf h1 h2
  obtain ⟨p₀, hp⟩ := h e he
  refine ⟨p₀, fun p hp' => ?_⟩
  let a : ι → ℝˣ := Pi.mulSingle i (twice i ^ p)
  let b : ι → ℝˣ := update (twice ^ p) i 1
  have hab : twice ^ p = b * a := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp [a, b]
    · simp [a, b, hj]
  have hb : IsCovering (S \ {i}) b := isCovering_of_natCast (fun j => by
    by_cases hj : j = i
    · exact ⟨1, by simp [b, hj]⟩
    · exact ⟨2 ^ p, by simp [b, hj, twice]⟩) _
  have h3 : IsJoined (S \ {i}) (toCover b e) 1 :=
    (isJoined_toCover (toCover_mem hb he) (c := a) (fun j hj => Pi.mulSingle_eq_of_ne hj.2 _)
      (isCovering_mulSingle _ i p).2).trans (by rw [← toCover_mul_left, ← hab]; exact hp p hp')
  rw [hab, toCover_mul_left, ← toCover_one a]
  exact (h3.of_windMap hi (toCover_wind _ (update_self _ _ _))).cover (isCovering_mulSingle S i p)

omit [DecidableEq ι] in
/-- The displacement of the coverings is small. -/
theorem exists_forall_abs_sub_le (hf : f ∈ torusGroup S) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℕ, ∀ x i, |toCover (twice ^ q) f x i - x i| ≤ ε := by
  cases nonempty_fintype ι
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (isBounded_range_sub (T := Unit)
    (F := fun _ => f) (f.continuous.comp continuous_snd) fun _ => ⟨f, hf, fun _ => rfl⟩)
  obtain ⟨q, hq⟩ := pow_unbounded_of_one_lt (C / ε) one_lt_two
  refine ⟨q, fun x i => ?_⟩
  have h := (norm_le_pi_norm _ i).trans (hC _ ⟨((), (2 : ℝ) ^ q • x), rfl⟩)
  have h2 : (0 : ℝ) < 2 ^ q := by positivity
  have e : toCover (twice ^ q) f x i - x i =
      ((2 : ℝ) ^ q)⁻¹ * (f ((2 : ℝ) ^ q • x) - (2 : ℝ) ^ q • x) i := by
    rw [toCover_apply, stretch_twice_pow, stretch_twice_pow_inv]
    simp [mul_sub, h2.ne']
  rw [e, abs_mul, abs_of_pos (inv_pos.2 h2), inv_mul_le_iff₀ h2]
  exact h.trans ((div_lt_iff₀ hε).1 hq).le

/-- A homeomorphism has coverings that are joined to their lifts to the cover that is double in one
direction. -/
theorem exists_isJoined_toCover_mulSingle (i : ι)
    (h : i ∈ S → ∀ e ∈ torusGroup (S \ {i}),
      ∃ p₀, ∀ p ≥ p₀, IsJoined (S \ {i}) (toCover (twice ^ p) e) 1) (hf : f ∈ torusGroup S) :
    ∃ p₀, ∀ p ≥ p₀, IsJoined S (toCover (twice ^ p) f)
      (toCover (Pi.mulSingle i (twice i)) (toCover (twice ^ p) f)) := by
  by_cases hi : i ∈ S
  · obtain ⟨q, hq⟩ := exists_forall_abs_sub_le hf (ε := 1 / 40) (by norm_num)
    have hf' := toCover_mem (isCovering_twice_pow S q) hf
    obtain ⟨g, hg, hfg, h1, h2⟩ := exists_isJoined_eq_toCover hi hf' fun x => hq x i
    set c : ι → ℝˣ := Pi.mulSingle i (twice i)
    set k := toCover (twice ^ q) f
    have hc : (c i : ℝ) = 2 := by simp [c, twice]
    have hk : toCover c k ∈ torusGroup S :=
      toCover_mem (by simpa using isCovering_mulSingle S i 1) hf'
    have hd (x : ι → ℝ) : toCover c k (((toCover c k)⁻¹ * g) x) = g x :=
      (toCover c k).apply_symm_apply (g x)
    obtain ⟨p₀, hp⟩ := exists_isJoined_one_of_windMap hi (h hi) (mul_mem (inv_mem hk) hg)
      (fun x n hx => (toCover c k).injective ((hd x).trans (h2 x n hx))) fun x => by
        have h3 := congrFun (hd x) i
        generalize ((toCover c k)⁻¹ * g) x = y at h3 ⊢
        rw [toCover_apply, stretch_apply, Pi.inv_apply, Units.val_inv_eq_inv_val, hc] at h3
        have h4 := hq (stretch c y) i
        rw [stretch_apply, hc, abs_le] at h4
        have h5 := abs_le.1 (h1 x)
        rw [abs_lt]
        constructor <;> linarith
    refine ⟨q + p₀, fun p hp' => ?_⟩
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right q p₀).trans hp')
    have h3 := ((IsJoined.refl hk).cover (isCovering_twice_pow S p)).mul
      (hp p (Nat.le_of_add_le_add_left hp'))
    rw [← toCover_mul, mul_inv_cancel_left, mul_one, ← toCover_mul_left, mul_comm,
      toCover_mul_left] at h3
    rw [pow_add, toCover_mul_left]
    exact (hfg.cover (isCovering_twice_pow S p)).trans h3
  · exact ⟨0, fun p _ => isJoined_toCover (toCover_mem (isCovering_twice_pow S p) hf)
      (fun j hj => Pi.mulSingle_eq_of_ne (ne_of_mem_of_not_mem hj hi) _)
        (by simpa using (isCovering_mulSingle S i 1).2)⟩

omit [DecidableEq ι] in
/-- **The coverings are joined to the identity.**  For every piecewise-linear homeomorphism of a disc
times a torus that fixes the boundary, its lifts to the coverings of large degree are joined to the
identity by continuous paths of such homeomorphisms. -/
theorem exists_isJoined_one (hf : f ∈ torusGroup S) :
    ∃ p₀, ∀ p ≥ p₀, IsJoined S (toCover (twice ^ p) f) 1 := by
  classical
  cases nonempty_fintype ι
  induction S using WellFoundedLT.induction generalizing f with | ind S ih
  choose p₀ hp using fun i => exists_isJoined_toCover_mulSingle i (fun hi e he =>
    ih (S \ {i}) (sdiff_singleton_ssubset.2 hi) he) hf
  refine ⟨Finset.univ.sup p₀, fun p hp' => IsJoined.one ?_⟩
  have h (T : Finset ι) : IsJoined S (toCover (twice ^ p) f)
      (toCover (∏ i ∈ T, Pi.mulSingle i (twice i)) (toCover (twice ^ p) f)) := by
    induction T using Finset.induction_on with
    | empty => simpa [toCover] using IsJoined.refl (toCover_mem (isCovering_twice_pow S p) hf)
    | insert i T hi h =>
      rw [Finset.prod_insert hi, mul_comm, toCover_mul_left]
      exact (hp i p ((Finset.le_sup (Finset.mem_univ i)).trans hp')).trans
        (h.cover (by simpa using isCovering_mulSingle S i 1))
  simpa [Finset.univ_prod_mulSingle] using h Finset.univ

end KirbySiebenmann
