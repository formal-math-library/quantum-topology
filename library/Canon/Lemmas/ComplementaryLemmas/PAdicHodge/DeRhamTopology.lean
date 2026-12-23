import Canon.Lemmas.ComplementaryLemmas.PAdicHodge.PadicComplexIntegers
import Canon.Lemmas.ComplementaryLemmas.PerfectoidDisc.KerTheta
import Canon.NumberTheory.PAdicHodge.DeRhamPeriodRing.CanonicalTopology

/-!
# The canonical topology of `B_dR` is separated

The canonical topology of `B_dR` is the finest group topology for which all `b ↦ b/s` are continuous
from `B_dR⁺`. So a subgroup of `B_dR` is open when its preimages under these maps are open
(`isOpen_of_preimage`). For `ker θ = (ξ)` the subgroups `W(R)[1/ξ] · pᵐ + Fil^k` are of this kind and
have intersection `0`: points are closed (`isClosed_zero`).
-/

noncomputable section

universe u

open WittVector Topology

namespace ComplementaryLemmas.DeRhamTopology

variable {O : Type u} [CommRing O] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O]

variable (O p) in
/-- `W(R)`. -/
abbrev W : Type u := WittVector p (PreTilt O p)

variable (O p) in
/-- `W(R)[1/p]`. -/
abbrev L : Type u := Localization.Away (p : W O p)

variable (O p) in
/-- The kernel of `θ` on `W(R)[1/p]`. -/
abbrev I : Ideal (L O p) := RingHom.ker (fontaineThetaInvertP O p)

variable (O p) in
/-- `B_dR⁺` as a completion. -/
abbrev Bp : Type u := AdicCompletion (I O p) (L O p)

variable (O p) in
/-- The denominators of `B_dR`. -/
abbrev S : Submonoid (BDeRhamPlus O p) :=
  Submonoid.closure (AdicCompletion.of (I O p) (L O p) '' {a | I O p = Ideal.span {a}})

variable (O p) in
/-- `B_dR`. -/
abbrev B : Type u := Localization (M := BDeRhamPlus O p) (S O p)

variable (O p) in
/-- The projection to the `n`-th stage `W(R)[1/p]/(ker θ)ⁿ`. -/
abbrev stage (n : ℕ) : L O p →ₗ[L O p] L O p ⧸ (I O p ^ n • ⊤ : Submodule (L O p) (L O p)) :=
  Submodule.mkQ _

/-! ### Open sets of `B_dR⁺` -/

omit [IsAdicComplete (Ideal.span {(p : O)}) O] in
/-- A union of cosets of `pʲ W(R)` is open in `W(R)[1/p]`. -/
theorem isOpen_of_coset (T : Set (L O p)) (j : ℕ)
    (h : ∀ y ∈ T, ∀ w : W O p, y + algebraMap (W O p) (L O p) (p ^ j * w) ∈ T) :
    IsOpen[invPAdicTopology p (PreTilt O p)] T := by
  refine isOpen_iSup_iff.2 fun k => ?_
  rw [isOpen_coinduced]
  let _ : TopologicalSpace (W O p) := (Ideal.span {(p : W O p)}).adicTopology
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  refine ((Ideal.span {(p : W O p)}).hasBasis_nhds_adic x).mem_iff.2 ⟨j + k, trivial, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  rw [SetLike.mem_coe, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hy
  obtain ⟨w, rfl⟩ := hy
  have := h _ hx w
  change _ ∈ T
  convert this using 1
  rw [IsLocalization.mk'_eq_iff_eq_mul, add_mul, IsLocalization.mk'_spec, ← map_mul, ← map_add]
  congr 1
  ring

/-- A set of elements of `B_dR⁺` is open if with `b` it contains every `b'` whose image in some
fixed stage differs from that of `b` by an element of `pᵐ W(R)`. -/
theorem isOpen_of_stage (T : Set (Bp O p)) (n m : ℕ)
    (h : ∀ b ∈ T, ∀ (b' : Bp O p) (w : W O p),
      b'.val n = b.val n + stage O p n (algebraMap (W O p) (L O p) (p ^ m * w)) → b' ∈ T) :
    IsOpen[BDeRhamPlus.canonicalTopology O p] T := by
  let _ := BDeRhamPlus.canonicalStageTopology O p
  let _ : TopologicalSpace (Bp O p) := BDeRhamPlus.canonicalTopology O p
  let _ : TopologicalSpace (BDeRhamPlus O p) := BDeRhamPlus.canonicalTopology O p
  have h1 : IsOpen {z | ∃ b ∈ T, b.val n = z} := isOpen_coinduced.2 (isOpen_of_coset _ m (by
    rintro y ⟨b, hb, hy⟩ w
    obtain ⟨b', hb'⟩ := AdicCompletion.eval_surjective (I O p) (L O p) n
      (stage O p n (y + algebraMap (W O p) (L O p) (p ^ m * w)))
    exact ⟨b', h b hb b' w (hb'.trans (by rw [map_add, ← hy])), hb'⟩))
  have h2 : T = (fun b : Bp O p => b.val) ⁻¹' ((fun z => z n) ⁻¹' {z | ∃ b ∈ T, b.val n = z}) := by
    ext b'
    refine ⟨fun hb => ⟨b', hb, rfl⟩, fun ⟨b, hb, hbb'⟩ => h b hb b' 0 ?_⟩
    rw [mul_zero, map_zero, map_zero, add_zero]
    exact hbb'.symm
  rw [h2]
  exact (h1.preimage (continuous_apply n)).preimage continuous_induced_dom

/-- A subgroup of `B_dR` is open if its translates have open preimages under all `b ↦ b/s`. -/
theorem isOpen_of_preimage (H : AddSubgroup (B O p))
    (h : ∀ (s : S O p) (z : B O p), IsOpen[BDeRhamPlus.canonicalTopology O p]
      {b : BDeRhamPlus O p | -z + Localization.mk (M := BDeRhamPlus O p) b s ∈ H}) :
    IsOpen[BDeRham.canonicalTopology O p] (H : Set (B O p)) := by
  let _ : TopologicalSpace (B O p ⧸ H) := ⊥
  have : DiscreteTopology (B O p ⧸ H) := ⟨rfl⟩
  let T : AddGroupTopology (B O p) :=
    { toTopologicalSpace := .induced (QuotientAddGroup.mk' H) inferInstance
      toIsTopologicalAddGroup := topologicalAddGroup_induced (QuotientAddGroup.mk' H) }
  let _ := BDeRhamPlus.canonicalTopology O p
  have hT : (⨆ s : S O p, AddGroupTopology.coinduced
      (fun b : BDeRhamPlus O p => (Localization.mk (M := BDeRhamPlus O p) b s : B O p))) ≤ T := by
    refine iSup_le fun s => sInf_le (continuous_iff_coinduced_le.1 (continuous_induced_rng.2
      (continuous_discrete_rng.2 fun q => ?_)))
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective H q
    convert h s z using 1
    ext b
    exact eq_comm.trans QuotientAddGroup.eq
  refine hT _ (isOpen_induced_iff.2 ⟨{0}, isOpen_discrete _, ?_⟩)
  ext z
  exact QuotientAddGroup.eq_zero_iff z

/-! ### Stages -/

theorem val_algebraMap (y : L O p) (n : ℕ) :
    (algebraMap (L O p) (Bp O p) y).val n = stage O p n y := rfl

/-- Every element of `B_dR⁺` is represented at each stage. -/
theorem exists_val_eq (b : Bp O p) (n : ℕ) : ∃ y, b.val n = stage O p n y := by
  obtain ⟨y, h⟩ := Submodule.mkQ_surjective _ (b.val n)
  exact ⟨y, h.symm⟩

theorem val_eq_of_le {b : Bp O p} {m n : ℕ} (h : m ≤ n) {y : L O p} (hy : b.val n = stage O p n y) :
    b.val m = stage O p m y := by
  rw [← AdicCompletion.transitionMap_comp_eval_apply _ _ h b]
  change AdicCompletion.transitionMap _ _ h (b.val n) = _
  rw [hy]
  rfl

theorem val_mul {b : Bp O p} {n : ℕ} {y : L O p} (h : b.val n = stage O p n y) (z : L O p) :
    (algebraMap (L O p) (Bp O p) z * b).val n = stage O p n (z * y) := by
  rw [AdicCompletion.val_mul, h]
  rfl

theorem thetaInvertP_algebraMap (w : W O p) :
    fontaineThetaInvertP O p (algebraMap (W O p) (L O p) w) =
      algebraMap O (Localization.Away (p : O)) (fontaineTheta O p w) := by
  rw [fontaineThetaInvertP, Localization.awayLift, IsLocalization.Away.lift_eq]
  rfl

omit [IsAdicComplete (Ideal.span {(p : O)}) O] in
theorem isUnit_p : IsUnit (p : L O p) := by
  simpa using IsLocalization.Away.algebraMap_isUnit (S := L O p) (p : W O p)

omit [IsAdicComplete (Ideal.span {(p : O)}) O] in
theorem exists_pow_mul (y : L O p) :
    ∃ (n : ℕ) (w : W O p), (p : L O p) ^ n * y = algebraMap (W O p) (L O p) w := by
  obtain ⟨⟨w, _, n, rfl⟩, h⟩ := IsLocalization.surj (Submonoid.powers (p : W O p)) y
  exact ⟨n, w, by rw [← h, mul_comm]; simp⟩

theorem natCast_ne_zero (hp : (p : O) ≠ 0) : (p : W O p) ≠ 0 := fun h => hp (by
  rw [← map_natCast (fontaineTheta O p), h, map_zero])

/-! ### Denominators

From here on `O` is a domain with `p ≠ 0`, and `ker θ = (ξ)`, as for the ring of integers of `ℂ_p`. -/

variable [IsDomain O] {ξ : W O p} (hξ : RingHom.ker (fontaineTheta O p) = Ideal.span {ξ})
  (hp : (p : O) ≠ 0)

omit [Fact p.Prime] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] in
include hp in
theorem injective_algebraMap_O : Function.Injective (algebraMap O (Localization.Away (p : O))) :=
  IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hp)

variable (ξ) in
/-- The image of `ξ` in `W(R)[1/p]`. -/
abbrev x : L O p := algebraMap (W O p) (L O p) ξ

include hξ hp in
theorem exists_eq_mul {w : W O p} (h : algebraMap (W O p) (L O p) w ∈ I O p) :
    ∃ w', w = ξ * w' := by
  rw [RingHom.mem_ker, thetaInvertP_algebraMap] at h
  have h : w ∈ RingHom.ker (fontaineTheta O p) := injective_algebraMap_O hp (by rw [h, map_zero])
  rwa [hξ, Ideal.mem_span_singleton] at h

include hξ in
omit [IsDomain O] in
theorem theta_x : fontaineThetaInvertP O p (x ξ) = 0 := by
  have h : ξ ∈ RingHom.ker (fontaineTheta O p) := hξ ▸ Ideal.mem_span_singleton_self ξ
  rw [thetaInvertP_algebraMap, RingHom.mem_ker.1 h, map_zero]

include hξ hp in
theorem ker_eq : I O p = Ideal.span {x ξ} := by
  refine le_antisymm (fun y hy => ?_) ?_
  · obtain ⟨n, w, h⟩ := exists_pow_mul y
    obtain ⟨w', rfl⟩ := exists_eq_mul hξ hp (h ▸ Ideal.mul_mem_left _ _ hy)
    rw [map_mul] at h
    exact Ideal.mem_span_singleton.2 (((isUnit_p.pow n).dvd_mul_left).1 ⟨_, h⟩)
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, theta_x hξ]

include hξ hp in
theorem stage_eq {n : ℕ} {y z : L O p} :
    stage O p n y = stage O p n z ↔ ∃ l, y - z = x ξ ^ n * l := by
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, smul_eq_mul, Ideal.mul_top,
    ker_eq hξ hp, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  rfl

include hξ hp in
theorem val_pow_mul {b : Bp O p} {n : ℕ} {y : L O p} (h : b.val n = stage O p n y) (j : ℕ) :
    (algebraMap (L O p) (Bp O p) (x ξ ^ j) * b).val (n + j) = stage O p (n + j) (x ξ ^ j * y) := by
  obtain ⟨z, hz⟩ := exists_val_eq b (n + j)
  rw [val_mul hz, stage_eq hξ hp]
  obtain ⟨l, hl⟩ := (stage_eq hξ hp).1 ((val_eq_of_le (n.le_add_right j) hz).symm.trans h)
  exact ⟨l, by linear_combination x ξ ^ j * hl⟩

variable [IsDomain (PreTilt O p)] (hξ0 : ξ ≠ 0)

include hp in
omit [IsDomain O] in
theorem isDomain_L : IsDomain (L O p) :=
  IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors (natCast_ne_zero hp))

include hξ0 hp in
omit [IsDomain O] in
theorem x_ne_zero : x ξ ≠ 0 := fun h => hξ0 (IsLocalization.injective (L O p)
  (powers_le_nonZeroDivisors_of_noZeroDivisors (natCast_ne_zero hp)) (h.trans (map_zero _).symm))

include hξ hp in
/-- The denominators of `B_dR` are the `v ξᵃ`, `v` a unit of `W(R)[1/p]`. -/
theorem exists_eq_of_mem_S (s : Bp O p) (hs : s ∈ S O p) : ∃ (v u : L O p) (a : ℕ), u * v = 1 ∧
    s = algebraMap (L O p) (Bp O p) (v * x ξ ^ a) := by
  have := isDomain_L (O := O) (p := p) hp
  induction hs using Submonoid.closure_induction with
  | mem s h =>
    obtain ⟨y, hy, rfl⟩ := h
    have hy : I O p = Ideal.span {y} := hy
    rw [ker_eq hξ hp, Ideal.span_singleton_eq_span_singleton] at hy
    obtain ⟨v, rfl⟩ := hy
    exact ⟨v, ↑v⁻¹, 1, v.inv_mul, by rw [pow_one, mul_comm]; rfl⟩
  | one => exact ⟨1, 1, 0, by simp, by simp; rfl⟩
  | mul s s' _ _ h h' =>
    obtain ⟨v, u, a, h1, rfl⟩ := h
    obtain ⟨v', u', a', h1', rfl⟩ := h'
    refine ⟨v * v', u * u', a + a', by linear_combination (u' * v') * h1 + h1', ?_⟩
    refine (map_mul (algebraMap (L O p) (Bp O p)) _ _).symm.trans (congrArg _ ?_)
    ring

include hξ hp hξ0 in
theorem eq_zero_of_x_mul (b : Bp O p) (h : algebraMap (L O p) (Bp O p) (x ξ) * b = 0) : b = 0 := by
  have := isDomain_L (O := O) (p := p) hp
  refine AdicCompletion.ext fun n => ?_
  obtain ⟨y, hy⟩ := exists_val_eq b (n + 1)
  have h1 := val_mul hy (x ξ)
  rw [h] at h1
  obtain ⟨l, hl⟩ := (stage_eq hξ hp (z := 0)).1 (h1.symm.trans (map_zero _).symm)
  have hl : y = x ξ ^ n * l := mul_left_cancel₀ (x_ne_zero hp hξ0) (by linear_combination hl)
  refine (val_eq_of_le n.le_succ hy).trans ((stage_eq hξ hp (z := 0)).2 ⟨l, ?_⟩ |>.trans (map_zero _))
  rw [hl, sub_zero]

include hξ hp hξ0 in
/-- The denominators of `B_dR` are not zero divisors. -/
theorem S_le_nonZeroDivisors : S O p ≤ nonZeroDivisors (BDeRhamPlus O p) := by
  intro s hs
  obtain ⟨v, u, a, h1, rfl⟩ := exists_eq_of_mem_S hξ hp s hs
  have hx : algebraMap (L O p) (Bp O p) (x ξ) ∈ nonZeroDivisors (Bp O p) :=
    mem_nonZeroDivisors_iff_right.2 fun b hb =>
      eq_zero_of_x_mul hξ hp hξ0 b (by rw [mul_comm]; exact hb)
  have hv : IsUnit (algebraMap (L O p) (Bp O p) v) :=
    (IsUnit.of_mul_eq_one u (by rw [mul_comm]; exact h1)).map _
  have := mul_mem hv.mem_nonZeroDivisors (pow_mem hx a)
  rwa [← map_pow, ← map_mul] at this

/-! ### Open subgroups -/

variable (O p) in
/-- The map `B_dR⁺ → B_dR`. -/
abbrev toB : BDeRhamPlus O p →+* B O p := algebraMap (BDeRhamPlus O p) (B O p)

variable (O p) in
/-- The map `W(R)[1/p] → B_dR`. -/
abbrev ofL : L O p →+* B O p := (toB O p).comp (algebraMap (L O p) (Bp O p))

/-- The subgroup `pᵐ W(R)[1/ξ] + Fil^k` of `B_dR`: the `c/ξⁿ` where `c` is congruent to an element of
`pᵐ W(R)` in stage `n + k`. -/
def openSubgroup (k m : ℕ) : AddSubgroup (B O p) where
  carrier := {z | ∃ (n : ℕ) (w : W O p) (c : Bp O p),
    c.val (n + k) = stage O p (n + k) (algebraMap (W O p) (L O p) (p ^ m * w)) ∧
      ofL O p (x ξ ^ n) * z = toB O p c}
  zero_mem' := ⟨0, 0, 0, by rw [mul_zero, map_zero, map_zero]; rfl, by
    rw [mul_zero]; exact (map_zero _).symm⟩
  add_mem' := by
    rintro z z' ⟨n, w, c, hc, hz⟩ ⟨n', w', c', hc', hz'⟩
    refine ⟨n + n', ξ ^ n' * w + ξ ^ n * w', algebraMap (L O p) (Bp O p) (x ξ ^ n') * c +
      algebraMap (L O p) (Bp O p) (x ξ ^ n) * c', ?_, ?_⟩
    · have h := val_pow_mul hξ hp hc n'
      have h' := val_pow_mul hξ hp hc' n
      rw [show n + k + n' = n + n' + k by omega] at h
      rw [show n' + k + n = n + n' + k by omega] at h'
      rw [AdicCompletion.val_add, Pi.add_apply, h, h', ← map_add]
      congr 1
      simp only [map_mul, map_add, map_pow]
      ring
    · refine Eq.trans ?_ (map_add (toB O p) _ _).symm
      have e (y : L O p) (b : Bp O p) : toB O p (algebraMap (L O p) (Bp O p) y * b) =
        ofL O p y * toB O p b := map_mul (toB O p) _ _
      rw [e, e, ← hz, ← hz', pow_add, map_mul]
      ring
  neg_mem' := by
    rintro z ⟨n, w, c, hc, hz⟩
    refine ⟨n, -w, -c, ?_, ?_⟩
    · rw [mul_neg, map_neg, map_neg, ← hc]
      rfl
    · rw [mul_neg, hz]
      exact (map_neg (toB O p) _).symm

omit [IsDomain O] [IsDomain (PreTilt O p)] in
theorem ofL_mul_toB (y : L O p) (b : Bp O p) :
    ofL O p y * toB O p b = toB O p (algebraMap (L O p) (Bp O p) y * b) :=
  (map_mul (toB O p) _ _).symm

include hξ hp in
/-- The subgroups `openSubgroup` are open in `B_dR`. -/
theorem isOpen_openSubgroup (k m : ℕ) :
    IsOpen[BDeRham.canonicalTopology O p] (openSubgroup hξ hp k m : Set (B O p)) := by
  refine isOpen_of_preimage _ fun s z => ?_
  obtain ⟨v, u, a, huv, hs⟩ := exists_eq_of_mem_S hξ hp (s : BDeRhamPlus O p) s.2
  obtain ⟨j, w₁, hw₁⟩ := exists_pow_mul u
  let q (b : Bp O p) : B O p := Localization.mk (M := BDeRhamPlus O p) b s
  have hq (b : Bp O p) : toB O p s * q b = toB O p b := by
    rw [mul_comm]
    refine Eq.trans (congrArg (· * toB O p s) ?_) (IsLocalization.mk'_spec (B O p) (M := S O p) b s)
    exact congrFun (congrFun Localization.mk_eq_mk' _) _
  refine isOpen_of_stage _ (a + k) (m + j) fun b hb b' w h => ?_
  have hd : q b' - q b ∈ openSubgroup hξ hp k m := by
    refine ⟨a, w₁ * w, algebraMap (L O p) (Bp O p) u * (b' - b), ?_, ?_⟩
    · have h1 : (b' - b).val (a + k) =
          stage O p (a + k) (algebraMap (W O p) (L O p) (p ^ (m + j) * w)) := by
        rw [AdicCompletion.val_sub, Pi.sub_apply, h, add_sub_cancel_left]
      rw [val_mul h1]
      congr 1
      simp only [map_mul, map_pow, map_natCast, ← hw₁]
      ring
    · have h1 : toB O p s * (q b' - q b) = toB O p (b' - b) := by
        rw [mul_sub, hq, hq]
        exact (map_sub (toB O p) _ _).symm
      have h2 : toB O p s = ofL O p (v * x ξ ^ a) := congrArg (toB O p) hs
      rw [← ofL_mul_toB, ← h1, h2, ← mul_assoc, ← map_mul, ← mul_assoc, huv, one_mul]
  have hb : -z + q b ∈ openSubgroup hξ hp k m := hb
  change -z + q b' ∈ openSubgroup hξ hp k m
  have := add_mem hb hd
  rwa [add_assoc, add_sub_cancel] at this

/-! ### Separation -/

include hξ hp hξ0 in
/-- If `ξʳ q = pᵐ w + ξʳ⁺¹ l` with `w ∈ W(R)`, then `θ(q) ∈ pᵐ O`. -/
theorem exists_theta_eq (m r : ℕ) : ∀ (q l : L O p) (w : W O p),
    x ξ ^ r * q = algebraMap (W O p) (L O p) (p ^ m * w) + x ξ ^ (r + 1) * l →
      ∃ o, fontaineThetaInvertP O p q = algebraMap O _ (p ^ m * o) := by
  have := isDomain_L (O := O) (p := p) hp
  induction r with
  | zero =>
    intro q l w h
    refine ⟨fontaineTheta O p w, ?_⟩
    have h := congrArg (fontaineThetaInvertP O p) h
    rwa [pow_zero, one_mul, zero_add, pow_one, map_add, map_mul _ (x ξ), theta_x hξ, zero_mul,
      add_zero, thetaInvertP_algebraMap, map_mul, map_pow, map_natCast] at h
  | succ r ih =>
    intro q l w h
    have hw : algebraMap (W O p) (L O p) w ∈ I O p := by
      rw [ker_eq hξ hp, Ideal.mem_span_singleton]
      refine ((isUnit_p.pow m).dvd_mul_left).1 ⟨x ξ ^ r * q - x ξ ^ (r + 1) * l, ?_⟩
      rw [map_mul, map_pow, map_natCast] at h
      linear_combination -h
    obtain ⟨w', rfl⟩ := exists_eq_mul hξ hp hw
    refine ih q l w' (mul_left_cancel₀ (x_ne_zero hp hξ0) ?_)
    simp only [map_mul] at h ⊢
    linear_combination h

include hξ hp hξ0 in
/-- Every non-zero element of `B_dR` lies outside one of the subgroups `openSubgroup`. -/
theorem exists_notMem_openSubgroup {z : B O p} (hz : z ≠ 0) :
    ∃ k m, z ∉ openSubgroup hξ hp k m := by
  have := isDomain_L (O := O) (p := p) hp
  have hinj : Function.Injective (toB O p) :=
    IsLocalization.injective _ (S_le_nonZeroDivisors hξ hp hξ0)
  obtain ⟨b, s, hbs⟩ : ∃ (b : Bp O p) (s : S O p), toB O p s * z = toB O p b := by
    obtain ⟨⟨b, s⟩, h⟩ := IsLocalization.surj (S O p) z
    exact ⟨b, s, by rw [mul_comm]; exact h⟩
  obtain ⟨v, u, a, huv, hs⟩ := exists_eq_of_mem_S hξ hp (s : BDeRhamPlus O p) s.2
  have hb : b ≠ 0 := by
    rintro rfl
    refine hz ?_
    have h0 : toB O p s * z = 0 := hbs.trans (map_zero (toB O p))
    have hu : IsUnit (toB O p s) := IsLocalization.map_units (B O p) s
    exact hu.mul_right_eq_zero.1 h0
  -- the order `e` of `b`
  obtain ⟨e, he, he'⟩ : ∃ e, b.val e = 0 ∧ b.val (e + 1) ≠ 0 := by
    by_contra! h
    refine hb (AdicCompletion.ext fun n => ?_)
    induction n with
    | zero =>
      obtain ⟨y, hy⟩ := exists_val_eq b 0
      refine hy.trans (((stage_eq hξ hp (z := 0)).2 ⟨y, ?_⟩).trans (map_zero _))
      rw [pow_zero, one_mul, sub_zero]
    | succ n ih => exact h n ih
  obtain ⟨y, hy⟩ := exists_val_eq b (e + 1 + a)
  obtain ⟨y', rfl⟩ : ∃ y', y = x ξ ^ e * y' := by
    obtain ⟨l, hl⟩ := (stage_eq hξ hp (z := 0)).1
      ((val_eq_of_le (by omega) hy).symm.trans (he.trans (map_zero _).symm))
    exact ⟨l, by rw [← hl, sub_zero]⟩
  have hy' : fontaineThetaInvertP O p (u * y') ≠ 0 := by
    intro h
    refine he' ((val_eq_of_le (by omega) hy).trans (((stage_eq hξ hp (z := 0)).2 ?_).trans
      (map_zero _)))
    have h1 : u * y' ∈ I O p := h
    rw [ker_eq hξ hp, Ideal.mem_span_singleton] at h1
    obtain ⟨l, hl⟩ := h1
    exact ⟨v * l, by linear_combination x ξ ^ e * v * hl - x ξ ^ e * y' * huv⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ o, fontaineThetaInvertP O p (u * y') ≠ algebraMap O _ (p ^ m * o) := by
    by_contra! h
    obtain ⟨⟨o, _, j, rfl⟩, ho⟩ := IsLocalization.surj (Submonoid.powers (p : O))
      (fontaineThetaInvertP O p (u * y'))
    refine hy' ?_
    have h0 : o = 0 := by
      refine IsHausdorff.haus (I := Ideal.span {(p : O)}) inferInstance _ fun m => ?_
      obtain ⟨o', ho'⟩ := h m
      rw [ho', ← map_mul] at ho
      have h5 : p ^ m * o' * p ^ j = o := injective_algebraMap_O hp ho
      rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton, ← h5, mul_assoc]
      exact dvd_mul_right _ _
    rw [h0, map_zero] at ho
    exact (IsLocalization.map_units (Localization.Away (p : O))
      (⟨_, j, rfl⟩ : Submonoid.powers (p : O))).mul_left_eq_zero.1 ho
  refine ⟨e + 1, m, ?_⟩
  rintro ⟨n, w, c, hc, hzc⟩
  -- `v ξᵃ c = ξⁿ b`
  have h1 : algebraMap (L O p) (Bp O p) v * (algebraMap (L O p) (Bp O p) (x ξ ^ a) * c) =
      algebraMap (L O p) (Bp O p) (x ξ ^ n) * b := by
    refine hinj ?_
    have h2 : toB O p s = ofL O p (v * x ξ ^ a) := congrArg (toB O p) hs
    rw [← ofL_mul_toB, ← ofL_mul_toB, ← ofL_mul_toB, ← hzc, ← hbs, h2, map_mul]
    ring
  have h2 := val_mul (val_pow_mul hξ hp hc a) v
  have h3 := val_pow_mul hξ hp hy n
  rw [h1, show n + (e + 1) + a = e + 1 + a + n by omega] at h2
  obtain ⟨l, hl⟩ := (stage_eq hξ hp).1 (h2.symm.trans h3)
  rcases le_or_gt a (n + e) with h | h
  · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨o, ho⟩ := exists_theta_eq hξ hp hξ0 m r (u * y') (-(x ξ ^ a * u * l)) w (by
      refine mul_left_cancel₀ (pow_ne_zero a (x_ne_zero hp hξ0)) ?_
      have e1 : x ξ ^ n * x ξ ^ e = x ξ ^ a * x ξ ^ r := by rw [← pow_add, hr, pow_add]
      have e2 : x ξ ^ (e + 1 + a + n) = x ξ ^ a * (x ξ ^ a * x ξ ^ r) * x ξ := by
        rw [← e1]; ring
      rw [e2] at hl
      linear_combination (-u) * hl + (x ξ ^ a * algebraMap (W O p) (L O p) (p ^ m * w)) * huv -
        u * y' * e1)
    exact hm o ho
  · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt h
    refine hy' ?_
    have h4 : u * y' = x ξ * (x ξ ^ r * algebraMap (W O p) (L O p) (p ^ m * w) -
        x ξ ^ a * u * l) := by
      refine mul_left_cancel₀ (pow_ne_zero (n + e) (x_ne_zero hp hξ0)) ?_
      have e1 : x ξ ^ a = x ξ ^ (n + e) * x ξ ^ r * x ξ := by rw [hr]; ring
      have e2 : x ξ ^ (e + 1 + a + n) = x ξ ^ (n + e) * x ξ * x ξ ^ a := by ring
      rw [e2] at hl
      linear_combination (-u) * hl + (x ξ ^ a * algebraMap (W O p) (L O p) (p ^ m * w)) * huv +
        algebraMap (W O p) (L O p) (p ^ m * w) * e1
    rw [h4, map_mul, theta_x hξ, zero_mul]

include hξ hp hξ0 in
/-- `{0}` is closed in `B_dR` for the canonical topology. -/
theorem isClosed_zero : IsClosed[BDeRham.canonicalTopology O p] ({0} : Set (B O p)) := by
  let _ := BDeRham.canonicalTopology O p
  have : IsTopologicalAddGroup (B O p) := AddGroupTopology.toIsTopologicalAddGroup _
  refine isOpen_compl_iff.1 (isOpen_iff_forall_mem_open.2 fun z hz => ?_)
  obtain ⟨k, m, h⟩ := exists_notMem_openSubgroup hξ hp hξ0 hz
  refine ⟨(fun y => y - z) ⁻¹' openSubgroup hξ hp k m, fun y hy hy0 => h ?_,
    (isOpen_openSubgroup hξ hp k m).preimage (continuous_sub_right z), ?_⟩
  · rw [Set.mem_singleton_iff.1 hy0, Set.mem_preimage, zero_sub] at hy
    simpa using neg_mem hy
  · rw [Set.mem_preimage, sub_self]
    exact zero_mem _

/-! ### The ring of integers of `ℂ_p` -/

section PadicComplex

open PadicComplexIntegers

variable (p : ℕ) [Fact p.Prime]

/-- The element `p - [p♭]` for the ring of integers of `ℂ_p`. -/
def xi : W (Integers p) p :=
  p - teichmuller p (tiltOfRoots (root p (p : Integers p)) (root_succ_pow p _))

theorem ker_fontaineTheta_integers :
    RingHom.ker (fontaineTheta (Integers p) p) = Ideal.span {xi p} :=
  ker_fontaineTheta_eq_span _ rfl (fun x hx => (mul_eq_zero.1 hx).resolve_left
    (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) fun n x hx =>
      (IsIntegrallyClosed.pow_dvd_pow_iff (Fact.out : p.Prime).ne_zero).1 (by rwa [root_succ_pow])

theorem xi_ne_zero : xi p ≠ 0 := by
  intro h
  have h1 := congrArg (fun w : W (Integers p) p => constantCoeff w) h
  simp only [xi, map_sub, map_natCast, CharP.cast_eq_zero, zero_sub, map_zero, neg_eq_zero,
    constantCoeff_apply, teichmuller_coeff_zero] at h1
  have h2 := congrArg PreTilt.untilt h1
  rw [untilt_tiltOfRoots] at h2
  have h3 : PreTilt.untilt (0 : PreTilt (Integers p) p) = 0 := by
    rw [← fontaineTheta_teichmuller, teichmuller_zero, map_zero]
  exact Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero (h2.trans h3)

instance isDomain_preTilt_integers : IsDomain (PreTilt (Integers p) p) :=
  PreTilt.isDomain ℂ_[p] (NormedField.valuation (K := ℂ_[p])) _
    (Valuation.valuationSubring.integers _) p

/-- For the ring of integers of `ℂ_p`, `{0}` is closed in `B_dR`. -/
theorem isClosed_zero_integers :
    IsClosed[BDeRham.canonicalTopology (Integers p) p] ({0} : Set (B (Integers p) p)) :=
  isClosed_zero (ker_fontaineTheta_integers p)
    (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) (xi_ne_zero p)

end PadicComplex

end ComplementaryLemmas.DeRhamTopology
