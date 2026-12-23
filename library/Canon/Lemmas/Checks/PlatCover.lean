/-
Bigelow's covering space belongs to his homomorphism, which is defined by exponent sums of braids.
-/
import Canon.Braid.ExponentSum
import Canon.BraidRep.Homological.PlatDisc
import Canon.Lemmas.Agreement.Braid.HalfTwistExistence
import Canon.Lemmas.BraidGroup.LoopDegree

/-!
# The covering space of a plat closure by exponent sums

Let `C` be the space of unordered `n`-tuples of points of the disc with the punctures
`p_1, …, p_{2n}`.  A loop `α` in `C` is a braid on `n` strands with some exponent sum `b`, and
together with the punctures it is a braid on `3n` strands with some exponent sum `b'`.  Bigelow
defines `Φ(α) = q ^ a * t ^ b` with `a = (b' - b) / 2`, and his covering space of `C` is the one
that belongs to `Φ`.  The library makes the covering space from two logarithms.  Here a lift of `α`
to it ends at `Φ(α)` times its beginning.

## Main results

* `existsUnique_exponent`: the abelianisation of the braid group of the plane.
* `lift_end`: lifts to the covering space.
-/

open Function MulOpposite UnorderedConfigurationSpace Braid
open scoped unitInterval

noncomputable section

namespace Checks.PlatCover

/-- Exactly one homomorphism from the braid group of the plane to the integers sends every half
twist to `1`. -/
theorem existsUnique_exponent (m : ℕ) : ∃! ε : ConfigBraidGroup m →* Multiplicative ℤ,
    ∀ j, ε (halfTwistClass j) = Multiplicative.ofAdd 1 := by
  obtain ⟨Φ, hΦ⟩ := RefAgreement.Braid.exists_mulEquiv_halfTwistClass m
  have hσ : ∀ j, BraidGroup.exponentSum m (BraidGroup.σ j) = Multiplicative.ofAdd 1 :=
    BraidGroup.lift_σ _ (fun _ _ _ => mul_comm _ _) (fun _ _ _ => rfl)
  refine ⟨(BraidGroup.exponentSum m).comp Φ.symm.toMonoidHom, fun j => ?_, fun ε hε => ?_⟩
  · simp [← hΦ j, hσ j]
  · refine MonoidHom.ext fun x => ?_
    obtain ⟨y, rfl⟩ := Φ.surjective x
    have h : ε.comp Φ.toMonoidHom = BraidGroup.exponentSum m := PresentedGroup.ext fun j =>
      (congrArg ε (hΦ j)).trans ((hε j).trans (hσ j).symm)
    simpa using DFunLike.congr_fun h y

/-- The product of the squares of the differences of the points of a configuration. -/
def discriminant (m : ℕ) : C(UnorderedConfigurationSpace (Fin m) ℂ, {z : ℂ // z ≠ 0}) where
  toFun := descend (fun w => ⟨∏ i, ∏ j ∈ Finset.Ioi i, (w.1 i - w.1 j) ^ 2,
      Finset.prod_ne_zero_iff.2 fun _ _ => Finset.prod_ne_zero_iff.2 fun _ hj =>
        pow_ne_zero 2 (sub_ne_zero.2 fun h => (Finset.mem_Ioi.1 hj).ne (w.2 h))⟩)
    fun τ w => Subtype.ext (Config.prod_sq_sub_comp τ w.1)
  continuous_toFun := continuous_descend _ (Continuous.subtype_mk
    (continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ =>
      ((continuous_entry i).sub (continuous_entry j)).pow 2) _)

/-- During a half twist the points stay in their order from left to right, except for the two that
change places. -/
theorem re_halfTwistPoints_lt {m : ℕ} {j : Fin (m - 1)} {k l : Fin m} (hkl : k < l)
    (hne : ¬ (k.val = j.val ∧ l.val = j.val + 1)) (t : ℝ) :
    (halfTwistPoints j t k).re < (halfTwistPoints j t l).re := by
  have hexp : (Complex.exp (Real.pi * t * Complex.I)).re = Real.cos (Real.pi * t) := by
    rw [← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have h1 := Real.cos_le_one (Real.pi * t)
  have h2 := Real.neg_one_le_cos (Real.pi * t)
  have hre : ∀ i : Fin m, (halfTwistPoints j t i).re =
      if i.val = j.val then (j.val : ℝ) + 3 / 2 - Real.cos (Real.pi * t) / 2
      else if i.val = j.val + 1 then (j.val : ℝ) + 3 / 2 + Real.cos (Real.pi * t) / 2
      else (i.val : ℝ) + 1 := by
    intro i
    unfold halfTwistPoints slot
    split_ifs <;> simp [hexp] <;> ring
  have hlt : k.val + 1 ≤ l.val := hkl
  have hlt' : (k.val : ℝ) + 1 ≤ l.val := by exact_mod_cast hlt
  rw [hre, hre]
  split_ifs with a b c d e f g i <;> first | omega | skip
  · have : (j.val : ℝ) + 2 ≤ l.val := by exact_mod_cast (by omega : j.val + 2 ≤ l.val)
    linarith
  · have : (j.val : ℝ) + 2 ≤ l.val := by exact_mod_cast (by omega : j.val + 2 ≤ l.val)
    linarith
  · have : (k.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (by omega : k.val + 1 ≤ j.val)
    linarith
  · have : (k.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (by omega : k.val + 1 ≤ j.val)
    linarith
  · linarith

/-- Along a half twist the discriminant makes one turn. -/
theorem exists_lift_halfTwistLoop {m : ℕ} (j : Fin (m - 1)) :
    ∃ L : C(I, ℂ), (∀ s, Complex.exp (L s) = discriminant m (halfTwistLoop j s)) ∧
      L 1 = L 0 + 2 * Real.pi * Complex.I * (1 : ℤ) := by
  classical
  let x : ℝ → Fin m → ℂ := halfTwistPoints j
  let ℓ : Fin m → Fin m → I → ℂ := fun k l s =>
    if k.val = j.val ∧ l.val = j.val + 1 then 2 * Real.pi * (s : ℝ) * Complex.I
    else 2 * Complex.log (x s l - x s k)
  have hpos : ∀ k l : Fin m, k < l → ¬ (k.val = j.val ∧ l.val = j.val + 1) → ∀ s : I,
      0 < (x s l - x s k).re := fun k l h h' s => by
    rw [Complex.sub_re]
    exact sub_pos.2 (re_halfTwistPoints_lt h h' s)
  have hℓc : ∀ k l : Fin m, k < l → Continuous (ℓ k l) := by
    intro k l hkl
    by_cases h : k.val = j.val ∧ l.val = j.val + 1
    · simp only [ℓ, if_pos h]
      fun_prop
    · simp only [ℓ, if_neg h]
      exact continuous_const.mul (Continuous.clog ((continuous_halfTwistPoints j l).sub
        (continuous_halfTwistPoints j k)) fun s =>
          Complex.mem_slitPlane_iff.2 (Or.inl (hpos k l hkl h s)))
  have hℓe : ∀ k l : Fin m, k < l → ∀ s : I, Complex.exp (ℓ k l s) = (x s k - x s l) ^ 2 := by
    intro k l hkl s
    by_cases h : k.val = j.val ∧ l.val = j.val + 1
    · have hk : x s k = slot j + 1 / 2 - 1 / 2 * Complex.exp (Real.pi * (s : ℝ) * Complex.I) :=
        if_pos h.1
      have hl : x s l = slot j + 1 / 2 + 1 / 2 * Complex.exp (Real.pi * (s : ℝ) * Complex.I) :=
        (if_neg (by omega)).trans (if_pos h.2)
      simp only [ℓ, if_pos h]
      rw [hk, hl, show 2 * (Real.pi : ℂ) * (s : ℝ) * Complex.I =
        Real.pi * (s : ℝ) * Complex.I + Real.pi * (s : ℝ) * Complex.I by ring, Complex.exp_add]
      ring
    · have h0 : x s l - x s k ≠ 0 := fun h0 => by simpa [h0] using hpos k l hkl h s
      simp only [ℓ, if_neg h]
      rw [two_mul, Complex.exp_add, Complex.exp_log h0]
      ring
  let L : C(I, ℂ) := ⟨fun s => ∑ k, ∑ l ∈ Finset.Ioi k, ℓ k l s, continuous_finsetSum _ fun k _ =>
    continuous_finsetSum _ fun l hl => hℓc k l (Finset.mem_Ioi.1 hl)⟩
  have hL : ∀ s, Complex.exp (L s) = discriminant m (halfTwistLoop j s) := fun s => by
    show Complex.exp (∑ k, ∑ l ∈ Finset.Ioi k, ℓ k l s) =
      ∏ k, ∏ l ∈ Finset.Ioi k, (x s k - x s l) ^ 2
    simp_rw [Complex.exp_sum]
    exact Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun l hl =>
      hℓe k l (Finset.mem_Ioi.1 hl) s
  refine ⟨L, hL, ?_⟩
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (show Complex.exp (L 1) = Complex.exp (L 0) by rw [hL, hL, Path.target, Path.source])
  -- at both ends the points are real, so that only the pair which changes places turns
  have him : ∀ k, (x (1 : I) k).im = 0 ∧ (x (0 : I) k).im = 0 := fun k => by
    constructor <;> simp only [x, halfTwistPoints, slot] <;> split_ifs <;> simp
  have hend : ∀ k l : Fin m, k < l → (ℓ k l 1).im - (ℓ k l 0).im =
      if k.val = j.val ∧ l.val = j.val + 1 then 2 * Real.pi else 0 := by
    intro k l hkl
    by_cases h : k.val = j.val ∧ l.val = j.val + 1
    · simp [ℓ, if_pos h]
    · have harg : ∀ s : I, (x s k).im = 0 → (x s l).im = 0 → (ℓ k l s).im = 0 := by
        intro s h1 h2
        have h3 : Complex.arg (x s l - x s k) = 0 := Complex.arg_eq_zero_iff.2
          ⟨(hpos k l hkl h s).le, by rw [Complex.sub_im, h1, h2, sub_zero]⟩
        simp [ℓ, if_neg h, Complex.log_im, h3]
      rw [if_neg h, harg 1 (him k).1 (him l).1, harg 0 (him k).2 (him l).2, sub_zero]
  have hsum : (L 1).im - (L 0).im = 2 * Real.pi := by
    show (∑ k, ∑ l ∈ Finset.Ioi k, ℓ k l 1).im - (∑ k, ∑ l ∈ Finset.Ioi k, ℓ k l 0).im = _
    simp_rw [Complex.im_sum, ← Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l hl =>
      hend k l (Finset.mem_Ioi.1 hl), Finset.sum_eq_single ⟨j, by omega⟩,
      Finset.sum_eq_single ⟨j + 1, by omega⟩]
    · simp
    · exact fun l _ hl => if_neg fun h => hl (Fin.ext h.2)
    · exact fun h => absurd (Finset.mem_Ioi.2 (Fin.mk_lt_mk.2 (Nat.lt_succ_self _))) h
    · exact fun k _ hk => Finset.sum_eq_zero fun l _ => if_neg fun h => hk (Fin.ext h.1)
    · exact fun h => absurd (Finset.mem_univ _) h
  have hn1 : n = 1 := by
    have h := congrArg Complex.im hn
    rw [Complex.add_im, ← sub_eq_iff_eq_add', hsum] at h
    have h' : (n : ℝ) * (2 * Real.pi) = 2 * Real.pi := Eq.trans (by simp) h.symm
    exact_mod_cast (mul_eq_right₀ (by positivity)).1 h'
  rw [hn, hn1]
  ring

/-- **Exponent sums are turns of the discriminant.**  The exponent sum of a loop of configurations
is the number of turns which the discriminant makes along it, also for a loop at another
configuration, which is carried to the base point along a path. -/
theorem exponent_eq_of_lift {m : ℕ} {ε : ConfigBraidGroup m →* Multiplicative ℤ}
    (hε : ∀ j, ε (halfTwistClass j) = Multiplicative.ofAdd 1)
    {c : UnorderedConfigurationSpace (Fin m) ℂ} (β : Path (planeBase m) c) (α : Path c c)
    {L : C(I, ℂ)} (hL : ∀ s, Complex.exp (L s) = discriminant m (α s)) {k : ℤ}
    (hk : L 1 = L 0 + 2 * Real.pi * Complex.I * k) :
    ε (op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((β.trans α).trans β.symm)))) =
      Multiplicative.ofAdd k := by
  let w : ConfigBraidGroup m →* Multiplicative ℤ := MonoidHom.fromOpposite
    ((_root_.BraidGroup.loopDegree _).comp (FundamentalGroup.map (discriminant m) (planeBase m)))
    fun _ _ => mul_comm _ _
  have hw : ∀ (γ : Path (planeBase m) (planeBase m)) (L : C(I, ℂ)) (k : ℤ),
      (∀ s, Complex.exp (L s) = discriminant m (γ s)) → L 1 = L 0 + 2 * Real.pi * Complex.I * k →
        w (op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) =
          Multiplicative.ofAdd k := fun γ L k hL hk =>
    _root_.BraidGroup.loopDegree_eq_ofAdd_of_exp_lift (γ.map (discriminant m).continuous) L hL k hk
  have hεw : ε = w := (existsUnique_exponent m).unique hε fun j => by
    obtain ⟨L, hL, hL1⟩ := exists_lift_halfTwistLoop j
    exact hw _ L 1 hL hL1
  obtain ⟨L', hL', hk'⟩ := _root_.BraidGroup.exists_lift_conj
    (fun c => (discriminant m c : ℂ)) β α k
    (_root_.BraidGroup.exists_lift_of_continuous ((discriminant m).comp β.toContinuousMap))
    ⟨L, hL, hk⟩
  rw [hεw]
  exact hw _ L' k hL' hk'

/-- The product over the pairs of places of a tuple that consists of two tuples. -/
theorem prod_pairs_add {a b : ℕ} (f : Fin (a + b) → Fin (a + b) → ℂ) :
    ∏ i, ∏ j ∈ Finset.Ioi i, f i j =
      (∏ i, ∏ j ∈ Finset.Ioi i, f (Fin.castAdd b i) (Fin.castAdd b j)) *
        (∏ i, ∏ j, f (Fin.castAdd b i) (Fin.natAdd a j)) *
          ∏ i, ∏ j ∈ Finset.Ioi i, f (Fin.natAdd a i) (Fin.natAdd a j) := by
  have h : ∀ {m : ℕ} (g : Fin m → Fin m → ℂ),
      ∏ i, ∏ j ∈ Finset.Ioi i, g i j = ∏ i, ∏ j, if i < j then g i j else 1 := fun g =>
    Finset.prod_congr rfl fun i _ => by rw [← Finset.prod_filter, Finset.filter_lt_eq_Ioi]
  have h1 : ∀ i j : Fin a, Fin.castAdd b i < Fin.castAdd b j ↔ i < j := fun _ _ => Iff.rfl
  have h2 : ∀ (i : Fin a) (j : Fin b), Fin.castAdd b i < Fin.natAdd a j := fun i j =>
    i.2.trans_le (Nat.le_add_right a j)
  have h3 : ∀ i j : Fin b, Fin.natAdd a i < Fin.natAdd a j ↔ i < j := fun _ _ =>
    Nat.add_lt_add_iff_left
  simp_rw [h, Fin.prod_univ_add, h1, h3, h2, (h2 _ _).not_gt, Finset.prod_mul_distrib]
  simp [mul_assoc]

variable {n : ℕ} (D : PlatDisc n)

/-- The points of a configuration of the punctured disc as points of the plane: the punctures are
ignored. -/
def inPlane : C(Config.Space D.marked n, UnorderedConfigurationSpace (Fin n) ℂ) :=
  ⟨map (fun z => (z.1 : ℂ)) (Subtype.val_injective.comp Subtype.val_injective),
    continuous_map (continuous_subtype_val.comp continuous_subtype_val) _⟩

/-- The punctures and the points of a configuration of the punctured disc, together as points of the
plane. -/
def withPunctures :
    C(Config.Space D.marked n, UnorderedConfigurationSpace (Fin (2 * n + n)) ℂ) where
  toFun := descend (fun w => mk ⟨Fin.append (fun j => (D.point j : ℂ)) (Config.point w),
      Fin.append_injective_iff.2 ⟨Complex.ofReal_injective.comp D.strictMono_point.injective,
        Config.point_injective w, fun j i h => (w.1 i).2 (D.mem_punctures_marked.2 ⟨j, h⟩)⟩⟩)
    fun τ w => (mk_eq_mk_iff.2 ⟨finSumFinEquiv.permCongr (Equiv.Perm.sumCongr 1 τ), by
      funext k
      refine Fin.addCases (fun j => ?_) (fun i => ?_) k
      · simp
      · simp
        rfl⟩).symm
  continuous_toFun := continuous_descend _ (continuous_mk.comp (continuous_tuple fun k => by
    refine Fin.addCases (fun j => ?_) (fun i => ?_) k
    · simpa using continuous_const
    · simpa using Config.continuous_point i))

/-- The discriminant of a configuration in the plane is the function of the second logarithm. -/
theorem discriminant_inPlane (c : Config.Space D.marked n) :
    (discriminant n (inPlane D c) : ℂ) = Config.funs 1 c := by
  obtain ⟨w, rfl⟩ := mk_surjective c
  rfl

/-- The discriminant of the punctures and the points together, in terms of the functions of the two
logarithms. -/
theorem discriminant_withPunctures (c : Config.Space D.marked n) :
    (discriminant (2 * n + n) (withPunctures D c) : ℂ) =
      (∏ i, ∏ j ∈ Finset.Ioi i, ((D.point i : ℂ) - D.point j) ^ 2) * Config.funs 0 c ^ 2 *
        Config.funs 1 c := by
  obtain ⟨w, rfl⟩ := mk_surjective c
  have h : Config.funs 0 (mk w) = ∏ i, ∏ j, (Config.point w i - (D.point j : ℂ)) := by
    refine (Config.punctureProd_mk w).trans (Finset.prod_congr rfl fun i _ => ?_)
    exact Finset.prod_map _ _ _
  refine (prod_pairs_add fun i j => (Fin.append (fun j => (D.point j : ℂ)) (Config.point w) i -
    Fin.append (fun j => (D.point j : ℂ)) (Config.point w) j) ^ 2).trans ?_
  simp only [Fin.append_left, Fin.append_right]
  rw [h, Finset.prod_comm, ← Finset.prod_pow]
  simp_rw [← Finset.prod_pow, fun i j => sub_sq_comm (Config.point w i) (D.point j : ℂ)]
  rfl

/-- **The covering space belongs to `Φ`.**  Let `α` be a loop of configurations in the punctured
disc, `b` the exponent sum of the braid `α`, without the punctures, and `b'` that of the braid which
`α` makes together with the punctures.  Then `b' - b` is an even number `2 * a`, and every lift of
`α` to the covering space ends at `q ^ a * t ^ b` times its beginning. -/
theorem lift_end {c : Config.Space D.marked n} (α : Path c c) (Γ : C(I, D.Cover))
    (hΓ : ∀ s, LogCover.proj (Γ s) = α s)
    {ε : ConfigBraidGroup n →* Multiplicative ℤ}
    (hε : ∀ j, ε (halfTwistClass j) = Multiplicative.ofAdd 1)
    {ε' : ConfigBraidGroup (2 * n + n) →* Multiplicative ℤ}
    (hε' : ∀ j, ε' (halfTwistClass j) = Multiplicative.ofAdd 1)
    (β : Path (planeBase n) (inPlane D c)) (β' : Path (planeBase (2 * n + n)) (withPunctures D c))
    {b b' : ℤ}
    (hb : ε (op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((β.trans (α.map (inPlane D).continuous)).trans β.symm)))) = Multiplicative.ofAdd b)
    (hb' : ε' (op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((β'.trans (α.map (withPunctures D).continuous)).trans β'.symm)))) =
        Multiplicative.ofAdd b') :
    ∃ a : ℤ, b' - b = 2 * a ∧ Γ 1 = Multiplicative.ofAdd (a, b) • Γ 0 := by
  obtain ⟨g, hg⟩ := LogCover.exists_deck_eq (x := Γ 0) (y := Γ 1) (by simp [hΓ])
  have hlog : ∀ i, LogCover.log (Γ 1) i =
      LogCover.log (Γ 0) i + (g i : ℂ) * (2 * Real.pi * Complex.I) :=
    fun i => by rw [← hg, LogCover.log_deck]
  have hexp : ∀ i s, Complex.exp (LogCover.log (Γ s) i) = Config.funs i (α s) := fun i s => by
    rw [LogCover.exp_log, hΓ]
  have h1 := exponent_eq_of_lift hε β (α.map (inPlane D).continuous) (k := g 1)
    (L := ⟨fun s => LogCover.log (Γ s) 1, (LogCover.continuous_log 1).comp Γ.continuous⟩)
    (fun s => (hexp 1 s).trans (discriminant_inPlane D (α s)).symm) (by
      simp only [ContinuousMap.coe_mk, hlog]
      ring)
  let d : ℂ := ∏ i, ∏ j ∈ Finset.Ioi i, ((D.point i : ℂ) - D.point j) ^ 2
  have hd : d ≠ 0 := fun h => (discriminant (2 * n + n) (withPunctures D c)).2 (by
    rw [discriminant_withPunctures, show (∏ i, ∏ j ∈ Finset.Ioi i, _) = d from rfl, h]
    ring)
  have h2 := exponent_eq_of_lift hε' β' (α.map (withPunctures D).continuous) (k := 2 * g 0 + g 1)
    (L := ⟨fun s => Complex.log d + 2 * LogCover.log (Γ s) 0 + LogCover.log (Γ s) 1,
      (continuous_const.add (continuous_const.mul
        ((LogCover.continuous_log 0).comp Γ.continuous))).add
          ((LogCover.continuous_log 1).comp Γ.continuous)⟩)
    (fun s => by
      refine Eq.trans ?_ (discriminant_withPunctures D (α s)).symm
      rw [ContinuousMap.coe_mk, Complex.exp_add, Complex.exp_add, Complex.exp_log hd, two_mul,
        Complex.exp_add, hexp, hexp, sq])
    (by
      simp only [ContinuousMap.coe_mk, hlog]
      push_cast
      ring)
  obtain rfl : b = g 1 := Multiplicative.ofAdd.injective (hb.symm.trans h1)
  obtain rfl : b' = 2 * g 0 + g 1 := Multiplicative.ofAdd.injective (hb'.symm.trans h2)
  exact ⟨g 0, by ring, by rw [← hg, D.deck_eq_smul]⟩

end Checks.PlatCover
