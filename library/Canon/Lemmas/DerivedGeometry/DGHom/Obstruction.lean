import Canon.Lemmas.DerivedGeometry.DGHom.Lifting

/-!
# Extending maps out of semifree modules over connective algebras

Over a connective algebra the generators of degree at most `q` span a submodule, and a map out of
it extends one degree at a time.  The obstruction in degree `q` is a cocycle on the generators of
degree `q` with values in homology; when these cocycles are coboundaries, changing the map by
cycles one degree below removes it.  Each value is changed finitely often.

* `DerivedGeometry.SemifreeModule.LiftsCocycles`: the cocycles of one degree are coboundaries.
* `DerivedGeometry.SemifreeModule.exists_homD_eq`: a homotopy given up to some degree extends.
-/

universe u v

open CategoryTheory DirectSum

namespace DerivedGeometry.SemifreeModule

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k} (F : SemifreeModule A) {W : DGModule A}

open Twist DGModule

/-- Cocycles on the generators of degree `q` with values in the homology of degree `q + n` of `W`
are coboundaries of cochains on the generators of degree `q - 1`. -/
def LiftsCocycles (W : DGModule A) (n q : ℤ) : Prop :=
  ∀ φ : F.basis → W.carrier, (∀ i, F.degree i = q → φ i ∈ W.cycles (q + n)) →
    (∀ i, F.degree i ≠ q → φ i = 0) →
    (∀ i, F.degree i = q + 1 → F.extendDeg 0 φ (F.differential i) ∈ W.boundaries (q + n)) →
    ∃ ψ : F.basis → W.carrier, (∀ i, F.degree i = q - 1 → ψ i ∈ W.cycles (q + n)) ∧
      (∀ i, F.degree i ≠ q - 1 → ψ i = 0) ∧
      ∀ i, F.degree i = q → φ i - F.extendDeg 0 ψ (F.differential i) ∈ W.boundaries (q + n)

variable {F}

/-- Over a connective algebra the coefficient of a generator of higher degree vanishes. -/
theorem apply_eq_zero_of_lt_degree (hA : ∀ e < 0, A.deg e = ⊥) {m : ℤ}
    {x : F.basis →₀ A.carrier} (hx : x ∈ F.degSubgroup m) {j : F.basis} (h : m < F.degree j) :
    x j = 0 := by
  have := hx j
  rw [hA _ (by omega)] at this
  exact (Submodule.mem_bot k).1 this

/-- The generators in the differential of a generator have lower degree. -/
theorem degree_lt_of_differential (hA : ∀ e < 0, A.deg e = ⊥) {i j : F.basis}
    (h : F.differential i j ≠ 0) : F.degree j < F.degree i := by
  by_contra hle
  exact h (apply_eq_zero_of_lt_degree hA (F.differential_mem i) (by omega))

/-- Extensions of two degrees agree where the coefficients that count have degree zero. -/
theorem extendDeg_eq_extendDeg_zero (n : ℤ) (v : F.basis → W.carrier)
    (x : F.basis →₀ A.carrier) (h : ∀ j, v j ≠ 0 → x j ∈ A.deg 0) :
    F.extendDeg n v x = F.extendDeg 0 v x := by
  rw [← x.sum_single, Finsupp.sum]
  refine (map_sum (F.extendDeg n v) _ _).trans ((Finset.sum_congr rfl fun j _ => ?_).trans
    (map_sum (F.extendDeg 0 v) _ _).symm)
  rw [extendDeg_single, extendDeg_single]
  by_cases hv : v j = 0
  · rw [hv, smul_zero, smul_zero]
  · rw [twistPow_apply n (h j hv), twistPow_apply 0 (h j hv), mul_zero, zero_mul]

/-- Extensions are additive and commute with integer multiples in the values. -/
theorem extendDeg_add_zsmul (n s : ℤ) (v w : F.basis → W.carrier) (x : F.basis →₀ A.carrier) :
    F.extendDeg n (fun j => v j + s • w j) x = F.extendDeg n v x + s • F.extendDeg n w x := by
  induction x using Finsupp.induction_linear with
  | zero =>
    exact (map_zero (F.extendDeg n _)).trans ((congrArg₂ (fun a b => a + s • b)
      (map_zero (F.extendDeg n v)) (map_zero (F.extendDeg n w))).trans
        (by rw [smul_zero, add_zero])).symm
  | add x y hx hy =>
    refine (map_add (F.extendDeg n _) x y).trans ((congrArg₂ (· + ·) hx hy).trans ?_)
    refine (?_ : _ = (F.extendDeg n v x + F.extendDeg n v y) +
      s • (F.extendDeg n w x + F.extendDeg n w y)).trans
      (congrArg₂ (fun a b => a + s • b) (map_add (F.extendDeg n v) x y).symm
        (map_add (F.extendDeg n w) x y).symm)
    rw [smul_add]
    abel
  | single j c =>
    simp only [extendDeg_single, smul_add]
    rw [smul_comm]

variable {n : ℤ} (a : homCycles F.toDGModule W n)

/-- The condition that values of degree `n + 1` are a homotopy at one generator. -/
def HomotopyAt (h : F.basis → W.carrier) (i : F.basis) : Prop :=
  W.d (h i) = a.1 (F.gen i).val +
    ((n + 1).negOnePow : ℤ) • F.extendDeg (n + 1) h (F.differential i)

variable {a} (hA : ∀ e < 0, A.deg e = ⊥)

include hA in
/-- The step from the generators of degree at most `q` to those of degree `q + 1`. -/
theorem exists_extend_step {q : ℤ} (hq : F.LiftsCocycles W n (q + 1))
    {h : F.basis → W.carrier} (hh : ∀ i, h i ∈ W.deg (F.degree i + (n + 1)))
    (hlow : ∀ i, F.degree i ≤ q → HomotopyAt a h i) :
    ∃ h' : F.basis → W.carrier, (∀ i, h' i ∈ W.deg (F.degree i + (n + 1))) ∧
      (∀ i, F.degree i < q → h' i = h i) ∧ ∀ i, F.degree i ≤ q + 1 → HomotopyAt a h' i := by
  classical
  let H := F.extendDeg (n + 1) h
  have hH : H ∈ gradedHom F.toDGModule W (n + 1) := extendDeg_mem _ hh
  have hDH := homD_mem F.toDGModule W hH
  rw [add_sub_cancel_right] at hDH
  let ε := a.1 - homD F.toDGModule W (n + 1) H
  have hε : ε ∈ gradedHom F.toDGModule W n := sub_mem a.2.1 hDH
  have hεgen : ∀ i, ε (F.gen i).val = a.1 (F.gen i).val +
      ((n + 1).negOnePow : ℤ) • F.extendDeg (n + 1) h (F.differential i) - W.d (h i) := fun i => by
    rw [AddMonoidHom.sub_apply, homD_apply, F.d_gen, extendDeg_gen]
    abel
  have hεd : ∀ y, W.d (ε y) = (n.negOnePow : ℤ) • ε (F.toDGModule.d y) := fun y => by
    have h₁ : homD F.toDGModule W n ε = 0 := by
      rw [map_sub, show homD F.toDGModule W n a.1 = 0 from a.2.2, zero_sub, neg_eq_zero]
      simpa using homD_homD F.toDGModule W (n + 1) H
    exact sub_eq_zero.1 (DFunLike.congr_fun h₁ y)
  have hεlow : ∀ j, F.degree j ≤ q → ε (F.gen j).val = 0 := fun j hj => by
    rw [hεgen, ← hlow j hj, sub_self]
  let φ : F.basis → W.carrier := fun i => if F.degree i = q + 1 then ε (F.gen i).val else 0
  have hφmem : ∀ i, φ i ∈ W.deg (F.degree i + n) := fun i => by
    dsimp only [φ]
    split
    next => exact hε.1 (F.gen i).mem
    next => exact zero_mem _
  obtain ⟨ψ, hψ, hψ0, hψd⟩ := hq φ
    (fun i hi => AddSubgroup.mem_inf.2 ⟨hi ▸ hφmem i, by
      change W.d (φ i) = 0
      rw [show φ i = ε (F.gen i).val from if_pos hi, hεd, F.d_gen]
      refine (congrArg (_ • ·) ?_).trans (smul_zero _)
      refine (apply_congr hε (zero_mem _) _ fun j hj => ?_).trans rfl
      exact hεlow j (by have := degree_lt_of_differential hA hj; omega)⟩)
    (fun i hi => if_neg hi)
    (fun i hi => by
      have h₁ : ε ((F.differential i : F.basis →₀ A.carrier) : F.toDGModule.carrier) =
          F.extendDeg n φ (F.differential i) :=
        apply_congr hε (extendDeg_mem n hφmem) _ fun j hj => by
          rw [extendDeg_gen]
          by_cases e : F.degree j = q + 1
          · exact (if_pos e).symm
          · rw [show φ j = 0 from if_neg e]
            exact hεlow j (by have := degree_lt_of_differential hA hj; omega)
      rw [← extendDeg_eq_extendDeg_zero n φ _ fun j hj => by
        have e : F.degree j = q + 1 := by_contra fun e => hj (if_neg e)
        have := F.differential_mem i j
        rwa [hi, e, show q + 1 + 1 - 1 - (q + 1) = 0 by ring] at this]
      rw [← h₁, ← F.d_gen i]
      refine ⟨(n.negOnePow : ℤ) • ε (F.gen i).val, zsmul_mem ?_ _, ?_⟩
      · have := hε.1 (F.gen i).mem
        rwa [show (F.gen i).degree + n = q + 1 + n + 1 by
          change F.degree i + n = _; omega] at this
      · rw [map_zsmul, hεd, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
          one_smul])
  choose w hw hdw using fun i : {i : F.basis // F.degree i = q + 1} => hψd i.1 i.2
  let η : F.basis → W.carrier := fun i =>
    if e : F.degree i = q + 1 then w ⟨i, e⟩ else (n.negOnePow : ℤ) • ψ i
  let h' : F.basis → W.carrier := fun i => h i + (1 : ℤ) • η i
  have hη : ∀ i, η i ∈ W.deg (F.degree i + (n + 1)) := fun i => by
    dsimp only [η]
    split
    next e =>
      have := hw ⟨i, e⟩
      rwa [show q + 1 + n + 1 = F.degree i + (n + 1) by rw [e]; ring] at this
    next =>
      by_cases e : F.degree i = q + 1 - 1
      · have := zsmul_mem (AddSubgroup.mem_inf.1 (hψ i e)).1 (n.negOnePow : ℤ)
        rwa [show q + 1 + n = F.degree i + (n + 1) by rw [e]; ring] at this
      · rw [hψ0 i e, smul_zero]
        exact zero_mem _
  have hηlow : ∀ i, F.degree i < q → η i = 0 := fun i hi => by
    dsimp only [η]
    rw [dif_neg (by omega), hψ0 i (by omega), smul_zero]
  refine ⟨h', fun i => add_mem (hh i) (zsmul_mem (hη i) _), fun i hi => ?_, fun i hi => ?_⟩
  · simp [h', hηlow i hi]
  · rcases hi.lt_or_eq with hi' | hi'
    · have he : W.d (η i) = 0 := by
        dsimp only [η]
        rw [dif_neg (by omega)]
        by_cases e : F.degree i = q + 1 - 1
        · rw [map_zsmul, show W.d (ψ i) = 0 from (AddSubgroup.mem_inf.1 (hψ i e)).2, smul_zero]
        · rw [hψ0 i e, smul_zero, map_zero]
      have e₀ : F.extendDeg (n + 1) η (F.differential i) = 0 := by
        refine (extendDeg_congr (n + 1) (v' := fun _ => 0) _ fun j hj =>
          hηlow j (by have := degree_lt_of_differential hA hj; omega)).trans ?_
        refine (apply_congr (extendDeg_mem _ fun _ => zero_mem _) (zero_mem _) _ fun j _ => ?_).trans
          rfl
        rw [extendDeg_gen]
        rfl
      rw [HomotopyAt, extendDeg_add_zsmul, one_smul, show h' i = h i + (1 : ℤ) • η i from rfl,
        one_smul, map_add, he, add_zero, hlow i (by omega), e₀, add_zero]
    · have hdi := hdw ⟨i, hi'⟩
      have e₁ : F.extendDeg (n + 1) η (F.differential i) =
          (n.negOnePow : ℤ) • F.extendDeg 0 ψ (F.differential i) := by
        have e₂ : F.extendDeg (n + 1) η (F.differential i) =
            F.extendDeg (n + 1) (fun j => (0 : W.carrier) + (n.negOnePow : ℤ) • ψ j)
              (F.differential i) :=
          extendDeg_congr (n + 1) _ fun j hj => by
            have := degree_lt_of_differential hA hj
            rw [zero_add]
            exact dif_neg (by omega)
        rw [e₂, extendDeg_add_zsmul, extendDeg_eq_extendDeg_zero (n + 1) ψ _ fun j hj => by
          have e : F.degree j = q + 1 - 1 := by_contra fun e => hj (hψ0 j e)
          have := F.differential_mem i j
          rwa [hi', e, sub_self] at this]
        refine add_eq_right.2 ?_
        refine (apply_congr (extendDeg_mem _ fun _ => zero_mem _) (zero_mem _) _
          fun j _ => ?_).trans rfl
        rw [extendDeg_gen]
        rfl
      rw [HomotopyAt, extendDeg_add_zsmul, one_smul, show h' i = h i + (1 : ℤ) • η i from rfl,
        one_smul, map_add, show η i = w ⟨i, hi'⟩ from dif_pos hi', hdi,
        show φ i = ε (F.gen i).val from if_pos hi', hεgen, e₁, smul_add, smul_smul,
        ← Units.val_mul, Int.negOnePow_succ, neg_mul, Int.units_mul_self]
      simp only [Units.val_neg, Units.val_one, neg_smul, one_smul]
      abel

include hA in
/-- A homotopy given on the generators of degree at most `q₀` extends, keeping its values below
degree `q₀`, when the cocycles of higher degrees are coboundaries. -/
theorem exists_homD_eq {q₀ : ℤ} (hq : ∀ q, q₀ < q → F.LiftsCocycles W n q)
    {h₀ : F.toDGModule.carrier →+ W.carrier} (hh₀ : h₀ ∈ gradedHom F.toDGModule W (n + 1))
    (heq : ∀ i, F.degree i ≤ q₀ →
      homD F.toDGModule W (n + 1) h₀ (F.gen i).val = a.1 (F.gen i).val) :
    ∃ h ∈ gradedHom F.toDGModule W (n + 1), homD F.toDGModule W (n + 1) h = a.1 ∧
      ∀ i, F.degree i < q₀ → h (F.gen i).val = h₀ (F.gen i).val := by
  let Stage (m : ℕ) := {h : F.basis → W.carrier //
    (∀ i, h i ∈ W.deg (F.degree i + (n + 1))) ∧ ∀ i, F.degree i ≤ q₀ + m → HomotopyAt a h i}
  have hstep : ∀ (m : ℕ) (h : Stage m), ∃ h' : Stage (m + 1),
      ∀ i, F.degree i < q₀ + m → h'.1 i = h.1 i := fun m h => by
    obtain ⟨h', h₁, h₂, h₃⟩ := exists_extend_step hA (hq (q₀ + m + 1) (by omega)) h.2.1 h.2.2
    exact ⟨⟨h', h₁, fun i hi => h₃ i (by push_cast at hi; omega)⟩, h₂⟩
  choose next hnext using hstep
  have h₀' : ∀ i, F.degree i ≤ q₀ + ((0 : ℕ) : ℤ) →
      HomotopyAt a (fun j => h₀ (F.gen j).val) i := fun i hi => by
    have h₁ := heq i (by omega)
    rw [homD_apply, F.d_gen, sub_eq_iff_eq_add] at h₁
    rw [HomotopyAt]
    refine h₁.trans (congrArg (fun t : W.carrier => a.1 (F.gen i).val +
      ((n + 1).negOnePow : ℤ) • t) ?_)
    exact apply_congr hh₀ (extendDeg_mem _ fun j => hh₀.1 (F.gen j).mem) _
      fun j _ => (extendDeg_gen (n + 1) (fun j => h₀ (F.gen j).val) j).symm
  let st : ∀ m, Stage m := fun m => Nat.rec (motive := Stage)
    ⟨fun j => h₀ (F.gen j).val, fun j => hh₀.1 (F.gen j).mem, h₀'⟩ next m
  have hstable : ∀ i (m m' : ℕ), m ≤ m' → F.degree i < q₀ + m → (st m').1 i = (st m).1 i := by
    intro i m m' hm hi
    induction m' , hm using Nat.le_induction with
    | base => rfl
    | succ l hl ih => exact (hnext l (st l) i (by omega)).trans ih
  let N : F.basis → ℕ := fun i => (F.degree i - q₀ + 1).toNat
  let fin : F.basis → W.carrier := fun i => (st (N i)).1 i
  refine ⟨F.extendDeg (n + 1) fin, extendDeg_mem _ fun i => (st (N i)).2.1 i, ?_, fun i hi => ?_⟩
  · have hm := homD_mem F.toDGModule W (extendDeg_mem (n + 1) fun i => (st (N i)).2.1 i)
    rw [add_sub_cancel_right] at hm
    refine AddMonoidHom.ext fun x => apply_congr hm a.2.1 _ fun i _ => ?_
    have hfin : HomotopyAt a (st (N i)).1 i := (st (N i)).2.2 i (by simp only [N]; omega)
    rw [homD_apply, F.d_gen, extendDeg_gen, hfin,
      extendDeg_congr (n + 1) (v := fin) (v' := (st (N i)).1) (F.differential i) fun j hj => ?_,
      add_sub_cancel_right]
    have hji := degree_lt_of_differential hA hj
    exact (hstable j (N j) (N i) (Int.toNat_le_toNat (by omega)) (by simp only [N]; omega)).symm
  · rw [extendDeg_gen]
    exact hstable i 0 (N i) (Nat.zero_le _) (by push_cast; omega)

end DerivedGeometry.SemifreeModule
