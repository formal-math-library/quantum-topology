/-
Triangular coordinates in which finitely many linear maps are monomials times units.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Triangular sectors

For a frame `θ` of `Fin m → E` the point with triangular coordinates `ρ` is
`ρ₀ • (θ₀ + ρ₁ • (θ₁ + ⋯))`.  Finitely many non-zero linear maps become, on each of finitely many
such sectors covering almost all of a ball, a monomial `ρ₀ ⋯ ρⱼ` times a polynomial bounded away
from zero.  The monomials divide one another, so quotients of two of the maps extend smoothly to
the closed sector: this resolves an arrangement of subspaces.

## Main results

* `TriangularSectors.exists_cover`: **the sectors of finitely many linear maps.**
-/

open Set
open scoped ContDiff

noncomputable section

namespace TriangularSectors

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The monomial `ρ₀ ⋯ ρⱼ`. -/
def monomial : ∀ {m : ℕ}, Fin m → (Fin m → ℝ) → ℝ
  | 0, j, _ => j.elim0
  | _ + 1, j, ρ => Fin.cases (ρ 0) (fun j' => ρ 0 * monomial j' (Fin.tail ρ)) j

/-- The point with triangular coordinates `ρ` in the frame `θ`. -/
def point : ∀ {m : ℕ}, (Fin m → E) → (Fin m → ℝ) → E
  | 0, _, _ => 0
  | _ + 1, θ, ρ => ρ 0 • (θ 0 + point (Fin.tail θ) (Fin.tail ρ))

@[simp] theorem monomial_zero {m : ℕ} (ρ : Fin (m + 1) → ℝ) : monomial 0 ρ = ρ 0 := by
  simp [monomial]

@[simp] theorem monomial_succ {m : ℕ} (j : Fin m) (ρ : Fin (m + 1) → ℝ) :
    monomial j.succ ρ = ρ 0 * monomial j (Fin.tail ρ) := by
  simp [monomial]

theorem point_succ {m : ℕ} (θ : Fin (m + 1) → E) (ρ : Fin (m + 1) → ℝ) :
    point θ ρ = ρ 0 • (θ 0 + point (Fin.tail θ) (Fin.tail ρ)) :=
  rfl

theorem monomial_pos : ∀ {m : ℕ} (j : Fin m) {ρ : Fin m → ℝ}, (∀ i, 0 < ρ i) → 0 < monomial j ρ
  | 0, j, _, _ => j.elim0
  | m + 1, j, ρ, h => by
    obtain rfl | ⟨j, rfl⟩ := j.eq_zero_or_eq_succ
    · simpa using h 0
    · simpa using mul_pos (h 0) (monomial_pos j (ρ := Fin.tail ρ) fun i => h i.succ)

theorem map_point {E' : Type*} [AddCommGroup E'] [Module ℝ E'] (L : E →ₗ[ℝ] E') :
    ∀ {m : ℕ} (θ : Fin m → E) (ρ : Fin m → ℝ), L (point θ ρ) = point (L ∘ θ) ρ
  | 0, _, _ => map_zero L
  | m + 1, θ, ρ => by
    rw [point_succ, point_succ, map_smul, map_add, map_point L]
    rfl

theorem monomial_nonneg : ∀ {m : ℕ} (j : Fin m) {ρ : Fin m → ℝ}, (∀ i, 0 ≤ ρ i) →
    0 ≤ monomial j ρ
  | 0, j, _, _ => j.elim0
  | m + 1, j, ρ, h => by
    obtain rfl | ⟨j, rfl⟩ := j.eq_zero_or_eq_succ
    · simpa using h 0
    · simpa using mul_nonneg (h 0) (monomial_nonneg j (ρ := Fin.tail ρ) fun i => h i.succ)

theorem contDiff_tail {m : ℕ} : ContDiff ℝ ∞ (Fin.tail : (Fin (m + 1) → ℝ) → Fin m → ℝ) :=
  contDiff_pi.2 fun k => contDiff_apply ℝ ℝ k.succ

theorem contDiff_monomial : ∀ {m : ℕ} (j : Fin m), ContDiff ℝ ∞ (monomial j)
  | 0, j => j.elim0
  | m + 1, j => by
    obtain rfl | ⟨j, rfl⟩ := j.eq_zero_or_eq_succ
    · rw [show monomial (0 : Fin (m + 1)) = fun ρ => ρ 0 from funext monomial_zero]
      exact contDiff_apply ℝ ℝ 0
    · rw [show monomial j.succ = fun ρ : Fin (m + 1) → ℝ => ρ 0 * monomial j (Fin.tail ρ) from
        funext (monomial_succ j)]
      exact (contDiff_apply ℝ ℝ 0).mul ((contDiff_monomial j).comp contDiff_tail)

/-- The quotient of two monomials is the monomial of the coordinates between them. -/
theorem exists_monomial_eq_mul : ∀ {m : ℕ} (i j : Fin m), i ≤ j →
    ∃ q : (Fin m → ℝ) → ℝ, ContDiff ℝ ∞ q ∧ (∀ ρ, (∀ l, 0 ≤ ρ l) → 0 ≤ q ρ) ∧
      (∀ ρ, (∀ l, 0 < ρ l) → 0 < q ρ) ∧ ∀ ρ, monomial j ρ = monomial i ρ * q ρ
  | 0, i, _, _ => i.elim0
  | m + 1, i, j, hij => by
    obtain rfl | ⟨i, rfl⟩ := i.eq_zero_or_eq_succ
    · obtain rfl | ⟨j, rfl⟩ := j.eq_zero_or_eq_succ
      · exact ⟨fun _ => 1, contDiff_const, fun _ _ => zero_le_one, fun _ _ => one_pos,
          fun ρ => (mul_one _).symm⟩
      · exact ⟨fun ρ => monomial j (Fin.tail ρ), (contDiff_monomial j).comp contDiff_tail,
          fun ρ h => monomial_nonneg j fun k => h k.succ,
          fun ρ h => monomial_pos j fun k => h k.succ, fun ρ => by simp⟩
    · obtain ⟨j, rfl⟩ := (j.eq_zero_or_eq_succ).resolve_left fun hj =>
        (Fin.succ_ne_zero i) (le_antisymm (hj ▸ hij) (Fin.zero_le _))
      obtain ⟨q, hq, hq0, hq1, hqe⟩ := exists_monomial_eq_mul i j (Fin.succ_le_succ_iff.1 hij)
      exact ⟨fun ρ => q (Fin.tail ρ), hq.comp contDiff_tail,
        fun ρ h => hq0 _ fun k => h k.succ, fun ρ h => hq1 _ fun k => h k.succ,
        fun ρ => by simp [hqe, mul_assoc]⟩

theorem contDiff_point {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ {m : ℕ} (θ : Fin m → E), ContDiff ℝ ∞ (point θ)
  | 0, _ => contDiff_const
  | m + 1, θ => (contDiff_apply ℝ ℝ (0 : Fin (m + 1))).smul (contDiff_const.add
      ((contDiff_point (Fin.tail θ)).comp contDiff_tail))

/-- The continuous linear map inserting a zero at `i`. -/
def insertZero {m : ℕ} (i : Fin (m + 1)) : (Fin m → ℝ) →L[ℝ] Fin (m + 1) → ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => i.insertNth 0 z
      map_add' := fun z z' => by
        ext l; refine Fin.succAboveCases i ?_ (fun k => ?_) l <;> simp
      map_smul' := fun c z => by
        ext l; refine Fin.succAboveCases i ?_ (fun k => ?_) l <;> simp }

@[simp] theorem insertZero_apply_same {m : ℕ} (i : Fin (m + 1)) (z : Fin m → ℝ) :
    insertZero i z i = 0 := by
  simp [insertZero]

@[simp] theorem insertZero_apply_succAbove {m : ℕ} (i : Fin (m + 1)) (z : Fin m → ℝ) (k : Fin m) :
    insertZero i z (i.succAbove k) = z k := by
  simp [insertZero]

/-- The continuous linear map leaving out the coordinate `i`. -/
def removeAt {m : ℕ} (i : Fin (m + 1)) : (Fin (m + 1) → ℝ) →L[ℝ] Fin m → ℝ :=
  ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (i.succAbove k)

theorem insertZero_removeAt {m : ℕ} (i : Fin (m + 1)) {z : Fin (m + 1) → ℝ} (hz : z i = 0) :
    insertZero i (removeAt i z) = z := by
  ext l
  refine Fin.succAboveCases i ?_ (fun k => ?_) l <;> simp [hz, removeAt]

/-- **The sectors of finitely many linear maps.** Finitely many non-zero linear maps `L a` on
`Fin m → ℝ` are, on finitely many triangular sectors, monomials times smooth functions bounded
away from zero; the sectors cover the ball of radius `R` outside finitely many hyperplanes, and
their coordinates are unique where they are positive. -/
theorem exists_cover : ∀ {m : ℕ} {κ : Type} [Finite κ] {F : κ → Type*}
    [∀ a, NormedAddCommGroup (F a)] [∀ a, NormedSpace ℝ (F a)]
    (L : ∀ a, (Fin m → ℝ) →L[ℝ] F a), (∀ a, L a ≠ 0) → ∀ R : ℝ,
    ∃ (D : Type) (_ : Fintype D) (θ : D → Fin m → Fin m → ℝ) (j : D → κ → Fin m)
      (u : ∀ _d : D, ∀ a, (Fin m → ℝ) → F a) (c B : ℝ)
      (Z : Set ((Fin m → ℝ) →L[ℝ] ℝ)),
      0 < c ∧ Z.Finite ∧ (∀ f ∈ Z, f ≠ 0) ∧
      (∀ d, InjOn (point (θ d)) {ρ | ∀ i, 0 < ρ i}) ∧
      (∀ d a, ContDiff ℝ ∞ (u d a)) ∧
      (∀ d a ρ, L a (point (θ d) ρ) = monomial (j d a) ρ • u d a ρ) ∧
      ∀ x, ‖x‖ ≤ R → (∀ f ∈ Z, f x ≠ 0) →
        ∃ d ρ, (∀ i, 0 < ρ i ∧ ρ i ≤ B) ∧ (∀ a, c ≤ ‖u d a ρ‖) ∧ point (θ d) ρ = x := by
  intro m
  induction m with
  | zero =>
    intro κ _ F _ _ L hL R
    have : IsEmpty κ := ⟨fun a => hL a (ContinuousLinearMap.ext fun x => by
      rw [Subsingleton.elim x 0, map_zero, zero_apply])⟩
    exact ⟨PUnit, inferInstance, fun _ i => i.elim0, fun _ a => isEmptyElim a,
      fun _ a => isEmptyElim a, 1, 0, ∅, one_pos, finite_empty, fun f hf => hf.elim,
      fun _ x _ y _ _ => Subsingleton.elim x y, fun _ a => isEmptyElim a,
      fun _ a => isEmptyElim a, fun x _ _ => ⟨⟨⟩, fun i => i.elim0, fun i => i.elim0,
        fun a => isEmptyElim a, Subsingleton.elim _ _⟩⟩
  | succ m ih =>
    intro κ hκ F _ _ L hL R
    classical
    let S : Set (Fin (m + 1) → ℝ) := Metric.sphere 0 1
    have hi : ∀ e : S, ∃ i, |(e : Fin (m + 1) → ℝ) i| = 1 := fun e => by
      obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ
        (fun i => |(e : Fin (m + 1) → ℝ) i|) ⟨0, Finset.mem_univ _⟩
      refine ⟨i, le_antisymm ?_ ?_⟩
      · have h := norm_le_pi_norm (e : Fin (m + 1) → ℝ) i
        rwa [mem_sphere_zero_iff_norm.1 e.2, Real.norm_eq_abs] at h
      · rw [← mem_sphere_zero_iff_norm.1 e.2]
        exact (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun l => hi l (Finset.mem_univ _)
    choose pv hpv using hi
    -- the scale on which the maps not vanishing at a centre stay away from zero
    have hδ : ∀ e : S, ∃ δ > (0 : ℝ), δ ≤ 1 / 2 ∧
        ∀ a, L a e ≠ 0 → ‖L a‖ * δ ≤ ‖L a e‖ / 2 := fun e => by
      have := Fintype.ofFinite κ
      have hev : ∀ a, ∀ᶠ δ in nhds (0 : ℝ), L a e ≠ 0 → ‖L a‖ * δ ≤ ‖L a e‖ / 2 := fun a => by
        by_cases h : L a e = 0
        · exact .of_forall fun δ h' => absurd h h'
        · filter_upwards [((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0
            (mul_zero ‖L a‖)).eventually (ge_mem_nhds (half_pos (norm_pos_iff.2 h)))] with δ hδ _
          exact hδ
      obtain ⟨δ, hδ, hδ'⟩ := ((Filter.eventually_all.2 hev).and
        (ge_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).filter_mono
          (nhdsWithin_le_nhds (s := Ioi 0)) |>.and self_mem_nhdsWithin |>.exists
      exact ⟨δ, hδ', hδ.2, hδ.1⟩
    choose δ hδ hδ2 hδL using hδ
    let κ' : S → Type := fun e => {a // L a e = 0}
    let L' : ∀ e, ∀ a : κ' e, (Fin m → ℝ) →L[ℝ] F a.1 := fun e a =>
      (L a.1).comp (insertZero (pv e))
    have hL' : ∀ e (a : κ' e), L' e a ≠ 0 := fun e a h => hL a.1 <| by
      ext x
      obtain ⟨e', he⟩ : ∃ c : ℝ, c * (e : Fin (m + 1) → ℝ) (pv e) = x (pv e) :=
        ⟨x (pv e) / (e : Fin (m + 1) → ℝ) (pv e), div_mul_cancel₀ _ fun h0 => by
          simpa [h0] using hpv e⟩
      have hz : (x - e' • (e : Fin (m + 1) → ℝ)) (pv e) = 0 := by simp [he]
      have := congrArg (fun f => f (removeAt (pv e) (x - e' • (e : Fin (m + 1) → ℝ)))) h
      simp only [L', ContinuousLinearMap.comp_apply, zero_apply] at this
      rw [insertZero_removeAt _ hz, map_sub, map_smul, a.2, smul_zero, sub_zero] at this
      simpa using this
    choose D hD θ j u c B Z hc hZ hZ0 hinj hu heq hcov using
      fun e => ih (L' e) (hL' e) (δ e)
    obtain ⟨t, ht⟩ := (isCompact_sphere (0 : Fin (m + 1) → ℝ) 1).elim_finite_subcover
      (fun e : S => Metric.ball (e : Fin (m + 1) → ℝ) (δ e / 3)) (fun _ => Metric.isOpen_ball)
      fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (by linarith [hδ ⟨x, hx⟩])⟩
    let proj' : S → (Fin (m + 1) → ℝ) →L[ℝ] Fin m → ℝ := fun e =>
      (removeAt (pv e)).comp (ContinuousLinearMap.id ℝ _ -
        ((e : Fin (m + 1) → ℝ) (pv e) • ContinuousLinearMap.proj (pv e) :
          (Fin (m + 1) → ℝ) →L[ℝ] ℝ).smulRight (e : Fin (m + 1) → ℝ))
    have := Fintype.ofFinite κ
    -- one lower bound for all centres
    let cc : (Σ e : t, D e.1) × Option κ → ℝ := fun p => match p.2 with
      | none => c p.1.1
      | some a => if L a p.1.1 = 0 then 1 else ‖L a p.1.1‖ / 2
    obtain ⟨c₀, hc₀, hc₀le⟩ : ∃ c₀ > (0 : ℝ), ∀ p, c₀ ≤ cc p := by
      have hpos : ∀ p, 0 < cc p := fun p => by
        rcases p with ⟨p, _ | a⟩
        · exact hc _
        · simp only [cc]
          split
          · exact one_pos
          · exact half_pos (norm_pos_iff.2 ‹_›)
      obtain ⟨c₀, h, h'⟩ := ((Filter.eventually_all.2 fun p => ge_mem_nhds (hpos p)).filter_mono
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and self_mem_nhdsWithin |>.exists
      exact ⟨c₀, h', h⟩
    obtain ⟨B₀, hB₀⟩ := Finite.bddAbove_range fun e : t => B e.1
    have hDfin : Fintype (Σ e : t, D e.1) := by
      haveI : ∀ e : t, Fintype (D e.1) := fun e => hD e.1
      infer_instance
    let θ' : (Σ e : t, D e.1) → Fin (m + 1) → Fin (m + 1) → ℝ := fun d =>
      Fin.cons (d.1.1 : Fin (m + 1) → ℝ) fun i => insertZero (pv d.1.1) (θ d.1.1 d.2 i)
    let j' : (Σ e : t, D e.1) → κ → Fin (m + 1) := fun d a =>
      if h : L a d.1.1 = 0 then (j d.1.1 d.2 ⟨a, h⟩).succ else 0
    let u' : ∀ _d : (Σ e : t, D e.1), ∀ a, (Fin (m + 1) → ℝ) → F a := fun d a ρ =>
      if h : L a d.1.1 = 0 then u d.1.1 d.2 ⟨a, h⟩ (Fin.tail ρ) else
        L a d.1.1 + L a (insertZero (pv d.1.1) (point (θ d.1.1 d.2) (Fin.tail ρ)))
    let Z' : Set ((Fin (m + 1) → ℝ) →L[ℝ] ℝ) := ⋃ e ∈ t,
      insert (ContinuousLinearMap.proj (pv e))
        ((fun f : (Fin m → ℝ) →L[ℝ] ℝ => f.comp (proj' e)) '' Z e)
    refine ⟨Σ e : t, D e.1, hDfin, θ', j', u', c₀, max R B₀, Z', hc₀,
      t.finite_toSet.biUnion fun e _ => ((hZ e).image _).insert _, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Z', mem_iUnion, mem_insert_iff, mem_image]
      rintro f ⟨e, -, rfl | ⟨g, hg, rfl⟩⟩ h
      · simpa using congrArg (fun f => f (Pi.single (pv e) 1)) h
      · refine hZ0 e g hg (ContinuousLinearMap.ext fun z => ?_)
        have := congrArg (fun f => f (insertZero (pv e) z)) h
        have hz : removeAt (pv e) (insertZero (pv e) z) = z := by ext k; simp [removeAt]
        simpa [proj', hz] using this
    · intro d ρ hρ ρ' hρ' h
      have hp : ∀ ρ : Fin (m + 1) → ℝ, point (Fin.cons (d.1.1 : Fin (m + 1) → ℝ)
          fun i => insertZero (pv d.1.1) (θ d.1.1 d.2 i)) ρ = ρ 0 • ((d.1.1 : Fin (m + 1) → ℝ) +
            insertZero (pv d.1.1) (point (θ d.1.1 d.2) (Fin.tail ρ))) := fun ρ => by
        rw [point_succ, Fin.cons_zero, Fin.tail_cons]
        exact congrArg (fun v => ρ 0 • (_ + v))
          (map_point (insertZero (pv d.1.1)).toLinearMap _ _).symm
      rw [hp, hp] at h
      have hne : (d.1.1 : Fin (m + 1) → ℝ) (pv d.1.1) ≠ 0 := fun h0 => by
        simpa [h0] using hpv d.1.1
      have h0 : ρ 0 = ρ' 0 := mul_right_cancel₀ hne (by
        simpa using congrFun h (pv d.1.1))
      rw [← h0] at h
      have h1 := congrArg (removeAt (pv d.1.1)) (add_left_cancel
        (smul_right_injective _ (hρ 0).ne' h))
      have hr : ∀ z, removeAt (pv d.1.1) (insertZero (pv d.1.1) z) = z := fun z => by
        ext k; simp [removeAt]
      rw [hr, hr] at h1
      have h2 := hinj d.1.1 d.2 (fun i => hρ i.succ) (fun i => hρ' i.succ) h1
      rw [← Fin.cons_self_tail ρ, ← Fin.cons_self_tail ρ', h0]
      exact congrArg (Fin.cons (α := fun _ => ℝ) (ρ' 0)) h2
    · intro d a
      by_cases h : L a d.1.1 = 0
      · simp only [u', dif_pos h]
        exact (hu _ _ _).comp contDiff_tail
      · simp only [u', dif_neg h]
        exact contDiff_const.add ((L a).contDiff.comp ((insertZero _).contDiff.comp
          ((contDiff_point _).comp contDiff_tail)))
    · intro d a ρ
      have hp : point (Fin.cons (d.1.1 : Fin (m + 1) → ℝ)
          fun i => insertZero (pv d.1.1) (θ d.1.1 d.2 i)) ρ = ρ 0 • ((d.1.1 : Fin (m + 1) → ℝ) +
            insertZero (pv d.1.1) (point (θ d.1.1 d.2) (Fin.tail ρ))) := by
        rw [point_succ, Fin.cons_zero, Fin.tail_cons]
        exact congrArg (fun v => ρ 0 • (_ + v))
          (map_point (insertZero (pv d.1.1)).toLinearMap _ _).symm
      rw [hp, map_smul, map_add]
      by_cases h : L a d.1.1 = 0
      · simp only [u', j', dif_pos h, monomial_succ, mul_smul]
        rw [h, zero_add]
        exact congrArg (ρ 0 • ·) (heq d.1.1 d.2 ⟨a, h⟩ (Fin.tail ρ))
      · simp only [u', j', dif_neg h, monomial_zero]
    · intro x hxR hxZ
      have hx0 : x ≠ 0 := by
        rintro rfl
        obtain ⟨e, he, -⟩ : ∃ e ∈ t, True := by
          have : (Pi.single 0 1 : Fin (m + 1) → ℝ) ∈ Metric.sphere 0 1 := by
            simp [Pi.norm_single]
          obtain ⟨e, he, -⟩ := by simpa only [mem_iUnion, exists_prop] using ht this
          exact ⟨e, he, trivial⟩
        exact hxZ _ (mem_iUnion₂.2 ⟨e, he, mem_insert _ _⟩) (map_zero _)
      set r := ‖x‖ with hr
      have hr0 : 0 < r := norm_pos_iff.2 hx0
      have hxs : r⁻¹ • x ∈ Metric.sphere (0 : Fin (m + 1) → ℝ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr0,
          ← hr, inv_mul_cancel₀ hr0.ne']
      obtain ⟨e, het, hxe⟩ := by simpa only [mem_iUnion, exists_prop] using ht hxs
      set i := pv e
      set s := (e : Fin (m + 1) → ℝ) i
      have hs : s * s = 1 := by
        rw [← abs_mul_abs_self s, hpv e, one_mul]
      -- the coordinate along the centre
      set a : ℝ := (r⁻¹ • x) i * s with ha
      have hdist : ‖r⁻¹ • x - (e : Fin (m + 1) → ℝ)‖ < δ e / 3 := by
        simpa [dist_eq_norm] using hxe
      have ha1 : |a - 1| < δ e / 3 := by
        have : a - 1 = (r⁻¹ • x - (e : Fin (m + 1) → ℝ)) i * s := by
          rw [Pi.sub_apply, sub_mul, hs]
        rw [this, abs_mul, hpv e, mul_one]
        exact (norm_le_pi_norm (r⁻¹ • x - (e : Fin (m + 1) → ℝ)) i).trans_lt hdist
      have ha2 : a ≤ 1 := by
        refine (le_abs_self a).trans ?_
        rw [ha, abs_mul, hpv e, mul_one]
        have := norm_le_pi_norm (r⁻¹ • x) i
        rwa [mem_sphere_zero_iff_norm.1 hxs, Real.norm_eq_abs] at this
      have ha3 : 5 / 6 ≤ a := by linarith [abs_lt.1 ha1, hδ2 e]
      have haxi : r * a = x i * s := by
        rw [ha, Pi.smul_apply, smul_eq_mul]; field_simp
      set z : Fin (m + 1) → ℝ := a⁻¹ • (r⁻¹ • x) - (e : Fin (m + 1) → ℝ) with hz
      have hzi : z i = 0 := by
        rw [hz, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_eq_zero,
          inv_mul_eq_iff_eq_mul₀ (by linarith : a ≠ 0), ha]
        linear_combination (-(r⁻¹ • x) i) * hs
      have hzn : ‖z‖ ≤ δ e := by
        have : z = a⁻¹ • ((r⁻¹ • x - (e : Fin (m + 1) → ℝ)) + (1 - a) • (e : Fin (m + 1) → ℝ)) := by
          ext l
          simp only [hz, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          field_simp
          ring
        rw [this, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < a),
          inv_mul_le_iff₀ (by linarith)]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, mem_sphere_zero_iff_norm.1 e.2, mul_one, Real.norm_eq_abs, abs_sub_comm]
        nlinarith [hδ e]
      have hproj : ∀ f ∈ Z e, f (removeAt i z) ≠ 0 := fun f hf h0 => by
        refine hxZ _ (mem_iUnion₂.2 ⟨e, het, mem_insert_of_mem _ ⟨f, hf, rfl⟩⟩) ?_
        have : proj' e x = (r * a) • removeAt i z := by
          rw [← map_smul, hz, smul_sub, smul_smul, smul_smul,
            show r * a * a⁻¹ * r⁻¹ = 1 by field_simp, one_smul, haxi]
          simp [proj', i, s, mul_comm]
        change f (proj' e x) = 0
        rw [this, map_smul, h0, smul_zero]
      obtain ⟨d, ρ, hρ, hρc, hρx⟩ := hcov e (removeAt i z) ((pi_norm_le_iff_of_nonneg
        (hδ e).le).2 fun k => (norm_le_pi_norm z (i.succAbove k)).trans hzn) hproj
      refine ⟨⟨⟨e, het⟩, d⟩, Fin.cons (r * a) ρ, ?_, fun b => ?_, ?_⟩
      · refine Fin.cases ⟨?_, ?_⟩ fun k => ⟨?_, ?_⟩
        · simpa using mul_pos hr0 (lt_of_lt_of_le (by norm_num) ha3)
        · rw [Fin.cons_zero]
          exact ((mul_le_mul_of_nonneg_left ha2 hr0.le).trans (by simpa using hxR)).trans
            (le_max_left R B₀)
        · simpa using (hρ k).1
        · rw [Fin.cons_succ]
          exact (hρ k).2.trans ((hB₀ ⟨⟨e, het⟩, rfl⟩).trans (le_max_right R B₀))
      · by_cases h : L b e = 0
        · simp only [u', dif_pos h, Fin.tail_cons]
          exact (hc₀le (⟨⟨e, het⟩, d⟩, none)).trans (hρc ⟨b, h⟩)
        · have he : point (θ e d) (Fin.tail (Fin.cons (r * a) ρ : Fin (m + 1) → ℝ)) =
              removeAt i z := by rw [Fin.tail_cons, hρx]
          simp only [u', dif_neg h]
          rw [he, insertZero_removeAt _ hzi]
          have h₁ := hc₀le (⟨⟨e, het⟩, d⟩, some b)
          simp only [cc, if_neg h] at h₁
          have h₂ : ‖L b z‖ ≤ ‖L b e‖ / 2 := ((L b).le_opNorm z).trans
            ((mul_le_mul_of_nonneg_left hzn (norm_nonneg _)).trans (hδL e b h))
          have h₃ := norm_sub_le (L b e + L b z) (L b z)
          rw [add_sub_cancel_right] at h₃
          linarith
      · simp only [θ']
        rw [point_succ, Fin.cons_zero, Fin.cons_zero, Fin.tail_cons, Fin.tail_cons,
          ← show insertZero i (point (θ e d) ρ) =
            point (fun k => insertZero i (θ e d k)) ρ from
              map_point (insertZero i).toLinearMap _ _, hρx, insertZero_removeAt _ hzi, hz,
          add_sub_cancel, smul_smul, smul_smul, show r * a * a⁻¹ * r⁻¹ = 1 by field_simp, one_smul]

end TriangularSectors
