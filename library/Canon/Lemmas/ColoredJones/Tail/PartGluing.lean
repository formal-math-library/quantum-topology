/-
The vertex sum of a code, summed first over a two-ended part.
-/
import Canon.Lemmas.ColoredJones.Tail.TwoEndedPart

/-!
# Gluing a two-ended part to the rest of a code

In a state the two counts at the ends of a two-ended part add up to `N`, so the sum of the weights
of the states is a sum over the count `x` at the cut of the state sum of the part times that of
the rest.

## Main definitions

* `Diagram.PD.partTurn`: a turning with the two ends of a part left out.
* `Diagram.PD.restSum`: the state sum of the crossings outside a part.

## Main results

* `Diagram.PD.sum_vertexWeight_eq_sum_prod`: the sum over the states as a sum over all counts.
* `Diagram.PD.sum_arcValues_eq_sum_partSum`, `Diagram.PD.sum_vertexWeight_eq_sum_partSum`:
  the gluing.
-/

open Finset ColoredJones.Tail

namespace Diagram

namespace PD

variable {R : Type*} [CommRing R]

/-- A turning with the two ends of a part left out. -/
def partTurn (D : PD) (τ : D.Dart → ℤ) (u v : D.Dart) (y : D.Dart) : ℤ :=
  if y = u ∨ y = v then 0 else τ y

/-- The counts that are complementary along every arc. -/
def arcValues (D : PD) (N : ℕ) : Finset (D.Dart → ℤ) :=
  (Fintype.piFinset fun _ : D.Dart => Icc (0 : ℤ) N).filter fun m =>
    ∀ d, m (D.edge d) = N - m d

/-- The counts outside a part with the value `x` next to the cut at `u`. -/
def outsideValues (D : PD) (L : Finset D.Crossing) (N : ℕ) (u v : D.Dart) (x : ℤ) :
    Finset (D.Dart → ℤ) :=
  (Fintype.piFinset fun _ : D.Dart => Icc (0 : ℤ) N).filter fun m =>
    (∀ d, d.1 ∈ L → m d = 0) ∧ (∀ d, d.1 ∉ L → (D.edge d).1 ∉ L → m (D.edge d) = N - m d) ∧
      ((D.edge u).1 ∉ L → m (D.edge u) = x) ∧ ((D.edge v).1 ∉ L → m (D.edge v) = N - x)

/-- The state sum of the crossings outside a part. -/
noncomputable def restSum (D : PD) (L : Finset D.Crossing) (η A : Rˣ)
    (φ : PowerSeries ℤ →+* R) (N : ℕ) (τ : D.Dart → ℤ) (u v : D.Dart) (x : ℤ) : R :=
  ∑ m ∈ D.outsideValues L N u v x,
    ((η ^ ∑ d with d.1 ∉ L, τ d * m d : Rˣ) : R) *
      ∏ c ∈ univ \ L, D.localWeight η A φ N m c

variable {D : PD} (η A : Rˣ) (φ : PowerSeries ℤ →+* R)

/-- **The sum over the states is the sum over all complementary counts of the products of the
weights of the crossings.** -/
theorem sum_vertexWeight_eq_sum_prod (τ : D.Dart → ℤ) (N : ℕ) :
    ∑ m ∈ D.vertexStates N, D.vertexWeight η A φ τ N m =
      ∑ m ∈ D.arcValues N,
        ((η ^ ∑ d, τ d * m d : Rˣ) : R) * ∏ c, D.localWeight η A φ N m c := by
  classical
  have hsub : (D.vertexStates N).image (fun m d => (m d : ℤ)) ⊆ D.arcValues N := by
    intro f hf
    obtain ⟨m, hm, rfl⟩ := mem_image.1 hf
    obtain ⟨he, -, -⟩ := D.mem_vertexStates.1 hm
    simp only [arcValues, mem_filter, Fintype.mem_piFinset, mem_Icc]
    exact ⟨fun d => by have := he d; omega, fun d => by have := he d; omega⟩
  rw [← sum_subset hsub fun f hf hn => ?_, sum_image fun m _ m' _ e => ?_]
  · exact sum_congr rfl fun m hm => by
      rw [D.vertexWeight_eq_prod_localWeight η A φ τ hm, mul_comm]
  · funext d
    exact_mod_cast congrFun e d
  · by_contra h
    refine hn (mem_image.2 ⟨fun d => (f d).toNat, ?_, ?_⟩)
    · simp only [arcValues, mem_filter, Fintype.mem_piFinset, mem_Icc] at hf
      have hne : ∀ c, D.localWeight η A φ N f c ≠ 0 := fun c e =>
        h (by rw [prod_eq_zero (mem_univ c) e, mul_zero])
      refine D.mem_vertexStates.2 ⟨fun d => ?_, fun c => ?_, fun c => ?_⟩
      · have := hf.2 d
        have := hf.1 d
        have := hf.1 (D.edge d)
        omega
      · have e : ((∑ i : ZMod 4, (f (c, i)).toNat : ℕ) : ℤ) = 2 * N := by
          rw [Nat.cast_sum, ← (D.le_of_localWeight_ne_zero (hne c)).2.1]
          exact sum_congr rfl fun i _ => Int.toNat_of_nonneg (hf.1 _).1
        exact_mod_cast e
      · have e : (N : ℤ) ≤ ((D.underSum (fun d => (f d).toNat) c : ℕ) : ℤ) := by
          rw [cast_underSum, show (fun d : D.Dart => ((f d).toNat : ℤ)) = f from
            funext fun d => Int.toNat_of_nonneg (hf.1 d).1]
          exact (D.le_of_localWeight_ne_zero (hne c)).2.2
        exact_mod_cast e
    · simp only [arcValues, mem_filter, Fintype.mem_piFinset, mem_Icc] at hf
      exact funext fun d => Int.toNat_of_nonneg (hf.1 d).1

variable {L : Finset D.Crossing} {u v : D.Dart}

/-- An arc that enters a two-ended part ends at `u` or at `v`. -/
theorem IsTwoEnded.edge_eq_or (h : D.IsTwoEnded L u v) {d : D.Dart} (hd : d.1 ∉ L)
    (he : (D.edge d).1 ∈ L) : D.edge d = u ∨ D.edge d = v := by
  by_contra hne
  rw [not_or] at hne
  have := (h.closed _ he hne.1 hne.2).1
  rw [D.edge_edge] at this
  exact hd this

/-- If the arc at `u` stays in the part it ends at `v`. -/
theorem IsTwoEnded.edge_left (h : D.IsTwoEnded L u v) (he : (D.edge u).1 ∈ L) : D.edge u = v := by
  by_contra hne
  exact (h.closed _ he (D.edge_ne u) hne).2.1 (D.edge_edge u)

/-- If the arc at `v` stays in the part it ends at `u`. -/
theorem IsTwoEnded.edge_right (h : D.IsTwoEnded L u v) (he : (D.edge v).1 ∈ L) :
    D.edge v = u := by
  by_contra hne
  exact (h.closed _ he hne (D.edge_ne v)).2.2 (D.edge_edge v)

/-- The counts at the two ends of a part add up to `N` where the weights do not vanish. -/
theorem IsTwoEnded.add_eq_of_prod_ne_zero (h : D.IsTwoEnded L u v) {N : ℕ} {m : D.Dart → ℤ}
    (hm : ∀ y, y.1 ∈ L → y ≠ u → y ≠ v → m (D.edge y) = N - m y)
    (hne : ∏ c ∈ L, D.localWeight η A φ N m c ≠ 0) : m u + m v = N := by
  classical
  set T : Finset D.Dart := L ×ˢ (univ : Finset (ZMod 4)) with hT
  have hmem : ∀ y : D.Dart, y ∈ T ↔ y.1 ∈ L := fun y => by simp [hT]
  have htot : ∑ y ∈ T, (2 * m y - N) = 0 := by
    rw [hT, sum_product]
    refine sum_eq_zero fun c hc => ?_
    have hw : D.localWeight η A φ N m c ≠ 0 := fun e => hne (prod_eq_zero hc e)
    rw [sum_sub_distrib, ← mul_sum, (D.le_of_localWeight_ne_zero hw).2.1]
    simp
    ring
  have hu : u ∈ T := (hmem u).2 h.mem_left
  have hv : v ∈ T.erase u := mem_erase.2 ⟨h.ne.symm, (hmem v).2 h.mem_right⟩
  rw [← sum_erase_add _ _ hu, ← sum_erase_add _ _ hv] at htot
  have hz : ∑ y ∈ (T.erase u).erase v, (2 * m y - N) = 0 := by
    have hmem' : ∀ y, y ∈ (T.erase u).erase v ↔ y.1 ∈ L ∧ y ≠ u ∧ y ≠ v := fun y => by
      simp only [mem_erase, hmem]
      tauto
    refine sum_involution (fun y _ => D.edge y) (fun y hy => ?_) (fun y _ _ => D.edge_ne y)
      (fun y hy => ?_) fun y _ => D.edge_edge y
    · obtain ⟨h₁, h₂, h₃⟩ := (hmem' y).1 hy
      rw [hm y h₁ h₂ h₃]
      ring
    · obtain ⟨h₁, h₂, h₃⟩ := (hmem' y).1 hy
      obtain ⟨e₁, e₂, e₃⟩ := h.closed y h₁ h₂ h₃
      exact (hmem' _).2 ⟨e₁, e₂, e₃⟩
  rw [hz] at htot
  omega

/-- The counts on the map of a part from those on the code. -/
def toPartValues (D : PD) (L : Finset D.Crossing) (N : ℕ) (u v : D.Dart) (m : D.Dart → ℤ) :
    D.Dart ⊕ Bool → ℤ :=
  Sum.elim (fun d => if d.1 ∈ L then m d else 0) fun b => if b then N - m v else N - m u

/-- **Gluing a part to anything outside it.** -/
theorem sum_arcValues_eq_sum_partSum (h : D.IsTwoEnded L u v) (τ : D.Dart → ℤ) (N : ℕ)
    (F : (D.Dart → ℤ) → R) :
    ∑ m ∈ D.arcValues N, ((η ^ ∑ d, τ d * m d : Rˣ) : R) *
        ((∏ c ∈ L, D.localWeight η A φ N m c) * F fun d => if d.1 ∈ L then 0 else m d) =
      ∑ x ∈ Icc (0 : ℤ) N, ((η ^ (τ u * ((N : ℤ) - x) + τ v * x) : Rˣ) : R) *
        partSum h η A φ N (D.partTurn τ u v) x *
          ∑ m ∈ D.outsideValues L N u v x,
            ((η ^ ∑ d with d.1 ∉ L, τ d * m d : Rˣ) : R) * F m := by
  classical
  set t := D.partTurn τ u v with ht
  set P := partState h η A φ N t with hP
  have hflipL : ∀ y, y.1 ∈ L → y ≠ u → y ≠ v → P.flip (Sum.inl y) = Sum.inl (D.edge y) :=
    fun y hy h₁ h₂ => by simp [hP, partState, partFlipFun, hy, h₁, h₂]
  have hflipu : P.flip (Sum.inl u) = Sum.inr false := by simp [hP, partState, partFlipFun]
  have hflipv : P.flip (Sum.inl v) = Sum.inr true := by
    simp [hP, partState, partFlipFun, h.ne.symm]
  have hdead : ∀ y : D.Dart, y.1 ∉ L → P.flip (Sum.inl y) = Sum.inl y := fun y hy => by
    have e₁ : y ≠ u := fun e => hy (e ▸ h.mem_left)
    have e₂ : y ≠ v := fun e => hy (e ▸ h.mem_right)
    simp [hP, partState, partFlipFun, e₁, e₂, hy]
  have hlive : P.live = insert (Sum.inr false) (insert (Sum.inr true)
      ((univ.filter fun d : D.Dart => d.1 ∈ L).image Sum.inl)) := by
    ext y
    rw [ContractionState.mem_live]
    match y with
    | Sum.inl y =>
      by_cases hy : y.1 ∈ L
      · simp only [partFlip_inl_of_mem h η A φ N t hy, hP, ne_eq, not_false_iff, mem_insert,
          mem_image, mem_filter, mem_univ, true_and, true_iff]
        exact Or.inr (Or.inr ⟨y, hy, rfl⟩)
      · simp [hdead y hy, hy]
    | Sum.inr false => simp [hP, partState, partFlipFun]
    | Sum.inr true => simp [hP, partState, partFlipFun]
  have hwt : ∀ mp : D.Dart ⊕ Bool → ℤ,
      P.weight mp = ∏ c ∈ L, D.localWeight η A φ N (fun d => mp (Sum.inl d)) c := fun _ => rfl
  have hcons : ∀ m ∈ D.arcValues N, ∏ c ∈ L, D.localWeight η A φ N m c ≠ 0 →
      m u + m v = N := fun m hm hne =>
    h.add_eq_of_prod_ne_zero η A φ (fun y _ _ _ => (mem_filter.1 hm).2 y) hne
  rw [← sum_filter_of_ne (p := fun m : D.Dart → ℤ => m u + m v = N)
    fun m hm hne => hcons m hm fun e => hne (by rw [e, zero_mul, mul_zero])]
  have hR : ∀ x, ((η ^ (τ u * ((N : ℤ) - x) + τ v * x) : Rˣ) : R) *
      partSum h η A φ N t x * ∑ m ∈ D.outsideValues L N u v x,
        ((η ^ ∑ d with d.1 ∉ L, τ d * m d : Rˣ) : R) * F m =
      ∑ p ∈ ((P.values N (Sum.inr false) x).filter fun mp => mp (Sum.inl v) = x) ×ˢ
          D.outsideValues L N u v x,
        ((η ^ (τ u * ((N : ℤ) - x) + τ v * x) : Rˣ) : R) *
          (((η ^ ∑ y ∈ P.live, P.turn y * p.1 y : Rˣ) : R) * P.weight p.1) *
          (((η ^ ∑ d with d.1 ∉ L, τ d * p.2 d : Rˣ) : R) * F p.2) := by
    intro x
    rw [sum_product, partSum, ContractionState.stateSum, ← hP,
      mul_sum _ _ ((η ^ (τ u * ((N : ℤ) - x) + τ v * x) : Rˣ) : R), sum_mul, sum_filter]
    refine sum_congr rfl fun mp hmp => ?_
    split_ifs with hx
    · rw [mul_sum]
    · simp only [ContractionState.values, mem_filter] at hmp
      obtain ⟨-, -, hc, ha⟩ := hmp
      have hz : P.weight mp = 0 := by
        by_contra hne
        rw [hwt] at hne
        have := h.add_eq_of_prod_ne_zero η A φ (m := fun d => mp (Sum.inl d))
          (fun y h₀ h₁ h₂ => by
            have e := hc (Sum.inl y) (partFlip_inl_of_mem h η A φ N t h₀)
            rwa [hflipL y h₀ h₁ h₂] at e) hne
        have e := hc (Sum.inl u) (partFlip_inl_of_mem h η A φ N t h.mem_left)
        rw [hflipu, ha] at e
        exact hx (by linarith)
      rw [hz, mul_zero, mul_zero, zero_mul]
  rw [sum_congr rfl fun x _ => hR x, sum_sigma']
  refine sum_bij'
    (fun m _ => ⟨(N : ℤ) - m u, (D.toPartValues L N u v m,
      fun d => if d.1 ∈ L then 0 else m d)⟩)
    (fun q _ => fun d => if d.1 ∈ L then q.2.1 (Sum.inl d) else q.2.2 d) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    simp only [mem_filter, arcValues, Fintype.mem_piFinset, mem_Icc] at hm
    obtain ⟨⟨hr, hc⟩, huv⟩ := hm
    have hu := hr u
    have hv := hr v
    simp only [mem_sigma, mem_Icc, mem_product, mem_filter, ContractionState.values,
      outsideValues, Fintype.mem_piFinset]
    refine ⟨by omega, ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rintro (d | _ | _)
      · simp only [toPartValues, Sum.elim_inl]
        split_ifs
        · exact hr d
        · omega
      · simp only [toPartValues, Sum.elim_inr, Bool.false_eq_true, if_false]
        omega
      · simp only [toPartValues, Sum.elim_inr, if_true]
        omega
    · rintro (d | _ | _) hy
      · have : d.1 ∉ L := fun q => partFlip_inl_of_mem h η A φ N t q hy
        simp [toPartValues, this]
      · simp [hP, partState, partFlipFun] at hy
      · simp [hP, partState, partFlipFun] at hy
    · rintro (d | _ | _) hy
      · have hd : d.1 ∈ L := not_not.1 fun q => hy (hdead d q)
        by_cases h₁ : d = u
        · subst h₁
          simp [hflipu, toPartValues, hd]
        by_cases h₂ : d = v
        · subst h₂
          simp [hflipv, toPartValues, hd]
        simp [hflipL d hd h₁ h₂, toPartValues, hd, (h.closed d hd h₁ h₂).1, hc d]
      · simp [hP, partState, partFlipFun, toPartValues, h.mem_left]
      · simp [hP, partState, partFlipFun, toPartValues, h.mem_right]
    · simp [toPartValues]
    · simp only [toPartValues, Sum.elim_inl, h.mem_right, if_true]
      omega
    · intro d
      split_ifs
      · omega
      · exact hr d
    · intro d hd
      simp [hd]
    · intro d hd he
      simp [hd, he, hc d]
    · intro he
      simp only [he, if_false]
      exact hc u
    · intro he
      simp only [he, if_false, hc v]
      omega
  · rintro ⟨x, mp, mr⟩ hq
    simp only [mem_sigma, mem_Icc, mem_product, mem_filter, ContractionState.values,
      outsideValues, Fintype.mem_piFinset] at hq
    obtain ⟨hx, ⟨⟨hr₁, -, hc₁, ha⟩, hv₁⟩, hr₂, -, hc₂, hu₂, hv₂⟩ := hq
    have hu₁ : mp (Sum.inl u) = N - x := by
      have e := hc₁ (Sum.inr false) (by simp [hP, partState, partFlipFun])
      simp only [hP, partState, Function.Involutive.coe_toPerm, partFlipFun, ha] at e
      exact e
    simp only [mem_filter, arcValues, Fintype.mem_piFinset, mem_Icc]
    refine ⟨⟨fun d => ?_, fun d => ?_⟩, ?_⟩
    · split_ifs
      · exact hr₁ _
      · exact hr₂ _
    · by_cases hd : d.1 ∈ L
      · by_cases h₁ : d = u
        · subst h₁
          by_cases he : (D.edge d).1 ∈ L
          · rw [if_pos he, if_pos hd, h.edge_left he, hv₁, hu₁]
            ring
          · rw [if_neg he, if_pos hd, hu₂ he, hu₁]
            ring
        by_cases h₂ : d = v
        · subst h₂
          by_cases he : (D.edge d).1 ∈ L
          · rw [if_pos he, if_pos hd, h.edge_right he, hu₁, hv₁]
          · rw [if_neg he, if_pos hd, hv₂ he, hv₁]
        · rw [if_pos (h.closed d hd h₁ h₂).1, if_pos hd]
          have e := hc₁ (Sum.inl d) (partFlip_inl_of_mem h η A φ N t hd)
          rwa [hflipL d hd h₁ h₂] at e
      · by_cases he : (D.edge d).1 ∈ L
        · rw [if_pos he, if_neg hd]
          rcases h.edge_eq_or hd he with e | e
          · rw [e]
            have := hu₂ (by rw [← e, D.edge_edge]; exact hd)
            rw [← e, D.edge_edge] at this
            rw [hu₁, this]
          · rw [e]
            have := hv₂ (by rw [← e, D.edge_edge]; exact hd)
            rw [← e, D.edge_edge] at this
            rw [hv₁, this]
            ring
        · rw [if_neg he, if_neg hd]
          exact hc₂ d hd he
    · rw [if_pos h.mem_left, if_pos h.mem_right, hu₁, hv₁]
      ring
  · intro m hm
    funext d
    by_cases hd : d.1 ∈ L <;> simp [hd, toPartValues]
  · rintro ⟨x, mp, mr⟩ hq
    simp only [mem_sigma, mem_Icc, mem_product, mem_filter, ContractionState.values,
      outsideValues, Fintype.mem_piFinset] at hq
    obtain ⟨hx, ⟨⟨-, hd₁, hc₁, ha⟩, hv₁⟩, -, hd₂, -, -, -⟩ := hq
    have hu₁ : mp (Sum.inl u) = N - x := by
      have e := hc₁ (Sum.inr false) (by simp [hP, partState, partFlipFun])
      simp only [hP, partState, Function.Involutive.coe_toPerm, partFlipFun, ha] at e
      exact e
    have hx' : (N : ℤ) - (if u.1 ∈ L then mp (Sum.inl u) else mr u) = x := by
      rw [if_pos h.mem_left, hu₁]
      ring
    refine Sigma.ext hx' (heq_of_eq (Prod.ext (funext ?_) (funext fun d => ?_)))
    · rintro (d | _ | _)
      · by_cases hd : d.1 ∈ L
        · simp [toPartValues, hd]
        · simp [toPartValues, hd, hd₁ _ (hdead d hd)]
      · simp [toPartValues, h.mem_left, hu₁, ha]
      · have e := hc₁ (Sum.inl v) (partFlip_inl_of_mem h η A φ N t h.mem_right)
        rw [hflipv] at e
        simp [toPartValues, h.mem_right, e]
    · by_cases hd : d.1 ∈ L <;> simp [hd]
      exact (hd₂ d hd).symm
  · intro m hm
    simp only [mem_filter] at hm
    have e₁ : ∏ c ∈ L, D.localWeight η A φ N m c =
        ∏ c ∈ L, D.localWeight η A φ N (fun d => D.toPartValues L N u v m (Sum.inl d)) c :=
      prod_congr rfl fun c hc => by simp [localWeight, toPartValues, hc]
    have e₂ : ∑ d, τ d * m d = (τ u * ((N : ℤ) - (N - m u)) + τ v * ((N : ℤ) - m u)) +
        ∑ y ∈ P.live, P.turn y * D.toPartValues L N u v m y +
        ∑ d with d.1 ∉ L, τ d * (if d.1 ∈ L then 0 else m d) := by
      rw [← sum_filter_add_sum_filter_not univ (fun d : D.Dart => d.1 ∈ L), hlive,
        sum_insert (by simp), sum_insert (by simp), sum_image fun a _ b _ e => Sum.inl_injective e]
      have hr : ∑ d with d.1 ∉ L, τ d * (if d.1 ∈ L then 0 else m d) =
          ∑ d with d.1 ∉ L, τ d * m d :=
        sum_congr rfl fun d hd => by rw [if_neg (mem_filter.1 hd).2]
      have hl : ∑ d with d.1 ∈ L, P.turn (Sum.inl d) * D.toPartValues L N u v m (Sum.inl d) =
          ∑ d with d.1 ∈ L, τ d * m d - τ u * m u - τ v * m v := by
        rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq]
        have hs : ∀ y, y.1 ∈ L → τ y * m y = ∑ d with d.1 ∈ L,
            if d = y then τ y * m y else 0 := fun y hy => by
          rw [sum_ite_eq']
          simp [hy]
        rw [hs u h.mem_left, hs v h.mem_right, ← sum_add_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun d hd => ?_
        simp only [hP, partState, Sum.elim_inl, toPartValues, (mem_filter.1 hd).2, if_true, ht,
          partTurn]
        by_cases h₁ : d = u
        · subst h₁
          simp [h.ne]
        · by_cases h₂ : d = v
          · subst h₂
            simp [h₁]
          · simp [h₁, h₂]
      rw [hr, hl, show m v = (N : ℤ) - m u by linarith [hm.2]]
      simp [hP, partState, ht, partTurn]
    rw [e₁, e₂, zpow_add, zpow_add, hwt]
    push_cast
    ring

/-- **Gluing a part to the rest.** -/
theorem sum_vertexWeight_eq_sum_partSum (h : D.IsTwoEnded L u v) (τ : D.Dart → ℤ) (N : ℕ) :
    ∑ m ∈ D.vertexStates N, D.vertexWeight η A φ τ N m =
      ∑ x ∈ Icc (0 : ℤ) N, ((η ^ (τ u * ((N : ℤ) - x) + τ v * x) : Rˣ) : R) *
        partSum h η A φ N (D.partTurn τ u v) x * D.restSum L η A φ N τ u v x := by
  classical
  rw [sum_vertexWeight_eq_sum_prod]
  simp only [restSum]
  rw [← sum_arcValues_eq_sum_partSum η A φ h τ N fun m =>
    ∏ c ∈ univ \ L, D.localWeight η A φ N m c]
  refine sum_congr rfl fun m _ => ?_
  rw [← prod_sdiff (subset_univ L), mul_comm (∏ c ∈ univ \ L, D.localWeight η A φ N m c)]
  congr 2
  refine prod_congr rfl fun c hc => ?_
  simp [localWeight, (mem_sdiff.1 hc).2]

end PD

end Diagram
