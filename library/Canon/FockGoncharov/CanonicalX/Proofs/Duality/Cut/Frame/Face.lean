import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Frame.Defs

/-!
# Successive top faces

The successive top faces at the vectors of a list are the top face at one combination of them
with positive coefficients, and a large multiple of this combination orders the exponents on the
last face by whatever is added to it. When the largest weights at the non-negative combinations of
a list and of its image agree, positive lists go to positive lists; this holds for the supports of
a good function in two charts.

## Main results

* `face_subset`, `face_nonempty`, `pairing_eq_of_mem_face`.
* `isPositiveList_concat`: positive lists, one vector at a time.
* `exists_weight`: one combination for the successive faces.
* `isPositiveList_congr`, `IsPositiveList.chart`: the transport.
-/

namespace ConjectureProofs.FGDuality.Cut

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

variable {E : Type*} [Fintype E] {x : E → ℤ} {S : Finset (E → ℤ)}

/-- The members of the top face. -/
theorem mem_top {m : E → ℤ} : m ∈ top x S ↔ m ∈ S ∧ ∀ n ∈ S, pairing x n ≤ pairing x m := by
  classical
  simp [top]

/-- The top face of a set that is not empty is not empty. -/
theorem top_nonempty (hS : S.Nonempty) : (top x S).Nonempty := by
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image S (pairing x) hS
  exact ⟨m, mem_top.2 ⟨hm, hmax⟩⟩

/-- The faces are parts of the set. -/
theorem face_subset (S : Finset (E → ℤ)) (P : List (E → ℤ)) : face S P ⊆ S := by
  induction P generalizing S with
  | nil => exact subset_rfl
  | cons x P ih => exact (ih (top x S)).trans fun m hm => (mem_top.1 hm).1

/-- The faces of a set that is not empty are not empty. -/
theorem face_nonempty (hS : S.Nonempty) (P : List (E → ℤ)) : (face S P).Nonempty := by
  induction P generalizing S with
  | nil => exact hS
  | cons x P ih => exact ih (top_nonempty hS)

/-- On the face of a list every member of the list takes one value. -/
theorem pairing_eq_of_mem_face (S : Finset (E → ℤ)) {P : List (E → ℤ)} :
    ∀ y ∈ P, ∀ m ∈ face S P, ∀ n ∈ face S P, pairing y m = pairing y n := by
  induction P generalizing S with
  | nil => simp
  | cons x P ih =>
    intro y hy m hm n hn
    rcases List.mem_cons.1 hy with rfl | hy
    · have h1 := mem_top.1 (face_subset _ P hm)
      have h2 := mem_top.1 (face_subset _ P hn)
      exact le_antisymm (h2.2 m h1.1) (h1.2 n h2.1)
    · exact ih (top x S) y hy m hm n hn

/-- A list with one more vector is positive when the list is and the vector is positive somewhere
on its face. -/
theorem isPositiveList_concat (S : Finset (E → ℤ)) (P : List (E → ℤ)) (x : E → ℤ) :
    IsPositiveList S (P ++ [x]) ↔
      IsPositiveList S P ∧ ∃ m ∈ face S P, 0 < pairing x m := by
  induction P generalizing S with
  | nil => simp [IsPositiveList, face]
  | cons y P ih => simp [IsPositiveList, face, ih, and_assoc]

/-- A large multiple of a vector orders its top face by what is added to it. -/
theorem top_smul_add {K : ℤ} {z : E → ℤ}
    (hK : ∀ m ∈ S, ∀ n ∈ S, pairing z m - pairing z n < K) :
    top (K • x + z) S = top z (top x S) := by
  ext m
  simp only [mem_top, pairing_add_left, pairing_smul_left]
  constructor
  · rintro ⟨hm, h⟩
    have hx : ∀ n ∈ S, pairing x n ≤ pairing x m := by
      intro n hn
      by_contra hlt
      have h1 := h n hn
      have h2 := hK m hm n hn
      have h3 : 0 < K := by
        have := hK m hm m hm
        omega
      nlinarith [mul_le_mul_of_nonneg_left
        (show pairing x m + 1 ≤ pairing x n by omega) h3.le]
    refine ⟨⟨hm, hx⟩, fun n hn => ?_⟩
    have h1 := h n hn.1
    rw [le_antisymm (hx n hn.1) (hn.2 m hm)] at h1
    exact le_of_add_le_add_left h1
  · rintro ⟨⟨hm, hx⟩, hz⟩
    refine ⟨hm, fun n hn => ?_⟩
    rcases (hx n hn).lt_or_eq with hlt | heq
    · have h2 := hK n hn m hm
      have h3 : 0 < K := by
        have := hK m hm m hm
        omega
      nlinarith [mul_le_mul_of_nonneg_left
        (show pairing x n + 1 ≤ pairing x m by omega) h3.le]
    · rw [heq]
      exact Int.add_le_add_left (hz n ⟨hn, fun p hp => heq ▸ hx p hp⟩) _

/-- A large multiple for every part of a set and every bounded vector. -/
theorem exists_mul_bound (T : Finset (E → ℤ)) (B : ℤ) :
    ∃ K₀ : ℤ, 0 < K₀ ∧ ∀ z : E → ℤ, (∀ e, |z e| ≤ B) →
      ∀ m ∈ T, ∀ n ∈ T, pairing z m - pairing z n < K₀ := by
  have h0 : ∀ p : E → ℤ, 0 ≤ ∑ e, max 0 B * |p e| := fun p =>
    Finset.sum_nonneg fun e _ => mul_nonneg (le_max_left _ _) (abs_nonneg _)
  refine ⟨1 + 2 * ∑ m ∈ T, ∑ e, max 0 B * |m e|, ?_, fun z hz m hm n hn => ?_⟩
  · have : 0 ≤ ∑ m ∈ T, ∑ e, max 0 B * |m e| := Finset.sum_nonneg fun p _ => h0 p
    omega
  · have key : ∀ p ∈ T, |pairing z p| ≤ ∑ m ∈ T, ∑ e, max 0 B * |m e| := by
      intro p hp
      have h1 : |pairing z p| ≤ ∑ e, max 0 B * |p e| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right ((hz e).trans (le_max_right _ _)) (abs_nonneg _)
      exact h1.trans (Finset.single_le_sum (fun q _ => h0 q) hp)
    have h1 := abs_le.1 (key m hm)
    have h2 := abs_le.1 (key n hn)
    omega

/-- **One combination for the successive faces.** For a finite set some combination of the list
with positive coefficients has, on every part of the set, the face of the list as its top face,
and large multiples of it order this face by any bounded vector that is added. -/
theorem exists_weight (T : Finset (E → ℤ)) (P : List (E → ℤ)) :
    ∃ c : Fin P.length → ℤ, (∀ i, 0 < c i) ∧
      (∀ S, S ⊆ T → face S P = top (∑ i, c i • P.get i) S) ∧
      ∀ B : ℤ, ∃ K₀ : ℤ, ∀ K, K₀ ≤ K → ∀ z : E → ℤ, (∀ e, |z e| ≤ B) → ∀ S, S ⊆ T →
        top (K • (∑ i, c i • P.get i) + z) S = top z (face S P) := by
  suffices h : ∃ c : Fin P.length → ℤ, (∀ i, 0 < c i) ∧
      ∀ S, S ⊆ T → face S P = top (∑ i, c i • P.get i) S by
    obtain ⟨c, hc, hface⟩ := h
    refine ⟨c, hc, hface, fun B => ?_⟩
    obtain ⟨K₀, -, hK₀⟩ := exists_mul_bound T B
    refine ⟨K₀, fun K hK z hz S hS => ?_⟩
    rw [hface S hS]
    exact top_smul_add fun m hm n hn => (hK₀ z hz m (hS hm) n (hS hn)).trans_le hK
  induction P with
  | nil =>
    refine ⟨fun i => i.elim0, fun i => i.elim0, fun S _ => ?_⟩
    ext m
    simp [mem_top, face, pairing]
  | cons x P ih =>
    obtain ⟨c, hc, hface⟩ := ih
    set V := ∑ i, c i • P.get i
    obtain ⟨A, hA0, hA⟩ := exists_mul_bound T (∑ e, |V e|)
    let c' : Fin (P.length + 1) → ℤ := Fin.cons A c
    have hc' : ∀ i, 0 < c' i := fun i => by
      induction i using Fin.cases with
      | zero => exact hA0
      | succ j => exact hc j
    have hV : (∑ i : Fin (P.length + 1), c' i • (x :: P).get i) = A • x + V := by
      rw [Fin.sum_univ_succ]
      rfl
    refine ⟨c', hc', fun S hS => ?_⟩
    refine Eq.trans ?_ (congrArg (top · S) hV.symm)
    show face (top x S) P = top (A • x + V) S
    rw [hface (top x S) fun m hm => hS (mem_top.1 hm).1]
    exact (top_smul_add fun m hm n hn => hA V
      (fun e => Finset.single_le_sum (f := fun e => |V e|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ e)) m (hS hm) n (hS hn)).symm

/-- The bounds on a top face are the bounds on the set at a large multiple. -/
theorem exists_forall_top_le_iff (S : Finset (E → ℤ)) {t₀ : ℤ} (hle : ∀ m ∈ S, pairing x m ≤ t₀)
    (hex : ∃ m ∈ S, t₀ ≤ pairing x m) (z : E → ℤ) (t : ℤ) :
    ∃ K₀ : ℤ, ∀ K, K₀ ≤ K →
      ((∀ m ∈ top x S, pairing z m ≤ t) ↔ ∀ m ∈ S, pairing (K • x + z) m ≤ K * t₀ + t) := by
  refine ⟨∑ m ∈ S, |pairing z m - t|, fun K hK => ⟨fun h m hm => ?_, fun h m hm => ?_⟩⟩
  · rw [pairing_add_left, pairing_smul_left]
    by_cases hmt : pairing x m = t₀
    · have := h m (mem_top.2 ⟨hm, fun n hn => hmt ▸ hle n hn⟩)
      rw [hmt]
      omega
    · have h1 := hle m hm
      have h2 : |pairing z m - t| ≤ K := (Finset.single_le_sum
        (f := fun m => |pairing z m - t|) (fun _ _ => abs_nonneg _) hm).trans hK
      have h3 : 0 ≤ K := (abs_nonneg _).trans h2
      have h4 := le_abs_self (pairing z m - t)
      nlinarith [mul_le_mul_of_nonneg_left (show pairing x m + 1 ≤ t₀ by omega) h3]
  · obtain ⟨hmS, hmax⟩ := mem_top.1 hm
    obtain ⟨n, hn, hnt⟩ := hex
    have h1 := h m hmS
    rw [pairing_add_left, pairing_smul_left,
      le_antisymm (hle m hmS) (hnt.trans (hmax n hn))] at h1
    exact le_of_add_le_add_left h1

/-- **The transport of positive lists.** If the largest weights of two sets agree at the
non-negative combinations of a list and of its image, the image of a positive list is positive. -/
theorem isPositiveList_congr (φ : (E → ℤ) → E → ℤ) : ∀ (P : List (E → ℤ)) {S S' : Finset (E → ℤ)},
    (∀ c : Fin P.length → ℤ, (∀ i, 0 ≤ c i) → ∀ t : ℤ,
      ((∀ m ∈ S, pairing (∑ i, c i • P.get i) m ≤ t) ↔
        ∀ n ∈ S', pairing (∑ i, c i • φ (P.get i)) n ≤ t)) →
      IsPositiveList S P → IsPositiveList S' (P.map φ)
  | [], _, _, _, _ => trivial
  | x :: P, S, S', H, h => by
    obtain ⟨⟨m₀, hm₀, hpos⟩, hrest⟩ := h
    obtain ⟨mx, hmx, hmax⟩ := Finset.exists_max_image S (pairing x) ⟨m₀, hm₀⟩
    set t₀ := pairing x mx
    have hcons : ∀ (K : ℤ) (c : Fin P.length → ℤ) (ψ : (E → ℤ) → E → ℤ),
        (∑ i, (Fin.cons K c : Fin (P.length + 1) → ℤ) i • ψ ((x :: P).get i)) =
          K • ψ x + ∑ i, c i • ψ (P.get i) := fun K c ψ => by
      rw [Fin.sum_univ_succ]
      rfl
    have H' : ∀ (K : ℤ), 0 ≤ K → ∀ (c : Fin P.length → ℤ), (∀ i, 0 ≤ c i) → ∀ t : ℤ,
        ((∀ m ∈ S, pairing (K • x + ∑ i, c i • P.get i) m ≤ t) ↔
          ∀ n ∈ S', pairing (K • φ x + ∑ i, c i • φ (P.get i)) n ≤ t) := by
      intro K hK c hc t
      have hc' : ∀ i, 0 ≤ (Fin.cons K c : Fin (P.length + 1) → ℤ) i := fun i => by
        induction i using Fin.cases with
        | zero => exact hK
        | succ j => exact hc j
      have e := hcons K c id
      simp only [id] at e
      rw [← e, ← hcons K c φ]
      exact H (Fin.cons K c : Fin (P.length + 1) → ℤ) hc' t
    have h1 : ∀ t : ℤ, (∀ m ∈ S, pairing x m ≤ t) ↔ ∀ n ∈ S', pairing (φ x) n ≤ t := fun t => by
      simpa using H' 1 zero_le_one (fun _ => 0) (fun _ => le_rfl) t
    have hle' := (h1 t₀).1 hmax
    obtain ⟨nx, hnx, hnt⟩ : ∃ n ∈ S', t₀ ≤ pairing (φ x) n := by
      by_contra hne
      have hlt : ∀ n ∈ S', pairing (φ x) n ≤ t₀ - 1 := fun n hn => by
        by_contra h2
        exact hne ⟨n, hn, by omega⟩
      have := (h1 (t₀ - 1)).2 hlt mx hmx
      omega
    refine ⟨⟨nx, hnx, lt_of_lt_of_le hpos ((hmax m₀ hm₀).trans hnt)⟩,
      isPositiveList_congr φ P (fun c hc t => ?_) hrest⟩
    obtain ⟨K₁, hK₁⟩ :=
      exists_forall_top_le_iff S hmax ⟨mx, hmx, le_rfl⟩ (∑ i, c i • P.get i) t
    obtain ⟨K₂, hK₂⟩ :=
      exists_forall_top_le_iff S' hle' ⟨nx, hnx, hnt⟩ (∑ i, c i • φ (P.get i)) t
    set K := max 0 (max K₁ K₂)
    rw [hK₁ K (le_max_of_le_right (le_max_left _ _)), hK₂ K (le_max_of_le_right (le_max_right _ _))]
    exact H' K (le_max_left _ _) c hc (K * t₀ + t)

variable [DecidableEq E] {Γ : TrivalentRibbonGraph E}

/-- **Positive lists along a word.** Where the change of chart is linear on the non-negative
combinations of a list that is positive on the support of a good function, the images form a
positive list on the support in the new chart. -/
theorem IsPositiveList.chart {f : FractionRing (MvPolynomial E ℤ)}
    (hf : f ∈ goodLaurent (aAtlas Γ)) {w u : List E} {Q R : LPoly E}
    (hQ : evalLP (aAtlas Γ w) Q = f) (hR : evalLP (aAtlas Γ (w ++ u)) R = f) {P : List (E → ℤ)}
    (hlin : ∀ c : Fin P.length → ℤ, (∀ i, 0 ≤ c i) →
      tropAChart (flips Γ w) (∑ i, c i • P.get i) u =
        ∑ i, c i • tropAChart (flips Γ w) (P.get i) u)
    (h : IsPositiveList Q.coeff.support P) :
    IsPositiveList R.coeff.support (P.map fun y => tropAChart (flips Γ w) y u) := by
  refine isPositiveList_congr (fun y => tropAChart (flips Γ w) y u) P (fun c hc t => ?_) h
  rw [← hlin c hc]
  exact forall_pairing_le_aAtlas Γ hf hQ hR

end ConjectureProofs.FGDuality.Cut
