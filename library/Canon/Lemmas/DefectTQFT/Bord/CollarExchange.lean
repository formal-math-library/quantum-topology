/-
Piecewise linear collars of labelled complexes are exchanged by isomorphisms.
-/
import Canon.Lemmas.DefectTQFT.Bord.ProductCoordinates
import Canon.Lemmas.OrientedStratified.CollarExchange

/-!
# Exchange of piecewise linear collars

Two piecewise linear collars of one end of a labelled complex, with the same slice at the end, are
carried to each other near the end by an isomorphism of the complex.  It is the exchange of collars
of `OrientedStratified`, which changes the heights along the collars by piecewise linear functions.

## Main definitions and results

* `DefectTQFT.StratifiedComplex.IsCollar`: collars on a half line, piecewise linear near the end.
* `DefectTQFT.StratifiedComplex.IsCollar.exists_iso_exchange`: the exchange is an isomorphism.
-/

open Set Topology Filter OrientedStratified

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {M : StratifiedComplex L (c + 1)}
  {W : StratifiedComplex L c} {κ : ℤˣ} {b : ℝ}

/-- The coordinates of the product with a half line. -/
abbrev halfCoordinates (M : StratifiedComplex L (c + 1)) (κ : ℤˣ) :
    Coordinates L c (M.Space × (Ici 0 : Set ℝ)) :=
  M.prodCoordinates IsEmbedding.subtypeVal (fun t => t.2) κ

/-- A collar on a half line that is piecewise linear and keeps the strata below the height `b`. -/
structure IsCollar (M : StratifiedComplex L (c + 1)) (W : StratifiedComplex L c) (κ : ℤˣ) (b : ℝ)
    (γ : M.Space × (Ici 0 : Set ℝ) → W.Space) : Prop where
  isOpenEmbedding : IsOpenEmbedding γ
  keepsAt : ∀ q, (q.2 : ℝ) < b → (M.halfCoordinates κ).KeepsAt W.coordinates γ q
  isPL_symm : ∀ q, (q.2 : ℝ) < b →
    PL.IsAffineSelectionAt (fun q => (γ q).1) (M.halfCoordinates κ).val q

namespace IsCollar

variable {γ γ' : M.Space × (Ici 0 : Set ℝ) → W.Space}
  {φ : (Ici 0 : Set ℝ) → (Ici 0 : Set ℝ)}

/-- A slide from one collar to another keeps the strata where the heights are moved monotonously. -/
theorem keepsAt_slide (h : IsCollar M W κ b γ) (h' : IsCollar M W κ b γ')
    (hφ : ∀ q, (M.halfCoordinates κ).KeepsAt (M.halfCoordinates κ) (Prod.map id φ) q)
    {q : M.Space × (Ici 0 : Set ℝ)} (hq : (q.2 : ℝ) < b) (hφq : (φ q.2 : ℝ) < b) :
    W.coordinates.KeepsAt W.coordinates (slide γ γ' φ) (γ q) := by
  have : Nonempty (M.Space × (Ici 0 : Set ℝ)) := ⟨q⟩
  have hinv := Function.leftInverse_invFun h.isOpenEmbedding.injective
  have h1 := (h.keepsAt q hq).symm h.isOpenEmbedding hinv (h.isPL_symm q hq)
  have h2 := (hφ _).comp h1
  have h3 : (M.halfCoordinates κ).KeepsAt W.coordinates γ'
      ((Prod.map id φ ∘ Function.invFun γ) (γ q)) := h'.keepsAt _ (by
    rwa [Function.comp_apply, hinv])
  refine (h3.comp h2).congr ?_
  filter_upwards [h.isOpenEmbedding.isOpen_range.mem_nhds (mem_range_self q)] with z hz
  obtain ⟨y, rfl⟩ := hz
  rw [slide_apply h.isOpenEmbedding.injective, Function.comp_apply, Function.comp_apply, hinv]
  rfl

/-- A slide along a collar that fixes the points far out keeps the strata everywhere. -/
theorem keepsAt_slide_self (h : IsCollar M W κ b γ)
    (hφ : ∀ q, (M.halfCoordinates κ).KeepsAt (M.halfCoordinates κ) (Prod.map id φ) q)
    (hlt : ∀ t : (Ici 0 : Set ℝ), (t : ℝ) < b → (φ t : ℝ) < b) {b' : ℝ} (hb : b' < b)
    (hid : ∀ t : (Ici 0 : Set ℝ), b' ≤ t → φ t = t) (x : W.Space) :
    W.coordinates.KeepsAt W.coordinates (slide γ γ φ) x := by
  by_cases hx : x ∈ γ '' {q | (q.2 : ℝ) ≤ b'}
  · obtain ⟨q, hq, rfl⟩ := hx
    exact h.keepsAt_slide h hφ (lt_of_le_of_lt hq hb) (hlt _ (lt_of_le_of_lt hq hb))
  · have hK := ((isCompact_below (M := M.Space) b').image h.isOpenEmbedding.continuous).isClosed
    refine Coordinates.keepsAt_of_val_eq ?_ fun _ _ _ _ _ _ => rfl
    filter_upwards [hK.isOpen_compl.mem_nhds hx] with z hz
    have : slide γ γ φ z = z := by
      by_cases hz' : z ∈ range γ
      · obtain ⟨q, rfl⟩ := hz'
        rw [slide_apply h.isOpenEmbedding.injective, hid _ (not_le.1 fun hq =>
          hz ⟨q, hq, rfl⟩).le]
      · exact slide_of_notMem hz'
    rw [this]
    exact ⟨rfl, rfl⟩

theorem keepsAt_spread (r : ℝ) (q : M.Space × (Ici 0 : Set ℝ)) :
    (M.halfCoordinates κ).KeepsAt (M.halfCoordinates κ) (Prod.map id (spread r)) q := by
  classical
  refine keepsAt_prodMap (by unfold spread; fun_prop) (fun t t' ht => ?_)
    {(0, 0), (1, 0), (3 / 2, -(3 / 2) * r)} (fun t => ?_) q
  · exact max_le_max le_rfl (min_le_min ht (by linarith))
  · simp only [spread, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
    rcases le_total (t : ℝ) (3 / 2 * (t - r)) with h | h
    · rw [min_eq_left h, max_eq_right t.2]
      exact Or.inr (Or.inl (by ring))
    · rw [min_eq_right h]
      rcases le_total 0 (3 / 2 * ((t : ℝ) - r)) with h' | h'
      · exact Or.inr (Or.inr (by rw [max_eq_right h']; ring))
      · exact Or.inl (by rw [max_eq_left h']; ring)

theorem keepsAt_push (r : ℝ) (q : M.Space × (Ici 0 : Set ℝ)) :
    (M.halfCoordinates κ).KeepsAt (M.halfCoordinates κ) (Prod.map id (push r)) q := by
  classical
  refine keepsAt_prodMap (by unfold push; fun_prop) (fun t t' ht => ?_) {(1, 0), (2 / 3, r)}
    (fun t => ?_) q
  · exact max_le_max ht (by linarith)
  · simp only [push, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
    rcases le_total (t : ℝ) (r + 2 / 3 * t) with h | h
    · exact Or.inr (by rw [max_eq_right h]; ring)
    · exact Or.inl (by rw [max_eq_left h]; ring)

/-- The exchange of two collars with one slice at the end keeps the strata. -/
theorem keepsAt_exchange (h : IsCollar M W κ b γ) (h' : IsCollar M W κ b γ')
    (h0 : ∀ y, γ (y, halfLineZero) = γ' (y, halfLineZero)) {r : ℝ} (hr : 0 < r) (hrb : 3 * r < b)
    (x : W.Space) : W.coordinates.KeepsAt W.coordinates (exchange γ γ' r) x := by
  have hinj := h.isOpenEmbedding.injective
  have h1 := fun x => (h'.keepsAt_slide_self (keepsAt_push r) (fun t ht => max_lt ht (by linarith))
    hrb (fun t ht => push_of_le ht) (slide γ γ (spread r) x)).comp
      (h.keepsAt_slide_self (keepsAt_spread r) (fun t ht => max_lt (t.2.trans_lt ht)
        (min_lt_of_left_lt ht)) hrb (fun t ht => spread_of_le ht) x)
  have hK : IsClosed (γ '' {q | (q.2 : ℝ) ≤ r}) :=
    ((isCompact_below r).image h.isOpenEmbedding.continuous).isClosed
  have hK' : IsClosed (γ '' {q | (q.2 : ℝ) < r})ᶜ :=
    (h.isOpenEmbedding.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)).isClosed_compl
  have h2 : EqOn (exchange γ γ' r) (slide γ' γ' (push r) ∘ slide γ γ (spread r))
      (γ '' {q | (q.2 : ℝ) < r})ᶜ := fun p hp =>
    exchange_of_le hinj h'.isOpenEmbedding.injective h0 hr.le fun q hq =>
      not_lt.1 fun hlt => hp ⟨q, hlt, hq⟩
  have hsub : {q : M.Space × (Ici 0 : Set ℝ) | (q.2 : ℝ) < r} ⊆ {q | (q.2 : ℝ) ≤ r} := fun q hq =>
    show (q.2 : ℝ) ≤ r from le_of_lt hq
  by_cases hx : x ∈ γ '' {q | (q.2 : ℝ) ≤ r}
  · obtain ⟨q, hq, rfl⟩ := hx
    have hqb : (q.2 : ℝ) < b := lt_of_le_of_lt hq (by linarith)
    refine (h.keepsAt_slide h' (φ := id) (fun q => Coordinates.keepsAt_of_val_eq
      (.of_forall fun _ => ⟨rfl, rfl⟩) fun _ _ _ _ _ _ => rfl) hqb hqb).of_cover (h1 _) hK hK'
        ?_ ?_ h2
    · exact eq_univ_of_forall fun p => or_iff_not_imp_right.2 fun hp => by
        obtain ⟨q, hq, rfl⟩ := not_not.1 hp
        exact ⟨q, hsub hq, rfl⟩
    · rintro _ ⟨q, hq, rfl⟩
      rw [exchange_apply hinj hq, slide_apply hinj]
      rfl
  · exact (h1 x).congr (by
      filter_upwards [hK.isOpen_compl.mem_nhds hx] with p hp
      exact h2 fun hp' => hp (image_mono hsub hp'))

/-- The exchange of two collars fixes the points outside of both. -/
theorem _root_.OrientedStratified.exchange_of_notMem {A X : Type*} {c c' : A × (Ici 0 : Set ℝ) → X}
    {r : ℝ} {p : X} (hp : p ∉ range c) (hp' : p ∉ range c') : exchange c c' r p = p := by
  rw [exchange, if_neg fun ⟨q, hq, _⟩ => hp ⟨q, hq⟩, slide_of_notMem hp, slide_of_notMem hp']

/-- **Uniqueness of collars**: two piecewise linear collars with one slice at the end are carried to
each other below a small height by an isomorphism of the complex, the exchange of the collars. -/
theorem exists_iso_exchange (h : IsCollar M W κ b γ) (h' : IsCollar M W κ b γ')
    (h0 : ∀ y, γ (y, halfLineZero) = γ' (y, halfLineZero)) {r : ℝ} (hr : 0 < r) (hrb : 3 * r < b) :
    ∃ e : Iso W W, ∀ p, e.toHomeomorph p = exchange γ γ' r p := by
  have hinj := h.isOpenEmbedding.injective
  have hinj' := h'.isOpenEmbedding.injective
  have h0' := fun y => (h0 y).symm
  refine ⟨Iso.ofKeepsAt
    { toFun := exchange γ γ' r
      invFun := exchange γ' γ r
      left_inv := exchange_exchange hinj hinj' h0 hr.le
      right_inv := exchange_exchange hinj' hinj h0' hr.le
      continuous_toFun := continuous_iff_continuousAt.2 fun x =>
        (h.keepsAt_exchange h' h0 hr hrb x).continuousAt.self_of_nhds
      continuous_invFun := continuous_iff_continuousAt.2 fun x =>
        (h'.keepsAt_exchange h h0' hr hrb x).continuousAt.self_of_nhds }
    (h.keepsAt_exchange h' h0 hr hrb) (h'.keepsAt_exchange h h0' hr hrb), fun p => rfl⟩

end IsCollar

end DefectTQFT.StratifiedComplex

end
