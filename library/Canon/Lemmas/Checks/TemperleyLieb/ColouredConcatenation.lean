import Canon.Lemmas.Checks.TemperleyLieb.Concatenation
import Canon.Lemmas.TemperleyLieb.FussCatalan

/-!
# Products of Fuss–Catalan diagrams as concatenated drawings

Two diagrams whose links carry colours are multiplied by drawing one on top of the other, and every
closed curve of the colour `i` becomes the factor `a i`.  The library counts the closed curves by
the last of their middle points to be joined (`TemperleyLiebB.markedLoops`).  Both agree.

## Main results

* `Checks.TemperleyLieb.IsStacked.exists_colour`: the closed curves of one colour.
* `Checks.TemperleyLieb.IsStacked.exists_fussCatalan_basis_mul_basis`: the product of two diagrams
  in the Fuss–Catalan algebra.
* `Checks.TemperleyLieb.exists_fussCatalan_concatenation`: the same from the two diagrams alone.
-/

open Set Sum Complex Jordan TemperleyLiebB

noncomputable section

namespace Checks.TemperleyLieb

universe u'

variable {l m p : ℕ}

/-- The closed loops at the marked middle points are the components of the two pictures put together
that contain marked middle points and no outer points. -/
theorem markedLoops_eq_of_components {K : Type*} [Finite K] {σ : Fin l ⊕ Fin m → Fin l ⊕ Fin m}
    {τ : Fin m ⊕ Fin p → Fin m ⊕ Fin p} (hσ : IsPairing σ ∅) (hτ : IsPairing τ ∅)
    {μl : Fin l → Bool} {μm : Fin m → Bool} {μp : Fin p → Bool} (hσμ : Compat σ (Sum.elim μl μm))
    (hτμ : Compat τ (Sum.elim μm μp)) {κ : (Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p) → K}
    (hκ : ∀ w, κ (Sum.map σ τ w) = κ w) (hmid : ∀ w, κ (middleSwap w) = κ w)
    (hconn : ∀ col : (Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p) → Bool,
      (∀ w, col (Sum.map σ τ w) = col w) → (∀ w, col (middleSwap w) = col w) →
        ∃ g : K → Bool, ∀ w, g (κ w) = col w) :
    markedLoops μm σ τ = Nat.card {k : K // (∀ x : Fin l ⊕ Fin p, κ (Sum.map inl inr x) ≠ k) ∧
      ∃ j, κ (inl (inr j)) = k ∧ μm j = true} := by
  classical
  have := Fintype.ofFinite K
  set Q : K → Prop := fun k => (∀ x : Fin l ⊕ Fin p, κ (Sum.map inl inr x) ≠ k) ∧
    ∃ j, κ (inl (inr j)) = k ∧ μm j = true with hQ
  let P : (Fin m → Bool) → Prop := fun Y => Compat σ (Sum.elim (fun _ => false) Y) ∧
    Compat τ (Sum.elim Y fun _ => false) ∧ ∀ j, μm j = false → Y j = false
  obtain ⟨μ, hμ⟩ := hconn (Sum.elim (Sum.elim μl μm) (Sum.elim μm μp))
    (by rintro (x | x); exacts [hσμ x, hτμ x]) (by rintro ((i | j) | (j | k)) <;> rfl)
  -- colourings of the middle points and colourings of the marked closed components
  let G : ({k // Q k} → Bool) → K → Bool := fun h k => if hk : Q k then h ⟨k, hk⟩ else false
  have hG (h : {k // Q k} → Bool) (x : Fin l ⊕ Fin p) : G h (κ (Sum.map inl inr x)) = false :=
    dif_neg fun hk => hk.1 x rfl
  have hGP (h : {k // Q k} → Bool) : P fun j => G h (κ (inl (inr j))) := by
    have e1 : (Sum.elim (fun _ => false) fun j => G h (κ (inl (inr j))) : Fin l ⊕ Fin m → Bool) =
        fun w => G h (κ (inl w)) := by
      funext w
      rcases w with i | j
      exacts [(hG h (inl i)).symm, rfl]
    have e2 : (Sum.elim (fun j => G h (κ (inl (inr j)))) fun _ => false : Fin m ⊕ Fin p → Bool) =
        fun w => G h (κ (inr w)) := by
      funext w
      rcases w with j | i
      exacts [congrArg (G h) (hmid (inr (inl j))), (hG h (inr i)).symm]
    refine ⟨e1 ▸ fun w => congrArg (G h) (hκ (inl w)), e2 ▸ fun w => congrArg (G h) (hκ (inr w)),
      fun j hj => dif_neg ?_⟩
    rintro ⟨-, j', hj', hμj'⟩
    have h1 := hμ (inl (inr j))
    have h2 := hμ (inl (inr j'))
    rw [hj'] at h2
    exact Bool.false_ne_true (hj.symm.trans (h1.symm.trans (h2.trans hμj')))
  have hcard : Nat.card {Y // P Y} = 2 ^ Nat.card {k // Q k} := by
    rw [← Fintype.card_bool, ← Nat.card_eq_fintype_card, ← Nat.card_fun]
    symm
    refine Nat.card_congr (Equiv.ofBijective (fun h => ⟨fun j => G h (κ (inl (inr j))), hGP h⟩)
      ⟨fun h h' hh => funext fun ⟨k, hk⟩ => ?_, fun ⟨Y, h1, h2, h3⟩ => ?_⟩)
    · obtain ⟨j, rfl, -⟩ := hk.2
      have := congrFun (congrArg Subtype.val hh) j
      exact (dif_pos hk).symm.trans (this.trans (dif_pos hk))
    · obtain ⟨g, hg⟩ := hconn
        (Sum.elim (Sum.elim (fun _ => false) Y) (Sum.elim Y fun _ => false))
        (by rintro (x | x); exacts [h1 x, h2 x]) (by rintro ((i | j) | (j | k)) <;> rfl)
      refine ⟨fun k => g k, Subtype.ext (funext fun j => ?_)⟩
      by_cases hk : Q (κ (inl (inr j)))
      · exact (dif_pos hk).trans (hg (inl (inr j)))
      · refine (dif_neg hk).trans ?_
        by_cases hj : μm j = false
        · exact (h3 j hj).symm
        · obtain ⟨x, hx⟩ : ∃ x : Fin l ⊕ Fin p, κ (Sum.map inl inr x) = κ (inl (inr j)) := by
            by_contra hcon
            exact hk ⟨fun x hx => hcon ⟨x, hx⟩, j, rfl, Bool.eq_true_of_not_eq_false hj⟩
          refine Eq.trans ?_ (hg (inl (inr j)))
          rw [← hx, hg]
          rcases x with x | x <;> rfl
  have key := congrFun (congrFun (markedMatrix_mul hσ hτ hσμ hτμ) fun _ => false) fun _ => false
  rw [Matrix.smul_apply, markedMatrix_false, smul_eq_mul, mul_one, Matrix.mul_apply] at key
  refine Nat.pow_right_injective (le_refl 2) (key.symm.trans (Eq.trans ?_ hcard))
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  refine Finset.sum_congr rfl fun Y _ => ?_
  by_cases hP : P Y
  · exact (congrArg₂ (· * ·) (if_pos ⟨hP.1, fun _ _ => rfl, hP.2.2⟩)
      (if_pos ⟨hP.2.1, hP.2.2, fun _ _ => rfl⟩)).trans (if_pos hP).symm
  · refine Eq.trans ?_ (if_neg hP).symm
    by_cases h1 : Compat σ (Sum.elim (fun _ => false) Y) ∧ (∀ x, μl x = false → false = false) ∧
        ∀ y, μm y = false → Y y = false
    · exact mul_eq_zero_of_right _ (if_neg fun h2 => hP ⟨h1.1, h2.1, h1.2.2⟩)
    · exact mul_eq_zero_of_left (if_neg h1) _

/-- **The closed curves of a colour.**  If two diagrams respect a colouring, every closed curve of
their concatenated drawings passes through middle points, all of one colour, and `colouredLoops`
counts the closed curves of each colour. -/
theorem IsStacked.exists_colour {ι : Type*} [DecidableEq ι] {col : ℕ → ι} {s t u : ℝ}
    {a : Fin l → ℝ} {b : Fin m → ℝ} {c : Fin p → ℝ} {L M N 𝒞 : Set (Set ℂ)} (hst : s < t)
    (htu : t < u) (ha : StrictMono a) (hb : StrictMono b) (hc : StrictMono c)
    (hL : IsDrawing s t a b L) (hM : IsDrawing t u b c M) {d : Diagram l m} {e : Diagram m p}
    (hd : Describes s t a b L d) (he : Describes t u b c M e) (hdc : d.IsColoured col)
    (hec : e.IsColoured col) (h : IsStacked s u a c L M N 𝒞) :
    ∃ γ : Set ℂ → ι, (∀ C ∈ 𝒞, (∃ j, (⟨b j, t⟩ : ℂ) ∈ C) ∧ ∀ j, (⟨b j, t⟩ : ℂ) ∈ C → col j = γ C) ∧
      ∀ i, d.colouredLoops col i e = {C ∈ 𝒞 | γ C = i}.ncard := by
  classical
  obtain ⟨κ, hκ, hsurj, hκF, hconn⟩ := h.exists_components hst htu ha hb hc hL hM hd he
  have hout (x : Fin l ⊕ Fin p) :
      stackedPoint s t u a b c (Sum.map inl inr x) = markedPoint s u a c x := by
    rcases x with x | x <;> rfl
  have h𝒞 (C) (hC : C ∈ 𝒞) (x : Fin l ⊕ Fin p) : markedPoint s u a c x ∉ C := fun hx =>
    (im_markedPoint_mem (hst.trans htu) x).2 ((h.isJordanCurve C hC).2 _ hx)
  have hmid (w) : κ (middleSwap w) = κ w := by
    refine (hκ _ _).1 ?_
    rw [(stackedPoint_eq_iff hst htu ha hb hc _ w).2 (.inr rfl)]
    exact (hκ w _).2 rfl
  -- marked points of one component have one colour
  let bc : (Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p) → ι :=
    Sum.elim (boundaryColour col) (boundaryColour col)
  have hbc {v w} (hvw : κ v = κ w) : bc v = bc w := by
    obtain ⟨g, hg⟩ := hconn (fun x => decide (bc x = bc w))
      (by rintro (x | x); exacts [congrArg (decide <| · = bc w) (hdc x),
        congrArg (decide <| · = bc w) (hec x)]) (by rintro ((i | j) | (j | k)) <;> rfl)
    exact of_decide_eq_true ((hg v).symm.trans ((congrArg g hvw).trans ((hg w).trans (by simp))))
  have hex (C) (hC : C ∈ 𝒞) : ∃ j, (⟨b j, t⟩ : ℂ) ∈ C := by
    obtain ⟨w, hw⟩ := hsurj ⟨C, .inr hC⟩
    have hw' := (hκ w _).2 hw
    rcases w with (i | j) | (j | i)
    exacts [(h𝒞 C hC (inl i) hw').elim, ⟨j, hw'⟩, ⟨j, hw'⟩, (h𝒞 C hC (inr i) hw').elim]
  let γ : Set ℂ → ι := fun C => if hC : ∃ j, (⟨b j, t⟩ : ℂ) ∈ C then col hC.choose else col 0
  have hγ (C) (hC : C ∈ 𝒞) (j : Fin m) (hj : (⟨b j, t⟩ : ℂ) ∈ C) : col j = γ C := by
    have hC' : ∃ j, (⟨b j, t⟩ : ℂ) ∈ C := ⟨j, hj⟩
    refine Eq.trans ?_ (dif_pos hC').symm
    have h1 := (hκ (inl (inr j)) ⟨C, .inr hC⟩).1 hj
    exact hbc (h1.trans ((hκ (inl (inr hC'.choose)) ⟨C, .inr hC⟩).1 hC'.choose_spec).symm)
  refine ⟨γ, fun C hC => ⟨hex C hC, hγ C hC⟩, fun i => ?_⟩
  have : Finite ↥(N ∪ 𝒞) := Finite.of_surjective κ hsurj
  refine (markedLoops_eq_of_components d.isPairing e.isPairing (hdc.compat_decide i)
    (hec.compat_decide i) hκF hmid hconn).trans ?_
  rw [← Nat.card_coe_set_eq]
  refine Nat.card_congr (Equiv.ofBijective (fun k => ⟨k.1.1, ?_⟩) ⟨fun k k' hk => ?_, fun C => ?_⟩)
  · obtain ⟨⟨C, hC⟩, h1, j, h2, h3⟩ := k
    have hC' : C ∈ 𝒞 := hC.resolve_left fun hN => by
      obtain ⟨x, y, hxy, -⟩ := h.isDrawing.isArc C hN
      exact h1 x ((hκ _ ⟨C, hC⟩).1 (hout x ▸ hxy.left_mem))
    exact ⟨hC', (hγ C hC' j ((hκ _ ⟨C, hC⟩).2 h2)).symm.trans (of_decide_eq_true h3)⟩
  · have hk' := congrArg Subtype.val hk
    exact Subtype.ext (Subtype.ext hk')
  · obtain ⟨C, hC, hi⟩ := C
    obtain ⟨j, hj⟩ := hex C hC
    exact ⟨⟨⟨C, .inr hC⟩, fun x hx => h𝒞 C hC x (hout x ▸ (hκ _ ⟨C, .inr hC⟩).2 hx), j,
      (hκ (inl (inr j)) ⟨C, .inr hC⟩).1 hj, decide_eq_true ((hγ C hC j hj).trans hi)⟩, rfl⟩

/-- **Products of Fuss–Catalan diagrams.**  The product of two diagrams is the diagram of the
concatenated drawing, times the factor `w i` for every closed curve of the colour `i`. -/
theorem IsStacked.exists_fussCatalan_basis_mul_basis {K : Type u'} [CommRing K] {k : ℕ} [NeZero k]
    {w : Fin k → K} {n : ℕ} {s t u : ℝ} {a b c : Fin (n * k) → ℝ} {L M N 𝒞 : Set (Set ℂ)}
    (hst : s < t) (htu : t < u) (ha : StrictMono a) (hb : StrictMono b) (hc : StrictMono c)
    (hL : IsDrawing s t a b L) (hM : IsDrawing t u b c M)
    {d e r : ColouredDiagram (FussCatalan.colour k) (n * k) (n * k)} (hd : Describes s t a b L d.1)
    (he : Describes t u b c M e.1) (h : IsStacked s u a c L M N 𝒞) (hr : Describes s u a c N r.1) :
    ∃ γ : Set ℂ → Fin k, (∀ C ∈ 𝒞, (∃ j, (⟨b j, t⟩ : ℂ) ∈ C) ∧
        ∀ j, (⟨b j, t⟩ : ℂ) ∈ C → FussCatalan.colour k j = γ C) ∧
      FussCatalan.basis K w n e * FussCatalan.basis K w n d =
        (∏ᶠ C ∈ 𝒞, w (γ C)) • FussCatalan.basis K w n r := by
  classical
  obtain ⟨γ, hγ, hcard⟩ := h.exists_colour hst htu ha hb hc hL hM hd he d.2 e.2
  have hr' : d.comp e = r := Subtype.ext ((h.isDrawing.existsUnique_diagram (hst.trans htu) ha
    hc).unique (h.describes hst htu ha hb hc hL hM hd he).1 hr)
  refine ⟨γ, hγ, ?_⟩
  rw [FussCatalan.basis_mul_basis, hr']
  congr 1
  rw [finprod_mem_eq_finite_toFinset_prod _ h.finite, ← Finset.prod_fiberwise _ γ]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hcard, Finset.prod_eq_pow_card (b := w i) fun C hC => by rw [(Finset.mem_filter.1 hC).2]]
  congr 1
  rw [← Set.ncard_coe_finset]
  congr 1
  ext C
  simp

/-- **The Fuss–Catalan product is concatenation.**  Any two diagrams have drawings.  Two drawings of
them, one on top of the other, consist of the links of a third diagram and of closed curves, each of
one colour, and the product is the third diagram times the factor `w i` for every closed curve of
the colour `i`. -/
theorem exists_fussCatalan_concatenation {K : Type u'} [CommRing K] {k : ℕ} [NeZero k]
    {w : Fin k → K} {n : ℕ} {s t u : ℝ} {a b c : Fin (n * k) → ℝ} (hst : s < t) (htu : t < u)
    (ha : StrictMono a) (hb : StrictMono b) (hc : StrictMono c)
    (d e : ColouredDiagram (FussCatalan.colour k) (n * k) (n * k)) :
    (∃ L M, (IsDrawing s t a b L ∧ Describes s t a b L d.1) ∧
      IsDrawing t u b c M ∧ Describes t u b c M e.1) ∧
    ∀ L M, IsDrawing s t a b L → Describes s t a b L d.1 →
      IsDrawing t u b c M → Describes t u b c M e.1 →
      ∃ (N 𝒞 : Set (Set ℂ)) (r : ColouredDiagram (FussCatalan.colour k) (n * k) (n * k))
        (γ : Set ℂ → Fin k), IsStacked s u a c L M N 𝒞 ∧ Describes s u a c N r.1 ∧
        (∀ C ∈ 𝒞, (∃ j, (⟨b j, t⟩ : ℂ) ∈ C) ∧
          ∀ j, (⟨b j, t⟩ : ℂ) ∈ C → FussCatalan.colour k j = γ C) ∧
        (FussCatalan.basis K w n e * FussCatalan.basis K w n d : FussCatalan K w n) =
          (∏ᶠ C ∈ 𝒞, w (γ C)) • FussCatalan.basis K w n r := by
  obtain ⟨L₀, hL₀⟩ := exists_isDrawing hst ha hb d.1
  obtain ⟨M₀, hM₀⟩ := exists_isDrawing htu hb hc e.1
  refine ⟨⟨L₀, M₀, hL₀, hM₀⟩, fun L M hL hd hM he => ?_⟩
  obtain ⟨N, 𝒞, h⟩ := exists_isStacked hst htu ha hb hc hL hM
  have hr : Describes s u a c N (d.comp e).1 := (h.describes hst htu ha hb hc hL hM hd he).1
  obtain ⟨γ, hγ, hmul⟩ := h.exists_fussCatalan_basis_mul_basis (w := w) hst htu ha hb hc hL hM hd he
    hr
  exact ⟨N, 𝒞, d.comp e, γ, h, hr, hγ, hmul⟩

end Checks.TemperleyLieb
