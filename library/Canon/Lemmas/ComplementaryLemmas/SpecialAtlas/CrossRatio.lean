/-
The coordinates at inner vertices for the projective line, and cross-ratios.
-/
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Chart.Reconstruction
import Canon.Lemmas.FurtherNotions.CrossRatioFlip.Exchange

/-!
# Coordinates for `PGL₂` as cross-ratios

## Main statements

* `ComplementaryLemmas.SpecialAtlas.isGenericTriple_of_injective`: three different lines are generic.
* `ComplementaryLemmas.SpecialAtlas.exists_equiv_hasCrossRatios`: for `m = 2` the inner vertices of a
  surface without boundary are its edges, and the coordinates at them are the inverses of the
  cross-ratios.
-/

open FockGoncharov HigherTeichmuller Surface GarsideBaxter.DonaldsonThomas FurtherNotions.CrossRatioFlip

noncomputable section

namespace ComplementaryLemmas.SpecialAtlas

universe u v

variable {K : Type v} [Field K]

/-- Three different lines of the plane are generic. -/
theorem isGenericTriple_of_injective {G : Fin 3 → Flag K 2} (hG : Function.Injective G) :
    IsGenericTriple G := by
  have hdet : ∀ F : Flag K 2,
      flagFrame F 0 0 * flagFrame F 1 1 - flagFrame F 0 1 * flagFrame F 1 0 ≠ 0 := fun F => by
      have := (Matrix.GeneralLinearGroup.det (Quotient.out F : GL (Fin 2) K)).ne_zero
      rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two] at this
      simpa [flagFrame, mul_comm] using this
  have hb : ∀ i j, i ≠ j → bracket (G i) (G j) ≠ 0 := fun i j h e =>
    h (hG (bracket_eq_zero_iff.1 e))
  intro a ha
  have h0 : a = ![a 0, a 1, a 2] := by funext i; fin_cases i <;> rfl
  rw [Fin.sum_univ_three] at ha
  have hw : ∀ (u : Fin 2 → Fin 2 → K) (b : Fin 3 → ℕ) (h : ∑ i, b i = 2),
      (∀ j c, (fun j : Fin 2 =>
        let p := finSigmaFinEquiv.symm (Fin.cast h.symm j)
        flagFrame (G p.1) (Fin.castLE
          ((Finset.single_le_sum (fun i _ => Nat.zero_le (b i)) (Finset.mem_univ p.1)).trans h.le)
          p.2)) j c = u j c) →
      wedgeMinor (fun i => flagFrame (G i)) b = u 0 0 * u 1 1 - u 0 1 * u 1 0 := fun u b h hu => by
    rw [wedgeMinor, dif_pos h, Matrix.det_fin_two]
    simp only [Matrix.of_apply]
    rw [← hu 0 0, ← hu 1 1, ← hu 0 1, ← hu 1 0]
  rw [h0]
  have h1 : a 0 ≤ 2 := by omega
  have h2 : a 1 ≤ 2 := by omega
  generalize a 0 = x at *
  generalize a 1 = y at *
  generalize a 2 = z at *
  interval_cases x <;> interval_cases y <;> first | omega | skip
  all_goals obtain rfl : z = _ := by first
    | exact (by omega : z = 0)
    | exact (by omega : z = 1)
    | exact (by omega : z = 2)
  · rw [hw ![flagFrame (G 2) 0, flagFrame (G 2) 1] _ (by decide) fun j c => by fin_cases j <;> rfl]
    exact hdet _
  · rw [hw ![flagFrame (G 1) 0, flagFrame (G 2) 0] _ (by decide) fun j c => by fin_cases j <;> rfl]
    exact hb 1 2 (by decide)
  · rw [hw ![flagFrame (G 1) 0, flagFrame (G 1) 1] _ (by decide) fun j c => by fin_cases j <;> rfl]
    exact hdet _
  · rw [hw ![flagFrame (G 0) 0, flagFrame (G 2) 0] _ (by decide) fun j c => by fin_cases j <;> rfl]
    exact hb 0 2 (by decide)
  · rw [hw ![flagFrame (G 0) 0, flagFrame (G 1) 0] _ (by decide) fun j c => by fin_cases j <;> rfl]
    exact hb 0 1 (by decide)
  · rw [hw ![flagFrame (G 0) 0, flagFrame (G 0) 1] _ (by decide) fun j c => by fin_cases j <;> rfl]
    exact hdet _

section Label

variable {S F E : Type*} [TopologicalSpace S]

/-- For `m = 2` the two weights of a point on a side are `1`. -/
theorem faceWeight_eq_one {p : Cluster.TriangleVertex 2} {k : Fin 3}
    (hk : Cluster.faceWeight p (k + 2) = 0) : Cluster.faceWeight p k = 1 := by
  have h1 := faceWeight_lt p k
  have h2 : Cluster.faceWeight p k ≠ 0 := fun h => by
    have := eq_of_faceWeight_eq_zero h hk
    fin_cases k <;> simp at this
  omega

/-- For `m = 2` the inner vertices of a surface without boundary are the edges. -/
theorem exists_label (T : IdealTriangulation S F E) (hmate : ∀ q, ∃ r, T.IsMate q r) :
    ∃ l : Cluster.InnerVertex T.side 2 ≃ E,
      ∀ q hq, l (innerSideVertex T (m := 2) q hq one_pos one_lt_two) = T.side q.1 q.2 := by
  have hex : ∀ v : Cluster.InnerVertex T.side 2,
      ∃ (f : F) (p : Cluster.TriangleVertex 2) (k : Fin 3),
        v.1 = Quot.mk _ (f, p) ∧ Cluster.faceWeight p (k + 2) = 0 := fun v => by
    obtain ⟨⟨f, p⟩, hp⟩ := Quot.exists_rep v.1
    have hv := p.valid
    by_cases h0 : p.x = 0
    · exact ⟨f, p, 1, hp.symm, h0⟩
    by_cases h1 : p.z = 0
    · exact ⟨f, p, 2, hp.symm, h1⟩
    · exact ⟨f, p, 0, hp.symm, by show p.y = 0; omega⟩
  choose f p k hv hk using hex
  have hl : ∀ q hq, T.side (f (innerSideVertex T (m := 2) q hq one_pos one_lt_two))
      (k (innerSideVertex T (m := 2) q hq one_pos one_lt_two)) = T.side q.1 q.2 := fun q hq => ?_
  · refine ⟨Equiv.ofBijective (fun v => T.side (f v) (k v)) ⟨fun v w h => ?_, fun e => ?_⟩, hl⟩
    · classical
      let x : Cluster.InnerVertex T.side 2 → ℕ := fun u => if u = v then 1 else 0
      have hx : ∀ u, x u = sideValues T x (f u, k u) 1 := fun u => by
        rw [← sideValues_eq (x := x) (hv u) (hk u), faceWeight_eq_one (hk u)]
      have key : sideValues T x (f w, k w) 1 = sideValues T x (f v, k v) 1 := by
        by_cases he : (f v, k v) = (f w, k w)
        · rw [he]
        · exact sideValues_of_isMate x (q := (f v, k v)) ⟨he, h⟩ 1
      have h1 : x w = 1 := by rw [hx w, key, ← hx v]; exact if_pos rfl
      by_contra hne
      rw [show x w = 0 from if_neg fun e => hne e.symm] at h1
      exact zero_ne_one h1
    · obtain ⟨g, i, rfl⟩ := T.side_surjective e
      exact ⟨_, hl (g, i) (hmate (g, i))⟩
  set v := innerSideVertex T (m := 2) q hq one_pos one_lt_two
  obtain ⟨p₀, hp₀, hw⟩ : ∃ p₀ : Cluster.TriangleVertex 2, v.1 = Quot.mk _ (q.1, p₀) ∧
      Cluster.faceWeight p₀ (q.2 + 2) = 0 := ⟨_, rfl, by simp [sideWeight_add_two]⟩
  rcases (mk_eq_mk_iff T).1 (hp₀.symm.trans (hv v)) with h | ⟨c, l, -, hs, hc, hl, -⟩
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    have h3 := hk v
    rw [← show p₀ = p v from h2] at h3
    rw [← show q.1 = f v from h1, add_right_cancel (eq_of_faceWeight_eq_zero h3 hw)]
  · rw [← add_right_cancel (eq_of_faceWeight_eq_zero hc hw)]
    rw [add_right_cancel (eq_of_faceWeight_eq_zero (hk v) hl)]
    exact hs.symm

end Label

variable {M : Type u} [TopologicalSpace M] [CompactSpace M] [T2Space M] {P : Finset M}
  {F E : Type*} {T : IdealTriangulation ↥((P : Set M)ᶜ) F E} {L : FramedLocalSystem K 2 P}

/-- For `m = 2` the coordinates at the inner vertices of a surface without boundary are the inverses
of the cross-ratios of its edges. -/
theorem hasInnerCoordinates_iff_hasCrossRatios (hmate : ∀ q, ∃ r, T.IsMate q r)
    {x : Cluster.InnerVertex T.side 2 → K} {y : E → K}
    (hxy : ∀ q, sideValues T x q 1 = (y (T.side q.1 q.2))⁻¹) :
    HasInnerCoordinates T L x ↔ HasCrossRatios T L y := by
  obtain ⟨G, hG⟩ := exists_centreFlags T L
  have hflag : ∀ q j, flagAt T L q j = classTransport L.localSystem
      (T.faceClass q.1 triangleCentre (triangleMid q.2)) • G q.1 (q.2 + j) := fun q j =>
    flagAt_eq ((hG _ _).move _)
  have hinj : ∀ f, IsGenericTriple (G f) ↔ Function.Injective (G f) :=
    fun f => ⟨injective_of_isGenericTriple, isGenericTriple_of_injective⟩
  have hquad : ∀ q r, T.IsMate q r → (sideValues T x q 1 =
      edgeCoordinate ![flagAt T L q 0, flagAt T L r 2, flagAt T L q 1, flagAt T L q 2] 1 ↔
        y (T.side q.1 q.2) =
          crossRatio ![flagAt T L q 0, flagAt T L r 2, flagAt T L q 1, flagAt T L q 2]) :=
    fun q r _ => by
      rw [crossRatio_eq_inv, hxy]
      exact inv_eq_iff_eq_inv
  rw [hasCrossRatios_iff]
  constructor
  · refine fun h q r hm => ⟨?_, (hquad q r hm).1 ?_⟩
    · obtain ⟨G', hG', hgen, -⟩ := h.1 q.1
      obtain rfl : G' = G q.1 := funext fun i => (hG' i).unique (hG q.1 i)
      have hi : Function.Injective fun j => flagAt T L q j := fun i j hij => by
        simp only [hflag] at hij
        exact add_left_cancel ((hinj _).1 hgen (smul_left_cancel _ hij))
      exact ⟨hi.ne (by decide), hi.ne (by decide), hi.ne (by decide)⟩
    · obtain ⟨H, h0, h1, h2, h3, hx⟩ := h.2 q.1 r.1 q.2 r.2 hm.2 hm.1
      rw [flagAt_zero_eq h0, flagAt_eq (q := r) h1, flagAt_eq (q := q) h2, flagAt_eq (q := q) h3,
        sideValues, dif_pos ⟨one_pos, one_lt_two, r, hm⟩, hx _ _ rfl (by simp [sideWeight_add_two])]
      simp only [faceWeight_weightVertex, sideWeight_self]
      exact congrArg (edgeCoordinate · 1) (funext fun j => by fin_cases j <;> rfl)
  · refine fun h => ⟨fun f => ⟨G f, hG f, (hinj f).2 fun i j hij => ?_, fun v p _ hp => ?_⟩,
      fun f g k l hs hne => ?_⟩
    · obtain ⟨r, hr⟩ := hmate (f, 0)
      obtain ⟨⟨h1, h2, h3⟩, -⟩ := h _ _ hr
      simp only [hflag, zero_add] at h1 h2 h3
      by_contra hne
      fin_cases i <;> fin_cases j <;> first
        | exact hne rfl | exact h1 (congrArg _ hij) | exact h1 (congrArg _ hij.symm)
        | exact h2 (congrArg _ hij) | exact h2 (congrArg _ hij.symm)
        | exact h3 (congrArg _ hij) | exact h3 (congrArg _ hij.symm)
    · have := hp 0
      have := hp 1
      have := hp 2
      have := p.sum_eq
      simp [Cluster.faceWeight] at *
      omega
    · have hm : T.IsMate (f, k) (g, l) := ⟨hne, hs⟩
      refine ⟨![flagAt T L (f, k) 0, flagAt T L (g, l) 2, flagAt T L (f, k) 1, flagAt T L (f, k) 2],
        isCornerFlag_flagAt_zero T L (f, k), isCornerFlag_flagAt T L (g, l) 2,
        isCornerFlag_flagAt T L (f, k) 1, isCornerFlag_flagAt T L (f, k) 2, fun v p hv hk => ?_⟩
      rw [← sideValues_eq (x := x) hv hk, faceWeight_eq_one hk]
      exact (hquad _ _ hm).2 (h _ _ hm).2

variable (K) in
/-- For `m = 2` the inner vertices of a surface without boundary are its edges, and the coordinates
at them are the inverses of the cross-ratios. -/
theorem exists_equiv_hasCrossRatios (T : IdealTriangulation ↥((P : Set M)ᶜ) F E)
    (hmate : ∀ q, ∃ r, T.IsMate q r) : ∃ l : Cluster.InnerVertex T.side 2 ≃ E,
      ∀ (L : FramedLocalSystem K 2 P) (x : Cluster.InnerVertex T.side 2 → K),
        HasInnerCoordinates T L x ↔ HasCrossRatios T L fun e => (x (l.symm e))⁻¹ := by
  obtain ⟨l, hl⟩ := exists_label T hmate
  refine ⟨l, fun L x => hasInnerCoordinates_iff_hasCrossRatios hmate fun q => ?_⟩
  rw [sideValues, dif_pos ⟨one_pos, one_lt_two, hmate q⟩, inv_inv, ← hl q (hmate q),
    Equiv.symm_apply_apply]

end ComplementaryLemmas.SpecialAtlas
