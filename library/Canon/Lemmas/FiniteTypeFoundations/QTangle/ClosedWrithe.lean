import Canon.Lemmas.FiniteTypeFoundations.QTangle.ClosedCurves
import Canon.Lemmas.FiniteTypeFoundations.QTangle.CrossingPoints
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramExists.DrawnLinking

/-!
# The writhe and the closed curves of a drawn tangle

The closed curves of a drawn tangle whose arcs return have no double points outside the box. So two
of them link half their writhe.

## Main results

* `FiniteTypeFoundations.QTangleDecomposition.Draws.gaussLinking_closedCurve_eq_writhe`.
-/

open Set GaussLinking Function

noncomputable section

namespace TangleB

variable {a c : ℕ} {T : TangleB a c}

/-- The velocity of a periodic curve is periodic. -/
theorem periodic_deriv_of_periodic {γ : ℝ → ℝ × ℝ × ℝ} (h : Periodic γ 1) :
    Periodic (deriv γ) 1 := fun x => by
  rw [← deriv_comp_add_const, show (fun y => γ (y + 1)) = γ from funext h]

/-- **The sign of a crossing, branch by branch.** Any two branches at a crossing have independent
projected velocities; the sign of their depths times that of their determinant is the sign of the
crossing, and there are no other points over it. -/
theorem IsCross.sign_of_branches {q : ℝ × ℝ} {p b b' : Bool} (h : T.IsCross q p b b')
    {J J' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hJ : J ∈ T.jets) (hJ' : J' ∈ T.jets) (hq : proj J.1 = q)
    (hq' : proj J'.1 = q) (hne : J.1 ≠ J'.1) :
    det2 (proj J.2) (proj J'.2) ≠ 0 ∧
      (SignType.sign (J'.1.2.1 - J.1.2.1) : ℝ) * (SignType.sign (det2 (proj J.2) (proj J'.2)) : ℝ) =
        (if (p = true ↔ b = b') then 1 else -1) ∧
      ∀ K ∈ T.jets, proj K.1 = q → K.1 = J.1 ∨ K.1 = J'.1 := by
  obtain ⟨j, hj, j', hj', -, -, hy, hall, hdet, hsign⟩ := h.exists_front_back
  rw [← hsign]
  rcases hall J hJ hq with e | e <;> rcases hall J' hJ' hq' with e' | e'
  · exact absurd (e.trans e'.symm) hne
  · obtain rfl := T.jets_ext hJ hj e
    obtain rfl := T.jets_ext hJ' hj' e'
    refine ⟨hdet, ?_, hall⟩
    rw [sign_pos (sub_pos.2 hy)]
    rcases lt_or_gt_of_ne hdet with h | h
    · rw [sign_neg h, Real.sign_of_neg h]; simp
    · rw [sign_pos h, Real.sign_of_pos h]; simp
  · obtain rfl := T.jets_ext hJ hj' e
    obtain rfl := T.jets_ext hJ' hj e'
    have hswap : det2 (proj J.2) (proj J'.2) = -det2 (proj J'.2) (proj J.2) := by
      simp only [det2]; ring
    refine ⟨by rw [hswap]; exact neg_ne_zero.2 hdet, ?_, fun K hK hKq => (hall K hK hKq).symm⟩
    rw [sign_neg (sub_neg.2 hy), hswap]
    rcases lt_or_gt_of_ne hdet with h | h
    · rw [sign_pos (neg_pos.2 h), Real.sign_of_neg h]; simp
    · rw [sign_neg (neg_neg_of_pos h), Real.sign_of_pos h]; simp
  · exact absurd (e.trans e'.symm) hne

/-- An inner point of a component gives a jet of the tangle. -/
theorem jet_mem {κ : Fin a ⊕ Fin c} {σ : ℝ} (hσ : σ ∈ interior (familyDomain κ)) :
    (T.comp κ σ, deriv (T.comp κ) σ) ∈ T.jets := by
  rcases κ with i | j
  exacts [Or.inl ⟨i, σ, interior_subset hσ, rfl⟩, Or.inr ⟨j, σ, rfl⟩]

/-- Two different points of closed curves over one point of the plane are inner points of their
components or lie on the same point outside. -/
theorem closedCurve_over (hT : ∀ i, (T.arc i 0).2.2 = (T.arc i 1).2.2) {κ κ' : Fin a ⊕ Fin c}
    {s t : ℝ} (hp : proj (T.closedCurve κ s) = proj (T.closedCurve κ' t))
    (hne : T.closedCurve κ s ≠ T.closedCurve κ' t) :
    ∃ σ ∈ interior (familyDomain κ), ∃ σ' ∈ interior (familyDomain κ'),
      T.closedCurve κ s = T.comp κ σ ∧ T.closedCurve κ' t = T.comp κ' σ' := by
  simp only [proj, Prod.mk.injEq] at hp
  rcases closedCurve_cases hT κ s with ⟨σ, hσ, e⟩ | h <;>
    rcases closedCurve_cases hT κ' t with ⟨σ', hσ', e'⟩ | h'
  · exact ⟨σ, hσ, σ', hσ', e, e'⟩
  · exact absurd (hp.2 ▸ e ▸ comp_height_mem_Ioo (T := T) hσ) h'.2
  · exact absurd (hp.2.symm ▸ e' ▸ comp_height_mem_Ioo (T := T) hσ') h.2
  · exact absurd (Prod.ext hp.1 (Prod.ext (h.1.trans h'.1.symm) hp.2)) hne

/-- **Two closed curves link half the signed number of their double points.** -/
theorem gaussLinking_closedCurve_eq_sum (hP : T.HasPairedEnds) {κ κ' : Fin a ⊕ Fin c}
    (hκ : κ ≠ κ') (Q : Finset (ℝ × ℝ))
    (hQ : ∀ q, q ∈ Q ↔ ∃ σ ∈ interior (familyDomain κ), ∃ σ' ∈ interior (familyDomain κ'),
      T.comp κ σ ≠ T.comp κ' σ' ∧ proj (T.comp κ σ) = q ∧ proj (T.comp κ' σ') = q)
    (ε : ℝ × ℝ → ℤ)
    (hε : ∀ q ∈ Q, ∃ p b b', T.IsCross q p b b' ∧ ε q = if (p = true ↔ b = b') then 1 else -1) :
    gaussLinking 1 (T.closedCurve κ) (T.closedCurve κ') =
      2 * Real.pi * ((∑ q ∈ Q, ε q : ℤ) : ℝ) := by
  classical
  set γ := T.closedCurve κ
  set γ' := T.closedCurve κ'
  have h1 : ContDiff ℝ 2 γ := contDiff_infty.1 (T.contDiff_closedCurve κ) 2
  have h2 : ContDiff ℝ 2 γ' := contDiff_infty.1 (T.contDiff_closedCurve κ') 2
  have hd1 : Differentiable ℝ γ := h1.differentiable (by norm_num)
  have hd2 : Differentiable ℝ γ' := h2.differentiable (by norm_num)
  have hp1 : Periodic γ 1 := T.closedCurve_periodic κ
  have hp2 : Periodic γ' 1 := T.closedCurve_periodic κ'
  -- the times of the branches at a double point
  have hex : ∀ q ∈ Q, ∃ τ τ' : ℝ, proj (γ τ) = q ∧ proj (γ' τ') = q ∧
      (∀ r, proj (γ r) = q → (∃ r', proj (γ' r') = q) → ∃ n : ℤ, r = τ + n) ∧
      (∀ r, proj (γ' r) = q → (∃ r', proj (γ r') = q) → ∃ n : ℤ, r = τ' + n) ∧
      det2 (proj (deriv γ τ)) (proj (deriv γ' τ')) ≠ 0 ∧
      (SignType.sign ((γ' τ').2.1 - (γ τ).2.1) : ℝ) *
        (SignType.sign (det2 (proj (deriv γ τ)) (proj (deriv γ' τ'))) : ℝ) = ε q := by
    intro q hq
    obtain ⟨σ, hσ, σ', hσ', hne, hσq, hσq'⟩ := (hQ q).1 hq
    obtain ⟨p, b, b', hcr, hεq⟩ := hε q hq
    obtain ⟨hdet, hsgn, hall⟩ := hcr.sign_of_branches (jet_mem hσ) (jet_mem hσ') hσq hσq' hne
    obtain ⟨τ, d, hd, hτ, hτd, huniq⟩ := exists_time hP.1 hσ
    obtain ⟨τ', d', hd', hτ', hτd', huniq'⟩ := exists_time hP.1 hσ'
    have hsc : det2 (proj (deriv γ τ)) (proj (deriv γ' τ')) =
        d * d' * det2 (proj (deriv (T.comp κ) σ)) (proj (deriv (T.comp κ') σ')) := by
      rw [hτd, hτd']
      simp only [det2, proj, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    refine ⟨τ, τ', (congrArg proj hτ).trans hσq, (congrArg proj hτ').trans hσq', ?_, ?_, by
      rw [hsc]; exact mul_ne_zero (mul_pos hd hd').ne' hdet, ?_⟩
    · rintro r hr ⟨r', hr'⟩
      obtain ⟨ρ, hρ, ρ', hρ', e, -⟩ := closedCurve_over hP.1 (hr.trans hr'.symm)
        (closedCurve_ne hP hκ r r')
      refine huniq r (e.trans ?_)
      refine (hall _ (jet_mem hρ) (e ▸ hr)).resolve_right fun e' => hκ ?_
      exact (T.exists_period_of_comp_eq (interior_subset hρ) (interior_subset hσ') e').1
    · rintro r hr ⟨r', hr'⟩
      obtain ⟨ρ, hρ, ρ', hρ', -, e⟩ := closedCurve_over hP.1 (hr'.trans hr.symm)
        (closedCurve_ne hP hκ r' r)
      refine huniq' r (e.trans ?_)
      refine (hall _ (jet_mem hρ') (e ▸ hr)).resolve_left fun e' => hκ ?_
      exact (T.exists_period_of_comp_eq (interior_subset hρ') (interior_subset hσ) e').1.symm
    · rw [hsc, show γ τ = T.comp κ σ from hτ, show γ' τ' = T.comp κ' σ' from hτ', sign_mul,
        sign_pos (mul_pos hd hd'), one_mul, hsgn, hεq]
      split_ifs <;> simp
  choose! τ τ' hτ hτ' hu hu' hdet hsgn using hex
  obtain ⟨u₀, hu₀⟩ := exists_forall_ne_add_intCast (Q.image τ)
  obtain ⟨v₀, hv₀⟩ := exists_forall_ne_add_intCast (Q.image τ')
  let g : ℝ × ℝ → ℝ × ℝ := fun q =>
    (u₀ + Int.fract (τ q - u₀), v₀ + Int.fract (τ' q - v₀))
  have hshift : ∀ {f : ℝ → ℝ × ℝ × ℝ}, Periodic f 1 → ∀ x y : ℝ, f (y + Int.fract (x - y)) = f x :=
    fun {f} hf x y => by
      have h := hf.sub_int_mul_eq (x := x) ⌊x - y⌋
      rw [mul_one] at h
      rw [show y + Int.fract (x - y) = x - (⌊x - y⌋ : ℝ) by rw [Int.fract]; ring, h]
  have hshift' := fun {f : ℝ → ℝ × ℝ × ℝ} (hf : Periodic f 1) =>
    hshift (periodic_deriv_of_periodic hf)
  have place : ∀ {a r ρ : ℝ}, r ∈ Icc a (a + 1) → a + Int.fract (ρ - a) ∈ Ioo a (a + 1) →
      (∃ n : ℤ, r = ρ + n) → r = a + Int.fract (ρ - a) := by
    rintro a r ρ hr hρ ⟨n, rfl⟩
    rw [Int.fract] at hρ ⊢
    have h1 : ((n + ⌊ρ - a⌋ : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hr.2, hρ.1]
    have h2 : ((-1 : ℤ) : ℝ) < ((n + ⌊ρ - a⌋ : ℤ) : ℝ) := by push_cast; linarith [hr.1, hρ.2]
    have : n + ⌊ρ - a⌋ = 0 := by
      have := Int.cast_lt.1 h1
      have := Int.cast_lt.1 h2
      omega
    have : (n : ℝ) + (⌊ρ - a⌋ : ℝ) = 0 := by exact_mod_cast this
    linarith
  have hder : ∀ {f : ℝ → ℝ × ℝ × ℝ}, Differentiable ℝ f → ∀ r,
      deriv (fun s => turnToViewer (f s)) r = turnToViewer (deriv f r) :=
    fun {f} hf r => (hasDerivAt_turnToViewer (hf r).hasDerivAt).deriv
  have hcross : ∀ x : ℝ × ℝ,
      crossDet (fun r => turnToViewer (γ r)) (fun r => turnToViewer (γ' r)) x =
        det2 (proj (deriv γ x.1)) (proj (deriv γ' x.2)) := fun x => by
    rw [crossDet, hder hd1, hder hd2]
    simp only [turnToViewer, det2, proj]
  have hzero : ∀ x : ℝ × ℝ,
      planeDistSq (fun r => turnToViewer (γ r)) (fun r => turnToViewer (γ' r)) x = 0 ↔
        proj (γ x.1) = proj (γ' x.2) := fun x => by
    simp only [planeDistSq, turnToViewer, proj, Prod.mk.injEq]
    constructor
    · intro e
      constructor <;> nlinarith [sq_nonneg ((γ x.1).1 - (γ' x.2).1),
        sq_nonneg ((γ x.1).2.2 - (γ' x.2).2.2)]
    · rintro ⟨e₁, e₂⟩
      rw [e₁, e₂]
      ring
  have hg1 : ∀ q ∈ Q, proj (γ (g q).1) = q := fun q hq => by rw [hshift hp1]; exact hτ q hq
  have hg2 : ∀ q ∈ Q, proj (γ' (g q).2) = q := fun q hq => by rw [hshift hp2]; exact hτ' q hq
  have hto : ∀ {f : ℝ → ℝ × ℝ × ℝ}, ContDiff ℝ 2 f → ContDiff ℝ 2 fun r => turnToViewer (f r) :=
    fun h => h.fst.prodMk (h.snd.snd.prodMk h.snd.fst.neg)
  rw [← gaussLinking_turnToViewer hd1 hd2,
    gaussLinking_eq_sum_crossings one_pos (hto h1) (hto h2)
      (fun r => by simp only [hp1 r]) (fun r => by simp only [hp2 r])
      (fun s t h => closedCurve_ne hP hκ s t (by
        simp only [turnToViewer, Prod.mk.injEq, neg_inj] at h
        exact Prod.ext h.1 (Prod.ext h.2.2 h.2.1)))
      (C := Q.image g) (a := u₀) (b := v₀) ?_ ?_ ?_ ?_,
    Finset.sum_image fun q hq q' hq' e => by rw [← hg1 q hq, e, hg1 q' hq'],
    Int.cast_sum, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun q hq => ?_
    rw [hcross, ← hsgn q hq, mul_assoc]
    congr 2
    · simp only [heightDiff, turnToViewer, g, hshift hp1, hshift hp2]
      ring_nf
    · simp only [g, hshift' hp1, hshift' hp2]
  · intro x hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨shiftFract_mem_Ioo (hu₀ _ (Finset.mem_image_of_mem τ hq)),
      shiftFract_mem_Ioo (hv₀ _ (Finset.mem_image_of_mem τ' hq))⟩
  · intro x hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hx
    exact (hzero _).2 ((hg1 q hq).trans (hg2 q hq).symm)
  · intro x hx hz
    have he := (hzero x).1 hz
    obtain ⟨ρ, hρ, ρ', hρ', e, e'⟩ := closedCurve_over hP.1 he (closedCurve_ne hP hκ x.1 x.2)
    have hq : proj (γ x.1) ∈ Q := (hQ _).2 ⟨ρ, hρ, ρ', hρ',
      e ▸ e' ▸ closedCurve_ne hP hκ x.1 x.2, by rw [← e], by rw [← e', he]⟩
    exact Finset.mem_image.2 ⟨_, hq, Prod.ext
      (place hx.1 (shiftFract_mem_Ioo (hu₀ _ (Finset.mem_image_of_mem τ hq)))
        (hu _ hq _ rfl ⟨x.2, he.symm⟩)).symm
      (place hx.2 (shiftFract_mem_Ioo (hv₀ _ (Finset.mem_image_of_mem τ' hq)))
        (hu' _ hq _ he.symm ⟨x.1, rfl⟩)).symm⟩
  · intro x hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hx
    rw [hcross]
    simp only [g, hshift' hp1, hshift' hp2]
    exact hdet q hq

end TangleB

namespace FiniteTypeFoundations.QTangleDecomposition

open TangleB

variable {X : Type} [DecidableEq X] {a c : ℕ} {D : QTangleDecomposition X} {e : X ≃ Fin a ⊕ Fin c}
  {T : TangleB a c}

/-- **Two closed curves of a drawn tangle link half their writhe.** -/
theorem Draws.gaussLinking_closedCurve_eq_writhe (hT : D.Draws e T) (hP : T.HasPairedEnds)
    {κ κ' : Fin a ⊕ Fin c} (hκ : κ ≠ κ') :
    gaussLinking 1 (T.closedCurve κ) (T.closedCurve κ') =
      2 * Real.pi * (D.writhe (e.symm κ) (e.symm κ') : ℝ) := by
  obtain ⟨z, hz⟩ := hT.exists_isPictureAt
  obtain ⟨Q, ε, hQ, hQc, hε, hsum⟩ := hz.exists_doublePoints κ κ'
  rw [gaussLinking_closedCurve_eq_sum hP hκ Q hQ ε fun q hq => ?_, hsum]
  obtain ⟨p, b, b', h⟩ := hQc q hq
  exact ⟨p, b, b', h, hε q p b b' h⟩

end FiniteTypeFoundations.QTangleDecomposition
