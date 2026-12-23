/-
The coevaluation defect is a defect.
-/
import Canon.Lemmas.ConformalNet.Dual.FoldedDefect

/-!
# The coevaluation defect is a defect

For a conformal net `A` the coevaluation defect satisfies the axioms of a defect: its value is `A`
on the doubled black part, where the black intervals act as two copies and the white ones by
scalars.

## Main results

* `ConformalNet.Net.IsCoevaluation.isDefect`: the coevaluation defect is a defect.
-/

open Set VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

namespace Interval

/-- The reflection across the right end reverses the orientation. -/
theorem Emb.not_isPreserving_reflectHi (J : Interval) : ¬ J.reflectHi.IsPreserving := fun h => by
  have h2 : 2 * J.hi - J.lo < 2 * J.hi - J.hi := h (Emb.lo_lt_hi J)
  linarith [J.lt]

end Interval

namespace BiInterval

variable {I J : BiInterval}

/-- The image of a double, read along the orientations. -/
theorem Emb.range_oriented_blackDouble (f : Emb I J) :
    f.blackDouble.oriented.range =
      Icc (-(f.toFun ⟨I.hi, I.toInterval.hi_mem⟩ : ℝ))
        (f.toFun ⟨I.hi, I.toInterval.hi_mem⟩ : ℝ) := by
  have hd := isBlackDouble_blackDouble f ⟨I.hi, I.toInterval.hi_mem⟩
  have hle : -I.hi ≤ I.hi := by linarith [I.hi_pos]
  have hG : f.blackDouble.toEmb.range = Icc (-(f.toFun ⟨I.hi, I.toInterval.hi_mem⟩ : ℝ))
      (f.toFun ⟨I.hi, I.toInterval.hi_mem⟩ : ℝ) := by
    rw [Interval.Emb.range_eq_Icc_of_isPreserving _ f.blackDouble.strictMono]
    exact congrArg₂ Icc ((hd ⟨-I.hi, le_rfl, hle⟩ I.hi_pos.le).2 rfl)
      ((hd ⟨I.hi, hle, le_rfl⟩ I.hi_pos.le).1 rfl)
  have hc : (f.blackDouble.toEmb.comp I.mirrorBlack.ofOriented).range =
      f.blackDouble.toEmb.range := by
    refine Subset.antisymm (by rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩) ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨I.mirrorBlack.toOriented x, congrArg (fun t => (f.blackDouble.toFun t : ℝ))
      (congrArg (fun e : Interval.Emb _ _ => e x) I.mirrorBlack.ofOriented_comp_toOriented)⟩
  show (J.mirrorBlack.toOriented.comp (f.blackDouble.toEmb.comp _)).range = _
  rw [range_toOriented_comp_ite, hc, hG]
  split_ifs
  · rfl
  · rw [Set.neg_Icc, neg_neg]

end BiInterval

namespace Net

variable {A T : Net} {τ : TensorProduct A.reverse A T} {s : BicolouredNet trivial T}
  (hA : A.IsConformal)
  (e : ∀ I : BiInterval,
    NormalStarAlgHom (s.alg I).alg ((BicolouredNet.identity A).alg I.mirrorBlack).alg)
  (he : ∀ I, Function.Bijective (e I).toStarAlgHom)
  (hmap : ∀ {I J : BiInterval} (f : BiInterval.Emb I J)
    (G : BiInterval.Emb I.mirrorBlack J.mirrorBlack), BiInterval.IsBlackDouble f G →
      ∀ x, e J (s.map f x) = (BicolouredNet.identity A).map G (e I x))
  (hl : ∀ {K : Interval} {I : BiInterval} (g : BiInterval.BlackEmb K I)
    (g' : BiInterval.WhiteEmb K.reverse I.mirrorBlack),
    (∀ u : K.reverse.carrier,
      (g'.toFun u : ℝ) = -g.toFun ⟨-u, Interval.neg_mem_of_reverse u.2⟩) →
      ∀ z x, τ.iso K z = leftFactor _ x →
        e I (s.black g z) = (BicolouredNet.identity A).white g' x)
  (hr : ∀ {K : Interval} {I : BiInterval} (g : BiInterval.BlackEmb K I)
    (g' : BiInterval.BlackEmb K I.mirrorBlack), (∀ u, (g'.toFun u : ℝ) = g.toFun u) →
      ∀ z y, τ.iso K z = rightFactor _ y →
        e I (s.black g z) = (BicolouredNet.identity A).black g' y)

include hl hr in
/-- A black interval acts on the coevaluation as its two copies. -/
theorem isFolded_coevaluation_black {K : Interval} {I : BiInterval} (g : BiInterval.BlackEmb K I) :
    A.IsFolded I.mirrorBlack.oriented g.toEmb.range fun z => e I (s.black g z) := by
  let j₁ := I.mirrorBlack.toOriented.comp (BiInterval.blackMirror g).toEmb
  let j₂ := I.mirrorBlack.toOriented.comp (BiInterval.blackInPlace g).toEmb
  have e₁ : ∀ z x, τ.iso K z = leftFactor _ x → e I (s.black g z) = A.map j₁ x := fun z x hz =>
    hl g (BiInterval.blackMirror g) (fun _ => rfl) z x hz
  have e₂ : ∀ z y, τ.iso K z = rightFactor _ y → e I (s.black g z) = A.map j₂ y := fun z y hz =>
    hr g (BiInterval.blackInPlace g) (fun _ => rfl) z y hz
  have s₁ : ∀ x, ∃ z, e I (s.black g z) = A.map j₁ x := fun x =>
    ((τ.bijective K).2 (leftFactor _ x)).imp fun z hz => e₁ z x hz
  have s₂ : ∀ y, ∃ z, e I (s.black g z) = A.map j₂ y := fun y =>
    ((τ.bijective K).2 (rightFactor _ y)).imp fun z hz => e₂ z y hz
  obtain ⟨φ, hφ, h⟩ := exists_isOrientedHom_comp (N := s.alg I) (P := A.alg I.mirrorBlack.oriented)
    (e I) (s.black_oriented g)
  have hR : ∀ R : VonNeumannAlgebra (A.alg I.mirrorBlack.oriented).space,
      (∀ x, (A.map j₁ x).1 ∈ R) → (∀ y, (A.map j₂ y).1 ∈ R) →
        ∀ z, (e I (s.black g z)).1 ∈ R := fun R h₁ h₂ z =>
    mem_of_eq (h z) (τ.apply_mem hφ R
      (fun w x hw => mem_of_eq ((h w).symm.trans (e₁ w x hw)) (h₁ x))
      (fun w y hw => mem_of_eq ((h w).symm.trans (e₂ w y hw)) (h₂ y)) z)
  have r₁ : (BiInterval.blackMirror g).toEmb.range = -g.toEmb.range :=
    Interval.Emb.range_reverse g.toEmb
  have r₂ : (BiInterval.blackInPlace g).toEmb.range = g.toEmb.range := rfl
  have q₁ := BiInterval.range_toOriented_comp_ite (BiInterval.blackMirror g).toEmb
  have q₂ := BiInterval.range_toOriented_comp_ite (BiInterval.blackInPlace g).toEmb
  rw [r₁] at q₁
  rw [r₂] at q₂
  rcases Bool.eq_false_or_eq_true I.mirrorBlack.positive with hp | hp <;>
    simp only [hp, Bool.false_eq_true, ↓reduceIte, neg_neg] at q₁ q₂
  · exact ⟨_, _, j₂, j₁, q₂, q₁, s₂, s₁, fun R h₂ h₁ => hR R h₁ h₂⟩
  · exact ⟨_, _, j₁, j₂, q₁, q₂, s₁, s₂, hR⟩

include hmap in
/-- A bicoloured interval acts on the coevaluation as its double. -/
theorem coevaluation_map_eq {I J : BiInterval} (f : BiInterval.Emb I J) (x : (s.alg I).Elements) :
    e J (s.map f x) = A.map f.blackDouble.oriented (e I x) :=
  hmap f _ f.isBlackDouble_blackDouble x

/-- The image of an embedding of bicoloured intervals, up to the image of the right end. -/
theorem range_eq_Icc_bi_right {I J : BiInterval} (f : BiInterval.Emb I J) :
    ∃ c, c < 0 ∧ f.toEmb.range = Icc c (f.toFun ⟨I.hi, I.toInterval.hi_mem⟩ : ℝ) :=
  ⟨_, f.apply_neg (x := ⟨I.lo, I.toInterval.lo_mem⟩) I.lo_neg,
    Interval.Emb.range_eq_Icc_of_isPreserving _ f.strictMono⟩

/-- The image of a black interval. -/
theorem range_eq_Icc_black {K : Interval} {I : BiInterval} (g : BiInterval.BlackEmb K I) :
    ∃ p q, 0 < p ∧ p < q ∧ q ≤ I.hi ∧ g.toEmb.range = Icc p q := by
  obtain ⟨p, q, -, hpq, hq, h⟩ := g.toEmb.range_eq_Icc
  obtain ⟨u, hu⟩ := h.ge (left_mem_Icc.2 hpq.le)
  exact ⟨p, q, lt_of_lt_of_eq (g.pos u) hu, hpq, hq, h⟩

include hA he hmap hl hr in
/-- Locality of a bicoloured and a black interval. -/
theorem coevaluation_locality_black {I J : BiInterval} {K : Interval} (f : BiInterval.Emb I J)
    (g : BiInterval.BlackEmb K J)
    (h : Disjoint (interior f.toEmb.range) (interior g.toEmb.range))
    (x : (s.alg I).Elements) (y : (T.alg K).Elements) :
    s.map f x * s.black g y = s.black g y * s.map f x := by
  refine mul_comm_of_bijective (e J) (he J) ?_
  obtain ⟨c, hc, hf⟩ := range_eq_Icc_bi_right f
  obtain ⟨p, q, hp, hpq, -, hg⟩ := range_eq_Icc_black g
  have hd := f.apply_pos (x := ⟨I.hi, I.toInterval.hi_mem⟩) I.hi_pos
  set d := (f.toFun ⟨I.hi, I.toInterval.hi_mem⟩ : ℝ)
  rw [hf, hg, interior_Icc, interior_Icc] at h
  have hdp : d ≤ p := le_of_not_gt fun hpd => by
    obtain ⟨t, ht, ht'⟩ := exists_between (α := ℝ) (lt_min hpd hpq)
    exact Set.disjoint_left.1 h ⟨by linarith, ht'.trans_le (min_le_left d q)⟩
      ⟨ht, ht'.trans_le (min_le_right d q)⟩
  rw [coevaluation_map_eq e hmap f x]
  refine (isFolded_coevaluation_black e hl hr g).commute hA _ ?_ ?_ _ y <;>
    rw [BiInterval.Emb.range_oriented_blackDouble, hg, interior_Icc]
  · rw [interior_Icc]
    exact Set.disjoint_left.2 fun t ht ht' => by linarith [ht.2, ht'.1]
  · rw [Set.neg_Icc, interior_Icc]
    exact Set.disjoint_left.2 fun t ht ht' => by linarith [ht.1, ht'.2]

include hA he hl hr in
/-- Locality of two black intervals. -/
theorem coevaluation_locality_black_black {K L : Interval} {J : BiInterval}
    (f : BiInterval.BlackEmb K J) (g : BiInterval.BlackEmb L J)
    (h : Disjoint (interior f.toEmb.range) (interior g.toEmb.range))
    (x : (T.alg K).Elements) (y : (T.alg L).Elements) :
    s.black f x * s.black g y = s.black g y * s.black f x := by
  refine mul_comm_of_bijective (e J) (he J) ?_
  obtain ⟨p, q, hp, -, -, hf⟩ := range_eq_Icc_black f
  obtain ⟨p', q', hp', -, -, hg⟩ := range_eq_Icc_black g
  refine (isFolded_coevaluation_black e hl hr f).commute_folded hA
    (isFolded_coevaluation_black e hl hr g) h ?_ x y
  rw [hf, hg, Set.neg_Icc, interior_Icc, interior_Icc]
  exact Set.disjoint_left.2 fun t ht ht' => by linarith [ht.1, ht'.2]

include hA he hmap in
/-- A double of the whole black part generates. -/
theorem coevaluation_le_of_hi {I K : BiInterval} (f : BiInterval.Emb I K)
    (hhi : (f.toFun ⟨I.hi, I.toInterval.hi_mem⟩ : ℝ) = K.hi)
    {R : VonNeumannAlgebra (A.alg K.mirrorBlack.oriented).space}
    (hR : ∀ x, (e K (s.map f x)).1 ∈ R) : (A.alg K.mirrorBlack.oriented).alg ≤ R := by
  refine hA.le_of_range_eq f.blackDouble.oriented ?_ fun w => ?_
  · rw [BiInterval.Emb.range_oriented_blackDouble, hhi, Interval.carrier,
      BiInterval.mirrorBlack_oriented_lo, BiInterval.mirrorBlack_oriented_hi]
  · obtain ⟨x, rfl⟩ := (he I).2 w
    exact coevaluation_map_eq e hmap f x ▸ hR x

/-- **The coevaluation defect of a conformal net is a defect.** -/
theorem IsCoevaluation.isDefect {A T : Net} {τ : TensorProduct A.reverse A T}
    {s : BicolouredNet trivial T} (hA : A.IsConformal) (h : A.IsCoevaluation τ s) : s.IsDefect := by
  obtain ⟨e, he, hmap, hl, hr⟩ := h
  have hwhite : ∀ {K : Interval} {I : BiInterval} (g : BiInterval.WhiteEmb K I)
      (y : (trivial.alg K).Elements), ∃ c : ℂ, s.white g y = c • 1 := fun g y =>
    exists_map_eq_smul_one _ (s.white_oriented g).map_one y
  have hf_hi : ∀ {I K : BiInterval} (f : BiInterval.Emb I K),
      K.hi ∈ f.toEmb.range → (f.toFun ⟨I.hi, I.toInterval.hi_mem⟩ : ℝ) = K.hi := fun f hmem => by
    obtain ⟨c, -, hc⟩ := range_eq_Icc_bi_right f
    exact le_antisymm (f.toFun _).2.2 (hc ▸ hmem).2
  refine
    { locality_white := fun f g _ x y => ?_
      locality_black := fun f g hfg => coevaluation_locality_black hA e he hmap hl hr f g hfg
      locality_white_white := fun f g _ x y => ?_
      locality_black_black := fun f g hfg =>
        coevaluation_locality_black_black hA e he hl hr f g hfg
      locality_white_black := fun f g x y => ?_
      additivity := fun {I J K} f g hcov => ?_
      additivity_white := fun {I K L} f g hcov => ?_
      additivity_black := fun {I K L} f g hcov => ?_
      vacuumSectorLo := fun I {m} h h' hpos => ?_
      vacuumSectorHi := fun I {m} h h' hpos => ?_ }
  · obtain ⟨c, hc⟩ := hwhite g y
    rw [hc]
    exact mul_smul_one_comm _ c
  · obtain ⟨c, hc⟩ := hwhite g y
    rw [hc]
    exact mul_smul_one_comm _ c
  · obtain ⟨c, hc⟩ := hwhite f x
    rw [hc]
    exact (mul_smul_one_comm _ c).symm
  · refine isGeneratedBy_of_bijective (e K) (he K) _ _ fun R hfR hgR => ?_
    rcases (hcov.ge K.toInterval.hi_mem : K.hi ∈ f.toEmb.range ∪ g.toEmb.range) with hm | hm
    · exact coevaluation_le_of_hi hA e he hmap f (hf_hi f hm) hfR
    · exact coevaluation_le_of_hi hA e he hmap g (hf_hi g hm) hgR
  · refine isGeneratedBy_of_bijective (e K) (he K) _ _ fun R hfR _ => ?_
    refine coevaluation_le_of_hi hA e he hmap f (hf_hi f ?_) hfR
    refine (hcov.ge K.toInterval.hi_mem :
      K.hi ∈ f.toEmb.range ∪ g.toEmb.range).resolve_right ?_
    rintro ⟨u, hu⟩
    exact absurd (hu.symm.trans_lt (g.neg u)) (not_lt.2 K.hi_pos.le)
  · refine isGeneratedBy_of_bijective (e K) (he K) _ _ fun R hfR hgR => ?_
    by_cases hhi : (f.toFun ⟨I.hi, I.toInterval.hi_mem⟩ : ℝ) = K.hi
    · exact coevaluation_le_of_hi hA e he hmap f hhi hfR
    obtain ⟨c, hc, hf⟩ := range_eq_Icc_bi_right f
    obtain ⟨p, q, hp, hpq, hq, hg⟩ := range_eq_Icc_black g
    have hd := f.apply_pos (x := ⟨I.hi, I.toInterval.hi_mem⟩) I.hi_pos
    have hdle : (f.toFun ⟨I.hi, I.toInterval.hi_mem⟩ : ℝ) ≤ K.hi := (f.toFun _).2.2
    set d := (f.toFun ⟨I.hi, I.toInterval.hi_mem⟩ : ℝ) with hddef
    rw [hf, hg] at hcov
    have hqK : q = K.hi := by
      rcases (hcov.ge K.toInterval.hi_mem : K.hi ∈ Icc c d ∪ Icc p q) with hm | hm
      · exact absurd (le_antisymm hdle hm.2) hhi
      · exact le_antisymm hq hm.2
    have hpd : p ≤ d := le_of_not_gt fun hdp => by
      obtain ⟨t, ht, ht'⟩ := exists_between (α := ℝ) hdp
      have htK : t ∈ K.toInterval.carrier :=
        ⟨by linarith [K.lo_neg], by linarith⟩
      rcases (hcov.ge htK : t ∈ Icc c d ∪ Icc p q) with hm | hm
      · linarith [hm.2]
      · linarith [hm.1]
    subst hqK
    refine (isFolded_coevaluation_black e hl hr g).le_of_middle hA f.blackDouble.oriented
      (c := -d) (d := d) (p := -p) (q := p) (by linarith)
      (BiInterval.Emb.range_oriented_blackDouble f) ?_ ?_ (by linarith) hpd (.inr ⟨?_, ?_⟩)
      (fun w => ?_) hgR
    · rw [BiInterval.mirrorBlack_oriented_lo]
      linarith
    · rw [BiInterval.mirrorBlack_oriented_hi]
      exact hpq
    · rw [hg, BiInterval.mirrorBlack_oriented_hi]
    · rw [hg, BiInterval.mirrorBlack_oriented_lo, Set.neg_Icc]
    · obtain ⟨x, rfl⟩ := (he I).2 w
      exact coevaluation_map_eq e hmap f x ▸ hfR x
  · obtain ⟨S, -⟩ := hA.vacuumSectorLo I.mirrorBlack.oriented
      (m := 0) (by rw [BiInterval.mirrorBlack_oriented_lo]; exact neg_neg_of_pos I.hi_pos)
      (by rw [BiInterval.mirrorBlack_oriented_hi]; exact I.hi_pos)
    exact extendsToDouble_trivial _ (s.white_oriented _).map_one (S.pullback (e I) (he I)) _ _
  · have hloO := I.mirrorBlack_oriented_lo
    have hhiO := I.mirrorBlack_oriented_hi
    have hm₁ : I.mirrorBlack.oriented.lo < -m := by rw [hloO]; linarith
    have hmn : -m < m := by linarith
    have hn : m < I.mirrorBlack.oriented.hi := hhiO ▸ h'
    obtain ⟨S, -⟩ := hA.vacuumSectorLo I.mirrorBlack.oriented hm₁ (hmn.trans hn)
    let g := I.finalBlack h h'
    obtain ⟨Φ, hΦ, hΦ₁, hΦ₂⟩ := hA.exists_rep_ends
      (D₁ := (I.toInterval.final h').doubleHi.reverse) (D₂ := (I.toInterval.final h').doubleHi)
      hm₁ hmn hn (by rw [hloO]; show -(2 * I.hi - m) = 2 * -I.hi - -m; ring) rfl rfl
      (by rw [hhiO]; rfl) S
    let j₁ := I.mirrorBlack.toOriented.comp (BiInterval.blackMirror g).toEmb
    let j₂ := I.mirrorBlack.toOriented.comp (BiInterval.blackInPlace g).toEmb
    have hs : ∀ t : ℝ, I.mirrorBlack.sign * t = t := fun t => by
      simp [BiInterval.sign, BiInterval.mirrorBlack, hpos]
    have hj₁ : ∀ t, (j₁ t : ℝ) = t := fun t => (hs _).trans (neg_neg _)
    have hj₂ : ∀ t, (j₂ t : ℝ) = t := fun t => hs _
    have hgp : g.IsPreserving := iff_of_true (fun _ _ hab => hab) hpos
    have hw : IsOrientedHom True (s.black g) :=
      ⟨(s.black_oriented g).map_one, (s.black_oriented g).map_star,
        fun _ => (s.black_oriented g).map_mul hgp, fun hn => absurd True.intro hn,
        (s.black_oriented g).normal⟩
    refine τ.extendsToDouble hw _ _ (Interval.Emb.isPreserving_incl _ _)
      (Interval.Emb.not_isPreserving_reflectHi _) (S.pullback (e I) (he I)) Φ hΦ
      (fun z x hz => ?_) (fun z y hz => ?_)
    · have hz' : e I (s.black g z) = A.map j₁ x := hl g _ (fun _ => rfl) z x hz
      refine ⟨?_, ?_⟩
      · refine (((hΦ₁ _ j₁ fun t => ?_).1 fun t => ?_) x).trans (congrArg S.rep hz'.symm)
        · rw [hj₁]; exact t.2.2
        · exact (neg_neg _).trans (hj₁ t).symm
      · refine (((hΦ₁ _ j₁ fun t => ?_).2 fun t => ?_) x).trans
          (congrArg (fun w => (S.right w).unop) hz'.symm)
        · rw [hj₁]; exact t.2.2
        · rw [hj₁, hloO]
          show -(2 * I.hi - -(t : ℝ)) = 2 * -I.hi - t
          ring
    · have hz' : e I (s.black g z) = A.map j₂ y := hr g _ (fun _ => rfl) z y hz
      refine ⟨?_, ?_⟩
      · refine (((hΦ₂ _ j₂ fun t => ?_).1 fun t => ?_) y).trans (congrArg S.rep hz'.symm)
        · rw [hj₂]; exact t.2.1
        · exact (hj₂ t).symm
      · refine (((hΦ₂ _ j₂ fun t => ?_).2 fun t => ?_) y).trans
          (congrArg (fun w => (S.right w).unop) hz'.symm)
        · rw [hj₂]; exact t.2.1
        · rw [hj₂, hhiO]
          rfl

end Net

end ConformalNet
