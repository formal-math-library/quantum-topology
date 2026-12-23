/-
The evaluation defect is a defect.
-/
import Canon.Lemmas.ConformalNet.Dual.Double
import Canon.Lemmas.ConformalNet.Dual.FoldedDefectPieces
import Canon.Lemmas.ConformalNet.Dual.FoldedDefectVacuum
import Canon.Lemmas.ConformalNet.Reverse
import Canon.Lemmas.VonNeumann.FiniteFactor.TracialForm
import Canon.Lemmas.ConformalNet.Dual.FoldedElements
import Canon.Lemmas.ConformalNet.ElementMapComp

/-!
# The evaluation defect is a defect

For a conformal net `A` the evaluation defect satisfies the axioms of a defect. On an interval it
is `A` on the doubled white part: a white piece acts as its two copies, a black one by scalars, so
locality and strong additivity come from those of `A`, and the vacuum sector axiom at a white end
from the two doubles at the ends of the doubled white part.

## Main results

* `ConformalNet.Net.IsEvaluation.isDefect`: the evaluation defect is a defect.
-/

open Set VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

namespace BiInterval

variable {I J : BiInterval}

/-- The image of a double, read along the orientations. -/
theorem Emb.range_oriented_whiteDouble (f : Emb I J) :
    f.whiteDouble.oriented.range =
      Icc (f.toFun ⟨I.lo, I.toInterval.lo_mem⟩ : ℝ)
        (-(f.toFun ⟨I.lo, I.toInterval.lo_mem⟩ : ℝ)) := by
  have hd := isWhiteDouble_whiteDouble f ⟨I.lo, I.toInterval.lo_mem⟩
  have hG : f.whiteDouble.toEmb.range = Icc (f.toFun ⟨I.lo, I.toInterval.lo_mem⟩ : ℝ)
      (-(f.toFun ⟨I.lo, I.toInterval.lo_mem⟩ : ℝ)) := by
    rw [Interval.Emb.range_eq_Icc_of_isPreserving _ f.whiteDouble.strictMono]
    have hle : I.lo ≤ -I.lo := by linarith [I.lo_neg]
    exact congrArg₂ Icc ((hd ⟨I.lo, le_rfl, hle⟩ I.lo_neg.le).1 rfl)
      ((hd ⟨-I.lo, hle, le_rfl⟩ I.lo_neg.le).2 rfl)
  have hc : (f.whiteDouble.toEmb.comp I.mirrorWhite.ofOriented).range =
      f.whiteDouble.toEmb.range := by
    refine Subset.antisymm (by rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩) ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨I.mirrorWhite.toOriented x, congrArg (fun t => (f.whiteDouble.toFun t : ℝ))
      (congrArg (fun e : Interval.Emb _ _ => e x) I.mirrorWhite.ofOriented_comp_toOriented)⟩
  show (J.mirrorWhite.toOriented.comp (f.whiteDouble.toEmb.comp _)).range = _
  rw [range_toOriented_comp_ite, hc, hG]
  split_ifs
  · rfl
  · rw [Set.neg_Icc, neg_neg]

end BiInterval

namespace Net

variable {A T : Net} {τ : TensorProduct A A.reverse T} {r : BicolouredNet T trivial}
  (hA : A.IsConformal)
  (e : ∀ I : BiInterval,
    NormalStarAlgHom (r.alg I).alg ((BicolouredNet.identity A).alg I.mirrorWhite).alg)
  (he : ∀ I, Function.Bijective (e I).toStarAlgHom)
  (hmap : ∀ {I J : BiInterval} (f : BiInterval.Emb I J)
    (G : BiInterval.Emb I.mirrorWhite J.mirrorWhite), BiInterval.IsWhiteDouble f G →
      ∀ x, e J (r.map f x) = (BicolouredNet.identity A).map G (e I x))
  (hl : ∀ {K : Interval} {I : BiInterval} (g : BiInterval.WhiteEmb K I)
    (g' : BiInterval.WhiteEmb K I.mirrorWhite), (∀ u, (g'.toFun u : ℝ) = g.toFun u) →
      ∀ z x, τ.iso K z = leftFactor _ x →
        e I (r.white g z) = (BicolouredNet.identity A).white g' x)
  (hr : ∀ {K : Interval} {I : BiInterval} (g : BiInterval.WhiteEmb K I)
    (g' : BiInterval.BlackEmb K.reverse I.mirrorWhite),
    (∀ u : K.reverse.carrier,
      (g'.toFun u : ℝ) = -g.toFun ⟨-u, Interval.neg_mem_of_reverse u.2⟩) →
      ∀ z y, τ.iso K z = rightFactor _ y →
        e I (r.white g z) = (BicolouredNet.identity A).black g' y)

/-- An element that equals one of an algebra belongs to it. -/
theorem mem_of_eq {M : VonNeumannAlgCat.{0}} {R : VonNeumannAlgebra M.space}
    {x y : M.Elements} (h : x = y) (hy : y.1 ∈ R) : x.1 ∈ R := h ▸ hy

include hl hr in
/-- A white interval acts on the evaluation as its two copies. -/
theorem isFolded_evaluation_white {K : Interval} {I : BiInterval} (g : BiInterval.WhiteEmb K I) :
    A.IsFolded I.mirrorWhite.oriented g.toEmb.range fun z => e I (r.white g z) := by
  let j₁ := I.mirrorWhite.toOriented.comp (BiInterval.whiteInPlace g).toEmb
  let j₂ := I.mirrorWhite.toOriented.comp (BiInterval.whiteMirror g).toEmb
  have e₁ : ∀ z x, τ.iso K z = leftFactor _ x → e I (r.white g z) = A.map j₁ x := fun z x hz =>
    hl g (BiInterval.whiteInPlace g) (fun _ => rfl) z x hz
  have e₂ : ∀ z y, τ.iso K z = rightFactor _ y → e I (r.white g z) = A.map j₂ y := fun z y hz =>
    hr g (BiInterval.whiteMirror g) (fun _ => rfl) z y hz
  have s₁ : ∀ x, ∃ z, e I (r.white g z) = A.map j₁ x := fun x =>
    ((τ.bijective K).2 (leftFactor _ x)).imp fun z hz => e₁ z x hz
  have s₂ : ∀ y, ∃ z, e I (r.white g z) = A.map j₂ y := fun y =>
    ((τ.bijective K).2 (rightFactor _ y)).imp fun z hz => e₂ z y hz
  obtain ⟨φ, hφ, h⟩ := exists_isOrientedHom_comp (N := r.alg I) (P := A.alg I.mirrorWhite.oriented)
    (e I) (r.white_oriented g)
  have hR : ∀ R : VonNeumannAlgebra (A.alg I.mirrorWhite.oriented).space,
      (∀ x, (A.map j₁ x).1 ∈ R) → (∀ y, (A.map j₂ y).1 ∈ R) →
        ∀ z, (e I (r.white g z)).1 ∈ R := fun R h₁ h₂ z =>
    mem_of_eq (h z) (τ.apply_mem hφ R
      (fun w x hw => mem_of_eq ((h w).symm.trans (e₁ w x hw)) (h₁ x))
      (fun w y hw => mem_of_eq ((h w).symm.trans (e₂ w y hw)) (h₂ y)) z)
  have r₂ : (BiInterval.whiteMirror g).toEmb.range = -g.toEmb.range :=
    Interval.Emb.range_reverse g.toEmb
  have r₁ : (BiInterval.whiteInPlace g).toEmb.range = g.toEmb.range := rfl
  have q₁ := BiInterval.range_toOriented_comp_ite (BiInterval.whiteInPlace g).toEmb
  have q₂ := BiInterval.range_toOriented_comp_ite (BiInterval.whiteMirror g).toEmb
  rw [r₁] at q₁
  rw [r₂] at q₂
  rcases Bool.eq_false_or_eq_true I.mirrorWhite.positive with hp | hp <;>
    simp only [hp, Bool.false_eq_true, ↓reduceIte, neg_neg] at q₁ q₂
  · exact ⟨_, _, j₁, j₂, q₁, q₂, s₁, s₂, hR⟩
  · exact ⟨_, _, j₂, j₁, q₂, q₁, s₂, s₁, fun R h₂ h₁ => hR R h₁ h₂⟩

include hmap in
/-- A bicoloured interval acts on the evaluation as its double. -/
theorem evaluation_map_eq {I J : BiInterval} (f : BiInterval.Emb I J) (x : (r.alg I).Elements) :
    e J (r.map f x) = A.map f.whiteDouble.oriented (e I x) :=
  hmap f _ f.isWhiteDouble_whiteDouble x

/-- Elements whose images under an isomorphism commute commute. -/
theorem mul_comm_of_bijective {M N : VonNeumannAlgCat.{0}} (φ : NormalStarAlgHom M.alg N.alg)
    (hφ : Function.Bijective φ.toStarAlgHom) {x y : M.Elements} (h : Commute (φ x) (φ y)) :
    x * y = y * x :=
  hφ.1 ((_root_.map_mul φ.toStarAlgHom x y).trans
    (h.eq.trans (_root_.map_mul φ.toStarAlgHom y x).symm))

/-- A scalar commutes with everything. -/
theorem mul_smul_one_comm {M : VonNeumannAlgCat.{0}} (x : M.Elements) (c : ℂ) :
    x * c • (1 : M.Elements) = c • (1 : M.Elements) * x :=
  Subtype.ext (show x.1 * c • (1 : M.space →L[ℂ] M.space) = c • 1 * x.1 by simp)

/-- The image of an embedding of bicoloured intervals, from the image of the left end. -/
theorem range_eq_Icc_bi {I J : BiInterval} (f : BiInterval.Emb I J) :
    ∃ d, 0 < d ∧ f.toEmb.range = Icc (f.toFun ⟨I.lo, I.toInterval.lo_mem⟩ : ℝ) d :=
  ⟨_, f.apply_pos (x := ⟨I.hi, I.toInterval.hi_mem⟩) I.hi_pos,
    Interval.Emb.range_eq_Icc_of_isPreserving _ f.strictMono⟩

/-- The image of a white interval. -/
theorem range_eq_Icc_white {K : Interval} {I : BiInterval} (g : BiInterval.WhiteEmb K I) :
    ∃ p q, I.lo ≤ p ∧ p < q ∧ q < 0 ∧ g.toEmb.range = Icc p q := by
  obtain ⟨p, q, hp, hpq, -, h⟩ := g.toEmb.range_eq_Icc
  obtain ⟨u, hu⟩ := h.ge (right_mem_Icc.2 hpq.le)
  exact ⟨p, q, hp, hpq, lt_of_eq_of_lt hu.symm (g.neg u), h⟩

include hA he hmap hl hr in
/-- Locality of a bicoloured and a white interval. -/
theorem evaluation_locality_white {I J : BiInterval} {K : Interval} (f : BiInterval.Emb I J)
    (g : BiInterval.WhiteEmb K J)
    (h : Disjoint (interior f.toEmb.range) (interior g.toEmb.range))
    (x : (r.alg I).Elements) (y : (T.alg K).Elements) :
    r.map f x * r.white g y = r.white g y * r.map f x := by
  refine mul_comm_of_bijective (e J) (he J) ?_
  obtain ⟨d, hd, hf⟩ := range_eq_Icc_bi f
  obtain ⟨p, q, -, hpq, hq, hg⟩ := range_eq_Icc_white g
  have hc := f.apply_neg (x := ⟨I.lo, I.toInterval.lo_mem⟩) I.lo_neg
  set c := (f.toFun ⟨I.lo, I.toInterval.lo_mem⟩ : ℝ)
  rw [hf, hg, interior_Icc, interior_Icc] at h
  have hqc : q ≤ c := le_of_not_gt fun hcq => by
    obtain ⟨t, ht, ht'⟩ := exists_between (α := ℝ) (max_lt hpq hcq)
    exact Set.disjoint_left.1 h ⟨(le_max_right p c).trans_lt ht, by linarith⟩
      ⟨(le_max_left p c).trans_lt ht, ht'⟩
  rw [evaluation_map_eq e hmap f x]
  refine (isFolded_evaluation_white e hl hr g).commute hA _ ?_ ?_ _ y <;>
    rw [BiInterval.Emb.range_oriented_whiteDouble, hg, interior_Icc]
  · rw [interior_Icc]
    exact Set.disjoint_left.2 fun t ht ht' => by linarith [ht.1, ht'.2]
  · rw [Set.neg_Icc, interior_Icc]
    exact Set.disjoint_left.2 fun t ht ht' => by linarith [ht.2, ht'.1]

include hA he hl hr in
/-- Locality of two white intervals. -/
theorem evaluation_locality_white_white {K L : Interval} {J : BiInterval}
    (f : BiInterval.WhiteEmb K J) (g : BiInterval.WhiteEmb L J)
    (h : Disjoint (interior f.toEmb.range) (interior g.toEmb.range))
    (x : (T.alg K).Elements) (y : (T.alg L).Elements) :
    r.white f x * r.white g y = r.white g y * r.white f x := by
  refine mul_comm_of_bijective (e J) (he J) ?_
  obtain ⟨p, q, -, -, hq, hf⟩ := range_eq_Icc_white f
  obtain ⟨p', q', -, -, hq', hg⟩ := range_eq_Icc_white g
  refine (isFolded_evaluation_white e hl hr f).commute_folded hA
    (isFolded_evaluation_white e hl hr g) h ?_ x y
  rw [hf, hg, Set.neg_Icc, interior_Icc, interior_Icc]
  exact Set.disjoint_left.2 fun t ht ht' => by linarith [ht.2, ht'.1]

include hA he hmap in
/-- A double of the whole white part generates. -/
theorem evaluation_le_of_lo {I K : BiInterval} (f : BiInterval.Emb I K)
    (hlo : (f.toFun ⟨I.lo, I.toInterval.lo_mem⟩ : ℝ) = K.lo)
    {R : VonNeumannAlgebra (A.alg K.mirrorWhite.oriented).space}
    (hR : ∀ x, (e K (r.map f x)).1 ∈ R) : (A.alg K.mirrorWhite.oriented).alg ≤ R := by
  refine hA.le_of_range_eq f.whiteDouble.oriented ?_ fun w => ?_
  · rw [BiInterval.Emb.range_oriented_whiteDouble, hlo, Interval.carrier,
      BiInterval.mirrorWhite_oriented_lo, BiInterval.mirrorWhite_oriented_hi]
  · obtain ⟨x, rfl⟩ := (he I).2 w
    exact evaluation_map_eq e hmap f x ▸ hR x

/-- **The evaluation defect of a conformal net is a defect.** -/
theorem IsEvaluation.isDefect {A T : Net} {τ : TensorProduct A A.reverse T}
    {r : BicolouredNet T trivial} (hA : A.IsConformal) (h : A.IsEvaluation τ r) : r.IsDefect := by
  obtain ⟨e, he, hmap, hl, hr⟩ := h
  have hblack : ∀ {K : Interval} {I : BiInterval} (g : BiInterval.BlackEmb K I)
      (y : (trivial.alg K).Elements), ∃ c : ℂ, r.black g y = c • 1 := fun g y =>
    exists_map_eq_smul_one _ (r.black_oriented g).map_one y
  have hf_lo : ∀ {I K : BiInterval} (f : BiInterval.Emb I K),
      K.lo ∈ f.toEmb.range → (f.toFun ⟨I.lo, I.toInterval.lo_mem⟩ : ℝ) = K.lo := fun f hmem => by
    obtain ⟨d, -, hd⟩ := range_eq_Icc_bi f
    exact le_antisymm (hd ▸ hmem).1 (f.toFun _).2.1
  refine
    { locality_white := fun f g hfg => evaluation_locality_white hA e he hmap hl hr f g hfg
      locality_black := fun f g _ x y => ?_
      locality_white_white := fun f g hfg => evaluation_locality_white_white hA e he hl hr f g hfg
      locality_black_black := fun f g _ x y => ?_
      locality_white_black := fun f g x y => ?_
      additivity := fun {I J K} f g hcov => ?_
      additivity_white := fun {I K L} f g hcov => ?_
      additivity_black := fun {I K L} f g hcov => ?_
      vacuumSectorLo := fun I {m} h h' hpos => ?_
      vacuumSectorHi := fun I {m} h h' hpos => ?_ }
  · obtain ⟨c, hc⟩ := hblack g y
    rw [hc]
    exact mul_smul_one_comm _ c
  · obtain ⟨c, hc⟩ := hblack g y
    rw [hc]
    exact mul_smul_one_comm _ c
  · obtain ⟨c, hc⟩ := hblack g y
    rw [hc]
    exact mul_smul_one_comm _ c
  · refine isGeneratedBy_of_bijective (e K) (he K) _ _ fun R hfR hgR => ?_
    rcases (hcov.ge K.toInterval.lo_mem : K.lo ∈ f.toEmb.range ∪ g.toEmb.range) with hm | hm
    · exact evaluation_le_of_lo hA e he hmap f (hf_lo f hm) hfR
    · exact evaluation_le_of_lo hA e he hmap g (hf_lo g hm) hgR
  · refine isGeneratedBy_of_bijective (e K) (he K) _ _ fun R hfR hgR => ?_
    by_cases hlo : (f.toFun ⟨I.lo, I.toInterval.lo_mem⟩ : ℝ) = K.lo
    · exact evaluation_le_of_lo hA e he hmap f hlo hfR
    obtain ⟨d, hd, hf⟩ := range_eq_Icc_bi f
    obtain ⟨p, q, hp, hpq, hq, hg⟩ := range_eq_Icc_white g
    have hc := f.apply_neg (x := ⟨I.lo, I.toInterval.lo_mem⟩) I.lo_neg
    have hcge : K.lo ≤ (f.toFun ⟨I.lo, I.toInterval.lo_mem⟩ : ℝ) := (f.toFun _).2.1
    set c := (f.toFun ⟨I.lo, I.toInterval.lo_mem⟩ : ℝ) with hcdef
    rw [hf, hg] at hcov
    have hpK : p = K.lo := by
      rcases (hcov.ge K.toInterval.lo_mem : K.lo ∈ Icc c d ∪ Icc p q) with hm | hm
      · exact absurd (le_antisymm hm.1 hcge) hlo
      · exact le_antisymm hm.1 hp
    have hcq : c ≤ q := le_of_not_gt fun hqc => by
      obtain ⟨t, ht, ht'⟩ := exists_between (α := ℝ) hqc
      have htK : t ∈ K.toInterval.carrier :=
        ⟨by linarith, by linarith [K.hi_pos]⟩
      rcases (hcov.ge htK : t ∈ Icc c d ∪ Icc p q) with hm | hm
      · linarith [hm.1]
      · linarith [hm.2]
    subst hpK
    refine (isFolded_evaluation_white e hl hr g).le_of_middle hA f.whiteDouble.oriented
      (c := c) (d := -c) (p := q) (q := -q) (by linarith)
      (BiInterval.Emb.range_oriented_whiteDouble f) ?_ ?_ hcq (by linarith) (.inl ⟨?_, ?_⟩)
      (fun w => ?_) hgR
    · rw [BiInterval.mirrorWhite_oriented_lo]
      exact hpq
    · rw [BiInterval.mirrorWhite_oriented_hi]
      linarith
    · rw [hg, BiInterval.mirrorWhite_oriented_lo]
    · rw [hg, BiInterval.mirrorWhite_oriented_hi, Set.neg_Icc]
    · obtain ⟨x, rfl⟩ := (he I).2 w
      exact evaluation_map_eq e hmap f x ▸ hfR x
  · refine isGeneratedBy_of_bijective (e K) (he K) _ _ fun R hfR _ => ?_
    refine evaluation_le_of_lo hA e he hmap f (hf_lo f ?_) hfR
    refine (hcov.ge K.toInterval.lo_mem :
      K.lo ∈ f.toEmb.range ∪ g.toEmb.range).resolve_right ?_
    rintro ⟨u, hu⟩
    exact absurd ((g.pos u).trans_eq hu) (not_lt.2 K.lo_neg.le)
  · have hloO := I.mirrorWhite_oriented_lo
    have hhiO := I.mirrorWhite_oriented_hi
    have hm₁ : I.mirrorWhite.oriented.lo < m := hloO ▸ h
    have hmn : m < -m := by linarith
    have hn : -m < I.mirrorWhite.oriented.hi := by rw [hhiO]; linarith
    obtain ⟨S, -⟩ := hA.vacuumSectorLo I.mirrorWhite.oriented hm₁ (hmn.trans hn)
    let g := I.initialWhite h h'
    obtain ⟨Φ, hΦ, hΦ₁, hΦ₂⟩ := hA.exists_rep_ends (D₁ := (I.toInterval.initial h).doubleLo)
      (D₂ := (I.toInterval.initial h).doubleLo.reverse) hm₁ hmn hn (by rw [hloO]; rfl) rfl rfl
      (by rw [hhiO]; show -(2 * I.lo - m) = 2 * -I.lo - -m; ring) S
    let j₁ := I.mirrorWhite.toOriented.comp (BiInterval.whiteInPlace g).toEmb
    let j₂ := I.mirrorWhite.toOriented.comp (BiInterval.whiteMirror g).toEmb
    have hs : ∀ t : ℝ, I.mirrorWhite.sign * t = t := fun t => by
      simp [BiInterval.sign, BiInterval.mirrorWhite, hpos]
    have hj₁ : ∀ t, (j₁ t : ℝ) = t := fun t => hs _
    have hj₂ : ∀ t, (j₂ t : ℝ) = t := fun t => (hs _).trans (neg_neg _)
    have hgp : g.IsPreserving := iff_of_true (fun _ _ hab => hab) hpos
    have hw : IsOrientedHom True (r.white g) :=
      ⟨(r.white_oriented g).map_one, (r.white_oriented g).map_star,
        fun _ => (r.white_oriented g).map_mul hgp, fun hn => absurd True.intro hn,
        (r.white_oriented g).normal⟩
    refine τ.extendsToDouble hw _ _ (Interval.Emb.isPreserving_incl _ _)
      (Interval.Emb.not_isPreserving_reflectLo _) (S.pullback (e I) (he I)) Φ hΦ
      (fun z x hz => ?_) (fun z y hz => ?_)
    · have hz' : e I (r.white g z) = A.map j₁ x := hl g _ (fun _ => rfl) z x hz
      refine ⟨?_, ?_⟩
      · refine (((hΦ₁ _ j₁ fun t => ?_).1 fun t => ?_) x).trans (congrArg S.rep hz'.symm)
        · rw [hj₁]; exact t.2.2
        · exact (hj₁ t).symm
      · refine (((hΦ₁ _ j₁ fun t => ?_).2 fun t => ?_) x).trans
          (congrArg (fun w => (S.right w).unop) hz'.symm)
        · rw [hj₁]; exact t.2.2
        · rw [hj₁, hloO]
          rfl
    · have hz' : e I (r.white g z) = A.map j₂ y := hr g _ (fun _ => rfl) z y hz
      refine ⟨?_, ?_⟩
      · refine (((hΦ₂ _ j₂ fun t => ?_).1 fun t => ?_) y).trans (congrArg S.rep hz'.symm)
        · rw [hj₂]; exact t.2.1
        · exact (neg_neg _).trans (hj₂ t).symm
      · refine (((hΦ₂ _ j₂ fun t => ?_).2 fun t => ?_) y).trans
          (congrArg (fun w => (S.right w).unop) hz'.symm)
        · rw [hj₂]; exact t.2.1
        · rw [hj₂, hhiO]
          show -(2 * I.lo - -(t : ℝ)) = 2 * -I.lo - t
          ring
  · obtain ⟨S, -⟩ := hA.vacuumSectorLo I.mirrorWhite.oriented
      (m := 0) (by rw [BiInterval.mirrorWhite_oriented_lo]; exact I.lo_neg)
      (by rw [BiInterval.mirrorWhite_oriented_hi]; exact neg_pos.2 I.lo_neg)
    exact extendsToDouble_trivial _ (r.black_oriented _).map_one (S.pullback (e I) (he I)) _ _

end Net

end ConformalNet
