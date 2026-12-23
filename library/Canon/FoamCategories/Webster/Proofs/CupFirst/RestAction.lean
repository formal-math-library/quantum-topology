import Canon.FoamCategories.Webster.Proofs.CupFirst.CupInduced

/-!
# The rest beside the box of a cup at the first place

The diagrams of the strands beside the box stand to the right of it. Juxtaposition gives a map of
their Stendhal algebra, violated diagrams included, to the algebra below. It commutes with the box
and gives the action of the algebra above on the cup.

## Main definitions

* `FloerLinks.Webster.CupFirst.restBelowHom`: a diagram beside the box, as one below.

## Main statements

* `FloerLinks.Webster.CupFirst.restBelowHom_mul_boxBelow`: it commutes with the box.
* `FloerLinks.Webster.CupFirst.smul_frontClass`: the algebra above acts through it.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupFirst

open FoamCat.Webster KLR KLR.CupCap QuantumGroup MulOpposite BalancedTensorProduct
open KLR.StendhalTriple
open Canon.Stendhal (RedAlgebra redUnit)
open FloerLinks.Webster.Stendhal (frame)
open FloerLinks.Webster.RedKLR
open scoped TensorProduct Classical

attribute [local instance] tensorRightModule

variable {I : Type u} [Fintype I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} {w : List I} {l : ℕ}
  {lamPlus : Fin (l + 2) → I → ℕ} {ν : Multiset I} {μ g : I →₀ ℕ}

/-- The box placed at a position equal to the first one. -/
theorem cornerValue_boxJoin_of_eq {k' : Type v} [Field k'] {J : Type u}
    {D' : Canon.CartanDatum J} {P : Canon.KLRParameters D' k'} {m : ℕ}
    {Lam : Fin (m + 2) → J → ℕ} {μ' g' : J →₀ ℕ} (W : Canon.Stendhal.Triple μ' m) {p : ℕ}
    (hp : p = 0) (h : W.IsGap (0 : Fin (m + 1)) p)
    (x : RedAlgebra P (Stendhal.boxLabels Lam (0 : Fin (m + 1))) g') :
    (frame Lam g' h).hom P
        (cornerValue P (Stendhal.boxLabels Lam (0 : Fin (m + 1))) g' x) =
      cornerValue P Lam (μ' + g') (boxJoin 0 Lam P μ' g'
        ((redUnit P _ g' * x * redUnit P _ g') ⊗ₜ Canon.KLR.e _ W.toSeq)) := by
  subst hp
  exact (cornerValue_boxJoin (j := (0 : Fin (m + 1))) rfl W x).symm

/-- Juxtaposed diagrams that end at the units of the two parts multiply through the unit of
triples. -/
theorem boxJoin_mul_redUnit_mul_boxJoin {k' : Type v} [Field k'] {J : Type u}
    {D' : Canon.CartanDatum J} {P : Canon.KLRParameters D' k'} {m : ℕ}
    {Lam : Fin (m + 2) → J → ℕ} {μ' g' : J →₀ ℕ}
    {p p' : RedAlgebra P (Stendhal.boxLabels Lam (0 : Fin (m + 1))) g'}
    {q q' : RedAlgebra P (Lam ∘ gapSkip (0 : Fin (m + 1))) μ'}
    (hp : p * redUnit P _ g' = p) (hq : q * redUnit P _ μ' = q) :
    boxJoin 0 Lam P μ' g' (p ⊗ₜ q) * redUnit P Lam (μ' + g') *
        boxJoin 0 Lam P μ' g' (p' ⊗ₜ q') =
      boxJoin 0 Lam P μ' g' ((p * p') ⊗ₜ (q * q')) := by
  conv_lhs => rw [← hp, ← hq, boxJoin_mul_tmul, mul_assoc _ _ (redUnit _ _ _),
    (redUnit_boxJoin_redUnit (j := (0 : Fin (m + 1))) rfl).2, ← boxJoin_mul_tmul, hp, hq]
  exact (boxJoin_mul_tmul ..).symm

omit [Fintype I] in
/-- Values below multiply through the idempotent of triples. -/
theorem belowValue_mul (hν : Finsupp.toMultiset μ = ν)
    (hg : Finsupp.toMultiset g = capContent C w lamPlus (0 : Fin (l + 1)))
    (hQ : IsParameterPolynomials C Q) (r r' : RedAlgebra hQ.toOther lamPlus (μ + g)) :
    belowValue C Q w lamPlus hν hg hQ (r * redUnit hQ.toOther lamPlus (μ + g) * r') =
      belowValue C Q w lamPlus hν hg hQ r * belowValue C Q w lamPlus hν hg hQ r' := by
  show toBelow C Q w lamPlus 0 hν hg hQ _ = toBelow C Q w lamPlus 0 hν hg hQ _ *
    toBelow C Q w lamPlus 0 hν hg hQ _
  rw [← map_mul, cornerValue_mul]

omit [Fintype I] in
/-- A value below is the value of the coloured strands, carried below. -/
theorem belowValue_eq (hν : Finsupp.toMultiset μ = ν)
    (hg : Finsupp.toMultiset g = capContent C w lamPlus (0 : Fin (l + 1)))
    (hQ : IsParameterPolynomials C Q) (r : RedAlgebra hQ.toOther lamPlus (μ + g)) :
    belowValue C Q w lamPlus hν hg hQ r =
      toBelow C Q w lamPlus 0 hν hg hQ (cornerValue hQ.toOther lamPlus (μ + g) r) := rfl

variable [Fact (IsParameterPolynomials C Q)]

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- Diagrams with the same value stand beside the box alike. -/
theorem restBelow_congr {hν : Finsupp.toMultiset μ = ν}
    {hg : Finsupp.toMultiset g = capContent C w lamPlus (0 : Fin (l + 1))}
    {hQ : IsParameterPolynomials C Q}
    {b b' : RedAlgebra hQ.toOther (lamPlus ∘ gapSkip (0 : Fin (l + 1))) μ}
    (h : cornerValue _ _ _ b = cornerValue _ _ _ b') :
    restBelow C Q w lamPlus hν hg hQ b = restBelow C Q w lamPlus hν hg hQ b' := by
  have h0 := restBelow_eq_zero hν hg hQ (b := b - b') (by rw [map_sub, h, sub_self])
  rwa [map_sub, sub_eq_zero] at h0

section Read

variable (hν : Finsupp.toMultiset μ = ν)
  (hg : Finsupp.toMultiset g = capContent C w lamPlus (0 : Fin (l + 1)))
  (hQ : IsParameterPolynomials C Q)

variable (C Q w lamPlus) in
/-- A diagram beside the box as one below, through any diagram of coloured strands with its
value. -/
def restRead (a : StendhalAlgebra Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν) :
    TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0) :=
  restBelow C Q w lamPlus hν hg hQ (Classical.choose (cornerValue_surjective
    (P := hQ.toOther) (lam := lamPlus ∘ gapSkip (0 : Fin (l + 1))) (μ := μ)
    (StendhalAlgebra.toOther hQ (lamPlus ∘ gapSkip (0 : Fin (l + 1))) hν a)))

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- Any diagram of coloured strands with the same value reads alike. -/
theorem restRead_eq {a : StendhalAlgebra Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν}
    {b : RedAlgebra hQ.toOther (lamPlus ∘ gapSkip (0 : Fin (l + 1))) μ}
    (h : cornerValue _ _ _ b =
      StendhalAlgebra.toOther hQ (lamPlus ∘ gapSkip (0 : Fin (l + 1))) hν a) :
    restRead C Q w lamPlus hν hg hQ a = restBelow C Q w lamPlus hν hg hQ b :=
  restBelow_congr (hν := hν) (hg := hg) (hQ := hQ)
    ((Classical.choose_spec (cornerValue_surjective (P := hQ.toOther)
      (lam := lamPlus ∘ gapSkip (0 : Fin (l + 1))) (μ := μ)
      (StendhalAlgebra.toOther hQ (lamPlus ∘ gapSkip (0 : Fin (l + 1))) hν a))).trans h.symm)

variable (C Q w lamPlus) in
/-- Reading diagrams beside the box is multiplicative and linear. -/
def restReadHom :
    StendhalAlgebra Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν →ₙₐ[k]
      TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0) where
  toFun := restRead C Q w lamPlus hν hg hQ
  map_smul' c a := by
    obtain ⟨b, hb⟩ := cornerValue_surjective
      (StendhalAlgebra.toOther hQ (lamPlus ∘ gapSkip (0 : Fin (l + 1))) hν a)
    rw [restRead_eq hν hg hQ (b := c • b) (by rw [map_smul, map_smul, hb]),
      restRead_eq hν hg hQ hb]
    exact map_smul _ c b
  map_zero' := (restRead_eq hν hg hQ (b := 0) (by rw [map_zero, map_zero])).trans (map_zero _)
  map_add' a a' := by
    obtain ⟨b, hb⟩ := cornerValue_surjective
      (StendhalAlgebra.toOther hQ (lamPlus ∘ gapSkip (0 : Fin (l + 1))) hν a)
    obtain ⟨b', hb'⟩ := cornerValue_surjective
      (StendhalAlgebra.toOther hQ (lamPlus ∘ gapSkip (0 : Fin (l + 1))) hν a')
    rw [restRead_eq hν hg hQ (b := b + b') (by rw [map_add, map_add, hb, hb']),
      restRead_eq hν hg hQ hb, restRead_eq hν hg hQ hb']
    exact map_add _ b b'
  map_mul' a a' := by
    obtain ⟨b, hb⟩ := cornerValue_surjective
      (StendhalAlgebra.toOther hQ (lamPlus ∘ gapSkip (0 : Fin (l + 1))) hν a)
    obtain ⟨b', hb'⟩ := cornerValue_surjective
      (StendhalAlgebra.toOther hQ (lamPlus ∘ gapSkip (0 : Fin (l + 1))) hν a')
    rw [restRead_eq hν hg hQ (b := b * redUnit _ _ _ * b')
        (by rw [cornerValue_mul, map_mul, hb, hb']),
      restRead_eq hν hg hQ hb, restRead_eq hν hg hQ hb']
    exact restBelow_mul hν hg hQ b b'

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- The unit reads as the units in front. -/
theorem restReadHom_one :
    restReadHom C Q w lamPlus hν hg hQ 1 = ∑ t, frontUnit hν hg hQ t :=
  (restRead_eq hν hg hQ (b := redUnit _ _ _) (by rw [map_one, cornerValue_redUnit])).trans
    (restBelow_redUnit hν hg hQ)

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
include hν hQ in
/-- A diagram of coloured strands with the value of a diagram stands above for it. -/
theorem topValue_eq_mk {a : StendhalAlgebra Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν}
    {b : RedAlgebra hQ.toOther (lamPlus ∘ gapSkip (0 : Fin (l + 1))) μ}
    (h : cornerValue _ _ _ b =
      StendhalAlgebra.toOther hQ (lamPlus ∘ gapSkip (0 : Fin (l + 1))) hν a) :
    topValue Q lamPlus hν hQ b = TensorProductAlgebra.mk Q _ a :=
  ((congrArg (fun v => (TensorProductAlgebra.otherEquiv hQ _ hν).symm
      (Canon.TensorProductAlgebra.ofStendhal _ _ _ v)) h).trans
    (TensorProductAlgebra.ofOther_ofStendhal hQ hν _)).trans
    (congrArg _ ((StendhalAlgebra.otherEquiv hQ _ hν).symm_apply_apply a))

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- Every diagram beside the box is read through one of coloured strands. -/
theorem exists_restReadHom_eq (a : StendhalAlgebra Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν) :
    ∃ b, restReadHom C Q w lamPlus hν hg hQ a = restBelow C Q w lamPlus hν hg hQ b ∧
      topValue Q lamPlus hν hQ b = TensorProductAlgebra.mk Q _ a := by
  obtain ⟨b, hb⟩ := cornerValue_surjective
    (StendhalAlgebra.toOther hQ (lamPlus ∘ gapSkip (0 : Fin (l + 1))) hν a)
  exact ⟨b, restRead_eq hν hg hQ hb, topValue_eq_mk hν hQ hb⟩

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- A diagram beside the box commutes with a juxtaposed one of the box. -/
theorem restBelow_mul_boxJoin
    (y : RedAlgebra hQ.toOther (lamPlus ∘ gapSkip (0 : Fin (l + 1))) μ)
    (x : RedAlgebra hQ.toOther (Stendhal.boxLabels lamPlus (0 : Fin (l + 1))) g) :
    restBelow C Q w lamPlus hν hg hQ y * belowValue C Q w lamPlus hν hg hQ
        (boxJoin 0 lamPlus hQ.toOther μ g
          ((redUnit _ _ g * x * redUnit _ _ g) ⊗ₜ redUnit _ _ μ)) =
      belowValue C Q w lamPlus hν hg hQ (boxJoin 0 lamPlus hQ.toOther μ g
          ((redUnit _ _ g * x * redUnit _ _ g) ⊗ₜ redUnit _ _ μ)) *
        restBelow C Q w lamPlus hν hg hQ y := by
  have hu := (Canon.Stendhal.isIdempotentElem_redUnit hQ.toOther
    (Stendhal.boxLabels lamPlus (0 : Fin (l + 1))) g).eq
  have hu' := (Canon.Stendhal.isIdempotentElem_redUnit hQ.toOther
    (lamPlus ∘ gapSkip (0 : Fin (l + 1))) μ).eq
  rw [restBelow_eq, ← belowValue_mul, ← belowValue_mul,
    boxJoin_mul_redUnit_mul_boxJoin hu (by rw [mul_assoc, hu']),
    boxJoin_mul_redUnit_mul_boxJoin (by rw [mul_assoc, hu]) hu']
  congr 3
  · simp only [← mul_assoc, hu]
    simp only [mul_assoc, hu]
  · simp only [← mul_assoc, hu']
    simp only [mul_assoc, hu']

end Read

variable (C Q w lamPlus ν) in
/-- **A diagram beside the box, as a diagram below.** -/
abbrev restBelowHom :
    StendhalAlgebra Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν →ₙₐ[k]
      TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0) :=
  restReadHom C Q w lamPlus (Multiset.toFinsupp_toMultiset ν)
    (Multiset.toFinsupp_toMultiset (capContent C w lamPlus (0 : Fin (l + 1))))
    (Fact.out : IsParameterPolynomials C Q)

omit [Fintype I] in
/-- The rest alone is the box alone. -/
theorem restBelowHom_one : restBelowHom C Q w lamPlus ν 1 = boxBelow C Q w lamPlus ν 1 := by
  rw [restReadHom_one, boxBelow_apply]
  exact (Finset.sum_congr rfl fun t _ => placedBox_one t).symm

omit [Fintype I] in
/-- The box in front of all arrangements, juxtaposed. -/
theorem exists_boxBelow_eq
    (b : Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ)) :
    ∃ x, boxBelow C Q w lamPlus ν b = belowValue C Q w lamPlus (Multiset.toFinsupp_toMultiset ν)
      (Multiset.toFinsupp_toMultiset _) (Fact.out : IsParameterPolynomials C Q)
      (boxJoin 0 lamPlus (Fact.out : IsParameterPolynomials C Q).toOther _ _
        ((redUnit _ _ _ * x * redUnit _ _ _) ⊗ₜ redUnit _ _ _)) := by
  obtain ⟨r, rfl⟩ := TensorProductAlgebra.mk_surjective Q _ b
  obtain ⟨x, hx⟩ := cornerValue_surjective (StendhalAlgebra.toOther
    (Fact.out : IsParameterPolynomials C Q) (capPair lamPlus (0 : Fin (l + 1)))
    (Multiset.toFinsupp_toMultiset (capContent C w lamPlus (0 : Fin (l + 1)))) r)
  refine ⟨x, ?_⟩
  rw [boxBelow_apply, show redUnit (Fact.out : IsParameterPolynomials C Q).toOther
      (lamPlus ∘ gapSkip (0 : Fin (l + 1))) (Multiset.toFinsupp ν) =
        ∑ z : Canon.Stendhal.Triple (Multiset.toFinsupp ν) l, Canon.KLR.e _ z.toSeq from rfl,
    TensorProduct.tmul_sum, map_sum, map_sum]
  refine Fintype.sum_equiv (tripleEquiv (lam := lamPlus ∘ gapSkip (0 : Fin (l + 1)))
    (Multiset.toFinsupp_toMultiset ν)) _ _ fun t => ?_
  rw [placedBox_toOther, ← hx]
  rw [tripleEquiv_apply, belowValue_eq,
    ← cornerValue_boxJoin_of_eq (t.toTriple (Multiset.toFinsupp_toMultiset ν))
      (show (frontPlace t).pos + ((0 : Fin (l + 1)) : ℕ) = 0 from rfl)
      (isGap_pos_add (Multiset.toFinsupp_toMultiset ν) (frontPlace t)) x]
  unfold Stendhal.boxLabels capPair
  rfl

omit [Fintype I] in
/-- **A diagram beside the box commutes with the box.** -/
theorem restBelowHom_mul_boxBelow (a : StendhalAlgebra Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν)
    (b : Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ)) :
    restBelowHom C Q w lamPlus ν a * boxBelow C Q w lamPlus ν b =
      boxBelow C Q w lamPlus ν b * restBelowHom C Q w lamPlus ν a := by
  obtain ⟨y, hy, -⟩ := exists_restReadHom_eq (C := C) (w := w) (Multiset.toFinsupp_toMultiset ν)
    (Multiset.toFinsupp_toMultiset (capContent C w lamPlus (0 : Fin (l + 1))))
    (Fact.out : IsParameterPolynomials C Q) a
  obtain ⟨x, hx⟩ := exists_boxBelow_eq (ν := ν) b
  rw [hy, hx, restBelow_mul_boxJoin]

omit [Fintype I] in
/-- The box absorbs the rest alone. -/
theorem restBelowHom_one_mul_boxBelow
    (b : Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ)) :
    restBelowHom C Q w lamPlus ν 1 * boxBelow C Q w lamPlus ν b = boxBelow C Q w lamPlus ν b := by
  rw [restBelowHom_one, ← map_mul, one_mul]

instance : Module (StendhalAlgebra Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν)
    (BoxRestriction C Q w lamPlus ν) where
  smul a y := ⟨restBelowHom C Q w lamPlus ν a * y.1, by
    show boxBelow C Q w lamPlus ν 1 * (restBelowHom C Q w lamPlus ν a * y.1) = _
    rw [← mul_assoc, ← restBelowHom_mul_boxBelow, mul_assoc]
    exact congrArg _ y.2⟩
  one_smul y := Subtype.ext ((congrArg (· * y.1) restBelowHom_one).trans y.2)
  mul_smul a b y := Subtype.ext ((congrArg (· * y.1) (map_mul _ a b)).trans (mul_assoc _ _ _))
  smul_zero a := Subtype.ext (mul_zero _)
  smul_add a x y := Subtype.ext (mul_add _ _ _)
  add_smul a b y := Subtype.ext ((congrArg (· * y.1) (map_add _ a b)).trans (add_mul _ _ _))
  zero_smul y := Subtype.ext ((congrArg (· * y.1) (map_zero _)).trans (zero_mul _))

omit [Fintype I] in
/-- The rest acts on what begins with the box by juxtaposition. -/
@[simp]
theorem val_smul_boxRestriction (a : StendhalAlgebra Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν)
    (y : BoxRestriction C Q w lamPlus ν) :
    (a • y).1 = restBelowHom C Q w lamPlus ν a * y.1 := rfl

instance : SMulCommClass (StendhalAlgebra Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν)
    (Block C Q w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ))
    (BoxRestriction C Q w lamPlus ν) :=
  ⟨fun a b y => Subtype.ext (((mul_assoc _ _ _).symm.trans
    (congrArg (· * y.1) (restBelowHom_mul_boxBelow a b))).trans (mul_assoc _ _ _))⟩

instance : SMulCommClass (StendhalAlgebra Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν)
    (TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0))ᵐᵒᵖ
    (BoxRestriction C Q w lamPlus ν) :=
  ⟨fun a c y => Subtype.ext (mul_assoc (restBelowHom C Q w lamPlus ν a) y.1 c.unop).symm⟩

omit [Fintype I] in
/-- **The algebra above acts on the cup through the rest.** -/
theorem smul_frontClass (a : StendhalAlgebra Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν)
    (z : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0)) :
    TensorProductAlgebra.mk Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) a •
        (show (cupBimodule C Q D w lamPlus (0 : Fin (l + 1)) ν).carrier from
          frontClass C Q D w lamPlus ν z) =
      frontClass C Q D w lamPlus ν (restBelowHom C Q w lamPlus ν a * z) := by
  obtain ⟨b, hb, hb'⟩ := exists_restReadHom_eq (C := C) (w := w) (Multiset.toFinsupp_toMultiset ν)
    (Multiset.toFinsupp_toMultiset (capContent C w lamPlus (0 : Fin (l + 1))))
    (Fact.out : IsParameterPolynomials C Q) a
  rw [hb, ← hb']
  exact tmul_one_smul_frontClass _ _ _ b z

omit [Fintype I] in
/-- The induced module carries the action of the algebra above. -/
theorem cupInducedHom_tmul_smul
    (a : StendhalAlgebra Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν)
    (m : BoxModule C Q D w (lamPlus (0 : Fin (l + 1)).castSucc) (lamPlus (0 : Fin (l + 1)).succ))
    (y : BoxRestriction C Q w lamPlus ν) :
    cupInducedHom C Q D w lamPlus ν (tmulHom _ _ _ m (a • y)) =
      TensorProductAlgebra.mk Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) a •
        cupInducedHom C Q D w lamPlus ν (tmulHom _ _ _ m y) := by
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  refine Eq.trans ?_ (smul_frontClass a (boxBelow C Q w lamPlus ν b.unop * y.1)).symm
  refine congrArg (frontClass C Q D w lamPlus ν) ?_
  show boxBelow C Q w lamPlus ν b.unop * (restBelowHom C Q w lamPlus ν a * y.1) = _
  rw [← mul_assoc, ← restBelowHom_mul_boxBelow, mul_assoc]

end FloerLinks.Webster.CupFirst

end
