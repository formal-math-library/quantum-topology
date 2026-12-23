/-
The double covering of the circle as a family of odd lines.
-/
import Canon.Lemmas.Checks.Supergeometry.CoveringBordisms
import Canon.Lemmas.Supergeometry.Line.Flat

/-!
# The connected double covering of the circle

The product of the odd line with the connected double covering of the circle is a family over the
circle with two points over each point.

## Main definitions

* `Checks.doubleFamily`: this family.

## Main results

* `Checks.base_ne_id`: it is no disjoint union of copies of the product of the odd line with the
  circle.
* `Checks.exists_evalAt_coeff_eq_zero`: for odd `n` every section of the twist `T^n` on it has a
  zero.
-/

open TopologicalSpace Set Topology Supermanifold

noncomputable section

namespace Checks

/-- The even integers as translations of the line. -/
def evenTranslations : Covering realLine (Multiplicative ℤ) (AddCircle (2 : ℝ)) :=
  have hq : IsOpenQuotientMap fun x => (realLineHomeomorph x : AddCircle (2 : ℝ)) :=
    QuotientAddGroup.isOpenQuotientMap_mk.comp realLineHomeomorph.isOpenQuotientMap
  { proj := ⟨_, hq.continuous⟩
    isOpenQuotientMap_proj := hq
    act := fun n => integerTranslations.act (n * n)
    act_one := (congrArg integerTranslations.act (mul_one 1)).trans integerTranslations.act_one
    act_mul := fun n m => (congrArg integerTranslations.act (mul_mul_mul_comm n m n m)).trans
      (integerTranslations.act_mul _ _)
    proj_eq_iff := fun x y => by
      refine (QuotientAddGroup.eq.trans AddSubgroup.mem_zmultiples_iff).trans
        (exists_congr fun n => ?_)
      change n • (2 : ℝ) = _ ↔ lineTranslation ((n + n : ℤ) : ℝ) x = y
      rw [← realLineHomeomorph.injective.eq_iff, realLineHomeomorph_translation,
        eq_neg_add_iff_add_eq, zsmul_eq_mul, mul_two, Int.cast_add]
    exists_small := fun x => by
      obtain ⟨U, hx, hU⟩ := integerTranslations.exists_small x
      exact ⟨U, hx, fun y hy n hn => (pow_eq_one_iff_left two_ne_zero).1
        ((pow_two n).trans (hU y hy _ hn))⟩ }

/-- The circle as a supermanifold. -/
abbrev circle : Supermanifold.{0} := integerTranslations.quotient

/-- Its connected double covering. -/
def doubleCovering : Hom evenTranslations.quotient circle :=
  evenTranslations.desc integerTranslations.toQuotient fun n =>
    integerTranslations.toQuotient_comp_act (n * n)

theorem doubleCovering_comp_toQuotient :
    doubleCovering.comp evenTranslations.toQuotient = integerTranslations.toQuotient :=
  evenTranslations.desc_comp _ _

theorem exists_isOpenEmbeddingOn_doubleCovering (x : evenTranslations.quotient.space) :
    ∃ U : Opens evenTranslations.quotient.space, x ∈ U ∧ doubleCovering.IsOpenEmbeddingOn U := by
  obtain ⟨y, rfl⟩ := evenTranslations.surjective_proj x
  obtain ⟨B, hy, hB⟩ := integerTranslations.exists_small y
  have hB' : evenTranslations.IsSmall B := fun z hz n hn => (pow_eq_one_iff_left two_ne_zero).1
    ((pow_two n).trans (hB z hz _ hn))
  have h := Hom.IsOpenEmbeddingOn.of_comp (f := doubleCovering)
    (isOpenEmbeddingOn_comp_incl (evenTranslations.isOpenEmbeddingOn hB'))
    ((congrArg (fun f : Hom realLine circle => (f.comp (realLine.incl B)).IsOpenEmbeddingOn ⊤)
      doubleCovering_comp_toQuotient).mpr
        (isOpenEmbeddingOn_comp_incl (integerTranslations.isOpenEmbeddingOn hB)))
  exact ⟨_, mem_range_self (⟨y, hy⟩ : B), h⟩

theorem doubleCovering_proj (x : realLine.space) :
    doubleCovering (evenTranslations.proj x) = integerTranslations.proj x :=
  congrArg (fun f : Hom realLine circle => f x) doubleCovering_comp_toQuotient

theorem evenTranslations_proj_act_eq_iff (x : realLine.space) (m n : ℤ) :
    evenTranslations.proj (integerTranslations.act (.ofAdd m) x) =
      evenTranslations.proj (integerTranslations.act (.ofAdd n) x) ↔ Even (n - m) := by
  refine (QuotientAddGroup.eq.trans AddSubgroup.mem_zmultiples_iff).trans
    (exists_congr fun k => ?_)
  change k • (2 : ℝ) = -realLineHomeomorph (lineTranslation (m : ℝ) x) +
    realLineHomeomorph (lineTranslation (n : ℝ) x) ↔ n - m = k + k
  rw [realLineHomeomorph_translation, realLineHomeomorph_translation, zsmul_eq_mul, mul_two,
    neg_add_rev, add_assoc, neg_add_cancel_left, neg_add_eq_sub, eq_comm]
  exact_mod_cast Iff.rfl

/-- Over each point of the circle there are two points of the covering. -/
theorem existsUnique_sheet {x : realLine.space} {y : evenTranslations.quotient.space}
    (h : doubleCovering y = integerTranslations.proj x) :
    ∃! i : Fin 2, evenTranslations.proj (integerTranslations.act (.ofAdd (i : ℤ)) x) = y := by
  obtain ⟨z, rfl⟩ := evenTranslations.surjective_proj y
  obtain ⟨n, rfl⟩ := (integerTranslations.proj_eq_iff _ _).1 (h.symm.trans (doubleCovering_proj z))
  refine (existsUnique_congr fun i : Fin 2 =>
    evenTranslations_proj_act_eq_iff x i n.toAdd).2 ?_
  obtain h | h := Int.even_or_odd n.toAdd
  · refine ⟨0, by simpa using h, fun i hi => by_contra fun hi' => ?_⟩
    obtain rfl := Fin.eq_one_of_ne_zero i hi'
    exact Int.even_sub_one.1 hi h
  · refine ⟨1, by simpa using h.sub_odd odd_one, fun i hi => by_contra fun hi' => ?_⟩
    obtain rfl : i = 0 := by omega
    exact Int.not_even_iff_odd.2 h (by simpa using hi)

/-- The covering has two points over each point of the circle. -/
theorem card_fibre_doubleCovering (s : circle.space) :
    Nat.card {y // doubleCovering y = s} = 2 := by
  obtain ⟨x, rfl⟩ := integerTranslations.surjective_proj s
  refine (Nat.card_eq_of_bijective (fun i : Fin 2 =>
    (⟨_, (doubleCovering_proj _).trans (integerTranslations.proj_act (.ofAdd (i : ℤ)) x)⟩ :
      {y // doubleCovering y = integerTranslations.proj x}))
    ((Function.bijective_iff_existsUnique _).2 fun y => ?_)).symm.trans (Nat.card_fin 2)
  exact (existsUnique_congr fun i => Subtype.ext_iff).2 (existsUnique_sheet y.2)

/-- The double covering of the circle as a family of odd lines over the circle. -/
def doubleFamily : OddFamily circle :=
  coveringLine doubleCovering exists_isOpenEmbeddingOn_doubleCovering

theorem isProperMap_doubleFamily : IsProperMap doubleFamily.proj :=
  have : Fact ((0 : ℝ) < 2) := ⟨two_pos⟩
  have : CompactSpace doubleFamily.total.space :=
    inferInstanceAs (CompactSpace (AddCircle (2 : ℝ)))
  doubleFamily.proj.toContinuousMap.continuous.isProperMap

/-- The double covering of the circle is no disjoint union of copies of the product of the odd line
with the circle. -/
theorem base_ne_id {k : ℕ} (φ : doubleFamily.Frame circle k) : φ.base ≠ .id circle := fun h => by
  have : ConnectedSpace doubleFamily.total.space :=
    inferInstanceAs (ConnectedSpace (AddCircle (2 : ℝ)))
  obtain ⟨a, b, hab, -⟩ := Nat.card_eq_two_iff.1
    (card_fibre_doubleCovering (integerTranslations.proj (realLineHomeomorph.symm 0)))
  exact hab (Subtype.ext (injective_proj_of_frame φ h (a.2.trans b.2.symm)))

/-- The two sheets of the covering over the line, as a frame. -/
def doubleFrame : doubleFamily.Frame realLine 2 :=
  ⟨⟨integerTranslations.toQuotient, fun i => coveringIsometry _
    (evenTranslations.toQuotient.comp (integerTranslations.act (.ofAdd (i : ℤ))))
    ((congrArg (Hom.comp · _) doubleCovering_comp_toQuotient).trans
      (integerTranslations.toQuotient_comp_act _))⟩, fun _ _ h => existsUnique_sheet h⟩

theorem coeff_doubleFrame {n : ℤ} (s : doubleFamily.TwistSection n) : s.coeff doubleFrame =
      (-1) ^ n.natAbs * (integerTranslations.act (.ofAdd 1)).onGlobal (s.coeff doubleFrame) := by
  refine (s.coeff_change doubleFrame doubleFrame (integerTranslations.act (.ofAdd 1)) (.swap 0 1)
    (fun _ => OddFamily.lineIsometry _ 1) (integerTranslations.toQuotient_comp_act _).symm
    fun i => ?_).trans ?_
  · refine Eq.symm ((oddLineMap_comp _ 1 _ 1).trans
      (congrArg₂ oddLineMap ?_ ((mul_one _).trans (SuperCommAlgebra.OddIsometry.map_identity _))))
    have h₀ : integerTranslations.act (.ofAdd ((0 : Fin 2) : ℤ)) = .id realLine :=
      integerTranslations.act_one
    match i with
    | 0 =>
      refine Eq.trans ?_ ((evenTranslations.toQuotient_comp_act (.ofAdd 1)).trans
        (congrArg evenTranslations.toQuotient.comp h₀).symm)
      exact congrArg evenTranslations.toQuotient.comp (integerTranslations.act_mul _ _).symm
    | 1 => exact congrArg (fun f => (evenTranslations.toQuotient.comp f).comp _) h₀
  · rw [OddFamily.multiplier_lineIsometry, Equiv.Perm.sign_swap (by decide)]
    simp

/-- **The twist is not trivial**: for odd `n` every section of `T^n` over the double covering of the
circle has a zero. -/
theorem exists_evalAt_coeff_eq_zero {n : ℤ} (hn : Odd n) (s : doubleFamily.TwistSection n) :
    ∃ x : (⊤ : Opens realLine.space), realLine.evalAt x (s.coeff doubleFrame) = 0 := by
  let f (r : ℝ) : (⊤ : Opens realLine.space) := ⟨realLineHomeomorph.symm r, trivial⟩
  let a := integerTranslations.act (.ofAdd 1)
  have ha : realLine.evalAt (f 0) (s.coeff doubleFrame) =
      -realLine.evalAt (f (realLineHomeomorph (a (f 0).1))) (s.coeff doubleFrame) := by
    refine (congrArg (realLine.evalAt (f 0)) (coeff_doubleFrame s)).trans ?_
    rw [(Int.natAbs_odd.2 hn).neg_one_pow, neg_one_mul, map_neg, evalAt_onGlobal a _ (f 0).1]
    simp only [f, Homeomorph.symm_apply_apply]
  have hc : Continuous fun r => realLine.evalAt (f r) (s.coeff doubleFrame) :=
    (continuous_evalAt _).comp (realLineHomeomorph.symm.continuous.subtype_mk _)
  have h : (0 : ℝ) ∈ range fun r => realLine.evalAt (f r) (s.coeff doubleFrame) := by
    rcases le_total (realLine.evalAt (f 0) (s.coeff doubleFrame)) 0 with h | h
    · exact mem_range_of_exists_le_of_exists_ge hc ⟨_, h⟩ ⟨_, neg_nonpos.1 (ha.symm.trans_le h)⟩
    · exact mem_range_of_exists_le_of_exists_ge hc ⟨_, neg_nonneg.1 (h.trans_eq ha)⟩ ⟨_, h⟩
  obtain ⟨r, hr⟩ := h
  exact ⟨f r, hr⟩

end Checks

end
