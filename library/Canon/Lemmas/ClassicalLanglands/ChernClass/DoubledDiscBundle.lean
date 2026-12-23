/-
The derivation and the line bundle of the formal disc with doubled origin.
-/
import Canon.Lemmas.ClassicalLanglands.ChernClass.DoubledDisc
import Canon.Lemmas.DerivedGeometry.OperatorOrder
import Canon.ClassicalLanglands.ChernClass.LogExtension

/-!
# A derivation and a line bundle on the disc with doubled origin

`d/dt` extends to the whole scheme. The functions that vanish at one origin form a line bundle
with frames `1` and `t` on the two charts.

## Main definitions

* `ClassicalLanglands.DoubledDisc.ddt`: `d/dt` as a differential operator on the scheme.
* `ClassicalLanglands.DoubledDisc.vanishing`: the line bundle.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
  DerivedGeometry PowerSeries

namespace ClassicalLanglands.DoubledDisc

variable (k : Type u) [Field k]

/-- A power series and its derivative, as a dual Laurent series. -/
def firstOrder : PowerSeries k →+* TrivSqZeroExt (LaurentSeries k) (LaurentSeries k) where
  toFun p := TrivSqZeroExt.inl (algebraMap (PowerSeries k) (LaurentSeries k) p) +
    TrivSqZeroExt.inr (algebraMap (PowerSeries k) (LaurentSeries k) (PowerSeries.derivative k p))
  map_one' := by ext <;> simp
  map_mul' p q := by
    ext
    · simp
    · simp [Derivation.leibniz]
      ring_nf
  map_zero' := by simp
  map_add' p q := by ext <;> simp

/-- The powers of `t` have invertible first-order expansion. -/
theorem isUnit_firstOrder (m : Submonoid.powers (PowerSeries.X : PowerSeries k)) :
    IsUnit (firstOrder k m) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
  simpa [firstOrder] using IsLocalization.map_units (LaurentSeries k) m

/-- A Laurent series and its derivative. -/
def firstOrderLift : LaurentSeries k →+* TrivSqZeroExt (LaurentSeries k) (LaurentSeries k) :=
  IsLocalization.lift (isUnit_firstOrder k)

/-- On power series the lift is the expansion. -/
theorem firstOrderLift_algebraMap (p : PowerSeries k) :
    firstOrderLift k (algebraMap (PowerSeries k) (LaurentSeries k) p) = firstOrder k p :=
  IsLocalization.lift_eq _ p

/-- The value of the first-order expansion is the series itself. -/
theorem fst_firstOrderLift (y : LaurentSeries k) : (firstOrderLift k y).fst = y := by
  have h : (TrivSqZeroExt.fstHom (LaurentSeries k) (LaurentSeries k)
      (LaurentSeries k)).toRingHom.comp (firstOrderLift k) = RingHom.id _ :=
    IsLocalization.ringHom_ext (Submonoid.powers (PowerSeries.X : PowerSeries k))
      (RingHom.ext fun p => by
        show (firstOrderLift k (algebraMap (PowerSeries k) (LaurentSeries k) p)).fst = _
        rw [firstOrderLift_algebraMap]
        simp [firstOrder])
  exact RingHom.congr_fun h y

/-- The derivative of a Laurent series. -/
def deriv (y : LaurentSeries k) : LaurentSeries k := (firstOrderLift k y).snd

/-- On power series the derivative is the usual one. -/
theorem deriv_algebraMap (p : PowerSeries k) :
    deriv k (algebraMap (PowerSeries k) (LaurentSeries k) p) =
      algebraMap (PowerSeries k) (LaurentSeries k) (PowerSeries.derivative k p) := by
  rw [deriv, firstOrderLift_algebraMap]
  simp [firstOrder]

/-- The derivative is additive. -/
theorem deriv_add (x y : LaurentSeries k) : deriv k (x + y) = deriv k x + deriv k y := by
  simp [deriv]

/-- The derivative satisfies the Leibniz rule. -/
theorem deriv_mul (x y : LaurentSeries k) :
    deriv k (x * y) = x * deriv k y + y * deriv k x := by
  simp [deriv, fst_firstOrderLift]
  ring

/-- The derivative of zero is zero. -/
theorem deriv_zero : deriv k 0 = 0 := by simp [deriv]

/-- The derivative of one is zero. -/
theorem deriv_one : deriv k 1 = 0 := by simp [deriv]

/-- The derivative of a constant is zero. -/
theorem deriv_const (c : k) : deriv k (algebraMap k (LaurentSeries k) c) = 0 := by
  rw [← algebraMap_algebraMap k c, deriv_algebraMap]
  simp

attribute [local instance] sectionsAlgebra

variable {k}

/-- The minimal opens: the overlap and the two charts. -/
def minimalOpen : ULift.{u} (Option Bool) → (space k).left.Opens
  | ⟨none⟩ => (overlap k).1
  | ⟨some b⟩ => (chartOpen k b).1

/-- The overlap lies in each minimal open. -/
theorem overlap_le_minimalOpen (i : ULift.{u} (Option Bool)) :
    (overlap k).1 ≤ minimalOpen (k := k) i := by
  rcases i with ⟨_ | b⟩
  · exact le_rfl
  · exact overlap_le k b

/-- On a minimal open a function is determined by its expansion. -/
theorem expansion_minimalOpen_injective (i : ULift.{u} (Option Bool)) :
    Function.Injective (expansion k (minimalOpen i) (overlap_le_minimalOpen i)) := by
  rcases i with ⟨_ | b⟩
  · exact (expansion_overlap_bijective k).1
  · intro s t h
    refine (chartFun_bijective k b).1 ?_
    refine IsFractionRing.injective (PowerSeries k) (LaurentSeries k) ?_
    exact ((expansion_chartOpen k b s).symm.trans h).trans (expansion_chartOpen k b t)

/-- An open is covered by the minimal opens inside it. -/
theorem le_iSup_minimalOpen (V : (space k).left.Opens) :
    V ≤ iSup fun i : {i : ULift.{u} (Option Bool) // minimalOpen (k := k) i ≤ V} =>
      minimalOpen i.1 := by
  intro x hx
  rcases eq_origin_or_mem k x with ⟨b, rfl⟩ | hw
  · exact Opens.mem_iSup.2 ⟨⟨⟨some b⟩, chartOpen_le k hx⟩, origin_mem k b⟩
  · exact Opens.mem_iSup.2 ⟨⟨⟨none⟩, overlap_le_of_mem k hw hx⟩, hw⟩

/-- Expansion commutes with restriction of sections. -/
theorem expansion_restrict {V V' : (space k).left.Opens} (h : (overlap k).1 ≤ V') (h' : V' ≤ V)
    (s : Γ((space k).left, V)) :
    expansion k V' h (restrictSections (space k) h' s) = expansion k V (h.trans h') s :=
  expansion_map k h h' s

/-- Functions are determined by their expansions. -/
theorem sections_ext {V : (space k).left.Opens} {a b : Γ((space k).left, V)}
    (h : ∀ hV : (overlap k).1 ≤ V, expansion k V hV a = expansion k V hV b) : a = b :=
  eq_of_restrictSections_eq (space k)
    (fun i : {i : ULift.{u} (Option Bool) // minimalOpen (k := k) i ≤ V} => minimalOpen i.1)
    (fun i => i.2) (le_iSup_minimalOpen V) a b fun i => expansion_minimalOpen_injective i.1 (by
      rw [expansion_restrict, expansion_restrict]
      exact h _)

/-- On a minimal open the derivative of an expansion is an expansion. -/
theorem exists_minimalOpen_deriv (i : ULift.{u} (Option Bool))
    (s : Γ((space k).left, minimalOpen i)) :
    ∃ t, expansion k (minimalOpen i) (overlap_le_minimalOpen i) t =
      deriv k (expansion k (minimalOpen i) (overlap_le_minimalOpen i) s) := by
  rcases i with ⟨_ | b⟩
  · exact (expansion_overlap_bijective k).2 _
  · obtain ⟨t, ht⟩ := (chartFun_bijective k b).2 (PowerSeries.derivative k (chartFun k b s))
    exact ⟨t, (expansion_chartOpen k b t).trans ((congrArg _ ht).trans
      ((deriv_algebraMap k _).symm.trans (congrArg (deriv k) (expansion_chartOpen k b s).symm)))⟩

/-- On every open the derivative of an expansion is an expansion. -/
theorem exists_deriv (V : (space k).left.Opens) (s : Γ((space k).left, V)) :
    ∃ t, ∀ hV : (overlap k).1 ≤ V, expansion k V hV t = deriv k (expansion k V hV s) := by
  by_cases hV : (overlap k).1 ≤ V
  swap
  · exact ⟨0, fun h => absurd h hV⟩
  let ι := {i : ULift.{u} (Option Bool) // minimalOpen (k := k) i ≤ V}
  choose t ht using fun i : ι =>
    exists_minimalOpen_deriv i.1 (restrictSections (space k) i.2 s)
  obtain ⟨r, hr, -⟩ := (space k).left.sheaf.existsUnique_gluing'
    (fun i : ι => minimalOpen i.1) V (fun i => homOfLE i.2) (le_iSup_minimalOpen V) t fun i j =>
      sections_ext fun h => by
        refine (expansion_map k h inf_le_left _).trans (Eq.trans ?_
          (expansion_map k h inf_le_right _).symm)
        rw [ht i, ht j, expansion_restrict, expansion_restrict]
  refine ⟨r, fun h => ?_⟩
  have e := expansion_map k le_rfl h r
  let i0 : ι := ⟨⟨none⟩, h⟩
  have e1 : expansion k (overlap k).1 le_rfl (restrictSections (space k) h r) =
      deriv k (expansion k V h s) := by
    refine (congrArg (expansion k (overlap k).1 le_rfl) (hr i0)).trans ((ht i0).trans ?_)
    rw [expansion_restrict]
  exact (expansion_restrict le_rfl h r).symm.trans e1

/-- The derivative of a function on an open. -/
def ddtSection (V : (space k).left.Opens) (s : Γ((space k).left, V)) : Γ((space k).left, V) :=
  (exists_deriv V s).choose

/-- The derivative commutes with expansion. -/
theorem expansion_ddtSection {V : (space k).left.Opens} (hV : (overlap k).1 ≤ V)
    (s : Γ((space k).left, V)) :
    expansion k V hV (ddtSection V s) = deriv k (expansion k V hV s) :=
  (exists_deriv V s).choose_spec hV

/-- The derivative on an open as a derivation. -/
def ddtOn (V : (space k).left.Opens) : Derivation k Γ((space k).left, V) Γ((space k).left, V) :=
  Derivation.mk'
    { toFun := ddtSection V
      map_add' := fun s t => sections_ext fun h => by
        simp [expansion_ddtSection h, deriv_add]
      map_smul' := fun c s => sections_ext fun h => by
        simp [expansion_ddtSection h, Algebra.smul_def, deriv_mul, expansion_algebraMap,
          deriv_const] }
    fun s t => sections_ext fun h => by
      simp [expansion_ddtSection h, deriv_mul]

/-- The derivative commutes with restriction. -/
theorem restrict_ddtSection {V V' : (space k).left.Opens} (h : V' ≤ V)
    (s : Γ((space k).left, V)) :
    restrictSections (space k) h (ddtSection V s) =
      ddtSection V' (restrictSections (space k) h s) :=
  sections_ext fun hV => by
    rw [expansion_restrict, expansion_ddtSection, expansion_ddtSection hV, expansion_restrict]

variable (k)

/-- `d/dt` as a differential operator on the whole scheme. -/
def ddt : differentialOperatorsOn (space k) ⊤ :=
  ⟨fun V => (ddtOn V.1).toLinearMap,
    fun _ _ h s => restrict_ddtSection h s,
    fun _ _ => ⟨⊤, trivial, 1, fun V _ => Derivation.isDifferentialOperatorLE_one (ddtOn V.1)⟩⟩

/-- The derivative kills `1`. -/
theorem ddt_mem : ddt k ∈ augmentationSections (space k) ⊤ := fun V =>
  (ddtOn V.1).map_one_eq_zero

/-- The functions on an open that vanish at the second origin. -/
def vanishingSections (V : (space k).left.Opens) :
    Submodule Γ((space k).left, V) Γ((space k).left, V) where
  carrier := {a | ∀ h : (chartOpen k true).1 ≤ V,
    PowerSeries.constantCoeff (chartFun k true (restrictSections (space k) h a)) = 0}
  zero_mem' h := by simp
  add_mem' {a b} ha hb h := by simp [ha h, hb h]
  smul_mem' c a ha h := by simp [ha h]

/-- The action of the functions, as a section ring, on those that vanish at the second origin. -/
@[implicit_reducible]
def vanishingAction (V : (space k).left.Opens) :
    Module ((space k).left.ringCatSheaf.obj.obj (op V)) (vanishingSections k V) :=
  inferInstanceAs (Module Γ((space k).left, V) (vanishingSections k V))

/-- Those functions as a presheaf of modules. -/
def vanishingPresheaf : PresheafOfModules.{u} (space k).left.ringCatSheaf.obj where
  obj V :=
    letI := vanishingAction k V.unop
    ModuleCat.of ((space k).left.ringCatSheaf.obj.obj V) (vanishingSections k V.unop)
  map {U V} i :=
    letI := vanishingAction k U.unop
    letI := vanishingAction k V.unop
    ModuleCat.ofHom
      (Y := (ModuleCat.restrictScalars ((space k).left.ringCatSheaf.obj.map i).hom).obj
        (ModuleCat.of ((space k).left.ringCatSheaf.obj.obj V) (vanishingSections k V.unop)))
      { toFun := fun a => (⟨restrictSections (space k) i.unop.le a.1, fun h => by
            rw [restrictSections_restrictSections]
            exact a.2 _⟩ : vanishingSections k V.unop)
        map_add' := fun a b => Subtype.ext (map_add (restrictSections (space k) i.unop.le) a.1 b.1)
        map_smul' := fun c a =>
          Subtype.ext (map_mul (restrictSections (space k) i.unop.le) c a.1) }
  map_id V := by
    let := vanishingAction k V.unop
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    exact Subtype.ext (restrictSections_self (space k) V.unop a.1)
  map_comp {U V W} f g := by
    let := vanishingAction k U.unop
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    exact Subtype.ext (restrictSections_restrictSections (space k) f.unop.le g.unop.le a.1).symm

/-- Functions that vanish at the second origin form a sheaf. -/
theorem vanishingPresheaf_isSheaf :
    TopCat.Presheaf.IsSheaf (vanishingPresheaf k).presheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hsf
  obtain ⟨a, ha, hu⟩ := (space k).left.sheaf.existsUnique_gluing' U (iSup U)
    (fun i => homOfLE (le_iSup U i)) le_rfl (fun i => (sf i).1)
    (fun i j => congrArg Subtype.val (hsf i j))
  refine ⟨⟨a, fun h => ?_⟩, fun i => Subtype.ext (ha i), fun b hb =>
    Subtype.ext (hu b.1 fun i => congrArg Subtype.val (hb i))⟩
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (h (origin_mem k true))
  have hle := chartOpen_le k hi
  have e := (restrictSections_restrictSections (space k) (le_iSup U i) hle a).symm.trans
    (congrArg (restrictSections (space k) hle) (ha i))
  exact (congrArg (fun z => PowerSeries.constantCoeff (chartFun k true z)) e).trans
    ((sf i).2 hle)

/-- The functions that vanish at the second origin. -/
def vanishing : (space k).left.Modules where
  val := vanishingPresheaf k
  isSheaf := vanishingPresheaf_isSheaf k

/-- The second chart is not inside the first. -/
theorem not_chartOpen_le : ¬ (chartOpen k true).1 ≤ (chartOpen k false).1 := fun h =>
  origin_notMem k (by simp) (h (origin_mem k true))

/-- The frame `1` away from the second origin. -/
def oneSection : Γ(vanishing k, (chartOpen k false).1) :=
  (⟨1, fun h => absurd h (not_chartOpen_le k)⟩ : vanishingSections k (chartOpen k false).1)

/-- The coordinate on the second chart. -/
def coordinate : Γ((space k).left, (chartOpen k true).1) :=
  ((chartFun_bijective k true).2 PowerSeries.X).choose

/-- The coordinate expands as `t`. -/
theorem chartFun_coordinate : chartFun k true (coordinate k) = PowerSeries.X :=
  ((chartFun_bijective k true).2 PowerSeries.X).choose_spec

/-- The frame `t` at the second origin. -/
def coordinateSection : Γ(vanishing k, (chartOpen k true).1) :=
  (⟨coordinate k, fun h => by
    rw [restrictSections_self, chartFun_coordinate]
    simp⟩ : vanishingSections k (chartOpen k true).1)

/-- The coordinate is a unit on the overlap. -/
theorem isUnit_coordinate :
    IsUnit (restrictSections (space k) (overlap_le k true) (coordinate k)) := by
  have hne : expansion k (overlap k).1 le_rfl
      (restrictSections (space k) (overlap_le k true) (coordinate k)) ≠ 0 := by
    rw [expansion_restrict, expansion_chartOpen, chartFun_coordinate]
    exact (map_ne_zero_iff _ (IsFractionRing.injective (PowerSeries k) (LaurentSeries k))).2
      PowerSeries.X_ne_zero
  obtain ⟨v, hv⟩ := (expansion_overlap_bijective k).2
    (expansion k (overlap k).1 le_rfl
      (restrictSections (space k) (overlap_le k true) (coordinate k)))⁻¹
  refine IsUnit.of_mul_eq_one v ((expansion_overlap_bijective k).1 ?_)
  rw [map_mul, hv, map_one, mul_inv_cancel₀ hne]

/-- `1` is a frame away from the second origin. -/
theorem isFrame_oneSection : IsFrame (vanishing k) (oneSection k) := by
  intro W h
  refine ⟨fun a b hab => ?_, fun z => ⟨(show vanishingSections k W from z).1, Subtype.ext ?_⟩⟩
  · have e := congrArg (fun z : vanishingSections k W => z.1) hab
    change a * restrictSections (space k) h 1 = b * restrictSections (space k) h 1 at e
    simpa using e
  · show (show vanishingSections k W from z).1 * restrictSections (space k) h 1 = _
    rw [map_one, mul_one]

/-- `t` is a frame at the second origin. -/
theorem isFrame_coordinateSection : IsFrame (vanishing k) (coordinateSection k) := by
  intro W h
  by_cases ho : origin k true ∈ W
  · obtain rfl : W = (chartOpen k true).1 := le_antisymm h (chartOpen_le k ho)
    refine ⟨fun a b hab => ?_, fun z => ?_⟩
    · have e := congrArg (fun z : vanishingSections k (chartOpen k true).1 => chartFun k true z.1)
        hab
      change chartFun k true (a * restrictSections (space k) h (coordinate k)) =
        chartFun k true (b * restrictSections (space k) h (coordinate k)) at e
      rw [restrictSections_self, map_mul, map_mul, chartFun_coordinate] at e
      exact (chartFun_bijective k true).1 (mul_right_cancel₀ PowerSeries.X_ne_zero e)
    · let z' : vanishingSections k (chartOpen k true).1 := z
      have h0 := z'.2 le_rfl
      rw [restrictSections_self] at h0
      obtain ⟨r, hr⟩ := PowerSeries.X_dvd_iff.2 h0
      obtain ⟨a, ha⟩ := (chartFun_bijective k true).2 r
      refine ⟨a, Subtype.ext ((chartFun_bijective k true).1 ?_)⟩
      show chartFun k true (a * restrictSections (space k) h (coordinate k)) =
        chartFun k true z'.1
      rw [restrictSections_self, map_mul, ha, chartFun_coordinate, hr, mul_comm]
  · have hW : W ≤ (overlap k).1 := by
      intro x hx
      rcases eq_origin_or_mem k x with ⟨b, rfl⟩ | hw
      · cases b
        · exact absurd (h hx) (origin_notMem k (by simp))
        · exact absurd hx ho
      · exact hw
    have hu : IsUnit (restrictSections (space k) h (coordinate k)) := by
      rw [← restrictSections_restrictSections (space k) (overlap_le k true) hW]
      exact (isUnit_coordinate k).map (restrictSections (space k) hW)
    obtain ⟨v, hv⟩ := hu
    refine ⟨fun a b hab => ?_, fun z => ⟨(show vanishingSections k W from z).1 * ↑v⁻¹,
      Subtype.ext ?_⟩⟩
    · have e := congrArg (fun z : vanishingSections k W => z.1) hab
      change a * restrictSections (space k) h (coordinate k) =
        b * restrictSections (space k) h (coordinate k) at e
      rw [← hv] at e
      exact v.isUnit.mul_left_injective e
    · show (show vanishingSections k W from z).1 * ↑v⁻¹ *
        restrictSections (space k) h (coordinate k) = _
      rw [← hv, mul_assoc, Units.inv_mul, mul_one]

/-- No difference of power series plus a derivative is `1/t`: the residue. -/
theorem residue_false [CharZero k] (A B : PowerSeries k) (y : LaurentSeries k)
    (h : 1 = algebraMap (PowerSeries k) (LaurentSeries k) PowerSeries.X *
      (algebraMap (PowerSeries k) (LaurentSeries k) A -
        algebraMap (PowerSeries k) (LaurentSeries k) B + deriv k y)) : False := by
  obtain ⟨⟨p, ⟨q, n, rfl⟩⟩, hy⟩ :=
    IsLocalization.surj (Submonoid.powers (PowerSeries.X : PowerSeries k)) y
  let X' := algebraMap (PowerSeries k) (LaurentSeries k) PowerSeries.X
  let p' := algebraMap (PowerSeries k) (LaurentSeries k) p
  have hy' : y * X' ^ n = p' := by rw [← map_pow]; exact hy
  have hd : X' * (y * deriv k (X' ^ n) + X' ^ n * deriv k y) =
      X' * algebraMap (PowerSeries k) (LaurentSeries k) (PowerSeries.derivative k p) := by
    rw [← deriv_mul, hy', deriv_algebraMap]
  have hpow : X' * deriv k (X' ^ n) = (n : LaurentSeries k) * X' ^ n := by
    rw [← map_pow, deriv_algebraMap]
    rcases n with _ | n
    · simp
    · rw [Derivation.leibniz_pow, PowerSeries.derivative_X]
      simp only [Nat.add_sub_cancel, smul_eq_mul, mul_one, nsmul_eq_mul, map_mul, map_natCast,
        map_pow]
      ring
  have key : PowerSeries.X ^ n = PowerSeries.X ^ (n + 1) * (A - B) +
      PowerSeries.X * PowerSeries.derivative k p - (n : PowerSeries k) * p := by
    apply IsFractionRing.injective (PowerSeries k) (LaurentSeries k)
    simp only [map_sub, map_add, map_mul, map_pow, map_natCast]
    linear_combination (X' ^ n) * h + hd - y * hpow - (n : LaurentSeries k) * hy'
  have hc := congrArg (PowerSeries.coeff n) key
  rw [PowerSeries.coeff_X_pow_self, map_sub, map_add, ← map_natCast (PowerSeries.C (R := k)) n,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul' (A - B) (n + 1) n, if_neg (by lia),
    zero_add] at hc
  rcases n with _ | n
  · simp at hc
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative] at hc
    push_cast at hc
    simp [mul_comm] at hc

end ClassicalLanglands.DoubledDisc
