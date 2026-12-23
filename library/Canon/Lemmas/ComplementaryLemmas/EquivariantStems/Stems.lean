import Canon.Lemmas.ComplementaryLemmas.EquivariantStems.Commutation
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.GroupTheory.EckmannHilton

/-!
# The stable stems graded by representations

The homotopy classes of stable maps of a degree `a + b σ` form an abelian group, and the composition
of stable maps is additive in both factors.
-/

open Topology OnePoint Set

namespace ComplementaryLemmas.EquivariantStems

open BasedMap

variable {g : Bool} {d e f : ℤ × ℤ} {F F' G G' : BasedMap Coordinates Coordinates}

/-- The homotopy relation on stable maps of a degree. -/
def stemSetoid (g : Bool) (d : ℤ × ℤ) :
    Setoid {F : BasedMap Coordinates Coordinates // IsStableMap g d F} where
  r F G := Htp g d F.1 G.1
  iseqv := ⟨fun F => F.2.refl, Htp.symm, Htp.trans⟩

/-- The stable stem of degree `d.1 + d.2 σ`: homotopy classes of stable maps, which commute with the
involution if `g` is true. -/
def Stem (g : Bool) (d : ℤ × ℤ) := Quotient (stemSetoid g d)

namespace Stem

/-- The class of a stable map. -/
def mk (F : BasedMap Coordinates Coordinates) (h : IsStableMap g d F) : Stem g d :=
  Quotient.mk (stemSetoid g d) ⟨F, h⟩

lemma mk_eq_iff {hF : IsStableMap g d F} {hG : IsStableMap g d G} :
    mk F hF = mk G hG ↔ Htp g d F G := Quotient.eq (r := stemSetoid g d)

lemma ind {p : Stem g d → Prop} (h : ∀ F hF, p (mk F hF)) (x : Stem g d) : p x :=
  Quotient.ind (fun F => h F.1 F.2) x

end Stem

/-- The first half of the pinch map on a coordinate with trivial action. -/
noncomputable def pinch₁ : BasedMap Coordinates Coordinates := first trivDir pinchRight

/-- The second half of the pinch map on a coordinate with trivial action. -/
noncomputable def pinch₂ : BasedMap Coordinates Coordinates := first trivDir pinchLeft

lemma pinch_disj' : Disj pinch₁ pinch₂ := first_disj trivDir pinch_disj

lemma htp_pinch₁ : Htp g 0 pinch₁ 1 :=
  Htp.symm ⟨fun t => first trivDir (pinchRightHomotopy t),
    isStable_first isFamily_pinchRightHomotopy,
    (congrArg (first trivDir) pinchRightHomotopy_zero).trans (map_one _),
    congrArg (first trivDir) pinchRightHomotopy_one⟩

lemma htp_pinch₂ : Htp g 0 pinch₂ 1 :=
  Htp.symm ⟨fun t => first trivDir (pinchLeftHomotopy t), isStable_first isFamily_pinchLeftHomotopy,
    (congrArg (first trivDir) pinchLeftHomotopy_zero).trans (map_one _),
    congrArg (first trivDir) pinchLeftHomotopy_one⟩

/-- The sum of two based maps along two disjoint collapse maps. -/
def sumAlong (p q F G : BasedMap Coordinates Coordinates) : BasedMap Coordinates Coordinates :=
  (F * p).union (G * q)

lemma Htp.sumAlong {p q : BasedMap Coordinates Coordinates} (hp : IsStableMap g 0 p)
    (hq : IsStableMap g 0 q) (h : Disj p q) (hF : Htp g d F F') (hG : Htp g d G G') :
    Htp g d (sumAlong p q F G) (sumAlong p q F' G') := by
  obtain ⟨H, hH, rfl, rfl⟩ := hF
  obtain ⟨K, hK, rfl, rfl⟩ := hG
  refine ⟨fun t => EquivariantStems.sumAlong p q (H t) (K t), ?_, rfl, rfl⟩
  exact (hH.mul (add_zero d) (hp.reparam (u := fun _ => ()) continuous_const)).union
    (hK.mul (add_zero d) (hq.reparam (u := fun _ => ()) continuous_const))
    fun t => h.comp_left _ _

lemma union_assoc (F G K : BasedMap Coordinates Coordinates) :
    (F.union G).union K = F.union (G.union K) := BasedMap.ext fun a => by
  obtain h | ⟨b, h⟩ := F.eq_infty_or a
  · rw [union_of_left h]
    change ((F.union G) a).elim _ _ = _
    rw [union_of_left h]
    rfl
  · change ((F a).elim (G a) (↑)).elim (K a) (↑) = (F a).elim _ (↑)
    rw [h]
    rfl

lemma sumAlong_sumAlong {p q p' q' : BasedMap Coordinates Coordinates} (h : Disj p q)
    (h1 : p * p' = p' * p) (h2 : p * q' = q' * p) (h3 : q * p' = p' * q) (h4 : q * q' = q' * q)
    (F G F' G' : BasedMap Coordinates Coordinates) :
    sumAlong p' q' (sumAlong p q F G) (sumAlong p q F' G') =
      sumAlong p q (sumAlong p' q' F F') (sumAlong p' q' G G') := by
  simp only [sumAlong, union_mul, mul_assoc, h1, h2, h3, h4]
  simp only [← mul_assoc]
  rw [union_assoc, union_assoc, ← union_assoc (G * p' * q), ← union_assoc (F' * q' * p),
    union_comm (F := G * p' * q) (G := F' * q' * p) (h.symm.comp_left (G * p') (F' * q'))]

lemma isStable_pinch₁ : IsStableMap g 0 pinch₁ := htp_pinch₁.left

lemma isStable_pinch₂ : IsStableMap g 0 pinch₂ := htp_pinch₂.left

namespace Stem

/-- The sum of two classes along two disjoint collapse maps. -/
def addAlong {p q : BasedMap Coordinates Coordinates} (hp : IsStableMap g 0 p)
    (hq : IsStableMap g 0 q) (h : Disj p q) : Stem g d → Stem g d → Stem g d :=
  Quotient.map₂ (fun F G => ⟨sumAlong p q F.1 G.1,
    (Htp.sumAlong hp hq h F.2.refl G.2.refl).left⟩) fun _ _ hF _ _ hG => hF.sumAlong hp hq h hG

noncomputable instance : Zero (Stem g d) := ⟨mk 0 isStable_zero⟩

noncomputable instance : Add (Stem g d) := ⟨addAlong isStable_pinch₁ isStable_pinch₂ pinch_disj'⟩

lemma addAlong_isUnital {p q : BasedMap Coordinates Coordinates} (hp : Htp g 0 p 1)
    (hq : Htp g 0 q 1) (h : Disj p q) :
    EckmannHilton.IsUnital (addAlong (d := d) hp.left hq.left h) 0 where
  left_id := by
    refine Stem.ind fun F hF => mk_eq_iff.2 ?_
    have : sumAlong p q 0 F = F * q := BasedMap.ext fun a => union_of_left (by
      rw [mul_def, zero_comp]; rfl)
    rw [this]
    simpa using hF.refl.mul (add_zero d) hq
  right_id := by
    refine Stem.ind fun F hF => mk_eq_iff.2 ?_
    have : sumAlong p q F 0 = F * p := BasedMap.ext fun a => union_of_right (by
      rw [mul_def, zero_comp]; rfl)
    rw [this]
    simpa using hF.refl.mul (add_zero d) hp

end Stem

lemma shift_disj {p q : BasedMap Coordinates Coordinates} (h : Disj p q) :
    Disj (tail (unit false) p) (tail (unit false) q) := fun e => by
  rw [tail_unit, tail_unit]
  obtain ⟨⟨x, e⟩, rfl⟩ := trivDir.surjective e
  exact (h e).imp (fun h => shift_infty h x) fun h => shift_infty h x

lemma htp_fold : Htp g 0 (pinch₁.union (reflect false * pinch₂)) 0 := by
  refine ⟨fun t => first trivDir (foldHomotopy t), isStable_first isFamily_foldHomotopy, ?_,
    (congrArg (first trivDir) foldHomotopy_one).trans (first_zero trivDir)⟩
  refine (congrArg (first trivDir) foldHomotopy_zero).trans ?_
  have h : Disj pinchRight ((ofFun fun s => -s).comp pinchLeft) := fun s =>
    (pinch_disj s).imp_right fun h => by rw [comp_apply, h]; rfl
  refine (first_union trivDir h).trans ?_
  change _ = pinch₁.union (first trivDir _ * first trivDir pinchLeft)
  rw [← map_mul]
  rfl

namespace Stem

lemma add_eckmannHilton :
    Std.Commutative (α := Stem g d) (· + ·) ∧ Std.Associative (α := Stem g d) (· + ·) := by
  have h1 : Htp g 0 (tail (unit false) pinch₁) 1 := by simpa using htp_pinch₁.tail (unit false)
  have h2 : Htp g 0 (tail (unit false) pinch₂) 1 := by simpa using htp_pinch₂.tail (unit false)
  have u1 := addAlong_isUnital (d := d) h1 h2 (shift_disj pinch_disj')
  have u2 := addAlong_isUnital (d := d) (htp_pinch₁ (g := g)) htp_pinch₂ pinch_disj'
  have hc (k : BasedMap ℝ ℝ) (G : BasedMap Coordinates Coordinates) :
      first trivDir k * tail (unit false) G = tail (unit false) G * first trivDir k := by
    rw [tail_unit]
    exact first_comm_shift trivDir G k
  have dist : ∀ x y z w : Stem g d, addAlong h1.left h2.left (shift_disj pinch_disj') (x + y)
      (z + w) = addAlong h1.left h2.left (shift_disj pinch_disj') x z +
        addAlong h1.left h2.left (shift_disj pinch_disj') y w := by
    refine Stem.ind fun F hF => Stem.ind fun G hG => Stem.ind fun F' hF' =>
      Stem.ind fun G' hG' => ?_
    have e := sumAlong_sumAlong pinch_disj' (hc _ _) (hc _ _) (hc _ _) (hc _ _) F G F' G'
      (p' := tail (unit false) pinch₁) (q' := tail (unit false) pinch₂)
    exact congrArg (Quotient.mk _) (Subtype.ext e)
  exact ⟨EckmannHilton.mul_comm u1 u2 dist, EckmannHilton.mul_assoc u1 u2 dist⟩

noncomputable instance : Neg (Stem g d) :=
  ⟨Quotient.map (fun F => ⟨F.1 * reflect false, F.2.mul (add_zero d) (isStable_reflect false)⟩)
    fun _ _ h => h.mul (add_zero d) (isStable_reflect (T := Unit) false).refl⟩

lemma neg_mk (hF : IsStableMap g d F) :
    -mk F hF = mk (F * reflect false) (hF.mul (add_zero d) (isStable_reflect false)) := rfl

lemma add_neg_self (x : Stem g d) : x + -x = 0 := by
  induction x using Stem.ind with | h F hF => ?_
  refine mk_eq_iff.2 ?_
  have e : sumAlong pinch₁ pinch₂ F (F * reflect false) =
      F * pinch₁.union (reflect false * pinch₂) := by
    have h : Disj (1 * pinch₁) (reflect false * pinch₂) := pinch_disj'.comp_left 1 (reflect false)
    rw [one_mul] at h
    rw [mul_union h, sumAlong, mul_assoc]
  rw [e]
  exact hF.refl.mul (add_zero d) htp_fold

noncomputable instance : AddCommGroup (Stem g d) :=
  { AddGroup.ofLeftAxioms (add_eckmannHilton (g := g) (d := d)).2.assoc
      (addAlong_isUnital htp_pinch₁ htp_pinch₂ pinch_disj').left_id
      fun x => (add_eckmannHilton.1.comm (-x) x).trans (add_neg_self x) with
    add_comm := add_eckmannHilton.1.comm }

lemma mul_sumAlong (K F G : BasedMap Coordinates Coordinates) :
    K * sumAlong pinch₁ pinch₂ F G = sumAlong pinch₁ pinch₂ (K * F) (K * G) := by
  have h : Disj (F * pinch₁) (G * pinch₂) := pinch_disj'.comp_left F G
  rw [sumAlong, sumAlong, mul_union h, mul_assoc, mul_assoc]

lemma sumAlong_mul_tail (F G K : BasedMap Coordinates Coordinates) :
    sumAlong pinch₁ pinch₂ F G * tail (unit false) K =
      sumAlong pinch₁ pinch₂ (F * tail (unit false) K) (G * tail (unit false) K) := by
  rw [tail_unit, sumAlong, sumAlong, union_mul, mul_assoc, mul_assoc, mul_assoc, mul_assoc]
  congr 2
  · exact first_comm_shift trivDir _ _
  · exact first_comm_shift trivDir _ _

/-- The composition of stable maps. -/
def comp (h : d + e = f) : Stem g d → Stem g e → Stem g f :=
  Quotient.map₂ (fun F G => ⟨F.1 * G.1, F.2.mul h G.2⟩) fun _ _ hF _ _ hG => hF.mul h hG

lemma comp_mk (h : d + e = f) (hF : IsStableMap g d F) (hG : IsStableMap g e G) :
    comp h (mk F hF) (mk G hG) = mk (F * G) (hF.mul h hG) := rfl

lemma comp_add (h : d + e = f) (x : Stem g d) (y z : Stem g e) :
    comp h x (y + z) = comp h x y + comp h x z := by
  induction x using Stem.ind with | h K hK => ?_
  induction y using Stem.ind with | h F hF => ?_
  induction z using Stem.ind with | h G hG => ?_
  exact congrArg (Quotient.mk _) (Subtype.ext (mul_sumAlong K F G))

/-- A stable map is homotopic to its double suspension. -/
lemma htp_double (h : IsStableMap g d F) : Htp g d F (tail (unit false) (tail (unit false) F)) := by
  have h1 := htp_tail h (unit false + unit false)
  rw [tail_add] at h1
  have e : signs ((unit false + unit false).1 * d.1, (unit false + unit false).2 * d.2) = 1 := by
    simp [signs, unit, sgn_of_even]
  rw [e, mul_one] at h1
  exact h1.symm

lemma add_comp (h : d + e = f) (x y : Stem g d) (z : Stem g e) :
    comp h (x + y) z = comp h x z + comp h y z := by
  induction x using Stem.ind with | h F hF => ?_
  induction y using Stem.ind with | h G hG => ?_
  induction z using Stem.ind with | h K hK => ?_
  have hK' := (htp_double hK).right
  have e : mk K hK = mk _ hK' := mk_eq_iff.2 (htp_double hK)
  rw [e]
  exact congrArg (Quotient.mk _) (Subtype.ext (sumAlong_mul_tail F G _))

end Stem

end ComplementaryLemmas.EquivariantStems
