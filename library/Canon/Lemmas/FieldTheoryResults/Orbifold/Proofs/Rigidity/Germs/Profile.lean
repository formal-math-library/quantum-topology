/-
Drawings of one coupon whose legs are graphs over the height.
-/
import Canon.Lemmas.RibbonGraph.Deformation
import Canon.Lemmas.RibbonGraph.EvalLaws.Bridge
import Canon.Lemmas.RibbonGraph.EvalLaws.PresentedVal
import Canon.Lemmas.RibbonGraph.Centred

/-!
# Drawings of one coupon with legs over the height

The legs of a coupon of a ribbon graph are drawn in the cube as graphs over the height: the coupon
is an upright square in the plane of the centres and a leg leaves its base at a given place,
tangent to the plane there, and is vertical with the constant framing near the face.  The
profiles of such drawings form a convex set, so any two drawings with the same places are
deformed into each other and have the same value.  This is how the order of contact of a leg with
its coupon, which no diffeomorphism changes, is removed.

## Main definitions

* `FieldTheoryResults.Orbifold.Germs.IsProfile`: the profiles of the legs.
* `FieldTheoryResults.Orbifold.Germs.drawing`: the drawing of a profile.

## Main results

* `FieldTheoryResults.Orbifold.Germs.presentedVal_drawing_eq`: the value does not depend on the profile.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold.Germs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (Γ : RibbonGraphB) (c : Fin Γ.coupons)

/-- The places at the bases of a coupon at which ribbons are attached. -/
abbrev Place : Type :=
  Σ top : Bool, Fin (Γ.legs c top).length

variable {Γ c}

/-- The base of a ribbon at a place. -/
def legAt (p : Place Γ c) : Fin Γ.ribbons × Bool :=
  (Γ.legs c p.1).get p.2

/-- The base at a place is attached to its coupon. -/
theorem legAt_mem (p : Place Γ c) : legAt p ∈ Γ.legs c p.1 :=
  List.get_mem _ _

/-- Different places carry different bases of ribbons. -/
theorem legAt_injective : Function.Injective (legAt (Γ := Γ) (c := c)) := by
  rintro ⟨top, j⟩ ⟨top', j'⟩ h
  obtain rfl : top = top' := by
    by_contra hne
    exact Γ.legs_disjoint c top c top' (fun e => hne (congrArg Prod.snd e))
      (legAt_mem (⟨top, j⟩ : Place Γ c)) (h ▸ legAt_mem (⟨top', j'⟩ : Place Γ c))
  exact Sigma.ext rfl (heq_of_eq ((Γ.legs_nodup c top).injective_get h))

/-- Every base attached to the coupon sits at a place. -/
theorem exists_legAt {top : Bool} {b : Fin Γ.ribbons × Bool} (hb : b ∈ Γ.legs c top) :
    ∃ p : Place Γ c, p.1 = top ∧ legAt p = b := by
  obtain ⟨j, hj⟩ := List.get_of_mem hb
  exact ⟨⟨top, j⟩, rfl, hj⟩

variable (Γ c)

/-- The numbering of the places. -/
def placeEquiv : Fin (Fintype.card (Place Γ c)) ≃ Place Γ c :=
  (Fintype.equivFin _).symm

/-- The coupon alone, with one upward parametrised ribbon at every place, directed as the ribbon
of the place is directed there. -/
abbrev starGraph : RibbonGraphB where
  ribbons := Fintype.card (Place Γ c)
  coupons := 1
  dir i := Γ.upward (legAt (placeEquiv Γ c i)) (!(placeEquiv Γ c i).1)
  annular _ := false
  legs _ top := (List.finRange (Γ.legs c top).length).map
    fun j => ((placeEquiv Γ c).symm ⟨top, j⟩, !top)
  legs_nodup _ top := (List.nodup_finRange _).map fun j j' h =>
    eq_of_heq (Sigma.mk.inj_iff.1 ((placeEquiv Γ c).symm.injective (congrArg Prod.fst h))).2
  legs_disjoint c₁ top c₂ top' hne := by
    have h : top ≠ top' := fun e => hne (by rw [e, Subsingleton.elim c₁ c₂])
    intro b hb hb'
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hb
    obtain ⟨j', -, e⟩ := List.mem_map.1 hb'
    have e' : (!top') = !top := congrArg Prod.snd e
    exact h (Bool.not_inj e').symm
  annular_not_leg _ _ _ _ h := nomatch h

/-- The ribbons at a base of the coupon alone, in the order of the places. -/
theorem legs_starGraph (c' : Fin 1) (top : Bool) : (starGraph Γ c).legs c' top =
    (List.finRange (Γ.legs c top).length).map fun j => ((placeEquiv Γ c).symm ⟨top, j⟩, !top) :=
  rfl

/-- The free base of a ribbon of the coupon alone is the one away from the coupon. -/
theorem isFree_starGraph_iff (b : Fin (starGraph Γ c).ribbons × Bool) :
    (starGraph Γ c).IsFree b ↔ b.2 = (placeEquiv Γ c b.1).1 := by
  obtain ⟨i, e⟩ := b
  obtain ⟨⟨top, j⟩, rfl⟩ := (placeEquiv Γ c).symm.surjective i
  simp only [Equiv.apply_symm_apply]
  constructor
  · intro h
    by_contra hne
    refine h.2 0 top (List.mem_map.2 ⟨j, List.mem_finRange _, Prod.ext rfl ?_⟩)
    cases e <;> cases top <;> simp_all
  · intro he0
    refine ⟨rfl, fun c' top' hb => ?_⟩
    obtain ⟨j', -, he⟩ := List.mem_map.1 hb
    have e1 := (placeEquiv Γ c).symm.injective (congrArg Prod.fst he)
    have e2 : (!top') = e := congrArg Prod.snd he
    have e3 : top' = top := congrArg Sigma.fst e1
    rw [he0, e3] at e2
    cases top <;> simp at e2

variable {Γ c}

/-- A ribbon of the coupon alone points upwards, at both of its bases, exactly when the ribbon
of its place does at the coupon. -/
theorem upward_starGraph (i : Fin (starGraph Γ c).ribbons) (top : Bool)
    (h : (placeEquiv Γ c i).1 = top) :
    (starGraph Γ c).upward (i, !top) (!top) = Γ.upward (legAt (placeEquiv Γ c i)) (!top) ∧
      (starGraph Γ c).upward (i, top) top = Γ.upward (legAt (placeEquiv Γ c i)) (!top) := by
  subst h
  simp only [RibbonGraphB.upward]
  generalize ((legAt (placeEquiv Γ c i)).2 == Γ.dir (legAt (placeEquiv Γ c i)).1) = d
  generalize (placeEquiv Γ c i).1 = t
  cases d <;> cases t <;> exact ⟨rfl, rfl⟩

omit [RightRigidCategory C] in
/-- The colour of the ribbon at a place. -/
def placeColour (colour : Fin Γ.ribbons → C) (i : Fin (starGraph Γ c).ribbons) : C :=
  colour (legAt (placeEquiv Γ c i)).1

/-- The coupon alone has the objects of the coupon at its bases. -/
theorem baseColour_starGraph (colour : Fin Γ.ribbons → C) (c' : Fin 1) (top : Bool) :
    (starGraph Γ c).baseColour (placeColour colour) c' top = Γ.baseColour colour c top := by
  unfold RibbonGraphB.baseColour
  refine congrArg tensorList ?_
  conv_rhs => rw [← List.map_get_finRange (Γ.legs c top), List.map_map]
  rw [legs_starGraph, List.map_map]
  refine List.map_congr_left fun j _ => ?_
  have e : placeColour colour ((placeEquiv Γ c).symm ⟨top, j⟩) =
      colour ((Γ.legs c top).get j).1 := by
    rw [placeColour, Equiv.apply_symm_apply]
    rfl
  simp only [Function.comp_apply, legColour,
    (upward_starGraph ((placeEquiv Γ c).symm ⟨top, j⟩) top (by simp)).1]
  rw [e, Equiv.apply_symm_apply]
  rfl

/-- The colouring of the coupon alone. -/
def starColouring (col : Γ.Colouring C) : (starGraph Γ c).Colouring C where
  ribbon := placeColour col.ribbon
  coupon c' := eqToHom (baseColour_starGraph col.ribbon c' false) ≫ col.coupon c ≫
    eqToHom (baseColour_starGraph col.ribbon c' true).symm

/-- The coupon alone has the colour of the coupon. -/
theorem starColouring_coupon (col : Γ.Colouring C) (c' : Fin 1) :
    Arrow.mk ((starColouring (c := c) col).coupon c') = Arrow.mk (col.coupon c) :=
  Arrow.ext (baseColour_starGraph col.ribbon c' false) (baseColour_starGraph col.ribbon c' true)
    (by simp [starColouring])

/-! ### Profiles -/

/-- The height of a base of the upright square. -/
def baseHeight (top : Bool) : ℝ :=
  if top then 3 / 4 else 1 / 4

/-- The upright square in the plane of the centres. -/
def upright (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, 1 / 4 + q.1 / 2, 1 / 4 + q.2 / 2)

/-- The upright square is smooth. -/
theorem contDiff_upright : ContDiff ℝ ∞ upright := by
  unfold upright
  fun_prop

/-- The differential of the upright square. -/
theorem fderiv_upright (q z : ℝ × ℝ) : fderiv ℝ upright q z = (0, z.1 / 2, z.2 / 2) := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => 1 / 4 + q.1 / 2)
      ((1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) q := by
    simpa [div_eq_inv_mul] using (hasFDerivAt_fst.const_mul (1 / 2 : ℝ)).const_add (1 / 4)
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => 1 / 4 + q.2 / 2)
      ((1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    simpa [div_eq_inv_mul] using (hasFDerivAt_snd.const_mul (1 / 2 : ℝ)).const_add (1 / 4)
  have h : HasFDerivAt upright _ q := (hasFDerivAt_const (1 / 2 : ℝ) q).prodMk (h1.prodMk h2)
  rw [h.fderiv]
  simp [div_eq_inv_mul]

/-- The bases of the upright square. -/
theorem upright_baseHeight (x : ℝ) (top : Bool) :
    upright (x, level top) = (1 / 2, 1 / 4 + x / 2, baseHeight top) := by
  cases top <;> simp [upright, baseHeight, level] <;> norm_num

/-- Places `y` at the two bases of the upright square, one for every leg, in their order and
each with room `δ` of its own. -/
structure IsSpread (y : Place Γ c → ℝ) (δ : ℝ) : Prop where
  pos : 0 < δ
  room : ∀ p, 1 / 4 + δ ≤ y p ∧ y p ≤ 3 / 4 - δ
  gap : ∀ top (j j' : Fin (Γ.legs c top).length), j < j' →
    y ⟨top, j⟩ + 2 * δ ≤ y ⟨top, j'⟩

/-- A profile of legs with the room `δ`: at every place the deviations `(X, Y)` of the leg from
the vertical over the place and the slope `ρ` of its framing, functions of the height that vanish
at the heights next to the faces and beyond.  At the base the deviations vanish and the leg is
tangent to the plane of the centres. -/
structure IsProfile (δ : ℝ) (P : Place Γ c → ℝ → ℝ × ℝ × ℝ) : Prop where
  smooth : ∀ p, ContDiff ℝ ∞ (P p)
  small : ∀ p z, |(P p z).1| < 1 / 2 ∧ |(P p z).2.1| < δ
  eq_zero : ∀ p z, 2 / 5 ≤ |z - 1 / 2| → P p z = 0
  base : ∀ p : Place Γ c, (P p (baseHeight p.1)).1 = 0 ∧ (P p (baseHeight p.1)).2.1 = 0 ∧
    deriv (fun z => (P p z).1) (baseHeight p.1) = 0

/-- Straight legs form a profile. -/
theorem IsProfile.zero {δ : ℝ} (hδ : 0 < δ) :
    IsProfile δ (fun (_ : Place Γ c) (_ : ℝ) => ((0 : ℝ), (0 : ℝ), (0 : ℝ))) where
  smooth _ := contDiff_const
  small _ _ := by simp [hδ]
  eq_zero _ _ _ := rfl
  base _ := by simp

/-- Profiles form a convex set. -/
theorem IsProfile.mix {δ : ℝ} {P P' : Place Γ c → ℝ → ℝ × ℝ × ℝ} (hP : IsProfile δ P)
    (hP' : IsProfile δ P') {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsProfile δ fun p z => (1 - t) • P p z + t • P' p z where
  smooth p := ((hP.smooth p).const_smul _).add ((hP'.smooth p).const_smul _)
  small p z := by
    obtain ⟨h1, h2⟩ := hP.small p z
    obtain ⟨h1', h2'⟩ := hP'.small p z
    have key : ∀ a b r : ℝ, |a| < r → |b| < r → |(1 - t) * a + t * b| < r := fun a b r ha hb =>
      abs_lt.2 <| (convex_Ioo (-r) r) (abs_lt.1 ha) (abs_lt.1 hb) (by linarith [ht.2]) ht.1
        (by ring)
    exact ⟨key _ _ _ h1 h1', key _ _ _ h2 h2'⟩
  eq_zero p z hz := by simp [hP.eq_zero p z hz, hP'.eq_zero p z hz]
  base p := by
    obtain ⟨h1, h2, h3⟩ := hP.base p
    obtain ⟨h1', h2', h3'⟩ := hP'.base p
    refine ⟨by simp [h1, h1'], by simp [h2, h2'], ?_⟩
    have d := (((hP.smooth p).fst.differentiable (by simp) (baseHeight p.1)).hasDerivAt.const_mul
      (1 - t)).add
      (((hP'.smooth p).fst.differentiable (by simp) (baseHeight p.1)).hasDerivAt.const_mul t)
    refine d.deriv.trans ?_
    simp [h3, h3']

/-- The point of a leg at a height. -/
def profilePoint (y : Place Γ c → ℝ) (P : Place Γ c → ℝ → ℝ × ℝ × ℝ) (p : Place Γ c) (z : ℝ) :
    ℝ × ℝ × ℝ :=
  (1 / 2 + (P p z).1, y p + (P p z).2.1, z)

/-- The framing of a leg at a height. -/
def profileFront (P : Place Γ c → ℝ → ℝ × ℝ × ℝ) (p : Place Γ c) (z : ℝ) : ℝ × ℝ × ℝ :=
  (1, (P p z).2.2, 0)

variable {y : Place Γ c → ℝ} {δ : ℝ} {P : Place Γ c → ℝ → ℝ × ℝ × ℝ}

/-- A leg is smooth. -/
theorem IsProfile.contDiff_point (hP : IsProfile δ P) (p : Place Γ c) :
    ContDiff ℝ ∞ (profilePoint y P p) :=
  (contDiff_const.add (hP.smooth p).fst).prodMk
    ((contDiff_const.add (hP.smooth p).snd.fst).prodMk contDiff_id)

/-- The framing of a leg is smooth. -/
theorem IsProfile.contDiff_front (hP : IsProfile δ P) (p : Place Γ c) :
    ContDiff ℝ ∞ (profileFront P p) :=
  contDiff_const.prodMk ((hP.smooth p).snd.snd.prodMk contDiff_const)

/-- The velocity of a leg run by the height. -/
theorem IsProfile.hasDerivAt_point (hP : IsProfile δ P) (p : Place Γ c) (z : ℝ) :
    HasDerivAt (profilePoint y P p)
      (deriv (fun z => (P p z).1) z, deriv (fun z => (P p z).2.1) z, 1) z :=
  (((hP.smooth p).fst.differentiable (by simp) z).hasDerivAt.const_add (1 / 2)).prodMk
    ((((hP.smooth p).snd.fst.differentiable (by simp) z).hasDerivAt.const_add (y p)).prodMk
      (hasDerivAt_id z))

/-- A leg at a height, seen from the one side or the other, and its framing are independent. -/
theorem IsProfile.independent (hP : IsProfile δ P) (p : Place Γ c) (z : ℝ) {m : ℝ} (hm : m ≠ 0) :
    LinearIndependent ℝ ![m • deriv (profilePoint y P p) z, profileFront P p z] := by
  rw [(hP.hasDerivAt_point p z).deriv, LinearIndependent.pair_iff]
  intro a b h
  simp only [profileFront, smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk, Prod.mk_eq_zero, mul_one,
    mul_zero, add_zero] at h
  obtain rfl : a = 0 := (mul_eq_zero.1 h.2.2).resolve_right hm
  exact ⟨rfl, by simpa using h.1⟩

/-- Places on one side keep twice the room from each other. -/
theorem IsSpread.two_mul_le (hy : IsSpread y δ) {p p' : Place Γ c} (ht : p.1 = p'.1)
    (hne : p ≠ p') : 2 * δ ≤ |y p - y p'| := by
  obtain ⟨top, j⟩ := p
  obtain ⟨top', j'⟩ := p'
  obtain rfl : top = top' := ht
  rcases lt_trichotomy j j' with h | rfl | h
  · have := hy.gap top j j' h
    rw [abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)
  · exact absurd rfl hne
  · have := hy.gap top j' j h
    exact le_trans (by linarith) (le_abs_self _)

/-- The legs at one side of the square do not meet. -/
theorem IsProfile.eq_of_point_eq (hP : IsProfile δ P) (hy : IsSpread y δ) {p p' : Place Γ c}
    (ht : p.1 = p'.1) {z z' : ℝ} (h : profilePoint y P p z = profilePoint y P p' z') :
    p = p' ∧ z = z' := by
  simp only [profilePoint, Prod.mk.injEq] at h
  obtain ⟨-, h2, rfl⟩ := h
  refine ⟨?_, rfl⟩
  by_contra hne
  have h1 := abs_lt.1 (hP.small p z).2
  have h1' := abs_lt.1 (hP.small p' z).2
  have : |y p - y p'| < 2 * δ := abs_lt.2 ⟨by linarith [h1.1, h1'.2], by linarith [h1.2, h1'.1]⟩
  exact absurd (hy.two_mul_le ht hne) (not_le.2 this)

/-- Legs lie in the open square over every height. -/
theorem IsProfile.point_mem (hP : IsProfile δ P) (hy : IsSpread y δ) (p : Place Γ c) (z : ℝ) :
    ((profilePoint y P p z).1, (profilePoint y P p z).2.1) ∈ openSquare := by
  have h1 := abs_lt.1 (hP.small p z).1
  have h2 := abs_lt.1 (hP.small p z).2
  have h3 := hy.room p
  have := hy.pos
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [profilePoint] <;> linarith

/-! ### The drawing -/

/-- The height of the ribbon at a place as a function of its parameter. -/
def rampHeight (top : Bool) (s : ℝ) : ℝ :=
  (if top then 3 / 4 else 0) + s / 4

/-- A ribbon of the drawing runs from the base to the face. -/
theorem rampHeight_level (top : Bool) : rampHeight top (level (!top)) = baseHeight top ∧
    rampHeight top (level top) = level top := by
  cases top <;> simp [rampHeight, baseHeight, level] <;> norm_num

/-- A ribbon of the drawing stays between the base and the face. -/
theorem rampHeight_mem {top : Bool} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (top = true → rampHeight top s ∈ Icc (3 / 4 : ℝ) 1) ∧
      (top = false → rampHeight top s ∈ Icc (0 : ℝ) (1 / 4)) := by
  constructor <;> rintro rfl <;> simp only [rampHeight, Bool.false_eq_true, if_false, if_true,
    mem_Icc] <;> constructor <;> linarith [hs.1, hs.2]

/-- The speed of the height of a ribbon of the drawing. -/
theorem hasDerivAt_rampHeight (top : Bool) (s : ℝ) : HasDerivAt (rampHeight top) (1 / 4) s := by
  exact ((hasDerivAt_id s).div_const 4).const_add (if top then (3 / 4 : ℝ) else 0)

/-- The height of a ribbon of the drawing is smooth. -/
theorem contDiff_rampHeight (top : Bool) : ContDiff ℝ ∞ (rampHeight top) := by
  unfold rampHeight
  fun_prop

variable (col : Γ.Colouring C)

/-- The points of the boundary on the side `top`. -/
def boundary (hy : IsSpread y δ) (top : Bool) : Boundary C where
  pts := range fun j : Fin (Γ.legs c top).length =>
    ((1 / 2, y ⟨top, j⟩), ((1 : ℝ), (0 : ℝ)), col.ribbon (legAt (⟨top, j⟩ : Place Γ c)).1,
      Γ.upward (legAt (⟨top, j⟩ : Place Γ c)) (!top))
  finite := finite_range _
  mem_openSquare := by
    rintro _ ⟨j, rfl⟩
    have h := hy.room ⟨top, j⟩
    have := hy.pos
    exact ⟨⟨by norm_num, by norm_num⟩, by linarith, by linarith⟩
  framing_ne_zero := by
    rintro _ ⟨j, rfl⟩
    simp
  position_injective := by
    rintro _ ⟨j, rfl⟩ _ ⟨j', rfl⟩ h
    by_contra hne
    have hne' : (⟨top, j⟩ : Place Γ c) ≠ ⟨top, j'⟩ := fun e => hne (by
      rw [eq_of_heq (Sigma.mk.inj_iff.1 e).2])
    have := hy.two_mul_le (p := ⟨top, j⟩) (p' := ⟨top, j'⟩) rfl hne'
    rw [show y ⟨top, j⟩ = y ⟨top, j'⟩ from congrArg Prod.snd h, sub_self, abs_zero] at this
    linarith [hy.pos]

/-- The boundary of a profile is centred. -/
theorem isCentred_boundary (hy : IsSpread y δ) (top : Bool) :
    (boundary col hy top).IsCentred := by
  rintro _ ⟨j, rfl⟩
  exact ⟨rfl, rfl⟩

/-- The curve of a ribbon of the drawing of a profile. -/
def starStrand (y : Place Γ c → ℝ) (P : Place Γ c → ℝ → ℝ × ℝ × ℝ)
    (i : Fin (starGraph Γ c).ribbons) (s : ℝ) : ℝ × ℝ × ℝ :=
  profilePoint y P (placeEquiv Γ c i) (rampHeight (placeEquiv Γ c i).1 s)

/-- The framing of a ribbon of the drawing of a profile. -/
def starFraming (P : Place Γ c → ℝ → ℝ × ℝ × ℝ) (i : Fin (starGraph Γ c).ribbons) (s : ℝ) :
    ℝ × ℝ × ℝ :=
  profileFront P (placeEquiv Γ c i) (rampHeight (placeEquiv Γ c i).1 s)

/-- The velocity of a ribbon of the drawing. -/
theorem hasDerivAt_starStrand (hP : IsProfile δ P) (i : Fin (starGraph Γ c).ribbons) (s : ℝ) :
    HasDerivAt (starStrand y P i)
      ((1 / 4 : ℝ) • deriv (profilePoint y P (placeEquiv Γ c i))
        (rampHeight (placeEquiv Γ c i).1 s)) s :=
  ((hP.contDiff_point _).differentiable (by simp) _).hasDerivAt.scomp s
    (hasDerivAt_rampHeight _ s)

/-- The drawing of a profile. -/
def drawing (hy : IsSpread y δ) (hP : IsProfile δ P) :
    Diagram (boundary col hy false) (boundary col hy true) where
  graph := starGraph Γ c
  colouring := starColouring col
  strand := starStrand y P
  framing := starFraming P
  plaque _ := upright
  boundary_covered top a ha := by
    have ha' : a ∈ (boundary col hy top).pts := by cases top <;> exact ha
    obtain ⟨j, rfl⟩ := ha'
    refine ⟨((placeEquiv Γ c).symm ⟨top, j⟩, top), (isFree_starGraph_iff Γ c _).2 (by simp), ?_⟩
    have hz : (2 / 5 : ℝ) ≤ |level top - 1 / 2| := by cases top <;> norm_num [level]
    simp [starStrand, profilePoint, (rampHeight_level top).2, hP.eq_zero _ _ hz]
  plaque_upward _ q _ := by simp [fderiv_upright]
  strand_contDiff i := (hP.contDiff_point _).comp (contDiff_rampHeight _)
  framing_contDiff i := (hP.contDiff_front _).comp (contDiff_rampHeight _)
  plaque_contDiff _ := contDiff_upright
  framing_independent i s _ := by
    rw [(hasDerivAt_starStrand hP i s).deriv]
    exact hP.independent _ _ (by norm_num)
  plaque_immersion _ q _ := by
    intro u u' h
    simp only [fderiv_upright, Prod.mk.injEq, true_and] at h
    exact Prod.ext (by linarith [h.1]) (by linarith [h.2])
  annular_periodic _ h := nomatch h
  strand_injective i i' s s' hs hs' h := by
    simp only [starStrand] at h
    have hz : rampHeight (placeEquiv Γ c i).1 s = rampHeight (placeEquiv Γ c i').1 s' :=
      congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) h
    have ht : (placeEquiv Γ c i).1 = (placeEquiv Γ c i').1 := by
      have h1 := rampHeight_mem (top := (placeEquiv Γ c i).1) hs
      have h2 := rampHeight_mem (top := (placeEquiv Γ c i').1) hs'
      rw [hz] at h1
      cases e : (placeEquiv Γ c i).1 <;> cases e' : (placeEquiv Γ c i').1 <;>
        simp only [e, e', mem_Icc, Bool.false_eq_true, false_implies, true_and,
          forall_const] at h1 h2 ⊢ <;> linarith [h1.1, h1.2, h2.1, h2.2]
    obtain ⟨e, -⟩ := hP.eq_of_point_eq hy ht h
    refine ⟨(placeEquiv Γ c).injective e, Or.inl ?_⟩
    rw [e, rampHeight, rampHeight] at hz
    linarith
  plaque_injective c' c'' q q' _ _ h := by
    simp only [upright, Prod.mk.injEq, true_and] at h
    exact ⟨Subsingleton.elim (α := Fin 1) _ _, Prod.ext (by linarith [h.1]) (by linarith [h.2])⟩
  strand_plaque i c' s q hs hq h := by
    obtain ⟨⟨top, j⟩, rfl⟩ := (placeEquiv Γ c).symm.surjective i
    refine ⟨!top, top, List.mem_map.2 ⟨j, List.mem_finRange _, rfl⟩, ?_⟩
    simp only [starStrand, profilePoint, upright, Equiv.apply_symm_apply, Prod.mk.injEq] at h
    have hq1 := hq.2.1
    have hq2 := hq.2.2
    cases top <;> simp only [rampHeight, Bool.not_false, Bool.not_true, level, Bool.false_eq_true,
      if_false, if_true] at h ⊢ <;> constructor <;> linarith [h.2.2, hs.1, hs.2]
  legs_attached c' top := by
    refine ⟨(List.finRange (Γ.legs c top).length).map fun j => 2 * y ⟨top, j⟩ - 1 / 2, ?_, ?_, ?_⟩
    · refine List.sortedLT_iff_pairwise.2 (List.pairwise_map.2 ?_)
      refine (List.sortedLT_iff_pairwise.1 (List.sortedLT_finRange _)).imp fun {j j'} h => ?_
      linarith [hy.gap top j j' h, hy.pos]
    · intro x hx
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
      have h := hy.room ⟨top, j⟩
      have := hy.pos
      exact ⟨by linarith, by linarith⟩
    · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
      intro j _
      obtain ⟨h1, h2, h3⟩ := hP.base ⟨top, j⟩
      have hl : starStrand y P ((placeEquiv Γ c).symm ⟨top, j⟩) (level (!top)) =
          upright (2 * y ⟨top, j⟩ - 1 / 2, level top) := by
        rw [upright_baseHeight]
        simp [starStrand, profilePoint, (rampHeight_level top).1, h1, h2]
        ring
      refine ⟨hl, ⟨outward top / 2 * deriv (fun z => (P ⟨top, j⟩ z).2.1) (baseHeight top),
        1 / 2, by norm_num, ?_⟩, ?_⟩
      · rw [(hasDerivAt_starStrand hP _ _).deriv, Equiv.apply_symm_apply, (rampHeight_level top).1,
          (hP.hasDerivAt_point _ _).deriv, h3, fderiv_upright, fderiv_upright]
        cases top <;> simp [outward] <;> constructor <;> ring
      · rw [fderiv_upright, fderiv_upright]
        simp [starFraming, profileFront, det3]
  strand_mem_openCube i s hs h := by
    refine ⟨hP.point_mem hy _ _, ?_⟩
    have hne : s ≠ level (placeEquiv Γ c i).1 := h _ ((isFree_starGraph_iff Γ c _).2 rfl)
    show rampHeight _ s ∈ Ioo (0 : ℝ) 1
    cases e : (placeEquiv Γ c i).1 <;> simp only [e, rampHeight, level, Bool.false_eq_true,
      if_false, if_true, ne_eq, mem_Ioo] at hne ⊢ <;> constructor
    · rcases hs.1.lt_or_eq with h0 | h0
      · linarith
      · exact absurd h0.symm hne
    · linarith [hs.2]
    · linarith [hs.1]
    · rcases hs.2.lt_or_eq with h0 | h0
      · linarith
      · exact absurd h0 hne
  plaque_mem_openCube _ q hq := by
    obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hq
    exact ⟨⟨⟨by norm_num [upright], by norm_num [upright]⟩,
      by simp only [upright]; linarith, by simp only [upright]; linarith⟩,
      by simp only [upright]; linarith, by simp only [upright]; linarith⟩
  free_end b hb := by
    obtain ⟨i, e⟩ := b
    obtain ⟨⟨top, j⟩, rfl⟩ := (placeEquiv Γ c).symm.surjective i
    obtain rfl : e = top := by simpa using (isFree_starGraph_iff Γ c _).1 hb
    refine ⟨e, ((1 / 2, y ⟨e, j⟩), ((1 : ℝ), (0 : ℝ)), col.ribbon (legAt (⟨e, j⟩ : Place Γ c)).1,
      Γ.upward (legAt (⟨e, j⟩ : Place Γ c)) (!e)),
      by cases e <;> exact mem_range_self j, by simp [starColouring, placeColour], ?_, ?_⟩
    · simpa using ((upward_starGraph ((placeEquiv Γ c).symm ⟨e, j⟩) e (by simp)).2).symm
    · have hl := (rampHeight_level e).2
      have h0 : (2 / 5 : ℝ) ≤ |level e - 1 / 2| := by cases e <;> norm_num [level]
      have near : ∀ᶠ s in 𝓝 (level e), P ⟨e, j⟩ (rampHeight e s) = 0 := by
        have hc : ContinuousAt (fun s => |rampHeight e s - 1 / 2|) (level e) :=
          ((contDiff_rampHeight e).continuous.sub continuous_const).abs.continuousAt
        have : (2 / 5 : ℝ) < |rampHeight e (level e) - 1 / 2| := by
          rw [hl]
          cases e <;> norm_num [level]
        filter_upwards [hc.eventually (lt_mem_nhds this)] with s hs
        exact hP.eq_zero _ _ hs.le
      refine ⟨by simp [starStrand, profilePoint, hl, hP.eq_zero _ _ h0],
        by simp [starFraming, profileFront, hl, hP.eq_zero _ _ h0], ?_⟩
      filter_upwards [near.filter_mono nhdsWithin_le_nhds] with s hs
      simp [starStrand, starFraming, profilePoint, profileFront, hl, hP.eq_zero _ _ h0, hs]

section Value

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (col : Γ.Colouring C)

/-- **The value of the drawing does not depend on the profile.** -/
theorem presentedVal_drawing_eq (hθ : TensorCat.IsRibbon θ) (hy : IsSpread y δ) (hP : IsProfile δ P)
    {P' : Place Γ c → ℝ → ℝ × ℝ × ℝ} (hP' : IsProfile δ P') :
    (drawing col hy hP).presentedVal hθ (isCentred_boundary col hy false)
        (isCentred_boundary col hy true) =
      (drawing col hy hP').presentedVal hθ (isCentred_boundary col hy false)
        (isCentred_boundary col hy true) := by
  let mixed : ℝ → Place Γ c → ℝ → ℝ × ℝ × ℝ := fun t p z => (1 - t) • P p z + t • P' p z
  have hm : ∀ p, ContDiff ℝ ∞ fun x : ℝ × ℝ => mixed x.1 p (rampHeight p.1 x.2) := fun p =>
    ((contDiff_const.sub contDiff_fst).smul
        ((hP.smooth p).comp ((contDiff_rampHeight p.1).comp contDiff_snd))).add
      (contDiff_fst.smul ((hP'.smooth p).comp ((contDiff_rampHeight p.1).comp contDiff_snd)))
  let F : Diagram.Family (boundary col hy false) (boundary col hy true) (Icc (0 : ℝ) 1) :=
    { graph := starGraph Γ c
      colouring := starColouring col
      strand := fun i x => starStrand y (mixed x.1) i x.2
      framing := fun i x => starFraming (mixed x.1) i x.2
      plaque := fun _ x => upright x.2
      strand_contDiffOn := fun i =>
        ((contDiff_const.add (hm _).fst).prodMk ((contDiff_const.add (hm _).snd.fst).prodMk
          ((contDiff_rampHeight _).comp contDiff_snd))).contDiffOn
      framing_contDiffOn := fun i =>
        (contDiff_const.prodMk ((hm _).snd.snd.prodMk contDiff_const)).contDiffOn
      plaque_contDiffOn := fun _ => (contDiff_upright.comp contDiff_snd).contDiffOn
      exists_diagram := fun t ht => ⟨drawing col hy (hP.mix hP' ht), rfl⟩ }
  have h0 : mixed 0 = P := by
    funext p z
    simp [mixed]
  have h1 : mixed 1 = P' := by
    funext p z
    simp [mixed]
  have hE : ∀ {t} (ht : t ∈ Icc (0 : ℝ) 1) {Q : Place Γ c → ℝ → ℝ × ℝ × ℝ} (hQ : IsProfile δ Q),
      mixed t = Q → F.diagram t ht = drawing col hy hQ := fun {t} ht Q hQ e => by
    subst e
    exact (F.eq_diagram ht rfl).symm
  have h := F.isDeformableTo
  rw [hE _ hP h0, hE _ hP' h1] at h
  exact h.presentedVal_eq hθ _ _

end Value

end FieldTheoryResults.Orbifold.Germs

end
