/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.TwistedPairing.DegreeProduct
import Canon.KTheory.TwistingPower.Exterior
import Canon.Lemmas.KTheory.CircleUnit
import Canon.Lemmas.KTheory.CompactThom.TwistedThom
import Canon.Lemmas.KTheory.ExteriorSquare
import Canon.Lemmas.KTheory.FrameCharacters
import Canon.Lemmas.KTheory.GradedExchange
import Canon.Lemmas.KTheory.PlaneSpinors
import Canon.Lemmas.KTheory.PushForward.PulledProducts
import Canon.Lemmas.FurtherNotions.MultiplicationIso.Untwisted
import Canon.Lemmas.KTheory.FHT.ProductComm
import Canon.Lemmas.KTheory.FHT.ReflectedTube
import Canon.Lemmas.KTheory.PushForward.TrivialBundle
import Canon.Lemmas.FurtherNotions.TopologicalWedge

/-!
# Tests for `Canon.KTheory.TwistedPairing.DegreeProduct`

The exterior product of classes of degrees `-a` and `-b` is a class over `X × ℝ^(a + b)`, with the
coordinates of the first class first.  For fibres of finite dimension a twisted class has a
character at each element of the group and each frame that the element fixes, the trace of the
element on the image of an idempotent.  The character of an exterior product is the product of those
of the factors.  In every degree the exterior product with the Bott class is bijective.

The exterior product is commutative up to the sign `(-1)^(a b)`.  So for a class of odd degree on
`Y` the exchange of the factors of `Y × Y` takes its exterior square to the opposite class.  An
example is the push-forward from the identity element of the circle, a group of odd dimension: its
exterior square is not zero, and the exchange changes its sign.
-/

noncomputable section

namespace KTheory.DegreeProductSanity

open CompactOperatorBundle FurtherNotions.TwistedDegree

/-! ### Characters -/

section restriction

variable {G' G X : Type} [Group G'] [Group G] [TopologicalSpace G'] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- The frames of a suspended twisting. -/
abbrev SuspendedFrames (t : Twisting G X) (d : ℕ) : Type :=
  t.bundle.PullbackFrames (EquivariantMap.fst : EquivariantMap G (Suspended G X d) X)

variable {t : Twisting G X} {d : ℕ}

/-- A frame of the suspended twisting, for the group acting through `φ`. -/
def alongFrame (φ : G' →ₜ* G) (p : SuspendedFrames t d) :
    (t.bundle.along φ).PullbackFrames
      (EquivariantMap.fst : EquivariantMap G' (Suspended G' (Along φ X) d) (Along φ X)) :=
  ⟨((Along.mk φ p.1.1.1, WithTrivialAction.mk p.1.1.2.out), Along.mk φ p.1.2), p.2⟩

/-- The character of a class at a frame that the element `g` of the group fixes. -/
def character [IsTopologicalGroup G] [CompactSpace G] (x : t.bundle.TwistedKDegree d) {g : G}
    {p : SuspendedFrames t d} (hp : g • p = p) : ℂ :=
  characterAt hp x.val

/-- Restriction along `φ` keeps characters: that at `g` is the old one at `φ g`. -/
theorem characterAt_alongClass [IsTopologicalGroup G] [CompactSpace G] [IsTopologicalGroup G']
    [CompactSpace G'] {φ : G' →ₜ* G} (x : t.bundle.TwistedKDegree d) {g : G'}
    {p : SuspendedFrames t d} (hp : φ g • p = p) (hq : g • alongFrame φ p = alongFrame φ p) :
    characterAt hq (t.bundle.alongClass φ d x).val = character x hp :=
  characterAt_k0Map _ _ x.val hq hp

end restriction

section product

variable {G G₁ G₂ X₁ X₂ X : Type} [Group G] [TopologicalSpace G] [Group G₁] [TopologicalSpace G₁]
  [Group G₂] [TopologicalSpace G₂] [TopologicalSpace X₁] [MulAction G₁ X₁] [ContinuousSMul G₁ X₁]
  [TopologicalSpace X₂] [MulAction G₂ X₂] [ContinuousSMul G₂ X₂] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] {t₁ : Twisting G₁ X₁} {t₂ : Twisting G₂ X₂}
  {t : Twisting G X} {φ₁ : G →ₜ* G₁} {φ₂ : G →ₜ* G₂}
  {f : EquivariantMap G (Along φ₁ X₁ × Along φ₂ X₂) X}
  (μ : Pairing (t₁.bundle.along φ₁) (t₂.bundle.along φ₂) t.bundle f) {a b : ℕ}

/-- The product of two frames of suspended twistings. -/
def frameProduct (p : SuspendedFrames t₁ a) (q : SuspendedFrames t₂ b) :
    SuspendedFrames t (a + b) :=
  (μ.suspended a b).frame (alongFrame φ₁ p) (alongFrame φ₂ q)

/-- The group acts on the factors of a product of frames. -/
theorem smul_frameProduct (g : G) (p : SuspendedFrames t₁ a) (q : SuspendedFrames t₂ b) :
    g • frameProduct μ p q = frameProduct μ (φ₁ g • p) (φ₂ g • q) :=
  ((μ.suspended a b).frame_smul g _ _).symm

variable [IsTopologicalGroup G] [CompactSpace G] [IsTopologicalGroup G₁] [CompactSpace G₁]
  [IsTopologicalGroup G₂] [CompactSpace G₂]

/-- **Characters multiply**: the character at `g` of an exterior product is the product of those of
the factors at `φ₁ g` and `φ₂ g`. -/
theorem character_degreeProduct [FiniteDimensional ℂ t₁.Fibre] [FiniteDimensional ℂ t₂.Fibre]
    (hf : IsHomeomorph f.1) (x : t₁.bundle.TwistedKDegree a) (y : t₂.bundle.TwistedKDegree b)
    {g : G} {p : SuspendedFrames t₁ a} {q : SuspendedFrames t₂ b} (hp : φ₁ g • p = p)
    (hq : φ₂ g • q = q) (h : g • frameProduct μ p q = frameProduct μ p q) :
    character (μ.degreeProduct hf a b x y) h = character x hp * character y hq := by
  have hp' : g • alongFrame φ₁ p = alongFrame φ₁ p := congrArg (alongFrame φ₁) hp
  have hq' : g • alongFrame φ₂ q = alongFrame φ₂ q := congrArg (alongFrame φ₂) hq
  exact (Pairing.IsProduct.characterAt_eq _ ((Pairing.exteriorProduct_eq_iff _ _ _ _ _).1 rfl) hp'
    hq').trans (congrArg₂ (· * ·) (characterAt_alongClass x hp hp')
      (characterAt_alongClass y hq hq'))

/-- `z` is a product of `x` and `y`, as classes over `X × ℝ^(a + b)`, `X₁ × ℝ^a` and `X₂ × ℝ^b`. -/
def IsProductOf (x : t₁.bundle.TwistedKDegree a) (y : t₂.bundle.TwistedKDegree b)
    (z : t.bundle.TwistedKDegree (a + b)) : Prop :=
  (μ.suspended a b).IsProduct (t₁.bundle.alongClass φ₁ a x).val (t₂.bundle.alongClass φ₂ b y).val
    z.val

/-- The exterior product is the only product over `X × ℝ^(a + b)`, where the coordinates of the
first class come first. -/
theorem degreeProduct_eq_iff (hf : IsHomeomorph f.1) (x : t₁.bundle.TwistedKDegree a)
    (y : t₂.bundle.TwistedKDegree b) (z : t.bundle.TwistedKDegree (a + b)) :
    (μ.degreeProduct hf a b x y = z ↔ IsProductOf μ x y z) ∧ ∀ q r,
      ((f.suspended a b).1 (q, r)).2.out.ofLp = Fin.append q.2.out.ofLp r.2.out.ofLp := by
  refine ⟨Pairing.exteriorProduct_eq_iff (μ.suspended a b) _ (t₁.bundle.alongClass φ₁ a x)
    (t₂.bundle.alongClass φ₂ b y) z, fun q r => funext fun i => ?_⟩
  induction i using Fin.addCases <;>
  simp [EquivariantMap.suspended, WithTrivialAction.out, WithTrivialAction.mk,
    EuclideanSpace.finAddEquivProd, EuclideanSpace.sumEquivProd]

/-- **Graded commutativity**: for the pairing with exchanged factors the exterior product of `y` and
`x`, of degrees `-b` and `-a`, is that of `x` and `y` up to the sign `(-1)^(a b)`. -/
theorem degreeProduct_exchange [T2Space X₁] [T2Space X₂] [T2Space X]
    {f' : EquivariantMap G (Along φ₂ X₂ × Along φ₁ X₁) X} (h : ∀ x y, f'.1 (y, x) = f.1 (x, y))
    (hf : IsHomeomorph f.1) (hf' : IsHomeomorph f'.1) (x : t₁.bundle.TwistedKDegree a)
    (y : t₂.bundle.TwistedKDegree b) :
    (μ.exchange h).degreeProduct hf' b a y x = (-1 : ℤ) ^ (a * b) •
      cast (congrArg t.bundle.TwistedKDegree (Nat.add_comm a b)) (μ.degreeProduct hf a b x y) :=
  μ.degreeProduct_exchange (μ.exchange h) (fun _ _ => rfl) rfl rfl hf hf' x y

end product

/-! ### The exchange of two equal factors -/

section square

variable {G Y : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] {d : ℕ}

/-- The exterior square of an untwisted class on `Y`: a class on `Y × Y`, where `G × G` acts. -/
def square (x : (trivialTwisting G Y ℂ).TwistedKDegree d) :
    (trivialTwisting (G × G) (Square G Y) ℂ).TwistedKDegree (d + d) :=
  (trivialTwisting G Y ℂ).squarePairing.degreeProduct .id d d x x

/-- Pull-back along the exchange of the factors of `Y × Y` and of `G × G`. -/
def exchangeClass : (trivialTwisting (G × G) (Square G Y) ℂ).TwistedKDegree d →+
    (trivialTwisting (G × G) (Square G Y) ℂ).TwistedKDegree d :=
  (isBundleMap_swap G Y).classMap (Homeomorph.prodComm Y Y).isHomeomorph.isProperMap d

/-- **The exchange of the factors** multiplies the exterior square of a class of degree `-d` by
`(-1)^d`. -/
theorem exchangeClass_square [T2Space Y] (x : (trivialTwisting G Y ℂ).TwistedKDegree d) :
    exchangeClass (square x) = (-1 : ℤ) ^ d • square x := by
  refine ((trivialTwisting G Y ℂ).classMap_swap x x).trans ?_
  rw [cast_eq, pow_mul]
  rcases Nat.even_or_odd d with h | h
  · rw [h.neg_one_pow, one_pow]
    rfl
  · rw [h.neg_one_pow, h.neg_one_pow]
    rfl

/-- In odd degree the exchange takes an exterior square to the opposite class. -/
theorem exchangeClass_square_of_odd [T2Space Y] (hd : Odd d)
    (x : (trivialTwisting G Y ℂ).TwistedKDegree d) : exchangeClass (square x) = -square x := by
  rw [exchangeClass_square, hd.neg_one_pow, neg_one_zsmul]

open ConjugationTwisting FurtherNotions.MultiplicationIso

/-- **The unit of the circle**, the push-forward of the trivial representation from the identity
element, is in degree `-1`.  The exchange of the factors takes its exterior square to the opposite
class, which is another one. -/
theorem exists_unit_circle : ∃ x : circleTwisting.TwistedKDegree 1,
    IsPushforwardFromOne (untwisted CircleMatrices) circleOrientation
      (1 : CircleMatrices →* Matrix (Fin 1) (Fin 1) ℂ) x ∧
    exchangeClass (square x) = -square x ∧ -square x ≠ square x := by
  refine (exists_isPushforwardFromOne_circle _ _).imp fun x hx => ⟨hx, ?_, fun e => ?_⟩
  · exact exchangeClass_square_of_odd odd_one x
  · exact add_self_ne_zero_circle hx
      (eq_zero_of_isProduct_circle hx (circleTwisting.isProduct_add_self e))

end square

/-! ### Bott periodicity -/

section bott

variable (G : Type) [Group G] [TopologicalSpace G]

/-- A point with the trivial action of the group, untwisted. -/
def point : Twisting G (WithTrivialAction G Unit) :=
  ⟨ℂ, _, trivialTwisting G _ ℂ⟩

/-- The plane with the trivial action of the group. -/
abbrev Plane : Type :=
  WithTrivialAction G (EuclideanSpace ℝ (Fin 2))

/-- The spinors of the plane. -/
def spinors : SpinorModule G (Plane G) fun v =>
    Complex.normSq (Complex.orthonormalBasisOneI.repr.symm v.out) :=
  planeSpinors (V := Plane G) Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv
    (fun _ _ => rfl) fun _ => rfl

variable {G} {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] (t : Twisting G X)

/-- The projection of the suspension of a point to the plane is a map of untwisted bundles. -/
theorem isBundleMap_plane : IsBundleMap ((point G).bundle.suspension 2)
    ((trivialTwisting G (Plane G) ℂ).along (.id G)) (fun y => Along.mk (.id G) y.2)
    (fun q => Along.mk (.id G) (q.1.1.2, q.1.2.2)) where
  continuous_map := (continuous_snd.comp (continuous_fst.comp continuous_subtype_val)).prodMk
    (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
  proj_map _ := rfl
  map_act _ _ := rfl
  map_smul _ _ := rfl

variable (G X) in
/-- The product of `X` with a point is `X`. -/
def dropPoint :
    EquivariantMap G (Along (.id G) X × Along (.id G) (WithTrivialAction G Unit)) X :=
  ⟨⟨fun q => q.1.out, continuous_fst⟩, fun _ _ => rfl⟩

omit [ContinuousSMul G X] in
/-- The map that drops the point is a homeomorphism. -/
theorem isHomeomorph_dropPoint : IsHomeomorph (dropPoint G X).1 :=
  (Homeomorph.prodUnique X (WithTrivialAction G Unit)).isHomeomorph

/-- A frame of a twisting times the frame of the point is the same frame. -/
def pointPairing :
    Pairing (t.bundle.along (.id G)) ((point G).bundle.along (.id G)) t.bundle (dropPoint G X) :=
  let μ := t.bundle.scalarPairing (V := WithTrivialAction G Unit)
    (⟨.id X, fun _ _ => rfl⟩ : EquivariantMap G X X)
  { tensor := μ.tensor
    inner_tensor := μ.inner_tensor
    dense_tensor := μ.dense_tensor
    left := μ.left
    left_tensor := μ.left_tensor
    right := μ.right
    right_tensor := μ.right_tensor
    frame := fun p _ => p.out
    continuous_frame := continuous_fst
    proj_frame := fun _ _ => rfl
    frame_smul := fun _ _ _ => rfl
    frame_act_left := fun _ _ u => ⟨u, rfl, rfl⟩
    frame_act_right := fun p q v =>
      let ⟨w, hw, h⟩ := μ.frame_act_right ⟨(t.bundle.proj p.out, p.out), Eq.refl _⟩ q.out v
      ⟨w, hw, congrArg (fun r => (Subtype.val r).2) h⟩ }

variable (G X) in
/-- The last two coordinates of `ℝ^(a + 2)` split off. -/
def splitPlane (a : ℕ) : Suspended G X (a + 2) ≃ₜ Suspended G X a × Plane G :=
  ((Homeomorph.refl X).prodCongr EuclideanSpace.finAddEquivProd.toHomeomorph).trans
    (Homeomorph.prodAssoc X (EuclideanSpace ℝ (Fin a)) (EuclideanSpace ℝ (Fin 2))).symm

/-- Splitting off two coordinates is a map of twistings. -/
theorem isBundleMap_splitPlane (a : ℕ) : IsBundleMap (t.bundle.suspension (a + 2))
    ((t.bundle.pullback (compFst (V := Plane G)
      (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X))).along (.id G))
    (fun y => Along.mk (.id G) (splitPlane G X a y))
    (fun q => Along.mk (.id G) ⟨(splitPlane G X a q.1.1, q.1.2), q.2⟩) where
  continuous_map := Continuous.subtype_mk (((splitPlane G X a).continuous.comp
    (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)) _
  proj_map _ := rfl
  map_act _ _ := rfl
  map_smul _ _ := rfl

/-- Its inverse is one. -/
theorem isBundleMap_splitPlane_symm (a : ℕ) : IsBundleMap
    (t.bundle.pullback (compFst (V := Plane G)
      (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)))
    ((t.bundle.suspension (a + 2)).along (.id G))
    (fun y => Along.mk (.id G) ((splitPlane G X a).symm y))
    (fun q => Along.mk (.id G) ⟨((splitPlane G X a).symm q.1.1, q.1.2), q.2⟩) where
  continuous_map := Continuous.subtype_mk (((splitPlane G X a).symm.continuous.comp
    (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)) _
  proj_map _ := rfl
  map_act _ _ := rfl
  map_smul _ _ := rfl

variable [IsTopologicalGroup G] [CompactSpace G]

variable (G) in
/-- The **Bott class** of a point, in degree `-2`. -/
def bottClass : (point G).bundle.TwistedKDegree 2 :=
  isBundleMap_plane.twistedMap (Homeomorph.uniqueProd _ (Plane G)).isHomeomorph.isProperMap
    (spinors G).compactThomClass

/-- The exterior product with the Bott class is the Thom homomorphism of the plane. -/
theorem degreeProduct_bottClass (a : ℕ) (x : t.bundle.TwistedKDegree a) :
    (pointPairing t).degreeProduct isHomeomorph_dropPoint a 2 x (bottClass G) =
      (isBundleMap_splitPlane t a).twistedMap (splitPlane G X a).isHomeomorph.isProperMap
        (t.bundle.thomHom (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X) (spinors G)
          x) := by
  refine (degreeProduct_eq_iff (pointPairing t) isHomeomorph_dropPoint x (bottClass G) _).1.2 ?_
  have hid {Y Q H : Type} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
      [TopologicalSpace Q] [MulAction G Q] (σ : CompactOperatorBundle G Y H Q) :
      IsBundleMap (σ.along (.id G)) (σ.along (.id G)) id id :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hp := (Homeomorph.uniqueProd (WithTrivialAction G Unit) (Plane G)).isHomeomorph.isProperMap
  have h₂ : IsBundleMap (((point G).bundle.along (.id G)).suspension 2)
      ((trivialTwisting G (Plane G) ℂ).along (.id G)) (fun y => Along.mk (.id G) y.2)
      (fun q => Along.mk (.id G) (q.1.1.2, q.1.2.out.2)) :=
    ⟨isBundleMap_plane.continuous_map, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have e₂ : (point G).bundle.alongClass (.id G) 2 (bottClass G) =
      h₂.twistedMap hp (spinors G).compactThomClass :=
    IsBundleMap.twistedMap_twistedMap isBundleMap_plane hp
      ((hid (point G).bundle).suspension continuous_id 2) (isProperMap_id.prodMap isProperMap_id)
      h₂ _ rfl rfl _
  have key := (t.bundle.isThomImage_thomHom
    (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X) (spinors G) x).k0Map
    (μ' := (pointPairing t).suspended a 2) (φ := .id G)
    ((degreeProduct_eq_iff (pointPairing t) isHomeomorph_dropPoint x (bottClass G) _).1.1
      rfl).isHomeomorph ((hid t.bundle).suspension continuous_id a)
    (isProperMap_id.prodMap isProperMap_id) h₂ hp (isBundleMap_splitPlane t a)
    (splitPlane G X a).isHomeomorph.isProperMap rfl rfl fun p q => Subtype.ext (Prod.ext
      ((splitPlane G X a).apply_symm_apply ((p.1.1.1, p.1.1.2), q.1.1.2)) rfl)
  unfold IsProductOf
  rw [e₂]
  exact key

/-- **Bott periodicity**: the exterior product with the Bott class is bijective in every degree. -/
theorem bijective_degreeProduct_bottClass [T2Space X] (a : ℕ) :
    Function.Bijective fun x : t.bundle.TwistedKDegree a =>
      (pointPairing t).degreeProduct isHomeomorph_dropPoint a 2 x (bottClass G) := by
  refine (funext (degreeProduct_bottClass t a) ▸ ?_)
  refine Function.Bijective.comp (Function.bijective_iff_has_inverse.2
    ⟨(isBundleMap_splitPlane_symm t a).twistedMap
      (splitPlane G X a).symm.isHomeomorph.isProperMap, fun x => ?_, fun x => ?_⟩)
    (t.bundle.thomHom_bijective _ (spinors G))
  · exact (IsBundleMap.twistedMap_twistedMap (isBundleMap_splitPlane t a) _
      (isBundleMap_splitPlane_symm t a) _ (f₀ := Along.mk _) (F₀ := Along.mk _)
      ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ isProperMap_id
      (funext fun y => ((splitPlane G X a).apply_symm_apply y).symm) (funext fun q =>
        Subtype.ext (Prod.ext ((splitPlane G X a).apply_symm_apply q.1.1).symm rfl)) x).trans
      (Subtype.ext (k0Map_id _ _))
  · exact (IsBundleMap.twistedMap_twistedMap (isBundleMap_splitPlane_symm t a) _
      (isBundleMap_splitPlane t a) _ (f₀ := Along.mk _) (F₀ := Along.mk _)
      ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ isProperMap_id
      (funext fun y => ((splitPlane G X a).symm_apply_apply y).symm) (funext fun q =>
        Subtype.ext (Prod.ext ((splitPlane G X a).symm_apply_apply q.1.1).symm rfl)) x).trans
      (Subtype.ext (k0Map_id _ _))

end bott

end KTheory.DegreeProductSanity

/-! ### The sign rule -/

namespace Supplements

open KTheory CompactOperatorBundle DegreeProductSanity

section plane

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V]

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- The Thom class of a plane depends on its coordinate alone. -/
theorem thomClass_planeSpinors_congr (hG : ∀ (g : G) (v : V), g • v = v) (e : V ≃L[ℝ] ℂ)
    {q q' : V → ℝ} (hq : ∀ v, q v = Complex.normSq (e v)) (hq' : ∀ v, q' v = Complex.normSq (e v)) :
    (planeSpinors e hG hq).thomClass = (planeSpinors e hG hq').thomClass := by
  obtain rfl : q = q' := funext fun v => (hq v).trans (hq' v).symm
  rfl

/-- A reflection of a plane takes the Thom class to its negative. -/
theorem twistedMap_compactThomClass_reflection (hG : ∀ (g : G) (v : V), g • v = v) (e : V ≃L[ℝ] ℂ)
    {q : V → ℝ} (hq : ∀ v, q v = Complex.normSq (e v)) (c : EquivariantMap G V V)
    (hc : IsProperMap c.1) (h : ∀ v, e (c.1 v) = -starRingEnd ℂ (e v)) :
    (isBundleMap_trivial c).twistedMap hc (planeSpinors e hG hq).compactThomClass =
      -(planeSpinors e hG hq).compactThomClass := by
  let r : V ≃L[ℝ] V := (reflectedCoordinate e).trans e.symm
  have hr : ∀ v, c.1 v = r v := fun v => e.injective ((h v).trans (e.apply_symm_apply _).symm)
  refine Subtype.ext ?_
  refine ((planeSpinors e hG hq).k0Map_thomClass (.id G) r (fun g v => by
    rw [hG, hG]) (isBundleMap_trivial c) hc hr).trans ?_
  have hq' : ∀ v, q v = Complex.normSq (reflectedCoordinate e v) := fun v =>
    (hq v).trans (normSq_reflectedCoordinate e v).symm
  refine Eq.trans ?_ (thomClass_planeSpinors_reflected e hG hq hq')
  have hq'' : ∀ v, q (r v) = Complex.normSq (reflectedCoordinate e v) := fun v =>
    (hq (r v)).trans (congrArg Complex.normSq (e.apply_symm_apply _))
  refine Eq.trans ?_ (thomClass_planeSpinors_congr hG _ hq'' hq')
  exact SpinorModule.thomClass_eq_of_reindex _ _ (Equiv.refl _) (fun _ => rfl) (fun _ => rfl)
    fun v => congrArg planeClifford (e.apply_symm_apply _).symm

variable {X Y H P : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousSMul G Y] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  (τ : CompactOperatorBundle G X H P) (f : EquivariantMap G Y X)

/-- **A reflection of a plane `V`** takes the twisted classes of `Y × V` to their negatives. -/
theorem twistedMap_reflection (hG : ∀ (g : G) (v : V), g • v = v) (e : V ≃L[ℝ] ℂ)
    (c : EquivariantMap G V V) (hc : IsProperMap c.1)
    (h : ∀ v, e (c.1 v) = -starRingEnd ℂ (e v)) (w : (τ.pullback (compFst (V := V) f)).twistedK) :
    (isBundleMap_sndMap τ f c).twistedMap (isProperMap_id.prodMap hc) w = -w := by
  obtain ⟨x, rfl⟩ := (τ.thomHom_bijective f (planeSpinors e hG fun _ => rfl)).2 w
  refine (exteriorProduct_twistedMap τ f c hc x _).symm.trans ?_
  rw [twistedMap_compactThomClass_reflection hG e _ c hc h, map_neg]
  rfl

end plane

section coordinates

variable {G X : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] (t : Twisting G X) {d d' : ℕ}

/-- A bijection of the coordinates is a map of the suspended twistings. -/
theorem isBundleMap_permuted (σ : Fin d ≃ Fin d') :
    IsBundleMap (t.bundle.suspension d) ((t.bundle.suspension d').along (.id G))
      (fun y => Along.mk (.id G) (y.1, WithTrivialAction.mk
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ y.2.out)))
      (fun q => Along.mk (.id G) ⟨((q.1.1.1, WithTrivialAction.mk
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ q.1.1.2.out)), q.1.2), q.2⟩) where
  continuous_map := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact ((Homeomorph.refl X).prodCongr
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ).toHomeomorph).continuous.comp
        (continuous_fst.comp continuous_subtype_val)
    · exact continuous_snd.comp continuous_subtype_val
  proj_map _ := rfl
  map_act _ _ := rfl
  map_smul _ _ := rfl

variable [IsTopologicalGroup G] [CompactSpace G]

/-- The classes of degree `-d'` pulled back along a bijection of the coordinates. -/
def permuted (σ : Fin d ≃ Fin d') : t.bundle.TwistedKDegree d' →+ t.bundle.TwistedKDegree d :=
  (isBundleMap_permuted t σ).twistedMap
    ((Homeomorph.refl X).prodCongr
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ).toHomeomorph).isHomeomorph.isProperMap

/-- Pull-backs along bijections compose. -/
theorem permuted_permuted {d'' : ℕ} (σ : Fin d ≃ Fin d') (ρ : Fin d' ≃ Fin d'')
    (x : t.bundle.TwistedKDegree d'') :
    permuted t σ (permuted t ρ x) = permuted t (σ.trans ρ) x :=
  IsBundleMap.twistedMap_twistedMap (isBundleMap_permuted t _) _ (isBundleMap_permuted t _) _
    (isBundleMap_permuted t _) _ rfl rfl x

/-- The identity of the coordinates keeps the classes. -/
theorem permuted_refl (x : t.bundle.TwistedKDegree d) : permuted t (.refl _) x = x :=
  Subtype.ext (FurtherNotions.TwistedDegree.k0Map_id _ _)

variable (G) in
/-- The exchange of the two coordinates of the plane. -/
def swapPlane : EquivariantMap G (Plane G) (Plane G) :=
  ⟨⟨fun v => WithTrivialAction.mk (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 0 1) v.out),
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 2) 1)).continuous⟩,
    fun _ _ => rfl⟩

variable (G) in
/-- A coordinate of the plane for which the exchange is the reflection in the imaginary axis. -/
def diagonalCoordinate : Plane G ≃L[ℝ] ℂ :=
  (Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv).trans
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (1 + Complex.I) fun h => by
      simpa using congrArg Complex.re h))

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
/-- The exchange reflects this coordinate. -/
theorem diagonalCoordinate_swapPlane (v : Plane G) :
    diagonalCoordinate G ((swapPlane G).1 v) = -starRingEnd ℂ (diagonalCoordinate G v) := by
  have h (w : Plane G) : diagonalCoordinate G w =
      (1 + Complex.I) * (w.out 0 + w.out 1 * Complex.I) :=
    congrArg ((1 + Complex.I) * ·) (Complex.orthonormalBasisOneI_repr_symm_apply w.out)
  have h0 : ((swapPlane G).1 v).out 0 = v.out 1 := rfl
  have h1 : ((swapPlane G).1 v).out 1 = v.out 0 := rfl
  rw [h, h, h0, h1]
  refine Complex.ext ?_ ?_ <;> simp

/-- The exchange of the last two coordinates takes each class to its negative. -/
theorem permuted_swap_last [T2Space X] (a : ℕ) (x : t.bundle.TwistedKDegree (a + 2)) :
    permuted t (Equiv.swap (Fin.natAdd a 0) (Fin.natAdd a 1)) x = -x := by
  obtain ⟨w, rfl⟩ : ∃ w, (isBundleMap_splitPlane t a).twistedMap
      (splitPlane G X a).isHomeomorph.isProperMap w = x := by
    refine ⟨(isBundleMap_splitPlane_symm t a).twistedMap
      (splitPlane G X a).symm.isHomeomorph.isProperMap x, ?_⟩
    exact (IsBundleMap.twistedMap_twistedMap (isBundleMap_splitPlane_symm t a) _
      (isBundleMap_splitPlane t a) _ (f₀ := Along.mk _) (F₀ := Along.mk _)
      ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ isProperMap_id
      (funext fun y => ((splitPlane G X a).symm_apply_apply y).symm) (funext fun q =>
        Subtype.ext (Prod.ext ((splitPlane G X a).symm_apply_apply q.1.1).symm rfl)) x).trans
      (Subtype.ext (FurtherNotions.TwistedDegree.k0Map_id _ _))
  have hc : IsProperMap (swapPlane G).1 :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (Equiv.swap (0 : Fin 2) 1)).toHomeomorph.isHomeomorph.isProperMap
  have key := twistedMap_reflection t.bundle
    (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X) (fun _ _ => rfl)
    (diagonalCoordinate G) (swapPlane G) hc diagonalCoordinate_swapPlane w
  refine Eq.trans ?_ ((congrArg ((isBundleMap_splitPlane t a).twistedMap
    (splitPlane G X a).isHomeomorph.isProperMap) key).trans (map_neg _ w))
  have h : IsBundleMap (t.bundle.suspension (a + 2))
      ((t.bundle.pullback (compFst (V := Plane G)
        (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X))).along (.id G))
      (fun y => Along.mk (.id G) ((splitPlane G X a y).1, (swapPlane G).1 (splitPlane G X a y).2))
      (fun q => Along.mk (.id G) ⟨(((splitPlane G X a q.1.1).1,
        (swapPlane G).1 (splitPlane G X a q.1.1).2), q.1.2), q.2⟩) := by
    refine ⟨?_, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact ((continuous_id.prodMap (swapPlane G).1.continuous).comp
        (splitPlane G X a).continuous).comp (continuous_fst.comp continuous_subtype_val)
    · exact continuous_snd.comp continuous_subtype_val
  have hp := (isProperMap_id.prodMap hc).comp (splitPlane G X a).isHomeomorph.isProperMap
  have e (y : Suspended G X (a + 2)) : splitPlane G X a (y.1, WithTrivialAction.mk
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (Fin.natAdd a 0) (Fin.natAdd a 1))
        y.2.out)) = ((splitPlane G X a y).1, (swapPlane G).1 (splitPlane G X a y).2) := by
    refine Prod.ext (Prod.ext rfl (PiLp.ext fun i => ?_)) (PiLp.ext fun j => ?_)
    · exact congrArg y.2.out.ofLp (Equiv.swap_apply_of_ne_of_ne (x := Fin.castAdd 2 i)
        (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega))
    · fin_cases j
      · exact congrArg y.2.out.ofLp (Equiv.swap_apply_left _ _)
      · exact congrArg y.2.out.ofLp (Equiv.swap_apply_right _ _)
  exact (IsBundleMap.twistedMap_twistedMap (isBundleMap_splitPlane t a) _ (isBundleMap_permuted t _)
    _ h hp (funext fun y => (e y).symm) (funext fun q =>
      Subtype.ext (Prod.ext (e q.1.1).symm rfl)) w).trans
    (IsBundleMap.twistedMap_twistedMap (isBundleMap_sndMap t.bundle _ (swapPlane G)) _
      (isBundleMap_splitPlane t a) _ h hp rfl rfl w).symm

/-- An exchange of two coordinates takes each class to its negative. -/
theorem permuted_swap [T2Space X] {i j : Fin d} (hij : i ≠ j) (x : t.bundle.TwistedKDegree d) :
    permuted t (Equiv.swap i j) x = -x := by
  obtain ⟨a, rfl⟩ : ∃ a, d = a + 2 := ⟨d - 2, by have := i.2; have := j.2; omega⟩
  obtain ⟨ρ, hρ⟩ := isConj_iff.1 (Equiv.Perm.isConj_swap (Fin.natAdd_injective 2 a |>.ne
    (zero_ne_one : (0 : Fin 2) ≠ 1)) hij)
  rw [← hρ]
  have h := permuted_permuted t ρ⁻¹ (Equiv.trans (Equiv.swap (Fin.natAdd a 0) (Fin.natAdd a 1)) ρ) x
  refine h.symm.trans ?_
  rw [← permuted_permuted, permuted_swap_last, map_neg, permuted_permuted]
  exact congrArg _ ((congrArg (permuted t · x) (Equiv.symm_trans_self ρ)).trans (permuted_refl t x))

/-- A permutation of the suspension coordinates multiplies each class by its sign. -/
theorem permuted_perm [T2Space X] (σ : Equiv.Perm (Fin d)) (x : t.bundle.TwistedKDegree d) :
    permuted t σ x = (Equiv.Perm.sign σ : ℤ) • x := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => exact (permuted_refl t x).trans (by simp)
  | swap_mul σ i j hij ih =>
    refine (permuted_permuted t σ (Equiv.swap i j) x).symm.trans ?_
    rw [permuted_swap t hij, map_neg, ih, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hij]
    simp

/-- For equal degrees the classes are the same. -/
theorem permuted_finCongr (h : d = d') (x : t.bundle.TwistedKDegree d') :
    permuted t (finCongr h) x = h ▸ x := by
  subst h
  exact permuted_refl t x

end coordinates

section exchange

variable {G G₁ G₂ X₁ X₂ X : Type} [Group G] [TopologicalSpace G] [Group G₁] [TopologicalSpace G₁]
  [Group G₂] [TopologicalSpace G₂] [TopologicalSpace X₁] [MulAction G₁ X₁] [ContinuousSMul G₁ X₁]
  [TopologicalSpace X₂] [MulAction G₂ X₂] [ContinuousSMul G₂ X₂] [TopologicalSpace X] [T2Space X]
  [MulAction G X] [ContinuousSMul G X] {t₁ : Twisting G₁ X₁} {t₂ : Twisting G₂ X₂}
  {t : Twisting G X} {φ₁ : G →ₜ* G₁} {φ₂ : G →ₜ* G₂}
  {f : EquivariantMap G (Along φ₁ X₁ × Along φ₂ X₂) X}
  {f' : EquivariantMap G (Along φ₂ X₂ × Along φ₁ X₁) X}
  [IsTopologicalGroup G] [CompactSpace G] [IsTopologicalGroup G₁] [CompactSpace G₁]
  [IsTopologicalGroup G₂] [CompactSpace G₂]

/-- `μ'` is `μ` with exchanged factors. -/
def IsExchange (μ : Pairing (t₁.bundle.along φ₁) (t₂.bundle.along φ₂) t.bundle f)
    (μ' : Pairing (t₂.bundle.along φ₂) (t₁.bundle.along φ₁) t.bundle f') : Prop :=
  (∀ p q, μ'.frame q p = μ.frame p q) ∧ μ'.left = μ.right ∧ μ'.right = μ.left

variable {μ : Pairing (t₁.bundle.along φ₁) (t₂.bundle.along φ₂) t.bundle f}
  {μ' : Pairing (t₂.bundle.along φ₂) (t₁.bundle.along φ₁) t.bundle f'}

omit [T2Space X] [IsTopologicalGroup G] [CompactSpace G] [IsTopologicalGroup G₁] [CompactSpace G₁]
  [IsTopologicalGroup G₂] [CompactSpace G₂] in
/-- The factors of each pairing can be exchanged. -/
theorem isExchange_exchange (h : ∀ x y, f'.1 (y, x) = f.1 (x, y)) : IsExchange μ (μ.exchange h) :=
  ⟨fun _ _ => rfl, rfl, rfl⟩

/-- **The sign rule**: the exchange of the factors multiplies a product of classes of degrees `-a`
and `-b` by `(-1)^(ab)`. -/
theorem degreeProduct_exchange (h : IsExchange μ μ') (hf : IsHomeomorph f.1)
    (hf' : IsHomeomorph f'.1) {a b : ℕ} (x : t₁.bundle.TwistedKDegree a)
    (y : t₂.bundle.TwistedKDegree b) : μ'.degreeProduct hf' b a y x =
      (-1 : ℤ) ^ (a * b) • (Nat.add_comm b a ▸ μ.degreeProduct hf a b x y) := by
  obtain ⟨hframe, hl, hr⟩ := h
  have h := (degreeProduct_eq_iff μ hf x y _).1.1 rfl
  let ν := (μ.suspended a b).exchange
    (f' := ⟨(f.suspended a b).1.comp ⟨Prod.swap, continuous_swap⟩,
      fun g q => (f.suspended a b).2 g q.swap⟩) fun _ _ => rfl
  have hid {Y Q H : Type} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
      [TopologicalSpace Q] [MulAction G Q] (σ : CompactOperatorBundle G Y H Q) :
      IsBundleMap σ (σ.along (.id G)) (Along.mk _) (Along.mk _) :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have key := (h.comm (μ' := ν) (fun _ _ => rfl) rfl rfl).k0Map (μ' := μ'.suspended b a)
    (φ := .id G) ((degreeProduct_eq_iff μ' hf' y x _).1.1 rfl).isHomeomorph (hid _) isProperMap_id
    (hid _) isProperMap_id (isBundleMap_permuted t (finAddFlip (m := b) (n := a)))
    ((Homeomorph.refl X).prodCongr (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      finAddFlip).toHomeomorph).isHomeomorph.isProperMap hl hr fun q p => ?_
  · rw [FurtherNotions.TwistedDegree.k0Map_id, FurtherNotions.TwistedDegree.k0Map_id] at key
    refine ((degreeProduct_eq_iff μ' hf' y x (permuted t finAddFlip
      (μ.degreeProduct hf a b x y))).1.2 key).trans ?_
    have e := permuted_permuted t ((finAddFlip (m := b) (n := a)).trans
      (finCongr (Nat.add_comm a b))) (finCongr (Nat.add_comm b a)) (μ.degreeProduct hf a b x y)
    refine Eq.trans ?_ (e.symm.trans ?_)
    · rfl
    · rw [permuted_perm, permuted_finCongr, FurtherNotions.TopologicalWedge.sign_finAddFlip, mul_comm]
      simp
  · refine Subtype.ext (Prod.ext (Prod.ext ?_ ?_) (hframe _ _))
    · exact ((μ'.suspended b a).frame q p).2.trans
        ((congrArg t.bundle.proj (hframe _ _)).trans ((μ.suspended a b).frame p q).2.symm)
    · refine PiLp.ext fun i => ?_
      refine (congrFun ((degreeProduct_eq_iff μ' hf' y x 0).2 q.1.1 p.1.1)
        (finAddFlip i)).trans (Eq.trans ?_
          (congrFun ((degreeProduct_eq_iff μ hf x y 0).2 p.1.1 q.1.1) i).symm)
      induction i using Fin.addCases <;> simp

end exchange

end Supplements

end
