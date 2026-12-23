/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ThomClass.Sanity
import Canon.KTheory.ThomClass.ThomHomomorphism
import Canon.KTheory.TwistedPairing.Sanity
import Canon.KTheory.TwistedPairing.TwistedMaps.Sanity
import Canon.Lemmas.KTheory.CompactThom.TwistedThom
import Canon.Lemmas.KTheory.FHT.TubeCharacters
import Canon.Lemmas.KTheory.FHT.TubeComposition
import Canon.Lemmas.KTheory.FHT.TubeIsotopy
import Canon.Lemmas.KTheory.PointRank
import Canon.Lemmas.KTheory.TurnedSphere

/-!
# Tests for `Canon.KTheory.ThomClass.ThomHomomorphism`

The values of the Thom homomorphism and of push-forwards are characterised by exterior products
and extension by zero, and the push-forward along the identity is the Thom homomorphism.  Over any
space with any twisting, the Thom homomorphism commutes with exterior products, restricts to the
zero section as the multiplication by even minus odd spinors, and for a direct sum is that of one
summand followed by that of the other.  It is an isomorphism for every compact group.  Ranks are
multiplied.  For the circle, which turns the plane, it multiplies characters by `1 - z` at the
origin.

The push-forward along a composite of zero sections is the composite of the push-forwards, and
isotopic tubes give the same one.  From a pole of the sphere, which the circle turns, a
representation goes to a class with its character times `1 - z` at this pole and with none at the
other, whatever the tube.
-/

noncomputable section

open Topology

namespace KTheory.ThomHomomorphismTests

open CompactOperatorBundle

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V]
  {q : V → ℝ} {X Y H P : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  (τ : CompactOperatorBundle G X H P)

/-- The value at `x` is the exterior product of `x` with the Thom class, and no other class is. -/
theorem thomHom_eq_iff (f : EquivariantMap G Y X) (S : SpinorModule G V q)
    (x : (τ.pullback f).twistedK) (z : (τ.pullback (compFst (V := V) f)).twistedK) :
    τ.thomHom f S x = z ↔ τ.IsThomImage f S x.1 z.1 :=
  TwistedMapsSanity.exteriorProduct_eq_iff _ _ x S.compactThomClass z

/-- **Restriction to the zero section** after the Thom homomorphism is the multiplication by even
minus odd spinors. -/
theorem slicePull_thomHom [T2Space V] (f : EquivariantMap G Y X) (S : SpinorModule G V q)
    (x : (τ.pullback f).twistedK) :
    τ.slicePull f (ThomClassTests.smul_zero_of_spinors S) (τ.thomHom f S x).1 =
      repAct (ThomClassTests.evenMinusOdd S) x.1 :=
  ThomClassTests.slicePull_thomImage ((thomHom_eq_iff τ f S x _).1 rfl)

section products

variable {W : Type*} [TopologicalSpace W] [T2Space W] [MulAction G W] [ContinuousSMul G W]
  [T2Space V] [T2Space Y]

/-- **The product law** `Thom(x · y) = x · Thom(y)`, for an untwisted class `y`. -/
theorem thomHom_exteriorProduct (f : EquivariantMap G Y X) (S : SpinorModule G V q)
    (x : (τ.pullback f).twistedK) (y : (trivialTwisting G W ℂ).twistedK) :
    τ.twistedPushOpen (compFst (V := V) (compFst (V := W) f)) (compFst (V := W × V) f)
        (EquivariantMap.prodAssoc G Y W V) (fun _ => rfl)
        EquivariantMap.isHomeomorph_prodAssoc.isOpenEmbedding
        (τ.thomHom (compFst (V := W) f) S
          ((τ.scalarPairing f).exteriorProduct IsHomeomorph.id x y)) =
      (τ.scalarPairing f).exteriorProduct IsHomeomorph.id x
        ((trivialPairing G W V).exteriorProduct IsHomeomorph.id y S.compactThomClass) := by
  have h := τ.isProduct_scalarPairing_assoc f
    ((TwistedMapsSanity.exteriorProduct_eq_iff (trivialPairing G W V) IsHomeomorph.id y
      S.compactThomClass _).1 rfl)
    ((TwistedMapsSanity.exteriorProduct_eq_iff (τ.scalarPairing f) IsHomeomorph.id x y _).1 rfl)
    ((thomHom_eq_iff τ (compFst (V := W) f) S _ _).1 rfl)
  refine Eq.symm ((TwistedMapsSanity.exteriorProduct_eq_iff (τ.scalarPairing f) IsHomeomorph.id x _
    _).2 ?_)
  exact h

/-- **Transitivity.**  The Thom homomorphism of a direct sum is that of one summand followed by that
of the other. -/
theorem thomHom_prod [LocallyCompactSpace V] [AddCommGroup W] [Module ℝ W] [LocallyCompactSpace W]
    {r : W → ℝ} (f : EquivariantMap G Y X) (S : SpinorModule G V q) (T : SpinorModule G W r)
    (x : (τ.pullback f).twistedK) :
    τ.twistedPushOpen (compFst (V := W) (compFst (V := V) f)) (compFst (V := V × W) f)
        (EquivariantMap.prodAssoc G Y V W) (fun _ => rfl)
        EquivariantMap.isHomeomorph_prodAssoc.isOpenEmbedding
        (τ.thomHom (compFst (V := V) f) T (τ.thomHom f S x)) = τ.thomHom f (S.prod T) x := by
  have h := τ.isProduct_scalarPairing_assoc f (S.isProduct_thomClass T)
    ((thomHom_eq_iff τ f S x _).1 rfl)
    ((thomHom_eq_iff τ (compFst (V := V) f) T (τ.thomHom f S x) _).1 rfl)
  refine Eq.symm ((thomHom_eq_iff τ f (S.prod T) x _).2 ?_)
  exact h

end products

variable {Z H' Q : Type*} [TopologicalSpace Z] [T2Space Z] [MulAction G Z] [ContinuousSMul G Z]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H'] [Nontrivial H']
  [TopologicalSpace Q] [MulAction G Q] {σ : CompactOperatorBundle G Y H' Q}

/-- The push-forward of `x` is the extension by zero of the exterior product of `x` with the Thom
class. -/
theorem tubularPushforward_eq_iff (b : EquivariantMap G Z X) (j : EquivariantMap G (Y × V) Z)
    (hj : IsOpenEmbedding j.1)
    (κ : Pairing σ (trivialTwisting G V ℂ)
      (τ.pullback (⟨b.1.comp j.1, fun g y => (congrArg b.1 (j.2 g y)).trans (b.2 g (j.1 y))⟩ :
        EquivariantMap G (Y × V) X))
      (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap G (Y × V) (Y × V)))
    (S : SpinorModule G V q) (x : σ.twistedK) (z : (τ.pullback b).twistedK) :
    τ.tubularPushforward b j hj κ S x = z ↔
      ∃ w, κ.IsProduct x.1 S.thomClass w ∧ τ.pushOpen _ b j (fun _ => rfl) hj w = z.1 := by
  have h :=
    (TwistedMapsSanity.exteriorProduct_eq_iff κ IsHomeomorph.id x S.compactThomClass _).1 rfl
  refine ⟨fun e => ⟨_, h, congrArg Subtype.val e⟩, fun ⟨w, hw, e⟩ => Subtype.ext (.trans ?_ e)⟩
  rw [hw.unique h]
  rfl

/-- The push-forward for an identification `κ` of the twistings is the one class that is a
push-forward in the sense of `IsTubularPushforward`. -/
theorem isTubularPushforward_iff (b : EquivariantMap G Z X) (j : EquivariantMap G (Y × V) Z)
    (hj : IsOpenEmbedding j.1)
    (κ : Pairing σ (trivialTwisting G V ℂ)
      (τ.pullback (⟨b.1.comp j.1, fun g y => (congrArg b.1 (j.2 g y)).trans (b.2 g (j.1 y))⟩ :
        EquivariantMap G (Y × V) X))
      (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap G (Y × V) (Y × V)))
    (S : SpinorModule G V q) (x : σ.twistedK) (z : (τ.pullback b).twistedK) :
    τ.IsTubularPushforward b j hj κ S x.1 z.1 ↔ τ.tubularPushforward b j hj κ S x = z :=
  (tubularPushforward_eq_iff τ b j hj κ S x z).symm

/-- The push-forward along the identity of `Y × V` is the Thom homomorphism. -/
theorem tubularPushforward_id [T2Space Y] [T2Space V] (f : EquivariantMap G Y X)
    (S : SpinorModule G V q) (x : (τ.pullback f).twistedK) :
    τ.tubularPushforward (compFst f) ⟨ContinuousMap.id _, fun _ _ => rfl⟩ IsOpenEmbedding.id
      (τ.scalarPairing f) S x = τ.thomHom f S x := by
  refine (tubularPushforward_eq_iff τ _ _ _ _ S x _).2
    ⟨_, (thomHom_eq_iff τ f S x _).1 rfl, ?_⟩
  exact TwistedPairingSanity.pushOpen_id τ _ _

/-- **Restriction to the zero section** after the push-forward along the identity of `Y × V` is the
multiplication by even minus odd spinors. -/
theorem slicePull_tubularPushforward [T2Space Y] [T2Space V] (f : EquivariantMap G Y X)
    (S : SpinorModule G V q) (x : (τ.pullback f).twistedK) :
    τ.slicePull f (ThomClassTests.smul_zero_of_spinors S)
        (τ.tubularPushforward (compFst f) ⟨ContinuousMap.id _, fun _ _ => rfl⟩ IsOpenEmbedding.id
          (τ.scalarPairing f) S x).1 =
      repAct (ThomClassTests.evenMinusOdd S) x.1 := by
  rw [tubularPushforward_id, slicePull_thomHom]

section composite

variable {X' Z' W H₂ P' : Type*} [TopologicalSpace X'] [MulAction G X'] [ContinuousSMul G X']
  [TopologicalSpace Z'] [T2Space Z'] [MulAction G Z'] [ContinuousSMul G Z']
  [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [T2Space W] [LocallyCompactSpace W]
  [MulAction G W] [ContinuousSMul G W] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  [CompleteSpace H₂] [Nontrivial H₂] [TopologicalSpace P'] [MulAction G P'] {r : W → ℝ}

/-- **Functoriality.**  The push-forward along the composite of two zero sections, with the tube and
the identification of the twistings that the two tubes give, is the composite of the
push-forwards. -/
theorem tubularPushforward_comp [T2Space V] [LocallyCompactSpace V]
    (τ' : CompactOperatorBundle G X' H₂ P') (b : EquivariantMap G Z X) (b' : EquivariantMap G Z' X')
    (j : EquivariantMap G (Y × V) Z) (hj : IsOpenEmbedding j.1) (k : EquivariantMap G (Z × W) Z')
    (hk : IsOpenEmbedding k.1)
    (μ : Pairing σ (trivialTwisting G V ℂ) (τ.pullback (b.compMap j))
      (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap G (Y × V) (Y × V)))
    (κ : Pairing (τ.pullback b) (trivialTwisting G W ℂ) (τ'.pullback (b'.compMap k))
      (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap G (Z × W) (Z × W)))
    (S : SpinorModule G V q) (T : SpinorModule G W r) (x : σ.twistedK) :
    τ'.tubularPushforward b' (j.compTube k) (EquivariantMap.isOpenEmbedding_compTube hj hk)
        (μ.compTube κ) (S.prod T) x =
      τ'.tubularPushforward b' k hk κ T (τ.tubularPushforward b j hj μ S x) :=
  (tubularPushforward_tubularPushforward hj hk μ κ S T x).symm

end composite

/-- **Change of the tube.**  Along an isotopy of tubes, with identifications of the twistings that
vary continuously, the push-forward stays the same. -/
theorem tubularPushforward_eq_of_isotopy [T2Space Y] [T2Space V] {Q : Type*} [TopologicalSpace Q]
    [MulAction G Q] {σ : CompactOperatorBundle G Y H Q} (b : EquivariantMap G Z X)
    (j : unitInterval → EquivariantMap G (Y × V) Z) (hj : ∀ t, IsOpenEmbedding (j t).1)
    (hJ : IsOpenEmbedding fun y : (Y × V) × unitInterval => ((j y.2).1 y.1, y.2))
    (κ : ∀ t, Pairing σ (trivialTwisting G V ℂ) (τ.pullback (b.compMap (j t)))
      (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap G (Y × V) (Y × V)))
    (hκ : ∀ s t, (κ s).tensor = (κ t).tensor)
    (hκc : Continuous fun p : (Q × (trivialProjectiveRep G ℂ).Frames V) × unitInterval =>
      ((κ p.2).frame p.1.1 p.1.2).1.2)
    (S : SpinorModule G V q) (x : σ.twistedK) :
    τ.tubularPushforward b (j 0) (hj 0) (κ 0) S x = τ.tubularPushforward b (j 1) (hj 1) (κ 1) S x :=
  CompactOperatorBundle.tubularPushforward_eq_of_isotopy hj hJ κ hκ hκc S x 0 1

/-- **The Thom isomorphism** for every compact group, every twisting and every Hausdorff space. -/
theorem thomHom_bijective [T2Space Y] (f : EquivariantMap G Y X) (S : SpinorModule G V q) :
    Function.Bijective (τ.thomHom f S) :=
  τ.thomHom_bijective f S

section rank

universe u v

variable {G : Type u} {V X Y P : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [MulAction G V]
  [ContinuousSMul G V] {q : V → ℝ} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] [TopologicalSpace P] [MulAction G P]
  (τ : CompactOperatorBundle G X ℂ P)

/-- The rank of the image at `(y, v)` is the product of the rank of the class at `y` and of that of
the Thom class at `v`. -/
theorem rankAt_thomHom (f : EquivariantMap G Y X) (S : SpinorModule G V q)
    (x : (τ.pullback f).twistedK) (p : τ.PullbackFrames f) (v : V) :
    (τ.pullback (compFst f)).rankAt ⟨((p.1.1, v), p.1.2), p.2⟩ (τ.thomHom f S x).1 =
      (τ.pullback f).rankAt p x.1 * (trivialTwisting G V ℂ).rankAt (v, Frame.one) S.thomClass := by
  have h := (TwistedMapsSanity.exteriorProduct_eq_iff (τ.scalarPairing f) IsHomeomorph.id x
    S.compactThomClass _).1 rfl
  exact h.rankAt_eq p (v, Frame.one)

variable {Z Q : Type v} [TopologicalSpace Z] [T2Space Z] [MulAction G Z] [ContinuousSMul G Z]
  [TopologicalSpace Q] [MulAction G Q] {σ : CompactOperatorBundle G Y ℂ Q}

/-- The rank of a push-forward in the tubular neighbourhood is the product of the rank of the class
and of that of the Thom class. -/
theorem rankAt_tubularPushforward (b : EquivariantMap G Z X) (j : EquivariantMap G (Y × V) Z)
    (hj : IsOpenEmbedding j.1)
    (κ : Pairing σ (trivialTwisting G V ℂ)
      (τ.pullback (⟨b.1.comp j.1, fun g y => (congrArg b.1 (j.2 g y)).trans (b.2 g (j.1 y))⟩ :
        EquivariantMap G (Y × V) X))
      (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap G (Y × V) (Y × V)))
    (S : SpinorModule G V q) (x : σ.twistedK) (p : Q) (r : (trivialProjectiveRep G ℂ).Frames V) :
    (τ.pullback b).rankAt ⟨(j.1 (κ.frame p r).1.1, (κ.frame p r).1.2), (κ.frame p r).2⟩
        (τ.tubularPushforward b j hj κ S x).1 =
      σ.rankAt p x.1 * (trivialTwisting G V ℂ).rankAt r S.thomClass := by
  have h :=
    (TwistedMapsSanity.exteriorProduct_eq_iff κ IsHomeomorph.id x S.compactThomClass _).1 rfl
  exact (rankAt_pushOpen τ _ b j (fun _ => rfl) hj _ (κ.frame p r)).trans (h.rankAt_eq p r)

end rank

section pole

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction
  MulAction.toSemigroupAction SemigroupAction.toSMul

/-- No twisting of a point. -/
abbrev pointTwisting := trivialTwisting Circle PUnit.{1} ℂ

/-- The map of the sphere to a point. -/
def toPoint : EquivariantMap Circle turnedSphere PUnit.{1} :=
  ⟨ContinuousMap.const _ ⟨⟩, fun _ _ => rfl⟩

/-- A tube of the north pole: the stereographic projection, scaled by `c`. -/
def poleTube (c : ℝ) : EquivariantMap Circle (PUnit.{1} × ℂ) turnedSphere :=
  ⟨⟨fun v => stereographic.1 (c • v.2), stereographic.1.continuous.comp (by fun_prop)⟩,
    fun g v => (congrArg stereographic.1 (smul_comm c g v.2)).trans (stereographic.2 g (c • v.2))⟩

/-- It is an open embedding. -/
theorem isOpenEmbedding_poleTube {c : ℝ} (hc : c ≠ 0) : IsOpenEmbedding (poleTube c).1 :=
  (isOpenEmbedding_stereographic.comp (Homeomorph.smulOfNeZero c hc).isOpenEmbedding).comp
    (Homeomorph.uniqueProd PUnit.{1} ℂ).isOpenEmbedding

/-- **Example.** The push-forward from the north pole of the sphere, which the circle turns. -/
def polePush (c : ℝ) (hc : c ≠ 0) :
    pointTwisting.twistedK →+ (pointTwisting.pullback toPoint).twistedK :=
  pointTwisting.tubularPushforward toPoint (poleTube c) (isOpenEmbedding_poleTube hc)
    (ThomClassTests.untwistedPairing toPoint (poleTube c)) ThomClassTests.circleSpinors

/-- The poles of the sphere. -/
def pole (north : Bool) : turnedSphere :=
  ⟨(0, .mk (if north then 1 else -1)), by
    show Complex.normSq 0 + (if north then 1 else -1 : ℝ) ^ 2 = 1
    cases north <;> simp⟩

/-- The frame over a pole. -/
def poleFrame (north : Bool) : pointTwisting.PullbackFrames toPoint :=
  ⟨(pole north, (⟨⟩, Frame.one)), rfl⟩

/-- The circle fixes the frames over the poles. -/
theorem smul_poleFrame (g : Circle) (north : Bool) : g • poleFrame north = poleFrame north := by
  have := subsingleton_frame_complex
  exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext (smul_zero g) rfl))
    (Prod.ext rfl (Subsingleton.elim _ _)))

/-- The frame of the point. -/
def pointFrame : (trivialProjectiveRep Circle ℂ).Frames PUnit.{1} :=
  (⟨⟩, Frame.one)

/-- The circle fixes the frame of the point. -/
theorem smul_pointFrame (g : Circle) : g • pointFrame = pointFrame := by
  have := subsingleton_frame_complex
  exact Prod.ext rfl (Subsingleton.elim _ _)

/-- The circle fixes the frame of the point, pulled back to itself. -/
theorem smul_pullbackFrame (g : Circle) :
    g • ThomClassTests.pointFrame Circle = ThomClassTests.pointFrame Circle := by
  have := subsingleton_frame_complex
  exact Subtype.ext (Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _)))

/-- The circle fixes the frame over the origin of the plane. -/
theorem smul_originFrame (g : Circle) :
    g • ThomClassTests.originFrame Circle ℂ = ThomClassTests.originFrame Circle ℂ := by
  have := subsingleton_frame_complex
  exact Prod.ext (smul_zero g) (Subsingleton.elim _ _)

/-- **Example.** The circle turns the plane.  At the origin the Thom homomorphism of the point
multiplies the character of a representation by `1 - z`. -/
theorem characterAt_thomHom_circle (x : (ThomClassTests.pointTwisting Circle).twistedK)
    (g : Circle) :
    characterAt (g := g) (p := (pointTwisting.scalarPairing (ThomClassTests.pointId Circle)).frame
        (ThomClassTests.pointFrame Circle) (ThomClassTests.originFrame Circle ℂ))
        (by rw [← Pairing.frame_smul, smul_pullbackFrame, smul_originFrame])
        (pointTwisting.thomHom (ThomClassTests.pointId Circle) ThomClassTests.circleSpinors x).1 =
      (1 - g) * characterAt (smul_pullbackFrame g) x.1 := by
  have h := (thomHom_eq_iff pointTwisting (ThomClassTests.pointId Circle)
    ThomClassTests.circleSpinors x _).1 rfl
  refine (h.characterAt_eq _ (smul_pullbackFrame g) (smul_originFrame g)).trans ?_
  rw [SpinorModule.characterAt_thomClass _ rfl, mul_comm]
  refine congrArg (· * characterAt (smul_pullbackFrame g) x.1) ?_
  show ∑ i : Fin 2, _ = _
  rw [Fin.sum_univ_two]
  show (1 : ℂ) + -(g : ℂ) = _
  ring

/-- **The characters of the push-forward from a pole**: at this pole a representation is multiplied
by `1 - z`, and at the other pole there is nothing. -/
theorem characterAt_polePush {c : ℝ} (hc : c ≠ 0) (x : pointTwisting.twistedK) (g : Circle) :
    characterAt (smul_poleFrame g true) (polePush c hc x).1 =
        (1 - g) * characterAt (smul_pointFrame g) x.1 ∧
      characterAt (smul_poleFrame g false) (polePush c hc x).1 = 0 := by
  have := subsingleton_frame_complex
  constructor
  · refine (characterAt_tubularPushforward (isOpenEmbedding_poleTube hc)
      (ThomClassTests.untwistedPairing toPoint (poleTube c)) ThomClassTests.circleSpinors x
      (smul_pointFrame g) (smul_originFrame g) (smul_poleFrame g true) ?_).trans ?_
    · refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) rfl)
      · show (2 / (1 + Complex.normSq (c • 0)) : ℝ) • c • (0 : ℂ) = 0
        rw [smul_zero, smul_zero]
      · show (1 - Complex.normSq (c • 0)) / (1 + Complex.normSq (c • 0)) = 1
        rw [smul_zero, map_zero, sub_zero, add_zero, div_one]
    · rw [SpinorModule.characterAt_thomClass _ rfl, mul_comm]
      refine congrArg (· * characterAt (smul_pointFrame g) x.1) ?_
      show ∑ i : Fin 2, _ = _
      rw [Fin.sum_univ_two]
      show (1 : ℂ) + -(g : ℂ) = _
      ring
  · refine characterAt_tubularPushforward_of_notMem (isOpenEmbedding_poleTube hc)
      (ThomClassTests.untwistedPairing toPoint (poleTube c)) ThomClassTests.circleSpinors x
      (smul_poleFrame g false) ?_
    rintro ⟨v, hv⟩
    have h : (1 - Complex.normSq (c • v.2)) / (1 + Complex.normSq (c • v.2)) = -1 :=
      congrArg (fun p : turnedSphere => p.1.2.out) hv
    have hp : 0 < 1 + Complex.normSq (c • v.2) := by linarith [Complex.normSq_nonneg (c • v.2)]
    rw [div_eq_iff hp.ne'] at h
    linarith

/-- **The push-forward from a pole does not depend on the tube**: the scale of the projection may
change. -/
theorem polePush_eq_polePush {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c') (x : pointTwisting.twistedK) :
    polePush c hc.ne' x = polePush c' hc'.ne' x := by
  have : PreconnectedSpace (Set.uIcc c c') := Subtype.preconnectedSpace isPreconnected_uIcc
  have : CompactSpace (Set.uIcc c c') := isCompact_iff_compactSpace.1 isCompact_uIcc
  have h0 : ∀ t : Set.uIcc c c', (t : ℝ) ≠ 0 := fun t => ((lt_min hc hc').trans_le t.2.1).ne'
  have hi : Continuous fun t : Set.uIcc c c' => (t : ℝ)⁻¹ := continuous_subtype_val.inv₀ h0
  let e : (PUnit.{1} × ℂ) × Set.uIcc c c' ≃ₜ ℂ × Set.uIcc c c' :=
    { toFun := fun y => ((y.2 : ℝ) • y.1.2, y.2)
      invFun := fun y => ((⟨⟩, (y.2 : ℝ)⁻¹ • y.1), y.2)
      left_inv := fun y => Prod.ext (Prod.ext rfl (inv_smul_smul₀ (h0 y.2) y.1.2)) rfl
      right_inv := fun y => Prod.ext (smul_inv_smul₀ (h0 y.2) y.1) rfl
      continuous_toFun := by fun_prop
      continuous_invFun := (continuous_const.prodMk
        ((hi.comp continuous_snd).smul continuous_fst)).prodMk continuous_snd }
  have hJ := (isOpenEmbedding_stereographic.prodMap (.id (X := Set.uIcc c c'))).comp
    e.isOpenEmbedding
  exact CompactOperatorBundle.tubularPushforward_eq_of_isotopy
    (j := fun t : Set.uIcc c c' => poleTube t) (fun t => isOpenEmbedding_poleTube (h0 t)) hJ
    (fun t => ThomClassTests.untwistedPairing toPoint (poleTube t)) (fun _ _ => rfl)
    (continuous_const.prodMk (continuous_snd.comp (continuous_fst.comp continuous_fst)))
    ThomClassTests.circleSpinors x ⟨c, Set.left_mem_uIcc⟩ ⟨c', Set.right_mem_uIcc⟩

end pole

end KTheory.ThomHomomorphismTests

end
