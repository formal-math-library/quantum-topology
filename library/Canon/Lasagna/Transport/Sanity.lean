/-
Tests for the unit ball and for images of balls and surfaces.
-/
import Canon.Lasagna.Transport
import Canon.Lemmas.FoamCategories.CarriedDisc
import Canon.Lemmas.FoamCategories.SurfaceBoundary
import Canon.Lemmas.Lasagna.EmptyFilling
import Canon.Lemmas.Lasagna.FlatDisc
import Canon.Lemmas.Lasagna.UnitBall.BallCongr
import Canon.Manifold.Models.ClosedBallOrientation

/-!
# Tests for carrying fillings between manifolds

* The closed ball with its standard orientation is the unit ball; with the other one it is not.
* A unit ball is homeomorphic to the closed ball of `ℝ⁴`, so connected, its inclusion
  reaches every point and determines its orientation, and the distance from the centre has a smooth
  square.
* A translation carries a small ball to the translated ball; the identity carries balls only to
  balls with the same points and centres, and a surface with points to one with points.
* Only the values of the parametrisations on the closed unit ball count.
* The identity keeps positive bases and framing; a disc is not carried to the reversed disc.
* An image under a diffeomorphism of a manifold is carried to it in the sense of isotopies.
* An affine map moves base points by the map and vectors by its linear part.
* The map `flip` carries the flat disc to the disc with the same points, the other orientation
  and the field `e₃`; in particular it does not carry the disc to itself.
* Under an orientation-preserving diffeomorphism every pair of balls and surface has an image, it
  is unique, images compose and can be undone, and crossings and boundary points go along.
* A constant map carries no surface with points to a surface.
-/

noncomputable section

namespace Lasagna

open scoped Manifold ContDiff
open Metric

/-- **Example.**  The closed ball with its standard orientation and inclusion is the unit ball. -/
theorem isUnitBall_closedBall :
    IsUnitBall (Manifold.ClosedBall.orientation 4)
      (Manifold.ClosedBall.val : Manifold.ClosedBall 4 → EuclideanSpace ℝ (Fin 4)) := by
  refine ⟨inferInstance, Manifold.ClosedBall.contMDiff_val, fun x y h => Manifold.ClosedBall.ext h,
    ?_, Manifold.ClosedBall.preserves_val⟩
  exact Subtype.range_coe

/-- **Non-example.**  The closed ball with the opposite orientation is not the unit ball. -/
theorem not_isUnitBall_neg_closedBall :
    ¬ IsUnitBall (-Manifold.ClosedBall.orientation 4)
      (Manifold.ClosedBall.val : Manifold.ClosedBall 4 → EuclideanSpace ℝ (Fin 4)) := fun h => by
  have e := Manifold.ClosedBall.eq_orientation_of_preserves_val h.2.2.2.2
  have x : Manifold.ClosedBall 4 := Manifold.ClosedBall.mk 0 (by simp)
  exact Module.Ray.ne_neg_self _
    (congrArg (fun o : Manifold.Orientation (𝓡∂ 4) (Manifold.ClosedBall 4) => o.toFun x) e).symm

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W]

/-- A unit ball is homeomorphic to the closed ball of `ℝ⁴`. -/
theorem IsUnitBall.nonempty_homeomorph {o : Manifold.Orientation I W}
    {j : W → EuclideanSpace ℝ (Fin 4)} (h : IsUnitBall o j) :
    Nonempty (W ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  obtain ⟨hc, hs, hi, hr, -⟩ := h
  let e : W ≃ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    (Equiv.ofInjective j hi).trans (Equiv.setCongr hr)
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := e) (hs.continuous.subtype_mk _)⟩

/-- Points outside the closed unit ball are not reached by the inclusion of a unit ball. -/
theorem IsUnitBall.norm_le {o : Manifold.Orientation I W} {j : W → EuclideanSpace ℝ (Fin 4)}
    (h : IsUnitBall o j) (x : W) : ‖j x‖ ≤ 1 :=
  mem_closedBall_zero_iff.1 (h.2.2.2.1 ▸ Set.mem_range_self x)

/-- The squared distance from the centre is a smooth function on a unit ball. -/
theorem IsUnitBall.contMDiff_norm_sq {o : Manifold.Orientation I W}
    {j : W → EuclideanSpace ℝ (Fin 4)} (h : IsUnitBall o j) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x => ‖j x‖ ^ 2 :=
  (contDiff_norm_sq ℝ).contMDiff.comp h.2.1

variable [T2Space W] {ι ι' : Type}

/-- An image under a map of one manifold, the input spheres not being reparametrised, is carried
to it in the sense of isotopies. -/
theorem IsImageUnder.isCarriedTo {o : Manifold.Orientation I W} {f : W → W} {b b' : ι → Ball o}
    {S S' : Surface I W} (h : IsImageUnder f b S b' S') (L : ι → SphereLink)
    (hp : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3)
      (Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞)) :
    IsCarriedTo f (Equiv.refl ι) (fun _ => Diffeomorph.refl (𝓡 3) _ ∞) b L S b' L S' := by
  refine ⟨h.2.1, h.2.2.1, h.2.2.2, fun i => ?_, fun i p => ?_, fun i => hp, fun i => ?_⟩
  · rw [Ball.image, Ball.image, Set.image_image]
    exact Set.image_congr fun p hp' => (h.1 i p hp').symm
  · exact (h.1 i p (sphere_subset_closedBall p.2)).symm
  · change tangentMap _ _ id '' _ = _ ∧ tangentMap _ _ id '' _ = _
    rw [tangentMap_id, Set.image_id, Set.image_id]
    exact ⟨rfl, rfl⟩

/-- The identity carries balls and a surface to themselves. -/
theorem isImageUnder_id {o : Manifold.Orientation I W} (b : ι → Ball o) (S : Surface I W) :
    IsImageUnder id b S b S :=
  ⟨fun _ _ _ => rfl, Set.image_id _, by rw [tangentMap_id]; simp, by rw [tangentMap_id, Set.image_id]⟩

end

/-- The inclusion of a unit ball reaches every point of norm at most one. -/
theorem isUnitBall_mem_range : ∀ (W : Type) [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
    (o : Manifold.Orientation (𝓡∂ 4) W) (j : W → EuclideanSpace ℝ (Fin 4)),
    IsUnitBall o j → ∀ y, ‖y‖ ≤ 1 → y ∈ Set.range j :=
  fun W _ _ _ o j h y hy => h.2.2.2.1.symm ▸ mem_closedBall_zero_iff.2 hy

/-- A unit ball is connected. -/
theorem isUnitBall_preconnectedSpace : ∀ (H : Type) [TopologicalSpace H]
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H) (W : Type) [TopologicalSpace W]
    [ChartedSpace H W] [IsManifold I ∞ W] (o : Manifold.Orientation I W)
    (j : W → EuclideanSpace ℝ (Fin 4)), IsUnitBall o j → PreconnectedSpace W :=
  fun H _ I W _ _ _ o j h => by
  obtain ⟨e⟩ := h.nonempty_homeomorph
  have : PreconnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
  exact e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous

/-- The orientation of a unit ball is determined by its inclusion. -/
theorem isUnitBall_orientation_unique : ∀ (H : Type) [TopologicalSpace H]
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H) (W : Type) [TopologicalSpace W]
    [ChartedSpace H W] [IsManifold I ∞ W] (o o' : Manifold.Orientation I W)
    (j : W → EuclideanSpace ℝ (Fin 4)), IsUnitBall o j → IsUnitBall o' j → o.toFun = o'.toFun :=
  fun H _ I W _ _ _ o o' j h h' => funext fun x => by
  obtain ⟨A, hA, ho⟩ := h.2.2.2.2 x
  obtain ⟨B, hB, ho'⟩ := h'.2.2.2.2 x
  obtain rfl : A = B := LinearEquiv.ext fun v => (hA v).trans (hB v).symm
  exact (_root_.Orientation.map _ A).injective ((_root_.Orientation.reindex ℝ _ _).injective
    (ho.trans ho'.symm))

/-- **Example.**  The translation by `a` carries the ball of radius `r` about `c` to that about
`a + c`. -/
theorem isImageUnder_translation (a c : EuclideanSpace ℝ (Fin 4)) (r : ℝ) (hr : 0 < r) :
    IsImageUnder (a + ·) (fun _ : Unit => Ball.affine c r hr) Surface.empty
      (fun _ => Ball.affine (a + c) r hr) Surface.empty :=
  ⟨fun _ p _ => add_assoc a c (r • p), Set.image_empty _, Set.image_empty _, Set.image_empty _⟩

/-- The identity carries a ball only to a ball with the same points. -/
theorem isImageUnder_id_image_eq : ∀ (b b' : Unit → Ball (Manifold.Orientation.euclidean 4))
    (S S' : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4))),
    IsImageUnder id b S b' S' → (b' ()).image = (b ()).image :=
  fun b b' S S' h => Set.image_congr fun p hp => h.1 () p hp

/-- Only the values on the closed unit ball count: balls that agree there have the same images and
are images of the same balls. -/
theorem isImageUnder_congr :
    ∀ (f : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (b b₁ b' b₁' : Unit → Ball (Manifold.Orientation.euclidean 4))
    (S S' : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4))),
    Set.EqOn (b ()).toFun (b₁ ()).toFun (closedBall 0 1) →
    Set.EqOn (b' ()).toFun (b₁' ()).toFun (closedBall 0 1) →
    IsImageUnder f b S b' S' → IsImageUnder f b₁ S b₁' S' :=
  fun f _ _ _ _ _ _ hb hb' h =>
    ⟨fun i p hp => (hb' hp).symm.trans ((h.1 i p hp).trans (congrArg f (hb hp))), h.2⟩

/-- The identity keeps the centres of the balls. -/
theorem isImageUnder_id_centre : ∀ (b b' : Unit → Ball (Manifold.Orientation.euclidean 4))
    (S S' : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4))),
    IsImageUnder id b S b' S' → (b' ()).toFun 0 = (b ()).toFun 0 :=
  fun b b' S S' h => h.1 () 0 (by simp)

/-- Only a surface with points is carried to a surface with points. -/
theorem isImageUnder_carrier_nonempty :
    ∀ (b b' : Fin 0 → Ball (Manifold.Orientation.euclidean 4))
    (S S' : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4))),
    IsImageUnder id b S b' S' → S'.carrier.Nonempty → S.carrier.Nonempty :=
  fun b b' S S' h hn => Set.image_nonempty.1 (h.2.1.symm ▸ hn)


/-- The identity carries a surface only to one with the same positive bases. -/
theorem isImageUnder_id_frames_eq :
    ∀ (b b' : Fin 0 → Ball (Manifold.Orientation.euclidean 4))
    (S S' : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4))),
    IsImageUnder id b S b' S' → S'.frames = S.frames :=
  fun b b' S S' h => by
    refine h.2.2.1.symm.trans ?_
    rw [tangentMap_id, Prod.map_id, Set.image_id]

/-- The identity carries a surface only to one with the same framing. -/
theorem isImageUnder_id_normal_eq :
    ∀ (b b' : Fin 0 → Ball (Manifold.Orientation.euclidean 4))
    (S S' : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4))),
    IsImageUnder id b S b' S' → S'.normal = S.normal :=
  fun b b' S S' h => by rw [← h.2.2.2, tangentMap_id, Set.image_id]

/-- **Non-example.**  The flat disc of the great circle is not the image under the identity of
the same disc, with the same framing, run the other way round. -/
theorem exists_not_isImageUnder_id_reversed :
    ∃ S S' : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4)), S.carrier = Set.range FlatDisc.disc ∧
      S'.carrier = S.carrier ∧ S'.normal = S.normal ∧
      ∀ b b' : Fin 0 → Ball (Manifold.Orientation.euclidean 4), ¬ IsImageUnder id b S b' S' := by
  let S : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4)) :=
    ⟨_, _, _, _, Kirby.UnknotZeroTrace.Disc, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, Kirby.UnknotZeroTrace.Disc.orientation, FlatDisc.disc,
      FlatDisc.discField, FlatDisc.contMDiff_disc, FlatDisc.disc_injective,
      FlatDisc.mfderiv_disc_injective, FlatDisc.contMDiff_discField, fun _ => rfl,
      FlatDisc.discField_ne, rfl, rfl, rfl, rfl⟩
  let S' : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4)) :=
    ⟨_, _, _, _, Kirby.UnknotZeroTrace.Disc, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, -Kirby.UnknotZeroTrace.Disc.orientation, FlatDisc.disc,
      FlatDisc.discField, FlatDisc.contMDiff_disc, FlatDisc.disc_injective,
      FlatDisc.mfderiv_disc_injective, FlatDisc.contMDiff_discField, fun _ => rfl,
      FlatDisc.discField_ne, rfl, rfl, rfl, rfl⟩
  refine ⟨S, S', rfl, rfl, rfl, fun b b' h => ?_⟩
  have e : S'.frames = S.frames := isImageUnder_id_frames_eq b b' S S' h
  obtain ⟨p, hp⟩ : S.frames.Nonempty := by
    change ({p | ∃ s b, _ ∧ p = _} : Set _).Nonempty
    rw [FlatDisc.frames_eq]
    exact ⟨_, 0, !₂[1, 0], !₂[0, 1], by simp, by simp, rfl⟩
  have hp' := e.symm ▸ hp
  obtain ⟨s, bs, hbs, rfl⟩ := hp
  obtain ⟨t, c, hc, heq⟩ := hp'
  simp only [Prod.mk.injEq] at heq
  obtain rfl : s = t := FlatDisc.disc_injective (congrArg Bundle.TotalSpace.proj heq.1)
  have hb : bs = c := by
    ext i : 1
    fin_cases i
    · exact FlatDisc.mfderiv_disc_injective s
        (eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp heq.1).2)
    · exact FlatDisc.mfderiv_disc_injective s
        (eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp heq.2).2)
  have hx := hbs.symm.trans ((congrArg Module.Basis.orientation hb).trans hc)
  change _ = _root_.Orientation.reindex ℝ _ _ (-_) at hx
  rw [_root_.Orientation.reindex_neg] at hx
  exact Module.Ray.ne_neg_self _ hx

section Diffeomorphism

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type u} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {W' : Type u}
  [TopologicalSpace W'] [ChartedSpace H' W'] [IsManifold I' ∞ W'] [T2Space W']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {W'' : Type u} [TopologicalSpace W'']
  [ChartedSpace H'' W''] [IsManifold I'' ∞ W''] [T2Space W'']
  {o : Manifold.Orientation I W} {o' : Manifold.Orientation I' W'}
  {o'' : Manifold.Orientation I'' W''} {ι : Type}

/-- Under an orientation-preserving diffeomorphism balls and a surface have an image. -/
theorem exists_isImageUnder_diffeomorph (f : W ≃ₘ^∞⟮I, I'⟯ W') (hf : o.Preserves o' f)
    (b : ι → Ball o) (S : Surface I W) :
    ∃ (b' : ι → Ball o') (S' : Surface I' W'), IsImageUnder f b S b' S' :=
  ⟨fun i => (b i).push f hf, S.push f, fun _ _ _ => rfl, rfl, rfl, rfl⟩

/-- Two images under one map agree: the balls on the closed unit ball, the surfaces in points,
orientation and framing. -/
theorem IsImageUnder.unique {f : W → W'} {b : ι → Ball o} {S : Surface I W}
    {b₁ b₂ : ι → Ball o'} {S₁ S₂ : Surface I' W'} (h₁ : IsImageUnder f b S b₁ S₁)
    (h₂ : IsImageUnder f b S b₂ S₂) :
    (∀ i, Set.EqOn (b₁ i).toFun (b₂ i).toFun (closedBall 0 1)) ∧
      S₁.carrier = S₂.carrier ∧ S₁.frames = S₂.frames ∧ S₁.normal = S₂.normal :=
  ⟨fun i p hp => (h₁.1 i p hp).trans (h₂.1 i p hp).symm, h₁.2.1.symm.trans h₂.2.1,
    h₁.2.2.1.symm.trans h₂.2.2.1, h₁.2.2.2.symm.trans h₂.2.2.2⟩

omit [T2Space W] [T2Space W'] [T2Space W''] [IsManifold I ∞ W] [IsManifold I' ∞ W']
  [IsManifold I'' ∞ W''] in
/-- The chain rule, on tangent bundles. -/
theorem tangentMap_comp_diffeomorph (f : W ≃ₘ^∞⟮I, I'⟯ W') (g : W' ≃ₘ^∞⟮I', I''⟯ W'') :
    tangentMap I I'' (g ∘ f) = tangentMap I' I'' g ∘ tangentMap I I' f :=
  funext fun v => tangentMap_comp_at v (g.mdifferentiable (by simp) _)
    (f.mdifferentiable (by simp) _)

/-- Images compose. -/
theorem IsImageUnder.comp {f : W ≃ₘ^∞⟮I, I'⟯ W'} {g : W' ≃ₘ^∞⟮I', I''⟯ W''} {b : ι → Ball o}
    {S : Surface I W} {b' : ι → Ball o'} {S' : Surface I' W'} {b'' : ι → Ball o''}
    {S'' : Surface I'' W''} (h : IsImageUnder f b S b' S') (h' : IsImageUnder g b' S' b'' S'') :
    IsImageUnder (g ∘ f) b S b'' S'' := by
  refine ⟨fun i p hp => (h'.1 i p hp).trans (congrArg g (h.1 i p hp)), ?_, ?_, ?_⟩
  · rw [Set.image_comp, h.2.1, h'.2.1]
  · rw [tangentMap_comp_diffeomorph, ← Prod.map_comp_map, Set.image_comp, h.2.2.1, h'.2.2.1]
  · rw [tangentMap_comp_diffeomorph, Set.image_comp, h.2.2.2, h'.2.2.2]

/-- The inverse diffeomorphism carries the image back. -/
theorem IsImageUnder.symm {f : W ≃ₘ^∞⟮I, I'⟯ W'} {b : ι → Ball o} {S : Surface I W}
    {b' : ι → Ball o'} {S' : Surface I' W'} (h : IsImageUnder f b S b' S') :
    IsImageUnder f.symm b' S' b S := by
  refine ⟨fun i p hp => ?_, ?_, ?_, ?_⟩
  · rw [h.1 i p hp, f.symm_apply_apply]
  · rw [← h.2.1, Set.image_image]
    simp
  · rw [← h.2.2.1, Set.image_image]
    simp [Prod.map, tangentMap_symm_tangentMap]
  · rw [← h.2.2.2, Set.image_image]
    simp [tangentMap_symm_tangentMap]

/-- A surface which crosses the sphere of a ball in a link goes to a surface which crosses the
sphere of the image ball in the same link, with the same orientation and framing. -/
theorem IsImageUnder.crosses {f : W ≃ₘ^∞⟮I, I'⟯ W'} (hf : o.Preserves o' f) {b : ι → Ball o}
    {S : Surface I W} {b' : ι → Ball o'} {S' : Surface I' W'} (h : IsImageUnder f b S b' S')
    {i : ι} {K : SphereLink} (hK : S.Crosses (b i) K) : S'.Crosses (b' i) K := by
  have hfun : Set.EqOn (b' i).toFun ((b i).push f hf).toFun (closedBall 0 1) :=
    fun p hp => h.1 i p hp
  have hs : (b' i).sphereMap = ((b i).push f hf).sphereMap :=
    funext fun p => hfun (sphere_subset_closedBall p.2)
  obtain ⟨h1, h2, h3⟩ := Surface.Crosses.push f hf hK
  rw [← hs] at h1 h3
  refine ⟨h.2.1 ▸ h1, fun v hv => ?_, h.2.2.2 ▸ h3⟩
  obtain ⟨a, ha, hm⟩ := h2 v hv
  refine ⟨a, ha, ?_⟩
  have e := tangentMap_eq_of_eqOn_closedBall hfun
    (v := ⟨(v.proj : EuclideanSpace ℝ (Fin 4)), a⟩) (sphere_subset_closedBall v.proj.2)
    ((b' i).mdifferentiableAt_toFun (sphere_subset_closedBall v.proj.2))
    (((b i).push f hf).mdifferentiableAt_toFun (sphere_subset_closedBall v.proj.2))
  rw [← hs] at hm
  rw [← h.2.2.1]
  exact (congrArg (fun x => (x, tangentMap (𝓡 3) I' (b' i).sphereMap v)) e) ▸ hm

end Diffeomorphism

section Linear

open FlatDisc FoamCat.CarriedDisc

variable {ι : Type}

/-- The image of a surface under a linear map: base points and vectors are moved by the map. -/
theorem isImageUnder_linear : ∀ (L : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (b b' : Unit → Ball (Manifold.Orientation.euclidean 4))
    (S S' : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4))), IsImageUnder L b S b' S' →
    S'.normal = (fun v : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)) =>
      (⟨L v.proj, L v.2⟩ : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)))) '' S.normal :=
  fun L b b' S S' h => h.2.2.2.symm.trans
    (congrArg (· '' S.normal) (funext fun v =>
      tangentMap_linear (L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) v))

/-- **Example.**  The map `flip` carries the flat disc with the field `e₂` to a surface with the
same points, the other orientation and the field `e₃`, and the unit ball to the unit ball
parametrised by `flip`. -/
theorem exists_isImageUnder_flip :
    ∃ (b b' : Unit → Ball (Manifold.Orientation.euclidean 4))
      (S S' : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4))),
      IsImageUnder FoamCat.CarriedDisc.flip b S b' S' ∧ S.carrier.Nonempty ∧
      S.frames = discFrames ∧ S.normal = Set.range discField ∧ S'.carrier = S.carrier ∧
      S'.frames = Prod.swap '' discFrames ∧
      S'.normal = Set.range fun s =>
        (⟨FoamCat.CarriedDisc.flip (disc s), EuclideanSpace.single (3 : Fin 4) (1 : ℝ)⟩ :
          TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) :=
  ⟨fun _ => Ball.affine 0 1 one_pos, fun _ => flippedBall, surface, flipped,
    ⟨fun _ _ _ => rfl, rfl, rfl, rfl⟩, surface_carrier_nonempty, surface_frames, rfl,
    flipped_carrier, flipped_frames, flipped_normal⟩

/-- `flip` reverses the orientation of the disc. -/
theorem isImageUnder_flip_frames :
    ∀ (b b' : Unit → Ball (Manifold.Orientation.euclidean 4))
    (S S' : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4))), S.frames = discFrames →
    IsImageUnder FoamCat.CarriedDisc.flip b S b' S' → S'.frames = Prod.swap '' discFrames :=
  fun b b' S S' hS h => by rw [← h.2.2.1, hS, flip_image_discFrames]

/-- `flip` moves the framing `e₂` of the disc to `e₃`. -/
theorem isImageUnder_flip_normal :
    ∀ (b b' : Unit → Ball (Manifold.Orientation.euclidean 4))
    (S S' : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4))), S.normal = Set.range discField →
    IsImageUnder FoamCat.CarriedDisc.flip b S b' S' →
    S'.normal = Set.range fun s =>
      (⟨FoamCat.CarriedDisc.flip (disc s), EuclideanSpace.single (3 : Fin 4) (1 : ℝ)⟩ :
        TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) :=
  fun b b' S S' hS h => by
    rw [← h.2.2.2, hS]
    exact flipped_normal

/-- `flip` carries the unit ball to the ball with the parametrisation `flip`, so it moves the
point `e₀` of the parametrisation to `e₁`. -/
theorem isImageUnder_flip_ball :
    ∀ (b b' : Unit → Ball (Manifold.Orientation.euclidean 4))
    (S S' : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4))), (∀ p, (b ()).toFun p = p) →
    IsImageUnder FoamCat.CarriedDisc.flip b S b' S' →
    (b' ()).toFun (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) =
      EuclideanSpace.single (1 : Fin 4) (1 : ℝ) := fun b b' S S' hb h => by
  rw [h.1 () _ (by simp), hb, flip_apply]
  ext i
  fin_cases i <;> simp

/-- **Non-example.**  `flip` maps the flat disc onto itself and is not carried by it to itself:
the orientation and the framing of the image differ. -/
theorem not_isImageUnder_flip_self :
    FoamCat.CarriedDisc.flip '' surface.carrier = surface.carrier ∧
      ∀ b b' : Unit → Ball (Manifold.Orientation.euclidean 4),
        ¬ IsImageUnder FoamCat.CarriedDisc.flip b surface b' surface :=
  ⟨flip_image_carrier, fun b b' h => swap_discFrames_ne
    ((isImageUnder_flip_frames b b' surface surface surface_frames h).symm.trans surface_frames)⟩

/-- A translation moves the base points of the framing and keeps its vectors. -/
theorem isImageUnder_translation_normal :
    ∀ (a : EuclideanSpace ℝ (Fin 4)) (b b' : Unit → Ball (Manifold.Orientation.euclidean 4))
    (S S' : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4))), S.normal = Set.range discField →
    IsImageUnder (a + ·) b S b' S' →
    S'.normal = Set.range fun s => (⟨a + disc s, normalVector⟩ :
      TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) := fun a b b' S S' hS h => by
  rw [← h.2.2.2, hS, ← Set.range_comp]
  refine congrArg Set.range (funext fun s => Bundle.TotalSpace.ext rfl (heq_of_eq ?_))
  change mfderiv (𝓡 4) (𝓡 4) (a + ·) (disc s) normalVector = normalVector
  rw [mfderiv_eq_fderiv, fderiv_const_add, fderiv_fun_id]
  rfl

/-- **Non-example.**  A constant map carries no surface with points to a surface. -/
theorem not_isImageUnder_const : ∀ (a : EuclideanSpace ℝ (Fin 4))
    (b b' : ι → Ball (Manifold.Orientation.euclidean 4))
    (S S' : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4))), S.carrier.Nonempty →
    ¬ IsImageUnder (fun _ => a) b S b' S' := fun a b b' S S' hS h => by
  obtain ⟨T, _, _, _, _, _, _, j, ν, -, -, -, -, -, -, hc, -, -, hn⟩ := S.exists_parametrization'
  obtain ⟨x, hx⟩ := hS
  obtain ⟨s, -⟩ := hc.subset hx
  have hm : tangentMap (𝓡 4) (𝓡 4) (fun _ => a) (ν s) ∈ S'.normal :=
    h.2.2.2.subset ⟨_, hn.symm.subset ⟨s, rfl⟩, rfl⟩
  obtain ⟨T', _, _, _, _, _, _, j', ν', -, -, -, -, hp', hν', -, -, -, hn'⟩ :=
    S'.exists_parametrization'
  obtain ⟨t, ht⟩ := hn'.subset hm
  refine hν' t 0 ?_
  rw [ht, map_zero]
  refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
  · exact ((congrArg Bundle.TotalSpace.proj ht).symm.trans (hp' t))
  · change mfderiv (𝓡 4) (𝓡 4) (fun _ => a) (ν s).proj (ν s).2 = 0
    rw [mfderiv_const]
    rfl

/-- The boundary points of a surface go along. -/
theorem isImageUnder_boundary :
    ∀ (f : EuclideanSpace ℝ (Fin 4) ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ EuclideanSpace ℝ (Fin 4))
    (b b' : ι → Ball (Manifold.Orientation.euclidean 4))
    (S S' : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4))), IsImageUnder f b S b' S' →
    S'.boundary = f '' S.boundary :=
  fun f b b' S S' h =>
    FoamCat.surface_boundary_eq_of_carrier_eq (S := S') (S' := S.push f) h.2.1.symm

end Linear

end Lasagna

end
