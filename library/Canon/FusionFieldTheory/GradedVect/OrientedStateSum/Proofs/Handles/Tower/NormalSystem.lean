/-
Graphs of families of levels with the frames of their normal vectors.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.LevelComparison
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.NormalFrames

/-!
# Levels with the frames of their normal vectors

Frames given by a point and a normal vector structure every regular level in space as a planar
surface, and its product with a line in two ways: by the planar frames with the line appended, or
by the frames of space, the upward vector going to the gradient, possibly after the reflection of
`z`. For a family of levels this gives graphs that are natural in the simplex.

## Main definitions

* `FusionFieldTheory.Handles.Tower.NormalFrames`: the frames of normal vectors.
* `FusionFieldTheory.Handles.Tower.NormalFrames.planeGraph`: the planar graph of a family.
* `FusionFieldTheory.Handles.Tower.NormalFrames.liftGraph`: the graph of the product, with the
  coordinate `z` turned by an angle in a plane.

## Main results

* `FusionFieldTheory.Handles.Tower.exists_normalFrames`: the frames exist.
* `FusionFieldTheory.Handles.Tower.NormalFrames.stabiliseGraph_planeGraph`: **stabilising the
  planar graph gives that of the product at the last time.**
-/

open Bundle Module Set Function HigherBord
open scoped Manifold ContDiff Gradient

noncomputable section

namespace FusionFieldTheory.Handles.Tower

open Stabilise

/-- The identity and the reflection of `z`, which carry space to the spaces of the two chains. -/
def chainTurn (i : Fin 2) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ![ContinuousLinearMap.id ℝ _,
    (reflectZ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))] i

/-- The signs of the heights of the two chains. -/
def chainSign (i : Fin 2) : ℝ := ![1, -1] i

/-- A turn and its sign preserve the orientation of space. -/
theorem det_chainTurn (i : Fin 2) (a b c : EuclideanSpace ℝ (Fin 3)) :
    (Matrix.of fun r j : Fin 3 => (![chainTurn i a, chainTurn i b, chainSign i • chainTurn i c] :
        Fin 3 → EuclideanSpace ℝ (Fin 3)) r j).det =
      (Matrix.of fun r j : Fin 3 => (![a, b, c] : Fin 3 → EuclideanSpace ℝ (Fin 3)) r j).det := by
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  fin_cases i <;> simp [chainTurn, chainSign, Surface.coordFlip_apply]

/-- The point `(z cos θ, z sin θ, y, x)` over a point of space. -/
def turnedLift (θ : ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  (ContinuousLinearMap.pi ![Real.cos θ • EuclideanSpace.proj 2,
      Real.sin θ • EuclideanSpace.proj 2]).prod
    (ContinuousLinearMap.pi ![EuclideanSpace.proj 1, EuclideanSpace.proj 0])

/-- Without a turn the lift is the point in the coordinates of a level, one zero appended. -/
theorem extendZeroProd_turnedLift_zero (v : EuclideanSpace ℝ (Fin 3)) :
    extendZeroProd 2 2 (turnedLift 0 v) = extendZeroProd 1 2 (planeCoords v) := by
  refine Prod.ext (funext fun n => ?_) rfl
  rcases n with _ | _ | n <;> simp [extendZeroProd, extendZero, turnedLift, planeCoords]

/-- After a half turn the lift is the reflected point in the coordinates of a level, one zero
appended. -/
theorem extendZeroProd_turnedLift_pi (v : EuclideanSpace ℝ (Fin 3)) :
    extendZeroProd 2 2 (turnedLift Real.pi v) =
      extendZeroProd 1 2 (planeCoords (reflectZ v)) := by
  refine Prod.ext (funext fun n => ?_) (funext fun n => ?_)
  · rcases n with _ | _ | n <;>
      simp [extendZeroProd, extendZero, turnedLift, planeCoords, Surface.coordFlip_apply]
  · fin_cases n <;>
      simp [extendZeroProd, turnedLift, planeCoords, Surface.coordFlip_apply]

variable {X X' Q Q' : Type} [TopologicalSpace X] [TopologicalSpace X']
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  {E' : X' → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E')]

variable (φ : Q → OrthonormalFrameB 2 E) (φ' : Q' → OrthonormalFrameB 3 E')
  (Φ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E × ℝ → TotalSpace (EuclideanSpace ℝ (Fin 3)) E')
  (f : EuclideanSpace ℝ (Fin 3) → OrthonormalFrameB 3 E') in
/-- **Frames of normal vectors.** Planar frames of the planes orthogonal to a normal vector, and for
either chain paths of frames of these planes and a line, from the frames `f` on the turned plane
and normal to the stabilised planar frames. -/
structure NormalFrames where
  /-- The base point of the planar frames. -/
  planeBase : NormalVector → X
  /-- The planar frames. -/
  planeMap : ∀ w, EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] E (planeBase w)
  continuous_planeBase : Continuous planeBase
  continuous_planeMap : Continuous fun z : NormalVector × EuclideanSpace ℝ (Fin 3) =>
    TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (planeBase z.1) (planeMap z.1 z.2)
  plane_positive : ∀ w a b, inner ℝ w.1 a = 0 → inner ℝ w.1 b = 0 →
    0 < (Matrix.of fun r j : Fin 3 =>
      (![a, b, w.1] : Fin 3 → EuclideanSpace ℝ (Fin 3)) r j).det →
    ∃ y : PositiveFrame φ, ∀ r, (⟨planeBase w, planeMap w (![a, b] r)⟩ :
      TotalSpace (EuclideanSpace ℝ (Fin 2)) E) = ⟨y.proj, y.vec r⟩
  /-- The base points of the paths. -/
  spaceBase : Fin 2 → ℝ × EuclideanSpace ℝ (Fin 3) × NormalVector → X'
  /-- The paths. -/
  spaceMap : ∀ i z, EuclideanSpace ℝ (Fin 3) × ℝ →ₗ[ℝ] E' (spaceBase i z)
  continuous_spaceBase : ∀ i, Continuous (spaceBase i)
  continuous_spaceMap : ∀ i, Continuous fun z :
      (ℝ × EuclideanSpace ℝ (Fin 3) × NormalVector) × (EuclideanSpace ℝ (Fin 3) × ℝ) =>
    TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (spaceBase i z.1) (spaceMap i z.1 z.2)
  space_positive : ∀ i t q w a b, inner ℝ w.1 a = 0 → inner ℝ w.1 b = 0 →
    0 < (Matrix.of fun r j : Fin 3 =>
      (![a, b, w.1] : Fin 3 → EuclideanSpace ℝ (Fin 3)) r j).det →
    ∃ y : PositiveFrame φ', ∀ r,
      (⟨spaceBase i (t, q, w), spaceMap i (t, q, w) (![(a, 0), (b, 0), (0, 1)] r)⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin 3)) E') = ⟨y.proj, y.vec r⟩
  space_start : ∀ i t q w a τ, inner ℝ w.1 a = 0 → t ≤ 0 →
    (⟨spaceBase i (t, q, w), spaceMap i (t, q, w) (a, τ)⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin 3)) E') =
      ⟨(f (chainTurn i q)).proj, (f (chainTurn i q)).basis.repr.symm
        (chainTurn i a + (τ * chainSign i) • chainTurn i w.1)⟩
  space_end : ∀ i t q w a τ, inner ℝ w.1 a = 0 → 1 ≤ t →
    (⟨spaceBase i (t, q, w), spaceMap i (t, q, w) (a, τ)⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin 3)) E') = Φ (⟨planeBase w, planeMap w a⟩, τ)

variable {φ : Q → OrthonormalFrameB 2 E} {φ' : Q' → OrthonormalFrameB 3 E'}
  {Φ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E × ℝ → TotalSpace (EuclideanSpace ℝ (Fin 3)) E'}

/-- **Frames of normal vectors exist** for a classifying pair and its stabilisation. -/
theorem exists_normalFrames [FiberBundle (EuclideanSpace ℝ (Fin 2)) E]
    [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E] [FiberBundle (EuclideanSpace ℝ (Fin 3)) E']
    [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E'] [TopologicalSpace Q]
    [MulAction (Matrix.rotationGroup 2) Q]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] [TopologicalSpace Q']
    [MulAction (Matrix.rotationGroup 3) Q']
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E']
    {pr : Q → X} {pr' : Q' → X'} {u : Q → Q'}
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 2 :
      Matrix.rotationGroup 2 →* Matrix.orthogonalGroup (Fin 2) ℝ) pr φ)
    (hφ' : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
      Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr' φ')
    (hΦ : IsStabilisingIso Φ) (hframe : ∀ y, IsStabilisedFrame Φ (φ y) (φ' (u y)))
    (f : C(EuclideanSpace ℝ (Fin 3), OrthonormalFrameB 3 E'))
    (hf : ∀ z, ∃ y : PositiveFrame φ', ∀ r,
      (⟨(f z).proj, (f z).basis r⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E') =
        ⟨y.proj, y.vec r⟩) :
    Nonempty (NormalFrames φ φ' Φ f) := by
  obtain ⟨γ, L, hγ, hL, hLp⟩ := exists_normalPlanes hφ
  choose g A hg hA hpos hend using fun i =>
    exists_normalFramings hφ' hΦ hframe hL hLp f hf (chainTurn i) (chainSign i) (det_chainTurn i)
  exact ⟨⟨γ, L, hγ, hL, hLp, g, A, hg, hA, hpos,
    fun i t q w a τ ha ht => (hend i t q w a τ ha).1 ht,
    fun i t q w a τ ha ht => (hend i t q w a τ ha).2 ht⟩⟩

namespace NormalFrames

variable {f : EuclideanSpace ℝ (Fin 3) → OrthonormalFrameB 3 E'} (N : NormalFrames φ φ' Φ f)
  {l m : ℕ}

/-- The planar graph of a family `T` of functions on space: over the points where it vanishes and
is regular, in the boxes, the kernel of its differential with the frames of the gradient. -/
def planeGraph (T : ExtSimplex l → EuclideanSpace ℝ (Fin 3) → ℝ) {K : Fin 2 → ℕ}
    (I : ∀ i, IntSimplex (K i) l) : Set (GraphInf (EuclideanSpace ℝ (Fin 2)) E 2 l) :=
  {z | ∃ (s : ExtSimplex l) (q a : EuclideanSpace ℝ (Fin 3)) (hw : ∇ (T s) q ≠ 0),
    T s q = 0 ∧ ((planeCoords q).2, s) ∈ boxFamily I ∧ fderiv ℝ (T s) q a = 0 ∧
    z = ((Total.toInf ((planeCoords q).1, (planeCoords q).2, s),
      extendZeroProd 1 2 (planeCoords a)),
      ⟨N.planeBase ⟨_, hw⟩, N.planeMap ⟨_, hw⟩ a⟩)}

/-- The graph of the product of a family of levels with the last intervals: the coordinate `z` is
turned by the angle `θ`, and the frames are the paths at the time `τ`. -/
def liftGraph (i : Fin 2) (T : ExtSimplex l → EuclideanSpace ℝ (Fin 3) → ℝ)
    (θ τ : ExtSimplex l → ℝ) {K : Fin 3 → ℕ} (I : ∀ j, IntSimplex (K j) l) :
    Set (GraphInf (EuclideanSpace ℝ (Fin 3)) E' 3 l) :=
  {z | ∃ (s : ExtSimplex l) (q a : EuclideanSpace ℝ (Fin 3)) (t c : ℝ) (hw : ∇ (T s) q ≠ 0),
    T s q = 0 ∧ (![q 1, q 0, t], s) ∈ boxFamily I ∧ fderiv ℝ (T s) q a = 0 ∧
    z = ((Total.toInf ((turnedLift (θ s) q).1, ![q 1, q 0, t], s),
      extendZeroProd 2 3 ((turnedLift (θ s) a).1, ![a 1, a 0, c])),
      ⟨N.spaceBase i (τ s, q, ⟨_, hw⟩), N.spaceMap i (τ s, q, ⟨_, hw⟩) (a, c)⟩)}

/-- The planar graph is natural in the simplex. -/
theorem preimage_planeGraph (g : Fin (m + 1) → Fin (l + 1))
    (T : ExtSimplex l → EuclideanSpace ℝ (Fin 3) → ℝ) {K : Fin 2 → ℕ}
    (I : ∀ i, IntSimplex (K i) l) :
    GraphInf.map g ⁻¹' N.planeGraph T I =
      N.planeGraph (fun s => T (ExtSimplex.map g s)) fun i => (I i).spatial g := by
  ext ⟨⟨⟨v, b, s⟩, u⟩, e⟩
  constructor
  · rintro ⟨_, q, a, hw, hT, hb, ha, hz⟩
    simp only [GraphInf.map, TotalInf.map, Total.toInf, Prod.mk.injEq] at hz
    obtain ⟨⟨⟨rfl, rfl, rfl⟩, rfl⟩, rfl⟩ := hz
    exact ⟨s, q, a, hw, hT, hb, ha, rfl⟩
  · rintro ⟨_, q, a, hw, hT, hb, ha, hz⟩
    simp only [Total.toInf, Prod.mk.injEq] at hz
    obtain ⟨⟨⟨rfl, rfl, rfl⟩, rfl⟩, rfl⟩ := hz
    exact ⟨ExtSimplex.map g s, q, a, hw, hT, hb, ha, rfl⟩

/-- The graph of the product is natural in the simplex. -/
theorem preimage_liftGraph (g : Fin (m + 1) → Fin (l + 1)) (i : Fin 2)
    (T : ExtSimplex l → EuclideanSpace ℝ (Fin 3) → ℝ) (θ τ : ExtSimplex l → ℝ) {K : Fin 3 → ℕ}
    (I : ∀ j, IntSimplex (K j) l) :
    GraphInf.map g ⁻¹' N.liftGraph i T θ τ I =
      N.liftGraph i (fun s => T (ExtSimplex.map g s)) (fun s => θ (ExtSimplex.map g s))
        (fun s => τ (ExtSimplex.map g s)) fun j => (I j).spatial g := by
  ext ⟨⟨⟨v, b, s⟩, u⟩, e⟩
  constructor
  · rintro ⟨_, q, a, t, c, hw, hT, hb, ha, hz⟩
    simp only [GraphInf.map, TotalInf.map, Total.toInf, Prod.mk.injEq] at hz
    obtain ⟨⟨⟨rfl, rfl, rfl⟩, rfl⟩, rfl⟩ := hz
    exact ⟨s, q, a, t, c, hw, hT, hb, ha, rfl⟩
  · rintro ⟨_, q, a, t, c, hw, hT, hb, ha, hz⟩
    simp only [Total.toInf, Prod.mk.injEq] at hz
    obtain ⟨⟨⟨rfl, rfl, rfl⟩, rfl⟩, rfl⟩ := hz
    exact ⟨ExtSimplex.map g s, q, a, t, c, hw, hT, hb, ha, rfl⟩

/-- A vector in the kernel of the differential is orthogonal to the gradient. -/
theorem inner_gradient_eq_zero {T : EuclideanSpace ℝ (Fin 3) → ℝ} {q a : EuclideanSpace ℝ (Fin 3)}
    (ha : fderiv ℝ T q a = 0) : inner ℝ (∇ T q) a = 0 := by
  rw [gradient, InnerProductSpace.toDual_symm_apply, ha]

/-- **Stabilising the planar graph** gives the graph of the product without a turn at a time not
before one, over intervals whose last one is the unit interval. -/
theorem stabiliseGraph_planeGraph (i : Fin 2)
    (T : ExtSimplex l → EuclideanSpace ℝ (Fin 3) → ℝ) {K : Fin 2 → ℕ} {K' : Fin 3 → ℕ}
    (I : ∀ j, IntSimplex (K j) l) (I' : ∀ j, IntSimplex (K' j) l)
    (h₀ : ∀ s (q : Fin 3 → ℝ), (![q 1, q 0], s) ∈ boxFamily I → ∀ t, t ∈ Ioo (0 : ℝ) 1 →
      (![q 1, q 0, t], s) ∈ boxFamily I')
    (h₁ : ∀ s (q : Fin 3 → ℝ) t, (![q 1, q 0, t], s) ∈ boxFamily I' →
      (![q 1, q 0], s) ∈ boxFamily I ∧ t ∈ Ioo (0 : ℝ) 1)
    {θ τ : ExtSimplex l → ℝ} (hθ : ∀ s, θ s = 0) (hτ : ∀ s, 1 ≤ τ s) :
    stabiliseGraph Φ (N.planeGraph T I) = N.liftGraph i T θ τ I' := by
  have hpt : ∀ (s : ExtSimplex l) (q : EuclideanSpace ℝ (Fin 3)) (t : ℝ),
      Total.toInf (((turnedLift (θ s) q).1, ![q 1, q 0, t], s) : Total 2 3 l) =
        (extendZero 1 (planeCoords q).1, Fin.snoc (planeCoords q).2 t, s) := fun s q t => by
    have h := congrArg Prod.fst (extendZeroProd_turnedLift_zero q)
    rw [hθ]
    refine Prod.ext h (Prod.ext (funext fun j => ?_) rfl)
    fin_cases j <;> simp [Total.toInf, planeCoords, Fin.snoc]
  have hvec : ∀ (s : ExtSimplex l) (a : EuclideanSpace ℝ (Fin 3)) (c : ℝ),
      extendZeroProd 2 3 ((turnedLift (θ s) a).1, ![a 1, a 0, c]) =
        (extendZero 1 (planeCoords a).1, Fin.snoc (planeCoords a).2 c) := fun s a c => by
    have h := congrArg Prod.fst (extendZeroProd_turnedLift_zero a)
    rw [hθ]
    refine Prod.ext h (funext fun j => ?_)
    fin_cases j <;> simp [extendZeroProd, planeCoords, Fin.snoc]
  have hpl : ∀ q : EuclideanSpace ℝ (Fin 3), (planeCoords q).2 = ![q 1, q 0] := fun q => by
    funext j
    fin_cases j <;> simp [planeCoords]
  ext z
  constructor
  · rintro ⟨_, ⟨s, q, a, hw, hT, hb, ha, rfl⟩, t, ht, c, rfl⟩
    refine ⟨s, q, a, t, c, hw, hT, h₀ s q (by rwa [← hpl]) t ht, ha, ?_⟩
    refine Prod.ext (Prod.ext (hpt s q t).symm (hvec s a c).symm) ?_
    exact (N.space_end i _ q ⟨_, hw⟩ a c (inner_gradient_eq_zero ha) (hτ s)).symm
  · rintro ⟨s, q, a, t, c, hw, hT, hb, ha, rfl⟩
    obtain ⟨hb₀, ht⟩ := h₁ s q t hb
    refine ⟨_, ⟨s, q, a, hw, hT, by rwa [hpl], ha, rfl⟩, t, ht, c, ?_⟩
    refine Prod.ext (Prod.ext (hpt s q t) (hvec s a c)) ?_
    exact N.space_end i _ q ⟨_, hw⟩ a c (inner_gradient_eq_zero ha) (hτ s)

end NormalFrames

end FusionFieldTheory.Handles.Tower
