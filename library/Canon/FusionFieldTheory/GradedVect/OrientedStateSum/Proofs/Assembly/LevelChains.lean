/-
The chains of the tower of a slab order with the surfaces of their levels.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.GenusPositive
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.SurfaceVectors
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.Chain
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.Margins
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.NormalLevels
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.Reversed
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.TopSlab

/-!
# The chains of a tower with the surfaces of its levels

The tower of an order of the holes has margins, and for every small radius two chains, of the
height and of minus the height, whose objects at each level are one planar surface in space,
stabilised and shifted.  The chains begin and end at the unit, and the classes of bundles on the
surface of a level have vectors at the object of the chain of the height there.

## Main definitions and results

* `FusionFieldTheory.Handles.Tower.SlabMargins`: the margins of a tower.
* `FusionFieldTheory.Handles.Tower.LevelChains`: **the two chains with the surfaces of the levels.**
* `FusionFieldTheory.Handles.Tower.SlabMargins.exists_levelChains`: **they exist**, of every small
  radius.
* `FusionFieldTheory.Handles.Tower.LevelChains.vec`: the vectors at the levels.
-/

open CategoryTheory Module Opposite Simplicial Bundle MonoidalCategory BordismB HigherBord
  HigherCat HigherCat.NUpleSimplicialSpace FiniteGauge FiniteGauge.PrincipalBundleB Manifold3
  Set
open Surface.StandardModel (centre)
open scoped Manifold ContDiff Gradient

noncomputable section

namespace FusionFieldTheory.Handles.Tower

open Stabilise

/-- **The margins of a tower.** The height with the weights `lam` is regular with the margin `η`
at the levels `c` and at the ends of the slabs, and in the band of the step of each hole off its
slab, and the lowest level is a sphere; the order of the holes is `σ`, and the upper bridge of a
hole is cut, with a half disc on either side, up to its step and whole after it. -/
structure SlabMargins {g : ℕ} (σ : Equiv.Perm (Fin g)) (lam : Fin g → ℝ) (c : Fin (g + 1) → ℝ)
    (η : ℝ) : Prop where
  /-- The weights are positive. -/
  lam_pos : ∀ j, 0 < lam j
  /-- The levels increase. -/
  strictMono : StrictMono c
  /-- The top level is zero. -/
  last : c (Fin.last g) = 0
  /-- The margin is positive. -/
  eta_pos : 0 < η
  /-- The height is regular round the levels. -/
  regular : ∀ l q, height g lam q ≤ η → |height g lam q - c l| ≤ η →
    fderiv ℝ (height g lam) q ≠ 0
  /-- The sections at the ends of the slabs are regular. -/
  slice : ∀ (j : Fin g) (q : EuclideanSpace ℝ (Fin 3)),
    |(|q 0 - centre g j|) - halfWidth g| ≤ η → height g lam q ∈ Icc (c 0 - η) η →
    fderiv ℝ (height g lam) q (EuclideanSpace.single 1 1) ≠ 0 ∨
      fderiv ℝ (height g lam) q (EuclideanSpace.single 2 1) ≠ 0
  /-- The tower does not meet the holes in the slabs. -/
  slab : ∀ (j : Fin g) (q : EuclideanSpace ℝ (Fin 3)), |q 0 - centre g j| ≤ halfWidth g + η →
    height g lam q ≤ η → halfWidth g < |q 1|
  /-- The tower lies inside the outer intervals. -/
  region : ∀ q : EuclideanSpace ℝ (Fin 3), height g lam q ≤ η → |q 0| < 2 ∧ |q 1| < 2
  /-- The height is regular in the band of a step off the slab of its hole. -/
  outer : ∀ (i : Fin g) (q : EuclideanSpace ℝ (Fin 3)),
    height g lam q ∈ Icc (c (σ i).castSucc - η) (c (σ i).succ + η) →
    halfWidth g - η ≤ |q 0 - centre g i| → fderiv ℝ (height g lam) q ≠ 0
  /-- If there is a hole, the lowest level is the oriented sphere. -/
  sphere : 0 < g → ∀ {S : ClosedOrientedManifold 2} {Ψ : S.carrier → EuclideanSpace ℝ (Fin 3)},
    Continuous Ψ → Function.Injective Ψ → range Ψ = {q | height g lam q = c 0} →
    ∃ γ : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.carrier,
      (ClosedOrientedManifold.sphere 2).orientation.Preserves S.orientation γ
  /-- Up to its step the upper bridge of a hole does not cross the middle of its slab. -/
  cut : ∀ (i : Fin g) (l : Fin (g + 1)) (q : EuclideanSpace ℝ (Fin 3)), (l : ℕ) ≤ σ i →
    q 0 = centre g i → height g lam q ≤ c l → q 1 ≤ 0
  /-- After its step the upper bridge of a hole is whole. -/
  bridge : ∀ (i : Fin g) (l : Fin (g + 1)) x, (σ i : ℕ) < l → |x - centre g i| ≤ halfWidth g →
    height g lam !₂[x, 3 * halfWidth g, 0] < c l
  /-- Up to its step the upper bridge of a hole ends in a half disc on either side. -/
  half : ∀ (i : Fin g) (l : Fin (g + 1)), (l : ℕ) ≤ σ i → ∀ e : ℝ, e = 1 ∨ e = -1 →
    ∃ x₀ y₀, IsHalfDisc g lam i (c l) e x₀ y₀ η

variable {g : ℕ} {σ : Equiv.Perm (Fin g)} {lam : Fin g → ℝ} {c : Fin (g + 1) → ℝ} {η : ℝ}

/-- Every order of the holes has margins. -/
theorem exists_margins (σ : Equiv.Perm (Fin g)) :
    ∃ (lam : Fin g → ℝ) (c : Fin (g + 1) → ℝ) (η : ℝ), SlabMargins σ lam c η := by
  obtain ⟨lam, c, η, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₀, h₁₀, h₁₁, h₁₂⟩ :=
    exists_slabMargins σ
  exact ⟨lam, c, η, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₀, h₁₀, h₁₁, h₁₂⟩

/-- At the top of the tower the height is regular. -/
theorem SlabMargins.fderiv_ne_zero (M : SlabMargins σ lam c η) (q : EuclideanSpace ℝ (Fin 3))
    (hq : height g lam q = 0) : fderiv ℝ (height g lam) q ≠ 0 :=
  M.regular (Fin.last g) q (hq.le.trans M.eta_pos.le)
    (by rw [hq, M.last]; simpa using M.eta_pos.le)

variable {X X' Q Q' : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup 2) Q] [TopologicalSpace Q']
  [MulAction (Matrix.rotationGroup 3) Q']
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  {E' : X' → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E')]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E']
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E']
  {pr : Q → X} {pr' : Q' → X'} {u : Q → Q'}
  {Φ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E × ℝ → TotalSpace (EuclideanSpace ℝ (Fin 3)) E'}

/-- **The two chains of a tower with the surfaces of their levels.** The radius `ε` is small, `t`
and `t'` are the cells of the height and of minus the height with the frames `F₀`, and the objects
`x` and `y` of their chains at the level of `S l` are its planar surface `p l`, stabilised to
`q l` and shifted by `sh l` and `sh' l`. All are given by the frames `normal` of normal vectors:
`p l` is the graph of the level with the frames of its gradient and the shifts are the normal
ones. -/
structure LevelChains (φ : Q → OrthonormalFrameB 2 E) (φ' : Q' → OrthonormalFrameB 3 E')
    (hΦ : IsStabilisingIso Φ) {g : ℕ} {σ : Equiv.Perm (Fin g)} {lam : Fin g → ℝ}
    {c : Fin (g + 1) → ℝ} {η : ℝ} (M : SlabMargins σ lam c η) where
  /-- The radius. -/
  ε : ℝ
  pos : 0 < ε
  le_eta : ε ≤ η
  le_one : ε ≤ 1
  /-- The places of the levels, and one below them. -/
  ts : Fin (g + 2) → ℝ
  mono : Monotone ts
  succ_eq : ∀ l, ts l.succ = c l
  gap : ∀ j : Fin (g + 1), ts j.castSucc + ε < ts j.succ - ε
  below : ∀ q, height g lam q ≤ c (Fin.last g) + η → ts 0 + ε < height g lam q
  /-- The frames on space. -/
  F₀ : C(EuclideanSpace ℝ (Fin 3), OrthonormalFrameB 3 E')
  frame : ∀ z, ∃ y : PositiveFrame φ', ∀ a,
    (⟨(F₀ z).proj, (F₀ z).basis a⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E') =
      ⟨y.proj, y.vec a⟩
  /-- The cell of the height. -/
  t : (((oriented E').obj (1 : ℕ)).obj
    (op (loopIndex 2 ((consFunctor 0).obj (⦋g + 1⦌, zeroIndex 0))))) _⦋0⦌
  t_intervals : t.1.1 = chainIntervals ts mono pos
  t_graph : t.1.2 0 = heightGraph (height g lam)
    (F₀.comp (⟨Subtype.val, continuous_subtype_val⟩ :
      C({q : EuclideanSpace ℝ (Fin 3) // ts 0 - ε < height g lam q ∧
        height g lam q < ts (Fin.last (g + 1)) + ε}, EuclideanSpace ℝ (Fin 3))))
  t_faces : closedCells.HasUnitFaces 2 (n := 1) (oriented E')
    ((consFunctor 0).obj (⦋g + 1⦌, zeroIndex 0)) t
  /-- The cell of minus the height. -/
  t' : (((oriented E').obj (1 : ℕ)).obj
    (op (loopIndex 2 ((consFunctor 0).obj (⦋g + 1⦌, zeroIndex 0))))) _⦋0⦌
  t'_intervals : t'.1.1 = chainIntervals (fun j => -ts j.rev) (monotone_neg_rev mono) pos
  t'_graph : t'.1.2 0 = heightGraph (fun q => -height g lam q)
    (F₀.comp (⟨Subtype.val, continuous_subtype_val⟩ :
      C({q : EuclideanSpace ℝ (Fin 3) // -ts (Fin.rev 0) - ε < -height g lam q ∧
        -height g lam q < -ts (Fin.rev (Fin.last (g + 1))) + ε}, EuclideanSpace ℝ (Fin 3))))
  t'_faces : closedCells.HasUnitFaces 2 (n := 1) (oriented E')
    ((consFunctor 0).obj (⦋g + 1⦌, zeroIndex 0)) t'
  /-- The objects of the chain of the height. -/
  x : Fin (g + 2) → (closedCells 2 (n := 1) (oriented E')).Obj
  /-- The morphisms of the chain of the height. -/
  a : ∀ i j, i ≤ j → (hoCat.mk (x i) ⟶ hoCat.mk (x j))
  objZero_x : ∀ i, ((closedCells 2 (n := 1) (oriented E')).zeroSlice.map
      (SimplexCategory.const ⦋0⦌ ⦋g + 1⦌ i).op).app (op ⦋0⦌) (loopedCell _ ⦋g + 1⦌ t t_faces) =
    (closedCells 2 (n := 1) (oriented E')).objZero (x i)
  a_eq : ∀ i j (hij : i ≤ j), ∃ hs ht, a i j hij = loopedHom
    (chainFace (SimplexCategory.mkOfLe i j hij) t) (t_faces.map_loopIndexMap _) hs ht
  a_comp : ∀ i j l (hij : i ≤ j) (hjl : j ≤ l), a i j hij ≫ a j l hjl = a i l (hij.trans hjl)
  /-- The objects of the chain of minus the height. -/
  y : Fin (g + 2) → (closedCells 2 (n := 1) (oriented E')).Obj
  /-- The morphisms of the chain of minus the height. -/
  a' : ∀ i j, i ≤ j → (hoCat.mk (y i) ⟶ hoCat.mk (y j))
  objZero_y : ∀ i, ((closedCells 2 (n := 1) (oriented E')).zeroSlice.map
      (SimplexCategory.const ⦋0⦌ ⦋g + 1⦌ i).op).app (op ⦋0⦌) (loopedCell _ ⦋g + 1⦌ t' t'_faces) =
    (closedCells 2 (n := 1) (oriented E')).objZero (y i)
  a'_eq : ∀ i j (hij : i ≤ j), ∃ hs ht, a' i j hij = loopedHom
    (chainFace (SimplexCategory.mkOfLe i j hij) t') (t'_faces.map_loopIndexMap _) hs ht
  a'_comp : ∀ i j l (hij : i ≤ j) (hjl : j ≤ l),
    a' i j hij ≫ a' j l hjl = a' i l (hij.trans hjl)
  /-- The surfaces of the levels. -/
  S : Fin (g + 1) → ClosedOrientedManifold 2
  /-- The surfaces in space. -/
  Ψ : ∀ l, (S l).carrier → EuclideanSpace ℝ (Fin 3)
  smooth : ∀ l, ContMDiff (𝓡 2) (𝓡 3) ∞ (Ψ l)
  injective : ∀ l, Function.Injective (Ψ l)
  mfderiv_injective : ∀ l z, Function.Injective (mfderiv (𝓡 2) (𝓡 3) (Ψ l) z)
  range_eq : ∀ l, range (Ψ l) = {q | height g lam q = ts l.succ}
  positive : ∀ l z
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) z)),
    b.orientation = (S l).orientation.toFun z → 0 < (Matrix.of fun i j : Fin 3 => (![
      mfderiv (𝓡 2) (𝓡 3) (Ψ l) z (b (Fin.cast finrank_euclideanSpace_fin.symm 0)),
      mfderiv (𝓡 2) (𝓡 3) (Ψ l) z (b (Fin.cast finrank_euclideanSpace_fin.symm 1)),
      ∇ (height g lam) (Ψ l z)] : Fin 3 → EuclideanSpace ℝ (Fin 3)) i j).det
  /-- The planar surfaces of the levels. -/
  p : Fin (g + 1) → (((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))) _⦋0⦌
  p_faces : ∀ l, closedCells.HasUnitFaces 2 (n := 0) (planar E) (zeroIndex 0) (p l)
  /-- Their stabilisations. -/
  q : Fin (g + 1) → (((oriented E').obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌
  stabilise : ∀ l, (stabiliseLevel hΦ).app (op ⦋0⦌) (p l) = q l
  surface : ∀ l, IsSurface φ' (q l) (S l).orientation fun z => planeCoords (Ψ l z)
  p_intervals : ∀ l (i : Fin (0 + 2)), (p l).1.1 i ≍
    (chainIntervals ts mono pos (Fin.castSucc i)).reindex
      (loopIndexMap 2 (vertexIndex l.succ) (Fin.castSucc i)).toOrderHom
  between : ∀ l z i, ((p l).1.1 i).b 0 (ExtSimplex.vertex 0) < (planeCoords (Ψ l z)).2 i ∧
    (planeCoords (Ψ l z)).2 i < ((p l).1.1 i).a (Fin.last _) (ExtSimplex.vertex 0)
  support : ∀ l, GraphInf.support (EuclideanSpace ℝ (Fin 2)) E ((p l).1.2 0) = range fun z =>
    Total.toInf ((planeCoords (Ψ l z)).1, (planeCoords (Ψ l z)).2, ExtSimplex.vertex (0 : Fin 1))
  structured : ∀ l, ∃ (γ : (S l).carrier → X)
    (A : ∀ z, ((Fin 1 → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] E (γ z)),
    Continuous γ ∧
    Continuous (fun z : (S l).carrier × ((Fin 1 → ℝ) × (Fin 2 → ℝ)) =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (γ z.1) (A z.1 z.2)) ∧
    (∀ z (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) z)),
      b.orientation = (S l).orientation.toFun z → ∃ w : PositiveFrame φ, ∀ i,
        (⟨γ z, A z (mfderiv (𝓡 2) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 2 → ℝ))
          (fun z => planeCoords (Ψ l z)) z (b (Fin.cast finrank_euclideanSpace_fin.symm i)))⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin 2)) E) = ⟨w.proj, w.vec i⟩) ∧
    ∀ z v, ((Total.toInf ((planeCoords (Ψ l z)).1, (planeCoords (Ψ l z)).2,
        ExtSimplex.vertex (0 : Fin 1)),
      extendZeroProd 1 2 (mfderiv (𝓡 2) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 2 → ℝ))
        (fun z => planeCoords (Ψ l z)) z v)),
      (⟨γ z, A z (mfderiv (𝓡 2) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 2 → ℝ))
        (fun z => planeCoords (Ψ l z)) z v)⟩ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E)) ∈
        (p l).1.2 0
  /-- The shifts to the chain of the height. -/
  sh : ∀ l, hoCat.mk (surfaceObj (q l) (surface l).hasUnitFaces) ≅ hoCat.mk (x l.succ)
  /-- The shifts to the chain of minus the height. -/
  sh' : ∀ l, hoCat.mk (surfaceObj (q l) (surface l).hasUnitFaces) ≅ hoCat.mk (y l.succ.rev)
  shift : ∀ l, IsLevelShift φ' (S l).orientation (height g lam) (ts l.succ) ε (Ψ l)
    (fun z => planeCoords (Ψ l z)) (sh l)
  shift' : ∀ l, IsLevelShift φ' (S l).orientation (fun q => -height g lam q) (-ts l.succ.rev.rev) ε
    (reflectZ ∘ Ψ l) (fun z => planeCoords (Ψ l z)) (sh' l)
  /-- The frames of normal vectors. -/
  normal : NormalFrames φ φ' Φ F₀
  p_graph : ∀ l, (p l).1.2 0 =
    normal.planeGraph (fun _ q => height g lam q - ts l.succ) (p l).1.1
  shift_normal : ∀ l, IsNormalShift normal 0 (height g lam) (ts l.succ) (height g lam) (ts l.succ)
    (fun j => (chainIntervals ts mono pos j).reindex
      (loopIndexMap 2 (vertexIndex l.succ) j).toOrderHom) (sh l)
  shift'_normal : ∀ l, IsNormalShift normal 1 (fun q => -height g lam q) (-ts l.succ.rev.rev)
    (height g lam) (ts l.succ)
    (fun j => (chainIntervals (fun j => -ts j.rev) (monotone_neg_rev mono) pos j).reindex
      (loopIndexMap 2 (vertexIndex l.succ.rev) j).toOrderHom) (sh' l)

variable {φ : Q → OrthonormalFrameB 2 E} {φ' : Q' → OrthonormalFrameB 3 E'}
  {hΦ : IsStabilisingIso Φ} {M : SlabMargins σ lam c η}

/-- **The chains exist**, with any frames on space and of every small radius. -/
theorem SlabMargins.exists_levelChains (M : SlabMargins σ lam c η)
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 2 :
      Matrix.rotationGroup 2 →* Matrix.orthogonalGroup (Fin 2) ℝ) pr φ)
    (hφ' : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
      Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr' φ')
    (hΦ : IsStabilisingIso Φ) (hframe : ∀ y, IsStabilisedFrame Φ (φ y) (φ' (u y)))
    (F₀ : C(EuclideanSpace ℝ (Fin 3), OrthonormalFrameB 3 E'))
    (hF₀ : ∀ z, ∃ y : PositiveFrame φ', ∀ a,
      (⟨(F₀ z).proj, (F₀ z).basis a⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E') =
        ⟨y.proj, y.vec a⟩)
    {ρ : ℝ} (hρ : 0 < ρ) : ∃ T : LevelChains φ φ' hΦ M, T.F₀ = F₀ ∧ T.ε ≤ ρ := by
  have hlam : ∀ j, 0 ≤ lam j := fun j => (M.lam_pos j).le
  obtain ⟨ts, r, hts, hr, hrη, hr1, hsucc, hgap, hlow⟩ :=
    exists_levelRadius hlam M.strictMono M.eta_pos
  let ε := min r ρ
  have hε : 0 < ε := lt_min hr hρ
  have hεr : ε ≤ r := min_le_left _ _
  have hlow' : ∀ q, height g lam q ≤ c (Fin.last g) + η → ts 0 + ε < height g lam q :=
    fun q hq => by linarith [hlow q hq]
  obtain ⟨t, htI, ht, htG⟩ := exists_chainCell hlam M.last M.regular M.region hts hε
    (hεr.trans hrη) (hεr.trans hr1) hsucc hlow' (F₀.comp ⟨Subtype.val, continuous_subtype_val⟩)
  obtain ⟨t', htI', ht', htG'⟩ := exists_reversedChainCell hlam M.last M.regular M.region hts hε
    (hεr.trans hrη) (hεr.trans hr1) hsucc hlow' (F₀.comp ⟨Subtype.val, continuous_subtype_val⟩)
  obtain ⟨x, a, hx, ha, hcomp⟩ := exists_chainHoms t ht
  obtain ⟨y, a', hy, ha', hcomp'⟩ := exists_chainHoms t' ht'
  obtain ⟨N⟩ := exists_normalFrames hφ hφ' hΦ hframe F₀ hF₀
  choose S Ψ p q hq sh sh' hΨ hΨi hΨd hΨr hp hpq hI hbtw hsupp hA hsh hsh' hor hG hn hn' using
    exists_normalPlanarShifts hΦ hframe hlam M.last M.regular M.region hts hε
      (hεr.trans hrη) (hεr.trans hr1) hsucc F₀ hF₀ N htI htG ht htI' htG' ht' hx hy
  exact ⟨⟨ε, hε, hεr.trans hrη, hεr.trans hr1, ts, hts, hsucc,
    fun j => by linarith [hgap j], hlow', F₀, hF₀, t, htI, htG, ht, t', htI', htG', ht', x, a,
    hx, ha, hcomp, y, a', hy, ha', hcomp', S, Ψ, hΨ, hΨi, hΨd, hΨr, hor, p, hp, q, hpq, hq, hI,
    hbtw, hsupp, hA, sh, sh', hsh, hsh', N, hG, hn, hn'⟩, rfl, min_le_right _ _⟩

namespace LevelChains

variable (T : LevelChains φ φ' hΦ M)

omit [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 2) Q] [TopologicalSpace Q']
  [MulAction (Matrix.rotationGroup 3) Q']
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E'] in
/-- The last level is zero. -/
theorem ts_last : T.ts (Fin.last (g + 1)) = 0 := by
  rw [← Fin.succ_last, T.succ_eq, M.last]

omit [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 2) Q] [TopologicalSpace Q']
  [MulAction (Matrix.rotationGroup 3) Q']
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E'] in
/-- The chain of the height begins at a unit. -/
theorem exists_x_zero : ∃ d, T.x 0 = unitObject (oriented E') d := by
  obtain ⟨d, hd⟩ := exists_unitObject_of_empty T.t T.t_faces 0
    (eq_empty_iff_forall_notMem.2 fun z hz => by
      obtain ⟨hzt, hbox⟩ := hz
      rw [T.t_graph] at hzt
      obtain ⟨q, w, rfl⟩ := hzt
      have hb := (hbox 2).2
      rw [T.t_intervals] at hb
      replace hb : height g lam q.1 < T.ts 0 + T.ε := hb
      refine (T.below q.1 ?_).not_gt hb
      linarith [T.mono (Fin.zero_le (Fin.last (g + 1))), T.ts_last, T.le_eta, M.last])
  exact ⟨d, HigherBord.objZero_injective _ ((T.objZero_x 0).symm.trans hd)⟩

omit [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 2) Q] [TopologicalSpace Q']
  [MulAction (Matrix.rotationGroup 3) Q']
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E'] in
/-- The chain of minus the height ends at a unit. -/
theorem exists_y_last : ∃ d, T.y (Fin.last (g + 1)) = unitObject (oriented E') d := by
  obtain ⟨d, hd⟩ := exists_unitObject_of_empty T.t' T.t'_faces (Fin.last (g + 1))
    (eq_empty_iff_forall_notMem.2 fun z hz => by
      obtain ⟨hzt, hbox⟩ := hz
      rw [T.t'_graph] at hzt
      obtain ⟨q, w, rfl⟩ := hzt
      have hb := (hbox 2).1
      rw [T.t'_intervals] at hb
      replace hb : -T.ts (Fin.last (g + 1)).rev - T.ε < -height g lam q.1 := hb
      have e0 : T.ts (Fin.last (g + 1)).rev = T.ts 0 := congrArg T.ts (Fin.rev_last _)
      refine (T.below q.1 ?_).not_gt (by linarith)
      linarith [T.mono (Fin.zero_le (Fin.last (g + 1))), T.ts_last, T.le_eta, M.last])
  exact ⟨d, HigherBord.objZero_injective _ ((T.objZero_y _).symm.trans hd)⟩

omit [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 2) Q] [TopologicalSpace Q']
  [MulAction (Matrix.rotationGroup 3) Q']
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E'] in
/-- The surface of a level lies in the standard handlebody. -/
theorem mem_smoothHandlebody (l : Fin (g + 1)) (z : (T.S l).carrier) :
    T.Ψ l z ∈ smoothHandlebody g :=
  (height_le_zero_iff (fun j => (M.lam_pos j).le) _).1 (by
    rw [show height g lam (T.Ψ l z) = T.ts l.succ from (T.range_eq l).le (mem_range_self z),
      T.succ_eq, ← M.last]
    exact M.strictMono.monotone (Fin.le_last l))

/-- The surface of a level in the standard handlebody. -/
def inHandlebody (l : Fin (g + 1)) : C((T.S l).carrier, smoothHandlebody g) :=
  ⟨fun z => ⟨T.Ψ l z, T.mem_smoothHandlebody l z⟩, (T.smooth l).continuous.subtype_mk _⟩

/-- The coordinates of the surface of a level. -/
def coords (l : Fin (g + 1)) : C((T.S l).carrier, (Fin 1 → ℝ) × (Fin 2 → ℝ)) :=
  ⟨fun z => planeCoords (T.Ψ l z), planeCoords.continuous.comp (T.smooth l).continuous⟩

omit [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 2) Q] [TopologicalSpace Q']
  [MulAction (Matrix.rotationGroup 3) Q']
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E'] in
/-- The coordinates of a level are injective. -/
theorem injective_coords (l : Fin (g + 1)) : Function.Injective (T.coords l) :=
  (Function.LeftInverse.injective (g := spaceCoords) spaceCoords_planeCoords).comp (T.injective l)

omit [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 2) Q] [TopologicalSpace Q']
  [MulAction (Matrix.rotationGroup 3) Q']
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E'] in
/-- The support of the planar surface of a level. -/
theorem support_eq (l : Fin (g + 1)) :
    GraphInf.support (EuclideanSpace ℝ (Fin 2)) E ((T.p l).1.2 0) =
      range (surfacePoints (T.coords l)) :=
  T.support l

/-- **The vectors at a level.** Those of the classes of bundles on the planar surface, shifted to
the object of the chain of the height. -/
def vec {D : NUpleSimplicialSpace.{0} 1} {G : Type} [Group G] {B : Type} [TopologicalSpace B]
    {C : Type*} [Category C] {one : C} (Z : closedCells 2 (n := 1) (oriented E') ⟶ D)
    (Λ : hoCat D ⥤ C)
    (v : ∀ c, one ⟶ Λ.obj (hoCat.mk ((colourlessObj B (stabilisedObj hΦ Z)).app (op ⦋0⦌) c)))
    (W₀ : PrincipalBundleB G B) [Nonempty W₀.TotalSpace]
    (hW₀ : ∀ (m : ℕ) (w : W₀.TotalSpace), Subsingleton (HomotopyGroup.Pi m W₀.TotalSpace w))
    (l : Fin (g + 1)) :
    BundleClass G (T.S l).carrier → (one ⟶ (hoCat.map Z ⋙ Λ).obj (hoCat.mk (T.x l.succ))) :=
  surfaceVector hΦ Z (T.p_faces l) (T.stabilise l) (T.surface l).hasUnitFaces (T.sh l)
    (e := T.coords l) Λ v W₀ hW₀ (fun y => exists_chart_fin (S := (T.S l).carrier) y)
    (T.injective_coords l) (T.support_eq l)

end LevelChains

end FusionFieldTheory.Handles.Tower
