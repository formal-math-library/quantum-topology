/-
The middle of a seam as a stabilised planar surface.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.BordismCells
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.ShiftSquare
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Stabilise.SurfaceObject
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Stabilise.SurfaceValue

/-!
# Planar surfaces at a seam

Every closed oriented surface is a vertex of the planar bordisms between the intervals of the
first two directions of a seam, in height zero, structured by positive linear maps.  Its
stabilisation is the product with the unit interval, the middle of a seam is the product with the
interval of radius one half, with the same framing, and moving the interval gives a path from
the one to the other.

## Main definitions and results

* `FusionFieldTheory.IsPlanarSeam`: the planar vertex, the middle vertex and the shift.
* `FusionFieldTheory.exists_planarSeamSurface`: every surface has these.
* `FusionFieldTheory.shiftHom`: the morphism of the shift, an isomorphism.
-/

open Bundle Module Set CategoryTheory Opposite Simplicial BordismB HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory

/-- The intervals of the first two directions of a seam, at the level of planar surfaces. -/
def planarSeamIntervals : ∀ i : Fin (0 + 2), IntSimplex (loopIndex 2 (zeroIndex 0) i).len 0 :=
  fun i => match i with
  | 0 => seamSurfaceIntervals 0
  | 1 => seamSurfaceIntervals 1

/-- A height zero point is between the intervals. -/
theorem between_planarSeamIntervals {v : Fin 2 → ℝ} (hv : v = 0) (i : Fin 2) :
    (planarSeamIntervals i).b 0 (ExtSimplex.vertex 0) < v i ∧
      v i < (planarSeamIntervals i).a (Fin.last _) (ExtSimplex.vertex 0) := by
  subst hv
  fin_cases i <;> exact ⟨show (-1 : ℝ) < 0 by norm_num, show (0 : ℝ) < 1 by norm_num⟩

/-- The intervals of a stabilised planar surface at a seam. -/
theorem prodIntervals_shiftedIntervals {l : ℕ} (c : Fin (l + 1) → ℝ) :
    prodIntervals (k := surfaceSteps) (fun i : Fin 2 => shiftedIntervals c i.castSucc) =
      shiftedIntervals fun _ => 0 := by
  refine funext fun i => ?_
  induction i using Fin.lastCases with
  | last =>
    rw [prodIntervals_last, show (Fin.last 2 : Fin 3) = 2 from rfl]
    exact shiftedIntervals_zero.symm
  | cast i => rw [prodIntervals_castSucc]; fin_cases i <;> rfl

variable {X X' Q Q' : Type} [TopologicalSpace X] [TopologicalSpace X']
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  {E' : X' → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E')]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E']
  {φ : Q → OrthonormalFrameB 2 E} {φ' : Q' → OrthonormalFrameB 3 E'} {u : Q → Q'}
  {Φ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E × ℝ → TotalSpace (EuclideanSpace ℝ (Fin 3)) E'}
  (hΦ : Stabilise.IsStabilisingIso Φ)

/-- Tuples of planar bordisms at equal levels. -/
theorem exists_tuple_heq {k k' : Fin 2 → ℕ} (hk : k = k') {l : ℕ}
    (I : ∀ i, IntSimplex (k' i) l)
    (p : StableStrTuple (EuclideanSpace ℝ (Fin 2)) E 2 2 1 k l) (hI : ∀ i, p.1.1 i ≍ I i) :
    ∃ p' : StableStrTuple (EuclideanSpace ℝ (Fin 2)) E 2 2 1 k' l,
      p ≍ p' ∧ p'.1.1 = I ∧ p'.1.2 = p.1.2 := by
  subst hk
  exact ⟨p, HEq.rfl, funext fun i => eq_of_heq (hI i), rfl⟩

/-- The intervals and the graph of a stabilised planar simplex. -/
theorem stabiliseLevel_data {l : ℕ}
    (p : (((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))) _⦋l⦌)
    (c : Fin (l + 1) → ℝ) (hI : ∀ i, p.1.1 i ≍ shiftedIntervals c (Fin.castSucc i)) :
    ((Stabilise.stabiliseLevel hΦ).app (op ⦋l⦌) p).1.1 = shiftedIntervals (fun _ => 0) ∧
      ((Stabilise.stabiliseLevel hΦ).app (op ⦋l⦌) p).1.2 0 =
        Stabilise.stabiliseGraph Φ (p.1.2 0) := by
  obtain ⟨p', hp, hpI, hpG⟩ := exists_tuple_heq
    (k' := fun i : Fin 2 => surfaceSteps i.castSucc) (funext fun i => by fin_cases i <;> rfl)
    (fun i => shiftedIntervals c i.castSucc) p hI
  rw [Stabilise.stabiliseLevel_app hΦ p p' hp]
  refine ⟨?_, congrArg (fun G => Stabilise.stabiliseGraph Φ G) (congrFun hpG 0)⟩
  change prodIntervals p'.1.1 = _
  rw [hpI, prodIntervals_shiftedIntervals]

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {r : ℕ}

/-- The planar vertex `p₀` is the surface `S`, embedded by `e` in height zero between the first
intervals of a seam and structured by positive linear maps; `(g', A')` is the framing that `Φ`
makes of them, `p` the middle vertex of a seam with this framing, and `σ` moves the last interval
from the unit interval to that of `p`. -/
def IsPlanarSeam (Φ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E × ℝ →
      TotalSpace (EuclideanSpace ℝ (Fin 3)) E') (φ : Q → OrthonormalFrameB 2 E)
    (φ' : Q' → OrthonormalFrameB 3 E') (o : Manifold.Orientation (𝓡 2) S)
    (e : S → (Fin r → ℝ) × (Fin 2 → ℝ))
    (p₀ : (((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))) _⦋0⦌)
    (g' : S → X') (A' : ∀ x, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E' (g' x))
    (p : (((oriented E').obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌)
    (σ : (((oriented E').obj (1 : ℕ)).obj (op surfaceLevel)) _⦋1⦌) : Prop :=
  (ContMDiff (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) ∞ e ∧ Function.Injective e ∧
    (∀ x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x)) ∧
    ∀ x, (e x).2 = 0) ∧
  (p₀.1.1 = planarSeamIntervals ∧ GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (p₀.1.2 0) =
    range fun x => Total.toInf ((e x).1, (e x).2, ExtSimplex.vertex (0 : Fin 1))) ∧
  (∃ (g : S → X) (A : ∀ x, ((Fin r → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] E (g x)), Continuous g ∧
    Continuous (fun z : S × ((Fin r → ℝ) × (Fin 2 → ℝ)) =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (g z.1) (A z.1 z.2)) ∧
    (∀ x (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) x)),
      b.orientation = o.toFun x → ∃ y : PositiveFrame φ, ∀ i,
        (⟨g x, A x (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x
          (b (Fin.cast finrank_euclideanSpace_fin.symm i)))⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin 2)) E) = ⟨y.proj, y.vec i⟩) ∧
    (∀ x v, ((Total.toInf ((e x).1, (e x).2, ExtSimplex.vertex (0 : Fin 1)),
        extendZeroProd r 2 (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x v)),
      (⟨g x, A x (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x v)⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin 2)) E)) ∈ p₀.1.2 0) ∧
    ∀ x v c, (⟨g' x, A' x (v, c)⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E') =
      Φ (⟨g x, A x v⟩, c)) ∧
  IsFraming φ' o e g' A' ∧
  (p.1.1 = seamSurfaceIntervals ∧
    p.1.2 0 = productGraph (l := 0) (fun _ => e) seamSurfaceIntervals (fun q => g' q.2.1)
      (fun q => A' q.2.1) ∧ IsSurface φ' p o e) ∧
  (σ.1.1 = shiftedIntervals ![0, 1] ∧
    σ.1.2 0 = movingGraph (fun _ => e) (fun q => g' q.2) (fun q => A' q.2) (fun _ => 0)
      (shiftedIntervals ![0, 1]) ∧ IsBetween σ)

section Existence

variable [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 2) Q]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  [MulAction (Matrix.rotationGroup 3) Q']
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E'] {pr : Q → X}

include hΦ in
/-- **Every surface is a planar surface at a seam.** -/
theorem exists_planarSeamSurface
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 2 :
      Matrix.rotationGroup 2 →* Matrix.orthogonalGroup (Fin 2) ℝ) pr φ)
    (hframe : ∀ q, Stabilise.IsStabilisedFrame Φ (φ q) (φ' (u q))) (L : ClosedOrientedManifold 2) :
    ∃ (r : ℕ) (e : L.carrier → (Fin r → ℝ) × (Fin 2 → ℝ))
      (p₀ : (((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))) _⦋0⦌)
      (g' : L.carrier → X') (A' : ∀ x, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E' (g' x))
      (p : (((oriented E').obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌)
      (σ : (((oriented E').obj (1 : ℕ)).obj (op surfaceLevel)) _⦋1⦌),
      IsPlanarSeam Φ φ φ' L.orientation e p₀ g' A' p σ := by
  obtain ⟨r, f, hf, hemb, hdf⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 2) (M := L.carrier)
  let Λ : EuclideanSpace ℝ (Fin r) →L[ℝ] (Fin r → ℝ) × (Fin 2 → ℝ) :=
    (EuclideanSpace.equiv (Fin r) ℝ).toContinuousLinearMap.prod 0
  have hΛ : Function.Injective Λ := fun a b h =>
    (EuclideanSpace.equiv (Fin r) ℝ).injective (congrArg Prod.fst h)
  have he : ContMDiff (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) ∞ (Λ ∘ f) := Λ.contMDiff.comp hf
  have hd : ∀ y,
      Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) (Λ ∘ f) y) := fun y =>
    injective_mfderiv_linear_comp Λ hΛ (hf.mdifferentiableAt (by simp)) (hdf y)
  have hei := hΛ.comp hemb.injective
  have he0 : ∀ y, ((Λ ∘ f) y).2 = 0 := fun _ => rfl
  obtain ⟨p₀, g, A, hI, hsupp, hg, hA, hpos, hmem⟩ := Stabilise.exists_surfaceVertex hφ
    L.orientation he hei hd (k := fun i : Fin (0 + 2) => (loopIndex 2 (zeroIndex 0) i).len)
    (funext fun i => by fin_cases i <;> rfl) planarSeamIntervals
    fun x i => between_planarSeamIntervals (he0 x) i
  obtain ⟨g', A', hg', hA', hfr, hval⟩ :=
    Stabilise.exists_framing_stabilise hΦ hframe L.orientation hg A hA hpos
  have hF : IsFraming φ' L.orientation (Λ ∘ f) g' A' := ⟨hg', hA', hfr⟩
  obtain ⟨p, hpI, hpG, hp⟩ := exists_seamSurfaceVertex he hei hd he0 hF
  obtain ⟨σ, hσI, hσG, hσb⟩ := exists_movingSimplex (H := fun _ => Λ ∘ f)
    (he.comp contMDiff_snd) (fun _ => hei)
    ((isCompact_range (continuous_fst.comp he.continuous)).isBounded.subset
      (range_subset_iff.2 fun q => mem_range_self q.2))
    (fun _ x i => by simp only [he0 x, Pi.zero_apply, abs_zero, zero_lt_one])
    (g := fun q => g' q.2) (A := fun q => A' q.2)
    (hg'.comp continuous_snd)
    (hA'.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)) (φ := φ')
    (fun _ => hF) (l := 1) ![0, 1] fun _ => 0
  exact ⟨r, _, p₀, g', A', p, σ, ⟨he, hei, hd, he0⟩, ⟨hI, hsupp⟩,
    ⟨g, A, hg, hA, hpos, hmem, hval⟩, hF, ⟨hpI, hpG, hp⟩, hσI, hσG, hσb⟩

end Existence

variable {o : Manifold.Orientation (𝓡 2) S} {e : S → (Fin r → ℝ) × (Fin 2 → ℝ)}
  {p₀ : (((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))) _⦋0⦌}
  {g' : S → X'} {A' : ∀ x, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E' (g' x)}
  {p : (((oriented E').obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌}
  {σ : (((oriented E').obj (1 : ℕ)).obj (op surfaceLevel)) _⦋1⦌}

/-- The planar vertex is a closed cell. -/
theorem IsPlanarSeam.hasUnitFaces_planar (h : IsPlanarSeam Φ φ φ' o e p₀ g' A' p σ) :
    closedCells.HasUnitFaces 2 (n := 0) (planar E) (zeroIndex 0) p₀ := by
  obtain ⟨⟨-, -, -, he0⟩, ⟨hI, hsupp⟩, -⟩ := h
  refine hasUnitFaces_of_avoids (k := 2) (K := zeroIndex 0) fun y hy i hi j => ?_
  obtain ⟨x, rfl⟩ := hsupp.le hy
  rw [hI]
  obtain ⟨h0, h1⟩ := between_planarSeamIntervals (he0 x) i
  rcases (show (j : ℕ) = 0 ∨ (j : ℕ) = 1 by
    have : (j : ℕ) < 1 + 1 := lt_of_lt_of_eq j.2 (by fin_cases i <;> rfl)
    omega) with hj | hj
  · obtain rfl : j = 0 := Fin.ext hj
    exact Or.inr h0.le
  · obtain rfl : j = Fin.last _ := Fin.ext (hj.trans (by fin_cases i <;> rfl))
    exact Or.inl h1.le

include hΦ in
/-- The intervals and the graph of the stabilised vertex. -/
theorem IsPlanarSeam.stabilised (h : IsPlanarSeam Φ φ φ' o e p₀ g' A' p σ) :
    ((Stabilise.stabiliseLevel hΦ).app (op ⦋0⦌) p₀).1.1 = shiftedIntervals (fun _ => 0) ∧
      ((Stabilise.stabiliseLevel hΦ).app (op ⦋0⦌) p₀).1.2 0 =
        movingGraph (fun _ => e) (fun q => g' q.2) (fun q => A' q.2) (fun _ => 0)
          (shiftedIntervals fun _ => 0) := by
  obtain ⟨⟨-, -, hd, -⟩, ⟨hI, hsupp⟩, ⟨g, A, -, -, -, hmem, hval⟩, -⟩ := h
  have hI' : ∀ i, p₀.1.1 i ≍ shiftedIntervals (fun _ : Fin 1 => (0 : ℝ)) (Fin.castSucc i) := by
    intro i
    rw [hI]
    fin_cases i <;> exact heq_of_eq ((IntSimplex.spatial_id _).symm.trans
      (congrArg (IntSimplex.spatial · _) (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)))
  refine ⟨(stabiliseLevel_data hΦ p₀ _ hI').1, ?_⟩
  obtain ⟨p', hp, hpI, hpG⟩ := exists_tuple_heq
    (k' := fun i : Fin 2 => surfaceSteps i.castSucc) (funext fun i => by fin_cases i <;> rfl)
    _ p₀ hI'
  rw [Stabilise.stabiliseLevel_app hΦ p₀ p' hp]
  refine (Stabilise.stabiliseTuple_graph_eq hΦ p' hd (by rw [congrFun hpG 0]; exact hsupp) A
    (fun x v => by rw [congrFun hpG 0]; exact hmem x v) A' hval).trans ?_
  rw [hpI, prodIntervals_shiftedIntervals]
  rfl

include hΦ in
/-- The shift goes from the stabilised vertex to the middle of the seam. -/
theorem IsPlanarSeam.ends (h : IsPlanarSeam Φ φ φ' o e p₀ g' A' p σ) :
    StableStrTuple.spatial (fun _ : Fin 1 => (0 : Fin 2)) σ =
        (Stabilise.stabiliseLevel hΦ).app (op ⦋0⦌) p₀ ∧
      StableStrTuple.spatial (fun _ : Fin 1 => (1 : Fin 2)) σ = p := by
  obtain ⟨hI₀, hG₀⟩ := h.stabilised hΦ
  obtain ⟨-, -, -, -, ⟨hpI, hpG, -⟩, hσI, hσG, -⟩ := h
  have key : ∀ (i : Fin 2) (q : (((oriented E').obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌),
      q.1.1 = shiftedIntervals (fun _ => (![0, 1] : Fin 2 → ℝ) i) →
      q.1.2 0 = movingGraph (fun _ => e) (fun q => g' q.2) (fun q => A' q.2) (fun _ => 0) q.1.1 →
      StableStrTuple.spatial (fun _ : Fin 1 => i) σ = q := by
    intro i q hqI hqG
    have hI : (fun j => (σ.1.1 j).spatial fun _ : Fin 1 => i) = q.1.1 :=
      ((congrArg (fun (I : ∀ j : Fin 3, IntSimplex (surfaceSteps j) 1) j =>
        (I j).spatial fun _ : Fin 1 => i) hσI).trans (spatial_shiftedIntervals _ _)).trans
        hqI.symm
    refine Subtype.ext (Prod.ext hI (funext fun β => ?_))
    obtain rfl : β = 0 := Subsingleton.elim (α := Fin 1) _ _
    refine ((congrArg (GraphInf.map _ ⁻¹' ·) hσG).trans (preimage_movingGraph _ _ _)).trans ?_
    rw [spatial_shiftedIntervals, hqG, hqI]
    rfl
  exact ⟨key 0 _ hI₀ (hI₀ ▸ hG₀),
    key 1 p (hpI.trans shiftedIntervals_one.symm) (by rw [hpG, hpI]; rfl)⟩

/-- The morphism of the shift, from the stabilised planar surface to the middle of the seam. -/
def shiftHom (h : IsPlanarSeam Φ φ φ' o e p₀ g' A' p σ)
    (hp : closedCells.HasUnitFaces 2 (oriented E') (zeroIndex 1) p) :
    hoCat.mk (surfaceObj ((Stabilise.stabiliseLevel hΦ).app (op ⦋0⦌) p₀)
        (Stabilise.hasUnitFaces_stabiliseLevel hΦ h.hasUnitFaces_planar)) ⟶
      hoCat.mk (surfaceObj p hp) :=
  pathHom (familyLift 2 (oriented E') (zeroIndex 1) (SSet.yonedaEquiv.symm σ)
      (hasUnitFaceFamily_of_between h.2.2.2.2.2.2.2))
    (intervalVertex_comp_familyLift_symm _ 0 (h.ends hΦ).1 _)
    (intervalVertex_comp_familyLift_symm _ 1 (h.ends hΦ).2 _)

/-- The morphism of the shift is an isomorphism. -/
instance isIso_shiftHom (h : IsPlanarSeam Φ φ φ' o e p₀ g' A' p σ)
    (hp : closedCells.HasUnitFaces 2 (oriented E') (zeroIndex 1) p) :
    IsIso (shiftHom hΦ h hp) :=
  isIso_pathHom _ _ _

end FusionFieldTheory
