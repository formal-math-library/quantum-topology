/-
Moving surfaces in a moving interval of the last direction.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.PathSquare
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.SeamIntervals
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.SurfaceSimplices
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.Surfaces
import Canon.Lemmas.Bordism.Higher.ProductInterval
import Canon.Lemmas.FusionFieldTheory.ClosedCells.FamilyLift

/-!
# Shifting a moving surface

A family of framed surfaces with framings that do not depend on the height, read at an affine
function of the time, and the interval of length one in the last direction, moved by another
affine function of the time between the unit interval and the middle interval of a seam, make a
simplex of products at every dimension; its faces are the simplices of the restricted functions.
So moving the surface commutes with shifting the interval: the square of the two kinds of paths
commutes.

## Main definitions and results

* `FusionFieldTheory.movingGraph`, `FusionFieldTheory.shiftedIntervals`: graph and intervals.
* `FusionFieldTheory.exists_movingSimplex`: the simplices.
* `FusionFieldTheory.pathHom_comp_pathHom_shift`: **the square commutes.**
-/

open Bundle Module Set CategoryTheory Opposite Simplicial MonoidalCategory
  CartesianMonoidalCategory HigherBord HigherCat HigherCat.NUpleSimplicialSpace
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory

/-- The affine function on the extended simplex with given values at the vertices. -/
def weight {l : ℕ} (d : Fin (l + 1) → ℝ) (s : ExtSimplex l) : ℝ :=
  ∑ j, d j * s.1 j

/-- The affine function pulled back along a map of vertices. -/
theorem weight_map {m l : ℕ} (d : Fin (l + 1) → ℝ) (f : Fin (m + 1) → Fin (l + 1))
    (s : ExtSimplex m) : weight d (ExtSimplex.map f s) = weight (d ∘ f) s := by
  simp only [weight, ExtSimplex.map_val, ExtSimplex.pushforward_apply, Finset.mul_sum]
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := f)]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i hi => by
    rw [Function.comp_apply, (Finset.mem_filter.1 hi).2]

/-- The affine function with one value at all vertices is constant. -/
theorem weight_const {l : ℕ} (b : ℝ) (s : ExtSimplex l) :
    weight (fun _ : Fin (l + 1) => b) s = b := by
  rw [weight, ← Finset.mul_sum, ExtSimplex.sum_eq_one, mul_one]

/-- The affine function `0`, `1` on the interval is the time. -/
theorem weight_zero_one (v : Fin 1 → ℝ) : weight ![0, 1] (timePoint v) = v 0 := by
  simp [weight, timePoint, Fin.sum_univ_two]

/-- The affine function depends smoothly on the time. -/
theorem contDiff_weight {l : ℕ} (d : Fin (l + 1) → ℝ) :
    ContDiff ℝ ∞ fun v : Fin l → ℝ => weight d (timePoint v) :=
  ContDiff.sum fun j _ => contDiff_const.mul ((contDiff_pi.1 contDiff_timePoint) j)

/-- The intervals of the first two directions of a seam and, in the last, the interval of length
one moved by `-1/2` times the affine function `c`. -/
def shiftedIntervals {l : ℕ} (c : Fin (l + 1) → ℝ) : ∀ i : Fin 3, IntSimplex (surfaceSteps i) l :=
  fun i => match i with
  | 0 => (seamSurfaceIntervals 0).spatial fun _ => 0
  | 1 => (seamSurfaceIntervals 1).spatial fun _ => 0
  | 2 =>
    { a _ s := -(1 / 2) * weight c s
      b _ s := 1 + -(1 / 2) * weight c s
      smooth_a _ := ⟨fun x => -(1 / 2) * ∑ j, c j * x j, by fun_prop, fun _ => rfl⟩
      smooth_b _ := ⟨fun x => 1 + -(1 / 2) * ∑ j, c j * x j, by fun_prop, fun _ => rfl⟩
      lt _ _ := lt_add_of_pos_left _ one_pos
      a_mono _ _ _ _ := le_rfl
      b_mono _ _ _ _ := le_rfl }

/-- The intervals restricted along a map of vertices. -/
theorem spatial_shiftedIntervals {m l : ℕ} (c : Fin (l + 1) → ℝ)
    (f : Fin (m + 1) → Fin (l + 1)) :
    (fun i => (shiftedIntervals c i).spatial f) = shiftedIntervals (c ∘ f) := by
  funext i
  refine IntSimplex.ext (funext fun j => funext fun s => ?_) (funext fun j => funext fun s => ?_)
    <;> fin_cases i
  all_goals simp only [IntSimplex.spatial, shiftedIntervals, weight_map]
  all_goals rw [ExtSimplex.eq_vertex_zero (ExtSimplex.map _ (ExtSimplex.map f s)),
    ExtSimplex.eq_vertex_zero (ExtSimplex.map _ s)]

/-- At the value one the intervals are those of the middle of a seam. -/
theorem shiftedIntervals_one :
    shiftedIntervals (fun _ : Fin 1 => (1 : ℝ)) = seamSurfaceIntervals := by
  funext i
  refine IntSimplex.ext (funext fun j => funext fun s => ?_) (funext fun j => funext fun s => ?_)
    <;> fin_cases i
  all_goals first
    | exact congrArg _ ((ExtSimplex.eq_vertex_zero _).trans (ExtSimplex.eq_vertex_zero _).symm)
    | (simp only [shiftedIntervals, seamSurfaceIntervals, weight_const]; norm_num)

/-- At the value zero the last interval is the unit interval. -/
theorem shiftedIntervals_zero {l : ℕ} :
    shiftedIntervals (fun _ : Fin (l + 1) => (0 : ℝ)) 2 = IntSimplex.unit _ l := by
  refine IntSimplex.ext (funext fun j => funext fun s => ?_) (funext fun j => funext fun s => ?_)
    <;> simp [shiftedIntervals, IntSimplex.unit, weight_const]

section Graph

variable {X : Type} {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  {r l : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- The product of the family `H`, structured by `A` at every height, at the time `d`. -/
def movingGraph (H : (Fin 1 → ℝ) → S → (Fin r → ℝ) × (Fin 2 → ℝ)) (g : (Fin 1 → ℝ) × S → X)
    (A : ∀ q, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E (g q)) (d : Fin (l + 1) → ℝ)
    (I : ∀ i : Fin 3, IntSimplex (surfaceSteps i) l) :
    Set (GraphInf (EuclideanSpace ℝ (Fin 3)) E 3 l) :=
  productGraph (fun v => H fun _ => weight d (timePoint v)) I
    (fun q => g (fun _ => weight d (timePoint q.1), q.2.1))
    fun q => A (fun _ => weight d (timePoint q.1), q.2.1)

variable {H : (Fin 1 → ℝ) → S → (Fin r → ℝ) × (Fin 2 → ℝ)} {g : (Fin 1 → ℝ) × S → X}
  {A : ∀ q, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E (g q)}

/-- The points of the moving product, by their time, height and point of the surface. -/
theorem mem_movingGraph_iff {d : Fin (l + 1) → ℝ}
    {I : ∀ i : Fin 3, IntSimplex (surfaceSteps i) l}
    {z : GraphInf (EuclideanSpace ℝ (Fin 3)) E 3 l} :
    z ∈ movingGraph H g A d I ↔
      ∃ (t : Fin 1 → ℝ) (h : ℝ) (x : S) (u : EuclideanSpace ℝ (Fin 2)) (c : ℝ),
      (t = fun _ => weight d z.1.1.2.2) ∧
      (I 2).a 0 z.1.1.2.2 < h ∧ h < (I 2).b (Fin.last _) z.1.1.2.2 ∧
      ((z.1.1.1, z.1.1.2.1) : (ℕ → ℝ) × (Fin 3 → ℝ)) =
        extendZeroProd r 3 (withHeight r (H t x, h)) ∧
      z.1.2 = extendZeroProd r 3 (withHeight r (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ))
        (H t) x u, c)) ∧
      z.2 = (⟨g (t, x), A (t, x)
        (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) (H t) x u, c)⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 3)) E) := by
  constructor
  · rintro ⟨⟨v, x, h⟩, ⟨h₁, h₂⟩, u, c, rfl⟩
    exact ⟨_, h, x, u, c, rfl, h₁, h₂, rfl, rfl, rfl⟩
  · obtain ⟨⟨⟨p, y, s⟩, w⟩, a⟩ := z
    rintro ⟨_, h, x, u, c, rfl, h₁, h₂, hy, hw, ha⟩
    rw [← timePoint_tail s] at h₁ h₂ hy hw ha ⊢
    exact ⟨(_, x, h), ⟨h₁, h₂⟩, u, c, Prod.ext (Prod.ext (Prod.ext (congrArg Prod.fst hy).symm
      (Prod.ext (congrArg Prod.snd hy).symm rfl)) hw.symm) ha.symm⟩

/-- The moving product restricted along a map of vertices. -/
theorem preimage_movingGraph (d : Fin (l + 1) → ℝ)
    (I : ∀ i : Fin 3, IntSimplex (surfaceSteps i) l) {m : ℕ} (f : Fin (m + 1) → Fin (l + 1)) :
    GraphInf.map f ⁻¹' movingGraph H g A d I =
      movingGraph H g A (d ∘ f) fun i => (I i).spatial f := by
  ext z
  rw [mem_preimage, mem_movingGraph_iff, mem_movingGraph_iff]
  refine exists_congr fun t => exists_congr fun h => exists_congr fun x => exists_congr fun u =>
    exists_congr fun c => and_congr ?_ Iff.rfl
  rw [← weight_map]
  rfl

/-- Two moving products that agree between two intervals at constant times agree between all. -/
theorem movingGraph_congr {r' : ℕ} {S' : Type} [TopologicalSpace S']
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S']
    {H' : (Fin 1 → ℝ) → S' → (Fin r' → ℝ) × (Fin 2 → ℝ)} {g' : (Fin 1 → ℝ) × S' → X}
    {A' : ∀ q, ((Fin r' → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E (g' q)} {b b' : ℝ}
    {I₀ : ∀ i : Fin 3, IntSimplex (surfaceSteps i) 0}
    (h : movingGraph H g A (fun _ : Fin 1 => b) I₀ = movingGraph H' g' A' (fun _ : Fin 1 => b') I₀)
    (I : ∀ i : Fin 3, IntSimplex (surfaceSteps i) l) :
    movingGraph H g A (fun _ => b) I = movingGraph H' g' A' (fun _ => b') I := by
  suffices key : ∀ {k k' : ℕ} {T T' : Type} [TopologicalSpace T] [TopologicalSpace T']
      [ChartedSpace (EuclideanSpace ℝ (Fin 2)) T] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) T']
      {K : (Fin 1 → ℝ) → T → (Fin k → ℝ) × (Fin 2 → ℝ)}
      {K' : (Fin 1 → ℝ) → T' → (Fin k' → ℝ) × (Fin 2 → ℝ)} {f : (Fin 1 → ℝ) × T → X}
      {f' : (Fin 1 → ℝ) × T' → X} {B : ∀ q, ((Fin k → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E (f q)}
      {B' : ∀ q, ((Fin k' → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E (f' q)} {a a' : ℝ},
      movingGraph K f B (fun _ : Fin 1 => a) I₀ ⊆
          movingGraph K' f' B' (fun _ : Fin 1 => a') I₀ →
        movingGraph K f B (fun _ => a) I ⊆ movingGraph K' f' B' (fun _ => a') I from
    Subset.antisymm (key h.le) (key h.ge)
  intro k k' T T' _ _ _ _ K K' f f' B B' a a' hKK z hz
  obtain ⟨t, η, x, u, c, ht, h₁, h₂, hy, hw, ha⟩ := mem_movingGraph_iff.1 hz
  obtain rfl : t = fun _ => a := ht.trans (funext fun _ => weight_const _ _)
  -- the same point at a height between the given intervals
  let s₀ : ExtSimplex 0 := ExtSimplex.vertex 0
  obtain ⟨η₀, hη₀, hη₀'⟩ := exists_between
    (((I₀ 2).a_mono 0 (Fin.last _) (Fin.zero_le _) s₀).trans_lt ((I₀ 2).lt _ s₀))
  let y₀ := extendZeroProd k 3 (withHeight k (K (fun _ => a) x, η₀))
  have hmem : (((y₀.1, y₀.2, s₀), z.1.2), z.2) ∈ movingGraph K' f' B' (fun _ : Fin 1 => a') I₀ :=
    hKK (mem_movingGraph_iff.2 ⟨_, η₀, x, u, c, funext fun _ => (weight_const _ _).symm,
      hη₀, hη₀', rfl, hw, ha⟩)
  obtain ⟨t', η₁, x', u', c', ht', -, -, hy', hw', ha'⟩ := mem_movingGraph_iff.1 hmem
  obtain rfl : t' = fun _ => a' := ht'.trans (funext fun _ => weight_const _ _)
  refine mem_movingGraph_iff.2 ⟨_, η, x', u', c', funext fun _ => (weight_const _ _).symm,
    h₁, h₂, ?_, ?_, ?_⟩
  · refine hy.trans (Prod.ext (congrArg Prod.fst hy' :) ?_)
    change (withHeight k (K (fun _ => a) x, η)).2 = (withHeight k' (K' (fun _ => a') x', η)).2
    have h3 := congrArg (fun w : (ℕ → ℝ) × (Fin 3 → ℝ) => w.2) hy'
    change (withHeight k (K (fun _ => a) x, η₀)).2 =
      (withHeight k' (K' (fun _ => a') x', η₁)).2 at h3
    rw [withHeight_snd, withHeight_snd] at h3 ⊢
    funext i
    fin_cases i
    · exact congrFun h3 0
    · exact congrFun h3 1
    · rfl
  · exact hw'
  · exact ha'

end Graph

variable {X Q : Type} [TopologicalSpace X]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]

/-- A simplex between the intervals of the first two directions is a family of cells with unit
faces. -/
theorem hasUnitFaceFamily_of_between {l : ℕ}
    {σ : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋l⦌} (hσ : IsBetween σ) :
    HasUnitFaceFamily 2 (oriented E) (zeroIndex 1) (SSet.yonedaEquiv.symm σ) := by
  intro L ψ i hi hψ
  refine SSet.yonedaEquiv.injective ?_
  simp only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  exact map_eq_map_unit_of_avoids hσ.avoidsIntervals L ψ i hi hψ

/-- The closed cells of a simplex restricted to a face are those of the face. -/
theorem map_comp_familyLift {m l : ℕ}
    {σ : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋l⦌}
    (h : HasUnitFaceFamily 2 (oriented E) (zeroIndex 1) (SSet.yonedaEquiv.symm σ))
    (f : ⦋m⦌ ⟶ ⦋l⦌) {τ : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋m⦌}
    (hτ : StableStrTuple.spatial f.toOrderHom σ = τ)
    (h' : HasUnitFaceFamily 2 (oriented E) (zeroIndex 1) (SSet.yonedaEquiv.symm τ)) :
    SSet.stdSimplex.map f ≫ familyLift 2 (oriented E) (zeroIndex 1) _ h =
      familyLift 2 (oriented E) (zeroIndex 1) _ h' := by
  have e : SSet.stdSimplex.map f ≫ SSet.yonedaEquiv.symm σ = SSet.yonedaEquiv.symm τ :=
    (SSet.yonedaEquiv_symm_naturality_left f σ).trans (congrArg SSet.yonedaEquiv.symm hτ)
  have hs : HasFaceFamily 2 ((oriented E).map (SegalGamma.unitHom (1 : ℕ))) (zeroIndex 1)
      (SSet.stdSimplex.map f ≫ SSet.yonedaEquiv.symm σ)
      (SSet.stdSimplex.map f ≫ SSet.yonedaEquiv.symm σ ≫
        ((oriented E).map (SegalGamma.zeroHom (1 : ℕ))).app _) := by
    rw [← Category.assoc, e]
    exact h'
  exact (comp_relFamilyLift _ 2 _ _ _ _ h hs).trans (relFamilyLift_congr 2 _ _ e
    ((Category.assoc _ _ _).symm.trans (congrArg
      (fun γ => γ ≫ ((oriented E).map (SegalGamma.zeroHom (1 : ℕ))).app _) e)) hs h')

/-- The closed cells of an edge start and end at those of its ends. -/
theorem intervalVertex_comp_familyLift_symm
    {σ : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋1⦌}
    (h : HasUnitFaceFamily 2 (oriented E) (zeroIndex 1) (SSet.yonedaEquiv.symm σ)) (i : Fin 2)
    {p : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌}
    (hσp : StableStrTuple.spatial (fun _ : Fin 1 => i) σ = p)
    (hp : closedCells.HasUnitFaces 2 (oriented E) (zeroIndex 1) p) :
    intervalVertex i ≫ familyLift 2 (oriented E) (zeroIndex 1) _ h =
      SSet.const (surfaceObj p hp) :=
  by
  have hi : (intervalVertex i : (Δ[0] : SSet.{0}) ⟶ Δ[1]) =
      SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) := by
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_map]
    rfl
  have e : intervalVertex i ≫ SSet.yonedaEquiv.symm σ = SSet.const p := by
    rw [hi, SSet.yonedaEquiv_symm_naturality_left, SSet.yonedaEquiv_symm_zero]
    exact congrArg SSet.const hσp
  exact (SSet.const_comp _ _).trans (congrArg SSet.const
    (familyLift_app_vertex 2 (oriented E) (zeroIndex 1) _ h _ p
      (eq_of_const_eq ((SSet.const_comp _ _).symm.trans e)) hp))

variable {φ : Q → OrthonormalFrameB 3 E} [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup 3) Q] [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [CompactSpace S] {o : Manifold.Orientation (𝓡 2) S} {r : ℕ}
  {H : (Fin 1 → ℝ) → S → (Fin r → ℝ) × (Fin 2 → ℝ)}
  (hH : ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 2)) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) ∞
    (fun q : (Fin 1 → ℝ) × S => H q.1 q.2))
  (hinj : ∀ t, Function.Injective (H t))
  (hbdd : Bornology.IsBounded (range fun q : (Fin 1 → ℝ) × S => (H q.1 q.2).1))
  (hbtw : ∀ t x i, |(H t x).2 i| < 1)
  {g : (Fin 1 → ℝ) × S → X} (hg : Continuous g)
  {A : ∀ q, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E (g q)}
  (hA : Continuous fun z : ((Fin 1 → ℝ) × S) × (((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ) =>
    TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (g z.1) (A z.1 z.2))
  (hfr : ∀ t, IsFraming φ o (H t) (fun x => g (t, x)) fun x => A (t, x))

include hH hinj hbdd hbtw hg hA hfr in
omit [TopologicalSpace Q] in
/-- **The simplices of a moving surface in a moving interval.** -/
theorem exists_movingSimplex {l : ℕ} (c d : Fin (l + 1) → ℝ) :
    ∃ σ : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋l⦌,
      σ.1.1 = shiftedIntervals c ∧
      σ.1.2 0 = movingGraph H g A d (shiftedIntervals c) ∧ IsBetween σ := by
  have hw : ContMDiff (𝓘(ℝ, Fin l → ℝ).prod (𝓡 2)) 𝓘(ℝ, Fin 1 → ℝ) ∞
      (fun q : (Fin l → ℝ) × S => fun _ : Fin 1 => weight d (timePoint q.1)) :=
    (contDiff_pi.2 fun _ => contDiff_weight d).contMDiff.comp contMDiff_fst
  have hd : ∀ t x,
      Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) (H t) x) := fun t x =>
    (injective_iff_map_eq_zero _).2 fun u hu => ((hfr t).eq_zero x u 0 (by
      rw [hu]
      exact map_zero _)).1
  have hbox : ∀ (i : Fin 2) t x, -1 < (H t x).2 i ∧ (H t x).2 i < 1 := fun i t x =>
    abs_lt.1 (hbtw t x i)
  exact exists_surfaceSimplex (H := fun v => H fun _ => weight d (timePoint v))
    (hH.comp (hw.prodMk contMDiff_snd)) (fun _ => hinj _) (fun _ => hd _) (shiftedIntervals c)
    (hbdd.subset (range_subset_iff.2 fun q => ⟨(fun _ => weight d (timePoint q.1), q.2), rfl⟩))
    (fun _ x => hbox 0 _ x) (fun _ x => hbox 1 _ x)
    (hg.comp ((hw.continuous.comp (continuous_fst.prodMk
      (continuous_fst.comp continuous_snd))).prodMk (continuous_fst.comp continuous_snd)))
    (fun q => A (fun _ => weight d (timePoint q.1), q.2.1))
    (hA.comp (((hw.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_fst.comp (continuous_snd.comp continuous_fst)))).prodMk
        (continuous_fst.comp (continuous_snd.comp continuous_fst))).prodMk continuous_snd))
    fun q u v => (hfr _).eq_zero q.2.1 u v

/-- The vertices of the square as those of the tetrahedron. -/
def squareVertex : Fin 2 × Fin 2 →o Fin 4 where
  toFun x := ![![0, 2], ![1, 3]] x.1 x.2
  monotone' := by decide

/-- The square as a part of the tetrahedron. -/
def squareToTetrahedron : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ Δ[3] where
  app _ := ↾fun x => SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    (squareVertex.comp ((SSet.stdSimplex.objEquiv x.1).toOrderHom.prod
      (SSet.stdSimplex.objEquiv x.2).toOrderHom)))
  naturality _ _ _ := rfl

/-- The sides of the square as edges of the tetrahedron. -/
theorem lift_comp_squareToTetrahedron (v : Fin 2) :
    lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v)) (𝟙 Δ[1]) ≫ squareToTetrahedron =
        SSet.stdSimplex.map (SimplexCategory.Hom.mk
          (squareVertex.comp ((OrderHom.const (Fin 2) v).prod OrderHom.id))) ∧
      lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v)) ≫ squareToTetrahedron =
        SSet.stdSimplex.map (SimplexCategory.Hom.mk
          (squareVertex.comp (OrderHom.id.prod (OrderHom.const (Fin 2) v)))) := by
  constructor <;>
  · refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_map]
    exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl))

include hH hinj hbdd hbtw hg hA hfr in
omit [TopologicalSpace Q] in
/-- **Moving a surface commutes with shifting the interval.** The paths of the moving surface in
the unit interval and in the middle interval of the seam are conjugate by the shifts at the two
ends. -/
theorem pathHom_comp_pathHom_shift
    {σl σt σq σr : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋1⦌}
    (hlI : σl.1.1 = shiftedIntervals fun _ => 0)
    (hlG : σl.1.2 0 = movingGraph H g A ![0, 1] (shiftedIntervals fun _ => 0))
    (hrI : σr.1.1 = shiftedIntervals fun _ => 1)
    (hrG : σr.1.2 0 = movingGraph H g A ![0, 1] (shiftedIntervals fun _ => 1))
    (hqI : σq.1.1 = shiftedIntervals ![0, 1])
    (hqG : σq.1.2 0 = movingGraph H g A (fun _ => 0) (shiftedIntervals ![0, 1]))
    (htI : σt.1.1 = shiftedIntervals ![0, 1])
    (htG : σt.1.2 0 = movingGraph H g A (fun _ => 1) (shiftedIntervals ![0, 1]))
    (hl : HasUnitFaceFamily 2 (oriented E) (zeroIndex 1) (SSet.yonedaEquiv.symm σl))
    (ht : HasUnitFaceFamily 2 (oriented E) (zeroIndex 1) (SSet.yonedaEquiv.symm σt))
    (hq : HasUnitFaceFamily 2 (oriented E) (zeroIndex 1) (SSet.yonedaEquiv.symm σq))
    (hr : HasUnitFaceFamily 2 (oriented E) (zeroIndex 1) (SSet.yonedaEquiv.symm σr))
    {a b c d : (closedCells 2 (n := 1) (oriented E)).Obj}
    (hl₀ : intervalVertex 0 ≫ familyLift 2 (oriented E) (zeroIndex 1) _ hl = SSet.const a)
    (hl₁ : intervalVertex 1 ≫ familyLift 2 (oriented E) (zeroIndex 1) _ hl = SSet.const c)
    (ht₀ : intervalVertex 0 ≫ familyLift 2 (oriented E) (zeroIndex 1) _ ht = SSet.const c)
    (ht₁ : intervalVertex 1 ≫ familyLift 2 (oriented E) (zeroIndex 1) _ ht = SSet.const d)
    (hq₀ : intervalVertex 0 ≫ familyLift 2 (oriented E) (zeroIndex 1) _ hq = SSet.const a)
    (hq₁ : intervalVertex 1 ≫ familyLift 2 (oriented E) (zeroIndex 1) _ hq = SSet.const b)
    (hr₀ : intervalVertex 0 ≫ familyLift 2 (oriented E) (zeroIndex 1) _ hr = SSet.const b)
    (hr₁ : intervalVertex 1 ≫ familyLift 2 (oriented E) (zeroIndex 1) _ hr = SSet.const d) :
    pathHom _ hq₀ hq₁ ≫ pathHom _ hr₀ hr₁ = pathHom _ hl₀ hl₁ ≫ pathHom _ ht₀ ht₁ := by
  obtain ⟨τ, hI, hG, hb⟩ := exists_movingSimplex hH hinj hbdd hbtw hg hA hfr
    ![0, 1, 0, 1] ![0, 0, 1, 1]
  have side : ∀ (f : (⦋1⦌ : SimplexCategory) ⟶ ⦋3⦌)
      (σ : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋1⦌) {c' d' : Fin 2 → ℝ},
      σ.1.1 = shiftedIntervals c' → σ.1.2 0 = movingGraph H g A d' (shiftedIntervals c') →
      (![0, 1, 0, 1] : Fin 4 → ℝ) ∘ f.toOrderHom = c' →
      (![0, 0, 1, 1] : Fin 4 → ℝ) ∘ f.toOrderHom = d' →
      StableStrTuple.spatial f.toOrderHom τ = σ := by
    rintro f σ _ _ hσI hσG rfl rfl
    refine Subtype.ext (Prod.ext ?_ (funext fun β => ?_))
    · exact ((congrArg (fun I i => (I i).spatial f.toOrderHom) hI).trans
        (spatial_shiftedIntervals _ _)).trans hσI.symm
    · obtain rfl : β = 0 := Subsingleton.elim (α := Fin 1) _ _
      refine Eq.trans ?_ hσG.symm
      refine ((congrArg (GraphInf.map f.toOrderHom ⁻¹' ·) hG).trans
        (preimage_movingGraph _ _ _)).trans ?_
      rw [spatial_shiftedIntervals]
  refine pathHom_comp_pathHom_of_square
    (squareToTetrahedron ≫
      familyLift 2 (oriented E) (zeroIndex 1) _ (hasUnitFaceFamily_of_between hb)) ?_ ?_ ?_ ?_
    hl₀ hl₁ ht₀ ht₁ hq₀ hq₁ hr₀ hr₁
  all_goals rw [← Category.assoc]
  · rw [(lift_comp_squareToTetrahedron 0).1]
    exact map_comp_familyLift _ _ (side _ σl hlI hlG (by funext k; fin_cases k <;> rfl)
      (by funext k; fin_cases k <;> rfl)) hl
  · rw [(lift_comp_squareToTetrahedron 1).2]
    exact map_comp_familyLift _ _ (side _ σt htI htG (by funext k; fin_cases k <;> rfl)
      (by funext k; fin_cases k <;> rfl)) ht
  · rw [(lift_comp_squareToTetrahedron 0).2]
    exact map_comp_familyLift _ _ (side _ σq hqI hqG (by funext k; fin_cases k <;> rfl)
      (by funext k; fin_cases k <;> rfl)) hq
  · rw [(lift_comp_squareToTetrahedron 1).1]
    exact map_comp_familyLift _ _ (side _ σr hrI hrG (by funext k; fin_cases k <;> rfl)
      (by funext k; fin_cases k <;> rfl)) hr

end FusionFieldTheory
