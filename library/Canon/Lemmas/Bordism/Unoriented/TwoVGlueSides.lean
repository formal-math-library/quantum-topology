/-
In a vertical gluing of bordisms between bordisms, the sides of the two pieces are glued like two
stacked segments.
-/
import Canon.Bordism.Unoriented.TwoGluing
import Canon.Lemmas.Bordism.Unoriented.SegmentTransition
import Canon.Lemmas.Bordism.Unoriented.TwoFaces
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.LocalDiffeomorphSlice

/-!
# The sides of a vertical gluing

Let `X`, with maps `j₁ : W₁ → X` and `j₂ : W₂ → X`, be glued from two bordisms between bordisms
along the target of `W₁` and the source of `W₂`, and suppose that near the boundary the collars of
the sides of `W₁` and `W₂` at `(t, (u, x))`, followed by `j₁` and `j₂`, are the collars of the
sides of `X` at `(t, (k₁ u, x))` and `(t, (k₂ u, x))`, for two maps `k₁`, `k₂` of the segment.
This file shows that nothing more need be asked of `k₁` and `k₂`: the maps
`(u, x) ↦ (k₁ u, x)` and `(u, x) ↦ (k₂ u, x)` then present the cylinders over `M` and over `N`
as gluings of two copies of themselves, so that `X` is a vertical gluing in the sense of
`Unoriented.BordismB.TwoBordism.IsVGluing`.

The argument reads the maps of the cylinder off the collar of a side of `X`, which is an open
embedding: a map `c ↦ (k u, x)` of the cylinder is a slice of the collar of the side of `X`,
inverted, after `j₁` or `j₂` and the collar of the side of a piece.

## Main results

* `Diffeomorph.prodLeftComm`: the exchange of the first two factors of a product of three
  manifolds.
* `Unoriented.BordismB.isGluing_cylinderMap_of_side`: the statement for one side, for collars
  given as maps.
* `Unoriented.BordismB.TwoBordism.isVGluing_of_side`: a gluing along the middle bordism whose
  side collars are related by `k₁`, `k₂` is a vertical gluing for `k₁`, `k₂`.
-/

open scoped Manifold ContDiff
open Set Function Filter Manifold Topology

namespace Diffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] {H₁ : Type*} [TopologicalSpace H₁]
  (I₁ : ModelWithCorners 𝕜 E₁ H₁) (M₁ : Type*) [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] {H₂ : Type*} [TopologicalSpace H₂]
  (I₂ : ModelWithCorners 𝕜 E₂ H₂) (M₂ : Type*) [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  {E₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace 𝕜 E₃] {H₃ : Type*} [TopologicalSpace H₃]
  (I₃ : ModelWithCorners 𝕜 E₃ H₃) (M₃ : Type*) [TopologicalSpace M₃] [ChartedSpace H₃ M₃]
  (n : WithTop ℕ∞)

/-- The exchange of the first two factors of a product of three manifolds, as a diffeomorphism
from `M₁ × (M₂ × M₃)` to `M₂ × (M₁ × M₃)`. -/
def prodLeftComm :
    (M₁ × (M₂ × M₃)) ≃ₘ^n⟮I₁.prod (I₂.prod I₃), I₂.prod (I₁.prod I₃)⟯ (M₂ × (M₁ × M₃)) where
  toFun p := (p.2.1, (p.1, p.2.2))
  invFun p := (p.2.1, (p.1, p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := (contMDiff_fst.comp contMDiff_snd).prodMk
    (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd))
  contMDiff_invFun := (contMDiff_fst.comp contMDiff_snd).prodMk
    (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd))

/-- The exchange of the first two factors sends `(x, (y, z))` to `(y, (x, z))`. -/
@[simp]
theorem prodLeftComm_apply (p : M₁ × (M₂ × M₃)) :
    prodLeftComm I₁ M₁ I₂ M₂ I₃ M₃ n p = (p.2.1, (p.1, p.2.2)) :=
  rfl

end Diffeomorph

namespace Unoriented

noncomputable section

namespace BordismB

variable {m : ℕ}

section Side

variable {A : ClosedManifold m}
  {Q : Type} [TopologicalSpace Q] [ChartedSpace (EuclideanHalfSpace (m + 1)) Q]
  {V : Type} [TopologicalSpace V]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1))) V]
  {V₁ : Type} [TopologicalSpace V₁]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1))) V₁]
  {V₂ : Type} [TopologicalSpace V₂]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1))) V₂]
  {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1))) Y]
  {j : V → Y} {j₁ : V₁ → Y} {j₂ : V₂ → Y}
  {a' : EuclideanHalfSpace 1 × (cylinder A).carrier → V}
  {a₁ : EuclideanHalfSpace 1 × (cylinder A).carrier → V₁}
  {a₂ : EuclideanHalfSpace 1 × (cylinder A).carrier → V₂}
  {a : EuclideanHalfSpace 1 × (cylinder A).carrier → Y}
  {τ : EuclideanHalfSpace 1 × Q → V₁} {σ : EuclideanHalfSpace 1 × Q → V₂}
  {e : EuclideanHalfSpace 1 × A.carrier → Q}
  {k k₁ k₂ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1}

omit [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1))) V] in
/-- A map `(u, x) ↦ (k u, x)` of the cylinder which is read off the collar `a` of a side through
a continuous map `j` and a continuous collar `a'` is continuous. -/
theorem continuous_cylinderMap_of_side
    (ha : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ a)
    (hainj : Injective a) (ha' : Continuous a') (hj : Continuous j)
    (hkey : ∀ c, a (halfLineMk 0, cylinderMap A k c) = j (a' (halfLineMk 0, c))) :
    Continuous (cylinderMap A k) := by
  have hemb : IsOpenEmbedding a :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap ha.contMDiff.continuous hainj ha.isOpenMap
  have h : Continuous fun c => ((halfLineMk 0 : EuclideanHalfSpace 1), cylinderMap A k c) := by
    rw [hemb.isEmbedding.continuous_iff]
    have h2 : (a ∘ fun c => ((halfLineMk 0 : EuclideanHalfSpace 1), cylinderMap A k c)) =
        fun c => j (a' (halfLineMk 0, c)) := funext hkey
    rw [h2]
    exact hj.comp (ha'.comp (continuous_const.prodMk continuous_id))
  exact continuous_snd.comp h

omit [TopologicalSpace V]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1))) V]
  [TopologicalSpace Y]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1))) Y] in
/-- A map `(u, x) ↦ (k u, x)` of the cylinder which is read off the collar `a` of a side through
an injective map `j` and an injective collar `a'` is injective. -/
theorem injective_cylinderMap_of_side (ha' : Injective a') (hj : Injective j)
    (hkey : ∀ c, a (halfLineMk 0, cylinderMap A k c) = j (a' (halfLineMk 0, c))) :
    Injective (cylinderMap A k) := by
  intro c c' h
  have h1 : j (a' (halfLineMk 0, c)) = j (a' (halfLineMk 0, c')) := by
    rw [← hkey, ← hkey, h]
  exact (Prod.mk.inj (ha' (hj h1))).2

/-- A map `(u, x) ↦ (k u, x)` of the cylinder is a local diffeomorphism at a point `c` as soon
as, near the boundary, the collar `a` of a side at `(t, (k u, x))` is `j` of a collar `a'` at
`(t, (u, x))`, where `j` is a local diffeomorphism at the point `a' (0, c)`. -/
theorem isLocalDiffeomorphAt_cylinderMap_of_side {c : (cylinder A).carrier}
    (ha : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ a)
    (hainj : Injective a)
    (ha' : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ a')
    (hj : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ j
      (a' (halfLineMk 0, c)))
    (hside : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × (cylinder A).carrier, p.1.1 0 < ε →
      j (a' p) = a (p.1, cylinderMap A k p.2)) :
    IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (cylinderMap A k) c := by
  obtain ⟨ε, hε, hs⟩ := hside
  have hcomp : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      (j ∘ a') (halfLineMk 0, c) := IsLocalDiffeomorphAt.comp _ _ (ha' _) hj
  have hopen : IsOpen {z : EuclideanHalfSpace 1 × (cylinder A).carrier | halfLineCoord z.1 < ε} :=
    isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const
  have hev : (j ∘ a') =ᶠ[𝓝 (halfLineMk 0, c)]
      a ∘ fun z : EuclideanHalfSpace 1 × (cylinder A).carrier => (z.1, cylinderMap A k z.2) := by
    filter_upwards [hopen.mem_nhds (TwoBordism.halfLineMk_zero_coord_lt hε)] with z hz
    exact hs z hz
  have hF : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      (fun z : EuclideanHalfSpace 1 × (cylinder A).carrier => (z.1, cylinderMap A k z.2))
      (halfLineMk 0, c) :=
    isLocalDiffeomorphAt_of_comp_left hainj (ha _)
      (isLocalDiffeomorphAt_congr_of_eventuallyEq hcomp hev)
  exact isLocalDiffeomorphAt_of_prodMap_id hF

omit [TopologicalSpace V₁]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1))) V₁]
  [TopologicalSpace V₂]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1))) V₂] in
/-- The two maps `(u, x) ↦ (k₁ u, x)` and `(u, x) ↦ (k₂ u, x)` of the cylinder make a smooth
bicollar of the middle copy of `A`, as soon as the maps `j₁`, `j₂` make a smooth bicollar of a
face `Q` out of its collars `τ` and `σ`, and near the boundary the collar `a` of a side at
`(t, (k₁ u, x))` and at `(t, (k₂ u, x))` is `j₁` and `j₂` of the collars `a₁` and `a₂` at
`(t, (u, x))`; here the collars of `Q` and of the sides fit together near the corner over `A`,
through a collar `e` of `A` in `Q`. -/
theorem isLocalDiffeomorphAt_bicollar_cylinderMap_of_side
    (ha : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ a)
    (hainj : Injective a)
    (he : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ e)
    (hbi : ∀ q : Q, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡∂ (m + 1)))
      ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      (fun p : ℝ × Q => if p.1 ≤ 0 then j₁ (τ (halfLineMk (-p.1), p.2))
        else j₂ (σ (halfLineMk p.1, p.2))) (0, q))
    (hτ : ∃ ε : ℝ, 0 < ε ∧ ∀ (s t : EuclideanHalfSpace 1) (x : A.carrier), s.1 0 < ε →
      t.1 0 < ε → τ (s, e (t, x)) = a₁ (t, (cylinder A).outCollar (s, x)))
    (hσ : ∃ ε : ℝ, 0 < ε ∧ ∀ (s t : EuclideanHalfSpace 1) (x : A.carrier), s.1 0 < ε →
      t.1 0 < ε → σ (s, e (t, x)) = a₂ (t, (cylinder A).inCollar (s, x)))
    (hside : ∃ ε : ℝ, 0 < ε ∧
      (∀ p : EuclideanHalfSpace 1 × (cylinder A).carrier, p.1.1 0 < ε →
        j₁ (a₁ p) = a (p.1, cylinderMap A k₁ p.2)) ∧
      ∀ p : EuclideanHalfSpace 1 × (cylinder A).carrier, p.1.1 0 < ε →
        j₂ (a₂ p) = a (p.1, cylinderMap A k₂ p.2)) (y : A.carrier) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞
      (bicollar (cylinder A) (cylinder A) (cylinderMap A k₁) (cylinderMap A k₂)) (0, y) := by
  obtain ⟨ε, hε, hs₁, hs₂⟩ := hside
  obtain ⟨ε₁, hε₁, hτ⟩ := hτ
  obtain ⟨ε₂, hε₂, hσ⟩ := hσ
  -- the seam bicollar, read near the corner over `A`
  have hρ := (Diffeomorph.prodLeftComm (𝓡∂ 1) (EuclideanHalfSpace 1) 𝓘(ℝ, ℝ) ℝ (𝓡 m) A.carrier
    ∞).isLocalDiffeomorph (halfLineMk 0, ((0 : ℝ), y))
  have hide : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod ((𝓡∂ 1).prod (𝓡 m)))
      (𝓘(ℝ, ℝ).prod (𝓡∂ (m + 1))) ∞ (Prod.map (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞) e)
      ((0 : ℝ), ((halfLineMk 0 : EuclideanHalfSpace 1), y)) :=
    ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph 0).prodMap (he _)
  have h1 := IsLocalDiffeomorphAt.comp (𝓘(ℝ, ℝ).prod (𝓡∂ (m + 1))) (ℝ × Q) hρ hide
  have h2 := IsLocalDiffeomorphAt.comp ((𝓡∂ 1).prod (𝓡∂ (m + 1))) Y h1 (hbi (e (halfLineMk 0, y)))
  -- it is the collar of the side after the bicollar of the cylinder
  have hopen : IsOpen {z : EuclideanHalfSpace 1 × (ℝ × A.carrier) |
      halfLineCoord z.1 < min ε (min ε₁ ε₂) ∧ |z.2.1| < min ε₁ ε₂} :=
    (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const).inter
      (isOpen_lt (continuous_abs.comp (continuous_fst.comp continuous_snd)) continuous_const)
  have hmem : ((halfLineMk 0 : EuclideanHalfSpace 1), ((0 : ℝ), y)) ∈
      {z : EuclideanHalfSpace 1 × (ℝ × A.carrier) |
        halfLineCoord z.1 < min ε (min ε₁ ε₂) ∧ |z.2.1| < min ε₁ ε₂} := by
    refine ⟨TwoBordism.halfLineMk_zero_coord_lt (lt_min hε (lt_min hε₁ hε₂)), ?_⟩
    show |(0 : ℝ)| < min ε₁ ε₂
    rw [abs_zero]
    exact lt_min hε₁ hε₂
  have hev : ((fun p : ℝ × Q => if p.1 ≤ 0 then j₁ (τ (halfLineMk (-p.1), p.2))
        else j₂ (σ (halfLineMk p.1, p.2))) ∘ Prod.map (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞) e) ∘
        (Diffeomorph.prodLeftComm (𝓡∂ 1) (EuclideanHalfSpace 1) 𝓘(ℝ, ℝ) ℝ (𝓡 m) A.carrier ∞)
      =ᶠ[𝓝 (halfLineMk 0, ((0 : ℝ), y))]
      a ∘ fun z : EuclideanHalfSpace 1 × (ℝ × A.carrier) =>
        (z.1, bicollar (cylinder A) (cylinder A) (cylinderMap A k₁) (cylinderMap A k₂) z.2) := by
    filter_upwards [hopen.mem_nhds hmem] with z hz
    obtain ⟨hz1, hz2⟩ := hz
    have hzε : z.1.1 0 < ε := lt_of_lt_of_le hz1 (min_le_left _ _)
    have hzε₁ : z.1.1 0 < ε₁ :=
      lt_of_lt_of_le hz1 ((min_le_right _ _).trans (min_le_left _ _))
    have hzε₂ : z.1.1 0 < ε₂ :=
      lt_of_lt_of_le hz1 ((min_le_right _ _).trans (min_le_right _ _))
    have habs := abs_lt.1 hz2
    show (if z.2.1 ≤ 0 then j₁ (τ (halfLineMk (-z.2.1), e (z.1, z.2.2)))
        else j₂ (σ (halfLineMk z.2.1, e (z.1, z.2.2)))) =
      a (z.1, bicollar (cylinder A) (cylinder A) (cylinderMap A k₁) (cylinderMap A k₂) z.2)
    unfold bicollar
    split_ifs with hs
    · have hc : (halfLineMk (-z.2.1)).1 0 < ε₁ := by
        show halfLineCoord (halfLineMk (-z.2.1)) < ε₁
        rw [halfLineCoord_mk_of_nonneg (by linarith)]
        linarith [min_le_left ε₁ ε₂]
      rw [hτ _ _ _ hc hzε₁]
      exact hs₁ (z.1, (cylinder A).outCollar (halfLineMk (-z.2.1), z.2.2)) hzε
    · have hc : (halfLineMk z.2.1).1 0 < ε₂ := by
        show halfLineCoord (halfLineMk z.2.1) < ε₂
        rw [halfLineCoord_mk_of_nonneg (by linarith)]
        linarith [min_le_right ε₁ ε₂]
      rw [hσ _ _ _ hc hzε₂]
      exact hs₂ (z.1, (cylinder A).inCollar (halfLineMk z.2.1, z.2.2)) hzε
  have hF : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓘(ℝ, ℝ).prod (𝓡 m)))
      ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      (fun z : EuclideanHalfSpace 1 × (ℝ × A.carrier) =>
        (z.1, bicollar (cylinder A) (cylinder A) (cylinderMap A k₁) (cylinderMap A k₂) z.2))
      (halfLineMk 0, ((0 : ℝ), y)) :=
    isLocalDiffeomorphAt_of_comp_left hainj (ha _)
      (isLocalDiffeomorphAt_congr_of_eventuallyEq h2 hev)
  exact isLocalDiffeomorphAt_of_prodMap_id hF

/-- **The side of a gluing along a face is a gluing of two segments.**  Let `j₁ : V₁ → Y` and
`j₂ : V₂ → Y` glue two manifolds along a face `Q`, with collars `τ` in `V₁` and `σ` in `V₂`.
Let `a₁`, `a₂` and `a` be collars of a side, a copy of the cylinder over `A`, in `V₁`, `V₂` and
`Y`, which fit together with the collars of `Q` near the corner over `A`, through a collar `e`
of `A` in `Q`, and meet the face `Q` only there.  Suppose that `j₁ ∘ a₁` and `a` agree on the
lower end of the cylinder, that `j₂ ∘ a₂` and `a` agree on its upper end, and that near the
boundary `j₁ (a₁ (t, (u, x))) = a (t, (k₁ u, x))` and `j₂ (a₂ (t, (u, x))) = a (t, (k₂ u, x))`.
Then the maps `(u, x) ↦ (k₁ u, x)` and `(u, x) ↦ (k₂ u, x)` present the cylinder over `A` as a
gluing of two copies of itself. -/
theorem isGluing_cylinderMap_of_side
    (ha : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ a)
    (hainj : Injective a)
    (ha₁ : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ a₁)
    (ha₁inj : Injective a₁)
    (ha₂ : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ a₂)
    (ha₂inj : Injective a₂)
    (he : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ e) (heinj : Injective e)
    (hj₁ : Continuous j₁) (hj₂ : Continuous j₂) (hj₁inj : Injective j₁) (hj₂inj : Injective j₂)
    (hmeet : ∀ w₁ w₂, j₁ w₁ = j₂ w₂ ↔ ∃ q : Q,
      w₁ = τ (halfLineMk 0, q) ∧ w₂ = σ (halfLineMk 0, q))
    (hloc₁ : ∀ w, w ∉ τ '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ j₁ w)
    (hloc₂ : ∀ w, w ∉ σ '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ j₂ w)
    (hbi : ∀ q : Q, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡∂ (m + 1)))
      ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      (fun p : ℝ × Q => if p.1 ≤ 0 then j₁ (τ (halfLineMk (-p.1), p.2))
        else j₂ (σ (halfLineMk p.1, p.2))) (0, q))
    (hτ : ∃ ε : ℝ, 0 < ε ∧ ∀ (s t : EuclideanHalfSpace 1) (x : A.carrier), s.1 0 < ε →
      t.1 0 < ε → τ (s, e (t, x)) = a₁ (t, (cylinder A).outCollar (s, x)))
    (hσ : ∃ ε : ℝ, 0 < ε ∧ ∀ (s t : EuclideanHalfSpace 1) (x : A.carrier), s.1 0 < ε →
      t.1 0 < ε → σ (s, e (t, x)) = a₂ (t, (cylinder A).inCollar (s, x)))
    (hface₁ : ∀ c q, a₁ (halfLineMk 0, c) = τ (halfLineMk 0, q) → ∃ x : A.carrier,
      c = (cylinder A).outCollar (halfLineMk 0, x) ∧ q = e (halfLineMk 0, x))
    (hface₂ : ∀ c q, a₂ (halfLineMk 0, c) = σ (halfLineMk 0, q) → ∃ x : A.carrier,
      c = (cylinder A).inCollar (halfLineMk 0, x) ∧ q = e (halfLineMk 0, x))
    (hbot : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × A.carrier, p.1.1 0 < ε →
      j₁ (a₁ (halfLineMk 0, (cylinder A).inCollar p)) = a (halfLineMk 0, (cylinder A).inCollar p))
    (htop : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × A.carrier, p.1.1 0 < ε →
      j₂ (a₂ (halfLineMk 0, (cylinder A).outCollar p)) =
        a (halfLineMk 0, (cylinder A).outCollar p))
    (hside : ∃ ε : ℝ, 0 < ε ∧
      (∀ p : EuclideanHalfSpace 1 × (cylinder A).carrier, p.1.1 0 < ε →
        j₁ (a₁ p) = a (p.1, cylinderMap A k₁ p.2)) ∧
      ∀ p : EuclideanHalfSpace 1 × (cylinder A).carrier, p.1.1 0 < ε →
        j₂ (a₂ p) = a (p.1, cylinderMap A k₂ p.2)) :
    IsGluing (cylinder A) (cylinder A) (cylinder A) (cylinderMap A k₁) (cylinderMap A k₂) := by
  obtain ⟨ε, hε, hs₁, hs₂⟩ := id hside
  obtain ⟨ε₁, hε₁, hτ'⟩ := id hτ
  obtain ⟨ε₂, hε₂, hσ'⟩ := id hσ
  have key₁ : ∀ c, a (halfLineMk 0, cylinderMap A k₁ c) = j₁ (a₁ (halfLineMk 0, c)) := fun c =>
    (hs₁ (halfLineMk 0, c) (TwoBordism.halfLineMk_zero_coord_lt hε)).symm
  have key₂ : ∀ c, a (halfLineMk 0, cylinderMap A k₂ c) = j₂ (a₂ (halfLineMk 0, c)) := fun c =>
    (hs₂ (halfLineMk 0, c) (TwoBordism.halfLineMk_zero_coord_lt hε)).symm
  have hc₁ : Continuous (cylinderMap A k₁) :=
    continuous_cylinderMap_of_side ha hainj ha₁.contMDiff.continuous hj₁ key₁
  have hc₂ : Continuous (cylinderMap A k₂) :=
    continuous_cylinderMap_of_side ha hainj ha₂.contMDiff.continuous hj₂ key₂
  -- the two maps meet exactly over the middle copy of `A`
  have hmeet' : ∀ c c', cylinderMap A k₁ c = cylinderMap A k₂ c' ↔ ∃ y : A.carrier,
      c = (cylinder A).outCollar (halfLineMk 0, y) ∧
        c' = (cylinder A).inCollar (halfLineMk 0, y) := by
    intro c c'
    constructor
    · intro h
      have h1 : j₁ (a₁ (halfLineMk 0, c)) = j₂ (a₂ (halfLineMk 0, c')) := by
        rw [← key₁, ← key₂, h]
      obtain ⟨q, hq₁, hq₂⟩ := (hmeet _ _).1 h1
      obtain ⟨x, hx, hqx⟩ := hface₁ c q hq₁
      obtain ⟨x', hx', hqx'⟩ := hface₂ c' q hq₂
      have hxx : x = x' := (Prod.mk.inj (heinj (hqx.symm.trans hqx'))).2
      exact ⟨x, hx, by rw [hxx]; exact hx'⟩
    · rintro ⟨y, rfl, rfl⟩
      have h1 : j₁ (a₁ (halfLineMk 0, (cylinder A).outCollar (halfLineMk 0, y))) =
          j₂ (a₂ (halfLineMk 0, (cylinder A).inCollar (halfLineMk 0, y))) := by
        rw [← hτ' _ _ y (TwoBordism.halfLineMk_zero_coord_lt hε₁) (TwoBordism.halfLineMk_zero_coord_lt hε₁),
          ← hσ' _ _ y (TwoBordism.halfLineMk_zero_coord_lt hε₂) (TwoBordism.halfLineMk_zero_coord_lt hε₂)]
        exact (hmeet _ _).2 ⟨_, rfl, rfl⟩
      rw [← key₁, ← key₂] at h1
      exact (Prod.mk.inj (hainj h1)).2
  -- near the two ends the maps are the identity
  have hcol₁ : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × A.carrier, p.1.1 0 < ε →
      cylinderMap A k₁ ((cylinder A).inCollar p) = (cylinder A).inCollar p := by
    obtain ⟨ε', hε', hb⟩ := hbot
    exact ⟨ε', hε', fun p hp => (Prod.mk.inj (hainj ((key₁ _).trans (hb p hp)))).2⟩
  have hcol₂ : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × A.carrier, p.1.1 0 < ε →
      cylinderMap A k₂ ((cylinder A).outCollar p) = (cylinder A).outCollar p := by
    obtain ⟨ε', hε', hb⟩ := htop
    exact ⟨ε', hε', fun p hp => (Prod.mk.inj (hainj ((key₂ _).trans (hb p hp)))).2⟩
  refine IsGluing.mk hc₁ hc₂ (injective_cylinderMap_of_side ha₁inj hj₁inj key₁)
    (injective_cylinderMap_of_side ha₂inj hj₂inj key₂) ?_ hmeet' (fun c hc => ?_) (fun c hc => ?_)
    (isLocalDiffeomorphAt_bicollar_cylinderMap_of_side ha hainj he hbi hτ hσ hside) hcol₁ hcol₂
  · -- the two images cover the cylinder, by the intermediate value theorem on each segment
    refine eq_univ_of_forall fun c => ?_
    obtain ⟨v, x, rfl⟩ : ∃ v x, c = cylinderSegment A x v :=
      ⟨(cylinderDiffeomorph A c).1, (cylinderDiffeomorph A c).2,
        ((cylinderDiffeomorph A).symm_apply_apply c).symm⟩
    have hseg : ∀ u u', cylinderSegment A x u = cylinderSegment A x u' → u = u' := by
      intro u u' h
      have h1 := congrArg (cylinderDiffeomorph A) h
      rw [cylinderDiffeomorph_cylinderSegment, cylinderDiffeomorph_cylinderSegment] at h1
      exact (Prod.mk.inj h1).1
    have hin0 : (cylinder A).inCollar (halfLineMk 0, x) = cylinderSegment A x ⟨0, by simp⟩ := by
      rw [cylinderSegment, ← cylinderDiffeomorph_inCollar_zero x,
        (cylinderDiffeomorph A).symm_apply_apply]
    have hout0 : (cylinder A).outCollar (halfLineMk 0, x) = cylinderSegment A x ⟨1, by simp⟩ := by
      rw [cylinderSegment, ← cylinderDiffeomorph_outCollar_zero x,
        (cylinderDiffeomorph A).symm_apply_apply]
    have h10 : k₁ ⟨0, by simp⟩ = ⟨0, by simp⟩ := by
      obtain ⟨ε', hε', hb⟩ := hcol₁
      have h1 := hb (halfLineMk 0, x) (TwoBordism.halfLineMk_zero_coord_lt hε')
      rw [hin0, cylinderMap_cylinderSegment] at h1
      exact hseg _ _ h1
    have h21 : k₂ ⟨1, by simp⟩ = ⟨1, by simp⟩ := by
      obtain ⟨ε', hε', hb⟩ := hcol₂
      have h1 := hb (halfLineMk 0, x) (TwoBordism.halfLineMk_zero_coord_lt hε')
      rw [hout0, cylinderMap_cylinderSegment] at h1
      exact hseg _ _ h1
    have h1120 : k₁ ⟨1, by simp⟩ = k₂ ⟨0, by simp⟩ := by
      have h1 := (hmeet' _ _).2 ⟨x, rfl, rfl⟩
      rw [hin0, hout0, cylinderMap_cylinderSegment, cylinderMap_cylinderSegment] at h1
      exact hseg _ _ h1
    have hkc : ∀ {k : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1}, Continuous (cylinderMap A k) →
        Continuous k := by
      intro k hk
      have h1 : k = fun u => (cylinderDiffeomorph A (cylinderMap A k (cylinderSegment A x u))).1 := by
        funext u
        rw [cylinderMap_cylinderSegment, cylinderDiffeomorph_cylinderSegment]
      rw [h1]
      exact continuous_fst.comp ((cylinderDiffeomorph A).continuous.comp
        (hk.comp (contMDiff_cylinderSegment x).continuous))
    have hr₁ : Icc (k₁ ⟨0, by simp⟩) (k₁ ⟨1, by simp⟩) ⊆ range k₁ :=
      (isPreconnected_range (hkc hc₁)).Icc_subset (mem_range_self _) (mem_range_self _)
    have hr₂ : Icc (k₂ ⟨0, by simp⟩) (k₂ ⟨1, by simp⟩) ⊆ range k₂ :=
      (isPreconnected_range (hkc hc₂)).Icc_subset (mem_range_self _) (mem_range_self _)
    rw [h10] at hr₁
    rw [← h1120, h21] at hr₂
    rcases le_total v (k₁ ⟨1, by simp⟩) with hv | hv
    · obtain ⟨u, rfl⟩ := hr₁ ⟨v.2.1, hv⟩
      exact Or.inl ⟨cylinderSegment A x u, cylinderMap_cylinderSegment k₁ x u⟩
    · obtain ⟨u, rfl⟩ := hr₂ ⟨hv, v.2.2⟩
      exact Or.inr ⟨cylinderSegment A x u, cylinderMap_cylinderSegment k₂ x u⟩
  · -- off the upper end, the first map is a local diffeomorphism
    refine isLocalDiffeomorphAt_cylinderMap_of_side ha hainj ha₁ (hloc₁ _ ?_) ⟨ε, hε, hs₁⟩
    rintro ⟨⟨t, q⟩, ht, hq⟩
    obtain rfl : t = halfLineMk 0 := halfLine_ext (by
      rw [halfLineCoord_mk_of_nonneg le_rfl]
      exact ht)
    obtain ⟨x, hx, -⟩ := hface₁ c q hq.symm
    exact hc ⟨(halfLineMk 0, x), halfLineCoord_mk_of_nonneg le_rfl, hx.symm⟩
  · -- off the lower end, the second map is a local diffeomorphism
    refine isLocalDiffeomorphAt_cylinderMap_of_side ha hainj ha₂ (hloc₂ _ ?_) ⟨ε, hε, hs₂⟩
    rintro ⟨⟨t, q⟩, ht, hq⟩
    obtain rfl : t = halfLineMk 0 := halfLine_ext (by
      rw [halfLineCoord_mk_of_nonneg le_rfl]
      exact ht)
    obtain ⟨x, hx, -⟩ := hface₂ c q hq.symm
    exact hc ⟨(halfLineMk 0, x), halfLineCoord_mk_of_nonneg le_rfl, hx.symm⟩

end Side

namespace TwoBordism

variable {M N : ClosedManifold m} {S T U : BordismB M N} {W₁ : TwoBordism S T}
  {W₂ : TwoBordism T U} {X : TwoBordism S U} {j₁ : W₁.carrier → X.carrier}
  {j₂ : W₂.carrier → X.carrier} {k₁ k₂ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1}

/-- **A gluing along the middle bordism whose side collars are related by two maps of the segment
is a vertical gluing.**  Let `j₁ : W₁ → X` and `j₂ : W₂ → X` present `X` as `W₁` and `W₂` glued
along `T`, compatibly with the collars of the source and of the target.  If near the boundary
the collars of the sides of `W₁` and `W₂` at `(t, (u, x))`, followed by `j₁` and `j₂`, are the
collars of the sides of `X` at `(t, (k₁ u, x))` and at `(t, (k₂ u, x))`, then `k₁` and `k₂`
identify two stacked segments with one, and `X` is a vertical gluing for `k₁`, `k₂`. -/
theorem isVGluing_of_side (hc : Continuous j₁ ∧ Continuous j₂) (hi : Injective j₁ ∧ Injective j₂)
    (hcov : range j₁ ∪ range j₂ = univ)
    (hmeet : ∀ w₁ w₂, j₁ w₁ = j₂ w₂ ↔ ∃ q : T.carrier,
      w₁ = W₁.targetCollar (halfLineMk 0, q) ∧ w₂ = W₂.sourceCollar (halfLineMk 0, q))
    (hloc₁ : ∀ w, w ∉ W₁.targetCollar '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ j₁ w)
    (hloc₂ : ∀ w, w ∉ W₂.sourceCollar '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ j₂ w)
    (hbi : ∀ q : T.carrier,
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
        (verticalBicollar W₁ W₂ j₁ j₂) (0, q))
    (hsrc : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < ε →
      j₁ (W₁.sourceCollar p) = X.sourceCollar p)
    (htgt : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × U.carrier, p.1.1 0 < ε →
      j₂ (W₂.targetCollar p) = X.targetCollar p)
    (hside : ∃ ε : ℝ, 0 < ε ∧
      (∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier, p.1.1 0 < ε →
        j₁ (W₁.inCollar p) = X.inCollar (p.1, cylinderMap M k₁ p.2)) ∧
      (∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier, p.1.1 0 < ε →
        j₂ (W₂.inCollar p) = X.inCollar (p.1, cylinderMap M k₂ p.2)) ∧
      (∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder N).carrier, p.1.1 0 < ε →
        j₁ (W₁.outCollar p) = X.outCollar (p.1, cylinderMap N k₁ p.2)) ∧
      ∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder N).carrier, p.1.1 0 < ε →
        j₂ (W₂.outCollar p) = X.outCollar (p.1, cylinderMap N k₂ p.2)) :
    IsVGluing k₁ k₂ W₁ W₂ X j₁ j₂ := by
  obtain ⟨ε, hε, hM₁, hM₂, hN₁, hN₂⟩ := id hside
  obtain ⟨ε₂, hε₂, h₂⟩ := id hsrc
  obtain ⟨ε₂', hε₂', h₂'⟩ := id htgt
  refine ⟨hc, hi, ⟨hcov, hmeet⟩, hloc₁, hloc₂, hbi, hsrc, htgt, ?_, ?_, hside⟩
  · -- the side over `M`
    obtain ⟨δ₁, hδ₁, hf₁⟩ := W₁.exists_of_inCollar_eq_targetCollar_zero
    obtain ⟨δ₂, hδ₂, hf₂⟩ := W₂.exists_of_inCollar_eq_sourceCollar_zero
    refine isGluing_cylinderMap_of_side (τ := W₁.targetCollar) (σ := W₂.sourceCollar)
      (e := T.inCollar) (a₁ := W₁.inCollar) (a₂ := W₂.inCollar) (a := X.inCollar)
      X.isLocalDiffeomorph_inCollar X.injective_inCollar W₁.isLocalDiffeomorph_inCollar
      W₁.injective_inCollar W₂.isLocalDiffeomorph_inCollar W₂.injective_inCollar
      T.isLocalDiffeomorph_inCollar T.injective_inCollar hc.1 hc.2 hi.1 hi.2 hmeet hloc₁ hloc₂
      hbi W₁.exists_targetCollar_inCollar W₂.exists_sourceCollar_inCollar
      (fun c q h => hf₁ _ c q (halfLineMk_zero_coord_lt hδ₁) h)
      (fun c q h => hf₂ _ c q (halfLineMk_zero_coord_lt hδ₂) h) ?_ ?_ ⟨ε, hε, hM₁, hM₂⟩
    · obtain ⟨ε₁, hε₁, h₁⟩ := W₁.exists_sourceCollar_inCollar
      obtain ⟨ε₃, hε₃, h₃⟩ := X.exists_sourceCollar_inCollar
      refine ⟨min ε₁ (min ε₂ ε₃), lt_min hε₁ (lt_min hε₂ hε₃), fun p hp => ?_⟩
      have hp₁ : p.1.1 0 < ε₁ := lt_of_lt_of_le hp (min_le_left _ _)
      have hp₂ : p.1.1 0 < ε₂ := lt_of_lt_of_le hp ((min_le_right _ _).trans (min_le_left _ _))
      have hp₃ : p.1.1 0 < ε₃ := lt_of_lt_of_le hp ((min_le_right _ _).trans (min_le_right _ _))
      rw [← h₁ p.1 (halfLineMk 0) p.2 hp₁ (halfLineMk_zero_coord_lt hε₁), h₂ _ hp₂,
        h₃ p.1 (halfLineMk 0) p.2 hp₃ (halfLineMk_zero_coord_lt hε₃)]
    · obtain ⟨ε₁, hε₁, h₁⟩ := W₂.exists_targetCollar_inCollar
      obtain ⟨ε₃, hε₃, h₃⟩ := X.exists_targetCollar_inCollar
      refine ⟨min ε₁ (min ε₂' ε₃), lt_min hε₁ (lt_min hε₂' hε₃), fun p hp => ?_⟩
      have hp₁ : p.1.1 0 < ε₁ := lt_of_lt_of_le hp (min_le_left _ _)
      have hp₂ : p.1.1 0 < ε₂' := lt_of_lt_of_le hp ((min_le_right _ _).trans (min_le_left _ _))
      have hp₃ : p.1.1 0 < ε₃ := lt_of_lt_of_le hp ((min_le_right _ _).trans (min_le_right _ _))
      rw [← h₁ p.1 (halfLineMk 0) p.2 hp₁ (halfLineMk_zero_coord_lt hε₁), h₂' _ hp₂,
        h₃ p.1 (halfLineMk 0) p.2 hp₃ (halfLineMk_zero_coord_lt hε₃)]
  · -- the side over `N`
    obtain ⟨δ₁, hδ₁, hf₁⟩ := W₁.exists_of_outCollar_eq_targetCollar_zero
    obtain ⟨δ₂, hδ₂, hf₂⟩ := W₂.exists_of_outCollar_eq_sourceCollar_zero
    refine isGluing_cylinderMap_of_side (τ := W₁.targetCollar) (σ := W₂.sourceCollar)
      (e := T.outCollar) (a₁ := W₁.outCollar) (a₂ := W₂.outCollar) (a := X.outCollar)
      X.isLocalDiffeomorph_outCollar X.injective_outCollar W₁.isLocalDiffeomorph_outCollar
      W₁.injective_outCollar W₂.isLocalDiffeomorph_outCollar W₂.injective_outCollar
      T.isLocalDiffeomorph_outCollar T.injective_outCollar hc.1 hc.2 hi.1 hi.2 hmeet hloc₁ hloc₂
      hbi W₁.exists_targetCollar_outCollar W₂.exists_sourceCollar_outCollar
      (fun c q h => hf₁ _ c q (halfLineMk_zero_coord_lt hδ₁) h)
      (fun c q h => hf₂ _ c q (halfLineMk_zero_coord_lt hδ₂) h) ?_ ?_ ⟨ε, hε, hN₁, hN₂⟩
    · obtain ⟨ε₁, hε₁, h₁⟩ := W₁.exists_sourceCollar_outCollar
      obtain ⟨ε₃, hε₃, h₃⟩ := X.exists_sourceCollar_outCollar
      refine ⟨min ε₁ (min ε₂ ε₃), lt_min hε₁ (lt_min hε₂ hε₃), fun p hp => ?_⟩
      have hp₁ : p.1.1 0 < ε₁ := lt_of_lt_of_le hp (min_le_left _ _)
      have hp₂ : p.1.1 0 < ε₂ := lt_of_lt_of_le hp ((min_le_right _ _).trans (min_le_left _ _))
      have hp₃ : p.1.1 0 < ε₃ := lt_of_lt_of_le hp ((min_le_right _ _).trans (min_le_right _ _))
      rw [← h₁ p.1 (halfLineMk 0) p.2 hp₁ (halfLineMk_zero_coord_lt hε₁), h₂ _ hp₂,
        h₃ p.1 (halfLineMk 0) p.2 hp₃ (halfLineMk_zero_coord_lt hε₃)]
    · obtain ⟨ε₁, hε₁, h₁⟩ := W₂.exists_targetCollar_outCollar
      obtain ⟨ε₃, hε₃, h₃⟩ := X.exists_targetCollar_outCollar
      refine ⟨min ε₁ (min ε₂' ε₃), lt_min hε₁ (lt_min hε₂' hε₃), fun p hp => ?_⟩
      have hp₁ : p.1.1 0 < ε₁ := lt_of_lt_of_le hp (min_le_left _ _)
      have hp₂ : p.1.1 0 < ε₂' := lt_of_lt_of_le hp ((min_le_right _ _).trans (min_le_left _ _))
      have hp₃ : p.1.1 0 < ε₃ := lt_of_lt_of_le hp ((min_le_right _ _).trans (min_le_right _ _))
      rw [← h₁ p.1 (halfLineMk 0) p.2 hp₁ (halfLineMk_zero_coord_lt hε₁), h₂' _ hp₂,
        h₃ p.1 (halfLineMk 0) p.2 hp₃ (halfLineMk_zero_coord_lt hε₃)]

end TwoBordism

end BordismB

end

end Unoriented
