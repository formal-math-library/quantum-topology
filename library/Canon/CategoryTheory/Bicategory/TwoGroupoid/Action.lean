import Canon.AlgebraicTopology.HomotopyHypothesis.Basic
import Canon.CategoryTheory.Bicategory.HomotopyFixedPoint
import Canon.CategoryTheory.Monoidal.CategoricalGroup.Basic
import Canon.CategoryTheory.Monoidal.Basic
import Canon.CategoryTheory.Monoidal.Spherical.Semisimple
import Canon.CategoryTheory.Monoidal.Fusion.Grothendieck
import Canon.CategoryTheory.Monoidal.AlgebraObject
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Homotopy.HomotopyGroup

universe w v u u₁

open CategoryTheory Bicategory MonoidalCategory
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace TopCat

/-- `X` is a homotopy 1-type: it has no homotopy above degree one, `πₖ(X, x)` is trivial for
every `k > 1` and every basepoint `x`, so `π≤1 X` determines its homotopy type. The empty space
and every discrete space are 1-types; no connectivity is imposed.
See more: Freed–Hopkins, Reflection positivity and invertible topological phases, §5.2, unnumbered
  (prose, p. 34).
Catalogue: qt-def-homotopy-1-type. -/
abbrev IsOneType (X : TopCat.{u}) : Prop := X.IsNType 1

end TopCat

namespace CategoryTheory.Bicategory

variable (K : Type u) [Bicategory.{w, v} K] (G : Type u₁) [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [FundamentalTwoGroupoid.Coherent G]

/-- A homotopical action of the topological group `G` on `K`, the datum of a pointed map
`BG → BAut₀(K)`: a coherent action `Π₂(G) ⥤ᵖ Aut(K)` with tensorator, unitor and laws
(`GroupAction`), every `F_g` lying in the identity component `Aut₀(K)` (joined to `id_K` by a
pseudo-natural equivalence). For path-connected `G` the last condition is automatic.
Here `K` may be any bicategory; it is not required to be a 2-groupoid.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §16, pp. 33-34,
  prose.
Catalogue: qt-def-homotopical-action-of-a-topological-group-on-a-2-groupoid. -/
structure HomotopicalAction extends GroupAction K G where
  /-- Every `F_g` lies in `Aut₀(K)`. -/
  mem_identityComponent (g : G) :
    ∃ σ : Pseudofunctor.id K ⟶ actObj toPseudofunctor g, (equivalenceClass (K ⥤ᵖ K)).mem σ

end CategoryTheory.Bicategory

/-- The basepoint `e₀ = (1, 0, …, 0)` of the unit sphere `Sⁿ ⊂ ℝⁿ⁺¹`.
See more: Teleman, Five lectures on topological field theory, §3.13, unnumbered.
Catalogue: qt-con-quadratic-refinement-2-x-3-x-of-the-whitehead-bracket. -/
def sphereBasepoint (n : ℕ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  ⟨EuclideanSpace.single 0 1, by
    simp only [mem_sphere_iff_norm, sub_zero, PiLp.norm_single, norm_one]⟩

/-- The Hopf map `η : S³ → S²`, `(z, w) ↦ (|z|² - |w|², 2 z w̄)` for `z = a + bi`, `w = c + di`;
its fibres are the orbits of `λ · (z, w)`, `|λ| = 1`, and `η(e₀) = e₀`.
See more: Teleman, Five lectures on topological field theory, §3.13, unnumbered.
Catalogue: qt-con-quadratic-refinement-2-x-3-x-of-the-whitehead-bracket. -/
def hopfMap : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) where
  toFun p := ⟨WithLp.toLp 2 ![p.1 0 ^ 2 + p.1 1 ^ 2 - p.1 2 ^ 2 - p.1 3 ^ 2,
      2 * (p.1 0 * p.1 2 + p.1 1 * p.1 3), 2 * (p.1 1 * p.1 2 - p.1 0 * p.1 3)], by
    have h := EuclideanSpace.real_norm_sq_eq p.1
    rw [mem_sphere_zero_iff_norm.1 p.2, Fin.sum_univ_four] at h
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linear_combination (-(p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 + p.1 3 ^ 2 + 1)) * h⟩
  continuous_toFun := by fun_prop

/-- `π_n(X, x)` in the sphere model: based maps `(Sⁿ, e₀) → (X, x)` modulo homotopy rel `e₀`.
See more: Teleman, Five lectures on topological field theory, §3.13, unnumbered.
Catalogue: qt-con-quadratic-refinement-2-x-3-x-of-the-whitehead-bracket. -/
def SphereHomotopyClass (n : ℕ) (X : Type u) [TopologicalSpace X] (x : X) : Type u :=
  Quotient ({ r := fun f g => f.1.HomotopicRel g.1 {sphereBasepoint n}
              iseqv := ⟨fun f => .refl f.1, fun h => h.symm, fun h h' => h.trans h'⟩ } :
    Setoid {f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, X) //
      f (sphereBasepoint n) = x})

/-- The quadratic refinement `π₂(X) → π₃(X)` of the Whitehead bracket: `[α] ↦ [α ∘ η]`, with
`η : S³ → S²` the Hopf map (sphere model, basepoints `e₀`).
See more: Teleman, Five lectures on topological field theory, §3.13, unnumbered.
Catalogue: qt-con-quadratic-refinement-2-x-3-x-of-the-whitehead-bracket. -/
def SphereHomotopyClass.compHopf {X : Type u} [TopologicalSpace X] {x : X} :
    SphereHomotopyClass 2 X x → SphereHomotopyClass 3 X x :=
  have hb : hopfMap (sphereBasepoint 3) = sphereBasepoint 2 := Subtype.ext <| by
    ext i; fin_cases i <;>
    simp only [hopfMap, Fin.isValue, sphereBasepoint, Nat.reduceAdd, ContinuousMap.coe_mk,
      PiLp.single_eq_same, one_pow, ne_eq, one_ne_zero, not_false_eq_true, PiLp.single_eq_of_ne,
      OfNat.ofNat_ne_zero, zero_pow, add_zero, Fin.reduceEq, sub_zero, mul_zero, sub_self,
      Fin.zero_eta, Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one, Fin.reduceFinMk,
      Matrix.cons_val]
  Quotient.map (fun f => ⟨f.1.comp hopfMap, by rw [ContinuousMap.comp_apply, hb]; exact f.2⟩)
    fun f _ ⟨H⟩ => ⟨{ toHomotopy := H.toHomotopy.compContinuousMap hopfMap
                      prop' := fun t y hy => by
                        obtain rfl := Set.mem_singleton_iff.1 hy
                        change H (t, hopfMap (sphereBasepoint 3)) =
                          f.1 (hopfMap (sphereBasepoint 3))
                        rw [hb]; exact H.eq_fst t (Set.mem_singleton _) }⟩

namespace SphereHomotopyClass

section Agreement

open OnePoint Topology

/-- `|t / (1 + |t|)| < 1`, so `t ↦ t / (1 + |t|)` lands in `(-1, 1)`.
Definition obligation of `sphereCollapse` (the range of its coordinate `cubeCoord`).
See more: Friedl, Algebraic Topology I–VI; Møller, From singular chains to Alexander Duality (πₙ as
  classes of maps (Iⁿ, ∂Iⁿ) → (X, x₀), with Iⁿ/∂Iⁿ = Sⁿ); Teleman, Five lectures on topological
  field theory, §3.13, unnumbered.
Catalogue: qt-con-quadratic-refinement-2-x-3-x-of-the-whitehead-bracket. -/
private theorem abs_div_one_add_abs_lt (t : ℝ) : |t / (1 + |t|)| < 1 := by
  have h : 0 < 1 + |t| := by positivity
  rw [abs_div, abs_of_pos h, div_lt_one h]; linarith

/-- The cube coordinate `ℝ ≅ (0, 1) ⊂ I`, `t ↦ (1 + t / (1 + |t|)) / 2`.
See more: Friedl, Algebraic Topology I–VI; Møller, From singular chains to Alexander Duality (πₙ as
  classes of maps (Iⁿ, ∂Iⁿ) → (X, x₀), with Iⁿ/∂Iⁿ = Sⁿ); Teleman, Five lectures on topological
  field theory, §3.13, unnumbered.
Catalogue: qt-con-quadratic-refinement-2-x-3-x-of-the-whitehead-bracket. -/
def cubeCoord (t : ℝ) : unitInterval :=
  ⟨(1 + t / (1 + |t|)) / 2, by
    have h := abs_lt.1 (abs_div_one_add_abs_lt t)
    exact ⟨by linarith [h.1], by linarith [h.2]⟩⟩

/-- The inverse of `cubeCoord` on `(0, 1)`, `s ↦ u / (1 - |u|)` with `u = 2 s - 1` (junk at the
endpoints).
See more: Friedl, Algebraic Topology I–VI; Møller, From singular chains to Alexander Duality (πₙ as
  classes of maps (Iⁿ, ∂Iⁿ) → (X, x₀), with Iⁿ/∂Iⁿ = Sⁿ); Teleman, Five lectures on topological
  field theory, §3.13, unnumbered.
Catalogue: qt-con-quadratic-refinement-2-x-3-x-of-the-whitehead-bracket. -/
def cubeCoordInv (s : unitInterval) : ℝ := (2 * (s : ℝ) - 1) / (1 - |2 * (s : ℝ) - 1|)

/-- `cubeCoord` is continuous.
Definition obligation of `sphereCollapse` (continuity, through `cubeToOnePoint`).
See more: Friedl, Algebraic Topology I–VI; Møller, From singular chains to Alexander Duality (πₙ as
  classes of maps (Iⁿ, ∂Iⁿ) → (X, x₀), with Iⁿ/∂Iⁿ = Sⁿ); Teleman, Five lectures on topological
  field theory, §3.13, unnumbered.
Catalogue: qt-con-quadratic-refinement-2-x-3-x-of-the-whitehead-bracket. -/
private theorem continuous_cubeCoord : Continuous cubeCoord :=
  Continuous.subtype_mk (Continuous.div_const (continuous_const.add (continuous_id.div
    (by fun_prop) fun t => by positivity)) _) _

/-- `cubeCoord` misses `0`.
Definition obligation of `sphereCollapse` (continuity, through `cubeToOnePoint`).
See more: Friedl, Algebraic Topology I–VI; Møller, From singular chains to Alexander Duality (πₙ as
  classes of maps (Iⁿ, ∂Iⁿ) → (X, x₀), with Iⁿ/∂Iⁿ = Sⁿ); Teleman, Five lectures on topological
  field theory, §3.13, unnumbered.
Catalogue: qt-con-quadratic-refinement-2-x-3-x-of-the-whitehead-bracket. -/
private theorem cubeCoord_ne_zero (t : ℝ) : cubeCoord t ≠ 0 := fun h => by
  have h' := congrArg Subtype.val h
  have := abs_lt.1 (abs_div_one_add_abs_lt t)
  simp only [cubeCoord, Set.Icc.coe_zero] at h'
  linarith [this.1]

/-- `cubeCoord` misses `1`.
Definition obligation of `sphereCollapse` (continuity, through `cubeToOnePoint`).
See more: Friedl, Algebraic Topology I–VI; Møller, From singular chains to Alexander Duality (πₙ as
  classes of maps (Iⁿ, ∂Iⁿ) → (X, x₀), with Iⁿ/∂Iⁿ = Sⁿ); Teleman, Five lectures on topological
  field theory, §3.13, unnumbered.
Catalogue: qt-con-quadratic-refinement-2-x-3-x-of-the-whitehead-bracket. -/
private theorem cubeCoord_ne_one (t : ℝ) : cubeCoord t ≠ 1 := fun h => by
  have h' := congrArg Subtype.val h
  have := abs_lt.1 (abs_div_one_add_abs_lt t)
  simp only [cubeCoord, Set.Icc.coe_one] at h'
  linarith [this.2]

/-- `cubeCoordInv` is a left inverse of `cubeCoord`.
Definition obligation of `equivHomotopyGroup` (surjectivity of the collapse).
See more: Friedl, Algebraic Topology I–VI; Møller, From singular chains to Alexander Duality (πₙ as
  classes of maps (Iⁿ, ∂Iⁿ) → (X, x₀), with Iⁿ/∂Iⁿ = Sⁿ); Teleman, Five lectures on topological
  field theory, §3.13, unnumbered.
Catalogue: qt-con-quadratic-refinement-2-x-3-x-of-the-whitehead-bracket. -/
private theorem cubeCoordInv_cubeCoord (t : ℝ) : cubeCoordInv (cubeCoord t) = t := by
  have e : 2 * ((cubeCoord t : unitInterval) : ℝ) - 1 = t / (1 + |t|) := by
    simp only [cubeCoord]; ring
  rw [cubeCoordInv, e]
  rcases le_total 0 t with ht | ht
  · have h : 0 < 1 + t := by linarith
    rw [abs_of_nonneg ht, abs_of_nonneg (div_nonneg ht h.le)]
    have := (div_lt_one h).2 (by linarith : t < 1 + t)
    rw [div_eq_iff (ne_of_gt (by linarith))]
    field_simp; ring
  · have h : 0 < 1 - t := by linarith
    rw [abs_of_nonpos ht, ← sub_eq_add_neg, abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht h.le)]
    have : -1 < t / (1 - t) := by rw [lt_div_iff₀ h]; linarith
    rw [div_eq_iff (ne_of_gt (by linarith))]
    field_simp; ring

/-- `cubeCoordInv` is a right inverse of `cubeCoord` on `(0, 1)`.
Definition obligation of `sphereCollapse` (continuity) and of `equivHomotopyGroup`.
See more: Friedl, Algebraic Topology I–VI; Møller, From singular chains to Alexander Duality (πₙ as
  classes of maps (Iⁿ, ∂Iⁿ) → (X, x₀), with Iⁿ/∂Iⁿ = Sⁿ); Teleman, Five lectures on topological
  field theory, §3.13, unnumbered.
Catalogue: qt-con-quadratic-refinement-2-x-3-x-of-the-whitehead-bracket. -/
private theorem cubeCoord_cubeCoordInv {s : unitInterval} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    cubeCoord (cubeCoordInv s) = s := by
  have hs0 : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 fun e => h0 (Subtype.ext e.symm)
  have hs1 : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 fun e => h1 (Subtype.ext e)
  apply Subtype.ext
  change (1 + cubeCoordInv s / (1 + |cubeCoordInv s|)) / 2 = s
  suffices h : cubeCoordInv s / (1 + |cubeCoordInv s|) = 2 * (s : ℝ) - 1 by rw [h]; ring
  rw [cubeCoordInv]
  rcases le_total 0 (2 * (s : ℝ) - 1) with hu | hu
  · have h : 0 < 1 - (2 * (s : ℝ) - 1) := by linarith
    rw [abs_of_nonneg hu, abs_of_nonneg (div_nonneg hu h.le)]
    field_simp; ring
  · have h : 0 < 1 + (2 * (s : ℝ) - 1) := by linarith
    rw [abs_of_nonpos hu, sub_neg_eq_add,
      abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg hu h.le)]
    field_simp; ring

/-- `cubeCoordInv` is continuous on `(0, 1)`.
Definition obligation of `sphereCollapse` (continuity).
See more: Friedl, Algebraic Topology I–VI; Møller, From singular chains to Alexander Duality (πₙ as
  classes of maps (Iⁿ, ∂Iⁿ) → (X, x₀), with Iⁿ/∂Iⁿ = Sⁿ); Teleman, Five lectures on topological
  field theory, §3.13, unnumbered.
Catalogue: qt-con-quadratic-refinement-2-x-3-x-of-the-whitehead-bracket. -/
private theorem continuousAt_cubeCoordInv {s : unitInterval} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    ContinuousAt cubeCoordInv s := by
  have hs0 : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 fun e => h0 (Subtype.ext e.symm)
  have hs1 : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 fun e => h1 (Subtype.ext e)
  refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
  have : |2 * (s : ℝ) - 1| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
  linarith

/-- The boundary `∂Iⁿ` is closed in `Iⁿ`.
Definition obligation of `sphereCollapse` (continuity).
See more: Friedl, Algebraic Topology I–VI; Møller, From singular chains to Alexander Duality (πₙ as
  classes of maps (Iⁿ, ∂Iⁿ) → (X, x₀), with Iⁿ/∂Iⁿ = Sⁿ); Teleman, Five lectures on topological
  field theory, §3.13, unnumbered.
Catalogue: qt-con-quadratic-refinement-2-x-3-x-of-the-whitehead-bracket. -/
private theorem isClosed_cubeBoundary (n : ℕ) : IsClosed (Cube.boundary (Fin n)) := by
  have : Cube.boundary (Fin n) = ⋃ i, (fun y : Fin n → unitInterval => y i) ⁻¹' {0, 1} := by
    ext y; simp only [Cube.boundary, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [this]
  exact isClosed_iUnion_of_finite fun i => (Set.toFinite _).isClosed.preimage (continuous_apply i)

/-- `Iⁿ → ℝⁿ ∪ {∞}`: the boundary `∂Iⁿ` goes to `∞`, the interior homeomorphically onto `ℝⁿ`
by `cubeCoordInv` in each coordinate.
See more: Friedl, Algebraic Topology I–VI; Møller, From singular chains to Alexander Duality (πₙ as
  classes of maps (Iⁿ, ∂Iⁿ) → (X, x₀), with Iⁿ/∂Iⁿ = Sⁿ); Teleman, Five lectures on topological
  field theory, §3.13, unnumbered.
Catalogue: qt-con-quadratic-refinement-2-x-3-x-of-the-whitehead-bracket. -/
def cubeToOnePoint (n : ℕ) (y : Fin n → unitInterval) : OnePoint (Fin n → ℝ) :=
  open Classical in
  if y ∈ Cube.boundary (Fin n) then ∞ else ↑(fun i => cubeCoordInv (y i))

/-- A point of `Iⁿ` is off `∂Iⁿ` iff no coordinate is `0` or `1`.
Definition obligation of `sphereCollapse` (continuity) and of `equivHomotopyGroup`.
See more: Friedl, Algebraic Topology I–VI; Møller, From singular chains to Alexander Duality (πₙ as
  classes of maps (Iⁿ, ∂Iⁿ) → (X, x₀), with Iⁿ/∂Iⁿ = Sⁿ); Teleman, Five lectures on topological
  field theory, §3.13, unnumbered.
Catalogue: qt-con-quadratic-refinement-2-x-3-x-of-the-whitehead-bracket. -/
private theorem notMem_cubeBoundary_iff {n : ℕ} {y : Fin n → unitInterval} :
    y ∉ Cube.boundary (Fin n) ↔ ∀ i, y i ≠ 0 ∧ y i ≠ 1 := by
  simp only [Cube.boundary, Set.mem_ofPred_eq, not_exists, not_or]

/-- The image of `cubeCoord` in each coordinate misses `∂Iⁿ`.
Definition obligation of `sphereCollapse` (continuity) and of `equivHomotopyGroup`.
See more: Friedl, Algebraic Topology I–VI; Møller, From singular chains to Alexander Duality (πₙ as
  classes of maps (Iⁿ, ∂Iⁿ) → (X, x₀), with Iⁿ/∂Iⁿ = Sⁿ); Teleman, Five lectures on topological
  field theory, §3.13, unnumbered.
Catalogue: qt-con-quadratic-refinement-2-x-3-x-of-the-whitehead-bracket. -/
private theorem cubeCoord_notMem_cubeBoundary {n : ℕ} (v : Fin n → ℝ) :
    (fun i => cubeCoord (v i)) ∉ Cube.boundary (Fin n) :=
  notMem_cubeBoundary_iff.2 fun _ => ⟨cubeCoord_ne_zero _, cubeCoord_ne_one _⟩

/-- `cubeToOnePoint` is continuous: near `∂Iⁿ` it avoids the image of every compact set of
`ℝⁿ`, which is compact, hence closed, in `Iⁿ`.
Definition obligation of `sphereCollapse` (its continuity field).
See more: Friedl, Algebraic Topology I–VI; Møller, From singular chains to Alexander Duality (πₙ as
  classes of maps (Iⁿ, ∂Iⁿ) → (X, x₀), with Iⁿ/∂Iⁿ = Sⁿ); Teleman, Five lectures on topological
  field theory, §3.13, unnumbered.
Catalogue: qt-con-quadratic-refinement-2-x-3-x-of-the-whitehead-bracket. -/
private theorem continuous_cubeToOnePoint (n : ℕ) : Continuous (cubeToOnePoint n) := by
  classical
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y ∈ Cube.boundary (Fin n)
  · rw [ContinuousAt, cubeToOnePoint, if_pos hy, OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
    rintro K ⟨-, hK⟩
    let G : C(Fin n → ℝ, Fin n → unitInterval) :=
      ⟨fun v i => cubeCoord (v i), continuous_pi fun i => continuous_cubeCoord.comp
        (continuous_apply i)⟩
    have hGK : IsClosed (G '' K) := (hK.image G.continuous).isClosed
    have hyK : y ∉ G '' K := by
      rintro ⟨v, -, rfl⟩; exact cubeCoord_notMem_cubeBoundary v hy
    filter_upwards [hGK.isOpen_compl.mem_nhds hyK] with z hz
    by_cases hzb : z ∈ Cube.boundary (Fin n)
    · rw [cubeToOnePoint, if_pos hzb]; exact Or.inr rfl
    · rw [cubeToOnePoint, if_neg hzb]
      refine Or.inl ⟨_, fun hv => hz ⟨_, hv, ?_⟩, rfl⟩
      funext i
      exact cubeCoord_cubeCoordInv (notMem_cubeBoundary_iff.1 hzb i).1
        (notMem_cubeBoundary_iff.1 hzb i).2
  · have hev : cubeToOnePoint n =ᶠ[𝓝 y]
        fun z => ((fun i => cubeCoordInv (z i) : Fin n → ℝ) : OnePoint (Fin n → ℝ)) := by
      filter_upwards [(isClosed_cubeBoundary n).isOpen_compl.mem_nhds hy] with z hz
      rw [cubeToOnePoint, if_neg hz]
    refine ContinuousAt.congr ?_ hev.symm
    refine (OnePoint.continuous_coe.continuousAt).comp (continuousAt_pi.2 fun i => ?_)
    exact ContinuousAt.comp (f := fun z : Fin n → unitInterval => z i) (x := y)
      (continuousAt_cubeCoordInv (notMem_cubeBoundary_iff.1 hy i).1
        (notMem_cubeBoundary_iff.1 hy i).2) (continuous_apply i).continuousAt

/-- `‖e₀‖ = 1`.
See more: Friedl, Algebraic Topology I–VI; Møller, From singular chains to Alexander Duality (πₙ as
  classes of maps (Iⁿ, ∂Iⁿ) → (X, x₀), with Iⁿ/∂Iⁿ = Sⁿ); Teleman, Five lectures on topological
  field theory, §3.13, unnumbered.
Catalogue: qt-con-quadratic-refinement-2-x-3-x-of-the-whitehead-bracket. -/
private theorem norm_sphereBasepoint (n : ℕ) :
    ‖((sphereBasepoint n : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
      EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := by
  simp only [sphereBasepoint, PiLp.norm_single, norm_one]

/-- `ℝⁿ ∪ {∞} ≃ₜ Sⁿ`, `∞ ↦ e₀`: inverse stereographic projection from `e₀` (Mathlib's
`onePointHyperplaneHomeoUnitSphere`) after a linear isomorphism `ℝⁿ ≃ e₀ᗮ`.
See more: Friedl, Algebraic Topology I–VI; Møller, From singular chains to Alexander Duality (πₙ as
  classes of maps (Iⁿ, ∂Iⁿ) → (X, x₀), with Iⁿ/∂Iⁿ = Sⁿ); Teleman, Five lectures on topological
  field theory, §3.13, unnumbered.
Catalogue: qt-con-quadratic-refinement-2-x-3-x-of-the-whitehead-bracket. -/
def sphereChart (n : ℕ) :
    OnePoint (Fin n → ℝ) ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hv : ((sphereBasepoint n : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
      EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 := fun h => by
    have h1 := norm_sphereBasepoint n
    rw [h, norm_zero] at h1
    exact zero_ne_one h1
  have hV : Module.finrank ℝ (Fin n → ℝ) = Module.finrank ℝ
      (ℝ ∙ ((sphereBasepoint n : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
        EuclideanSpace ℝ (Fin (n + 1))))ᗮ := by
    rw [Submodule.finrank_orthogonal_span_singleton (n := n) hv, Module.finrank_fin_fun]
  (FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq hV).some.toHomeomorph
    |>.onePointCongr.trans (onePointHyperplaneHomeoUnitSphere (norm_sphereBasepoint n))

/-- `sphereChart n ∞ = e₀`.
Definition obligation of `equivHomotopyGroup` (bijectivity of `toHomotopyGroup`).
See more: Friedl, Algebraic Topology I–VI; Møller, From singular chains to Alexander Duality (πₙ as
  classes of maps (Iⁿ, ∂Iⁿ) → (X, x₀), with Iⁿ/∂Iⁿ = Sⁿ); Teleman, Five lectures on topological
  field theory, §3.13, unnumbered.
Catalogue: qt-con-quadratic-refinement-2-x-3-x-of-the-whitehead-bracket. -/
private theorem sphereChart_infty (n : ℕ) : sphereChart n ∞ = sphereBasepoint n := rfl

/-- The collapse `Iⁿ → Iⁿ/∂Iⁿ ≅ Sⁿ`: `∂Iⁿ` goes to `e₀`, the interior homeomorphically onto
`Sⁿ ∖ {e₀}`.
See more: Friedl, Algebraic Topology I–VI; Møller, From singular chains to Alexander Duality (πₙ as
  classes of maps (Iⁿ, ∂Iⁿ) → (X, x₀), with Iⁿ/∂Iⁿ = Sⁿ); Teleman, Five lectures on topological
  field theory, §3.13, unnumbered.
Catalogue: qt-con-quadratic-refinement-2-x-3-x-of-the-whitehead-bracket. -/
def sphereCollapse (n : ℕ) :
    C(Fin n → unitInterval, Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  ⟨sphereChart n ∘ cubeToOnePoint n, (sphereChart n).continuous.comp
    (continuous_cubeToOnePoint n)⟩

/-- The collapse sends `∂Iⁿ` to `e₀`.
Definition obligation of `toHomotopyGroup` (based maps and homotopies rel `∂Iⁿ`) and of
`equivHomotopyGroup`.
See more: Friedl, Algebraic Topology I–VI; Møller, From singular chains to Alexander Duality (πₙ as
  classes of maps (Iⁿ, ∂Iⁿ) → (X, x₀), with Iⁿ/∂Iⁿ = Sⁿ); Teleman, Five lectures on topological
  field theory, §3.13, unnumbered.
Catalogue: qt-con-quadratic-refinement-2-x-3-x-of-the-whitehead-bracket. -/
private theorem sphereCollapse_boundary {n : ℕ} {y : Fin n → unitInterval}
    (hy : y ∈ Cube.boundary (Fin n)) : sphereCollapse n y = sphereBasepoint n := by
  classical
  change sphereChart n (cubeToOnePoint n y) = _
  rw [cubeToOnePoint, if_pos hy]; rfl

/-- The collapse on the interior of `Iⁿ`.
Definition obligation of `equivHomotopyGroup` (bijectivity of `toHomotopyGroup`).
See more: Friedl, Algebraic Topology I–VI; Møller, From singular chains to Alexander Duality (πₙ as
  classes of maps (Iⁿ, ∂Iⁿ) → (X, x₀), with Iⁿ/∂Iⁿ = Sⁿ); Teleman, Five lectures on topological
  field theory, §3.13, unnumbered.
Catalogue: qt-con-quadratic-refinement-2-x-3-x-of-the-whitehead-bracket. -/
private theorem sphereCollapse_interior {n : ℕ} {y : Fin n → unitInterval}
    (hy : y ∉ Cube.boundary (Fin n)) :
    sphereCollapse n y = sphereChart n ↑(fun i => cubeCoordInv (y i)) := by
  classical
  change sphereChart n (cubeToOnePoint n y) = _
  rw [cubeToOnePoint, if_neg hy]

/-- Only `∂Iⁿ` goes to `e₀`.
Definition obligation of `equivHomotopyGroup` (injectivity of `toHomotopyGroup`).
See more: Friedl, Algebraic Topology I–VI; Møller, From singular chains to Alexander Duality (πₙ as
  classes of maps (Iⁿ, ∂Iⁿ) → (X, x₀), with Iⁿ/∂Iⁿ = Sⁿ); Teleman, Five lectures on topological
  field theory, §3.13, unnumbered.
Catalogue: qt-con-quadratic-refinement-2-x-3-x-of-the-whitehead-bracket. -/
private theorem mem_boundary_of_sphereCollapse_eq {n : ℕ} {y : Fin n → unitInterval}
    (h : sphereCollapse n y = sphereBasepoint n) : y ∈ Cube.boundary (Fin n) := by
  by_contra hy
  rw [sphereCollapse_interior hy, ← sphereChart_infty] at h
  exact OnePoint.coe_ne_infty _ ((sphereChart n).injective h)

/-- The collapse is injective on the interior of `Iⁿ`.
Definition obligation of `equivHomotopyGroup` (injectivity of `toHomotopyGroup`).
See more: Friedl, Algebraic Topology I–VI; Møller, From singular chains to Alexander Duality (πₙ as
  classes of maps (Iⁿ, ∂Iⁿ) → (X, x₀), with Iⁿ/∂Iⁿ = Sⁿ); Teleman, Five lectures on topological
  field theory, §3.13, unnumbered.
Catalogue: qt-con-quadratic-refinement-2-x-3-x-of-the-whitehead-bracket. -/
private theorem sphereCollapse_injOn {n : ℕ} {y y' : Fin n → unitInterval}
    (hy : y ∉ Cube.boundary (Fin n)) (hy' : y' ∉ Cube.boundary (Fin n))
    (h : sphereCollapse n y = sphereCollapse n y') : y = y' := by
  rw [sphereCollapse_interior hy, sphereCollapse_interior hy'] at h
  have h' := OnePoint.coe_injective ((sphereChart n).injective h)
  funext i
  obtain ⟨h0, h1⟩ := notMem_cubeBoundary_iff.1 hy i
  obtain ⟨h0', h1'⟩ := notMem_cubeBoundary_iff.1 hy' i
  rw [← cubeCoord_cubeCoordInv h0 h1, ← cubeCoord_cubeCoordInv h0' h1', congrFun h' i]

/-- Every point of `Sⁿ` other than `e₀` is hit by the collapse.
Definition obligation of `equivHomotopyGroup` (bijectivity of `toHomotopyGroup`).
See more: Friedl, Algebraic Topology I–VI; Møller, From singular chains to Alexander Duality (πₙ as
  classes of maps (Iⁿ, ∂Iⁿ) → (X, x₀), with Iⁿ/∂Iⁿ = Sⁿ); Teleman, Five lectures on topological
  field theory, §3.13, unnumbered.
Catalogue: qt-con-quadratic-refinement-2-x-3-x-of-the-whitehead-bracket. -/
private theorem exists_sphereCollapse_eq {n : ℕ}
    (s : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (hs : s ≠ sphereBasepoint n) :
    ∃ y, sphereCollapse n y = s := by
  obtain ⟨q, rfl⟩ := (sphereChart n).surjective s
  induction q using OnePoint.rec with
  | infty => exact absurd (sphereChart_infty n) hs
  | coe v =>
    refine ⟨fun i => cubeCoord (v i), ?_⟩
    rw [sphereCollapse_interior (cubeCoord_notMem_cubeBoundary v)]
    congr 2
    funext i
    exact cubeCoordInv_cubeCoord (v i)

/-- The collapse extended by one extra point sent to `e₀` (so that it is onto `S⁰` too): a
continuous surjection from a compact space, hence a quotient map.
See more: Friedl, Algebraic Topology I–VI; Møller, From singular chains to Alexander Duality (πₙ as
  classes of maps (Iⁿ, ∂Iⁿ) → (X, x₀), with Iⁿ/∂Iⁿ = Sⁿ); Teleman, Five lectures on topological
  field theory, §3.13, unnumbered.
Catalogue: qt-con-quadratic-refinement-2-x-3-x-of-the-whitehead-bracket. -/
def sphereCollapse' (n : ℕ) :
    C((Fin n → unitInterval) ⊕ Unit, Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  ⟨Sum.elim (sphereCollapse n) fun _ => sphereBasepoint n,
    (sphereCollapse n).continuous.sumElim continuous_const⟩

/-- The extended collapse is surjective.
Definition obligation of `equivHomotopyGroup` (bijectivity of `toHomotopyGroup`).
See more: Friedl, Algebraic Topology I–VI; Møller, From singular chains to Alexander Duality (πₙ as
  classes of maps (Iⁿ, ∂Iⁿ) → (X, x₀), with Iⁿ/∂Iⁿ = Sⁿ); Teleman, Five lectures on topological
  field theory, §3.13, unnumbered.
Catalogue: qt-con-quadratic-refinement-2-x-3-x-of-the-whitehead-bracket. -/
private theorem surjective_sphereCollapse' (n : ℕ) : Function.Surjective (sphereCollapse' n) := by
  intro s
  by_cases hs : s = sphereBasepoint n
  · exact ⟨Sum.inr (), hs.symm⟩
  · obtain ⟨y, hy⟩ := exists_sphereCollapse_eq s hs
    exact ⟨Sum.inl y, hy⟩

/-- A function on `Iⁿ ⊔ pt` constant on `∂Iⁿ ⊔ pt` factors through the extended collapse.
Definition obligation of `equivHomotopyGroup` (bijectivity of `toHomotopyGroup`).
See more: Friedl, Algebraic Topology I–VI; Møller, From singular chains to Alexander Duality (πₙ as
  classes of maps (Iⁿ, ∂Iⁿ) → (X, x₀), with Iⁿ/∂Iⁿ = Sⁿ); Teleman, Five lectures on topological
  field theory, §3.13, unnumbered.
Catalogue: qt-con-quadratic-refinement-2-x-3-x-of-the-whitehead-bracket. -/
private theorem eq_of_sphereCollapse'_eq {n : ℕ} {α : Type*} (F : (Fin n → unitInterval) ⊕ Unit → α)
    (hF : ∀ y ∈ Cube.boundary (Fin n), F (Sum.inl y) = F (Sum.inr ())) {z z'}
    (h : sphereCollapse' n z = sphereCollapse' n z') : F z = F z' := by
  have key : ∀ z, sphereCollapse' n z = sphereBasepoint n → F z = F (Sum.inr ()) := by
    rintro (y | ⟨⟩) hz
    · exact hF y (mem_boundary_of_sphereCollapse_eq hz)
    · rfl
  by_cases hb : sphereCollapse' n z = sphereBasepoint n
  · rw [key z hb, key z' (h ▸ hb)]
  · rcases z with y | ⟨⟩
    · rcases z' with y' | ⟨⟩
      · have hy : y ∉ Cube.boundary (Fin n) := fun hy => hb (sphereCollapse_boundary hy)
        have hy' : y' ∉ Cube.boundary (Fin n) := fun hy' =>
          hb (h.trans (sphereCollapse_boundary hy'))
        rw [sphereCollapse_injOn hy hy' h]
      · exact absurd h hb
    · exact absurd rfl hb

variable {n : ℕ} {X : Type u} [TopologicalSpace X] {x : X}

/-- Sphere model to cube model: the class of a based map `α : (Sⁿ, e₀) → (X, x)` goes to the class
of `α ∘ c`, `c : Iⁿ → Sⁿ` the collapse.
See more: Friedl, Algebraic Topology I–VI; Møller, From singular chains to Alexander Duality (πₙ as
  classes of maps (Iⁿ, ∂Iⁿ) → (X, x₀), with Iⁿ/∂Iⁿ = Sⁿ); Teleman, Five lectures on topological
  field theory, §3.13, unnumbered.
Catalogue: qt-con-quadratic-refinement-2-x-3-x-of-the-whitehead-bracket. -/
def toHomotopyGroup : SphereHomotopyClass n X x → HomotopyGroup (Fin n) X x :=
  Quotient.map (fun f => ⟨f.1.comp (sphereCollapse n), fun y hy => by
      rw [ContinuousMap.comp_apply, sphereCollapse_boundary hy]; exact f.2⟩)
    fun f _ ⟨H⟩ => ⟨{ toHomotopy := H.toHomotopy.compContinuousMap (sphereCollapse n)
                      prop' := fun t y hy => by
                        change H (t, sphereCollapse n y) = f.1 (sphereCollapse n y)
                        rw [sphereCollapse_boundary hy]
                        exact H.eq_fst t (Set.mem_singleton _) }⟩

/-- Every cube class comes from the sphere model: a map `Iⁿ → X` sending `∂Iⁿ` to `x` descends
along the collapse.
See more: Friedl, Algebraic Topology I–VI; Møller, From singular chains to Alexander Duality (πₙ as
  classes of maps (Iⁿ, ∂Iⁿ) → (X, x₀), with Iⁿ/∂Iⁿ = Sⁿ); Teleman, Five lectures on topological
  field theory, §3.13, unnumbered.
Catalogue: qt-con-quadratic-refinement-2-x-3-x-of-the-whitehead-bracket. -/
private theorem toHomotopyGroup_surjective :
    Function.Surjective (toHomotopyGroup (n := n) (X := X) (x := x)) := by
  intro a
  induction a using Quotient.inductionOn with | h p => ?_
  have hq : IsQuotientMap (sphereCollapse' n) :=
    .of_surjective_continuous (surjective_sphereCollapse' n) (sphereCollapse' n).continuous
  let F : C((Fin n → unitInterval) ⊕ Unit, X) :=
    ⟨Sum.elim p fun _ => x, p.1.continuous.sumElim continuous_const⟩
  have hF : Function.FactorsThrough F (sphereCollapse' n) := fun z z' h =>
    eq_of_sphereCollapse'_eq F (fun y hy => GenLoop.boundary p y hy) h
  have hg : ∀ z, hq.lift F hF (sphereCollapse' n z) = F z := fun z =>
    DFunLike.congr_fun (hq.lift_comp F hF) z
  refine ⟨Quotient.mk _ ⟨hq.lift F hF, hg (Sum.inr ())⟩, ?_⟩
  change Quotient.mk _ _ = Quotient.mk _ p
  congr 1
  exact GenLoop.ext _ _ fun y => hg (Sum.inl y)

/-- The sphere-to-cube map is injective: a homotopy rel `∂Iⁿ` descends along `id × c`.
Definition obligation of `equivHomotopyGroup`.
See more: Friedl, Algebraic Topology I–VI; Møller, From singular chains to Alexander Duality (πₙ as
  classes of maps (Iⁿ, ∂Iⁿ) → (X, x₀), with Iⁿ/∂Iⁿ = Sⁿ); Teleman, Five lectures on topological
  field theory, §3.13, unnumbered.
Catalogue: qt-con-quadratic-refinement-2-x-3-x-of-the-whitehead-bracket. -/
private theorem toHomotopyGroup_injective :
    Function.Injective (toHomotopyGroup (n := n) (X := X) (x := x)) := by
  intro a b hab
  induction a using Quotient.inductionOn with | h f => ?_
  induction b using Quotient.inductionOn with | h g => ?_
  obtain ⟨H⟩ := Quotient.exact hab
  let c' : C(unitInterval × ((Fin n → unitInterval) ⊕ Unit),
      unitInterval × Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    ⟨Prod.map id (sphereCollapse' n), continuous_id.prodMap (sphereCollapse' n).continuous⟩
  have hq : IsQuotientMap c' := .of_surjective_continuous
    (Function.surjective_id.prodMap (surjective_sphereCollapse' n)) c'.continuous
  let K₀ : C((unitInterval × (Fin n → unitInterval)) ⊕ (unitInterval × Unit), X) :=
    ⟨Sum.elim H fun _ => x, H.continuous.sumElim continuous_const⟩
  let K : C(unitInterval × ((Fin n → unitInterval) ⊕ Unit), X) :=
    K₀.comp (Homeomorph.prodSumDistrib : unitInterval × ((Fin n → unitInterval) ⊕ Unit) ≃ₜ _)
  have hKl : ∀ t y, K (t, Sum.inl y) = H (t, y) := fun _ _ => by
    simp only [K, K₀, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    rfl
  have hKr : ∀ t, K (t, Sum.inr ()) = x := fun _ => by
    simp only [K, K₀, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    rfl
  have hK : Function.FactorsThrough K c' := by
    rintro ⟨t, z⟩ ⟨t', z'⟩ h
    obtain ⟨rfl, h2⟩ := Prod.ext_iff.1 (h : (t, sphereCollapse' n z) = (t', sphereCollapse' n z'))
    refine eq_of_sphereCollapse'_eq (fun z => K (t, z)) (fun y hy => ?_) h2
    rw [hKl, hKr, H.eq_fst t hy, ContinuousMap.comp_apply, sphereCollapse_boundary hy]
    exact f.2
  have hL : ∀ t z, hq.lift K hK (t, sphereCollapse' n z) = K (t, z) := fun t z =>
    DFunLike.congr_fun (hq.lift_comp K hK) (t, z)
  have hfb : ∀ z, K (0, z) = f.1 (sphereCollapse' n z) := by
    rintro (y | ⟨⟩)
    · exact (hKl _ _).trans (H.apply_zero y)
    · exact (hKr 0).trans f.2.symm
  have hgb : ∀ z, K (1, z) = g.1 (sphereCollapse' n z) := by
    rintro (y | ⟨⟩)
    · exact (hKl _ _).trans (H.apply_one y)
    · exact (hKr 1).trans g.2.symm
  refine Quotient.sound ⟨{ toFun := hq.lift K hK
                           continuous_toFun := (hq.lift K hK).continuous
                           map_zero_left := fun s => ?_
                           map_one_left := fun s => ?_
                           prop' := fun t s hs => ?_ }⟩
  · obtain ⟨z, rfl⟩ := surjective_sphereCollapse' n s
    exact (hL 0 z).trans (hfb z)
  · obtain ⟨z, rfl⟩ := surjective_sphereCollapse' n s
    exact (hL 1 z).trans (hgb z)
  · obtain rfl := Set.mem_singleton_iff.1 hs
    exact (hL t (Sum.inr ())).trans ((hKr t).trans f.2.symm)

variable (n X x) in
/-- Agreement with Mathlib: `πₙ(X, x)` in the sphere model is Mathlib's `HomotopyGroup (Fin n) X x`
(`π_ n X x`, the cube model), by precomposition with the collapse `Iⁿ → Iⁿ/∂Iⁿ ≅ Sⁿ`.
See more: Friedl, Algebraic Topology I–VI; Møller, From singular chains to Alexander Duality (πₙ as
  classes of maps (Iⁿ, ∂Iⁿ) → (X, x₀), with Iⁿ/∂Iⁿ = Sⁿ); Teleman, Five lectures on topological
  field theory, §3.13, unnumbered.
Catalogue: qt-con-quadratic-refinement-2-x-3-x-of-the-whitehead-bracket. -/
def equivHomotopyGroup : SphereHomotopyClass n X x ≃ HomotopyGroup (Fin n) X x :=
  .ofBijective toHomotopyGroup ⟨toHomotopyGroup_injective, toHomotopyGroup_surjective⟩

/-- The group structure of `πₙ₊₁(X, x)` in the sphere model, transported from Mathlib's
`HomotopyGroup (Fin (n + 1)) X x` along `equivHomotopyGroup`.
See more: Friedl, Algebraic Topology I–VI; Møller, From singular chains to Alexander Duality (πₙ as
  classes of maps (Iⁿ, ∂Iⁿ) → (X, x₀), with Iⁿ/∂Iⁿ = Sⁿ); Teleman, Five lectures on topological
  field theory, §3.13, unnumbered.
Catalogue: qt-con-quadratic-refinement-2-x-3-x-of-the-whitehead-bracket. -/
instance instGroup : Group (SphereHomotopyClass (n + 1) X x) :=
  (equivHomotopyGroup (n + 1) X x).group

variable (n X x) in
/-- Agreement with Mathlib as groups: `πₙ₊₁(X, x)` in the sphere model is isomorphic to
`HomotopyGroup (Fin (n + 1)) X x`.
See more: Friedl, Algebraic Topology I–VI; Møller, From singular chains to Alexander Duality (πₙ as
  classes of maps (Iⁿ, ∂Iⁿ) → (X, x₀), with Iⁿ/∂Iⁿ = Sⁿ); Teleman, Five lectures on topological
  field theory, §3.13, unnumbered.
Catalogue: qt-con-quadratic-refinement-2-x-3-x-of-the-whitehead-bracket. -/
def mulEquivHomotopyGroup :
    SphereHomotopyClass (n + 1) X x ≃* HomotopyGroup (Fin (n + 1)) X x :=
  (equivHomotopyGroup (n + 1) X x).mulEquiv

end Agreement

end SphereHomotopyClass

namespace CategoryTheory

namespace PointedFusionCat

variable {k : Type w} [Field k]

/-- Componentwise proof of the coherence laws. -/
local macro "pfc_coh" : tactic => `(tactic| (
  intros; apply Hom₂.ext; ext; try dsimp only
  repeat' erw [Hom₂.comp_hom]
  repeat' erw [Hom₂.id_hom]
  try simp only [categoryStruct_comp_functor, categoryStruct_id_functor, Functor.comp_obj,
    Functor.id_obj, Functor.id_map, Functor.comp_map, Functor.map_id, NatTrans.id_app,
    NatTrans.comp_app, NatTrans.naturality, Functor.whiskerLeft_id', Functor.whiskerLeft_comp,
    Functor.whiskerLeft_app, Functor.whiskerLeft_twice, Functor.whiskerRight_id',
    Functor.whiskerRight_comp, Functor.whiskerRight_app, Functor.whiskerRight_twice,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.leftUnitor_hom_app,
    Functor.rightUnitor_hom_app, Hom.isoMk, Category.comp_id, Category.id_comp, Category.assoc,
    Iso.hom_inv_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc]))

end PointedFusionCat

end CategoryTheory
