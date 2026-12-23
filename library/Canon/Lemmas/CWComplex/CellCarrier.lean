/-
Carriers of cellular chains of lifted cells.
-/
import Canon.EulerStructure.FundamentalFamily
import Canon.Lemmas.CWComplex.CellularChain
import Canon.Lemmas.CWComplex.SkeletonGluing
import Canon.Lemmas.SingularHomology.CellAttachment
import Canon.Lemmas.SingularHomology.RelativeFunctor
import Mathlib.Topology.Covering.Quotient

/-!
# Carriers of cellular chains

The cellular chain of a cell of a filtered space comes from the relative homology of the image
of the closed ball modulo the image of the sphere, and its cellular differential from the
homology of the image of the sphere.  Together with the position of the translates of the cells
of a fundamental family of a covering, this locates the cells at which such chains can have a
non-zero coefficient.

## Main results

* `Topology.RelCWComplex.exists_cellClass_eq_map`,
  `Topology.RelCWComplex.exists_cellularDifferential_cellClass_eq_map`: the carriers.
* `Topology.CWComplex.FundamentalFamily.eq_one_of_smul_lift_eq`,
  `Topology.CWComplex.FundamentalFamily.smul_lift_notMem_liftedSkeletonLT`: a non-trivial
  translate of an open cell of a fundamental family misses the closed cells of the family of
  the same dimension and the preimage of the lower skeleton.
* `Topology.CWComplex.t2Space_of_isCoveringMap`: a covering space of a Hausdorff space is
  Hausdorff.
-/

open CategoryTheory AlgebraicTopology Set Metric

universe u u' v w

namespace Topology.RelCWComplex

variable (R : Type v) [CommRing R] {E : Type u} {X : Type u'} [TopologicalSpace E]
  [TopologicalSpace X] [T2Space X] (p : E → X) (C : Set X) {D : Set X} [RelCWComplex C D]

/-- The image of a map into a stage of the filtration lies in that stage. -/
theorem mapsTo_id_range_liftedSkeletonLT {Z : Type*} {g : Z → E} {n : ℕ}
    (hg : ∀ x, g x ∈ liftedSkeletonLT p C n) :
    MapsTo (ContinuousMap.id E) (range g) (liftedSkeletonLT p C n) := by
  rintro _ ⟨x, rfl⟩
  exact hg x

/-- The image of a set sent into a stage of the filtration lies in that stage. -/
theorem mapsTo_id_image_liftedSkeletonLT {Z : Type*} {g : Z → E} {S : Set Z} {n : ℕ}
    (hg : ∀ x ∈ S, g x ∈ liftedSkeletonLT p C n) :
    MapsTo (ContinuousMap.id E) (g '' S) (liftedSkeletonLT p C n) := by
  rintro _ ⟨x, hx, rfl⟩
  exact hg x hx

/-- The cellular chain of a cell `g` of `E`, a map of the closed ball into the `n`-th stage of
the filtration that carries the sphere into the stage before, is carried by the image of `g`: it
is the image of a class of the relative homology of the image of the ball modulo the image of
the sphere. -/
theorem exists_cellClass_eq_map (n : ℕ) (g : C(closedBall (0 : Fin n → ℝ) 1, E))
    (hg : ∀ x, g x ∈ liftedSkeletonLT p C (n + 1))
    (hsph : ∀ x ∈ {x : closedBall (0 : Fin n → ℝ) 1 | ‖(x : Fin n → ℝ)‖ = 1},
      g x ∈ liftedSkeletonLT p C n) :
    ∃ y : relativeHomology R (range g) (g '' {x | ‖(x : Fin n → ℝ)‖ = 1})
        (image_subset_range _ _) n,
      cellClass R p C n g = (relativeHomology.map R (ContinuousMap.id E)
        (image_subset_range g {x | ‖(x : Fin n → ℝ)‖ = 1}) (liftedSkeletonLT_subset_succ p C n)
        (mapsTo_id_range_liftedSkeletonLT p C hg)
        (mapsTo_id_image_liftedSkeletonLT p C hsph) n).hom y := by
  have hs : ∀ x, (g.comp (stdSimplex.toClosedBall n)) x ∈ range g := fun x => mem_range_self _
  have hb : ∀ z : stdSimplex ℝ (Fin (n + 1)), (∃ i, z i = 0) →
      (g.comp (stdSimplex.toClosedBall n)) z ∈ g '' {x | ‖(x : Fin n → ℝ)‖ = 1} :=
    fun z hz => ⟨_, (stdSimplex.norm_toClosedBall_eq_one_iff n z).2 hz, rfl⟩
  have hcyc := isCycle_toRelativeChainComplex_ofSimplex_of_boundary R
    (image_subset_range g {x | ‖(x : Fin n → ℝ)‖ = 1}) n (g.comp (stdSimplex.toClosedBall n)) hs hb
  have h1 := relativeHomology.map_ofSimplex R
    (image_subset_range g {x | ‖(x : Fin n → ℝ)‖ = 1}) n
    (ContinuousMap.id E) (liftedSkeletonLT_subset_succ p C n)
    (mapsTo_id_range_liftedSkeletonLT p C hg) (mapsTo_id_image_liftedSkeletonLT p C hsph)
    (g.comp (stdSimplex.toClosedBall n)) hs hcyc
  exact ⟨_, h1.symm⟩

/-- The cellular differential of the chain of a cell `g` of `E` is carried by the image under
`g` of the sphere: it is the image of a class of the homology of that image. -/
theorem exists_cellularDifferential_cellClass_eq_map (n : ℕ)
    (g : C(closedBall (0 : Fin (n + 1) → ℝ) 1, E))
    (hg : ∀ x, g x ∈ liftedSkeletonLT p C (n + 2))
    (hsph : ∀ x ∈ {x : closedBall (0 : Fin (n + 1) → ℝ) 1 | ‖(x : Fin (n + 1) → ℝ)‖ = 1},
      g x ∈ liftedSkeletonLT p C (n + 1)) :
    ∃ y : relativeHomology R (g '' {x | ‖(x : Fin (n + 1) → ℝ)‖ = 1}) ∅ (empty_subset _) n,
      (cellularDifferential R p C n).hom (cellClass R p C (n + 1) g) =
        (relativeHomology.map R (ContinuousMap.id E)
          (empty_subset (g '' {x | ‖(x : Fin (n + 1) → ℝ)‖ = 1}))
          (liftedSkeletonLT_subset_succ p C n)
          (mapsTo_id_image_liftedSkeletonLT p C hsph) (mapsTo_empty _ _) n).hom y := by
  obtain ⟨y₀, hy₀⟩ := exists_cellClass_eq_map R p C (n + 1) g hg hsph
  have hS := mapsTo_id_image_liftedSkeletonLT p C hsph
  have hA := mapsTo_id_range_liftedSkeletonLT p C hg
  have h1 := congrArg (fun f => f.hom y₀) (relativeHomology.boundary_naturality R
    (ContinuousMap.id E) (image_subset_range g {x | ‖(x : Fin (n + 1) → ℝ)‖ = 1})
    (liftedSkeletonLT_subset_succ p C (n + 1)) hA hS n)
  have h2 := congrArg (fun f => f.hom ((relativeHomology.boundary R (range g)
      (g '' {x | ‖(x : Fin (n + 1) → ℝ)‖ = 1}) (image_subset_range _ _) n).hom y₀))
    (relativeHomology.fromAbsolute_naturality R (ContinuousMap.id E)
      (empty_subset (g '' {x | ‖(x : Fin (n + 1) → ℝ)‖ = 1}))
      (liftedSkeletonLT_subset_succ p C n) hS (mapsTo_empty _ _) n)
  refine ⟨(relativeHomology.fromAbsolute R _ ∅ (empty_subset _) n).hom
    ((relativeHomology.boundary R (range g) (g '' {x | ‖(x : Fin (n + 1) → ℝ)‖ = 1})
      (image_subset_range _ _) n).hom y₀), ?_⟩
  rw [hy₀]
  refine Eq.trans ?_ h2.symm
  exact congrArg (relativeHomology.fromAbsolute R (liftedSkeletonLT p C (n + 1))
    (liftedSkeletonLT p C n) (liftedSkeletonLT_subset_succ p C n) n).hom h1.symm

end Topology.RelCWComplex

namespace Topology.CWComplex

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X] [T2Space X]
  [CWComplex (univ : Set X)] {p : E → X} {G : Type w} [Group G] [MulAction G E]

omit [CWComplex (univ : Set X)] in
/-- The total space of a covering of a Hausdorff space is a Hausdorff space. -/
theorem t2Space_of_isCoveringMap (hp : IsCoveringMap p) : T2Space E := by
  refine ⟨fun e e' hne => ?_⟩
  by_cases h : p e = p e'
  · exact hp.isSeparatedMap e e' h hne
  · obtain ⟨U, V, hU, hV, heU, heV, hUV⟩ := t2_separation h
    exact ⟨p ⁻¹' U, p ⁻¹' V, hU.preimage hp.continuous, hV.preimage hp.continuous, heU, heV,
      hUV.preimage p⟩

/-- A translate of an open cell of a fundamental family meets a closed cell of the family of the
same dimension only for the trivial translation. -/
theorem FundamentalFamily.eq_one_of_smul_lift_eq (hp : IsQuotientCoveringMap p G)
    (f : FundamentalFamily p) {n : ℕ} {i i' : cell (univ : Set X) n} {g : G}
    {v w : closedBall (0 : Fin n → ℝ) 1} (hv : ‖(v : Fin n → ℝ)‖ < 1)
    (h : g • f.lift n i v = f.lift n i' w) : g = 1 := by
  have : IsCancelSMul G E := hp.isCancelSMul
  have h1 : map n i (v : Fin n → ℝ) = map n i' (w : Fin n → ℝ) := by
    rw [← f.apply_lift, ← f.apply_lift, ← h, hp.map_smul]
  have hvb : (v : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1 := mem_ball_zero_iff.2 hv
  have hwb : (w : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1 := by
    by_contra hw
    have hws : (w : Fin n → ℝ) ∈ sphere (0 : Fin n → ℝ) 1 := by
      have h2 := mem_closedBall_zero_iff.1 w.2
      rw [mem_ball_zero_iff, not_lt] at hw
      exact mem_sphere_zero_iff_norm.2 (le_antisymm h2 hw)
    have h3 : map n i (v : Fin n → ℝ) ∈ (RelCWComplex.skeletonLT (univ : Set X) n : Set X) := by
      rw [h1]
      exact (RelCWComplex.map_mem_skeletonLT_iff i' w.2).2 hws
    have h4 := (RelCWComplex.map_mem_skeletonLT_iff i v.2).1 h3
    rw [mem_sphere_zero_iff_norm] at h4
    exact hv.ne h4
  obtain ⟨h5, h6⟩ := RelCWComplex.eq_of_map_eq_map hvb hwb h1
  subst h5
  have h7 : v = w := Subtype.ext h6
  subst h7
  exact IsCancelSMul.right_cancel g 1 (f.lift n i v) (by rw [h, one_smul])

/-- A translate of an open cell of dimension `n` of a fundamental family does not meet the
preimage of the skeleton of the cells of dimension less than `n`. -/
theorem FundamentalFamily.smul_lift_notMem_liftedSkeletonLT (hp : IsQuotientCoveringMap p G)
    (f : FundamentalFamily p) {n : ℕ} (i : cell (univ : Set X) n) (g : G)
    {v : closedBall (0 : Fin n → ℝ) 1} (hv : ‖(v : Fin n → ℝ)‖ < 1) :
    g • f.lift n i v ∉ RelCWComplex.liftedSkeletonLT p (univ : Set X) n := by
  intro h
  have h1 : map n i (v : Fin n → ℝ) ∈ (RelCWComplex.skeletonLT (univ : Set X) n : Set X) := by
    have h2 : p (g • f.lift n i v) ∈ (RelCWComplex.skeletonLT (univ : Set X) n : Set X) := h
    rwa [hp.map_smul, f.apply_lift] at h2
  have h3 := (RelCWComplex.map_mem_skeletonLT_iff i v.2).1 h1
  rw [mem_sphere_zero_iff_norm] at h3
  exact hv.ne h3

end Topology.CWComplex
