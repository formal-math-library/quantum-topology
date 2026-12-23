import Canon.Geometry.Diffeology.Diffeology
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Tests for diffeologies

* For a diffeology, the plots on open subsets of the spaces `ℝⁿ` satisfy the three axioms of the
  source: constants, smooth reparametrisation and locality.
* Conversely, every family of maps on the open subsets of the spaces `ℝⁿ` that satisfies these
  axioms is the family of plots on open subsets of exactly one diffeology; in particular a
  diffeology is determined by its plots.
* The standard diffeology of the real line has the smooth maps as plots; the absolute value is
  not one of them, but it is a plot of the coarse diffeology, for which every map is a plot, so
  that a set may carry several diffeologies.
* The injective maps and the bounded maps into the real line are not the plots of any
  diffeology: the first family lacks the constants, the second is not local.
-/

namespace DiffeologySanity

open scoped ContDiff

open Diffeology

universe u

variable {X : Type u}

/-- The plots of a diffeology on a subset `U` of `ℝⁿ`: the maps whose composites with the smooth
maps `ℝᵐ → ℝⁿ` with values in `U` are plots. -/
def IsPlotOn (D : Diffeology X) {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) (p : U → X) : Prop :=
  ∀ (m : ℕ) (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) (hf : ∀ x, f x ∈ U),
    ContDiff ℝ ∞ f → @IsPlot X D m fun x => p ⟨f x, hf x⟩

/-- Constants: for a diffeology on `X`, every constant map on a subset of `ℝⁿ` is a plot. -/
theorem isPlotOn_const (D : Diffeology X) {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) (x : X) :
    IsPlotOn D U fun _ => x :=
  fun m _ _ _ => @isPlot_const X D m x

/-- Smooth reparametrisation: if `p` is a plot on `U` and `f` is smooth on `V` and maps `V` into
`U`, then `p ∘ f` is a plot on `V`. -/
theorem isPlotOn_comp (D : Diffeology X) {n m : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {V : Set (EuclideanSpace ℝ (Fin m))} {p : U → X} (hp : IsPlotOn D U p)
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)} (hf : Set.MapsTo f V U)
    (hfc : ContDiffOn ℝ ∞ f V) : IsPlotOn D V (p ∘ hf.restrict) :=
  fun k g hg hgc => hp k (f ∘ g) (fun y => hf (hg y)) (hfc.comp_contDiff hgc hg)

/-- Locality: if `U` is the union of open sets `W i`, a map on `U` is a plot exactly when its
restriction to every `W i` is a plot. -/
theorem isPlotOn_iff_forall_restrict (D : Diffeology X) {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {ι : Type} (W : ι → Set (EuclideanSpace ℝ (Fin n)))
    (hW : ∀ i, IsOpen (W i)) (hU : U = ⋃ i, W i) (p : U → X) :
    IsPlotOn D U p ↔
      ∀ i, IsPlotOn D (W i)
        (p ∘ Set.inclusion ((Set.subset_iUnion W i).trans hU.symm.subset)) := by
  refine ⟨fun hp i m g hg hgc =>
    hp m g (fun y => (Set.subset_iUnion W i).trans hU.symm.subset (hg y)) hgc, fun h m g hg hgc => ?_⟩
  refine @DiffeologicalSpace.locality X D m _ fun y => ?_
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hU.subset (hg y))
  exact ⟨g ⁻¹' W i, (hW i).preimage hgc.continuous, hi, fun {k f} hf hfc =>
    h i k (g ∘ f) hf (hgc.comp hfc)⟩

/-- The plots on the whole of `ℝⁿ`, regarded as an open subset of itself, are the plots of the
diffeology. -/
theorem isPlotOn_univ_iff_isPlot (D : Diffeology X) {n : ℕ}
    (q : EuclideanSpace ℝ (Fin n) → X) :
    IsPlotOn D Set.univ (fun x : (Set.univ : Set (EuclideanSpace ℝ (Fin n))) => q x) ↔
      @IsPlot X D n q :=
  ⟨fun h => h n id (fun x => Set.mem_univ x) contDiff_id,
    fun h _ _ _ hf => @isPlot_reparam X D _ _ _ _ h hf⟩

/-- A diffeology is determined by its plots. -/
theorem eq_of_isPlot_iff (D₁ D₂ : Diffeology X)
    (h : ∀ (n : ℕ) (p : EuclideanSpace ℝ (Fin n) → X), @IsPlot X D₁ n p ↔ @IsPlot X D₂ n p) :
    D₁ = D₂ :=
  DiffeologicalSpace.ext (funext fun n => funext fun p => propext (h n p))

/-- Every family of maps on the open subsets of the spaces `ℝⁿ` that contains the constants, is
closed under smooth reparametrisation and is local is the family of plots on open subsets of
exactly one diffeology. -/
theorem existsUnique_diffeology_of_plotsOn
    (P : ∀ {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))), Set (U → X))
    (hconst : ∀ {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) (x : X), IsOpen U →
      (fun _ => x) ∈ P U)
    (hcomp : ∀ {n m : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
      {V : Set (EuclideanSpace ℝ (Fin m))} (p : U → X)
      (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) (hf : Set.MapsTo f V U),
      IsOpen U → IsOpen V → p ∈ P U → ContDiffOn ℝ ∞ f V → p ∘ hf.restrict ∈ P V)
    (hloc : ∀ {n : ℕ} {ι : Type} (W : ι → Set (EuclideanSpace ℝ (Fin n)))
      (p : (⋃ i, W i) → X), (∀ i, IsOpen (W i)) →
      (∀ i, p ∘ Set.inclusion (Set.subset_iUnion W i) ∈ P (W i)) → p ∈ P (⋃ i, W i)) :
    ∃! D : Diffeology X, ∀ {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) (p : U → X),
      IsOpen U → (IsPlotOn D U p ↔ p ∈ P U) := by
  let core : DiffeologicalSpace.CorePlotsOn X :=
    { isPlotOn := fun {n u} _ p => u.domRestrict p ∈ P u
      isPlotOn_congr := fun {n u} _ {p q} h => by
        rw [Set.domRestrict_eq_domRestrict_iff.mpr h]
      isPlot_const := fun {n} x => hconst Set.univ x isOpen_univ
      isPlotOn_reparam := fun {n m u v hu} hv {p f} h hp hf =>
        hcomp (u.domRestrict p) f h hu hv hp hf
      locality := fun {n u} hu {p} hp => by
        choose v hv hxv hpv using hp
        have hopen : ∀ x : u, IsOpen (v x.1 x.2 ∩ u) := fun x => (hv x.1 x.2).inter hu
        have key := hloc (fun x : u => v x.1 x.2 ∩ u)
          ((⋃ x : u, v x.1 x.2 ∩ u).domRestrict p) hopen fun x =>
            hcomp ((v x.1 x.2).domRestrict p) id
              (fun y hy => hy.1 : Set.MapsTo id (v x.1 x.2 ∩ u) (v x.1 x.2))
              (hv x.1 x.2) (hopen x) (hpv x.1 x.2) contDiffOn_id
        exact hcomp _ id
          (fun y hy => Set.mem_iUnion.2 ⟨⟨y, hy⟩, hxv y hy, hy⟩ :
            Set.MapsTo id u (⋃ x : u, v x.1 x.2 ∩ u))
          (isOpen_iUnion hopen) hu key contDiffOn_id }
  have hD : ∀ {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) (p : U → X), IsOpen U →
      (IsPlotOn (DiffeologicalSpace.ofCorePlotsOn core) U p ↔ p ∈ P U) := by
    intro n U p hU
    constructor
    · intro h
      have hball : ∀ x : U, ∃ ε : ℝ, 0 < ε ∧ Metric.ball x.1 ε ⊆ U := fun x =>
        Metric.isOpen_iff.mp hU x.1 x.2
      choose ε hε hεU using hball
      have hmem : ∀ (x : U) (y : EuclideanSpace ℝ (Fin n)),
          OpenPartialHomeomorph.univBall x.1 (ε x) y ∈ Metric.ball x.1 (ε x) := fun x y => by
        have h1 := (OpenPartialHomeomorph.univBall x.1 (ε x)).map_source (x := y)
          (by rw [OpenPartialHomeomorph.univBall_source]; exact Set.mem_univ y)
        rwa [OpenPartialHomeomorph.univBall_target x.1 (hε x)] at h1
      have hpiece : ∀ x : U,
          (fun y : Metric.ball x.1 (ε x) => p ⟨y.1, hεU x y.2⟩) ∈ P (Metric.ball x.1 (ε x)) := by
        intro x
        have h1 : Set.univ.domRestrict (fun y : EuclideanSpace ℝ (Fin n) =>
            p ⟨OpenPartialHomeomorph.univBall x.1 (ε x) y, hεU x (hmem x y)⟩) ∈ P Set.univ :=
          h n (OpenPartialHomeomorph.univBall x.1 (ε x)) (fun y => hεU x (hmem x y))
            OpenPartialHomeomorph.contDiff_univBall
        have h2 := hcomp _ (OpenPartialHomeomorph.univBall x.1 (ε x)).symm
          (Set.mapsTo_univ _ (Metric.ball x.1 (ε x))) isOpen_univ Metric.isOpen_ball h1
          (OpenPartialHomeomorph.contDiffOn_univBall_symm (c := x.1) (r := ε x))
        convert h2 using 1
        funext y
        refine congrArg p (Subtype.ext ?_)
        exact ((OpenPartialHomeomorph.univBall x.1 (ε x)).right_inv
          (by rw [OpenPartialHomeomorph.univBall_target x.1 (hε x)]; exact y.2)).symm
      have hsub : (⋃ x : U, Metric.ball x.1 (ε x)) ⊆ U := Set.iUnion_subset hεU
      have key := hloc (fun x : U => Metric.ball x.1 (ε x))
        (fun z : ↥(⋃ x : U, Metric.ball x.1 (ε x)) => p ⟨z.1, hsub z.2⟩)
        (fun _ => Metric.isOpen_ball) hpiece
      exact hcomp _ id
        (fun y hy => Set.mem_iUnion.2 ⟨⟨y, hy⟩, Metric.mem_ball_self (hε ⟨y, hy⟩)⟩ :
          Set.MapsTo id U (⋃ x : U, Metric.ball x.1 (ε x)))
        (isOpen_iUnion fun _ => Metric.isOpen_ball) hU key contDiffOn_id
    · intro hp m f hf hfc
      exact hcomp p f (fun x _ => hf x) hU isOpen_univ hp hfc.contDiffOn
  refine ⟨DiffeologicalSpace.ofCorePlotsOn core, fun {n} => hD, fun D' hD' => ?_⟩
  refine eq_of_isPlot_iff _ _ fun n q => ?_
  rw [← isPlotOn_univ_iff_isPlot D' q, ← isPlotOn_univ_iff_isPlot _ q,
    hD' Set.univ _ isOpen_univ, hD Set.univ _ isOpen_univ]

/-- The plots of the standard diffeology of the real line are the smooth maps. -/
theorem isPlot_real_iff_contDiff {n : ℕ} (p : EuclideanSpace ℝ (Fin n) → ℝ) :
    @IsPlot ℝ (inferInstance : Diffeology ℝ) n p ↔ ContDiff ℝ ∞ p :=
  isPlot_iff_contDiff

/-- The absolute value of the coordinate of `ℝ¹` is not a plot of the standard diffeology of the
real line. -/
theorem not_isPlot_real_abs :
    ¬@IsPlot ℝ (inferInstance : Diffeology ℝ) 1
      fun x : EuclideanSpace ℝ (Fin 1) => |EuclideanSpace.proj (0 : Fin 1) x| :=
  fun h => by
    have hl : ContDiff ℝ ∞ fun t : ℝ => t • (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) :=
      contDiff_id.smul contDiff_const
    have habs : ContDiff ℝ ∞ fun t : ℝ => |t| := by
      convert ((isPlot_real_iff_contDiff _).1 h).comp hl using 2 with t
      simp
    exact not_differentiableAt_abs_zero ((habs.differentiable (by simp)) 0)

/-- The coarse diffeology on a set: every map is a plot. -/
abbrev coarse (X : Type u) : Diffeology X where
  plots _ := Set.univ
  constant_plots _ := trivial
  plot_reparam _ _ := trivial
  locality _ := trivial

/-- Every map is a plot of the coarse diffeology. -/
theorem isPlot_coarse {n : ℕ} (p : EuclideanSpace ℝ (Fin n) → X) : @IsPlot X (coarse X) n p :=
  trivial

/-- The real line carries at least two diffeologies: the coarse one is not the standard one. -/
theorem coarse_real_ne : coarse ℝ ≠ (inferInstance : Diffeology ℝ) := fun h =>
  not_isPlot_real_abs (h ▸ isPlot_coarse _)

/-- The injective maps into the real line are not the plots of a diffeology: constant maps are
plots. -/
theorem not_exists_diffeology_isPlot_iff_injective :
    ¬∃ D : Diffeology ℝ, ∀ p : EuclideanSpace ℝ (Fin 1) → ℝ,
      @IsPlot ℝ D 1 p ↔ Function.Injective p := by
  rintro ⟨D, hD⟩
  have hinj := (hD fun _ => 0).1 (@isPlot_const ℝ D 1 0)
  have h01 : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = 0 := hinj rfl
  have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h01
  simp at this

/-- The bounded maps into the real line are not the plots of a diffeology: the coordinate of
`ℝ¹` is bounded near every point but is not bounded. -/
theorem not_exists_diffeology_isPlot_iff_isBounded :
    ¬∃ D : Diffeology ℝ, ∀ (n : ℕ) (p : EuclideanSpace ℝ (Fin n) → ℝ),
      @IsPlot ℝ D n p ↔ Bornology.IsBounded (Set.range p) := by
  rintro ⟨D, hD⟩
  have hplot : @IsPlot ℝ D 1 (EuclideanSpace.proj (0 : Fin 1)) := by
    refine @DiffeologicalSpace.locality ℝ D 1 _ fun x => ?_
    refine ⟨Metric.ball x 1, Metric.isOpen_ball, Metric.mem_ball_self one_pos, ?_⟩
    intro m f hf _
    refine (hD m (EuclideanSpace.proj (0 : Fin 1) ∘ f)).2 ?_
    have hb : Bornology.IsBounded
        ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) → ℝ) '' Metric.ball x 1) :=
      (ContinuousLinearMap.lipschitz
        (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)).isBounded_image
          Metric.isBounded_ball
    exact hb.subset (Set.range_subset_iff.2 fun y => ⟨f y, hf y, rfl⟩)
  have hrange : Set.range (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) → ℝ) =
      Set.univ :=
    Set.eq_univ_of_forall fun t => ⟨EuclideanSpace.single (0 : Fin 1) t, by simp⟩
  have hbdd := (hD 1 _).1 hplot
  rw [hrange] at hbdd
  exact NormedSpace.unbounded_univ ℝ ℝ hbdd

end DiffeologySanity
