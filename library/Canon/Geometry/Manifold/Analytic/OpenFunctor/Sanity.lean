import Canon.Geometry.Manifold.Analytic.OpenFunctor
import Canon.Geometry.Manifold.Analytic.StandardSheaf.Sanity

universe w u

open CategoryTheory Limits Topology TopologicalSpace Set TopCat.Sheaf Manifold
open StandardSheafSanity
open scoped Manifold ContDiff

namespace OpenFunctorSanity

/-- The graph `{(x, 0)}` of the constant `0` is subanalytic in `ℝ²`. -/
theorem isSubanalytic_graph_zero :
    IsSubanalytic (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (range fun x : ℝ => (x, (0 : ℝ))) := by
  have hA := isProperAnalyticImageIn_range_prod (f := fun t => (t, (0 : ℝ)))
    (contMDiff_prodMk_real contDiff_id contDiff_const) isProperMap_id
  refine isSubanalytic_union_sdiff hA isProperAnalyticImageIn_lowerParabola hA
    isProperAnalyticImageIn_lowerParabola ?_
  rw [union_self]
  ext ⟨x, y⟩
  simp only [mem_sdiff, mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨x, rfl, rfl⟩
    refine ⟨⟨x, rfl, rfl⟩, ?_⟩
    rintro ⟨t, -, ht⟩
    nlinarith [sq_nonneg t]
  · rintro ⟨h, -⟩
    exact h

/-- The graph `{(x, max(x, 0))}` is subanalytic in `ℝ²`: it is
`{(t, 0)} ∖ {(t², 0)} ∪ {(t², t²)}`. -/
theorem isSubanalytic_graph_max_zero :
    IsSubanalytic (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (range fun x : ℝ => (x, max x 0)) := by
  refine isSubanalytic_union_sdiff
    (isProperAnalyticImageIn_range_prod (f := fun t => (t, 0))
      (contMDiff_prodMk_real contDiff_id contDiff_const) isProperMap_id)
    (isProperAnalyticImageIn_range_prod (f := fun t => (t ^ 2, 0))
      (contMDiff_prodMk_real (contDiff_id.pow 2) contDiff_const) isProperMap_real_sq)
    (isProperAnalyticImageIn_range_prod (f := fun t => (t ^ 2, t ^ 2))
      (contMDiff_prodMk_real (contDiff_id.pow 2) (contDiff_id.pow 2)) isProperMap_real_sq)
    isProperAnalyticImageIn_lowerParabola ?_
  ext ⟨x, y⟩
  simp only [mem_union, mem_sdiff, mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨x, rfl, rfl⟩
    rcases lt_or_ge x 0 with hx | hx
    · refine Or.inl ⟨⟨x, rfl, (max_eq_right hx.le).symm⟩, ?_⟩
      rintro ⟨t, ht, -⟩
      nlinarith [sq_nonneg t]
    · refine Or.inr ⟨⟨√x, Real.sq_sqrt hx, by rw [Real.sq_sqrt hx, max_eq_left hx]⟩, ?_⟩
      rintro ⟨t, -, ht⟩
      nlinarith [sq_nonneg t, le_max_right x 0]
  · rintro (⟨⟨t, rfl, rfl⟩, h⟩ | ⟨⟨t, rfl, rfl⟩, -⟩)
    · refine ⟨t, rfl, ?_⟩
      rcases lt_or_ge t 0 with ht | ht
      · exact max_eq_right ht.le
      · exact absurd ⟨√t, Real.sq_sqrt ht, rfl⟩ h
    · exact ⟨t ^ 2, rfl, max_eq_left (sq_nonneg t)⟩

/-- `max(x, 0)` is smooth where it is positive (there it is `x`). -/
theorem contMDiffOn_max_zero :
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun x : ℝ => max x 0) {x | 0 < max x 0} := by
  refine contMDiffOn_iff_contDiffOn.2 fun x hx => ?_
  have hx : 0 < x := by
    have hx' : 0 < max x 0 := hx
    rcases lt_max_iff.1 hx' with h | h
    · exact h
    · exact absurd h (lt_irrefl 0)
  refine (contDiff_id.contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact max_eq_left (le_of_lt hy)

/-- The open half-line as an object `((0, ∞), max(x, 0))` of `Open(ℝ)` relative to the
subanalytic sets (`S := subanalyticSetSystem`, the sets `Can(ℝ)` of the subanalytic category):
`max(x, 0)` vanishes exactly on the complement `(-∞, 0]`, is continuous, smooth on `(0, ∞)`, and
has subanalytic graph. -/
noncomputable def ioiMax : OpenWithDefiningFunction subanalyticSetSystem.{0} 𝓘(ℝ, ℝ) ℝ where
  carrier := Ioi 0
  mem_sets := isSubanalytic_Ioi
  definingFunction x := max x 0
  isDefiningFunction := by
    refine ⟨fun x => le_max_right _ _, ?_⟩
    ext x
    rw [mem_preimage, mem_singleton_iff, max_eq_right_iff, mem_compl_iff, mem_Ioi, not_lt]
  continuous_definingFunction := continuous_id.max continuous_const
  contMDiffOn_definingFunction := contMDiffOn_max_zero
  graph_mem_sets := isSubanalytic_graph_max_zero

/-- Instance: the open half-line `(0, ∞) ⊂ ℝ` with `m = max(x, 0)`, a defining function for its
complement `(-∞, 0]`, is an object of `Open(ℝ)` relative to the subanalytic sets: `m` is
continuous, smooth on `{m > 0} = (0, ∞)`, with subanalytic graph. Fails if `m` is asked to define
`U` itself (zero set `(0, ∞)`) or its boundary `∂U = {0}` (as in `Sub(X)`) instead of `X ∖ U`.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §4.4, unnumbered (p. 17).
Catalogue: rt-con-dg-functor-p-open-sh. -/
theorem exists_openWithDefiningFunction_Ioi :
    ∃ U : OpenWithDefiningFunction subanalyticSetSystem.{0} 𝓘(ℝ, ℝ) ℝ,
      U.carrier = Ioi 0 ∧ U.definingFunction = fun x => max x 0 :=
  ⟨ioiMax, rfl, rfl⟩

/-- Non-instance: the whole line has empty complement, so no object `(ℝ, m)` of `Open(ℝ)` relative
to the subanalytic sets has `m = 0`. Fails if `m` is asked to define the closure `Ū` or `U`
itself (then `m = 0` would do), or if the zero-set condition on `m` is dropped.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §4.4, unnumbered (p. 17).
Catalogue: rt-con-dg-functor-p-open-sh. -/
theorem not_exists_univ_definingFunction_eq_zero :
    ¬ ∃ U : OpenWithDefiningFunction subanalyticSetSystem.{0} 𝓘(ℝ, ℝ) ℝ,
      U.carrier = univ ∧ U.definingFunction = 0 := by
  rintro ⟨U, h₁, h₂⟩
  have h : (0 : ℝ) ∈ U.carrierᶜ := by
    rw [← U.isDefiningFunction.2, h₂]; rfl
  rw [h₁] at h
  exact h (mem_univ _)

/-- Non-instance: the step `m = 1` on `(0, ∞)`, `0` on `(-∞, 0]` is nonnegative with zero set the
complement `(-∞, 0]` of `(0, ∞)`, and smooth on `{m > 0} = (0, ∞)`, but it is not continuous
(`{m < 1/2} = (-∞, 0]` is not open), so `((0, ∞), m)` is not an object of `Open(ℝ)`: the sets
`X_{m > η}` of §4.5 must be open. Fails if the continuity of `m` is dropped.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §4.4, unnumbered (p. 17).
Catalogue: rt-con-dg-functor-p-open-sh. -/
theorem not_exists_Ioi_definingFunction_step :
    ¬ ∃ U : OpenWithDefiningFunction subanalyticSetSystem.{0} 𝓘(ℝ, ℝ) ℝ,
      U.carrier = Ioi 0 ∧ U.definingFunction = fun x => if 0 < x then 1 else 0 := by
  rintro ⟨U, -, h⟩
  have hopen : IsOpen ((fun x : ℝ => if 0 < x then (1 : ℝ) else 0) ⁻¹' Iio (1 / 2)) :=
    isOpen_Iio.preimage (h ▸ U.continuous_definingFunction)
  have hpre : (fun x : ℝ => if 0 < x then (1 : ℝ) else 0) ⁻¹' Iio (1 / 2) = Iic 0 := by
    ext x
    simp only [mem_preimage, mem_Iio, mem_Iic]
    split_ifs with hx
    · exact ⟨fun h' => by norm_num at h', fun h' => absurd hx (not_lt.2 h')⟩
    · exact ⟨fun _ => not_lt.1 hx, fun _ => by norm_num⟩
  rw [hpre] at hopen
  have h0 : (0 : ℝ) ∈ interior (Iic (0 : ℝ)) := hopen.interior_eq.symm ▸ mem_Iic.2 le_rfl
  rw [interior_Iic] at h0
  exact lt_irrefl (0 : ℝ) h0

/-- Degenerate case: the empty subset of `ℝ`, with `m = 0` (a defining function for the complement
`ℝ`), is an object of `Open(ℝ)` relative to the subanalytic sets, and `P(∅) = i_*R_∅ = 0`. Fails
if `Open(X)` requires `U` nonempty, if `m` is asked to define `U` or its boundary (then `m = 0` is
excluded), or if `P` adds a contribution on `X ∖ U` (the constant sheaf `R_X` in place of the
pushforward of `R_U`).
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §4.4, unnumbered (p. 17).
Catalogue: rt-con-dg-functor-p-open-sh. -/
theorem exists_carrier_eq_empty_isZero_standardSheaf
    (R : Type) [Ring R] [HasDerivedCategory.{w} ((TopCat.of ℝ).Sheaf (ModuleCat.{0} R))]
    [∀ Y : Set ℝ, HasDerivedCategory.{w} ((TopCat.of Y).Sheaf (ModuleCat.{0} R))] :
    ∃ U : OpenWithDefiningFunction subanalyticSetSystem.{0} 𝓘(ℝ, ℝ) ℝ,
      U.carrier = ∅ ∧ U.definingFunction = 0 ∧ IsZero (U.standardSheaf R) := by
  let U : OpenWithDefiningFunction subanalyticSetSystem.{0} 𝓘(ℝ, ℝ) ℝ :=
    { carrier := ∅
      mem_sets := (empty_mem_and_univ_mem_subanalyticSetSystem 𝓘(ℝ, ℝ) ℝ).1
      definingFunction := 0
      isDefiningFunction := ⟨fun _ => le_rfl, by
        rw [compl_empty]; exact eq_univ_of_forall fun _ => rfl⟩
      continuous_definingFunction := continuous_const
      contMDiffOn_definingFunction := contMDiffOn_const
      graph_mem_sets := isSubanalytic_graph_zero }
  have : IsEmpty U.carrier := inferInstanceAs (IsEmpty (∅ : Set ℝ))
  exact ⟨U, rfl, rfl, isZero_standardSheaf_of_isEmpty R _ _⟩

variable (S : AnalyticManifoldSetSystem.{u}) {E : Type u} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type u} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace H M] [IsManifold I ω M] (R : Type u) [Ring R]
  [HasDerivedCategory.{w} ((TopCat.of M).Sheaf (ModuleCat.{u} R))]
  [∀ Y : Set M, HasDerivedCategory.{w} ((TopCat.of Y).Sheaf (ModuleCat.{u} R))]

/-- `H⁰(P(U)) ≅ i_*R_U`: on an object `U = (U, m)` of `Open(X)` (relative to any set system) the
functor `P` takes the derived pushforward of the constant sheaf on `U` itself, in degree `0`.
Fails for `i_!R_U` (extension by zero) in place of `i_*R_U` (for `U = (0, ∞) ⊂ ℝ` the stalks at
`0` are `0` and `R`), for `R_U` placed in another degree, and for the constant sheaf on `X`.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §4.4, unnumbered (p. 17).
Catalogue: rt-con-dg-functor-p-open-sh. -/
theorem nonempty_homology_zero_standardSheaf_iso (U : OpenWithDefiningFunction S I M) :
    Nonempty ((DerivedCategory.Plus.homologyFunctor _ 0).obj (U.standardSheaf R) ≅
      (pushforward (ModuleCat.{u} R) (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
        TopCat.of U.carrier ⟶ TopCat.of M)).obj
        ((constantSheaf (Opens.grothendieckTopology (TopCat.of U.carrier))
          (ModuleCat.{u} R)).obj (ModuleCat.of R R))) :=
  StandardSheafSanity.nonempty_homology_zero_standardSheaf_iso R _ _

end OpenFunctorSanity
