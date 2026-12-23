import Canon.Geometry.Manifold.Analytic.StandardSheaf
import Canon.AlgebraicGeometry.Perverse.Extension.Sanity
import Canon.Geometry.Manifold.Analytic.Subanalytic.Sanity
import Canon.Geometry.Manifold.Analytic.GeometricCategory.Sanity
import Canon.Algebra.Homology.DerivedCategory.SheafCohomology.Sanity
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Geometry.RingedSpace.Stalks

universe w u

open CategoryTheory Limits Topology TopologicalSpace Set TopCat.Sheaf Manifold
open scoped Manifold ContDiff

namespace StandardSheafSanity

section Sheaves

variable {M : Type u} [TopologicalSpace M] (R : Type u) [Ring R]
  [HasDerivedCategory.{w} ((TopCat.of M).Sheaf (ModuleCat.{u} R))]

/-- `H⁰(i_*F) ≅ i_*F`: the standard object is the derived pushforward of `F` in degree `0`, whose
`H⁰` is the underived pushforward (`(i_*F)(V) = F(V ∩ Y)`). Fails for `F` placed in another
degree, and for `i_!` in place of `i_*` (for `Y = (0, ∞) ⊂ ℝ`, `F = R_Y`, the stalk at `0` is `R`
for `i_*`, `0` for `i_!`).
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §4.1, unnumbered (p. 14).
Catalogue: rt-def-standard-costandard-sheaves. -/
theorem nonempty_homology_zero_standardSheaf_iso (Y : Set M)
    [HasDerivedCategory.{w} ((TopCat.of Y).Sheaf (ModuleCat.{u} R))]
    (F : (TopCat.of Y).Sheaf (ModuleCat.{u} R)) :
    Nonempty ((DerivedCategory.Plus.homologyFunctor _ 0).obj ((standardSheaf R Y).obj F) ≅
      (pushforward (ModuleCat.{u} R) (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
        TopCat.of Y ⟶ TopCat.of M)).obj F) :=
  nonempty_homology_derivedPushforward_singleFunctor_zero_iso R _ F

/-- `Hⁱ(i_*F) = 0` for `i < 0`: the standard object `Ri_*F` of a sheaf is concentrated in degrees
`≥ 0`. Fails when `F` is placed in a negative degree (`F[1]` in place of `F`).
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §1.2, unnumbered (p. 7).
Catalogue: rt-con-standard-sheaf-ri-l-y-arbitrary-submanifold. -/
theorem isZero_homology_standardSheaf_of_neg (Y : Set M)
    [HasDerivedCategory.{w} ((TopCat.of Y).Sheaf (ModuleCat.{u} R))]
    (F : (TopCat.of Y).Sheaf (ModuleCat.{u} R)) {i : ℤ} (hi : i < 0) :
    IsZero ((DerivedCategory.Plus.homologyFunctor _ i).obj ((standardSheaf R Y).obj F)) :=
  isZero_homology_derivedPushforward_singleFunctor_of_neg R _ F hi

/-- Degenerate case: for empty `Y` the standard object `Ri_*F` is zero (every sheaf on `Y`, and
so its pushforward, is zero). Fails for a standard object that adds a contribution on `M ∖ Y`
(the constant sheaf `R_M` in place of the pushforward of `F`).
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §4.1, unnumbered (p. 14).
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §1.2, unnumbered (p. 7).
Catalogue: rt-def-standard-costandard-sheaves,
rt-con-standard-sheaf-ri-l-y-arbitrary-submanifold. -/
theorem isZero_standardSheaf_of_isEmpty (Y : Set M) [IsEmpty Y]
    [HasDerivedCategory.{w} ((TopCat.of Y).Sheaf (ModuleCat.{u} R))]
    (F : (TopCat.of Y).Sheaf (ModuleCat.{u} R)) : IsZero ((standardSheaf R Y).obj F) := by
  refine Functor.isZero_rightDerivedFunctorPlus_obj_of_isZero_map _ (fun G => ?_) _
  rw [IsZero.iff_id_eq_zero]
  refine CategoryTheory.Sheaf.hom_ext ?_
  ext V : 2
  have hV : (Opens.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
      TopCat.of Y ⟶ TopCat.of M)).obj V.unop = ⊥ := by
    ext x; exact isEmptyElim (α := Y) x
  exact (G.isTerminalOfEqEmpty hV).hom_ext _ _

/-- `H⁰` of the costandard object is the sheaf `i_!F`. -/
noncomputable def homologyZeroCostandardSheafIso {Y : Set M} (hY : IsLocallyClosed Y)
    (F : (TopCat.of Y).Sheaf (ModuleCat.{u} R)) :
    (DerivedCategory.Plus.homologyFunctor _ 0).obj ((costandardSheaf R hY).obj F) ≅
      (extendByZeroOfIsLocallyClosed R hY).obj F :=
  (DerivedCategory.homologyFunctor _ 0).mapIso
      ((DerivedCategory.Plus.singleFunctorιIso _ 0).app _) ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app _

/-- The costandard object `i_!F` has zero stalk at every boundary point `z ∈ Ȳ ∖ Y` (`i_!` extends
by zero). Fails for `i_*` and for `u_* ∘ c_*` in place of `u_! ∘ c_*` (for `Y = ℝ ∖ {0}`,
`F = R_Y`, `i_*F` has stalk `R²` at `0`).
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §4.1, unnumbered (p. 14).
Catalogue: rt-def-standard-costandard-sheaves. -/
theorem isZero_stalk_homology_zero_costandardSheaf {Y : Set M} (hY : IsLocallyClosed Y)
    (F : (TopCat.of Y).Sheaf (ModuleCat.{u} R)) {z : M} (hz : z ∈ closure Y) (hz' : z ∉ Y) :
    IsZero (((DerivedCategory.Plus.homologyFunctor _ 0).obj
      ((costandardSheaf R hY).obj F)).presheaf.stalk z) := by
  have e := (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) z).mapIso
    ((sheafToPresheaf _ _).mapIso (homologyZeroCostandardSheafIso R hY F))
  refine IsZero.of_iso (isZero_stalk_extendByZero R (j := (TopCat.ofHom
    ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of (coborder Y) ⟶ TopCat.of M))
    hY.isOpen_coborder.isOpenEmbedding_subtypeVal _ z ?_) e
  rintro ⟨y, hy⟩
  have hyz : (y : M) = z := hy
  exact hz' (coborder_inter_closure (s := Y) ▸ ⟨hyz ▸ y.2, hz⟩)

omit [HasDerivedCategory.{w} ((TopCat.of M).Sheaf (ModuleCat.{u} R))] in
/-- `(i_!F)_y ≅ F_y` for `y ∈ Y`: the costandard sheaf `i_!F` restricts to `F` on `Y`, stalkwise
(`u_!` does not change stalks on the open `coborder Y`, and `c_*` does not change stalks along the
embedding `c : Y ↪ coborder Y`). Fails for `extendByZeroOfIsLocallyClosed := 0` (any `F` with a
nonzero stalk, e.g. `R_Y` for `Y` nonempty and `R` nontrivial) and for any `i_!` that does not
restrict to `F` on `Y`.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §4.1, unnumbered (p. 14).
Catalogue: rt-def-standard-costandard-sheaves. -/
theorem nonempty_stalk_extendByZeroOfIsLocallyClosed_iso {Y : Set M} (hY : IsLocallyClosed Y)
    (F : (TopCat.of Y).Sheaf (ModuleCat.{u} R)) (y : Y) :
    Nonempty (((extendByZeroOfIsLocallyClosed R hY).obj F).presheaf.stalk (y : M) ≅
      F.presheaf.stalk y) := by
  let c : TopCat.of Y ⟶ TopCat.of (coborder Y) :=
    TopCat.ofHom ⟨inclusion subset_coborder, continuous_inclusion subset_coborder⟩
  let u : TopCat.of (coborder Y) ⟶ TopCat.of M := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  have hu : IsOpenEmbedding u := hY.isOpen_coborder.isOpenEmbedding_subtypeVal
  have hc : IsInducing c := (IsEmbedding.inclusion subset_coborder).isInducing
  obtain ⟨e⟩ := nonempty_extendByZero_comp_sheafPullback_iso R hu
  let G := (pushforward (ModuleCat.{u} R) c).obj F
  have := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
    (ModuleCat.{u} R) hc F.presheaf y
  exact ⟨(AlgebraicGeometry.PresheafedSpace.restrictStalkIso
      ⟨TopCat.of M, ((extendByZero R hu).obj G).presheaf⟩ hu (c y)).symm ≪≫
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) (c y)).mapIso
      ((sheafToPresheaf _ _).mapIso (e.app G)) ≪≫
    @asIso _ _ _ _ (F.presheaf.stalkPushforward (ModuleCat.{u} R) c y) this⟩

/-- The costandard object `i_!F` is a sheaf: `Hⁱ(i_!F) = 0` for `i ≠ 0` (`i_!` is exact along a
locally closed inclusion). Fails for `i_!F` placed in a nonzero degree.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §4.1, unnumbered (p. 14).
Catalogue: rt-def-standard-costandard-sheaves. -/
theorem isZero_homology_costandardSheaf_of_ne_zero {Y : Set M} (hY : IsLocallyClosed Y)
    (F : (TopCat.of Y).Sheaf (ModuleCat.{u} R)) {i : ℤ} (hi : i ≠ 0) :
    IsZero ((DerivedCategory.Plus.homologyFunctor _ i).obj ((costandardSheaf R hY).obj F)) := by
  have : ((costandardSheaf R hY).obj F).IsGE 0 :=
    inferInstanceAs (((DerivedCategory.Plus.singleFunctor _ 0).obj _).IsGE 0)
  have : ((costandardSheaf R hY).obj F).IsLE 0 :=
    inferInstanceAs (((DerivedCategory.Plus.singleFunctor _ 0).obj _).IsLE 0)
  rcases lt_or_gt_of_ne hi with h | h
  · exact DerivedCategory.Plus.isZero_homology_of_isGE _ 0 i h
  · exact DerivedCategory.Plus.isZero_homology_of_isLE _ 0 i h

/-- Degenerate case: for empty `Y` the costandard object is zero. Fails for an `i_!` that adds a
contribution on `M ∖ Y` (extension by a constant sheaf rather than by zero).
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §4.1, unnumbered (p. 14).
Catalogue: rt-def-standard-costandard-sheaves. -/
theorem isZero_costandardSheaf_of_isEmpty {Y : Set M} (hY : IsLocallyClosed Y) [IsEmpty Y]
    (F : (TopCat.of Y).Sheaf (ModuleCat.{u} R)) : IsZero ((costandardSheaf R hY).obj F) := by
  have h₁ : IsZero ((pushforward (ModuleCat.{u} R)
      (TopCat.ofHom ⟨inclusion subset_coborder, continuous_inclusion subset_coborder⟩ :
        TopCat.of Y ⟶ TopCat.of (coborder Y))).obj F) := by
    rw [IsZero.iff_id_eq_zero]
    refine CategoryTheory.Sheaf.hom_ext ?_
    ext V : 2
    have hV : (Opens.map (TopCat.ofHom ⟨inclusion subset_coborder,
        continuous_inclusion subset_coborder⟩ : TopCat.of Y ⟶ TopCat.of (coborder Y))).obj
          V.unop = ⊥ := by
      ext x; exact isEmptyElim (α := Y) x
    exact (F.isTerminalOfEqEmpty hV).hom_ext _ _
  have hj : IsOpenEmbedding (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
      TopCat.of (coborder Y) ⟶ TopCat.of M) := hY.isOpen_coborder.isOpenEmbedding_subtypeVal
  obtain ⟨adj⟩ := extendByZero_adjunction R hj
  have := adj.isLeftAdjoint
  exact (DerivedCategory.Plus.singleFunctor _ 0).map_isZero ((extendByZero R hj).map_isZero h₁)

end Sheaves

section Sub

/-- The image of an analytic map `f : ℝ → ℝ²` with proper first coordinate is a proper
analytic image in `ℝ²`. -/
theorem isProperAnalyticImageIn_range_prod {f : ℝ → ℝ × ℝ}
    (hf : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ω f) (hp : IsProperMap (Prod.fst ∘ f)) :
    IsProperAnalyticImageIn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) univ (range f) :=
  ⟨ℝ, ℝ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance, 𝓘(ℝ, ℝ),
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, f,
    fun _ => trivial, hf, isProperMap_codRestrict_univ' (isProperMap_of_fst hf.continuous hp) _,
    rfl⟩

/-- The map `t ↦ (g t, h t)` of two analytic functions, as an analytic map `ℝ → ℝ²`. -/
theorem contMDiff_prodMk_real {g h : ℝ → ℝ} (hg : ContDiff ℝ ω g) (hh : ContDiff ℝ ω h) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ω (fun t => (g t, h t)) :=
  (contMDiff_iff_contDiff.2 hg).prodMk (contMDiff_iff_contDiff.2 hh)

/-- `{(t, -1 - t²)}`, a proper analytic image in `ℝ²` missing the half-plane `y ≥ 0`
(subtracted where a piece needs no difference). -/
theorem isProperAnalyticImageIn_lowerParabola :
    IsProperAnalyticImageIn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) univ
      (range fun t : ℝ => (t, -1 - t ^ 2)) :=
  isProperAnalyticImageIn_range_prod (contMDiff_prodMk_real contDiff_id
    (contDiff_const.sub (contDiff_id.pow 2))) isProperMap_id

/-- A subset of `ℝ²` of the form `(A₀ ∖ B₀) ∪ (A₁ ∖ B₁)`, the `Aᵢ`, `Bᵢ` proper analytic
images in `ℝ²`, is subanalytic. -/
theorem isSubanalytic_union_sdiff {Z A₀ B₀ A₁ B₁ : Set (ℝ × ℝ)}
    (hA₀ : IsProperAnalyticImageIn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) univ A₀)
    (hB₀ : IsProperAnalyticImageIn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) univ B₀)
    (hA₁ : IsProperAnalyticImageIn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) univ A₁)
    (hB₁ : IsProperAnalyticImageIn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) univ B₁)
    (hZ : Z = (A₀ \ B₀) ∪ (A₁ \ B₁)) : IsSubanalytic (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) Z := by
  intro p
  refine ⟨univ, isOpen_univ, trivial, 2, ![A₀, A₁], ![B₀, B₁], ?_, ?_, ?_⟩
  · intro j; fin_cases j <;> assumption
  · intro j; fin_cases j <;> assumption
  · rw [inter_univ, hZ]
    ext q
    simp only [mem_union, mem_sdiff, mem_iUnion, Fin.exists_fin_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- The graph `{(x, |x|)}` of `|x|` is subanalytic in `ℝ²`: it is
`{(t, t)} ∖ {(-t², -t²)} ∪ {(-t², t²)}`. -/
theorem isSubanalytic_graph_abs :
    IsSubanalytic (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (range fun x : ℝ => (x, |x|)) := by
  refine isSubanalytic_union_sdiff
    (isProperAnalyticImageIn_range_prod (f := fun t => (t, t))
      (contMDiff_prodMk_real contDiff_id contDiff_id) isProperMap_id)
    (isProperAnalyticImageIn_range_prod (f := fun t => (-t ^ 2, -t ^ 2))
      (contMDiff_prodMk_real (contDiff_id.pow 2).neg (contDiff_id.pow 2).neg)
      isProperMap_real_neg_sq)
    (isProperAnalyticImageIn_range_prod (f := fun t => (-t ^ 2, t ^ 2))
      (contMDiff_prodMk_real (contDiff_id.pow 2).neg (contDiff_id.pow 2))
      isProperMap_real_neg_sq)
    isProperAnalyticImageIn_lowerParabola ?_
  ext ⟨x, y⟩
  simp only [mem_union, mem_sdiff, mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨x, rfl, rfl⟩
    rcases lt_or_ge 0 x with hx | hx
    · refine Or.inl ⟨⟨x, rfl, (abs_of_pos hx).symm⟩, ?_⟩
      rintro ⟨t, ht, -⟩
      nlinarith [sq_nonneg t]
    · refine Or.inr ⟨⟨√(-x), ?_, ?_⟩, ?_⟩
      · rw [Real.sq_sqrt (neg_nonneg.2 hx), neg_neg]
      · rw [Real.sq_sqrt (neg_nonneg.2 hx), abs_of_nonpos hx]
      · rintro ⟨t, -, ht⟩
        nlinarith [sq_nonneg t, abs_nonneg x]
  · rintro (⟨⟨t, rfl, rfl⟩, h⟩ | ⟨⟨t, rfl, rfl⟩, -⟩)
    · refine ⟨t, rfl, ?_⟩
      rcases lt_or_ge 0 t with ht | ht
      · exact abs_of_pos ht
      · exact absurd ⟨√(-t), by rw [Real.sq_sqrt (neg_nonneg.2 ht), neg_neg],
          by rw [Real.sq_sqrt (neg_nonneg.2 ht), neg_neg]⟩ h
    · exact ⟨-t ^ 2, rfl, by rw [abs_of_nonpos (neg_nonpos.2 (sq_nonneg t)), neg_neg]⟩

/-- The graph `{(x, max(-x, 0))}` is subanalytic in `ℝ²`: it is
`{(t, 0)} ∖ {(-t², 0)} ∪ {(-t², t²)}`. -/
theorem isSubanalytic_graph_max_neg_zero :
    IsSubanalytic (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (range fun x : ℝ => (x, max (-x) 0)) := by
  refine isSubanalytic_union_sdiff
    (isProperAnalyticImageIn_range_prod (f := fun t => (t, 0))
      (contMDiff_prodMk_real contDiff_id contDiff_const) isProperMap_id)
    (isProperAnalyticImageIn_range_prod (f := fun t => (-t ^ 2, 0))
      (contMDiff_prodMk_real (contDiff_id.pow 2).neg contDiff_const) isProperMap_real_neg_sq)
    (isProperAnalyticImageIn_range_prod (f := fun t => (-t ^ 2, t ^ 2))
      (contMDiff_prodMk_real (contDiff_id.pow 2).neg (contDiff_id.pow 2))
      isProperMap_real_neg_sq)
    isProperAnalyticImageIn_lowerParabola ?_
  ext ⟨x, y⟩
  simp only [mem_union, mem_sdiff, mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨x, rfl, rfl⟩
    rcases lt_or_ge 0 x with hx | hx
    · refine Or.inl ⟨⟨x, rfl, (max_eq_right (by linarith)).symm⟩, ?_⟩
      rintro ⟨t, ht, -⟩
      nlinarith [sq_nonneg t]
    · refine Or.inr ⟨⟨√(-x), ?_, ?_⟩, ?_⟩
      · rw [Real.sq_sqrt (neg_nonneg.2 hx), neg_neg]
      · rw [Real.sq_sqrt (neg_nonneg.2 hx), max_eq_left (neg_nonneg.2 hx)]
      · rintro ⟨t, -, ht⟩
        nlinarith [sq_nonneg t, le_max_right (-x) 0]
  · rintro (⟨⟨t, rfl, rfl⟩, h⟩ | ⟨⟨t, rfl, rfl⟩, -⟩)
    · refine ⟨t, rfl, ?_⟩
      rcases lt_or_ge 0 t with ht | ht
      · exact max_eq_right (by linarith)
      · exact absurd ⟨√(-t), by rw [Real.sq_sqrt (neg_nonneg.2 ht), neg_neg], rfl⟩ h
    · exact ⟨-t ^ 2, rfl, by rw [neg_neg, max_eq_left (sq_nonneg t)]⟩

/-- The graph `{(x, 1)}` of the constant `1` is subanalytic in `ℝ²`. -/
theorem isSubanalytic_graph_one :
    IsSubanalytic (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (range fun x : ℝ => (x, (1 : ℝ))) := by
  have hA := isProperAnalyticImageIn_range_prod (f := fun t => (t, (1 : ℝ)))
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

/-- The open half-line as an object `((0, ∞), |x|, max(-x, 0))` of `Sub(ℝ)` relative to the
subanalytic sets (`S := subanalyticSetSystem`, the sets `Can(ℝ)` of the subanalytic category):
`|x|` vanishes exactly on the boundary `{0}` and `max(-x, 0)` exactly on the closure `[0, ∞)`;
both are continuous, smooth where positive (`x ≠ 0`, resp. `x < 0`), with subanalytic graphs. -/
noncomputable def ioiZero :
    SubmanifoldWithDefiningFunctions subanalyticSetSystem.{0} 𝓘(ℝ, ℝ) ℝ where
  carrier := Ioi 0
  isSubmanifold := ⟨ℝ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance, 𝓘(ℝ, ℝ),
    inferInstance, inferInstanceAs (ChartedSpace ℝ (⟨Ioi 0, isOpen_Ioi⟩ : Opens ℝ)),
    inferInstanceAs (IsManifold 𝓘(ℝ, ℝ) ∞ (⟨Ioi 0, isOpen_Ioi⟩ : Opens ℝ)),
    IsSmoothEmbedding.of_opens ⟨Ioi 0, isOpen_Ioi⟩⟩
  mem_sets := isSubanalytic_Ioi
  boundaryDefiningFunction x := |x|
  closureDefiningFunction x := max (-x) 0
  isDefiningFunction_boundary := by
    refine ⟨fun x => abs_nonneg x, ?_⟩
    ext x
    rw [closure_Ioi, mem_preimage, mem_singleton_iff, abs_eq_zero]
    simp only [mem_sdiff, mem_Ici, mem_Ioi, not_lt]
    exact ⟨fun h => ⟨h.ge, h.le⟩, fun h => le_antisymm h.2 h.1⟩
  isDefiningFunction_closure := by
    refine ⟨fun x => le_max_right _ _, ?_⟩
    ext x
    rw [closure_Ioi, mem_preimage, mem_singleton_iff, max_eq_right_iff, neg_nonpos, mem_Ici]
  continuous_boundaryDefiningFunction := continuous_abs
  continuous_closureDefiningFunction := continuous_neg.max continuous_const
  contMDiffOn_boundaryDefiningFunction := contMDiffOn_iff_contDiffOn.2 fun _ hx =>
    (contDiffAt_abs (abs_pos.1 hx)).contDiffWithinAt
  contMDiffOn_closureDefiningFunction := by
    refine contMDiffOn_iff_contDiffOn.2 fun x hx => ?_
    have hx : x < 0 := by
      have hx' : 0 < max (-x) 0 := hx
      rcases lt_max_iff.1 hx' with h | h
      · linarith
      · exact absurd h (lt_irrefl 0)
    refine (contDiff_id.neg.contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact max_eq_left (by simp only [mem_Iio] at hy ⊢; linarith)
  graph_boundaryDefiningFunction_mem_sets := isSubanalytic_graph_abs
  graph_closureDefiningFunction_mem_sets := isSubanalytic_graph_max_neg_zero

/-- Instance: the open half-line `(0, ∞) ⊂ ℝ` with defining functions `|x|` for its boundary `{0}`
and `max(-x, 0)` for its closure `[0, ∞)` is an object of `Sub(ℝ)` relative to the subanalytic
sets. Fails if `m` is asked to define the closure instead of the boundary.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §7.1, unnumbered
(following Proposition 7.1.2).
Catalogue: rt-def-dg-functor-p-sub-sh. -/
theorem exists_submanifoldWithDefiningFunctions_Ioi :
    ∃ Y : SubmanifoldWithDefiningFunctions subanalyticSetSystem.{0} 𝓘(ℝ, ℝ) ℝ,
      Y.carrier = Ioi 0 ∧ Y.boundaryDefiningFunction = fun x => |x| :=
  ⟨ioiZero, rfl, rfl⟩

/-- Link: the functions `m` and `n` of an object `(Y, m, n)` of `Sub(X)` are defining functions for
the boundary `∂Y = Ȳ ∖ Y` and for the closure `Ȳ`.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §7.1, unnumbered
(following Proposition 7.1.2).
Catalogue: rt-def-dg-functor-p-sub-sh. -/
theorem isDefiningFunction_boundary_and_closure {S : AnalyticManifoldSetSystem.{u}} {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type u}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type u}
    [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ω M]
    (Y : SubmanifoldWithDefiningFunctions S I M) :
    IsDefiningFunction (closure Y.carrier \ Y.carrier) Y.boundaryDefiningFunction ∧
      IsDefiningFunction (closure Y.carrier) Y.closureDefiningFunction :=
  ⟨⟨Y.isDefiningFunction_boundary.1, Y.isDefiningFunction_boundary.2,
    Y.continuous_boundaryDefiningFunction⟩, Y.isDefiningFunction_closure.1,
    Y.isDefiningFunction_closure.2, Y.continuous_closureDefiningFunction⟩

/-- Non-instance: the whole line has empty boundary, so no object `(ℝ, m, n)` of `Sub(ℝ)` relative
to the subanalytic sets has `m = 0`. Fails if `m` is asked to define the closure instead of the
boundary (then `m = 0` would do), or if the zero-set condition on `m` is dropped.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §7.1, unnumbered
(following Proposition 7.1.2).
Catalogue: rt-def-dg-functor-p-sub-sh. -/
theorem not_exists_univ_boundaryDefiningFunction_eq_zero :
    ¬ ∃ Y : SubmanifoldWithDefiningFunctions subanalyticSetSystem.{0} 𝓘(ℝ, ℝ) ℝ,
      Y.carrier = univ ∧ Y.boundaryDefiningFunction = 0 := by
  rintro ⟨Y, h₁, h₂⟩
  have h : (0 : ℝ) ∈ closure Y.carrier \ Y.carrier := by
    rw [← Y.isDefiningFunction_boundary.2, h₂]; rfl
  rw [h₁] at h
  exact h.2 (mem_univ _)

/-- Non-instance: the closure function `n = 1` on `(-∞, 0)`, `0` on `[0, ∞)` is nonnegative with
zero set the closure `[0, ∞)` of `(0, ∞)`, and smooth on `{n > 0} = (-∞, 0)`, but it is not
continuous (`{n < 1/2} = [0, ∞)` is not open), so `((0, ∞), m, n)` is not an object of `Sub(ℝ)`
for any `m`: the open tubes cut out by `n` in §7.1 need `n` continuous. Fails if the continuity
of the closure defining function is dropped.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §7.1, unnumbered
(following Proposition 7.1.2).
Catalogue: rt-def-dg-functor-p-sub-sh. -/
theorem not_exists_Ioi_closureDefiningFunction_step :
    ¬ ∃ Y : SubmanifoldWithDefiningFunctions subanalyticSetSystem.{0} 𝓘(ℝ, ℝ) ℝ,
      Y.carrier = Ioi 0 ∧
        Y.closureDefiningFunction = fun x => if x < 0 then 1 else 0 := by
  rintro ⟨Y, -, h⟩
  have hopen : IsOpen ((fun x : ℝ => if x < 0 then (1 : ℝ) else 0) ⁻¹' Iio (1 / 2)) :=
    isOpen_Iio.preimage (h ▸ Y.continuous_closureDefiningFunction)
  have hpre : (fun x : ℝ => if x < 0 then (1 : ℝ) else 0) ⁻¹' Iio (1 / 2) = Ici 0 := by
    ext x
    simp only [mem_preimage, mem_Iio, mem_Ici]
    split_ifs with hx
    · exact ⟨fun h' => by norm_num at h', fun h' => absurd h' (not_le.2 hx)⟩
    · exact ⟨fun _ => not_lt.1 hx, fun _ => by norm_num⟩
  rw [hpre] at hopen
  have h0 : (0 : ℝ) ∈ interior (Ici (0 : ℝ)) := hopen.interior_eq.symm ▸ mem_Ici.2 le_rfl
  rw [interior_Ici] at h0
  exact lt_irrefl (0 : ℝ) h0

/-- The empty subset of `ℝ` as an object `(∅, 1, 1)` of `Sub(ℝ)` relative to the subanalytic sets
(`∅` is subanalytic): the constant `1` vanishes nowhere, and the boundary and the closure of `∅`
are empty; it is smooth, with subanalytic graph. -/
noncomputable def emptySub :
    SubmanifoldWithDefiningFunctions subanalyticSetSystem.{0} 𝓘(ℝ, ℝ) ℝ where
  carrier := ∅
  isSubmanifold := ⟨ℝ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance, 𝓘(ℝ, ℝ),
    inferInstance, inferInstanceAs (ChartedSpace ℝ (⟨∅, isOpen_empty⟩ : Opens ℝ)),
    inferInstanceAs (IsManifold 𝓘(ℝ, ℝ) ∞ (⟨∅, isOpen_empty⟩ : Opens ℝ)),
    IsSmoothEmbedding.of_opens ⟨∅, isOpen_empty⟩⟩
  mem_sets := (empty_mem_and_univ_mem_subanalyticSetSystem 𝓘(ℝ, ℝ) ℝ).1
  boundaryDefiningFunction _ := 1
  closureDefiningFunction _ := 1
  isDefiningFunction_boundary := ⟨fun _ => zero_le_one, by
    rw [closure_empty, empty_sdiff]
    exact eq_empty_of_forall_notMem fun x h => one_ne_zero (mem_singleton_iff.1 h)⟩
  isDefiningFunction_closure := ⟨fun _ => zero_le_one, by
    rw [closure_empty]
    exact eq_empty_of_forall_notMem fun x h => one_ne_zero (mem_singleton_iff.1 h)⟩
  continuous_boundaryDefiningFunction := continuous_const
  continuous_closureDefiningFunction := continuous_const
  contMDiffOn_boundaryDefiningFunction := contMDiffOn_const
  contMDiffOn_closureDefiningFunction := contMDiffOn_const
  graph_boundaryDefiningFunction_mem_sets := isSubanalytic_graph_one
  graph_closureDefiningFunction_mem_sets := isSubanalytic_graph_one

/-- Degenerate case: the empty subset of `ℝ`, with defining functions `m = n = 1`, is an object of
`Sub(ℝ)` relative to the subanalytic sets, and `P(∅) = i_*R_∅ = 0`. Fails if `Sub(X)` requires `Y`
nonempty, or if `P` adds a contribution on `X ∖ Y` (the constant sheaf `R_X` in place of the
pushforward of `R_Y`).
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §7.1, unnumbered
(following Proposition 7.1.2).
Catalogue: rt-def-dg-functor-p-sub-sh. -/
theorem exists_carrier_eq_empty_isZero_standardSheaf
    (R : Type) [Ring R] [HasDerivedCategory.{w} ((TopCat.of ℝ).Sheaf (ModuleCat.{0} R))]
    [∀ Y : Set ℝ, HasDerivedCategory.{w} ((TopCat.of Y).Sheaf (ModuleCat.{0} R))] :
    ∃ Y : SubmanifoldWithDefiningFunctions subanalyticSetSystem.{0} 𝓘(ℝ, ℝ) ℝ,
      Y.carrier = ∅ ∧ IsZero (Y.standardSheaf R) := by
  have : IsEmpty emptySub.carrier := inferInstanceAs (IsEmpty (∅ : Set ℝ))
  exact ⟨emptySub, rfl, isZero_standardSheaf_of_isEmpty R _ _⟩

variable {E : Type u} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type u} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace H M] [IsManifold I ω M] (R : Type u) [Ring R]
  [HasDerivedCategory.{w} ((TopCat.of M).Sheaf (ModuleCat.{u} R))]
  [∀ Y : Set M, HasDerivedCategory.{w} ((TopCat.of Y).Sheaf (ModuleCat.{u} R))]

/-- `H⁰(P(Y)) ≅ i_*R_Y`: on an object `Y = (Y, m, n)` of `Sub(X)` relative to the subanalytic
sets the functor `P` takes the standard object of the constant sheaf on `Y` itself. Fails for the
constant sheaf on the closure `Ȳ` (for `Y = ℝ ∖ {0}` the stalks at `0` are `R` and `R²`) and for
`i_!R_Y` in place of `i_*R_Y`.
See more: Nadler–Zaslow, Constructible sheaves and the Fukaya category, §7.1, unnumbered
(following Proposition 7.1.2).
Catalogue: rt-def-dg-functor-p-sub-sh. -/
theorem nonempty_homology_zero_standardSheaf_sub_iso
    (Y : SubmanifoldWithDefiningFunctions subanalyticSetSystem.{u} I M) :
    Nonempty ((DerivedCategory.Plus.homologyFunctor _ 0).obj (Y.standardSheaf R) ≅
      (pushforward (ModuleCat.{u} R) (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
        TopCat.of Y.carrier ⟶ TopCat.of M)).obj
        ((constantSheaf (Opens.grothendieckTopology (TopCat.of Y.carrier))
          (ModuleCat.{u} R)).obj (ModuleCat.of R R))) :=
  nonempty_homology_zero_standardSheaf_iso R _ _

end Sub

end StandardSheafSanity
