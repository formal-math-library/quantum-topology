import Canon.Geometry.Manifold.Topological.EmbeddingCategory
import Canon.Lemmas.Manifold.BranchingLine
import Canon.Lemmas.Manifold.TwoOriginLine
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Topology.Sets.Compacts
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.CategoryTheory.Endomorphism

open CategoryTheory MonoidalCategory
open Manifold Topology TopologicalSpace
open scoped ContDiff

noncomputable section

namespace EmbeddingCategorySanity

/-- The Euclidean space `ℝᵈ` of dimension `d`. -/
local notation "𝔼" d => EuclideanSpace ℝ (Fin d)

/-- A manifold is diffeomorphic to its own largest open subset `⊤`. -/
def topDiffeomorph {V : Type*} {B : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace B] (J : ModelWithCorners ℝ V B) (N : Type*) [TopologicalSpace N]
    [ChartedSpace B N] [IsManifold J ∞ N] :
    (⊤ : Opens N) ≃ₘ^∞⟮J, J⟯ N :=
  { toEquiv := (Homeomorph.Set.univ N).toEquiv, contMDiff_toFun := contMDiff_subtype_val,
    contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff (⊤ : Opens N)
      (Homeomorph.Set.univ N).symm).mp contMDiff_id }

/-- If the whole space has type `Q`, then the one-member family consisting of the space
is a finite good cover. -/
theorem hasFiniteGoodCover_self {Y : Type*} [TopologicalSpace Y]
    {Q : Opens Y → Prop} (hQ : Q ⊤) : HasFiniteGoodCover Y Q := by
  refine ⟨Unit, inferInstance, fun _ ↦ ⊤, iSup_const, fun T _ _ ↦ ?_⟩
  have hT : T.inf (fun _ ↦ (⊤ : Opens Y)) = ⊤ :=
    top_unique (Finset.le_inf fun _ _ ↦ le_rfl)
  rw [hT]
  exact hQ

/-- Whatever the type `Q`, the empty family is a finite good cover of an empty space. -/
theorem hasFiniteGoodCover_of_isEmpty
    {Y : Type*} [TopologicalSpace Y] [IsEmpty Y] (Q : Opens Y → Prop) :
    HasFiniteGoodCover Y Q := by
  refine ⟨Empty, inferInstance, Empty.elim, ?_, ?_⟩
  · exact SetLike.ext fun y ↦ isEmptyElim y
  · rintro T ⟨k, -⟩
    exact k.elim

/-- Degenerate case: in every dimension `d`, the empty space counts as a finitary topological
`d`-manifold. -/
theorem isFinitaryManifold_empty (d : ℕ) : IsFinitaryManifold d Empty := by
  refine ⟨inferInstance, ?_⟩
  exact hasFiniteGoodCover_of_isEmpty _

/-- Two disjoint copies of `ℝᵈ` form a finitary topological `d`-manifold, so
`ℝᵈ ⊔ ℝᵈ` is an object of `Mfld_d`. -/
theorem isFinitaryManifold_euclidean_sum (d : ℕ) :
    IsFinitaryManifold d ((𝔼 d) ⊕ (𝔼 d)) := by
  let W : Bool → Opens ((𝔼 d) ⊕ (𝔼 d)) := fun b ↦
    cond b ⟨Set.range Sum.inl, isOpen_range_inl⟩ ⟨Set.range Sum.inr, isOpen_range_inr⟩
  refine ⟨inferInstance, Bool, inferInstance, W, ?_, fun T hT hne ↦ ?_⟩
  · refine top_unique ?_
    intro z _
    refine Opens.mem_iSup.2 ?_
    rcases z with a | a
    · exact ⟨true, a, rfl⟩
    · exact ⟨false, a, rfl⟩
  · obtain ⟨z, hz⟩ := hne
    -- a point of the intersection determines which single summand `T` can contain
    have hmem : ∀ b ∈ T, z ∈ W b := fun b hb ↦
      SetLike.le_def.1 (Finset.inf_le (f := W) hb) hz
    rcases z with a | a
    · have hT' : T = {true} := by
        refine Finset.eq_singleton_iff_nonempty_unique_mem.2 ⟨hT, fun b hb ↦ ?_⟩
        cases b
        · have hr : (Sum.inl a : (𝔼 d) ⊕ (𝔼 d)) ∈
              Set.range (Sum.inr : (𝔼 d) → (𝔼 d) ⊕ (𝔼 d)) := hmem false hb
          obtain ⟨c, hc⟩ := hr
          exact (Sum.inr_ne_inl hc).elim
        · rfl
      rw [hT', Finset.inf_singleton]
      exact ⟨IsOpenEmbedding.inl.isEmbedding.toHomeomorph.symm⟩
    · have hT' : T = {false} := by
        refine Finset.eq_singleton_iff_nonempty_unique_mem.2 ⟨hT, fun b hb ↦ ?_⟩
        cases b
        · rfl
        · have hr : (Sum.inr a : (𝔼 d) ⊕ (𝔼 d)) ∈
              Set.range (Sum.inl : (𝔼 d) → (𝔼 d) ⊕ (𝔼 d)) := hmem true hb
          obtain ⟨c, hc⟩ := hr
          exact (Sum.inl_ne_inr hc).elim
      rw [hT', Finset.inf_singleton]
      exact ⟨IsOpenEmbedding.inr.isEmbedding.toHomeomorph.symm⟩

/-- finitary topological manifolds of dimension `0` have only finitely
many points. -/
theorem finite_of_isFinitaryManifold_zero
    {Y : Type*} [TopologicalSpace Y] (hY : IsFinitaryManifold 0 Y) : Finite Y := by
  obtain ⟨-, κ, _, W, hW, hQ⟩ := hY
  have hfin : ∀ k, (W k : Set Y).Finite := by
    intro k
    rcases (W k : Set Y).eq_empty_or_nonempty with h0 | h0
    · rw [h0]
      exact Set.finite_empty
    · have he := hQ {k} (Finset.singleton_nonempty k) (by rwa [Finset.inf_singleton])
      rw [Finset.inf_singleton] at he
      obtain ⟨e⟩ := he
      have hWk : Finite (W k) := Finite.of_injective e e.injective
      exact Set.finite_coe_iff.1 hWk
  have hall : (Set.univ : Set Y) = ⋃ k, (W k : Set Y) := by
    calc
      (Set.univ : Set Y) = ((⨆ k, W k : Opens Y) : Set Y) := by rw [hW, Opens.coe_top]
      _ = ⋃ k, (W k : Set Y) := by rw [Opens.coe_iSup]
  refine Set.finite_univ_iff.1 ?_
  rw [hall]
  exact Set.finite_iUnion hfin

/-- Sanity (non-instance): `ℕ` with the discrete topology fails to be a finitary `0`-manifold: its
points do give a good cover, but an infinite one. -/
theorem not_isFinitaryManifold_zero_nat : ¬ IsFinitaryManifold 0 ℕ := by
  intro hnat
  have hfin : Finite ℕ := finite_of_isFinitaryManifold_zero hnat
  exact hfin.false

/-- The objects of `Mfld_0` are all finite sets. -/
theorem finite_of_topMfld_zero (N : TopMfld 0) : Finite N := by
  have hN := N.isFinitaryManifold
  exact finite_of_isFinitaryManifold_zero hN

/-- The object of `Mfld_d` given by the disjoint union `ℝᵈ ⊔ ℝᵈ`. -/
abbrev sumObj (d : ℕ) : TopMfld d :=
  ⟨(𝔼 d) ⊕ (𝔼 d), isFinitaryManifold_euclidean_sum d⟩

/-- No morphism of `Mfld_d` has the fold map `ℝᵈ ⊔ ℝᵈ → ℝᵈ` as its
underlying function; that map is continuous and open, but not injective. -/
theorem fold_not_hom (d : ℕ) (g : sumObj d ⟶ TopMfld.euclidean d) :
    ⇑g.1 ≠ Sum.elim id id := by
  refine fun hg ↦ Sum.inl_ne_inr (g.2.injective (a₁ := Sum.inl 0) (a₂ := Sum.inr 0) ?_)
  rw [hg]; rfl

/-- The morphism `ℝᵈ → ℝᵈ ⊔ ℝᵈ` onto the left-hand summand. -/
def inlHom (d : ℕ) :
    TopMfld.euclidean d ⟶ sumObj d :=
  ⟨ContinuousMap.mk Sum.inl continuous_inl, IsOpenEmbedding.inl⟩

/-- Non-example: including `ℝᵈ` as a summand of `ℝᵈ ⊔ ℝᵈ` gives a morphism of `Mfld_d`
without an inverse, so morphisms are embeddings and need not be homeomorphisms. -/
theorem inlHom_not_isIso (d : ℕ) :
    ¬ IsIso (inlHom d) := by
  intro hiso
  have hid := IsIso.inv_hom_id (inlHom d)
  have hpt := congrArg (fun g : sumObj d ⟶ sumObj d ↦ g.1 (Sum.inr 0)) hid
  exact Sum.inl_ne_inr hpt

/-- The empty manifold, which is the monoidal unit of `Mfld_d`, is an initial
object. -/
def isInitial_topMfld_unit (d : ℕ) :
    Limits.IsInitial (𝟙_ (TopMfld d)) :=
  have hvoid : IsEmpty (𝟙_ (TopMfld d)) :=
    inferInstanceAs (IsEmpty Empty)
  Limits.IsInitial.ofUniqueHom (fun _ ↦ TopMfld.homMk (fun z ↦ isEmptyElim z) (.of_isEmpty _))
    fun _ _ ↦ TopMfld.hom_ext fun z ↦ isEmptyElim z

/-- The endomorphism `z ↦ z + s • w` of `ℝᵈ` in `Mfld_d`. -/
def translate {d : ℕ} (w : 𝔼 d) (s : ℝ) :
    TopMfld.euclidean d ⟶ TopMfld.euclidean d :=
  ⟨⟨fun z ↦ z + s • w, by fun_prop⟩, (Homeomorph.addRight (s • w)).isOpenEmbedding⟩

/-- For the compact-open topology, the translation by `s • w` varies continuously
with `s`. -/
theorem continuous_translate {d : ℕ} (w : 𝔼 d) : Continuous (translate w) := by
  have hc : Continuous fun s : ℝ ↦ (⟨fun z ↦ z + s • w, by fun_prop⟩ : C(𝔼 d, 𝔼 d)) := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    show Continuous fun q : ℝ × (𝔼 d) ↦ q.2 + q.1 • w
    fun_prop
  exact hc.subtype_mk _

/-- When `d ≥ 1`, the space `Emb(ℝᵈ, ℝᵈ)` of endomorphisms in `Mfld_d`
is not discrete, since the identity is a limit of translations. -/
theorem not_discreteTopology_end_euclidean (d : ℕ) [NeZero d] : ¬ DiscreteTopology
    (TopMfld.euclidean d ⟶ TopMfld.euclidean d) := by
  intro hdisc
  rcases exists_ne (0 : 𝔼 d) with ⟨w, hw⟩
  -- a continuous path in a discrete space is constant
  have hconst := PreconnectedSpace.constant inferInstance (continuous_translate w)
    (x := 1) (y := 0)
  have hzero := congrArg (fun g : TopMfld.euclidean d ⟶ TopMfld.euclidean d ↦ g.1 0) hconst
  refine hw ?_
  simpa [translate] using hzero

/-- `IsFinitaryManifold d` implies second countability and the existence of a
charted-space structure with model `ℝᵈ`. Together with the Hausdorff property, already a field of
`IsFinitaryManifold`, these make up the usual definition of a topological `d`-manifold. Nothing is
assumed beyond the definition.
See more: Ayala–Francis, *Factorization homology of topological manifolds*, Definition 2.1.
Catalogue: qt-def-category-of-topological-manifolds-with-embeddings. -/
theorem isFinitaryManifold_secondCountable_chartedSpace
    {d : ℕ} {Y : Type*} [TopologicalSpace Y] (hY : IsFinitaryManifold d Y) :
    SecondCountableTopology Y ∧
      Nonempty (ChartedSpace (𝔼 d) Y) := by
  obtain ⟨-, κ, _, W, hW, hQ⟩ := hY
  have hchart : ∀ k, (W k : Set Y).Nonempty → Nonempty (W k ≃ₜ 𝔼 d) := by
    intro k hne
    have hk := hQ {k} (Finset.singleton_nonempty k) (by rwa [Finset.inf_singleton])
    rwa [Finset.inf_singleton] at hk
  have hcov : ∀ y : Y, ∃ k, y ∈ W k := by
    intro y
    have hy : y ∈ ⨆ k, W k := by
      rw [hW]
      exact trivial
    exact Opens.mem_iSup.1 hy
  constructor
  · -- finitely many second countable open sets cover `Y`
    have hsc : ∀ j : {k // (W k : Set Y).Nonempty}, SecondCountableTopology (W j.1 : Set Y) :=
      fun j ↦ (hchart j.1 j.2).some.secondCountableTopology
    have hopen : ∀ j : {k // (W k : Set Y).Nonempty}, IsOpen (W j.1 : Set Y) :=
      fun j ↦ (W j.1).2
    have hunion : (⋃ j : {k // (W k : Set Y).Nonempty}, (W j.1 : Set Y)) = Set.univ := by
      refine Set.iUnion_eq_univ_iff.2 fun y ↦ ?_
      obtain ⟨k, hk⟩ := hcov y
      exact ⟨⟨k, y, hk⟩, hk⟩
    exact secondCountableTopology_of_countable_cover hopen hunion
  · -- around each point, invert the parametrisation of a member of the cover
    have hloc : ∀ y : Y, ∃ c : OpenPartialHomeomorph Y (𝔼 d), y ∈ c.source := by
      intro y
      obtain ⟨k, hk⟩ := hcov y
      obtain ⟨e⟩ := hchart k ⟨y, hk⟩
      have hemb : IsOpenEmbedding (Subtype.val ∘ e.symm : (𝔼 d) → Y) :=
        (W k).2.isOpenEmbedding_subtypeVal.comp e.symm.isOpenEmbedding
      refine ⟨(hemb.toOpenPartialHomeomorph _).symm, ?_⟩
      rw [OpenPartialHomeomorph.symm_source, IsOpenEmbedding.toOpenPartialHomeomorph_target]
      exact ⟨e ⟨y, hk⟩, by simp⟩
    choose c hc using hloc
    exact ⟨{ atlas := Set.range c, chartAt := c, mem_chart_source := hc,
             chart_mem_atlas := fun y ↦ Set.mem_range_self y }⟩

/-- Any two objects of `Euc_d` coincide, so it has a single object. -/
theorem topEuc_obj_eq (d : ℕ) (A : TopMfld.Euc d) (B : TopMfld.Euc d) : A = B :=
  (Subsingleton.elim (α := Unit) B A).symm

/-- Sanity (characterisation): when `d ≥ 1`, the endomorphisms of the object of `Euc_d` form a
non-discrete space; thus `Euc_d` keeps track of `Emb(ℝᵈ, ℝᵈ)` as a topological monoid. -/
theorem not_discreteTopology_topEuc_end (d : ℕ) [NeZero d]
    (A : TopMfld.Euc d) : ¬ DiscreteTopology (A ⟶ A) := by
  intro hdisc
  rcases exists_ne (0 : 𝔼 d) with ⟨w, hw⟩
  have hpath : Continuous fun s : ℝ ↦ (InducedCategory.homMk (translate w s) : A ⟶ A) :=
    continuous_induced_rng.mpr (continuous_translate w)
  have hconst := PreconnectedSpace.constant inferInstance hpath (x := 1) (y := 0)
  have hzero := congrArg (fun g : A ⟶ A ↦ g.hom.1 0) hconst
  refine hw ?_
  simpa [translate] using hzero

/-- The object of `Euc_0` has exactly one endomorphism, because `ℝ⁰` is a
point and embeds in itself only by the identity. -/
theorem nonempty_unique_topEuc_zero_end (A : TopMfld.Euc 0) : Nonempty (Unique (A ⟶ A)) := by
  refine ⟨⟨⟨𝟙 A⟩, fun g ↦ ?_⟩⟩
  exact InducedCategory.hom_ext (TopMfld.hom_ext fun _ ↦ Subsingleton.elim _ _)

/-- Characterisation: `End(ℝᵈ)` is a topological monoid, that is, the composition map
`End(ℝᵈ) × End(ℝᵈ) → End(ℝᵈ)` of `Euc_d` is continuous in the compact-open topology. -/
theorem continuous_topEuc_comp (d : ℕ) (A : TopMfld.Euc d) :
    Continuous (fun q : (A ⟶ A) × (A ⟶ A) ↦ q.1 ≫ q.2) := by
  have hval : ∀ M N : TopMfld d, Continuous fun g : M ⟶ N ↦ g.1 :=
    fun _ _ ↦ continuous_induced_dom
  have hhom : ∀ B C : TopMfld.Euc d, Continuous fun g : B ⟶ C ↦ g.hom :=
    fun _ _ ↦ continuous_induced_dom
  have hmap := (hval _ _).comp (hhom A A)
  refine continuous_induced_rng.mpr (continuous_induced_rng.mpr ?_)
  exact ContinuousMap.continuous_comp'.comp ((hmap.comp continuous_fst).prodMk
    (hmap.comp continuous_snd))

/-- `ℝ_{≥0} × ℝᵈ⁻¹` is a finitary topological manifold with boundary, the
half-space itself serving as the only member of the cover. -/
theorem isFinitaryManifoldWithBoundary_halfSpace (d : ℕ)
    [NeZero d] : IsFinitaryManifoldWithBoundary d (EuclideanHalfSpace d) := by
  refine ⟨?_, hasFiniteGoodCover_self (Or.inr ⟨Homeomorph.Set.univ _⟩)⟩
  unfold EuclideanHalfSpace
  infer_instance

/-- Sanity (agreement): manifolds without boundary are a special case of manifolds with boundary:
a finitary topological `d`-manifold satisfies the condition for `Mfld^∂_d`, so each object of
`Mfld_d` yields one of `Mfld^∂_d`. -/
theorem isFinitaryManifoldWithBoundary_of_isFinitaryManifold {d : ℕ} [NeZero d]
    {Y : Type*} [TopologicalSpace Y] (hY : IsFinitaryManifold d Y) :
    IsFinitaryManifoldWithBoundary d Y := by
  obtain ⟨hT2, κ, _, W, hW, hQ⟩ := hY
  refine ⟨hT2, κ, inferInstance, W, hW, ?_⟩
  intro T hT hne
  exact Or.inl (hQ T hT hne)

/-- `ℝᵈ` is a finitary smooth manifold, with itself as the cover. -/
theorem isFinitary_euclidean (d : ℕ) : IsFinitary d (𝔼 d) := by
  exact hasFiniteGoodCover_self ⟨topDiffeomorph 𝓘(ℝ, 𝔼 d) (𝔼 d)⟩

/-- Sanity (degenerate): in every dimension `d`, the empty manifold is finitary smooth. -/
theorem isFinitary_empty (d : ℕ) :
    letI := ChartedSpace.empty (𝔼 d) Empty; IsFinitary d Empty := by
  exact hasFiniteGoodCover_of_isEmpty _

/-- The disjoint union `ℝᵈ ⊔ ℝᵈ` is a finitary smooth manifold. Its two
summands form a good cover, as no condition is put on the intersection of the empty subfamily. -/
theorem isFinitary_euclidean_sum (d : ℕ) :
    IsFinitary d ((𝔼 d) ⊕ (𝔼 d)) := by
  have hsum := (SmoothMfld.euclidean d ⊗ SmoothMfld.euclidean d).isFinitary
  exact hsum

/-- Sanity (agreement): forgetting smoothness, a finitary smooth manifold admits a finite cover
whose nonempty intersections are homeomorphic to `ℝᵈ`, i.e. a topological finite good cover. -/
theorem hasFiniteGoodCover_homeomorph_of_isFinitary {d : ℕ} {N : Type*}
    [TopologicalSpace N] [ChartedSpace (𝔼 d) N]
    [IsManifold 𝓘(ℝ, 𝔼 d) ∞ N] (hN : IsFinitary d N) :
    HasFiniteGoodCover N (fun O ↦ Nonempty (O ≃ₜ 𝔼 d)) := by
  obtain ⟨κ, _, W, hW, hQ⟩ := hN
  refine ⟨κ, inferInstance, W, hW, ?_⟩
  intro T hT hne
  obtain ⟨δ⟩ := hQ T hT hne
  exact ⟨δ.toHomeomorph⟩

/-- Each finitary smooth manifold has an underlying space that is an object of
the topological category `Mfld_d`. -/
theorem isFinitaryManifold_of_smoothMfld {d : ℕ} (N : SmoothMfld d) :
    IsFinitaryManifold d N.carrier := by
  refine ⟨inferInstance, ?_⟩
  exact hasFiniteGoodCover_homeomorph_of_isFinitary N.isFinitary

/-- Finitary smooth manifolds of dimension `0` are finite sets. -/
theorem finite_carrier_of_smoothMfld_zero (N : SmoothMfld 0) : Finite N.carrier := by
  have hN := isFinitaryManifold_of_smoothMfld N
  exact finite_of_isFinitaryManifold_zero hN

/-- The diffeomorphism of `ℝᵈ` that adds the vector `w`. -/
def translateDiffeo {d : ℕ} (w : 𝔼 d) :
    (𝔼 d) ≃ₘ^∞⟮𝓘(ℝ, 𝔼 d), 𝓘(ℝ, 𝔼 d)⟯ 𝔼 d where
  toFun z := z + w
  invFun z := z - w
  left_inv z := add_sub_cancel_right z w
  right_inv z := sub_add_cancel z w
  contMDiff_toFun := ContDiff.contMDiff (contDiff_id.add contDiff_const)
  contMDiff_invFun := ContDiff.contMDiff (contDiff_id.sub contDiff_const)

/-- Adding `w`, regarded as an endomorphism of `ℝᵈ` in the discrete `Mfld_d`. -/
def translateHom {d : ℕ} (w : 𝔼 d) :
    SmoothMfld.euclidean d ⟶ SmoothMfld.euclidean d :=
  ⟨fun z ↦ z + w, (Homeomorph.addRight w).isOpenEmbedding,
    (translateDiffeo w).isLocalDiffeomorph⟩

/-- Non-instance: when `d ≥ 1`, a constant map `ℝᵈ → ℝᵈ` is smooth but fails to be an
embedding, so the discrete `Mfld_d` does not have it as a morphism. -/
theorem smoothMfld_hom_ne_const (d : ℕ) [NeZero d]
    (g : SmoothMfld.euclidean d ⟶ SmoothMfld.euclidean d) (a : 𝔼 d) :
    g.1 ≠ fun _ ↦ a := by
  intro hg
  obtain ⟨w, hw⟩ := exists_ne (0 : 𝔼 d)
  have hgw : g.1 w = g.1 0 := by rw [hg]
  exact hw (g.2.1.injective hgw)

/-- Morphisms of the discrete `Mfld_d` are smooth. -/
theorem contMDiff_smoothMfld_hom {d : ℕ} {A B : SmoothMfld d}
    (g : A ⟶ B) : ContMDiff 𝓘(ℝ, 𝔼 d) 𝓘(ℝ, 𝔼 d) ∞ g.1 :=
  g.2.2.contMDiff

/-- Non-example: the cubing map `z ↦ z³` of `ℝ¹` is a smooth homeomorphism whose
derivative is zero at the origin. It is therefore no immersion, and no morphism of the discrete
`Mfld_1`. -/
theorem smoothMfld_hom_ne_cube
    (g : SmoothMfld.euclidean 1 ⟶ SmoothMfld.euclidean 1) :
    ⇑g ≠ fun z ↦ EuclideanSpace.single 0 (z.ofLp 0 ^ 3) := by
  intro hcube
  let u : 𝔼 1 := EuclideanSpace.single 0 1
  -- the cubing map has derivative zero at the origin
  have hzero : HasFDerivAt (fun z : 𝔼 1 ↦ EuclideanSpace.single 0 (z.ofLp 0 ^ 3))
      (0 : (𝔼 1) →L[ℝ] 𝔼 1) 0 := by
    have hrew : (fun z : 𝔼 1 ↦ EuclideanSpace.single 0 (z.ofLp 0 ^ 3)) =
        fun y ↦ (EuclideanSpace.proj (0 : Fin 1) : (𝔼 1) →L[ℝ] ℝ) y ^ 3 • u := by
      funext y
      refine PiLp.ext fun j ↦ ?_
      fin_cases j
      simp [u]
    have hvanish : (((3 • (EuclideanSpace.proj (0 : Fin 1) : (𝔼 1) →L[ℝ] ℝ) 0 ^ (3 - 1)) •
        (EuclideanSpace.proj (0 : Fin 1) : (𝔼 1) →L[ℝ] ℝ)).smulRight u) = 0 := by
      ext w
      simp
    have hpow := (HasFDerivAt.pow
      ((EuclideanSpace.proj (0 : Fin 1) : (𝔼 1) →L[ℝ] ℝ).hasFDerivAt (x := 0)) 3).smul_const u
    rw [hrew, ← hvanish]
    exact hpow
  have hmf : mfderiv 𝓘(ℝ, 𝔼 1) 𝓘(ℝ, 𝔼 1) (⇑g) 0 = 0 := by
    rw [mfderiv_eq_fderiv, hcube, hzero.fderiv]; rfl
  -- whereas the derivative of a local diffeomorphism is injective
  have hinj := (g.2.2.mfderivToContinuousLinearEquiv (by simp) 0).injective
    (a₁ := (u : TangentSpace 𝓘(ℝ, 𝔼 1) (0 : 𝔼 1))) (a₂ := 0)
  have hu : u = 0 := hinj (by
    change mfderiv 𝓘(ℝ, 𝔼 1) 𝓘(ℝ, 𝔼 1) g.1 0 u = mfderiv 𝓘(ℝ, 𝔼 1) 𝓘(ℝ, 𝔼 1) g.1 0 0
    rw [show g.1 = ⇑g from rfl, hmf]; rfl)
  have hcoord := congrArg (fun y : 𝔼 1 ↦ y.ofLp 0) hu
  simp [u] at hcoord

/-- Sanity (degenerate): the empty manifold, which is the monoidal unit of the discrete `Mfld_d`,
is an initial object. -/
def isInitial_smoothMfld_unit (d : ℕ) :
    Limits.IsInitial (𝟙_ (SmoothMfld d)) :=
  have hE : IsEmpty (𝟙_ (SmoothMfld d)).carrier := inferInstanceAs (IsEmpty Empty)
  Limits.IsInitial.ofUniqueHom
    (fun _ ↦ SmoothMfld.homMk (fun z ↦ isEmptyElim z) (.of_isEmpty _) fun z ↦ isEmptyElim z)
    fun _ _ ↦ SmoothMfld.hom_ext fun z ↦ isEmptyElim z

/-- Sanity (characterisation): any two objects of the smooth `Euc_d` coincide. -/
theorem smoothEuc_obj_eq (d : ℕ) (A B : SmoothMfld.Euc d) :
    A = B :=
  Subsingleton.elim (α := Unit) A B

/-- Sanity (characterisation): when `d ≥ 1`, the monoid `End(ℝᵈ)` of self-embeddings in the smooth
`Euc_d` is nontrivial, since a translation by a nonzero vector is not the identity. -/
theorem smoothEuc_exists_ne_id (d : ℕ) [NeZero d]
    (A : SmoothMfld.Euc d) : ∃ g : A ⟶ A, g ≠ 𝟙 A := by
  obtain ⟨w, hw⟩ := exists_ne (0 : 𝔼 d)
  refine ⟨InducedCategory.homMk (translateHom w), ?_⟩
  intro heq
  have hval := congrArg (fun k : A ⟶ A ↦ k.hom.1 0) heq
  change (0 : 𝔼 d) + w = 0 at hval
  exact hw ((zero_add w).symm.trans hval)

/-- Degenerate case: in the smooth `Euc_0` the identity is the only endomorphism, because `ℝ⁰`
consists of one point. -/
theorem nonempty_unique_smoothEuc_zero_end (A : SmoothMfld.Euc 0) :
    Nonempty (Unique (A ⟶ A)) := by
  refine ⟨⟨⟨𝟙 A⟩, fun g ↦ ?_⟩⟩
  exact InducedCategory.hom_ext (SmoothMfld.hom_ext fun _ ↦ Subsingleton.elim _ _)

/-- `ℝ_{≥0} × ℝᵈ⁻¹` is a finitary manifold with boundary; the whole half-space
serves as a one-element good cover. -/
theorem isFinitaryWithBoundary_halfSpace (d : ℕ) [NeZero d] :
    IsFinitaryWithBoundary d (EuclideanHalfSpace d) := by
  refine hasFiniteGoodCover_self (Or.inr ?_)
  exact ⟨topDiffeomorph (𝓡∂ d) (EuclideanHalfSpace d)⟩

/-- Degenerate example: the empty manifold counts as a finitary manifold with boundary. -/
theorem isFinitaryWithBoundary_empty (d : ℕ) [NeZero d] :
    letI := ChartedSpace.empty (EuclideanHalfSpace d) Empty
    IsFinitaryWithBoundary d Empty := by
  exact hasFiniteGoodCover_of_isEmpty _

/-- The open submanifold `{z | 0 < z₀}` of the half-space, that is, its interior. -/
def halfSpaceInterior (d : ℕ) [NeZero d] :
    Opens (EuclideanHalfSpace d) :=
  ⟨{z | 0 < z.1.ofLp 0}, isOpen_lt continuous_const (by fun_prop)⟩

/-- The map `z ↦ z + (log z₀ - z₀) e₀`, which replaces the coordinate `z₀` by `log z₀` and
takes `{z | 0 < z₀}` to `ℝᵈ`. -/
def logShift (d : ℕ) [NeZero d] (z : 𝔼 d) :
    𝔼 d :=
  z + (Real.log (z.ofLp 0) - z.ofLp 0) • EuclideanSpace.single 0 1

/-- The map `z ↦ z + (exp z₀ - z₀) e₀`, which replaces the coordinate `z₀` by `exp z₀` and
takes `ℝᵈ` to `{z | 0 < z₀}`. -/
def expShift (d : ℕ) [NeZero d] (z : 𝔼 d) :
    𝔼 d :=
  z + (Real.exp (z.ofLp 0) - z.ofLp 0) • EuclideanSpace.single 0 1

/-- `expShift d z` has `exp z₀` as its coordinate of index `0`. -/
theorem expShift_apply_zero (d : ℕ) [NeZero d]
    (z : 𝔼 d) : (expShift d z).ofLp 0 = Real.exp (z.ofLp 0) := by
  simp [expShift]

/-- `logShift` and `expShift` give mutually inverse diffeomorphisms between the interior of
the half-space (with charts in `𝓡∂ d`) and `ℝᵈ` (with model `𝓘(ℝ, ℝᵈ)`). -/
def halfSpaceInteriorDiffeomorph (d : ℕ)
    [NeZero d] : halfSpaceInterior d ≃ₘ^∞⟮𝓡∂ d, 𝓘(ℝ, 𝔼 d)⟯ 𝔼 d where
  toFun q := logShift d q.1.1
  invFun z := ⟨(𝓡∂ d).symm (expShift d z), by
    change 0 < ((𝓡∂ d).symm (expShift d z)).1.ofLp 0
    rw [modelWithCornersEuclideanHalfSpace_symm_apply]; simp [expShift_apply_zero, Real.exp_pos]⟩
  left_inv := by
    rintro ⟨⟨z, hz0⟩, hz⟩
    have hpos : 0 < z.ofLp 0 := hz
    apply Subtype.ext
    apply Subtype.ext
    change ((𝓡∂ d).symm (expShift d (logShift d z))).1 = z
    rw [modelWithCornersEuclideanHalfSpace_symm_apply]; ext j
    by_cases hj : j = 0
    · subst hj
      simp [expShift, logShift, Real.exp_log hpos, hpos.le]
    · simp [expShift, logShift, hj]
  right_inv := by
    intro z
    change logShift d ((𝓡∂ d).symm (expShift d z)).1 = z
    rw [modelWithCornersEuclideanHalfSpace_symm_apply]; ext j
    by_cases hj : j = 0
    · subst hj
      simp [expShift, logShift, (Real.exp_pos _).le]
    · simp [expShift, logShift, hj]
  contMDiff_toFun := by
    intro q
    have hpos : 0 < q.1.1.ofLp 0 := q.2
    have hcoord : ContDiff ℝ ∞ fun z : 𝔼 d ↦ z.ofLp 0 :=
      (EuclideanSpace.proj (0 : Fin d) : (𝔼 d) →L[ℝ] ℝ).contDiff
    have hlog : ContDiffAt ℝ ∞ (fun z : 𝔼 d ↦ Real.log (z.ofLp 0)) q.1.1 :=
      hcoord.contDiffAt.log hpos.ne'
    have hshift : ContDiffAt ℝ ∞ (logShift d) q.1.1 := by
      unfold logShift
      exact contDiffAt_id.add ((hlog.sub hcoord.contDiffAt).smul contDiffAt_const)
    exact (hshift.contMDiffAt.comp _ ((𝓡∂ d).contMDiff _)).comp _
      contMDiff_subtype_val.contMDiffAt
  contMDiff_invFun := by
    have hcoord : ContDiff ℝ ∞ fun z : 𝔼 d ↦ z.ofLp 0 :=
      (EuclideanSpace.proj (0 : Fin d) : (𝔼 d) →L[ℝ] ℝ).contDiff
    have hshift : ContDiff ℝ ∞ (expShift d) :=
      contDiff_id.add ((hcoord.exp.sub hcoord).smul contDiff_const)
    refine (ContMDiff.subtypeVal_comp_iff _ _).mp ?_
    refine ((𝓡∂ d).contMDiffOn_symm).comp_contMDiff hshift.contMDiff fun z ↦ ?_
    have hz : 0 ≤ (expShift d z).ofLp 0 := by
      rw [expShift_apply_zero]
      exact (Real.exp_pos _).le
    rw [range_modelWithCornersEuclideanHalfSpace]; exact hz

/-- Sanity (characterisation): the interior `{z | 0 < z₀}` of the half-space has charts in `𝓡∂ d`
but no boundary. It is a finitary manifold with boundary by way of the `ℝᵈ` alternative: being a
copy of `ℝᵈ`, it is a good cover of itself. -/
theorem isFinitaryWithBoundary_halfSpaceInterior (d : ℕ) [NeZero d] :
    IsFinitaryWithBoundary d (halfSpaceInterior d) := by
  refine hasFiniteGoodCover_self (Or.inl ⟨?_⟩)
  exact (topDiffeomorph (𝓡∂ d) _).trans (halfSpaceInteriorDiffeomorph d)

/-- Forgetting smoothness, a finitary manifold with boundary has a finite cover
whose nonempty intersections are homeomorphic to `ℝᵈ` or to the half-space. -/
theorem hasFiniteGoodCover_homeomorph_of_isFinitaryWithBoundary
    {d : ℕ} [NeZero d] {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace d) N] [IsManifold (𝓡∂ d) ∞ N]
    (hN : IsFinitaryWithBoundary d N) : HasFiniteGoodCover N
      fun O ↦ Nonempty (O ≃ₜ 𝔼 d) ∨ Nonempty (O ≃ₜ EuclideanHalfSpace d) := by
  obtain ⟨κ, _, W, hW, hQ⟩ := hN
  refine ⟨κ, inferInstance, W, hW, fun T hT hne ↦ ?_⟩
  rcases hQ T hT hne with hδ | hδ
  · exact Or.inl (hδ.map Diffeomorph.toHomeomorph)
  · exact Or.inr (hδ.map Diffeomorph.toHomeomorph)

/-- The manifold underlying an object of `Mfld^∂_d` has a finite good cover
with pieces homeomorphic to `ℝᵈ` or the half-space. -/
theorem hasFiniteGoodCover_smoothMfldBd {d : ℕ} [NeZero d]
    (N : SmoothMfldBd d) : HasFiniteGoodCover N.carrier
      fun O ↦ Nonempty (O ≃ₜ 𝔼 d) ∨ Nonempty (O ≃ₜ EuclideanHalfSpace d) := by
  exact hasFiniteGoodCover_homeomorph_of_isFinitaryWithBoundary N.isFinitary

/-- Degenerate case: `Mfld^∂_d` contains the empty manifold. -/
theorem exists_isEmpty_smoothMfldBd (d : ℕ) [NeZero d] :
    ∃ N : SmoothMfldBd d, IsEmpty N.carrier :=
  ⟨𝟙_ (SmoothMfldBd d), inferInstanceAs (IsEmpty Empty)⟩

/-- The object of `Mfld^∂_d` given by the half-space. -/
abbrev halfSpaceObj (d : ℕ) [NeZero d] :
    SmoothMfldBd d where
  carrier := EuclideanHalfSpace d
  t2 := (isFinitaryManifoldWithBoundary_halfSpace d).1
  isFinitary := isFinitaryWithBoundary_halfSpace d

/-- A constant self-map of the half-space is smooth without being an
embedding, so it does not occur among the morphisms of `Mfld^∂_d`. -/
theorem smoothMfldBd_hom_ne_const (d : ℕ) [NeZero d]
    (g : halfSpaceObj d ⟶ halfSpaceObj d) (a : EuclideanHalfSpace d) :
    g.1 ≠ fun _ ↦ a := by
  intro hg
  have horigin : (0 : ℝ) ≤ (0 : 𝔼 d).ofLp 0 := by simp
  have hunit : (0 : ℝ) ≤ (EuclideanSpace.single (0 : Fin d) (1 : ℝ)).ofLp 0 := by simp
  have hpts := g.2.1.injective (a₁ := (⟨_, hunit⟩ : EuclideanHalfSpace d))
    (a₂ := (⟨_, horigin⟩ : EuclideanHalfSpace d)) (by rw [hg])
  have hcoord := congrArg (fun q : EuclideanHalfSpace d ↦ q.1.ofLp 0) hpts
  simp at hcoord

/-- Sanity (degenerate): the empty manifold, which is the monoidal unit of `Mfld^∂_d`, is an
initial object. -/
def isInitial_smoothMfldBd_unit (d : ℕ) [NeZero d] :
    Limits.IsInitial (𝟙_ (SmoothMfldBd d)) :=
  have hE : IsEmpty (𝟙_ (SmoothMfldBd d)).carrier := inferInstanceAs (IsEmpty Empty)
  Limits.IsInitial.ofUniqueHom
    (fun _ ↦ SmoothMfldBd.homMk (fun z ↦ isEmptyElim z) (.of_isEmpty _) fun z ↦ isEmptyElim z)
    fun _ _ ↦ SmoothMfldBd.hom_ext fun z ↦ isEmptyElim z

/-- The map `z ↦ z + e₀` pushing the half-space `{z | 0 ≤ z₀}` into itself. -/
def inwardShift (d : ℕ) [NeZero d]
    (z : EuclideanHalfSpace d) : EuclideanHalfSpace d :=
  ⟨z.1 + EuclideanSpace.single 0 1, by
    have hz := z.2
    simp only [PiLp.single_eq_same, PiLp.add_apply]
    linarith⟩

/-- Sanity (non-instance): the inward push `z ↦ z + e₀` of the half-space is smooth and injective,
but it is not a morphism of `Mfld^∂_d`, as its image `{z | 1 ≤ z₀}` fails to be open. -/
theorem smoothMfldBd_hom_ne_inwardShift (d : ℕ)
    [NeZero d] (g : halfSpaceObj d ⟶ halfSpaceObj d) :
    g.1 ≠ inwardShift d := by
  intro hg
  have hopen : IsOpen (Set.range (inwardShift d)) := hg ▸ g.2.1.isOpen_range
  -- a path that meets the image at time `0` only
  let γ : ℝ → EuclideanHalfSpace d := fun s ↦
    ⟨(1 + s ^ 2)⁻¹ • EuclideanSpace.single 0 1, by
      simp only [smul_eq_mul, mul_one, inv_nonneg, PiLp.smul_apply, PiLp.single_eq_same]
      positivity⟩
  have hγ : Continuous γ := (((continuous_const.add (continuous_pow 2)).inv₀ fun s ↦
    (add_pos_of_pos_of_nonneg one_pos (sq_nonneg s)).ne').smul continuous_const).subtype_mk _
  have hstart : (0 : ℝ) ∈ γ ⁻¹' Set.range (inwardShift d) :=
    ⟨⟨0, by simp⟩, by ext j; simp [γ, inwardShift]⟩
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 (hopen.preimage hγ) 0 hstart
  have hmem : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  obtain ⟨p, hp⟩ := hsub hmem
  have hcoord := congrArg (fun q : EuclideanHalfSpace d ↦ q.1.ofLp 0) hp
  simp only [γ, inwardShift, PiLp.add_apply, PiLp.single_eq_same, PiLp.smul_apply, smul_eq_mul,
    mul_one] at hcoord
  have hsmall : (1 + (δ / 2) ^ 2)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (lt_add_of_pos_right 1 (pow_pos (half_pos hδ) 2))
  have hp0 := p.2
  linarith

/-- Morphisms of `Mfld^∂_d` are smooth. -/
theorem contMDiff_smoothMfldBd_hom {d : ℕ} [NeZero d]
    {A B : SmoothMfldBd d} (g : A ⟶ B) : ContMDiff (𝓡∂ d) (𝓡∂ d) ∞ g.1 :=
  g.2.2.contMDiff

/-- Sanity (degenerate): the empty manifold, which is the monoidal unit of the topological
`Mfld^∂_d`, is an initial object. -/
def isInitial_topMfldBd_unit (d : ℕ) [NeZero d] :
    Limits.IsInitial (𝟙_ (TopMfldBd d)) :=
  have hE : IsEmpty (𝟙_ (TopMfldBd d)) := inferInstanceAs (IsEmpty Empty)
  Limits.IsInitial.ofUniqueHom (fun _ ↦ TopMfldBd.homMk (fun z ↦ isEmptyElim z) (.of_isEmpty _))
    fun _ _ ↦ TopMfldBd.hom_ext fun z ↦ isEmptyElim z

/-- The object of the topological `Mfld^∂_d` given by the half-space. -/
abbrev halfSpaceTopObj (d : ℕ) [NeZero d] :
    TopMfldBd d :=
  ⟨EuclideanHalfSpace d, isFinitaryManifoldWithBoundary_halfSpace d⟩

/-- Translating the half-space inward has image `{z | 1 ≤ z₀}`, which is not open: the
point `e₀` of the image is a limit of the points `exp s • e₀` with `s < 0`, none of which lies in
the image. -/
theorem not_isOpen_range_inwardShift (d : ℕ)
    [NeZero d] : ¬IsOpen (Set.range (inwardShift d)) := by
  intro hU
  let c : ℝ → EuclideanHalfSpace d := fun s ↦
    ⟨Real.exp s • EuclideanSpace.single 0 1, by
      simp only [PiLp.single_eq_same, PiLp.smul_apply, mul_one, smul_eq_mul]
      exact (Real.exp_pos s).le⟩
  have hc : Continuous c :=
    (Real.continuous_exp.smul continuous_const).subtype_mk _
  -- the curve is in the image at time `0`
  have hzero : (0 : ℝ) ∈ c ⁻¹' Set.range (inwardShift d) := by
    refine ⟨⟨0, by simp⟩, ?_⟩
    ext j
    simp [c, inwardShift]
  -- and it is there at no negative time
  have hsub : c ⁻¹' Set.range (inwardShift d) ⊆ Set.Ici 0 := by
    rintro s ⟨p, hp⟩
    refine Set.mem_Ici.2 (not_lt.1 fun hs ↦ ?_)
    have hp0 := p.2
    have hval := congrArg (fun q : EuclideanHalfSpace d ↦ q.1.ofLp 0) hp
    simp only [c, inwardShift, PiLp.add_apply, PiLp.smul_apply, PiLp.single_eq_same,
      smul_eq_mul, mul_one] at hval
    have hexp := Real.exp_lt_exp.2 hs
    rw [Real.exp_zero] at hexp
    linarith
  have hint : (0 : ℝ) ∈ interior (Set.Ici (0 : ℝ)) :=
    interior_maximal hsub (hU.preimage hc) hzero
  rw [interior_Ici] at hint
  exact lt_irrefl _ (Set.mem_Ioi.1 hint)

/-- The topological `Mfld^∂_d` does not have the inward translation
`z ↦ z + e₀` of the half-space among its morphisms. That map is continuous, injective and even a
topological embedding, but its image `{z | 1 ≤ z₀}` fails to be open. -/
theorem topMfldBd_hom_ne_inwardShift (d : ℕ)
    [NeZero d] (g : halfSpaceTopObj d ⟶ halfSpaceTopObj d) :
    ⇑g ≠ inwardShift d := by
  intro hg
  have hrange : IsOpen (Set.range ⇑g) := g.2.isOpen_range
  rw [hg] at hrange
  exact not_isOpen_range_inwardShift d hrange

/-- `ℝ²` as an object of the topological `Mfld_2`, with itself as its only chart
(Ayala–Francis, *Factorization homology of topological manifolds*, Definition 2.1). -/
abbrev planeTop : TopMfld 2 :=
  TopMfld.euclidean 2

/-- Two disjoint planes `ℝ² ⊔ ℝ²` as an object of the topological `Mfld_2`. The two components
form a good cover, and the object lies in `Disk_2` (Ayala–Francis, Definitions 2.1 and 2.18). -/
abbrev twoPlanesTop : TopMfld 2 :=
  sumObj 2

/-- Sanity (nondegeneracy): the topological plane has a point. -/
theorem planeTop_nonempty : Nonempty planeTop :=
  Nonempty.intro (0 : 𝔼 2)

/-- The origins of the two summands of `ℝ² ⊔ ℝ²` are distinct points. -/
theorem twoPlanesTop_inl_ne_inr : (Sum.inl 0 : twoPlanesTop) ≠ Sum.inr 0 :=
  Sum.inl_ne_inr

/-- The closed half-plane `ℝ_{≥0} × ℝ` as an object of the topological `Mfld^∂_2`, with itself as
its good cover (Ayala–Francis, *Factorization homology of topological manifolds*,
Definition 2.14). -/
abbrev halfPlaneTop : TopMfldBd 2 :=
  halfSpaceTopObj 2

/-- `ℝ²`, whose boundary is empty, regarded as an object of the topological `Mfld^∂_2`. -/
abbrev planeTopBd : TopMfldBd 2 :=
  ⟨𝔼 2,
    isFinitaryManifoldWithBoundary_of_isFinitaryManifold (TopMfld.euclidean 2).isFinitaryManifold⟩

/-- A half-plane next to a plane, `(ℝ_{≥0} × ℝ) ⊔ ℝ²`: an object of `Disk^∂_2` with one component
of each kind (Ayala–Francis, Definition 2.14). -/
abbrev halfPlaneSumPlaneTop : TopMfldBd 2 :=
  halfPlaneTop ⊗ planeTopBd

/-- Nondegeneracy: the origin, a boundary point, belongs to the topological half-plane. -/
theorem halfPlaneTop_nonempty : Nonempty halfPlaneTop :=
  ⟨⟨0, le_rfl⟩⟩

/-- `ℝ²` as a finitary smooth manifold of dimension `2`, with itself as its good cover
(Ayala–Francis, *A factorization homology primer*, Definition 2.1 and Terminology 2.3). -/
abbrev plane : SmoothMfld 2 :=
  SmoothMfld.euclidean 2

/-- Two disjoint smooth planes `ℝ² ⊔ ℝ²`: a finitary smooth manifold whose good cover consists of
its two components, and an object of the smooth `Disk_2`
(Ayala–Francis, *A factorization homology primer*, Definition 2.8). -/
abbrev twoPlanes : SmoothMfld 2 :=
  SmoothMfld.euclidean 2 ⊗ SmoothMfld.euclidean 2

/-- Sanity (nondegeneracy): the smooth plane has a point. -/
theorem plane_nonempty : Nonempty plane.carrier :=
  Nonempty.intro (0 : 𝔼 2)

/-- Sanity (nondegeneracy): the origins of the two smooth planes in `ℝ² ⊔ ℝ²` are distinct. -/
theorem twoPlanes_inl_ne_inr : (Sum.inl 0 : twoPlanes.carrier) ≠ Sum.inr 0 :=
  Sum.inl_ne_inr

/-- The closed half-plane `ℝ_{≥0} × ℝ` as a finitary smooth manifold with boundary of
dimension `2`, with itself as its good cover (Ayala–Francis, *A factorization homology primer*,
Definition 2.32 and Terminology 2.33). -/
abbrev halfPlane : SmoothMfldBd 2 :=
  halfSpaceObj 2

/-- Two disjoint half-planes `(ℝ_{≥0} × ℝ) ⊔ (ℝ_{≥0} × ℝ)`, which form an object of the smooth
`Disk^∂_2` (Ayala–Francis, *A factorization homology primer*, Definition 2.34). -/
abbrev twoHalfPlanes : SmoothMfldBd 2 :=
  halfSpaceObj 2 ⊗ halfSpaceObj 2

/-- Sanity (nondegeneracy): the origin, a boundary point, belongs to the smooth half-plane. -/
theorem halfPlane_nonempty : Nonempty halfPlane.carrier :=
  ⟨⟨0, le_rfl⟩⟩

/-- The Hausdorff property passes from the half-space to its interior `{z | 0 < z₀}`. -/
theorem t2Space_halfSpaceInterior (d : ℕ) [NeZero d] : T2Space (halfSpaceInterior d) := by
  have hT2 : T2Space (EuclideanHalfSpace d) := by
    unfold EuclideanHalfSpace
    infer_instance
  infer_instance

/-- `Mfld^∂_2` contains the open half-plane `{x | 0 < x₀}`, with charts in the
half-plane, and this object has a point. It is a manifold ⸢possibly with boundary⸣ with no
boundary points, and it is finitary by the `ℝⁿ` alternative of Definition 2.32. A convention that
takes the pieces of a good cover to be anything other than copies of `ℝⁿ` or half-spaces
(copies of `ℝⁿ⁻¹`, say) is caught here.
Catalogue: qt-not-convention-manifold-with-boundary-means-finitary. -/
theorem nonempty_smoothMfldBd_halfSpaceInterior : Nonempty
    (SmoothMfldBd.mk (n := 2) (t2 := t2Space_halfSpaceInterior 2) (halfSpaceInterior 2)
      (isFinitaryWithBoundary_halfSpaceInterior 2)).carrier :=
  Nonempty.intro ((halfSpaceInteriorDiffeomorph 2).symm (0 : 𝔼 2))

end EmbeddingCategorySanity

noncomputable section

namespace TopologicalEmbeddingCategoryFallback

open EmbeddingCategorySanity (logShift)

/-- On the region `0 < x₀`, `EmbeddingCategorySanity.logShift` differs from the identity: in `ℝ¹`
its value at `e₀` is `0` rather than `e₀`. -/
theorem logShift_single_ne_fallback : logShift 1 (EuclideanSpace.single 0 1) = 0 ∧
    logShift 1 (EuclideanSpace.single 0 1) ≠ EuclideanSpace.single 0 1 := by
  have hval : logShift 1 (EuclideanSpace.single 0 1) = 0 := by
    ext j
    fin_cases j
    simp [logShift]
  refine ⟨hval, fun hid ↦ ?_⟩
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) (hval.symm.trans hid)
  simp at hcoord

/-- Test for `EmbeddingCategorySanity.logShift`: the point `x = exp 2 • e₀` of `ℝ¹` satisfies
the guard `0 < x₀` of the logarithm, and its image has coordinate `log (exp 2) = 2`. So the value
is `2 • e₀`. It is not the fallback `exp 2 • e₀` of the identity, because `exp 2 ≠ 2`, and it is
not the value `0` obtained by reading the logarithm as `0`, because `2 ≠ 0`. -/
theorem logShift_exp_two : 0 <
      (Real.exp 2 • EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)).ofLp 0 ∧
    logShift 1 (Real.exp 2 • EuclideanSpace.single 0 1) = (2 : ℝ) • EuclideanSpace.single 0 1 ∧
    logShift 1 (Real.exp 2 • EuclideanSpace.single 0 1) ≠ Real.exp 2 • EuclideanSpace.single 0 1 ∧
    logShift 1 (Real.exp 2 • EuclideanSpace.single 0 1) ≠ 0 := by
  have hval : logShift 1 (Real.exp 2 • EuclideanSpace.single 0 1) = (2 : ℝ) •
      EuclideanSpace.single 0 1 := by
    ext j
    fin_cases j
    simp [logShift]
  refine ⟨by simp [Real.exp_pos], hval, fun hid ↦ ?_, fun hzero ↦ ?_⟩
  · have hexp := Real.add_one_lt_exp (x := (2 : ℝ)) two_ne_zero
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) (hval.symm.trans hid)
    simp only [PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul, mul_one] at hcoord
    linarith
  · have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) (hval.symm.trans hzero)
    simp at hcoord

end TopologicalEmbeddingCategoryFallback

namespace EmbeddingCategorySanity

/-- Sanity: take the open ray `V = (0, ∞)` of `ℝ` and place it in the left summand of
`ℝ ⊔ ℝ`. Under the homeomorphism `V ≃ₜ V.inl` the point `2` goes to `inl 2`, and the inverse takes
`inl 3` to `3`; both values are read off from the formula `x ↦ inl x`. They rule out a
definition by the default point, by a constant, or by a reparametrised ray (`x ↦ x²`, for one,
would produce `inl 4`).
Catalogue: qt-def-category-of-topological-manifolds-with-embeddings. -/
theorem inlHomeomorph_posRay_two :
    (Opens.inlHomeomorph (Y := ℝ) (⟨Set.Ioi 0, isOpen_Ioi⟩ : Opens ℝ)
      ⟨2, Set.mem_Ioi.mpr two_pos⟩ : ℝ ⊕ ℝ) = Sum.inl 2 ∧
    (Opens.inlHomeomorph (Y := ℝ) (⟨Set.Ioi 0, isOpen_Ioi⟩ : Opens ℝ)).symm ⟨Sum.inl 3,
        Set.mem_image_of_mem Sum.inl (Set.mem_Ioi.mpr (three_pos : (0 : ℝ) < 3))⟩ =
      ⟨3, Set.mem_Ioi.mpr (three_pos : (0 : ℝ) < 3)⟩ := by
  constructor
  · rfl
  · rw [Homeomorph.symm_apply_eq]
    rfl

/-- Take the open ray `V = (-∞, 0)` of `ℝ` and place it in the right summand of
`ℝ ⊔ ℝ`. Under the homeomorphism `V ≃ₜ V.inr` the point `-2` goes to `inr (-2)`, and the inverse
takes `inr (-3)` to `-3`; both values are given by the formula `x ↦ inr x`. They rule
out a definition by the default point, by a constant, or by a reparametrised ray (`x ↦ 2x`, for
one, would produce `inr (-4)`).
Catalogue: qt-def-category-of-topological-manifolds-with-embeddings. -/
theorem inrHomeomorph_negRay_two :
    (Opens.inrHomeomorph (X := ℝ) (⟨Set.Iio 0, isOpen_Iio⟩ : Opens ℝ)
      ⟨-2, Set.mem_Iio.mpr (neg_lt_zero.mpr two_pos)⟩ : ℝ ⊕ ℝ) = Sum.inr (-2) ∧
    (Opens.inrHomeomorph (X := ℝ) (⟨Set.Iio 0, isOpen_Iio⟩ : Opens ℝ)).symm ⟨Sum.inr (-3),
        Set.mem_image_of_mem Sum.inr
          (Set.mem_Iio.mpr (neg_lt_zero.mpr (three_pos : (0 : ℝ) < 3)))⟩ =
      ⟨-3, Set.mem_Iio.mpr (neg_lt_zero.mpr (three_pos : (0 : ℝ) < 3))⟩ := by
  constructor
  · rfl
  · rw [Homeomorph.symm_apply_eq]
    rfl

/-- Apply `homMk` in `Mfld_1` to the first summand inclusion
`inl : ℝ¹ → ℝ¹ ⊔ ℝ¹`. The resulting morphism takes the unit vector `e₀` to `inl e₀`, and it is not
invertible, since it misses the point `inr 0`. On the page,
morphisms are the open embeddings and this one is the inclusion of a summand. A faulty `homMk`
that dropped its input map, or returned the identity when source and target agree, would break
either the value or the failure to be an isomorphism.
Catalogue: qt-def-ordinary-category-of-topological-n-manifolds-mfld-n. -/
theorem topMfld_homMk_inl_not_isIso : TopMfld.homMk (M := TopMfld.euclidean 1) (N := sumObj 1)
      Sum.inl IsOpenEmbedding.inl (EuclideanSpace.single 0 1) =
        Sum.inl (EuclideanSpace.single 0 1) ∧
    ¬IsIso (TopMfld.homMk (M := TopMfld.euclidean 1) (N := sumObj 1)
      Sum.inl IsOpenEmbedding.inl) := by
  constructor
  · rfl
  · intro hiso
    have hid := IsIso.inv_hom_id (TopMfld.homMk (M := TopMfld.euclidean 1) (N := sumObj 1) Sum.inl
      IsOpenEmbedding.inl)
    -- evaluate both sides at the missed point
    have hpt := congrArg (fun k : sumObj 1 ⟶ sumObj 1 ↦ k.1 (Sum.inr 0)) hid
    exact Sum.inl_ne_inr hpt

/-- Sanity: the translation `x ↦ x + e₀` of `ℝ¹` gives an isomorphism in `Mfld_1` whose
`hom` takes `0` to `e₀` and whose `inv` takes `0` to `-e₀`; moreover `e₀ ≠ 0`. Translating by `-e₀` undoes translating by `e₀`. The identity isomorphism would
return `0`, and swapping `hom` with `inv` would make `hom` return `-e₀`.
Catalogue: qt-def-ordinary-category-of-topological-n-manifolds-mfld-n. -/
theorem topMfld_isoOfHomeomorph_addRight : (TopMfld.isoOfHomeomorph (M := TopMfld.euclidean 1)
      (N := TopMfld.euclidean 1) (Homeomorph.addRight (EuclideanSpace.single 0 1))).hom
        (0 : EuclideanSpace ℝ (Fin 1)) = EuclideanSpace.single 0 1 ∧
    (TopMfld.isoOfHomeomorph (M := TopMfld.euclidean 1)
      (N := TopMfld.euclidean 1) (Homeomorph.addRight (EuclideanSpace.single 0 1))).inv
        (0 : EuclideanSpace ℝ (Fin 1)) = -EuclideanSpace.single 0 1 ∧
    (TopMfld.isoOfHomeomorph (M := TopMfld.euclidean 1)
      (N := TopMfld.euclidean 1) (Homeomorph.addRight (EuclideanSpace.single 0 1))).hom
        (0 : EuclideanSpace ℝ (Fin 1)) ≠ 0 := by
  have hhom : (TopMfld.isoOfHomeomorph (M := TopMfld.euclidean 1) (N := TopMfld.euclidean 1)
      (Homeomorph.addRight (EuclideanSpace.single 0 1))).hom
        (0 : EuclideanSpace ℝ (Fin 1)) = EuclideanSpace.single 0 1 :=
    zero_add _
  refine ⟨hhom, zero_add _, fun hzero ↦ ?_⟩
  rw [hhom] at hzero
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) hzero
  simp at hcoord

/-- In `Mfld_2` there is a morphism from the empty `2`-manifold to the plane `ℝ²`
but none in the other direction. Indeed, only an empty space maps to the empty space, and `ℝ²`
has points. This detects a wrong unit, because `ℝ²` embeds openly in each nonempty object of
`Mfld_2` as a piece of its good cover; with `ℝ²` or `ℝ² ⊔ ℝ²` instead of the empty manifold, the
first half would be false.
Catalogue: qt-def-category-of-topological-manifolds-with-embeddings. -/
theorem topMfld_empty_no_hom_from_plane : IsEmpty (TopMfld.euclidean 2 ⟶ TopMfld.empty 2) ∧
    Nonempty (TopMfld.empty 2 ⟶ TopMfld.euclidean 2) :=
  have hempty : IsEmpty (TopMfld.empty 2) := inferInstanceAs (IsEmpty Empty)
  ⟨⟨fun g ↦ Empty.elim (g 0)⟩, ⟨TopMfld.homMk (fun p ↦ isEmptyElim p) (.of_isEmpty _)⟩⟩

/-- Take the plane inclusion `inr : ℝ² → (ℝ_{≥0} × ℝ) ⊔ ℝ²` and the morphism of
`Mfld^∂_2` that `homMk` makes of it. Its value at `e₀` is `inr e₀`, and it has no inverse, since it
misses the boundary point `inl 0` of the half-plane. Morphisms are open embeddings. The value rules out a `homMk` that drops the map it is given; the second half
rules out one for which all open embeddings are invertible.
Catalogue: qt-def-category-of-topological-manifolds-with-boundary-mfld-partial. -/
theorem topMfldBd_homMk_inr_not_isIso : TopMfldBd.homMk (M := planeTopBd)
      (N := halfPlaneSumPlaneTop) Sum.inr IsOpenEmbedding.inr (EuclideanSpace.single 0 1) =
        Sum.inr (EuclideanSpace.single 0 1) ∧
    ¬IsIso (TopMfldBd.homMk (M := planeTopBd) (N := halfPlaneSumPlaneTop)
      Sum.inr IsOpenEmbedding.inr) := by
  constructor
  · rfl
  · intro _
    have hid := IsIso.inv_hom_id (TopMfldBd.homMk (M := planeTopBd) (N := halfPlaneSumPlaneTop)
      Sum.inr IsOpenEmbedding.inr)
    have hpt := congrArg
      (fun φ : halfPlaneSumPlaneTop ⟶ halfPlaneSumPlaneTop ↦ φ.1 (Sum.inl ⟨0, le_rfl⟩)) hid
    exact Sum.inr_ne_inl hpt

/-- The object `(ℝ_{≥0} × ℝ) ⊔ ℝ²` of `Mfld^∂_2` has a self-homeomorphism that is
the identity on the half-plane and translation by `e₀` on the plane. The isomorphism made from it
takes `inr 0` to `inr e₀`, which is a different point, and its inverse takes `inr 0` to
`inr (-e₀)`. One undoes a translation by `e₀` by translating by `-e₀`. The fallback,
the identity isomorphism, would fix `inr 0`, and exchanging `hom` with `inv` would give `inr (-e₀)`
as the value of `hom`.
Catalogue: qt-def-category-of-topological-manifolds-with-boundary-mfld-partial. -/
theorem topMfldBd_isoOfHomeomorph_shift : (TopMfldBd.isoOfHomeomorph
      (M := halfPlaneSumPlaneTop) (N := halfPlaneSumPlaneTop)
      ((Homeomorph.refl halfPlaneTop).sumCongr (Homeomorph.addRight
        (EuclideanSpace.single 0 1)))).hom (Sum.inr (0 : EuclideanSpace ℝ (Fin 2))) =
      Sum.inr (EuclideanSpace.single 0 1) ∧
    (TopMfldBd.isoOfHomeomorph
      (M := halfPlaneSumPlaneTop) (N := halfPlaneSumPlaneTop)
      ((Homeomorph.refl halfPlaneTop).sumCongr (Homeomorph.addRight
        (EuclideanSpace.single 0 1)))).inv (Sum.inr (0 : EuclideanSpace ℝ (Fin 2))) =
      Sum.inr (-EuclideanSpace.single 0 1) ∧
    (TopMfldBd.isoOfHomeomorph
      (M := halfPlaneSumPlaneTop) (N := halfPlaneSumPlaneTop)
      ((Homeomorph.refl halfPlaneTop).sumCongr (Homeomorph.addRight
        (EuclideanSpace.single 0 1)))).hom (Sum.inr (0 : EuclideanSpace ℝ (Fin 2))) ≠
      Sum.inr 0 := by
  have hval : (TopMfldBd.isoOfHomeomorph
      (M := halfPlaneSumPlaneTop) (N := halfPlaneSumPlaneTop)
      ((Homeomorph.refl halfPlaneTop).sumCongr (Homeomorph.addRight
        (EuclideanSpace.single 0 1)))).hom (Sum.inr (0 : EuclideanSpace ℝ (Fin 2))) =
      Sum.inr (EuclideanSpace.single 0 1) := congrArg Sum.inr (zero_add _)
  refine ⟨hval, congrArg Sum.inr (zero_add _), fun hfix ↦ ?_⟩
  rw [hval] at hfix
  have hcoord :=
    congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 0) (Sum.inr_injective hfix)
  simp at hcoord

/-- In `Mfld^∂_2` there is a morphism from the empty `2`-manifold to the half-plane
`ℝ_{≥0} × ℝ`, but none in the other direction. The half-plane has the point `0`,
which a map to the empty space could send nowhere. If the unit were wrongly the half-plane itself,
its identity would contradict the first half.
Catalogue: qt-def-category-of-topological-manifolds-with-boundary-mfld-partial. -/
theorem topMfldBd_empty_no_hom_from_halfPlane : IsEmpty
      (halfPlaneTop ⟶ TopMfldBd.empty 2) ∧ Nonempty (TopMfldBd.empty 2 ⟶ halfPlaneTop) := by
  constructor
  · exact ⟨fun φ ↦ Empty.elim (φ ⟨0, le_rfl⟩)⟩
  · have : IsEmpty (TopMfldBd.empty 2) := inferInstanceAs (IsEmpty Empty)
    exact ⟨TopMfldBd.homMk (fun p ↦ isEmptyElim p) (.of_isEmpty _)⟩

end EmbeddingCategorySanity

namespace EmbeddingCategorySanity

/-- Notation for the closed half-plane `ℝ_{≥0} × ℝ`. -/
local notation "𝕙" =>
  EuclideanHalfSpace 2

/-- For three half-planes, the change of bracketing `(h₁ ⊔ h₂) ⊔ h₃ → h₁ ⊔ (h₂ ⊔ h₃)`. -/
local notation "assoc₃" =>
  (Diffeomorph.sumAssoc (𝓡∂ 2) 𝕙 ∞ 𝕙 𝕙)

/-- For three half-planes, the exchange `(h₁ ⊔ h₂) ⊔ h₃ → h₃ ⊔ (h₁ ⊔ h₂)` of the outer summands. -/
local notation "swap₃" =>
  (Diffeomorph.sumComm (𝓡∂ 2) (𝕙 ⊕ 𝕙) ∞ 𝕙)

/-- The diffeomorphism of `h₁ ⊔ (h₂ ⊔ h₃)` that permutes the three summands cyclically, by
`h₁ → h₂ → h₃ → h₁`. -/
local notation "cyc₃" =>
  (Diffeomorph.trans (Diffeomorph.symm assoc₃) swap₃)

/-- Translation by `e₀` is a diffeomorphism of `ℝ¹`, and so gives an isomorphism in
the discrete `Mfld_1`. That isomorphism takes `0` to `e₀`, which is not `0`, and its inverse takes
`0` to `-e₀`. The inverse translation is the one by `-e₀`. The fallback, the
identity isomorphism, would fix `0`; exchanging `hom` with `inv` would make `-e₀` the value of
`hom`; and neither value survives if the given diffeomorphism is ignored.
Catalogue: qt-def-the-discrete-symmetric-monoidal-category-mfld-n-and-its-subc. -/
theorem smoothMfld_isoOfDiffeomorph_translate : (SmoothMfld.isoOfDiffeomorph
      (M := SmoothMfld.euclidean 1) (N := SmoothMfld.euclidean 1)
      (translateDiffeo (d := 1) (EuclideanSpace.single 0 1))).hom (0 : EuclideanSpace ℝ (Fin 1)) =
        EuclideanSpace.single 0 1 ∧
    (SmoothMfld.isoOfDiffeomorph
      (M := SmoothMfld.euclidean 1) (N := SmoothMfld.euclidean 1)
      (translateDiffeo (d := 1) (EuclideanSpace.single 0 1))).inv (0 : EuclideanSpace ℝ (Fin 1)) =
        -EuclideanSpace.single 0 1 ∧
    (SmoothMfld.isoOfDiffeomorph
      (M := SmoothMfld.euclidean 1) (N := SmoothMfld.euclidean 1)
      (translateDiffeo (d := 1) (EuclideanSpace.single 0 1))).hom (0 : EuclideanSpace ℝ (Fin 1)) ≠
        0 := by
  have hval : (SmoothMfld.isoOfDiffeomorph
      (M := SmoothMfld.euclidean 1) (N := SmoothMfld.euclidean 1)
      (translateDiffeo (d := 1) (EuclideanSpace.single 0 1))).hom (0 : EuclideanSpace ℝ (Fin 1)) =
        EuclideanSpace.single 0 1 := zero_add _
  refine ⟨hval, zero_sub _, fun hfix ↦ ?_⟩
  rw [hval] at hfix
  have hcoord := congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w.ofLp 0) hfix
  simp at hcoord

/-- Let `h₁ ⊔ (h₂ ⊔ h₃)` be the object of `Mfld^∂_2` formed by three closed
half-planes, and consider the isomorphism made from the diffeomorphism `h₁ → h₂ → h₃ → h₁` that
shifts the summands cyclically. The boundary point `0` of the first half-plane goes to the point `0`
of the second, so it is moved, and under the inverse it goes to the point `0` of the third. `inl p` has image `inr (inl p)` under the shift and `inr (inr p)` under the opposite shift.
The identity isomorphism would fix `inl 0`. The shift has order three, not two, so
exchanging `hom` with `inv` is also caught: `hom` would then take the value `inr (inr 0)`, against
the first claim.
Catalogue: qt-def-category-of-n-manifolds-with-boundary-mfld-n. -/
theorem smoothMfldBd_isoOfDiffeomorph_cycle : (SmoothMfldBd.isoOfDiffeomorph
      (M := halfSpaceObj 2 ⊗ halfSpaceObj 2 ⊗ halfSpaceObj 2)
      (N := halfSpaceObj 2 ⊗ halfSpaceObj 2 ⊗ halfSpaceObj 2)
      cyc₃).hom (Sum.inl (⟨0, le_rfl⟩ : 𝕙)) = Sum.inr (Sum.inl (⟨0, le_rfl⟩ : 𝕙)) ∧
    (SmoothMfldBd.isoOfDiffeomorph
      (M := halfSpaceObj 2 ⊗ halfSpaceObj 2 ⊗ halfSpaceObj 2)
      (N := halfSpaceObj 2 ⊗ halfSpaceObj 2 ⊗ halfSpaceObj 2)
      cyc₃).inv (Sum.inl (⟨0, le_rfl⟩ : 𝕙)) = Sum.inr (Sum.inr (⟨0, le_rfl⟩ : 𝕙)) ∧
    (SmoothMfldBd.isoOfDiffeomorph
      (M := halfSpaceObj 2 ⊗ halfSpaceObj 2 ⊗ halfSpaceObj 2)
      (N := halfSpaceObj 2 ⊗ halfSpaceObj 2 ⊗ halfSpaceObj 2)
      cyc₃).hom (Sum.inl (⟨0, le_rfl⟩ : 𝕙)) ≠ Sum.inl (⟨0, le_rfl⟩ : 𝕙) := by
  have hval : (SmoothMfldBd.isoOfDiffeomorph
      (M := halfSpaceObj 2 ⊗ halfSpaceObj 2 ⊗ halfSpaceObj 2)
      (N := halfSpaceObj 2 ⊗ halfSpaceObj 2 ⊗ halfSpaceObj 2)
      cyc₃).hom (Sum.inl (⟨0, le_rfl⟩ : 𝕙)) = Sum.inr (Sum.inl (⟨0, le_rfl⟩ : 𝕙)) := rfl
  refine ⟨hval, rfl, fun hfix ↦ ?_⟩
  rw [hval] at hfix
  exact Sum.inr_ne_inl hfix

end EmbeddingCategorySanity

namespace EmbeddingCategorySanity

/-- The points of `X` with an open neighbourhood homeomorphic to `F` are exactly those hit
by some open embedding `F → X`. -/
theorem exists_opens_homeomorph_iff {F X : Type*}
    [TopologicalSpace F] [TopologicalSpace X] (x : X) :
    (∃ W : Opens X, x ∈ W ∧ Nonempty (W ≃ₜ F)) ↔
      ∃ j : F → X, IsOpenEmbedding j ∧ x ∈ Set.range j := by
  refine ⟨?_, ?_⟩
  · rintro ⟨W, hxW, ⟨φ⟩⟩
    have hemb : IsOpenEmbedding (Subtype.val ∘ φ.symm) :=
      W.2.isOpenEmbedding_subtypeVal.comp φ.symm.isOpenEmbedding
    exact ⟨Subtype.val ∘ φ.symm, hemb, φ ⟨x, hxW⟩,
      congrArg Subtype.val (φ.symm_apply_apply ⟨x, hxW⟩)⟩
  · rintro ⟨j, hj, hxj⟩
    refine ⟨⟨Set.range j, hj.isOpen_range⟩, hxj, ?_⟩
    exact ⟨hj.isEmbedding.toHomeomorph.symm⟩

/-- An open embedding `f : ℝᵈ → X` can be shrunk around a point. Given an open set `S` of
`X` with `f a ∈ S`, there is an open embedding `g : ℝᵈ → X` with values in `S` and `g 0 = f a`.
To get it, identify `ℝᵈ` with a ball centred at `a` that `f` maps into `S`. -/
theorem exists_isOpenEmbedding_subset {d : ℕ} {X : Type*} [TopologicalSpace X]
    {f : EuclideanSpace ℝ (Fin d) → X} (hf : IsOpenEmbedding f) {S : Set X} (hS : IsOpen S)
    {a : EuclideanSpace ℝ (Fin d)} (ha : f a ∈ S) : ∃ g : EuclideanSpace ℝ (Fin d) → X,
      IsOpenEmbedding g ∧ Set.range g ⊆ S ∧ g 0 = f a := by
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 (hS.preimage hf.continuous) a ha
  let b := OpenPartialHomeomorph.univBall (E := EuclideanSpace ℝ (Fin d)) a ε
  have hb : IsOpenEmbedding b := b.isOpenEmbedding (OpenPartialHomeomorph.univBall_source a ε)
  have hmem : ∀ v, b v ∈ Metric.ball a ε := by
    intro v
    rw [← OpenPartialHomeomorph.univBall_target a hε]
    exact b.map_source (by simp [b])
  refine ⟨f ∘ b, hf.comp hb, ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    exact hsub (hmem v)
  · simp [b, OpenPartialHomeomorph.univBall_apply_zero]

/-- Objects of the topological `Mfld_d` are locally compact. Each point lies in a piece of
the good cover, which is a copy of `ℝᵈ`, and a closed ball there is a compact neighbourhood; as the
space is Hausdorff, one compact neighbourhood per point is enough. -/
theorem locallyCompactSpace_topMfld {d : ℕ} (X : TopMfld d) : LocallyCompactSpace X := by
  obtain ⟨hT2, ι, _, U, hcover, hgood⟩ := X.isFinitaryManifold
  have hweak : WeaklyLocallyCompactSpace X := by
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨i, hxi⟩ := Opens.mem_iSup.1 (hcover.ge (Set.mem_univ x))
    obtain ⟨φ⟩ := hgood {i} (Finset.singleton_nonempty i)
      (by rw [Finset.inf_singleton]; exact ⟨x, hxi⟩)
    rw [Finset.inf_singleton] at φ
    have hemb : IsOpenEmbedding (Subtype.val ∘ φ.symm) :=
      (U i).2.isOpenEmbedding_subtypeVal.comp φ.symm.isOpenEmbedding
    have hnhds := hemb.isOpenMap.image_mem_nhds
      (Metric.closedBall_mem_nhds (φ ⟨x, hxi⟩) one_pos)
    refine ⟨(Subtype.val ∘ φ.symm) '' Metric.closedBall (φ ⟨x, hxi⟩) 1, ?_, ?_⟩
    · exact (isCompact_closedBall _ _).image hemb.continuous
    · simpa using hnhds
  infer_instance

/-- For all objects `A`, `B`, `C` of the topological `Mfld_d`, the
composition map `Emb(A, B) × Emb(B, C) → Emb(A, C)` is continuous when the hom-spaces carry their
compact-open topologies. The case `A = B = C = ℝᵈ` is `continuous_topEuc_comp`. What makes the
general case work is that `B` is locally compact, by its good cover.
Catalogue: qt-def-category-of-topological-manifolds-with-embeddings. -/
theorem topMfld_continuous_comp {d : ℕ} (A B C : TopMfld d) :
    Continuous fun q : (A ⟶ B) × (B ⟶ C) ↦ q.1 ≫ q.2 := by
  have hB := locallyCompactSpace_topMfld B
  have hforget : ∀ P Q : TopMfld d, Continuous fun φ : P ⟶ Q ↦ φ.1 := by
    intro P Q
    exact continuous_induced_dom
  have hpair : Continuous fun q : (A ⟶ B) × (B ⟶ C) ↦ (q.1.1, q.2.1) :=
    ((hforget A B).comp continuous_fst).prodMk ((hforget B C).comp continuous_snd)
  exact continuous_induced_rng.2 (ContinuousMap.continuous_comp'.comp hpair)

/-- Sanity (agreement): let `φ` be a morphism of the topological `Mfld^∂_d`. Then `p` has an open
neighbourhood homeomorphic to `ℝᵈ` exactly when `φ p` has one. Call the points without such a
neighbourhood the intrinsic boundary; it follows that `φ` maps intrinsic boundary to intrinsic
boundary. Hence every morphism satisfies the boundary clause printed in Definition 2.14, for this
reading of the boundary, and invariance of domain is not needed. In one direction, `φ` maps the
neighbourhood onto an open set; in the other, one pulls back a ball that lies in the open image
of `φ`.
Catalogue: qt-def-category-of-topological-manifolds-with-boundary-mfld-partial. -/
theorem topMfldBd_exists_euclidean_nhd_hom_iff {d : ℕ} [NeZero d] {A B : TopMfldBd d}
    (φ : A ⟶ B) (p : A) :
    (∃ W : Opens A, p ∈ W ∧ Nonempty (W ≃ₜ EuclideanSpace ℝ (Fin d))) ↔
      ∃ W : Opens B, φ.1 p ∈ W ∧ Nonempty (W ≃ₜ EuclideanSpace ℝ (Fin d)) := by
  iterate 2 rw [exists_opens_homeomorph_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨j, hj, a, rfl⟩
    exact ⟨φ.1 ∘ j, φ.2.comp hj, a, rfl⟩
  · rintro ⟨j, hj, a, ha⟩
    obtain ⟨k, hk, hkrange, hkzero⟩ :=
      exists_isOpenEmbedding_subset hj φ.2.isOpen_range (by rw [ha]; exact Set.mem_range_self p)
    -- Lift `k` through `φ`, pointwise.
    choose l hl using fun v ↦ hkrange (Set.mem_range_self v)
    have hcomp : φ.1 ∘ l = k := funext hl
    have hlemb : IsOpenEmbedding l := (IsOpenEmbedding.of_comp_iff l φ.2).1 (hcomp ▸ hk)
    exact ⟨l, hlemb, 0, φ.2.injective ((hl 0).trans (hkzero.trans ha))⟩

end EmbeddingCategorySanity

namespace EmbeddingCategorySanity

/-- In the monoidal category `Mfld_d`, tensoring is disjoint union (`TopMfld.sum`), and the unit is
the manifold with no points (`TopMfld.empty`). -/
theorem topMfld_tensorObj_eq_sum {d : ℕ} (A B : TopMfld d) :
    A ⊗ B = A.sum B ∧ 𝟙_ (TopMfld d) = TopMfld.empty d := by
  constructor <;> rfl

/-- The disjoint union of two manifolds is covered by two disjoint open subsets, the images of
embeddings of the one manifold and of the other. -/
theorem topMfld_sum_cover {d : ℕ} (A B : TopMfld d) :
    ∃ (u : A ⟶ A.sum B) (v : B ⟶ A.sum B),
      Set.range u ∪ Set.range v = Set.univ ∧ Disjoint (Set.range u) (Set.range v) := by
  refine ⟨TopMfld.homMk Sum.inl IsOpenEmbedding.inl, TopMfld.homMk Sum.inr IsOpenEmbedding.inr,
    ?_, ?_⟩
  · exact Set.range_inl_union_range_inr
  · exact Set.isCompl_range_inl_range_inr.disjoint

/-- A `0`-manifold is a finite set, and the number of points of a disjoint union of two of them is
the sum of their numbers of points. -/
theorem natCard_topMfld_sum (A B : TopMfld 0) :
    Nat.card (A.sum B) = Nat.card A + Nat.card B := by
  have hA := finite_of_topMfld_zero A
  have hB := finite_of_topMfld_zero B
  exact Nat.card_sum

/-- Adding the empty manifold as a summand, on the right or on the left, gives back the manifold up
to isomorphism. -/
theorem topMfld_sum_empty {d : ℕ} (A : TopMfld d) :
    Nonempty (A.sum (TopMfld.empty d) ≅ A) ∧ Nonempty ((TopMfld.empty d).sum A ≅ A) :=
  And.intro ⟨ρ_ A⟩ ⟨λ_ A⟩

/-- In `Mfld_d` the manifolds `ℝᵈ ⊔ ℝᵈ` and `ℝᵈ` are not isomorphic: the second is connected, the
first falls into two pieces. -/
theorem topMfld_sum_euclidean_not_iso (d : ℕ) :
    IsEmpty ((TopMfld.euclidean d).sum (TopMfld.euclidean d) ≅ TopMfld.euclidean d) := by
  refine ⟨fun φ ↦ ?_⟩
  -- the inverse maps `ℝᵈ` onto the whole union
  have honto : Function.Surjective φ.inv := by
    intro z
    refine ⟨φ.hom z, ?_⟩
    exact congrArg (fun k : (TopMfld.euclidean d).sum (TopMfld.euclidean d) ⟶
      (TopMfld.euclidean d).sum (TopMfld.euclidean d) ↦ k z) φ.hom_inv_id
  have hconn : IsPreconnected (Set.range φ.inv) :=
    isPreconnected_range φ.inv.1.continuous
  -- so the union would lie inside its left summand
  have hleft := hconn.subset_isClopen
    (isClopen_range_inl (X := EuclideanSpace ℝ (Fin d)) (Y := EuclideanSpace ℝ (Fin d)))
    ⟨Sum.inl 0, honto _, Set.mem_range_self _⟩
  obtain ⟨c, hc⟩ := hleft (honto (Sum.inr 0))
  exact Sum.inl_ne_inr hc

end EmbeddingCategorySanity

namespace EmbeddingCategorySanity

/-- Non-instance: `ℕ` with the discrete topology is a smooth `0`-manifold that is not
finitary; its single points make up a good cover, but a countably infinite one. -/
theorem not_isFinitary_zero_nat :
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 0)) ℕ :=
      ChartedSpace.ofDiscreteTopology
    haveI : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) ∞ ℕ :=
      IsManifold.of_discreteTopology ∞
    ¬ Manifold.IsFinitary 0 ℕ := by
  let : ChartedSpace (EuclideanSpace ℝ (Fin 0)) ℕ :=
    ChartedSpace.ofDiscreteTopology
  have : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) ∞ ℕ :=
    IsManifold.of_discreteTopology ∞
  intro hfin
  have hcover := hasFiniteGoodCover_homeomorph_of_isFinitary hfin
  exact not_isFinitaryManifold_zero_nat ⟨inferInstance, hcover⟩

/-- Every finitary smooth manifold is a finite union of open subsets,
of which each nonempty one is diffeomorphic to `ℝᵈ`. -/
theorem exists_finite_cover_of_isFinitary {d : ℕ} {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) Y]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ Y] (hY : Manifold.IsFinitary d Y) :
    ∃ (κ : Type) (_ : Finite κ) (W : κ → Opens Y), (⋃ k, (W k : Set Y)) = Set.univ ∧
      ∀ k, (W k : Set Y).Nonempty →
        Nonempty (W k ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin d)), 𝓘(ℝ, EuclideanSpace ℝ (Fin d))⟯
          EuclideanSpace ℝ (Fin d)) := by
  obtain ⟨κ, _, W, hW, hgood⟩ := hY
  refine ⟨κ, inferInstance, W, ?_, ?_⟩
  · refine Set.eq_univ_of_forall fun y ↦ ?_
    obtain ⟨k, hk⟩ := Opens.mem_iSup.1 (hW.ge (Set.mem_univ y))
    exact Set.mem_iUnion.2 ⟨k, hk⟩
  · intro k hne
    have hk := hgood {k} (Finset.singleton_nonempty k) (by simpa using hne)
    rw [Finset.inf_singleton] at hk
    exact hk

end EmbeddingCategorySanity

namespace EmbeddingCategorySanity

/-- In the topological `Mfld^∂_d`, the tensor product of two objects is their disjoint union
`TopMfldBd.sum`, and the tensor unit is the empty manifold `TopMfldBd.empty`. -/
theorem topMfldBd_tensorObj_eq_sum {d : ℕ} [NeZero d] (A B : TopMfldBd d) :
    A ⊗ B = A.sum B ∧ 𝟙_ (TopMfldBd d) = TopMfldBd.empty d :=
  And.intro rfl rfl

/-- The disjoint union of two manifolds with boundary receives an embedding from each of them; the
two images are disjoint open subsets whose union is everything. -/
theorem topMfldBd_sum_cover {d : ℕ} [NeZero d] (A B : TopMfldBd d) :
    ∃ (u : A ⟶ A.sum B) (v : B ⟶ A.sum B),
      Set.range u ∪ Set.range v = Set.univ ∧ Disjoint (Set.range u) (Set.range v) := by
  refine ⟨TopMfldBd.homMk Sum.inl IsOpenEmbedding.inl,
    TopMfldBd.homMk Sum.inr IsOpenEmbedding.inr, ?_, ?_⟩
  · exact Set.range_inl_union_range_inr
  · exact Set.isCompl_range_inl_range_inr.disjoint

/-- Adding the empty manifold as a summand, on the right or on the left, does not change a manifold
with boundary up to isomorphism. -/
theorem topMfldBd_sum_empty {d : ℕ} [NeZero d] (A : TopMfldBd d) :
    Nonempty (A.sum (TopMfldBd.empty d) ≅ A) ∧ Nonempty ((TopMfldBd.empty d).sum A ≅ A) :=
  And.intro ⟨ρ_ A⟩ ⟨λ_ A⟩

/-- In `Mfld^∂_d` the disjoint union of two half-spaces is not isomorphic to a single one: the
half-space is connected, whereas the union falls into two pieces. -/
theorem topMfldBd_sum_halfSpace_not_iso (d : ℕ) [NeZero d] :
    IsEmpty ((halfSpaceTopObj d).sum (halfSpaceTopObj d) ≅ halfSpaceTopObj d) := by
  refine ⟨fun φ ↦ ?_⟩
  have honto : Function.Surjective φ.inv := by
    intro z
    refine ⟨φ.hom z, ?_⟩
    exact congrArg (fun k : (halfSpaceTopObj d).sum (halfSpaceTopObj d) ⟶
      (halfSpaceTopObj d).sum (halfSpaceTopObj d) ↦ k z) φ.hom_inv_id
  have hconn : IsPreconnected (Set.range φ.inv) := isPreconnected_range (map_continuous φ.inv.1)
  have hleft := hconn.subset_isClopen
    (isClopen_range_inl (X := EuclideanHalfSpace d) (Y := EuclideanHalfSpace d))
    ⟨Sum.inl ⟨0, le_rfl⟩, honto _, Set.mem_range_self _⟩
  obtain ⟨c, hc⟩ := hleft (honto (Sum.inr ⟨0, le_rfl⟩))
  exact Sum.inl_ne_inr hc

/-- Objects of `Mfld^∂_d` are `d`-manifolds, possibly with boundary: around each point, some member
of the good cover is an open neighbourhood homeomorphic to `ℝᵈ` or to the half-space
`ℝ_{≥0} × ℝᵈ⁻¹`. -/
theorem topMfldBd_exists_chart {d : ℕ} [NeZero d] (A : TopMfldBd d) (a : A) :
    ∃ W : Opens A, a ∈ W ∧
      (Nonempty (W ≃ₜ EuclideanSpace ℝ (Fin d)) ∨ Nonempty (W ≃ₜ EuclideanHalfSpace d)) := by
  obtain ⟨-, κ, _, V, hV, hgood⟩ := A.isFinitaryManifoldWithBoundary
  obtain ⟨k, hak⟩ := Opens.mem_iSup.1 (hV.ge (Set.mem_univ a))
  refine ⟨V k, hak, ?_⟩
  have htype := hgood {k} (Finset.singleton_nonempty k)
    (by rw [Finset.inf_singleton]; exact ⟨a, hak⟩)
  rw [Finset.inf_singleton] at htype
  exact htype

/-- A nonempty object of `Mfld^∂_d` has at least two points, because `ℝᵈ` and the half-space have
(here `d ≥ 1`). In particular a single point is not an object. -/
theorem topMfldBd_nontrivial {d : ℕ} [NeZero d] (A : TopMfldBd d) [Nonempty A] :
    Nontrivial A := by
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨W, -, ⟨⟨φ⟩⟩ | ⟨⟨φ⟩⟩⟩ := topMfldBd_exists_chart A a
  · refine ⟨(φ.symm 0).1, (φ.symm (EuclideanSpace.single 0 1)).1, ?_⟩
    intro heq
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v 0)
      (φ.symm.injective (Subtype.ext heq))
    simp at hcoord
  · refine ⟨(φ.symm ⟨0, le_rfl⟩).1, (φ.symm ⟨EuclideanSpace.single 0 1, by simp⟩).1, ?_⟩
    intro heq
    have hcoord := congrArg (fun v : EuclideanHalfSpace d ↦ v.1 0)
      (φ.symm.injective (Subtype.ext heq))
    simp at hcoord

/-- For the compact-open topology on the morphisms of `Mfld^∂_d`, evaluating a morphism at a fixed
point is continuous. -/
theorem topMfldBd_continuous_eval {d : ℕ} [NeZero d] {A B : TopMfldBd d} (a : A) :
    Continuous fun φ : A ⟶ B ↦ φ a := by
  have hval : Continuous fun φ : A ⟶ B ↦ φ.1 := continuous_induced_dom
  exact (continuous_eval_const (F := C(A, B)) a).comp hval

/-- The self-homeomorphism of the half-plane `ℝ_{≥0} × ℝ` that moves every point by `s` in
the direction of the boundary line. -/
def boundaryShift (s : ℝ) : EuclideanHalfSpace 2 ≃ₜ EuclideanHalfSpace 2 where
  toFun v := ⟨v.1 + s • EuclideanSpace.single 1 1, by simpa using v.2⟩
  invFun v := ⟨v.1 - s • EuclideanSpace.single 1 1, by simpa using v.2⟩
  left_inv v := Subtype.ext (by simp)
  right_inv v := Subtype.ext (by simp)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The space `Emb(ℝ_{≥0} × ℝ, ℝ_{≥0} × ℝ)` of endomorphisms in `Mfld^∂_2` is not discrete, as
shifting along the boundary gives a nonconstant path through the identity. -/
theorem not_discreteTopology_end_halfPlane :
    ¬ DiscreteTopology (halfPlaneTop ⟶ halfPlaneTop) := by
  intro _
  have hjoint : Continuous fun q : ℝ × EuclideanHalfSpace 2 ↦ boundaryShift q.1 q.2 := by
    unfold boundaryShift
    exact Continuous.subtype_mk (by fun_prop) _
  let slide : ℝ → (halfPlaneTop ⟶ halfPlaneTop) := fun r ↦
    TopMfldBd.homMk (boundaryShift r) (boundaryShift r).isOpenEmbedding
  have hmaps : Continuous fun r : ℝ ↦ (⟨boundaryShift r, (boundaryShift r).continuous⟩ :
      C(EuclideanHalfSpace 2, EuclideanHalfSpace 2)) :=
    ContinuousMap.continuous_of_continuous_uncurry _ hjoint
  have hslide : Continuous slide := hmaps.subtype_mk _
  -- a path in a discrete space is constant; compare the images of the origin at times `1` and `0`
  have hends : slide 1 = slide 0 := PreconnectedSpace.constant inferInstance hslide
  have hconst := congrArg
    (fun φ : halfPlaneTop ⟶ halfPlaneTop ↦ (φ.1 ⟨0, le_rfl⟩).1 1) hends
  simp [slide, boundaryShift, TopMfldBd.homMk] at hconst

/-- As a closed subset of `ℝᵈ`, the half-space is locally compact. -/
theorem locallyCompactSpace_halfSpace (d : ℕ) [NeZero d] :
    LocallyCompactSpace (EuclideanHalfSpace d) := by
  have hclosed : IsClosed {w : EuclideanSpace ℝ (Fin d) | 0 ≤ w 0} :=
    isClosed_le continuous_const (by fun_prop)
  exact hclosed.locallyCompactSpace

/-- Objects of `Mfld^∂_d` are locally compact. Indeed they are Hausdorff, and a compact
neighbourhood of a point is found inside an open one homeomorphic to `ℝᵈ` or to the half-space. -/
theorem locallyCompactSpace_topMfldBd {d : ℕ} [NeZero d] (A : TopMfldBd d) :
    LocallyCompactSpace A := by
  have hT2 := A.isFinitaryManifoldWithBoundary.1
  have hweak : WeaklyLocallyCompactSpace A := by
    refine ⟨fun a ↦ ?_⟩
    obtain ⟨W, haW, hchart⟩ := topMfldBd_exists_chart A a
    have hWloc : LocallyCompactSpace W := by
      have hhalf := locallyCompactSpace_halfSpace d
      rcases hchart with ⟨⟨φ⟩⟩ | ⟨⟨φ⟩⟩
      · exact φ.isClosedEmbedding.locallyCompactSpace
      · exact φ.isClosedEmbedding.locallyCompactSpace
    obtain ⟨K, hcpt, hnhd⟩ := exists_compact_mem_nhds (⟨a, haW⟩ : W)
    refine ⟨Subtype.val '' K, hcpt.image continuous_subtype_val, ?_⟩
    exact W.2.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds hnhd
  infer_instance

/-- `Mfld^∂_d` is enriched in topological spaces: with the compact-open topology on morphisms, the
composition map `Emb(A, B) × Emb(B, C) → Emb(A, C)` is continuous. -/
theorem topMfldBd_continuous_comp {d : ℕ} [NeZero d] (A B C : TopMfldBd d) :
    Continuous fun q : (A ⟶ B) × (B ⟶ C) ↦ q.1 ≫ q.2 := by
  have hB := locallyCompactSpace_topMfldBd B
  have hforget : ∀ P Q : TopMfldBd d, Continuous fun φ : P ⟶ Q ↦ φ.1 := by
    intro P Q
    exact continuous_induced_dom
  have hpair : Continuous fun q : (A ⟶ B) × (B ⟶ C) ↦ (q.1.1, q.2.1) :=
    ((hforget A B).comp continuous_fst).prodMk ((hforget B C).comp continuous_snd)
  exact continuous_induced_rng.2 (ContinuousMap.continuous_comp'.comp hpair)

/-- The braiding of `Mfld^∂_d` swaps the left and right summands of a disjoint union. -/
theorem topMfldBd_braiding_apply {d : ℕ} [NeZero d] (A B : TopMfldBd d) (a : A) (b : B) :
    (β_ A B).hom.1 (Sum.inl a) = Sum.inr a ∧ (β_ A B).hom.1 (Sum.inr b) = Sum.inl b :=
  And.intro rfl rfl

/-- The structure of `Mfld_d` on underlying maps: morphisms compose as maps do, the identity
morphism is the identity map, and two morphisms are tensored by taking their disjoint union. -/
theorem topMfld_homMk_comp {d : ℕ} {A B C D : TopMfld d} {u : A → B} {v : B → C} {w : C → D}
    (hu : IsOpenEmbedding u) (hv : IsOpenEmbedding v) (hw : IsOpenEmbedding w) :
    TopMfld.homMk u hu ≫ TopMfld.homMk v hv = TopMfld.homMk (v ∘ u) (hv.comp hu) ∧
      TopMfld.homMk id IsOpenEmbedding.id = 𝟙 B ∧
      (TopMfld.homMk u hu ⊗ₘ TopMfld.homMk w hw : A ⊗ C ⟶ B ⊗ D) =
        TopMfld.homMk (Sum.map u w) (hu.sumMap hw) :=
  And.intro rfl ⟨rfl, rfl⟩

/-- The morphisms of `Mfld_d` are exactly those built by `TopMfld.homMk`: each one comes from its
underlying map, which is an open embedding. -/
theorem topMfld_hom_eq_homMk {d : ℕ} {A B : TopMfld d} (φ : A ⟶ B) :
    ∃ (j : A → B) (hj : IsOpenEmbedding j), φ = TopMfld.homMk j hj :=
  ⟨φ, φ.2, rfl⟩

/-- A surjective morphism of `Mfld_d` is invertible, since a surjective open embedding is a
homeomorphism. -/
theorem topMfld_isIso_of_surjective {d : ℕ} {A B : TopMfld d} (φ : A ⟶ B)
    (hφ : Function.Surjective φ) : IsIso φ := by
  obtain ⟨j, hj, rfl⟩ := topMfld_hom_eq_homMk φ
  have hbij : Function.Bijective j := ⟨hj.injective, hφ⟩
  let ψ : A ≃ₜ B := (Equiv.ofBijective j hbij).toHomeomorphOfIsInducing hj.isInducing
  exact (TopMfld.isoOfHomeomorph ψ).isIso_hom

end EmbeddingCategorySanity

namespace EmbeddingCategorySanity

/-- The unique morphism to a manifold from the unit of the discrete `Mfld_d`, which is the
empty manifold. -/
def smoothUnitHom {d : ℕ} (A : SmoothMfld d) : 𝟙_ (SmoothMfld d) ⟶ A :=
  (isInitial_smoothMfld_unit d).to A

/-- In the discrete `Mfld_d`, the tensor product of two objects is their disjoint union
`SmoothMfld.sum`, and the tensor unit is the empty manifold `SmoothMfld.empty`. -/
theorem smoothMfld_tensorObj_eq_sum {d : ℕ} (A B : SmoothMfld d) :
    A ⊗ B = A.sum B ∧ 𝟙_ (SmoothMfld d) = SmoothMfld.empty d :=
  And.intro rfl rfl

/-- The disjoint union of two smooth manifolds receives a smooth embedding from each of them; the
two images are disjoint open subsets whose union is everything. -/
theorem smoothMfld_sum_cover {d : ℕ} (A B : SmoothMfld d) :
    ∃ (u : A ⟶ A.sum B) (v : B ⟶ A.sum B),
      Set.range u ∪ Set.range v = Set.univ ∧ Disjoint (Set.range u) (Set.range v) := by
  have hleft : Set.range ((ρ_ A).inv ≫ A ◁ smoothUnitHom B) = Set.range Sum.inl := rfl
  have hright : Set.range ((λ_ B).inv ≫ smoothUnitHom A ▷ B) = Set.range Sum.inr := rfl
  refine ⟨(ρ_ A).inv ≫ A ◁ smoothUnitHom B, (λ_ B).inv ≫ smoothUnitHom A ▷ B, ?_, ?_⟩
  · rw [hleft, hright]
    exact Set.range_inl_union_range_inr
  · rw [hleft, hright]
    exact Set.isCompl_range_inl_range_inr.disjoint

/-- Tensoring two morphisms of the discrete `Mfld_d` means acting by each on its own summand of the
disjoint union. -/
theorem smoothMfld_tensorHom_apply {d : ℕ} {A A' B B' : SmoothMfld d} (u : A ⟶ A')
    (v : B ⟶ B') : ⇑(u ⊗ₘ v : A.sum B ⟶ A'.sum B') = Sum.map u v :=
  rfl

/-- Smooth `0`-manifolds in `Mfld_0` are finite sets, and the number of points of a disjoint union
is the sum of the two numbers of points. -/
theorem natCard_smoothMfld_sum (A B : SmoothMfld 0) :
    Nat.card (A.sum B).carrier = Nat.card A.carrier + Nat.card B.carrier := by
  have hA := finite_carrier_of_smoothMfld_zero A
  have hB := finite_carrier_of_smoothMfld_zero B
  exact Nat.card_sum

/-- Adding the empty manifold as a summand, on the right or on the left, gives back the smooth
manifold up to isomorphism. -/
theorem smoothMfld_sum_empty {d : ℕ} (A : SmoothMfld d) :
    Nonempty (A.sum (SmoothMfld.empty d) ≅ A) ∧ Nonempty ((SmoothMfld.empty d).sum A ≅ A) :=
  And.intro ⟨ρ_ A⟩ ⟨λ_ A⟩

/-- The disjoint union `ℝⁿ ⊔ ℝⁿ` and `ℝⁿ` are not isomorphic in the discrete `Mfld_n`: the latter
is connected, whereas the former is not. -/
theorem smoothMfld_sum_euclidean_not_iso (d : ℕ) : IsEmpty
    ((SmoothMfld.euclidean d).sum (SmoothMfld.euclidean d) ≅ SmoothMfld.euclidean d) := by
  constructor
  intro θ
  have honto : Function.Surjective θ.inv := by
    intro z
    exact ⟨θ.hom z, congrArg (fun k : (SmoothMfld.euclidean d).sum (SmoothMfld.euclidean d) ⟶
      (SmoothMfld.euclidean d).sum (SmoothMfld.euclidean d) ↦ k z) θ.hom_inv_id⟩
  have hconn : IsPreconnected (Set.range θ.inv) := isPreconnected_range θ.inv.2.1.continuous
  -- the image is connected and meets the left summand, so it stays there
  have hleft := hconn.subset_isClopen
    (isClopen_range_inl (Y := EuclideanSpace ℝ (Fin d))
      (X := EuclideanSpace ℝ (Fin d)))
    ⟨Sum.inl 0, honto _, Set.mem_range_self _⟩
  obtain ⟨a, ha⟩ := hleft (honto (Sum.inr 0))
  exact Sum.inl_ne_inr ha

/-- In the discrete `Mfld_2` there is a morphism from the empty `2`-manifold to the plane `ℝ²`, but
none in the other direction, as the plane has points. -/
theorem smoothMfld_empty_no_hom_from_plane : IsEmpty
    (SmoothMfld.euclidean 2 ⟶ SmoothMfld.empty 2) ∧ Nonempty
      (SmoothMfld.empty 2 ⟶ SmoothMfld.euclidean 2) := by
  have hE : IsEmpty (SmoothMfld.empty 2).carrier := inferInstanceAs (IsEmpty Empty)
  refine ⟨⟨fun u ↦ ?_⟩, ⟨smoothUnitHom (SmoothMfld.euclidean 2)⟩⟩
  exact hE.false (u (0 : EuclideanSpace ℝ (Fin 2)))

/-- Connectedness of `ℝⁿ`, the only object of `Euc_n`, expressed by morphisms of the discrete
`Mfld_n`: the image of a morphism from `ℝⁿ` to a disjoint union is contained in a single
summand. -/
theorem smoothMfld_euclidean_hom_sum {d : ℕ} (A B : SmoothMfld d)
    (u : SmoothMfld.euclidean d ⟶ A.sum B) :
    Set.range u ⊆ Set.range Sum.inl ∨ Set.range u ⊆ Set.range Sum.inr := by
  have hconn : IsPreconnected (Set.range u) := isPreconnected_range u.2.1.continuous
  rcases h0 : u (0 : EuclideanSpace ℝ (Fin d)) with a | b
  · left
    exact hconn.subset_isClopen isClopen_range_inl ⟨_, Set.mem_range_self 0, a, h0.symm⟩
  · right
    exact hconn.subset_isClopen isClopen_range_inr ⟨_, Set.mem_range_self 0, b, h0.symm⟩

/-- The continuous linear automorphism of `ℝⁿ` given by an orthogonal matrix; the transpose
gives its inverse. -/
def orthogonalCLE {d : ℕ} (Q : Matrix.orthogonalGroup (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ContinuousLinearEquiv.equivOfInverse
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) Q.1)
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (star Q.1))
    (fun v ↦ by
      rw [← mul_apply_eq_comp, ← map_mul]
      rw [Matrix.UnitaryGroup.star_mul_self, map_one]
      rfl)
    (fun v ↦ by
      rw [← mul_apply_eq_comp, ← map_mul]
      rw [Unitary.mul_star_self_of_mem Q.2, map_one]
      rfl)

/-- The functor `BO(n) → Euc_n` comes from an inclusion `O(n) ↪ Emb(ℝⁿ, ℝⁿ)`: sending an orthogonal
matrix `A` to the endomorphism `x ↦ A x` of the object `ℝⁿ` is an injective homomorphism of
monoids. -/
theorem smoothMfld_euclidean_orthogonalGroup_end (d : ℕ) :
    ∃ ψ : Matrix.orthogonalGroup (Fin d) ℝ →* End (SmoothMfld.euclidean d),
      Function.Injective ψ ∧
        ∀ (Q : Matrix.orthogonalGroup (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)),
          (ψ Q).1 v = WithLp.toLp 2 (Q.1.mulVec v.ofLp) := by
  refine ⟨
    { toFun := fun Q ↦ (SmoothMfld.isoOfDiffeomorph (M := SmoothMfld.euclidean d)
        (N := SmoothMfld.euclidean d) (orthogonalCLE Q).toDiffeomorph).hom
      map_one' := ?_
      map_mul' := ?_ }, ?_, fun _ _ ↦ rfl⟩
  · apply SmoothMfld.hom_ext
    intro v
    change Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) 1 v = v
    rw [map_one]
    rfl
  · intro P Q
    apply SmoothMfld.hom_ext
    intro v
    change Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (P.1 * Q.1) v =
      Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) P.1
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) Q.1 v)
    rw [map_mul]
    rfl
  · intro P Q hPQ
    have hCLM : Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) P.1 =
        Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) Q.1 :=
      ContinuousLinearMap.ext fun v ↦
        congrArg (fun k : SmoothMfld.euclidean d ⟶ SmoothMfld.euclidean d ↦ k.1 v) hPQ
    exact Subtype.ext (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ).injective hCLM)

/-- Compact subsets of a (finitary smooth) manifold are closed, because its underlying space is
Hausdorff; regarding a compact subset as a closed one does not change its points. -/
theorem smoothMfld_compacts_toCloseds {d : ℕ} (A : SmoothMfld d) (L : Compacts A.carrier) :
    (L.toCloseds : Set A.carrier) = L ∧ IsClosed (L : Set A.carrier) := by
  refine ⟨rfl, ?_⟩
  exact L.isCompact.isClosed

end EmbeddingCategorySanity

namespace EmbeddingCategorySanity

/-! ### The branching line: covers with overlaps, and the role of the Hausdorff clause -/

/-- A cover of a space by two open sets is a good cover if both sets and their intersection
have type `Q`. -/
theorem hasFiniteGoodCover_pair {Y : Type*} [TopologicalSpace Y] {Q : Opens Y → Prop}
    (W₀ W₁ : Opens Y) (htop : W₀ ⊔ W₁ = ⊤) (h₀ : Q W₀) (h₁ : Q W₁) (hmeet : Q (W₀ ⊓ W₁)) :
    HasFiniteGoodCover Y Q := by
  refine ⟨Bool, inferInstance, fun b ↦ cond b W₁ W₀, ?_, ?_⟩
  · rw [iSup_bool_eq]
    exact (sup_comm W₁ W₀).trans htop
  · intro R hR _
    have hcases : ∀ T : Finset Bool,
        T.Nonempty → T = {false} ∨ T = {true} ∨ T = {false, true} := by
      decide
    obtain rfl | rfl | rfl := hcases R hR
    · simpa using h₀
    · simpa using h₁
    · simpa [Finset.inf_insert] using hmeet

/-- The branching line, obtained from two lines by gluing them along the negative half-line, is
finitary. A good cover consists of the two lines, whose intersection is again a copy of the line.
Thus `Manifold.IsFinitary` imposes the right condition on overlapping members of a cover, and does
not force a manifold to be a disjoint union of Euclidean spaces. -/
theorem isFinitary_branchingLine : IsFinitary 1 BranchingLine := by
  refine hasFiniteGoodCover_pair (BranchingLine.sheet false) (BranchingLine.sheet true)
    BranchingLine.sheet_sup_sheet ?_ ?_ ?_
  · exact ⟨BranchingLine.sheetDiffeomorph false⟩
  · exact ⟨BranchingLine.sheetDiffeomorph true⟩
  · exact ⟨BranchingLine.overlapDiffeomorph⟩

/-- No disjoint union of lines, over any index set, is homeomorphic to the branching line. -/
theorem branchingLine_not_homeomorph_sigma (κ : Type) :
    IsEmpty (BranchingLine ≃ₜ (Σ _ : κ, EuclideanSpace ℝ (Fin 1))) := by
  constructor
  intro φ
  exact BranchingLine.not_t2Space φ.symm.t2Space

/-- A full description of the branching line with its good cover. It is finitary. Each of its points
lies in one of two copies of the line, both openly embedded, and two points agree exactly when they
are the same number and either the copies agree or the number is negative. Since it is not a
disjoint union of lines, every good cover of it has two members that meet. The two copies of the
line cover it, neither contains the other, and their intersection is a copy of the line. -/
theorem isFinitary_branchingLine_cover : IsFinitary 1 BranchingLine ∧
    (∀ z : BranchingLine, ∃ b v, BranchingLine.copy b v = z) ∧
    (∀ (b c : Bool) (v w : EuclideanSpace ℝ (Fin 1)), BranchingLine.copy b v =
      BranchingLine.copy c w ↔ v = w ∧ (b = c ∨ v.ofLp 0 < 0)) ∧
    (∀ b, IsOpenEmbedding (BranchingLine.copy b)) ∧
    (∀ κ : Type, IsEmpty (BranchingLine ≃ₜ (Σ _ : κ, EuclideanSpace ℝ (Fin 1)))) ∧
    (∀ b, (BranchingLine.sheet b : Set BranchingLine) = Set.range (BranchingLine.copy b)) ∧
    BranchingLine.sheet false ⊔ BranchingLine.sheet true = ⊤ ∧ ¬ BranchingLine.sheet false ≤
      BranchingLine.sheet true ∧ ¬ BranchingLine.sheet true ≤ BranchingLine.sheet false ∧
    Nonempty ((BranchingLine.sheet false ⊓ BranchingLine.sheet true :
      Opens BranchingLine) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 1)),
        𝓘(ℝ, EuclideanSpace ℝ (Fin 1))⟯ EuclideanSpace ℝ (Fin 1)) := by
  -- the origin of one copy is missing from the other
  have hnot : ∀ b c : Bool, b ≠ c → ¬ BranchingLine.sheet b ≤ BranchingLine.sheet c := by
    intro b c hbc hle
    obtain ⟨v, hv⟩ := hle (Set.mem_range_self (0 : EuclideanSpace ℝ (Fin 1)))
    obtain ⟨rfl, hcb | hneg⟩ := BranchingLine.copy_eq_copy_iff.mp hv
    · exact hbc hcb.symm
    · simp at hneg
  refine ⟨isFinitary_branchingLine, BranchingLine.exists_copy_eq, ?_,
    BranchingLine.isOpenEmbedding_copy, branchingLine_not_homeomorph_sigma, fun _ ↦ rfl,
    BranchingLine.sheet_sup_sheet, hnot false true (by decide), hnot true false (by decide), ?_⟩
  · intro b c v w
    exact BranchingLine.copy_eq_copy_iff
  · exact ⟨BranchingLine.overlapDiffeomorph⟩

/-- Although copies of the line form a finite good cover of the branching line, it is not a
topological finitary `1`-manifold: of the clauses of `IsFinitaryManifold`, just the Hausdorff one is
violated. -/
theorem not_isFinitaryManifold_branchingLine : (HasFiniteGoodCover BranchingLine fun W ↦
      Nonempty (W ≃ₜ EuclideanSpace ℝ (Fin 1))) ∧
    ¬ IsFinitaryManifold 1 BranchingLine := by
  refine ⟨hasFiniteGoodCover_homeomorph_of_isFinitary isFinitary_branchingLine, ?_⟩
  intro hfin
  exact BranchingLine.not_t2Space hfin.1

/-- The branching line is not homeomorphic to any object of the topological `Mfld_1`. -/
theorem topMfld_not_homeomorph_branchingLine (A : TopMfld 1) : IsEmpty (A ≃ₜ BranchingLine) := by
  have hT2 := A.isFinitaryManifold.1
  exact ⟨fun φ ↦ BranchingLine.not_t2Space φ.t2Space⟩

/-- The convention on manifolds requires them to be Hausdorff in addition to finitary. Hence the
branching line, a smooth manifold with a finite good cover, is not homeomorphic to any object of
`SmoothMfld 1`. -/
theorem smoothMfld_not_homeomorph_branchingLine (A : SmoothMfld 1) :
    IsEmpty (A.carrier ≃ₜ BranchingLine) := by
  constructor
  intro φ
  exact BranchingLine.not_t2Space φ.t2Space

/-- The branching line is not a topological finitary `1`-manifold with boundary either. It does have
a finite good cover, whose members are copies of the line (the first alternative in
`IsFinitaryManifoldWithBoundary`), so it is the Hausdorff clause alone that fails. -/
theorem not_isFinitaryManifoldWithBoundary_branchingLine : (HasFiniteGoodCover BranchingLine
      fun W ↦ Nonempty (W ≃ₜ EuclideanSpace ℝ (Fin 1)) ∨ Nonempty (W ≃ₜ EuclideanHalfSpace 1)) ∧
    ¬ IsFinitaryManifoldWithBoundary 1 BranchingLine := by
  constructor
  · refine hasFiniteGoodCover_pair (BranchingLine.sheet false) (BranchingLine.sheet true)
      BranchingLine.sheet_sup_sheet ?_ ?_ ?_
    · exact Or.inl ⟨(BranchingLine.sheetDiffeomorph false).toHomeomorph⟩
    · exact Or.inl ⟨(BranchingLine.sheetDiffeomorph true).toHomeomorph⟩
    · exact Or.inl ⟨BranchingLine.overlapDiffeomorph.toHomeomorph⟩
  · intro hfin
    exact BranchingLine.not_t2Space hfin.1

/-- Objects of `TopMfldBd` have Hausdorff carriers, so the branching line is not homeomorphic to any
object of `TopMfldBd 1`. -/
theorem topMfldBd_not_homeomorph_branchingLine (A : TopMfldBd 1) :
    IsEmpty (A ≃ₜ BranchingLine) := by
  have hT2 := A.isFinitaryManifoldWithBoundary.1
  exact ⟨fun φ ↦ BranchingLine.not_t2Space φ.t2Space⟩

/-! ### Good covers as finite sets of open subsets -/

/-- The source's formulation of `Manifold.IsFinitary`: some finite set `F` of open subsets covers
the manifold, and every nonempty `T ⊆ F` has an intersection that is either empty or diffeomorphic
to `ℝⁿ`. (So it makes no difference that the definition uses a family over a finite type in place of
a finite set of open subsets.) -/
theorem isFinitary_iff_goodCover {d : ℕ} {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) Y]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ Y] :
    IsFinitary d Y ↔ ∃ F : Finset (Opens Y), F.sup id = ⊤ ∧ ∀ T ⊆ F, T.Nonempty →
      ((T.inf id : Opens Y) : Set Y) = ∅ ∨
        Nonempty ((T.inf id : Opens Y) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin d)),
          𝓘(ℝ, EuclideanSpace ℝ (Fin d))⟯ EuclideanSpace ℝ (Fin d)) := by
  classical
  constructor
  · rintro ⟨κ, _, W, hW, hgood⟩
    refine ⟨Finset.univ.image W, ?_, ?_⟩
    · rw [Finset.sup_image, Function.id_comp, ← hW]
      exact Finset.sup_univ_eq_iSup W
    · intro T hT hne
      -- `T` is the image of the set of all indices whose member belongs to `T`
      have himg : (Finset.univ.filter fun k ↦ W k ∈ T).image W = T := by
        ext O
        refine ⟨fun hO ↦ ?_, fun hO ↦ ?_⟩
        · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hO
          exact (Finset.mem_filter.1 hk).2
        · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (hT hO)
          exact Finset.mem_image_of_mem W (Finset.mem_filter.2 ⟨Finset.mem_univ k, hO⟩)
      have hinf : T.inf id = (Finset.univ.filter fun k ↦ W k ∈ T).inf W := by
        rw [← himg, Finset.inf_image, Function.id_comp, himg]
      obtain hemp | hpt := Set.eq_empty_or_nonempty ((T.inf id : Opens Y) : Set Y)
      · exact Or.inl hemp
      · refine Or.inr ?_
        rw [hinf] at hpt ⊢
        refine hgood _ ?_ hpt
        obtain ⟨O, hO⟩ := hne
        rw [← himg] at hO
        obtain ⟨k, hk, -⟩ := Finset.mem_image.1 hO
        exact ⟨k, hk⟩
  · rintro ⟨F, hcov, hgood⟩
    refine ⟨Fin F.card, inferInstance, fun k ↦ (F.equivFin.symm k).1, ?_, ?_⟩
    · rw [eq_top_iff, ← hcov]
      refine Finset.sup_le ?_
      intro O hO
      refine le_iSup_of_le (F.equivFin ⟨O, hO⟩) ?_
      simp
    · intro R hR hpt
      have hsub : (R.image fun k ↦ (F.equivFin.symm k).1) ⊆ F := by
        intro O hO
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hO
        exact (F.equivFin.symm k).2
      have halt := hgood (R.image fun k ↦ (F.equivFin.symm k).1) hsub (hR.image _)
      rw [Finset.inf_image, Function.id_comp] at halt
      exact halt.resolve_left hpt.ne_empty

/-- Objects of the topological `Mfld^∂_n` may fail to be locally Euclidean: one of them has the
half-space `ℝ_{≥0} × ℝⁿ⁻¹`, with its boundary points, as underlying space. -/
theorem exists_topMfldBd_homeomorph_halfSpace (d : ℕ) [NeZero d] :
    ∃ A : TopMfldBd d, Nonempty (A ≃ₜ EuclideanHalfSpace d) := by
  refine ⟨halfSpaceTopObj d, ?_⟩
  exact ⟨Homeomorph.refl _⟩

end EmbeddingCategorySanity

namespace EmbeddingCategorySanity

/-! ### The line with two origins: covered by two copies of the line, yet without a good cover -/

/-- The line with two origins is not finitary, even though two open copies of the line cover it.
Each of its points lies in one of these copies, both openly embedded, and two points agree exactly
when they are the same number and either the copies agree or the number is non-zero. Every finite
cover violates the condition on intersections: an open copy of the line around the first origin and
another around the second meet in a disconnected set. So a manifold may be covered by finitely many
open copies of `ℝⁿ` that do not form a good cover. -/
theorem not_isFinitary_twoOriginLine : ¬ IsFinitary 1 TwoOriginLine ∧
    (∀ z : TwoOriginLine, ∃ i v, TwoOriginLine.copy i v = z) ∧
    (∀ (i j : Bool) (v w : EuclideanSpace ℝ (Fin 1)), TwoOriginLine.copy i v =
      TwoOriginLine.copy j w ↔ v = w ∧ (i = j ∨ v.ofLp 0 ≠ 0)) ∧
    (∀ i, IsOpenEmbedding (TwoOriginLine.copy i)) ∧
    (∀ i, (TwoOriginLine.sheet i : Set TwoOriginLine) = Set.range (TwoOriginLine.copy i)) ∧
    TwoOriginLine.sheet false ⊔ TwoOriginLine.sheet true = ⊤ ∧ ∀ i, Nonempty
      (TwoOriginLine.sheet i ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 1)),
        𝓘(ℝ, EuclideanSpace ℝ (Fin 1))⟯ EuclideanSpace ℝ (Fin 1)) := by
  refine ⟨fun hfin ↦ ?_, TwoOriginLine.exists_copy_eq, ?_, TwoOriginLine.isOpenEmbedding_copy,
    fun _ ↦ rfl, TwoOriginLine.sheet_sup_sheet, ?_⟩
  · -- forgetting smoothness turns a good cover into a topological one, which cannot exist
    obtain ⟨κ, hκ, U, hcov, hpiece⟩ := hfin
    apply TwoOriginLine.not_exists_goodCover
    refine ⟨κ, hκ, U, hcov, ?_⟩
    intro R hR hpt
    rcases hpiece R hR hpt with ⟨e⟩
    exact ⟨e.toHomeomorph⟩
  · intro i j v w
    exact TwoOriginLine.copy_eq_copy_iff
  · intro i
    exact ⟨TwoOriginLine.sheetDiffeomorph i⟩

end EmbeddingCategorySanity
