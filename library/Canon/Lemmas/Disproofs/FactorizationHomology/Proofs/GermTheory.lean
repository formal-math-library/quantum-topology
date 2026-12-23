import Canon.Lemmas.Disproofs.FactorizationHomology.GermCollar
import Canon.Lemmas.Disproofs.FactorizationHomology.Proofs.SurfaceEnds
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# The theory of germs at infinity

The homotopy classes of germs at infinity of pointed maps from the one-point compactifications of
manifolds of dimension three to a fixed pointed space are an invariant of the end of the manifold
that satisfies excision.  They are trivial on the manifolds that are contractible at infinity,
such as the finite disjoint unions of Euclidean spaces.

## Main definitions and results

* `Disproofs.exists_isCollar`: a collar around the middle level of a collar-gluing.
* `Disproofs.germTheory Y q`: the theory of germs of maps to the space `Y` with base point `q`.
* `Disproofs.nonempty_unique_germTheory_obj`: it is trivial on the spaces that are contractible
  at infinity.
* `Disproofs.contractibleAtInfinity_of_subsingleton`: a space on which the theory with values
  in its own one-point compactification is trivial is contractible at infinity.
-/

open Set Topology OnePoint FactorizationHomology

namespace Disproofs

/-- A collar-gluing has a collar around its middle level. -/
theorem exists_isCollar {n : ℕ} {M : Type*} [TopologicalSpace M] {f : C(M, ℝ)}
    (hf : IsCollarGluing n f) : ∃ κ : (f ⁻¹' {(0 : ℝ)}) × ℝ → M, IsCollar κ ∧
      range (fun x => κ (x, 0)) = f ⁻¹' {0} := by
  obtain ⟨e, he⟩ := hf.2.2.2 ⟨0, by simp⟩
  -- an open embedding of the line in the base of the local trivialisation
  obtain ⟨ε, hε, hεe⟩ := Metric.isOpen_iff.1 (isOpen_Ioo.isOpenMap_subtype_val _ e.open_baseSet) 0
    ⟨_, he, rfl⟩
  let σ := OpenPartialHomeomorph.univBall (0 : ℝ) ε
  have hσ : IsOpenEmbedding σ := σ.isOpenEmbedding (OpenPartialHomeomorph.univBall_source _ _)
  have hσe : ∀ s, ∃ b : e.baseSet, (b : ℝ) = σ s := fun s => by
    have h := σ.map_source (x := s) (by simp [σ])
    rw [OpenPartialHomeomorph.univBall_target _ hε] at h
    obtain ⟨b, hb, h⟩ := hεe h
    exact ⟨⟨b, hb⟩, h⟩
  choose β hβ using hσe
  have hβ' : IsOpenEmbedding β := by
    refine .of_comp _ (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp
      e.open_baseSet.isOpenEmbedding_subtypeVal) ?_
    exact (funext hβ : Subtype.val ∘ Subtype.val ∘ β = σ) ▸ hσ
  let κ : (f ⁻¹' {(0 : ℝ)}) × ℝ → M := fun y =>
    (e.sourceHomeomorphBaseSetProd.symm (β y.2, y.1)).1.1
  have hκ : IsOpenEmbedding κ :=
    ((isOpen_Ioo.preimage f.continuous).isOpenEmbedding_subtypeVal.comp
      (e.open_source.isOpenEmbedding_subtypeVal.comp
        e.sourceHomeomorphBaseSetProd.symm.isOpenEmbedding)).comp
      ((hβ'.prodMap .id).comp (Homeomorph.prodComm _ _).isOpenEmbedding)
  have hproj : ∀ z : e.source, (((e.sourceHomeomorphBaseSetProd z).1 : Ioo (-1 : ℝ) 1) : ℝ) =
      f z.1.1 := fun z => by
    rw [e.sourceHomeomorphBaseSetProd_apply]
    rfl
  have hκf : ∀ x s, f (κ (x, s)) = σ s := fun x s => by
    rw [← hβ, ← hproj, Homeomorph.apply_symm_apply]
  have himage : ∀ S : Set ℝ, κ '' (univ ×ˢ S) = f ⁻¹' (σ '' S) := fun S => by
    ext m
    constructor
    · rintro ⟨⟨x, s⟩, ⟨-, hs⟩, rfl⟩
      exact ⟨s, hs, (hκf x s).symm⟩
    · rintro ⟨s, hs, hm⟩
      have hm' : m ∈ f ⁻¹' Ioo (-1 : ℝ) 1 := by
        rw [mem_preimage, ← hm, ← hβ]
        exact (β s).1.2
      have hm'' : (⟨m, hm'⟩ : f ⁻¹' Ioo (-1 : ℝ) 1) ∈ e.source := by
        rw [e.mem_source]
        convert (β s).2
        exact Subtype.ext (hm.symm.trans (hβ s).symm)
      refine ⟨((e.sourceHomeomorphBaseSetProd ⟨_, hm''⟩).2, s), ⟨mem_univ _, hs⟩, ?_⟩
      have h : (β s, (e.sourceHomeomorphBaseSetProd ⟨_, hm''⟩).2) =
          e.sourceHomeomorphBaseSetProd ⟨_, hm''⟩ :=
        Prod.ext (Subtype.ext (Subtype.ext ((hβ s).trans (hm.trans (hproj ⟨_, hm''⟩).symm)))) rfl
      simp only [κ, h, Homeomorph.symm_apply_apply]
  refine ⟨κ, ⟨hκ, fun a => ?_⟩, ?_⟩
  · rw [himage]
    exact ((isCompact_Icc.image hσ.continuous).isClosed).preimage f.continuous
  · have h := himage {0}
    rw [image_singleton, OpenPartialHomeomorph.univBall_apply_zero] at h
    refine Eq.trans ?_ h
    ext m
    simp

/-- The homotopy classes of germs at infinity of maps to the space `Y` with base point `q`. -/
def germTheory (Y : Type) [TopologicalSpace Y] (q : Y) : InfinityTheory 3 where
  obj M _ := GermClass (∞ : OnePoint M) q
  pull c hc := GermClass.pull (PointedGerm.ofContinuousMap c hc)
  pull_id x := by
    obtain ⟨f, rfl⟩ := x.exists_mk
    rfl
  pull_comp c hc d hd x := by
    obtain ⟨f, rfl⟩ := x.exists_mk
    rfl
  pull_eq_of_homotopy H hH c₀ c₁ h₀ h₁ := GermClass.pull_eq_of_homotopic
    ⟨univ, Filter.univ_mem, H, H.continuous.continuousOn, fun x _ => h₀ x, fun x _ => h₁ x, hH⟩
  bijective_union M _ _ _ j hj hj' := bijective_pull_union j hj hj'
  bijective_collar M f hf _ _ h c hc hc' := by
    obtain ⟨κ, hκ, hκ0⟩ := exists_isCollar hf
    have := hf.1.1
    refine hκ.bijective_pull (contractibleAtInfinity_of_isFinitaryManifold_prod hf.2.2.1 h)
      (j := Subtype.val) ?_ ?_ hc hc'
    · exact (isOpen_ne.preimage f.continuous).isOpenEmbedding_subtypeVal
    · rw [hκ0]
      exact Subtype.range_coe

/-- The germs at infinity of maps to a pointed space are trivial on the spaces that are contractible
at infinity. -/
theorem nonempty_unique_germTheory_obj {M : Type} [TopologicalSpace M]
    (h : ContractibleAtInfinity M) (Y : Type) [TopologicalSpace Y] (q : Y) :
    Nonempty (Unique ((germTheory Y q).obj M)) := by
  have h := h.subsingleton_germClass (q := q)
  exact ⟨⟨⟨GermClass.mk (PointedGerm.const ∞ q)⟩, fun x => h.elim x _⟩⟩

/-- Finite disjoint unions of Euclidean spaces are contractible at infinity. -/
theorem contractibleAtInfinity_of_homeomorph {M : Type*} [TopologicalSpace M] {m n : ℕ}
    (e : M ≃ₜ Fin m × EuclideanSpace ℝ (Fin n)) : ContractibleAtInfinity M := by
  let φ : (Σ _ : Fin m, EuclideanSpace ℝ (Fin n)) ≃ₜ Fin m × EuclideanSpace ℝ (Fin n) :=
    ⟨Equiv.sigmaEquivProd _ _, continuous_sigma fun i => Continuous.prodMk_right i,
      continuous_prod_of_discrete_left.2 fun i =>
        continuous_sigmaMk (σ := fun _ => EuclideanSpace ℝ (Fin n)) (i := i)⟩
  exact (ContractibleAtInfinity.sigma fun _ =>
    contractibleAtInfinity_of_innerProductSpace _).congr (φ.trans e.symm)

/-- If all germs at infinity of maps from a space to its one-point compactification are trivial,
then the space is contractible at infinity. -/
theorem contractibleAtInfinity_of_subsingleton {M : Type} [TopologicalSpace M]
    (h : Subsingleton ((germTheory (OnePoint M) ∞).obj M)) : ContractibleAtInfinity M :=
  contractibleAtInfinity_iff.2 (GermClass.mk_eq_mk.1 (h.elim _ _))

end Disproofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
