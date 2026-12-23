import Canon.FactorizationHomology.Manifold.Sanity
import Canon.FactorizationHomology.Models.ComponentsMonoidal
import Canon.FactorizationHomology.Models.DisksOver
import Canon.Lemmas.InfinityCat.TypeFamiliesMonoidal
import Canon.Lemmas.InfinityCat.NerveSlice
import Canon.Lemmas.InfinityCat.NerveTypeEdges
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Connected components are a left Kan extension from disks

The set of connected components of a finitary manifold `M` is the colimit of the sets of
connected components of the finite disjoint unions of Euclidean spaces embedded in `M`: the
map of connected components from `MfldOp n` to the nerve of the finite families of types, a
symmetric monoidal ∞-category that is not a poset, is a left Kan extension of its restriction
to disks.

## Main results

* `FactorizationHomology.Mfld.existsUnique_connectedComponents_desc`: a function on the set of
  connected components of a manifold is the same as a value for every embedding of `ℝ^n` that
  does not change when the embedding is composed with an embedding of `ℝ^n` in itself.
* `FactorizationHomology.leftKanExtendedFromDisks_components`: the map of connected
  components is a left Kan extension of its restriction to disks.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Topology
  InfinityCat

namespace FactorizationHomology

/-- Through every point of an open subset of `ℝ^n` there is an embedding of `ℝ^n` in itself
with image in the open subset: an open ball is homeomorphic to `ℝ^n`. -/
theorem Mfld.exists_hom_euclidean_range_subset (n : ℕ) {O : Set (Mfld.euclidean.{u} n)}
    (hO : IsOpen O) {v : Mfld.euclidean.{u} n} (hv : v ∈ O) :
    ∃ j : Mfld.euclidean.{u} n ⟶ Mfld.euclidean n, v ∈ Set.range j.1 ∧ Set.range j.1 ⊆ O := by
  have hO' : IsOpen (ULift.up ⁻¹' O : Set (EuclideanSpace ℝ (Fin n))) :=
    hO.preimage continuous_uliftUp
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO' v.down hv
  let p : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
    OpenPartialHomeomorph.univBall v.down r
  have hp : IsEmbedding p :=
    (p.isOpenEmbedding (OpenPartialHomeomorph.univBall_source _ _)).isEmbedding
  refine ⟨⟨⟨fun w => ULift.up (p w.down), continuous_uliftUp.comp
    (hp.continuous.comp continuous_uliftDown)⟩,
    Homeomorph.ulift.symm.isEmbedding.comp (hp.comp Homeomorph.ulift.isEmbedding)⟩, ?_, ?_⟩
  · exact ⟨ULift.up 0, congrArg ULift.up (OpenPartialHomeomorph.univBall_apply_zero _ _)⟩
  · rintro _ ⟨w, rfl⟩
    have h1 : p w.down ∈ p.target :=
      p.map_source ((OpenPartialHomeomorph.univBall_source v.down r).symm ▸ Set.mem_univ _)
    rw [OpenPartialHomeomorph.univBall_target _ hr] at h1
    exact hball h1

/-- Through every point of a finitary manifold there is an embedding of `ℝ^n`. -/
theorem Mfld.exists_hom_euclidean_apply_eq {n : ℕ} (M : Mfld.{u} n) (m : M) :
    ∃ (φ : Mfld.euclidean.{u} n ⟶ M) (v : Mfld.euclidean.{u} n), φ.1 v = m := by
  obtain ⟨V, hm, ⟨e⟩⟩ := M.2.exists_chart m
  refine ⟨⟨⟨fun v => (e.symm v.down).1,
    continuous_subtype_val.comp (e.symm.continuous.comp continuous_uliftDown)⟩,
    IsEmbedding.subtypeVal.comp (e.symm.isEmbedding.comp Homeomorph.ulift.isEmbedding)⟩,
    ULift.up (e ⟨m, hm⟩), ?_⟩
  change (e.symm (e ⟨m, hm⟩)).1 = m
  rw [Homeomorph.symm_apply_apply]

/-- Euclidean space has one connected component. -/
theorem Mfld.connectedComponents_mk_euclidean (n : ℕ) (v w : Mfld.euclidean.{u} n) :
    (ConnectedComponents.mk v : ConnectedComponents (Mfld.euclidean.{u} n)) =
      ConnectedComponents.mk w :=
  have : ConnectedSpace (Mfld.euclidean.{u} n) :=
    Homeomorph.ulift.symm.surjective.connectedSpace Homeomorph.ulift.symm.continuous
  Subsingleton.elim _ _

/-- **Connected components from charts.**  Let `M` be a finitary manifold and let a value
`γ φ` be given for every embedding `φ` of `ℝ^n` in `M`, unchanged when `φ` is composed with an
embedding of `ℝ^n` in itself.  Then there is exactly one function on the set of connected
components of `M` whose value at the component of a point of the image of an embedding `φ` is
`γ φ`: the charts of a manifold see its components, and two charts through one point have a
smaller chart in common. -/
theorem Mfld.existsUnique_connectedComponents_desc {n : ℕ} (M : Mfld.{u} n) {b : Type*}
    (γ : (Mfld.euclidean.{u} n ⟶ M) → b)
    (hγ : ∀ (j : Mfld.euclidean.{u} n ⟶ Mfld.euclidean n) (φ : Mfld.euclidean n ⟶ M),
      γ (j ≫ φ) = γ φ) :
    ∃! f : ConnectedComponents M → b,
      ∀ (φ : Mfld.euclidean.{u} n ⟶ M) (v : Mfld.euclidean.{u} n),
        f (ConnectedComponents.mk (φ.1 v)) = γ φ := by
  have hchart : ∀ m : M, ∃ (V : TopologicalSpace.Opens M)
      (_ : V ≃ₜ EuclideanSpace ℝ (Fin n)), m ∈ V := fun m => by
    obtain ⟨V, hm, ⟨e⟩⟩ := M.2.exists_chart m
    exact ⟨V, e, hm⟩
  choose V e hV using hchart
  -- the chart at a point, as an embedding of `ℝ^n`
  let χ : ∀ _ : M, Mfld.euclidean.{u} n ⟶ M := fun m =>
    ⟨⟨fun v => ((e m).symm v.down).1,
      continuous_subtype_val.comp ((e m).symm.continuous.comp continuous_uliftDown)⟩,
      IsEmbedding.subtypeVal.comp ((e m).symm.isEmbedding.comp Homeomorph.ulift.isEmbedding)⟩
  -- an embedding with image in the domain of a chart is the chart up to reparametrisation
  have key : ∀ (m : M) (φ : Mfld.euclidean.{u} n ⟶ M), Set.range φ.1 ⊆ V m →
      γ φ = γ (χ m) := by
    intro m φ hφ
    have hc : Continuous fun v : Mfld.euclidean.{u} n => (⟨φ.1 v, hφ ⟨v, rfl⟩⟩ : V m) :=
      φ.1.continuous.subtype_mk _
    have he : IsEmbedding fun v : Mfld.euclidean.{u} n => (⟨φ.1 v, hφ ⟨v, rfl⟩⟩ : V m) :=
      IsEmbedding.of_comp hc continuous_subtype_val φ.2
    let j : Mfld.euclidean.{u} n ⟶ Mfld.euclidean n :=
      ⟨⟨fun v => ULift.up (e m ⟨φ.1 v, hφ ⟨v, rfl⟩⟩),
        continuous_uliftUp.comp ((e m).continuous.comp hc)⟩,
        Homeomorph.ulift.symm.isEmbedding.comp ((e m).isEmbedding.comp he)⟩
    have hj : j ≫ χ m = φ := by
      apply Subtype.ext
      apply ContinuousMap.ext
      intro v
      change ((e m).symm (e m ⟨φ.1 v, hφ ⟨v, rfl⟩⟩)).1 = φ.1 v
      rw [Homeomorph.symm_apply_apply]
    rw [← hj, hγ]
  -- an embedding through a point of the domain of a chart has the value of the chart
  have key2 : ∀ (m : M) (φ : Mfld.euclidean.{u} n ⟶ M) (v : Mfld.euclidean.{u} n),
      φ.1 v ∈ V m → γ φ = γ (χ m) := by
    intro m φ v hv
    obtain ⟨j, -, hj⟩ := Mfld.exists_hom_euclidean_range_subset n
      (O := φ.1 ⁻¹' (V m : Set M)) ((V m).2.preimage φ.1.continuous) hv
    rw [← hγ j φ]
    refine key m (j ≫ φ) ?_
    rintro _ ⟨w, rfl⟩
    exact hj ⟨w, rfl⟩
  have hval : ∀ (φ : Mfld.euclidean.{u} n ⟶ M) (v : Mfld.euclidean.{u} n),
      γ φ = γ (χ (φ.1 v)) := fun φ v => key2 (φ.1 v) φ v (hV _)
  have hloc : IsLocallyConstant fun m => γ (χ m) := by
    refine (IsLocallyConstant.iff_exists_open _).2 fun m => ⟨V m, (V m).2, hV m, fun m' hm' => ?_⟩
    have h1 : (χ m).1 (ULift.up (e m ⟨m', hm'⟩)) = m' := by
      change ((e m).symm (e m ⟨m', hm'⟩)).1 = m'
      rw [Homeomorph.symm_apply_apply]
    have h2 := hval (χ m) (ULift.up (e m ⟨m', hm'⟩))
    rw [h1] at h2
    exact h2.symm
  let _ : TopologicalSpace b := ⊥
  have : DiscreteTopology b := ⟨rfl⟩
  refine ⟨hloc.continuous.connectedComponentsLift, fun φ v => ?_, fun f hf => ?_⟩
  · exact (hloc.continuous.connectedComponentsLift_apply_coe _).trans (hval φ v).symm
  · funext c
    obtain ⟨m, rfl⟩ := ConnectedComponents.surjective_coe c
    have h1 : (χ m).1 (ULift.up (e m ⟨m, hV m⟩)) = m := by
      change ((e m).symm (e m ⟨m, hV m⟩)).1 = m
      rw [Homeomorph.symm_apply_apply]
    have h2 := hf (χ m) (ULift.up (e m ⟨m, hV m⟩))
    rw [h1] at h2
    exact h2.trans (hloc.continuous.connectedComponentsLift_apply_coe _).symm

/-- The map of connected components sends the edge of an embedding to the edge of the map of
the sets of components, viewed between one-member families. -/
theorem MfldOp.components_app_ofNerve_app_mk₁ {n : ℕ} {D M : Mfld.{0} n} (φ : D ⟶ M) :
    (MfldOp.components n).app (op ⦋1⦌)
        ((MfldOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ φ)) =
      (nerveMap TypeFam.single).app (op ⦋1⦌)
        (ComposableArrows.mk₁ ((Mfld.components n).map φ)) :=
  (MfldOp.components_app_ofNerve n _ _).trans
    ((CoherentNerve.mk₁_comp φ (Mfld.components n ⋙ TypeFam.single)).trans
      (nerveMap_app_mk₁ TypeFam.single ((Mfld.components n).map φ)).symm)

open IsFactorizationHomology LeftKanExtendedFromDisks in
/-- The map of connected components, with values in sets under disjoint union, is a left Kan
extension of its restriction to disks: the set of connected components of a finitary manifold
`M` is the colimit of the sets of connected components of the finite disjoint unions of
Euclidean spaces embedded in `M`. -/
theorem leftKanExtendedFromDisks_components (n : ℕ) :
    LeftKanExtendedFromDisks n TypeFam.proj (MfldOp.components n) := by
  refine ⟨MfldOp.components_comp_proj n, fun M => ?_⟩
  have hc : (diskCocone n M ≫ (underlying (MfldOp.proj n)).ι ≫ MfldOp.components n) ≫
      TypeFam.proj = SSet.const (NFin.pt 1) := by
    rw [Category.assoc, Category.assoc, MfldOp.components_comp_proj, fibre_ι_comp, comp_const]
  let h : (diskOver n M : SSet.{1}) ⊗ Δ[1] ⟶ (underlying TypeFam.proj : SSet.{1}) :=
    Subcomplex.lift _ (range_le_fibre _ _ _ hc)
  have he : h ≫ (underlying TypeFam.proj).ι =
      diskCocone n M ≫ (underlying (MfldOp.proj n)).ι ≫ MfldOp.components n :=
    Subcomplex.lift_ι _ _
  -- the cocone in the nerve of the category of types
  let h₀ : (diskOver n M : SSet.{1}) ⊗ Δ[1] ⟶ nerve Type := h ≫ TypeFam.underlyingIso.inv
  have hh : h = h₀ ≫ TypeFam.underlyingIso.hom := by
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let x₀ : (nerve Type) _⦋0⦌ := nerveEquiv.symm (ConnectedComponents M)
  have hx : (TypeFam.underlyingIso.hom.app _ x₀).1 =
      (MfldOp.components n).app _ (MfldOp.pt M) := (MfldOp.components_app_pt n M).symm
  refine ⟨h, TypeFam.underlyingIso.hom.app _ x₀, he, hx, ?_⟩
  rw [hh]
  refine IsColimitCocone.comp_iso TypeFam.underlyingIso ?_
  -- the values of the cocone
  have hval : ∀ {d : SimplexCategoryᵒᵖ} (y : ((diskOver n M : SSet.{1}) ⊗ Δ[1]).obj d)
      (w : (nerve Type).obj d),
      (MfldOp.components n).app d ((underlying (MfldOp.proj n)).ι.app d
        ((diskCocone n M).app d y)) = (nerveMap TypeFam.single).app d w → h₀.app d y = w :=
    fun {d} y w hy => TypeFam.underlyingIso_inv_app_eq _ _
      ((congrArg (fun ψ : (diskOver n M : SSet.{1}) ⊗ Δ[1] ⟶ nerve TypeFam => ψ.app d y)
        he).trans hy)
  have hleg : ∀ {D : Mfld.{0} n} (φ : D ⟶ M)
      (hD : MfldOp.pt D ∈ (DiskOp.{0} n).obj (op ⦋0⦌)),
      h₀.app _ (((diskOver n M : SSet.{1}).σ 0 (diskVertex φ hD), SSet.yonedaEquiv (𝟙 Δ[1])) :
        ((diskOver n M : SSet.{1}) ⊗ Δ[1]) _⦋1⦌) =
        ComposableArrows.mk₁ ((Mfld.components n).map φ) := fun φ hD => hval _ _ (by
      rw [diskCocone_app_diskVertex]
      exact MfldOp.components_app_ofNerve_app_mk₁ φ)
  have h1 : ι₁ ≫ diskCocone n M = SSet.const (mfldVertex n M) := by
    change ι₁ ≫ ((diskOver n M).ι ▷ Δ[1]) ≫ altSliceOver.cocone _ = _
    rw [ι₁_comp_assoc, altSliceOver.ι₁_cocone, comp_const]
  have h0 : ι₀ ≫ diskCocone n M = (diskOver n M).ι ≫ altSliceOver.forget _ := by
    change ι₀ ≫ ((diskOver n M).ι ▷ Δ[1]) ≫ altSliceOver.cocone _ = _
    rw [ι₀_comp_assoc, altSliceOver.ι₀_cocone]
  have hx₀ : ι₁ ≫ h₀ = SSet.const x₀ := by
    have h2 : ι₁ ≫ h = SSet.const x₀ ≫ TypeFam.underlyingIso.hom := by
      rw [← cancel_mono (underlying TypeFam.proj).ι, Category.assoc, he, ← Category.assoc, h1,
        const_comp, const_comp, const_comp]
      exact congrArg SSet.const hx.symm
    change ι₁ ≫ h ≫ TypeFam.underlyingIso.inv = _
    rw [← Category.assoc, h2, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  obtain ⟨a, α, ha, hα, -⟩ := exists_legs_of_cocone h₀ rfl x₀ hx₀
  obtain rfl : ConnectedComponents M = a := nerveEquiv.symm.injective ha
  refine (isColimitCocone_nerve_iff_of_legs h₀ rfl hx₀ hα).2 fun b β hβ => ?_
  -- the leg at the disk given by an embedding is the map of components
  have key1 : ∀ (D : Mfld.{0} n) (φ : D ⟶ M)
      (hD : MfldOp.pt D ∈ (DiskOp.{0} n).obj (op ⦋0⦌)),
      ∃ hT : nerveEquiv ((ι₀ ≫ h₀).app _ (diskVertex φ hD)) = ConnectedComponents D,
        ∀ x, α (diskVertex φ hD) x = (Mfld.components n).map φ (cast hT x) := by
    intro D φ hD
    obtain ⟨hA, hB, hx⟩ := cast_apply_of_mk₁_eq ((hα (diskVertex φ hD)).symm.trans (hleg φ hD))
    exact ⟨hA, fun x => hx x⟩
  choose hT hαT using key1
  -- the transition along the edge of a composable pair of embeddings
  have key2 : ∀ {D' D : Mfld.{0} n} (j : D' ⟶ D) (φ : D ⟶ M)
      (hD' : MfldOp.pt D' ∈ (DiskOp.{0} n).obj (op ⦋0⦌))
      (hD : MfldOp.pt D ∈ (DiskOp.{0} n).obj (op ⦋0⦌)) (c : ConnectedComponents D'),
      β (diskVertex (j ≫ φ) hD') (cast (hT D' (j ≫ φ) hD').symm c) =
        β (diskVertex φ hD) (cast (hT D φ hD).symm ((Mfld.components n).map j c)) := by
    intro D' D j φ hD' hD c
    obtain ⟨E, hE⟩ := exists_edge_diskVertex j φ hD' hD
    have h2 : (ι₀ ≫ h₀).app _ E.edge = ComposableArrows.mk₁ ((Mfld.components n).map j) := by
      refine hval _ _ ?_
      have h3 : (diskCocone n M).app _ (ι₀.app _ E.edge) =
          (MfldOp.ofNerveUnderlying n).app (op ⦋1⦌) (ComposableArrows.mk₁ j) :=
        (congrArg (fun ψ : (diskOver n M : SSet.{1}) ⟶ _ => ψ.app _ E.edge) h0).trans hE
      exact (congrArg (fun z => (MfldOp.components n).app _
        ((underlying (MfldOp.proj n)).ι.app _ z)) h3).trans
          (MfldOp.components_app_ofNerve_app_mk₁ j)
    obtain ⟨hA, hB, hx⟩ := cast_apply_of_mk₁_eq ((mk₁_homEquiv_map (ι₀ ≫ h₀) E).trans h2)
    have h4 := congrArg (fun ψ => ψ (cast (hT D' (j ≫ φ) hD').symm c)) (hβ E)
    have h5 : nerve.homEquiv (E.map (ι₀ ≫ h₀)) (cast (hT D' (j ≫ φ) hD').symm c) =
        cast (hT D φ hD).symm ((Mfld.components n).map j c) := by
      have h6 : cast hB (nerve.homEquiv (E.map (ι₀ ≫ h₀))
          (cast (hT D' (j ≫ φ) hD').symm c)) = (Mfld.components n).map j c :=
        (hx (cast (hT D' (j ≫ φ) hD').symm c)).trans
          (congrArg (fun z => (Mfld.components n).map j z) (cast_cast_self hA _ c))
      exact (cast_cast_self (hT D φ hD).symm hB _).symm.trans
        (congrArg (cast (hT D φ hD).symm) h6)
    rw [← h5]
    exact h4.symm
  have hE : MfldOp.pt (Mfld.euclidean.{0} n) ∈ (DiskOp.{0} n).obj (op ⦋0⦌) :=
    pt_euclidean_mem_diskOp
  -- the value at a chart
  let γ : (Mfld.euclidean.{0} n ⟶ M) → b := fun φ =>
    β (diskVertex φ hE) (cast (hT _ φ hE).symm (ConnectedComponents.mk (ULift.up 0)))
  have hγ : ∀ (j : Mfld.euclidean.{0} n ⟶ Mfld.euclidean n) (φ : Mfld.euclidean n ⟶ M),
      γ (j ≫ φ) = γ φ := by
    intro j φ
    refine (key2 j φ hE hE _).trans ?_
    have e3 : (Mfld.components n).map j (ConnectedComponents.mk (ULift.up 0)) =
        ConnectedComponents.mk (ULift.up 0) := Mfld.connectedComponents_mk_euclidean n _ _
    exact congrArg (fun z => β (diskVertex φ hE) (cast (hT _ φ hE).symm z)) e3
  obtain ⟨f, hf, -⟩ := Mfld.existsUnique_connectedComponents_desc M γ hγ
  have hfα : ∀ k, α k ≫ ↾f = β k := by
    intro k
    obtain ⟨D, φ, hD, rfl⟩ := exists_eq_diskVertex k
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    obtain ⟨d, hd⟩ := ConnectedComponents.surjective_coe (cast (hT D φ hD) x)
    obtain ⟨j, v, rfl⟩ := Mfld.exists_hom_euclidean_apply_eq D d
    have e1 : f (α (diskVertex φ hD) x) = γ (j ≫ φ) :=
      (congrArg f ((hαT D φ hD x).trans
        (congrArg (fun z => (Mfld.components n).map φ z) hd.symm))).trans (hf (j ≫ φ) v)
    have e3 : (Mfld.components n).map j (ConnectedComponents.mk (ULift.up 0)) =
        cast (hT D φ hD) x :=
      (congrArg (fun z => (Mfld.components n).map j z)
        (Mfld.connectedComponents_mk_euclidean n (ULift.up 0) v)).trans hd
    have e2 : γ (j ≫ φ) = β (diskVertex φ hD) x :=
      (key2 j φ hE hD _).trans (congrArg (fun z => β (diskVertex φ hD) z)
        ((congrArg (cast (hT D φ hD).symm) e3).trans
          (cast_cast_self (hT D φ hD).symm (hT D φ hD) x)))
    exact e1.trans e2
  refine ⟨↾f, hfα, fun f' hf' => ?_⟩
  refine ConcreteCategory.hom_ext _ _ fun c => ?_
  obtain ⟨m, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨φ, v, rfl⟩ := Mfld.exists_hom_euclidean_apply_eq M m
  have e : α (diskVertex φ hE) (cast (hT _ φ hE).symm (ConnectedComponents.mk v)) =
      ConnectedComponents.mk (φ.1 v) :=
    (hαT _ φ hE _).trans (congrArg (fun z => (Mfld.components n).map φ z)
      (cast_cast_self (hT _ φ hE) (hT _ φ hE).symm (ConnectedComponents.mk v)))
  rw [← e]
  exact (congrArg (fun ψ => ψ (cast (hT _ φ hE).symm (ConnectedComponents.mk v)))
    (hf' (diskVertex φ hE))).trans
      (congrArg (fun ψ => ψ (cast (hT _ φ hE).symm (ConnectedComponents.mk v)))
        (hfα (diskVertex φ hE))).symm

end FactorizationHomology
