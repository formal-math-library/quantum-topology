/-
Finiteness and additivity of the intersection forms of parts of a bounding manifold.
-/
import Canon.Lemmas.BordismPresentation.Signature.Unique
import Canon.Lemmas.Duality.RelativeRationalClasses
import Canon.Lemmas.Inertia.Pi
import Canon.Lemmas.Manifold.CompactHomologyFinite
import Canon.Lemmas.Manifold.SignatureComponents

/-!
# Finiteness and additivity over disjoint parts

The cohomology of a bounding manifold relative to its boundary has finite dimension, and the
signature of the union of two disjoint open and closed parts is the sum of their signatures.

## Main results

* `BordismB.Bounding.finiteDimensional_relativeCohomology_boundary`.
* `BordismB.Bounding.isSignature_add`.
-/

open Set Function Module TopologicalSpace AlgebraicTopology
open scoped Manifold ContDiff Topology

noncomputable section

namespace BordismB.Bounding

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {o : Manifold.Orientation I P} (W : Bounding I P o)

/-- A space homeomorphic to a manifold is a manifold. -/
private theorem exists_isManifold_of_homeomorph {Y : Type} [TopologicalSpace Y] (e : P ≃ₜ Y) :
    ∃ _ : ChartedSpace H Y, IsManifold I ∞ Y := by
  let C : ChartedSpace H Y :=
    { atlas := (fun c => e.symm.transOpenPartialHomeomorph c) '' atlas H P
      chartAt := fun y => e.symm.transOpenPartialHomeomorph (chartAt H (e.symm y))
      mem_chart_source := fun y => mem_chart_source H (e.symm y)
      chart_mem_atlas := fun y => ⟨_, chart_mem_atlas H (e.symm y), rfl⟩ }
  refine ⟨C, { compatible := ?_ }⟩
  rintro _ _ ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
  refine (contDiffGroupoid ∞ I).mem_of_eqOnSource
    ((contDiffGroupoid ∞ I).compatible hc hc') ?_
  have h : (fun x => e.symm (e (c.symm x))) = fun x => c.symm x :=
    funext fun x => e.symm_apply_apply (c.symm x)
  have hs := congrArg (fun g : H → P => c.target ∩ g ⁻¹' c'.source) h
  have hx : ∀ x, c' (e.symm (e (c.symm x))) = c' (c.symm x) := fun x => by
    rw [e.symm_apply_apply]
  exact ⟨hs, fun x _ => hx x⟩

/-- The real cohomology of a bounding manifold relative to its boundary has finite dimension in
positive degrees. -/
theorem finiteDimensional_relativeCohomology_boundary (m : ℕ) :
    FiniteDimensional ℝ
      (relativeCohomology ℝ W.carrier ℝ (((𝓡∂ 1).prod I).boundary W.carrier) (m + 1)) := by
  have := W.compactSpace_boundary
  have hemb := W.isOpenEmbedding_collar.isEmbedding.comp
    (isEmbedding_prodMkRight (X := EuclideanHalfSpace 1) (Y := P) (Manifold.halfLineMk 0))
  have hr : range (fun x : P => W.collar (Manifold.halfLineMk 0, x)) =
      ((𝓡∂ 1).prod I).boundary W.carrier := by
    ext w
    constructor
    · rintro ⟨x, rfl⟩
      exact (W.collar_mem_boundary_iff _ _).2 (Manifold.halfLineCoord_mk_of_nonneg le_rfl)
    · intro hw
      rw [W.boundary_eq] at hw
      obtain ⟨⟨t, x⟩, ht, rfl⟩ := hw
      exact ⟨x, by rw [show t = Manifold.halfLineMk 0 from
        (Manifold.halfLineMk_coord t).symm.trans (congrArg _ ht)]⟩
  let e : P ≃ₜ ((𝓡∂ 1).prod I).boundary W.carrier :=
    hemb.toHomeomorph.trans (Homeomorph.setCongr hr)
  obtain ⟨NW, hW⟩ := exists_isHomologyFinite_of_compactSpace ((𝓡∂ 1).prod I) W.carrier
  have : CompactSpace (((𝓡∂ 1).prod I).boundary W.carrier) := e.compactSpace
  obtain ⟨_, _⟩ := exists_isManifold_of_homeomorph (I := I) e
  obtain ⟨NP, hP⟩ := exists_isHomologyFinite_of_compactSpace I
    (((𝓡∂ 1).prod I).boundary W.carrier)
  obtain ⟨G, hfg, hG, hgen⟩ := exists_fg_relativeCycles (m := m) hW hP
  exact finiteDimensional_relativeCohomology_real hfg hG hgen

/-- **The signature is additive over disjoint parts.** -/
theorem isSignature_add {U V T : Opens W.carrier} (hU : IsClosed (U : Set W.carrier))
    (hV : IsClosed (V : Set W.carrier)) (hd : Disjoint (U : Set W.carrier) V)
    (hT : (T : Set W.carrier) = (U : Set W.carrier) ∪ V) {s t : ℤ}
    (hs : Manifold.IsSignature 1 (W.orientation.restrictOpens U) s)
    (ht : Manifold.IsSignature 1 (W.orientation.restrictOpens V) t) :
    Manifold.IsSignature 1 (W.orientation.restrictOpens T) (s + t) := by
  classical
  have hTc : IsClosed (T : Set W.carrier) := hT ▸ hU.union hV
  let Ui : Fin 2 → Opens W.carrier := ![U, V]
  let si : Fin 2 → ℤ := ![s, t]
  have hUi : ∀ i, IsClosed (Ui i : Set W.carrier) ∧ (Ui i : Set W.carrier) ⊆ T ∧
      Manifold.IsSignature 1 (W.orientation.restrictOpens (Ui i)) (si i) :=
    Fin.forall_fin_two.2 ⟨⟨hU, hT ▸ subset_union_left, hs⟩, ⟨hV, hT ▸ subset_union_right, ht⟩⟩
  have hdisj : Pairwise fun i j => Disjoint (Ui i : Set W.carrier) (Ui j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | exact hd | exact hd.symm
  have hcov : ∀ x : T, ∃ i, x.1 ∈ Ui i := fun x => by
    rcases hT.le x.2 with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  choose z Q hz hQ hsi using fun i =>
    Manifold.isSignature_iff_exists_sigPos_sub_sigNeg.1 (hUi i).2.2
  let f : ∀ i, C(Ui i, T) := fun i =>
    ⟨fun x => ⟨x.1, (hUi i).2.1 x.2⟩, Continuous.subtype_mk continuous_subtype_val _⟩
  have hf : ∀ i, Topology.IsEmbedding (f i) := fun i =>
    Topology.IsEmbedding.of_comp (f i).continuous continuous_subtype_val .subtypeVal
  have hrange : ∀ i, range (f i) = Subtype.val ⁻¹' (Ui i : Set W.carrier) := fun i => by
    ext x
    exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x.1, hx⟩, rfl⟩⟩
  have hfcl : ∀ i, IsClopen (range (f i)) := fun i => by
    rw [hrange]
    exact IsClopen.preimage ⟨(hUi i).1, (Ui i).2⟩ continuous_subtype_val
  have hb : ∀ (i : Fin 2) (x : Ui i), f i x ∈ ((𝓡∂ 1).prod I).boundary T ↔
      x ∈ ((𝓡∂ 1).prod I).boundary (Ui i) := fun i x => by
    rw [ModelWithCorners.boundary_open, ModelWithCorners.boundary_open]
    rfl
  have hd' : Pairwise fun i j => Disjoint (range (f i)) (range (f j)) := fun i j hij => by
    simp only [hrange]
    exact (hdisj hij).preimage _
  set zT : singularChain T (2 * 1 + 2 * 1) := ∑ i, singularChainPush _ (f i) (z i) with hzT
  have hzF : Manifold.IsFundamentalCycle (W.orientation.restrictOpens T) zT := by
    refine ⟨(hz 0).1, ?_, fun x hx => ?_⟩
    · rw [hzT, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [singularChainBoundary_singularChainPush]
      exact singularChainPush_mem_singularChainsIn _ _ (fun y hy => (hb i y).2 hy) (hz i).2.1
    · obtain ⟨i, hi⟩ := hcov x
      have hxi : ((𝓡∂ 1).prod I).IsInteriorPoint (⟨x.1, hi⟩ : Ui i) :=
        ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2
          (ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.1 hx)
      have hfd : MDifferentiableAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) (f i) ⟨x.1, hi⟩ :=
        (Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt
          (Manifold.isLocalDiffeomorph_subtype_val T _)
          (Manifold.isLocalDiffeomorph_subtype_val (Ui i) _)
          (f i).continuous.continuousAt).mdifferentiableAt (n := ∞) (by simp)
      have hpush := Manifold.IsLocalCycleAt.push (o' := W.orientation.restrictOpens T) (hz i).1
        (f i) hxi hx hfd
        (Manifold.Orientation.PreservesAt.of_comp_left
          (W.orientation.restrictOpens_preserves T _) (W.orientation.restrictOpens_preserves _ _)
          ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero _) hfd)
        (fun y h => (hf i).injective h) ((hz i).2.2 _ hxi)
      refine hpush.of_homologousRel ⟨0, ∑ j ∈ Finset.univ.erase i, singularChainPush _ (f j) (z j),
        Submodule.sum_mem _ fun j hj => singularChainPush_mem_singularChainsIn_of_forall _ (f j)
          (T := {x}ᶜ) (fun y (hy : f j y = x) => disjoint_left.1
            (hdisj (Finset.ne_of_mem_erase hj)) y.2 (congrArg Subtype.val hy ▸ hi)) (z j), ?_⟩
      rw [map_zero, hzT, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      abel
  obtain ⟨QT, hQT⟩ := Manifold.IntersectionForm.exists_quadraticForm_of_boundary_mem
    (S := ((𝓡∂ 1).prod I).boundary T) (m := 2 * 1) hzF.2.1
  refine Manifold.isSignature_iff_exists_sigPos_sub_sigNeg.2 ⟨zT, QT, hzF, hQT, ?_⟩
  have : FiniteDimensional ℝ
      (relativeCohomology ℝ T ℝ (((𝓡∂ 1).prod I).boundary T) (2 * 1)) :=
    (W.restrict T hTc).finiteDimensional_relativeCohomology_boundary 1
  have : ∀ i, FiniteDimensional ℝ
      (relativeCohomology ℝ (Ui i) ℝ (((𝓡∂ 1).prod I).boundary (Ui i)) (2 * 1)) := fun i =>
    (W.restrict (Ui i) (hUi i).1).finiteDimensional_relativeCohomology_boundary 1
  have hmaps : ∀ i, MapsTo (f i) (((𝓡∂ 1).prod I).boundary (Ui i))
      (((𝓡∂ 1).prod I).boundary T) := fun i y hy => (hb i y).2 hy
  have key := QuadraticForm.sigPos_sub_sigNeg_eq_sum (Q := Q) (q := QT)
    (p := Submodule.mkQ _)
    (r := fun i => (Submodule.mkQ _).comp (relativeCocycleMap ℝ ℝ (2 * 1) (f i) (hmaps i)))
    (Submodule.mkQ_surjective _) (fun a => ?_) fun φ => ?_
  · rw [key, ← Finset.sum_congr rfl fun i _ => hsi i, Fin.sum_univ_two]
    rfl
  · choose φ hφ using fun i => Submodule.Quotient.mk_surjective _ (a i)
    obtain ⟨ψ, hψ⟩ := Manifold.exists_forall_relativeCocycleMap_eq f hf hfcl hd' hmaps
      (fun i y hy => (hb i y).1 hy) φ
    exact ⟨ψ, funext fun j => (congrArg Submodule.Quotient.mk (hψ j)).trans (hφ j)⟩
  · rw [Submodule.mkQ_apply, hQT, hzT, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine (linearCombination_singularCochainMap_eq (R := ℝ) _ (f i) _ (z i)).symm.trans ?_
    rw [singularCochainMap_cochainCup]
    exact (hQ i (relativeCocycleMap ℝ ℝ (2 * 1) (f i) (hmaps i) φ)).symm

end BordismB.Bounding
