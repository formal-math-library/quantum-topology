/-
Finite families of topological charts smoothed by one isotopy.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.IsotopicRegular
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Model
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain
import Canon.Lemmas.Bordism.FlatTorusCircleProduct

/-!
# Families of charts

Finitely many injective continuous maps of open sets of space into the interior of a smooth
three-manifold, smooth relative to each other, make the union of their images a smooth manifold
homeomorphic to an open part of the given one.  Smoothing this homeomorphism by one isotopy makes
all of them local diffeomorphisms along given compact sets, keeping in place a closed set where
they already are.

Route: Hamilton's smoothing of homeomorphisms of three-manifolds by isotopies
(`Canon.Smoothing.exists_isIsotopicToIdRel_regular`).

## Main results

* `DefectTQFT.exists_regular_family`.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- **A family of charts smoothed.**  The charts `φ i` on the open sets `D i` differ by local
diffeomorphisms of space where they meet; `K` is closed in the union of their images and they are
regular over it.  A compactly supported isotopy that fixes `K` makes them regular along the
compact sets `C i` as well. -/
theorem exists_regular_family {ι : Type} [Finite ι] (φ : ι → (ℝ × ℝ × ℝ) → M)
    (D : ι → Set (ℝ × ℝ × ℝ))
    (hD : ∀ i, IsOpen (D i)) (hφ : ∀ i, ContinuousOn (φ i) (D i))
    (hinj : ∀ i, InjOn (φ i) (D i)) (hint : ∀ i, MapsTo (φ i) (D i) ((𝓡∂ 3).interior M))
    (hcomp : ∀ i j, ∀ p ∈ D i, ∀ q ∈ D j, φ i p = φ j q → ∃ g : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ),
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ g p ∧ g p = q ∧ φ i =ᶠ[𝓝 p] φ j ∘ g)
    (C : ι → Set (ℝ × ℝ × ℝ)) (hC : ∀ i, IsCompact (C i)) (hCD : ∀ i, C i ⊆ D i) {K : Set M}
    (hK : closure K ∩ ⋃ i, φ i '' D i ⊆ K) (hKD : K ⊆ ⋃ i, φ i '' D i)
    (hKreg : ∀ i, ∀ p ∈ D i, φ i p ∈ K →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ∞ (φ i) p) :
    ∃ (T : M ≃ₜ M) (S : Set M), IsCompact S ∧ S ⊆ ⋃ i, φ i '' D i ∧
      Canon.IsIsotopicToIdRel (Sᶜ ∪ K) T ∧ ∀ i, ∀ p ∈ D i, p ∈ C i ∨ φ i p ∈ K →
        IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ∞ (T ∘ φ i) p := by
  classical
  rcases (⋃ i, φ i '' D i).eq_empty_or_nonempty with hne | ⟨x₀, hx₀⟩
  · exact ⟨Homeomorph.refl M, ∅, isCompact_empty, empty_subset _,
      Canon.isIsotopicToIdRel_refl _, fun i p hp _ =>
        (hne ▸ mem_iUnion.2 ⟨i, p, hp, rfl⟩ : φ i p ∈ (∅ : Set M)).elim⟩
  obtain ⟨Y, _, _, _, _, ιY, hιd, hι, hιr⟩ := Canon.exists_interiorManifold_of_equiv (𝓡∂ 3) M
    (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
  obtain ⟨i₀, p₀, hp₀, -⟩ := mem_iUnion.1 hx₀
  have hY : Nonempty Y := by
    obtain ⟨y, -⟩ : φ i₀ p₀ ∈ range ιY := hιr ▸ hint i₀ hp₀
    exact ⟨y⟩
  -- the charts in the interior
  let L : (EuclideanSpace ℝ (Fin 3)) ≃L[ℝ] (ℝ × ℝ × ℝ) := ContinuousLinearEquiv.ofFinrankEq
    (by simp [Module.finrank_prod])
  set ψ : ι → (EuclideanSpace ℝ (Fin 3)) → Y := fun i v => invFun ιY (φ i (L v)) with hψ
  set D' : ι → Set (EuclideanSpace ℝ (Fin 3)) := fun i => L ⁻¹' D i
  have hψι : ∀ i, ∀ v ∈ D' i, ιY (ψ i v) = φ i (L v) := fun i v hv =>
    invFun_eq (mem_range.1 (hιr ▸ hint i hv : φ i (L v) ∈ range ιY))
  have hψc : ∀ i, ContinuousOn (ψ i) (D' i) := fun i =>
    hι.isInducing.continuousOn_iff.2
      (((hφ i).comp L.continuous.continuousOn fun v hv => hv).congr (hψι i))
  have hψinj : ∀ i, InjOn (ψ i) (D' i) := fun i v hv w hw h => L.injective
    (hinj i hv hw ((hψι i v hv).symm.trans ((congrArg ιY h).trans (hψι i w hw))))
  have hD' : ∀ i, IsOpen (D' i) := fun i => (hD i).preimage L.continuous
  have hopen : ∀ i U, IsOpen U → U ⊆ D' i → IsOpen (ψ i '' U) := fun i U hU hUD =>
    Canon.isOpen_image_of_injOn_of_chartedSpace finrank_euclideanSpace_fin hU ((hψc i).mono hUD)
      ((hψinj i).mono hUD)
  let O : TopologicalSpace.Opens Y :=
    ⟨⋃ i, ψ i '' D' i, isOpen_iUnion fun i => hopen i _ (hD' i) subset_rfl⟩
  have hιO : ∀ z : O, IsLocalDiffeomorphAt (𝓡 3) (𝓡∂ 3) ∞ (fun z : O => ιY z) z := fun z =>
    (O.isLocalDiffeomorph_val (I := 𝓡 3) (n := ∞) z).comp (K := 𝓡∂ 3) (P := M) (hιd z.1)
  set Oset : Set Y := ⋃ i, ψ i '' D' i
  have hX0 : ψ i₀ (L.symm p₀) ∈ Oset := mem_iUnion.2 ⟨i₀, L.symm p₀, by simpa [D'] using hp₀, rfl⟩
  let X : Type := ULift.{0} Oset
  have hX : Nonempty X := ⟨⟨⟨_, hX0⟩⟩⟩
  set χ : ι → (EuclideanSpace ℝ (Fin 3)) → X := fun i v =>
    ⟨if h : v ∈ D' i then ⟨ψ i v, mem_iUnion.2 ⟨i, v, h, rfl⟩⟩ else ⟨_, hX0⟩⟩ with hχ
  have hval : IsOpenEmbedding fun x : X => x.down.1 :=
    O.2.isOpenEmbedding_subtypeVal.comp Homeomorph.ulift.isOpenEmbedding
  have hXext : ∀ {x y : X}, x.down.1 = y.down.1 → x = y := fun {x y} h => hval.injective h
  have hχv : ∀ i, ∀ v ∈ D' i, (χ i v).down.1 = ψ i v := fun i v hv => by simp [hχ, hv]
  have hχc : ∀ i, ContinuousOn (χ i) (D' i) := fun i =>
    hval.isInducing.continuousOn_iff.2 ((hψc i).congr (hχv i))
  have hχinj : ∀ i, InjOn (χ i) (D' i) := fun i v hv w hw h =>
    hψinj i hv hw ((hχv i v hv).symm.trans
      ((congrArg (fun x : X => x.down.1) h).trans (hχv i w hw)))
  have hχo : ∀ i, IsOpenMap ((D' i).domRestrict ((hχinj i).toPartialEquiv)) := fun i U hU => by
    rw [hval.isInducing.isOpen_iff]
    refine ⟨ψ i '' (Subtype.val '' U),
      hopen i _ ((hD' i).isOpenMap_subtype_val U hU) (Subtype.coe_image_subset _ U), ?_⟩
    ext x
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, h⟩
      exact ⟨v, hv, hXext ((hχv i v v.2).trans h)⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v, ⟨v, hv, rfl⟩, (hχv i v v.2).symm⟩
  let e : ι → OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) X := fun i =>
    OpenPartialHomeomorph.ofContinuousOpenRestrict ((hχinj i).toPartialEquiv) (hχc i) (hχo i)
      (hD' i)
  have hesrc : ∀ i, (e i).source = D' i := fun i => rfl
  have hecoe : ∀ i v, e i v = χ i v := fun i v => rfl
  have hcov : ∀ x : X, ∃ i, x ∈ (e i).target := fun x => by
    obtain ⟨i, v, hv, h⟩ := mem_iUnion.1 x.down.2
    refine ⟨i, ?_⟩
    rw [show x = e i v from hXext (h.symm.trans (hχv i v hv).symm)]
    exact (e i).map_source hv
  choose idx hidx using hcov
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) X :=
    { atlas := range fun i => (e i).symm
      chartAt := fun x => (e (idx x)).symm
      mem_chart_source := hidx
      chart_mem_atlas := fun x => ⟨_, rfl⟩ }
  -- the transitions
  have htrans : ∀ i j v, v ∈ D' i → e i v ∈ (e j).target →
      ∃ g : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ), IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
          g (L v) ∧
        ∀ᶠ w in 𝓝 v, (e j).symm (e i w) = L.symm (g (L w)) := fun i j v hv hvj => by
    have hq := (e j).map_target hvj
    set q := (e j).symm (e i v)
    have heq : φ i (L v) = φ j (L q) := by
      rw [← hψι i v hv, ← hψι j q hq, ← hχv i v hv, ← hχv j q hq]
      exact congrArg (fun x : X => ιY x.down.1) ((e j).right_inv hvj).symm
    obtain ⟨g, hg, hgq, hgev⟩ := hcomp i j (L v) hv (L q) hq heq
    refine ⟨g, hg, ?_⟩
    have hgc : ContinuousAt g (L v) := hg.contMDiffAt.continuousAt
    filter_upwards [(hD' i).mem_nhds hv, L.continuous.continuousAt.eventually hgev,
      L.continuous.continuousAt.eventually
        (hgc.preimage_mem_nhds (hgq.symm ▸ (hD j).mem_nhds hq))] with w hw he hgw
    have hgw' : L.symm (g (L w)) ∈ D' j := by simpa [D'] using hgw
    have : e i w = e j (L.symm (g (L w))) := hXext (hι.injective (by
      rw [hecoe, hecoe, hχv i w hw, hχv j _ hgw', hψι i w hw, hψι j _ hgw']
      simpa using he))
    rw [this]
    exact (e j).left_inv hgw'
  have : IsManifold (𝓡 3) ∞ X := by
    refine isManifold_of_contDiffOn (𝓡 3) ∞ _ ?_
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    intro v hv
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, preimage_id, range_id,
      inter_univ] at hv ⊢
    obtain ⟨g, hg, hev⟩ := htrans i j v hv.1 hv.2
    refine (((L.symm.contDiff.contDiffAt.comp (L v) hg.contMDiffAt.contDiffAt).comp v
      L.contDiff.contDiffAt).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hev] with w hw
    simpa using hw
  have hχd : ∀ i, ∀ v ∈ D' i, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (χ i) v := fun i v hv => by
    have hmem : (e i).symm ∈ IsManifold.maximalAtlas (𝓡 3) ∞ X :=
      IsManifold.subset_maximalAtlas ⟨i, rfl⟩
    exact ⟨{ toPartialEquiv := (e i).toPartialEquiv
             open_source := (e i).open_source
             open_target := (e i).open_target
             contMDiffOn_toFun := contMDiffOn_symm_of_mem_maximalAtlas hmem
             contMDiffOn_invFun := contMDiffOn_of_mem_maximalAtlas hmem }, hv, fun w _ => rfl⟩
  -- the homeomorphism with the open part of the interior
  let f : X ≃ₜ O := Homeomorph.ulift
  let ιX : X → M := fun x => ιY x.down.1
  have hιX : IsOpenEmbedding ιX := hι.comp hval
  have hLd : ∀ v : EuclideanSpace ℝ (Fin 3), IsLocalDiffeomorphAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ L v :=
      fun v =>
    L.toDiffeomorph.isLocalDiffeomorph v
  set K' : Set X := ιX ⁻¹' K
  have hK'c : IsClosed K' := isClosed_of_closure_subset fun x hx => hK
    ⟨hιX.continuous.closure_preimage_subset K hx, by
      obtain ⟨i, v, hv, h⟩ := mem_iUnion.1 x.down.2
      exact mem_iUnion.2 ⟨i, L v, hv, ((congrArg ιY h).symm.trans (hψι i v hv)).symm⟩⟩
  have hιχ : ∀ i, ∀ v ∈ D' i, ιX (χ i v) = φ i (L v) := fun i v hv => by
    show ιY (χ i v).down.1 = _
    rw [hχv i v hv, hψι i v hv]
  have hKr : K' ⊆ Canon.Smoothing.regularSet f := fun x hx => by
    obtain ⟨i, v, hv, h⟩ := mem_iUnion.1 x.down.2
    have hxe : χ i v = x := hXext ((hχv i v hv).trans h)
    rw [← hxe] at hx ⊢
    refine (hχd i v hv).of_comp_right ((hιO _).of_comp
      (f.continuous.continuousAt.comp (hχd i v hv).contMDiffAt.continuousAt) ?_)
    refine ((hLd v).comp (K := 𝓡∂ 3) (P := M)
      (hKreg i (L v) hv (hιχ i v hv ▸ hx))).congr_of_eventuallyEq ?_
    filter_upwards [(hD' i).mem_nhds hv] with w hw
    exact hιχ i w hw
  set C' : Set X := ⋃ i, χ i '' (L ⁻¹' C i)
  have hC' : IsCompact C' := isCompact_iUnion fun i => (L.toHomeomorph.isCompact_preimage.2
    (hC i)).image_of_continuousOn ((hχc i).mono fun v hv => hCD i hv)
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) X
  obtain ⟨U, hU, hCU, hUc⟩ := exists_isOpen_superset_and_isCompact_closure hC'
  obtain ⟨Φ, hΦ, -, hΦr⟩ :=
    Canon.Smoothing.exists_isIsotopicToIdRel_regular f hC' hK'c hKr hU hCU
  obtain ⟨T, hT, hTj, -⟩ := hΦ.exists_extend hιX hUc fun x hx =>
    Or.inl fun h => hx (subset_closure h)
  have hsub : ιX '' closure U ⊆ ⋃ i, φ i '' D i := by
    rintro _ ⟨x, -, rfl⟩
    obtain ⟨i, v, hv, h⟩ := mem_iUnion.1 x.down.2
    exact mem_iUnion.2 ⟨i, L v, hv, ((congrArg ιY h).symm.trans (hψι i v hv)).symm⟩
  refine ⟨T, ιX '' closure U, hUc.image hιX.continuous, hsub, hT.mono
    (union_subset_union_right _ fun y hy => ?_), fun i p hp hpc => ?_⟩
  · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 (hKD hy)
    have hv : L.symm p ∈ D' i := by simpa [D'] using hp
    have : ιX (χ i (L.symm p)) = φ i p := by rw [hιχ i _ hv, L.apply_symm_apply]
    exact ⟨_, Or.inr (show χ i (L.symm p) ∈ K' from
      (show ιX (χ i (L.symm p)) ∈ K by rw [this]; exact hy)), this⟩
  · set v := L.symm p with hvp
    have hv : v ∈ D' i := by simpa [D', hvp] using hp
    have hreg : χ i v ∈ Canon.Smoothing.regularSet (Φ.trans f) := hΦr (by
      rcases hpc with h | h
      · exact Or.inl (mem_iUnion.2 ⟨i, v, by simpa [hvp] using h, rfl⟩)
      · exact Or.inr (by
          show ιX (χ i v) ∈ K
          rwa [hιχ i v hv, hvp, L.apply_symm_apply]))
    refine (((L.symm.toDiffeomorph.isLocalDiffeomorph p).comp (K := 𝓡 3) (P := X)
      (hχd i v hv)).comp (K := 𝓡∂ 3) (P := M)
      (hreg.comp (K := 𝓡∂ 3) (P := M) (hιO _))).congr_of_eventuallyEq ?_
    filter_upwards [(hD i).mem_nhds hp] with w hw
    have hw' : L.symm w ∈ D' i := by simpa [D'] using hw
    have := hιχ i _ hw'
    rw [L.apply_symm_apply] at this
    rw [Function.comp_apply, ← this, hTj]
    rfl

end DefectTQFT
