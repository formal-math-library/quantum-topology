/-
Curves which cobound an annulus in the interior of a surface.
-/
import Canon.Lemmas.BordismPresentation.Markings.Lego.BoundaryParallel
import Canon.Lemmas.BordismPresentation.Markings.Proofs.ParallelRegion

/-!
# Curves which cobound an annulus

Two curves in the interior of a surface with boundary which cobound an annulus are levels of an open
cylinder in the interior, since both have collars.

## Main result

* `AdditionalLemmas.Lego.isParallelIn_of_coboundAnnulus`
-/

open scoped Manifold ContDiff Topology
open Set Function Metric Topology Surface BordismPresentation BordismPresentation.Markings

noncomputable section

namespace AdditionalLemmas.Lego

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

omit [IsManifold I ∞ S] in
/-- An annulus between a curve in the interior and another curve meets the boundary at most in the
latter. -/
theorem eq_one_of_mem_boundary [T2Space S] (hE : Module.finrank ℝ E = 2)
    {f : Circle × unitInterval → S} (hf : IsEmbedding f)
    (hc : Disjoint (f '' {p | p.2 = 0}) (I.boundary S)) {p : Circle × unitInterval}
    (hp : f p ∈ I.boundary S) : p.2 = 1 := by
  obtain ⟨-, hub⟩ := isOpen_cylinder_image (I := I) (f := f ∘ Prod.map id unitInterval.sigmoid)
    hE isOpen_univ
    (hf.continuous.comp (continuous_id.prodMap unitInterval.continuous_sigmoid)).continuousOn
    (hf.injective.comp (injective_id.prodMap unitInterval.sigmoid_injective)).injOn
  rw [image_univ, range_comp, range_prodMap, range_id, unitInterval.range_sigmoid] at hub
  by_contra h1
  rcases eq_or_ne p.2 0 with h0 | h0
  · exact disjoint_left.1 hc ⟨p, h0, rfl⟩ hp
  · exact hub ⟨p, ⟨mem_univ _, unitInterval.pos_iff_ne_zero.2 h0,
      unitInterval.lt_one_iff_ne_one.2 h1⟩, rfl⟩ hp

omit [FiniteDimensional ℝ E] in
/-- Disjoint curves in the interior of a surface have disjoint collars there. -/
theorem exists_interior_collars [T2Space S] (X : ESurface I S) {ι : Type*} [Finite ι]
    {γ : ι → Circle → S} (hγ : ∀ i, Continuous (γ i)) (hi : ∀ i, Injective (γ i))
    (hd : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)))
    (hb : ∀ i z, γ i z ∉ I.boundary S) :
    ∃ κ : ι → Circle × ℝ → S, (∀ i, IsOpenEmbedding (κ i)) ∧
      (Pairwise fun i j => Disjoint (range (κ i)) (range (κ j))) ∧ (∀ i z, κ i (z, 0) = γ i z) ∧
        ∀ i p, κ i p ∉ I.boundary S := by
  have hbd : IsClosed (I.boundary S) :=
    ModelWithCorners.isClosed_boundary (I := I) (M := S) (n := ∞) (by simp)
  let O : TopologicalSpace.Opens S := ⟨(I.boundary S)ᶜ, hbd.isOpen_compl⟩
  obtain ⟨κ, hκ, hκd, hκ0⟩ := exists_collars (Y := O) (X.orientation.restrictOpens O)
    X.finrank_eq_two
    (fun y => by
      obtain ⟨c, hc⟩ := (isPlanarAt_iff_of_isOpenEmbedding O.isOpen.isOpenEmbedding_subtypeVal).1
        (isPlanarAt_of_isInteriorPoint I X.finrank_eq_two
          ((I.isInteriorPoint_or_isBoundaryPoint y.1).resolve_right y.2))
      exact ⟨c.trans Complex.orthonormalBasisOneI.repr.toHomeomorph.symm.toOpenPartialHomeomorph,
        by simpa using hc⟩)
    (γ := fun i z => ⟨γ i z, hb i z⟩) (fun i => (hγ i).subtype_mk _)
    (fun i z w h => hi i (congrArg Subtype.val h)) fun i j hij => disjoint_left.2 (by
      rintro _ ⟨z, rfl⟩ ⟨w, h⟩
      exact disjoint_left.1 (hd hij) ⟨z, rfl⟩ ⟨w, congrArg Subtype.val h⟩)
  refine ⟨fun i => Subtype.val ∘ κ i, fun i => O.isOpen.isOpenEmbedding_subtypeVal.comp (hκ i),
    fun i j hij => ?_, fun i z => congrArg Subtype.val (hκ0 i z), fun i p => (κ i p).2⟩
  simpa only [range_comp, disjoint_image_iff Subtype.val_injective] using hκd hij

/-- Curves in the interior of a surface which cobound an annulus are parallel there. -/
theorem isParallelIn_of_coboundAnnulus [T2Space S] (X : ESurface I S) {c d : Set S}
    (h : CoboundAnnulus c d) (hc : Disjoint c (I.boundary S)) (hd : Disjoint d (I.boundary S)) :
    IsParallelIn (I.boundary S)ᶜ c d := by
  have := X.compactSpace
  obtain ⟨f, hf, rfl, rfl⟩ := h
  have hfc : IsClosedEmbedding f := hf.continuous.isClosedEmbedding hf.injective
  have hbd : IsClosed (I.boundary S) :=
    ModelWithCorners.isClosed_boundary (I := I) (M := S) (n := ∞) (by simp)
  have hplO : ∀ y ∈ (I.boundary S)ᶜ, IsPlanarAt y := fun y hy =>
    isPlanarAt_of_isInteriorPoint I X.finrank_eq_two
      ((I.isInteriorPoint_or_isBoundaryPoint y).resolve_right hy)
  have hlev : ∀ t, f '' {p | p.2 = t} = range fun z => f (z, t) := fun t => by
    ext x
    constructor
    · rintro ⟨⟨z, s⟩, rfl, rfl⟩
      exact ⟨z, rfl⟩
    · rintro ⟨z, rfl⟩
      exact ⟨(z, t), rfl, rfl⟩
  rw [hlev] at hc hd
  rw [hlev, hlev]
  obtain ⟨κ, hκ, hκd, hκ0, hκb⟩ := exists_interior_collars X
    (γ := ![fun z => f (z, 0), fun z => f (z, 1)])
    (Fin.forall_fin_two.2 ⟨hf.continuous.comp (by fun_prop), hf.continuous.comp (by fun_prop)⟩)
    (Fin.forall_fin_two.2 ⟨fun z w h => congrArg Prod.fst (hf.injective h),
      fun z w h => congrArg Prod.fst (hf.injective h)⟩)
    (fun i j hij => disjoint_left.2 (by
      rintro _ ⟨z, rfl⟩ ⟨w, h⟩
      fin_cases i <;> fin_cases j
      · exact hij rfl
      · exact one_ne_zero (congrArg Prod.snd (hf.injective h))
      · exact zero_ne_one (congrArg Prod.snd (hf.injective h))
      · exact hij rfl))
    (Fin.forall_fin_two.2 ⟨fun z => disjoint_left.1 hc (mem_range_self z),
      fun z => disjoint_left.1 hd (mem_range_self z)⟩)
  -- the inside of the annulus
  let u : Circle × ℝ → S := f ∘ Prod.map id unitInterval.sigmoid
  have hur : range u = f '' (univ ×ˢ Ioo 0 1) := by
    rw [range_comp, range_prodMap, range_id, unitInterval.range_sigmoid]
  obtain ⟨hu, hub⟩ : IsOpen (range u) ∧ range u ⊆ (I.boundary S)ᶜ := by
    have h := isOpen_cylinder_image (I := I) (f := u) X.finrank_eq_two isOpen_univ
      (hf.continuous.comp (continuous_id.prodMap unitInterval.continuous_sigmoid)).continuousOn
      (hf.injective.comp (injective_id.prodMap unitInterval.sigmoid_injective)).injOn
    rwa [image_univ] at h
  have hcl : range f = closure (range u) := by
    refine Subset.antisymm ?_ (closure_minimal (range_comp_subset_range _ f) hfc.isClosed_range)
    rw [hur, ← image_univ]
    refine (image_mono fun p _ => ?_).trans (image_closure_subset_closure_image hf.continuous)
    rw [closure_prod_eq, closure_univ, closure_Ioo zero_ne_one]
    exact ⟨mem_univ _, p.2.2.1, p.2.2.2⟩
  have h0 : ∀ z, f (z, 0) = κ 0 (z, 0) := fun z => (hκ0 0 z).symm
  have h1 : ∀ z, f (z, 1) = κ 1 (z, 0) := fun z => (hκ0 1 z).symm
  rw [funext h0, funext h1]
  refine isParallelIn_of_cylinder hfc hu hcl (hκ 0) (hκ 1) (hκd zero_ne_one) ?_ (ε := 1) (ε' := 1)
    (fun z => by rw [Units.val_one, zpow_one, h0])
    (fun z => by rw [Units.val_one, zpow_one, h1])
    hbd.isOpen_compl hplO hub (fun z => hκb 0 _) fun z => hκb 1 _
  rw [← hcl]
  rintro _ ⟨⟨z, t⟩, rfl⟩
  rcases eq_or_ne t 0 with rfl | ht0
  · exact Or.inr (Or.inl ⟨z, (h0 z).symm⟩)
  rcases eq_or_ne t 1 with rfl | ht1
  · exact Or.inr (Or.inr ⟨z, (h1 z).symm⟩)
  · exact Or.inl (hur.ge ⟨(z, t), ⟨mem_univ _, unitInterval.pos_iff_ne_zero.2 ht0,
      unitInterval.lt_one_iff_ne_one.2 ht1⟩, rfl⟩)

end AdditionalLemmas.Lego
