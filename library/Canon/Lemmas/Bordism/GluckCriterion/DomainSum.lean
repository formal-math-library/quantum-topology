/-
Disjoint unions and cylinders as domains, and the value of a bordism placed beside a cylinder.
-/
import Canon.Bordism.Monoidal
import Canon.Lemmas.Bordism.MonoidalApply
import Canon.Lemmas.Bordism.StableInvariance.Domain
import Canon.Lemmas.Surface.IntervalCircle

/-!
# Sums and cylinders as domains

Two domains with disjoint images form a domain of the disjoint union, and a bicollar of a closed
manifold restricted to the segment `[0, 1]` is a domain of the cylinder.  A field theory on a
bordism out of the empty manifold placed beside a cylinder adjoins the value of the bordism.

## Main results

* `BordismB.IsDomain.sum`: domains with disjoint images form a domain of the disjoint union.
* `BordismB.exists_isDomain_cylinder`: an embedded band is a domain of the cylinder.
* `BordismB.TQFT.map_mk_sum_cylinder_apply`: the value on a bordism beside a cylinder.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

variable {m : ℕ}

section Sum

variable {M N M' N' : ClosedOrientedManifold m} {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X] [T2Space X]
  {o : Manifold.Orientation I X} {W : BordismB M N} {W' : BordismB M' N'} {ι : W.carrier → X}
  {ι' : W'.carrier → X}

/-- **Domains with disjoint images form a domain of the disjoint union.** -/
theorem IsDomain.sum (h : IsDomain o W ι) (h' : IsDomain o W' ι')
    (hd : Disjoint (range ι) (range ι')) : IsDomain o (W.sum W') (Sum.elim ι ι') := by
  obtain ⟨hi, hs, hu, ho⟩ := h
  obtain ⟨hi', hs', hu', ho'⟩ := h'
  have hc : IsClosed (range ι) := (hs.continuous.isClosedEmbedding hi).isClosed_range
  have hc' : IsClosed (range ι') := (hs'.continuous.isClosedEmbedding hi').isClosed_range
  refine ⟨Sum.elim_injective.2 ⟨hi, hi', fun a b e =>
      Set.disjoint_left.1 hd (mem_range_self a) (e ▸ mem_range_self b)⟩,
    ContMDiff.sumElim hs hs', fun {E' _ _ H' _} J {S _ _} f s hf => ?_,
    (Manifold.Orientation.preserves_sum_iff _ _ _ _).2 ⟨ho, ho'⟩⟩
  rcases hfs : f s with w | w
  · have hev : ∀ᶠ u in 𝓝 s, Sum.inl (Sum.elim id (fun _ => w) (f u)) = f u := by
      have hne : Sum.elim ι ι' (f s) ∉ range ι' := by
        rw [hfs]
        exact Set.disjoint_left.1 hd (mem_range_self w)
      filter_upwards [hf.continuousAt.preimage_mem_nhds (hc'.isOpen_compl.mem_nhds hne)] with u hu
      cases hfu : f u with
      | inl a => rfl
      | inr b =>
        exact absurd ⟨b, by rw [hfu]; rfl⟩ (show Sum.elim ι ι' (f u) ∉ range ι' from hu)
    have hg : ContMDiffAt J (𝓡∂ (m + 1)) ∞ (fun u => Sum.elim id (fun _ => w) (f u)) s := by
      refine hu J _ s (hf.congr_of_eventuallyEq ?_)
      filter_upwards [hev] with u hu
      exact congrArg (Sum.elim ι ι') hu
    exact (ContMDiff.inl.contMDiffAt.comp s hg).congr_of_eventuallyEq
      (hev.mono fun _ e => e.symm)
  · have hev : ∀ᶠ u in 𝓝 s, Sum.inr (Sum.elim (fun _ => w) id (f u)) = f u := by
      have hne : Sum.elim ι ι' (f s) ∉ range ι := by
        rw [hfs]
        exact Set.disjoint_right.1 hd (mem_range_self w)
      filter_upwards [hf.continuousAt.preimage_mem_nhds (hc.isOpen_compl.mem_nhds hne)] with u hu
      cases hfu : f u with
      | inl a =>
        exact absurd ⟨a, by rw [hfu]; rfl⟩ (show Sum.elim ι ι' (f u) ∉ range ι from hu)
      | inr b => rfl
    have hg : ContMDiffAt J (𝓡∂ (m + 1)) ∞ (fun u => Sum.elim (fun _ => w) id (f u)) s := by
      refine hu' J _ s (hf.congr_of_eventuallyEq ?_)
      filter_upwards [hev] with u hu
      exact congrArg (Sum.elim ι ι') hu
    exact (ContMDiff.inr.contMDiffAt.comp s hg).congr_of_eventuallyEq
      (hev.mono fun _ e => e.symm)

/-- The incoming end of a disjoint union is that of the summands. -/
theorem inEnd_sum (W : BordismB M N) (W' : BordismB M' N') (x : (M.sum M').carrier) :
    (W.sum W').inEnd x = Sum.map W.inEnd W'.inEnd x := by
  cases x <;> rfl

/-- The outgoing end of a disjoint union is that of the summands. -/
theorem outEnd_sum (W : BordismB M N) (W' : BordismB M' N') (y : (N.sum N').carrier) :
    (W.sum W').outEnd y = Sum.map W.outEnd W'.outEnd y := by
  cases y <;> rfl

end Sum

section Cylinder

/-- The cylinder read in `ℝ × L` is a domain. -/
theorem isDomain_cylinder_prod (L : ClosedOrientedManifold m) :
    IsDomain (Manifold.lineOrientation.prod L.orientation) (cylinder L) fun w =>
      (((cylinderDiffeomorph L w).1 : ℝ), (cylinderDiffeomorph L w).2) := by
  set e := cylinderDiffeomorph L
  have hv : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞
      (Prod.map (Subtype.val : Icc (0 : ℝ) 1 → ℝ) (id : L.carrier → L.carrier)) :=
    contMDiff_subtypeVal_Icc.prodMap contMDiff_id
  refine ⟨fun a b h => e.injective ?_, hv.comp e.contMDiff,
    fun {E' _ _ H' _} J {S _ _} f s hf => ?_, fun w => ?_⟩
  · exact Prod.ext (Subtype.ext (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2
  · have h1 : ContMDiffWithinAt J 𝓘(ℝ, ℝ) ∞ (fun u => ((e (f u)).1 : ℝ)) univ s :=
      contMDiffWithinAt_univ.2 hf.fst
    have h2 : ContMDiffAt J (𝓡∂ 1) ∞ (fun u => (e (f u)).1) s := by
      have h3 := ((contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := ∞)) ((e (f s)).1 : ℝ)
        (e (f s)).1.2).comp s h1 fun u _ => (e (f u)).1.2
      refine (contMDiffWithinAt_univ.1 h3).congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
      exact (Set.projIcc_val zero_le_one _).symm
    exact (e.symm.contMDiff.contMDiffAt.comp s (h2.prodMk hf.snd)).congr_of_eventuallyEq
      (Eventually.of_forall fun u => (e.symm_apply_apply (f u)).symm)
  · exact Manifold.Orientation.PreservesAt.comp
      (Manifold.Orientation.PreservesAt.prodMap
        (Manifold.Orientation.preserves_subtypeVal_Icc _)
        (L.orientation.preservesAt_id _)
        ((contMDiff_subtypeVal_Icc (n := 1) _).mdifferentiableAt one_ne_zero) mdifferentiableAt_id)
      (preserves_cylinderDiffeomorph L w) (hv.contMDiffAt.mdifferentiableAt (by simp))
      (e.contMDiff.mdifferentiableAt (by simp))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I 1 X] {o : Manifold.Orientation I X} {L : ClosedOrientedManifold m}

/-- **An embedded band contains a domain of the cylinder.** -/
theorem exists_isDomain_cylinder {β : ℝ × L.carrier → X} {a b : ℝ} (ha : a < 0) (hb : 1 < b)
    (hβ : ∀ p : ℝ × L.carrier, p.1 ∈ Ioo a b →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) I ∞ β p)
    (hβi : InjOn β {p | p.1 ∈ Ioo a b})
    (hβo : ∀ p : ℝ × L.carrier, p.1 ∈ Ioo a b →
      (Manifold.lineOrientation.prod L.orientation).PreservesAt o β p) :
    ∃ ι : (cylinder L).carrier → X, IsDomain o (cylinder L) ι ∧
      range ι = β '' (Icc (0 : ℝ) 1 ×ˢ univ) ∧ (∀ y, ι ((cylinder L).inEnd y) = β (0, y)) ∧
      ∀ y, ι ((cylinder L).outEnd y) = β (1, y) := by
  set g : (cylinder L).carrier → ℝ × L.carrier := fun w =>
    (((cylinderDiffeomorph L w).1 : ℝ), (cylinderDiffeomorph L w).2)
  have hg : range g = Icc (0 : ℝ) 1 ×ˢ univ := by
    refine subset_antisymm (range_subset_iff.2 fun w => ⟨(cylinderDiffeomorph L w).1.2, trivial⟩)
      fun p hp => ⟨(cylinderDiffeomorph L).symm (⟨p.1, hp.1⟩, p.2), ?_⟩
    simp [g]
  refine ⟨β ∘ g, ?_, by rw [range_comp, hg], fun y => congrArg β ?_, fun y => congrArg β ?_⟩
  · refine IsDomain.comp_left_on (isDomain_cylinder_prod L)
      (isOpen_Ioo.preimage continuous_fst) ?_ hβi fun p hp => ⟨hβ p hp, hβo p hp⟩
    rintro p ⟨w, rfl⟩
    exact ⟨ha.trans_le (cylinderDiffeomorph L w).1.2.1,
      (cylinderDiffeomorph L w).1.2.2.trans_lt hb⟩
  · change (fun q : Icc (0 : ℝ) 1 × L.carrier => ((q.1 : ℝ), q.2)) _ = _
    exact congrArg (fun q : Icc (0 : ℝ) 1 × L.carrier => ((q.1 : ℝ), q.2))
      (cylinderDiffeomorph_inCollar_zero y)
  · change (fun q : Icc (0 : ℝ) 1 × L.carrier => ((q.1 : ℝ), q.2)) _ = _
    exact congrArg (fun q : Icc (0 : ℝ) 1 × L.carrier => ((q.1 : ℝ), q.2))
      (cylinderDiffeomorph_outCollar_zero y)

end Cylinder

section Value

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

open scoped TensorProduct

universe u

variable {k : Type u} [CommRing k] (Z : TQFT m (ModuleCat.{u} k))
  {Y Y' : ClosedOrientedManifold m}

/-- The theory on the inverse of the left unit morphism adjoins the unit vector. -/
theorem TQFT.map_leftUnitor_inv_apply (x : Z.obj Y') :
    (Z.map (λ_ Y').inv).hom x =
      (μ Z.toFunctor (𝟙_ (ClosedOrientedManifold m)) Y').hom ((ε Z.toFunctor).hom 1 ⊗ₜ[k] x) := by
  have h : (Z.map (λ_ Y').hom).hom
      ((μ Z.toFunctor (𝟙_ (ClosedOrientedManifold m)) Y').hom
        ((ε Z.toFunctor).hom 1 ⊗ₜ[k] x)) = x :=
    (congrArg (fun φ : 𝟙_ (ModuleCat.{u} k) ⊗ Z.obj Y' ⟶ Z.obj Y' =>
      φ.hom ((1 : k) ⊗ₜ[k] x)) (left_unitality Z.toFunctor Y')).symm.trans
        ((ModuleCat.MonoidalCategory.leftUnitor_hom_apply (1 : k) x).trans (one_smul k _))
  have h2 : ∀ y : Z.obj (𝟙_ (ClosedOrientedManifold m) ⊗ Y'),
      (Z.map (λ_ Y').inv).hom ((Z.map (λ_ Y').hom).hom y) = y := fun y =>
    congrArg (fun φ : Z.obj (𝟙_ (ClosedOrientedManifold m) ⊗ Y') ⟶
      Z.obj (𝟙_ (ClosedOrientedManifold m) ⊗ Y') => φ.hom y)
      (Z.toFunctor.mapIso (λ_ Y')).hom_inv_id
  exact (congrArg (Z.map (λ_ Y').inv).hom h.symm).trans (h2 _)

/-- **The value of a bordism out of the empty manifold beside a cylinder.** -/
theorem TQFT.map_mk_sum_cylinder_apply (W₀ : BordismB (ClosedOrientedManifold.empty m) Y)
    (hf : Y'.orientation.Preserves ((ClosedOrientedManifold.empty m).sum Y').orientation
      (ClosedOrientedManifold.emptySum Y').symm) (x : Z.obj Y') :
    (Z.map (Hom.mk ((W₀.sum (cylinder Y')).relabelIn (ClosedOrientedManifold.emptySum Y').symm
        hf) : Y' ⟶ Y.sum Y')).hom x =
      (μ Z.toFunctor Y Y').hom
        ((Z.map (Hom.mk W₀ : 𝟙_ (ClosedOrientedManifold m) ⟶ Y)).hom ((ε Z.toFunctor).hom 1)
          ⊗ₜ[k] x) := by
  have e : (Hom.mk ((W₀.sum (cylinder Y')).relabelIn (ClosedOrientedManifold.emptySum Y').symm
      hf) : Y' ⟶ Y.sum Y') =
      (λ_ Y').inv ≫ ((Hom.mk W₀ : 𝟙_ (ClosedOrientedManifold m) ⟶ Y) ⊗ₘ 𝟙 Y') :=
    (Hom.ofDiffeo_comp_mk (W₀.sum (cylinder Y')) _ hf).symm
  rw [e]
  refine ((congrArg (fun φ : Z.obj Y' ⟶ Z.obj (Y ⊗ Y') => φ.hom x)
    (Z.toFunctor.map_comp (λ_ Y').inv _)).trans ?_)
  refine (congrArg (Z.map ((Hom.mk W₀ : 𝟙_ (ClosedOrientedManifold m) ⟶ Y) ⊗ₘ 𝟙 Y')).hom
    (TQFT.map_leftUnitor_inv_apply Z x)).trans ?_
  refine (TQFT.map_tensorHom_μ_apply Z _ _ _ _).trans ?_
  rw [show Z.map (𝟙 Y') = 𝟙 (Z.obj Y') from Z.toFunctor.map_id Y']
  rfl

end Value

end BordismB

end
