/-
Disjoint unions of spin surfaces with p₁-structure, and the diffeomorphisms between them.
-/
import Canon.Lemmas.Bordism.SpinP1.Category

/-!
# Disjoint unions of spin surfaces with `p₁`-structure

Two surfaces with a spin structure and a `p₁`-structure have exactly one disjoint union, and the
canonical diffeomorphisms of disjoint unions carry both structures.

## Main definitions

* `BordismB.SpinP1Surface.sum S S'`: the disjoint union.

## Main results

* `BordismB.SpinP1Surface.IsSum.eq_sum`: it is the only one.
* `BordismB.SpinP1Surface.Carries.sumCongr`, `carries_sumAssoc`, `carries_sumComm`,
  `carries_sumEmpty`, `carries_emptySum`: the canonical diffeomorphisms.
-/

open Set Manifold Manifold.OrientedFrameBundle
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

/-- A map of a disjoint union pulls a spin structure back to the disjoint union of two when it does
so on both parts. -/
theorem isPullback_sum_univ {M M' N : ClosedOrientedManifold 2} {f : (M.sum M').carrier → N.carrier}
    (hf : (M.sum M').orientation.Preserves N.orientation f) (hc : ContMDiff (𝓡 2) (𝓡 2) 1 f)
    {σ : RigidSpinStructure M.orientation} {σ' : RigidSpinStructure M'.orientation}
    {τ : RigidSpinStructure (M.sum M').orientation} {ρ : RigidSpinStructure N.orientation}
    (h : σ.IsPullback (M' := (M.sum M').carrier) Sum.inl τ univ)
    (h' : σ'.IsPullback (M' := (M.sum M').carrier) Sum.inr τ univ)
    (k : σ.IsPullback (f ∘ Sum.inl) ρ univ) (k' : σ'.IsPullback (f ∘ Sum.inr) ρ univ) :
    τ.IsPullback f ρ univ := by
  have hl := Orientation.preserves_inl M.orientation M'.orientation
  have hr := Orientation.preserves_inr M.orientation M'.orientation
  have hτ := RigidSpinStructure.isPullback_comap hf hc ρ
  have e : τ = .comap hf hc ρ := (existsUnique_comap_of_disjoint hl hr ContMDiff.inl ContMDiff.inr
    Topology.IsClosedEmbedding.inl Topology.IsClosedEmbedding.inr range_inl_union_range_inr
    range_inl_inter_range_inr σ σ').unique ⟨h.comap_eq _ _, h'.comap_eq _ _⟩
    ⟨(RigidSpinStructure.IsPullback.of_comp hl hf ContMDiff.inl hc k hτ).comap_eq _ _,
      (RigidSpinStructure.IsPullback.of_comp hr hf ContMDiff.inr hc k' hτ).comap_eq _ _⟩
  exact e ▸ hτ

namespace SpinP1Surface

variable {S S' S'' T T' : SpinP1Surface} {σ α σ' α' τ β τ' β'}

/-- The **disjoint union** of two surfaces with both structures. -/
abbrev sum (S S' : SpinP1Surface) : SpinP1Surface :=
  S.union S' (SpinSurface.exists_sum S.toSpinSurface S'.toSpinSurface).choose
    (S.p1Structure.sum S'.p1Structure)

theorem isSum_sum (S S' : SpinP1Surface) : S.IsSum S' (S.sum S').spin (S.sum S').p1Structure :=
  ⟨(SpinSurface.exists_sum S.toSpinSurface S'.toSpinSurface).choose_spec,
    P1Lift.isPullback_sum_inl _ _, P1Lift.isPullback_sum_inr _ _⟩

/-- The spin structure of a disjoint union is the one given on both parts. -/
theorem IsSum.spin_eq (h : S.IsSum S' σ α) : σ = (S.sum S').spin := by
  have hid := Orientation.Preserves.id (S.manifold.sum S'.manifold).orientation
  have k := isPullback_sum_univ hid contMDiff_id h.1.1 h.1.2 (S.isSum_sum S').1.1
    (S.isSum_sum S').1.2
  exact (k.comap_eq hid contMDiff_id).symm.trans
    ((RigidSpinStructure.isPullback_refl _).comap_eq hid contMDiff_id)

/-- There is one disjoint union. -/
theorem IsSum.eq_sum (h : S.IsSum S' σ α) : S.union S' σ α = S.sum S' := by
  obtain rfl := h.spin_eq
  obtain rfl := h.p1Structure_eq
  rfl

/-- The disjoint union of two diffeomorphisms that carry both structures. -/
theorem Carries.sumCongr {f : S.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.manifold.carrier}
    {g : S'.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T'.manifold.carrier} (hf : S.Carries T f)
    (hg : S'.Carries T' g) :
    (S.sum S').Carries (T.sum T') (ClosedOrientedManifold.sumCongr f g) := by
  have hc : ContMDiff (𝓡 2) (𝓡 2) 1 f := f.contMDiff.of_le (by simp)
  have hd : ContMDiff (𝓡 2) (𝓡 2) 1 g := g.contMDiff.of_le (by simp)
  have k := P1Surface.preserves_sumCongr hf.preserves hg.preserves
  have k₁ := hf.spin.comp_univ hf.preserves.orientation (Orientation.preserves_inl
    T.manifold.orientation T'.manifold.orientation) hc ContMDiff.inl (T.isSum_sum T').1.1
  have k₂ := hg.spin.comp_univ hg.preserves.orientation (Orientation.preserves_inr
    T.manifold.orientation T'.manifold.orientation) hd ContMDiff.inr (T.isSum_sum T').1.2
  exact ⟨k, isPullback_sum_univ k.orientation (hc.sumMap hd) (S.isSum_sum S').1.1
    (S.isSum_sum S').1.2 k₁ k₂⟩

/-- The exchange of the parts carries both structures. -/
theorem carries_sumComm (S S' : SpinP1Surface) : (S.sum S').Carries (S'.sum S)
    (ClosedOrientedManifold.sumComm S.manifold S'.manifold) :=
  ⟨P1Surface.preserves_sumComm S.toP1Surface S'.toP1Surface,
    isPullback_sum_univ (ClosedOrientedManifold.preserves_sumComm _ _)
      ((ClosedOrientedManifold.sumComm S.manifold S'.manifold).contMDiff.of_le (by simp))
      (S.isSum_sum S').1.1 (S.isSum_sum S').1.2 (S'.isSum_sum S).1.2 (S'.isSum_sum S).1.1⟩

/-- The reassociation of the parts carries both structures. -/
theorem carries_sumAssoc (S S' S'' : SpinP1Surface) : ((S.sum S').sum S'').Carries
    (S.sum (S'.sum S'')) (ClosedOrientedManifold.sumAssoc S.manifold S'.manifold S''.manifold) := by
  let f := ClosedOrientedManifold.sumAssoc S.manifold S'.manifold S''.manifold
  have hc : ContMDiff (𝓡 2) (𝓡 2) 1 f := f.contMDiff.of_le (by simp)
  have hf := ClosedOrientedManifold.preserves_sumAssoc S.manifold S'.manifold S''.manifold
  have hl := Orientation.preserves_inl (S.sum S').manifold.orientation S''.manifold.orientation
  have k := (S.isSum_sum (S'.sum S'')).1
  let b := S'.manifold.orientation
  let c := S''.manifold.orientation
  have hr := Orientation.preserves_inr S.manifold.orientation (b.sum c)
  have k₁ := (S'.isSum_sum S'').1.1.comp_univ (Orientation.preserves_inl b c) hr ContMDiff.inl
    ContMDiff.inr k.2
  have k₂ := (S'.isSum_sum S'').1.2.comp_univ (Orientation.preserves_inr b c) hr ContMDiff.inr
    ContMDiff.inr k.2
  exact ⟨P1Surface.preserves_sumAssoc S.toP1Surface S'.toP1Surface S''.toP1Surface,
    isPullback_sum_univ hf hc ((S.sum S').isSum_sum S'').1.1 ((S.sum S').isSum_sum S'').1.2
      (isPullback_sum_univ (hf.comp hl (hc.mdifferentiable one_ne_zero)
        (ContMDiff.inl.mdifferentiable one_ne_zero)) (hc.comp ContMDiff.inl) (S.isSum_sum S').1.1
        (S.isSum_sum S').1.2 k.1 k₁) k₂⟩

/-- Dropping an empty part on the right carries both structures. -/
theorem carries_sumEmpty (S : SpinP1Surface) :
    (S.sum empty).Carries S (ClosedOrientedManifold.sumEmpty S.manifold) :=
  have : IsEmpty empty.manifold.carrier := ExtendedSurface.isEmpty_surface_empty
  ⟨P1Surface.preserves_sumEmpty S.toP1Surface,
    isPullback_sum_univ (ClosedOrientedManifold.preserves_sumEmpty _)
      ((ClosedOrientedManifold.sumEmpty S.manifold).contMDiff.of_le (by simp))
      (S.isSum_sum empty).1.1 (S.isSum_sum empty).1.2 (RigidSpinStructure.isPullback_refl _)
      ⟨fun _ => 1, fun _ _ => rfl, fun p _ _ => isEmptyElim p.1.1⟩⟩

/-- Dropping an empty part on the left carries both structures. -/
theorem carries_emptySum (S : SpinP1Surface) :
    (empty.sum S).Carries S (ClosedOrientedManifold.emptySum S.manifold) :=
  have : IsEmpty empty.manifold.carrier := ExtendedSurface.isEmpty_surface_empty
  ⟨P1Surface.preserves_emptySum S.toP1Surface,
    isPullback_sum_univ (ClosedOrientedManifold.preserves_emptySum _)
      ((ClosedOrientedManifold.emptySum S.manifold).contMDiff.of_le (by simp))
      (empty.isSum_sum S).1.1 (empty.isSum_sum S).1.2
      ⟨fun _ => 1, fun _ _ => rfl, fun p _ _ => isEmptyElim p.1.1⟩
      (RigidSpinStructure.isPullback_refl _)⟩

end SpinP1Surface

end BordismB
