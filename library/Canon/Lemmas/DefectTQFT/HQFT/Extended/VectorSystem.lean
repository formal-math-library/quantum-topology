/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.HQFT.Extended.Elbows

/-!
# Corresponding families of vectors in two theories with gluing anomaly

Let two theories have vectors indexed by one set, over the same extended surfaces, so that gluing
cobordisms and taking disjoint unions acts on both families alike and the scalars over empty
surfaces agree.  The elbows pair the spaces without degeneracy, so the vectors of one family are
determined by those of the other, and the theories are isomorphic if both families span.

## Main definitions

* `ShortProofs.SurgeryHQFT.IsVectorSystem`: corresponding families.
* `ShortProofs.SurgeryHQFT.systemPairs`: the pairs of vectors that they generate.

## Main results

* `ShortProofs.SurgeryHQFT.IsVectorSystem.snd_eq_zero`: the pairs are the graph of a map.
* `ShortProofs.SurgeryHQFT.IsVectorSystem.isIsomorphic`: spanning families give an isomorphism.
-/

open Set HQFT DefectTQFT FieldTheoryResults.HQFTUnique
open scoped TensorProduct

universe u v w

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v} [TopologicalSpace X] {x : X} {k : Type w} [Field k]
  {E E' : ExtendedHQFT X x k} {I : Type u} {s : I → ExtendedXSurface X x}
  {a : ∀ i, E.space (s i)} {b : ∀ i, E'.space (s i)}

/-- Families of vectors in two theories that follow gluings and disjoint unions alike and have the
same scalars over empty surfaces. -/
structure IsVectorSystem (s : I → ExtendedXSurface X x) (a : ∀ i, E.space (s i))
    (b : ∀ i, E'.space (s i)) : Prop where
  glue : ∀ i (W : WeightedXCobordism X x) (f : (s i).Iso W.base₀),
    ∃ (j : I) (e : W.base₁.Iso (s j)), a j = E.act e (E.τ W (E.act f (a i))) ∧
      b j = E'.act e (E'.τ W (E'.act f (b i)))
  union : ∀ i j, ∃ (l : I) (U : (s i).DisjointUnion (s j) (s l)),
    E.tensorIso U (a l) = a i ⊗ₜ a j ∧ E'.tensorIso U (b l) = b i ⊗ₜ b j
  closed : ∀ i (h : IsEmpty (s i).toXManifold.M), E.unitIso (s i) h (a i) = E'.unitIso (s i) h (b i)

variable (s a b) in
/-- The pairs of vectors over an extended surface that two families generate. -/
def systemPairs (M : ExtendedXSurface X x) : Submodule k (E.space M × E'.space M) :=
  Submodule.span k {y | ∃ (i : I) (e : (s i).Iso M), y = (E.act e (a i), E'.act e (b i))}

/-- The two members of a family are a pair. -/
theorem mk_mem_systemPairs {M : ExtendedXSurface X x} (i : I) (e : (s i).Iso M) :
    (E.act e (a i), E'.act e (b i)) ∈ systemPairs s a b M :=
  Submodule.subset_span ⟨i, e, rfl⟩

/-- Isomorphisms keep the pairs. -/
theorem act_mem_systemPairs {M N : ExtendedXSurface X x} (f : M.Iso N) {y z}
    (h : (y, z) ∈ systemPairs s a b M) : (E.act f y, E'.act f z) ∈ systemPairs s a b N := by
  suffices hle : systemPairs s a b M ≤
      (systemPairs s a b N).comap ((E.act f).toLinearMap.prodMap (E'.act f).toLinearMap) from hle h
  refine Submodule.span_le.2 ?_
  rintro _ ⟨i, e, rfl⟩
  let g : (s i).Iso N :=
    { toXHomeomorph := e.toXHomeomorph.trans f.toXHomeomorph
      map_lagrangian := by
        rw [← e.map_lagrangian, ← f.map_lagrangian, ← Submodule.map_comp,
          ← AlgebraicTopology.singularCohomologyB.map_comp]
        rfl }
  exact Submodule.subset_span ⟨i, g, Prod.ext
    (LinearEquiv.congr_fun (E.act_comp e f g fun _ => rfl) (a i)).symm
    (LinearEquiv.congr_fun (E'.act_comp e f g fun _ => rfl) (b i)).symm⟩

namespace IsVectorSystem

variable (h : IsVectorSystem s a b)
include h

/-- The families in the other order. -/
theorem symm : IsVectorSystem (E := E') (E' := E) s b a where
  glue i W f := by
    obtain ⟨j, e, h₁, h₂⟩ := h.glue i W f
    exact ⟨j, e, h₂, h₁⟩
  union i j := by
    obtain ⟨l, U, h₁, h₂⟩ := h.union i j
    exact ⟨l, U, h₂, h₁⟩
  closed i hi := (h.closed i hi).symm

/-- Cobordisms keep the pairs. -/
theorem τ_mem (W : WeightedXCobordism X x) {y z} (hy : (y, z) ∈ systemPairs s a b W.base₀) :
    (E.τ W y, E'.τ W z) ∈ systemPairs s a b W.base₁ := by
  suffices hle : systemPairs s a b W.base₀ ≤
      (systemPairs s a b W.base₁).comap ((E.τ W).prodMap (E'.τ W)) from hle hy
  refine Submodule.span_le.2 ?_
  rintro _ ⟨i, f, rfl⟩
  obtain ⟨j, e, h₁, h₂⟩ := h.glue i W f
  refine Submodule.subset_span ⟨j, isoSymm e, Prod.ext ?_ ?_⟩
  · exact ((act_symm_apply E e _).trans ((congrArg (E.act e).symm h₁).trans
      ((E.act e).symm_apply_apply _))).symm
  · exact ((act_symm_apply E' e _).trans ((congrArg (E'.act e).symm h₂).trans
      ((E'.act e).symm_apply_apply _))).symm

/-- Disjoint unions keep the pairs. -/
theorem tensor_mem {M N L : ExtendedXSurface X x} (U : M.DisjointUnion N L) {y z y' z'}
    (hy : (y, z) ∈ systemPairs s a b M) (hy' : (y', z') ∈ systemPairs s a b N) :
    ((E.tensorIso U).symm (y ⊗ₜ y'), (E'.tensorIso U).symm (z ⊗ₜ z')) ∈ systemPairs s a b L := by
  let β : (E.space M × E'.space M) →ₗ[k] (E.space N × E'.space N) →ₗ[k]
      (E.space L × E'.space L) :=
    LinearMap.mk₂ k (fun p q => ((E.tensorIso U).symm (p.1 ⊗ₜ q.1),
        (E'.tensorIso U).symm (p.2 ⊗ₜ q.2)))
      (fun p p' q => by simp [TensorProduct.add_tmul])
      (fun r p q => Prod.ext (by simp [← TensorProduct.smul_tmul'])
        (by simp [← TensorProduct.smul_tmul']))
      (fun p q q' => by simp [TensorProduct.tmul_add])
      (fun r p q => by simp [TensorProduct.tmul_smul])
  suffices hle : Submodule.map₂ β (systemPairs s a b M) (systemPairs s a b N) ≤
      systemPairs s a b L from hle (Submodule.apply_mem_map₂ β hy hy')
  rw [systemPairs, systemPairs, Submodule.map₂_span_span, Submodule.span_le]
  rintro _ ⟨_, ⟨i, e, rfl⟩, _, ⟨j, e', rfl⟩, rfl⟩
  obtain ⟨l, U', h₁, h₂⟩ := h.union i j
  obtain ⟨g, hgi, hgj⟩ := exists_iso_of_unions U' U e e'
  refine Submodule.subset_span ⟨l, g, Prod.ext ?_ ?_⟩
  · refine (LinearEquiv.symm_apply_eq _).2 (Eq.trans ?_
      (LinearMap.congr_fun (E.tensorIso_natural U' U e e' g hgi hgj) (a l)).symm)
    simp [h₁]
  · refine (LinearEquiv.symm_apply_eq _).2 (Eq.trans ?_
      (LinearMap.congr_fun (E'.tensorIso_natural U' U e e' g hgi hgj) (b l)).symm)
    simp [h₂]

/-- Over an empty surface the two vectors of a pair are the same scalar. -/
theorem unitIso_eq {M : ExtendedXSurface X x} (hM : IsEmpty M.toXManifold.M) {y z}
    (hy : (y, z) ∈ systemPairs s a b M) : E.unitIso M hM y = E'.unitIso M hM z := by
  suffices hle : systemPairs s a b M ≤
      LinearMap.eqLocus ((E.unitIso M hM).toLinearMap ∘ₗ LinearMap.fst k _ _)
        ((E'.unitIso M hM).toLinearMap ∘ₗ LinearMap.snd k _ _) from hle hy
  refine Submodule.span_le.2 ?_
  rintro _ ⟨i, e, rfl⟩
  have hi : IsEmpty (s i).toXManifold.M := e.toXHomeomorph.toDiffeomorph.toEquiv.isEmpty
  show E.unitIso M hM (E.act e (a i)) = E'.unitIso M hM (E'.act e (b i))
  rw [unitIso_act E e hi hM, unitIso_act E' e hi hM, h.closed i hi]

/-- **The pairs are the graph of a map**: if the second family spans, the vector paired with zero
is zero, since the elbows pair without degeneracy. -/
theorem snd_eq_zero
    (hspan : ∀ M, Submodule.span k {y | ∃ (i : I) (e : (s i).Iso M), y = E'.act e (b i)} = ⊤)
    {M : ExtendedXSurface X x} {z} (hz : (0, z) ∈ systemPairs s a b M) : z = 0 := by
  refine eq_zero_of_capPairing M E' z fun n w => ?_
  obtain ⟨w', hw⟩ : ∃ w', (w', w) ∈ systemPairs s a b (revSurface M) := by
    have hle : (⊤ : Submodule k (E'.space (revSurface M))) ≤
        (systemPairs s a b (revSurface M)).map (LinearMap.snd k _ _) := by
      rw [← hspan (revSurface M), Submodule.span_le]
      rintro _ ⟨i, e, rfl⟩
      exact ⟨_, mk_mem_systemPairs i e, rfl⟩
    obtain ⟨⟨w', _⟩, hw, rfl⟩ := hle (Submodule.mem_top (x := w))
    exact ⟨w', hw⟩
  have h₁ := h.τ_mem (capW M n)
    (h.tensor_mem (unionData M (revSurface M) (capUnion M.toXManifold)) hz hw)
  have he : IsEmpty (capW M n).base₁.toXManifold.M :=
    inferInstanceAs (IsEmpty (HQFT.Model.emptyX X x 2).M)
  have h0 := ((congrArg (fun t => E.τ (capW M n)
    ((E.tensorIso (unionData M (revSurface M) (capUnion M.toXManifold))).symm t))
    (TensorProduct.zero_tmul _ w')).trans (congrArg (E.τ (capW M n)) (map_zero _))).trans
    (map_zero _)
  exact (E'.unitIso _ he).map_eq_zero_iff.1
    ((h.unitIso_eq he h₁).symm.trans ((congrArg (E.unitIso _ he) h0).trans (map_zero _)))

/-- **Theories with corresponding spanning families are isomorphic.** -/
theorem isIsomorphic
    (hspan : ∀ M, Submodule.span k {y | ∃ (i : I) (e : (s i).Iso M), y = E.act e (a i)} = ⊤)
    (hspan' : ∀ M, Submodule.span k {y | ∃ (i : I) (e : (s i).Iso M), y = E'.act e (b i)} = ⊤) :
    E.IsIsomorphic E' := by
  have hfst : ∀ M y, ∃ z, (y, z) ∈ systemPairs s a b M := by
    intro M y
    have hle : (⊤ : Submodule k (E.space M)) ≤
        (systemPairs s a b M).map (LinearMap.fst k _ _) := by
      rw [← hspan M, Submodule.span_le]
      rintro _ ⟨i, e, rfl⟩
      exact ⟨_, mk_mem_systemPairs i e, rfl⟩
    obtain ⟨⟨_, z⟩, hz, rfl⟩ := hle (Submodule.mem_top (x := y))
    exact ⟨z, hz⟩
  have hswap : ∀ {M y z}, (y, z) ∈ systemPairs s a b M →
      (z, y) ∈ systemPairs (E := E') (E' := E) s b a M := by
    intro M y z hy
    suffices hle : systemPairs s a b M ≤ (systemPairs (E := E') (E' := E) s b a M).comap
        (LinearEquiv.prodComm k _ _).toLinearMap from hle hy
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, e, rfl⟩
    exact mk_mem_systemPairs i e
  choose g hg using hfst
  have huniq : ∀ M y z, (y, z) ∈ systemPairs s a b M → g M y = z := fun M y z hy => by
    refine sub_eq_zero.1 (h.snd_eq_zero hspan' (M := M) ?_)
    simpa using (systemPairs s a b M).sub_mem (hg M y) hy
  let app : ∀ M, E.space M →ₗ[k] E'.space M := fun M =>
    { toFun := g M
      map_add' := fun y z => huniq M _ _ ((systemPairs s a b M).add_mem (hg M y) (hg M z))
      map_smul' := fun r y => huniq M _ _ ((systemPairs s a b M).smul_mem r (hg M y)) }
  have hbij : ∀ M, Function.Bijective (app M) := fun M => by
    refine ⟨fun y z hyz => sub_eq_zero.1 (h.symm.snd_eq_zero hspan (M := M) (hswap ?_)), fun z => ?_⟩
    · have h' : g M y = g M z := hyz
      simpa [h'] using (systemPairs s a b M).sub_mem (hg M y) (hg M z)
    · have hle : (⊤ : Submodule k (E'.space M)) ≤
          (systemPairs s a b M).map (LinearMap.snd k _ _) := by
        rw [← hspan' M, Submodule.span_le]
        rintro _ ⟨i, e, rfl⟩
        exact ⟨_, mk_mem_systemPairs i e, rfl⟩
      obtain ⟨⟨y, _⟩, hy, rfl⟩ := hle (Submodule.mem_top (x := z))
      exact ⟨y, huniq M y _ hy⟩
  refine ⟨fun M => LinearEquiv.ofBijective (app M) (hbij M), fun f => ?_, fun W => ?_, ?_,
    fun M hM => ?_⟩
  · exact LinearMap.ext fun y => huniq _ _ _ (act_mem_systemPairs f (hg _ y))
  · exact LinearMap.ext fun y => huniq _ _ _ (h.τ_mem W (hg _ y))
  · intro M N L U
    refine LinearMap.ext fun l => ?_
    obtain ⟨t, rfl⟩ := (E.tensorIso U).symm.surjective l
    show E'.tensorIso U (app L ((E.tensorIso U).symm t)) =
      TensorProduct.map (app M) (app N) (E.tensorIso U ((E.tensorIso U).symm t))
    rw [LinearEquiv.apply_symm_apply]
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul y z =>
      rw [show app L ((E.tensorIso U).symm (y ⊗ₜ z)) = _ from
        huniq L _ _ (h.tensor_mem U (hg M y) (hg N z)), LinearEquiv.apply_symm_apply]
      rfl
    | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  · exact LinearMap.ext fun y => (h.unitIso_eq hM (hg M y)).symm

end IsVectorSystem

end ShortProofs.SurgeryHQFT

end
