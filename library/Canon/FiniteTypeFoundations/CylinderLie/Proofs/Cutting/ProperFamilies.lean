/-
Proper subfamilies of a split clasper give the manifold back, unchanged outside a compact set.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Cutting.EqOff
import Canon.Other.Proofs.Lemmas.FiniteType.Goussarov.GraphSchemeFiltration

/-!
# Proper subfamilies, with the map the identity outside a compact set

If in every proper subfamily of a family of claspers the link of some member is also that of a
tame clasper off the other members, surgery on every proper subfamily gives the manifold back by
a map which is the identity outside a compact set.

## Main results

* `FiniteTypeFoundations.Cutting.isFramedSurgeryGluing_id`: surgery on no component.
* `FiniteTypeFoundations.Cutting.exists_self_gluing_of_split`
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.Cutting

open Canon Canon.Clasper Canon.GraphClasper
open Canon.UnknotTube (V)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M}

/-- The identity is a gluing of surgery on a link without components. -/
theorem isFramedSurgeryGluing_id {ι : Type*} [IsEmpty ι] (τ σ : ι → Circle × ℂ → M) :
    IsFramedSurgeryGluing o o τ σ id :=
  { link := ⟨isEmptyElim, fun i => isEmptyElim i, inferInstance⟩
    newTube_isOpenEmbedding := isEmptyElim
    newTube_isLocalDiffeomorph := isEmptyElim
    newTube_disjoint := fun i => isEmptyElim i
    contMDiffOn := contMDiffOn_id
    injOn := injOn_id _
    image_compl := by simp
    orientation := fun p _ => isOrientationPreserving_id o p
    gluing := isEmptyElim }

variable [T2Space M] {ι : Type*} [Fintype ι] {P : ι → Canon.GraphClasper o}
  {ρ : ∀ i, Fin (P i).numEdges × Bool → Circle × ℂ → M}

/-- **Surgery on every proper subfamily of a split clasper gives the manifold back** by a map
which is the identity outside a compact set. -/
theorem exists_self_gluing_of_split (hρ : ∀ i, (P i).IsSurgeryLink (ρ i))
    (hlink : IsFramedLinkTubes o fun c : Σ i, Fin (P i).numEdges × Bool => ρ c.1 c.2)
    (hQ : ∀ T : Finset ι, T ≠ Finset.univ → T.Nonempty →
      ∃ i ∈ T, ∃ (Q : Canon.GraphClasper o)
        (e : Fin Q.numEdges × Bool ≃ Fin (P i).numEdges × Bool),
        (∃ χ, Q.IsTamingMap χ) ∧ Q.IsSurgeryLink (ρ i ∘ e) ∧
          ∀ j ∈ T, j ≠ i → Disjoint Q.region (P j).region)
    (T : Finset ι) (hT : T ≠ Finset.univ) :
    ∃ σ χ, IsFramedSurgeryGluing o o (fun c : Σ i : T, Fin (P i).numEdges × Bool => ρ c.1 c.2)
      σ χ ∧ χ =ᶠ[cocompact M] id := by
  classical
  induction T using Finset.strongInduction with
  | H T ih =>
    rcases T.eq_empty_or_nonempty with rfl | hne
    · have : IsEmpty (Σ i : (∅ : Finset ι), Fin (P i).numEdges × Bool) :=
        ⟨fun c => Finset.notMem_empty _ c.1.2⟩
      exact ⟨isEmptyElim, id, isFramedSurgeryGluing_id _ _, .rfl⟩
    obtain ⟨i, hi, Q, e, ⟨χQ, τQ, σQ, hτQ, hgQ, hfix⟩, hQρ, hQd⟩ := hQ T hT hne
    obtain ⟨σ, ψ, h₁, hψ⟩ := ih (T.erase i) (Finset.erase_ssubset hi)
      fun h => Finset.notMem_erase i T (h ▸ Finset.mem_univ i)
    have hQid : χQ =ᶠ[cocompact M] id :=
      eventuallyEq_of_mem Q.isCompact_region.compl_mem_cocompact fun x hx => hfix x hx
    obtain ⟨ε, hε⟩ := exists_sigma_insert_equiv (X := fun j => Fin (P j).numEdges × Bool)
      (Finset.notMem_erase i T) (Finset.insert_erase hi).symm ρ
    set R := fun c : Σ j : ↥(T.erase i), Fin (P j).numEdges × Bool => ρ c.1 c.2
    have hlinkT : IsFramedLinkTubes o (Sum.elim R (ρ i)) :=
      hε ▸ hlink.comp_injective (((Subtype.val_injective (p := (· ∈ T))).sigma_map
        fun _ => injective_id).comp ε.injective)
    have hout : ∀ c, Disjoint (range (R c)) Q.region := fun c =>
      (hQd _ (Finset.mem_of_mem_erase c.1.2) (Finset.ne_of_mem_erase c.1.2)).symm.mono_left
        (((hρ c.1).2 c.2).1.trans interior_subset)
    have hin : ∀ a, range (τQ a) ⊆ Q.region := fun a => (hτQ.2 a).1.trans interior_subset
    have hlinkQ : IsFramedLinkTubes o (Sum.elim τQ R) :=
      ⟨Sum.rec hτQ.1.tube h₁.link.tube, by
        rintro (a | c) (a' | c') hne'
        exacts [hτQ.1.disjoint fun h => hne' (congrArg _ h), ((hout c').mono_right (hin a)).symm,
          (hout c).mono_right (hin a'), h₁.link.disjoint fun h => hne' (congrArg _ h)],
        have := hτQ.1.finite; have := h₁.link.finite; inferInstance⟩
    -- surgery on the rest and the tame clasper, then on the tame clasper in the result
    have hfixR : (fun c => χQ ∘ R c) = R := funext fun c => funext fun q =>
      hfix _ (disjoint_left.1 (hout c) (mem_range_self q))
    have h₂ := hgQ.combine hlinkQ (hfixR.symm ▸ h₁)
    have h₂' := h₂.reindex (Equiv.sumComm (Σ j : ↥(T.erase i), Fin (P j).numEdges × Bool)
      (Fin Q.numEdges × Bool))
    rw [show Sum.elim τQ R ∘ (Equiv.sumComm _ _) = Sum.elim R τQ from
      funext fun c => by cases c <;> rfl] at h₂'
    obtain ⟨φ, hφ, hφψ⟩ := h₁.exists_sublink_map h₂'
    have hφid : φ =ᶠ[cocompact M] id := by
      have := h₂'.link.finite
      filter_upwards [hψ, hQid, (isCompact_iUnion fun c =>
        isCompact_range ((h₂'.link.tube c).isOpenEmbedding.continuous.comp
          (continuous_id.prodMk continuous_const))).compl_mem_cocompact] with x hx hx' hxc
      have h := hφψ x hxc
      rwa [hx, id, comp_apply, hx', id, hx, id] at h
    have hG : Q.region ⊆ (⋃ c, coreCircle (R c))ᶜ := fun p hp hm => by
      obtain ⟨c, hc⟩ := mem_iUnion.1 hm
      exact disjoint_left.1 (hout c) (coreCircle_subset_range _ hc) hp
    have hτ₃ := Q.isSurgeryLink_transport h₁.isOpenPush hG hτQ
    have hρ₃ := Q.isSurgeryLink_transport h₁.isOpenPush hG hQρ
    obtain ⟨σ₃, φ₃, h₃, hφ₃⟩ := exists_gluing_eventuallyEq (P := Q.transport h₁.isOpenPush hG) hφ
      (fun x => (hτ₃.2 x).2.1)
      (eventually_plane hτ₃) hρ₃.1 (fun x => (hρ₃.2 x).2.1) (eventually_plane hρ₃)
    have h₄ : IsFramedSurgeryGluing o o (fun x => ψ ∘ ρ i x) (σ₃ ∘ e.symm) φ₃ := by
      rw [show (fun x => ψ ∘ ρ i x) = (fun x => ψ ∘ (ρ i ∘ e) x) ∘ e.symm from funext fun x => by
        simp only [comp_apply, e.apply_symm_apply]]
      exact h₃.reindex e.symm
    have h₅ := (h₁.combine hlinkT h₄).reindex ε.symm
    rw [← hε, comp_assoc, Equiv.self_comp_symm, comp_id] at h₅
    refine ⟨_, _, h₅, ?_⟩
    filter_upwards [hψ, hφ₃.trans hφid] with x hx hx'
    rw [comp_apply, hx, id, hx', id]

end FiniteTypeFoundations.Cutting

end
