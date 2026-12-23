/-
The manifolds at which a transformation of excisive functors is invertible.
-/
import Canon.FactorizationHomology.Models.SumTensor
import Canon.HomologyTheories.Proofs.Descent.DiscLike
import Canon.HomologyTheories.Proofs.Determination.GluingComparison
import Canon.HomologyTheories.Proofs.Model.Members

/-!
# Closure under collar-gluings, in every dimension

Let `h` be a transformation over finite pointed sets between excisive functors on finitary
`n`-manifolds.  The manifolds at which it is invertible are closed under finite disjoint unions,
in particular under homeomorphisms, and under collar-gluings: it is invertible at the glued
manifold as soon as it is invertible at the two pieces and at the collar, since the preimage of a
disc-like set is a finite disjoint union of copies of these three.

## Main results

* `HomologyTheories.exists_isCoCartesianEdge_union`
* `HomologyTheories.isEquivalenceEdge_track_pt_of_sigma`
* `HomologyTheories.isEquivalenceEdge_track_pt_of_collarGluing`

See more: Ayala, Francis, *Factorization homology of topological manifolds*, proof of
Theorem 3.24.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat FactorizationHomology Set

noncomputable section

namespace HomologyTheories

variable {n : ℕ}

/-- A finite family of manifolds has a coCartesian edge to every manifold that is homeomorphic
to the disjoint union of its members. -/
theorem exists_isCoCartesianEdge_union {k : ℕ} (X : Fin k → Mfld.{u} n) {M : Mfld.{u} n}
    (e : (Σ i, (X i : Type u)) ≃ₜ (M : Type u)) :
    ∃ a : (MfldOp.{u} n) _⦋1⦌, IsCoCartesianEdge (MfldOp.proj n) a ∧
      MfldOp.family ((MfldOp.{u} n).δ 1 a) = ⟨k, X⟩ ∧
      (MfldOp.{u} n).δ 0 a = MfldOp.pt M := by
  let Y : MfldOp.Fam.{u} n := ⟨k, X⟩
  let α : Fin Y.1 → Option (Fin 1) := fun _ => some 0
  let P : Mfld.{u} n := (MfldOp.Fam.push Y α).2 (0 : Fin 1)
  have hpush : MfldOp.Fam.push Y α = MfldOp.Fam.singleObj P :=
    congrArg (Sigma.mk 1) (funext fun j =>
      congrArg (MfldOp.Fam.push Y α).2 (Subsingleton.elim j (0 : Fin 1)))
  let e' : (Σ i : {i : Fin k // α i = some (0 : Fin 1)}, (X i.1 : Type u)) ≃ₜ
      Σ i, (X i : Type u) :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun x => ⟨⟨x.1, rfl⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_sigma fun i =>
        continuous_sigmaMk (σ := fun i => (X i : Type u)) (i := i.1)
      continuous_invFun := continuous_sigma fun i =>
        continuous_sigmaMk (σ := fun i : {i : Fin k // α i = some (0 : Fin 1)} =>
          (X i.1 : Type u)) (i := ⟨i, rfl⟩) }
  obtain ⟨φ⟩ : Nonempty (P ≅ M) := (Mfld.nonempty_iso_iff P M).2 ⟨e'.trans e⟩
  let g : MfldOp.Fam.push Y α ≅ MfldOp.Fam.singleObj M :=
    eqToIso hpush ≪≫ (MfldOp.Fam.single n).mapIso φ
  refine ⟨_, CoherentNerve.isCoCartesianEdge_ofNerve_app_mk₁ (MfldOp.Fam.indexFunctor n)
    (MfldOp.Fam.isConstantOnEdges_indexFunctor n) (MfldOp.proj n) (fun _ _ => rfl) _
    ((MfldOp.Fam.isStrictlyCoCartesian_pushHom Y α).comp_iso g), ?_, ?_⟩
  · rw [MfldOp.δ_one_ofNerve_app_mk₁]
    rfl
  · exact (MfldOp.δ_zero_ofNerve_app_mk₁ _).trans (MfldOp.ofNerve_app_family (MfldOp.pt M))

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} [hq : IsSymmetricMonoidal q]
  {F G : MfldOp.{u} n ⟶ V} {h : MfldOp.{u} n ⊗ Δ[1] ⟶ V}

/-- A transformation between symmetric monoidal functors that is invertible at finitely many
manifolds is invertible at their disjoint union. -/
theorem isEquivalenceEdge_track_pt_of_sigma (hF : IsSymMonFunctor (MfldOp.proj n) q F)
    (hG : IsSymMonFunctor (MfldOp.proj n) q G) (h₀ : ι₀ ≫ h = F) (h₁ : ι₁ ≫ h = G)
    (hb : h ≫ q = fst _ _ ≫ MfldOp.proj n) {k : ℕ} (X : Fin k → Mfld.{u} n) {M : Mfld.{u} n}
    (e : (Σ i, (X i : Type u)) ≃ₜ (M : Type u))
    (H : ∀ i, IsEquivalenceEdge_o (Edge.mk' (track h (MfldOp.pt (X i))))) :
    IsEquivalenceEdge_o (Edge.mk' (track h (MfldOp.pt M))) := by
  obtain ⟨a, hac, ha₁, ha₀⟩ := exists_isCoCartesianEdge_union X e
  refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) (congrArg (track h) ha₀)
    (isEquivalenceEdge_track_of_edge hF hG h₀ h₁ hb hac
      (isEquivalenceEdge_track_vertex hF hG h₀ h₁ hb _ ?_))
  rw [ha₁]
  exact H

/-- A transformation between excisive functors that is invertible at the two pieces and at the
collar of a collar-gluing is invertible at the glued manifold. -/
theorem isEquivalenceEdge_track_pt_of_collarGluing (hF : IsExcisive n q F)
    (hG : IsExcisive n q G) (h₀ : ι₀ ≫ h = F) (h₁ : ι₁ ≫ h = G)
    (hb : h ≫ q = fst _ _ ≫ MfldOp.proj n) {M : Mfld.{u} n} (f : C(M, ℝ))
    (hf : IsCollarGluing n f) (hl : IsFinitaryManifold n (f ⁻¹' Ico (-1 : ℝ) 1))
    (hr : IsFinitaryManifold n (f ⁻¹' Ioc (-1 : ℝ) 1))
    (hc : IsFinitaryManifold n ((f ⁻¹' {(0 : ℝ)}) × ℝ))
    (Hl : IsEquivalenceEdge_o (Edge.mk' (track h
      (MfldOp.pt (⟨TopCat.of (f ⁻¹' Ico (-1 : ℝ) 1), hl⟩ : Mfld.{u} n)))))
    (Hr : IsEquivalenceEdge_o (Edge.mk' (track h
      (MfldOp.pt (⟨TopCat.of (f ⁻¹' Ioc (-1 : ℝ) 1), hr⟩ : Mfld.{u} n)))))
    (Hc : IsEquivalenceEdge_o (Edge.mk' (track h
      (MfldOp.pt (⟨TopCat.of ((f ⁻¹' {(0 : ℝ)}) × ℝ), hc⟩ : Mfld.{u} n))))) :
    IsEquivalenceEdge_o (Edge.mk' (track h (MfldOp.pt M))) := by
  refine isEquivalenceEdge_track_pt_of_preimages hF hG h₀ h₁ hb f hf hl hr hc fun U => ?_
  obtain ⟨k, I, hI, hd, hU⟩ := U.down.2.1
  have flip : ∀ r : ℝ, (-f) ⁻¹' Ico (-1 : ℝ) (-r) = f ⁻¹' Ioc r 1 := fun r => Set.ext fun x => by
    simp only [Set.mem_preimage, mem_Ioc, mem_Ico, ContinuousMap.coe_neg, Pi.neg_apply,
      neg_le_neg_iff, neg_lt_neg_iff, and_comm]
  have hpiece : ∀ i, ∃ N : Mfld.{u} n, IsEquivalenceEdge_o (Edge.mk' (track h (MfldOp.pt N))) ∧
      Nonempty ((N : Type u) ≃ₜ f ⁻¹' I i) := by
    intro i
    rcases hI i with ⟨a, ha, ha', e⟩ | ⟨a, b, ha, hab, hb', e⟩ | ⟨b, hb₁, hb₂, e⟩ <;> rw [e]
    · exact ⟨_, Hl, hf.nonempty_homeomorph_preimage_Ico ha ha'⟩
    · exact ⟨_, Hc, ⟨hf.nonempty_homeomorph_prod_real.some.symm.trans
        (hf.nonempty_homeomorph_preimage_Ioo ha hab hb').some⟩⟩
    · have e₁ : f ⁻¹' Ioc (-1 : ℝ) 1 = (-f) ⁻¹' Ico (-1 : ℝ) 1 := by rw [← flip, neg_neg]
      exact ⟨_, Hr, ⟨(Homeomorph.setCongr e₁).trans
        ((hf.neg.nonempty_homeomorph_preimage_Ico (a := -b) (by linarith) (by linarith)).some.trans
          (Homeomorph.setCongr (flip b)))⟩⟩
  choose N hN e using hpiece
  let W : Fin k → Set (f ⁻¹' U.down.1) := fun i => Subtype.val ⁻¹' (f ⁻¹' I i)
  have hW : ∀ i, IsOpen (W i) := fun i =>
    (IsExcisive.isOpen_preimage_of_isCollarInterval hf.2.1 (hI i)).preimage continuous_subtype_val
  have hsub : ∀ i, f ⁻¹' I i ⊆ f ⁻¹' U.down.1 := fun i x hx =>
    hU ▸ mem_iUnion.2 ⟨i, hx⟩
  let φ : ∀ i, (N i).1 → f ⁻¹' U.down.1 := fun i x =>
    Set.inclusion (hsub i) ((e i).some x)
  have hφ : ∀ i, Topology.IsOpenEmbedding (φ i) := fun i =>
    .comp ⟨Topology.IsEmbedding.inclusion (hsub i), by
      rw [Set.range_inclusion]; exact hW i⟩ (e i).some.isOpenEmbedding
  have hbij : Function.Bijective fun x : Σ i, (N i : Type u) => φ x.1 x.2 := by
    constructor
    · rintro ⟨i, x⟩ ⟨j, y⟩ hxy
      obtain rfl : i = j := by_contra fun hij => Set.disjoint_left.1 ((hd hij).preimage f)
        ((e i).some x).2 (congrArg Subtype.val hxy ▸ ((e j).some y).2)
      exact congrArg (Sigma.mk i) ((hφ i).injective hxy)
    · rintro ⟨x, hx⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hU ▸ hx : f x ∈ ⋃ j, I j)
      refine ⟨⟨i, (e i).some.symm ⟨x, hi⟩⟩, Subtype.ext ?_⟩
      have hx' := congrArg Subtype.val ((e i).some.apply_symm_apply ⟨x, hi⟩)
      exact hx'
  exact isEquivalenceEdge_track_pt_of_sigma hF.1 hG.1 h₀ h₁ hb N
    (Equiv.toHomeomorphOfContinuousOpen (Equiv.ofBijective _ hbij)
      (continuous_sigma fun i => (hφ i).continuous)
      (isOpenMap_sigma.2 fun i => (hφ i).isOpenMap)) hN

end HomologyTheories

end
