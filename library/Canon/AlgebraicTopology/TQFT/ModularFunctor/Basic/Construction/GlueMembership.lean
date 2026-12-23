import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Defs

noncomputable section
open CategoryTheory Geometry Geometry.SimplicialComplex Set Topology TensorProduct
open ExtendedSurface ModularFunctor.LabelSet

namespace DijkgraafWitten

variable (n : ℕ) [NeZero n]

namespace GlueMembership

variable {n}

lemma vtx0_swap : ((vtx 0 : stdPLCircle) : Fin (2 + 1) →₀ ℝ) =
    Finsupp.equivMapDomain (Equiv.swap 1 2) ((vtx 0 : stdPLCircle) : Fin (2 + 1) →₀ ℝ) := by
  show Finsupp.single 0 1 = Finsupp.equivMapDomain (Equiv.swap 1 2) (Finsupp.single 0 1)
  rw [Finsupp.equivMapDomain_single]
  rfl

/-- the two base points of a glued pair have the same image in Z -/
lemma q_bp_tau (Y : ExtendedSurface) (τ : Equiv.Perm Y.boundaryIndex) (Z : ExtendedSurface)
    (e : Z.carrier ≃ₜ Y.GluedSpace τ) (i : Y.boundaryIndex) (hi : τ i ≠ i) (hτ : τ (τ i) = i) :
    qmap Y τ Z e (bp Y (τ i)) = qmap Y τ Z e (bp Y i) := by
  show e.symm (Quot.mk _ _) = e.symm (Quot.mk _ _)
  congr 1
  exact (Quot.sound ⟨i, ⟨hi, hτ⟩, vtx 0, vtx 0, vtx0_swap, rfl, rfl⟩).symm

/-- an unglued base point goes to a base point of Z -/
lemma q_bp_fix (Y : ExtendedSurface) (τ : Equiv.Perm Y.boundaryIndex) (Z : ExtendedSurface)
    (e : Z.carrier ≃ₜ Y.GluedSpace τ) (i : Y.boundaryIndex) (j : Z.boundaryIndex)
    (h : ∀ t, e (Z.param j t) = Y.gluingMap τ (Y.param i t)) :
    qmap Y τ Z e (bp Y i) = bp Z j := by
  show e.symm (Y.gluingMap τ (Y.param i (vtx 0))) = Z.param j (vtx 0)
  rw [← h, e.symm_apply_apply]

lemma q_paramC (hs : SurfTop) (Y : ExtendedSurface) (τ : Equiv.Perm Y.boundaryIndex)
    (Z : ExtendedSurface) (e : Z.carrier ≃ₜ Y.GluedSpace τ) (i : Y.boundaryIndex)
    (j : Z.boundaryIndex) (h : ∀ t, e (Z.param j t) = Y.gluingMap τ (Y.param i t)) :
    (qmap Y τ Z e).comp (paramC Y i) = paramC Z j := by
  ext t
  rw [ContinuousMap.comp_apply, paramC_apply hs, paramC_apply hs]
  show e.symm (Y.gluingMap τ (Y.param i t)) = Z.param j t
  rw [← h, e.symm_apply_apply]

/-- the character of g ∘ q on (Y, m) is the character of g on Z -/
lemma wt_comp (hs : SurfTop) (hg : GlueIdx) (Y : ExtendedSurface) (τ : Equiv.Perm Y.boundaryIndex)
    (Z : LES n) (e : Z.toExtendedSurface.carrier ≃ₜ Y.GluedSpace τ)
    (he : Y.IsGluingVia τ Z.toExtendedSurface e) (m : Y.GluingLabelings τ Z e)
    (g : Z.toExtendedSurface.carrier → ZMod n) :
    wt n ⟨Y, m.1⟩ (g ∘ qmap Y τ Z.toExtendedSurface e) = wt n Z g := by
  classical
  obtain ⟨σ, hσ⟩ := hg Y τ Z.toExtendedSurface e he
  have : Fintype Y.boundaryIndex := @Fintype.ofFinite _ (hs Y).2.2.2.1
  have : Fintype Z.toExtendedSurface.boundaryIndex :=
    @Fintype.ofFinite _ (hs Z.toExtendedSurface).2.2.2.1
  set q := qmap Y τ Z.toExtendedSurface e
  set f : Y.boundaryIndex → ℂ := fun i => chi n (m.1 i).2 (g (q (bp Y i))) with hf
  have hwt : wt n ⟨Y, m.1⟩ (g ∘ q) = ∏ i, f i := finprod_eq_prod_of_fintype _
  rw [hwt, wt, finprod_eq_prod_of_fintype,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => τ i = i)]
  have hglued : ∏ i ∈ Finset.univ.filter (fun i => ¬ τ i = i), f i = 1 := by
    refine Finset.prod_involution (fun i _ => τ i) (fun i hi => ?_) (fun i hi _ => ?_)
      (fun i hi => ?_) (fun i _ => he.1 i)
    · have hi' : τ i ≠ i := (Finset.mem_filter.1 hi).2
      simp only [hf]
      rw [q_bp_tau Y τ _ e i hi' (he.1 i), m.2.1 i hi']
      show chi n (m.1 i).2 _ * chi n (-(m.1 i)).2 _ = 1
      rw [Prod.snd_neg, mul_comm, chi_neg_mul]
    · exact (Finset.mem_filter.1 hi).2
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => ?_⟩
      have hi' : τ i ≠ i := (Finset.mem_filter.1 hi).2
      exact hi' ((he.1 i).symm.trans h).symm
  rw [hglued, mul_one, Finset.prod_subtype (Finset.univ.filter (fun i => τ i = i))
    (p := fun i => τ i = i) (fun i => by simp)]
  refine Fintype.prod_equiv σ _ _ (fun i => ?_)
  simp only [hf]
  rw [m.2.2 (σ i) i.1 i.2 (hσ i), q_bp_fix Y τ _ e i.1 (σ i) (hσ i)]

end GlueMembership

namespace GlueMembership
theorem glueMem (h1 : SurfTop) (h2 : GlueIdx) : GlueMem n := by
  intro Y τ Z e he m φ hφ
  obtain ⟨σ, hσ⟩ := h2 Y τ Z.toExtendedSurface e he
  refine ⟨fun ρ g => ?_, fun ρ j hj => ?_⟩
  · rw [res_apply, res_apply, map_add, pull_cob, hφ.equiv, wt_comp h1 h2 Y τ Z e he m g]
  · rw [res_apply]
    obtain ⟨i, rfl⟩ := σ.surjective j
    refine hφ.supp _ i.1 (fun h => hj ?_)
    change hol Y i.1 _ = (m.1 i.1).1 at h
    rw [m.2.2 (σ i) i.1 i.2 (hσ i)] at h
    rw [← h, hol, hol, ← pull_comp, q_paramC h1 Y τ _ e i.1 (σ i) (hσ i)]

end GlueMembership

end DijkgraafWitten
