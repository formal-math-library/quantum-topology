/-
The theorem of Ayala and Francis for manifolds built from disks, in every dimension.
-/
import Canon.FactorizationHomology.Statements
import Canon.HomologyTheories.Proofs.Assembly.Equivalence
import Canon.HomologyTheories.Proofs.Assembly.Hypotheses
import Canon.HomologyTheories.Proofs.Descent.Excision
import Canon.HomologyTheories.Proofs.Determination.SmallSlices
import Canon.HomologyTheories.Proofs.General.GluingClosure

/-!
# Factorization homology of manifolds built from disks

A finitary `n`-manifold is built from disks when it lies in every class of finitary manifolds
that contains the disks and is closed under finite disjoint unions and under collar-gluings
with finitary pieces and collar.  At such manifolds a transformation of homology theories that
is invertible on disks is invertible.  So factorization homology and restriction to disks are
an adjoint equivalence in every dimension in which all finitary manifolds are built from disks.
Independently of that hypothesis, factorization homology takes values in homology theories in
every dimension.

## Main results

* `FieldTheoryResults.FactorizationHomology.exists_int`
* `FieldTheoryResults.FactorizationHomology.isEquivalenceEdge_track_pt_of_isBuiltFromDisks`
* `FieldTheoryResults.FactorizationHomology.exists_adjointEquivalence_of_forall_isBuiltFromDisks`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Set
open InfinityCat InfinityCat.Rectification FactorizationHomology HomologyTheories

noncomputable section

namespace FieldTheoryResults.FactorizationHomology

variable {n : ℕ} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} [hq : IsSymmetricMonoidal q]

/-- The finitary manifold `M` lies in every class of finitary `n`-manifolds that contains the
disks, finite disjoint unions of its members, and every glued manifold whose two finitary
pieces and finitary collar it contains. -/
def IsBuiltFromDisks (M : Mfld.{u} n) : Prop :=
  ∀ P : Mfld.{u} n → Prop,
    (∀ D, MfldOp.pt D ∈ (DiskOp.{u} n).obj (op ⦋0⦌) → P D) →
    (∀ {k : ℕ} (X : Fin k → Mfld.{u} n) (N : Mfld.{u} n),
      ((Σ i, (X i : Type u)) ≃ₜ (N : Type u)) → (∀ i, P (X i)) → P N) →
    (∀ (N : Mfld.{u} n) (f : C(N, ℝ)), IsCollarGluing n f →
      ∀ (hl : IsFinitaryManifold n (f ⁻¹' Ico (-1 : ℝ) 1))
        (hr : IsFinitaryManifold n (f ⁻¹' Ioc (-1 : ℝ) 1))
        (hc : IsFinitaryManifold n ((f ⁻¹' {(0 : ℝ)}) × ℝ)),
        P ⟨TopCat.of (f ⁻¹' Ico (-1 : ℝ) 1), hl⟩ → P ⟨TopCat.of (f ⁻¹' Ioc (-1 : ℝ) 1), hr⟩ →
          P ⟨TopCat.of ((f ⁻¹' {(0 : ℝ)}) × ℝ), hc⟩ → P N) →
    P M

/-- A transformation of homology theories that is invertible at the disks is invertible at
every finitary manifold that is built from disks. -/
theorem isEquivalenceEdge_track_pt_of_isBuiltFromDisks {F G : MfldOp.{u} n ⟶ V}
    {h : MfldOp.{u} n ⊗ Δ[1] ⟶ V} (hF : IsExcisive n q F) (hG : IsExcisive n q G)
    (h₀ : ι₀ ≫ h = F) (h₁ : ι₁ ≫ h = G) (hb : h ≫ q = fst _ _ ≫ MfldOp.proj n)
    (hdisk : ∀ x ∈ (DiskOp.{u} n).obj (op ⦋0⦌), IsEquivalenceEdge_o (Edge.mk' (track h x)))
    {M : Mfld.{u} n} (hM : IsBuiltFromDisks M) :
    IsEquivalenceEdge_o (Edge.mk' (track h (MfldOp.pt M))) :=
  hM (fun N => IsEquivalenceEdge_o (Edge.mk' (track h (MfldOp.pt N))))
    (fun _ hD => hdisk _ hD)
    (fun X _ e => isEquivalenceEdge_track_pt_of_sigma hF.1 hG.1 h₀ h₁ hb X e)
    (fun _ f => isEquivalenceEdge_track_pt_of_collarGluing hF hG h₀ h₁ hb f)

/-- Factorization homology is a functor from disk algebras to homology theories in every
dimension: its values are factorization homology and are left Kan extensions from disks. -/
theorem exists_int
    (hV : ∀ K : SSet.{u + 1}, (∀ m, Small.{u} (K.obj m)) → InfinityCat.IsSifted K →
      IsCompatibleWithColimitsOfShape K (𝟙 _) q) :
    ∃ int : AlgDisk n q ⟶ HomologyTheory n q,
      ∀ A (F : MfldOp.{u} n ⟶ V), F = HomologyTheory.toHom n q (int.hom.app _ A) →
        (∀ (M : TopCat.{u}) (hM : IsFinitaryManifold n M),
          IsFactorizationHomology n q A ⟨M, hM⟩ F) ∧ LeftKanExtendedFromDisks n q F := by
  obtain ⟨G, hG, hex, hres⟩ := exists_extension_evalAlgDisk hV
    (fun x _ => exists_small_sifted_rightAnodyne_diskSlice x)
    (isSymMonFunctor_of_forall_hasSectionColimit hq hV) isExcisive_of_leftKanExtendedFromDisks
  obtain ⟨φ, hφ⟩ := exists_toHomologyTheory n q G hG fun A => (hex A).1
  have hval : ∀ A, HomologyTheory.toHom n q (φ.app _ A) = atVertex A ≫ G := fun A =>
    ((congrArg (lift (𝟙 _) (SSet.const A) ≫ ·) hφ).symm.trans
      (lift_const_whiskerLeft_evalHomologyTheory n q φ A)).symm
  refine ⟨ObjectProperty.homMk φ, fun A F hF => ?_⟩
  have hk : LeftKanExtendedFromDisks n q F := by
    rw [hF]
    exact (hval A) ▸ (hex A).2
  refine ⟨fun M hM => isFactorizationHomology_of_restriction_eq hk A ?_ ⟨M, hM⟩, hk⟩
  rw [hF]
  exact ((congrArg ((DiskOp.{u} n).ι ≫ ·) (hval A)).trans (ι_comp_lift_const_comp hres A)).symm

/-- In a dimension in which every finitary manifold is built from disks, factorization
homology and restriction to disks are an adjoint equivalence. -/
theorem exists_adjointEquivalence_of_forall_isBuiltFromDisks
    (hV : ∀ K : SSet.{u + 1}, (∀ m, Small.{u} (K.obj m)) → InfinityCat.IsSifted K →
      IsCompatibleWithColimitsOfShape K (𝟙 _) q)
    (hbuilt : ∀ M : Mfld.{u} n, IsBuiltFromDisks M) :
    ∃ (int : AlgDisk n q ⟶ HomologyTheory n q) (ev : HomologyTheory n q ⟶ AlgDisk n q)
      (adj : InfinityCat.Adjunction int ev),
      (∀ A (F : MfldOp.{u} n ⟶ V), F = HomologyTheory.toHom n q (int.hom.app _ A) →
        (∀ (M : TopCat.{u}) (hM : IsFinitaryManifold n M),
          IsFactorizationHomology n q A ⟨M, hM⟩ F) ∧ LeftKanExtendedFromDisks n q F) ∧
        IsDiskRestriction n q ev ∧ adj.IsAdjointEquivalence :=
  exists_adjointEquivalence_of_determination hV
    (fun x _ => exists_small_sifted_rightAnodyne_diskSlice x)
    (isSymMonFunctor_of_forall_hasSectionColimit hq hV)
    isExcisive_of_leftKanExtendedFromDisks
    (leftKanExtendedFromDisks_of_isExcisive_of_small hV
      (fun x _ => exists_small_sifted_rightAnodyne_diskSlice x)
      (fun _ _ _ hF hG h₀ h₁ hb hdisk M =>
        isEquivalenceEdge_track_pt_of_isBuiltFromDisks hF hG h₀ h₁ hb hdisk (hbuilt M))
      (isSymMonFunctor_of_forall_hasSectionColimit hq hV) isExcisive_of_leftKanExtendedFromDisks)

end FieldTheoryResults.FactorizationHomology

end
