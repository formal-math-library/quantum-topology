/-
A small full part of the disks over a manifold.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Existence.SmallSlices
import Canon.FactorizationHomology.Basic
import Canon.FactorizationHomology.Models.DisksOver
import Canon.HomologyTheories.Proofs.Small.MemberSlices
import Canon.HomologyTheories.Proofs.Small.SiftedRetract
import Canon.Lemmas.InfinityCat.NerveInnerFibration

/-!
# A small full part of the disks over a manifold

The disjoint unions of finitely many copies of `ℝ^n` have a small set of representatives up to
homeomorphism.  As the projection of a slice is a right fibration, every object of the disks over
a manifold is equivalent to one over a representative, and the full part on these objects is
small, right anodyne and a retract.

## Main results

* `HomologyTheories.exists_small_diskRepresentatives`
* `HomologyTheories.exists_equivalenceEdge_of_iso`
* `HomologyTheories.exists_small_retract_memberSlice`
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat FactorizationHomology
open FactorizationHomology.IsFactorizationHomology (mfldVertex)
open SSet.overVertex (forget)

noncomputable section

namespace HomologyTheories

variable {n : ℕ}

/-- The disjoint unions of finitely many copies of `ℝ^n` among the finitary manifolds have a
small set of representatives up to isomorphism. -/
theorem exists_small_diskRepresentatives (n : ℕ) :
    ∃ (ι : Type u) (S : ι → Mfld.{u} n),
      (∀ i, ∃ m : ℕ, Nonempty ((S i : Type u) ≃ₜ Fin m × EuclideanSpace ℝ (Fin n))) ∧
      ∀ D : Mfld.{u} n, (∃ m : ℕ, Nonempty ((D : Type u) ≃ₜ Fin m × EuclideanSpace ℝ (Fin n))) →
        ∃ i, Nonempty (S i ≅ D) := by
  let T := {m : ℕ // ∃ D : Mfld.{u} n,
    Nonempty ((D : Type u) ≃ₜ Fin m × EuclideanSpace ℝ (Fin n))}
  refine ⟨ULift.{u} T, fun i => i.down.2.choose, fun i => ⟨_, i.down.2.choose_spec⟩,
    fun D hD => ?_⟩
  obtain ⟨m, hm⟩ := hD
  let i : T := ⟨m, D, hm⟩
  exact ⟨⟨i⟩, (Mfld.nonempty_iso_iff _ _).2 ⟨i.2.choose_spec.some.trans hm.some.symm⟩⟩

/-- The edge of an isomorphism of finitary manifolds is an equivalence in the underlying
∞-category of `MfldOp n`. -/
theorem exists_equivalenceEdge_of_iso {A B : Mfld.{u} n} (e : A ≅ B) :
    ∃ f : SSet.Edge (mfldVertex n A) (mfldVertex n B), SSet.IsEquivalenceEdge_o f := by
  obtain ⟨h₁⟩ := (nerve.nonempty_compStruct_iff e.hom e.inv (𝟙 A)).2 e.hom_inv_id
  obtain ⟨h₂⟩ := (nerve.nonempty_compStruct_iff e.inv e.hom (𝟙 B)).2 e.inv_hom_id
  rw [nerve.edgeMk_id] at h₁ h₂
  have hv : ∀ D : Mfld.{u} n,
      (MfldOp.ofNerveUnderlying n).app (op ⦋0⦌) (nerveEquiv.symm D) = mfldVertex n D :=
    fun D => Subtype.ext rfl
  let I : (nerve.edgeMk e.hom).InvStruct := ⟨nerve.edgeMk e.inv, h₁, h₂⟩
  refine ⟨SSet.Edge.mk ((nerve.edgeMk e.hom).map (MfldOp.ofNerveUnderlying n)).edge
    (((nerve.edgeMk e.hom).map (MfldOp.ofNerveUnderlying n)).src_eq.trans (hv A))
    (((nerve.edgeMk e.hom).map (MfldOp.ofNerveUnderlying n)).tgt_eq.trans (hv B)),
    SSet.isEquivalenceEdge_of_edge_eq rfl ⟨I.map (MfldOp.ofNerveUnderlying n)⟩⟩

/-- The vertex of a family that lies over the pointed set `⟨1⟩` is the vertex of a manifold. -/
theorem exists_eq_mfldVertex (v : (underlying (MfldOp.proj.{u} n) : SSet.{u + 1}) _⦋0⦌) :
    ∃ D : Mfld.{u} n, v = mfldVertex n D := by
  have h := congrArg (fun σ : NFin.{u + 1} _⦋0⦌ => (ComposableArrows.left σ).card)
    ((vertex_mem_fibre_iff _ _ _).1 v.2)
  obtain ⟨k, M, hk⟩ : ∃ (k : ℕ) (M : Fin k → Mfld.{u} n), MfldOp.family v.1 = ⟨k, M⟩ :=
    ⟨_, _, rfl⟩
  obtain rfl : k = 1 := (congrArg Sigma.fst hk).symm.trans h
  refine ⟨M 0, Subtype.ext (CoherentNerve.vertex_ext (hk.trans ?_))⟩
  exact congrArg (Sigma.mk 1) (funext fun i => congrArg M (Subsingleton.elim i 0))

/-- The disks over a manifold have a small part whose inclusion is right anodyne and has a
retraction. -/
theorem exists_small_retract_memberSlice (M : Mfld.{u} n) :
    ∃ (K : SSet.{u + 1}) (i : K ⟶ (memberSlice M : SSet.{u + 1}))
      (r : (memberSlice M : SSet.{u + 1}) ⟶ K),
      (∀ m, Small.{u} (K.obj m)) ∧ SSet.rightAnodyne i ∧ i ≫ r = 𝟙 K := by
  obtain ⟨ι, S, hS, hrep⟩ := exists_small_diskRepresentatives.{u} n
  let U : SSet.{u + 1} := underlying (MfldOp.proj.{u} n)
  let p : SSet.overVertex (mfldVertex n M) ⟶ U := forget (mfldVertex n M)
  have : SSet.InnerFibration (MfldOp.proj.{u} n) :=
    innerFibration_of_quasicategory_nerve (D := FinPtd.{u + 1}) (MfldOp.proj n)
  have : SSet.Quasicategory U := quasicategory_fibre _ _
  have := SSet.quasicategory_overVertex (X := U) (mfldVertex n M)
  let R := fun v : (SSet.overVertex (mfldVertex n M)) _⦋0⦌ => IsDiskVertex n (p.app _ v).1
  have hfull : memberSlice M = (SSet.overVertex (mfldVertex n M)).fullSubcomplex_o R := by
    rw [memberSlice, disksPart, ← fullSubcomplex_isDiskVertex, SSet.preimage_fullSubcomplex,
      SSet.preimage_fullSubcomplex]
    rfl
  rw [hfull]
  let W : SSet.{u + 1} := (SSet.overVertex (mfldVertex n M)).fullSubcomplex_o R
  have : SSet.Quasicategory W := SSet.quasicategory_fullSubcomplex _
  let P : W _⦋0⦌ → Prop := fun v => ∃ i, p.app _ v.1 = mfldVertex n (S i)
  have hP : ∀ v, ∃ (w : W _⦋0⦌) (e : SSet.Edge v w), P w ∧ SSet.IsEquivalenceEdge_o e := by
    intro v
    obtain ⟨D, hD⟩ := exists_eq_mfldVertex (p.app _ v.1)
    have hD' : ∃ m : ℕ, Nonempty ((D : Type u) ≃ₜ Fin m × EuclideanSpace ℝ (Fin n)) := by
      have h : IsDiskVertex n (p.app _ v.1).1 := SSet.prop_of_mem_fullSubcomplex v.2
      rw [hD] at h
      exact h (0 : Fin 1)
    obtain ⟨i, ⟨f⟩⟩ := hrep D hD'
    obtain ⟨e₀, he₀⟩ := exists_equivalenceEdge_of_iso f
    let e₁ : SSet.Edge (mfldVertex n (S i)) (p.app _ v.1) :=
      SSet.Edge.mk e₀.edge e₀.src_eq (e₀.tgt_eq.trans hD.symm)
    have he₁ : SSet.IsEquivalenceEdge_o e₁ :=
      SSet.isEquivalenceEdge_of_edge_eq (e := e₀) (e' := e₁) rfl he₀
    have hr := SSet.isRightFibration_overVertex_forget (X := U) (mfldVertex n M)
    obtain ⟨z, e, he⟩ := hr.exists_edge_lift_tgt v.1 e₁
    obtain ⟨I⟩ := hr.isEquivalenceEdge_of_map e
      (SSet.isEquivalenceEdge_of_edge_eq (e := e₁) (e' := e.map p) he.symm he₁)
    have hz : p.app _ z = mfldVertex n (S i) :=
      (e.map p).src_eq.symm.trans ((congrArg (U.δ 1) he).trans e₁.src_eq)
    have hzR : R z := (congrArg (fun w : U _⦋0⦌ => IsDiskVertex n w.1) hz).mpr fun _ => hS i
    let w : W _⦋0⦌ := ⟨z, SSet.mem_fullSubcomplex_of_prop hzR⟩
    obtain ⟨g, hg⟩ := SSet.exists_edge_fullSubcomplex (x := v) (y := w) I.inv
    refine ⟨w, g, ⟨i, hz⟩, SSet.isEquivalenceEdge_fullSubcomplex g ?_⟩
    exact SSet.isEquivalenceEdge_of_edge_eq (e := I.inv) hg.symm
      ⟨⟨e, I.invHomId, I.homInvId⟩⟩
  obtain ⟨r, hr⟩ := exists_retraction_fullSubcomplex hP
  refine ⟨W.fullSubcomplex_o P, _, r, fun m => ?_, SSet.rightAnodyne_fullSubcomplex_ι hP, hr⟩
  refine CoherentNerve.small_of_forall_obj_mem
    (C := MfldOp.Fam.{u} n)
    (m := op ⦋m.unop.len + 1⦌) (ι := Option ι)
    (fun o => MfldOp.Fam.singleObj (o.elim M S)) (fun t => t.1.1.1.1)
    (fun t t' e => Subtype.ext (Subtype.ext (Subtype.ext (Subtype.ext e)))) fun t a => ?_
  induction a using Fin.lastCases with
  | last => exact ⟨none, (congrArg (fun z : U _⦋0⦌ => MfldOp.family z.1) t.1.1.2).symm⟩
  | cast a =>
    obtain ⟨i, hi⟩ := t.2 a
    exact ⟨some i, (congrArg (fun z : U _⦋0⦌ => MfldOp.family z.1) hi).symm⟩

end HomologyTheories
