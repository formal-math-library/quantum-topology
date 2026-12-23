/-
A small part of the disks over a B-manifold.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Existence.SmallSlices
import Canon.Bridge.Proofs.InfinityCat.SiftedShapes
import Canon.Bridge.Proofs.InfinityCat.SliceTrivialFibration
import Canon.Bridge.Proofs.StratifiedFactorization.MemberSlices
import Canon.Bridge.Proofs.StratifiedFactorization.OneMemberFamilies
import Canon.HomologyTheories.Proofs.Small.SiftedRetract
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.OverVertexFibration

/-!
# A small part of the disks over a B-manifold

Whether a `B`-manifold is a disk only depends on its singular manifold, so forgetting the
structures is a trivial fibration from the disks over `M` to those over its singular manifold `X`.
A disk with an open embedding in `X` is determined up to isomorphism by the image, so the latter
have a small right anodyne full part, and a section carries it to the former.

## Main results

* `BManifold.mem_diskFamilies_of_fibreBase_eq`: being a disk depends on the manifold alone.
* `BManifold.exists_small_rightAnodyne_memberDiskSlice`.
-/

open CategoryTheory Simplicial Opposite InfinityCat Topology MorphismProperty
open SSet.overVertex (mapTo mapTo_forget)

noncomputable section

namespace BManifold

variable {B : CategoryOfBasics} {P : ∀ (X : Type) [TopologicalSpace X], Prop}

/-- Two `B`-manifolds with one singular manifold are disks together. -/
theorem mem_isDisk_of_forget_eq {X X' : BManifold B}
    (h : (BManifold.forget B).app (op ⦋0⦌) X = (BManifold.forget B).app (op ⦋0⦌) X')
    (hX : X ∈ IsDisk B) : X' ∈ IsDisk B := by
  have e : X.space = X'.space := congrArg snglrNerve.space h
  simp only [IsDisk, Set.mem_ofPred_eq] at hX ⊢
  rwa [← e]

/-- Two families with one family of singular manifolds are families of disks together. -/
theorem mem_diskFamilies_of_fibreBase_eq {u u' : (mfldTensor B P) _⦋0⦌} (h : u.base = u'.base)
    (hu : u ∈ diskFamilies B P) : u' ∈ diskFamilies B P := by
  intro m hm
  have hm' : snglrMarkedNerve.forget.app _ m = snglrTensorNerve.map (𝟙 _) u.base :=
    hm.trans (congrArg _ h.symm)
  exact mem_isDisk_of_forget_eq ((u.over _ m hm').trans (u'.over _ m hm).symm) (hu m hm')

variable (B P) in
/-- The families over `⟨1⟩` of singular manifolds that underlie disks. -/
def IsDiskBase (v : (fibre snglrTensorNerve.proj (NFin.pt.{1} 1) : SSet.{1}) _⦋0⦌) : Prop :=
  ∃ u : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌,
    (fibreBase (forgetOn B P) 1).app _ u = v ∧ u.1 ∈ diskFamilies B P

/-- A family over `⟨1⟩` is a disk exactly when its family of singular manifolds underlies one. -/
theorem mem_diskFamilies_iff_isDiskBase (u : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌) :
    u.1 ∈ diskFamilies B P ↔ IsDiskBase B P ((fibreBase (forgetOn B P) 1).app _ u) :=
  ⟨fun h => ⟨u, rfl, h⟩, fun ⟨_, h, h'⟩ =>
    mem_diskFamilies_of_fibreBase_eq (congrArg Subtype.val h) h'⟩

variable (B P) in
/-- The disks over the singular manifold of an object, in the slim slice. -/
abbrev baseDiskSlice (X : (fibre snglrTensorNerve.proj (NFin.pt.{1} 1) : SSet.{1}) _⦋0⦌) :
    (SSet.overVertex X).Subcomplex :=
  (SSet.overVertex X).fullSubcomplex_o fun v => IsDiskBase B P ((SSet.overVertex.forget X).app _ v)

/-- The disks over an object are those over its singular manifold with a structure. -/
theorem memberDiskSlice_eq_preimage (M : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌) :
    memberDiskSlice M =
      (baseDiskSlice B P ((fibreBase (forgetOn B P) 1).app _ M)).preimage
        (mapTo (fibreBase (forgetOn B P) 1) M) := by
  let p := fibreBase (forgetOn B P) 1
  rw [baseDiskSlice, SSet.preimage_fullSubcomplex]
  refine Subfunctor.ext (funext fun a => Set.ext fun σ => ?_)
  obtain ⟨a⟩ := a
  have key : ∀ θ : ⦋0⦌ ⟶ a,
      (mfldTensor B P).map θ.op ((SSet.overVertex.forget M).app (op a) σ).1 ∈ diskFamilies B P ↔
        IsDiskBase B P ((SSet.overVertex.forget _).app _
          ((mapTo p M).app _ ((SSet.overVertex M).map θ.op σ))) := fun θ => by
    refine Iff.trans ?_ ((mem_diskFamilies_iff_isDiskBase
      ((SSet.overVertex.forget M).app _ ((SSet.overVertex M).map θ.op σ))).trans ?_)
    · have h := NatTrans.naturality_apply (SSet.overVertex.forget M) θ.op σ
      exact iff_of_eq (congrArg (· ∈ diskFamilies B P) (congrArg Subtype.val h).symm)
    exact iff_of_eq (congrArg (IsDiskBase B P)
      (ConcreteCategory.congr_hom (congr_app (mapTo_forget p M) _) _).symm)
  constructor
  · exact fun h i => (key _).1 (h _)
  · intro h θ
    have e : θ = SimplexCategory.const ⦋0⦌ a (θ.toOrderHom 0) := by
      ext k : 3
      exact congrArg θ.toOrderHom (Subsingleton.elim (α := Fin 1) _ _)
    rw [e]
    exact (key _).2 (h _)

/-- The disks over the singular manifold of an object have a small part which is a retract by a
right anodyne inclusion. -/
theorem exists_small_rightAnodyne_baseDiskSlice
    [SSet.Quasicategory (fibre snglrTensorNerve.proj (NFin.pt.{1} 1) : SSet.{1})]
    (X : (fibre snglrTensorNerve.proj (NFin.pt.{1} 1) : SSet.{1}) _⦋0⦌) :
    ∃ (K : SSet.{1}) (i : K ⟶ (baseDiskSlice B P X : SSet.{1})),
      (∀ m, Small.{0} (K.obj m)) ∧ SSet.rightAnodyne i ∧ ∃ r, i ≫ r = 𝟙 K := by
  let U : SSet.{1} := fibre snglrTensorNerve.proj (NFin.pt.{1} 1)
  let pt₁ : SnglrInfty → U _⦋0⦌ := fun D =>
    singleNerve.app (op ⦋0⦌) (nerveEquiv.symm D)
  let N := fibreMember X
  let Q : Set N.space.carrier → SnglrInfty → Prop := fun S D =>
    IsDiskBase B P (pt₁ D) ∧ ∃ f : D ⟶ N, Set.range f.1 = S
  let I := {S : Set N.space.carrier // ∃ D, Q S D}
  let D : I → SnglrInfty := fun S => S.2.choose
  have := SSet.quasicategory_overVertex (X := U) X
  let W : SSet.{1} := baseDiskSlice B P X
  have : SSet.Quasicategory W := SSet.quasicategory_fullSubcomplex _
  let R : W _⦋0⦌ → Prop := fun v => ∃ S, (SSet.overVertex.forget X).app _ v.1 = pt₁ (D S)
  suffices hR : ∀ v, ∃ (w : W _⦋0⦌) (e : SSet.Edge v w), R w ∧ SSet.IsEquivalenceEdge_o e by
    refine ⟨W.fullSubcomplex_o R, _, fun m => ?_, SSet.rightAnodyne_fullSubcomplex_ι hR,
      HomologyTheories.exists_retraction_fullSubcomplex hR⟩
    refine CoherentNerve.small_of_forall_obj_mem
      (C := SnglrFam) (m := op ⦋m.unop.len + 1⦌) (ι := Option I)
      (fun o => singleFunctor.obj (o.elim N D)) (fun t => t.1.1.1.1)
      (fun t t' e => Subtype.ext (Subtype.ext (Subtype.ext (Subtype.ext e)))) fun t a => ?_
    induction a using Fin.lastCases with
    | last =>
      exact ⟨none, ((congrArg (fun z : U _⦋0⦌ => SSet.coneSlice.point z.1) t.1.1.2).trans
        (congrArg (fun z : U _⦋0⦌ => SSet.coneSlice.point z.1)
          (eq_singleNerve_fibreMember X))).symm⟩
    | cast a =>
      obtain ⟨S, hS⟩ := t.2 a
      exact ⟨some S, (congrArg (fun z : U _⦋0⦌ => SSet.coneSlice.point z.1) hS).symm⟩
  intro v
  let y := (SSet.overVertex.forget X).app _ v.1
  have hy : y = pt₁ (fibreMember y) := eq_singleNerve_fibreMember y
  obtain ⟨f⟩ := nonempty_hom_of_edge (SSet.Edge.mk v.1.1
    (SSet.overVertex.forget_app_eq_δ v.1).symm
    (((congrArg (fun φ => U.map (Quiver.Hom.op φ) v.1.1)
      (show SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last _) by
        ext i : 3
        fin_cases i
        rfl))).trans v.1.2) : SSet.Edge y X)
  have hyD : IsDiskBase B P y := SSet.prop_of_mem_fullSubcomplex
    (P := fun z => IsDiskBase B P ((SSet.overVertex.forget X).app _ z)) v.2
  let S : I := ⟨Set.range f.1, fibreMember y, by rwa [← hy], f, rfl⟩
  obtain ⟨hS, g, hg⟩ := S.2.choose_spec
  obtain ⟨u⟩ := nonempty_iso_of_range_eq g f hg
  obtain ⟨h₁⟩ := (nerve.nonempty_compStruct_iff u.hom u.inv (𝟙 _)).2 u.hom_inv_id
  obtain ⟨h₂⟩ := (nerve.nonempty_compStruct_iff u.inv u.hom (𝟙 _)).2 u.inv_hom_id
  rw [nerve.edgeMk_id] at h₁ h₂
  let J : (nerve.edgeMk u.hom).InvStruct := ⟨nerve.edgeMk u.inv, h₁, h₂⟩
  let e₁ : SSet.Edge (pt₁ (D S)) y :=
    SSet.Edge.mk ((nerve.edgeMk u.hom).map singleNerve).edge
      ((nerve.edgeMk u.hom).map singleNerve).src_eq
      (((nerve.edgeMk u.hom).map singleNerve).tgt_eq.trans hy.symm)
  have he₁ : SSet.IsEquivalenceEdge_o e₁ :=
    SSet.isEquivalenceEdge_of_edge_eq (e := (nerve.edgeMk u.hom).map singleNerve) (e' := e₁)
      rfl ⟨J.map singleNerve⟩
  have hr := SSet.isRightFibration_overVertex_forget (X := U) X
  obtain ⟨z, e, he⟩ := hr.exists_edge_lift_tgt v.1 e₁
  obtain ⟨K⟩ := hr.isEquivalenceEdge_of_map e
    (SSet.isEquivalenceEdge_of_edge_eq (e := e₁) (e' := e.map (SSet.overVertex.forget X))
      he.symm he₁)
  have hz : (SSet.overVertex.forget X).app _ z = pt₁ (D S) :=
    (e.map (SSet.overVertex.forget X)).src_eq.symm.trans ((congrArg (U.δ 1) he).trans e₁.src_eq)
  let w : W _⦋0⦌ :=
    ⟨z, SSet.mem_fullSubcomplex_of_prop ((congrArg (IsDiskBase B P) hz).mpr hS)⟩
  obtain ⟨c, hc⟩ := SSet.exists_edge_fullSubcomplex (x := v) (y := w) K.inv
  refine ⟨w, c, ⟨S, hz⟩, SSet.isEquivalenceEdge_fullSubcomplex c ?_⟩
  exact SSet.isEquivalenceEdge_of_edge_eq (e := K.inv) hc.symm ⟨⟨e, K.invHomId, K.homInvId⟩⟩

/-- Forgetting the structures is a trivial fibration between the disks over an object and those
over its singular manifold. -/
theorem rlp_monomorphisms_fromPreimage_baseDiskSlice
    (hf : InfinityCat.IsRightFibration (forgetOn B P))
    (M : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌) :
    (monomorphisms SSet.{1}).rlp
      ((baseDiskSlice B P ((fibreBase (forgetOn B P) 1).app _ M)).fromPreimage
        (mapTo (fibreBase (forgetOn B P) 1) M)) := by
  let p := fibreBase (forgetOn B P) 1
  let T : (SSet.overVertex (p.app _ M)).Subcomplex := baseDiskSlice B P (p.app _ M)
  intro A A' j hj
  refine ⟨fun {a b} sq => ?_⟩
  have := SSet.trivialFibrations_mapTo (fibreBase_isRightFibration _ hf) M j hj
  have sq' : CommSq (a ≫ (T.preimage (mapTo p M)).ι) j (mapTo p M) (b ≫ T.ι) := ⟨by
    rw [Category.assoc, ← T.fromPreimage_ι (mapTo p M), ← Category.assoc, sq.w, Category.assoc]⟩
  refine ⟨⟨{ l := SSet.Subcomplex.lift sq'.lift ?_, fac_left := ?_, fac_right := ?_ }⟩⟩
  · rintro m _ ⟨x, rfl⟩
    exact (congrArg (· ∈ T.obj m)
      (ConcreteCategory.congr_hom (congr_app sq'.fac_right m) x)).mpr (b.app m x).2
  · refine (cancel_mono (T.preimage (mapTo p M)).ι).1 ?_
    exact (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (SSet.Subcomplex.lift_ι _ _)).trans sq'.fac_left)
  · refine (cancel_mono T.ι).1 ?_
    rw [Category.assoc, T.fromPreimage_ι (mapTo p M), ← Category.assoc]
    exact (congrArg (· ≫ mapTo p M) (SSet.Subcomplex.lift_ι _ _)).trans sq'.fac_right

/-- The disks over a `B`-manifold have a small part whose inclusion is right anodyne. -/
theorem exists_small_rightAnodyne_memberDiskSlice
    [SSet.Quasicategory (fibre snglrTensorNerve.proj (NFin.pt.{1} 1) : SSet.{1})]
    (hf : InfinityCat.IsRightFibration (forgetOn B P))
    (M : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌) :
    ∃ (K : SSet.{1}) (i : K ⟶ (memberDiskSlice M : SSet.{1})),
      (∀ m, Small.{0} (K.obj m)) ∧ SSet.rightAnodyne i := by
  let p := fibreBase (forgetOn B P) 1
  let T : (SSet.overVertex (p.app _ M)).Subcomplex := baseDiskSlice B P (p.app _ M)
  obtain ⟨K, i, hK, hi, -⟩ := exists_small_rightAnodyne_baseDiskSlice (B := B) (p.app _ M)
  rw [memberDiskSlice_eq_preimage]
  have hT : (monomorphisms SSet.{1}).rlp (T.fromPreimage (mapTo p M)) :=
    rlp_monomorphisms_fromPreimage_baseDiskSlice hf M
  have := hT (⊥ : (T : SSet.{1}).Subcomplex).ι (inferInstance : Mono _)
  have sq₀ : CommSq (SSet.Subcomplex.isInitialBot.to _) (⊥ : (T : SSet.{1}).Subcomplex).ι
      (T.fromPreimage (mapTo p M)) (𝟙 _) := ⟨SSet.Subcomplex.isInitialBot.hom_ext _ _⟩
  exact ⟨K, i ≫ sq₀.lift, hK,
    SSet.rightAnodyne.comp_mem _ _ hi (SSet.rightAnodyne_of_section hT sq₀.fac_right)⟩

end BManifold

end
