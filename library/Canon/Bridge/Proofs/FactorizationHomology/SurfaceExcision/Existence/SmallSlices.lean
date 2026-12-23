/-
A small full part of the disks over a surface.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Existence.MemberSlices
import Canon.Bridge.Proofs.FactorizationHomology.Agree.FullParts
import Canon.Bridge.Proofs.FactorizationHomology.Finality.HomFibre
import Canon.Bridge.Proofs.InfinityCat.RightFibrationConservative
import Canon.Lemmas.FactorizationHomology.SurfaceExcision.DisjointCover
import Canon.Lemmas.InfinityCat.OperadicNerveSingle
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SliceQuasicategory

/-!
# A small full part of the disks over a surface

Two disjoint unions of as many planes are isomorphic, so the disjoint unions of planes have a
small set of representatives up to isomorphism.  As the projection of a slice is a right
fibration, every object of the disks over a surface is equivalent to one over a representative,
and the part on these objects is small and right anodyne.  So the disks over a family contain a
small simplicial set whose inclusion is right anodyne.

## Main results

* `InfinityCat.IsDisjointUnion.nonempty_iso`
* `CoherentNerve.small_of_forall_obj_mem`
* `FactorizationHomology.Mfld2Op.exists_small_rightAnodyne_memberSlice`
* `FactorizationHomology.Mfld2Op.exists_small_rightAnodyne_disksFibre`
-/

universe w v u

open CategoryTheory Simplicial Opposite Limits InfinityCat

noncomputable section

namespace InfinityCat.IsDisjointUnion

variable {C : Type u} [Category.{v} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {U : C ⥤ Type w}
  {ι : Type} {M : ι → C} {S S' : C} {inc : ∀ i, M i ⟶ S} {inc' : ∀ i, M i ⟶ S'}

/-- Two disjoint unions of one family are isomorphic. -/
theorem nonempty_iso (h : IsDisjointUnion U M S inc) (h' : IsDisjointUnion U M S' inc') :
    Nonempty (S ≅ S') := by
  obtain ⟨f, hf⟩ := h.2.2.2.2 S' inc' h'.1 h'.2.1
  obtain ⟨g, hg⟩ := h'.2.2.2.2 S inc h.1 h.2.1
  exact ⟨⟨f, g, h.hom_ext fun i => by rw [← Category.assoc, hf, hg, Category.comp_id],
    h'.hom_ext fun i => by rw [← Category.assoc, hg, hf, Category.comp_id]⟩⟩

end InfinityCat.IsDisjointUnion

namespace SSet

variable {X Y : SSet.{u}}

/-- The preimage of a full subcomplex is a full subcomplex. -/
theorem preimage_fullSubcomplex (f : Y ⟶ X) (P : X _⦋0⦌ → Prop) :
    (X.fullSubcomplex_o P).preimage f = Y.fullSubcomplex_o fun v => P (f.app _ v) :=
  Subfunctor.ext (funext fun _ => Set.ext fun σ => forall_congr' fun _ =>
    iff_of_eq (congrArg P (NatTrans.naturality_apply f _ σ).symm))

/-- An edge between vertices of a full subcomplex is one of it. -/
theorem exists_edge_fullSubcomplex {R : X _⦋0⦌ → Prop}
    {x y : (X.fullSubcomplex_o R : SSet.{u}) _⦋0⦌} (e : Edge x.1 y.1) :
    ∃ e' : Edge x y, e'.edge.1 = e.edge := by
  refine ⟨Edge.mk ⟨e.edge, fun i => ?_⟩ (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq), rfl⟩
  fin_cases i
  · refine (congrArg R ?_).mpr (prop_of_mem_fullSubcomplex x.2)
    exact Eq.trans (congrArg (fun φ ↦ X.map (Quiver.Hom.op φ) e.edge)
      (show SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ (1 : Fin 2) by
        ext i; fin_cases i; rfl)) e.src_eq
  · refine (congrArg R ?_).mpr (prop_of_mem_fullSubcomplex y.2)
    exact Eq.trans (congrArg (fun φ ↦ X.map (Quiver.Hom.op φ) e.edge)
      (show SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ (0 : Fin 2) by
        ext i; fin_cases i; rfl)) e.tgt_eq

/-- An edge into the image of a vertex under a right fibration lifts to one into the vertex. -/
theorem IsRightFibration_o.exists_edge_lift_tgt {p : Y ⟶ X} (hp : IsRightFibration_o p)
    (y : Y _⦋0⦌) {a : X _⦋0⦌} (e : Edge a (p.app _ y)) :
    ∃ (z : Y _⦋0⦌) (e' : Edge z y), p.app _ e'.edge = e.edge := by
  have := hp 0 1 (by decide)
  have sq : CommSq (SSet.const y) Λ[1, 1].ι p (yonedaEquiv.symm e.edge) := ⟨by
    refine horn.hom_ext' fun j hj => ?_
    obtain rfl : j = 0 := by fin_cases j <;> simp_all
    refine yonedaEquiv.injective ?_
    rw [← Category.assoc (horn.ι 1 0 hj) Λ[1, 1].ι, horn.ι_ι,
      stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, e.tgt_eq, yonedaEquiv_comp]
    exact congrArg (p.app _) (by simp [SSet.const]; rfl)⟩
  obtain ⟨⟨L⟩⟩ := this.sq_hasLift sq
  refine ⟨Y.δ 1 (yonedaEquiv L.l), Edge.mk (yonedaEquiv L.l) rfl ?_,
    (yonedaEquiv_comp L.l p).symm.trans
      ((congrArg yonedaEquiv L.fac_right).trans (Equiv.apply_symm_apply _ _))⟩
  rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι_assoc 1 0 (by decide), L.fac_left,
      yonedaEquiv_comp]
  simp [SSet.const]

end SSet

namespace CoherentNerve

open SSet.coneSlice (value castHom castHom_heq simplex_ext)
open CategoryTheory.SimplicialNerve.HornFilling (pt)

variable {C : Type w} [Category.{v} C] [SimplicialCategory C] {m : SimplexCategoryᵒᵖ}

/-- The simplices of a coherent nerve with objects in a small set form a small set. -/
theorem small_of_forall_obj_mem {T : Type u} {ι : Type v} (g : ι → C)
    (f : T → (SimplicialNerve C).obj m) (hf : Function.Injective f)
    (h : ∀ t a, ∃ i, g i = (f t).obj (pt a)) : Small.{v} T := by
  choose k hk using h
  let F : T → Σ c : Fin (m.unop.len + 1) → ι, ∀ a b (L : ℕ),
      SimplicialNerve.HornFilling.Chain.{v} a b (op ⦋L⦌) →
        (SimplicialCategory.sHom (g (c a)) (g (c b))).obj (op ⦋L⦌) :=
    fun t => ⟨k t, fun a b _ p => castHom (hk t a).symm (hk t b).symm (value (f t) p)⟩
  refine small_of_injective (f := F) fun t t' e => hf ?_
  have hc : k t = k t' := congrArg Sigma.fst e
  refine simplex_ext (fun a => ((hk t a).symm.trans ((congrArg g (congrFun hc a)).trans (hk t' a))))
    fun a b L p => ?_
  refine ((castHom_heq (hk t a).symm (hk t b).symm _).symm.trans ?_).trans
    (castHom_heq (hk t' a).symm (hk t' b).symm _)
  obtain ⟨L⟩ := L
  induction L using SimplexCategory.rec with | mk L => ?_
  exact congr_arg_heq (fun z => z.2 a b L p) e

end CoherentNerve

namespace FactorizationHomology.Mfld2Op

open InfinityCat.OperadicNerve
open SSet.overVertex (forget idVertex)

variable {s : Bool}

theorem injective_map_forget :
    ∀ ⦃A B : Surface.{u} s⦄ (g : A ⟶ B), Function.Injective ((Surface.forget.{u} s).map g) :=
  fun _ _ g => Surface.injective_forget_map g

/-- The edge of an isomorphism of surfaces is an equivalence. -/
theorem exists_equivalenceEdge_of_iso {A B : Surface.{u} s} (e : A ≅ B) :
    ∃ f : SSet.Edge (Mfld2Op.vertex A) (Mfld2Op.vertex B), SSet.IsEquivalenceEdge_o f := by
  let N := ofNerveUnderlying (U := Surface.forget.{u} s) (hC := Surface.continuous_comp.{u} s)
    injective_map_forget
  obtain ⟨h₁⟩ := (nerve.nonempty_compStruct_iff e.hom e.inv (𝟙 A)).2 e.hom_inv_id
  obtain ⟨h₂⟩ := (nerve.nonempty_compStruct_iff e.inv e.hom (𝟙 B)).2 e.inv_hom_id
  rw [nerve.edgeMk_id] at h₁ h₂
  have hv : ∀ D : Surface.{u} s,
      N.app (op ⦋0⦌) (nerveEquiv.symm D) = Mfld2Op.vertex D :=
    fun D => Subtype.ext rfl
  let I : (nerve.edgeMk e.hom).InvStruct := ⟨nerve.edgeMk e.inv, h₁, h₂⟩
  refine ⟨SSet.Edge.mk ((nerve.edgeMk e.hom).map N).edge
    (((nerve.edgeMk e.hom).map N).src_eq.trans (hv A))
    (((nerve.edgeMk e.hom).map N).tgt_eq.trans (hv B)),
    SSet.isEquivalenceEdge_of_edge_eq rfl ⟨I.map N⟩⟩

/-- The disjoint unions of planes have a small set of representatives up to isomorphism. -/
theorem exists_small_representatives (s : Bool) :
    ∃ (ι : Type u) (S : ι → Surface.{u} s), (∀ i, Surface.IsDiskUnion false (S i)) ∧
      ∀ D : Surface.{u} s, Surface.IsDiskUnion false D → ∃ i, Nonempty (S i ≅ D) := by
  let T := {k : ℕ // ∃ (D : Surface.{u} s) (φ : Fin k → (Surface.plane.{u} s ⟶ D)),
    Surface.IsDiskUnion false D ∧
      IsDisjointUnion (Surface.forget.{u} s) (fun _ => Surface.plane.{u} s) D φ}
  refine ⟨ULift.{u} T, fun i => i.down.2.choose, fun i => i.down.2.choose_spec.choose_spec.1,
    fun D hD => ?_⟩
  obtain ⟨k, φ, hφ⟩ := hD.exists_isDisjointUnion
  let i : T := ⟨k, D, φ, hD, hφ⟩
  exact ⟨⟨i⟩, i.2.choose_spec.choose_spec.2.nonempty_iso hφ⟩

/-- The disks over a surface have a small part whose inclusion is right anodyne. -/
theorem exists_small_rightAnodyne_memberSlice (M : Surface.{u} s) :
    ∃ (K : SSet.{u + 1}) (i : K ⟶ (memberSlice M : SSet.{u + 1})),
      (∀ m, Small.{u} (K.obj m)) ∧ SSet.rightAnodyne i := by
  obtain ⟨ι, S, hS, hrep⟩ := exists_small_representatives.{u} s
  let U : SSet.{u + 1} := underlying (Mfld2Op.{u} s).2
  let p : SSet.overVertex (Mfld2Op.vertex M) ⟶ U := forget (Mfld2Op.vertex M)
  have hU : SSet.Quasicategory U :=
    have := (isCoCartesianFibration.{u} s).1
    quasicategory_fibre _ _
  have := SSet.quasicategory_overVertex (X := U) (Mfld2Op.vertex M)
  let R := fun v : (SSet.overVertex (Mfld2Op.vertex M)) _⦋0⦌ => IsDisksVertex s (p.app _ v).1
  have hfull : memberSlice M = (SSet.overVertex (Mfld2Op.vertex M)).fullSubcomplex_o R := by
    rw [memberSlice, disksPart, ← fullSubcomplex_isDisksVertex, SSet.preimage_fullSubcomplex,
      SSet.preimage_fullSubcomplex]
    rfl
  rw [hfull]
  let W : SSet.{u + 1} := (SSet.overVertex (Mfld2Op.vertex M)).fullSubcomplex_o R
  have : SSet.Quasicategory W := SSet.quasicategory_fullSubcomplex _
  let P : W _⦋0⦌ → Prop := fun v => ∃ i, p.app _ v.1 = Mfld2Op.vertex (S i)
  refine ⟨W.fullSubcomplex_o P, _, fun m => ?_, SSet.rightAnodyne_fullSubcomplex_ι fun v => ?_⟩
  · refine CoherentNerve.small_of_forall_obj_mem
      (C := Fam (Surface.forget.{u} s) (Surface.continuous_comp.{u} s))
      (m := op ⦋m.unop.len + 1⦌) (ι := Option ι)
      (fun o => Fam.singleObj _ _ (o.elim M S)) (fun t => t.1.1.1.1)
      (fun t t' e => Subtype.ext (Subtype.ext (Subtype.ext (Subtype.ext e)))) fun t a => ?_
    induction a using Fin.lastCases with
    | last => exact ⟨none, (congrArg (fun z : U _⦋0⦌ => family z.1) t.1.1.2).symm⟩
    | cast a =>
      obtain ⟨i, hi⟩ := t.2 a
      exact ⟨some i, (congrArg (fun z : U _⦋0⦌ => family z.1) hi).symm⟩
  · obtain ⟨D, hD⟩ : ∃ D, p.app _ v.1 = Mfld2Op.vertex D :=
      (Mfld2Op.exists_eq_pt (p.app _ v.1)).imp fun _ h => Subtype.ext h
    have hD' : Surface.IsDiskUnion false D := by
      have h : IsDisksVertex s (p.app _ v.1).1 := SSet.prop_of_mem_fullSubcomplex v.2
      rw [hD] at h
      exact h (0 : Fin 1)
    obtain ⟨i, ⟨f⟩⟩ := hrep D hD'
    obtain ⟨e₀, he₀⟩ := exists_equivalenceEdge_of_iso f
    let e₁ : SSet.Edge (Mfld2Op.vertex (S i)) (p.app _ v.1) :=
      SSet.Edge.mk e₀.edge e₀.src_eq (e₀.tgt_eq.trans hD.symm)
    have he₁ : SSet.IsEquivalenceEdge_o e₁ :=
      SSet.isEquivalenceEdge_of_edge_eq (e := e₀) (e' := e₁) rfl he₀
    have hr := SSet.isRightFibration_overVertex_forget (X := U) (Mfld2Op.vertex M)
    obtain ⟨z, e, he⟩ := hr.exists_edge_lift_tgt v.1 e₁
    obtain ⟨I⟩ := hr.isEquivalenceEdge_of_map e
      (SSet.isEquivalenceEdge_of_edge_eq (e := e₁) (e' := e.map p) he.symm he₁)
    have hz : p.app _ z = Mfld2Op.vertex (S i) :=
      (e.map p).src_eq.symm.trans ((congrArg (U.δ 1) he).trans e₁.src_eq)
    have hzR : R z := (congrArg (fun w : U _⦋0⦌ => IsDisksVertex s w.1) hz).mpr fun _ => hS i
    let w : W _⦋0⦌ := ⟨z, SSet.mem_fullSubcomplex_of_prop hzR⟩
    obtain ⟨g, hg⟩ := SSet.exists_edge_fullSubcomplex (x := v) (y := w) I.inv
    refine ⟨w, g, ⟨i, hz⟩, SSet.isEquivalenceEdge_fullSubcomplex g ?_⟩
    exact SSet.isEquivalenceEdge_of_edge_eq (e := I.inv) hg.symm
      ⟨⟨e, I.invHomId, I.homInvId⟩⟩

/-- The disks over the identity in a family have a small part whose inclusion is right
anodyne. -/
theorem exists_small_rightAnodyne_disksFibre (x : (Mfld2Op.{u} s).1 _⦋0⦌) :
    ∃ (K : SSet.{u + 1}) (i : K ⟶ (fibre (slicePart (Mfld2Op.{u} s).2 x (IsDisksVertex s))
      (idVertex ((Mfld2Op.{u} s).2.app _ x)) : SSet.{u + 1})),
      (∀ m, Small.{u} (K.obj m)) ∧ SSet.rightAnodyne i := by
  choose K i hK hi using fun j : Fin (family x).1 =>
    exists_small_rightAnodyne_memberSlice ((family x).2 j)
  obtain ⟨e⟩ := nonempty_disksFibreIso x
  refine ⟨∏ᶜ K, Limits.Pi.map i ≫ e.hom, fun m => ?_,
    SSet.rightAnodyne.comp_mem _ _ (SSet.rightAnodyne_piMap i hi) (SSet.rightAnodyne.of_isIso _)⟩
  have := fun j => hK j m
  obtain ⟨m⟩ := m
  induction m using SimplexCategory.rec with | mk m => ?_
  refine small_of_injective (f := fun z j => (Pi.π K j).app (op ⦋m⦌) z) fun z z' h => ?_
  refine SSet.yonedaEquiv.symm.injective (Pi.hom_ext _ _ fun j => ?_)
  rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
  exact congrArg SSet.yonedaEquiv.symm (congrFun h j)

end FactorizationHomology.Mfld2Op
