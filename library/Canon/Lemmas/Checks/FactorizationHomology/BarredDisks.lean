/-
The ordinary category of disks is symmetric monoidal under disjoint union.
-/
import Canon.Lemmas.Checks.FactorizationHomology.ConstantValues
import Canon.Lemmas.InfinityCat.CoCartesianEdgeComp
import Canon.Lemmas.InfinityCat.CoCartesianPreserveLifts
import Canon.Lemmas.StratifiedFactorization.BarredColours
import Canon.Lemmas.StratifiedFactorization.DiskSymmetricMonoidal

/-!
# The barred `Disk(B)` under disjoint union is symmetric monoidal

The barred families of `B`-manifolds are the families over chains of single embeddings.  Edges
whose embeddings cover the target are coCartesian, so maps of index sets lift to disjoint unions of
disks.  A simplex of families is a chain of single embeddings exactly when its members are, which
gives the Segal condition.  The functor to `Disk(B)` is symmetric monoidal.

## Main results

* `Checks.BarredDisks.segal_of_injective`: the Segal condition for a part of the families.
* `Checks.BarredDisks.isCoCartesianEdge_diskBar`
* `Checks.BarredDisks.isSymmetricMonoidal_diskBar`, `Checks.BarredDisks.exists_isSymMonFunctor`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial
  SimplicialCategory SSet Topology InfinityCat BManifold
open Topology.SnglrFam Checks.ConstantValues

noncomputable section

namespace Checks.BarredDisks

/-! ### The Segal condition for a part of the families -/

section Segal

/-- A map whose values are in the image of an injective one factors through it. -/
theorem exists_comp_eq_of_injective {K L X : SSet.{1}} {j : K ⟶ X}
    (hj : ∀ d, Function.Injective (j.app d)) (g : L ⟶ X)
    (hg : ∀ d x, ∃ w, j.app d w = g.app d x) : ∃ H : L ⟶ K, H ≫ j = g := by
  choose H hH using hg
  refine ⟨⟨fun d => TypeCat.ofHom (H d), fun d d' θ => ConcreteCategory.hom_ext _ _ fun x =>
    hj d' ((hH d' _).trans ((NatTrans.naturality_apply g θ x).trans ?_))⟩,
    SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ (hH d)⟩
  exact (congrArg (X.map θ) (hH d x).symm).trans (NatTrans.naturality_apply j θ _).symm

variable {E K : SSet.{1}} {f : E ⟶ snglrNerve}
  {j : K ⟶ alongMembers snglrMarkedNerve.forget snglrMarkedNerve.member f} {q : K ⟶ NFin.{1}}

/-- A part of the families with the cylinders to the members of its families, and with all
families whose members it has, satisfies the Segal condition if the edges to the members are
coCartesian. -/
theorem segal_of_injective [InnerFibration q] (hq : j ≫ familyProj f = q)
    (hj : ∀ d, Function.Injective (j.app d)) (m : ℕ)
    (hcyl : ∀ {d} (w : K.obj d) (h : IsOverPt m (Members.base (j.app d w))) (i) (t),
      ∃ w', j.app d w' = cylAt (j.app d w) h i t)
    (hmem : ∀ {d} (x : Members snglrMarkedNerve.forget snglrMarkedNerve.member f d)
      (h : IsOverPt m x.base), (∀ i, ∃ w, j.app d w = memberAt x h i) → ∃ w, j.app d w = x)
    (hc : ∀ (i : Fin m) x (e : K _⦋1⦌), j.app _ e =
      SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ familyTransformation f m i) →
        IsCoCartesianEdge q e) :
    ∃ F : Fin m → ((fibre q (NFin.pt m) : SSet.{1}) ⟶ fibre q (NFin.pt 1)),
      (∀ i, IsAssociatedFunctor q (NFin.rho m i) (F i)) ∧ IsEquivalence (Limits.Pi.lift F) := by
  have : Mono j := by
    have (d : SimplexCategoryᵒᵖ) : Mono (j.app d) := (mono_iff_injective _).2 (hj d)
    exact NatTrans.mono_of_mono_app j
  let J (k : ℕ) := fibreMap (q := familyProj f) j hq (NFin.pt k)
  choose H hH using fun i => exists_comp_eq_of_injective hj
    (J m ▷ Δ[1] ≫ familyTransformation f m i)
    fun d x => hcyl x.1.1 (isOverPt_base f ((J m).app d x.1).2) i (coord x.2)
  have hp (i) : H i ≫ q = snd _ _ ≫ SSet.yonedaEquiv.symm (NFin.rho.{1} m i).edge := by
    refine (congrArg (H i ≫ ·) hq).symm.trans ((Category.assoc _ _ _).symm.trans ?_)
    refine (congrArg (· ≫ familyProj f) (hH i)).trans ((Category.assoc _ _ _).trans ?_)
    exact (congrArg (J m ▷ Δ[1] ≫ ·) (familyTransformation_comp_proj f m i)).trans
      (whiskerRight_snd_assoc _ _ _)
  have h₀ (i) : SSet.ι₀ ≫ H i = (fibre q (NFin.pt m)).ι := by
    refine (cancel_mono j).1 ((Category.assoc _ _ _).trans
      ((congrArg (SSet.ι₀ ≫ ·) (hH i)).trans ?_))
    exact (ι₀_comp_assoc (J m) (familyTransformation f m i)).symm.trans
      (congrArg (J m ≫ ·) (ι₀_comp_familyTransformation f m i))
  have h₁ (i) : (SSet.ι₁ ≫ H i) ≫ j = J m ≫ familyMember f m i ≫ (fibre _ _).ι := by
    refine (Category.assoc _ _ _).trans ((congrArg (SSet.ι₁ ≫ ·) (hH i)).trans ?_)
    exact (ι₁_comp_assoc (J m) (familyTransformation f m i)).symm.trans
      (congrArg (J m ≫ ·) (ι₁_comp_familyTransformation f m i))
  have hc' (i x) : IsCoCartesianEdge q
      (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H i)) := by
    refine hc i ((J m).app _ x) _ ((SSet.yonedaEquiv_comp _ _).symm.trans
      (congrArg SSet.yonedaEquiv ?_))
    refine (Category.assoc _ _ _).trans
      ((congrArg (lift (SSet.const x) (𝟙 Δ[1]) ≫ ·) (hH i)).trans ?_)
    exact (lift_whiskerRight_assoc _ _ _ _).trans (congrArg
      (fun c => lift c (𝟙 Δ[1]) ≫ familyTransformation f m i) (SSet.const_comp x _))
  let F (i : Fin m) : (fibre q (NFin.pt m) : SSet.{1}) ⟶ fibre q (NFin.pt 1) :=
    Subcomplex.lift (SSet.ι₁ ≫ H i) (range_le_fibre _ _ _ (by
      rw [Category.assoc, hp, ι₁_snd_yonedaEquiv_symm]
      exact congrArg SSet.const (NFin.rho.{1} m i).tgt_eq))
  have hF (i) {d} (x) : j.app d ((F i).app d x).1 =
      memberAt ((J m).app d x).1 (isOverPt_base f ((J m).app d x).2) i :=
    ConcreteCategory.congr_hom (congr_app (h₁ i) d) x
  have : ∀ k, Quasicategory (fibre q (NFin.pt k) : SSet.{1}) := fun _ => quasicategory_fibre _ _
  have : IsIso (Limits.Pi.lift F) := by
    refine isIso_pi_lift_of_bijective _ _ (fun d x y h => ?_) fun d z => ?_
    · refine Subtype.ext (hj d (eq_of_memberAt_eq (isOverPt_base f ((J m).app d x).2)
        (isOverPt_base f ((J m).app d y).2) fun i => ?_))
      exact (hF i x).symm.trans ((congrArg (fun z => j.app d z.1) (h i)).trans (hF i y))
    · obtain ⟨y, hy, hyz⟩ := exists_memberAt_eq (fun i => ((J 1).app d (z i)).1)
        fun i => isOverPt_base f ((J 1).app d (z i)).2
      obtain ⟨w, rfl⟩ := hmem y hy fun i => ⟨_, (hyz i).symm⟩
      exact ⟨⟨w, hq ▸ mem_of_isOverPt hy⟩, fun i => Subtype.ext (hj d ((hF i _).trans (hyz i)))⟩
  exact ⟨F, fun i => ⟨H i, ⟨hp i, hc' i⟩, h₀ i, rfl⟩, isEquivalence_of_isIso _⟩

end Segal

/-! ### Chains of families -/

section Chains

variable {m : ℕ} {d : SimplexCategoryᵒᵖ} {σ : snglrTensorNerve.obj d}

/-- The cylinder from a chain of families to its members is one of chains. -/
theorem exists_ofNerve_cylData (h : IsOverPt m σ) (i : Fin m)
    (t : ULift.{0} (Fin (d.unop.len + 1)) →o Fin 2)
    (hσ : ∃ x, (CoherentNerve.ofNerve SnglrFam).app d x = σ) :
    ∃ x, (CoherentNerve.ofNerve SnglrFam).app d x = (cylData h i t).functor :=
  (exists_ofNerve_app_eq_iff _).2 fun a b d' v => by
    obtain ⟨f, hf⟩ := (exists_ofNerve_app_eq_iff σ).1 hσ a b d' v
    exact ⟨_, functor_map_app_eq_constSimplex (cylData h i t) hf⟩

/-- A simplex of families whose members are chains is one. -/
theorem exists_ofNerve_of_members (h : IsOverPt m σ)
    (hm : ∀ i, ∃ x, (CoherentNerve.ofNerve SnglrFam).app d x = memberSimplex h i) :
    ∃ x, (CoherentNerve.ofNerve SnglrFam).app d x = σ :=
  (exists_ofNerve_app_eq_iff _).2 fun a b d' v =>
    exists_map_app_eq_constSimplex (fun i => cylData h i (OrderHom.const _ 1)) v
      (fun i => (exists_ofNerve_app_eq_iff _).1 (hm i) a b d' v) fun w w' hw =>
        sHom_ext_memberHom w w' fun j => hw (Fin.cast (h.card b.as) j)

/-- The edge of an exhaustive morphism is exhaustive. -/
theorem isExhaustive_edgeHom_ofNerve {X Y : SnglrFam} {g : X ⟶ Y} (hg : IsExhaustive g) :
    IsExhaustive (edgeHom ((CoherentNerve.ofNerve SnglrFam).app (op ⦋1⦌)
      (ComposableArrows.mk₁ g))) := by
  have h : edgeHom ((CoherentNerve.ofNerve SnglrFam).app (op ⦋1⦌) (ComposableArrows.mk₁ g)) = g :=
    CoherentNerve.underlying_ofOrderFunctor_map_edgePath _ _ _ _
  exact h ▸ hg

/-- The morphism to a member is exhaustive. -/
theorem isExhaustive_memberHom (X : SnglrFam) (j : Fin X.card) : IsExhaustive (memberHom X j) :=
  fun ⟨_, x⟩ => ⟨⟨j, x⟩, (memberIndex_self X j).trans
    (congrArg some (Subsingleton.elim (α := Fin 1) _ _)), rfl⟩

/-- An exhaustive morphism is coCartesian over pointed sets in the ordinary sense. -/
theorem isCoCartesianEdge_nerveMap {X Y : SnglrFam} {g : X ⟶ Y} (hg : IsExhaustive g) :
    IsCoCartesianEdge (nerveMap indexFunctor) (ComposableArrows.mk₁ g) := by
  refine (isCoCartesianEdge_nerveMap_mk₁_iff indexFunctor g).2 fun Z f w hw => ?_
  have hc (h : Y ⟶ Z) :
      CoherentNerve.sComp (CoherentNerve.constSimplex g (op ⦋0⦌)) h = g ≫ h := by
    rw [constSimplex_zero]
    rfl
  obtain ⟨h, ⟨h₁, h₂⟩, hu⟩ := hg.isStrictlyCoCartesian Z w (op ⦋0⦌) f ((over_iff _ _).2 hw.symm)
  exact ⟨h, ⟨(over_iff _ _).1 h₁, (hc h).symm.trans h₂⟩,
    fun h' ⟨h₁', h₂'⟩ => hu h' ⟨(over_iff _ _).2 h₁', (hc h').trans h₂'⟩⟩

end Chains

/-! ### Barred families -/

variable (B : CategoryOfBasics)

/-- Barred families are the families of `B`-manifolds over chains of families. -/
theorem isPullback_bar : IsPullback (mfldTensorBar.toMfld B) (barChain B) (toFamilies B ⊤)
    (CoherentNerve.ofNerve SnglrFam) :=
  (IsPullback.of_hasPullback _ _).flip

/-- The index sets of a barred family are those of its chain. -/
theorem barChain_comp : barChain B ≫ nerveMap indexFunctor = mfldTensorBar.proj B := by
  have h : (CoherentNerve.ofNerve SnglrFam : nerve SnglrFam ⟶ snglrTensorNerve) ≫
      snglrTensorNerve.proj = nerveMap indexFunctor :=
    SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x =>
      CoherentNerve.toNerveApp_ofOrderFunctor isConstantOnEdges_indexFunctor d.unop.len x
  exact (congrArg (barChain B ≫ ·) h).symm.trans ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ snglrTensorNerve.proj) (isPullback_bar B).w.symm))

/-- The families of `B`-manifolds of a barred family of disks. -/
abbrev diskBarMap : (DiskBar B : SSet.{1}) ⟶ mfldTensor B ⊤ :=
  (DiskBar B).ι ≫ mfldTensorBar.toMfld B

theorem diskBarMap_comp : diskBarMap B ≫ familyProj (forgetOn B ⊤) = DiskBar.proj B :=
  Category.assoc _ _ _

theorem diskBarMap_injective (d) : Function.Injective ((diskBarMap B).app d) :=
  (toMfld_injective B).comp Subtype.val_injective

/-- The barred families of disks are the families of disks over chains. -/
theorem exists_diskBarMap_eq_iff {d : SimplexCategoryᵒᵖ} (y : (mfldTensor B ⊤).obj d) :
    (∃ w, (diskBarMap B).app d w = y) ↔
      (∃ x, (CoherentNerve.ofNerve SnglrFam).app d x = y.base) ∧ y ∈ (Disk B ⊤).obj d := by
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨⟨_, fst_snd_eq _ _ w.1⟩, fun v => by
      have := w.2 v
      rwa [Set.mem_preimage, NatTrans.naturality_apply (mfldTensorBar.toMfld B) v.op w.1] at this⟩
  · rintro ⟨⟨x, hx⟩, hy⟩
    obtain ⟨w, -, rfl⟩ := exists_pullback (CoherentNerve.ofNerve SnglrFam)
      (alongMembers.toBase _ _ _ : mfldTensor B ⊤ ⟶ snglrTensorNerve) x y hx
    refine ⟨⟨w, fun v => ?_⟩, rfl⟩
    have := hy v
    rwa [Set.mem_preimage, NatTrans.naturality_apply (mfldTensorBar.toMfld B) v.op w]

/-- The cylinder from a family of disks to a member consists of disks. -/
theorem cylAt_mem_disk {P : ∀ (X : Type) [TopologicalSpace X], Prop} {m : ℕ}
    {d : SimplexCategoryᵒᵖ} {x : (mfldTensor B P).obj d} (hx : x ∈ (Disk B P).obj d)
    (h : IsOverPt m (Members.base x)) (i : Fin m)
    (t : ULift.{0} (Fin (d.unop.len + 1)) →o Fin 2) : cylAt x h i t ∈ (Disk B P).obj d := by
  intro v
  have h' : IsOverPt m (Members.base ((mfldTensor B P).map v.op x)) := isOverPt_map h v.op
  refine (congrArg (· ∈ diskFamilies B P) (restrict_cylAt x h i t v.op h')).mp ?_
  obtain ⟨b, hb⟩ : ∃ b, t.comp v.op.unop.toOrderHom.uliftMap = OrderHom.const _ b :=
    ⟨_, OrderHom.ext _ _ (funext fun a =>
      congrArg _ (Subsingleton.elim (α := ULift (Fin 1)) a 0))⟩
  rw [hb]
  fin_cases b
  · exact (congrArg (· ∈ diskFamilies B P) (cylAt_zero _ h' i)).mpr (hx v)
  · exact (congrArg (· ∈ diskFamilies B P) (cylAt_one _ h' i)).mpr
      ((mem_diskFamilies_iff h').1 (hx v) i)

variable [Quasicategory snglrNerve]

/-- Edges of the barred `Disk(B)` whose embeddings cover the target are coCartesian. -/
theorem isCoCartesianEdge_diskBar {e : (DiskBar B : SSet.{1}) _⦋1⦌}
    (he : IsExhaustive (edgeHom (Members.base ((diskBarMap B).app _ e)))) :
    IsCoCartesianEdge (DiskBar.proj B) e := by
  have h : (barChain B).app _ e.1 =
      ComposableArrows.mk₁ (edgeHom (Members.base ((diskBarMap B).app _ e))) :=
    CoherentNerve.ofNerve_app_injective SnglrFam _
      ((fst_snd_eq _ _ e.1).trans (CoherentNerve.eq_ofOrderFunctor_mk₁ _))
  refine isCoCartesianEdge_fullSubcomplex_ι_comp (mfldTensorBar.proj B) _ _ ?_
  rw [← barChain_comp]
  refine IsCoCartesianEdge.comp_of_app (.of_isPullback (isPullback_bar B)
    (isCoCartesianEdge_toFamilies _ (isExhaustiveEdge_of_isExhaustive he))) ?_
  exact h ▸ isCoCartesianEdge_nerveMap he

/-- Maps of index sets lift to disjoint unions of disks. -/
theorem exists_lift_diskBar (x : (DiskBar B : SSet.{1}) _⦋0⦌) (f : NFin.{1} _⦋1⦌)
    (hf : NFin.δ 1 f = (DiskBar.proj B).app _ x) :
    ∃ e : (DiskBar B : SSet.{1}) _⦋1⦌, (DiskBar B : SSet.{1}).δ 1 e = x ∧
      (DiskBar.proj B).app _ e = f ∧
        IsExhaustive (edgeHom (Members.base ((diskBarMap B).app _ e))) := by
  let y := (diskBarMap B).app _ x
  have hx := (vertex_mem_fullSubcomplex_iff _).1 x.2
  have hy : y ∈ diskFamilies B ⊤ := hx
  obtain ⟨X, hX⟩ : ∃ X : SnglrFam, (toFamilies B ⊤).app _ y = famVertex X := ⟨_, eq_ofNerve_mk₀ _⟩
  obtain ⟨l, α, rfl⟩ := NFin.exists_mk₁_of_δ_one f (k := X.card)
    (hf.trans ((congrArg (snglrTensorNerve.proj.app _) hX).trans (ComposableArrows.ext₀ rfl)))
  let s : snglrTensorNerve _⦋1⦌ :=
    (CoherentNerve.ofNerve SnglrFam).app (op ⦋1⦌) (ComposableArrows.mk₁ (pushHom X α))
  have hs : IsExhaustive (edgeHom s) := isExhaustive_edgeHom_ofNerve (isExhaustive_pushHom X α)
  have hδ (i : Fin 2) := SSet.δ_naturality_apply (CoherentNerve.ofNerve SnglrFam) (n := 0) i
    (ComposableArrows.mk₁ (pushHom X α))
  have h₁ : (nerve SnglrFam).δ (1 : Fin 2) (ComposableArrows.mk₁ (pushHom X α)) =
      ComposableArrows.mk₀ X := ComposableArrows.ext₀ rfl
  obtain ⟨e, he₁, he⟩ := exists_lift_of_isExhaustiveEdge y s
    (isExhaustiveEdge_of_isExhaustive hs) (((hδ 1).symm.trans (congrArg _ h₁)).trans hX.symm)
  have he₀ : Members.base ((mfldTensor B ⊤).δ 0 e) = famVertex (push X α) :=
    (congrArg (snglrTensorNerve.δ 0) he).trans
      ((hδ 0).symm.trans (congrArg _ (ComposableArrows.ext₀ rfl)))
  obtain ⟨w, rfl⟩ := (exists_diskBarMap_eq_iff B e).2 ⟨⟨_, he.symm⟩,
    mem_fullSubcomplex_of_edge (Edge.mk' e) (he₁ ▸ hy)
      (mem_diskFamilies_of_base_eq_push α hX he₀ hy)⟩
  refine ⟨w, diskBarMap_injective B _ ((SSet.δ_naturality_apply (diskBarMap B) 1 w).trans he₁),
    ?_, (show Members.base _ = s from he) ▸ hs⟩
  exact (congrArg (snglrTensorNerve.proj.app _) he).trans
    (CoherentNerve.toNerveApp_ofNerve_mk₁ _ (pushHom X α))

/-- The ordinary category of disks and open embeddings is symmetric monoidal under disjoint
union. -/
theorem isSymmetricMonoidal_diskBar : IsSymmetricMonoidal (DiskBar.proj B) := by
  have : InnerFibration (forgetOn B ⊤) := (forgetOn_isRightFibration B ⊤).innerFibration
  have h : InnerFibration (nerveMap indexFunctor : nerve SnglrFam ⟶ NFin.{1}) :=
    innerFibration_of_quasicategory_nerve (D := FinPtd.{1}) _
  have hb := innerFibrations.comp_mem _ _ (innerFibrations.of_isPullback (isPullback_bar B)
    (innerFibration_toBase (forgetOn B ⊤)).mem) h.mem
  have : InnerFibration (DiskBar.proj B) := ⟨innerFibrations.comp_mem _ _
    (innerFibration_fullSubcomplex_ι _).mem (barChain_comp B ▸ hb)⟩
  refine ⟨⟨this, fun x f hf => ?_⟩, fun m => segal_of_injective (diskBarMap_comp B)
    (diskBarMap_injective B) m (fun w h i t => ?_) (fun y h hy => ?_) fun i x e he =>
      isCoCartesianEdge_diskBar B ?_⟩
  · obtain ⟨e, h₁, h₂, he⟩ := exists_lift_diskBar B x f hf
    exact ⟨e, h₁, h₂, isCoCartesianEdge_diskBar B he⟩
  · obtain ⟨h₁, h₂⟩ := (exists_diskBarMap_eq_iff B _).1 ⟨w, rfl⟩
    exact (exists_diskBarMap_eq_iff B _).2
      ⟨exists_ofNerve_cylData h i t h₁, cylAt_mem_disk B h₂ h i t⟩
  · have hy' (i) := (exists_diskBarMap_eq_iff B _).1 (hy i)
    exact (exists_diskBarMap_eq_iff B y).2 ⟨exists_ofNerve_of_members h fun i => (hy' i).1,
      (mem_disk_iff_familyMember ⟨y, mem_of_isOverPt h⟩).2 fun i => (hy' i).2⟩
  · have h : Members.base (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫
        familyTransformation (forgetOn B ⊤) m i)) = SSet.yonedaEquiv (lift (SSet.const
          ((fibreBase (forgetOn B ⊤) m).app _ x)) (𝟙 Δ[1]) ≫ memberTransformation m i) := rfl
    exact (congrArg (fun s : snglrTensorNerve _⦋1⦌ => IsExhaustive (edgeHom s))
      ((congrArg Members.base he).trans (h.trans (memberTransformation_component m i _)))).mpr
        (isExhaustive_edgeHom_ofNerve (isExhaustive_memberHom _ _))

/-- The functor from the ordinary category of disks to `Disk(B)` is symmetric monoidal. -/
theorem exists_isSymMonFunctor [∀ X Y : SnglrFam, KanComplex (sHom X Y)] :
    ∃ F : (DiskBar B : SSet.{1}) ⟶ (Disk B ⊤ : SSet.{1}),
      F ≫ (Disk B ⊤).ι = (DiskBar B).ι ≫ mfldTensorBar.toMfld B ∧
        IsSymMonFunctor (DiskBar.proj B) (Disk.proj B ⊤) F := by
  have hr : Subcomplex.range (diskBarMap B) ≤ Disk B ⊤ := by
    rintro d _ ⟨x, rfl⟩
    exact ((exists_diskBarMap_eq_iff B _).1 ⟨x, rfl⟩).2
  refine ⟨Subcomplex.lift (diskBarMap B) hr, Subcomplex.lift_ι _ _, diskBarMap_comp B,
    fun e he => ?_⟩
  obtain ⟨w, h₁, h₂, hw⟩ := exists_lift_diskBar B _ _
    (SSet.δ_naturality_apply (DiskBar.proj B) 1 e).symm
  exact isCoCartesianEdge_app_of_same_source (D := FinPtd.{1})
    (isSymmetricMonoidal_diskBar B).isCoCartesianFibration
    (isCoCartesianFibration_diskProj B ⊤).1 he (isCoCartesianEdge_diskBar B hw) h₁.symm h₂
    (isCoCartesianEdge_fullSubcomplex_ι_comp (mfldTensor.proj B ⊤) _ _
      (isCoCartesianEdge_of_isExhaustive _ hw))

end Checks.BarredDisks
