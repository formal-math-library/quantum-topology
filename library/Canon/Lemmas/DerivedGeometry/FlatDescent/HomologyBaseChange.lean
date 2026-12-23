import Canon.Lemmas.DerivedGeometry.DGModule.BaseChangeHom
import Canon.Lemmas.DerivedGeometry.DGModule.DerivedDegreeZero
import Canon.Lemmas.DerivedGeometry.DGModule.TopCell
import Canon.Lemmas.DerivedGeometry.FlatDescent.HomologyFlatness

/-!
# Flat base change of homology

For a flat map `f : A → B` of commutative dg algebras and a semifree module `M` over `A` the
homology of `B ⊗ M` is the base change of that of `M`, in every degree: `m ↦ 1 ⊗ m` exhibits
`Hₙ(B ⊗ M)` as `H₀(B) ⊗ Hₙ(M)`.  The proof adds one cell at a time and passes to the union of
the finite cell submodules.

## Main definitions and results

* `DerivedGeometry.SemifreeModule.baseChangeHomology f M n`: the map on homology.
* `DerivedGeometry.SemifreeModule.isSemilinearBaseChange_baseChangeHomology`: flat base change.
* `DerivedGeometry.SemifreeModule.baseChangeHomology_naturality`: naturality in the module.
-/

universe u

open CategoryTheory TensorProduct

namespace DerivedGeometry.SemifreeModule

variable {k : Type u} [CommRing k] {A B : CommDGAlgCat.{u} k}

/-- A combination supported on a set of generators is the image of its restriction to the set. -/
theorem mapDomain_subtypeDomain_of_support {ι : Type*} {R : Type*} [AddCommMonoid R]
    {S : Set ι} [DecidablePred (· ∈ S)] {x : ι →₀ R} (h : ∀ j, x j ≠ 0 → j ∈ S) :
    Finsupp.mapDomain Subtype.val (x.subtypeDomain (· ∈ S)) = x := by
  refine Finsupp.ext fun j => ?_
  by_cases hj : j ∈ S
  · exact Finsupp.mapDomain_apply Subtype.val_injective _ (⟨j, hj⟩ : S)
  · rw [Finsupp.mapDomain_of_notMem_range]
    · exact (not_not.1 fun h' => hj (h j h')).symm
    · rintro ⟨a, rfl⟩
      exact hj a.2

variable (f : A ⟶ B)

/-- The map `Hₙ(M) → Hₙ(B ⊗ M)`, semilinear over `H₀(A) → H₀(B)`. -/
noncomputable abbrev baseChangeHomology (M : SemifreeModule A.obj) (n : ℤ) :
    M.toDGModule.homology n →ₛₗ[(CommDGAlgCat.zeroHomologyMap f).toRingHom]
      (M.baseChange f.hom).toDGModule.homology n :=
  DGModule.homologyMapAlong f (DGModule.toBaseChangeHom f.hom M) n

variable {M' M : SemifreeModule A.obj}

/-- `m ↦ 1 ⊗ m` commutes with maps of generators. -/
theorem toBaseChange_mapDomain (φ : A.obj ⟶ B.obj) (h : M'.basis → M.basis)
    (y : M'.basis →₀ A.obj.carrier) :
    M.toBaseChange φ (Finsupp.mapDomain h y) = Finsupp.mapDomain h (M'.toBaseChange φ y) :=
  (Finsupp.mapDomain_mapRange h y φ.toAlgHom (map_zero φ.toAlgHom) (map_add φ.toAlgHom)).symm

/-- The maps on homology are natural in maps of semifree modules. -/
theorem baseChangeHomology_naturality (g : M'.toDGModule ⟶ M.toDGModule) (n : ℤ)
    (c : M'.toDGModule.homology n) :
    DGModule.homologyMapDegree (baseChangeHom f.hom g) n (baseChangeHomology f M' n c) =
      baseChangeHomology f M n (DGModule.homologyMapDegree g n c) := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
  exact congrArg QuotientAddGroup.mk (Subtype.ext (baseChangeHom_toBaseChange f.hom g x.1))

section MapBasis

variable (h : M'.basis → M.basis) (hdeg : ∀ i, M.degree (h i) = M'.degree i)
  (hδ : ∀ i, M.differential (h i) = Finsupp.mapDomain h (M'.differential i))

/-- The base change of a map of generators. -/
noncomputable def baseChangeMapBasis (φ : A.obj ⟶ B.obj) :
    (M'.baseChange φ).toDGModule ⟶ (M.baseChange φ).toDGModule :=
  mapBasis (M := M'.baseChange φ) (M' := M.baseChange φ) h hdeg fun i =>
    (congrArg (fun v : M.basis →₀ A.obj.carrier => v.mapRange φ.toAlgHom (map_zero _))
      (hδ i)).trans (Finsupp.mapDomain_mapRange _ _ _ _ (map_add φ.toAlgHom)).symm

/-- The base change of a map of generators on an element. -/
theorem baseChangeMapBasis_apply (φ : A.obj ⟶ B.obj) (y : M'.basis →₀ B.obj.carrier) :
    ((baseChangeMapBasis h hdeg hδ φ).toLinearMap y : M.basis →₀ B.obj.carrier) =
      Finsupp.mapDomain h y :=
  mapBasis_apply (M := M'.baseChange φ) (M' := M.baseChange φ) _ _ _ y

/-- The maps on homology are natural in maps of generators. -/
theorem baseChangeHomology_mapBasis (n : ℤ) (c : M'.toDGModule.homology n) :
    DGModule.homologyMapDegree (baseChangeMapBasis h hdeg hδ f.hom) n
        (baseChangeHomology f M' n c) =
      baseChangeHomology f M n (DGModule.homologyMapDegree (mapBasis h hdeg hδ) n c) := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
  refine congrArg QuotientAddGroup.mk (Subtype.ext ?_)
  exact (baseChangeMapBasis_apply h hdeg hδ f.hom _).trans
    ((toBaseChange_mapDomain f.hom h _).symm.trans
      (congrArg (M.toBaseChange f.hom) (mapBasis_apply h hdeg hδ _).symm))

end MapBasis

variable {f} (hf : CommDGAlgCat.IsFlatMap f)

include hf

/-- Flat base change passes from a module to the one with a cell more. -/
theorem isSemilinearBaseChange_of_topCell (T : TopCell M' M)
    (h' : ∀ n, (baseChangeHomology f M' n).IsSemilinearBaseChange) (n : ℤ) :
    (baseChangeHomology f M n).IsSemilinearBaseChange := by
  have h₁ : n + 1 - M.degree T.cell + (M.degree T.cell - 1) = n := by ring
  have h₃ : n - M.degree T.cell + M.degree T.cell = n := sub_add_cancel _ _
  have h₄ : n - M.degree T.cell + (M.degree T.cell - 1) = n - 1 := by ring
  refine LinearMap.isSemilinearBaseChange_of_exact hf.flat_zeroHomologyMap
    (f₁ := T.attach h₁) (f₂ := DGModule.homologyMapDegree T.inclHom n)
    (f₃ := T.coeff h₃) (f₄ := T.attach h₄)
    (h₁ := (T.baseChange f.hom).attach h₁)
    (h₂ := DGModule.homologyMapDegree (T.baseChange f.hom).inclHom n)
    (h₃ := (T.baseChange f.hom).coeff h₃) (h₄ := (T.baseChange f.hom).attach h₄)
    (g₁ := DGModule.homologyMapAlong f (DGModule.selfHom f.hom) _)
    (g₂ := baseChangeHomology f M' n)
    (g₄ := DGModule.homologyMapAlong f (DGModule.selfHom f.hom) _)
    (g₅ := baseChangeHomology f M' (n - 1))
    (fun c => ?_) (fun c => ?_) (fun c => ?_) (fun c => ?_)
    (T.exact_attach_incl h₁) (T.exact_incl_coeff h₃) (T.exact_coeff_attach h₃ h₄)
    ((T.baseChange f.hom).exact_attach_incl h₁) ((T.baseChange f.hom).exact_incl_coeff h₃)
    ((T.baseChange f.hom).exact_coeff_attach h₃ h₄)
    (hf.isSemilinearBaseChange_selfHom _) (h' n) (hf.isSemilinearBaseChange_selfHom _) (h' _)
  · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
    exact congrArg QuotientAddGroup.mk (Subtype.ext (M'.toBaseChange_smul f.hom _ _).symm)
  · exact baseChangeHomology_mapBasis f T.incl T.degree_incl T.differential_incl n c
  · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
    exact congrArg QuotientAddGroup.mk (Subtype.ext rfl)
  · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
    exact congrArg QuotientAddGroup.mk (Subtype.ext (M'.toBaseChange_smul f.hom _ _).symm)

/-- Flat base change for the submodule spanned by a finite closed set of generators. -/
theorem isSemilinearBaseChange_cellSub (t : Finset M.basis) :
    ∀ (ht : M.IsCellClosed t) (n : ℤ),
      (baseChangeHomology f (M.cellSub t ht) n).IsSemilinearBaseChange := by
  classical
  induction t using Finset.strongInductionOn with
  | _ t ih =>
  intro ht n
  rcases t.eq_empty_or_nonempty with rfl | hne
  · have : IsEmpty ((∅ : Finset M.basis) : Set M.basis) := ⟨fun x => Finset.notMem_empty x.1 x.2⟩
    have : Subsingleton (M.cellSub (∅ : Finset M.basis) ht).toDGModule.carrier :=
      ⟨fun _ _ => Finsupp.ext fun i => isEmptyElim i⟩
    have : Subsingleton ((M.cellSub (∅ : Finset M.basis) ht).baseChange f.hom).toDGModule.carrier :=
      ⟨fun _ _ => Finsupp.ext fun i =>
        isEmptyElim (show ((∅ : Finset M.basis) : Set M.basis) from i)⟩
    have : Subsingleton ((M.cellSub (∅ : Finset M.basis) ht).toDGModule.homology n) :=
      QuotientAddGroup.mk_surjective.subsingleton
    have : Subsingleton
        (((M.cellSub (∅ : Finset M.basis) ht).baseChange f.hom).toDGModule.homology n) :=
      QuotientAddGroup.mk_surjective.subsingleton
    exact LinearMap.isSemilinearBaseChange_of_subsingleton _
  obtain ⟨i, hi, hmax⟩ := t.exists_max_image M.rank hne
  have ht' : M.IsCellClosed (t.erase i) := fun a b ha hab => by
    have ha' := Finset.mem_erase.1 ha
    exact Finset.mem_erase.2 ⟨fun hb => (hb ▸ M.rank_lt a b hab).not_ge (hmax a ha'.2),
      ht ha'.2 hab⟩
  have hsub : ((t.erase i : Finset M.basis) : Set M.basis) ⊆ t :=
    Finset.coe_subset.2 (t.erase_subset i)
  let T : TopCell (M.cellSub (t.erase i : Finset M.basis) ht') (M.cellSub t ht) :=
    { incl := cellInclusion ht' ht hsub
      incl_injective := Set.inclusion_injective hsub
      cell := ⟨i, hi⟩
      range_incl := fun l => ⟨by
          rintro ⟨a, rfl⟩ h
          exact (Finset.mem_erase.1 a.2).1 (congrArg Subtype.val h),
        fun h => ⟨⟨l.1, Finset.mem_erase.2 ⟨fun e => h (Subtype.ext e), l.2⟩⟩, rfl⟩⟩
      degree_incl := fun _ => rfl
      differential_incl := inclusion_differential ht' ht hsub
      boundary := (M.differential i).subtypeDomain (· ∈ ((t.erase i : Finset M.basis) : Set M.basis))
      mapDomain_boundary := by
        refine Finsupp.mapDomain_injective Subtype.val_injective ?_
        refine (Finsupp.mapDomain_comp (f := cellInclusion ht' ht hsub) (g := Subtype.val)).symm.trans
          (Eq.trans ?_ (ht.mapDomain_subtypeDomain ⟨i, hi⟩).symm)
        exact mapDomain_subtypeDomain_of_support fun j hj => Finset.mem_erase.2
          ⟨fun e => lt_irrefl _ (e ▸ M.rank_lt i j hj), ht hi hj⟩ }
  exact isSemilinearBaseChange_of_topCell hf T
    (fun m => ih _ (Finset.erase_ssubset hi) ht' m) n

/-- Flat base change: the homology of the base change of a semifree module is the base change
of its homology. -/
theorem isSemilinearBaseChange_baseChangeHomology (M : SemifreeModule A.obj) (n : ℤ) :
    (baseChangeHomology f M n).IsSemilinearBaseChange := by
  classical
  let := (CommDGAlgCat.zeroHomologyMap f).toRingHom.toAlgebra
  let ι {t : Finset M.basis} (ht : M.IsCellClosed t) :=
    DGModule.homologyMapDegree (cellIncl ht) n
  let ι' {t : Finset M.basis} (ht : M.IsCellClosed t) :=
    DGModule.homologyMapDegree
      (baseChangeMapBasis (cellVal ht) (fun _ => rfl) (differential_cellVal ht) f.hom) n
  have hnat : ∀ {t : Finset M.basis} (ht : M.IsCellClosed t) x,
      ι' ht ((baseChangeHomology f (M.cellSub t ht) n).tensorLift x) =
        (baseChangeHomology f M n).tensorLift ((ι ht).lTensor B.zeroHomology x) :=
    fun {t} ht => LinearMap.tensorLift_lTensor (ι ht) (ι' ht)
      (baseChangeHomology_mapBasis f (cellVal ht) (fun _ => rfl) (differential_cellVal ht) n)
  refine (LinearMap.isSemilinearBaseChange_iff _).2
    ⟨(injective_iff_map_eq_zero _).2 fun u hu => ?_, fun c => ?_⟩
  · have hbound : ∀ (t : Finset M.basis) (ht : M.IsCellClosed t) v,
        (ι ht).lTensor B.zeroHomology v = u → u = 0 := by
      intro t ht v hv
      obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective
        ((baseChangeHomology f (M.cellSub t ht) n).tensorLift v)
      have hzero : ι' ht (QuotientAddGroup.mk y) = 0 := by rw [hy, hnat, hv, hu]
      obtain ⟨w, hw, e⟩ := (DGModule.mk_eq_zero_iff _).1 hzero
      change M.basis →₀ B.obj.carrier at w
      obtain ⟨t', hst, ht'⟩ := M.exists_finset_isCellClosed (t ∪ w.support)
      have hsub : (t : Set M.basis) ⊆ t' :=
        Finset.coe_subset.2 (Finset.subset_union_left.trans hst)
      let h := cellInclusion ht ht' hsub
      let w' : (t' : Set M.basis) →₀ B.obj.carrier := w.subtypeDomain (· ∈ (t' : Set M.basis))
      have hw' : Finsupp.mapDomain (cellVal ht') w' = w :=
        mapDomain_subtypeDomain_of_support fun j hj =>
          hst (Finset.mem_union_right _ (Finsupp.mem_support_iff.2 hj))
      have hd : ((M.cellSub t' ht').baseChange f.hom).toDGModule.d w' =
          Finsupp.mapDomain h (show (t : Set M.basis) →₀ B.obj.carrier from y.1) := by
        refine Finsupp.mapDomain_injective (f := cellVal ht') Subtype.val_injective ?_
        refine ((baseChangeMapBasis_apply (cellVal ht') (fun _ => rfl) (differential_cellVal ht')
          f.hom _).symm.trans ((baseChangeMapBasis (cellVal ht') (fun _ => rfl)
            (differential_cellVal ht') f.hom).map_d w')).trans ?_
        refine (congrArg (M.baseChange f.hom).toDGModule.d
          ((baseChangeMapBasis_apply (cellVal ht') (fun _ => rfl) (differential_cellVal ht') f.hom _).trans hw')).trans (e.trans ?_)
        exact (baseChangeMapBasis_apply (cellVal ht) (fun _ => rfl) (differential_cellVal ht) f.hom _).trans
          (Finsupp.mapDomain_comp (f := h) (g := Subtype.val))
      have hv' : DGModule.homologyMapDegree
          (baseChangeMapBasis h (fun _ => rfl) (inclusion_differential ht ht' hsub) f.hom) n
          (QuotientAddGroup.mk y) = 0 :=
        (DGModule.mk_eq_zero_iff _).2 ⟨w', fun j => hw j.1,
          hd.trans (baseChangeMapBasis_apply h (fun _ => rfl) (inclusion_differential ht ht' hsub)
            f.hom _).symm⟩
      let j := DGModule.homologyMapDegree (cellMap ht ht' hsub) n
      have hj : (j.lTensor B.zeroHomology) v = 0 := by
        refine ((LinearMap.isSemilinearBaseChange_iff _).1
          (isSemilinearBaseChange_cellSub hf t' ht' n)).1 ?_
        rw [map_zero, ← LinearMap.tensorLift_lTensor j _
          (baseChangeHomology_mapBasis f h (fun _ => rfl) (inclusion_differential ht ht' hsub) n),
          ← hy]
        exact hv'
      have hcomp : (ι ht').comp j = ι ht := LinearMap.ext fun c =>
        (DGModule.homologyMapDegree_comp _ _ n c).symm.trans
          (congrArg (fun g => DGModule.homologyMapDegree g n c) (cellMap_cellIncl ht ht' hsub))
      rw [← hv, ← hcomp, LinearMap.lTensor_comp_apply, hj, map_zero]
    obtain ⟨t, ht, v, hv⟩ : ∃ (t : Finset M.basis) (ht : M.IsCellClosed t) (v : _),
        (ι ht).lTensor B.zeroHomology v = u := by
      clear hu hbound
      induction u using TensorProduct.induction_on with
      | zero =>
        exact ⟨∅, fun a b ha => absurd ha (Finset.notMem_empty a), 0, map_zero _⟩
      | tmul s c =>
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
        obtain ⟨t, ht, y, hy, hdeg, hcyc⟩ := M.exists_mem_range_cellIncl x.1
        refine ⟨t, ht, s ⊗ₜ QuotientAddGroup.mk ⟨y, hdeg n x.2.1, hcyc x.2.2⟩, ?_⟩
        exact congrArg (s ⊗ₜ ·) (congrArg QuotientAddGroup.mk (Subtype.ext hy))
      | add a b ha hb =>
        obtain ⟨t₁, ht₁, v₁, rfl⟩ := ha
        obtain ⟨t₂, ht₂, v₂, rfl⟩ := hb
        have ht : M.IsCellClosed (t₁ ∪ t₂ : Finset M.basis) := by
          rw [Finset.coe_union]
          exact ht₁.union ht₂
        have key : ∀ (t : Finset M.basis) (htt : M.IsCellClosed t)
            (hs : (t : Set M.basis) ⊆ (t₁ ∪ t₂ : Finset M.basis)) v,
            (ι ht).lTensor B.zeroHomology
              ((DGModule.homologyMapDegree (cellMap htt ht hs) n).lTensor B.zeroHomology v) =
            (ι htt).lTensor B.zeroHomology v := fun t htt hs v => by
          rw [← LinearMap.lTensor_comp_apply]
          refine congrArg (fun g => LinearMap.lTensor B.zeroHomology g v) (LinearMap.ext fun c => ?_)
          exact (DGModule.homologyMapDegree_comp _ _ n c).symm.trans
            (congrArg (fun g => DGModule.homologyMapDegree g n c) (cellMap_cellIncl htt ht hs))
        exact ⟨t₁ ∪ t₂, ht, _, (map_add _ _ _).trans (congrArg₂ (· + ·)
          (key t₁ ht₁ (Finset.coe_subset.2 Finset.subset_union_left) v₁)
          (key t₂ ht₂ (Finset.coe_subset.2 Finset.subset_union_right) v₂))⟩
    exact hbound t ht v hv
  · obtain ⟨⟨y, hy, hdy⟩, rfl⟩ := QuotientAddGroup.mk_surjective c
    change M.basis →₀ B.obj.carrier at y
    obtain ⟨t, hst, ht⟩ := M.exists_finset_isCellClosed y.support
    let y' : (t : Set M.basis) →₀ B.obj.carrier := y.subtypeDomain (· ∈ (t : Set M.basis))
    have hy' : Finsupp.mapDomain (cellVal ht) y' = y :=
      mapDomain_subtypeDomain_of_support fun j hj => hst (Finsupp.mem_support_iff.2 hj)
    have hdy' : ((M.cellSub t ht).baseChange f.hom).toDGModule.d y' = 0 := by
      refine Finsupp.mapDomain_injective (f := cellVal ht) Subtype.val_injective ?_
      refine ((baseChangeMapBasis_apply (cellVal ht) (fun _ => rfl) (differential_cellVal ht)
        f.hom _).symm.trans ((baseChangeMapBasis (cellVal ht) (fun _ => rfl)
          (differential_cellVal ht) f.hom).map_d y')).trans ?_
      refine (congrArg (M.baseChange f.hom).toDGModule.d
        ((baseChangeMapBasis_apply (cellVal ht) (fun _ => rfl) (differential_cellVal ht) f.hom _).trans hy')).trans ?_
      exact (show (M.baseChange f.hom).toDGModule.d y = 0 from hdy).trans
        Finsupp.mapDomain_zero.symm
    obtain ⟨v, hv⟩ := ((LinearMap.isSemilinearBaseChange_iff _).1
      (isSemilinearBaseChange_cellSub hf t ht n)).2
        (QuotientAddGroup.mk ⟨y', fun j => hy j.1, hdy'⟩)
    refine ⟨(ι ht).lTensor B.zeroHomology v, ?_⟩
    rw [← hnat, hv]
    exact congrArg QuotientAddGroup.mk
      (Subtype.ext ((baseChangeMapBasis_apply (cellVal ht) (fun _ => rfl) (differential_cellVal ht) f.hom _).trans hy'))

end DerivedGeometry.SemifreeModule
