import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Tensor.Factor
import Canon.Lemmas.DerivedGeometry.DGModule.LocalisationHomotopy

/-!
# Tensor products of quasi-isomorphisms of complexes of comodules

Over a field a quasi-isomorphism of complexes is a homotopy equivalence, and a homotopy at one
factor gives one of tensor products.  So a tensor product of quasi-isomorphisms is a
quasi-isomorphism.

## Main results

* `DerivedGeometry.ComoduleComplex.tensorFun`: the tensor product of maps;
* `DerivedGeometry.ComoduleComplex.quasiIsomorphisms_tensorFun`.
-/

universe u

open CategoryTheory DerivedGeometry.Koszul

noncomputable section

namespace DerivedGeometry.ComoduleComplex

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H] {p : ℕ}
  {M N P : Fin p → ComoduleComplex k H} (S : Finset (Fin p))

/-- The image of a homogeneous element under a map of complexes. -/
abbrev mapHomog (u : ∀ b, (M b).toDGModule ⟶ (N b).toDGModule)
    (x : ∀ b, (M b).toDGModule.Homog) (b : Fin p) : (N b).toDGModule.Homog :=
  ⟨(x b).degree, (u b).toLinearMap (x b).val, (u b).map_mem (x b).mem⟩

/-- The tensor product of maps of complexes. -/
def tensorFun (u : ∀ b, (M b).toDGModule ⟶ (N b).toDGModule) :
    (tensor M S).toDGModule ⟶ (tensor N S).toDGModule :=
  tensorLift (precompTuple (P := fun b => (M b).toDGModule) (Q := fun b => (N b).toDGModule)
    (fun b => (u b).toLinearMap.toAddMonoidHom) (fun b _ _ h => (u b).map_mem h)
    (fun b r x => map_smul (u b).toLinearMap r x) (fun b x => (u b).map_d x) (tensorMap N S))

variable {S}

theorem tensorFun_tensorMap (u : ∀ b, (M b).toDGModule ⟶ (N b).toDGModule)
    (x : ∀ b, (M b).toDGModule.Homog) :
    (tensorFun S u).toLinearMap ((tensorMap M S).toFun x) =
      (tensorMap N S).toFun (mapHomog u x) :=
  tensorDesc_tensorMap _ x

/-- Maps out of a tensor product agree when they agree on the universal values. -/
theorem tensor_dgHom_ext {L : ComoduleComplex k H} {F G : (tensor M S).toDGModule ⟶ L.toDGModule}
    (h : ∀ x, F.toLinearMap ((tensorMap M S).toFun x) = G.toLinearMap ((tensorMap M S).toFun x)) :
    F = G :=
  DGModule.hom_ext fun t => LinearMap.congr_fun
    (tensor_hom_ext M S (g := (F.toLinearMap : (tensor M S).toComod.carrier →ₗ[k] L.toComod.carrier))
      (g' := (G.toLinearMap : (tensor M S).toComod.carrier →ₗ[k] L.toComod.carrier))
      fun _ _ => h _) t

/-- A linear map keeps an element of one degree in a submodule that holds its values on the
members of the basis of that degree. -/
theorem map_mem_of_forall_basis {W : Type*} [AddCommGroup W] [Module k W] {n : ℤ}
    (g : (tensor M S).toComod.carrier →ₗ[k] W) (T : Submodule k W)
    (hg : ∀ i : TensorIndex M S, ∑ b, (i b).1 = n → g (tensorBasis M S i) ∈ T)
    {t : (tensor M S).toComod.carrier} (ht : t ∈ (tensor M S).deg n) : g t ∈ T := by
  let t' : TensorIndex M S →₀ k := t
  change g t' ∈ T
  rw [← (tensorBasis M S).linearCombination_repr t', Finsupp.linearCombination_apply,
    Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ (hg i ?_)
  by_contra hne
  exact Finsupp.mem_support_iff.1 hi (eq_zero_of_mem_groundDeg k
    (show n - (tensorModel M S).degree i ≠ 0 from sub_ne_zero.2 (Ne.symm hne)) (ht i))

theorem tensorFun_comp (u : ∀ b, (M b).toDGModule ⟶ (N b).toDGModule)
    (v : ∀ b, (N b).toDGModule ⟶ (P b).toDGModule) :
    tensorFun S u ≫ tensorFun S v = tensorFun S fun b => u b ≫ v b :=
  tensor_dgHom_ext fun x => by
    rw [DGModule.comp_apply, tensorFun_tensorMap, tensorFun_tensorMap, tensorFun_tensorMap]
    rfl

theorem tensorFun_congr {u v : ∀ b, (M b).toDGModule ⟶ (N b).toDGModule}
    (h : ∀ b ∈ S, u b = v b) : tensorFun S u = tensorFun S v :=
  tensor_dgHom_ext fun x => by
    rw [tensorFun_tensorMap, tensorFun_tensorMap]
    exact (tensorMap N S).congr' fun b hb => DGModule.Homog.ext rfl (by simp only [h b hb])

theorem tensorFun_id : tensorFun (M := M) S (fun b => 𝟙 (M b).toDGModule) = 𝟙 _ :=
  tensor_dgHom_ext fun x => tensorFun_tensorMap _ x

section Slot

variable {a : Fin p} (ha : a ∈ S) (h : (M a).toComod.carrier →ₗ[k] (M a).toComod.carrier)
  (hh : ∀ {n : ℤ} {v : (M a).toComod.carrier}, v ∈ (M a).deg n → h v ∈ (M a).deg (n + 1))

/-- A tuple raised at one position by a map of degree one. -/
abbrev raiseHomog (x : ∀ b, (M b).toDGModule.Homog) : ∀ b, (M b).toDGModule.Homog :=
  DGModule.slot x a ⟨(x a).degree + 1, h (x a).val, hh (x a).mem⟩

/-- The operator of a map of degree one at one position, on the universal values. -/
def raiseValue (x : ∀ b, (M b).toDGModule.Homog) : (tensor M S).toComod.carrier :=
  ((before S a fun b => (x b).degree).negOnePow : ℤ) •
    (tensorMap M S).toFun (raiseHomog h hh x)

theorem raiseValue_congr {x y : ∀ b, (M b).toDGModule.Homog} (hxy : ∀ b ∈ S, x b = y b) :
    raiseValue (S := S) h hh x = raiseValue (S := S) h hh y := by
  refine congrArg₂ (fun (s : ℤ) (w : (tensor M S).toComod.carrier) => s • w) ?_
    ((tensorMap M S).congr' fun b hb => ?_)
  · refine congrArg (fun n : ℤ => (n.negOnePow : ℤ)) (Finset.sum_congr rfl fun b hb => ?_)
    simp only [hxy b hb]
  · rcases eq_or_ne b a with rfl | hne
    · simp [hxy b hb]
    · simp [hne, hxy b hb]

include ha in
/-- The operator extends to a linear map of degree one. -/
theorem exists_raise :
    ∃ K : (tensor M S).toComod.carrier →ₗ[k] (tensor M S).toComod.carrier,
      (∀ {n : ℤ} {t}, t ∈ (tensor M S).deg n → K t ∈ (tensor M S).deg (n + 1)) ∧
      ∀ x, K ((tensorMap M S).toFun x) = raiseValue h hh x := by
  classical
  let L (d : {b // b ∈ S} → ℤ) (b : {b // b ∈ S}) :
      (M b.1).deg (d b) →ₗ[k] (M b.1).deg (Function.update d ⟨a, ha⟩ (d ⟨a, ha⟩ + 1) b) :=
    (Function.update (fun b : Fin p => (LinearMap.id : (M b).toComod.carrier →ₗ[k] _)) a h b.1 ∘ₗ
      ((M b.1).deg (d b)).subtype).codRestrict _ fun v => by
      rcases eq_or_ne b ⟨a, ha⟩ with rfl | hne
      · simp only [Function.update_self]
        simpa using hh v.2
      · simp only [Function.update_of_ne hne,
          Function.update_of_ne (fun e : b.1 = a => hne (Subtype.ext e))]
        exact v.2
  let G (d : {b // b ∈ S} → ℤ) :
      _root_.MultilinearMap k (fun b : {b // b ∈ S} => (M b.1).deg (d b))
        (tensor M S).toComod.carrier :=
    lowerSign S d ⟨a, ha⟩ •
      (evalAt (tensorMap M S) (Function.update d ⟨a, ha⟩ (d ⟨a, ha⟩ + 1))).compLinearMap (L d)
  obtain ⟨K₀, hK⟩ := exists_plainTensor_factor M S G
  let K : (tensor M S).toComod.carrier →ₗ[k] (tensor M S).toComod.carrier := K₀
  have key : ∀ d v, K (evalAt (tensorMap M S) d v) =
      raiseValue (S := S) h hh (fillTuple d v) := fun d v => by
    refine (hK d v).trans (congrArg₂ (fun (s : ℤ) (w : (tensor M S).toComod.carrier) => s • w)
      ?_ ((tensorMap M S).congr' fun b hb => ?_))
    · refine congrArg (fun n : ℤ => (n.negOnePow : ℤ)) (Finset.sum_congr rfl fun b hb => ?_)
      simp [fillTuple_of_mem _ _ hb, hb]
    · rw [fillTuple_of_mem _ _ hb]
      rcases eq_or_ne b a with rfl | hne
      · exact DGModule.Homog.ext (by simp [fillTuple_of_mem _ _ hb])
          (by simp [L, fillTuple_of_mem _ _ hb])
      · have hne' : (⟨b, hb⟩ : {b // b ∈ S}) ≠ ⟨a, ha⟩ := fun e => hne (congrArg Subtype.val e)
        exact DGModule.Homog.ext (by simp [hne, hne', fillTuple_of_mem _ _ hb])
          (by simp [L, hne, fillTuple_of_mem _ _ hb])
  refine ⟨K, fun {n t} ht => map_mem_of_forall_basis K _ (fun i hi => ?_) ht, fun x => ?_⟩
  · rw [tensorBasis_apply, key]
    refine zsmul_mem ?_ _
    have hdeg := (tensorMap M S).mem' (raiseHomog h hh (fillTuple (fun b => (i b).1)
      fun b => (M b.1).basisIn (i b).1 (i b).2))
    rw [DGModule.degree_slot, Finset.sum_update_of_mem ha, ← Finset.erase_eq] at hdeg
    have hsum : ∑ b ∈ S, (fillTuple (M := M) (S := S) (fun b => (i b).1)
        (fun b => (M b.1).basisIn (i b).1 (i b).2) b).degree = n := by
      rw [← hi, ← Finset.sum_coe_sort S]
      exact Finset.sum_congr rfl fun b _ =>
        congrArg DGModule.Homog.degree (fillTuple_of_mem _ _ b.2)
    rw [← Finset.add_sum_erase _ _ ha] at hsum
    rwa [add_right_comm, hsum] at hdeg
  · refine (congrArg K (evalAt_apply (tensorMap M S) x).symm).trans ((key _ _).trans ?_)
    exact raiseValue_congr h hh fun b hb => fillTuple_of_mem _ _ hb

variable (u : (M a).toDGModule ⟶ (M a).toDGModule)
  (hu : ∀ v, u.toLinearMap v - v = (M a).diff (h v) + h ((M a).diff v))

include ha hu in
/-- The operator is a homotopy between the tensor product with the map at the position and the
identity. -/
theorem raiseValue_homotopy (x : ∀ b, (M b).toDGModule.Homog) :
    (tensor M S).diff (raiseValue h hh x) +
        ∑ b ∈ S, ((before S b fun c => (x c).degree).negOnePow : ℤ) •
          raiseValue h hh (DGModule.slot x b (x b).boundary) =
      (tensorMap M S).toFun (mapHomog (Function.update (fun b => 𝟙 (M b).toDGModule) a u) x) -
        (tensorMap M S).toFun x := by
  classical
  have hd : (tensor M S).diff ((tensorMap M S).toFun (raiseHomog h hh x)) =
      ∑ b ∈ S, ((before S b fun c => (raiseHomog h hh x c).degree).negOnePow : ℤ) •
        (tensorMap M S).toFun
          (DGModule.slot (raiseHomog h hh x) b (raiseHomog h hh x b).boundary) :=
    (tensorMap M S).d_apply' _
  rw [raiseValue, _root_.map_zsmul, hd, Finset.smul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_erase_add _ _ ha]
  have hz : ∀ b ∈ S.erase a, ((before S a fun c => (x c).degree).negOnePow : ℤ) •
      (((before S b fun c => (raiseHomog h hh x c).degree).negOnePow : ℤ) •
        (tensorMap M S).toFun
          (DGModule.slot (raiseHomog h hh x) b (raiseHomog h hh x b).boundary)) +
      ((before S b fun c => (x c).degree).negOnePow : ℤ) •
        raiseValue h hh (DGModule.slot x b (x b).boundary) = 0 := fun b hb => by
    obtain ⟨hba, hbS⟩ := Finset.mem_erase.1 hb
    have hval : raiseHomog h hh (DGModule.slot x b (x b).boundary) =
        DGModule.slot (raiseHomog h hh x) b (raiseHomog h hh x b).boundary := by
      simp [raiseHomog, DGModule.slot, Function.update_of_ne hba,
        Function.update_of_ne hba.symm, Function.update_comm hba.symm]
    rw [raiseValue, hval, sign_smul_smul, sign_smul_smul, ← add_smul]
    refine (congrArg (· • _) ?_).trans (zero_smul ℤ _)
    simp only [DGModule.degree_slot, DGModule.Homog.boundary_degree]
    rcases lt_or_gt_of_ne hba with hlt | hlt
    · rw [before_update a _ hbS, before_update b _ ha, if_pos hlt, if_neg hlt.not_gt]
      simp only [add_zero, Int.negOnePow_add, Units.val_mul]
      rw [show ((x b).degree - 1 - (x b).degree) = -1 by ring, Int.negOnePow_neg, Int.negOnePow_one]
      simp
      ring
    · rw [before_update a _ hbS, before_update b _ ha, if_neg hlt.not_gt, if_pos hlt]
      simp only [add_zero, Int.negOnePow_add, Units.val_mul]
      rw [show ((x a).degree + 1 - (x a).degree) = 1 by ring, Int.negOnePow_one]
      simp
      ring
  rw [Finset.sum_eq_zero hz, zero_add, raiseValue]
  have hb : before S a (fun c => (raiseHomog h hh x c).degree) =
      before S a fun c => (x c).degree := by
    rw [DGModule.degree_slot, before_update a _ ha, if_neg (lt_irrefl a), add_zero]
  have hb' : before S a (fun c => (DGModule.slot x a (x a).boundary c).degree) =
      before S a fun c => (x c).degree := by
    rw [DGModule.degree_slot, before_update a _ ha, if_neg (lt_irrefl a), add_zero]
  have hsq : ∀ (e : ℤ) (v : (tensor M S).toComod.carrier),
      (e.negOnePow : ℤ) • ((e.negOnePow : ℤ) • v) = v := fun e v => by
    rw [sign_smul_smul, ← two_mul, Int.negOnePow_two_mul]
    simp
  rw [hb, hb', hsq, hsq, eq_sub_iff_add_eq]
  have m1 : (M a).diff (h (x a).val) ∈ (M a).deg (x a).degree := by
    have := (M a).d_mem (hh (x a).mem)
    rwa [add_sub_cancel_right] at this
  have m2 : h ((M a).diff (x a).val) ∈ (M a).deg (x a).degree := by
    have := hh ((M a).d_mem (x a).mem)
    rwa [sub_add_cancel] at this
  have e₁ : DGModule.slot (raiseHomog h hh x) a (raiseHomog h hh x a).boundary =
      DGModule.slot x a ⟨(x a).degree, (M a).diff (h (x a).val), m1⟩ := by
    simp only [raiseHomog, DGModule.slot, Function.update_self, Function.update_idem]
    exact congrArg _ (DGModule.Homog.ext (add_sub_cancel_right _ _) rfl)
  have e₂ : raiseHomog h hh (DGModule.slot x a (x a).boundary) =
      DGModule.slot x a ⟨(x a).degree, h ((M a).diff (x a).val), m2⟩ := by
    simp only [raiseHomog, DGModule.slot, Function.update_self, Function.update_idem]
    exact congrArg _ (DGModule.Homog.ext (sub_add_cancel _ _) rfl)
  have e₃ : mapHomog (Function.update (fun b => 𝟙 (M b).toDGModule) a u) x =
      DGModule.slot x a ⟨(x a).degree, u.toLinearMap (x a).val, u.map_mem (x a).mem⟩ := by
    funext b
    rcases eq_or_ne b a with rfl | hne
    · simp
    · rw [show DGModule.slot x a _ b = x b from Function.update_of_ne hne _ _]
      refine DGModule.Homog.ext rfl ?_
      change (Function.update (fun b => 𝟙 (M b).toDGModule) a u b).toLinearMap (x b).val = _
      rw [Function.update_of_ne hne]
      rfl
  rw [e₁, e₂, e₃]
  refine (congrArg (fun w => _ + w) (congrArg (tensorMap M S).toFun
    (Function.update_eq_self a x).symm)).trans ?_
  refine ((congrArg (· + _) ((tensorMap M S).map_add' ha x _ _ m1 m2).symm).trans
    ((tensorMap M S).map_add' ha x _ _ (add_mem m1 m2) (x a).mem).symm).trans ?_
  refine congrArg (tensorMap M S).toFun (congrArg (DGModule.slot x a) (DGModule.Homog.ext rfl ?_))
  exact (eq_sub_iff_add_eq.1 (hu (x a).val).symm)

include ha hh hu in
/-- A map homotopic to the identity at one position gives a quasi-isomorphism. -/
theorem quasiIsomorphisms_tensorFun_update :
    DGModule.quasiIsomorphisms (groundAlgebra k).obj
      (tensorFun S (Function.update (fun b => 𝟙 (M b).toDGModule) a u)) := by
  obtain ⟨K, hKdeg, hK⟩ := exists_raise ha h hh
  let e := tensorFun S (Function.update (fun b => 𝟙 (M b).toDGModule) a u)
  have hom : ∀ t, (tensor M S).diff (K t) + K ((tensor M S).diff t) = e.toLinearMap t - t := by
    refine LinearMap.congr_fun (f := (tensor M S).diff ∘ₗ K + K ∘ₗ (tensor M S).diff)
      (g := e.toLinearMap - LinearMap.id) (tensor_hom_ext M S fun d v => ?_)
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
    refine Eq.trans ?_ (congrArg (· - _) (tensorFun_tensorMap _ (fillTuple d v)).symm)
    refine Eq.trans ?_ (raiseValue_homotopy ha h hh u hu (fillTuple d v))
    refine congrArg₂ (· + ·) (congrArg _ (hK _)) ?_
    refine (congrArg K ((tensorMap M S).d_apply' (fillTuple d v))).trans ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun b _ => (map_zsmul K _ _).trans (congrArg _ (hK _))
  refine fun n => ⟨fun y hy => ⟨y, hy, ?_⟩, fun x hx hb => ?_⟩
  · refine ⟨K y, hKdeg hy.1, ?_⟩
    have h1 := hom y
    rw [show (tensor M S).diff y = 0 from hy.2, map_zero, add_zero] at h1
    exact h1
  · obtain ⟨w, hw, hdw⟩ := hb
    refine ⟨w - K x, sub_mem hw (hKdeg hx.1), ?_⟩
    have h1 := hom x
    rw [show (tensor M S).diff x = 0 from hx.2, map_zero, add_zero] at h1
    change (tensor M S).diff (w - K x) = x
    rw [map_sub, h1, show (tensor M S).diff w = e.toLinearMap x from hdw, sub_sub_cancel]

end Slot

/-- A tensor product of maps homotopic to identities is a quasi-isomorphism. -/
theorem quasiIsomorphisms_tensorFun_of_homotopic (e : ∀ b, (M b).toDGModule ⟶ (M b).toDGModule)
    (he : ∀ b, ∃ h ∈ DGModule.gradedHom (M b).toDGModule (M b).toDGModule 1, ∀ v,
      (e b).toLinearMap v - v = (M b).diff (h v) + h ((M b).diff v)) :
    DGModule.quasiIsomorphisms (groundAlgebra k).obj (tensorFun S e) := by
  classical
  suffices key : ∀ U : Finset (Fin p), U ⊆ S → DGModule.quasiIsomorphisms (groundAlgebra k).obj
      (tensorFun S fun b => if b ∈ U then e b else 𝟙 _) by
    rw [tensorFun_congr (v := fun b => if b ∈ S then e b else 𝟙 _) fun b hb => (if_pos hb).symm]
    exact key S subset_rfl
  intro U
  induction U using Finset.induction_on with
  | empty =>
    intro _
    simp only [Finset.notMem_empty, if_false, tensorFun_id]
    exact DGModule.quasiIsomorphisms_of_bijective Function.bijective_id fun _ y hy => ⟨y, hy, rfl⟩
  | insert a U haU ih =>
    intro hU
    rw [Finset.insert_subset_iff] at hU
    obtain ⟨h, hh, hu⟩ := he a
    have hsm : ∀ (c : k) (v : (M a).toComod.carrier), h (c • v) = c • h v := fun c v => by
      have := hh.2 (show c ∈ (groundAlgebra k).obj.deg 0 by simp [groundDeg]) v
      simpa using this
    let h' : (M a).toComod.carrier →ₗ[k] (M a).toComod.carrier :=
      { toFun := h, map_add' := map_add h, map_smul' := hsm }
    have e₁ : (fun b => if b ∈ insert a U then e b else 𝟙 (M b).toDGModule) = fun b =>
        (if b ∈ U then e b else 𝟙 _) ≫ Function.update (fun b => 𝟙 (M b).toDGModule) a (e a) b := by
      funext b
      rcases eq_or_ne b a with rfl | hne
      · rw [if_pos (Finset.mem_insert_self _ _), if_neg haU, Function.update_self,
          Category.id_comp]
      · rw [Function.update_of_ne hne, Category.comp_id]
        simp [hne]
    rw [e₁, ← tensorFun_comp]
    exact (DGModule.quasiIsomorphisms _).comp_mem _ _ (ih hU.2)
      (quasiIsomorphisms_tensorFun_update hU.1 h' (fun hv => hh.1 hv) (e a) hu)

/-- A homotopy on the models gives one on the complexes. -/
theorem exists_homotopy_of_model {C : ComoduleComplex k H} {e : C.toDGModule ⟶ C.toDGModule}
    {e' : C.model.toDGModule ⟶ C.model.toDGModule}
    (he : ∀ x, e.toLinearMap (C.toModel.symm x) = C.toModel.symm (e'.toLinearMap x))
    {h : C.model.toDGModule.carrier →+ C.model.toDGModule.carrier}
    (hh : h ∈ DGModule.gradedHom C.model.toDGModule C.model.toDGModule 1)
    (hd : ∀ x, e'.toLinearMap x - x = C.model.toDGModule.d (h x) + h (C.model.toDGModule.d x)) :
    ∃ h ∈ DGModule.gradedHom C.toDGModule C.toDGModule 1, ∀ x,
      e.toLinearMap x - x = C.diff (h x) + h (C.diff x) := by
  refine ⟨(C.toModel.symm.toLinearMap.toAddMonoidHom.comp h).comp
    C.toModel.toLinearMap.toAddMonoidHom, ⟨fun {m x} hx => C.toModel_symm_mem
      (hh.1 (C.toModel_mem hx)), fun {i c} hc x => ?_⟩, fun x => ?_⟩
  · change C.toModel.symm (h (C.toModel (c • x))) = _
    refine (congrArg C.toModel.symm ((congrArg h (C.toModel.map_smul c x)).trans
      (hh.2 hc (C.toModel x)))).trans ?_
    exact (_root_.map_zsmul C.toModel.symm _ _).trans
      (congrArg (_ • ·) (C.toModel.symm.map_smul c _))
  · have h₁ := congrArg C.toModel.symm (hd (C.toModel x))
    refine Eq.trans ?_ (h₁.trans ((map_add C.toModel.symm _ _).trans (congrArg₂ (· + ·) ?_ ?_)))
    · refine Eq.trans ?_ (map_sub C.toModel.symm _ _).symm
      exact congrArg₂ (· - ·) (((congrArg e.toLinearMap (C.toModel.symm_apply_apply x)).symm).trans
        (he _)) (C.toModel.symm_apply_apply x).symm
    · exact C.ofModel.map_d (h (C.toModel x))
    · exact congrArg (fun z => C.toModel.symm (h z)) (C.toModel_diff x).symm

/-- A quasi-isomorphism of complexes of comodules has an inverse up to homotopy as a map of
complexes of vector spaces. -/
theorem exists_homotopyInverse {C D : ComoduleComplex k H} (u : C.toDGModule ⟶ D.toDGModule)
    (hu : DGModule.quasiIsomorphisms (groundAlgebra k).obj u) :
    ∃ v : D.toDGModule ⟶ C.toDGModule,
      (∃ h ∈ DGModule.gradedHom C.toDGModule C.toDGModule 1, ∀ x,
        (u ≫ v).toLinearMap x - x = C.diff (h x) + h (C.diff x)) ∧
      ∃ h ∈ DGModule.gradedHom D.toDGModule D.toDGModule 1, ∀ x,
        (v ≫ u).toLinearMap x - x = D.diff (h x) + h (D.diff x) := by
  obtain ⟨g, ⟨h, hh, hd⟩, h', hh', hd'⟩ :=
    DGModule.exists_homotopy_inverse (quasiIsomorphisms_modelHom u hu)
  let v : D.toDGModule ⟶ C.toDGModule :=
    { toLinearMap := (g ≫ C.ofModel).toLinearMap ∘ₗ D.toModel.toLinearMap
      map_mem := fun hx => (g ≫ C.ofModel).map_mem (D.toModel_mem hx)
      map_d := fun x => (congrArg (g ≫ C.ofModel).toLinearMap (D.toModel_diff x)).trans
        ((g ≫ C.ofModel).map_d _) }
  refine ⟨v, exists_homotopy_of_model (fun x => ?_) hh hd,
    exists_homotopy_of_model (fun x => ?_) hh' hd'⟩
  · rfl
  · change u.toLinearMap (C.toModel.symm (g.toLinearMap (D.toModel (D.toModel.symm x)))) =
      D.toModel.symm (D.toModel (u.toLinearMap (C.toModel.symm (g.toLinearMap x))))
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]

/-- A tensor product of quasi-isomorphisms is a quasi-isomorphism. -/
theorem quasiIsomorphisms_tensorFun (u : ∀ b, (M b).toDGModule ⟶ (N b).toDGModule)
    (hu : ∀ b, DGModule.quasiIsomorphisms (groundAlgebra k).obj (u b)) :
    DGModule.quasiIsomorphisms (groundAlgebra k).obj (tensorFun S u) := by
  choose v hv hv' using fun b => exists_homotopyInverse (u b) (hu b)
  have h₁ : DGModule.quasiIsomorphisms _ (tensorFun S u ≫ tensorFun S v) := by
    rw [tensorFun_comp]
    exact quasiIsomorphisms_tensorFun_of_homotopic _ hv
  have h₂ : DGModule.quasiIsomorphisms _ (tensorFun S v ≫ tensorFun S u) := by
    rw [tensorFun_comp]
    exact quasiIsomorphisms_tensorFun_of_homotopic _ hv'
  intro n
  refine ⟨fun y hy => ?_, fun x hx hb =>
    (h₁ n).2 x hx (DGModule.map_mem_boundaries (tensorFun S v) hb)⟩
  obtain ⟨x, hx, hxy⟩ := (h₂ n).1 y hy
  exact ⟨(tensorFun S v).toLinearMap x, DGModule.map_mem_cycles _ hx, hxy⟩

end DerivedGeometry.ComoduleComplex
