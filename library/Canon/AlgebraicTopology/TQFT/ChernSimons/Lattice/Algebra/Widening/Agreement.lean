import Canon.AlgebraicTopology.TQFT.ChernSimons.Lattice.Algebra


noncomputable section

namespace LinkGraph

open TensorProduct Coalgebra HopfAlgebra

section Slot

variable {k H M N : Type*} [CommRing k] [Ring H] [Bialgebra k H] [AddCommGroup M] [Module k M]
  [AddCommGroup N] [Module k N]

theorem condRep_eq_conj_of_pos {p : Prop} [Decidable p] (hp : p) [Subsingleton (PLift p)]
    (σ : H →ₐ[k] Module.End k M) :
    Bialgebra.condRep p σ = ((PiTensorProduct.subsingletonEquiv (R := k)
      (s := fun _ : PLift p => M) ⟨hp⟩).symm.conjAlgEquiv k).toAlgHom.comp σ := by
  rw [Bialgebra.condRep, dif_pos hp]

theorem condRep_apply_of_neg {p : Prop} [Decidable p] (hp : ¬p) (σ : H →ₐ[k] Module.End k M)
    (ξ : H) : Bialgebra.condRep p σ ξ = algebraMap k _ (counit (R := k) ξ) := by
  have : IsEmpty (PLift p) := ⟨fun a => hp a.down⟩
  rw [Bialgebra.condRep, dif_neg hp]
  exact AlgEquiv.commutes ((PiTensorProduct.isEmptyEquiv (R := k) (s := fun _ : PLift p => M)
    (PLift p)).symm.conjAlgEquiv k) (counit (R := k) ξ)

theorem condRep_tprod_of_pos {p : Prop} [Decidable p] (hp : p) (σ : H →ₐ[k] Module.End k M)
    (ξ : H) (m : M) : Bialgebra.condRep p σ ξ (PiTensorProduct.tprod k fun _ => m) =
      PiTensorProduct.tprod k fun _ => σ ξ m := by
  have : Subsingleton (PLift p) := ⟨fun a b => by cases a; cases b; rfl⟩
  rw [condRep_eq_conj_of_pos hp]
  change (PiTensorProduct.subsingletonEquiv (R := k) (s := fun _ : PLift p => M) ⟨hp⟩).symm
    (σ ξ (PiTensorProduct.subsingletonEquiv (R := k) (s := fun _ : PLift p => M) ⟨hp⟩
      (PiTensorProduct.tprod k fun _ => m))) = _
  rw [PiTensorProduct.subsingletonEquiv_apply_tprod, PiTensorProduct.subsingletonEquiv_symm_apply]
  congr 1

theorem tensorRep_tmul_of_counit_right (σ₁ : H →ₐ[k] Module.End k M)
    (σ₂ : H →ₐ[k] Module.End k N) (h₂ : ∀ ξ, σ₂ ξ = algebraMap k _ (counit (R := k) ξ)) (ξ : H)
    (a : M) (b : N) : Bialgebra.tensorRep σ₁ σ₂ ξ (a ⊗ₜ b) = σ₁ ξ a ⊗ₜ b := by
  have key : ∀ t : H ⊗[k] H, Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
      (Algebra.TensorProduct.map σ₁ σ₂ t) (a ⊗ₜ b) =
        σ₁ (TensorProduct.rid k H (LinearMap.lTensor H (counit (R := k)) t)) a ⊗ₜ b := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      simp only [Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply,
        TensorProduct.AlgebraTensorModule.map_tmul, h₂, Module.algebraMap_end_apply,
        LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul, LinearMap.smul_apply]
      exact (TensorProduct.smul_tmul _ _ _).symm
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, TensorProduct.add_tmul]
  have h := key (comul (R := k) ξ)
  rw [Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul] at h
  exact h

theorem tensorRep_tmul_of_counit_left (σ₁ : H →ₐ[k] Module.End k M)
    (σ₂ : H →ₐ[k] Module.End k N) (h₁ : ∀ ξ, σ₁ ξ = algebraMap k _ (counit (R := k) ξ)) (ξ : H)
    (a : M) (b : N) : Bialgebra.tensorRep σ₁ σ₂ ξ (a ⊗ₜ b) = a ⊗ₜ σ₂ ξ b := by
  have key : ∀ t : H ⊗[k] H, Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
      (Algebra.TensorProduct.map σ₁ σ₂ t) (a ⊗ₜ b) =
        a ⊗ₜ σ₂ (TensorProduct.lid k H (LinearMap.rTensor H (counit (R := k)) t)) b := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      simp only [Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply,
        TensorProduct.AlgebraTensorModule.map_tmul, h₁, Module.algebraMap_end_apply,
        LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul, LinearMap.smul_apply]
      exact TensorProduct.smul_tmul _ _ _
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, TensorProduct.tmul_add]
  have h := key (comul (R := k) ξ)
  rw [Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul] at h
  exact h

end Slot

variable {k : Type*} [CommRing k] {V L : Type*} [DecidableEq V] (Γ : LinkGraph V L)
  {G : V → Type*} [∀ x, Ring (G x)] [∀ x, HopfAlgebra k (G x)] {M : Type*} [AddCommGroup M]
  [Module k M]

section Local

variable (M) in
def targetSlotEquiv {i : L} {z : V} (ht : Γ.target i = z) (hs : Γ.source i ≠ z) :
    ((⨂[k] _ : PLift (Γ.target i = z), M) ⊗[k]
      (⨂[k] _ : PLift (Γ.source i = z), Module.Dual k M)) ≃ₗ[k] M :=
  haveI : Subsingleton (PLift (Γ.target i = z)) := ⟨fun a b => by cases a; cases b; rfl⟩
  haveI : IsEmpty (PLift (Γ.source i = z)) := ⟨fun a => hs a.down⟩
  TensorProduct.congr (PiTensorProduct.subsingletonEquiv ⟨ht⟩) (PiTensorProduct.isEmptyEquiv _) ≪≫ₗ
    TensorProduct.rid k M

variable (M) in
def sourceSlotEquiv {i : L} {z : V} (hs : Γ.source i = z) (ht : Γ.target i ≠ z) :
    ((⨂[k] _ : PLift (Γ.target i = z), M) ⊗[k]
      (⨂[k] _ : PLift (Γ.source i = z), Module.Dual k M)) ≃ₗ[k] Module.Dual k M :=
  haveI : IsEmpty (PLift (Γ.target i = z)) := ⟨fun a => ht a.down⟩
  haveI : Subsingleton (PLift (Γ.source i = z)) := ⟨fun a b => by cases a; cases b; rfl⟩
  TensorProduct.congr (PiTensorProduct.isEmptyEquiv _) (PiTensorProduct.subsingletonEquiv ⟨hs⟩) ≪≫ₗ
    TensorProduct.lid k (Module.Dual k M)

variable (M) in
def offSlotEquiv {i : L} {z : V} (ht : Γ.target i ≠ z) (hs : Γ.source i ≠ z) :
    ((⨂[k] _ : PLift (Γ.target i = z), M) ⊗[k]
      (⨂[k] _ : PLift (Γ.source i = z), Module.Dual k M)) ≃ₗ[k] k :=
  haveI : IsEmpty (PLift (Γ.target i = z)) := ⟨fun a => ht a.down⟩
  haveI : IsEmpty (PLift (Γ.source i = z)) := ⟨fun a => hs a.down⟩
  TensorProduct.congr (PiTensorProduct.isEmptyEquiv _) (PiTensorProduct.isEmptyEquiv _) ≪≫ₗ
    TensorProduct.lid k k

def IsPrintedLocalRep (τ : ∀ x, G x →ₐ[k] Module.End k M) (i : L) (z : V)
    (ρ : G z →ₐ[k] Module.End k ((⨂[k] _ : PLift (Γ.target i = z), M) ⊗[k]
      (⨂[k] _ : PLift (Γ.source i = z), Module.Dual k M))) : Prop :=
  (∀ (ht : Γ.target i = z) (hs : Γ.source i ≠ z),
    ρ = ((Γ.targetSlotEquiv M ht hs).symm.conjAlgEquiv k).toAlgHom.comp (τ z)) ∧
  (∀ (hs : Γ.source i = z) (ht : Γ.target i ≠ z),
    ρ = ((Γ.sourceSlotEquiv M hs ht).symm.conjAlgEquiv k).toAlgHom.comp (dualRep (τ z))) ∧
  ∀ (ht : Γ.target i ≠ z) (hs : Γ.source i ≠ z),
    ρ = ((Γ.offSlotEquiv M ht hs).symm.conjAlgEquiv k).toAlgHom.comp (Bialgebra.unitRep k (G z))

theorem linkLocalRep_eq_conj_target (τ : ∀ x, G x →ₐ[k] Module.End k M) {i : L} {z : V}
    (ht : Γ.target i = z) (hs : Γ.source i ≠ z) :
    Γ.linkLocalRep τ i z =
      ((Γ.targetSlotEquiv M ht hs).symm.conjAlgEquiv k).toAlgHom.comp (τ z) := by
  refine AlgHom.ext fun ξ => LinearMap.ext fun w => ?_
  obtain ⟨m, rfl⟩ := (Γ.targetSlotEquiv M ht hs).symm.surjective w
  have : Subsingleton (PLift (Γ.target i = z)) := ⟨fun a b => by cases a; cases b; rfl⟩
  have : IsEmpty (PLift (Γ.source i = z)) := ⟨fun a => hs a.down⟩
  simp only [AlgHom.comp_apply]
  simp only [targetSlotEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    TensorProduct.rid_symm_apply, TensorProduct.congr_symm_tmul]
  rw [linkLocalRep, tensorRep_tmul_of_counit_right _ _ (condRep_apply_of_neg hs _),
    condRep_eq_conj_of_pos ht]
  simp

theorem linkLocalRep_eq_conj_source (τ : ∀ x, G x →ₐ[k] Module.End k M) {i : L} {z : V}
    (hs : Γ.source i = z) (ht : Γ.target i ≠ z) :
    Γ.linkLocalRep τ i z =
      ((Γ.sourceSlotEquiv M hs ht).symm.conjAlgEquiv k).toAlgHom.comp (dualRep (τ z)) := by
  refine AlgHom.ext fun ξ => LinearMap.ext fun w => ?_
  obtain ⟨f, rfl⟩ := (Γ.sourceSlotEquiv M hs ht).symm.surjective w
  have : IsEmpty (PLift (Γ.target i = z)) := ⟨fun a => ht a.down⟩
  have : Subsingleton (PLift (Γ.source i = z)) := ⟨fun a b => by cases a; cases b; rfl⟩
  simp only [AlgHom.comp_apply]
  simp only [sourceSlotEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    TensorProduct.lid_symm_apply, TensorProduct.congr_symm_tmul]
  rw [linkLocalRep, tensorRep_tmul_of_counit_left (Bialgebra.condRep _ (τ z))
    (Bialgebra.condRep _ (dualRep (τ z))) (condRep_apply_of_neg ht _), condRep_eq_conj_of_pos hs]
  simp

theorem linkLocalRep_apply_of_ne (τ : ∀ x, G x →ₐ[k] Module.End k M) {i : L} {z : V}
    (ht : Γ.target i ≠ z) (hs : Γ.source i ≠ z) (ξ : G z) :
    Γ.linkLocalRep τ i z ξ = algebraMap k _ (counit (R := k) ξ) := by
  refine TensorProduct.ext' fun a b => ?_
  rw [linkLocalRep, tensorRep_tmul_of_counit_right _ _ (condRep_apply_of_neg hs _),
    condRep_apply_of_neg ht, Module.algebraMap_end_apply, Module.algebraMap_end_apply,
    TensorProduct.smul_tmul']

theorem linkLocalRep_eq_conj_off (τ : ∀ x, G x →ₐ[k] Module.End k M) {i : L} {z : V}
    (ht : Γ.target i ≠ z) (hs : Γ.source i ≠ z) :
    Γ.linkLocalRep τ i z =
      ((Γ.offSlotEquiv M ht hs).symm.conjAlgEquiv k).toAlgHom.comp (Bialgebra.unitRep k (G z)) := by
  refine AlgHom.ext fun ξ => ?_
  rw [linkLocalRep_apply_of_ne Γ τ ht hs, AlgHom.comp_apply]
  exact (AlgEquiv.commutes ((Γ.offSlotEquiv M ht hs).symm.conjAlgEquiv k)
    (counit (R := k) ξ)).symm

theorem isPrintedLocalRep_linkLocalRep (τ : ∀ x, G x →ₐ[k] Module.End k M) (i : L) (z : V) :
    Γ.IsPrintedLocalRep τ i z (Γ.linkLocalRep τ i z) :=
  ⟨fun ht hs => Γ.linkLocalRep_eq_conj_target τ ht hs,
    fun hs ht => Γ.linkLocalRep_eq_conj_source τ hs ht,
    fun ht hs => Γ.linkLocalRep_eq_conj_off τ ht hs⟩

end Local

section Carrier

theorem splitOffEquiv_tprod {R ι : Type*} [CommSemiring R] [DecidableEq ι] (s : ι → Type*)
    [∀ i, AddCommMonoid (s i)] [∀ i, Module R (s i)] (y : ι) (f : ∀ z, s z) :
    PiTensorProduct.splitOffEquiv s y (PiTensorProduct.tprod R f) =
      f y ⊗ₜ PiTensorProduct.tprod R fun z : {z // z ≠ y} => f z := by
  simp only [PiTensorProduct.splitOffEquiv, LinearEquiv.trans_apply,
    PiTensorProduct.reindex_tprod, PiTensorProduct.tmulEquivDep_symm_apply]
  exact (TensorProduct.congr_tmul _ _ _ _).trans
    (congrArg₂ (· ⊗ₜ ·) (PiTensorProduct.subsingletonEquiv_apply_tprod _ _) rfl)

theorem dualRep_apply_eq_dualMap {H : Type*} [Ring H] [HopfAlgebra k H]
    (σ : H →ₐ[k] Module.End k M) (ξ : H) : dualRep σ ξ = (σ (antipode k ξ)).dualMap :=
  rfl

variable [Fintype V]

theorem linkCarrierEquiv_tprod_family (i : L) (h : Γ.source i ≠ Γ.target i) (m : V → M)
    (f : V → Module.Dual k M) :
    Γ.linkCarrierEquiv M i h (PiTensorProduct.tprod k fun z =>
      (PiTensorProduct.tprod k fun _ => m z) ⊗ₜ (PiTensorProduct.tprod k fun _ => f z)) =
        m (Γ.target i) ⊗ₜ f (Γ.source i) := by
  simp [LinkGraph.linkCarrierEquiv, splitOffEquiv_tprod]

theorem linkCarrierEquiv_conj_linkRep_tprod (τ : ∀ x, G x →ₐ[k] Module.End k M) (i : L)
    (h : Γ.source i ≠ Γ.target i) (ξ : ∀ z, G z) :
    (Γ.linkCarrierEquiv M i h).conjAlgEquiv k (Γ.linkRep τ i (PiTensorProduct.tprod k ξ)) =
      (∏ z ∈ (Finset.univ.erase (Γ.target i)).erase (Γ.source i), counit (R := k) (ξ z)) •
        TensorProduct.map (τ (Γ.target i) (ξ (Γ.target i)))
          (dualRep (τ (Γ.source i)) (ξ (Γ.source i))) := by
  refine TensorProduct.ext' fun m f => ?_
  set c : V → k := fun z =>
    if z = Γ.target i ∨ z = Γ.source i then 1 else counit (R := k) (ξ z) with hc
  have hsymm : (Γ.linkCarrierEquiv M i h).symm (m ⊗ₜ f) = PiTensorProduct.tprod k fun _ =>
      (PiTensorProduct.tprod k fun _ => m) ⊗ₜ (PiTensorProduct.tprod k fun _ => f) :=
    (LinearEquiv.symm_apply_eq _).2
      (Γ.linkCarrierEquiv_tprod_family i h (fun _ => m) (fun _ => f)).symm
  have hloc : ∀ z, Γ.linkLocalRep τ i z (ξ z)
      ((PiTensorProduct.tprod k fun _ => m) ⊗ₜ (PiTensorProduct.tprod k fun _ => f)) =
      c z • ((PiTensorProduct.tprod k fun _ =>
          if z = Γ.target i then τ (Γ.target i) (ξ (Γ.target i)) m else m) ⊗ₜ
        (PiTensorProduct.tprod k fun _ =>
          if z = Γ.source i then dualRep (τ (Γ.source i)) (ξ (Γ.source i)) f else f)) := by
    intro z
    by_cases hzt : z = Γ.target i
    · subst hzt
      rw [linkLocalRep, tensorRep_tmul_of_counit_right _ _ (condRep_apply_of_neg h _),
        condRep_tprod_of_pos rfl]
      simp [c, Ne.symm h]
    · by_cases hzs : z = Γ.source i
      · subst hzs
        rw [linkLocalRep, tensorRep_tmul_of_counit_left (Bialgebra.condRep _ (τ _))
          (Bialgebra.condRep _ (dualRep (τ _))) (condRep_apply_of_neg (Ne.symm h) _),
          condRep_tprod_of_pos rfl]
        simp [c, h]
      · rw [Γ.linkLocalRep_apply_of_ne τ (Ne.symm hzt) (Ne.symm hzs), Module.algebraMap_end_apply]
        simp [c, hzt, hzs]
  have hprod : ∏ z, c z =
      ∏ z ∈ (Finset.univ.erase (Γ.target i)).erase (Γ.source i), counit (R := k) (ξ z) := by
    rw [← Finset.prod_erase Finset.univ (a := Γ.target i) (by simp [c]),
      ← Finset.prod_erase _ (a := Γ.source i) (by simp [c])]
    refine Finset.prod_congr rfl fun z hz => ?_
    simp only [Finset.mem_erase] at hz
    simp [c, hz.1, hz.2.1]
  rw [LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  simp only [LinearEquiv.coe_coe]
  rw [hsymm]
  simp only [linkRep, ChernSimons.gaugeRep, PiTensorProduct.liftAlgHom_apply,
    PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    PiTensorProduct.mapMultilinear_apply, AlgHom.toLinearMap_apply, PiTensorProduct.map_tprod]
  rw [show (fun z => Γ.linkLocalRep τ i z (ξ z)
      ((PiTensorProduct.tprod k fun _ => m) ⊗ₜ (PiTensorProduct.tprod k fun _ => f))) =
      fun z => c z • ((PiTensorProduct.tprod k fun _ =>
          if z = Γ.target i then τ (Γ.target i) (ξ (Γ.target i)) m else m) ⊗ₜ
        (PiTensorProduct.tprod k fun _ =>
          if z = Γ.source i then dualRep (τ (Γ.source i)) (ξ (Γ.source i)) f else f))
      from funext hloc, MultilinearMap.map_smul_univ, map_smul,
    Γ.linkCarrierEquiv_tprod_family i h, hprod, LinearMap.smul_apply, TensorProduct.map_tmul]
  simp

def IsPrintedLinkRep (τ : ∀ x, G x →ₐ[k] Module.End k M) (i : L)
    (ρ : ChernSimons.GaugeAlgebra k G →ₐ[k] Module.End k (M ⊗[k] Module.Dual k M)) : Prop :=
  (∀ ξ : G (Γ.target i), ρ (PiTensorProduct.singleAlgHom (Γ.target i) ξ) =
    LinearMap.rTensor (Module.Dual k M) (τ (Γ.target i) ξ)) ∧
  (∀ ξ : G (Γ.source i), ρ (PiTensorProduct.singleAlgHom (Γ.source i) ξ) =
    LinearMap.lTensor M (τ (Γ.source i) (antipode k ξ)).dualMap) ∧
  ∀ z, z ≠ Γ.target i → z ≠ Γ.source i → ∀ ξ : G z,
    ρ (PiTensorProduct.singleAlgHom z ξ) = algebraMap k _ (counit (R := k) ξ)

theorem isPrintedLinkRep_linkRep (τ : ∀ x, G x →ₐ[k] Module.End k M) (i : L)
    (h : Γ.source i ≠ Γ.target i) :
    Γ.IsPrintedLinkRep τ i
      (((Γ.linkCarrierEquiv M i h).conjAlgEquiv k).toAlgHom.comp (Γ.linkRep τ i)) := by
  have key : ∀ (z : V) (ξ : G z), (((Γ.linkCarrierEquiv M i h).conjAlgEquiv k).toAlgHom.comp
      (Γ.linkRep τ i)) (PiTensorProduct.singleAlgHom z ξ) =
      (∏ w ∈ (Finset.univ.erase (Γ.target i)).erase (Γ.source i),
        counit (R := k) (Pi.mulSingle z ξ w)) •
        TensorProduct.map (τ (Γ.target i) (Pi.mulSingle z ξ (Γ.target i)))
          (dualRep (τ (Γ.source i)) (Pi.mulSingle z ξ (Γ.source i))) := fun z ξ =>
    Γ.linkCarrierEquiv_conj_linkRep_tprod τ i h _
  refine ⟨fun ξ => ?_, fun ξ => ?_, fun z hzt hzs ξ => ?_⟩
  · rw [key, Finset.prod_eq_one fun w hw => ?_]
    · rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne h, map_one, one_smul]
      rfl
    · simp only [Finset.mem_erase] at hw
      rw [Pi.mulSingle_eq_of_ne hw.2.1, Bialgebra.counit_one]
  · rw [key, Finset.prod_eq_one fun w hw => ?_]
    · rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne (Ne.symm h), map_one, one_smul]
      rfl
    · simp only [Finset.mem_erase] at hw
      rw [Pi.mulSingle_eq_of_ne hw.1, Bialgebra.counit_one]
  · rw [key, Finset.prod_eq_single z
      (fun w _ hw => by rw [Pi.mulSingle_eq_of_ne hw, Bialgebra.counit_one])
      (fun hz => absurd (by simp [hzt, hzs]) hz), Pi.mulSingle_eq_same,
      Pi.mulSingle_eq_of_ne (Ne.symm hzt), Pi.mulSingle_eq_of_ne (Ne.symm hzs), map_one, map_one,
      Module.End.one_eq_id, Module.End.one_eq_id, TensorProduct.map_id,
      Algebra.algebraMap_eq_smul_one]
    rfl

end Carrier

end LinkGraph
