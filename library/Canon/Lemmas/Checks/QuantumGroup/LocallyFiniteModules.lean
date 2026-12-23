/-
Locally finite modules over Lusztig's quantum group of a reductive group, as objects of Rep_q(G).
-/
import Canon.Lemmas.QuantumGroup.LusztigRep.Grading
import Canon.Lemmas.QuantumGroup.RestrictedCharacter
import Canon.Lemmas.QuantumGroup.RestrictedCrossRelations
import Canon.Lemmas.QuantumGroup.RestrictedWeightIndependence
import Canon.Lemmas.RootSystem.CartanDet
import Canon.QuantumGroup.LusztigRepLocallyFinite
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Locally finite modules over the quantum group of a reductive group

Let `G` be a connected reductive group with weight lattice `Λ` and `q` a unit of a field, for
instance a root of unity.

* For every `G` a locally finite module graded by `Λ` is integrable: each vector is killed by almost
  all divided powers.
* If the simple coroots separate the weights, that is for semisimple `G`, the action determines the
  grading, and the objects of `Rep_q(G)` are the locally finite modules that are spanned by vectors
  of weights in `Λ`.

## Main definitions

* `Checks.LocallyFiniteModules.weightSpace ρ x`: the vectors of weight `x`.

## Main results

* `Checks.LocallyFiniteModules.exists_object_of_grading`: locally finite graded modules are objects.
* `Checks.LocallyFiniteModules.injective_coroot_iff`: when the simple coroots separate the weights.
* `Checks.LocallyFiniteModules.weight_eq_weightSpace`: the action determines the grading.
* `Checks.LocallyFiniteModules.exists_object_iff`: the modules that underlie objects.
* `Checks.LocallyFiniteModules.existsUnique_iso`: each underlies only one object.
-/

open CategoryTheory QuantumGroup

noncomputable section

universe u

namespace Checks.LocallyFiniteModules

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [Field k] {q : kˣ}
  {V : Type u} [AddCommGroup V] [Module k V]
  (ρ : RestrictedUq G.latticeDatum k q →ₐ[k] Module.End k V)

/-- The vectors of weight `x`: those which the Cartan part multiplies by its values at `x`. -/
def weightSpace (x : Λ) : Submodule k V :=
  (⨅ μ : Λ →+ ℤ, LinearMap.eqLocus (ρ (RestrictedUq.K G.latticeDatum k q μ))
      (((q ^ μ x : kˣ) : k) • LinearMap.id)) ⊓
    ⨅ (i : I) (c : ℤ) (t : ℕ),
      LinearMap.eqLocus (ρ (RestrictedUq.kBinomial G.latticeDatum k q i c t))
        (qBinomialInt (q ^ G.cartan.d i) (G.coroot i x + c) t • LinearMap.id)

/-- A vector has weight `x` exactly when every `K_μ` and every binomial element of the Cartan part
multiplies it by the value at `x`. -/
theorem mem_weightSpace {x : Λ} {v : V} :
    v ∈ weightSpace ρ x ↔
      (∀ μ : Λ →+ ℤ,
        ρ (RestrictedUq.K G.latticeDatum k q μ) v = ((q ^ μ x : kˣ) : k) • v) ∧
      ∀ (i : I) (c : ℤ) (t : ℕ), ρ (RestrictedUq.kBinomial G.latticeDatum k q i c t) v =
        qBinomialInt (q ^ G.cartan.d i) (G.coroot i x + c) t • v := by
  simp only [weightSpace, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_eqLocus,
    LinearMap.smul_apply, LinearMap.id_apply]

/-- The divided powers of `E_i` raise the weight. -/
theorem E_apply_mem_weightSpace (i : I) (r : ℕ) {x : Λ} {v : V} (hv : v ∈ weightSpace ρ x) :
    ρ (RestrictedUq.E G.latticeDatum k q i r) v ∈ weightSpace ρ (x + r • G.root i) := by
  obtain ⟨hK, hB⟩ := (mem_weightSpace ρ).1 hv
  refine (mem_weightSpace ρ).2 ⟨fun μ => ?_, fun j c t => ?_⟩
  · rw [← Module.End.mul_apply, ← map_mul, RestrictedUq.K_mul_E, map_smul, LinearMap.smul_apply,
      map_mul, Module.End.mul_apply, hK, map_smul, smul_smul, G.latticeDatum_pairing, map_add,
      map_nsmul, nsmul_eq_mul, zpow_add, mul_comm (r : ℤ), zpow_mul, zpow_natCast,
      mul_comm (q ^ μ x), Units.val_mul, Units.val_pow_eq_pow_val]
  · rw [← Module.End.mul_apply, ← map_mul, RestrictedUq.kBinomial_mul_E_of, map_mul,
      Module.End.mul_apply, hB, map_smul, map_add, map_nsmul, G.coroot_root, nsmul_eq_mul]
    congr 2
    ring

/-- The divided powers of `F_i` lower the weight. -/
theorem F_apply_mem_weightSpace (i : I) (r : ℕ) {x : Λ} {v : V} (hv : v ∈ weightSpace ρ x) :
    ρ (RestrictedUq.F G.latticeDatum k q i r) v ∈ weightSpace ρ (x - r • G.root i) := by
  obtain ⟨hK, hB⟩ := (mem_weightSpace ρ).1 hv
  refine (mem_weightSpace ρ).2 ⟨fun μ => ?_, fun j c t => ?_⟩
  · rw [← Module.End.mul_apply, ← map_mul, RestrictedUq.K_mul_F, map_smul, LinearMap.smul_apply,
      map_mul, Module.End.mul_apply, hK, map_smul, smul_smul, G.latticeDatum_pairing, map_sub,
      map_nsmul, nsmul_eq_mul, sub_eq_add_neg, zpow_add, mul_comm (r : ℤ), ← neg_mul, zpow_mul,
      zpow_natCast, mul_comm (q ^ μ x), Units.val_mul, Units.val_pow_eq_pow_val]
  · rw [← Module.End.mul_apply, ← map_mul, RestrictedUq.kBinomial_mul_F_of, map_mul,
      Module.End.mul_apply, hB, map_smul, map_sub, map_nsmul, G.coroot_root, nsmul_eq_mul]
    congr 2
    ring

/-- The multiples of a simple root are different. -/
theorem injective_nsmul_root (i : I) : Function.Injective fun r : ℕ => r • G.root i :=
  fun r s h => by
    have h1 := congrArg (G.coroot i) h
    simp only [map_nsmul, G.coroot_root, G.cartan.cartan_diag, nsmul_eq_mul] at h1
    exact_mod_cast mul_right_cancel₀ two_ne_zero h1

section Integrable

variable {ρ} {𝒲 : Λ → Submodule k V} (hind : iSupIndep 𝒲) (hsup : ⨆ x, 𝒲 x = ⊤)
  (hfin : ∀ v : V, ∃ N : Submodule k V, v ∈ N ∧ Module.Finite k N ∧ ∀ a, ∀ w ∈ N, ρ a w ∈ N)

include hind hsup hfin in
/-- In a locally finite graded module almost all elements of a sequence that shifts the degrees by
different amounts kill a given vector. -/
theorem finite_setOf_apply_ne_zero {u : ℕ → RestrictedUq G.latticeDatum k q} {s : ℕ → Λ}
    (hs : Function.Injective s) (hu : ∀ r x, ∀ v ∈ 𝒲 x, ρ (u r) v ∈ 𝒲 (x + s r)) (v : V) :
    {r | ρ (u r) v ≠ 0}.Finite := by
  have hv : v ∈ ⨆ x, 𝒲 x := hsup ▸ Submodule.mem_top
  induction hv using Submodule.iSup_induction' with
  | zero => simp
  | mem x v hv =>
    obtain ⟨N, hvN, _, hN⟩ := hfin v
    have h : LinearIndependent k fun r : {r | ρ (u r) v ≠ 0} => ρ (u r) v :=
      (hind.comp (((add_right_injective x).comp hs).comp Subtype.val_injective)).linearIndependent
        _ (fun r => hu r x v hv) fun r => r.2
    have h' : LinearIndependent k fun r : {r | ρ (u r) v ≠ 0} => (⟨ρ (u r) v, hN _ v hvN⟩ : N) :=
      LinearIndependent.of_comp N.subtype h
    have := h'.finite
    exact Set.toFinite _
  | add v w _ _ hv hw =>
    refine (hv.union hw).subset fun r hr => ?_
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hcon
    exact hr (by rw [map_add, hcon.1, hcon.2, add_zero])

variable (hK : ∀ (μ : Λ →+ ℤ) (x : Λ), ∀ v ∈ 𝒲 x,
    ρ (RestrictedUq.K G.latticeDatum k q μ) v = ((q ^ μ x : kˣ) : k) • v)
  (hE : ∀ (i : I) (r : ℕ) (x : Λ), ∀ v ∈ 𝒲 x,
    ρ (RestrictedUq.E G.latticeDatum k q i r) v ∈ 𝒲 (x + r • G.root i))
  (hF : ∀ (i : I) (r : ℕ) (x : Λ), ∀ v ∈ 𝒲 x,
    ρ (RestrictedUq.F G.latticeDatum k q i r) v ∈ 𝒲 (x - r • G.root i))

include hK hE hF in
/-- The homogeneous parts of a stable subspace span a stable subspace. -/
theorem apply_mem_iSup_inf {N : Submodule k V} (hN : ∀ a, ∀ w ∈ N, ρ a w ∈ N)
    (a : RestrictedUq G.latticeDatum k q) {v : V} (hv : v ∈ ⨆ x, N ⊓ 𝒲 x) :
    ρ a v ∈ ⨆ x, N ⊓ 𝒲 x := by
  have key : ∀ b : RestrictedUq G.latticeDatum k q,
      (∀ x, ∀ w ∈ 𝒲 x, ∃ y, ρ b w ∈ 𝒲 y) → ∀ w ∈ ⨆ x, N ⊓ 𝒲 x, ρ b w ∈ ⨆ x, N ⊓ 𝒲 x := by
    intro b hb w hw
    induction hw using Submodule.iSup_induction' with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add w w' _ _ hw hw' => rw [map_add]; exact Submodule.add_mem _ hw hw'
    | mem x w hw =>
      obtain ⟨y, hy⟩ := hb x w hw.2
      exact Submodule.mem_iSup_of_mem y ⟨hN b w hw.1, hy⟩
  exact RestrictedUq.map_mem_of_generators G.latticeDatum k q ρ _
    (fun i r => key _ fun x w hw => ⟨_, hE i r x w hw⟩)
    (fun i r => key _ fun x w hw => ⟨_, hF i r x w hw⟩)
    (fun μ => key _ fun x w hw => ⟨x, hK μ x w hw ▸ Submodule.smul_mem _ _ hw⟩) a hv

include hind hsup hfin hK hE hF in
/-- **A locally finite module graded by the weights of `G` is an object of `Rep_q(G)`**, for every
connected reductive group: that it is integrable follows. -/
theorem exists_object_of_grading
    (hB : ∀ (i : I) (c : ℤ) (t : ℕ) (x : Λ), ∀ v ∈ 𝒲 x,
      ρ (RestrictedUq.kBinomial G.latticeDatum k q i c t) v =
        qBinomialInt (q ^ G.cartan.d i) (G.coroot i x + c) t • v) :
    ∃ (X : LocallyFiniteLusztigRep G k q) (e : V ≃ₗ[k] X.obj.V),
      (∀ a v, e (ρ a v) = X.obj.ρ a (e v)) ∧ ∀ x v, e v ∈ X.obj.weight x ↔ v ∈ 𝒲 x := by
  let X : LusztigRep G k q :=
    { V := V
      ρ := ρ
      weight := 𝒲
      iSupIndep_weight := hind
      iSup_weight := hsup
      K_apply := hK
      kBinomial_apply := hB
      E_mem := hE
      F_mem := hF
      finite_E i := finite_setOf_apply_ne_zero hind hsup hfin (injective_nsmul_root i)
        fun r x => hE i r x
      finite_F i := finite_setOf_apply_ne_zero hind hsup hfin (s := fun r => -(r • G.root i))
        (neg_injective.comp (injective_nsmul_root i))
        fun r x v hv => by rw [← sub_eq_add_neg]; exact hF i r x v hv }
  refine ⟨⟨X, fun v => ?_⟩, LinearEquiv.refl k V, fun _ _ => rfl, fun _ _ => Iff.rfl⟩
  have hv : v ∈ ⨆ x, 𝒲 x := hsup ▸ Submodule.mem_top
  induction hv using Submodule.iSup_induction' with
  | zero =>
    exact ⟨⊥, Submodule.zero_mem _, inferInstance, fun a w hw => by
      rw [(Submodule.mem_bot k).1 hw, map_zero]; exact Submodule.zero_mem _, bot_le⟩
  | mem x v hv =>
    obtain ⟨N, hvN, _, hN⟩ := hfin v
    refine ⟨⨆ y, N ⊓ 𝒲 y, Submodule.mem_iSup_of_mem x ⟨hvN, hv⟩,
      Submodule.finiteDimensional_of_le (iSup_le fun _ => inf_le_left),
      fun a w hw => apply_mem_iSup_inf hK hE hF hN a hw, iSup_le fun y => ?_⟩
    exact le_iSup_of_le y (le_inf (le_iSup (fun y => N ⊓ 𝒲 y) y) inf_le_right)
  | add v w _ _ hv hw =>
    obtain ⟨N, hvN, _, hN, hN'⟩ := hv
    obtain ⟨P, hwP, _, hP, hP'⟩ := hw
    refine ⟨N ⊔ P, Submodule.add_mem_sup hvN hwP, inferInstance, fun a u hu => ?_,
      sup_le (hN'.trans (iSup_mono fun _ => inf_le_inf_right _ le_sup_left))
        (hP'.trans (iSup_mono fun _ => inf_le_inf_right _ le_sup_right))⟩
    obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.1 hu
    rw [map_add]
    exact Submodule.add_mem_sup (hN a s hs) (hP a t ht)

end Integrable

variable (G) in
/-- The simple coroots separate the weights exactly when the weight lattice has the rank of the root
system: when `G` is semisimple. -/
theorem injective_coroot_iff :
    (Function.Injective fun (x : Λ) (i : I) => G.coroot i x) ↔
      Module.finrank ℤ Λ = Fintype.card I := by
  classical
  let φ : Λ →ₗ[ℤ] (I → ℤ) := LinearMap.pi fun i => (G.coroot i).toIntLinearMap
  let ψ : (I → ℤ) →ₗ[ℤ] Λ := Fintype.linearCombination ℤ G.root
  have hφψ : Function.Injective (φ ∘ₗ ψ) := by
    have h : φ ∘ₗ ψ = Matrix.mulVecLin G.cartan.cartan := by
      refine LinearMap.ext fun c => funext fun i => ?_
      simp only [LinearMap.comp_apply, φ, ψ, LinearMap.pi_apply, AddMonoidHom.coe_toIntLinearMap,
        Fintype.linearCombination_apply, map_sum, map_zsmul, G.coroot_root, Matrix.mulVecLin_apply,
        Matrix.mulVec, dotProduct, smul_eq_mul, mul_comm]
    rw [h, Matrix.coe_mulVecLin]
    exact Matrix.mulVec_injective_of_det_ne_zero G.isFiniteType.det_cartan_pos.ne'
  have hψ : Function.Injective ψ := Function.Injective.of_comp (f := φ) hφψ
  have hle : Fintype.card I ≤ Module.finrank ℤ Λ := by
    simpa using LinearMap.finrank_le_finrank_of_injective hψ
  change Function.Injective φ ↔ _
  constructor
  · intro h
    exact le_antisymm (by simpa using LinearMap.finrank_le_finrank_of_injective h) hle
  · intro h
    have h1 := (LinearMap.ker φ).finrank_quotient_add_finrank
    have h2 : Fintype.card I ≤ Module.finrank ℤ (LinearMap.range φ) := by
      simpa using LinearMap.finrank_le_finrank_of_injective
        (f := (φ ∘ₗ ψ).codRestrict (LinearMap.range φ) fun c => ⟨ψ c, rfl⟩)
        fun a b hab => hφψ (congrArg Subtype.val hab)
    rw [φ.quotKerEquivRange.finrank_eq] at h1
    exact LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 (by omega))

section Separated

variable (hsep : Function.Injective fun (x : Λ) (i : I) => G.coroot i x)

include hsep

/-- If the simple coroots separate the weights, then vectors of different weights are
independent. -/
theorem iSupIndep_weightSpace : iSupIndep (weightSpace ρ) := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro S v hv hsum y hy
  refine eq_zero_of_sum_eq_zero_of_separated
    (Sum.elim
      (fun i => ρ (RestrictedUq.K G.latticeDatum k q (G.latticeDatum.root i)))
      (fun p : I × ℕ => ρ (RestrictedUq.kBinomial G.latticeDatum k q p.1 0 p.2)))
    (fun x => Sum.elim (fun i => (((q ^ G.cartan.d i) ^ G.coroot i x : kˣ) : k))
      (fun p : I × ℕ => qBinomialInt (q ^ G.cartan.d p.1) (G.coroot p.1 x) p.2))
    ?_ S v ?_ hsum y hy
  · intro x x' hxx' m hm
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (hsep.ne hxx')
    exact eq_zero_of_zpow_smul_eq_of_qBinomialInt_smul_eq (q ^ G.cartan.d i) hi m (hm (Sum.inl i))
      fun t => hm (Sum.inr (i, t))
  · rintro x hx (i | ⟨i, t⟩)
    · refine (((mem_weightSpace ρ).1 (hv x hx)).1 _).trans ?_
      rw [G.latticeDatum_root, AddMonoidHom.smul_apply, smul_eq_mul, zpow_mul, zpow_natCast]
      rfl
    · refine (((mem_weightSpace ρ).1 (hv x hx)).2 i 0 t).trans ?_
      rw [add_zero]
      rfl

/-- **The action determines the grading** if the simple coroots separate the weights: the piece of
degree `x` of an object consists of all vectors of weight `x`. -/
theorem weight_eq_weightSpace (X : LusztigRep G k q) (x : Λ) : X.weight x = weightSpace X.ρ x := by
  have hle : ∀ y, X.weight y ≤ weightSpace X.ρ y := fun y v hv => (mem_weightSpace X.ρ).2
    ⟨fun μ => X.K_apply μ y v hv, fun i c t => X.kBinomial_apply i c t y v hv⟩
  have hdis := (iSupIndep_weightSpace X.ρ hsep x).mono_right (iSup₂_mono fun y _ => hle y)
  exact eq_of_le_of_inf_le_of_sup_le (hle x) (hdis.le_bot.trans bot_le)
    (le_top.trans (X.isCompl_weight x).sup_eq_top.ge)

/-- **The modules that underlie objects.**  If the simple coroots separate the weights, as for
semisimple `G`, then a module over the quantum group is an object exactly when it is spanned by
vectors of weights in `Λ` and every vector lies in a finite-dimensional submodule. -/
theorem exists_object_iff :
    (∃ (X : LocallyFiniteLusztigRep G k q) (e : V ≃ₗ[k] X.obj.V),
        ∀ a v, e (ρ a v) = X.obj.ρ a (e v)) ↔
      ⨆ x, weightSpace ρ x = ⊤ ∧ ∀ v : V, ∃ N : Submodule k V,
        v ∈ N ∧ Module.Finite k N ∧ ∀ a, ∀ w ∈ N, ρ a w ∈ N := by
  constructor
  · rintro ⟨X, e, he⟩
    have he' : ∀ a w, e.symm (X.obj.ρ a w) = ρ a (e.symm w) := fun a w => e.injective (by
      rw [e.apply_symm_apply, he, e.apply_symm_apply])
    refine ⟨eq_top_iff.2 fun v _ => ?_, fun v => ?_⟩
    · have hle : ⨆ x, X.obj.weight x ≤ (⨆ x, weightSpace ρ x).comap e.symm.toLinearMap :=
        iSup_le fun x w hw => Submodule.mem_iSup_of_mem x ((mem_weightSpace ρ).2
          ⟨fun μ => by
            rw [LinearEquiv.coe_coe, ← he', X.obj.K_apply μ x w hw, map_smul],
          fun i c t => by
            rw [LinearEquiv.coe_coe, ← he', X.obj.kBinomial_apply i c t x w hw, map_smul]⟩)
      have h := hle (X.obj.iSup_weight ▸ Submodule.mem_top : e v ∈ ⨆ x, X.obj.weight x)
      rwa [Submodule.mem_comap, LinearEquiv.coe_coe, e.symm_apply_apply] at h
    · obtain ⟨N, hvN, _, hN, -⟩ := X.property (e v)
      refine ⟨N.map e.symm.toLinearMap, ⟨e v, hvN, e.symm_apply_apply v⟩, inferInstance, ?_⟩
      rintro a _ ⟨w, hw, rfl⟩
      exact ⟨X.obj.ρ a w, hN a w hw, he' a w⟩
  · rintro ⟨hsup, hfin⟩
    obtain ⟨X, e, he, -⟩ := exists_object_of_grading (iSupIndep_weightSpace ρ hsep) hsup hfin
      (fun μ x v hv => ((mem_weightSpace ρ).1 hv).1 μ)
      (fun i r x v hv => E_apply_mem_weightSpace ρ i r hv)
      (fun i r x v hv => F_apply_mem_weightSpace ρ i r hv)
      fun i c t x v hv => ((mem_weightSpace ρ).1 hv).2 i c t
    exact ⟨X, e, he⟩

/-- A module underlies only one object: an isomorphism of modules between two objects is an
isomorphism of objects. -/
theorem existsUnique_iso (X Y : LocallyFiniteLusztigRep G k q) (e : X.obj.V ≃ₗ[k] Y.obj.V)
    (he : ∀ a v, e (X.obj.ρ a v) = Y.obj.ρ a (e v)) :
    ∃! i : X ≅ Y, ∀ v, i.hom.hom.1 v = e v := by
  have he' : ∀ a w, e.symm (Y.obj.ρ a w) = X.obj.ρ a (e.symm w) := fun a w => e.injective (by
    rw [e.apply_symm_apply, he, e.apply_symm_apply])
  refine ⟨ObjectProperty.isoMk _ (LusztigRep.isoOfLinearEquiv e
    (fun a => LinearMap.ext fun v => he a v) (fun x v hv => ?_) fun x w hw => ?_), fun _ => rfl,
    fun i hi => Iso.ext (ObjectProperty.hom_ext _ (Subtype.ext (LinearMap.ext hi)))⟩
  · rw [weight_eq_weightSpace hsep, mem_weightSpace] at hv ⊢
    exact ⟨fun μ => by rw [← he, hv.1, map_smul], fun i c t => by rw [← he, hv.2, map_smul]⟩
  · rw [weight_eq_weightSpace hsep, mem_weightSpace] at hw ⊢
    exact ⟨fun μ => by rw [← he', hw.1, map_smul], fun i c t => by rw [← he', hw.2, map_smul]⟩

end Separated

end Checks.LocallyFiniteModules
