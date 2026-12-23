/-
Representations that kill the small quantum group, over an arbitrary lattice datum.
-/
import Canon.Lemmas.ChainFactorization.CharacterVarietyFrobenius.HighestWeightModule
import Canon.Lemmas.QuantumGroup.SmallFrobenius.SteinbergClassical
import Canon.Lemmas.Tilting.Ribbon.WeylUniversal

/-!
# A representation killing the small quantum group over any lattice datum

For a weight `f` of a lattice datum whose values are divisible by the order `ℓ`, with values
`d_i ℓ x_i` at the simple roots for a dominant `x`, a quotient of the highest weight module of
`f` is irreducible over the root lattice and is killed by the small quantum group.

* `ChainFactorization.exists_killsSmall_lattice`: the representation.
-/

noncomputable section

namespace ChainFactorization

open QuantumGroup QuantumGroup.RestrictedUq Tilting

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
  {R : LatticeDatum C Λ} {f : Λ →+ ℤ} {k : Type*} [Field k] [Algebra ℚ k] {ζ : kˣ}
  {x : I → ℤ}

namespace HighestModule

/-- The action restricted to the quantum group of the root lattice. -/
abbrev rootAction (R : LatticeDatum C Λ) (f : Λ →+ ℤ) (ζ : kˣ) :
    RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k (HighestModule R f k ζ) :=
  (action R f k ζ).comp (RestrictedUq.ofRootLattice R k ζ)

omit [Fintype I] [Algebra ℚ k] in
/-- The elements `K_μ` keep every weight space of the root lattice. -/
theorem K_apply_mem_weightSpace (μ : Λ) {y : I → ℤ} {z : HighestModule R f k ζ}
    (hz : z ∈ weightSpace (rootAction R f ζ) y) :
    action R f k ζ (K R k ζ μ) z ∈ weightSpace (rootAction R f ζ) y := by
  intro i
  have hKK : ∀ ν : I →₀ ℤ, rootAction R f ζ (K _ k ζ ν) (action R f k ζ (K R k ζ μ) z) =
      action R f k ζ (K R k ζ μ) (rootAction R f ζ (K _ k ζ ν) z) := fun ν => by
    simp only [AlgHom.comp_apply, ofRootLattice_K]
    rw [← Module.End.mul_apply, ← map_mul, K_mul_K, add_comm, ← K_mul_K, map_mul,
      Module.End.mul_apply]
  refine ⟨?_, fun t => ?_⟩
  · rw [hKK, (hz i).1, map_smul]
  · have e : RestrictedUq.ofRootLattice R k ζ (kBinomial (RootDatum.rootLattice C) k ζ i 0 t) =
        kBinomial R k ζ i 0 t :=
      congrArg (ofLusztigForm R k ζ) (Subtype.ext
        ((map_kBinom (Uq.ofRootLattice (genericParameter ℚ) R) _ _ _ _ _).trans
          (by rw [Uq.ofRootLattice_K, Uq.ofRootLattice_K, map_neg, Uq.rootSum_root])))
    have h := (hz i).2 t
    simp only [AlgHom.comp_apply, e] at h ⊢
    rw [← Module.End.mul_apply, ← map_mul, (commute_kBinomial_K R k ζ i 0 t μ).eq, map_mul,
      Module.End.mul_apply, h, map_smul]

variable (hC : C.IsFiniteType) (hx : C.IsDominant x)
  (hf : ∀ i, f (R.root i) = (C.d i : ℤ) * x i)
include hC hx hf

/-- The highest weight module is a quotient of the Weyl module of the root lattice. -/
theorem exists_surjective_weylModule :
    ∃ g : WeylModule C k ζ x →ₗ[k] HighestModule R f k ζ,
      Hopf.IsRepHom (WeylModule.action C k ζ x) (rootAction R f ζ) g ∧ Function.Surjective g ∧
        g (WeylModule.highestWeightVector C k ζ x) = vac R f k ζ := by
  classical
  obtain ⟨g, hg, hgv⟩ := exists_isRepHom_weylModule C hC ζ hx (rootAction R f ζ)
    (vac_mem_weightSpace R f k ζ hf)
    (fun i r hr => by rw [AlgHom.comp_apply, ofRootLattice_E, action_E_vac R f k ζ i hr])
    (fun i r hr => by
      rw [AlgHom.comp_apply, ofRootLattice_F,
        action_F_vac R f k ζ i (n := (x i).toNat) (by rw [hf i, Int.toNat_of_nonneg (hx i)])
          (by have := hx i; omega)])
  refine ⟨g, hg, fun w => ?_, hgv⟩
  obtain ⟨u, hu⟩ := exists_ofRootLattice_apply_vac R f k ζ hf w
  exact ⟨WeylModule.action C k ζ x u (WeylModule.highestWeightVector C k ζ x),
    by rw [hg.apply, hgv]; exact hu⟩

end HighestModule

open HighestModule

/-- A representation of the restricted quantum group of any lattice datum that kills the small
quantum group and has a vector on which every `[K_i; 0 choose ℓ]` is `x i`. -/
theorem exists_killsSmall_lattice {ℓ : ℕ} (hC : C.IsFiniteType) (hl : 1 < ℓ) (hodd : Odd ℓ)
    (hprim : ∀ i, IsPrimitiveRoot (ζ ^ C.d i) ℓ) (hζ : ζ ^ ℓ = 1)
    (hS : ∀ i j, i ≠ j → C.serreExp i j ≤ ℓ) (hx : C.IsDominant x)
    (hf : ∀ i, f (R.root i) = (C.d i : ℤ) * ((ℓ : ℤ) * x i))
    (hfdvd : ∀ μ, (ℓ : ℤ) ∣ f μ) :
    ∃ (m : ℕ) (φ : RestrictedUq R k ζ →ₐ[k] Module.End k (Fin m → k)) (w : Fin m → k),
      KillsSmall φ ℓ ∧ w ≠ 0 ∧
        ∀ i, φ (kBinomial R k ζ i 0 ℓ) w = (x i : k) • w := by
  classical
  have : CharZero k := Algebra.charZero_of_charZero ℚ k
  have hlx : C.IsDominant ((ℓ : ℤ) • x) := fun i => by
    simpa [smul_eq_mul] using mul_nonneg (Int.natCast_nonneg ℓ) (hx i)
  have hf' : ∀ i, f (R.root i) = (C.d i : ℤ) * ((ℓ : ℤ) • x) i := fun i => by
    rw [hf, Pi.smul_apply, smul_eq_mul]
  set σ := rootAction R f ζ
  set v := vac R f k ζ
  obtain ⟨g, hg, hgs, hgv⟩ := exists_surjective_weylModule (k := k) (ζ := ζ) hC hlx hf'
  have := finite_weylModule C hC ζ hlx
  have : Module.Finite k (HighestModule R f k ζ) := Module.Finite.of_surjective g hgs
  have htype : IsTypeOne σ := IsTypeOne.of_surjective hg hgs (WeylModule.isTypeOne C k ζ _)
  set L := ⨆ y : {y : I → ℤ // y ≠ (ℓ : ℤ) • x}, weightSpace σ y
  have hv0 : v ≠ 0 := vac_ne_zero R f k ζ hf'
  have hvL : v ∉ L := fun h => hv0 (Submodule.disjoint_def.1
    (htype.isCompl_weightSpace _).disjoint _ (vac_mem_weightSpace R f k ζ hf') h)
  let N : Submodule k (HighestModule R f k ζ) := ⨅ a, L.comap (σ a)
  have hmemN : ∀ {z}, z ∈ N ↔ ∀ a, σ a z ∈ L := by simp [N]
  have hNσ : ∀ a, ∀ z ∈ N, σ a z ∈ N := fun a z hz => hmemN.2 fun b => by
    rw [← Module.End.mul_apply, ← map_mul]
    exact hmemN.1 hz _
  have hNK : ∀ μ, ∀ z ∈ N, action R f k ζ (K R k ζ μ) z ∈ N := by
    intro μ z hz
    have hQ : ∀ a, ∀ w ∈ N.map (action R f k ζ (K R k ζ μ)),
        σ a w ∈ N.map (action R f k ζ (K R k ζ μ)) := by
      intro a w hw
      refine map_mem_of_generators (RootDatum.rootLattice C) k ζ σ _ ?_ ?_ ?_ a hw
      · rintro i n _ ⟨z, hz, rfl⟩
        refine ⟨((ζ ^ R.pairing i μ : kˣ) : k)⁻¹ ^ n • σ (E _ k ζ i n) z,
          N.smul_mem _ (hNσ _ _ hz), ?_⟩
        simp only [σ, rootAction, AlgHom.comp_apply, ofRootLattice_E, map_smul]
        have h := congrArg (fun a => action R f k ζ a z) (K_mul_E R k ζ μ i n)
        simp only [map_mul, map_smul, Module.End.mul_apply, LinearMap.smul_apply] at h
        rw [h, smul_smul, ← mul_pow, inv_mul_cancel₀ (Units.ne_zero _), one_pow, one_smul]
      · rintro i n _ ⟨z, hz, rfl⟩
        refine ⟨((ζ ^ (-R.pairing i μ) : kˣ) : k)⁻¹ ^ n • σ (F _ k ζ i n) z,
          N.smul_mem _ (hNσ _ _ hz), ?_⟩
        simp only [σ, rootAction, AlgHom.comp_apply, ofRootLattice_F, map_smul]
        have h := congrArg (fun a => action R f k ζ a z) (K_mul_F R k ζ μ i n)
        simp only [map_mul, map_smul, Module.End.mul_apply, LinearMap.smul_apply] at h
        rw [h, smul_smul, ← mul_pow, inv_mul_cancel₀ (Units.ne_zero _), one_pow, one_smul]
      · rintro ν _ ⟨z, hz, rfl⟩
        refine ⟨σ (K _ k ζ ν) z, hNσ _ _ hz, ?_⟩
        simp only [σ, rootAction, AlgHom.comp_apply, ofRootLattice_K]
        rw [← Module.End.mul_apply, ← map_mul, K_mul_K, add_comm, ← K_mul_K, map_mul,
          Module.End.mul_apply]
    refine hmemN.2 fun a => ?_
    obtain ⟨w, hw, hwe⟩ := hQ a _ (Submodule.mem_map_of_mem hz)
    rw [← hwe]
    have hwL : w ∈ L := by simpa using hmemN.1 hw 1
    refine Submodule.iSup_induction _ (motive := fun w => action R f k ζ (K R k ζ μ) w ∈ L) hwL
      (fun y w hw => Submodule.mem_iSup_of_mem y (K_apply_mem_weightSpace μ hw))
      (by rw [map_zero]; exact L.zero_mem) fun a b ha hb => by rw [map_add]; exact L.add_mem ha hb
  have hN : ∀ u, ∀ z ∈ N, action R f k ζ u z ∈ N := fun u z hz =>
    map_mem_of_generators R k ζ _ N
      (fun i n z hz => by
        rw [← ofRootLattice_E R k ζ i n]
        exact hNσ _ z hz)
      (fun i n z hz => by
        rw [← ofRootLattice_F R k ζ i n]
        exact hNσ _ z hz)
      hNK u hz
  let τ : RestrictedUq R k ζ →ₐ[k] Module.End k (HighestModule R f k ζ ⧸ N) :=
    AlgHom.ofLinearMap
      { toFun := fun u => N.mapQ N (action R f k ζ u) (hN u)
        map_add' := fun u w => Submodule.linearMap_qext _ <| LinearMap.ext fun z => by simp
        map_smul' := fun c u => Submodule.linearMap_qext _ <| LinearMap.ext fun z => by simp }
      (Submodule.linearMap_qext _ <| LinearMap.ext fun z => by simp)
      fun u w => Submodule.linearMap_qext _ <| LinearMap.ext fun z => by simp
  have hτ : ∀ u z, τ u (N.mkQ z) = N.mkQ (action R f k ζ u z) := fun _ _ => rfl
  set τ₀ := τ.comp (RestrictedUq.ofRootLattice R k ζ)
  have hπ : Hopf.IsRepHom σ τ₀ N.mkQ := fun _ => LinearMap.ext fun _ => rfl
  have hvN : N.mkQ v ≠ 0 := fun h => hvL <| by
    simpa using hmemN.1 ((Submodule.Quotient.mk_eq_zero N).1 h) 1
  have hgen : ∀ p, ∃ u, τ₀ u (N.mkQ v) = p := fun p => by
    obtain ⟨z, rfl⟩ := N.mkQ_surjective p
    obtain ⟨u, rfl⟩ := exists_ofRootLattice_apply_vac R f k ζ hf' z
    exact ⟨u, rfl⟩
  have hirr : Hopf.IsIrreducibleRep τ₀ := by
    refine ⟨⟨⟨N.mkQ v, 0, hvN⟩⟩, fun P hP => ?_⟩
    by_cases hmem : N.mkQ v ∈ P
    · refine Or.inr (eq_top_iff.2 fun p _ => ?_)
      obtain ⟨u, rfl⟩ := hgen p
      exact hP u _ hmem
    refine Or.inl ((Submodule.eq_bot_iff _).2 fun p hp => ?_)
    obtain ⟨z, rfl⟩ := N.mkQ_surjective p
    refine (Submodule.Quotient.mk_eq_zero N).2 (hmemN.2 fun a => ?_)
    obtain ⟨z', hz'⟩ := hgs (σ a z)
    have hle := le_iSup_of_highestWeightVector_notMem hC hlx
      (N := P.comap (N.mkQ ∘ₗ g)) (fun u w hw => by
        rw [Submodule.mem_comap, LinearMap.comp_apply, hg.apply, hπ.apply]
        exact hP u _ hw)
            (fun h => hmem (by rwa [Submodule.mem_comap, LinearMap.comp_apply, hgv] at h))
    have hz'P : z' ∈ P.comap (N.mkQ ∘ₗ g) := by
      rw [Submodule.mem_comap, LinearMap.comp_apply, hz', hπ.apply]
      exact hP a _ hp
    rw [← hz']
    have hmap : (⨆ y : {y : I → ℤ // y ≠ (ℓ : ℤ) • x},
        weightSpace (WeylModule.action C k ζ ((ℓ : ℤ) • x)) y).map g ≤ L := by
      rw [Submodule.map_iSup]
      exact iSup_mono fun y => map_weightSpace_le hg _
    exact hmap (Submodule.mem_map_of_mem (hle hz'P))
  have hEv : ∀ i (r : ℕ), r ≠ 0 →
      τ₀ (E (RootDatum.rootLattice C) k ζ i r) (N.mkQ v) = 0 := fun i r hr => by
    rw [AlgHom.comp_apply, ofRootLattice_E, hτ, action_E_vac R f k ζ i hr, map_zero]
  have hkills := killsSmall_of_irreducible hC hl hodd hprim hζ hS hirr
    (map_weightSpace_le hπ _ ⟨v, vac_mem_weightSpace R f k ζ hf', rfl⟩) hvN hEv
  have hE1 : ∀ i, τ (E R k ζ i 1) = 0 := fun i => by
    rw [← ofRootLattice_E R k ζ i 1]
    exact hkills.map_E_one i
  have hF1 : ∀ i, τ (F R k ζ i 1) = 0 := fun i => by
    rw [← ofRootLattice_F R k ζ i 1]
    exact hkills.map_F_one i
  have hfix : N.mkQ v ∈ fixedVectors τ := (mem_fixedVectors τ).2
    ⟨fun i => by rw [hE1]; rfl, fun i => by rw [hF1]; rfl, fun μ => by
      obtain ⟨c, hc⟩ := hfdvd μ
      rw [hτ, action_K_vac, hc, zpow_mul, zpow_natCast, hζ, one_zpow, Units.val_one, one_smul]⟩
  let e := (Module.finBasis k (HighestModule R f k ζ ⧸ N)).equivFun
  refine ⟨_, (e.conjAlgEquiv k).toAlgHom.comp τ, e (N.mkQ v), ⟨hl, hodd, hprim,
    fun i => by rw [AlgHom.comp_apply, hE1, map_zero],
    fun i => by rw [AlgHom.comp_apply, hF1, map_zero], fun μ => ?_⟩,
    fun h => hvN (e.map_eq_zero_iff.1 h), fun i => ?_⟩
  · have hK1 : τ (K R k ζ μ) = 1 := LinearMap.ext fun p => by
      obtain ⟨u, rfl⟩ := hgen p
      exact ((mem_fixedVectors τ).1
        (apply_mem_fixedVectors hl hodd hprim hζ hS _ hfix)).2.2 μ
    rw [AlgHom.comp_apply, hK1, map_one]
  · have h : τ (kBinomial R k ζ i 0 ℓ) (N.mkQ v) = (x i : k) • N.mkQ v := by
      rw [hτ, action_kBinomial_vac R f k ζ i (hf i), map_smul, add_zero,
        qBinomialInt_mul_order_self (hprim i) hl hodd]
    rw [Submodule.mkQ_apply] at h
    simp [h]

end ChainFactorization

end
