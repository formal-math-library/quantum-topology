import Canon.Lemmas.Alexander.CrossedHom
import Canon.Lemmas.Alexander.HNN
import Mathlib.Algebra.Module.Hom
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Alexander modules of finite rational rank

The rational functionals on the Alexander module `M` of `(G, φ)` form the rational vector space
`M →+ ℚ`, the dual of `M ⊗ ℚ`.  When it is finite-dimensional, `M` has no nonzero linear map to
the Laurent polynomials, so the integral crossed homomorphisms over `φ` are multiples of the
obvious one; and when `G` is an HNN extension of `Γ` along two homomorphisms from `K` with `φ`
the exponent of the stable letter, the functionals are determined by their restrictions to one
copy of `K`, so there are at most as many as there are rational functionals on `K`.

## Main results

* `Alexander.linearMap_eq_zero_of_finiteDimensional`
* `Alexander.exists_sum_coeff_eq_mul`: the value at `T = 1` of a crossed homomorphism.
* `Alexander.finrank_le_of_hnn`
-/

open LaurentPolynomial Module

namespace Submodule

/-- A family of finite-dimensional subspaces, indexed by the integers, in which neighbours are
comparable and each is carried onto the next by one automorphism, is constant. -/
theorem eq_of_map_succ_eq {R V : Type*} [Field R] [AddCommGroup V] [_root_.Module R V]
    [FiniteDimensional R V] (e : V ≃ₗ[R] V) (S : ℤ → Submodule R V)
    (hS : ∀ m, S (m + 1) ≤ S m ∨ S m ≤ S (m + 1)) (he : ∀ m, (S m).map (e : V →ₗ[R] V) = S (m + 1)) (m k : ℤ) :
    S m = S k := by
  have h : ∀ m, S (m + 1) = S m := fun m => by
    have hr : finrank R (S (m + 1)) = finrank R (S m) := by rw [← he, LinearEquiv.finrank_map_eq]
    rcases hS m with hm | hm
    · exact eq_of_le_of_finrank_eq hm hr
    · exact (eq_of_le_of_finrank_eq hm hr.symm).symm
  have h0 : ∀ m, S m = S 0 := fun m => by
    induction m using Int.induction_on with
    | zero => rfl
    | succ i hi => rw [h, hi]
    | pred i hi => rw [← hi, ← h (-(i : ℤ) - 1), sub_add_cancel]
  rw [h0 m, h0 k]

end Submodule

/-- An isomorphism of abelian groups identifies their spaces of rational functionals. -/
def AddEquiv.addMonoidHomDualEquiv {A B : Type*} [AddCommMonoid A] [AddCommMonoid B] (e : A ≃+ B) :
    (A →+ ℚ) ≃ₗ[ℚ] (B →+ ℚ) where
  toFun χ := χ.comp e.symm.toAddMonoidHom
  invFun χ := χ.comp e.toAddMonoidHom
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv χ := AddMonoidHom.ext fun x => congrArg χ (e.symm_apply_apply x)
  right_inv χ := AddMonoidHom.ext fun x => congrArg χ (e.apply_symm_apply x)

/-- The rational functionals on `ℤ ^ r` are their values on the unit vectors. -/
noncomputable def AddMonoidHom.piDualEquiv (r : ℕ) :
    ((Fin r → ℤ) →+ ℚ) ≃ₗ[ℚ] (Fin r → ℚ) :=
  LinearEquiv.ofBijective
    { toFun := fun χ i => χ (Pi.single i 1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    ⟨fun χ χ' h => AddMonoidHom.functions_ext ℚ χ χ' fun i x => by
        have hi := congrFun h i
        rw [show (Pi.single i x : Fin r → ℤ) = x • Pi.single i 1 by
          rw [← Pi.single_smul, smul_eq_mul, mul_one], map_zsmul, map_zsmul]
        exact congrArg (x • ·) hi,
      fun v => ⟨AddMonoidHom.mk' (fun w => ∑ i, (w i : ℚ) * v i) fun w w' => by
        simp [add_mul, Finset.sum_add_distrib], funext fun i => by
        simp [Pi.single_apply]⟩⟩

namespace Alexander

/-- A module over the Laurent polynomials with finitely many independent rational functionals
has no nonzero linear map to the Laurent polynomials. -/
theorem linearMap_eq_zero_of_finiteDimensional {M : Type*} [AddCommGroup M]
    [_root_.Module ℤ[T;T⁻¹] M] [FiniteDimensional ℚ (M →+ ℚ)]
    (F : M →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹]) : F = 0 := by
  classical
  by_contra hF
  obtain ⟨x, hx⟩ : ∃ x, F x ≠ 0 := by
    by_contra! h
    exact hF (LinearMap.ext h)
  have hne : (F x).coeff.support.Nonempty := Finsupp.support_nonempty_iff.2 fun h =>
    hx (AddMonoidAlgebra.coeff_eq_zero.1 h)
  set d := (F x).coeff.support.max' hne with hd
  let χ : ℕ → (M →+ ℚ) := fun j => AddMonoidHom.mk' (fun y => (((F y).coeff (j : ℤ) : ℤ) : ℚ))
    fun a b => by simp [map_add, AddMonoidAlgebra.coeff_add]
  have hind : LinearIndependent ℚ χ := by
    rw [linearIndependent_iff']
    intro s g hg
    by_contra! hne'
    obtain ⟨i, hi, hgi⟩ := hne'
    set S := s.filter fun j => g j ≠ 0
    have hSne : S.Nonempty := ⟨i, Finset.mem_filter.2 ⟨hi, hgi⟩⟩
    set j₀ := S.min' hSne
    have hj₀ := Finset.mem_filter.1 (S.min'_mem hSne)
    have h := DFunLike.congr_fun hg ((T ((j₀ : ℤ) - d) : ℤ[T;T⁻¹]) • x)
    simp only [AddMonoidHom.finsetSum_apply, AddMonoidHom.zero_apply,
      AddMonoidHom.smul_apply, smul_eq_mul] at h
    have hcoef : ∀ j : ℕ, χ j ((T ((j₀ : ℤ) - d) : ℤ[T;T⁻¹]) • x) =
        (((F x).coeff ((j : ℤ) - j₀ + d) : ℤ) : ℚ) := fun j => by
      show (((F ((T ((j₀ : ℤ) - d) : ℤ[T;T⁻¹]) • x)).coeff (j : ℤ) : ℤ) : ℚ) = _
      rw [map_smul, smul_eq_mul, show (T ((j₀ : ℤ) - d) : ℤ[T;T⁻¹]) =
        AddMonoidAlgebra.single ((j₀ : ℤ) - d) 1 from rfl, AddMonoidAlgebra.coeff_single_mul_apply,
        one_mul]
      congr 2
      ring
    rw [Finset.sum_eq_single j₀] at h
    · rw [hcoef, show (j₀ : ℤ) - j₀ + d = d by ring] at h
      rcases mul_eq_zero.1 h with h | h
      · exact hj₀.2 h
      · exact Finsupp.mem_support_iff.1 ((F x).coeff.support.max'_mem hne) (by exact_mod_cast h)
    · intro j hj hjne
      by_cases hgj : g j = 0
      · rw [hgj, zero_mul]
      have hle := S.min'_le j (Finset.mem_filter.2 ⟨hj, hgj⟩)
      have hz : (F x).coeff ((j : ℤ) - j₀ + d) = 0 := by
        by_contra hne''
        have := (F x).coeff.support.le_max' _ (Finsupp.mem_support_iff.2 hne'')
        omega
      rw [hcoef, hz, Int.cast_zero, mul_zero]
    · exact fun h' => absurd hj₀.1 h'
  have := hind.finite
  exact not_finite ℕ

/-- If the Alexander module of `(G, φ)` has finitely many independent rational functionals, the
value at `T = 1` of a crossed homomorphism over `φ` to the Laurent polynomials is a multiple of
`φ`. -/
theorem exists_sum_coeff_eq_mul {G : Type*} [Group G] (φ : G →* Multiplicative ℤ)
    (hφ : Function.Surjective φ) [FiniteDimensional ℚ (Alexander.Module φ hφ →+ ℚ)]
    (c : G → ℤ[T;T⁻¹])
    (hc : ∀ g h, c (g * h) = c g + (T (Multiplicative.toAdd (φ g)) : ℤ[T;T⁻¹]) * c h) :
    ∃ a : ℤ, ∀ g, eval₂ (RingHom.id ℤ) 1 (c g) = a * Multiplicative.toAdd (φ g) := by
  obtain ⟨m, hm⟩ := hφ (Multiplicative.ofAdd 1)
  have h1 : c 1 = 0 := by simpa using hc 1 1
  have hinv : ∀ g, c g⁻¹ = -((T (-(Multiplicative.toAdd (φ g))) : ℤ[T;T⁻¹]) * c g) := fun g => by
    have := hc g⁻¹ g
    rw [inv_mul_cancel, h1, map_inv, toAdd_inv] at this
    exact eq_neg_of_add_eq_zero_left this.symm
  let f : φ.ker →* Multiplicative ℤ[T;T⁻¹] :=
    MonoidHom.mk' (fun k => Multiplicative.ofAdd (c k)) fun k l => by
      rw [Subgroup.coe_mul, hc, MonoidHom.mem_ker.1 k.2, toAdd_one, T_zero, one_mul, ofAdd_add]
  have hf : ∀ (g : G) (k : φ.ker),
      (f ⟨g * k * g⁻¹, (MonoidHom.normal_ker φ).conj_mem k k.2 g⟩).toAdd =
        (T (Multiplicative.toAdd (φ g)) : ℤ[T;T⁻¹]) • (f k).toAdd := fun g k => by
    show c (g * k * g⁻¹) = (T (Multiplicative.toAdd (φ g)) : ℤ[T;T⁻¹]) * c k
    rw [hc, hc, map_mul, MonoidHom.mem_ker.1 k.2, mul_one, hinv, mul_neg, ← mul_assoc,
      ← T_add, add_neg_cancel, T_zero, one_mul]
    ring
  have hk : ∀ k : φ.ker, c k = 0 := fun k => by
    have h := DFunLike.congr_fun (linearMap_eq_zero_of_finiteDimensional
      (Module.liftLinear φ hφ f hf)) (Module.mk φ hφ k)
    rw [Module.liftLinear_mk] at h
    exact h
  let e : G →* Multiplicative ℤ :=
    MonoidHom.mk' (fun g => Multiplicative.ofAdd (eval₂ (RingHom.id ℤ) 1 (c g))) fun g h => by
      rw [hc, map_add, map_mul, eval₂_T, one_zpow, Units.val_one, one_mul, ofAdd_add]
  refine ⟨eval₂ (RingHom.id ℤ) 1 (c m), fun g => ?_⟩
  have hg : g * m ^ (-(Multiplicative.toAdd (φ g))) ∈ φ.ker :=
    MonoidHom.mem_ker.2 (map_mul_zpow_neg_eq_one φ m hm g)
  have h0 : e (g * m ^ (-(Multiplicative.toAdd (φ g)))) = 1 := by
    show Multiplicative.ofAdd (eval₂ (RingHom.id ℤ) 1 (c _)) = 1
    rw [hk ⟨_, hg⟩, map_zero, ofAdd_zero]
  rw [map_mul, map_zpow] at h0
  have h2 := congrArg Multiplicative.toAdd h0
  rw [toAdd_mul, Int.toAdd_zpow, toAdd_one] at h2
  change eval₂ (RingHom.id ℤ) 1 (c g) + eval₂ (RingHom.id ℤ) 1 (c m) *
    -(Multiplicative.toAdd (φ g)) = 0 at h2
  linarith

/-- **The rank of an Alexander module cut along `K`.**  Let `G` contain the image of `Γ` under
`j`, in the kernel of `φ`, let the class of `j (im β)` be `T` times that of `j (ip β)` for
`β` in `K`, and let the Alexander module of `(G, φ)` be universal with this property.  If it has
finitely many independent rational functionals, they are at most as many as those of `K`. -/
theorem finrank_le_of_hnn {G Γ K : Type} [Group G] [Group Γ] [Group K]
    (φ : G →* Multiplicative ℤ) (hφ : Function.Surjective φ) (j : Γ →* G)
    (hj : ∀ γ, j γ ∈ φ.ker) (ip im : K →* Γ)
    (hrel : ∀ β, Module.mk φ hφ ⟨j (im β), hj _⟩ =
      (T 1 : ℤ[T;T⁻¹]) • Module.mk φ hφ ⟨j (ip β), hj _⟩)
    (huniv : ∀ (M : Type) [AddCommGroup M] [_root_.Module ℤ[T;T⁻¹] M]
      (f : Γ →* Multiplicative M),
      (∀ β, (f (im β)).toAdd = (T 1 : ℤ[T;T⁻¹]) • (f (ip β)).toAdd) →
      ∃! F : Alexander.Module φ hφ →ₗ[ℤ[T;T⁻¹]] M,
        ∀ γ, F (Module.mk φ hφ ⟨j γ, hj γ⟩) = (f γ).toAdd)
    [FiniteDimensional ℚ (Alexander.Module φ hφ →+ ℚ)]
    [FiniteDimensional ℚ (Additive (Abelianization K) →+ ℚ)] :
    finrank ℚ (Alexander.Module φ hφ →+ ℚ) ≤
      finrank ℚ (Additive (Abelianization K) →+ ℚ) := by
  -- sequences of rationals, shifted by `T`
  let sh : Multiplicative ℤ →* Module.End ℤ (ℤ → ℚ) :=
    { toFun := fun k => LinearMap.funLeft ℤ ℚ fun i => i + Multiplicative.toAdd k
      map_one' := LinearMap.ext fun a => funext fun i => by simp [LinearMap.funLeft_apply]
      map_mul' := fun k l => LinearMap.ext fun a => funext fun i => by
        simp [LinearMap.funLeft_apply, add_comm, add_left_comm] }
  let _ : _root_.Module ℤ[T;T⁻¹] (ℤ → ℚ) :=
    Module.compHom _ (AddMonoidAlgebra.lift ℤ (Module.End ℤ (ℤ → ℚ)) ℤ sh).toRingHom
  have hT : ∀ (k : ℤ) (a : ℤ → ℚ) (i : ℤ), ((T k : ℤ[T;T⁻¹]) • a) i = a (i + k) :=
    fun k a i => by
      change (AddMonoidAlgebra.lift ℤ (Module.End ℤ (ℤ → ℚ)) ℤ sh)
        (AddMonoidAlgebra.single k 1) a i = _
      rw [AddMonoidAlgebra.lift_single, one_smul]
      simp [sh, LinearMap.funLeft_apply]
  let M := Alexander.Module φ hφ
  let cl : Γ → M := fun γ => Module.mk φ hφ ⟨j γ, hj γ⟩
  have hcl : ∀ γ δ, cl (γ * δ) = cl γ + cl δ := fun γ δ => by
    show Module.mk φ hφ _ = Module.mk φ hφ _ + Module.mk φ hφ _
    rw [← Module.mk_mul]
    congr 1
    exact Subtype.ext (map_mul j γ δ)
  -- the value of a functional on the translates of the classes of `Γ`
  let val : (M →+ ℚ) → ℤ → Γ → ℚ := fun χ k γ => χ ((T k : ℤ[T;T⁻¹]) • cl γ)
  have hval : ∀ χ k β, val χ k (im β) = val χ (k + 1) (ip β) := fun χ k β => by
    show χ ((T k : ℤ[T;T⁻¹]) • cl (im β)) = χ ((T (k + 1) : ℤ[T;T⁻¹]) • cl (ip β))
    rw [show cl (im β) = _ from hrel β, smul_smul, ← T_add]
  -- a functional with all values zero is zero
  have hzero : ∀ χ, (∀ k γ, val χ k γ = 0) → χ = 0 := by
    intro χ hχ
    obtain ⟨F, -, hF⟩ := huniv (ℤ → ℚ) 1 fun β => by simp
    let G₀ : M →+ (ℤ → ℚ) := AddMonoidHom.mk' (fun x k => χ ((T k : ℤ[T;T⁻¹]) • x))
      fun x y => funext fun k => by simp [smul_add, map_add]
    have hG : ∀ (p : ℤ[T;T⁻¹]) x, G₀ (p • x) = p • G₀ x := fun p x =>
      Module.map_smul_of_T φ hφ (RingHom.id _) G₀ (fun n y => funext fun k => by
        rw [RingHom.id_apply, hT]
        show χ _ = χ _
        rw [smul_smul, ← T_add]) p x
    let G₁ : M →ₗ[ℤ[T;T⁻¹]] (ℤ → ℚ) := { G₀ with map_smul' := hG }
    have e1 : G₁ = F := hF G₁ fun γ => funext fun k => hχ k γ
    have e2 : (0 : M →ₗ[ℤ[T;T⁻¹]] (ℤ → ℚ)) = F := hF 0 fun γ => rfl
    refine AddMonoidHom.ext fun x => ?_
    have := congrFun (LinearMap.congr_fun (e1.trans e2.symm) x) 0
    simpa [G₁, G₀] using this
  -- shifts of functionals
  let mulT : ℤ → M →+ M := fun k => DistribSMul.toAddMonoidHom M (T k : ℤ[T;T⁻¹])
  have hmulT : ∀ k x, mulT k x = (T k : ℤ[T;T⁻¹]) • x := fun k x => rfl
  let e : (M →+ ℚ) ≃ₗ[ℚ] (M →+ ℚ) :=
    { toFun := fun χ => χ.comp (mulT (-1))
      invFun := fun χ => χ.comp (mulT 1)
      map_add' := fun χ χ' => rfl
      map_smul' := fun a χ => rfl
      left_inv := fun χ => AddMonoidHom.ext fun x => by
        show χ (mulT (-1) (mulT 1 x)) = χ x
        rw [hmulT, hmulT, smul_smul, ← T_add, neg_add_cancel, T_zero, one_smul]
      right_inv := fun χ => AddMonoidHom.ext fun x => by
        show χ (mulT 1 (mulT (-1) x)) = χ x
        rw [hmulT, hmulT, smul_smul, ← T_add, add_neg_cancel, T_zero, one_smul] }
  have heval : ∀ χ k γ, val (e χ) k γ = val χ (k - 1) γ := fun χ k γ => by
    show χ ((T (-1) : ℤ[T;T⁻¹]) • (T k : ℤ[T;T⁻¹]) • cl γ) = χ _
    rw [smul_smul, ← T_add, neg_add_eq_sub]
  let below : ℤ → Submodule ℚ (M →+ ℚ) := fun m =>
    { carrier := {χ | ∀ k < m, ∀ γ, val χ k γ = 0}
      add_mem' := fun {a b} ha hb k hk γ => by
        show val a k γ + val b k γ = 0
        rw [ha k hk γ, hb k hk γ, add_zero]
      zero_mem' := fun _ _ _ => rfl
      smul_mem' := fun a χ hχ k hk γ => by
        show a * val χ k γ = 0
        rw [hχ k hk γ, mul_zero] }
  let above : ℤ → Submodule ℚ (M →+ ℚ) := fun m =>
    { carrier := {χ | ∀ k, m ≤ k → ∀ γ, val χ k γ = 0}
      add_mem' := fun {a b} ha hb k hk γ => by
        show val a k γ + val b k γ = 0
        rw [ha k hk γ, hb k hk γ, add_zero]
      zero_mem' := fun _ _ _ => rfl
      smul_mem' := fun a χ hχ k hk γ => by
        show a * val χ k γ = 0
        rw [hχ k hk γ, mul_zero] }
  have hbelow : ∀ m, (below m).map (e : (M →+ ℚ) →ₗ[ℚ] (M →+ ℚ)) = below (m + 1) := by
    intro m
    refine Submodule.ext fun χ => ⟨?_, fun h => ⟨e.symm χ, fun k hk γ => ?_, e.apply_symm_apply χ⟩⟩
    · rintro ⟨ψ, hψ, rfl⟩ k hk γ
      exact (heval ψ k γ).trans (hψ _ (by omega) γ)
    · have := heval (e.symm χ) (k + 1) γ
      rw [e.apply_symm_apply, h _ (by omega), add_sub_cancel_right] at this
      exact this.symm
  have habove : ∀ m, (above m).map (e : (M →+ ℚ) →ₗ[ℚ] (M →+ ℚ)) = above (m + 1) := by
    intro m
    refine Submodule.ext fun χ => ⟨?_, fun h => ⟨e.symm χ, fun k hk γ => ?_, e.apply_symm_apply χ⟩⟩
    · rintro ⟨ψ, hψ, rfl⟩ k hk γ
      exact (heval ψ k γ).trans (hψ _ (by omega) γ)
    · have := heval (e.symm χ) (k + 1) γ
      rw [e.apply_symm_apply, h _ (by omega), add_sub_cancel_right] at this
      exact this.symm
  -- a functional vanishing on all translates from one on is zero
  have hbz : ∀ χ m, χ ∈ below m → χ = 0 := fun χ m h => hzero χ fun k γ => by
    have h' : χ ∈ below (k + 1) := Submodule.eq_of_map_succ_eq e below
      (fun m => Or.inl fun ψ hψ k' hk' => hψ k' (by omega)) hbelow m (k + 1) ▸ h
    exact h' k (by omega) γ
  have habz : ∀ χ m, χ ∈ above m → χ = 0 := fun χ m h => hzero χ fun k γ => by
    have h' : χ ∈ above k := Submodule.eq_of_map_succ_eq e above
      (fun m => Or.inr fun ψ hψ k' hk' => hψ k' (by omega)) habove m k ▸ h
    exact h' k le_rfl γ
  -- restriction to the translates of one copy of `K`
  let R : (M →+ ℚ) →ₗ[ℚ] (Additive (Abelianization K) →+ ℚ) :=
    { toFun := fun χ => MonoidHom.toAdditiveLeft (Abelianization.lift
        (MonoidHom.mk' (fun β => Multiplicative.ofAdd (val χ 0 (ip β))) fun β β' => by
          show Multiplicative.ofAdd (χ _) = _
          rw [map_mul ip, hcl, smul_add, map_add, ofAdd_add]))
      map_add' := fun χ χ' => AddMonoidHom.ext fun x => by
        induction x using Additive.rec with | ofMul x => ?_
        induction x using QuotientGroup.induction_on with | H x => ?_
        rfl
      map_smul' := fun a χ => AddMonoidHom.ext fun x => by
        induction x using Additive.rec with | ofMul x => ?_
        induction x using QuotientGroup.induction_on with | H x => ?_
        rfl }
  refine LinearMap.finrank_le_finrank_of_injective (f := R) ?_
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro χ hχ
  have hR : ∀ β, val χ 0 (ip β) = 0 := fun β =>
    DFunLike.congr_fun (LinearMap.mem_ker.1 hχ) (Additive.ofMul (Abelianization.of β))
  -- the two truncations
  let tr : Γ →* Multiplicative (ℤ → ℚ) := MonoidHom.mk'
    (fun γ => Multiplicative.ofAdd fun k => if k < 0 then 0 else val χ k γ) fun γ δ => by
      apply Multiplicative.toAdd.injective
      funext k
      show (if k < 0 then 0 else χ _) = (if k < 0 then 0 else χ _) + (if k < 0 then 0 else χ _)
      rw [hcl, smul_add, map_add]
      split_ifs <;> simp
  obtain ⟨F, hF, -⟩ := huniv (ℤ → ℚ) tr fun β => funext fun k => by
    rw [hT]
    show (if k < 0 then 0 else val χ k (im β)) = if k + 1 < 0 then 0 else val χ (k + 1) (ip β)
    rcases lt_trichotomy k (-1) with h | h | h
    · rw [if_pos (by omega), if_pos (by omega)]
    · subst h
      rw [if_pos (by norm_num), if_neg (by norm_num)]
      exact (hR β).symm
    · rw [if_neg (by omega), if_neg (by omega), hval]
  let χp : M →+ ℚ := (Pi.evalAddMonoidHom (fun _ : ℤ => ℚ) 0).comp F.toAddMonoidHom
  have hp : ∀ k γ, val χp k γ = if k < 0 then 0 else val χ k γ := fun k γ => by
    show F ((T k : ℤ[T;T⁻¹]) • cl γ) 0 = _
    rw [map_smul, hT, hF, zero_add]
    rfl
  have hp0 : χp = 0 := hbz χp 0 fun k hk γ => by rw [hp, if_pos hk]
  exact habz χ 0 fun k hk γ => by
    have := hp k γ
    rw [hp0, if_neg (not_lt.2 hk)] at this
    exact this.symm

end Alexander
