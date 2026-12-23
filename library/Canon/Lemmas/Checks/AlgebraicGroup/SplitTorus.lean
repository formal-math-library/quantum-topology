/-
Tori are the groups isomorphic to a power of the multiplicative group, and the connected
commutative groups of diagonalisable matrices.
-/
import Canon.Lemmas.LinearAlgebraicGroup.CharacterLattice
import Canon.Lemmas.LinearAlgebraicGroup.ExpDensity

/-!
# Tori as powers of the multiplicative group

A torus in `GL n ℂ` is defined in the library as a closed connected group of matrices that one
invertible matrix conjugates into the diagonal matrices.  Here this is compared with two other
descriptions: a torus is a closed group isomorphic, as an algebraic group, to a power of the
multiplicative group, and it is a closed connected commutative group all of whose elements are
diagonalisable.

## Main results

* `Checks.AlgebraicGroup.isTorus_iff_exists_mulEquiv`: the first description.
* `Checks.AlgebraicGroup.isTorus_iff_commute`: the second description.
* `Checks.AlgebraicGroup.isMaximalTorus_iff_maximal`: maximal tori are the maximal elements among
  the closed subgroups isomorphic to a power of the multiplicative group.
-/

open LinearAlgebraicGroup

open scoped Topology

noncomputable section

namespace Checks.AlgebraicGroup

variable {n : Type*} [Fintype n] [DecidableEq n] {T : Subgroup (GL n ℂ)}

/-! ### Matrices whose entries are combinations of characters -/

/-- **Matrices whose entries are combinations of characters are simultaneously diagonalisable.**
-/
theorem exists_isDiag_conj_of_characters {κ : Type*} (χ : κ → (T →* ℂ)) (s : Finset κ)
    (A : κ → Matrix n n ℂ)
    (h : ∀ t : T, ((t : GL n ℂ) : Matrix n n ℂ) = ∑ k ∈ s, χ k t • A k) :
    ∃ P : GL n ℂ, ∀ t ∈ T, ((P * t * P⁻¹ : GL n ℂ) : Matrix n n ℂ).IsDiag := by
  classical
  let B : (T →* ℂ) → Matrix n n ℂ := fun ψ => ∑ k ∈ s with χ k = ψ, A k
  have hB : ∀ (ψ : T →* ℂ) (t : T), ((t : GL n ℂ) : Matrix n n ℂ) * B ψ = ψ t • B ψ := by
    intro ψ t
    ext i j
    have h1 := sum_mul_eq_zero_of_forall_sum_mul_eq_zero χ s
      (fun k => (((t : GL n ℂ) : Matrix n n ℂ) * A k) i j - χ k t * A k i j) (fun u => by
        have e : ((t : GL n ℂ) : Matrix n n ℂ) * ((u : GL n ℂ) : Matrix n n ℂ) =
            ((t * u : T) : GL n ℂ) := rfl
        rw [h u, h (t * u), Finset.mul_sum] at e
        have e' := congrFun (congrFun e i) j
        simp only [Matrix.sum_apply, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
          map_mul] at e'
        simp only [sub_mul, Finset.sum_sub_distrib]
        rw [sub_eq_zero]
        calc ∑ k ∈ s, (((t : GL n ℂ) : Matrix n n ℂ) * A k) i j * χ k u
            = ∑ k ∈ s, χ k u * (((t : GL n ℂ) : Matrix n n ℂ) * A k) i j :=
              Finset.sum_congr rfl fun k _ => mul_comm _ _
          _ = ∑ k ∈ s, χ k t * χ k u * A k i j := e'
          _ = ∑ k ∈ s, χ k t * A k i j * χ k u := Finset.sum_congr rfl fun k _ => by ring)
      (fun k => if χ k = ψ then 1 else 0) (fun k k' e => by rw [e])
    simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter] at h1
    simp only [B, Finset.mul_sum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_sub_distrib, sub_eq_zero] at h1
    rw [h1]
    exact Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.1 hk).2]
  have hone : ∑ ψ ∈ s.image χ, B ψ = 1 := by
    have h1 := h 1
    simp only [OneMemClass.coe_one, Units.val_one, map_one, one_smul] at h1
    rw [h1]
    exact Finset.sum_fiberwise_of_maps_to (fun k hk => Finset.mem_image_of_mem χ hk) A
  have hmul : ∀ t u : T, ((t : GL n ℂ) : Matrix n n ℂ) * ((u : GL n ℂ) : Matrix n n ℂ) =
      ∑ ψ ∈ s.image χ, (ψ t * ψ u) • B ψ := fun t u => by
    rw [← mul_one ((u : GL n ℂ) : Matrix n n ℂ), ← hone, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ψ _ => by rw [hB, Matrix.mul_smul, hB, smul_smul, mul_comm]
  obtain ⟨P, hP⟩ := exists_conj_isDiag (fun t : T => ((t : GL n ℂ) : Matrix n n ℂ))
    (fun t u => (hmul t u).trans ((Finset.sum_congr rfl fun ψ _ => by rw [mul_comm]).trans
      (hmul u t).symm)) fun t => eq_top_iff.2 fun v _ => by
        rw [← Matrix.one_mulVec v, ← hone, Matrix.sum_mulVec]
        refine sum_mem fun ψ _ => Submodule.mem_iSup_of_mem (ψ t) ?_
        rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, Matrix.mulVec_mulVec, hB,
          Matrix.smul_mulVec]
  exact ⟨P, fun t ht => by simpa using hP ⟨t, ht⟩⟩

/-! ### Monomials -/

/-- A monomial with integer exponents in invertible regular functions is a regular function. -/
theorem exists_prod_zpow_mem {m : Type*} [Fintype m] (u v : m → GL n ℂ → ℂ)
    (hu : ∀ i, u i ∈ regularFunctions n ℂ) (hv : ∀ i, v i ∈ regularFunctions n ℂ) (k : m → ℤ) :
    ∃ f ∈ regularFunctions n ℂ, ∀ g, (∀ i, u i g * v i g = 1) → f g = ∏ i, u i g ^ k i := by
  have h : ∀ i, ∃ f ∈ regularFunctions n ℂ, ∀ g, u i g * v i g = 1 → f g = u i g ^ k i := by
    intro i
    obtain ⟨a, ha | ha⟩ := (k i).eq_nat_or_neg
    · exact ⟨u i ^ a, pow_mem (hu i) a, fun g _ => by rw [ha, zpow_natCast, Pi.pow_apply]⟩
    · refine ⟨v i ^ a, pow_mem (hv i) a, fun g hg => ?_⟩
      rw [ha, zpow_neg, zpow_natCast, Pi.pow_apply, eq_inv_of_mul_eq_one_right hg, inv_pow]
  choose f hf hfg using h
  exact ⟨∏ i, f i, prod_mem fun i _ => hf i, fun g hg => by
    rw [Finset.prod_apply]
    exact Finset.prod_congr rfl fun i _ => hfg i g (hg i)⟩

/-- A monomial with integer exponents in the entries of a diagonal matrix is a regular function. -/
theorem exists_regular_diagonalUnit {m : Type*} [Fintype m] [DecidableEq m] (k : m → ℤ) :
    ∃ f ∈ regularFunctions m ℂ, ∀ z : m → ℂˣ, f (diagonalUnit z) = ∏ i, (z i : ℂ) ^ k i := by
  obtain ⟨f, hf, h⟩ := exists_prod_zpow_mem (fun (i : m) (g : GL m ℂ) => (g : Matrix m m ℂ) i i)
    (fun i g => ((g⁻¹ : GL m ℂ) : Matrix m m ℂ) i i) (fun i => entry_mem_regularFunctions ℂ i i)
    (fun i => inverse_mem_regularFunctions (entry_mem_regularFunctions ℂ i i)) k
  refine ⟨f, hf, fun z => ?_⟩
  rw [h _ fun i => ?_]
  · simp [diagonalUnit]
  · simp [diagonalUnit]

section Torus

variable {P : GL n ℂ} (hP : ∀ t ∈ T, ((P * t * P⁻¹ : GL n ℂ) : Matrix n n ℂ).IsDiag)

include hP in
/-- A monomial in the diagonal entries is, on the torus, a regular function. -/
theorem exists_regular_torusMonomial (k : n → ℤ) :
    ∃ f ∈ regularFunctions n ℂ, ∀ t ∈ T, f t = torusMonomial P k t := by
  have hd : ∀ a, (fun g : GL n ℂ => diagEntry P a g) ∈ regularFunctions n ℂ := fun a => by
    simpa [diagEntry_apply] using
      comp_conj_mem_regularFunctions P (entry_mem_regularFunctions ℂ a a)
  obtain ⟨f, hf, h⟩ := exists_prod_zpow_mem (fun (a : n) (g : GL n ℂ) => diagEntry P a g)
    (fun a g => diagEntry P a (g⁻¹ : GL n ℂ)) hd
    (fun a => inverse_mem_regularFunctions (hd a)) k
  refine ⟨f, hf, fun t ht => h t fun a => ?_⟩
  rw [← diagEntry_mul (hP t ht) (hP _ (inv_mem ht)) a, mul_inv_cancel]
  simp [diagEntry_apply]

include hP in
/-- **A closed diagonalisable group is cut out by characters**: a matrix that `P` makes diagonal
lies in the group as soon as every monomial trivial on the group is trivial at the matrix. -/
theorem mem_of_torusMonomial (hT : IsClosed[zariskiTopology n ℂ] (T : Set (GL n ℂ))) {g : GL n ℂ}
    (hg : ((P * g * P⁻¹ : GL n ℂ) : Matrix n n ℂ).IsDiag)
    (hrel : ∀ k : n → ℤ, (∀ t ∈ T, torusMonomial P k t = 1) → torusMonomial P k g = 1) :
    g ∈ T := by
  obtain ⟨F, hF⟩ := (AlgebraicSet.isClosed_iff (regularFunctions n ℂ) _).mp hT
  change g ∈ (T : Set (GL n ℂ))
  rw [hF]
  intro f hfF
  have hfT : ∀ s ∈ T, (f : GL n ℂ → ℂ) s = 0 := fun s hs => by
    have hs' : s ∈ (T : Set (GL n ℂ)) := hs
    rw [hF] at hs'
    exact hs' f hfF
  obtain ⟨c, hc⟩ := exists_sum_torusMonomial P f.2
  rw [hc _ hg]
  refine sum_mul_eq_zero_of_forall_sum_mul_eq_zero (torusCharacter hP) c.support c
    (fun s => by
      have h := hc s (hP s s.2)
      rw [hfT s s.2] at h
      simp only [torusCharacter_apply]
      exact h.symm)
    (fun k => torusMonomial P k g) fun k k₀ e => ?_
  have hne : ∀ {x : GL n ℂ}, ((P * x * P⁻¹ : GL n ℂ) : Matrix n n ℂ).IsDiag →
      torusMonomial P k₀ x ≠ 0 := fun hx =>
    Finset.prod_ne_zero_iff.2 fun a _ => zpow_ne_zero _ (diagEntry_ne_zero hx a)
  have h := hrel (k - k₀) fun s hs => by
    have hk' : torusMonomial P k s = torusMonomial P k₀ s := by
      rw [← torusCharacter_apply hP k ⟨s, hs⟩, e, torusCharacter_apply]
    have hadd := torusMonomial_add (k - k₀) k₀ (hP s hs)
    rw [sub_add_cancel, hk'] at hadd
    exact (mul_eq_right₀ (hne (hP s hs))).1 hadd.symm
  have hadd := torusMonomial_add (k - k₀) k₀ hg
  rw [sub_add_cancel, h, one_mul] at hadd
  exact hadd

include hP in
/-- A monomial of finite order on a connected diagonalisable group is trivial. -/
theorem torusMonomial_eq_one_of_pow
    (hT : @IsPreconnected _ (zariskiTopology n ℂ) (T : Set (GL n ℂ))) {k : n → ℤ} {m : ℕ}
    (hm : m ≠ 0) (h : ∀ t ∈ T, torusMonomial P k t ^ m = 1) :
    ∀ t ∈ T, torusMonomial P k t = 1 := by
  obtain ⟨f, hf, hfk⟩ := exists_regular_torusMonomial hP k
  intro t ht
  by_contra hne
  have hsum : ∀ x : ℂ, x ^ m - 1 = (∑ i ∈ Finset.range m, x ^ i) * (x - 1) := fun x =>
    (geom_sum_mul x m).symm
  have hc1 : IsClosed[zariskiTopology n ℂ] {g : GL n ℂ | (f - 1) g = 0} :=
    isClosed_zariskiTopology_setOf_eq_zero ℂ (sub_mem hf (one_mem _))
  have hc2 : IsClosed[zariskiTopology n ℂ]
      {g : GL n ℂ | (∑ i ∈ Finset.range m, f ^ i) g = 0} :=
    isClosed_zariskiTopology_setOf_eq_zero ℂ (sum_mem fun i _ => pow_mem hf i)
  have hcover : (T : Set (GL n ℂ)) ⊆
      {g | (f - 1) g = 0} ∪ {g | (∑ i ∈ Finset.range m, f ^ i) g = 0} := fun g hg => by
    have e := hsum (f g)
    rw [hfk g hg, h g hg, sub_self] at e
    rcases mul_eq_zero.1 e.symm with h0 | h0
    · exact Or.inr (by simpa [Finset.sum_apply, hfk g hg] using h0)
    · exact Or.inl (by simpa [hfk g hg] using h0)
  have hone : f 1 = 1 := by
    rw [hfk 1 (one_mem T)]
    simp [torusMonomial, diagEntry_apply]
  obtain ⟨x, hx, hx1, hx2⟩ := (@isPreconnected_closed_iff _ (zariskiTopology n ℂ) _).1 hT _ _
    hc1 hc2 hcover ⟨1, one_mem T, by simp [hone]⟩ ⟨t, ht, (hcover ht).resolve_left fun h0 =>
      hne (by simpa [sub_eq_zero, hfk t ht] using h0)⟩
  have e1 : f x = 1 := sub_eq_zero.1 hx1
  have e2 : (∑ i ∈ Finset.range m, f ^ i) x = 0 := hx2
  simp only [Finset.sum_apply, Pi.pow_apply, e1, one_pow, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, Nat.cast_eq_zero] at e2
  exact hm e2

/-- The monomials as a homomorphism from the exponents to the nowhere vanishing functions on the
group. -/
def torusHom : (n → ℤ) →+ Additive (T → ℂˣ) where
  toFun k := Additive.ofMul fun t => Units.mk0 (torusMonomial P k t)
    (Finset.prod_ne_zero_iff.2 fun a _ => zpow_ne_zero _ (diagEntry_ne_zero (hP t t.2) a))
  map_zero' := by
    refine congrArg Additive.ofMul (funext fun t => Units.ext ?_)
    simp [torusMonomial]
  map_add' k k' := by
    refine congrArg Additive.ofMul (funext fun t => Units.ext ?_)
    exact torusMonomial_add k k' (hP t t.2)

/-- The characters of a connected diagonalisable group form a group without torsion. -/
theorem isAddTorsionFree_range_torusHom
    (hT : @IsPreconnected _ (zariskiTopology n ℂ) (T : Set (GL n ℂ))) :
    IsAddTorsionFree (LinearMap.range (torusHom hP).toIntLinearMap) := by
  refine ⟨fun m hm x y hxy => ?_⟩
  obtain ⟨k, hk⟩ := (x - y).2
  have h0 : (m • k : n → ℤ) ∈ (torusHom hP).ker := by
    rw [AddMonoidHom.mem_ker, map_nsmul]
    change m • (torusHom hP).toIntLinearMap k = 0
    rw [hk]
    have h1 : m • (x - y) = 0 := by
      rw [smul_sub, sub_eq_zero]
      exact hxy
    exact congrArg Subtype.val h1
  have h1 : ∀ t ∈ T, torusMonomial P k t ^ m = 1 := fun t ht => by
    have h2 := congrFun (congrArg Additive.toMul ((AddMonoidHom.mem_ker).1 h0)) ⟨t, ht⟩
    rw [map_nsmul] at h2
    exact congrArg Units.val h2
  have h2 := torusMonomial_eq_one_of_pow hP hT hm h1
  refine sub_eq_zero.1 (Subtype.ext ?_)
  rw [← hk]
  exact congrArg Additive.ofMul (funext fun t => Units.ext (h2 t t.2))

end Torus

/-- **A torus is isomorphic to a power of the multiplicative group**: the coordinates are regular
functions on the torus, and the entries of a matrix of the torus are regular functions of the
diagonal matrix of its coordinates. -/
theorem exists_mulEquiv_of_isTorus (hT : IsTorus T) :
    ∃ (d : ℕ) (e : T ≃* (Fin d → ℂˣ)),
      (∀ i, ∃ f ∈ regularFunctions n ℂ, ∀ t : T, (e t i : ℂ) = f t) ∧
        ∀ i j, ∃ f ∈ regularFunctions (Fin d) ℂ, ∀ t : T,
          ((t : GL n ℂ) : Matrix n n ℂ) i j = f (diagonalUnit (e t)) := by
  classical
  obtain ⟨hcl, hconn, P, hP⟩ := hT
  let L := (torusHom hP).toIntLinearMap
  have : IsAddTorsionFree (LinearMap.range L) := isAddTorsionFree_range_torusHom hP hconn.2
  have : Module.Finite ℤ (LinearMap.range L) := inferInstance
  have : Module.Free ℤ (LinearMap.range L) := Module.free_of_finite_type_torsion_free'
  let b := Module.finBasis ℤ (LinearMap.range L)
  have hb : ∀ i, ∃ k, L k = (b i : Additive (T → ℂˣ)) := fun i => (b i).2
  choose q hq using hb
  let e₀ : T →* (Fin (Module.finrank ℤ (LinearMap.range L)) → ℂˣ) :=
    { toFun := fun t i => (L (q i)).toMul t
      map_one' := by
        funext i
        refine Units.ext ?_
        change torusMonomial P (q i) 1 = 1
        simp [torusMonomial, diagEntry_apply]
      map_mul' := fun s t => by
        funext i
        exact Units.ext (torusMonomial_mul (q i) (hP s s.2) (hP t t.2)) }
  let r : (n → ℤ) → Fin (Module.finrank ℤ (LinearMap.range L)) → ℤ :=
    fun k i => b.repr (L.rangeRestrict k) i
  have hr : ∀ (k : n → ℤ) (t : T), torusMonomial P k t = ∏ i, (e₀ t i : ℂ) ^ r k i := by
    intro k t
    have h1 := congrArg Subtype.val (b.sum_repr (L.rangeRestrict k))
    have h2 := congrArg Units.val (congrFun (congrArg Additive.toMul h1) t)
    refine Eq.trans h2.symm ?_
    simp only [Submodule.coe_sum, Submodule.coe_smul, toMul_sum, toMul_zsmul, Finset.prod_apply,
      Pi.pow_apply, Units.coe_prod, Units.val_zpow_eq_zpow_val, ← hq]
    rfl
  have hdiag : ∀ (a : n) (t : GL n ℂ), torusMonomial P (Pi.single a 1) t = diagEntry P a t :=
    fun a t => by simp [torusMonomial, Pi.single_apply]
  have hent : ∀ t : T, ((t : GL n ℂ) : Matrix n n ℂ) = ((P⁻¹ : GL n ℂ) : Matrix n n ℂ) *
      Matrix.diagonal (fun a => diagEntry P a ((t : GL n ℂ) : Matrix n n ℂ)) *
        (P : Matrix n n ℂ) := fun t => by
    rw [← conj_eq_diagonal (by simpa using hP t t.2)]
    simp [mul_assoc]
  have hinj : Function.Injective e₀ := fun s t hst => by
    refine Subtype.ext (Units.ext ?_)
    rw [hent s, hent t]
    simp only [← hdiag, hr, hst]
  have hsurj : Function.Surjective e₀ := fun w => by
    let ρ : (n → ℤ) →ₗ[ℤ] Additive ℂˣ :=
      (b.constr ℤ fun i => Additive.ofMul (w i)) ∘ₗ L.rangeRestrict
    let z : n → ℂˣ := fun a => (ρ (Pi.single a 1)).toMul
    let g : GL n ℂ := P⁻¹ * diagonalUnit z * P
    have hg : P * g * P⁻¹ = diagonalUnit z := by
      simp only [g]
      group
    have hmon : ∀ k, torusMonomial P k g = ((ρ k).toMul : ℂˣ) := fun k => by
      have h1 : ∀ a, diagEntry P a g = z a := fun a => by
        have h2 := congrArg (fun M : GL n ℂ => (M : Matrix n n ℂ) a a) hg
        simpa [diagEntry_apply, diagonalUnit] using h2
      have h3 : ρ k = ∑ a, k a • ρ (Pi.single a 1) := by
        conv_lhs => rw [pi_eq_sum_univ' k, map_sum]
        exact Finset.sum_congr rfl fun a _ => map_smul ρ _ _
      simp only [torusMonomial, h1, h3, toMul_sum, toMul_zsmul, Units.coe_prod,
        Units.val_zpow_eq_zpow_val, z]
    have hgT : g ∈ T := by
      refine mem_of_torusMonomial hP hcl (by rw [hg]; exact Matrix.isDiag_diagonal _)
        fun k hk => ?_
      have h0 : L.rangeRestrict k = 0 :=
        Subtype.ext (congrArg Additive.ofMul (funext fun t => Units.ext (hk t t.2)))
      rw [hmon]
      simp [ρ, h0]
    refine ⟨⟨g, hgT⟩, funext fun i => Units.ext ?_⟩
    have h0 : L.rangeRestrict (q i) = b i := Subtype.ext (hq i)
    refine (hmon (q i)).trans ?_
    simp [ρ, h0]
  refine ⟨_, MulEquiv.ofBijective e₀ ⟨hinj, hsurj⟩, fun i => ?_, fun i j => ?_⟩
  · obtain ⟨f, hf, h⟩ := exists_regular_torusMonomial hP (q i)
    exact ⟨f, hf, fun t => (h t t.2).symm⟩
  · choose f hf h using fun a : n => exists_regular_diagonalUnit (r (Pi.single a 1))
    refine ⟨∑ a, (((P⁻¹ : GL n ℂ) : Matrix n n ℂ) i a * (P : Matrix n n ℂ) a j) • f a,
      sum_mem fun a _ => Subalgebra.smul_mem _ (hf a) _, fun t => ?_⟩
    rw [hent t, Matrix.mul_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_diagonal, Pi.smul_apply, h, ← hdiag, hr, smul_eq_mul]
    exact mul_right_comm _ _ _

/-- A closed group isomorphic to a power of the multiplicative group, with matrix entries regular
in the coordinates, is a torus. -/
theorem isTorus_of_mulEquiv (hT : IsClosed[zariskiTopology n ℂ] (T : Set (GL n ℂ))) {d : ℕ}
    (e : T ≃* (Fin d → ℂˣ))
    (he : ∀ i j, ∃ f ∈ regularFunctions (Fin d) ℂ, ∀ t : T,
      ((t : GL n ℂ) : Matrix n n ℂ) i j = f (diagonalUnit (e t))) : IsTorus T := by
  classical
  refine ⟨hT, ?_, ?_⟩
  · have hcont : Continuous fun z : Fin d → ℂˣ => ((e.symm z : T) : GL n ℂ) := by
      have h : Continuous fun z : Fin d → ℂˣ => (((e.symm z : T) : GL n ℂ) : Matrix n n ℂ) := by
        refine continuous_matrix fun i j => ?_
        obtain ⟨f, hf, h⟩ := he i j
        simp only [h, MulEquiv.apply_symm_apply]
        exact (continuous_of_mem_regularFunctions hf).comp continuous_diagonalUnit
      refine Units.continuous_iff.2 ⟨h, ?_⟩
      have h' := h.comp (continuous_inv (G := Fin d → ℂˣ))
      refine h'.congr fun z => ?_
      simp
    have hrange : Set.range (fun z : Fin d → ℂˣ => ((e.symm z : T) : GL n ℂ)) = T := by
      ext g
      exact ⟨fun ⟨z, hz⟩ => hz ▸ (e.symm z).2, fun hg => ⟨e ⟨g, hg⟩, by simp⟩⟩
    exact isConnected_zariskiTopology (hrange ▸ isConnected_range hcont)
  · choose f hf h using he
    choose c hc using fun i j => exists_sum_torusMonomial (1 : GL (Fin d) ℂ) (hf i j)
    let χ : (Fin d → ℤ) → (T →* ℂ) := fun k =>
      { toFun := fun t => ∏ a, (e t a : ℂ) ^ k a
        map_one' := by simp
        map_mul' := fun s t => by simp [mul_zpow, Finset.prod_mul_distrib] }
    let s : Finset (Fin d → ℤ) := Finset.univ.biUnion fun p : n × n => (c p.1 p.2).support
    refine exists_isDiag_conj_of_characters χ s (fun k => Matrix.of fun i j => c i j k)
      fun t => ?_
    ext i j
    have hsub : (c i j).support ⊆ s :=
      Finset.subset_biUnion_of_mem (fun p : n × n => (c p.1 p.2).support) (Finset.mem_univ (i, j))
    have hd : ((1 * diagonalUnit (e t) * 1⁻¹ : GL (Fin d) ℂ) :
        Matrix (Fin d) (Fin d) ℂ).IsDiag := by
      rw [one_mul, inv_one, mul_one]
      exact Matrix.isDiag_diagonal _
    have h1 : ∀ k, torusMonomial (1 : GL (Fin d) ℂ) k (diagonalUnit (e t)) = χ k t := fun k => by
      simp [torusMonomial, diagEntry_apply, diagonalUnit, χ]
    rw [h, hc i j _ hd, Matrix.sum_apply,
      Finsupp.sum_of_support_subset (c i j) hsub
        (fun k x => x * torusMonomial 1 k (diagonalUnit (e t))) fun k _ => zero_mul _]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [h1, mul_comm]
    rfl

/-- **Tori are the powers of the multiplicative group**: a closed subgroup of `GL n ℂ` is a torus
when and only when it is isomorphic to `(ℂˣ) ^ d` for some `d`, by an isomorphism that is given by
regular functions in both directions. -/
theorem isTorus_iff_exists_mulEquiv (hT : IsClosed[zariskiTopology n ℂ] (T : Set (GL n ℂ))) :
    IsTorus T ↔ ∃ (d : ℕ) (e : T ≃* (Fin d → ℂˣ)),
      (∀ i, ∃ f ∈ regularFunctions n ℂ, ∀ t : T, (e t i : ℂ) = f t) ∧
        ∀ i j, ∃ f ∈ regularFunctions (Fin d) ℂ, ∀ t : T,
          ((t : GL n ℂ) : Matrix n n ℂ) i j = f (diagonalUnit (e t)) :=
  ⟨exists_mulEquiv_of_isTorus, fun ⟨_, e, _, he⟩ => isTorus_of_mulEquiv hT e he⟩

/-- **Maximal tori** of `G` are the maximal elements, for inclusion, among the closed subgroups of
`G` that are isomorphic to a power of the multiplicative group. -/
theorem isMaximalTorus_iff_maximal (G : Subgroup (GL n ℂ)) :
    IsMaximalTorus G T ↔ Maximal (fun S : Subgroup (GL n ℂ) => S ≤ G ∧
      IsClosed[zariskiTopology n ℂ] (S : Set (GL n ℂ)) ∧ ∃ (d : ℕ) (e : S ≃* (Fin d → ℂˣ)),
        (∀ i, ∃ f ∈ regularFunctions n ℂ, ∀ t : S, (e t i : ℂ) = f t) ∧
          ∀ i j, ∃ f ∈ regularFunctions (Fin d) ℂ, ∀ t : S,
            ((t : GL n ℂ) : Matrix n n ℂ) i j = f (diagonalUnit (e t))) T := by
  constructor
  · rintro ⟨h, hle, hmax⟩
    refine ⟨⟨hle, h.1, exists_mulEquiv_of_isTorus h⟩, fun S ⟨hSG, hS, hS'⟩ hTS => ?_⟩
    exact (hmax S ((isTorus_iff_exists_mulEquiv hS).2 hS') hSG hTS).le
  · rintro ⟨⟨hle, hcl, h⟩, hmax⟩
    refine ⟨(isTorus_iff_exists_mulEquiv hcl).2 h, hle, fun S hS hSG hTS => ?_⟩
    exact le_antisymm (hmax ⟨hSG, hS.1, exists_mulEquiv_of_isTorus hS⟩ hTS) hTS

/-! ### Commuting diagonalisable matrices -/

/-- **Tori are the connected commutative groups of diagonalisable matrices.** -/
theorem isTorus_iff_commute (T : Subgroup (GL n ℂ)) :
    IsTorus T ↔ IsClosed[zariskiTopology n ℂ] (T : Set (GL n ℂ)) ∧
      @IsConnected _ (zariskiTopology n ℂ) (T : Set (GL n ℂ)) ∧
        (∀ s ∈ T, ∀ t ∈ T, s * t = t * s) ∧
          ∀ t ∈ T, ∃ Q : GL n ℂ, ((Q * t * Q⁻¹ : GL n ℂ) : Matrix n n ℂ).IsDiag := by
  constructor
  · rintro ⟨h1, h2, P, hP⟩
    exact ⟨h1, h2, fun s hs t ht => mul_comm_of_isDiag_conj P s t (hP s hs) (hP t ht),
      fun t ht => ⟨P, hP t ht⟩⟩
  · rintro ⟨h1, h2, hcomm, hdiag⟩
    refine ⟨h1, h2, ?_⟩
    obtain ⟨P, hP⟩ := exists_conj_isDiag (fun t : T => ((t : GL n ℂ) : Matrix n n ℂ))
      (fun s t => congrArg Units.val (hcomm s s.2 t t.2)) fun t => (hdiag t t.2).elim fun Q hQ =>
        iSup_eigenspace_of_isDiag_conj (by simpa using hQ)
    exact ⟨P, fun t ht => by simpa using hP ⟨t, ht⟩⟩

end Checks.AlgebraicGroup
