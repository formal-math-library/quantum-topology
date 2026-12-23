import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.RepresentationTheory.AlgebraRepresentation.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.RepresentationTheory.Semisimple

/-!
# The theorem of Brauer and Nesbitt

Two semisimple representations of finite dimension over an algebraically closed field of positive
characteristic are isomorphic if every group element has the same characteristic polynomial on both.
-/

open Module Polynomial

namespace ComplementaryLemmas.BrauerNesbitt

/-- The characteristic polynomial of a power of a matrix depends on that of the matrix only. -/
theorem charpoly_pow_eq {k : Type*} [Field k] [IsAlgClosed k] {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) k} (h : A.charpoly = B.charpoly) (m : ℕ) :
    (A ^ m).charpoly = (B ^ m).charpoly := by
  have hX : ∀ (M : Matrix (Fin n) (Fin n) k) (r : k),
      (aeval M (X - C r)).det = (-1) ^ Fintype.card (Fin n) * M.charpoly.eval r := fun M r => by
    rw [Matrix.eval_charpoly, ← Matrix.det_neg, neg_sub, map_sub, aeval_X, aeval_C]
    rfl
  have hprod : ∀ s : Multiset k, (aeval A (s.map fun r => X - C r).prod).det =
      (aeval B (s.map fun r => X - C r).prod).det := fun s => by
    induction s using Multiset.induction with
    | empty => simp
    | cons r s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul, map_mul, Matrix.det_mul, Matrix.det_mul,
        ih, hX, hX, h]
  refine Polynomial.funext fun t => ?_
  have hf : ∀ M : Matrix (Fin n) (Fin n) k, (M ^ m).charpoly.eval t =
      (aeval M (C t - X ^ m)).det := fun M => by
    rw [Matrix.eval_charpoly, map_sub, map_pow, aeval_X, aeval_C]
    rfl
  rw [hf, hf, (IsAlgClosed.splits (C t - X ^ m : k[X])).eq_prod_roots, map_mul, map_mul,
    Matrix.det_mul, Matrix.det_mul, hprod, aeval_C, aeval_C]

section Trace

variable {k R ι : Type*} [Field k] [IsAlgClosed k] [Ring R] [Algebra k R] [Fintype ι]
  [DecidableEq ι] {S : ι → Type*} [∀ i, AddCommGroup (S i)] [∀ i, Module k (S i)]
  [∀ i, Module R (S i)] [∀ i, IsScalarTower k R (S i)] [∀ i, FiniteDimensional k (S i)]
  [∀ i, IsSimpleModule R (S i)]

/-- Among simple modules that are pairwise not isomorphic, an algebra element can have trace one on
a given module and trace zero on the others. -/
theorem exists_trace_eq (hS : ∀ i j, i ≠ j → IsEmpty (S i ≃ₗ[R] S j)) (i₀ : ι) :
    ∃ r : R, ∀ i,
      LinearMap.trace k (S i) (Algebra.lsmul k k (S i) r) = if i = i₀ then 1 else 0 := by
  have hnt : Nontrivial (S i₀) := IsSimpleModule.nontrivial R (S i₀)
  obtain ⟨φ, hφ⟩ : ∃ φ : End k (S i₀), LinearMap.trace k (S i₀) φ = 1 := by
    obtain ⟨x, hx⟩ := exists_ne (0 : S i₀)
    obtain ⟨ξ, hξ⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff k x).1 hx)
    exact ⟨((ξ x)⁻¹ • ξ).smulRight x, by simp [LinearMap.trace_smulRight, hξ]⟩
  have hoff : ∀ (e : End R (∀ i, S i)) (i j : ι), i ≠ j → ∀ x : S j, e (Pi.single j x) i = 0 := by
    intro e i j hij x
    rcases LinearMap.bijective_or_eq_zero (LinearMap.proj i ∘ₗ e ∘ₗ LinearMap.single R S j)
      with h | h
    · exact ((hS j i hij.symm).false (LinearEquiv.ofBijective _ h)).elim
    · exact LinearMap.congr_fun h x
  have hdiag : ∀ (e : End R (∀ i, S i)) (i : ι), ∃ c : k, ∀ x : S i,
      e (Pi.single i x) i = c • x := by
    intro e i
    obtain ⟨c, hc⟩ := (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed k).2
      (LinearMap.proj i ∘ₗ e ∘ₗ LinearMap.single R S i)
    exact ⟨c, fun x => (LinearMap.congr_fun hc x).symm⟩
  let f : End (End R (∀ i, S i)) (∀ i, S i) :=
    { toFun m := Pi.single i₀ (φ (m i₀))
      map_add' m m' := by simp [Pi.single_add]
      map_smul' e m := by
        obtain ⟨c, hc⟩ := hdiag e i₀
        have h1 : e m i₀ = c • m i₀ := by
          conv_lhs => rw [← Finset.univ_sum_single m, map_sum, Finset.sum_apply]
          rw [Finset.sum_eq_single i₀ (fun j _ hj => hoff e i₀ j hj.symm _) (by simp), hc]
        funext i
        rcases eq_or_ne i i₀ with rfl | hi
        · simp [h1, hc]
        · simp [hi, hoff e i i₀ hi] }
  have : Module.Finite (End R (∀ i, S i)) (∀ i, S i) :=
    Module.Finite.of_restrictScalars_finite k _ _
  obtain ⟨r, hr⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective (R := R) (M := ∀ i, S i) f
  refine ⟨r, fun i => ?_⟩
  have h2 : ∀ x : S i, r • x = f (Pi.single i x) i := fun x => by
    rw [← hr]
    simp
  rcases eq_or_ne i i₀ with rfl | hi
  · rw [if_pos rfl, ← hφ]
    congr 1
    ext x
    exact (h2 x).trans (by simp [f])
  · have h3 : Algebra.lsmul k k (S i) r = 0 := LinearMap.ext fun x =>
      (h2 x).trans (by simp [f, hi])
    rw [if_neg hi, h3, map_zero]

end Trace

/-- Let monic polynomials depend on a parameter, and let their second coefficients be linearly
independent functions of it. Over a field of positive characteristic the exponents of a product of
these polynomials are determined by the product. -/
theorem eq_of_prod_pow_eq {k ι Γ : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] [Fintype ι]
    {f : ι → Γ → k[X]} (hf : ∀ i g, (f i g).Monic)
    (hind : ∀ c : ι → k, (∀ g, ∑ i, c i * (f i g).nextCoeff = 0) → ∀ i, c i = 0) {m n : ι → ℕ}
    (h : ∀ g, ∏ i, f i g ^ m i = ∏ i, f i g ^ n i) (i : ι) : m i = n i := by
  have key : ∀ (N : ℕ) (m n : ι → ℕ), (∀ g, ∏ i, f i g ^ m i = ∏ i, f i g ^ n i) → ∀ i,
      m i ≡ n i [MOD p ^ N] := by
    intro N
    induction N with
    | zero => exact fun m n _ i => by simp [Nat.modEq_one]
    | succ N ih =>
      intro m n h i
      have h1 : ∀ i, m i ≡ n i [MOD p] := fun i => by
        rw [← CharP.natCast_eq_natCast (R := k), ← sub_eq_zero]
        refine hind (fun i => m i - n i) (fun g => ?_) i
        have := congrArg nextCoeff (h g)
        rw [Monic.nextCoeff_prod _ _ fun i _ => (hf i g).pow _,
          Monic.nextCoeff_prod _ _ fun i _ => (hf i g).pow _] at this
        simp only [(hf _ g).nextCoeff_pow, nsmul_eq_mul] at this
        simp only [sub_mul, Finset.sum_sub_distrib, this, sub_self]
      have hsplit : ∀ (l : ι → ℕ) (g : Γ), ∏ i, f i g ^ l i =
          (∏ i, f i g ^ (l i % p)) * (∏ i, f i g ^ (l i / p)) ^ p := fun l g => by
        rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← pow_mul, ← pow_add, mul_comm, Nat.mod_add_div]
      have h2 : ∀ g, ∏ i, f i g ^ (m i / p) = ∏ i, f i g ^ (n i / p) := fun g => by
        have h3 := h g
        rw [hsplit m, hsplit n, Finset.prod_congr rfl fun i _ => by rw [h1 i]] at h3
        exact frobenius_inj k[X] p (mul_left_cancel₀
          (monic_prod_of_monic _ _ fun i _ => (hf i g).pow _).ne_zero h3)
      have h3 := (ih _ _ h2 i).mul_left' p
      rw [← pow_succ'] at h3
      have h4 := h3.add_left (m i % p)
      rwa [Nat.mod_add_div, h1 i, Nat.mod_add_div] at h4
  have h1 := key (m i + n i) m n h i
  have h2 : m i + n i < p ^ (m i + n i) := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
  exact h1.eq_of_lt_of_lt (by omega) (by omega)

section Charpoly

/-- The trace is the negative of the second coefficient of the characteristic polynomial. -/
theorem trace_eq_neg_nextCoeff {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (f : End k V) : LinearMap.trace k V f = -f.charpoly.nextCoeff := by
  classical
  rw [LinearMap.trace_eq_matrix_trace k (finBasis k V), Matrix.trace_eq_neg_charpoly_nextCoeff,
    LinearMap.charpoly_toMatrix]

variable {k R : Type*} [Field k] [Ring R] [Algebra k R]

/-- Isomorphic modules have the same characteristic polynomials. -/
theorem charpoly_lsmul_congr {M N : Type*} [AddCommGroup M] [Module k M] [Module R M]
    [IsScalarTower k R M] [FiniteDimensional k M] [AddCommGroup N] [Module k N] [Module R N]
    [IsScalarTower k R N] [FiniteDimensional k N] (e : M ≃ₗ[R] N) (r : R) :
    (Algebra.lsmul k k M r).charpoly = (Algebra.lsmul k k N r).charpoly := by
  rw [← (e.restrictScalars k).charpoly_conj]
  congr 1
  ext x
  simp [LinearEquiv.conj_apply]

/-- The characteristic polynomial on a product of modules is the product over the factors. -/
theorem charpoly_lsmul_pi {n : ℕ} {S : Fin n → Type*} [∀ i, AddCommGroup (S i)]
    [∀ i, Module k (S i)] [∀ i, Module R (S i)] [∀ i, IsScalarTower k R (S i)]
    [∀ i, FiniteDimensional k (S i)] (r : R) :
    (Algebra.lsmul k k (∀ i, S i) r).charpoly = ∏ i, (Algebra.lsmul k k (S i) r).charpoly := by
  induction n with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.prod_empty,
      Subsingleton.elim (Algebra.lsmul k k (∀ i, S i) r) 0, LinearMap.charpoly_zero,
      Module.finrank_zero_of_subsingleton, pow_zero]
  | succ n ih =>
    rw [Fin.prod_univ_succ, ← ih, ← LinearMap.charpoly_prodMap,
      ← charpoly_lsmul_congr (Fin.consLinearEquiv R S)]
    rfl

end Charpoly

/-- A finite semisimple submodule is a finite sum of simple submodules of the ambient module. -/
theorem exists_linearEquiv_pi {R M W : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [IsSemisimpleModule R M] [Module.Finite R M] [AddCommGroup W] [Module R W] (j : M →ₗ[R] W)
    (hj : Function.Injective j) :
    ∃ (n : ℕ) (U : Fin n → {S : Submodule R W // IsSimpleModule R S}),
      Nonempty (M ≃ₗ[R] ∀ i, (U i).1) := by
  obtain ⟨n, S, e, hS⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp R M
  have e' : ∀ i, S i ≃ₗ[R] (S i).map j := fun i => Submodule.equivMapOfInjective j hj (S i)
  exact ⟨n, fun i => ⟨(S i).map j, have := hS i; IsSimpleModule.congr (e' i).symm⟩,
    ⟨(e.trans (DFinsupp.linearEquivFunOnFintype (R := R))).trans (LinearEquiv.piCongrRight e')⟩⟩

section Main

variable {k R M N Γ : Type*} [Field k] [IsAlgClosed k] [Ring R] [Algebra k R]
  [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M] [FiniteDimensional k M]
  [IsSemisimpleModule R M]
  [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N] [FiniteDimensional k N]
  [IsSemisimpleModule R N]

/-- **The theorem of Brauer and Nesbitt** for modules over an algebra spanned by given elements. -/
theorem nonempty_linearEquiv (p : ℕ) [Fact p.Prime] [CharP k p] {g : Γ → R}
    (hg : Submodule.span k (Set.range g) = ⊤)
    (h : ∀ x, (Algebra.lsmul k k M (g x)).charpoly = (Algebra.lsmul k k N (g x)).charpoly) :
    Nonempty (M ≃ₗ[R] N) := by
  classical
  have : Module.Finite R M := Module.Finite.of_restrictScalars_finite k R M
  have : Module.Finite R N := Module.Finite.of_restrictScalars_finite k R N
  obtain ⟨a, U, ⟨eM⟩⟩ := exists_linearEquiv_pi (LinearMap.inl R M N) LinearMap.inl_injective
  obtain ⟨b, V, ⟨eN⟩⟩ := exists_linearEquiv_pi (LinearMap.inr R M N) LinearMap.inr_injective
  have hfin : ∀ S : Submodule R (M × N), FiniteDimensional k S := fun S =>
    inferInstanceAs (FiniteDimensional k (S.restrictScalars k))
  let s : Setoid {S : Submodule R (M × N) // IsSimpleModule R S} :=
    { r S T := Nonempty (S.1 ≃ₗ[R] T.1)
      iseqv := ⟨fun S => ⟨.refl R _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩ }
  let u : Fin a → Quotient s := fun i => ⟦U i⟧
  let v : Fin b → Quotient s := fun j => ⟦V j⟧
  let T : Finset (Quotient s) := Finset.univ.image u ∪ Finset.univ.image v
  let f : Quotient s → Γ → k[X] := fun q x => (Algebra.lsmul k k q.out.1 (g x)).charpoly
  have hrep : ∀ (S : {S : Submodule R (M × N) // IsSimpleModule R S}) (x : Γ),
      (Algebra.lsmul k k S.1 (g x)).charpoly = f ⟦S⟧ x := fun S x => by
    have e : Nonempty ((⟦S⟧ : Quotient s).out.1 ≃ₗ[R] S.1) := Quotient.mk_out S
    exact (charpoly_lsmul_congr e.some (g x)).symm
  have hprod : ∀ {c : ℕ} (w : Fin c → {S : Submodule R (M × N) // IsSimpleModule R S}),
      (∀ i, (⟦w i⟧ : Quotient s) ∈ T) → ∀ x, (Algebra.lsmul k k (∀ i, (w i).1) (g x)).charpoly =
        ∏ q : T, f q.1 x ^ Fintype.card {i // (⟦w i⟧ : Quotient s) = q.1} := by
    intro c w hw x
    rw [charpoly_lsmul_pi, Finset.prod_congr rfl fun i _ => hrep (w i) x,
      ← Finset.prod_fiberwise_of_maps_to (t := T) (g := fun i => (⟦w i⟧ : Quotient s))
        fun i _ => hw i, ← Finset.prod_coe_sort]
    refine Finset.prod_congr rfl fun q _ => ?_
    rw [Fintype.card_subtype, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]
  have hind : ∀ c : T → k, (∀ x, ∑ q : T, c q * (f q.1 x).nextCoeff = 0) → ∀ q, c q = 0 := by
    intro c hc q₀
    have hsimple : ∀ q : T, IsSimpleModule R q.1.out.1 := fun q => q.1.out.2
    obtain ⟨r, hr⟩ := exists_trace_eq (k := k) (R := R) (S := fun q : T => q.1.out.1)
      (fun q q' hq => ⟨fun e => hq (Subtype.ext (by
        rw [← q.1.out_eq, ← q'.1.out_eq]
        exact Quotient.sound ⟨e⟩))⟩) q₀
    let L : R →ₗ[k] k := ∑ q : T, c q • LinearMap.trace k q.1.out.1 ∘ₗ
      (Algebra.lsmul k k q.1.out.1).toLinearMap
    have hL : L = 0 := LinearMap.ext_on_range hg fun x => by
      have h1 : L (g x) = -∑ q : T, c q * (f q.1 x).nextCoeff := by
        simp [L, f, trace_eq_neg_nextCoeff]
      rw [h1, hc x, neg_zero, LinearMap.zero_apply]
    have h1 := LinearMap.congr_fun hL r
    simpa [L, hr] using h1
  have hcount : ∀ q : Quotient s, Fintype.card {i // u i = q} = Fintype.card {j // v j = q} := by
    have hu : ∀ i, u i ∈ T := fun i => Finset.mem_union_left _
      (Finset.mem_image_of_mem u (Finset.mem_univ i))
    have hv : ∀ j, v j ∈ T := fun j => Finset.mem_union_right _
      (Finset.mem_image_of_mem v (Finset.mem_univ j))
    intro q
    by_cases hq : q ∈ T
    · exact eq_of_prod_pow_eq p (f := fun q : T => f q.1)
        (fun q x => LinearMap.charpoly_monic _) hind
        (m := fun q => Fintype.card {i // u i = q.1}) (n := fun q => Fintype.card {j // v j = q.1})
        (fun x => by
          rw [← hprod U hu x, ← hprod V hv x, ← charpoly_lsmul_congr eM, ← charpoly_lsmul_congr eN,
            h x]) ⟨q, hq⟩
    · have h1 : IsEmpty {i // u i = q} := ⟨fun i => hq (i.2 ▸ hu i.1)⟩
      have h2 : IsEmpty {j // v j = q} := ⟨fun j => hq (j.2 ▸ hv j.1)⟩
      rw [Fintype.card_eq_zero, Fintype.card_eq_zero]
  let e : Fin a ≃ Fin b := Equiv.ofFiberEquiv fun q => Fintype.equivOfCardEq (hcount q)
  have he : ∀ i, Nonempty ((U i).1 ≃ₗ[R] (V (e i)).1) := fun i =>
    Quotient.exact (a := U i) (b := V (e i)) (Equiv.ofFiberEquiv_map (f := u) (g := v) _ i).symm
  exact ⟨((eM.trans (LinearEquiv.piCongrRight fun i => (he i).some)).trans
    (LinearEquiv.piCongrLeft R (fun j => (V j).1) e)).trans eN.symm⟩

end Main

section Representation

variable {k G : Type*} [Field k] [Monoid G]

/-- The characteristic polynomial of a group element on the module of a representation. -/
theorem charpoly_lsmul_of {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V) (g : G) :
    (Algebra.lsmul k k ρ.asModule (MonoidAlgebra.of k G g)).charpoly = (ρ g).charpoly := by
  rw [← ρ.asModuleEquiv.charpoly_conj]
  congr 1
  ext x
  exact (ρ.asModuleEquiv_map_smul _ _).trans (by simp)

/-- **The theorem of Brauer and Nesbitt**: semisimple representations with the same characteristic
polynomials are isomorphic. -/
theorem exists_linearEquiv [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p] {V W : Type*}
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] {ρ : Representation k G V} {σ : Representation k G W}
    (hρ : ρ.IsSemisimpleRepresentation) (hσ : σ.IsSemisimpleRepresentation)
    (h : ∀ g, (ρ g).charpoly = (σ g).charpoly) :
    ∃ e : V ≃ₗ[k] W, ∀ g v, e (ρ g v) = σ g (e v) := by
  rw [Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule] at hρ hσ
  have hspan : Submodule.span k (Set.range (MonoidAlgebra.of k G)) = ⊤ :=
    Submodule.eq_top_iff'.2 fun x => MonoidAlgebra.induction_on x
      (fun g => Submodule.subset_span ⟨g, rfl⟩) (fun _ _ => add_mem)
      fun r _ => Submodule.smul_mem _ r
  obtain ⟨φ⟩ := nonempty_linearEquiv (M := ρ.asModule) (N := σ.asModule) p hspan fun g => by
    rw [charpoly_lsmul_of, charpoly_lsmul_of, h g]
  refine ⟨(ρ.asModuleEquiv.symm.trans (φ.restrictScalars k)).trans σ.asModuleEquiv, fun g v => ?_⟩
  change σ.asModuleEquiv (φ (ρ.asModuleEquiv.symm (ρ g v))) =
    σ g (σ.asModuleEquiv (φ (ρ.asModuleEquiv.symm v)))
  rw [ρ.asModuleEquiv_symm_map_rho, map_smul, σ.asModuleEquiv_map_smul,
    Representation.asAlgebraHom_of]

/-- Semisimple homomorphisms to a general linear group with the same characteristic polynomials are
conjugate. -/
theorem exists_conj_eq [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p] {n : ℕ}
    {ρ σ : G →* GL (Fin n) k}
    (hρ : Representation.IsSemisimpleRepresentation
      ((MonoidHomClass.toMonoidHom (Matrix.toLinAlgEquiv' (R := k))).comp
        ((Units.coeHom (Matrix (Fin n) (Fin n) k)).comp ρ)))
    (hσ : Representation.IsSemisimpleRepresentation
      ((MonoidHomClass.toMonoidHom (Matrix.toLinAlgEquiv' (R := k))).comp
        ((Units.coeHom (Matrix (Fin n) (Fin n) k)).comp σ)))
    (h : ∀ g, (ρ g : Matrix (Fin n) (Fin n) k).charpoly =
      (σ g : Matrix (Fin n) (Fin n) k).charpoly) :
    ∃ P : GL (Fin n) k, ∀ g, σ g = P * ρ g * P⁻¹ := by
  obtain ⟨e, he⟩ := exists_linearEquiv p hρ hσ fun g =>
    (Matrix.charpoly_toLin' _).trans ((h g).trans (Matrix.charpoly_toLin' _).symm)
  refine ⟨⟨LinearMap.toMatrix' e, LinearMap.toMatrix' e.symm, ?_, ?_⟩, fun g => ?_⟩
  · rw [← LinearMap.toMatrix'_comp]
    simp
  · rw [← LinearMap.toMatrix'_comp]
    simp
  · rw [eq_mul_inv_iff_mul_eq]
    refine Units.ext (Matrix.toLin'.injective (LinearMap.ext fun v => ?_))
    simpa [Matrix.toLin'_mul] using (he g v).symm

end Representation

end ComplementaryLemmas.BrauerNesbitt
