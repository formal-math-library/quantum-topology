/-
The spin representation of a Tate space at a lattice is irreducible and discrete.
-/
import Canon.Algebra.Lie.Extension.Tate
import Canon.Lemmas.ComplementaryLemmas.Clifford.TateParity
import Mathlib.RingTheory.Finiteness.Cofinite

/-!
# The spin representation of a Tate space

The Fock module of a Lagrangian subspace is irreducible, in any dimension. For a lattice `L` of a
Tate space `g` the subspace `L ⊕ L^⊥` of `g ⊕ g^*` is Lagrangian, and each vector of its Fock module
is killed by an open subspace. So this module is a fermionic Fock space, and up to isomorphism it
does not depend on `L`.

## Main results

* `ComplementaryLemmas.isSimpleModule_fockModule`: Fock modules are irreducible.
* `ComplementaryLemmas.isLagrangian_prod_topDualAnnihilator`: the Lagrangian subspace of a lattice.
* `ComplementaryLemmas.isFermionicFockSpace_spinModule`: the spin representation is irreducible and
  discrete.
* `ComplementaryLemmas.exists_spinModule_equiv`: it does not depend on the lattice.
-/

open Module CliffordAlgebra QuadraticMap

universe u v

variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
  {Q : QuadraticForm k V} {L : Submodule k V}

namespace ComplementaryLemmas

/-- Vectors of an isotropic subspace carry each nonzero vector that they reach to one which a given
finite number of them kill. -/
theorem exists_smul_ne_zero {C : Type*} [AddCommGroup C] [Module k C] [Module (CliffordAlgebra Q) C]
    [IsScalarTower k (CliffordAlgebra Q) C] {n : ℕ} {e : Fin n → V} (he : ∀ i, Q (e i) = 0)
    (he' : ∀ i j, polar Q (e i) (e j) = 0) (T : Submodule k C)
    (hT : ∀ i, ∀ t ∈ T, ι Q (e i) • t ∈ T)
    {s : C} (hs : s ∈ T) (hs0 : s ≠ 0) :
    ∃ y : CliffordAlgebra Q, y • s ≠ 0 ∧ y • s ∈ T ∧ ∀ i, ι Q (e i) • y • s = 0 := by
  classical
  induction h : (Finset.univ.filter fun i => ι Q (e i) • s ≠ 0).card using Nat.strong_induction_on
    generalizing s with
  | h m ih =>
    by_cases h0 : ∀ i, ι Q (e i) • s = 0
    · exact ⟨1, by rwa [one_smul], by rwa [one_smul], by simpa using h0⟩
    · obtain ⟨i, hi⟩ := not_forall.1 h0
      obtain ⟨y, h1, h2, h3⟩ := ih _ (by
        rw [← h]
        refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun j hj => ?_).2 ⟨i, ?_, ?_⟩)
        · rw [Finset.mem_filter] at hj ⊢
          refine ⟨hj.1, fun hj0 => hj.2 ?_⟩
          rw [SatakeTheory.ι_smul_ι_smul_of_polar_eq_zero (he' j i), hj0, smul_zero, neg_zero]
        · simpa using hi
        · simp [smul_smul, he i]) (hT i s hs) hi rfl
      refine ⟨y * ι Q (e i), ?_⟩
      simp only [mul_smul]
      exact ⟨h1, h2, h3⟩

/-- **The Fock module of a Lagrangian subspace is irreducible.** -/
theorem isSimpleModule_fockModule (hL : Q.IsLagrangian L) :
    IsSimpleModule (CliffordAlgebra Q) (FockModule Q L) := by
  refine isSimpleModule_iff_toSpanSingleton_surjective.2
    ⟨⟨_, _, vacuum_ne_zero hL.1⟩, fun s hs0 t => ?_⟩
  obtain ⟨F, hF⟩ := SatakeTheory.exists_finset_mem_fockSpan (Q := Q) (L := L) s
  obtain ⟨n, e, f, hef, hFf⟩ := (isLagrangian_satakeAims hL).exists_isDualSystem F
  obtain ⟨y, h1, h2, h3⟩ := exists_smul_ne_zero (C := SatakeTheory.FockModule Q L)
    (fun i => hL.1 _ (hef.mem i))
    (fun i j => polar_eq_zero_of_isLagrangian hL (hef.mem i) (hef.mem j))
    (SatakeTheory.fockSpan Q L (Set.range f)) (fun i t ht =>
      SatakeTheory.ι_smul_mem_fockSpan_of_mem_sup (Submodule.mem_sup_left (hef.mem i)) ht)
    (hF _ hFf) hs0
  obtain ⟨r, hr⟩ := SatakeTheory.exists_eq_smul_vacuum_of_mem_fockSpan hef Finset.univ
    (by rwa [Finset.coe_univ, Set.image_univ]) fun i _ => h3 i
  have hr0 : r ≠ 0 := fun h => h1 (by rw [hr, h, zero_smul])
  obtain ⟨z, hz⟩ := SatakeTheory.exists_smul_vacuum (Q := Q) (L := L) t
  have h4 : (z * algebraMap k _ r⁻¹) • r • SatakeTheory.vacuum Q L = t := by
    rw [mul_smul, algebraMap_smul, smul_smul, inv_mul_cancel₀ hr0, one_smul, hz]
  rw [← hr] at h4
  exact ⟨z * algebraMap k _ r⁻¹ * y, (mul_smul _ y s).trans h4⟩

/-- Only the vectors of a Lagrangian subspace kill the vacuum. -/
theorem mem_of_ι_smul_vacuum (hL : Q.IsLagrangian L) {v : V}
    (hv : ι Q v • (Submodule.Quotient.mk 1 : FockModule Q L) = 0) : v ∈ L := by
  refine hL.2.le (LinearMap.BilinForm.mem_orthogonal_iff.2 fun l hl => ?_)
  have h0 : ι Q l • (Submodule.Quotient.mk 1 : FockModule Q L) = 0 := SatakeTheory.ι_smul_vacuum hl
  have h := SatakeTheory.ι_smul_ι_smul (Q := Q) l v (Submodule.Quotient.mk 1 : FockModule Q L)
  rw [hv, h0, smul_zero, smul_zero, sub_zero] at h
  exact (smul_eq_zero.1 h.symm).resolve_right (vacuum_ne_zero hL.1)

/-- If the subspace `L` is open and the vectors orthogonal to any given one form an open subspace,
then each vector of the Fock module of `L` is killed by an open subspace. -/
theorem isOpen_setOf_ι_smul_eq_zero [TopologicalSpace V] [IsTopologicalAddGroup V]
    (hL : IsOpen (L : Set V)) (hQ : ∀ v, IsOpen {x | polar Q v x = 0}) (c : FockModule Q L) :
    IsOpen {x | ι Q x • c = 0} := by
  let N (c : FockModule Q L) : Submodule k V := LinearMap.ker
    (((LinearMap.toSpanSingleton (CliffordAlgebra Q) _ c).restrictScalars k).comp (ι Q))
  have hN {c : FockModule Q L} {x : V} : x ∈ N c ↔ ι Q x • c = 0 := Iff.rfl
  change IsOpen (N c : Set V)
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ c
  induction y using CliffordAlgebra.left_induction with
  | algebraMap r =>
    refine Submodule.isOpen_mono (U := L) (fun x hx => hN.2 ?_) hL
    rw [← map_smul, smul_eq_mul, ← Algebra.commutes]
    exact (Submodule.Quotient.mk_eq_zero _).2
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_image_of_mem _ hx)))
  | add y z hy hz =>
    refine Submodule.isOpen_mono (U := N _ ⊓ N _) (fun x hx => hN.2 ?_)
      (by rw [Submodule.coe_inf]; exact hy.inter hz)
    rw [map_add, smul_add, hN.1 hx.1, hN.1 hx.2, add_zero]
  | ι_mul y v hy =>
    refine Submodule.isOpen_mono (U := N _ ⊓ LinearMap.ker (polarBilin Q v)) (fun x hx => hN.2 ?_)
      (by rw [Submodule.coe_inf]; exact hy.inter (hQ v))
    rw [← smul_eq_mul, map_smul, SatakeTheory.ι_smul_ι_smul_of_polar_eq_zero
      ((polar_comm Q x v).trans hx.2), hN.1 hx.1, smul_zero, neg_zero]

/-- Commensurable Lagrangian subspaces have isomorphic Fock modules. -/
theorem exists_fockEquiv_refl {L' : Submodule k V} (hL : Q.IsLagrangian L) (hL' : Q.IsLagrangian L')
    (h : FiniteDimensional k (L' ⧸ L.comap L'.subtype)) :
    ∃ φ : FockModule Q L ≃ₗ[k] FockModule Q L', ∀ (v : V) (m : FockModule Q L),
      φ (ι Q v • m) = ι Q v • φ m := by
  have : L.map ((QuadraticMap.IsometryEquiv.refl Q).toLinearEquiv : V →ₗ[k] V) = L :=
    Submodule.map_id L
  rw [← this] at h
  obtain ⟨φ, hφ, -⟩ := exists_fockEquiv hL hL' (QuadraticMap.IsometryEquiv.refl Q)
  exact ⟨φ, hφ⟩

/-- If a homomorphism is `r` on `P` and `r⁻¹` on `N`, then it is `r ^ (a - b)` on `P ^ a N ^ b`. -/
theorem map_eq_zpow_smul {A : Type*} [Ring A] [Algebra k A] (f : A →ₐ[k] A) {r : k} (hr : r ≠ 0)
    {P N : Submodule k A} (hP : ∀ c ∈ P, f c = r • c) (hN : ∀ c ∈ N, f c = r⁻¹ • c) (a b : ℕ)
    {c : A} (hc : c ∈ P ^ a * N ^ b) : f c = r ^ (a - b : ℤ) • c := by
  have h {s : k} {M : Submodule k A} (hM : ∀ c ∈ M, f c = s • c) (j : ℕ) :
      ∀ c ∈ M ^ j, f c = s ^ j • c := by
    induction j with
    | zero =>
      intro c hc
      obtain ⟨t, rfl⟩ := Submodule.mem_one.1 (by rwa [pow_zero] at hc)
      rw [AlgHom.commutes, pow_zero, one_smul]
    | succ j ih =>
      intro c hc
      rw [pow_succ] at hc
      induction hc using Submodule.mul_induction_on' with
      | mem_mul_mem x hx y hy => rw [map_mul, ih x hx, hM y hy, smul_mul_smul_comm, pow_succ]
      | add x _ y _ hx hy => rw [map_add, hx, hy, smul_add]
  induction hc using Submodule.mul_induction_on' with
  | mem_mul_mem x hx y hy =>
    rw [map_mul, h hP a x hx, h hN b y hy, smul_mul_smul_comm, zpow_sub₀ hr, zpow_natCast,
      zpow_natCast, inv_pow, div_eq_mul_inv]
  | add x _ y _ hx hy => rw [map_add, hx, hy, smul_add]

/-- Eigenspaces of an isometry that preserves `L` have disjoint images in the Fock module of `L`. -/
theorem disjoint_map_mkQ (S : Q →qᵢ Q) (hS : ∀ x ∈ L, S x ∈ L) {a b : k} (hab : a ≠ b)
    {A B : Submodule k (CliffordAlgebra Q)} (hA : ∀ c ∈ A, CliffordAlgebra.map S c = a • c)
    (hB : ∀ c ∈ B, CliffordAlgebra.map S c = b • c) :
    let J := Submodule.span (CliffordAlgebra Q) (ι Q '' L)
    Disjoint (A.map (J.mkQ.restrictScalars k)) (B.map (J.mkQ.restrictScalars k)) := by
  intro J
  have hJ {c : CliffordAlgebra Q} (hc : c ∈ J) : CliffordAlgebra.map S c ∈ J := by
    induction hc using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, hl, rfl⟩ := hx
      rw [map_apply_ι]
      exact Submodule.subset_span (Set.mem_image_of_mem _ (hS l hl))
    | zero => rw [map_zero]; exact zero_mem J
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul c x _ hx => rw [smul_eq_mul, map_mul]; exact J.smul_mem _ hx
  rw [Submodule.disjoint_def]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  have h1 : x - y ∈ J := (Submodule.Quotient.eq J).1 hxy.symm
  have h2 := hJ h1
  rw [map_sub, hA x hx, hB y hy] at h2
  have h3 := sub_mem ((J.restrictScalars k).smul_mem b h1) h2
  rw [show b • (x - y) - (a • x - b • y) = (b - a) • x by module] at h3
  refine (Submodule.Quotient.mk_eq_zero J).2 ?_
  have h4 := (J.restrictScalars k).smul_mem (b - a)⁻¹ h3
  rwa [inv_smul_smul₀ (sub_ne_zero.2 hab.symm)] at h4

variable {g : Type v} [AddCommGroup g] [Module k g] [TopologicalSpace g]

/-- For two lattices `L` and `L'` of `g` the subspaces `L ⊕ L^⊥` and `L' ⊕ L'^⊥` are
commensurable. -/
theorem finiteDimensional_quotient_prod {D : Type*} [AddCommGroup D] [Module k D]
    (e : D →ₗ[k] Module.Dual k g) {L L' : Submodule k g} (hL : L.IsTateLattice)
    (hL' : L'.IsTateLattice) {A A' : Submodule k (g × D)}
    (hA : ∀ x, x ∈ A ↔ x.1 ∈ L ∧ e x.2 ∈ L.dualAnnihilator)
    (hA' : ∀ x, x ∈ A' ↔ x.1 ∈ L' ∧ e x.2 ∈ L'.dualAnnihilator) :
    FiniteDimensional k (A' ⧸ A.comap A'.subtype) := by
  have := finiteDimensional_quotient hL'.2 hL.1
  obtain ⟨S, hS⟩ := hL.2 L' hL'.1
  let f : A' →ₗ[k] L' ⧸ L.comap L'.subtype := Submodule.mkQ _ ∘ₗ
    ((LinearMap.fst k g D).comp A'.subtype).codRestrict L' fun x => ((hA' x).1 x.2).1
  let h : A' →ₗ[k] S → k := LinearMap.pi fun s =>
    (Module.Dual.eval k g s).comp (e.comp ((LinearMap.snd k g D).comp A'.subtype))
  refine Submodule.CoFG.of_le (fun x hx => (hA x).2 ⟨?_, ?_⟩)
    ((Submodule.CoFG.ker f).inf (Submodule.CoFG.ker h))
  · exact (Submodule.Quotient.mk_eq_zero (L.comap L'.subtype)).1 hx.1
  · refine (Submodule.mem_dualAnnihilator _).2 fun l hl => ?_
    have h1 : L' ⊔ Submodule.span k S ≤ LinearMap.ker (e x.1.2) :=
      sup_le (fun y hy => (Submodule.mem_dualAnnihilator _).1 ((hA' x).1 x.2).2 y hy)
        (Submodule.span_le.2 fun s hs => congrFun hx.2 ⟨s, hs⟩)
    exact h1 (hS hl)

variable [IsTopologicalAddGroup g]

/-- The pairing of two vectors of `g ⊕ g^*`. -/
theorem polar_hyperbolicForm (x y : g × Module.topDual k g) :
    polar (Module.topDual.hyperbolicForm k g) x y = x.2.1 y.1 + y.2.1 x.1 := by
  change (x.2.1 + y.2.1) (x.1 + y.1) - x.2.1 x.1 - y.2.1 y.1 = _
  simp only [LinearMap.add_apply, map_add]
  ring

/-- For an open subspace `L ⊆ g` the subspace `L ⊕ L^⊥` of `g ⊕ g^*` is Lagrangian. -/
theorem isLagrangian_prod_topDualAnnihilator {L : Submodule k g} (hL : IsOpen (L : Set g)) :
    QuadraticForm.IsLagrangian (V := g × Module.topDual k g) (Module.topDual.hyperbolicForm k g)
      (L.prod L.topDualAnnihilator) := by
  have h0 {x : g} (hx : x ∈ L) {φ : Module.topDual k g} (hφ : φ ∈ L.topDualAnnihilator) :
      φ.1 x = 0 := (Submodule.mem_dualAnnihilator φ.1).1 hφ x hx
  refine ⟨fun x hx => h0 hx.1 hx.2, le_antisymm (fun x hx => ?_) fun x hx => ?_⟩
  · refine ⟨?_, (Submodule.mem_dualAnnihilator x.2.1).2 fun l hl => ?_⟩
    · by_contra h
      obtain ⟨f, hf, hLf⟩ := Submodule.exists_le_ker_of_notMem h
      have h1 := LinearMap.BilinForm.mem_orthogonal_iff.1 hx
        (0, ⟨f, Submodule.isOpen_mono hLf hL⟩) ⟨zero_mem L, (Submodule.mem_dualAnnihilator f).2 hLf⟩
      have h2 : f x.1 + x.2.1 0 = 0 := (polar_hyperbolicForm _ x).symm.trans h1
      exact hf (by rwa [map_zero, add_zero] at h2)
    · have h1 := LinearMap.BilinForm.mem_orthogonal_iff.1 hx (l, 0) ⟨hl, zero_mem _⟩
      have h2 : (0 : Module.Dual k g) x.1 + x.2.1 l = 0 := (polar_hyperbolicForm _ x).symm.trans h1
      rwa [LinearMap.zero_apply, zero_add] at h2
  · refine LinearMap.BilinForm.mem_orthogonal_iff.2 fun y hy => ?_
    refine (polar_hyperbolicForm y x).trans ?_
    rw [h0 hx.1 hy.2, h0 hy.1 hx.2, add_zero]

/-- The subspace of `g^*` orthogonal to a bounded subspace of `g` is open. -/
theorem isOpen_topDualAnnihilator {P : Submodule k g} (hP : P.IsBounded) :
    IsOpen (P.topDualAnnihilator : Set (Module.topDual k g)) := by
  refine TopologicalSpace.isOpen_generateFrom_of_mem ⟨P.topDualAnnihilator, fun U hU => ?_, 0,
    Set.ext fun x => iff_of_eq (congrArg (· ∈ P.topDualAnnihilator) (sub_zero x).symm)⟩
  obtain ⟨S, hS⟩ := hP U hU
  refine ⟨S, fun f hf hf' => (Submodule.mem_dualAnnihilator f.1).2 fun x hx => ?_⟩
  exact sup_le hf (Submodule.span_le.2 fun s hs => hf' s hs) (hS hx)

/-- A vector of `g ⊕ g^*` is orthogonal to an open subspace. -/
theorem isOpen_setOf_polar_eq_zero (v : g × Module.topDual k g) : IsOpen {x |
    polar (M := g × Module.topDual k g) (Module.topDual.hyperbolicForm k g) v x = 0} := by
  have hv : (Submodule.span k {v.1}).IsBounded := fun U _ => ⟨{v.1}, by simp⟩
  have h : IsOpen ((LinearMap.ker v.2.1).prod (Submodule.span k {v.1}).topDualAnnihilator :
      Set (g × Module.topDual k g)) := by
    rw [Submodule.prod_coe]
    exact v.2.2.prod (isOpen_topDualAnnihilator hv)
  refine Submodule.isOpen_mono (R := k) (M := g × Module.topDual k g)
    (P := LinearMap.ker
      (polarBilin (M := g × Module.topDual k g) (Module.topDual.hyperbolicForm k g) v))
    (fun x hx => ?_) h
  have h1 : v.2.1 x.1 = 0 := hx.1
  have h2 : x.2.1 v.1 = 0 :=
    (Submodule.mem_dualAnnihilator x.2.1).1 hx.2 _ (Submodule.mem_span_singleton_self _)
  exact (polar_hyperbolicForm v x).trans (by rw [h1, h2, add_zero])

/-- **The spin representation of a Tate space is irreducible and discrete.** -/
theorem isFermionicFockSpace_spinModule (L : {L : Submodule k g // L.IsTateLattice}) :
    IsFermionicFockSpace k g (SpinModule k L) :=
  ⟨isSimpleModule_fockModule (isLagrangian_prod_topDualAnnihilator L.2.1), fun c =>
    isOpen_setOf_ι_smul_eq_zero (V := g × Module.topDual k g)
      (by rw [Submodule.prod_coe]; exact L.2.1.prod (isOpen_topDualAnnihilator L.2.2))
      isOpen_setOf_polar_eq_zero c⟩

/-- **The spin representation does not depend on the lattice.** -/
theorem exists_spinModule_equiv (L L' : {L : Submodule k g // L.IsTateLattice}) :
    ∃ φ : SpinModule k L ≃ₗ[k] SpinModule k L', ∀ (x : g × Module.topDual k g) (c : SpinModule k L),
      φ (ι (M := g × Module.topDual k g) (Module.topDual.hyperbolicForm k g) x • c) =
        ι (M := g × Module.topDual k g) (Module.topDual.hyperbolicForm k g) x • φ c := by
  have h1 := isLagrangian_prod_topDualAnnihilator L.2.1
  have h2 := isLagrangian_prod_topDualAnnihilator L'.2.1
  have h3 := finiteDimensional_quotient_prod (D := Module.topDual k g) (Module.topDual k g).subtype
    L.2 L'.2 (A := L.1.prod L.1.topDualAnnihilator) (A' := L'.1.prod L'.1.topDualAnnihilator)
    (fun _ => Iff.rfl) fun _ => Iff.rfl
  exact exists_fockEquiv_refl (V := g × Module.topDual k g) h1 h2 h3

/-- The isometry `(x, φ) ↦ (r⁻¹ x, r φ)` of `g ⊕ g^*`. -/
def scaling (r : k) (hr : r ≠ 0) :
    QuadraticMap.Isometry (M₁ := g × Module.topDual k g) (M₂ := g × Module.topDual k g)
      (Module.topDual.hyperbolicForm k g) (Module.topDual.hyperbolicForm k g) where
  toLinearMap := (r⁻¹ • LinearMap.id).prodMap (r • LinearMap.id)
  map_app' x := by
    change (r • x.2.1) (r⁻¹ • x.1) = x.2.1 x.1
    rw [LinearMap.smul_apply, map_smul, smul_inv_smul₀ hr]

/-- On the part of charge `n` of the Clifford algebra the scaling by `r` is `r^n`. -/
theorem map_scaling_of_mem_dualProdCharge {r : k} (hr : r ≠ 0) {n : ℤ} :
    ∀ c ∈ dualProdCharge k g n, CliffordAlgebra.map (M₁ := g × Module.topDual k g)
      (M₂ := g × Module.topDual k g) (scaling r hr) c = r ^ n • c := by
  let E := LinearMap.eqLocus (CliffordAlgebra.map (M₁ := g × Module.topDual k g)
    (M₂ := g × Module.topDual k g) (scaling r hr)).toLinearMap (r ^ n • LinearMap.id)
  refine (iSup_le fun a => iSup_le fun b => iSup_le fun h c hc => ?_ : dualProdCharge k g n ≤ E)
  subst h
  refine LinearMap.mem_eqLocus.2 (map_eq_zpow_smul (CliffordAlgebra.map
    (M₁ := g × Module.topDual k g) (M₂ := g × Module.topDual k g) (scaling r hr)) hr ?_ ?_ a b hc)
  · rintro _ ⟨φ, rfl⟩
    have h1 : scaling (g := g) r hr (0, φ) = r • (0, φ) :=
      Prod.ext ((smul_zero r⁻¹).trans (smul_zero r).symm) rfl
    exact (map_apply_ι _ _).trans ((congrArg _ h1).trans (map_smul (ι _) r _))
  · rintro _ ⟨x, rfl⟩
    have h1 : scaling (g := g) r hr (x, 0) = r⁻¹ • (x, 0) :=
      Prod.ext rfl ((smul_zero r).trans (smul_zero r⁻¹).symm)
    exact (map_apply_ι _ _).trans ((congrArg _ h1).trans (map_smul (ι _) r⁻¹ _))

/-- Distinct charges of the spin representation have only `0` in common. -/
theorem disjoint_spinModuleCharge [CharZero k] (L : {L : Submodule k g // L.IsTateLattice})
    {m n : ℤ} (h : m ≠ n) : Disjoint (spinModuleCharge k L m) (spinModuleCharge k L n) := by
  have h2 : (2 : k) ≠ 0 := two_ne_zero
  have h3 : ∀ x ∈ L.1.prod L.1.topDualAnnihilator,
      scaling 2 h2 x ∈ L.1.prod L.1.topDualAnnihilator := fun x hx =>
    ⟨L.1.smul_mem _ hx.1, L.1.topDualAnnihilator.smul_mem _ hx.2⟩
  have h4 : (2 : k) ^ m ≠ 2 ^ n :=
    fun h0 => (zpow_right_injective₀ (a := (2 : ℚ)) two_pos (by norm_num)).ne h
      (Rat.cast_injective (α := k) (by push_cast; exact h0))
  have hm := map_scaling_of_mem_dualProdCharge (g := g) h2 (n := m)
  have hn := map_scaling_of_mem_dualProdCharge (g := g) h2 (n := n)
  refine disjoint_map_mkQ (V := g × Module.topDual k g) (A := dualProdCharge k g m)
    (B := dualProdCharge k g n) (scaling 2 h2) h3 h4 ?_ ?_
  · intro c hc
    exact hm c hc
  · intro c hc
    exact hn c hc

end ComplementaryLemmas
