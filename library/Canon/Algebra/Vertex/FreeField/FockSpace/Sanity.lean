import Canon.Algebra.Vertex.FreeField.FockSpace
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Tactic.NoncommRing

open VertexOperator MvPolynomial

noncomputable section

namespace FreeFermion

variable (R : Type*) [CommRing R] (ι : Type*)

/-- The anticommutator `[ψ_{a,n}, ψ*_{b,m}]_+ = δ_{a,b} δ_{n,-m}`.
Catalogue: rt-def-clifford-algebra-2. -/
theorem psi_mul_psiStar_add [DecidableEq ι] (a b : ι) (n m : ℤ) :
    psi R ι a n * psiStar R ι b m + psiStar R ι b m * psi R ι a n =
      algebraMap R _ (if a = b ∧ n = -m then 1 else 0) := by
  rw [psi, psiStar, CliffordAlgebra.ι_mul_ι_add_swap]
  congr 1
  simp only [quadraticForm, LinearMap.BilinMap.polar_toQuadraticMap]
  show residuePairing R ι (Finsupp.single (a, n) 1) (Finsupp.single (b, m) 1) +
    residuePairing R ι 0 0 = _
  rw [map_zero, add_zero, residuePairing, Finsupp.linearCombination_single,
    LinearMap.smul_apply, one_smul, Finsupp.lapply_apply, Finsupp.single_apply]
  by_cases h : a = b ∧ n = -m
  · rw [if_pos h, if_pos (show (b, m) = (a, -n) by rw [h.1, h.2, neg_neg])]
  · rw [if_neg h, if_neg]
    intro e
    exact h ⟨(congrArg Prod.fst e).symm, by have : m = -n := congrArg Prod.snd e; omega⟩

/-- The `ψ` anticommute among themselves: `[ψ_{a,n}, ψ_{b,m}]_+ = 0`.
Catalogue: rt-def-clifford-algebra-2. -/
theorem psi_mul_psi_add (a b : ι) (n m : ℤ) :
    psi R ι a n * psi R ι b m + psi R ι b m * psi R ι a n = 0 := by
  rw [psi, psi, CliffordAlgebra.ι_mul_ι_add_swap]
  have : QuadraticMap.polar (quadraticForm R ι) (Finsupp.single (a, n) 1, 0)
      (Finsupp.single (b, m) 1, 0) = 0 := by
    simp [quadraticForm, LinearMap.BilinMap.polar_toQuadraticMap]
  rw [this, map_zero]

/-- The `ψ*` anticommute among themselves: `[ψ*_{a,n}, ψ*_{b,m}]_+ = 0`.
Catalogue: rt-def-clifford-algebra-2. -/
theorem psiStar_mul_psiStar_add (a b : ι) (n m : ℤ) :
    psiStar R ι a n * psiStar R ι b m + psiStar R ι b m * psiStar R ι a n = 0 := by
  rw [psiStar, psiStar, CliffordAlgebra.ι_mul_ι_add_swap]
  have : QuadraticMap.polar (quadraticForm R ι) (0, Finsupp.single (a, n) 1)
      (0, Finsupp.single (b, m) 1) = 0 := by
    simp [quadraticForm, LinearMap.BilinMap.polar_toQuadraticMap]
  rw [this, map_zero]

/-- The part of the residue pairing over modes `n ≤ 0` of the first argument. -/
private def pairingLe : (ι × ℤ →₀ R) →ₗ[R] (ι × ℤ →₀ R) →ₗ[R] R :=
  Finsupp.linearCombination R fun p => if p.2 ≤ 0 then Finsupp.lapply (p.1, -p.2) else 0

/-- The part of the residue pairing over modes `n > 0` of the first argument. -/
private def pairingGt : (ι × ℤ →₀ R) →ₗ[R] (ι × ℤ →₀ R) →ₗ[R] R :=
  Finsupp.linearCombination R fun p => if 0 < p.2 then Finsupp.lapply (p.1, -p.2) else 0

private lemma residuePairing_eq (x y : ι × ℤ →₀ R) :
    residuePairing R ι x y = pairingLe R ι x y + pairingGt R ι x y := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']; ring
  | single p c =>
    simp only [residuePairing, pairingLe, pairingGt, Finsupp.linearCombination_single,
      LinearMap.smul_apply]
    split_ifs <;> first | omega | simp

private lemma pairingGt_single (x : ι × ℤ →₀ R) (a : ι) {m : ℤ} (hm : 0 ≤ m) :
    pairingGt R ι x (Finsupp.single (a, m) 1) = 0 := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' => rw [map_add, LinearMap.add_apply, hx, hx', add_zero]
  | single p c =>
    simp only [pairingGt, Finsupp.linearCombination_single, LinearMap.smul_apply]
    split_ifs with h
    · rw [Finsupp.lapply_apply, Finsupp.single_apply, if_neg, smul_zero]
      intro e
      have : m = -p.2 := congrArg Prod.snd e
      omega
    · simp

/-- A bilinear form with `B(v, v) = -Q(v)` and `B(u, -) = 0` for the annihilators `u`. -/
private def formB : LinearMap.BilinForm R ((ι × ℤ →₀ R) × (ι × ℤ →₀ R)) :=
  -(((pairingLe R ι).compl₂ (LinearMap.snd R _ _)).comp (LinearMap.fst R _ _) +
    (((pairingGt R ι).compl₂ (LinearMap.snd R _ _)).comp (LinearMap.fst R _ _)).flip)

private lemma formB_toQuadraticMap :
    LinearMap.BilinMap.toQuadraticMap (formB R ι) = 0 - quadraticForm R ι := by
  ext v
  simp only [formB, quadraticForm, LinearMap.BilinMap.toQuadraticMap_apply,
    sub_apply, zero_apply, LinearMap.neg_apply, LinearMap.add_apply,
    LinearMap.flip_apply, LinearMap.comp_apply, LinearMap.compl₂_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, residuePairing_eq]
  ring

/-- The annihilation vectors: `ψ_{a,n}` (`n > 0`) and `ψ*_{a,m}` (`m ≥ 0`) in `M`. -/
private def annVec : Set ((ι × ℤ →₀ R) × (ι × ℤ →₀ R)) :=
  {u | ∃ a n, 0 < n ∧ u = (Finsupp.single (a, n) 1, 0)} ∪
    {u | ∃ a m, 0 ≤ m ∧ u = (0, Finsupp.single (a, m) 1)}

private lemma formB_annVec {u} (hu : u ∈ annVec R ι) : formB R ι u = 0 := by
  rcases hu with ⟨a, n, hn, rfl⟩ | ⟨a, m, hm, rfl⟩
  · refine LinearMap.ext fun w => ?_
    simp [formB, pairingLe, Finsupp.linearCombination_single, not_le.mpr hn]
  · refine LinearMap.ext fun w => ?_
    simp [formB, pairingGt_single R ι _ a hm]

private lemma changeForm_annVec {u} (hu : u ∈ annVec R ι) (y : Clifford R ι) :
    CliffordAlgebra.changeForm (formB_toQuadraticMap R ι) (CliffordAlgebra.ι _ u * y) =
      CliffordAlgebra.ι _ u * CliffordAlgebra.changeForm (formB_toQuadraticMap R ι) y := by
  rw [CliffordAlgebra.changeForm_ι_mul, formB_annVec R ι hu, map_zero, LinearMap.zero_apply,
    sub_zero]

/-- The functional `x ↦ φ(e(x^t))`, `e : Cl(Q) ≃ ⋀M` the `changeForm` isomorphism. -/
private def vac (φ : ExteriorAlgebra R ((ι × ℤ →₀ R) × (ι × ℤ →₀ R)) →ₗ[R] R) :
    Clifford R ι →ₗ[R] R :=
  φ ∘ₗ CliffordAlgebra.changeForm (formB_toQuadraticMap R ι) ∘ₗ CliffordAlgebra.reverse

private lemma vac_mul_eq_zero (φ : ExteriorAlgebra R ((ι × ℤ →₀ R) × (ι × ℤ →₀ R)) →ₗ[R] R)
    (hφ : ∀ u ∈ annVec R ι, ∀ w, φ (ExteriorAlgebra.ι R u * w) = 0) {z : Clifford R ι}
    (hz : z ∈ Submodule.span (Clifford R ι) (vacuumAnnihilators R ι)) (c : Clifford R ι) :
    vac R ι φ (c * z) = 0 := by
  induction hz using Submodule.span_induction generalizing c with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ : ∃ u ∈ annVec R ι, x = CliffordAlgebra.ι _ u := by
      rcases hx with ⟨a, n, hn, rfl⟩ | ⟨a, n, hn, rfl⟩
      exacts [⟨(Finsupp.single (a, n) 1, 0), Or.inl ⟨a, n, hn, rfl⟩, rfl⟩,
        ⟨(0, Finsupp.single (a, n) 1), Or.inr ⟨a, n, hn, rfl⟩, rfl⟩]
    simp only [vac, LinearMap.comp_apply, CliffordAlgebra.reverse.map_mul,
      CliffordAlgebra.reverse_ι]
    rw [changeForm_annVec R ι hu]
    exact hφ u hu _
  | zero => rw [mul_zero, map_zero]
  | add x y _ _ hx hy => rw [mul_add, map_add, hx, hy, add_zero]
  | smul r x _ hx => rw [smul_eq_mul, ← mul_assoc]; exact hx _

private lemma mk_smul_vacuum (x : Clifford R ι) :
    x • FockSpace.vacuum R ι = Submodule.Quotient.mk x := by
  rw [FockSpace.vacuum, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]

/-- The vacuum of `⋀g` is nonzero: the annihilation conditions are consistent.
Catalogue: rt-def-fermionic-fock-space-2. -/
theorem FockSpace.vacuum_ne_zero [Nontrivial R] : FockSpace.vacuum R ι ≠ 0 := by
  intro h
  rw [FockSpace.vacuum, Submodule.Quotient.mk_eq_zero] at h
  have hφ : ∀ u ∈ annVec R ι, ∀ w,
      ExteriorAlgebra.algebraMapInv.toLinearMap (ExteriorAlgebra.ι R u * w) = 0 := by
    intro u _ w
    simp [ExteriorAlgebra.algebraMapInv]
  have h0 := vac_mul_eq_zero R ι _ hφ h 1
  simp [vac, CliffordAlgebra.changeForm_one] at h0

/-- `ψ_{a,0}` is a creation operator: `ψ_{a,0}|0⟩ ≠ 0`.
Catalogue: rt-def-fermionic-fock-space-2. -/
theorem psi_zero_smul_vacuum_ne_zero [Nontrivial R] (a : ι) :
    psi R ι a 0 • FockSpace.vacuum R ι ≠ 0 := by
  classical
  intro h
  rw [mk_smul_vacuum, Submodule.Quotient.mk_eq_zero] at h
  let d : Module.Dual R ((ι × ℤ →₀ R) × (ι × ℤ →₀ R)) :=
    Finsupp.lapply (a, 0) ∘ₗ LinearMap.fst R _ _
  have hφ : ∀ u ∈ annVec R ι, ∀ w, (ExteriorAlgebra.algebraMapInv.toLinearMap ∘ₗ
      CliffordAlgebra.contractLeft (Q := 0) d) (ExteriorAlgebra.ι R u * w) = 0 := by
    intro u hu w
    have hdu : d u = 0 := by
      rcases hu with ⟨b, n, hn, rfl⟩ | ⟨b, m, hm, rfl⟩
      · simp [d, hn.ne']
      · simp [d]
    simp [CliffordAlgebra.contractLeft_ι_mul, hdu, ExteriorAlgebra.algebraMapInv]
  have h0 := vac_mul_eq_zero R ι _ hφ h 1
  simp [vac, psi, d, CliffordAlgebra.contractLeft_ι] at h0

/-- `ψ*_{a,0}` annihilates the vacuum: `ψ*_{a,0}|0⟩ = 0`.
Catalogue: rt-def-fermionic-fock-space-2. -/
theorem psiStar_zero_smul_vacuum (a : ι) : psiStar R ι a 0 • FockSpace.vacuum R ι = 0 := by
  rw [mk_smul_vacuum, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (Or.inr ⟨a, 0, le_rfl, rfl⟩)

/-- The generators `ψ_{a,n}`, `ψ*_{a,-n}` of the mode pairs `(a, n) ∈ K`. -/
private def pairGens (K : Finset (ι × ℤ)) : Set (Clifford R ι) :=
  {x | ∃ k ∈ K, x = psi R ι k.1 k.2 ∨ x = psiStar R ι k.1 (-k.2)}

private lemma pairGens_mono {K K' : Finset (ι × ℤ)} (h : K ⊆ K') :
    pairGens R ι K ⊆ pairGens R ι K' := fun _ ⟨k, hk, hx⟩ => ⟨k, h hk, hx⟩

private lemma pairGens_insert [DecidableEq ι] (k : ι × ℤ) (K : Finset (ι × ℤ)) :
    pairGens R ι (insert k K) =
      insert (psi R ι k.1 k.2) (insert (psiStar R ι k.1 (-k.2)) (pairGens R ι K)) := by
  ext x
  simp only [pairGens, Finset.mem_insert, Set.mem_insert_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨j, rfl | hj, h | h⟩
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr ⟨j, hj, Or.inl h⟩),
      Or.inr (Or.inr ⟨j, hj, Or.inr h⟩)]
  · rintro (h | h | ⟨j, hj, h⟩)
    exacts [⟨k, Or.inl rfl, Or.inl h⟩, ⟨k, Or.inl rfl, Or.inr h⟩, ⟨j, Or.inr hj, h⟩]

private lemma exists_mem_adjoin (y : Clifford R ι) :
    ∃ K : Finset (ι × ℤ), y ∈ Algebra.adjoin R (pairGens R ι K) := by
  classical
  have mono : ∀ {K K' : Finset (ι × ℤ)} {y}, K ⊆ K' → y ∈ Algebra.adjoin R (pairGens R ι K) →
      y ∈ Algebra.adjoin R (pairGens R ι K') := fun h hy => Algebra.adjoin_mono
    (pairGens_mono R ι h) hy
  induction y using CliffordAlgebra.induction with
  | algebraMap r => exact ⟨∅, Subalgebra.algebraMap_mem _ r⟩
  | mul x y hx hy =>
    obtain ⟨K, hK⟩ := hx; obtain ⟨K', hK'⟩ := hy
    exact ⟨K ∪ K', Subalgebra.mul_mem _ (mono Finset.subset_union_left hK)
      (mono Finset.subset_union_right hK')⟩
  | add x y hx hy =>
    obtain ⟨K, hK⟩ := hx; obtain ⟨K', hK'⟩ := hy
    exact ⟨K ∪ K', Subalgebra.add_mem _ (mono Finset.subset_union_left hK)
      (mono Finset.subset_union_right hK')⟩
  | ι m =>
    obtain ⟨x, z⟩ := m
    have hx : ∃ K, CliffordAlgebra.ι (quadraticForm R ι) (x, 0) ∈
        Algebra.adjoin R (pairGens R ι K) := by
      induction x using Finsupp.induction_linear with
      | zero => exact ⟨∅, by rw [Prod.mk_zero_zero, map_zero]; exact Subalgebra.zero_mem _⟩
      | add f g hf hg =>
        obtain ⟨K, hK⟩ := hf; obtain ⟨K', hK'⟩ := hg
        refine ⟨K ∪ K', ?_⟩
        rw [show ((f + g, 0) : (ι × ℤ →₀ R) × (ι × ℤ →₀ R)) = (f, 0) + (g, 0) by simp, map_add]
        exact Subalgebra.add_mem _ (mono Finset.subset_union_left hK)
          (mono Finset.subset_union_right hK')
      | single p r =>
        refine ⟨{p}, ?_⟩
        rw [show ((Finsupp.single p r, 0) : (ι × ℤ →₀ R) × (ι × ℤ →₀ R)) =
          r • (Finsupp.single p 1, 0) by simp, map_smul]
        exact Subalgebra.smul_mem _ (Algebra.subset_adjoin
          (show psi R ι p.1 p.2 ∈ pairGens R ι {p} from
            ⟨p, Finset.mem_singleton_self p, Or.inl rfl⟩)) r
    have hz : ∃ K, CliffordAlgebra.ι (quadraticForm R ι) (0, z) ∈
        Algebra.adjoin R (pairGens R ι K) := by
      induction z using Finsupp.induction_linear with
      | zero => exact ⟨∅, by rw [Prod.mk_zero_zero, map_zero]; exact Subalgebra.zero_mem _⟩
      | add f g hf hg =>
        obtain ⟨K, hK⟩ := hf; obtain ⟨K', hK'⟩ := hg
        refine ⟨K ∪ K', ?_⟩
        rw [show ((0, f + g) : (ι × ℤ →₀ R) × (ι × ℤ →₀ R)) = (0, f) + (0, g) by simp, map_add]
        exact Subalgebra.add_mem _ (mono Finset.subset_union_left hK)
          (mono Finset.subset_union_right hK')
      | single p r =>
        refine ⟨{(p.1, -p.2)}, ?_⟩
        rw [show ((0, Finsupp.single p r) : (ι × ℤ →₀ R) × (ι × ℤ →₀ R)) =
          r • (0, Finsupp.single p 1) by simp, map_smul]
        exact Subalgebra.smul_mem _ (Algebra.subset_adjoin
          (show psiStar R ι p.1 p.2 ∈ pairGens R ι {(p.1, -p.2)} from
            ⟨(p.1, -p.2), Finset.mem_singleton_self _, Or.inr (by rw [neg_neg])⟩)) r
    obtain ⟨K, hK⟩ := hx; obtain ⟨K', hK'⟩ := hz
    refine ⟨K ∪ K', ?_⟩
    rw [show ((x, z) : (ι × ℤ →₀ R) × (ι × ℤ →₀ R)) = (x, 0) + (0, z) by simp, map_add]
    exact Subalgebra.add_mem _ (mono Finset.subset_union_left hK)
      (mono Finset.subset_union_right hK')

private lemma psi_mul_self (a : ι) (n : ℤ) : psi R ι a n * psi R ι a n = 0 := by
  rw [psi, CliffordAlgebra.ι_sq_scalar,
    show quadraticForm R ι (Finsupp.single (a, n) 1, 0) = 0 by simp [quadraticForm], map_zero]

private lemma psiStar_mul_self (a : ι) (n : ℤ) : psiStar R ι a n * psiStar R ι a n = 0 := by
  rw [psiStar, CliffordAlgebra.ι_sq_scalar,
    show quadraticForm R ι (0, Finsupp.single (a, n) 1) = 0 by simp [quadraticForm], map_zero]

/-- Generators of other mode pairs anticommute with `ψ_{k}`, `ψ*_{-k}`. -/
private lemma pairGens_anticomm [DecidableEq ι] {K : Finset (ι × ℤ)} {k : ι × ℤ} (hk : k ∉ K)
    {g : Clifford R ι} (hg : g ∈ pairGens R ι K) :
    CliffordAlgebra.involute g = -g ∧ g * psi R ι k.1 k.2 = -(psi R ι k.1 k.2 * g) ∧
      g * psiStar R ι k.1 (-k.2) = -(psiStar R ι k.1 (-k.2) * g) := by
  obtain ⟨j, hj, rfl | rfl⟩ := hg
  · have hne : ¬(j.1 = k.1 ∧ j.2 = -(-k.2)) := fun h =>
      hk (by rw [neg_neg] at h; exact (Prod.ext h.1 h.2) ▸ hj)
    refine ⟨by simp [psi], eq_neg_iff_add_eq_zero.mpr (psi_mul_psi_add R ι _ _ _ _), ?_⟩
    have := psi_mul_psiStar_add R ι j.1 k.1 j.2 (-k.2)
    rw [if_neg hne, map_zero] at this
    exact eq_neg_iff_add_eq_zero.mpr this
  · have hne : ¬(k.1 = j.1 ∧ k.2 = -(-j.2)) := fun h =>
      hk (by rw [neg_neg] at h; exact (Prod.ext h.1.symm h.2.symm) ▸ hj)
    have := psi_mul_psiStar_add R ι k.1 j.1 k.2 (-j.2)
    rw [if_neg hne, map_zero, add_comm] at this
    exact ⟨by simp [psiStar], eq_neg_iff_add_eq_zero.mpr this,
      eq_neg_iff_add_eq_zero.mpr (psiStar_mul_psiStar_add R ι _ _ _ _)⟩

/-- The left ideal `Cl · {annihilators}`. -/
private abbrev annIdeal : Submodule (Clifford R ι) (Clifford R ι) :=
  Submodule.span (Clifford R ι) (vacuumAnnihilators R ι)

private lemma mul_eq_involute_mul {s : Set (Clifford R ι)} {d : Clifford R ι}
    (hs : ∀ g ∈ s, CliffordAlgebra.involute g = -g ∧ g * d = -(d * g)) {a : Clifford R ι}
    (ha : a ∈ Algebra.adjoin R s) : d * a = CliffordAlgebra.involute a * d := by
  induction ha using Algebra.adjoin_induction with
  | mem g hg => rw [(hs g hg).1, neg_mul, (hs g hg).2, neg_neg]
  | algebraMap r => rw [AlgHom.commutes, Algebra.commutes]
  | add x y _ _ hx hy => rw [mul_add, hx, hy, map_add, add_mul]
  | mul x y _ _ hx hy => rw [← mul_assoc, hx, mul_assoc, hy, ← mul_assoc, map_mul]

/-- A pair `c` (creator), `d` (annihilator) with `c² = 0`, `cd + dc = 1`, anticommuting with the
generators `s` of the other pairs: `d (a + c b) ≡ b` modulo the annihilator ideal. -/
private lemma pair_d_mul {s : Set (Clifford R ι)} {c d : Clifford R ι}
    (hs : ∀ g ∈ s, CliffordAlgebra.involute g = -g ∧ g * c = -(c * g) ∧ g * d = -(d * g))
    (hcd : c * d + d * c = 1) (hd : d ∈ annIdeal R ι) {a b : Clifford R ι}
    (ha : a ∈ Algebra.adjoin R s) (hb : b ∈ Algebra.adjoin R s) :
    d * (a + c * b) - b ∈ annIdeal R ι := by
  have hs' : ∀ g ∈ s, CliffordAlgebra.involute g = -g ∧ g * d = -(d * g) :=
    fun g hg => ⟨(hs g hg).1, (hs g hg).2.2⟩
  have hdc : d * c = 1 - c * d := by rw [← hcd]; abel
  have e : d * (a + c * b) - b =
      (CliffordAlgebra.involute a - c * CliffordAlgebra.involute b) * d :=
    calc d * (a + c * b) - b = d * a + d * c * b - b := by noncomm_ring
      _ = d * a + (1 - c * d) * b - b := by rw [hdc]
      _ = d * a - c * (d * b) := by noncomm_ring
      _ = _ := by rw [mul_eq_involute_mul R ι hs' ha, mul_eq_involute_mul R ι hs' hb]; noncomm_ring
  rw [e]
  exact Submodule.smul_mem _ _ hd

private lemma pair_step {s : Set (Clifford R ι)} {c d : Clifford R ι}
    (hs : ∀ g ∈ s, CliffordAlgebra.involute g = -g ∧ g * c = -(c * g) ∧ g * d = -(d * g))
    (hc : c * c = 0) (hcd : c * d + d * c = 1) (hd : d ∈ annIdeal R ι) {x : Clifford R ι}
    (hx : x ∈ Algebra.adjoin R (insert c (insert d s))) :
    ∀ a ∈ Algebra.adjoin R s, ∀ b ∈ Algebra.adjoin R s, ∃ a' ∈ Algebra.adjoin R s,
      ∃ b' ∈ Algebra.adjoin R s, x * (a + c * b) - (a' + c * b') ∈ annIdeal R ι := by
  induction hx using Algebra.adjoin_induction with
  | mem g hg =>
    intro a ha b hb
    rcases hg with rfl | rfl | hg
    · exact ⟨0, Subalgebra.zero_mem _, a, ha, by
        rw [show g * (a + g * b) - (0 + g * a) = g * g * b by noncomm_ring, hc, zero_mul]
        exact Submodule.zero_mem _⟩
    · exact ⟨b, hb, 0, Subalgebra.zero_mem _, by
        simpa using pair_d_mul R ι hs hcd hd ha hb⟩
    · refine ⟨g * a, Subalgebra.mul_mem _ (Algebra.subset_adjoin hg) ha, -(g * b),
        Subalgebra.neg_mem _ (Subalgebra.mul_mem _ (Algebra.subset_adjoin hg) hb), ?_⟩
      rw [show g * (a + c * b) - (g * a + c * -(g * b)) = (g * c + c * g) * b by noncomm_ring,
        (hs g hg).2.1, neg_add_cancel, zero_mul]
      exact Submodule.zero_mem _
  | algebraMap r =>
    intro a ha b hb
    refine ⟨r • a, Subalgebra.smul_mem _ ha r, r • b, Subalgebra.smul_mem _ hb r, ?_⟩
    rw [← Algebra.smul_def, smul_add, mul_smul_comm, sub_self]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    intro a ha b hb
    obtain ⟨a₁, ha₁, b₁, hb₁, h₁⟩ := hx a ha b hb
    obtain ⟨a₂, ha₂, b₂, hb₂, h₂⟩ := hy a ha b hb
    refine ⟨a₁ + a₂, Subalgebra.add_mem _ ha₁ ha₂, b₁ + b₂, Subalgebra.add_mem _ hb₁ hb₂, ?_⟩
    convert Submodule.add_mem _ h₁ h₂ using 1
    noncomm_ring
  | mul x y _ _ hx hy =>
    intro a ha b hb
    obtain ⟨a₁, ha₁, b₁, hb₁, h₁⟩ := hy a ha b hb
    obtain ⟨a₂, ha₂, b₂, hb₂, h₂⟩ := hx a₁ ha₁ b₁ hb₁
    refine ⟨a₂, ha₂, b₂, hb₂, ?_⟩
    convert Submodule.add_mem _ h₂ (Submodule.smul_mem _ x h₁) using 1
    rw [smul_eq_mul]
    noncomm_ring

private lemma exists_eq_smul_vacuum_of_mem [DecidableEq ι] (K : Finset (ι × ℤ)) :
    ∀ y ∈ Algebra.adjoin R (pairGens R ι K),
      (∀ x ∈ vacuumAnnihilators R ι, x • (Submodule.Quotient.mk y : FockSpace R ι) = 0) →
      ∃ r : R, (Submodule.Quotient.mk y : FockSpace R ι) = r • FockSpace.vacuum R ι := by
  induction K using Finset.induction_on with
  | empty =>
    intro y hy _
    have : pairGens R ι ∅ = ∅ := by ext; simp [pairGens]
    rw [this, Algebra.adjoin_empty, Algebra.mem_bot] at hy
    obtain ⟨r, rfl⟩ := hy
    exact ⟨r, by rw [← mk_smul_vacuum, Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]⟩
  | insert k K hk ih =>
    intro y hy hv
    obtain ⟨c, d, hins, hc, hcd, hdA, hs⟩ : ∃ c d : Clifford R ι,
        pairGens R ι (insert k K) = insert c (insert d (pairGens R ι K)) ∧ c * c = 0 ∧
        c * d + d * c = 1 ∧ d ∈ vacuumAnnihilators R ι ∧ ∀ g ∈ pairGens R ι K,
          CliffordAlgebra.involute g = -g ∧ g * c = -(c * g) ∧ g * d = -(d * g) := by
      have h1 := psi_mul_psiStar_add R ι k.1 k.1 k.2 (-k.2)
      rw [if_pos ⟨rfl, (neg_neg _).symm⟩, map_one] at h1
      by_cases hk0 : k.2 ≤ 0
      · exact ⟨_, _, pairGens_insert R ι k K, psi_mul_self R ι _ _, h1,
          Or.inr ⟨k.1, -k.2, by omega, rfl⟩, fun g hg => pairGens_anticomm R ι hk hg⟩
      · refine ⟨_, _, (pairGens_insert R ι k K).trans (Set.insert_comm _ _ _),
          psiStar_mul_self R ι _ _, by rw [add_comm]; exact h1,
          Or.inl ⟨k.1, k.2, by omega, rfl⟩, fun g hg => ?_⟩
        obtain ⟨h1, h2, h3⟩ := pairGens_anticomm R ι hk hg
        exact ⟨h1, h3, h2⟩
    have hd : d ∈ annIdeal R ι := Submodule.subset_span hdA
    rw [hins] at hy
    obtain ⟨a, ha, b, hb, hab⟩ := pair_step R ι hs hc hcd hd hy 1 (Subalgebra.one_mem _) 0
      (Subalgebra.zero_mem _)
    rw [mul_zero, add_zero, mul_one] at hab
    have hy' : (Submodule.Quotient.mk y : FockSpace R ι) = Submodule.Quotient.mk (a + c * b) :=
      (Submodule.Quotient.eq _).mpr hab
    have hb0 : (Submodule.Quotient.mk b : FockSpace R ι) = 0 := by
      have h := hv d hdA
      rw [hy', ← Submodule.Quotient.mk_smul, smul_eq_mul] at h
      have h2 := (Submodule.Quotient.mk_eq_zero _).mpr (pair_d_mul R ι hs hcd hd ha hb)
      rwa [Submodule.Quotient.mk_sub, h, zero_sub, neg_eq_zero] at h2
    have hya : (Submodule.Quotient.mk y : FockSpace R ι) = Submodule.Quotient.mk a := by
      rw [hy', Submodule.Quotient.mk_add, ← smul_eq_mul, Submodule.Quotient.mk_smul, hb0,
        smul_zero, add_zero]
    rw [hya] at hv ⊢
    exact ih a ha hv

/-- Test (interface form): every vector of `⋀g` killed by all the annihilators `ψ_{a,n}`
(`n > 0`) and `ψ*_{a,n}` (`n ≥ 0`) is a scalar multiple of `|0⟩`, over any commutative ring.
Catalogue: rt-def-fermionic-fock-space-2. -/
theorem FockSpace.exists_eq_smul_vacuum (v : FockSpace R ι)
    (hv : ∀ x ∈ vacuumAnnihilators R ι, x • v = 0) : ∃ r : R, v = r • FockSpace.vacuum R ι := by
  classical
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  obtain ⟨K, hK⟩ := exists_mem_adjoin R ι y
  exact exists_eq_smul_vacuum_of_mem R ι K y hK hv

end FreeFermion

namespace BetaGamma

variable (R : Type*) [CommRing R] (ι : Type*)

/-- The canonical commutator `a_{α,n} a*_{α,-n} - a*_{α,-n} a_{α,n} = 1` in `A_g`.
Catalogue: rt-con-fock-representation. -/
theorem a_mul_aStar_sub (α : ι) (n : ℤ) :
    a R ι α n * aStar R ι α (-n) - aStar R ι α (-n) * a R ι α n = 1 := by
  have h := RingQuot.mkAlgHom_rel R (Rel.comm (R := R) (.inl (α, n)) (.inr (α, -n)))
  rw [map_mul, map_add, map_mul, AlgHom.commutes] at h
  rw [a, aStar, h]
  simp [bracket]

/-- The pair index of a generator: `a_{α,n}` and `a*_{α,-n}` share `(α, n)`. -/
private def pairIdx : ι × ℤ ⊕ ι × ℤ → ι × ℤ
  | .inl p => p
  | .inr q => (q.1, -q.2)

/-- Multiplication coefficient: creators `a_{α,n<0}`, `a*_{α,n≤0}` act by `z`. -/
private def c1 : ι × ℤ ⊕ ι × ℤ → R
  | .inl p => if p.2 < 0 then 1 else 0
  | .inr q => if q.2 ≤ 0 then 1 else 0

/-- Derivative coefficient: `a_{α,n≥0}` acts by `∂`, `a*_{α,n>0}` by `-∂`. -/
private def c2 : ι × ℤ ⊕ ι × ℤ → R
  | .inl p => if p.2 < 0 then 0 else 1
  | .inr q => if q.2 ≤ 0 then 0 else -1

/-- The operator of a generator on `R[z_{α,n}]`. -/
private def op (g : ι × ℤ ⊕ ι × ℤ) : Module.End R (MvPolynomial (ι × ℤ) R) :=
  c1 R ι g • LinearMap.mulLeft R (X (pairIdx ι g)) +
    c2 R ι g • ((pderiv (pairIdx ι g) : Derivation R _ _) : _ →ₗ[R] MvPolynomial (ι × ℤ) R)

open scoped Classical in
private lemma bracket_eq (g h : ι × ℤ ⊕ ι × ℤ) : bracket R ι g h =
    (c2 R ι g * c1 R ι h - c1 R ι g * c2 R ι h) * if pairIdx ι g = pairIdx ι h then 1 else 0 := by
  rcases g with ⟨α, n⟩ | ⟨α, n⟩ <;> rcases h with ⟨β, m⟩ | ⟨β, m⟩ <;>
    simp only [bracket, pairIdx, c1, c2, Prod.mk.injEq] <;>
    rcases eq_or_ne α β with rfl | hαβ <;>
    first
    | (simp only [true_and]; split_ifs <;> first | omega | ring)
    | simp [hαβ, Ne.symm hαβ]

open scoped Classical in
private lemma pderiv_X_eq (i j : ι × ℤ) :
    pderiv i (X j : MvPolynomial (ι × ℤ) R) = C (if i = j then 1 else 0) := by
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h, pderiv_X_of_ne (Ne.symm h), map_zero]

private lemma pderiv_comm (i j : ι × ℤ) (f : MvPolynomial (ι × ℤ) R) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  have h : ⁅pderiv i, pderiv j⁆ = (0 : Derivation R (MvPolynomial (ι × ℤ) R) _) :=
    MvPolynomial.derivation_ext fun k => by
      rw [Derivation.commutator_apply, pderiv_X_eq, pderiv_X_eq, pderiv_C, pderiv_C, sub_zero]
      rfl
  have := congrArg (fun D : Derivation R (MvPolynomial (ι × ℤ) R) _ => D f) h
  simp only [Derivation.commutator_apply] at this
  exact sub_eq_zero.mp this

open scoped Classical in
private lemma op_rel (g h : ι × ℤ ⊕ ι × ℤ) :
    op R ι g * op R ι h = op R ι h * op R ι g + algebraMap R _ (bracket R ι g h) := by
  refine LinearMap.ext fun f => ?_
  rw [LinearMap.add_apply, Module.algebraMap_end_apply, bracket_eq]
  by_cases hij : pairIdx ι g = pairIdx ι h
  · rw [if_pos hij, mul_one]
    simp only [op, Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.mulLeft_apply, Derivation.coeFn_coe, map_add, Derivation.leibniz, smul_eq_mul,
      pderiv_X_eq, pderiv_C, MvPolynomial.smul_eq_C_mul, map_mul, map_sub, mul_zero, add_zero,
      if_pos hij, if_pos hij.symm, map_one]
    rw [pderiv_comm R ι (pairIdx ι g) (pairIdx ι h) f]
    ring
  · rw [if_neg hij, mul_zero, zero_smul, add_zero]
    simp only [op, Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.mulLeft_apply, Derivation.coeFn_coe, map_add, Derivation.leibniz, smul_eq_mul,
      pderiv_X_eq, pderiv_C, MvPolynomial.smul_eq_C_mul, mul_zero, add_zero,
      if_neg hij, if_neg (Ne.symm hij), map_zero]
    rw [pderiv_comm R ι (pairIdx ι g) (pairIdx ι h) f]
    ring

/-- The representation of `A_g` on `R[z_{α,n}]`. -/
private def rep : WeylAlgebra R ι →ₐ[R] Module.End R (MvPolynomial (ι × ℤ) R) :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R (op R ι), by
    rintro _ _ ⟨g, h⟩
    simp only [map_mul, map_add, FreeAlgebra.lift_ι_apply, AlgHom.commutes]
    exact op_rel R ι g h⟩

private lemma rep_gen (g : ι × ℤ ⊕ ι × ℤ) :
    rep R ι (RingQuot.mkAlgHom R (Rel R ι) (FreeAlgebra.ι R g)) = op R ι g := by
  simp [rep]

private lemma rep_span {z : WeylAlgebra R ι}
    (hz : z ∈ Submodule.span (WeylAlgebra R ι) (fockAnnihilators R ι)) : rep R ι z 1 = 0 := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨α, n, hn, rfl⟩ | ⟨α, n, hn, rfl⟩
    · simp [a, rep_gen, op, c1, c2, pairIdx, not_lt.mpr hn]
    · simp [aStar, rep_gen, op, c1, c2, pairIdx, not_le.mpr hn]
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul r x _ hx => simp [Module.End.mul_apply, hx]

/-- The vacuum of `M^g` is nonzero: the annihilation conditions are consistent.
Catalogue: rt-con-fock-representation. -/
theorem FockModule.vacuum_ne_zero [Nontrivial R] : FockModule.vacuum R ι ≠ 0 := by
  intro h
  rw [FockModule.vacuum, Submodule.Quotient.mk_eq_zero] at h
  simpa using rep_span R ι h

/-- `a_{α,-1}` is a creation operator: `a_{α,-1}|0⟩ ≠ 0`.
Catalogue: rt-con-fock-representation. -/
theorem a_neg_one_smul_vacuum_ne_zero [Nontrivial R] (α : ι) :
    a R ι α (-1) • FockModule.vacuum R ι ≠ 0 := by
  intro h
  rw [FockModule.vacuum, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
    Submodule.Quotient.mk_eq_zero] at h
  have := rep_span R ι h
  simp [a, rep_gen, op, c1, c2, pairIdx, X_ne_zero] at this

/-- The map `M^g → R[z_{α,n}]`, `[x] ↦ x • 1`, lifted from `rep` through `rep_span`. -/
private def fockPoly : FockModule R ι →ₗ[R] MvPolynomial (ι × ℤ) R :=
  ((Submodule.span (WeylAlgebra R ι) (fockAnnihilators R ι)).restrictScalars R).liftQ
      ((LinearMap.applyₗ (1 : MvPolynomial (ι × ℤ) R)).comp (rep R ι).toLinearMap)
      (fun _ hz => LinearMap.mem_ker.mpr (rep_span R ι hz)) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv R _).symm.toLinearMap

private lemma fockPoly_mk (x : WeylAlgebra R ι) :
    fockPoly R ι (Submodule.Quotient.mk x) = rep R ι x 1 :=
  rfl

private lemma fockPoly_a (α : ι) {n : ℤ} (hn : n < 0) (v : FockModule R ι) :
    fockPoly R ι (a R ι α n • v) = X (α, n) * fockPoly R ι v := by
  induction v using Submodule.Quotient.induction_on with
  | H x =>
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, fockPoly_mk, fockPoly_mk, map_mul,
      Module.End.mul_apply]
    simp [a, rep_gen, op, c1, c2, pairIdx, hn]

private lemma fockPoly_aStar (α : ι) {n : ℤ} (hn : n ≤ 0) (v : FockModule R ι) :
    fockPoly R ι (aStar R ι α n • v) = X (α, -n) * fockPoly R ι v := by
  induction v using Submodule.Quotient.induction_on with
  | H x =>
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, fockPoly_mk, fockPoly_mk, map_mul,
      Module.End.mul_apply]
    simp [aStar, rep_gen, op, c1, c2, pairIdx, hn]

/-- PBW for `M^g`, independence half: an `R`-linear surjection `M^g → R[z_{α,n}]` sends
`|0⟩` to `1`, `a_{α,n}` (`n < 0`) to multiplication by `z_{α,n}` and `a*_{α,n}` (`n ≤ 0`) to
multiplication by `z_{α,-n}`, so distinct creator monomials on `|0⟩` are linearly independent.
Catalogue: rt-con-fock-representation. -/
theorem FockModule.exists_toMvPolynomial :
    ∃ f : FockModule R ι →ₗ[R] MvPolynomial (ι × ℤ) R, f (FockModule.vacuum R ι) = 1 ∧
      (∀ α n, n < 0 → ∀ v, f (a R ι α n • v) = X (α, n) * f v) ∧
      (∀ α n, n ≤ 0 → ∀ v, f (aStar R ι α n • v) = X (α, -n) * f v) ∧
      Function.Surjective f := by
  refine ⟨fockPoly R ι, ?_, fun α n hn => fockPoly_a R ι α hn,
    fun α n hn => fockPoly_aStar R ι α hn, fun p => ?_⟩
  · simp [FockModule.vacuum, fockPoly_mk]
  induction p using MvPolynomial.induction_on with
  | C r =>
    refine ⟨r • FockModule.vacuum R ι, ?_⟩
    simp [FockModule.vacuum, fockPoly_mk, MvPolynomial.smul_eq_C_mul]
  | add p q hp hq =>
    obtain ⟨x, rfl⟩ := hp
    obtain ⟨y, rfl⟩ := hq
    exact ⟨x + y, map_add _ x y⟩
  | mul_X p i hp =>
    obtain ⟨x, rfl⟩ := hp
    obtain ⟨α, n⟩ := i
    by_cases hn : n < 0
    · exact ⟨a R ι α n • x, by rw [fockPoly_a R ι α hn, mul_comm]⟩
    · refine ⟨aStar R ι α (-n) • x, ?_⟩
      rw [fockPoly_aStar R ι α (by omega), neg_neg, mul_comm]

/-- The OPE `β(z)γ(w) ∼ -1/(z-w)` on modes: `[β[[n]], γ[[-n-1]]] = -1` for `n ≥ 0`.
Catalogue: rt-def-system. -/
theorem System.lie_beta_gamma_neg_sub_one {V : Type*} [AddCommGroup V] [Module ℂ V]
    (S : System V) {n : ℤ} (_hn : 0 ≤ n) : ⁅S.beta[[n]], S.gamma[[-n - 1]]⁆ = -1 := by
  rw [S.lie_beta_gamma, if_pos (by omega)]

/-- The operator `c • X_i + d • ∂/∂X_i` on `R[X_σ]`. -/
private def polyOp {σ : Type*} (i : σ) (c d : R) : Module.End R (MvPolynomial σ R) :=
  c • LinearMap.mulLeft R (X i) + d • ((pderiv i : Derivation R _ _) : _ →ₗ[R] MvPolynomial σ R)

private lemma polyOp_apply {σ : Type*} (i : σ) (c d : R) (f : MvPolynomial σ R) :
    polyOp R i c d f = C c * (X i * f) + C d * pderiv i f := by
  simp [polyOp, MvPolynomial.smul_eq_C_mul]

private lemma lie_polyOp {σ : Type*} [DecidableEq σ] (i j : σ) (c d c' d' : R) :
    ⁅polyOp R i c d, polyOp R j c' d'⁆ = if i = j then (d * c' - c * d') • 1 else 0 := by
  refine LinearMap.ext fun f => ?_
  have hij : ∀ k l : σ, pderiv k (X l : MvPolynomial σ R) = C (if k = l then 1 else 0) :=
    fun k l => by
      by_cases h : k = l
      · subst h; simp
      · rw [if_neg h, pderiv_X_of_ne (Ne.symm h), map_zero]
  have hcomm : pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
    have h : ⁅pderiv i, pderiv j⁆ = (0 : Derivation R (MvPolynomial σ R) _) :=
      MvPolynomial.derivation_ext fun k => by
        rw [Derivation.commutator_apply, hij, hij, pderiv_C, pderiv_C, sub_zero]
        rfl
    have := congrArg (fun D : Derivation R (MvPolynomial σ R) _ => D f) h
    simp only [Derivation.commutator_apply] at this
    exact sub_eq_zero.mp this
  rw [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
    polyOp_apply, polyOp_apply, polyOp_apply, polyOp_apply]
  simp only [map_add, Derivation.leibniz, smul_eq_mul, hij, hcomm, pderiv_C,
    mul_zero, add_zero]
  by_cases h : i = j
  · subst h
    simp only [if_true, map_one, mul_one]
    show _ = (d * c' - c * d') • f
    rw [MvPolynomial.smul_eq_C_mul, map_sub, map_mul, map_mul]
    ring
  · simp only [if_neg h, if_neg (Ne.symm h), map_zero, LinearMap.zero_apply]
    ring

private lemma polyOp_eq_zero {σ : Type*} {i : σ} (d : R) {f : MvPolynomial σ R}
    (h : i ∉ f.vars) : polyOp R i 0 d f = 0 := by
  rw [polyOp_apply, pderiv_eq_zero_of_notMem_vars h]
  simp

/-- Only finitely many `e n`, `n > 0`, occur in a polynomial. -/
private lemma exists_notMem_vars {σ : Type*} (e : ℤ → σ)
    (he : ∀ a b, 0 < a → 0 < b → e a = e b → a = b) (f : MvPolynomial σ R) :
    ∃ N : ℤ, 0 ≤ N ∧ ∀ n, N < n → e n ∉ f.vars := by
  have hfin : {n | 0 < n ∧ e n ∈ f.vars}.Finite :=
    Set.Finite.of_finite_image (f.vars.finite_toSet.subset (by rintro _ ⟨n, hn, rfl⟩; exact hn.2))
      fun a ha b hb => he a b ha.1 hb.1
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine ⟨max N 0, le_max_right _ _, fun n hn hmem => ?_⟩
  have := hN ⟨by omega, hmem⟩
  omega

/-- The vertex operator with modes `A[[n]] = f n`. -/
private def ofModes {V : Type*} [AddCommGroup V] [Module R V] (f : ℤ → Module.End R V)
    (hf : ∀ x, ∃ N : ℤ, ∀ n, N < n → f n x = 0) : VertexOperator R V :=
  VertexOperator.of_coeff (fun k => f (-k - 1)) fun x => by
    obtain ⟨N, hN⟩ := hf x
    refine ⟨-N - 1, fun k hk => ?_⟩
    by_contra h
    exact hk (hN _ (by omega))

private lemma ofModes_ncoeff {V : Type*} [AddCommGroup V] [Module R V] (f : ℤ → Module.End R V)
    (hf : ∀ x, ∃ N : ℤ, ∀ n, N < n → f n x = 0) (n : ℤ) : (ofModes R f hf)[[n]] = f n := by
  rw [ofModes, VertexOperator.ncoeff_of_coeff, show -(-n - 1) - 1 = n by ring]

/-- Boson modes on `R[X_τ]`: `b_{-n} = X_{e(n-1)}`, `b_n = -2n ∂/∂X_{e(n-1)}` (`n > 0`),
`b_0 = 0`. -/
private def bosonOp {τ : Type*} (e : ℕ → τ) (n : ℤ) : Module.End R (MvPolynomial τ R) :=
  polyOp R (e (n.natAbs - 1)) (if n < 0 then 1 else 0) (if 0 < n then -2 * n else 0)

private lemma bosonCoeff (n m : ℤ) (h : n.natAbs - 1 = m.natAbs - 1) :
    ((if 0 < n then -2 * (n : R) else 0) * (if m < 0 then 1 else 0) -
      (if n < 0 then 1 else 0) * (if 0 < m then -2 * (m : R) else 0)) =
      if n + m = 0 then -2 * (n : R) else 0 := by
  by_cases hs : n + m = 0
  · rw [if_pos hs, show (m : R) = -n by rw [show m = -n by omega]; push_cast; ring]
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · rw [if_neg (by omega), if_pos hn, if_neg (by omega), if_pos (by omega)]; ring
    · simp
    · rw [if_pos hn, if_pos (by omega), if_neg (by omega), if_neg (by omega)]; ring
  · rw [if_neg hs]
    rcases lt_trichotomy n 0 with hn | hn | hn <;> rcases lt_trichotomy m 0 with hm | hm | hm <;>
      first | (exfalso; omega) | (subst hn; simp) | (subst hm; simp) |
        (rw [if_neg (by omega), if_pos hm, if_pos hn, if_neg (by omega)]; ring) |
        (rw [if_pos hn, if_neg (by omega), if_neg (by omega), if_pos hm]; ring)

private lemma lie_bosonOp {τ : Type*} [DecidableEq τ] {e : ℕ → τ} (he : Function.Injective e)
    (n m : ℤ) : ⁅bosonOp R e n, bosonOp R e m⁆ = if n + m = 0 then (-2 * n : R) • 1 else 0 := by
  rw [bosonOp, bosonOp, lie_polyOp]
  by_cases h : n.natAbs - 1 = m.natAbs - 1
  · rw [if_pos (congrArg e h), bosonCoeff R n m h]
    split_ifs <;> simp
  · rw [if_neg (fun e' => h (he e')), if_neg (by omega)]

private lemma bosonOp_eventually {τ : Type*} {e : ℕ → τ} (he : Function.Injective e)
    (f : MvPolynomial τ R) : ∃ N : ℤ, ∀ n, N < n → bosonOp R e n f = 0 := by
  obtain ⟨N, hN0, hN⟩ := exists_notMem_vars R (fun n => e (n.natAbs - 1))
    (fun a b ha hb h => by have := he h; omega) f
  refine ⟨N, fun n hn => ?_⟩
  rw [bosonOp, if_neg (by omega)]
  exact polyOp_eq_zero R _ (hN n hn)

/-- Existence: the polynomial module `ℂ[x]` (variables `Sum.inl n` for the βγ pair
`β[[n]], γ[[-n-1]]`, `Sum.inr k` for `b_{±(k+1)}`) is nonzero and carries a βγ system.
Catalogue: rt-def-system. -/
theorem System.nonempty_mvPolynomial :
    Nontrivial (MvPolynomial (ℤ ⊕ ℕ) ℂ) ∧ Nonempty (System (MvPolynomial (ℤ ⊕ ℕ) ℂ)) := by
  classical
  refine ⟨inferInstance, ⟨?_⟩⟩
  let β : ℤ → Module.End ℂ (MvPolynomial (ℤ ⊕ ℕ) ℂ) := fun n =>
    polyOp ℂ (Sum.inl n) (if n < 0 then 1 else 0) (if n < 0 then 0 else -1)
  let γ : ℤ → Module.End ℂ (MvPolynomial (ℤ ⊕ ℕ) ℂ) := fun m =>
    polyOp ℂ (Sum.inl (-m - 1)) (if m < 0 then 1 else 0) (if m < 0 then 0 else 1)
  have hβ : ∀ f, ∃ N : ℤ, ∀ n, N < n → β n f = 0 := fun f => by
    obtain ⟨N, hN0, hN⟩ := exists_notMem_vars ℂ (Sum.inl : ℤ → ℤ ⊕ ℕ)
      (fun a b _ _ h => Sum.inl_injective h) f
    refine ⟨N, fun n hn => ?_⟩
    simp only [β, if_neg (show ¬n < 0 by omega)]
    exact polyOp_eq_zero ℂ _ (hN n hn)
  have hγ : ∀ f, ∃ N : ℤ, ∀ n, N < n → γ n f = 0 := fun f => by
    obtain ⟨N, hN0, hN⟩ := exists_notMem_vars ℂ (fun m : ℤ => (Sum.inl (-m - 1) : ℤ ⊕ ℕ))
      (fun a b _ _ h => by have := Sum.inl_injective h; omega) f
    refine ⟨N, fun n hn => ?_⟩
    simp only [γ, if_neg (show ¬n < 0 by omega)]
    exact polyOp_eq_zero ℂ _ (hN n hn)
  have hb := bosonOp_eventually ℂ (Sum.inr_injective : Function.Injective (Sum.inr : ℕ → ℤ ⊕ ℕ))
  have self_ne : ∀ (x y : ℤ) (c d c' d' : ℂ), x ≠ y →
      ⁅polyOp ℂ (Sum.inl x : ℤ ⊕ ℕ) c d, polyOp ℂ (Sum.inl y) c' d'⁆ = 0 := fun x y _ _ _ _ h => by
    rw [lie_polyOp, if_neg (fun e => h (Sum.inl_injective e))]
  exact
    { beta := ofModes ℂ β hβ
      gamma := ofModes ℂ γ hγ
      dPhi := ofModes ℂ (bosonOp ℂ Sum.inr) hb
      lie_beta_gamma := fun n m => by
        simp only [ofModes_ncoeff, β, γ, lie_polyOp, Sum.inl.injEq]
        by_cases h : n + m + 1 = 0
        · rw [if_pos (by omega), if_pos h]
          by_cases hn : n < 0
          · rw [if_pos hn, if_pos hn, if_neg (by omega), if_neg (by omega)]
            exact LinearMap.ext fun f => by simp
          · rw [if_neg hn, if_neg hn, if_pos (by omega), if_pos (by omega)]
            exact LinearMap.ext fun f => by simp
        · rw [if_neg (by omega), if_neg h]
      lie_beta_beta := fun n m => by
        rw [ofModes_ncoeff, ofModes_ncoeff]
        by_cases h : n = m
        · subst h; rw [Ring.lie_def, sub_self]
        · exact self_ne _ _ _ _ _ _ h
      lie_gamma_gamma := fun n m => by
        rw [ofModes_ncoeff, ofModes_ncoeff]
        by_cases h : n = m
        · subst h; rw [Ring.lie_def, sub_self]
        · exact self_ne _ _ _ _ _ _ (by omega)
      lie_dPhi_dPhi := fun n m => by
        rw [ofModes_ncoeff, ofModes_ncoeff]
        exact lie_bosonOp ℂ Sum.inr_injective n m
      lie_dPhi_beta := fun n m => by
        rw [ofModes_ncoeff, ofModes_ncoeff, bosonOp, lie_polyOp, if_neg Sum.inr_ne_inl]
      lie_dPhi_gamma := fun n m => by
        rw [ofModes_ncoeff, ofModes_ncoeff, bosonOp, lie_polyOp, if_neg Sum.inr_ne_inl] }

/-- Non-instance: the modes cannot all act by scalars, so no βγ system lives on `ℂ` itself.
Catalogue: rt-def-system. -/
theorem System.isEmpty_self : IsEmpty (System ℂ) := by
  refine ⟨fun S => ?_⟩
  have key : ∀ (f : Module.End ℂ ℂ) (r : ℂ), f r = r * f 1 := fun f r => by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  have hc : ⁅S.beta[[0]], S.gamma[[-1]]⁆ = 0 := by
    refine LinearMap.ext_ring ?_
    rw [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
      LinearMap.zero_apply, key (S.beta[[0]]), key (S.gamma[[-1]]) ((S.beta[[0]]) 1)]
    ring
  have h := S.lie_beta_gamma 0 (-1)
  rw [hc, if_pos (by norm_num)] at h
  have := congrArg (fun f : Module.End ℂ ℂ => f 1) h
  simp at this

/-- The βγ system with a free chiral boson over `ℂ` on the polynomial module
`ℂ[x_n (n ∈ ℤ), y_k (k ∈ ℕ)]` (Frenkel, Lectures on the Langlands program and CFT, §8.5,
formula (8.15)): `β[[n]] = x_n`, `γ[[m]] = ∂/∂x_{-m-1}` on creation/annihilation sides, and
`b_{-(k+1)} = y_k`, `b_{k+1} = -2(k+1) ∂/∂y_k`, `b_0 = 0`.
Catalogue: rt-def-system. -/
theorem System.nonempty_complex : Nonempty (System (MvPolynomial (ℤ ⊕ ℕ) ℂ)) :=
  System.nonempty_mvPolynomial.2

end BetaGamma

namespace ChiralBoson

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]

/-- The vacuum of a Fock module is not killed by `b_{-1}` (it is a creation operator).
Catalogue: rt-con-vertex-operator-3. -/
theorem FockModule.mode_neg_one_vacuum_ne_zero [Module ℂ V] (P : FockModule V) :
    P.mode (-1) P.vacuum ≠ 0 := by
  intro h0
  have h1 := congrArg (fun f => f P.vacuum) (P.lie_mode 1 (-1))
  simp only [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, h0, map_zero,
    P.mode_vacuum 1 one_pos, sub_self] at h1
  rw [if_pos (by norm_num)] at h1
  have h2 : (-2 : ℂ) • P.vacuum = 0 := by simpa using h1.symm
  exact P.vacuum_ne_zero ((smul_eq_zero.mp h2).resolve_left (by norm_num))

/-- The boson modes on `ℂ[x_1, x_2, …]` plus `b_0 = c`. -/
private def fockMode (c : ℂ) (n : ℤ) : Module.End ℂ (MvPolynomial ℕ ℂ) :=
  BetaGamma.bosonOp ℂ id n + (if n = 0 then c else 0) • 1

private lemma fockMode_neg (c : ℂ) (k : ℕ) (f : MvPolynomial ℕ ℂ) :
    fockMode c (-((k : ℤ) + 1)) f = X k * f := by
  rw [fockMode, if_neg (by omega), zero_smul, add_zero, BetaGamma.bosonOp,
    BetaGamma.polyOp_apply, if_pos (by omega), if_neg (by omega),
    show (-((k : ℤ) + 1)).natAbs - 1 = k by omega]
  simp

private lemma fockMode_pos (c : ℂ) (k : ℕ) (f : MvPolynomial ℕ ℂ) :
    fockMode c ((k : ℤ) + 1) f = C (-2 * ((k : ℂ) + 1)) * pderiv k f := by
  rw [fockMode, if_neg (by omega), zero_smul, add_zero, BetaGamma.bosonOp,
    BetaGamma.polyOp_apply, if_neg (by omega), if_pos (by omega),
    show ((k : ℤ) + 1).natAbs - 1 = k by omega]
  simp

/-- The polynomial Fock module `ℂ[x_1, x_2, …]` of charge `c`. -/
private def fockModule (c : ℂ) : FockModule (MvPolynomial ℕ ℂ) where
  mode := fockMode c
  charge := c
  vacuum := 1
  vacuum_ne_zero := one_ne_zero
  lie_mode n m := by
    have hs : ∀ (A B : Module.End ℂ (MvPolynomial ℕ ℂ)) (a b : ℂ),
        ⁅A + a • 1, B + b • 1⁆ = ⁅A, B⁆ := fun A B a b => by
      simp only [Ring.lie_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
        smul_add]
      module
    rw [fockMode, fockMode, hs, BetaGamma.lie_bosonOp ℂ Function.injective_id]
  mode_zero := by
    ext f
    simp [fockMode, BetaGamma.bosonOp, BetaGamma.polyOp_apply]
  mode_vacuum n hn := by
    rw [fockMode, if_neg hn.ne', zero_smul, add_zero, BetaGamma.bosonOp, if_neg (by omega)]
    simp [BetaGamma.polyOp_apply]
  span_vacuum p h1 hp := by
    refine eq_top_iff.mpr fun f _ => ?_
    induction f using MvPolynomial.induction_on with
    | C a => rw [← mul_one (C a), ← smul_eq_C_mul]; exact p.smul_mem a h1
    | add f g hf hg => exact p.add_mem (hf trivial) (hg trivial)
    | mul_X f k hf =>
      rw [mul_comm, ← fockMode_neg c k]
      exact hp _ _ (hf trivial)

/-- A genuine Fock module `π` of every charge: `ℂ[x_1, x_2, …]` with `b_{-n} = x_n`,
`b_n = -2n ∂/∂x_n` (`n > 0`), `b_0 = c` and `|0⟩ = 1`.
Catalogue: rt-con-vertex-operator-3. -/
theorem FockModule.exists_charge (c : ℂ) : ∃ P : FockModule (MvPolynomial ℕ ℂ), P.charge = c :=
  ⟨fockModule c, rfl⟩

/-- Charge conservation: `:e^{αφ}:` maps `π_0` to the Fock module of `b_0`-charge `-2α`.
Catalogue: rt-con-vertex-operator-3. -/
theorem ExpVertexOperator.charge_smul_vacuum [Module ℂ V] [Module ℂ W] {P : FockModule V}
    {Q : FockModule W} {α : ℂ} (E : ExpVertexOperator P Q α) :
    Q.charge • Q.vacuum = (-2 * α) • Q.vacuum := by
  have h := congrArg (fun f => f P.vacuum) (E.lie_mode 0 0)
  simpa [P.mode_zero, Q.mode_zero, E.source_charge, E.coeff_zero_vacuum] using h

/-- `V_ν = :e^{iνφ}:` maps `π_0` to charge `-2iν`.
Catalogue: rt-con-vertex-operator-2. -/
theorem ElectricVertexOperator.charge_smul_vacuum [Module ℂ V] [Module ℂ W] {P : FockModule V}
    {Q : FockModule W} {ν : ℂ} (E : ElectricVertexOperator P Q ν) :
    Q.charge • Q.vacuum = (-2 * Complex.I * ν) • Q.vacuum := by
  rw [ExpVertexOperator.charge_smul_vacuum E, mul_assoc]

/-- Non-instance: for `ν ≠ 0`, `V_ν` does not map `π_0` to itself.
Catalogue: rt-con-vertex-operator-2. -/
theorem ElectricVertexOperator.isEmpty_self [Module ℂ V] (P : FockModule V) {ν : ℂ}
    (hν : ν ≠ 0) : IsEmpty (ElectricVertexOperator P P ν) := by
  refine ⟨fun E => ?_⟩
  have h := ExpVertexOperator.charge_smul_vacuum E
  rw [ExpVertexOperator.source_charge E, zero_smul, eq_comm, smul_eq_zero] at h
  exact h.elim (fun h => by simp [Complex.I_ne_zero, hν] at h) P.vacuum_ne_zero

/-- Uniqueness: the laws determine `V(z)`. On `|0⟩` the coefficients are fixed by
`coeff_vacuum_neg`, `coeff_zero_vacuum` and the recursion `natCast_smul_coeff_vacuum`; as `P` is
generated by `|0⟩`, `lie_mode` carries the agreement to all of `P`.
Catalogue: rt-con-vertex-operator-3. -/
theorem ExpVertexOperator.subsingleton [Module ℂ V] [Module ℂ W] (P : FockModule V)
    (Q : FockModule W) (α : ℂ) : Subsingleton (ExpVertexOperator P Q α) := by
  refine ⟨fun E E' => ?_⟩
  have hnat : ∀ k : ℕ, HVertexOperator.coeff E.field k P.vacuum =
      HVertexOperator.coeff E'.field k P.vacuum := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [Nat.cast_zero, E.coeff_zero_vacuum, E'.coeff_zero_vacuum]
      · have hsum : ∑ m ∈ Finset.Icc 1 k,
            Q.mode (-(m : ℤ)) (HVertexOperator.coeff E.field ((k : ℤ) - m) P.vacuum) =
            ∑ m ∈ Finset.Icc 1 k,
              Q.mode (-(m : ℤ)) (HVertexOperator.coeff E'.field ((k : ℤ) - m) P.vacuum) := by
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [Finset.mem_Icc] at hm
          rw [show (k : ℤ) - m = ((k - m : ℕ) : ℤ) by omega, ih _ (by omega)]
        have h := E.natCast_smul_coeff_vacuum k
        rw [hsum, ← E'.natCast_smul_coeff_vacuum k] at h
        exact smul_right_injective W (Nat.cast_ne_zero.mpr hk.ne') h
  have hvac : ∀ k : ℤ, HVertexOperator.coeff E.field k P.vacuum =
      HVertexOperator.coeff E'.field k P.vacuum := by
    intro k
    rcases lt_or_ge k 0 with hk | hk
    · rw [E.coeff_vacuum_neg k hk, E'.coeff_vacuum_neg k hk]
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
      exact hnat n
  let p : Submodule ℂ V :=
    { carrier := {v | ∀ k, HVertexOperator.coeff E.field k v = HVertexOperator.coeff E'.field k v}
      add_mem' := fun ha hb k => by rw [map_add, map_add, ha k, hb k]
      zero_mem' := fun k => by rw [map_zero, map_zero]
      smul_mem' := fun c v hv k => by rw [map_smul, map_smul, hv k] }
  have htop : p = ⊤ := P.span_vacuum p hvac fun n v hv k => by
    have h := congrArg (fun f => f v) (E.lie_mode n k)
    have h' := congrArg (fun f => f v) (E'.lie_mode n k)
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at h h'
    rw [hv k, hv (k - n)] at h
    exact sub_right_inj.mp (h.trans h'.symm)
  have hfield : E.field = E'.field := HVertexOperator.coeff_inj <| funext fun k =>
    LinearMap.ext fun v => (show v ∈ p by rw [htop]; exact Submodule.mem_top) k
  cases E
  cases E'
  cases hfield
  rfl

/-- Uniqueness: `V_ν(z) = :e^{iνφ(z)}:` is determined by its laws.
Catalogue: rt-con-vertex-operator-2. -/
theorem ElectricVertexOperator.subsingleton [Module ℂ V] [Module ℂ W] (P : FockModule V)
    (Q : FockModule W) (ν : ℂ) : Subsingleton (ElectricVertexOperator P Q ν) :=
  ExpVertexOperator.subsingleton P Q _

/-- The field `V(z) = 1` (coefficient `id` at `z^0`). -/
private def idField [Module ℂ V] : HVertexOperator ℤ ℂ V V :=
  HVertexOperator.of_coeff (fun k => if k = 0 then LinearMap.id else 0) fun x => by
    refine Set.Finite.isPWO ((Set.finite_singleton (0 : ℤ)).subset fun k hk => ?_)
    rw [Set.mem_singleton_iff]
    by_contra h
    exact hk (by simp only [if_neg h, LinearMap.zero_apply])

/-- Degenerate case: `V_0 = :e^{0}: = 1` is an electric vertex operator `π_0 → π_0`.
Catalogue: rt-con-vertex-operator-2. -/
theorem ElectricVertexOperator.nonempty_zero [Module ℂ V] (P : FockModule V)
    (hP : P.charge = 0) : Nonempty (ElectricVertexOperator P P 0) :=
  ⟨{ field := idField
     source_charge := hP
     lie_mode := fun n k => by
       simp only [idField, HVertexOperator.coeff_of_coeff, mul_zero, zero_smul]
       split_ifs <;> simp
     coeff_vacuum_neg := fun k hk => by
       simp only [idField, HVertexOperator.coeff_of_coeff, if_neg hk.ne, LinearMap.zero_apply]
     coeff_zero_vacuum := by
       simp only [idField, HVertexOperator.coeff_of_coeff, if_pos trivial, LinearMap.id_apply]
     natCast_smul_coeff_vacuum := fun k => by
       rcases Nat.eq_zero_or_pos k with rfl | hk
       · simp
       · simp only [idField, HVertexOperator.coeff_of_coeff, mul_zero, zero_smul,
           if_neg (show (k : ℤ) ≠ 0 by omega), LinearMap.zero_apply, smul_zero] }⟩

/-- The screening operator `V_{-1/ν}` maps `π_0` to charge `2i/ν`.
Catalogue: rt-con-vertex-operator-3. -/
theorem ScreeningVertexOperator.charge_smul_vacuum [Module ℂ V] [Module ℂ W] {P : FockModule V}
    {Q : FockModule W} {ν : ℂ} (hν : ν ≠ 0) (E : ScreeningVertexOperator P Q ν hν) :
    Q.charge • Q.vacuum = (2 * Complex.I / ν) • Q.vacuum := by
  rw [ExpVertexOperator.charge_smul_vacuum E]
  congr 1
  ring

/-- Coefficientwise `∂/∂x_j` on `ℂ[x]((z))`. -/
private def hahnD (j : ℕ) (F : HahnSeries ℤ (MvPolynomial ℕ ℂ)) :
    HahnSeries ℤ (MvPolynomial ℕ ℂ) :=
  F.map (pderiv j : Derivation ℂ (MvPolynomial ℕ ℂ) (MvPolynomial ℕ ℂ))

private lemma hahnD_coeff (j : ℕ) (F : HahnSeries ℤ (MvPolynomial ℕ ℂ)) (k : ℤ) :
    (hahnD j F).coeff k = pderiv j (F.coeff k) := rfl

private lemma support_hahnD (j : ℕ) (F : HahnSeries ℤ (MvPolynomial ℕ ℂ)) :
    (hahnD j F).support ⊆ F.support := fun k hk h0 =>
  hk (by rw [hahnD_coeff, show F.coeff k = 0 from h0, map_zero])

private lemma hahnD_add (j : ℕ) (F G : HahnSeries ℤ (MvPolynomial ℕ ℂ)) :
    hahnD j (F + G) = hahnD j F + hahnD j G := by
  ext k
  simp only [hahnD_coeff, HahnSeries.coeff_add, map_add]

private lemma hahnD_mul (j : ℕ) (F G : HahnSeries ℤ (MvPolynomial ℕ ℂ)) :
    hahnD j (F * G) = hahnD j F * G + F * hahnD j G := by
  refine HahnSeries.ext (funext fun k => ?_)
  rw [HahnSeries.coeff_add, HahnSeries.coeff_mul_left' F.isPWO_support (support_hahnD j F),
    HahnSeries.coeff_mul_right' G.isPWO_support (support_hahnD j G), hahnD_coeff,
    HahnSeries.coeff_mul, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij _ => ?_
  rw [Derivation.leibniz, hahnD_coeff, hahnD_coeff, smul_eq_mul, smul_eq_mul]
  ring

private lemma hahnD_C (j : ℕ) (p : MvPolynomial ℕ ℂ) :
    hahnD j (HahnSeries.C p) = HahnSeries.C (pderiv j p) := by
  ext k
  rw [hahnD_coeff, HahnSeries.C_apply, HahnSeries.C_apply, HahnSeries.coeff_single,
    HahnSeries.coeff_single]
  split_ifs <;> simp

private lemma hahnD_single_C (j : ℕ) (n : ℤ) (a : ℂ) :
    hahnD j (HahnSeries.single n (C a)) = 0 := by
  ext k
  rw [hahnD_coeff, HahnSeries.coeff_single, HahnSeries.coeff_zero]
  split_ifs <;> simp

private lemma pderiv_X_eq' (j i : ℕ) :
    pderiv j (X i : MvPolynomial ℕ ℂ) = C (if j = i then 1 else 0) := by
  by_cases h : j = i
  · subst h; simp
  · rw [if_neg h, pderiv_X_of_ne (Ne.symm h), map_zero]

/-- The shift `f ↦ f(x_j + 2α z^{-j-1})`, i.e. `exp(-α ∑_{n>0} b_n z^{-n}/n)`. -/
private def shift (α : ℂ) : MvPolynomial ℕ ℂ →ₐ[ℂ] HahnSeries ℤ (MvPolynomial ℕ ℂ) :=
  aeval fun i => HahnSeries.C (X i) + HahnSeries.single (-((i : ℤ) + 1)) (C (2 * α))

private lemma shift_C (α a : ℂ) : shift α (C a) = HahnSeries.C (C a) := by
  rw [shift, aeval_C, HahnSeries.algebraMap_apply, MvPolynomial.algebraMap_eq]

private lemma hahnD_shift (α : ℂ) (j : ℕ) (f : MvPolynomial ℕ ℂ) :
    hahnD j (shift α f) = shift α (pderiv j f) := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [shift_C, hahnD_C, pderiv_C, map_zero, map_zero]
  | add f g hf hg => rw [map_add, hahnD_add, hf, hg, map_add, map_add]
  | mul_X f i hf =>
    rw [map_mul, hahnD_mul, hf, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul,
      map_mul, shift, aeval_X, hahnD_add, hahnD_C, hahnD_single_C, add_zero, pderiv_X_eq',
      aeval_C, HahnSeries.algebraMap_apply, MvPolynomial.algebraMap_eq]
    ring

/-- The coefficients of `exp(α ∑_{m ≥ 1} x_m z^m / m)`, by `k E_k = α ∑_{m=1}^k x_m E_{k-m}`. -/
private def expCoeff (α : ℂ) (k : ℕ) : MvPolynomial ℕ ℂ :=
  match k with
  | 0 => 1
  | k + 1 => C (α / (k + 1)) * ∑ m ∈ Finset.range (k + 1), X m * expCoeff α (k - m)
termination_by k
decreasing_by omega

private lemma expCoeff_succ (α : ℂ) (k : ℕ) :
    C ((k : ℂ) + 1) * expCoeff α (k + 1) =
      C α * ∑ m ∈ Finset.range (k + 1), X m * expCoeff α (k - m) := by
  rw [expCoeff, ← mul_assoc, ← C_mul, mul_div_cancel₀ _ (Nat.cast_add_one_ne_zero k)]

private lemma pderiv_expCoeff_of_le (α : ℂ) (j k : ℕ) (hk : k ≤ j) :
    pderiv j (expCoeff α k) = 0 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, hk, ih with
    | 0, _, _ => rw [expCoeff, Derivation.map_one_eq_zero]
    | k + 1, hk, ih =>
      rw [expCoeff, Derivation.leibniz, pderiv_C, smul_zero, add_zero, map_sum,
        Finset.sum_eq_zero, smul_zero]
      intro m hm
      rw [Finset.mem_range] at hm
      rw [Derivation.leibniz, ih _ (by omega) (by omega), pderiv_X_eq', if_neg (by omega),
        map_zero, smul_zero, smul_zero, add_zero]

private lemma pderiv_expCoeff (α : ℂ) (j r : ℕ) :
    C ((j : ℂ) + 1) * pderiv j (expCoeff α (j + 1 + r)) = C α * expCoeff α r := by
  induction r using Nat.strong_induction_on generalizing j with
  | _ r ih =>
    have hsum : C ((j : ℂ) + 1) * pderiv j
        (∑ m ∈ Finset.range (j + r + 1), X m * expCoeff α (j + r - m)) =
        C ((r : ℂ)) * expCoeff α r + C ((j : ℂ) + 1) * expCoeff α r := by
      rw [map_sum]
      have hX : ∀ i, pderiv j (X i : MvPolynomial ℕ ℂ) = if j = i then 1 else 0 := fun i => by
        rw [pderiv_X_eq']; split_ifs <;> simp
      simp only [Derivation.leibniz, smul_eq_mul, hX, Finset.sum_add_distrib,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_range, mul_add, Finset.mul_sum]
      rw [if_pos (by omega), show j + r - j = r by omega]
      congr 1
      match r, ih with
      | 0, _ =>
        rw [Nat.cast_zero, map_zero, zero_mul]
        refine Finset.sum_eq_zero fun m hm => ?_
        rw [Finset.mem_range] at hm
        rw [pderiv_expCoeff_of_le α j _ (by omega)]
        simp
      | r + 1, ih =>
        rw [← Finset.sum_subset (Finset.range_subset_range.mpr (by omega : r + 1 ≤ j + (r + 1) + 1))
          fun m hm hm' => by
            rw [Finset.mem_range] at hm hm'
            rw [pderiv_expCoeff_of_le α j _ (by omega)]
            simp]
        have : ((r + 1 : ℕ) : ℂ) = (r : ℂ) + 1 := by push_cast; ring
        rw [this, expCoeff_succ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.mem_range] at hm
        have h := ih (r - m) (by omega) j
        rw [show j + 1 + (r - m) = j + (r + 1) - m by omega] at h
        rw [← mul_assoc, mul_comm (C _) (X m), mul_assoc, h]
        ring
    rw [show j + 1 + r = j + r + 1 by omega, expCoeff, Derivation.leibniz, pderiv_C, smul_zero,
      add_zero, smul_eq_mul, mul_left_comm, hsum, ← add_mul, ← mul_assoc, ← C_add, ← C_mul]
    congr 2
    have hj : ((j + r : ℕ) : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero _
    field_simp
    push_cast
    ring

/-- `exp(α ∑_{m ≥ 1} x_m z^m / m) ∈ ℂ[x][[z]]`. -/
private def expSeries (α : ℂ) : HahnSeries ℤ (MvPolynomial ℕ ℂ) :=
  HahnSeries.ofSuppBddBelow (fun k => if 0 ≤ k then expCoeff α k.toNat else 0)
    (⟨0, fun k hk => by
      by_contra h
      exact hk (if_neg (by omega))⟩ : BddBelow _)

private lemma expSeries_coeff (α : ℂ) (k : ℤ) :
    (expSeries α).coeff k = if 0 ≤ k then expCoeff α k.toNat else 0 :=
  rfl

private lemma hahnD_expSeries (α : ℂ) (j : ℕ) :
    hahnD j (expSeries α) = HahnSeries.single ((j : ℤ) + 1) (C (α / (j + 1))) * expSeries α := by
  refine HahnSeries.ext (funext fun k => ?_)
  rw [hahnD_coeff, HahnSeries.coeff_single_mul, expSeries_coeff, expSeries_coeff]
  by_cases hk : 0 ≤ k
  · obtain ⟨K, rfl⟩ : ∃ K : ℕ, k = K := ⟨k.toNat, by omega⟩
    rw [if_pos hk, Int.toNat_natCast]
    by_cases hjK : j + 1 ≤ K
    · obtain ⟨r, rfl⟩ : ∃ r, K = j + 1 + r := ⟨K - (j + 1), by omega⟩
      rw [if_pos (by omega),
        show ((j + 1 + r : ℕ) : ℤ) - ((j : ℤ) + 1) = (r : ℤ) by push_cast; ring,
        Int.toNat_natCast]
      have hj : (j : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero j
      have h := congrArg (C ((j : ℂ) + 1)⁻¹ * ·) (pderiv_expCoeff α j r)
      simp only [← mul_assoc, ← C_mul, inv_mul_cancel₀ hj, C_1, one_mul] at h
      rw [h, div_eq_inv_mul]
    · rw [if_neg (by omega), mul_zero, pderiv_expCoeff_of_le α j K (by omega)]
  · rw [if_neg hk, if_neg (by omega), map_zero, mul_zero]

private lemma expSeries_coeff_neg (α : ℂ) (k : ℤ) (hk : k < 0) : (expSeries α).coeff k = 0 := by
  rw [expSeries_coeff, if_neg (by omega)]

private lemma expSeries_coeff_zero (α : ℂ) : (expSeries α).coeff 0 = 1 := by
  rw [expSeries_coeff, if_pos le_rfl, Int.toNat_zero, expCoeff]

private lemma expSeries_coeff_nat (α : ℂ) (n : ℕ) : (expSeries α).coeff n = expCoeff α n := by
  rw [expSeries_coeff, if_pos (Int.natCast_nonneg n), Int.toNat_natCast]

/-- `V(z)|0⟩ = exp(α ∑ x_m z^m / m)`: `k E_k = α ∑_{m=1}^k b_{-m} E_{k-m}` with `b_{-m} = x_m`. -/
private lemma expSeries_rec (α : ℂ) (k : ℕ) :
    (k : ℂ) • (expSeries α).coeff k = α • ∑ m ∈ Finset.Icc 1 k,
      fockMode (-2 * α) (-(m : ℤ)) ((expSeries α).coeff ((k : ℤ) - m)) := by
  cases k with
  | zero => simp
  | succ k =>
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
      show k + 1 + 1 - 1 = k + 1 by omega, expSeries_coeff_nat, smul_eq_C_mul, smul_eq_C_mul,
      Nat.cast_succ, expCoeff_succ]
    congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_range] at hm
    rw [show (-((1 + m : ℕ) : ℤ)) = -((m : ℤ) + 1) by push_cast; ring, fockMode_neg,
      show ((k + 1 : ℕ) : ℤ) - ((1 + m : ℕ) : ℤ) = ((k - m : ℕ) : ℤ) by omega,
      expSeries_coeff_nat]

/-- The field `V(z)f = E(z) · f(x_j + 2α z^{-j-1})`. -/
private def expField (α : ℂ) (E : HahnSeries ℤ (MvPolynomial ℕ ℂ)) :
    HVertexOperator ℤ ℂ (MvPolynomial ℕ ℂ) (MvPolynomial ℕ ℂ) :=
  HVertexOperator.of_coeff
    (fun k =>
      { toFun := fun f => (E * shift α f).coeff k
        map_add' := fun f g => by rw [map_add, mul_add, HahnSeries.coeff_add]
        map_smul' := fun c f => by
          rw [map_smul, mul_smul_comm, HahnSeries.coeff_smul, RingHom.id_apply] })
    fun f => (E * shift α f).isPWO_support

private lemma expField_coeff (α : ℂ) (E : HahnSeries ℤ (MvPolynomial ℕ ℂ)) (k : ℤ)
    (f : MvPolynomial ℕ ℂ) : HVertexOperator.coeff (expField α E) k f = (E * shift α f).coeff k :=
  rfl

/-- `:e^{αφ}: : π_0 → π_{-2α}` from a series `E = exp(α ∑ x_m z^m / m)`. -/
private def expVertexOperator (α : ℂ) (E : HahnSeries ℤ (MvPolynomial ℕ ℂ))
    (hE : ∀ j : ℕ, hahnD j E = HahnSeries.single ((j : ℤ) + 1) (C (α / (j + 1))) * E)
    (hneg : ∀ k : ℤ, k < 0 → E.coeff k = 0) (h0 : E.coeff 0 = 1)
    (hrec : ∀ k : ℕ, (k : ℂ) • E.coeff k = α • ∑ m ∈ Finset.Icc 1 k,
      fockMode (-2 * α) (-(m : ℤ)) (E.coeff ((k : ℤ) - m))) :
    ExpVertexOperator (fockModule 0) (fockModule (-2 * α)) α where
  field := expField α E
  source_charge := rfl
  lie_mode n k := by
    refine LinearMap.ext fun f => ?_
    rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      expField_coeff, expField_coeff, expField_coeff]
    show fockMode (-2 * α) n _ - (E * shift α (fockMode 0 n f)).coeff k = _
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -((m : ℤ) + 1) := ⟨(-n - 1).toNat, by omega⟩
      rw [fockMode_neg, fockMode_neg, map_mul, shift, aeval_X, ← shift,
        show E * ((HahnSeries.C (X m) + HahnSeries.single (-((m : ℤ) + 1)) (C (2 * α))) *
          shift α f) = HahnSeries.C (X m) * (E * shift α f) +
          HahnSeries.single (-((m : ℤ) + 1)) (C (2 * α)) * (E * shift α f) by ring,
        HahnSeries.coeff_add, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
        HahnSeries.coeff_single_mul, smul_eq_mul, smul_eq_C_mul, sub_neg_eq_add]
      simp only [map_neg, map_mul]
      ring
    · simp [fockMode, BetaGamma.bosonOp, BetaGamma.polyOp_apply]
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
      have hD := congrArg (fun F => F.coeff k) (hahnD_mul m E (shift α f))
      simp only [hahnD_coeff, hahnD_shift, hE, mul_assoc, HahnSeries.coeff_add,
        HahnSeries.coeff_single_mul] at hD
      rw [fockMode_pos, fockMode_pos, map_mul (shift α), shift_C, mul_left_comm,
        HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul, hD, smul_eq_C_mul]
      have hm : ((m : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero m
      have hc : C (-2 * ((m : ℂ) + 1)) * C (α / ((m : ℂ) + 1)) =
          (C (-2 * α) : MvPolynomial ℕ ℂ) := by
        rw [← C_mul]
        congr 1
        field_simp
      rw [mul_add, ← mul_assoc, hc]
      ring
  coeff_vacuum_neg k hk := by
    show (E * shift α 1).coeff k = 0
    rw [map_one, mul_one, hneg k hk]
  coeff_zero_vacuum := by
    show (E * shift α 1).coeff 0 = 1
    rw [map_one, mul_one, h0]
  natCast_smul_coeff_vacuum k := by
    show (k : ℂ) • (E * shift α 1).coeff k = α • ∑ m ∈ Finset.Icc 1 k,
      fockMode (-2 * α) (-(m : ℤ)) ((E * shift α 1).coeff ((k : ℤ) - m))
    simp only [map_one, mul_one]
    exact hrec k

/-- Existence: for every exponent `α`, `:e^{αφ(z)}:` is an `ExpVertexOperator` from the charge-`0`
Fock module to the charge-`-2α` Fock module on `ℂ[x_1, x_2, …]`:
`V(z)f = exp(α ∑_{m ≥ 1} x_m z^m / m) · f(x_1 + 2α z^{-1}, x_2 + 2α z^{-2}, …)`.
Catalogue: rt-con-vertex-operator-3. -/
theorem ExpVertexOperator.nonempty (α : ℂ) : ∃ P Q : FockModule (MvPolynomial ℕ ℂ),
    P.charge = 0 ∧ Q.charge = -2 * α ∧ Nonempty (ExpVertexOperator P Q α) :=
  ⟨fockModule 0, fockModule (-2 * α), rfl, rfl,
    ⟨expVertexOperator α (expSeries α) (hahnD_expSeries α) (expSeries_coeff_neg α)
      (expSeries_coeff_zero α) (expSeries_rec α)⟩⟩

/-- Existence: for every `ν ≠ 0`, the screening operator `V_{-1/ν}` exists between Fock modules.
Catalogue: rt-con-vertex-operator-3. -/
theorem ScreeningVertexOperator.nonempty (ν : ℂ) (hν : ν ≠ 0) :
    ∃ P Q : FockModule (MvPolynomial ℕ ℂ), Nonempty (ScreeningVertexOperator P Q ν hν) := by
  obtain ⟨P, Q, -, -, h⟩ := ExpVertexOperator.nonempty (-(Complex.I / ν))
  exact ⟨P, Q, h⟩

/-- The Fock module `π_c` on `ℂ[x_1, x_2, …]`: `b_{-n} = x_n`, `b_n = -2n ∂/∂x_n` (`n > 0`),
`b_0 = c`, `|0⟩ = 1` (Frenkel, Lectures on the Langlands program and CFT, §8.5, (8.18)).
Catalogue: rt-con-vertex-operator-3. -/
def FockModule.polynomial (c : ℂ) : FockModule (MvPolynomial ℕ ℂ) := fockModule c

/-- The vacuum Fock module `π_0 = ℂ[x_1, x_2, …]` of the free chiral boson: `b_{-n} = x_n`,
`b_n = -2n ∂/∂x_n` (`n > 0`), `b_0 = 0`, `|0⟩ = 1`
(Frenkel, Lectures on the Langlands program and CFT, §8.5, (8.18)).
Catalogue: rt-con-vertex-operator-3. -/
def FockModule.vacuumModule : FockModule (MvPolynomial ℕ ℂ) := FockModule.polynomial 0

/-- `:e^{αφ(z)}: : π_0 → π_{-2α}` on the polynomial Fock modules (helper for the model below). -/
def ExpVertexOperator.polynomial (α : ℂ) :
    ExpVertexOperator (FockModule.polynomial 0) (FockModule.polynomial (-2 * α)) α :=
  expVertexOperator α (expSeries α) (hahnD_expSeries α) (expSeries_coeff_neg α)
    (expSeries_coeff_zero α) (expSeries_rec α)

/-- The vertex operator `:e^{-iφ(z)}: : π_0 → π_{2i}` on `ℂ[x_1, x_2, …]`, i.e. the screening
operator `V_{-1/ν}` at `ν = 1`:
`V(z)f = exp(-i ∑_{m ≥ 1} x_m z^m / m) · f(x_1 - 2i z^{-1}, x_2 - 2i z^{-2}, …)`
(Frenkel, Lectures on the Langlands program and CFT, §8.5, (8.18)).
Catalogue: rt-con-vertex-operator-3. -/
def ExpVertexOperator.negI :
    ExpVertexOperator (FockModule.polynomial 0) (FockModule.polynomial (-2 * -Complex.I))
      (-Complex.I) :=
  ExpVertexOperator.polynomial (-Complex.I)

end ChiralBoson
