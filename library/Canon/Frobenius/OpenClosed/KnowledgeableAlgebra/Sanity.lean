/-
Tests of knowledgeable Frobenius algebras over a field.
-/
import Canon.Frobenius.OpenClosed.KnowledgeableAlgebra
import Canon.Lemmas.Frobenius.KnowledgeableOfLinear
import Canon.Lemmas.Frobenius.OpenClosed.BoundaryKaroubi
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Trace

/-!
# Knowledgeable Frobenius algebras: tests

Values on the scalars, the Cardy condition free of bases, and the links with knowledgeable
Frobenius objects of vector spaces and with boundary theories.
-/

namespace OpenClosed.KnowledgeableAlgebraSanity

open CategoryTheory Module

universe u v w

noncomputable section Tests

variable {k : Type u} [Field k] (K : KnowledgeableAlgebra.{u, v} k)

theorem openCounit_mul_comm (a b : K.openAlgebra) :
    K.openCounit (a * b) = K.openCounit (b * a) := by
  simpa [sub_eq_zero] using K.isNondegenerateTrace.map_commutator a b

theorem eq_zero_of_openCounit (a : K.openAlgebra) (h : ∀ b, K.openCounit (a * b) = 0) : a = 0 :=
  K.isNondegenerateTrace.bijective.injective (LinearMap.ext fun b => by simpa using h b)

theorem form_nondegenerate (c : K.closedAlgebra) (h : ∀ d, K.closedAlgebra.form (c * d) = 0) :
    c = 0 :=
  BoundaryTheory.form_nondegenerate c h

theorem toClosed_unique (g : K.openAlgebra →ₗ[k] K.closedAlgebra)
    (hg : ∀ a c, K.closedAlgebra.form (g a * c) = K.openCounit (a * K.toOpen c)) :
    g = K.toClosed :=
  LinearMap.ext fun a => sub_eq_zero.1 <| form_nondegenerate K _ fun c => by
    rw [sub_mul, map_sub, hg, K.adjoint_spec, sub_self]

theorem exists_dual_bases : ∃ (n : ℕ) (e e' : Basis (Fin n) k K.openAlgebra),
    ∀ i j, K.openCounit (e i * e' j) = if i = j then 1 else 0 := by
  let e := Module.finBasis k K.openAlgebra
  choose e' he' using fun j => K.isNondegenerateTrace.bijective.surjective (e.coord j)
  have h : ∀ i j, K.openCounit (e i * e' j) = if i = j then 1 else 0 := fun i j => by
    have := LinearMap.congr_fun (he' j) (e i)
    rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply] at this
    rw [openCounit_mul_comm K]
    exact this
  have hli : LinearIndependent k e' := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have := congrArg (fun x => K.openCounit (e i * x)) hg
    simpa [Finset.mul_sum, h] using this
  exact ⟨_, e, basisOfLinearIndependentOfCardEqFinrank' e' hli (Fintype.card_fin _),
    by simpa using h⟩

/-- The Cardy condition without bases. -/
theorem openCounit_toOpen_toClosed (a b : K.openAlgebra) :
    K.openCounit (K.toOpen (K.toClosed a) * b) =
      LinearMap.trace k K.openAlgebra (LinearMap.mulLeft k b ∘ₗ LinearMap.mulRight k a) := by
  obtain ⟨n, e, e', h⟩ := exists_dual_bases K
  have hr : ∀ x j, e.repr x j = K.openCounit (x * e' j) := fun x j => by
    conv_rhs => rw [← e.sum_repr x, Finset.sum_mul, map_sum]
    simp [h]
  rw [K.cardy n e e' h, Finset.sum_mul, map_sum, LinearMap.trace_eq_matrix_trace k e, Matrix.trace]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hr]
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
  rw [openCounit_mul_comm K (e j * a * e' j) b]
  simp [mul_assoc]

theorem finrank_openAlgebra :
    (finrank k K.openAlgebra : k) = K.closedAlgebra.form (K.toClosed 1 * K.toClosed 1) := by
  rw [K.adjoint_spec, one_mul, ← mul_one (K.toOpen _), openCounit_toOpen_toClosed,
    ← LinearMap.trace_id]
  congr 1
  ext x
  simp

theorem toClosed_openEquiv {L : KnowledgeableAlgebra.{u, v} k} (i : K.Iso L) (a : K.openAlgebra) :
    L.toClosed (i.openEquiv a) = i.closedEquiv (K.toClosed a) :=
  sub_eq_zero.1 <| form_nondegenerate L _ fun c => by
    obtain ⟨c, rfl⟩ := i.closedEquiv.surjective c
    rw [sub_mul, map_sub, L.adjoint_spec, ← i.toOpen_comm, ← map_mul i.openEquiv,
      ← map_mul i.closedEquiv, i.openCounit_openEquiv, i.form_closedEquiv, K.adjoint_spec,
      sub_self]

/-- Isomorphic algebras give the sphere the same value. -/
theorem form_one_eq {L : KnowledgeableAlgebra.{u, v} k} (i : K.Iso L) :
    L.closedAlgebra.form 1 = K.closedAlgebra.form 1 := by
  have h := i.form_closedEquiv 1
  rwa [map_one i.closedEquiv] at h

/-- Isomorphic algebras give the disc the same value. -/
theorem openCounit_one_eq {L : KnowledgeableAlgebra.{u, v} k} (i : K.Iso L) :
    L.openCounit 1 = K.openCounit 1 := by
  have h := i.openCounit_openEquiv 1
  rwa [map_one i.openEquiv] at h

/-- The identity isomorphism. -/
def refl : K.Iso K where
  closedEquiv := AlgEquiv.refl
  openEquiv := AlgEquiv.refl
  form_closedEquiv _ := rfl
  openCounit_openEquiv _ := rfl
  toOpen_comm _ := rfl

/-- The endomorphisms of one boundary condition form a knowledgeable Frobenius algebra. -/
def ofBoundaryTheory {C : CommFrobeniusAlgebra.{u, v} k} {B : Type w} [Category.{v} B]
    [Preadditive B] [Linear k B] (T : BoundaryTheory C B) (a : B) :
    KnowledgeableAlgebra.{u, v} k :=
  haveI : FiniteDimensional k (End a) := T.finite a a
  { closedAlgebra := C
    openAlgebra := End a
    openCounit := T.boundaryTrace a
    isNondegenerateTrace :=
      { map_commutator := fun f g => by
          rw [map_sub, sub_eq_zero]; exact T.boundaryTrace_comm a a g f
        bijective := by
          let L : End a →ₗ[k] Dual k (End a) :=
            (LinearMap.mul k (End a)).compr₂ (T.boundaryTrace a)
          have hL : Function.Injective L := (injective_iff_map_eq_zero _).2 fun f hf =>
            T.nondegenerate a a f fun g =>
              (T.boundaryTrace_comm a a f g).trans (LinearMap.congr_fun hf g)
          exact ⟨hL, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
            Subspace.dual_finrank_eq.symm).1 hL⟩ }
    toOpen := T.toEnd a
    central := fun c f => (T.central a a c f).symm
    toClosed := T.adjoint a
    adjoint_spec := fun f c => (T.adjoint_spec a f c).trans (T.boundaryTrace_comm a a f _)
    cardy := fun n e e' h f => (T.cardy a a n e e' h f).symm }

theorem ofBoundaryTheory_maps {C : CommFrobeniusAlgebra.{u, v} k} {B : Type w} [Category.{v} B]
    [Preadditive B] [Linear k B] (T : BoundaryTheory C B) (a : B) (c : C) (f : a ⟶ a) :
    (ofBoundaryTheory T a).toOpen c = T.toEnd a c ∧
      (ofBoundaryTheory T a).toClosed f = T.adjoint a f :=
  ⟨rfl, rfl⟩

/-- The knowledgeable Frobenius algebra is a knowledgeable Frobenius object of vector spaces. -/
theorem exists_knowledgeableFrobenius (L : KnowledgeableAlgebra.{u, u} k) :
    ∃ P : KnowledgeableFrobenius (ModuleCat.{u} k),
      P.A = ModuleCat.of k L.openAlgebra ∧ P.C = ModuleCat.of k L.closedAlgebra ∧
      HEq P.ι (ModuleCat.ofHom L.toOpen.toLinearMap) ∧
      HEq P.ιStar (ModuleCat.ofHom L.toClosed) := by
  have := L.closedAlgebra.isFrobeniusForm.finite
  obtain ⟨n, e, e', h⟩ := exists_dual_bases L
  obtain ⟨FC, FA, -, -, -, hC, hA, hK⟩ := ModuleCat.exists_knowledgeable_of_linear L.closedAlgebra
    L.openAlgebra L.closedAlgebra.form L.openCounit (form_nondegenerate L)
    (eq_zero_of_openCounit L) (openCounit_mul_comm L) L.toOpen L.central L.toClosed L.adjoint_spec
    e e' (fun i j => by rw [openCounit_mul_comm L, h]; exact if_congr eq_comm rfl rfl)
    (L.cardy n e e' h)
  exact ⟨@KnowledgeableFrobenius.mk (ModuleCat.{u} k) _ _ _ (ModuleCat.of k L.openAlgebra)
    (ModuleCat.of k L.closedAlgebra) FA hA FC hC _ _ hK, rfl, rfl, HEq.rfl, HEq.rfl⟩

open scoped ModuleCat.MonModuleEquivalenceAlgebra in
attribute [local instance] ModuleCat.coalgebraOfComonObj in
/-- A knowledgeable Frobenius object of vector spaces is a knowledgeable Frobenius algebra. -/
theorem exists_of_knowledgeableFrobenius (P : KnowledgeableFrobenius (ModuleCat.{u} k)) :
    ∃ L : KnowledgeableAlgebra.{u, u} k, Nonempty (L.openAlgebra ≃ₐ[k] P.A) ∧
      Nonempty (L.closedAlgebra ≃ₗ[k] P.C) := by
  obtain ⟨hfA, hA⟩ := ModuleCat.finiteDimensional_and_nondegenerate P.A
  obtain ⟨hfC, hC⟩ := ModuleCat.finiteDimensional_and_nondegenerate P.C
  have hs := ModuleCat.counit_mul_comm P.A (IsSymmetricFrobeniusObj.braiding_mul_counit P.A)
  let : CommRing P.C :=
    { (inferInstance : Ring P.C) with
      mul_comm := fun a b =>
        (LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 (IsCommMonObj.mul_comm (X := P.C)))
          (b ⊗ₜ[k] a) :) }
  have hι : ∀ c d : P.C, P.ι.hom (c * d) = P.ι.hom c * P.ι.hom d := fun c d =>
    (LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 (IsMonHom.mul_hom P.ι)) (c ⊗ₜ[k] d) :)
  have h1 : P.ι.hom 1 = 1 := by
    have := LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 (IsMonHom.one_hom P.ι)) (1 : k)
    exact this
  refine ⟨
    { closedAlgebra :=
        { carrier := P.C
          form := Coalgebra.counit
          isFrobeniusForm := ⟨hfC, fun I hI => (Submodule.eq_bot_iff I).2 fun x hx =>
            hC x fun b => hI _ (I.mul_mem_right b hx)⟩ }
      openAlgebra := P.A
      openCounit := Coalgebra.counit
      isNondegenerateTrace :=
        { map_commutator := fun a b => by rw [map_sub, hs a b, sub_self]
          bijective := by
            let L : P.A →ₗ[k] Dual k P.A :=
              (LinearMap.mul k P.A).compr₂ (Coalgebra.counit : P.A →ₗ[k] k)
            have hL : Function.Injective L := (injective_iff_map_eq_zero _).2 fun a ha =>
              hA a fun b => LinearMap.congr_fun ha b
            exact ⟨hL, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
              Subspace.dual_finrank_eq.symm).1 hL⟩ }
      toOpen := AlgHom.ofLinearMap P.ι.hom h1 hι
      central := fun c a =>
        (LinearMap.congr_fun (ModuleCat.hom_ext_iff.1
          (IsKnowledgeable.knowledge (A := P.A) (C := P.C) (ι := P.ι) (ιStar := P.ιStar)))
          (c ⊗ₜ[k] a) :)
      toClosed := P.ιStar.hom
      adjoint_spec := fun a c => by
        have := ModuleCat.adjoint_of_duality
          (IsKnowledgeable.duality (A := P.A) (C := P.C) (ι := P.ι) (ιStar := P.ιStar)) a c
        rw [mul_comm]
        exact this.trans (hs _ _)
      cardy := fun n e e' h a => ModuleCat.cardy_sum hs
        (IsKnowledgeable.cardy (A := P.A) (C := P.C) (ι := P.ι) (ιStar := P.ιStar)) e e'
        (fun i j => by rw [hs, h]; exact if_congr eq_comm rfl rfl) a },
    ⟨AlgEquiv.refl⟩, ⟨LinearEquiv.refl k _⟩⟩

section Scalars

variable (s : ℂ) (hs : s ≠ 0)

/-- The scalars, with closed form `s²` and open form `s`. -/
def scalars : KnowledgeableAlgebra.{0, 0} ℂ where
  closedAlgebra :=
    { carrier := ℂ
      form := (s * s) • LinearMap.id
      isFrobeniusForm := ⟨inferInstance, fun I hI => (Submodule.eq_bot_iff I).2 fun x hx => by
        simpa [hs] using hI x hx⟩ }
  openAlgebra := ℂ
  openCounit := s • LinearMap.id
  isNondegenerateTrace :=
    { map_commutator := fun a b => by simp [mul_comm]
      bijective := by
        refine ⟨fun a b h => ?_, fun f => ⟨s⁻¹ * f 1, LinearMap.ext_ring (by simp [hs])⟩⟩
        simpa [hs] using LinearMap.congr_fun h 1 }
  toOpen := AlgHom.id ℂ ℂ
  central c a := mul_comm _ _
  toClosed := s⁻¹ • LinearMap.id
  adjoint_spec a c := by
    change (s * s) * ((s⁻¹ * a) * c) = s * (a * c)
    field_simp
  cardy n e e' h a := by
    have hn : n = 1 := by
      have := finrank_eq_card_basis e
      rw [finrank_self, Fintype.card_fin] at this
      exact this.symm
    subst hn
    have h0 : s * (e 0 * e' 0) = 1 := by simpa using h 0 0
    change s⁻¹ * a = ∑ j, e j * a * e' j
    rw [Fin.sum_univ_one]
    field_simp
    linear_combination (-a) * h0

theorem finrank_scalars : finrank ℂ (scalars s hs).openAlgebra = 1 := finrank_self ℂ

theorem scalars_not_iso : IsEmpty ((scalars 1 one_ne_zero).Iso
    (scalars (-1) (neg_ne_zero.2 one_ne_zero))) := by
  refine ⟨fun i => ?_⟩
  have h := i.openCounit_openEquiv 1
  rw [map_one] at h
  change (-1 : ℂ) * 1 = 1 * 1 at h
  norm_num at h

theorem scalars_form_eq : (scalars 1 one_ne_zero).closedAlgebra.form (1 : ℂ) =
    (scalars (-1) (neg_ne_zero.2 one_ne_zero)).closedAlgebra.form (1 : ℂ) := by
  change ((1 : ℂ) * 1) * 1 = ((-1 : ℂ) * -1) * 1
  norm_num

/-- On the scalars the adjoint is forced, and Cardy fixes the square of the open form. -/
theorem scalars_sq (L : KnowledgeableAlgebra.{0, 0} ℂ) (hL : finrank ℂ L.openAlgebra = 1) :
    L.closedAlgebra.form (L.toClosed 1 * L.toClosed 1) = 1 := by
  rw [← finrank_openAlgebra, hL, Nat.cast_one]

end Scalars

section Matrices

variable (n : ℕ) (s : ℂ) (hs : s ≠ 0)

/-- Square matrices over the scalars, with closed form `s²` and open form `s` times the trace. -/
def matrices : KnowledgeableAlgebra.{0, 0} ℂ where
  closedAlgebra :=
    { carrier := ℂ
      form := (s * s) • LinearMap.id
      isFrobeniusForm := ⟨inferInstance, fun I hI => (Submodule.eq_bot_iff I).2 fun x hx => by
        simpa [hs] using hI x hx⟩ }
  openAlgebra := Matrix (Fin n) (Fin n) ℂ
  openCounit := s • Matrix.traceLinearMap (Fin n) ℂ ℂ
  isNondegenerateTrace :=
    { map_commutator := fun a b => by simp [Matrix.trace_mul_comm a b]
      bijective := by
        let L : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Dual ℂ (Matrix (Fin n) (Fin n) ℂ) :=
          (LinearMap.mul ℂ _).compr₂ (s • Matrix.traceLinearMap (Fin n) ℂ ℂ)
        have hL : Function.Injective L := (injective_iff_map_eq_zero _).2 fun a ha => by
          ext i j
          have h : s * (a * Matrix.single j i 1).trace = 0 :=
            LinearMap.congr_fun ha (Matrix.single j i 1)
          simpa [Matrix.trace_mul_single, hs] using h
        exact ⟨hL, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          Subspace.dual_finrank_eq.symm).1 hL⟩ }
  toOpen := Algebra.ofId ℂ _
  central c a := Algebra.commutes c a
  toClosed := s⁻¹ • Matrix.traceLinearMap (Fin n) ℂ ℂ
  adjoint_spec a c := by
    change (s * s) * ((s⁻¹ * a.trace) * c) = s * (a * algebraMap ℂ _ c).trace
    rw [← Algebra.commutes, ← Algebra.smul_def, Matrix.trace_smul, smul_eq_mul]
    field_simp
  cardy m e e' h a := by
    have key : ∀ p r t q : Fin n,
        ∑ j, e j p r * e' j t q = s⁻¹ * if p = q ∧ r = t then 1 else 0 := by
      intro p r t q
      have hr : ∀ j, e.repr (Matrix.single q t 1) j = s * e' j t q := fun j => by
        have hc : (s • Matrix.traceLinearMap (Fin n) ℂ ℂ) ∘ₗ LinearMap.mulRight ℂ (e' j) =
            e.coord j := e.ext fun i =>
          (h i j).trans (by rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply])
        have hj : s * (Matrix.single q t 1 * e' j).trace = e.repr (Matrix.single q t 1) j :=
          LinearMap.congr_fun hc (Matrix.single q t 1)
        rw [← hj, Matrix.trace_single_mul]
        simp
      have hx := congrFun₂ (e.sum_repr (Matrix.single q t 1)) p r
      simp only [Matrix.sum_apply, Matrix.smul_apply, hr, smul_eq_mul] at hx
      have hx' : s * ∑ j, e j p r * e' j t q = if p = q ∧ r = t then 1 else 0 := by
        rw [Finset.mul_sum]
        rw [Matrix.single_apply] at hx
        simpa [mul_comm, mul_left_comm, eq_comm] using hx
      rw [← hx']
      field_simp
    ext p q
    let f : Fin m → Matrix (Fin n) (Fin n) ℂ := fun j => e j
    let g : Fin m → Matrix (Fin n) (Fin n) ℂ := fun j => e' j
    change (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) (s⁻¹ * a.trace)) p q =
      (∑ j, f j * a * g j) p q
    have hsum : (∑ j, f j * a * g j) p q = ∑ r, ∑ t, a r t * ∑ j, f j p r * g j t q := by
      simp only [Matrix.sum_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      rw [Finset.sum_comm (γ := Fin n) (f := fun r t => ∑ j, a r t * (f j p r * g j t q))]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hsum, Matrix.algebraMap_matrix_apply]
    by_cases hpq : p = q <;> simp [f, g, key, hpq, Matrix.trace, Finset.mul_sum, mul_comm]

theorem finrank_matrices : finrank ℂ (matrices n s hs).openAlgebra = n * n := by
  change finrank ℂ (Matrix (Fin n) (Fin n) ℂ) = _
  simp [Module.finrank_matrix]

theorem matrices_toClosed_one : (matrices n s hs).toClosed 1 = (s⁻¹ * n : ℂ) := by
  change s⁻¹ * (1 : Matrix (Fin n) (Fin n) ℂ).trace = _
  simp

/-- Example: the two by two matrices over a one-dimensional closed algebra, so that the open
algebra is not commutative and the order of the factors in the Cardy condition matters. -/
theorem exists_four_dimensional_over_scalars :
    ∃ K : KnowledgeableAlgebra.{0, 0} ℂ,
      finrank ℂ K.closedAlgebra = 1 ∧ finrank ℂ K.openAlgebra = 4 :=
  ⟨matrices 2 1 one_ne_zero, finrank_self ℂ, finrank_matrices 2 1 one_ne_zero⟩

/-- Conjugation by a permutation of the indices. -/
def reindex (σ : Equiv.Perm (Fin n)) : (matrices n s hs).Iso (matrices n s hs) where
  closedEquiv := AlgEquiv.refl
  openEquiv := Matrix.reindexAlgEquiv ℂ ℂ σ
  form_closedEquiv _ := rfl
  openCounit_openEquiv (a : Matrix (Fin n) (Fin n) ℂ) := by
    change s * (Matrix.reindexAlgEquiv ℂ ℂ σ a).trace = s * a.trace
    congr 1
    exact Equiv.sum_comp σ.symm fun i => a i i
  toOpen_comm (c : ℂ) := (Matrix.reindexAlgEquiv ℂ ℂ σ).commutes c

theorem reindex_openEquiv_ne : (reindex 2 1 one_ne_zero (Equiv.swap 0 1)).openEquiv ≠
    (refl (matrices 2 1 one_ne_zero)).openEquiv := fun h => by
  have h2 := congrArg (fun x : Matrix (Fin 2) (Fin 2) ℂ => x 0 0)
    (AlgEquiv.congr_fun h (Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) ℂ))
  change (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) ((Equiv.swap (0 : Fin 2) 1).symm 0)
    ((Equiv.swap (0 : Fin 2) 1).symm 0) = Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) 0 0 at h2
  simp at h2

/-- No open states and closed form `t` times the identity. -/
def closedOnly (t : ℂ) (ht : t ≠ 0) : KnowledgeableAlgebra.{0, 0} ℂ where
  closedAlgebra :=
    { carrier := ℂ
      form := t • LinearMap.id
      isFrobeniusForm := ⟨inferInstance, fun I hI => (Submodule.eq_bot_iff I).2 fun x hx => by
        simpa [ht] using hI x hx⟩ }
  openAlgebra := Fin 0 → ℂ
  openCounit := 0
  isNondegenerateTrace :=
    { map_commutator := fun _ _ => rfl
      bijective := ⟨fun _ _ _ => Subsingleton.elim _ _, fun f =>
        ⟨0, LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero]⟩⟩ }
  toOpen := AlgHom.pi (A := fun _ : Fin 0 => ℂ) fun i => i.elim0
  central _ _ := Subsingleton.elim _ _
  toClosed := 0
  adjoint_spec a c := by
    change t * ((0 : ℂ) * c) = 0
    rw [zero_mul, mul_zero]
  cardy _ _ _ _ _ := Subsingleton.elim _ _

theorem closedOnly_not_iso :
    IsEmpty ((closedOnly 1 one_ne_zero).Iso (closedOnly 2 two_ne_zero)) := by
  refine ⟨fun i => ?_⟩
  have h := form_one_eq _ i
  change (2 : ℂ) * 1 = 1 * 1 at h
  norm_num at h

end Matrices

end Tests

end OpenClosed.KnowledgeableAlgebraSanity
