import Canon.AlgebraicTopology.TQFT.OpenClosed.LinearTheory
import Canon.AlgebraicTopology.TQFT.OpenClosed.FieldTheory.Widening.BraneAnnulus
import Canon.AlgebraicTopology.TQFT.OpenClosed.FieldTheory.Widening.Disc
import Canon.AlgebraicTopology.TQFT.OpenClosed.LinearTheory.Widening.PantsHalfTurn
import Canon.Lemmas.OpenClosedTFT.Colourings
import Canon.Lemmas.OpenClosedTFT.PlanarUnion
import Canon.Lemmas.OpenClosedTFT.ScalarTheory
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.StdBasis

/-!
Tests for open-closed topological field theories over a field: the theory of colourings, that is
of the Frobenius algebra of functions on a finite set, its values on annuli with and without
incoming boundary, its values on strips with open string boundaries, consequences of the laws,
among them that the pants multiply the states of the circle commutatively, and the graded theory
that an ungraded one over the complex numbers gives.
-/

noncomputable section

namespace OpenClosedLinearTFT.Sanity

open Set TensorProduct OpenClosedBorderedSurface OpenClosedTopologicalFieldTheory OpenClosedAnnulus
open Surface.CutExamples OpenClosedHalfStrip

section Colouring

variable (k : Type) [Field k] {X : Type} [Fintype X] [DecidableEq X] {L : Type}

/-- The basis tensor of a list of colours. -/
def basisTensor {m : ℕ} (a : Fin m → X) : ⨂[k] _ : Fin m, (X → k) :=
  ⨂ₜ[k] i, Pi.single (a i) (1 : k)

/-- The coordinate of a tensor at a list of colours. -/
def coord {m : ℕ} (a : Fin m → X) : (⨂[k] _ : Fin m, (X → k)) →ₗ[k] k :=
  PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebra k (Fin m) k).compLinearMap fun i => LinearMap.proj (a i))

omit [Fintype X] in
/-- The coordinates of a basis tensor. -/
theorem coord_basisTensor {m : ℕ} (a b : Fin m → X) :
    coord k a (basisTensor k b) = if a = b then 1 else 0 := by
  simp only [coord, basisTensor, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, LinearMap.proj_apply, Pi.single_apply, Finset.prod_boole,
    Finset.mem_univ, true_implies, funext_iff]

/-- Linear maps that agree on basis tensors are equal. -/
theorem ext_basis {M : Type*} [AddCommGroup M] [Module k M] {m : ℕ}
    {f g : (⨂[k] _ : Fin m, (X → k)) →ₗ[k] M}
    (h : ∀ a : Fin m → X, f (basisTensor k a) = g (basisTensor k a)) : f = g := by
  refine PiTensorProduct.ext (Module.Basis.ext_multilinear (fun _ => Pi.basisFun k X) fun a => ?_)
  simpa [basisTensor] using h a

/-- The linear map with a given matrix of numbers. -/
def matrixMap {m n : ℕ} (M : (Fin m → X) → (Fin n → X) → ℕ) :
    (⨂[k] _ : Fin m, (X → k)) →ₗ[k] ⨂[k] _ : Fin n, (X → k) :=
  ∑ a, (coord k a).smulRight (∑ b, (M a b : k) • basisTensor k b)

/-- The matrix map on a basis tensor. -/
theorem matrixMap_basisTensor {m n : ℕ} (M : (Fin m → X) → (Fin n → X) → ℕ) (a : Fin m → X) :
    matrixMap k M (basisTensor k a) = ∑ b, (M a b : k) • basisTensor k b := by
  simp [matrixMap, LinearMap.sum_apply, coord_basisTensor, ite_smul]

omit [Fintype X] in
/-- Reordering the factors of a basis tensor reorders the colours. -/
theorem reindex_basisTensor {m : ℕ} (σ : Equiv.Perm (Fin m)) (a : Fin m → X) :
    PiTensorProduct.reindex k (fun _ : Fin m => X → k) σ.symm (basisTensor k a) =
      basisTensor k (a ∘ σ) := by
  rw [basisTensor, PiTensorProduct.reindex_tprod]
  rfl

omit [Fintype X] in
/-- Joining two basis tensors joins the lists of colours. -/
theorem join_basisTensor {m₁ m₂ : ℕ} (a₁ : Fin m₁ → X) (a₂ : Fin m₂ → X) :
    PiTensorProduct.reindex k (fun _ : Fin m₁ ⊕ Fin m₂ => X → k) finSumFinEquiv
        (PiTensorProduct.tmulEquivDep k (fun _ : Fin m₁ ⊕ Fin m₂ => X → k)
          (basisTensor k a₁ ⊗ₜ[k] basisTensor k a₂)) =
      basisTensor k (Fin.append a₁ a₂) := by
  rw [basisTensor, basisTensor]
  erw [PiTensorProduct.tmulEquivDep_apply, PiTensorProduct.reindex_tprod]
  refine congrArg (PiTensorProduct.tprod k) (funext fun i => ?_)
  induction i using Fin.addCases with
  | left i => simp
  | right i => simp

variable {S : OpenClosedBorderedSurface.{0} L}

omit [Fintype X] [DecidableEq X] in
/-- Listing the incoming string boundaries in another order permutes their colours. -/
theorem colouringCount_comp_in {m n : ℕ} (inc : Fin m → Fin S.n) (out : Fin n → Fin S.n)
    (σ : Equiv.Perm (Fin m)) (a : Fin m → X) (b : Fin n → X) :
    colouringCount S (fun i => inc (σ i)) out (a ∘ σ) b = colouringCount S inc out a b := by
  refine Nat.card_congr (Equiv.subtypeEquivRight fun f => and_congr_left fun _ => ?_)
  refine ⟨fun h j x hx => ?_, fun h j => h (σ j)⟩
  have := h (σ.symm j) x (by simpa using hx)
  simpa using this

variable (X L)

/-- **The theory of colourings.** Every sector has the functions on `X`; a surface counts the
locally constant maps to `X` with given colours on its string boundaries. -/
def colouring : OpenClosedLinearTFT.{0} k L where
  H _ := X → k
  map {_ _ _ _} S {inc out} _ := matrixMap k (colouringCount S inc out)
  map_congr _ _ he := congrArg (matrixMap k) (funext₂ fun a b =>
    colouringCount_of_isEquivalent he a b)
  map_sewing {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _ _ _ hs := by
    refine ext_basis k fun a => ?_
    simp only [LinearMap.comp_apply, matrixMap_basisTensor, map_sum, map_smul, Finset.smul_sum,
      smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [colouringCount_of_isSewing hs a c, Nat.cast_sum, Finset.sum_smul]
    simp
  map_identity _ hS := by
    refine ext_basis k fun a => ?_
    simp [matrixMap_basisTensor, colouringCount_of_isIdentity hS, ite_smul]
  map_reorder_in {_ _ _ _ _ inc out} σ _ _ := by
    refine ext_basis k fun a => ?_
    erw [LinearMap.comp_apply, LinearEquiv.coe_coe, reindex_basisTensor k σ a,
      matrixMap_basisTensor, matrixMap_basisTensor]
    exact Finset.sum_congr rfl fun b _ => by rw [colouringCount_comp_in inc out σ a b]
  map_reorder_out {_ _ _ _ _ inc out} τ _ _ := by
    refine ext_basis k fun a => ?_
    erw [LinearMap.comp_apply, matrixMap_basisTensor, matrixMap_basisTensor, map_sum]
    refine (Equiv.sum_comp (Equiv.arrowCongr τ.symm (Equiv.refl X)) _).symm.trans
      (Finset.sum_congr rfl fun b _ => ?_)
    rw [map_smul]
    erw [LinearEquiv.coe_coe, reindex_basisTensor k τ b]
    rw [← colouringCount_comp_out inc out τ a b]
    rfl
  map_union {m₁ n₁ m₂ n₂ _ _ _ _ _ _ _ inc₁ out₁ inc₂ out₂ inc out} _ _ _ hu := by
    refine TensorProduct.ext (ext_basis k fun a₁ => ext_basis k fun a₂ => ?_)
    change matrixMap k (colouringCount _ inc out)
        (PiTensorProduct.reindex k (fun _ : Fin m₁ ⊕ Fin m₂ => X → k) finSumFinEquiv
          (PiTensorProduct.tmulEquivDep k (fun _ : Fin m₁ ⊕ Fin m₂ => X → k)
            (basisTensor k a₁ ⊗ₜ[k] basisTensor k a₂))) =
      PiTensorProduct.reindex k (fun _ : Fin n₁ ⊕ Fin n₂ => X → k) finSumFinEquiv
        (PiTensorProduct.tmulEquivDep k (fun _ : Fin n₁ ⊕ Fin n₂ => X → k)
          (matrixMap k (colouringCount _ inc₁ out₁) (basisTensor k a₁) ⊗ₜ[k]
            matrixMap k (colouringCount _ inc₂ out₂) (basisTensor k a₂)))
    erw [join_basisTensor k a₁ a₂, matrixMap_basisTensor, matrixMap_basisTensor,
      matrixMap_basisTensor]
    simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, map_smul]
    rw [← (Fin.appendEquiv (α := X) n₁ n₂).sum_comp, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    simp only [Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun b₂ _ => Finset.sum_congr rfl fun b₁ _ => ?_
    erw [join_basisTensor k b₁ b₂]
    simp [Fin.appendEquiv, colouringCount_of_isFreeUnion hu a₁ a₂ b₁ b₂, mul_comm]

end Colouring


section Surfaces

variable {L : Type}

/-- An annulus with two outgoing circles and no incoming boundary is in the domain of a
theory. -/
theorem isEnumeration_twoOutgoing :
    IsEnumeration (twoCircles ![false, false] (![none, none] : Fin 2 → Option L))
      (fun _ => none) (fun _ => none) (Fin.elim0 : Fin 0 → Fin 2) (id : Fin 2 → Fin 2) :=
  isEnumeration_twoCircles _ _ _ _ (fun i => i.elim0) Function.injective_id (fun i => i.elim0)
    (fun j => by fin_cases j <;> exact ⟨rfl, rfl⟩)
    (fun k _ hk => by fin_cases k <;> simp at hk) fun k _ _ => ⟨k, rfl⟩

/-- A circle piece of the disjoint union of two annuli with outgoing circles runs against the
boundary. -/
theorem isString_twoAnnuliOut (k : Fin (2 + 2)) {e : Bool} {s : Option (L × L)}
    (h : IsString (disjointUnion (twoCircles ![false, false] (![none, none] : Fin 2 → Option L))
      (twoCircles ![false, false] (![none, none] : Fin 2 → Option L))) e s k) : e = false := by
  obtain ⟨-, hd, -⟩ := h
  fin_cases k <;> exact (show false = e from hd).symm

/-- The disjoint union of two annuli with outgoing circles has four outgoing circles. -/
theorem isEnumeration_twoAnnuliOut :
    IsEnumeration (disjointUnion (twoCircles ![false, false] (![none, none] : Fin 2 → Option L))
        (twoCircles ![false, false] (![none, none] : Fin 2 → Option L)))
      (fun i => Sum.elim (fun _ : Fin 0 => none) (fun _ : Fin 0 => none)
        (finSumFinEquiv.symm i))
      (fun j => Sum.elim (fun _ : Fin 2 => none) (fun _ : Fin 2 => none)
        (finSumFinEquiv.symm j))
      (unionList (Fin.elim0 : Fin 0 → Fin 2) (Fin.elim0 : Fin 0 → Fin 2))
      (unionList (id : Fin 2 → Fin 2) (id : Fin 2 → Fin 2)) := by
  obtain ⟨-, -, -, h, -, -⟩ := isEnumeration_twoOutgoing (L := L)
  have hout : ∀ k, k ∈ range (unionList
      (S₁ := twoCircles ![false, false] (![none, none] : Fin 2 → Option L))
      (S₂ := twoCircles ![false, false] (![none, none] : Fin 2 → Option L))
      (id : Fin 2 → Fin 2) (id : Fin 2 → Fin 2)) := by
    intro k
    induction k using Fin.addCases with
    | left l => exact mem_range_unionList_left ⟨l, rfl⟩
    | right l => exact mem_range_unionList_right ⟨l, rfl⟩
  refine ⟨injective_unionList (fun i => i.elim0) (fun i => i.elim0),
    injective_unionList Function.injective_id Function.injective_id, fun i => i.elim0, fun j => ?_,
    fun k s hk => absurd (isString_twoAnnuliOut k hk) Bool.noConfusion, fun k _ _ => hout k⟩
  induction j using Fin.addCases with
  | left l =>
    simpa [unionList] using (isString_disjointUnion_left
      (S₂ := twoCircles ![false, false] (![none, none] : Fin 2 → Option L)) (h l))
  | right l =>
    simp only [unionList, Fin.append_right, finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr]
    exact isString_disjointUnion_right
      (S₁ := twoCircles ![false, false] (![none, none] : Fin 2 → Option L)) (h l)

/-- **A theory with values that see the surface.** There is a theory with two-dimensional spaces
in which the annulus with two outgoing circles, which has no incoming boundary, gives the
copairing of the functions on two points. -/
theorem exists_copairing (L : Type) :
    ∃ (T : OpenClosedLinearTFT.{0} ℚ L) (e : T.H none ≃ₗ[ℚ] (Bool → ℚ)),
      (∀ s, Module.finrank ℚ (T.H s) = 2) ∧
      T.map (twoCircles ![false, false] (![none, none] : Fin 2 → Option L))
          isEnumeration_twoOutgoing (⨂ₜ[ℚ] i : Fin 0, i.elim0) =
        ∑ x : Bool, ⨂ₜ[ℚ] _ : Fin 2, e.symm (Pi.single x 1) := by
  refine ⟨colouring ℚ Bool L, LinearEquiv.refl _ _, fun s => ?_, ?_⟩
  · exact (Module.finrank_fintype_fun_eq_card ℚ).trans rfl
  set S := twoCircles ![false, false] (![none, none] : Fin 2 → Option L)
  have : PreconnectedSpace S.W := inferInstanceAs (PreconnectedSpace Annulus)
  have he : (⨂ₜ[ℚ] i : Fin 0, (i.elim0 : Bool → ℚ)) =
      basisTensor ℚ (Fin.elim0 : Fin 0 → Bool) :=
    congrArg (PiTensorProduct.tprod ℚ) (funext fun i => i.elim0)
  change matrixMap ℚ (colouringCount S (Fin.elim0 : Fin 0 → Fin 2) (id : Fin 2 → Fin 2)) _ = _
  erw [he, matrixMap_basisTensor]
  obtain ⟨x₀, hx₀⟩ := (isConnected_carrier S (0 : Fin 2)).nonempty
  obtain ⟨x₁, hx₁⟩ := (isConnected_carrier S (1 : Fin 2)).nonempty
  have hval : ∀ b : Fin 2 → Bool,
      colouringCount S (Fin.elim0 : Fin 0 → Fin 2) (id : Fin 2 → Fin 2) Fin.elim0 b =
        if b 0 = b 1 then 1 else 0 := by
    intro b
    by_cases h : b 0 = b 1
    · rw [if_pos h]
      refine Nat.card_eq_one_iff_unique.2
        ⟨⟨fun f g => Subtype.ext (LocallyConstant.ext fun z => ?_)⟩,
          ⟨⟨LocallyConstant.const _ (b 0), fun i => i.elim0, fun j z _ => ?_⟩⟩⟩
      · exact ((f.1.isLocallyConstant.apply_eq_of_preconnectedSpace z x₀).trans
          (f.2.2 0 x₀ hx₀)).trans ((g.1.isLocallyConstant.apply_eq_of_preconnectedSpace z x₀).trans
          (g.2.2 0 x₀ hx₀)).symm
      · fin_cases j
        exacts [rfl, h]
    · rw [if_neg h]
      have : IsEmpty {f : LocallyConstant S.W Bool //
          HasBoundaryValues f (Fin.elim0 : Fin 0 → Fin 2) (Fin.elim0 : Fin 0 → Bool) ∧
            HasBoundaryValues f (id : Fin 2 → Fin 2) b} :=
        ⟨fun f => h ((f.2.2 0 x₀ hx₀).symm.trans
          ((f.1.isLocallyConstant.apply_eq_of_preconnectedSpace x₀ x₁).trans (f.2.2 1 x₁ hx₁)))⟩
      exact Nat.card_of_isEmpty
  simp only [hval, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_smul, one_smul, zero_smul]
  rw [← (finTwoArrowEquiv Bool).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact congrArg (PiTensorProduct.tprod ℚ) (funext fun i => by fin_cases i <;> rfl)

/-- **A non-example.** No theory kills the cylinder unless its space of the circle is zero, so
the assignment of zero to every surface on non-zero spaces is no theory. -/
theorem map_cylinder_ne_zero (L : Type) :
    ∃ (S : OpenClosedBorderedSurface.{0} L) (inc out : Fin 1 → Fin S.n)
      (h : IsEnumeration S (fun _ => none) (fun _ => none) inc out),
      Nonempty (S.W ≃ₜ Circle × unitInterval) ∧
      ∀ T : OpenClosedLinearTFT.{0} ℚ L, Nontrivial (T.H none) →
        T.map S h = LinearMap.id ∧ T.map S h ≠ 0 := by
  refine ⟨twoCircles ![true, false] ![none, none], (![0] : Fin 1 → Fin 2), (![1] : Fin 1 → Fin 2),
    isEnumeration_cylinder, ⟨annulusHomeomorph⟩, fun T hT => ?_⟩
  have hid := T.map_identity isEnumeration_cylinder ⟨fun _ => univ, fun _ => isClopen_univ,
    fun i j hij => absurd (Subsingleton.elim i j) hij, iUnion_const _,
    fun i => ⟨subset_univ _, subset_univ _,
      ⟨(Homeomorph.Set.univ _).trans annulusHomeomorph⟩⟩⟩
  refine ⟨hid, fun h0 => ?_⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : T.H none)
  have := LinearMap.congr_fun (hid.symm.trans h0)
    ((PiTensorProduct.subsingletonEquiv (0 : Fin 1)).symm x)
  exact hx (by simpa using congrArg (PiTensorProduct.subsingletonEquiv (0 : Fin 1)) this)

/-- **Disjoint union.** In every theory the two annuli with outgoing circles give the tensor
product of the vector of one annulus with itself. -/
theorem map_twoAnnuliOut (T : OpenClosedLinearTFT.{0} ℚ Unit)
    (h₁ : IsEnumeration (twoCircles ![false, false] (![none, none] : Fin 2 → Option Unit))
      (fun _ => none) (fun _ => none) (Fin.elim0 : Fin 0 → Fin 2) (id : Fin 2 → Fin 2))
    (h : IsEnumeration (disjointUnion
        (twoCircles ![false, false] (![none, none] : Fin 2 → Option Unit))
        (twoCircles ![false, false] (![none, none] : Fin 2 → Option Unit)))
      (fun i => Sum.elim (fun _ : Fin 0 => none) (fun _ : Fin 0 => none)
        (finSumFinEquiv.symm i))
      (fun j => Sum.elim (fun _ : Fin 2 => none) (fun _ : Fin 2 => none)
        (finSumFinEquiv.symm j))
      (unionList (Fin.elim0 : Fin 0 → Fin 2) (Fin.elim0 : Fin 0 → Fin 2))
      (unionList (id : Fin 2 → Fin 2) (id : Fin 2 → Fin 2))) :
    (T.map (disjointUnion (twoCircles ![false, false] (![none, none] : Fin 2 → Option Unit))
        (twoCircles ![false, false] (![none, none] : Fin 2 → Option Unit)))
        h
      (PiTensorProduct.reindex ℚ
        (fun i => T.H (Sum.elim (fun _ : Fin 0 => none) (fun _ : Fin 0 => none) i)) finSumFinEquiv
        (PiTensorProduct.tmulEquivDep ℚ
          (fun i => T.H (Sum.elim (fun _ : Fin 0 => none) (fun _ : Fin 0 => none) i))
          ((⨂ₜ[ℚ] i : Fin 0, i.elim0) ⊗ₜ[ℚ] (⨂ₜ[ℚ] i : Fin 0, i.elim0))))) =
      PiTensorProduct.reindex ℚ
        (fun j => T.H (Sum.elim (fun _ : Fin 2 => none) (fun _ : Fin 2 => none) j)) finSumFinEquiv
        (PiTensorProduct.tmulEquivDep ℚ
          (fun j => T.H (Sum.elim (fun _ : Fin 2 => none) (fun _ : Fin 2 => none) j))
          (T.map _ h₁ (⨂ₜ[ℚ] i : Fin 0, i.elim0) ⊗ₜ[ℚ]
            T.map _ h₁ (⨂ₜ[ℚ] i : Fin 0, i.elim0))) :=
  LinearMap.congr_fun (T.map_union h₁ h₁ h (isFreeUnion_disjointUnion _ _ _ _))
    ((⨂ₜ[ℚ] i : Fin 0, i.elim0) ⊗ₜ[ℚ] (⨂ₜ[ℚ] i : Fin 0, i.elim0))

/-- **Sewing.** In every theory the annulus between two brane circles, which is sewn from its two
halves along a circle, gives the composite of the maps of the halves. -/
theorem map_twoBranes :
    ∀ (L : Type) (c : L) (T : OpenClosedLinearTFT.{0} ℚ L)
      (h : IsEnumeration (twoCircles ![true, true] ![some c, some c]) (fun _ : Fin 0 => none)
        (fun _ : Fin 0 => none) (Fin.elim0 : Fin 0 → Fin 2) (Fin.elim0 : Fin 0 → Fin 2))
      (h₂ : IsEnumeration (twoCircles ![true, true] ![none, some c]) (fun _ : Fin 1 => none)
        (fun _ : Fin 0 => none) (![0] : Fin 1 → Fin 2) (Fin.elim0 : Fin 0 → Fin 2))
      (h₁ : IsEnumeration (twoCircles ![true, false] ![some c, none]) (fun _ : Fin 0 => none)
        (fun _ : Fin 1 => none) (Fin.elim0 : Fin 0 → Fin 2) (![1] : Fin 1 → Fin 2)),
      T.map (twoCircles ![true, true] ![some c, some c]) h =
        T.map (twoCircles ![true, true] ![none, some c]) h₂ ∘ₗ
          T.map (twoCircles ![true, false] ![some c, none]) h₁ :=
  fun _ c T h h₂ h₁ => T.map_sewing h₁ h₂ h (isSewing_twoBranes c c true true)

/-- **Sewing of a theory that is no product.** In the theory of colourings by two colours the
annulus between two brane circles gives `2`, one for every colour of the middle circle, and each
half gives one to every colour. -/
theorem colouringCount_twoBranes (c : L) :
    colouringCount (X := Bool) (twoCircles ![true, true] ![some c, some c])
        (Fin.elim0 : Fin 0 → Fin 2) (Fin.elim0 : Fin 0 → Fin 2) Fin.elim0 Fin.elim0 = 2 ∧
      (∀ b : Fin 1 → Bool, colouringCount (twoCircles ![true, false] ![some c, none])
        (Fin.elim0 : Fin 0 → Fin 2) (![1] : Fin 1 → Fin 2) Fin.elim0 b = 1) ∧
      ∀ a : Fin 1 → Bool, colouringCount (twoCircles ![true, true] ![none, some c])
        (![0] : Fin 1 → Fin 2) (Fin.elim0 : Fin 0 → Fin 2) a Fin.elim0 = 1 := by
  refine ⟨?_, fun b => ?_, fun a => ?_⟩
  · set S := twoCircles ![true, true] ![some c, some c]
    have : PreconnectedSpace S.W := inferInstanceAs (PreconnectedSpace Annulus)
    obtain ⟨x, -⟩ := (isConnected_carrier S (0 : Fin 2)).nonempty
    exact (Nat.card_congr
      { toFun := fun f => f.1 x
        invFun := fun b => ⟨LocallyConstant.const _ b, fun i => i.elim0, fun i => i.elim0⟩
        left_inv := fun f => Subtype.ext (LocallyConstant.ext fun z =>
          f.1.isLocallyConstant.apply_eq_of_preconnectedSpace x z)
        right_inv := fun _ => rfl }).trans (Nat.card_eq_fintype_card.trans Fintype.card_bool)
  · set S := twoCircles ![true, false] ![some c, none]
    have : PreconnectedSpace S.W := inferInstanceAs (PreconnectedSpace Annulus)
    obtain ⟨x, hx⟩ := (isConnected_carrier S (1 : Fin 2)).nonempty
    refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun f g => Subtype.ext (LocallyConstant.ext fun z => ?_)⟩,
      ⟨⟨LocallyConstant.const _ (b 0), fun i => i.elim0,
        fun i _ _ => congrArg b (Subsingleton.elim 0 i)⟩⟩⟩
    exact ((f.1.isLocallyConstant.apply_eq_of_preconnectedSpace z x).trans (f.2.2 0 x hx)).trans
      ((g.1.isLocallyConstant.apply_eq_of_preconnectedSpace z x).trans (g.2.2 0 x hx)).symm
  · set S := twoCircles ![true, true] ![none, some c]
    have : PreconnectedSpace S.W := inferInstanceAs (PreconnectedSpace Annulus)
    obtain ⟨x, hx⟩ := (isConnected_carrier S (0 : Fin 2)).nonempty
    refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun f g => Subtype.ext (LocallyConstant.ext fun z => ?_)⟩,
      ⟨⟨LocallyConstant.const _ (a 0),
        fun i _ _ => congrArg a (Subsingleton.elim 0 i), fun i => i.elim0⟩⟩⟩
    exact ((f.1.isLocallyConstant.apply_eq_of_preconnectedSpace z x).trans (f.2.1 0 x hx)).trans
      ((g.1.isLocallyConstant.apply_eq_of_preconnectedSpace z x).trans (g.2.1 0 x hx)).symm

/-- The composite of the two halves in the theory of colourings by two colours is `2`. -/
theorem map_comp_colouring (c : L)
    (h : IsEnumeration (twoCircles ![true, true] ![some c, some c]) (fun _ : Fin 0 => none)
      (fun _ : Fin 0 => none) (Fin.elim0 : Fin 0 → Fin 2) (Fin.elim0 : Fin 0 → Fin 2)) :
    (colouring ℚ Bool L).map (twoCircles ![true, true] ![some c, some c]) h
        (basisTensor ℚ (Fin.elim0 : Fin 0 → Bool)) =
      (2 : ℚ) • basisTensor ℚ (Fin.elim0 : Fin 0 → Bool) := by
  change matrixMap ℚ (colouringCount _ _ _) _ = _
  erw [matrixMap_basisTensor,
    Fintype.sum_subsingleton _ (Fin.elim0 : Fin 0 → Bool), (colouringCount_twoBranes c).1]
  rfl

/-- **Symmetry.** In every theory an identity surface whose outgoing boundaries are listed in
another order gives the same permutation of the tensor factors, the symmetry of vector spaces. -/
theorem map_identity_permuted {m : ℕ} {a : Fin m → Option (L × L)}
    {S : OpenClosedBorderedSurface.{0} L} {inc out : Fin m → Fin S.n}
    (T : OpenClosedLinearTFT.{0} ℚ L) (τ : Equiv.Perm (Fin m))
    (h : IsEnumeration S a a inc out) (hS : IsIdentity S a inc out)
    (h' : IsEnumeration S a (fun j => a (τ j)) inc fun j => out (τ j)) :
    T.map S h' = (PiTensorProduct.reindex ℚ (fun j => T.H (a j)) τ.symm).toLinearMap := by
  rw [T.map_reorder_out τ h h', T.map_identity h hS, LinearMap.comp_id]

/-- **Symmetry at the incoming end.** In every theory, listing both ends of an identity surface in
the same new order gives the identity again: the two permutations of the factors cancel. -/
theorem map_identity_permuted_both {m : ℕ} {a : Fin m → Option (L × L)}
    {S : OpenClosedBorderedSurface.{0} L} {inc out : Fin m → Fin S.n}
    (T : OpenClosedLinearTFT.{0} ℚ L) (σ : Equiv.Perm (Fin m))
    (h : IsEnumeration S a a inc out) (hS : IsIdentity S a inc out)
    (h₁ : IsEnumeration S a (fun j => a (σ j)) inc fun j => out (σ j))
    (h₂ : IsEnumeration S (fun i => a (σ i)) (fun j => a (σ j)) (fun i => inc (σ i))
      fun j => out (σ j)) :
    T.map S h₂ = LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := (PiTensorProduct.reindex ℚ (fun i => T.H (a i)) σ.symm).surjective x
  exact (LinearMap.congr_fun (T.map_reorder_in σ h₁ h₂) y).trans
    (LinearMap.congr_fun (map_identity_permuted T σ h hS h₁) y)

/-- **The product of the circle is commutative.** In every theory the pants with two incoming
circles and one outgoing circle multiply the states of the circle commutatively: a half turn of
the pants exchanges the incoming circles. -/
theorem map_pants_comm {k : Type} [Field k] (T : OpenClosedLinearTFT.{0} k L) (x y : T.H none) :
    T.map (OpenClosedPants.pants L ![true, true, false]) OpenClosedPants.isEnumeration_pants
        (⨂ₜ[k] i, ![x, y] i) =
      T.map (OpenClosedPants.pants L ![true, true, false]) OpenClosedPants.isEnumeration_pants
        (⨂ₜ[k] i, ![y, x] i) := by
  have h := LinearMap.congr_fun (T.map_reorder_in (Equiv.swap 0 1)
    OpenClosedPants.isEnumeration_pants OpenClosedPants.isEnumeration_pants_swap)
    (⨂ₜ[k] i, ![x, y] i)
  rw [← T.map_congr OpenClosedPants.isEnumeration_pants OpenClosedPants.isEnumeration_pants_swap
    OpenClosedPants.isEquivalent_pants_swap, LinearMap.comp_apply, LinearEquiv.coe_coe,
    PiTensorProduct.reindex_tprod] at h
  rw [← h]
  refine congrArg _ (congrArg _ (funext fun i => ?_))
  fin_cases i <;> rfl

end Surfaces

section OpenStrings

variable {L : Type}

/-- **Open strings.** In every theory the half-strip between the branes `a` and `b`, with one
incoming and one outgoing interval of the sector `(b, a)`, gives the identity of the space of this
sector. -/
theorem map_halfStrip (a b : L) (T : OpenClosedLinearTFT.{0} ℚ L) :
    T.map (strip a b ![true, false]) (isEnumeration_strip_identity a b) = LinearMap.id := by
  obtain ⟨e⟩ := nonempty_homeomorph_square
  exact T.map_identity _ ⟨fun _ => univ, fun _ => isClopen_univ,
    fun i j h => absurd (Subsingleton.elim i j) h, iUnion_const _,
    fun _ => ⟨subset_univ _, subset_univ _, ⟨(Homeomorph.Set.univ _).trans e⟩⟩⟩

/-- **The pairing of open strings.** In the theory of colourings by two colours the strip with two
incoming intervals, of the opposite sectors `(b, a)` and `(a, b)`, pairs two colours by the
Kronecker delta. -/
theorem map_openPairing (a b : L) (x : Fin 2 → Bool) :
    (colouring ℚ Bool L).map (strip a b ![true, true])
        (isEnumeration_strip_incoming a b (fun i => i.elim0)) (basisTensor ℚ x) =
      (if x 0 = x 1 then (1 : ℚ) else 0) • basisTensor ℚ (Fin.elim0 : Fin 0 → Bool) := by
  set S := strip a b ![true, true]
  have : PreconnectedSpace S.W := inferInstanceAs (PreconnectedSpace (Manifold.ClosedBall 2))
  obtain ⟨z₀, hz₀⟩ := (isConnected_carrier S (0 : Fin 4)).nonempty
  obtain ⟨z₁, hz₁⟩ := (isConnected_carrier S (2 : Fin 4)).nonempty
  change matrixMap ℚ (colouringCount S (![0, 2] : Fin 2 → Fin 4) (Fin.elim0 : Fin 0 → Fin 4)) _ = _
  erw [matrixMap_basisTensor, Fintype.sum_subsingleton _ (Fin.elim0 : Fin 0 → Bool)]
  congr 1
  by_cases h : x 0 = x 1
  · rw [if_pos h, ← Nat.cast_one (R := ℚ)]
    refine congrArg Nat.cast (Nat.card_eq_one_iff_unique.2
      ⟨⟨fun f g => Subtype.ext (LocallyConstant.ext fun z => ?_)⟩,
        ⟨⟨LocallyConstant.const _ (x 0), fun j z _ => ?_, fun j => j.elim0⟩⟩⟩)
    · exact ((f.1.isLocallyConstant.apply_eq_of_preconnectedSpace z z₀).trans
        (f.2.1 0 z₀ hz₀)).trans ((g.1.isLocallyConstant.apply_eq_of_preconnectedSpace z z₀).trans
        (g.2.1 0 z₀ hz₀)).symm
    · fin_cases j
      exacts [rfl, h]
  · rw [if_neg h, ← Nat.cast_zero (R := ℚ)]
    refine congrArg Nat.cast (Nat.card_eq_zero.2 (Or.inl ⟨fun f => h ?_⟩))
    exact ((f.2.1 0 z₀ hz₀).symm.trans
      (f.1.isLocallyConstant.apply_eq_of_preconnectedSpace z₀ z₁)).trans (f.2.1 1 z₁ hz₁)

end OpenStrings

section Graded

variable {L : Type}

/-- The graded permutation of even vectors is the plain one. -/
theorem gradedReindex_even {n : ℕ} {V : Fin n → Type} [∀ i, AddCommGroup (V i)]
    [∀ i, Module ℂ (V i)] (σ : Equiv.Perm (Fin n)) :
    gradedReindex (fun i => evenGrading (V i)) σ =
      (PiTensorProduct.reindex ℂ V σ.symm).toLinearMap := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
  rw [LinearMap.compMultilinearMap_apply, LinearMap.compMultilinearMap_apply,
    gradedReindex_tprod (fun i => evenGrading (V i)) σ (d := fun _ => 0)
      (fun i => Submodule.mem_top), koszulSign_zero, one_smul, LinearEquiv.coe_coe,
    PiTensorProduct.reindex_tprod]
  rfl

/-- **The link with graded theories.** A theory over the complex numbers is, with all vectors
even, an open-closed topological field theory in the sense of Lazaroiu's axioms. -/
def toGraded (T : OpenClosedLinearTFT.{0} ℂ L) : OpenClosedTopologicalFieldTheory.{0} L where
  H := T.H
  grading s := evenGrading (T.H s)
  Φ {_ _ _ _} S {_ _} h := T.map S h
  Φ_congr h h' he := T.map_congr h h' he
  union h₁ h₂ h hS := ⟨0, hasDegree_zero_of_even _ _ (fun _ => rfl) (fun _ => rfl) _, by
    rw [ComplementaryLemmas.OpenClosedTFT.signOperator_zero]
    exact .inl (T.map_union h₁ h₂ h hS)⟩
  degree_one _ _ _ := hasDegree_zero_of_even _ _ (fun _ => rfl) (fun _ => rfl) _
  degree_metric _ := ⟨0, hasDegree_zero_of_even _ _ (fun _ => rfl) (fun _ => rfl) _⟩
  sewing h₁ h₂ h hs := .inl (T.map_sewing h₁ h₂ h hs)
  perm_in σ h h' _ := by rw [gradedReindex_even]; exact .inl (T.map_reorder_in σ h h')
  perm_out τ h h' _ := by rw [gradedReindex_even]; exact .inl (T.map_reorder_out τ h h')
  normalization h hS := T.map_identity h hS

/-- The graded theory has the maps of the ungraded one and no odd vector. -/
theorem toGraded_grading (T : OpenClosedLinearTFT.{0} ℂ L) (s : Option (L × L)) :
    (toGraded T).H s = T.H s ∧ ((toGraded T).grading s).part 1 = ⊥ :=
  ⟨rfl, rfl⟩

end Graded

end OpenClosedLinearTFT.Sanity

end
