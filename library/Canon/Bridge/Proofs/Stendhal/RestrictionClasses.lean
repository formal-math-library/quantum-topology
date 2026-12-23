/-
Restriction along an added black strand on Grothendieck groups.
-/
import Canon.Bridge.Proofs.Stendhal.InductionClasses
import Canon.Lemmas.GradedModule.InduceAdjunction
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Action.Restriction

/-!
# Restriction along an added black strand on Grothendieck groups

When the functor `E_j`, shifted restriction along the homomorphism that adds a black strand with
label `j`, carries a projective module to a projective module, the class of the image is the
action of `E_j` on the class, for a map that sends the classes of triples to standard vectors:
against the projective module of a triple, maps into the restriction are maps out of the
projective module of the lengthened triple, and the twisted Shapovalov form turns `F_j` into a
multiple of `E_j`.

## Main statements

* `KLR.TensorProductAlgebra.isEulerForm_restrict`: Frobenius reciprocity for the Euler form.
* `KLR.TensorProductAlgebra.map_k0OtherEquiv_restriction`: the classes are acted on by `E_j`.
-/

noncomputable section

universe u v

open scoped DirectSum RatFunc

open CategoryTheory

namespace IdemModule.Datum

variable {A : Type u} [Ring A] {σ : Type v} [SetLike σ A] [AddSubgroupClass σ A] {𝒜 : ℤ → σ}
  [GradedRing 𝒜] {ι : Type} [Fintype ι]

/-- The module of an idempotent matrix with the grading shifted up by `a` is that of the matrix
with all shifts raised by `a`. -/
theorem nonempty_shift_module_iso (a : ℤ) (P : Datum 𝒜 ι) :
    Nonempty (P.module⟦a⟧ ≅ (P.shiftBy a).module) :=
  ⟨GradedModuleCatB.isoOfLinearEquiv (M := P.module.shift a) (N := (P.shiftBy a).module)
    (LinearEquiv.refl A (carrier P.matrix)) fun n x =>
      forall_congr' fun i => by
        rw [show n - a - P.shift i = n - (P.shift i + a) by ring]
        rfl⟩

end IdemModule.Datum

namespace IdemModule.Datum

variable {k : Type v} [Field k] {A B : Type u} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} [GradedRing 𝒜] {ℬ : ℤ → Submodule k B} [GradedRing ℬ]

/-- Maps of degree `n` out of the module of the image of an idempotent matrix are maps into the
restriction out of the module of the matrix. -/
theorem finrank_shift_map_hom (φ : A →ₙ+* B) (hφ : ∀ n, ∀ a ∈ 𝒜 n, φ a ∈ ℬ n)
    (hk : ∀ (c : k) (a : A), φ (c • a) = c • φ a) {ι : Type} [Fintype ι] (P : Datum 𝒜 ι)
    (n : ℤ) (M : GradedModuleCatB ℬ) :
    Module.finrank k ((P.map φ.toAddMonoidHom (map_mul φ) hφ).module⟦n⟧ ⟶ M) =
      Module.finrank k (P.module⟦n⟧ ⟶ (GradedModuleCatB.restrict φ hφ).obj M) := by
  obtain ⟨e₁⟩ := nonempty_shift_module_iso n P
  obtain ⟨e₂⟩ := GradedModuleCatB.nonempty_induce_module_iso φ hφ (P.shiftBy n)
  obtain ⟨e₃⟩ := nonempty_shift_module_iso n (P.map φ.toAddMonoidHom (map_mul φ) hφ)
  let e : (GradedModuleCatB.induce φ hφ).obj (P.module⟦n⟧) ≅
      (P.map φ.toAddMonoidHom (map_mul φ) hφ).module⟦n⟧ :=
    (GradedModuleCatB.induce φ hφ).mapIso e₁ ≪≫ e₂ ≪≫ e₃.symm
  rw [← (Linear.homCongr k e (Iso.refl M)).finrank_eq]
  exact GradedModuleCatB.finrank_induce_hom φ hφ hk (P.module⟦n⟧) M

end IdemModule.Datum

namespace Canon.QuantumGroup.HighestWeightTensor

open MulOpposite

variable {I : Type u} {D : CartanDatum I} {ℓ : ℕ} {n : Fin ℓ → I → ℕ}

/-- In the linear variable of the twisted form, `F i` on a standard vector of weight `c` at `i`
is adjoint to `q_i ^ (c - 1) E i`. -/
theorem quasiRTwistedForm_standardVector_F_smul (i : I) (l : List (Option I))
    (v : HighestWeightTensor D n) :
    quasiRTwistedForm D n v ((F i : QuantumGroup D.rootLattice qVar) • standardVector D n l) =
      (((qVar ^ D.d i) ^ (strandWeight D n l i - 1) : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
        quasiRTwistedForm D n ((E i : QuantumGroup D.rootLattice qVar) • v)
          (standardVector D n l) := by
  set c := strandWeight D n l i
  have hK : (K (-D.rootLattice.root i) : QuantumGroup D.rootLattice qVar) •
        standardVector D n (l ++ [some i]) =
      (((qVar ^ D.d i) ^ (-(c - 2)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        standardVector D n (l ++ [some i]) := by
    have h := congrArg (fun v => (((qVar ^ D.d i) ^ (-(c - 2)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
      (K (-D.rootLattice.root i) : QuantumGroup D.rootLattice qVar) • v)
      (Ki_smul_standardVector (D := D) i n (l ++ [some i]))
    rw [strandWeight_append_some, D.a_self] at h
    simp only [Ki_eq, ← mul_smul, K_mul_K, neg_add_cancel, K_zero, one_smul] at h
    rw [smul_comm (K (-D.rootLattice.root i) : QuantumGroup D.rootLattice qVar), smul_smul,
      ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_smul] at h
    exact h.symm
  have hE : quasiRTwistedForm D n ((E i : QuantumGroup D.rootLattice qVar) • v)
        (standardVector D n l) =
      (((qVar ^ D.d i) ^ (1 - c) : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
        quasiRTwistedForm D n v ((F i : QuantumGroup D.rootLattice qVar) •
            standardVector D n l) := by
    rw [quasiRTwistedForm_smul, tau_E, unop_op, smul_assoc, mul_smul, map_smul, smul_eq_mul,
      ← standardVector_append_some n l i, hK, map_smul, smul_eq_mul, ← mul_assoc, ← Units.val_mul,
      ← zpow_neg_one, ← zpow_add, show -1 + -(c - 2) = 1 - c by ring]
  rw [hE, ← mul_assoc, ← Units.val_mul, ← zpow_add, show c - 1 + (1 - c) = 0 by ring, zpow_zero,
    Units.val_one, one_mul]

end Canon.QuantumGroup.HighestWeightTensor

namespace KLR.TensorProductAlgebra

variable {I : Type u} [DecidableEq I] {C : QuantumGroup.CartanDatum I} {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) [hQ : Fact (IsParameterPolynomials C Q)] {l : ℕ}
  (lam : Fin l → I → ℕ)

/-- The Laurent series of a Laurent polynomial is its expansion. -/
theorem map_toLaurentSeries (p : LaurentPolynomial ℤ) :
    (KTheory.toLaurentSeries p).map (Int.castRingHom ℚ) = Canon.KLR.laurentExpansion p := by
  ext n
  rw [Canon.TensorProductAlgebra.coeff_laurentExpansion, HahnSeries.map_coeff]
  rfl

/-- The Euler form of this library read in `ℚ((q))` is that of the other part of the library with the
arguments exchanged. -/
theorem map_otherEulerForm
    (x y : ⨁ ν, KTheory.GradedK0 (grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν)) :
    (otherEulerForm (C := C) Q lam x y).map (Int.castRingHom ℚ) =
      Canon.TensorProductAlgebra.eulerSeries hQ.out.toOther lam (k0OtherEquiv Q lam y)
        (k0OtherEquiv Q lam x) :=
  map_toLaurentSeries _

/-- Restriction along the homomorphism that adds a black strand, without the shift of `E_j`. -/
abbrev restrictStrand (ν : Multiset I) (j : I) :
    GradedModuleCatB (grading C.pairing (fun i => (C.d i : ℤ)) Q lam (ν + {j})) ⥤
      GradedModuleCatB (grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν) :=
  GradedModuleCatB.restrict (A := TensorProductAlgebra Q lam ν)
    (B := TensorProductAlgebra Q lam (ν + {j})) (σ := Submodule k (TensorProductAlgebra Q lam ν))
    (τ := Submodule k (TensorProductAlgebra Q lam (ν + {j})))
    (𝒜 := grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν)
    (ℬ := grading C.pairing (fun i => (C.d i : ℤ)) Q lam (ν + {j})) (addStrand Q lam ν j)
    fun _ _ ha => addStrand_mem_grading Q lam j C.pairing (fun i => (C.d i : ℤ)) ha

/-- Frobenius reciprocity for the Euler form: against the projective module of a triple the
restriction pairs as the module pairs with that of the lengthened triple. -/
theorem isEulerForm_restrict
    {B : (⨁ ν, KTheory.GradedK0 (grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν)) →+
      (⨁ ν, KTheory.GradedK0 (grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν)) →+
        LaurentSeries ℤ}
    (hB : K0.IsEulerForm C.pairing (fun i => (C.d i : ℤ)) Q lam B)
    {ν : Multiset I} (j : I) (s : StendhalTriple lam ν)
    (M : GradedModuleCatB (grading C.pairing (fun i => (C.d i : ℤ)) Q lam (ν + {j})))
    (hM : GradedModuleCatB.isFGProjective _ M)
    (hR : GradedModuleCatB.isFGProjective _ ((restrictStrand (C := C) Q lam ν j).obj M)) :
    B (DirectSum.of (fun ν => KTheory.GradedK0 (grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν))
          ν (KTheory.SplitK0.of (projModule C.pairing (fun i => (C.d i : ℤ)) Q lam s)))
        (DirectSum.of _ ν (KTheory.GradedK0.of _ hR)) =
      B (DirectSum.of (fun ν => KTheory.GradedK0 (grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν))
          (ν + {j})
          (KTheory.SplitK0.of (projModule C.pairing (fun i => (C.d i : ℤ)) Q lam (s.addStrand j))))
        (DirectSum.of _ (ν + {j}) (KTheory.GradedK0.of M hM)) := by
  refine HahnSeries.ext (funext fun n => ?_)
  let φ : TensorProductAlgebra Q lam ν →ₙ+* TensorProductAlgebra Q lam (ν + {j}) :=
    addStrand Q lam ν j
  have hφ : ∀ n, ∀ a ∈ grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν n,
      φ a ∈ grading C.pairing (fun i => (C.d i : ℤ)) Q lam (ν + {j}) n :=
    fun _ _ ha => addStrand_mem_grading Q lam j _ _ ha
  let P : IdemModule.Datum (grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν) Unit :=
    IdemModule.Datum.single (idem Q lam s) (idem_mul_idem Q lam s)
      (idem_mem_grading C.pairing (fun i => (C.d i : ℤ)) Q lam s) 0
  let P' : IdemModule.Datum (grading C.pairing (fun i => (C.d i : ℤ)) Q lam (ν + {j})) Unit :=
    IdemModule.Datum.single (idem Q lam (s.addStrand j)) (idem_mul_idem Q lam (s.addStrand j))
      (idem_mem_grading C.pairing (fun i => (C.d i : ℤ)) Q lam (s.addStrand j)) 0
  have hP : P.map φ.toAddMonoidHom (map_mul φ) hφ = P' :=
    IdemModule.Datum.ext' rfl (Matrix.ext fun _ _ => addStrand_idem Q lam j s)
  have h₁ : KTheory.SplitK0.of (projModule C.pairing (fun i => (C.d i : ℤ)) Q lam s) =
      KTheory.GradedK0.of P.module P.obj.property := rfl
  have h₂ : KTheory.SplitK0.of
        (projModule C.pairing (fun i => (C.d i : ℤ)) Q lam (s.addStrand j)) =
      KTheory.GradedK0.of P'.module P'.obj.property := rfl
  rw [h₁, h₂, (hB.2 ν P.module _ P.obj.property hR n).2,
    (hB.2 (ν + {j}) P'.module M P'.obj.property hM n).2]
  have h := IdemModule.Datum.finrank_shift_map_hom φ hφ
    (fun c a => map_smul (addStrand Q lam ν j) c a) P n M
  rw [hP] at h
  exact congrArg Nat.cast h.symm

open scoped Classical in
/-- A linear map that sends the classes of triples to standard vectors turns the Euler form
against the projective module of a triple into the twisted form against its standard vector. -/
theorem quasiRTwistedForm_map_k0OtherEquiv_standardVector
    (η : Canon.TensorProductAlgebra.K0 hQ.out.toOther lam →ₗ[LaurentPolynomial ℤ]
      Canon.QuantumGroup.HighestWeightTensor C.toOther lam)
    (hη : ∀ (μ : I →₀ ℕ) (w : Canon.Stendhal.Triple μ l),
      η (Canon.TensorProductAlgebra.K0.of hQ.out.toOther lam
        (Canon.TensorProductAlgebra.projective hQ.out.toOther lam w)) =
        Canon.QuantumGroup.HighestWeightTensor.standardVector C.toOther lam w.val)
    {ν : Multiset I} (s : StendhalTriple lam ν)
    (x : ⨁ ν, KTheory.GradedK0 (grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν)) :
    ((Canon.QuantumGroup.HighestWeightTensor.quasiRTwistedForm C.toOther lam
        (η (k0OtherEquiv Q lam x))
        (Canon.QuantumGroup.HighestWeightTensor.standardVector C.toOther lam s.word) : RatFunc ℚ) :
          LaurentSeries ℚ) =
      (otherEulerForm (C := C) Q lam
        (DirectSum.of (fun ν => KTheory.GradedK0 (grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν))
          ν (KTheory.SplitK0.of (projModule C.pairing (fun i => (C.d i : ℤ)) Q lam s))) x).map
        (Int.castRingHom ℚ) := by
  obtain ⟨μ, rfl⟩ : ∃ μ, Finsupp.toMultiset μ = ν :=
    ⟨Multiset.toFinsupp ν, Multiset.toFinsupp_toMultiset ν⟩
  rw [map_otherEulerForm, k0OtherEquiv_projModule, Canon.TensorProductAlgebra.eulerSeries_eq_of_map
      _ lam (Canon.TensorProductAlgebra.map_classOfList_of_triples hη), hη,
    StendhalTriple.toTriple_val]

/-- The weight at `j` right of the strands of a triple. -/
theorem strandWeight_word {ν : Multiset I} (j : I) (s : StendhalTriple lam ν) :
    Canon.QuantumGroup.HighestWeightTensor.strandWeight C.toOther lam s.word j =
      ∑ m, (lam m j : ℤ) - (ν.map fun i => C.cartan j i).sum := by
  obtain ⟨μ, rfl⟩ : ∃ μ, Finsupp.toMultiset μ = ν :=
    ⟨Multiset.toFinsupp ν, Multiset.toFinsupp_toMultiset ν⟩
  have hr : Canon.QuantumGroup.HighestWeightTensor.redStrands s.word = l := by
    rw [← Canon.Stendhal.redCount_eq_redStrands]
    exact (s.toTriple rfl).redCount_eq
  rw [Canon.QuantumGroup.HighestWeightTensor.strandWeight, hr]
  congr 1
  · rw [Finset.sum_range]
    exact Finset.sum_congr rfl fun m _ => by
      simp [Canon.QuantumGroup.HighestWeightTensor.factorValue]
  · rw [← Multiset.sum_coe, ← Multiset.map_coe, StendhalTriple.coe_word, Multiset.map_add,
      Multiset.sum_add, Multiset.map_map, Multiset.map_replicate, Multiset.sum_replicate,
      Option.elim_none, smul_zero, add_zero]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun i _ => rfl)

/-- A linear map that sends the classes of triples to standard vectors carries the functor `E_j`
to the action of `E_j` wherever its value is finitely generated projective. -/
theorem map_k0OtherEquiv_restriction
    (η : Canon.TensorProductAlgebra.K0 hQ.out.toOther lam →ₗ[LaurentPolynomial ℤ]
      Canon.QuantumGroup.HighestWeightTensor C.toOther lam)
    (hη : ∀ (μ : I →₀ ℕ) (w : Canon.Stendhal.Triple μ l),
      η (Canon.TensorProductAlgebra.K0.of hQ.out.toOther lam
        (Canon.TensorProductAlgebra.projective hQ.out.toOther lam w)) =
        Canon.QuantumGroup.HighestWeightTensor.standardVector C.toOther lam w.val)
    (ν : Multiset I) (j : I)
    (M : GradedModuleCatB (grading C.pairing (fun i => (C.d i : ℤ)) Q lam (ν + {j})))
    (hM : GradedModuleCatB.isFGProjective _ M)
    (hR : GradedModuleCatB.isFGProjective _ ((restrictStrand (C := C) Q lam ν j).obj M))
    (hE : GradedModuleCatB.isFGProjective _
      ((restriction C.pairing (fun i => (C.d i : ℤ)) Q lam ν j).obj M)) :
    η (k0OtherEquiv Q lam
        (DirectSum.of (fun ν => KTheory.GradedK0 (grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν))
          ν (KTheory.GradedK0.of _ hE))) =
      Canon.QuantumGroup.HighestWeightTensor.raising C.toOther lam j
        (η (k0OtherEquiv Q lam (DirectSum.of
          (fun ν => KTheory.GradedK0 (grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν)) (ν + {j})
          (KTheory.GradedK0.of M hM)))) := by
  classical
  set a : ℤ := -(∑ m, (C.d j : ℤ) * (lam m j : ℤ) - (ν.map fun i => C.pairing j i).sum - C.d j)
    with ha
  set x := DirectSum.of (fun ν => KTheory.GradedK0 (grading C.pairing
      (fun i => (C.d i : ℤ)) Q lam ν))
    (ν + {j}) (KTheory.GradedK0.of M hM) with hx
  set y := DirectSum.of (fun ν => KTheory.GradedK0 (grading C.pairing
      (fun i => (C.d i : ℤ)) Q lam ν))
    ν (KTheory.GradedK0.of _ hE) with hy
  have hy' : y = (LaurentPolynomial.T a : LaurentPolynomial ℤ) • DirectSum.of
      (fun ν => KTheory.GradedK0 (grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν)) ν
      (KTheory.GradedK0.of _ hR) := by
    rw [hy, ← DirectSum.of_smul]
    exact congrArg _ (KTheory.GradedK0.T_smul_of_eq a hR).symm
  refine sub_eq_zero.1
    (Canon.QuantumGroup.HighestWeightTensor.eq_zero_of_quasiRTwistedForm_eq_zero fun z => ?_)
  have hz : z ∈ Submodule.span (RatFunc ℚ)
      (Set.range (Canon.QuantumGroup.HighestWeightTensor.standardVector C.toOther lam)) := by
    rw [Canon.QuantumGroup.HighestWeightTensor.span_standardVector]
    trivial
  induction hz using Submodule.span_induction with
  | zero => rw [map_zero]
  | add v w _ _ hv hw => rw [map_add, hv, hw, add_zero]
  | smul c v _ hv => rw [map_smul, hv, smul_zero]
  | mem v hv =>
    obtain ⟨L, rfl⟩ := hv
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
    by_cases hL : Canon.Stendhal.redCount L = l
    swap
    · rw [Canon.QuantumGroup.HighestWeightTensor.standardVector_eq_zero lam
        (by rwa [← Canon.Stendhal.redCount_eq_redStrands]), map_zero, map_zero]
    obtain ⟨μ, w, rfl⟩ := Canon.Stendhal.exists_triple_val.2 hL
    obtain ⟨s, hs⟩ : ∃ s : StendhalTriple lam (Finsupp.toMultiset μ), s.word = w.val :=
      ⟨_, StendhalTriple.word_tripleEquiv_symm rfl w⟩
    rw [← hs]
    apply (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)).injective
    change ((_ : RatFunc ℚ) : LaurentSeries ℚ) = ((_ : RatFunc ℚ) : LaurentSeries ℚ)
    rw [quasiRTwistedForm_map_k0OtherEquiv_standardVector Q lam η hη s y,
      hy', (isEulerForm_otherEulerForm (C := C) Q lam).T_smul_right]
    have hE' : Canon.QuantumGroup.HighestWeightTensor.quasiRTwistedForm C.toOther lam
          (Canon.QuantumGroup.HighestWeightTensor.raising C.toOther lam j
              (η (k0OtherEquiv Q lam x)))
          (Canon.QuantumGroup.HighestWeightTensor.standardVector C.toOther lam s.word) =
        (((Canon.qVar ^ (C.d j)) ^
            (1 - Canon.QuantumGroup.HighestWeightTensor.strandWeight C.toOther lam s.word j) :
              (RatFunc ℚ)ˣ) : RatFunc ℚ) *
          Canon.QuantumGroup.HighestWeightTensor.quasiRTwistedForm C.toOther lam
            (η (k0OtherEquiv Q lam x))
            (Canon.QuantumGroup.HighestWeightTensor.standardVector C.toOther lam
              (s.addStrand j).word) := by
      rw [StendhalTriple.word_addStrand,
        Canon.QuantumGroup.HighestWeightTensor.standardVector_append_some,
        Canon.QuantumGroup.HighestWeightTensor.quasiRTwistedForm_standardVector_F_smul,
        ← mul_assoc, ← Units.val_mul, QuantumGroup.CartanDatum.toOther_d, ← zpow_add,
        show ∀ c : ℤ, 1 - c + (c - 1) = 0 from fun c => by ring, zpow_zero, Units.val_one, one_mul]
      rfl
    rw [hE', map_mul, quasiRTwistedForm_map_k0OtherEquiv_standardVector Q lam η hη
      (s.addStrand j) x]
    erw [HahnSeries.map_mul (Int.castRingHom ℚ).toNonUnitalRingHom]
    by_cases hμ : Finsupp.toMultiset μ = ν
    · subst hμ
      rw [isEulerForm_restrict Q lam (isEulerForm_otherEulerForm (C := C) Q lam) j s M hM hR]
      congr 1
      rw [← zpow_natCast, ← zpow_mul, ← Canon.integralLaurentHom_T]
      refine Eq.trans ?_ ((Canon.KLR.laurentExpansion_T a).symm.trans
        (congrArg (fun b => algebraMap (RatFunc ℚ) (LaurentSeries ℚ)
          (Canon.integralLaurentHom (LaurentPolynomial.T b))) ?_))
      · ext n
        rw [HahnSeries.map_coeff, HahnSeries.coeff_single, HahnSeries.coeff_single]
        split_ifs
        · exact map_one (Int.castRingHom ℚ)
        · exact map_zero (Int.castRingHom ℚ)
      · rw [ha, strandWeight_word, ← Finset.mul_sum]
        simp only [QuantumGroup.CartanDatum.pairing, Multiset.sum_map_mul_left]
        ring
    · rw [hx, (isEulerForm_otherEulerForm (C := C) Q lam).1 _ _ _ _ hμ,
        (isEulerForm_otherEulerForm (C := C) Q lam).1 _ _ _ _
          fun h => hμ (add_right_cancel h)]
      have h0 : HahnSeries.map (0 : LaurentSeries ℤ) (Int.castRingHom ℚ) = 0 := by
        ext n
        simp
      erw [h0]
      simp

end KLR.TensorProductAlgebra

end
