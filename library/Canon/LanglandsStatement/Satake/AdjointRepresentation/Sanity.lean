import Canon.ClassicalLanglands.AdjointComodule.Sanity
import Canon.LanglandsStatement.Satake.AdjointRepresentation
import Canon.LanglandsStatement.Satake.DeterminantClass.Sanity
import Canon.Lemmas.AffineGroup.MatrixEmbedding
import Canon.Lemmas.SatakeTheory.GroupNotions.SlTwoAdjoint
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Tests of the adjoint representation in a realisation

* Unfolding: some basis of `Lie G` has the coaction given by the matrix of the representation,
  and then every `k`-point acts on that basis by its matrix.
* Every affine algebraic group has a realisation containing its adjoint representation; for
  `SL₂` the matrix of that representation is not constant.
* For `SL₂` over any field the adjoint representation is the three by three matrix of quadratic
  polynomials by which the group conjugates `e, h, f`, and the standard representation is not it.
* For the multiplicative group the adjoint representation is the trivial line, and the standard
  character is not it over any field, also over the field of two elements, whose one point does
  not tell them apart.
-/

noncomputable section

universe u

namespace LanglandsStatement.Satake.AdjointRepresentationTests

open HopfAlgebra AddMonoidAlgebra

variable (k : Type u) [Field k]

/-- The character `n` of the multiplicative group. -/
abbrev character (n : ℤ) : AddMonoidAlgebra k (ULift.{u} ℤ) :=
  AddMonoidAlgebra.single (ULift.up n) 1

/-- The multiplicative group realised by its standard character and the trivial line. -/
def gmRealisation : MatrixRealisation k (AddMonoidAlgebra k (ULift.{u} ℤ)) where
  count := 2
  size _ := 1
  coeff j _ _ := if j = 0 then character k 1 else 1
  isComatrix j := by
    refine ⟨fun i l => ?_, fun i l => ?_⟩
    · split_ifs <;> simp [character, AddMonoidAlgebra.one_def]
    · obtain rfl := Subsingleton.elim i l
      split_ifs <;> simp_all [character]
  generates := by
    refine eq_top_iff.2 ((DeterminantClassTests.gmRealisation k).generates.ge.trans
      (Algebra.adjoin_mono ?_))
    intro x hx
    simp only [Set.mem_iUnion] at hx ⊢
    obtain ⟨_, a, b, hx⟩ := hx
    exact ⟨0, a, b, by simpa [character, DeterminantClassTests.gmRealisation] using hx⟩

/-- The tangent vector `χ ↦ n` at the unit, for the character `χ` of weight `n`. -/
def tangentVector : PointDerivation k (AddMonoidAlgebra k (ULift.{u} ℤ)) :=
  PointDerivation.mk
    ((Finsupp.linearCombination k fun n : ULift.{u} ℤ => (n.down : k)) ∘ₗ
      (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap)
    fun a b => by
      induction a using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy => simp only [add_mul, map_add, hx, hy]; ring
      | single m c =>
        induction b using AddMonoidAlgebra.induction_linear with
        | zero => simp
        | add x y hx hy => simp only [mul_add, map_add, hx, hy]; ring
        | single n d =>
          simp [AddMonoidAlgebra.single_mul_single]
          ring

theorem tangentVector_character (n : ℤ) :
    PointDerivation.toForm k _ (tangentVector k) (character k n) = (n : k) := by
  simp [tangentVector, character]

/-- A tangent vector takes the value `n` times its value at `1` on the character `n`. -/
theorem toForm_character (ξ : PointDerivation k (AddMonoidAlgebra k (ULift.{u} ℤ))) (n : ℤ) :
    PointDerivation.toForm k _ ξ (character k n) =
      (n : k) * PointDerivation.toForm k _ ξ (character k 1) := by
  have hmul : ∀ m l : ℤ, character k m * character k l = character k (m + l) := fun m l => by
    simp [character, AddMonoidAlgebra.single_mul_single]
    rfl
  have hε : ∀ m : ℤ, Coalgebra.counit (R := k) (character k m) = 1 := fun m => by simp [character]
  have h0 : character k 0 = 1 := rfl
  have hstep : ∀ m : ℤ, PointDerivation.toForm k _ ξ (character k (m + 1)) =
      PointDerivation.toForm k _ ξ (character k m) +
        PointDerivation.toForm k _ ξ (character k 1) := fun m => by
    rw [← hmul, PointDerivation.toForm_mul, hε, hε, one_mul, mul_one, add_comm]
  induction n using Int.induction_on with
  | zero => rw [h0, PointDerivation.toForm_one]; simp
  | succ m hm => rw [hstep, hm]; push_cast; ring
  | pred m hm =>
    have h := hstep (-(m : ℤ) - 1)
    rw [sub_add_cancel, hm] at h
    push_cast at h ⊢
    linear_combination -h

/-- The basis `χ ↦ n` of the Lie algebra of the multiplicative group. -/
def tangentBasis : Module.Basis (Fin 1) k (PointDerivation k (AddMonoidAlgebra k (ULift.{u} ℤ))) :=
  Module.Basis.mk (v := fun _ => tangentVector k)
    (by
      refine LinearIndependent.of_subsingleton (0 : Fin 1) fun h => ?_
      have h' := congrArg (fun ξ => PointDerivation.toForm k _ ξ (character k 1)) h
      simp [tangentVector_character] at h')
    (by
      intro ξ _
      have hξ : ξ = PointDerivation.toForm k _ ξ (character k 1) • tangentVector k := by
        refine PointDerivation.ext fun a => ?_
        induction a using AddMonoidAlgebra.induction_linear with
        | zero => simp
        | add x y hx hy => simp only [map_add, hx, hy]
        | single n c =>
          obtain ⟨n⟩ := n
          rw [show AddMonoidAlgebra.single (ULift.up n) c = c • character k n by simp [character],
            map_smul, map_smul, map_smul, LinearMap.smul_apply, tangentVector_character,
            toForm_character k ξ n]
          simp only [smul_eq_mul]
          ring
      rw [hξ]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))

/-- Unfolding: an isomorphism with the adjoint comodule is a basis of `Lie G` on whose vectors
the adjoint coaction is given by the columns of the matrix. -/
theorem isAdjointRepresentation_iff {H : Type u} [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] (ρ : MatrixRealisation k H) (j : Fin ρ.count) :
    ρ.IsAdjointRepresentation j ↔
      ∃ b : Module.Basis (Fin (ρ.size j)) k (PointDerivation k H),
        ∀ i, (adjointComodule k H).coact (b i) = ∑ a, b a ⊗ₜ[k] ρ.coeff j a i := by
  constructor
  · rintro ⟨f⟩
    let h := FDComod.Hom.toLinearMap f.inv
    let g := FDComod.Hom.toLinearMap f.hom
    have hgh : ∀ v, g (h v) = v := fun v =>
      LinearMap.congr_fun (congrArg FDComod.Hom.toLinearMap f.inv_hom_id) v
    have hhg : ∀ v, h (g v) = v := fun v =>
      LinearMap.congr_fun (congrArg FDComod.Hom.toLinearMap f.hom_inv_id) v
    let e : (Fin (ρ.size j) → k) ≃ₗ[k] PointDerivation k H :=
      LinearEquiv.ofLinearMap h g (LinearMap.ext hhg) (LinearMap.ext hgh)
    refine ⟨(Pi.basisFun k _).map e, fun i => ?_⟩
    simp only [Module.Basis.map_apply, Pi.basisFun_apply]
    change (adjointComodule k H).coact (h (Pi.single i 1)) = ∑ a, h (Pi.single a 1) ⊗ₜ _
    rw [FDComod.Hom.comm_apply f.inv, FDComod.ofMatrix_coact_single, map_sum]
    rfl
  · rintro ⟨b, hb⟩
    refine ⟨FDComod.isoOfLinearEquiv (N := FDComod.ofMatrix (ρ.coeff j) (ρ.isComatrix j))
      b.equivFun (b.ext fun i => ?_)⟩
    have hs : ∀ a, b.equivFun (b a) = Pi.single a (1 : k) := fun a => by
      ext l; rw [b.equivFun_self, Pi.single_apply]; simp [eq_comm]
    show FDComod.matrixCoact (ρ.coeff j) (b.equivFun (b i)) =
      b.equivFun.toLinearMap.rTensor H ((adjointComodule k H).coact (b i))
    rw [hs, FDComod.matrixCoact_single]
    refine Eq.trans ?_ (congrArg (b.equivFun.toLinearMap.rTensor H) (hb i)).symm
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ =>
      (congrArg (· ⊗ₜ[k] ρ.coeff j a i) (hs a)).symm

/-- On the basis of `Lie G` a point acts by the adjoint action through its matrix, the image of
the `i`-th vector being read in the `i`-th column. -/
theorem adjoint_eq_sum {H : Type u} [CommRing H] [HopfAlgebra k H]
    {ρ : MatrixRealisation k H} {j : Fin ρ.count} (h : ρ.IsAdjointRepresentation j) :
    ∃ b : Module.Basis (Fin (ρ.size j)) k (PointDerivation k H),
      ∀ (g : H →ₐ[k] k) (i : Fin (ρ.size j)),
        PointDerivation.adjoint g (b i) = ∑ a, g (ρ.coeff j a i) • b a := by
  have := ρ.finiteType
  obtain ⟨b, hb⟩ := (isAdjointRepresentation_iff k ρ j).1 h
  refine ⟨b, fun g i => ?_⟩
  have hp := AdjointComoduleSanity.adjointComodule_point (WithConv.toConv g) (b i)
  rw [lieAdjointRepresentation_apply, hb] at hp
  refine hp.symm.trans ?_
  rw [map_sum, map_sum]
  rfl

/-- Every affine algebraic group has a realisation that contains its adjoint representation. -/
theorem exists_isAdjointRepresentation (H : Type u) [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] :
    ∃ (ρ : MatrixRealisation k H) (j : Fin ρ.count), ρ.IsAdjointRepresentation j := by
  obtain ⟨n, c, hc, hadj⟩ := exists_comatrix_adjoin_eq_top k H
  obtain ⟨d, ⟨b⟩⟩ : ∃ d, Nonempty (Module.Basis (Fin d) k (PointDerivation k H)) :=
    ⟨_, ⟨Module.finBasis k (PointDerivation k H)⟩⟩
  let size : Fin 2 → ℕ := Fin.cases n fun _ => d
  let co : ∀ j : Fin 2, Fin (size j) → Fin (size j) → H :=
    Fin.cases (motive := fun j => Fin (size j) → Fin (size j) → H) c
      fun _ => FDComod.coeff (adjointComodule k H) b
  let ρ : MatrixRealisation k H :=
    { count := 2
      size := size
      coeff := co
      isComatrix := Fin.cases (motive := fun j => FDComod.IsComatrix (k := k) (co j)) hc
        fun _ => FDComod.isComatrix_coeff (adjointComodule k H) b
      generates := eq_top_iff.2 (hadj.ge.trans (Algebra.adjoin_mono fun x hx => by
        obtain ⟨p, rfl⟩ := hx
        exact Set.mem_iUnion.2 ⟨(0 : Fin 2), Set.mem_iUnion.2 ⟨p.1, Set.mem_iUnion.2
          ⟨p.2, Or.inl rfl⟩⟩⟩)) }
  exact ⟨ρ, (1 : Fin 2), (isAdjointRepresentation_iff k ρ _).2
    ⟨b, fun i => FDComod.coact_basis (adjointComodule k H) b i⟩⟩

/-- For `SL₂` the matrix of the adjoint representation is not a matrix of constants. -/
theorem exists_coeff_ne_delta [Algebra.FiniteType ℚ (SpecialLinearFunctions ℚ 2)]
    {ρ : MatrixRealisation ℚ (SpecialLinearFunctions ℚ 2)} {j : Fin ρ.count}
    (h : ρ.IsAdjointRepresentation j) :
    ∃ a i, ρ.coeff j a i ≠ if a = i then 1 else 0 := by
  by_contra hne
  simp only [not_exists, not_not] at hne
  obtain ⟨b, hb⟩ := (isAdjointRepresentation_iff ℚ ρ j).1 h
  obtain ⟨ξ, hξ⟩ := AdjointComoduleSanity.adjointComodule_specialLinear_ne_trivial
  refine hξ (LinearMap.congr_fun (b.ext fun i => ?_ :
    (adjointComodule ℚ (SpecialLinearFunctions ℚ 2)).coact =
      (TensorProduct.mk ℚ _ _).flip 1) ξ)
  refine (hb i).trans ?_
  rw [Finset.sum_eq_single i (fun a _ ha => by rw [hne, if_neg ha, TensorProduct.tmul_zero])
    (fun hi => absurd (Finset.mem_univ i) hi), hne, if_pos rfl]
  rfl

open SatakeTheory in
/-- The explicit matrix is the adjoint representation of `SL₂`, in every characteristic. -/
theorem isAdjointRepresentation_slTwo (k : Type) [Field k] :
    (slTwoRealisation k).IsAdjointRepresentation (1 : Fin 2) :=
  (isAdjointRepresentation_iff k _ _).2
    ⟨LanglandsTheory.RunDetExamples.sl2Basis k, coact_sl2Basis k⟩

open SatakeTheory in
/-- The standard representation of `SL₂` is not the adjoint one. -/
theorem not_isAdjointRepresentation_slTwo (k : Type) [Field k] :
    ¬ (slTwoRealisation k).IsAdjointRepresentation (0 : Fin 2) := by
  intro h
  obtain ⟨b, -⟩ := (isAdjointRepresentation_iff k _ _).1 h
  have h := Fintype.card_congr (b.indexEquiv (LanglandsTheory.RunDetExamples.sl2Basis k))
  rw [Fintype.card_fin, Fintype.card_fin] at h
  exact absurd (show 2 = 3 from h) (by decide)

/-- The adjoint coaction of the multiplicative group is trivial. -/
theorem coact_adjointComodule (ξ : PointDerivation k (AddMonoidAlgebra k (ULift.{u} ℤ))) :
    haveI := (gmRealisation k).finiteType
    (adjointComodule k (AddMonoidAlgebra k (ULift.{u} ℤ))).coact ξ = ξ ⊗ₜ[k] 1 :=
  haveI := (gmRealisation k).finiteType
  AdjointComoduleSanity.adjointComodule_cocommutative ξ

/-- The trivial line is the adjoint representation of the multiplicative group. -/
theorem isAdjointRepresentation_trivial :
    (gmRealisation k).IsAdjointRepresentation (1 : Fin 2) := by
  have := (gmRealisation k).finiteType
  refine (isAdjointRepresentation_iff k _ _).2 ⟨tangentBasis k, fun i => ?_⟩
  rw [coact_adjointComodule]
  change tangentBasis k i ⊗ₜ[k] 1 = ∑ a : Fin 1, tangentBasis k a ⊗ₜ[k]
    (if (1 : Fin 2) = 0 then character k 1 else 1)
  simp only [show (1 : Fin 2) ≠ 0 by decide, if_false, Finset.univ_unique, Finset.sum_singleton]
  exact congrArg (tangentBasis k · ⊗ₜ[k] _) (Subsingleton.elim (α := Fin 1) i default)

/-- The standard character is the adjoint representation over no field. -/
theorem not_isAdjointRepresentation_character :
    ¬ (gmRealisation k).IsAdjointRepresentation (0 : Fin 2) := by
  intro h
  have := (gmRealisation k).finiteType
  obtain ⟨b, hb⟩ := (isAdjointRepresentation_iff k _ _).1 h
  let i : Fin ((gmRealisation k).size (0 : Fin 2)) := (0 : Fin 1)
  have hi := hb i
  rw [coact_adjointComodule] at hi
  change b i ⊗ₜ[k] 1 = ∑ a : Fin 1, b a ⊗ₜ[k] (if (0 : Fin 2) = 0 then character k 1 else 1) at hi
  rw [Finset.univ_unique, Finset.sum_singleton, if_pos rfl] at hi
  have h1 := congrArg (TensorProduct.lid k _ ∘ (b.coord i).rTensor _) hi
  simp [character, AddMonoidAlgebra.one_def, i, Subsingleton.elim (default : Fin 1) 0] at h1
  change AddMonoidAlgebra.single (0 : ULift.{u} ℤ) (b.coord i (b i)) =
    AddMonoidAlgebra.single (ULift.up 1) (b.coord i (b i)) at h1
  rw [show b.coord i (b i) = (1 : k) by simp, AddMonoidAlgebra.single_left_inj one_ne_zero] at h1
  exact zero_ne_one (congrArg ULift.down h1)

/-- The same over the field of two elements, where the only point of the multiplicative group
acts as the identity in both places. -/
theorem not_isAdjointRepresentation_character_zmod :
    ¬ (gmRealisation (ULift.{u} (ZMod 2))).IsAdjointRepresentation (0 : Fin 2) :=
  not_isAdjointRepresentation_character _

end LanglandsStatement.Satake.AdjointRepresentationTests

end
