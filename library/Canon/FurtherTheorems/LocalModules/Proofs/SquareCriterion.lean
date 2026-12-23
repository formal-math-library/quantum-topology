import Canon.Lemmas.TensorCat.CentralizerSum
import Canon.Lemmas.TensorCat.Premodular
import Canon.TensorCat.Condensation.Proofs.LocalDim

/-!
# The square of the S-matrix detects modularity

Let `C` be a pre-modular category over an algebraically closed field, with S-matrix `S` and
dimension `dim C`, the sum of the squares of the dimensions of the simple objects.

* `FurtherTheorems.LocalModules.sq_sMatrix_mulVec_single_unit`: the entry of `S² [𝟙]` at the class of
  `X` is `d(X) dim C` when `X` is in the Müger centre, and `0` otherwise.
* `FurtherTheorems.LocalModules.isModularTensorCategory_iff_sq_sMatrix`: in characteristic zero the
  category is modular if and only if `S² [𝟙]` is a non-zero multiple of `[𝟙]`.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat

namespace FurtherTheorems.LocalModules

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The dimension of a pre-modular category is not zero in characteristic zero. -/
theorem premodularDim_ne_zero [CharZero k] (hC : IsPremodular k θ) : premodularDim k θ ≠ 0 := by
  have := hC.1
  rw [← hC.2.globalDim_eq_premodularDim k]
  exact globalDim_ne_zero_proved k C

/-- In characteristic zero a pre-modular category with trivial Müger centre is modular. -/
theorem isModularTensorCategory_of_hasTrivialMugerCenter [CharZero k] (hC : IsPremodular k θ)
    (hM : HasTrivialMugerCenter C) : IsModularTensorCategory k θ := by
  classical
  have := hC.1
  obtain ⟨-, hF, hS⟩ := (isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter k θ hC
    fun X _ => IsLocallyFinite.bijective_algebraMap_end k X).2 ⟨premodularDim_ne_zero k hC, hM⟩
  let _ := Fintype.ofFinite (SimpleClass C)
  exact ⟨hC, inferInstance, (Matrix.isUnit_iff_isUnit_det _).2
    (isUnit_iff_ne_zero.2 (Matrix.nondegenerate_iff_det_ne_zero.1 hS))⟩

variable [IsFusion k C] [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)]

open Classical in
/-- The square of the S-matrix on the class of the unit object: the entry at a class `a` is the
dimension of `a` times that of the category when `a` is transparent, and `0` otherwise. -/
theorem sq_sMatrix_mulVec_single_unit (hC : IsPremodular k θ) (a : SimpleClass C) :
    (sMatrix k θ ^ 2).mulVec (Pi.single (SimpleClass.unit k C) 1) a =
      if TensorCat.mugerCenter C a.out then ribbonScalarDim k θ a.out * premodularDim k θ
      else 0 := by
  have h := hC.sum_ribbonScalarDim_mul_sMatrix_eq k
    (fun X _ => IsLocallyFinite.bijective_algebraMap_end k X) ⊤ (fun _ _ => trivial) Finset.univ
    (fun _ => ⟨fun _ => trivial, fun _ => Finset.mem_univ _⟩) a
  rw [hC.premodularDim_eq, premodularDimAux, finsum_eq_sum_of_fintype, Matrix.mulVec_single_one,
    sq, Matrix.col_apply, Matrix.mul_apply]
  refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) h
  rw [sMatrix_unit_right, mul_comm]

/-- **A pre-modular category is modular if and only if the square of its S-matrix sends the class
of the unit object to a non-zero multiple of itself**, over an algebraically closed field of
characteristic zero. -/
theorem isModularTensorCategory_iff_sq_sMatrix [CharZero k] (hC : IsPremodular k θ) :
    IsModularTensorCategory k θ ↔ ∃ c : k, c ≠ 0 ∧
      (sMatrix k θ ^ 2).mulVec (Pi.single (SimpleClass.unit k C) 1) =
        c • Pi.single (SimpleClass.unit k C) 1 := by
  have hdim := premodularDim_ne_zero k hC
  have hsimple : Simple (𝟙_ C) := IsFusion.simple_unit k C
  obtain ⟨e⟩ := SimpleClass.nonempty_unit_out_iso (C := C) k
  constructor
  · intro h
    refine ⟨premodularDim k θ, hdim, funext fun a => ?_⟩
    rw [sq_sMatrix_mulVec_single_unit k hC a, Pi.smul_apply, smul_eq_mul]
    by_cases ha : a = SimpleClass.unit k C
    · subst ha
      have hT : TensorCat.mugerCenter C (SimpleClass.unit k C).out :=
        centralizer_of_iso e.symm (centralizer_unit _)
      rw [if_pos hT, Pi.single_eq_same, ribbonScalarDim_unit_out k θ hC.2.1, one_mul, mul_one]
    · rw [Pi.single_eq_of_ne ha, mul_zero, if_neg]
      intro hT
      obtain ⟨i⟩ := (hasTrivialMugerCenter_iff_forall_simple k).1 (h.hasTrivialMugerCenter k)
        a.out inferInstance hT
      exact ha (SimpleClass.eq_of_nonempty_out_iso ⟨i ≪≫ e.symm⟩)
  · rintro ⟨c, -, h⟩
    refine isModularTensorCategory_of_hasTrivialMugerCenter k hC ?_
    rw [hasTrivialMugerCenter_iff_forall_simple k]
    intro X hX hT
    obtain ⟨i⟩ := SimpleClass.nonempty_out_mk_iso X
    have ha : SimpleClass.mk X = SimpleClass.unit k C := by
      by_contra ha
      have h1 := congrFun h (SimpleClass.mk X)
      have hT' : TensorCat.mugerCenter C (SimpleClass.mk X).out := centralizer_of_iso i.symm hT
      rw [sq_sMatrix_mulVec_single_unit k hC, if_pos hT', Pi.smul_apply, Pi.single_eq_of_ne ha,
        smul_zero] at h1
      exact mul_ne_zero (ribbonScalarDim_ne_zero k θ _) hdim h1
    exact ⟨i.symm ≪≫ eqToIso (congrArg SimpleClass.out ha) ≪≫ e⟩

end FurtherTheorems.LocalModules
