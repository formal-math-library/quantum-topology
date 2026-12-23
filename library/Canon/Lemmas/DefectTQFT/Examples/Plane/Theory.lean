import Canon.Lemmas.DefectTQFT.Examples.Plane.Amplitude
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The theory of colourings

For a finite set of colours `X` and weights of the point labels the vectors on the states of an
object and the matrices of amplitudes form a braided monoidal functor on decorated bordisms.  It
is the defect theory that evaluates line graphs in the algebra of functions on `X`, whose product
and coproduct are diagonal in the basis of points.

## Main definitions

* `DefectTQFT.ColourModel.theory X w`: the theory.
-/

open Finset CategoryTheory
open scoped TensorProduct

noncomputable section

universe u

namespace DefectTQFT.ColourModel

open StratifiedComplex Prebordism

variable {n : ℕ} {D : DefectData.{u} n} {M N R M' N' : DefectObj D}

section Rename

variable {X : Type} [Inhabited X] {f : ℕ → ℕ}

/-- A state read through a renaming. -/
def renameState (f : ℕ → ℕ) (N : DefectObj D) (φ : State M X) : State N X :=
  State.ofFun N fun v => φ.toFun (Function.invFunOn f M.complex.vertices v)

/-- The renamed state at the image of a low vertex. -/
theorem renameState_apply (hf : Set.InjOn f M.complex.vertices) (hN : N.complex = M.complex.map f)
    (φ : State M X) {v : ℕ} (hv : IsLow M.complex {v}) :
    (renameState f N φ).toFun (f v) = φ.toFun v := by
  refine (State.ofFun_apply _ ?_).trans (congrArg φ.toFun (hf.leftInvOn_invFunOn hv.mem_vertices))
  rw [hN, ← image_singleton f]
  exact hv.map hf

open Classical in
/-- A renaming has the matrix of the renaming of states. -/
theorem amplitudeHom_renameHom [Finite X] {k : Type} [Field k] (w : D.Label 0 → k)
    (hf : Set.InjOn f M.complex.vertices) (hN : N.complex = M.complex.map f) (φ : State M X)
    (ψ : State N X) :
    amplitudeHom w (DefectObj.renameHom f hf hN) φ ψ = if renameState f N φ = ψ then 1 else 0 := by
  show amplitude w (Prebordism.renumber M N f) φ ψ = _
  have hcount : numColourings (Prebordism.renumber M N f) φ ψ =
      if renameState f N φ = ψ then 1 else 0 := by
    rw [numColourings, Nat.card_congr ((cylinderEquiv M).subtypeEquiv
      (p := fun g : Colouring (Prebordism.renumber M N f).complex X =>
        inState (Prebordism.renumber M N f) g = φ ∧ outState (Prebordism.renumber M N f) g = ψ)
      (q := fun θ => θ = φ ∧ renameState f N θ = ψ) fun g => ?_)]
    · split_ifs with h
      · rw [Nat.card_eq_one_iff_unique]
        exact ⟨⟨fun a b => Subtype.ext (a.2.1.trans b.2.1.symm)⟩, ⟨φ, rfl, h⟩⟩
      · exact @Nat.card_of_isEmpty _ ⟨fun a => h (by rw [← a.2.1]; exact a.2.2)⟩
    · rw [show inState (Prebordism.renumber M N f) g = cylinderEquiv M g from
          ofFun_cylinder g (t := 0) (by omega),
        show outState (Prebordism.renumber M N f) g = renameState f N (cylinderEquiv M g) from
          State.ofFun_congr fun v _ => (toFun_cylinder g _).trans (congrArg _
            (show (3 * Function.invFunOn f M.complex.vertices v + 2) / 3 = _ by omega))]
      exact Iff.rfl
  rw [amplitude, hcount,
    show (Prebordism.renumber M N f).complex = prism M.complex from rfl, pointWeight_prism,
    one_mul]
  split_ifs <;> simp

end Rename

variable (X : Type) [Inhabited X] [Finite X] {k : Type} [Field k] (w : D.Label 0 → k)

/-- The states of an object are finitely many. -/
local instance fintypeColouring {c : ℕ} (P : StratifiedComplex D.Label c) :
    Fintype (Colouring P X) :=
  Fintype.ofFinite _

/-- The matrix of amplitudes as a linear map. -/
def amplitudeMap (F : M ⟶ N) : (State M X →₀ k) →ₗ[k] State N X →₀ k :=
  Finsupp.linearCombination k fun φ => ∑ ψ, Finsupp.single ψ (amplitudeHom w F φ ψ)

theorem amplitudeMap_single (F : M ⟶ N) (φ : State M X) :
    amplitudeMap X w F (Finsupp.single φ 1) = ∑ ψ, Finsupp.single ψ (amplitudeHom w F φ ψ) := by
  simp [amplitudeMap]

/-- A renaming renames the basis vectors. -/
theorem amplitudeMap_renameHom {f : ℕ → ℕ} (hf : Set.InjOn f M.complex.vertices)
    (hN : N.complex = M.complex.map f) (φ : State M X) :
    amplitudeMap X w (DefectObj.renameHom f hf hN) (Finsupp.single φ 1) =
      Finsupp.single (renameState f N φ) 1 := by
  classical
  rw [amplitudeMap_single, sum_eq_single (renameState f N φ)
    (fun ψ _ hψ => by rw [amplitudeHom_renameHom, if_neg (Ne.symm hψ), Finsupp.single_zero])
    (fun h => absurd (mem_univ _) h), amplitudeHom_renameHom, if_pos rfl]

/-- The theory: vectors on states and matrices of amplitudes. -/
def theory : DefectObj D ⥤ ModuleCat.{0} k where
  obj M := ModuleCat.of k (State M X →₀ k)
  map F := ModuleCat.ofHom (amplitudeMap X w F)
  map_id M := by
    refine ModuleCat.hom_ext (Finsupp.basisSingleOne.ext fun φ => ?_)
    classical
    simp only [Finsupp.coe_basisSingleOne, ModuleCat.hom_ofHom, amplitudeMap_single,
      amplitudeHom_id]
    rw [sum_eq_single φ (fun ψ _ hψ => by rw [if_neg (Ne.symm hψ), Finsupp.single_zero])
      (fun h => absurd (mem_univ _) h), if_pos rfl]
    rfl
  map_comp F G := by
    refine ModuleCat.hom_ext (Finsupp.basisSingleOne.ext fun φ => ?_)
    simp only [Finsupp.coe_basisSingleOne, ModuleCat.hom_ofHom, ModuleCat.hom_comp,
      LinearMap.comp_apply, amplitudeMap_single, map_sum, amplitudeHom_comp,
      Finsupp.single_finsetSum]
    rw [sum_comm]
    refine sum_congr rfl fun ψ _ => ?_
    rw [← mul_one (amplitudeHom w F φ ψ), ← smul_eq_mul, ← Finsupp.smul_single, map_smul,
      amplitudeMap_single, smul_sum]
    simp [Finsupp.smul_single]

/-- The isomorphism of vectors on pairs of states. -/
def pairVectors (M N : DefectObj D) :
    (State M X →₀ k) ⊗[k] (State N X →₀ k) ≃ₗ[k] State (M.tensor N) X →₀ k :=
  (finsuppTensorFinsupp' k (State M X) (State N X)).trans
    (Finsupp.domLCongr (pairStates M N).symm)

omit [Finite X] in
theorem pairVectors_single (M N : DefectObj D) (φ : State M X) (ψ : State N X) (r s : k) :
    pairVectors X M N (Finsupp.single φ r ⊗ₜ Finsupp.single ψ s) =
      Finsupp.single ((pairStates M N).symm (φ, ψ)) (r * s) := by
  simp [pairVectors]

/-- The theory takes disjoint unions to tensor products. -/
theorem amplitudeMap_tensor (F : M ⟶ N) (G : M' ⟶ N') (φ : State M X) (ψ : State M' X) :
    pairVectors X N N' (amplitudeMap X w F (Finsupp.single φ 1) ⊗ₜ
        amplitudeMap X w G (Finsupp.single ψ 1)) =
      amplitudeMap X w (DefectObj.tensorMor F G)
        (Finsupp.single ((pairStates M M').symm (φ, ψ)) 1) := by
  obtain ⟨W, rfl⟩ := DefectBordism.exists_toHom_eq F
  obtain ⟨V, rfl⟩ := DefectBordism.exists_toHom_eq G
  simp only [amplitudeMap_single, TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum,
    pairVectors_single]
  rw [← (pairStates N N').symm.sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  congr 1
  show _ = amplitude w (W.toPrebordism.tensor V.toPrebordism) _ _
  rw [amplitude_tensor w W V]
  simp only [Equiv.apply_symm_apply]
  rfl

/-- The one state of the empty manifold. -/
local instance uniqueEmptyState : Unique (State (DefectObj.empty D) X) where
  default := State.ofFun _ fun _ => default
  uniq φ := Colouring.ext_low fun v hv => absurd hv.mem_faces (by
    simp [DefectObj.empty, StratifiedComplex.faces, StratifiedComplex.empty])

/-- The unit and product isomorphisms of the theory. -/
def core : (theory X w).CoreMonoidal where
  εIso := (Finsupp.uniqueLinearEquiv k k (default : State (DefectObj.empty D) X)).symm.toModuleIso
  μIso M N := (pairVectors X M N).toModuleIso
  μIso_hom_natural_left {M N} F R := by
    refine ModuleCat.hom_ext (TensorProduct.ext (Finsupp.lhom_ext' fun φ =>
      LinearMap.ext_ring (Finsupp.lhom_ext' fun ψ => LinearMap.ext_ring ?_)))
    have h := amplitudeMap_tensor X w F (𝟙 R) φ ψ
    have hid : amplitudeMap X w (𝟙 R) (Finsupp.single ψ 1) = Finsupp.single ψ 1 :=
      congrArg (fun g => g.hom (Finsupp.single ψ (1 : k))) ((theory X w).map_id R)
    rw [hid] at h
    rw [← one_mul (1 : k), ← pairVectors_single] at h
    simp only [one_mul] at h
    exact h
  μIso_hom_natural_right {M N} R F := by
    refine ModuleCat.hom_ext (TensorProduct.ext (Finsupp.lhom_ext' fun φ =>
      LinearMap.ext_ring (Finsupp.lhom_ext' fun ψ => LinearMap.ext_ring ?_)))
    have h := amplitudeMap_tensor X w (𝟙 R) F φ ψ
    have hid : amplitudeMap X w (𝟙 R) (Finsupp.single φ 1) = Finsupp.single φ 1 :=
      congrArg (fun g => g.hom (Finsupp.single φ (1 : k))) ((theory X w).map_id R)
    rw [hid] at h
    rw [← one_mul (1 : k), ← pairVectors_single] at h
    simp only [one_mul] at h
    exact h
  associativity A B C := by
    refine ModuleCat.hom_ext (TensorProduct.ext (TensorProduct.ext (Finsupp.lhom_ext' fun a =>
      LinearMap.ext_ring (Finsupp.lhom_ext' fun b => LinearMap.ext_ring
        (Finsupp.lhom_ext' fun c => LinearMap.ext_ring ?_)))))
    show amplitudeMap X w (DefectObj.assocIso A B C).hom (pairVectors X (A.tensor B) C
        (pairVectors X A B (Finsupp.single a (1 : k) ⊗ₜ Finsupp.single b 1) ⊗ₜ
          Finsupp.single c 1)) =
      pairVectors X A (B.tensor C) (Finsupp.single a (1 : k) ⊗ₜ
        pairVectors X B C (Finsupp.single b 1 ⊗ₜ Finsupp.single c 1))
    simp only [pairVectors_single, mul_one]
    refine (amplitudeMap_renameHom X w injective_assocRename.injOn
      (DefectObj.complex_assoc A B C) _).trans (congrArg (Finsupp.single · (1 : k)) ?_)
    refine ((pairStates A (B.tensor C)).symm_apply_eq.2 ?_).symm
    set θ := (pairStates (A.tensor B) C).symm ((pairStates A B).symm (a, b), c)
    have hθ : pairStates (A.tensor B) C θ = ((pairStates A B).symm (a, b), c) :=
      Equiv.apply_symm_apply _ _
    set θ' := (pairStates A B).symm (a, b)
    have hθ' : pairStates A B θ' = (a, b) := Equiv.apply_symm_apply _ _
    set η := (pairStates B C).symm (b, c)
    have hη : pairStates B C η = (b, c) := Equiv.apply_symm_apply _ _
    have low : ∀ {A B : DefectObj D} {v : ℕ}, (IsLow A.complex {v} →
        IsLow (A.tensor B).complex {2 * v}) ∧ (IsLow B.complex {v} →
          IsLow (A.tensor B).complex {2 * v + 1}) := fun {A B v} =>
      ⟨fun h => image_singleton (fun x => 2 * x) v ▸
          (h.map (injOn_two_mul _)).of_sub (Sub.union_left _ _),
        fun h => image_singleton (fun x => 2 * x + 1) v ▸
          (h.map (injOn_two_mul_add_one _)).of_sub
            (Sub.union_right_of_disjoint (disjoint_map_two _ _))⟩
    refine (pairStates_eq (fun v hv => ?_) fun v hv => ?_).symm
    · rw [← assocRename_four_mul v, renameState_apply injective_assocRename.injOn
        (DefectObj.complex_assoc A B C) _ (low.1 (low.1 hv)), ← pairStates_fst θ (low.1 hv), hθ,
        ← pairStates_fst θ' hv, hθ']
    · rcases isLow_tensor_cases hv with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · rw [← pairStates_fst η hx, hη, ← assocRename_four_mul_add_two x,
          renameState_apply injective_assocRename.injOn (DefectObj.complex_assoc A B C) _
            (low.1 (low.2 hx)), ← pairStates_fst θ (low.2 hx), hθ, ← pairStates_snd θ' hx, hθ']
      · rw [← pairStates_snd η hx, hη, ← assocRename_two_mul_add_one x,
          renameState_apply injective_assocRename.injOn (DefectObj.complex_assoc A B C) _
            (low.2 hx),
          ← pairStates_snd θ hx, hθ]
  left_unitality M := by
    refine ModuleCat.hom_ext (TensorProduct.ext (LinearMap.ext_ring
      (Finsupp.lhom_ext' fun φ => LinearMap.ext_ring ?_)))
    show (1 : k) • Finsupp.single φ (1 : k) = amplitudeMap X w (DefectObj.emptyTensorIso M).hom
      (pairVectors X (DefectObj.empty D) M
        ((Finsupp.uniqueLinearEquiv k k (default : State (DefectObj.empty D) X)).symm (1 : k) ⊗ₜ
          Finsupp.single φ 1))
    rw [one_smul, show (Finsupp.uniqueLinearEquiv k k (default : State (DefectObj.empty D) X)).symm
      (1 : k) = Finsupp.single default 1 from rfl, pairVectors_single, one_mul]
    refine ((amplitudeMap_renameHom X w (DefectObj.injOn_half_emptyTensor M)
      (DefectObj.complex_half_emptyTensor M) _).trans (congrArg (Finsupp.single · (1 : k)) ?_)).symm
    set θ := (pairStates (DefectObj.empty D) M).symm (default, φ)
    have hθ : pairStates (DefectObj.empty D) M θ = (default, φ) := Equiv.apply_symm_apply _ _
    refine Colouring.ext_low fun v hv => ?_
    have hl : IsLow ((DefectObj.empty D).tensor M).complex {2 * v + 1} := by
      rw [DefectObj.complex_empty_tensor, ← image_singleton (fun x => 2 * x + 1)]
      exact hv.map (injOn_two_mul_add_one _)
    have h := renameState_apply (DefectObj.injOn_half_emptyTensor M)
      (DefectObj.complex_half_emptyTensor M) θ hl
    rw [show (2 * v + 1) / 2 = v by omega, ← pairStates_snd θ hv, hθ] at h
    exact h
  right_unitality M := by
    refine ModuleCat.hom_ext (TensorProduct.ext (Finsupp.lhom_ext' fun φ =>
      LinearMap.ext_ring (LinearMap.ext_ring ?_)))
    show (1 : k) • Finsupp.single φ (1 : k) = amplitudeMap X w (DefectObj.tensorEmptyIso M).hom
      (pairVectors X M (DefectObj.empty D) (Finsupp.single φ 1 ⊗ₜ
        (Finsupp.uniqueLinearEquiv k k (default : State (DefectObj.empty D) X)).symm (1 : k)))
    rw [one_smul, show (Finsupp.uniqueLinearEquiv k k (default : State (DefectObj.empty D) X)).symm
      (1 : k) = Finsupp.single default 1 from rfl, pairVectors_single, one_mul]
    refine ((amplitudeMap_renameHom X w (DefectObj.injOn_half_tensorEmpty M)
      (DefectObj.complex_half_tensorEmpty M) _).trans (congrArg (Finsupp.single · (1 : k)) ?_)).symm
    set θ := (pairStates M (DefectObj.empty D)).symm (φ, default)
    have hθ : pairStates M (DefectObj.empty D) θ = (φ, default) := Equiv.apply_symm_apply _ _
    refine Colouring.ext_low fun v hv => ?_
    have hl : IsLow (M.tensor (DefectObj.empty D)).complex {2 * v} := by
      rw [DefectObj.complex_tensor_empty, ← image_singleton (fun x => 2 * x)]
      exact hv.map (injOn_two_mul _)
    have h := renameState_apply (DefectObj.injOn_half_tensorEmpty M)
      (DefectObj.complex_half_tensorEmpty M) θ hl
    rw [show 2 * v / 2 = v by omega, ← pairStates_fst θ hv, hθ] at h
    exact h

instance monoidal_theory : (theory X w).Monoidal :=
  Functor.CoreMonoidal.toMonoidal (core X w)

instance braided_theory : (theory X w).Braided where
  braided M N := by
    refine ModuleCat.hom_ext (TensorProduct.ext (Finsupp.lhom_ext' fun φ =>
      LinearMap.ext_ring (Finsupp.lhom_ext' fun ψ => LinearMap.ext_ring ?_)))
    show amplitudeMap X w (DefectObj.swapIso M N).hom
        (pairVectors X M N (Finsupp.single φ (1 : k) ⊗ₜ Finsupp.single ψ 1)) =
      pairVectors X N M (Finsupp.single ψ (1 : k) ⊗ₜ Finsupp.single φ 1)
    rw [pairVectors_single, pairVectors_single, one_mul]
    refine (amplitudeMap_renameHom X w injective_swapRename.injOn
      (DefectObj.complex_swap M N) _).trans (congrArg (Finsupp.single · (1 : k)) ?_)
    refine (Equiv.eq_symm_apply _).2 ?_
    set θ := (pairStates M N).symm (φ, ψ)
    have hθ : pairStates M N θ = (φ, ψ) := Equiv.apply_symm_apply _ _
    refine pairStates_eq (fun v hv => ?_) fun v hv => ?_
    · have hl : IsLow (M.tensor N).complex {2 * v + 1} :=
        image_singleton (fun x => 2 * x + 1) v ▸ (hv.map (injOn_two_mul_add_one _)).of_sub
          (Sub.union_right_of_disjoint (disjoint_map_two _ _))
      rw [← swapRename_two_mul_add_one v,
        renameState_apply injective_swapRename.injOn (DefectObj.complex_swap M N) θ hl,
        ← pairStates_snd θ hv, hθ]
    · have hl : IsLow (M.tensor N).complex {2 * v} :=
        image_singleton (fun x => 2 * x) v ▸ (hv.map (injOn_two_mul _)).of_sub (Sub.union_left _ _)
      rw [← swapRename_two_mul v,
        renameState_apply injective_swapRename.injOn (DefectObj.complex_swap M N) θ hl,
        ← pairStates_fst θ hv, hθ]

end DefectTQFT.ColourModel

end
