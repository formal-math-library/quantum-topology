/-
The loop matrices on objects invariant under the small quantum group.
-/
import Canon.ChainFactorization.ModuliAlgebra
import Canon.Lemmas.ChainFactorization.CharacterVarietyFrobenius.Coefficients
import Canon.Lemmas.ChainFactorization.CharacterVarietyFrobenius.Flip
import Canon.Lemmas.ChainFactorization.CharacterVarietyFrobenius.TransparentRMatrix

/-!
# Loop matrices on transparent objects

On objects invariant under the small quantum group the R-matrices are the identity, so that the
matrices of the loops multiply without twist and their coefficients are central in the moduli
algebra.

* `ChainFactorization.loopMatrix_tensor`: multiplicativity.
* `ChainFactorization.intertwines_loopMatrix`: naturality, for inverse loops too.
* `ChainFactorization.coef_loopMatrix_mem_center_of_bicharacter`: centrality.
-/

open CategoryTheory TensorProduct QuantumGroup

noncomputable section

namespace ChainFactorization

open ModuliGenerators

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {g : ℕ}

/-- The quotient map kills the relations. -/
theorem mk_relator {r : TensorAlgebra ℂ (Space G q g)} (h : Relator D g r) :
    moduliAlgebra.mk D g r = 0 :=
  PresentedAlgebra.mk_eq_zero (ModuliGenerators.action G q g) {r | Relator D g r} h

/-- Matrices whose difference has relations as entries agree in the moduli algebra. -/
theorem map_mk_eq {E : Type*} [Ring E] [Algebra ℂ E] [Module.Finite ℂ E]
    {s t : E ⊗[ℂ] TensorAlgebra ℂ (Space G q g)}
    (h : ∀ ξ, Relator D g (entriesOf (s - t) ξ)) :
    Algebra.TensorProduct.map (AlgHom.id ℂ E) (moduliAlgebra.mk D g) s =
      Algebra.TensorProduct.map (AlgHom.id ℂ E) (moduliAlgebra.mk D g) t :=
  eq_of_entriesOf fun ξ => by
    have := mk_relator (h ξ)
    rw [map_sub, LinearMap.sub_apply, map_sub, sub_eq_zero] at this
    rwa [entriesOf_map, entriesOf_map]

theorem map_const_one {M : Type*} [AddCommGroup M] [Module ℂ M] :
    (const g (1 : Module.End ℂ M) :
      Module.End ℂ M ⊗[ℂ] TensorAlgebra ℂ (Space G q g)) = 1 :=
  rfl

/-- A loop and its inverse have inverse matrices. -/
theorem loopMatrix_mul_loopMatrix_inv (l : SurfaceLoop g) (V : FreeLusztigRep G ℂ q) :
    loopMatrix D g l V * loopMatrix D g l.inv V = 1 := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  rw [loopMatrix, loopMatrix, ← map_mul,
    ← map_one (Algebra.TensorProduct.map (AlgHom.id ℂ (Module.End ℂ V.obj.V))
      (moduliAlgebra.mk D g))]
  exact map_mk_eq fun ξ => Relator.mulInv l V ξ

/-- The inverse of a loop matrix, on the other side. -/
theorem loopMatrix_inv_mul_loopMatrix (l : SurfaceLoop g) (V : FreeLusztigRep G ℂ q) :
    loopMatrix D g l.inv V * loopMatrix D g l V = 1 := by
  simpa using loopMatrix_mul_loopMatrix_inv (D := D) l.inv V

/-- Every loop is a generating loop or the inverse of one. -/
theorem mem_positiveLoops_or (l : SurfaceLoop g) :
    l ∈ positiveLoops g ∨ l.inv ∈ positiveLoops g := by
  cases l with
  | a i => exact Or.inl ⟨i, Or.inl rfl⟩
  | b i => exact Or.inl ⟨i, Or.inr rfl⟩
  | aInv i => exact Or.inr ⟨i, Or.inl rfl⟩
  | bInv i => exact Or.inr ⟨i, Or.inr rfl⟩

/-- The loop matrices are natural. -/
theorem intertwines_loopMatrix (l : SurfaceLoop g) {V W : FreeLusztigRep G ℂ q} (f : V ⟶ W) :
    EndIntertwines f.hom.1 (loopMatrix D g l V) (loopMatrix D g l W) := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  have : Module.Finite ℂ W.obj.V := W.property.1
  have key : ∀ m ∈ positiveLoops g,
      EndIntertwines f.hom.1 (loopMatrix D g m V) (loopMatrix D g m W) := fun m hm => by
    refine eq_of_entriesOf fun ξ => ?_
    have h := mk_relator (Relator.naturality (D := D) m hm f ξ)
    rw [map_sub, LinearMap.sub_apply, map_sub, sub_eq_zero] at h
    have ha : ∀ t : Module.End ℂ V.obj.V ⊗[ℂ] TensorAlgebra ℂ (Space G q g),
        entriesOf (afterMap (moduliAlgebra D g) f.hom.1
          (Algebra.TensorProduct.map (AlgHom.id ℂ _) (moduliAlgebra.mk D g) t)) ξ =
        moduliAlgebra.mk D g
          (entriesOf ((LinearMap.llcomp ℂ V.obj.V V.obj.V W.obj.V f.hom.1).rTensor _ t) ξ) :=
      fun t => by
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul e a => simp [entriesOf_tmul]; rfl
        | add s t hs ht => simp [hs, ht]
    have hb : ∀ t : Module.End ℂ W.obj.V ⊗[ℂ] TensorAlgebra ℂ (Space G q g),
        entriesOf (beforeMap (moduliAlgebra D g) f.hom.1
          (Algebra.TensorProduct.map (AlgHom.id ℂ _) (moduliAlgebra.mk D g) t)) ξ =
        moduliAlgebra.mk D g
          (entriesOf ((LinearMap.lcomp ℂ W.obj.V f.hom.1).rTensor _ t) ξ) :=
      fun t => by
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul e a => simp [entriesOf_tmul]; rfl
        | add s t hs ht => simp [hs, ht]
    exact (ha _).trans (h.trans (hb _).symm)
  rcases mem_positiveLoops_or l with hl | hl
  · exact key l hl
  · exact (key l.inv hl).of_inverse (loopMatrix_inv_mul_loopMatrix l V)
      (loopMatrix_mul_loopMatrix_inv l W)

/-- The matrices of the generating loops are `1` on trivial objects. -/
theorem loopMatrix_of_trivial {l : SurfaceLoop g} (V : FreeLusztigRep G ℂ q)
    (hV : ∀ h v, V.obj.ρ h v = Coalgebra.counit (R := ℂ) h • v) (hV₀ : V.obj.weight 0 = ⊤) :
    loopMatrix D g l V = 1 := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  have key : ∀ m ∈ positiveLoops g, loopMatrix D g m V = 1 := fun m hm => by
    rw [loopMatrix, ← map_one (Algebra.TensorProduct.map (AlgHom.id ℂ (Module.End ℂ V.obj.V))
      (moduliAlgebra.mk D g))]
    exact map_mk_eq fun ξ => Relator.unit m hm V hV hV₀ ξ
  rcases mem_positiveLoops_or l with hl | hl
  · exact key l hl
  · simpa [key _ hl] using loopMatrix_mul_loopMatrix_inv (D := D) l V

set_option maxHeartbeats 800000 in
/-- The exchange of two handles when the R-matrix is `1`. -/
theorem commute_coef_handles {V W : FreeLusztigRep G ℂ q} {l m : SurfaceLoop g}
    (hR : rMatrix D V W = 1) (hl : l ∈ positiveLoops g) (hm : m ∈ positiveLoops g)
    (h : l.handle < m.handle) (v : V.obj.V) (φ : Module.Dual ℂ V.obj.V) (w : W.obj.V)
    (ψ : Module.Dual ℂ W.obj.V) :
    Commute (coef (loopMatrix D g m V) v φ) (coef (loopMatrix D g l W) w ψ) := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  have : Module.Finite ℂ W.obj.V := W.property.1
  have key := map_mk_eq (E := Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V))
    fun ξ => Relator.handles (D := D) l m hl hm h V W ξ
  rw [hR, Ring.inverse_one, map_const_one] at key
  replace key := ((map_factors _ _ _).1.symm.trans key).trans (map_factors _ _ _).2
  change coef _ v φ * coef _ w ψ = coef _ w ψ * coef _ v φ
  rw [← coef_leftFactor_mul_rightFactor, ← coef_rightFactor_mul_leftFactor]
  exact congrArg (fun X => coef X (v ⊗ₜ[ℂ] w) _) key

set_option maxHeartbeats 800000 in
/-- The exchange in one handle when the R-matrices are `1`. -/
theorem commute_coef_handle {V W : FreeLusztigRep G ℂ q} (i : Fin g)
    (hR : rMatrix D V W = 1) (hO : rMatrixOp D V W = 1) (v : V.obj.V) (φ : Module.Dual ℂ V.obj.V)
    (w : W.obj.V) (ψ : Module.Dual ℂ W.obj.V) :
    Commute (coef (loopMatrix D g (.a i) V) v φ) (coef (loopMatrix D g (.b i) W) w ψ) := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  have : Module.Finite ℂ W.obj.V := W.property.1
  have key := map_mk_eq (E := Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V))
    fun ξ => Relator.handle (D := D) i V W ξ
  rw [hR, hO, map_const_one] at key
  simp only [one_mul, mul_one, map_mul, map_leftFactor, map_rightFactor] at key
  change coef _ v φ * coef _ w ψ = coef _ w ψ * coef _ v φ
  rw [← coef_leftFactor_mul_rightFactor, ← coef_rightFactor_mul_leftFactor]
  exact congrArg (fun X => coef X (v ⊗ₜ[ℂ] w) _) key

section Transparent

variable (hq : G.IsFrobeniusOrder q) (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1)
include hq hD

/-- The relation of fusion when one factor is transparent. -/
theorem loopMatrix_fusion_of_transparent {l : SurfaceLoop g} (hl : l ∈ positiveLoops g)
    (V W : FreeLusztigRep G ℂ q) (h : V.obj.smallInvariants = ⊤ ∨ W.obj.smallInvariants = ⊤) :
    (show Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) ⊗[ℂ] moduliAlgebra D g from
        loopMatrix D g l (ModuliGenerators.tensorObj V W)) =
      leftFactor W.obj.V (loopMatrix D g l V) * rightFactor V.obj.V (loopMatrix D g l W) := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  have : Module.Finite ℂ W.obj.V := W.property.1
  have hR : rMatrix D V W = 1 := by
    rcases h with h | h
    · exact rMatrix_eq_one_left hq hD h W
    · exact rMatrix_eq_one_right hq hD h V
  have key := map_mk_eq (E := Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V))
        fun ξ => Relator.fusion (D := D) l hl V W ξ
  rw [hR, Ring.inverse_one, map_const_one] at key
  exact key.trans (map_factors _ _ _).1

/-- The coefficients of a loop matrix on a transparent object commute with all coefficients, for
generating loops. -/
theorem commute_coef_of_positive {l m : SurfaceLoop g} (hl : l ∈ positiveLoops g)
    (hm : m ∈ positiveLoops g) (V W : FreeLusztigRep G ℂ q) (hV : V.obj.smallInvariants = ⊤)
    (v : V.obj.V) (φ : Module.Dual ℂ V.obj.V) (w : W.obj.V) (ψ : Module.Dual ℂ W.obj.V) :
    Commute (coef (loopMatrix D g l V) v φ) (coef (loopMatrix D g m W) w ψ) := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  have : Module.Finite ℂ W.obj.V := W.property.1
  have hRl : rMatrix D V W = 1 := rMatrix_eq_one_left hq hD hV W
  have hRr : rMatrix D W V = 1 := rMatrix_eq_one_right hq hD hV W
  have hOl : rMatrixOp D V W = 1 := rMatrixOp_eq_one_left hq hD hV W
  have hOr : rMatrixOp D W V = 1 := rMatrixOp_eq_one_right hq hD hV W
  rcases eq_or_ne l m with rfl | hne
  · -- one loop: the exchange of the factors is a morphism
    let f : ModuliGenerators.tensorObj V W ⟶ ModuliGenerators.tensorObj W V :=
      ObjectProperty.homMk ⟨(TensorProduct.comm ℂ V.obj.V W.obj.V).toLinearMap,
        (comm_mem_homSubmodule hq hV W.obj).1, (comm_mem_homSubmodule hq hV W.obj).2⟩
    have h := (intertwines_loopMatrix (D := D) l f).coef_eq (v ⊗ₜ[ℂ] w)
      (TensorProduct.dualDistrib ℂ W.obj.V V.obj.V (ψ ⊗ₜ[ℂ] φ))
    have hf : TensorProduct.dualDistrib ℂ W.obj.V V.obj.V (ψ ⊗ₜ[ℂ] φ) ∘ₗ
        (TensorProduct.comm ℂ V.obj.V W.obj.V).toLinearMap =
          TensorProduct.dualDistrib ℂ V.obj.V W.obj.V (φ ⊗ₜ[ℂ] ψ) :=
      TensorProduct.ext' fun a b => by simp [mul_comm]
    change coef _ v φ * coef _ w ψ = coef _ w ψ * coef _ v φ
    rw [← coef_leftFactor_mul_rightFactor, ← coef_leftFactor_mul_rightFactor]
    refine (congrArg (coef _ (v ⊗ₜ[ℂ] w)) hf.symm).trans ?_
    refine Eq.trans ?_ ((h.symm).trans ?_)
    · exact congrArg (fun X => coef X (v ⊗ₜ[ℂ] w) _)
        (loopMatrix_fusion_of_transparent hq hD hl V W (Or.inl hV)).symm
    · exact congrArg (fun X => coef X (w ⊗ₜ[ℂ] v) _)
        (loopMatrix_fusion_of_transparent hq hD hl W V (Or.inr hV))
  · rcases lt_trichotomy l.handle m.handle with h | h | h
    · exact (commute_coef_handles hRr hl hm h w ψ v φ).symm
    · obtain ⟨i, rfl | rfl⟩ := hl <;> obtain ⟨j, rfl | rfl⟩ := hm <;>
        obtain rfl : i = j := h
      · exact absurd rfl hne
      · exact commute_coef_handle i hRl hOl v φ w ψ
      · exact (commute_coef_handle i hRr hOr w ψ v φ).symm
      · exact absurd rfl hne
    · exact commute_coef_handles hRl hm hl h v φ w ψ

/-- The coefficients of every loop matrix on a transparent object commute with those of every
loop matrix. -/
theorem commute_coef_loopMatrix (l m : SurfaceLoop g) (V W : FreeLusztigRep G ℂ q)
    (hV : V.obj.smallInvariants = ⊤) (v : V.obj.V) (φ : Module.Dual ℂ V.obj.V) (w : W.obj.V)
    (ψ : Module.Dual ℂ W.obj.V) :
    Commute (coef (loopMatrix D g l V) v φ) (coef (loopMatrix D g m W) w ψ) := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  have : Module.Finite ℂ W.obj.V := W.property.1
  have h1 : ∀ l' ∈ positiveLoops g, ∀ v φ w ψ,
      Commute (coef (loopMatrix D g l' V) v φ) (coef (loopMatrix D g m W) w ψ) := by
    intro l' hl' v φ w ψ
    rcases mem_positiveLoops_or m with hm | hm
    · exact commute_coef_of_positive hq hD hl' hm V W hV v φ w ψ
    · exact commute_coef_of_inverse (loopMatrix_inv_mul_loopMatrix m W)
        (loopMatrix_mul_loopMatrix_inv m W)
        (fun w ψ => commute_coef_of_positive hq hD hl' hm V W hV v φ w ψ) w ψ
  rcases mem_positiveLoops_or l with hl | hl
  · exact h1 l hl v φ w ψ
  · exact (commute_coef_of_inverse (loopMatrix_inv_mul_loopMatrix l V)
      (loopMatrix_mul_loopMatrix_inv l V) (fun v φ => (h1 _ hl v φ w ψ).symm) v φ).symm

/-- The matrices of every loop on transparent objects multiply without twist. -/
theorem loopMatrix_tensor (l : SurfaceLoop g) (V W : FreeLusztigRep G ℂ q)
    (hV : V.obj.smallInvariants = ⊤) :
    (show Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) ⊗[ℂ] moduliAlgebra D g from
        loopMatrix D g l (ModuliGenerators.tensorObj V W)) =
      leftFactor W.obj.V (loopMatrix D g l V) * rightFactor V.obj.V (loopMatrix D g l W) := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  have : Module.Finite ℂ W.obj.V := W.property.1
  rcases mem_positiveLoops_or l with hl | hl
  · exact loopMatrix_fusion_of_transparent hq hD hl V W (Or.inl hV)
  · rw [leftFactor_comm_rightFactor fun v φ w ψ =>
      (commute_coef_loopMatrix hq hD l l V W hV v φ w ψ).eq]
    refine left_inv_eq_right_inv
      (a := (show Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) ⊗[ℂ] moduliAlgebra D g from
        loopMatrix D g l.inv (ModuliGenerators.tensorObj V W)))
      (loopMatrix_mul_loopMatrix_inv l _) ?_
    rw [loopMatrix_fusion_of_transparent hq hD hl V W (Or.inl hV)]
    exact factor_mul_factor_eq_one (loopMatrix_inv_mul_loopMatrix l V)
      (loopMatrix_inv_mul_loopMatrix l W)

/-- **The coefficients of the loop matrices on a transparent object are central.** -/
theorem coef_loopMatrix_mem_center_of_bicharacter (l : SurfaceLoop g) (V : FreeLusztigRep G ℂ q)
    (hV : V.obj.smallInvariants = ⊤) (v : V.obj.V) (φ : Module.Dual ℂ V.obj.V) :
    coef (loopMatrix D g l V) v φ ∈ Subalgebra.center ℂ (moduliAlgebra D g) := by
  classical
  set x := coef (loopMatrix D g l V) v φ
  let _ : DecidableEq (SurfaceLoop g × FreeLusztigRep G ℂ q) := fun a b =>
    Classical.propDecidable (a = b)
  refine Subalgebra.mem_center_iff.2 fun a => ?_
  obtain ⟨t, ht⟩ := RingQuot.mkAlgHom_surjective ℂ
    (PresentedRel (ModuliGenerators.action G q g) {r | Relator D g r}) a
  obtain rfl : moduliAlgebra.mk D g t = a := ht
  induction t using TensorAlgebra.induction with
  | algebraMap c => rw [AlgHom.commutes]; exact Algebra.commutes c x
  | ι e =>
    induction e using DFinsupp.induction with
    | h0 => simp
    | ha j ξ f _ _ hf =>
      obtain ⟨m, W⟩ := j
      have : Module.Finite ℂ W.obj.V := W.property.1
      have hgen : moduliAlgebra.mk D g (TensorAlgebra.ι ℂ (DFinsupp.single (m, W) ξ)) =
          entriesOf (loopMatrix D g m W) ξ := by
        rw [loopMatrix, entriesOf_map, ModuliGenerators.matrix, universalMatrix,
          entriesOf_ofEntries, LinearMap.comp_apply, DFinsupp.lsingle_apply]
      have hc : Commute ((1 : Module.End ℂ W.obj.V) ⊗ₜ[ℂ] x) (loopMatrix D g m W) :=
        eq_of_coef (Module.finBasis ℂ W.obj.V) fun i j => by
          rw [(coef_scalar_mul x _ _ _).1, (coef_scalar_mul x _ _ _).2]
          exact commute_coef_loopMatrix hq hD l m V W hV v φ _ _
      have hone : entriesOf (loopMatrix D g m W) ξ * x = x * entriesOf (loopMatrix D g m W) ξ := by
        rw [← (entriesOf_scalar_mul x (loopMatrix D g m W) ξ).1,
          ← (entriesOf_scalar_mul x (loopMatrix D g m W) ξ).2, hc.eq]
      rw [map_add, map_add, add_mul, mul_add, hgen, hone, hf]
  | mul s t hs ht => rw [map_mul, mul_assoc, ht, ← mul_assoc, hs, mul_assoc]
  | add s t hs ht => rw [map_add, add_mul, mul_add, hs, ht]

omit hD in
/-- The same when the root of `q` has `ℓ`-th power one. -/
theorem coef_loopMatrix_mem_center (hr : D.qRoot ^ orderOf q = 1) (l : SurfaceLoop g)
    (V : FreeLusztigRep G ℂ q) (hV : V.obj.smallInvariants = ⊤) (v : V.obj.V)
    (φ : Module.Dual ℂ V.obj.V) :
    coef (loopMatrix D g l V) v φ ∈ Subalgebra.center ℂ (moduliAlgebra D g) :=
  coef_loopMatrix_mem_center_of_bicharacter hq (RibbonDatum.bicharacter_nsmul_left hr) l V hV v φ

end Transparent

end ChainFactorization

end
