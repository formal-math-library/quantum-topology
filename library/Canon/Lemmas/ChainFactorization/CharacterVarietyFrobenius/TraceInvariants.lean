/-
The quantum Frobenius on trace functions and on the moment map.
-/
import Canon.ChainFactorization.CharacterVariety
import Canon.Lemmas.ChainFactorization.CharacterVarietyFrobenius.InvariantMatrix
import Canon.Lemmas.ChainFactorization.CharacterVarietyFrobenius.MapExists
import Canon.Lemmas.Hopf.BialgHomAntipode

/-!
# The quantum Frobenius map on trace functions and on the moment map

A representation `V` of `G` gives a matrix of functions for each point of `G`, multiplicative in
the point.  For a word `P` in the tautological points of `G ^ (2 g)` the trace of this matrix is
invariant under conjugation, and the quantum Frobenius map sends it to the trace of the
corresponding product of loop matrices on `Fr^* V`.

* `ChainFactorization.trace_mem_coordinateRing`: invariance of the classical trace function.
* `ChainFactorization.IsFrobeniusMap.trace_mem_invariantsModulo`: its image represents an
  invariant class.
* `ChainFactorization.IsFrobeniusMap.map_momentMap`: the moment maps correspond.
* `ChainFactorization.IsFrobeniusMap.map_relationIdeal_le`: so the relations of the closed surface
  go into the moment ideal.
-/

open CategoryTheory TensorProduct QuantumGroup Coalgebra AffineGroup

noncomputable section

-- the module structures of `O(G)` agree only after unfolding its ring structure
set_option backward.isDefEq.respectTransparency false

namespace ChainFactorization

open ClassicalCharacterVariety

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ}

section PointMatrix

variable (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V]

/-- The matrix of functions `x ↦ x` on `V`, with values in `O(G)`. -/
def coeffMatrix : Module.End ℂ V.V ⊗[ℂ] ClassicalFunctions G :=
  ∑ i, ∑ j, LinearMap.smulRight ((Module.finBasis ℂ V.V).coord j) (Module.finBasis ℂ V.V i) ⊗ₜ[ℂ]
    ClassicalFunctions.coeff V (Module.finBasis ℂ V.V j) ((Module.finBasis ℂ V.V).coord i)

/-- The matrix of a point of `G` on `V`. -/
def pointMatrix {A : Type*} [CommRing A] [Algebra ℂ A]
    (P : Points ℂ (ClassicalFunctions G) A) : Module.End ℂ V.V ⊗[ℂ] A :=
  Algebra.TensorProduct.map (AlgHom.id ℂ _) P.hom (coeffMatrix V)

/-- The character of `V` as a function on `G`. -/
def characterFunction : ClassicalFunctions G :=
  entriesOf (coeffMatrix V) (LinearMap.trace ℂ V.V)

variable {A B : Type*} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]

/-- The trace of the matrix of a point is the value of the character at it. -/
theorem entriesOf_pointMatrix_trace (P : Points ℂ (ClassicalFunctions G) A) :
    entriesOf (pointMatrix V P) (LinearMap.trace ℂ V.V) = P.hom (characterFunction V) :=
  entriesOf_map _ _ _

/-- The coefficients of the matrix of a point are its values at the coefficients. -/
theorem coef_pointMatrix (P : Points ℂ (ClassicalFunctions G) A) (i j) :
    coef (pointMatrix V P) (Module.finBasis ℂ V.V j) ((Module.finBasis ℂ V.V).coord i) =
      P.hom (ClassicalFunctions.coeff V (Module.finBasis ℂ V.V j)
        ((Module.finBasis ℂ V.V).coord i)) := by
  rw [coef, pointMatrix, entriesOf_map]
  simp [coeffMatrix, entriesOf_tmul, Finsupp.single_apply, apply_ite, Finset.sum_ite_eq]

/-- An entry of the matrix of functions is the coefficient. -/
theorem entriesOf_coeffMatrix_applyₗ (v : V.V) (φ : Module.Dual ℂ V.V) :
    entriesOf (coeffMatrix V) (φ ∘ₗ LinearMap.applyₗ (R := ℂ) v) =
      ClassicalFunctions.coeff V v φ := by
  refine Hopf.DualSubalgebra.val_injective _ (LinearMap.ext fun a => ?_)
  let b := Module.finBasis ℂ V.V
  simp only [coeffMatrix, map_sum, LinearMap.sum_apply, entriesOf_tmul, map_smul,
    LinearMap.smul_apply]
  change ∑ i, ∑ j, φ ((b.coord j) v • b i) • b.coord i (V.ρ a (b j)) = φ (V.ρ a v)
  conv_rhs => rw [← b.sum_repr (V.ρ a v), ← b.sum_repr v]
  simp only [map_sum, map_smul, smul_eq_mul, Finsupp.coe_finset_sum, Finset.sum_apply,
    Finsupp.coe_smul, Pi.smul_apply, Module.Basis.coord_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- A coefficient of a product of matrices. -/
theorem coef_mul_eq_sum {ι W C : Type*} [Fintype ι] [AddCommGroup W] [Module ℂ W] [Ring C]
    [Algebra ℂ C] (b : Module.Basis ι ℂ W) (X Y : Module.End ℂ W ⊗[ℂ] C) (v : W)
    (φ : Module.Dual ℂ W) :
    coef (X * Y) v φ = ∑ m, coef X (b m) φ * coef Y v (b.coord m) := by
  induction X using TensorProduct.induction_on with
  | zero => simp [coef]
  | add s t hs ht => simp only [coef, add_mul, map_add, LinearMap.add_apply, Finset.sum_add_distrib,
      hs, ht] at *
  | tmul e a =>
    induction Y using TensorProduct.induction_on with
    | zero => simp [coef]
    | add s t hs ht =>
      simp only [coef, mul_add, map_add, LinearMap.add_apply, Finset.sum_add_distrib, hs, ht] at *
    | tmul f c =>
      have hf : φ (e (f v)) = ∑ m, b.coord m (f v) * φ (e (b m)) := by
        conv_lhs => rw [← b.sum_repr (f v), map_sum, map_sum]
        simp [map_smul, Module.Basis.coord_apply]
      simp [coef_tmul, hf, Finset.sum_smul, smul_smul, mul_comm]

/-- The coproduct of a coefficient. -/
theorem comul_classicalCoeff (v : V.V) (φ : Module.Dual ℂ V.V) :
    Coalgebra.comul (R := ℂ) (ClassicalFunctions.coeff V v φ) =
      ∑ i, ClassicalFunctions.coeff V (Module.finBasis ℂ V.V i) φ ⊗ₜ[ℂ]
        ClassicalFunctions.coeff V v ((Module.finBasis ℂ V.V).coord i) := by
  refine Hopf.DualSubalgebra.comul_eq
    (Hopf.FDRep.isClosed_coeffSubalgebra (isGroupRep_dual G)) fun x y => ?_
  refine (LinearMap.congr_fun (map_sum (Hopf.DualSubalgebra.tensor
    (Hopf.FDRep.coeffSubalgebra (isGroupRep G))) _ _) _).trans ?_
  rw [LinearMap.sum_apply]
  exact (Hopf.FDRep.coeff_mul_eq_sum
    ({ V := V.V, ρ := V.ρ } : Hopf.FDRep ℂ (G.envelopingAlgebra ℂ)) v φ x y).symm

/-- The matrix of a product of points is the product of their matrices. -/
theorem pointMatrix_mul (P Q : Points ℂ (ClassicalFunctions G) A) :
    pointMatrix V (P * Q) = pointMatrix V P * pointMatrix V Q := by
  refine eq_of_coef (Module.finBasis ℂ V.V) fun i j => ?_
  rw [coef_pointMatrix, coef_mul_eq_sum (Module.finBasis ℂ V.V), Points.mul_hom,
    AlgHom.comp_apply, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, comul_classicalCoeff]
  simp [map_sum, coef_pointMatrix]

/-- The matrix of the identity is the identity. -/
theorem pointMatrix_one : pointMatrix V (1 : Points ℂ (ClassicalFunctions G) A) = 1 := by
  refine eq_of_coef (Module.finBasis ℂ V.V) fun i j => ?_
  rw [coef_pointMatrix, coef_one, Points.one_hom_apply]
  congr 1
  change (Module.finBasis ℂ V.V).coord i (V.ρ 1 _) = _
  rw [map_one]
  rfl

/-- Over a commutative algebra the trace of a product does not depend on its order. -/
theorem entriesOf_mul_trace_comm (X Y : Module.End ℂ V.V ⊗[ℂ] A) :
    entriesOf (X * Y) (LinearMap.trace ℂ V.V) = entriesOf (Y * X) (LinearMap.trace ℂ V.V) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp [add_mul, mul_add, hs, ht]
  | tmul e a =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp [add_mul, mul_add, hs, ht]
    | tmul f b => simp [entriesOf_tmul, LinearMap.trace_mul_comm ℂ e f, mul_comm a b]

/-- The character has one value at conjugate points. -/
theorem characterFunction_conj (P c : Points ℂ (ClassicalFunctions G) A) :
    (c * P * c⁻¹).hom (characterFunction V) = P.hom (characterFunction V) := by
  rw [← entriesOf_pointMatrix_trace, ← entriesOf_pointMatrix_trace, pointMatrix_mul,
    entriesOf_mul_trace_comm, ← pointMatrix_mul, ← mul_assoc, inv_mul_cancel, one_mul]

end PointMatrix

/-- The subgroup of the points of `G` in `O(G ^ (2 g))` generated by the tautological points:
the words in the loops. -/
abbrev loopWords (G : ReductiveDatum I Λ) (g : ℕ) :
    Subgroup (Points ℂ (ClassicalFunctions G) (FramedRing (ClassicalFunctions G) g)) :=
  Subgroup.closure (Set.range (universalPoint (ClassicalFunctions G) g))

/-- **Trace functions are invariant**: the character of `V` at a word in the loops restricts to
an invariant function on the representations of the closed surface. -/
theorem trace_mem_coordinateRing (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V] {g : ℕ}
    {P : Points ℂ (ClassicalFunctions G) (FramedRing (ClassicalFunctions G) g)}
    (hP : P ∈ loopWords G g) :
    RepRing.mk (ClassicalFunctions G) g (P.hom (characterFunction V)) ∈
      CoordinateRing (ClassicalFunctions G) g := by
  let H := ClassicalFunctions G
  let ψ₁ := (Points.map (conjAction H g)).comp
    (Points.map (H := H) (RepRing.mk H g))
  let ψ₂ := ((MulAut.conj (conjugator H g)).toMonoidHom.comp
    (Points.map Algebra.TensorProduct.includeLeft)).comp (Points.map (H := H) (RepRing.mk H g))
  have h : Set.EqOn ψ₁ ψ₂ (loopWords G g : Set _) := by
    refine MonoidHom.eqOn_closure ?_
    rintro _ ⟨i, rfl⟩
    refine Points.ext fun u => ?_
    exact DFunLike.congr_fun (congrArg Points.hom
      (map_framedLift_universalPoint (conjugatePoint H g) i)) u
  have h' := congrArg (fun Q => Points.hom Q (characterFunction V)) (h hP)
  show conjAction H g _ = _
  refine Eq.trans h' ?_
  exact characterFunction_conj V _ _

variable {q : ℂˣ} {D : RibbonDatum G ℂ q} {g : ℕ}

/-- The trace is invariant under the coadjoint action of the quantum group on a pull-back. -/
theorem trace_conjMap_pullback (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V]
    (h : RestrictedUq G.latticeDatum ℂ q) (M : Module.End ℂ V.V) :
    LinearMap.trace ℂ V.V (conjMap (V.ρ.comp (G.quantumFrobenius q :
        RestrictedUq G.latticeDatum ℂ q →ₐ[ℂ] G.envelopingAlgebra ℂ)) h M) =
      Coalgebra.counit (R := ℂ) h * LinearMap.trace ℂ V.V M := by
  let F := G.quantumFrobenius q
  let r := ℛ ℂ h
  have e : conjMap (V.ρ.comp (F : RestrictedUq G.latticeDatum ℂ q →ₐ[ℂ] G.envelopingAlgebra ℂ))
      h M = conjMap V.ρ (F h) M := by
    rw [conjMap_apply _ _ _ _ r.eq,
      conjMap_apply V.ρ r.index (fun i => F (r.left i)) (fun i => F (r.right i))
        (by
          rw [← CoalgHomClass.map_comp_comul_apply F h, ← r.eq, map_sum]
          exact Finset.sum_congr rfl fun i _ => rfl)]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [AlgHom.comp_apply]
      rw [← Hopf.bialgHom_antipode F]
      rfl
  rw [e, ← CoalgHomClass.counit_comp_apply F h]
  generalize F h = a at e ⊢
  clear e
  induction a using UniversalEnvelopingAlgebra.hopfAlgebra.induction ℂ (G.lieAlgebra ℂ)
      generalizing M with
  | hr c =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, conjMap_one]
    simp [Bialgebra.counit_one]
  | hι x =>
    rw [conjMap_apply V.ρ (Finset.univ : Finset Bool)
      (fun b => cond b (ReductiveDatum.envelopingAlgebra.ι G ℂ x) 1)
      (fun b => cond b 1 (ReductiveDatum.envelopingAlgebra.ι G ℂ x))
      (by
        rw [show UniversalEnvelopingAlgebra.ι ℂ x = ReductiveDatum.envelopingAlgebra.ι G ℂ x
          from rfl, ReductiveDatum.envelopingAlgebra.comul_ι]
        simp)]
    rw [Fintype.sum_bool]
    simp only [cond_true, cond_false, map_one, mul_one, HopfAlgebra.antipode_one, one_mul]
    rw [show HopfAlgebra.antipode ℂ (ReductiveDatum.envelopingAlgebra.ι G ℂ x) =
      -ReductiveDatum.envelopingAlgebra.ι G ℂ x from
        UniversalEnvelopingAlgebra.hopfAlgebra.antipode_ι ℂ _ x]
    show _ = Coalgebra.counit (R := ℂ) (ReductiveDatum.envelopingAlgebra.ι G ℂ x) * _
    rw [ReductiveDatum.envelopingAlgebra.counit_ι G ℂ x]
    simp [LinearMap.trace_mul_comm ℂ M]
  | hmul a b ha hb =>
    rw [conjMap_mul, Module.End.mul_apply, hb, ha, Bialgebra.counit_mul]
    ring
  | hadd a b ha hb =>
    rw [map_add, LinearMap.add_apply, map_add, ha, hb, map_add, add_mul]

namespace IsFrobeniusMap

variable {Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g}

/-- The loop of the surface of a generator of `O(G ^ (2 g))`. -/
abbrev loopOf (i : Fin g ⊕ Fin g) : SurfaceLoop g := Sum.elim SurfaceLoop.b SurfaceLoop.aInv i

variable (hq : G.IsFrobeniusOrder q) (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V]

/-- The pull-back of `V`, of finite rank. -/
abbrev pullFree : FreeLusztigRep G ℂ q :=
  ⟨((ReductiveDatum.frobeniusPullback hq).obj V).obj, inferInstanceAs (Module.Finite ℂ V.V),
    Module.Free.of_divisionRing ℂ V.V⟩

/-- Every vector of the pull-back is invariant under the small quantum group. -/
theorem smallInvariants_pullFree : (pullFree hq V).obj.smallInvariants = ⊤ :=
  smallInvariants_pullObj hq
    ({ V := V.V, ρ := V.ρ } : Hopf.FDRep ℂ (G.envelopingAlgebra ℂ))
    (isGroupRep_of_classicalRep G V)

variable (hFr : IsFrobeniusMap D g Fr)
include hFr

/-- The matrix of a tautological point goes to the matrix of its loop. -/
theorem map_pointMatrix_universalPoint (i : Fin g ⊕ Fin g) :
    Algebra.TensorProduct.map (AlgHom.id ℂ _) Fr
        (pointMatrix V (universalPoint (ClassicalFunctions G) g i)) =
      loopMatrix D g (loopOf i) (pullFree hq V) := by
  obtain ⟨_, h⟩ := hFr
  refine eq_of_coef (Module.finBasis ℂ V.V) fun a b => ?_
  rw [coef, entriesOf_map, ← coef, coef_pointMatrix]
  rcases i with n | n
  · exact (h V ‹_› n _ _).1
  · exact (h V ‹_› n _ _).2

/-- The matrix of the inverse of a tautological point goes to the inverse loop matrix. -/
theorem map_pointMatrix_universalPoint_inv (i : Fin g ⊕ Fin g) :
    Algebra.TensorProduct.map (AlgHom.id ℂ _) Fr
        (pointMatrix V (universalPoint (ClassicalFunctions G) g i)⁻¹) =
      loopMatrix D g (loopOf i).inv (pullFree hq V) := by
  refine left_inv_eq_right_inv (a := loopMatrix D g (loopOf i) (pullFree hq V)) ?_
    (loopMatrix_mul_loopMatrix_inv (loopOf i) (pullFree hq V))
  refine (congrArg (Algebra.TensorProduct.map (AlgHom.id ℂ _) Fr
    (pointMatrix V (universalPoint (ClassicalFunctions G) g i)⁻¹) * ·)
      (map_pointMatrix_universalPoint hq V hFr i).symm).trans ?_
  rw [← map_mul, ← pointMatrix_mul, inv_mul_cancel, pointMatrix_one, map_one]

/-- The images of the matrices of words in the loops are invariant. -/
theorem isInvariantMatrix_map_pointMatrix
    {P : Points ℂ (ClassicalFunctions G) (FramedRing (ClassicalFunctions G) g)}
    (hP : P ∈ loopWords G g) :
    IsInvariantMatrix (pullFree hq V).obj.ρ (moduliAlgebra.action D g)
      (Algebra.TensorProduct.map (AlgHom.id ℂ (Module.End ℂ V.V)) Fr (pointMatrix V P)) := by
  induction hP using Subgroup.closure_induction'' with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [map_pointMatrix_universalPoint hq V hFr]
    exact isInvariantMatrix_loopMatrix _ _
  | inv_mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [map_pointMatrix_universalPoint_inv hq V hFr]
    exact isInvariantMatrix_loopMatrix _ _
  | one => rw [pointMatrix_one, map_one]; exact isInvariantMatrix_one _ _
  | mul x y _ _ hx hy => rw [pointMatrix_mul, map_mul]; exact hx.mul _ _ hy

/-- **Trace functions go to invariant classes**: for a word in the loops the value of the map at
the character of `V` is invariant, and so is its class. -/
theorem trace_mem_invariantsModulo
    {P : Points ℂ (ClassicalFunctions G) (FramedRing (ClassicalFunctions G) g)}
    (hP : P ∈ loopWords G g) :
    Submodule.Quotient.mk (Fr (P.hom (characterFunction V))) ∈ invariantsModulo D g := by
  obtain ⟨hq, -⟩ := id hFr
  refine mk_mem_invariantsModulo_iff.2 fun h => ?_
  rw [← entriesOf_pointMatrix_trace, ← entriesOf_map]
  refine Eq.mpr (congrArg (· ∈ momentIdeal D g) (sub_eq_zero.2 ?_)) (zero_mem _)
  exact (isInvariantMatrix_map_pointMatrix hq V hFr hP).act_entriesOf _ _
    (trace_conjMap_pullback V) h

/-- **The moment maps correspond**: the coefficient of the product of the commutators goes to the
coefficient of the quantum boundary matrix. -/
theorem map_momentMap (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1) :
    Algebra.TensorProduct.map (AlgHom.id ℂ _) Fr
        (pointMatrix V (commutatorProduct (universalPoint (ClassicalFunctions G) g))) =
      momentMatrix D g (pullFree hq V) := by
  let F : Points ℂ (ClassicalFunctions G) (FramedRing (ClassicalFunctions G) g) →*
      Module.End ℂ V.V ⊗[ℂ] moduliAlgebra D g :=
    { toFun := fun P => Algebra.TensorProduct.map (AlgHom.id ℂ _) Fr (pointMatrix V P)
      map_one' := by rw [pointMatrix_one, map_one]
      map_mul' := fun P Q => by rw [pointMatrix_mul, map_mul] }
  change F _ = _
  rw [commutatorProduct, map_list_prod, List.map_ofFn, momentMatrix]
  refine congrArg List.prod (congrArg List.ofFn (funext fun n => ?_))
  rw [Function.comp_apply, commutatorElement_def, map_mul, map_mul, map_mul, handleMatrix,
    twistSqInv_eq_one_of_bicharacter hq hD (smallInvariants_pullFree hq V)]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_) ?_
  · exact (map_pointMatrix_universalPoint hq V hFr (.inl n)).trans (one_mul _).symm
  · exact map_pointMatrix_universalPoint hq V hFr (.inr n)
  · exact map_pointMatrix_universalPoint_inv hq V hFr (.inl n)
  · exact map_pointMatrix_universalPoint_inv hq V hFr (.inr n)

omit [Module.Finite ℂ V.V] in
set_option maxHeartbeats 800000 in
-- membership in `O(G)` unfolds through two subalgebras
/-- The relations of the closed surface go into the moment ideal. -/
theorem map_relationIdeal_le_of_bicharacter (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1)
    {f : FramedRing (ClassicalFunctions G) g}
    (hf : f ∈ relationIdeal (ClassicalFunctions G) g) : Fr f ∈ momentIdeal D g := by
  classical
  obtain ⟨hq, -⟩ := id hFr
  let Ψ : ClassicalFunctions G →ₗ[ℂ] moduliAlgebra D g := Fr.toLinearMap ∘ₗ
    ((momentMap (ClassicalFunctions G) g).toLinearMap -
      Algebra.linearMap ℂ _ ∘ₗ Coalgebra.counit)
  let S : Submodule ℂ (ClassicalFunctions G) :=
    (Submodule.restrictScalars ℂ (momentIdeal D g)).comap Ψ
  have key : ∀ (u) (hu : u ∈ Hopf.FDRep.coeffSubalgebra (isGroupRep G)),
      u ∈ Hopf.FDRep.coeffSpan (isGroupRep G) → (⟨u, hu⟩ : ClassicalFunctions G) ∈ S := by
    intro u hu hu'
    induction hu' using Submodule.span_induction with
    | mem u h =>
      obtain ⟨M, hM, v, φ, rfl⟩ := h
      let V' := toClassicalRep G M hM
      have : Module.Finite ℂ V'.V := inferInstanceAs (Module.Finite ℂ M.V)
      show Ψ (ClassicalFunctions.coeff V' v φ) ∈ momentIdeal D g
      let L : Module.Dual ℂ (Module.End ℂ V'.V) := φ ∘ₗ LinearMap.applyₗ (R := ℂ) v
      have hcoef : ∀ {A : Type _} [CommRing A] [Algebra ℂ A]
          (P : Points ℂ (ClassicalFunctions G) A),
          entriesOf (pointMatrix V' P) L = P.hom (entriesOf (coeffMatrix V') L) :=
        fun P => entriesOf_map _ _ _
      have hL : entriesOf (coeffMatrix V') L = ClassicalFunctions.coeff V' v φ :=
        entriesOf_coeffMatrix_applyₗ V' v φ
      refine Ideal.subset_span ⟨pullFree hq V', L, ?_⟩
      refine Eq.trans ?_ (congrArg (fun X => entriesOf (X - 1) L) (map_momentMap hq V' hFr hD))
      have h1 : Algebra.TensorProduct.map (AlgHom.id ℂ (Module.End ℂ V'.V)) Fr
          (pointMatrix V' (commutatorProduct (universalPoint (ClassicalFunctions G) g))) - 1 =
          Algebra.TensorProduct.map (AlgHom.id ℂ (Module.End ℂ V'.V)) Fr
          (pointMatrix V' (commutatorProduct (universalPoint (ClassicalFunctions G) g)) -
            pointMatrix V' 1) := by
        rw [map_sub, pointMatrix_one, map_one]
      rw [h1, entriesOf_map, map_sub, LinearMap.sub_apply, hcoef, hcoef, hL]
      rfl
    | zero => exact S.zero_mem
    | add x y hx1 hy1 h h' =>
      show ((⟨x, hx1⟩ : ClassicalFunctions G) + (⟨y, hy1⟩ : ClassicalFunctions G)) ∈ S
      exact add_mem (h hx1) (h' hy1)
    | smul c x hx1 h =>
      show (c • (⟨x, hx1⟩ : ClassicalFunctions G)) ∈ S
      exact Submodule.smul_mem S c (h hx1)
  rw [relationIdeal] at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, rfl⟩ := hx
    have hu : Ψ u ∈ momentIdeal D g := key _ u.2 u.2
    exact hu
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hx

/-- The same when the root of `q` has `ℓ`-th power one. -/
theorem map_relationIdeal_le (hr : D.qRoot ^ orderOf q = 1)
    {f : FramedRing (ClassicalFunctions G) g}
    (hf : f ∈ relationIdeal (ClassicalFunctions G) g) : Fr f ∈ momentIdeal D g :=
  map_relationIdeal_le_of_bicharacter hFr (RibbonDatum.bicharacter_nsmul_left hr) hf

end IsFrobeniusMap

end ChainFactorization

end
