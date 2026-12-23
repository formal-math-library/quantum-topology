/-
The theory of a π-finite space is unitary with positive definite forms.
-/
import Canon.Bordism.UnitaryTQFT
import Canon.Lemmas.Bordism.UnitaryOfReverse
import Canon.Lemmas.Bordism.Unoriented.ForgetMonoidal
import Canon.Lemmas.HomotopyFinite.ContractibleSum
import Canon.Lemmas.HomotopyFinite.NeighbourhoodExtension
import Canon.Lemmas.HomotopyFinite.RetractFinite

/-!
# The forms of the theory of a π-finite space

On the functions of the components of a mapping space the sum of the conjugate of one function
times the other against the homotopy weights is positive definite, the weights being positive.
By the total formula for the restriction to an end, the pairing of the image of a function under a
bordism with another one is a sum over the mapping space of the bordism, in which the two ends
play symmetric parts: reversal of orientation is adjunction.

## Main definitions

* `BordismB.HandleCalculus.SquareFree.quinnTQFT`: the theory of a space on oriented bordisms.
* `BordismB.HandleCalculus.SquareFree.form`: its forms.

## Main results

* `BordismB.HandleCalculus.SquareFree.isUnitary_quinnTQFT`, `form_self_re_pos`: unitary and
  positive.
-/

open CategoryTheory MonoidalCategory HomotopyFinite DeltaGeneratedQuillen Topology Module
open ContinuousMap (compRightContinuousMap)
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace BordismB.HandleCalculus.SquareFree

variable {T : Type} [TopologicalSpace T]

/-- The mapping spaces of compact manifolds into a π-finite space are π-finite. -/
theorem mappingFinite (hT : HasFiniteTotalHomotopy T) : MappingFinite T 3 :=
  ⟨fun M => by
    obtain ⟨N, K, hK, i, r, hr⟩ := exists_retract_gridComplex_euclidean M.carrier 3
    exact hasFiniteTotalHomotopy_of_retract hK i r hr hT,
  fun M N W => by
    obtain ⟨l, K, hK, i, r, hr⟩ := exists_retract_gridComplex_halfSpace W.carrier (3 + 1)
    exact hasFiniteTotalHomotopy_of_retract hK i r hr hT⟩

variable (hM : MappingFinite T 3)

/-- The theory of the space, on oriented bordisms. -/
def quinnTQFT : TQFT 3 (ModuleCat.{0} ℂ) :=
  let _ := theoryBraided (m := 3) ℂ hM
  TQFT.ofBraided (forgetFunctor 3 ⋙ theoryFunctor ℂ hM) inferInstance

section Pairing

variable {S S' : Unoriented.BordismB.ClosedManifold 3}

include hM in
/-- A closed manifold has finitely many components of maps to the space. -/
theorem finite_components (S : Unoriented.BordismB.ClosedManifold 3) :
    Finite (ZerothHomotopy C(S.carrier, T)) :=
  (hM.closed S).choose_spec.finite_zerothHomotopy

/-- The weighted sum of the conjugate of one function times the other. -/
def pairing (f g : StateSpace T ℂ S) : ℂ :=
  weightSum C(S.carrier, T) fun C => conj (f C) * g C

theorem pairing_eq_sum [Fintype (ZerothHomotopy C(S.carrier, T))] (f g : StateSpace T ℂ S) :
    pairing f g =
      ∑ C, (homotopyWeight C(S.carrier, T) C.out : ℂ) * (conj (f C) * g C) :=
  weightSum_eq_sum _

include hM in
/-- The pairing is hermitian. -/
theorem pairing_symm (f g : StateSpace T ℂ S) : pairing g f = conj (pairing f g) := by
  have := finite_components hM S
  have := Fintype.ofFinite (ZerothHomotopy C(S.carrier, T))
  rw [pairing_eq_sum, pairing_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun C _ => ?_
  simp only [map_mul, Complex.conj_conj, map_ratCast]
  ring

include hM in
/-- The pairing of a function with itself is positive. -/
theorem pairing_self_re_pos {f : StateSpace T ℂ S} (hf : f ≠ 0) : 0 < (pairing f f).re := by
  have := finite_components hM S
  have := Fintype.ofFinite (ZerothHomotopy C(S.carrier, T))
  obtain ⟨C, hC⟩ := Function.ne_iff.1 hf
  have hterm : ∀ D : ZerothHomotopy C(S.carrier, T),
      ((homotopyWeight C(S.carrier, T) D.out : ℂ) * (conj (f D) * f D)).re =
        (homotopyWeight C(S.carrier, T) D.out : ℝ) * Complex.normSq (f D) := fun D => by
    rw [← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_ratCast, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  rw [pairing_eq_sum, Complex.re_sum]
  simp only [hterm]
  refine Finset.sum_pos' (fun D _ => mul_nonneg
    (Rat.cast_nonneg.2 (homotopyWeight_pos (hM.closed S) _).le) (Complex.normSq_nonneg _))
    ⟨C, Finset.mem_univ _, mul_pos (Rat.cast_pos.2 (homotopyWeight_pos (hM.closed S) _))
      (Complex.normSq_pos.2 hC)⟩

include hM in
/-- The image under a bordism paired with a function, as a sum over the maps of the bordism. -/
theorem pairing_theoryMap (W : Unoriented.BordismB S S') (f : StateSpace T ℂ S)
    (g : StateSpace T ℂ S') :
    pairing (theoryMap hM W f) g = weightSum C(W.carrier, T) fun D =>
      conj (f (pi0Map (compRightContinuousMap T (Unoriented.BordismB.inEnd W)) D)) *
        g (pi0Map (compRightContinuousMap T (Unoriented.BordismB.outEnd W)) D) := by
  have hp := isSerreFibration_restrict_outEnd T W
  rw [weightSum_total hp (hM.bordism S S' W) (hM.closed S')]
  refine congrArg (weightSum C(S'.carrier, T)) (funext fun β => ?_)
  set p := compRightContinuousMap T (Unoriented.BordismB.outEnd W)
  set r := compRightContinuousMap T (Unoriented.BordismB.inEnd W)
  have := (hasFiniteTotalHomotopy_fibre hp (hM.bordism S S' W)
    (hM.closed S') β.out).choose_spec.finite_zerothHomotopy
  have := Fintype.ofFinite (ZerothHomotopy (Fibre p β.out))
  have hfib : ∀ C : ZerothHomotopy (Fibre p β.out), pi0Map p (pi0Map (fibreIncl p β.out) C) = β :=
    fun C => by
      obtain ⟨e, rfl⟩ := ZerothHomotopy.mk_surjective C
      rw [pi0Map_mk, pi0Map_mk]
      exact (congrArg ZerothHomotopy.mk e.2).trans (Quotient.out_eq β)
  show conj (weightSum (Fibre p β.out) fun C => f (pi0Map r (pi0Map (fibreIncl p β.out) C))) *
    g β = _
  simp only [weightSum_eq_sum, map_sum, map_mul, map_ratCast, Finset.sum_mul, hfib]
  exact Finset.sum_congr rfl fun C _ => mul_assoc _ _ _

/-- The pairing as a form. -/
def pairingForm (S : Unoriented.BordismB.ClosedManifold 3) :
    StateSpace T ℂ S →ₗ⋆[ℂ] StateSpace T ℂ S →ₗ[ℂ] ℂ :=
  have := finite_components hM S
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) pairing
    (fun f f' g => by
      simp only [pairing, ← weightSum_add]
      exact congrArg _ (funext fun C => by simp [add_mul]))
    (fun a f g => by
      simp only [pairing, smul_eq_mul, ← weightSum_smul]
      exact congrArg _ (funext fun C => by simp [mul_assoc]))
    (fun f g g' => by
      simp only [pairing, ← weightSum_add]
      exact congrArg _ (funext fun C => by simp [mul_add]))
    fun a f g => by
      simp only [pairing, smul_eq_mul, RingHom.id_apply, ← weightSum_smul]
      exact congrArg _ (funext fun C => by simp [mul_left_comm])

/-- The form is non-degenerate. -/
theorem bijective_pairingForm : Function.Bijective (pairingForm hM S) := by
  classical
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => by_contra fun h0 => ?_, fun L => ?_⟩
  · have h1 : pairingForm hM S x x = 0 := by rw [hx]; rfl
    exact (pairing_self_re_pos hM h0).ne' (by rw [show pairing x x = 0 from h1]; rfl)
  · have := finite_components hM S
    have := Fintype.ofFinite (ZerothHomotopy C(S.carrier, T))
    set w : ZerothHomotopy C(S.carrier, T) → ℂ := fun C =>
      (homotopyWeight C(S.carrier, T) C.out : ℂ)
    have hw : ∀ C, w C ≠ 0 := fun C =>
      Rat.cast_ne_zero.2 (homotopyWeight_pos (hM.closed S) _).ne'
    refine ⟨fun C => conj (L (Pi.single C 1) / w C), LinearMap.ext fun g => ?_⟩
    show pairing _ g = L g
    conv_rhs => rw [pi_eq_sum_univ' g, map_sum]
    rw [pairing_eq_sum]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [map_smul, smul_eq_mul, Complex.conj_conj, ← mul_assoc, mul_div_cancel₀ _ (hw C), mul_comm]

include hM in
/-- Under a swap of the ends the map of a bordism goes to its adjoint. -/
theorem pairing_theoryMap_adjoint (W : Unoriented.BordismB S S') (W' : Unoriented.BordismB S' S)
    (f : StateSpace T ℂ S) (g : StateSpace T ℂ S')
    (h : weightSum C(W'.carrier, T) (fun D =>
      conj (g (pi0Map (compRightContinuousMap T (Unoriented.BordismB.inEnd W')) D)) *
        f (pi0Map (compRightContinuousMap T (Unoriented.BordismB.outEnd W')) D)) =
      weightSum C(W.carrier, T) fun D =>
        conj (g (pi0Map (compRightContinuousMap T (Unoriented.BordismB.outEnd W)) D)) *
          f (pi0Map (compRightContinuousMap T (Unoriented.BordismB.inEnd W)) D)) :
    pairing (theoryMap hM W f) g = pairing f (theoryMap hM W' g) := by
  rw [pairing_symm hM (theoryMap hM W' g) f, pairing_theoryMap hM, pairing_theoryMap hM, h]
  have := (hM.bordism _ _ W).choose_spec.finite_zerothHomotopy
  have := Fintype.ofFinite (ZerothHomotopy C(W.carrier, T))
  simp only [weightSum_eq_sum, map_sum, map_mul, Complex.conj_conj, map_ratCast]
  exact Finset.sum_congr rfl fun C _ => by ring

end Pairing

/-- The form of the theory on a closed manifold. -/
def form (S : ClosedOrientedManifold 3) :
    (quinnTQFT hM).obj S →ₗ⋆[ℂ] (quinnTQFT hM).obj S →ₗ[ℂ] ℂ :=
  pairingForm hM S.forget

/-- The forms are positive definite. -/
theorem form_self_re_pos (S : ClosedOrientedManifold 3) (x : (quinnTQFT hM).obj S) (hx : x ≠ 0) :
    0 < (form hM S x x).re :=
  pairing_self_re_pos hM (S := S.forget) (f := x) hx

/-- The constant function one on the maps of the empty manifold has norm one. -/
theorem form_unit : form hM (𝟙_ (ClosedOrientedManifold 3))
    ((Functor.LaxMonoidal.ε (quinnTQFT hM).toFunctor).hom (1 : ℂ))
    ((Functor.LaxMonoidal.ε (quinnTQFT hM).toFunctor).hom (1 : ℂ)) = 1 := by
  have hu : (Functor.LaxMonoidal.ε (quinnTQFT hM).toFunctor).hom (1 : ℂ) = unitMap T ℂ 3 1 :=
    congrArg (fun φ => φ.hom (unitMap T ℂ 3 1)) ((theoryFunctor ℂ hM).map_id _)
  rw [hu]
  exact (weightSum_emptyMaps 3 (conj (1 : ℂ) * 1)).trans (by simp)

/-- Under a bordism with the opposite orientation the map goes to its adjoint. -/
theorem form_map_reverse {S S' : ClosedOrientedManifold 3} (W : S ⟶ S') (x : (quinnTQFT hM).obj S)
    (y : (quinnTQFT hM).obj S') : form hM S' (((quinnTQFT hM).map W).hom x) y =
      form hM S x (((quinnTQFT hM).map (Hom.reverse W : S' ⟶ S)).hom y) := by
  obtain ⟨W, rfl⟩ := Hom.exists_rep W
  exact pairing_theoryMap_adjoint hM W.forget W.reverse.forget x y rfl

/-- **The theory is unitary for its forms.** -/
theorem isUnitary_quinnTQFT : (quinnTQFT hM).IsUnitary (form hM) :=
  .of_map_reverse (fun S => pairing_symm hM (S := S.forget))
    (fun S => bijective_pairingForm hM (S := S.forget)) (form_unit hM) (form_map_reverse hM)

end BordismB.HandleCalculus.SquareFree

end
