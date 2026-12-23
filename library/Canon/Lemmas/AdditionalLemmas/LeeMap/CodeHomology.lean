/-
The homology that Lee's field theory gives to a link diagram is the Lee homology of its code.
-/
import Canon.Lemmas.BarNatan.CodeHomology
import Canon.Lemmas.AdditionalLemmas.LeeMap.EmbeddedComplex
import Canon.Lemmas.Lee.HomologicalGrading
import Canon.Topology.Knot.Khovanov.Cobordism.LeeMap
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Lee homology from the code of a diagram

A diagram without ends carries two Lee complexes: Lee's field theory applied to the bracket of
cobordisms, and the complex of enhanced states of its code.  The loops of a smoothing are the
circles of the state, and the matrix of a saddle is the edge map, so the two complexes have the
same homology.

## Main results

* `AdditionalLemmas.parityEntry_stateCobordism_update`: the matrix of an edge of the cube.
* `AdditionalLemmas.nonempty_homology_leeTQFT_linearEquiv`: the homology of a diagram under Lee's field
  theory is the Lee homology `Kh′` of its code, in every degree.
-/

open BarNatan CategoryTheory Diagram
open scoped ChangeOfRings TensorProduct

noncomputable section

namespace AdditionalLemmas

/-- **The matrix of an edge in Lee's theory.**  The cobordism of an edge of the cube has the matrix
of the multiplication `m′` or of the comultiplication `Δ′` on the circles through the changed
crossing. -/
theorem parityEntry_stateCobordism_update (Q : PD) {s t : Q.State} {c : Q.Crossing}
    (hc : s c = false) (ht : t = Function.update s c true) (ℓ : Q.Circle s → Bool)
    (ℓ' : Q.Circle t → Bool) :
    (ArcDiagram.stateCobordism Q s t).parityEntry (ArcDiagram.labelState Q s ℓ)
        (ArcDiagram.labelState Q t ℓ') =
      KhovanovB.CubeCommutes.edgeCoeff (Q.circleOf s) (Q.circleOf t) (Q.edgeOf (c, 0))
        (Q.edgeOf (c, 2)) KhovanovB.leeMulCoeff KhovanovB.leeComulCoeff ℓ ℓ' := by
  have hm : KhovanovB.leeMulCoeff =
      fun a b d => Cobordism.parityFactor 0 (a.toNat + b.toNat + (!d).toNat) := by
    funext a b d
    revert a b d
    decide
  have hΔ : KhovanovB.leeComulCoeff =
      fun a b d => Cobordism.parityFactor 0 ((!b).toNat + (!d).toNat + a.toNat) := by
    funext a b d
    revert a b d
    decide
  unfold Cobordism.parityEntry
  rw [ArcDiagram.closed_stateCobordism, Multiset.map_zero, Multiset.prod_zero, mul_one, hm, hΔ]
  exact ArcDiagram.prod_stateCobordism_update Q rfl rfl rfl hc ht ℓ ℓ'

/-- For arcs and over strands equal to those of a code, the labellings of the circles of a state are
the states of the smoothing, and edge cobordisms act by the edge maps of Lee's complex. -/
theorem exists_leeLabelEquiv_of_eq (Q : PD) (A : ArcDiagram (Fin Q.numCrossings) (fun _ => 4) 0)
    (ov : Fin Q.numCrossings → Bool) (hA : ArcDiagram.ofPD Q = A) (hov : Q.oddOver = ov) :
    ∃ L : ∀ s : Q.State, (Q.Circle s → Bool) ≃
        Finset (A.smoothing fun c => crossingSmoothing (ov c) (s c)).Loop,
      ∀ (s : Q.State) (c : Q.Crossing), s c = false →
        ∀ (ℓ : Q.Circle s → Bool) (ℓ' : Q.Circle (Function.update s c true) → Bool),
          KhovanovB.edgeIncidence KhovanovB.leeMulCoeff KhovanovB.leeComulCoeff Q c ⟨s, ℓ⟩
              ⟨Function.update s c true, ℓ'⟩ =
            (A.map fun i => crossingCob (ov i) (s i) (Function.update s c true i)).parityEntry
              (L s ℓ) (L (Function.update s c true) ℓ') := by
  subst hA hov
  refine ⟨fun s => Equiv.ofBijective _ (ArcDiagram.labelState_bijective Q s),
    fun s c hc ℓ ℓ' => ?_⟩
  exact (ArcDiagram.edgeIncidence_update_eq_edgeCoeff Q _ _ hc ℓ ℓ').trans
    (parityEntry_stateCobordism_update Q hc rfl ℓ ℓ').symm

variable (D : OrientedTangleDiagram [])

/-- The labellings of the circles of the states of the code are the states of the smoothings of the
diagram, with the same edge maps in Lee's complex. -/
theorem exists_leeLabelEquiv :
    ∃ L : ∀ s : D.State, (D.toPD.Circle s → Bool) ≃ Finset (D.smoothing s).Loop,
      ∀ (s : D.State) (c : Fin D.numCrossings), s c = false →
        ∀ (ℓ : D.toPD.Circle s → Bool) (ℓ' : D.toPD.Circle (Function.update s c true) → Bool),
          KhovanovB.edgeIncidence KhovanovB.leeMulCoeff KhovanovB.leeComulCoeff D.toPD c ⟨s, ℓ⟩
              ⟨Function.update s c true, ℓ'⟩ =
            (D.cubeCob s (Function.update s c true)).parityEntry
              (L s ℓ) (L (Function.update s c true) ℓ') :=
  exists_leeLabelEquiv_of_eq D.toPD D.arcs D.oddOver D.ofPD_toPD D.oddOver_toPD

/-- The vectors of Lee's theory on a collection of loops, in the basis of pure tensors. -/
def stateCoord (O : Smoothing 0) : leeTQFT.obj (Cob3l.of O) ≃ₗ[ℚ] (Finset O.Loop → ℚ) :=
  TensorProduct.piScalarRight ℤ ℚ ℚ (Finset O.Loop)

/-- The image of a pure tensor under a surface is its row of the matrix of the surface. -/
theorem stateCoord_map_single {O O' : Smoothing 0} (C : Cobordism O O') (S : Finset O.Loop) :
    stateCoord O' (leeTQFT.map (Cob3l.homMk C) ((stateCoord O).symm (Pi.single S 1))) =
      fun S' => (C.parityEntry S S' : ℚ) := by
  have h1 : (stateCoord O).symm (Pi.single S 1) =
      (1 : ℚ) ⊗ₜ[ℤ, Int.castRingHom ℚ] (Pi.single S 1 : Finset O.Loop → ℤ) :=
    TensorProduct.piScalarRight_symm_single ℤ ℚ ℚ (Finset O.Loop) 1 S
  rw [h1]
  refine (congrArg (stateCoord O') (ModuleCat.ExtendScalars.map_tmul (Int.castRingHom ℚ)
    (parityFunctor.map (Cob3l.homMk C)) (1 : ℚ) (Pi.single S 1 : Finset O.Loop → ℤ))).trans ?_
  refine (TensorProduct.piScalarRightHom_tmul ℤ ℚ ℚ (Finset O'.Loop) 1 _).trans ?_
  funext S'
  rw [parityFunctor_map_homMk]
  simp [Pi.single_apply]

/-- A surface acts by its matrix in the bases of pure tensors. -/
theorem stateCoord_map {O O' : Smoothing 0} (C : Cobordism O O') (w : leeTQFT.obj (Cob3l.of O))
    (S' : Finset O'.Loop) :
    stateCoord O' (leeTQFT.map (Cob3l.homMk C) w) S' =
      ∑ S, stateCoord O w S * (C.parityEntry S S' : ℚ) := by
  obtain ⟨u, rfl⟩ := (stateCoord O).symm.surjective w
  have h : (stateCoord O').toLinearMap ∘ₗ (leeTQFT.map (Cob3l.homMk C)).hom ∘ₗ
      (stateCoord O).symm.toLinearMap =
      Matrix.vecMulLinear (Matrix.of fun S S' => (C.parityEntry S S' : ℚ)) := by
    refine LinearMap.pi_ext' fun S => LinearMap.ext_ring ?_
    refine (stateCoord_map_single C S).trans ?_
    funext S'
    simp
  rw [LinearEquiv.apply_symm_apply]
  exact congrFun (LinearMap.congr_fun h u) S'

section Code

variable {Q : PD}

/-- A combination of the labellings of the circles of a state as a chain of the code. -/
def overState (t : Q.State) :
    ((Q.Circle t → Bool) → ℚ) →ₗ[ℚ] (KhovanovB.EnhancedState Q → ℚ) :=
  Function.ExtendByZero.linearMap ℚ (KhovanovB.EnhancedState.mk t)

/-- The chain of a state on an enhanced state over it. -/
theorem overState_apply_self (t : Q.State) (w : (Q.Circle t → Bool) → ℚ) (ℓ : Q.Circle t → Bool) :
    overState t w ⟨t, ℓ⟩ = w ℓ := by
  have h : Function.Injective (KhovanovB.EnhancedState.mk t) :=
    fun _ _ h => eq_of_heq (KhovanovB.EnhancedState.mk.inj h).2
  exact h.extend_apply w (fun _ => 0) ℓ

/-- The chain of a state vanishes away from it. -/
theorem overState_apply_of_ne {t : Q.State} (w : (Q.Circle t → Bool) → ℚ)
    {y : KhovanovB.EnhancedState Q} (h : y.state ≠ t) : overState t w y = 0 :=
  Function.extend_apply' w (fun _ => 0) y fun ⟨_, hx⟩ => h (hx ▸ rfl)

/-- Lee's differential on the chain of a state. -/
theorem leeDifferential_overState (t : Q.State) (w : (Q.Circle t → Bool) → ℚ)
    (y : KhovanovB.EnhancedState Q) :
    KhovanovB.leeDifferential Q (overState t w) y =
      ∑ ℓ, w ℓ * (KhovanovB.leeIncidence Q ⟨t, ℓ⟩ y : ℚ) := by
  show ∑ x, overState t w x * (KhovanovB.leeIncidence Q x y : ℚ) = _
  rw [← (KhovanovB.EnhancedState.equivSigma Q).symm.sum_comp, Fintype.sum_sigma]
  refine (Finset.sum_eq_single (a := t) (fun s _ hs => Finset.sum_eq_zero fun ℓ _ =>
    mul_eq_zero_of_left (overState_apply_of_ne w (y := ⟨s, ℓ⟩) hs) _)
    fun h => absurd (Finset.mem_univ _) h).trans ?_
  exact Finset.sum_congr rfl fun ℓ _ => congrArg (· * _) (overState_apply_self t w ℓ)

/-- The matrix of Lee's differential along an edge of the cube is the edge map with the sign of the
edge. -/
theorem leeIncidence_update {t : Q.State} {c : Q.Crossing} (hc : t c = false)
    (ℓ : Q.Circle t → Bool) (ℓ' : Q.Circle (Function.update t c true) → Bool) :
    KhovanovB.leeIncidence Q ⟨t, ℓ⟩ ⟨Function.update t c true, ℓ'⟩ =
      cubeSign Fin.instLinearOrder t (Function.update t c true) *
        KhovanovB.edgeIncidence KhovanovB.leeMulCoeff KhovanovB.leeComulCoeff Q c ⟨t, ℓ⟩
          ⟨Function.update t c true, ℓ'⟩ := by
  have hs : cubeSign Fin.instLinearOrder t (Function.update t c true) = KhovanovB.edgeSign t c :=
    (cubeSign_update Fin.instLinearOrder hc).trans (edgeSign_eq_neg_one_pow Q t c).symm
  rw [hs]
  refine Finset.sum_eq_single (a := c) (fun c' _ hc' => ?_) fun h => absurd (Finset.mem_univ _) h
  refine mul_eq_zero_of_right _ (if_neg fun hh => ?_)
  have h1 := congrFun hh.2.1 c'
  have h2 : t c' = false := hh.1
  exact Bool.false_ne_true (h2.symm.trans ((Function.update_of_ne hc' _ _).symm.trans
    (h1.trans (Function.update_self _ _ _))))

/-- The matrix of Lee's differential vanishes where the cube has no edge. -/
theorem leeIncidence_of_not_isCubeEdge {t u : Q.State} (h : ¬ IsCubeEdge t u)
    (ℓ : Q.Circle t → Bool) (ℓ' : Q.Circle u → Bool) :
    KhovanovB.leeIncidence Q ⟨t, ℓ⟩ ⟨u, ℓ'⟩ = 0 := by
  unfold KhovanovB.leeIncidence KhovanovB.cubeIncidence
  refine Finset.sum_eq_zero fun c _ => mul_eq_zero_of_right _ (if_neg fun hh => h ?_)
  have h2 : u = Function.update t c true := hh.2.1
  rw [h2]
  exact isCubeEdge_update hh.1

end Code

variable (L : ∀ s : D.State, (D.toPD.Circle s → Bool) ≃ Finset (D.smoothing s).Loop)

/-- The vectors of Lee's theory on the smoothing of a state as chains of the code. -/
def stateChain (t : D.State) : leeTQFT.obj (Cob3l.of (D.smoothing t)) →ₗ[ℚ]
    (KhovanovB.EnhancedState D.toPD → ℚ) :=
  overState (Q := D.toPD) t ∘ₗ (LinearEquiv.funCongrLeft ℚ ℚ (L t)).toLinearMap ∘ₗ
    (stateCoord (D.smoothing t)).toLinearMap

/-- The chain of a vector over its state, in the basis of pure tensors. -/
theorem stateChain_apply_self (t : D.State) (w : leeTQFT.obj (Cob3l.of (D.smoothing t)))
    (ℓ : D.toPD.Circle t → Bool) :
    stateChain D L t w ⟨t, ℓ⟩ = stateCoord (D.smoothing t) w (L t ℓ) :=
  overState_apply_self (Q := D.toPD) t _ ℓ

/-- The chain of a vector vanishes away from its state. -/
theorem stateChain_apply_of_ne {t : D.State} (w : leeTQFT.obj (Cob3l.of (D.smoothing t)))
    {y : KhovanovB.EnhancedState D.toPD} (h : y.state ≠ t) : stateChain D L t w y = 0 :=
  overState_apply_of_ne (Q := D.toPD) _ h

variable (hL : ∀ (s : D.State) (c : Fin D.numCrossings), s c = false →
  ∀ (ℓ : D.toPD.Circle s → Bool) (ℓ' : D.toPD.Circle (Function.update s c true) → Bool),
    KhovanovB.edgeIncidence KhovanovB.leeMulCoeff KhovanovB.leeComulCoeff D.toPD c ⟨s, ℓ⟩
        ⟨Function.update s c true, ℓ'⟩ =
      (D.cubeCob s (Function.update s c true)).parityEntry (L s ℓ)
        (L (Function.update s c true) ℓ'))

include hL in
/-- On the chain of a vector Lee's differential is given by the signed edge maps. -/
theorem leeDifferential_stateChain (t u : D.State) (w : leeTQFT.obj (Cob3l.of (D.smoothing t)))
    (ℓ' : D.toPD.Circle u → Bool) :
    KhovanovB.leeDifferential D.toPD (stateChain D L t w) ⟨u, ℓ'⟩ =
      stateCoord (D.smoothing u)
        (leeTQFT.map (cubeEdge D.cubeEdgeMap Fin.instLinearOrder t u) w) (L u ℓ') := by
  refine (leeDifferential_overState (Q := D.toPD) t _ _).trans ?_
  by_cases he : IsCubeEdge t u
  · obtain ⟨c, hc, rfl⟩ := he.exists_update
    rw [cubeEdge_eq _ _ he, Functor.map_zsmul]
    have h1 : stateCoord (D.smoothing (Function.update t c true))
        ((cubeSign Fin.instLinearOrder t (Function.update t c true) •
          leeTQFT.map (D.cubeEdgeMap t (Function.update t c true))).hom w) =
        cubeSign Fin.instLinearOrder t (Function.update t c true) •
          stateCoord (D.smoothing (Function.update t c true))
            (leeTQFT.map (D.cubeEdgeMap t (Function.update t c true)) w) :=
      map_zsmul _ _ _
    refine Eq.trans ?_ (congrFun h1 _).symm
    rw [Pi.smul_apply]
    refine Eq.trans ?_ (congrArg _ (stateCoord_map _ w _).symm)
    let : Fintype (D.toPD.Circle t → Bool) := inferInstanceAs (Fintype
      (D.toPD.Circle (show D.toPD.State from t) → Bool))
    rw [← (L t).sum_comp, zsmul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [← hL t c hc ℓ ℓ']
    refine (congrArg (fun n : ℤ => _ * (n : ℚ))
      (leeIncidence_update (Q := D.toPD) hc ℓ ℓ')).trans ?_
    push_cast
    exact mul_left_comm _ _ _
  · rw [cubeEdge_eq_zero _ _ he, Functor.map_zero]
    refine (Finset.sum_eq_zero fun ℓ _ => mul_eq_zero_of_right _ ?_).trans
      (congrFun (map_zero (stateCoord (D.smoothing u))) _).symm
    exact_mod_cast leeIncidence_of_not_isCubeEdge (Q := D.toPD) he ℓ ℓ'

variable (so : LinearOrder D.State) (h : IsCommCube D.cubeEdgeMap) (shift : ℤ)

/-- The complex that Lee's theory makes of the cube of a diagram. -/
abbrev leeComplex : CochainComplex (ModuleCat.{0} ℚ) ℤ :=
  ((matLift leeTQFT).mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (cubeComplex D.cubeEdgeMap h Fin.instLinearOrder so shift)

/-- The component of a chain at a vertex of the cube. -/
abbrev leeComponent (n : ℤ) (a : Fin (cubeLayer D.Crossing shift n).card) :
    (leeComplex D so h shift).X n ⟶
      leeTQFT.obj (Cob3l.of (D.smoothing (cubeVertex so shift n a))) :=
  Limits.biproduct.π (fun p => leeTQFT.obj (Cob3l.of (D.smoothing (cubeVertex so shift n p)))) a

/-- The components of a boundary are the sums of the images of the components of the chain. -/
theorem leeComponent_d (n : ℤ) (z : (leeComplex D so h shift).X n)
    (b : Fin (cubeLayer D.Crossing shift (n + 1)).card) :
    leeComponent D so h shift (n + 1) b ((leeComplex D so h shift).d n (n + 1) z) =
      ∑ a, leeTQFT.map (cubeEdge D.cubeEdgeMap Fin.instLinearOrder (cubeVertex so shift n a)
        (cubeVertex so shift (n + 1) b)) (leeComponent D so h shift n a z) := by
  have h1 : (leeComplex D so h shift).d n (n + 1) ≫ leeComponent D so h shift (n + 1) b =
      ∑ a, leeComponent D so h shift n a ≫ leeTQFT.map (cubeEdge D.cubeEdgeMap Fin.instLinearOrder
        (cubeVertex so shift n a) (cubeVertex so shift (n + 1) b)) := by
    rw [Functor.mapHomologicalComplex_obj_d, cubeComplex_d]
    exact (Limits.biproduct.matrix_π _ _).trans Limits.biproduct.desc_eq
  refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h1) z).trans ?_
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  rfl

/-- The chains of the complex as chains of the code. -/
def codeChain (n : ℤ) : (leeComplex D so h shift).X n →ₗ[ℚ] (KhovanovB.EnhancedState D.toPD → ℚ) :=
  ∑ a, stateChain D L (cubeVertex so shift n a) ∘ₗ (leeComponent D so h shift n a).hom

/-- The chain of the code on an enhanced state over a vertex of the layer. -/
theorem codeChain_apply (n : ℤ) (z : (leeComplex D so h shift).X n)
    (a : Fin (cubeLayer D.Crossing shift n).card)
    (ℓ : D.toPD.Circle (cubeVertex so shift n a) → Bool) :
    codeChain D L so h shift n z ⟨cubeVertex so shift n a, ℓ⟩ =
      stateCoord (D.smoothing (cubeVertex so shift n a)) (leeComponent D so h shift n a z)
        (L (cubeVertex so shift n a) ℓ) := by
  unfold codeChain
  rw [LinearMap.sum_apply, Finset.sum_apply]
  exact (Finset.sum_eq_single (a := a) (fun b _ hb => stateChain_apply_of_ne D L _
      (y := ⟨cubeVertex so shift n a, ℓ⟩) fun hab => hb (cubeVertex_injective so shift n hab).symm)
    fun ha => absurd (Finset.mem_univ _) ha).trans (stateChain_apply_self D L _ _ ℓ)

/-- The chain of the code vanishes away from the layer. -/
theorem codeChain_apply_of_ne (n : ℤ) (z : (leeComplex D so h shift).X n)
    {y : KhovanovB.EnhancedState D.toPD} (hy : y.height ≠ n + shift) :
    codeChain D L so h shift n z y = 0 := by
  unfold codeChain
  rw [LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_eq_zero fun a _ => stateChain_apply_of_ne D L _ fun ha => hy ?_
  refine Eq.trans ?_ ((mem_cubeLayer_iff _ _ _).1 (cubeVertex_mem so shift n a))
  exact congrArg (fun s : D.State => (cubeHeight s : ℤ)) ha

/-- There is a chain with prescribed components. -/
theorem exists_leeComponent_eq (n : ℤ)
    (v : ∀ a, leeTQFT.obj (Cob3l.of (D.smoothing (cubeVertex so shift n a)))) :
    ∃ z : (leeComplex D so h shift).X n, ∀ a, leeComponent D so h shift n a z = v a :=
  ⟨(ModuleCat.biproductIsoPi fun p =>
    leeTQFT.obj (Cob3l.of (D.smoothing (cubeVertex so shift n p)))).inv v,
    fun a => ModuleCat.biproductIsoPi_inv_comp_π_apply _ a v⟩

/-- A chain without components is zero. -/
theorem eq_zero_of_leeComponent (n : ℤ) (z : (leeComplex D so h shift).X n)
    (hz : ∀ a, leeComponent D so h shift n a z = 0) : z = 0 := by
  let e := (ModuleCat.biproductIsoPi fun p =>
    leeTQFT.obj (Cob3l.of (D.smoothing (cubeVertex so shift n p)))).toLinearEquiv
  obtain ⟨v, rfl⟩ := e.symm.surjective z
  have hv : v = 0 := funext fun a =>
    (ModuleCat.biproductIsoPi_inv_comp_π_apply _ a v).symm.trans (hz a)
  exact (congrArg e.symm hv).trans (map_zero e.symm)

/-- A chain of the complex is determined by its chain of the code. -/
theorem codeChain_injective (n : ℤ) : Function.Injective (codeChain D L so h shift n) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => eq_zero_of_leeComponent D so h shift n z
    fun a => (stateCoord _).injective (funext fun S => ?_)
  refine Eq.trans ?_ (congrFun (map_zero (stateCoord _)) S).symm
  have h2 := codeChain_apply D L so h shift n z a ((L _).symm S)
  rw [hz] at h2
  exact (congrArg (stateCoord _ (leeComponent D so h shift n a z))
    ((L _).apply_symm_apply S)).symm.trans h2.symm

/-- Every chain of the code over the layer comes from the complex. -/
theorem mem_range_codeChain (n : ℤ) (f : KhovanovB.EnhancedState D.toPD → ℚ)
    (hf : ∀ y, f y ≠ 0 → y.height = n + shift) :
    f ∈ LinearMap.range (codeChain D L so h shift n) := by
  obtain ⟨z, hz⟩ := exists_leeComponent_eq D so h shift n fun p =>
    (stateCoord _).symm fun S => f ⟨cubeVertex so shift n p, (L _).symm S⟩
  refine ⟨z, funext fun y => ?_⟩
  by_cases hy : y.height = n + shift
  · obtain ⟨s, ℓ⟩ := y
    obtain ⟨a, rfl⟩ := exists_cubeVertex_eq so shift n s ((mem_cubeLayer_iff _ _ _).2 hy)
    refine (codeChain_apply D L so h shift n z a ℓ).trans ?_
    refine (congrFun ((congrArg (stateCoord _) (hz a)).trans
      ((stateCoord _).apply_symm_apply _)) _).trans ?_
    exact congrArg f (congrArg (KhovanovB.EnhancedState.mk _) ((L _).symm_apply_apply ℓ))
  · rw [codeChain_apply_of_ne D L so h shift n z hy]
    by_contra h0
    exact hy (hf y (Ne.symm h0))

include hL in
/-- The differential of the complex becomes that of the code. -/
theorem leeDifferential_codeChain (n : ℤ) (z : (leeComplex D so h shift).X n) :
    KhovanovB.leeDifferential D.toPD (codeChain D L so h shift n z) =
      codeChain D L so h shift (n + 1) ((leeComplex D so h shift).d n (n + 1) z) := by
  funext y
  obtain ⟨u, ℓ'⟩ := y
  have h1 : KhovanovB.leeDifferential D.toPD (codeChain D L so h shift n z) ⟨u, ℓ'⟩ =
      ∑ a, stateCoord (D.smoothing u) (leeTQFT.map (cubeEdge D.cubeEdgeMap Fin.instLinearOrder
        (cubeVertex so shift n a) u) (leeComponent D so h shift n a z)) (L u ℓ') := by
    unfold codeChain
    rw [LinearMap.sum_apply, map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun a _ => leeDifferential_stateChain D L hL _ _ _ ℓ'
  rw [h1]
  by_cases hu : (cubeHeight u : ℤ) = n + 1 + shift
  · obtain ⟨b, rfl⟩ := exists_cubeVertex_eq so shift (n + 1) u ((mem_cubeLayer_iff _ _ _).2 hu)
    refine Eq.trans ?_ (codeChain_apply D L so h shift (n + 1) _ b ℓ').symm
    refine Eq.trans ?_ (congrFun (congrArg (stateCoord _)
      (leeComponent_d D so h shift n z b)).symm _)
    rw [map_sum]
    exact (Finset.sum_apply _ _ _).symm
  · rw [codeChain_apply_of_ne D L so h shift (n + 1) _ (y := ⟨u, ℓ'⟩) hu]
    refine Finset.sum_eq_zero fun a _ => ?_
    have he : ¬ IsCubeEdge (cubeVertex so shift n a) u := fun he => hu <| by
      have h4 := (mem_cubeLayer_iff _ _ _).1 (cubeVertex_mem so shift n a)
      have h5 : (cubeHeight u : ℤ) = (cubeHeight (cubeVertex so shift n a) : ℤ) + 1 := by
        exact_mod_cast he.2
      omega
    rw [cubeEdge_eq_zero _ _ he, Functor.map_zero]
    exact congrFun (map_zero (stateCoord (D.smoothing u))) _

/-- **Lee homology from the code of a diagram.**  The homology that Lee's field theory gives to a
diagram is the Lee homology `Kh′` of its code, in every degree. -/
theorem nonempty_homology_leeTQFT_linearEquiv (i : ℤ) :
    Nonempty ((homology leeTQFT i).obj
        ⟨(toKob 0).obj (khovanovBracket D Fin.instLinearOrder so)⟩ ≃ₗ[ℚ]
      KhovanovB.leeHomologyDegree D.toCode.1 D.toCode.2 i) := by
  obtain ⟨L, hL⟩ := exists_leeLabelEquiv D
  obtain ⟨h, hΩ⟩ := exists_toKob_obj_khovanovBracket D Fin.instLinearOrder so
  rw [show (toKob 0).obj (khovanovBracket D Fin.instLinearOrder so) = _ from hΩ]
  have hmem (n : ℤ) (f : KhovanovB.EnhancedState D.toPD → ℚ) :
      f ∈ Submodule.span ℚ (Pi.basisFun ℚ (KhovanovB.EnhancedState D.toPD) ''
        {x | x.height - (D.numNegative : ℤ) = n}) ↔
      ∀ y, f y ≠ 0 → y.height = n + D.numNegative := by
    rw [Module.Basis.mem_span_image]
    constructor
    · intro hf y hy
      have := hf (Finsupp.mem_support_iff.2 hy : y ∈ _)
      simp only [Set.mem_ofPred_eq] at this
      omega
    · intro hf y hy
      have := hf y (Finsupp.mem_support_iff.1 hy)
      simp only [Set.mem_ofPred_eq]
      omega
  have := nonempty_homology_linearEquiv (leeComplex D so h D.numNegative)
    (KhovanovB.leeDifferential D.toPD)
    (fun n => Submodule.span ℚ (Pi.basisFun ℚ (KhovanovB.EnhancedState D.toPD) ''
        {x | x.height - (D.numNegative : ℤ) = n}))
    (codeChain D L so h D.numNegative) (codeChain_injective D L so h D.numNegative)
    (leeDifferential_codeChain D L hL so h D.numNegative)
    (fun n => by
      ext f
      rw [hmem]
      constructor
      · rintro ⟨z, rfl⟩ y hy
        by_contra h0
        exact hy (codeChain_apply_of_ne D L so h _ n z h0)
      · exact mem_range_codeChain D L so h _ n f)
    (fun n f hf => by
      refine ⟨KhovanovB.heightPart D.toPD (n + D.numNegative) f, (hmem _ _).2 fun y hy => ?_, ?_⟩
      · by_contra h0
        exact hy (if_neg h0)
      · rw [KhovanovB.leeDifferential_heightPart]
        refine KhovanovB.heightPart_eq_self fun y hy => ?_
        rw [(hmem _ _).1 hf y hy]
        ring)
    i
  have hneg : ((Finset.univ.filter fun c => D.toCode.1.sign D.toCode.2 c = -1).card : ℤ) =
    D.numNegative := congrArg (fun n : ℕ => (n : ℤ)) D.numNegative_toPD
  unfold KhovanovB.leeHomologyDegree
  rw [hneg]
  exact this

end AdditionalLemmas
