/-
The Khovanov homology of a link diagram is that of its code.
-/
import Canon.BarNatan.GradedHomology
import Canon.Lemmas.BarNatan.CubeGrading
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.StateLabels

/-!
# The bigraded Khovanov homology of a diagram from its code

A diagram without ends carries two Khovanov complexes: the field theory applied to the bracket of
cobordisms, and the complex of enhanced states of its code.  The loops of a smoothing are the
circles of the state, and the matrix of a saddle is the edge map, so the two complexes agree and
so do their homology groups in every bidegree.

## Main results

* `BarNatan.OrientedTangleDiagram.nonempty_khovanovHomologyPart_linearEquiv`: the group
  `H^{i,j}` of a diagram is that of its code, over the integers.
-/

open CategoryTheory

namespace BarNatan

noncomputable section

/-- **A part of the homology of a graded complex as cycles modulo boundaries.**  Let `J` embed
the chain groups of a complex in a module with an endomorphism `∂` that extends the differentials,
and let the chains of degree `p` go onto the submodules `B`.  If every chain is in only one way a
sum of homogeneous chains and the differential respects the degrees, the classes of the cycles of
degree `p` are the cycles of `∂` in `B` modulo the boundaries from `B`. -/
theorem nonempty_map_comap_linearEquiv_quotient {R : Type} [CommRing R]
    (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (j i : ℤ) (hji : j + 1 = i) {M : Type} [AddCommGroup M] [Module R M] (δ : M →ₗ[R] M)
    (J : ∀ n : ℤ, K.X n →ₗ[R] M) (hJ : ∀ n, Function.Injective (J n))
    (hδ : ∀ (n : ℤ) (z : K.X n), δ (J n z) = J (n + 1) ((K.d n (n + 1)).hom z))
    (P : ∀ n : ℤ, ℤ → Submodule R (K.X n))
    (hdec : ∀ (n : ℤ) (z : K.X n), ∃ (s : Finset ℤ) (v : ℤ → K.X n),
      (∀ q, v q ∈ P n q) ∧ ∑ q ∈ s, v q = z)
    (hind : ∀ (n : ℤ) (s : Finset ℤ) (v : ℤ → K.X n), (∀ q ∈ s, v q ∈ P n q) →
      ∑ q ∈ s, v q = 0 → ∀ q ∈ s, v q = 0)
    (hd : ∀ (n q : ℤ) (z : K.X n), z ∈ P n q → (K.d n (n + 1)).hom z ∈ P (n + 1) q)
    (p : ℤ) (B : ℤ → Submodule R M) (hB : ∀ n, (P n p).map (J n) = B n) :
    Nonempty (↥(((P i p).comap (K.iCycles i).hom).map (K.homologyπ i).hom) ≃+
      ↥(LinearMap.ker δ ⊓ B i) ⧸
        ((B j).map δ).comap (LinearMap.ker δ ⊓ B i).subtype) := by
  classical
  subst hji
  have hinj : Function.Injective (K.iCycles (j + 1)).hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  have hker : ∀ c : K.cycles (j + 1), δ (J (j + 1) ((K.iCycles (j + 1)).hom c)) = 0 := fun c => by
    rw [hδ]
    refine (congrArg (J (j + 1 + 1)) ?_).trans (map_zero _)
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (K.iCycles_d (j + 1) (j + 1 + 1))) c
  let S := (P (j + 1) p).comap (K.iCycles (j + 1)).hom
  let φ : ↥S →ₗ[R] ↥(LinearMap.ker δ ⊓ B (j + 1)) :=
    LinearMap.codRestrict _ ((J (j + 1)).comp ((K.iCycles (j + 1)).hom.comp S.subtype))
      fun c => Submodule.mem_inf.2 ⟨hker c.1, (hB (j + 1)).le (Submodule.mem_map_of_mem c.2)⟩
  let ψ := (((B j).map δ).comap (LinearMap.ker δ ⊓ B (j + 1)).subtype).mkQ.comp φ
  let χ := (K.homologyπ (j + 1)).hom.comp S.subtype
  have hsurj : Function.Surjective ψ := by
    intro x
    obtain ⟨⟨f, hf0, hfB⟩, rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨z, hz, rfl⟩ := (hB (j + 1)).ge hfB
    have hz0 : (K.d (j + 1) (j + 1 + 1)).hom z = 0 := by
      apply hJ
      rw [← hδ, map_zero]
      exact hf0
    have hex : (ShortComplex.mk (K.iCycles (j + 1)) (K.d (j + 1) (j + 1 + 1))
        (K.iCycles_d (j + 1) (j + 1 + 1))).Exact :=
      ShortComplex.exact_of_f_is_kernel _ (K.cyclesIsKernel (j + 1) (j + 1 + 1) (by simp))
    obtain ⟨c, hc⟩ := (ShortComplex.moduleCat_exact_iff _).1 hex z hz0
    have hcS : c ∈ S := by
      show (K.iCycles (j + 1)).hom c ∈ P (j + 1) p
      exact hc.symm ▸ hz
    refine ⟨⟨c, hcS⟩, ?_⟩
    show Submodule.mkQ _ (φ ⟨c, hcS⟩) = _
    congr 1
    exact Subtype.ext (congrArg (J (j + 1)) hc)
  have hker' : LinearMap.ker χ = LinearMap.ker ψ := by
    ext c
    constructor
    · intro hc
      have hex : (ShortComplex.mk (K.toCycles j (j + 1)) (K.homologyπ (j + 1))
          (K.toCycles_comp_homologyπ j (j + 1))).Exact :=
        ShortComplex.exact_of_g_is_cokernel _ (K.homologyIsCokernel j (j + 1) (by simp))
      obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1 hex c.1 hc
      replace hy : (K.d j (j + 1)).hom y = (K.iCycles (j + 1)).hom c.1 := by
        rw [← K.toCycles_i j (j + 1), ← hy]
        rfl
      obtain ⟨s, v, hv, rfl⟩ := hdec j y
      let v' : ℤ → K.X j := fun q => if q ∈ s then v q else 0
      have hv' : ∀ q, v' q ∈ P j q := fun q => by
        simp only [v']
        split_ifs
        exacts [hv q, Submodule.zero_mem _]
      have hsum : ∑ q ∈ insert p s, (K.d j (j + 1)).hom (v' q) =
          (K.iCycles (j + 1)).hom c.1 := by
        rw [← map_sum, ← hy]
        refine congrArg _ ?_
        rw [← Finset.sum_subset (Finset.subset_insert p s) (fun q _ hq => if_neg hq)]
        exact Finset.sum_congr rfl fun q hq => if_pos hq
      let w : ℤ → K.X (j + 1) := fun q => (K.d j (j + 1)).hom (v' q) -
        if q = p then (K.iCycles (j + 1)).hom c.1 else 0
      have hw : ∀ q ∈ insert p s, w q ∈ P (j + 1) q := fun q _ => by
        refine Submodule.sub_mem _ (hd j q _ (hv' q)) ?_
        split_ifs with hq
        · subst hq
          exact c.2
        · exact Submodule.zero_mem _
      have hw0 : ∑ q ∈ insert p s, w q = 0 := by
        simp only [w, Finset.sum_sub_distrib, hsum, Finset.sum_ite_eq', Finset.mem_insert_self,
          if_true, sub_self]
      have hwp := hind (j + 1) _ w hw hw0 p (Finset.mem_insert_self p s)
      simp only [w, if_pos, sub_eq_zero] at hwp
      refine (Submodule.Quotient.mk_eq_zero _).2 ?_
      refine ⟨J j (v' p), (hB j).le (Submodule.mem_map_of_mem (hv' p)), ?_⟩
      rw [hδ, hwp]
      rfl
    · intro hc
      obtain ⟨f, hf, hfc⟩ := (Submodule.Quotient.mk_eq_zero _).1 hc
      obtain ⟨y, -, rfl⟩ := (hB j).ge hf
      rw [hδ] at hfc
      have hy : (K.toCycles j (j + 1)).hom y = c.1 := by
        apply hinj
        refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (K.toCycles_i j (j + 1))) y).trans ?_
        exact hJ _ hfc
      show (K.homologyπ (j + 1)).hom c.1 = 0
      rw [← hy]
      exact LinearMap.congr_fun
        (congrArg ModuleCat.Hom.hom (K.toCycles_comp_homologyπ j (j + 1))) y
  have hrange : LinearMap.range χ = S.map (K.homologyπ (j + 1)).hom := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  exact ⟨((LinearEquiv.ofEq _ _ hrange.symm).trans
    ((χ.quotKerEquivRange.symm.trans (Submodule.quotEquivOfEq _ _ hker')).trans
      (ψ.quotKerEquivOfSurjective hsurj))).toAddEquiv⟩

namespace OrientedTangleDiagram

open Diagram

variable (D : OrientedTangleDiagram [])

/-- The over strands of the code are those of the diagram. -/
theorem oddOver_toPD : (toPD D).oddOver = D.oddOver := by
  funext c
  show (decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) == D.oddOver c) = D.oddOver c
  simp

/-- The arcs of the code are those of the diagram. -/
theorem ofPD_toPD : ArcDiagram.ofPD (toPD D) = D.arcs := by
  refine ArcDiagram.ext (fun x => ?_) rfl
  show (Sum.inr ⟨((toPD D).edge (dartOf x)).1, ((toPD D).edge (dartOf x)).2⟩ :
    ArcEnd (Fin D.numCrossings) (fun _ => 4) 0) = D.arcs.pair x
  refine (inr_dartOf _).trans (congrArg D.arcs.pair ?_)
  exact inr_dartOf x

/-- The signs of the crossings of the code are those of the diagram. -/
theorem sign_toPD :
    (fun c => (toPD D).sign (toOrientation D) c : Fin D.numCrossings → ℤ) = D.sign := by
  funext c
  show (if ((toOrientation D).out (c, 0) == (toOrientation D).out (c, 1)) !=
    (toPD D).oddOver c then (1 : ℤ) else -1) = _
  rw [oddOver_toPD]
  rfl

/-- The negative crossings of a diagram are those of its code. -/
theorem numNegative_toPD : (Finset.univ.filter fun c : Fin (toPD D).numCrossings =>
    (toPD D).sign (toOrientation D) c = -1).card = D.numNegative := by
  exact congrArg (fun f : Fin D.numCrossings → ℤ => (Finset.univ.filter fun c => f c = -1).card)
    D.sign_toPD

/-- The positive crossings of a diagram are those of its code. -/
theorem numPositive_toPD : (Finset.univ.filter fun c : Fin (toPD D).numCrossings =>
    (toPD D).sign (toOrientation D) c = 1).card = D.numPositive := by
  exact congrArg (fun f : Fin D.numCrossings → ℤ => (Finset.univ.filter fun c => f c = 1).card)
    D.sign_toPD

end OrientedTangleDiagram

/-- The sign of an edge of a code counts the one smoothings before its crossing. -/
theorem edgeSign_eq_neg_one_pow (Q : Diagram.PD) (t : Q.State) (c : Q.Crossing) :
    KhovanovB.edgeSign t c =
      (-1) ^ (Finset.univ.filter fun i : Fin Q.numCrossings => t i = true ∧ i < c).card := by
  refine congrArg (fun n => (-1 : ℤ) ^ n) (congrArg Finset.card (Finset.ext fun i => ?_))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_comm

/-- For arcs and over strands equal to those of a code, labellings of the circles of a state are
the states of the smoothing, degrees correspond and edge cobordisms act by the edge maps. -/
theorem exists_labelEquiv_of_eq (Q : Diagram.PD)
    (A : ArcDiagram (Fin Q.numCrossings) (fun _ => 4) 0) (ov : Fin Q.numCrossings → Bool)
    (hA : ArcDiagram.ofPD Q = A) (hov : Q.oddOver = ov) :
    ∃ L : ∀ s : Q.State, (Q.Circle s → Bool) ≃
        Finset (A.smoothing fun c => crossingSmoothing (ov c) (s c)).Loop,
      (∀ s ℓ, Smoothing.stateDegree (A.smoothing fun c => crossingSmoothing (ov c) (s c))
          (L s ℓ) + (cubeHeight s : ℤ) = (KhovanovB.EnhancedState.mk s ℓ).qDegree) ∧
      ∀ (s : Q.State) (c : Q.Crossing), s c = false →
        ∀ (ℓ : Q.Circle s → Bool) (ℓ' : Q.Circle (Function.update s c true) → Bool),
          KhovanovB.edgeIncidence KhovanovB.mulCoeff KhovanovB.comulCoeff Q c ⟨s, ℓ⟩
              ⟨Function.update s c true, ℓ'⟩ =
            (A.map fun i => crossingCob (ov i) (s i) (Function.update s c true i)).khovanovEntry
              (L s ℓ) (L (Function.update s c true) ℓ') := by
  subst hA hov
  refine ⟨fun s => Equiv.ofBijective _ (ArcDiagram.labelState_bijective Q s),
    fun s ℓ => ArcDiagram.stateDegree_labelState Q s ℓ, fun s c hc ℓ ℓ' => ?_⟩
  exact (ArcDiagram.edgeIncidence_update Q hc ℓ ℓ').trans
    (ArcDiagram.khovanovEntry_stateCobordism_update Q hc rfl ℓ ℓ').symm

namespace OrientedTangleDiagram

open Diagram

variable (D : OrientedTangleDiagram [])

/-- The labellings of the circles of the states of the code are the states of the smoothings of
the diagram, with the same degrees and the same edge maps. -/
theorem exists_labelEquiv :
    ∃ L : ∀ s : D.State, ((toPD D).Circle s → Bool) ≃ Finset (D.smoothing s).Loop,
      (∀ (s : D.State) ℓ, Smoothing.stateDegree (D.smoothing s) (L s ℓ) + (cubeHeight s : ℤ) =
        (KhovanovB.EnhancedState.mk (D := toPD D) s ℓ).qDegree) ∧
      ∀ (s : D.State) (c : Fin D.numCrossings), s c = false →
        ∀ (ℓ : (toPD D).Circle s → Bool)
          (ℓ' : (toPD D).Circle (Function.update s c true) → Bool),
          KhovanovB.edgeIncidence KhovanovB.mulCoeff KhovanovB.comulCoeff (toPD D) c ⟨s, ℓ⟩
              ⟨Function.update s c true, ℓ'⟩ =
            (D.cubeCob s (Function.update s c true)).khovanovEntry
              (L s ℓ) (L (Function.update s c true) ℓ') :=
  exists_labelEquiv_of_eq (toPD D) D.arcs D.oddOver D.ofPD_toPD D.oddOver_toPD

variable (L : ∀ s : D.State, ((toPD D).Circle s → Bool) ≃ Finset (D.smoothing s).Loop)

open Classical in
/-- A combination of the states of the smoothing of `t` as a chain of the code, supported on the
enhanced states over `t`. -/
def vertexChain (t : D.State) : (Finset (D.smoothing t).Loop → ℤ) →ₗ[ℤ]
    (KhovanovB.EnhancedState (toPD D) → ℤ) where
  toFun w y := if h : y.state = t then w (L t (h ▸ y.label)) else 0
  map_add' v w := funext fun y => by
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' a w := funext fun y => by
    simp only [Pi.smul_apply]
    split_ifs <;> simp

/-- The chain of a vertex on an enhanced state over it. -/
theorem vertexChain_apply_self (t : D.State) (w : Finset (D.smoothing t).Loop → ℤ)
    (ℓ : (toPD D).Circle t → Bool) : vertexChain D L t w ⟨t, ℓ⟩ = w (L t ℓ) :=
  dif_pos rfl

/-- The chain of a vertex vanishes away from it. -/
theorem vertexChain_apply_of_ne {t : D.State} (w : Finset (D.smoothing t).Loop → ℤ)
    {y : KhovanovB.EnhancedState (toPD D)} (h : y.state ≠ t) : vertexChain D L t w y = 0 :=
  dif_neg h

variable
  (hedge : ∀ (s : D.State) (c : Fin D.numCrossings), s c = false →
    ∀ (ℓ : (toPD D).Circle s → Bool) (ℓ' : (toPD D).Circle (Function.update s c true) → Bool),
      KhovanovB.edgeIncidence KhovanovB.mulCoeff KhovanovB.comulCoeff (toPD D) c ⟨s, ℓ⟩
          ⟨Function.update s c true, ℓ'⟩ =
        (D.cubeCob s (Function.update s c true)).khovanovEntry
          (L s ℓ) (L (Function.update s c true) ℓ'))
include hedge

/-- On the chain of a vertex the differential of the code is given by the signed edge maps. -/
theorem differential_vertexChain (t : D.State) (w : Finset (D.smoothing t).Loop → ℤ) (u : D.State)
    (ℓ' : (toPD D).Circle u → Bool) :
    KhovanovB.differential ℤ (toPD D) (vertexChain D L t w) ⟨u, ℓ'⟩ =
      ((khovanovTQFT ⋙ GradedModuleCatB.forget).map
        (cubeEdge D.cubeEdgeMap Fin.instLinearOrder t u)).hom w (L u ℓ') := by
  classical
  rw [map_cubeEdge_apply D Fin.instLinearOrder t u w (L u ℓ')]
  show ∑ z, vertexChain D L t w z * _ = _
  rw [← (KhovanovB.EnhancedState.equivSigma (toPD D)).symm.sum_comp, Fintype.sum_sigma]
  refine (Finset.sum_eq_single (a := t) ?_ ?_).trans ?_
  · intro s _ hs
    refine Finset.sum_eq_zero fun ℓ _ => mul_eq_zero_of_left ?_ _
    exact vertexChain_apply_of_ne D L w (y := ⟨s, ℓ⟩) hs
  · exact fun h => absurd (Finset.mem_univ _) h
  simp only [KhovanovB.EnhancedState.equivSigma, Equiv.coe_fn_symm_mk, vertexChain_apply_self,
    Matrix.of_apply, Int.cast_id]
  by_cases he : IsCubeEdge t u
  · obtain ⟨c, hc, rfl⟩ := he.exists_update
    let : ∀ s : D.State, Fintype ((toPD D).Circle s → Bool) :=
      fun (s : (toPD D).State) => inferInstance
    rw [if_pos he, ← (L t).sum_comp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    refine (congrArg (w (L t ℓ) * ·) (Finset.sum_eq_single (a := c) ?_ ?_)).trans ?_
    rotate_right
    · have hs := edgeSign_eq_neg_one_pow (toPD D) t c
      refine (congrArg (w (L t ℓ) * ·) (congrArg₂ (· * ·) hs (hedge t c hc ℓ ℓ'))).trans ?_
      rw [cubeSign_update _ hc]
      ring_nf
      congr 4
    · intro c' _ hc'
      refine mul_eq_zero_of_right _ (if_neg fun hh => ?_)
      have h1 := congrFun hh.2.1 c'
      have h2 : t c' = false := hh.1
      exact Bool.false_ne_true
        (h2.symm.trans ((Function.update_of_ne hc' _ _).symm.trans
          (h1.trans (Function.update_self _ _ _))))
    · exact fun h => absurd (Finset.mem_univ _) h
  · rw [if_neg he]
    refine Finset.sum_eq_zero fun ℓ _ => mul_eq_zero_of_right _
      (Finset.sum_eq_zero fun c _ => mul_eq_zero_of_right _ (if_neg fun hh => he ?_))
    have h2 : u = Function.update t c true := hh.2.1
    rw [h2]
    exact isCubeEdge_update hh.1

variable (so : LinearOrder D.State) (h : IsCommCube D.cubeEdgeMap)
omit hedge

/-- The chains of the complex of abelian groups of the cube in degree `m` as chains of the code:
every component goes to the enhanced states over its state. -/
def cubeChain (shift m : ℤ) :
    ((tqftComplex ⟨cubeComplex D.cubeEdgeMap h Fin.instLinearOrder so shift,
      finiteLength_cubeComplex _ h _ so shift⟩).X m) →ₗ[ℤ]
      (KhovanovB.EnhancedState (toPD D) → ℤ) :=
  ∑ a : Fin (cubeLayer D.Crossing shift m).card,
    (vertexChain D L (cubeVertex so shift m a)).comp
      (Limits.biproduct.π (fun p => (khovanovTQFT ⋙ GradedModuleCatB.forget).obj
        (Cob3l.of (D.smoothing (cubeVertex so shift m p)))) a).hom

variable (shift : ℤ)

/-- The chain of a chain of the cube on an enhanced state over a vertex of its layer. -/
theorem cubeChain_apply_cubeVertex (m : ℤ)
    (z : (tqftComplex ⟨cubeComplex D.cubeEdgeMap h Fin.instLinearOrder so shift,
      finiteLength_cubeComplex _ h _ so shift⟩).X m)
    (a : Fin (cubeLayer D.Crossing shift m).card)
    (ℓ : (toPD D).Circle (cubeVertex so shift m a) → Bool) :
    cubeChain D L so h shift m z ⟨cubeVertex so shift m a, ℓ⟩ =
      (show Finset (D.smoothing (cubeVertex so shift m a)).Loop → ℤ from
        (Limits.biproduct.π (fun p => (khovanovTQFT ⋙ GradedModuleCatB.forget).obj
          (Cob3l.of (D.smoothing (cubeVertex so shift m p)))) a).hom z)
        (L (cubeVertex so shift m a) ℓ) := by
  unfold cubeChain
  rw [LinearMap.sum_apply, Finset.sum_apply]
  refine (Finset.sum_eq_single (a := a) (fun b _ hb => ?_)
    (fun ha => absurd (Finset.mem_univ _) ha)).trans ?_
  · exact vertexChain_apply_of_ne D L _ (y := ⟨cubeVertex so shift m a, ℓ⟩)
      fun hab => hb (cubeVertex_injective so shift m hab).symm
  · exact vertexChain_apply_self D L _ _ ℓ

/-- The chain of a chain of the cube vanishes away from its layer. -/
theorem cubeChain_apply_of_notMem (m : ℤ)
    (z : (tqftComplex ⟨cubeComplex D.cubeEdgeMap h Fin.instLinearOrder so shift,
      finiteLength_cubeComplex _ h _ so shift⟩).X m)
    {y : KhovanovB.EnhancedState (toPD D)} (hy : (cubeHeight y.state : ℤ) ≠ m + shift) :
    cubeChain D L so h shift m z y = 0 := by
  unfold cubeChain
  rw [LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_eq_zero fun a _ => vertexChain_apply_of_ne D L _ fun ha => hy ?_
  rw [ha]
  exact (mem_cubeLayer_iff _ _ _).1 (cubeVertex_mem so shift m a)

/-- A chain of the cube is determined by its chain. -/
theorem cubeChain_injective (m : ℤ) : Function.Injective (cubeChain D L so h shift m) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  refine eq_zero_of_π_eq_zero _ z fun a => funext fun S => ?_
  have h1 := (congrFun hz _).symm.trans
    (cubeChain_apply_cubeVertex D L so h shift m z a ((L _).symm S))
  refine Eq.trans ?_ h1.symm
  exact congrArg (show Finset (D.smoothing (cubeVertex so shift m a)).Loop → ℤ from _)
    ((L _).apply_symm_apply S).symm

variable (hdeg : ∀ (s : D.State) ℓ, Smoothing.stateDegree (D.smoothing s) (L s ℓ) +
  (cubeHeight s : ℤ) = (KhovanovB.EnhancedState.mk (D := toPD D) s ℓ).qDegree)
include hdeg

/-- The chains of the homogeneous chains of degree `p - (m + shift)` of the cube in degree `m`
are the chains of height `m + shift` and degree `p` of the code. -/
theorem map_cubeChain (m p : ℤ) :
    (⨅ a : Fin (cubeLayer D.Crossing shift m).card, Submodule.comap
        (Limits.biproduct.π (fun a => (khovanovTQFT ⋙ GradedModuleCatB.forget).obj
          (Cob3l.of (D.smoothing (cubeVertex so shift m a)))) a).hom
        ((khovanovTQFT.obj (Cob3l.of (D.smoothing (cubeVertex so shift m a)))).part
          (p - (m + shift)))).map (cubeChain D L so h shift m) =
      KhovanovB.bracketPiece ℤ (toPD D) (m + shift) p := by
  refine le_antisymm ?_ fun f hf => ?_
  · rintro _ ⟨z, hz, rfl⟩ ⟨s, ℓ⟩ hy
    have hh : (cubeHeight s : ℤ) = m + shift := by
      by_contra hh
      exact hy (cubeChain_apply_of_notMem D L so h shift m z (y := ⟨s, ℓ⟩) hh)
    obtain ⟨a, rfl⟩ := exists_cubeVertex_eq so shift m s ((mem_cubeLayer_iff _ _ _).2 hh)
    replace hy := fun h0 => hy ((cubeChain_apply_cubeVertex D L so h shift m z a ℓ).trans h0)
    refine ⟨hh, ?_⟩
    have h1 := (mem_part_khovanovTQFT_iff _ _ _).1 ((mem_iInf_comap_π_iff _ _ _).1 hz a) _ hy
    have h3 := hdeg (cubeVertex so shift m a) ℓ
    refine h3.symm.trans ?_
    refine (congrArg₂ (fun x y : ℤ => x + y) h1 hh).trans ?_
    ring
  · obtain ⟨z, hz⟩ := exists_π_eq (fun a => (khovanovTQFT ⋙ GradedModuleCatB.forget).obj
        (Cob3l.of (D.smoothing (cubeVertex so shift m a))))
      (fun a => (fun S => f ⟨cubeVertex so shift m a, (L _).symm S⟩ :
        Finset (D.smoothing (cubeVertex so shift m a)).Loop → ℤ))
    refine ⟨z, (mem_iInf_comap_π_iff _ _ _).2 fun a => ?_, funext ?_⟩
    · refine (mem_part_khovanovTQFT_iff _ _ _).2 fun S hS => ?_
      rw [hz a] at hS
      obtain ⟨h1, h2⟩ := hf _ hS
      have h3 := hdeg (cubeVertex so shift m a) ((L _).symm S)
      rw [Equiv.apply_symm_apply] at h3
      replace h3 := h3.trans h2
      have h4 := (mem_cubeLayer_iff _ _ _).1 (cubeVertex_mem so shift m a)
      omega
    · rintro ⟨s, ℓ⟩
      by_cases hh : (cubeHeight s : ℤ) = m + shift
      · obtain ⟨a, rfl⟩ := exists_cubeVertex_eq so shift m s ((mem_cubeLayer_iff _ _ _).2 hh)
        refine (cubeChain_apply_cubeVertex D L so h shift m z a ℓ).trans ?_
        refine (congrFun (hz a) _).trans ?_
        exact congrArg f (congrArg (KhovanovB.EnhancedState.mk _) ((L _).symm_apply_apply ℓ))
      · rw [cubeChain_apply_of_notMem D L so h shift m z (y := ⟨s, ℓ⟩) hh]
        by_contra h0
        exact hh (hf _ (Ne.symm h0)).1

omit hdeg
include hedge

/-- The chains of the cube turn its differential into that of the code. -/
theorem differential_cubeChain (m : ℤ)
    (z : (tqftComplex ⟨cubeComplex D.cubeEdgeMap h Fin.instLinearOrder so shift,
      finiteLength_cubeComplex _ h _ so shift⟩).X m) :
    KhovanovB.differential ℤ (toPD D) (cubeChain D L so h shift m z) =
      cubeChain D L so h shift (m + 1)
        (((tqftComplex ⟨cubeComplex D.cubeEdgeMap h Fin.instLinearOrder so shift,
          finiteLength_cubeComplex _ h _ so shift⟩).d m (m + 1)).hom z) := by
  funext y
  obtain ⟨u, ℓ'⟩ := y
  have hl : KhovanovB.differential ℤ (toPD D) (cubeChain D L so h shift m z) ⟨u, ℓ'⟩ =
      ∑ a : Fin (cubeLayer D.Crossing shift m).card,
        ((khovanovTQFT ⋙ GradedModuleCatB.forget).map
          (cubeEdge D.cubeEdgeMap Fin.instLinearOrder (cubeVertex so shift m a) u)).hom
          ((Limits.biproduct.π (fun p => (khovanovTQFT ⋙ GradedModuleCatB.forget).obj
            (Cob3l.of (D.smoothing (cubeVertex so shift m p)))) a).hom z) (L u ℓ') := by
    unfold cubeChain
    rw [LinearMap.sum_apply, map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun a _ => differential_vertexChain D L hedge _ _ u ℓ'
  rw [hl]
  by_cases hh : (cubeHeight u : ℤ) = m + 1 + shift
  · obtain ⟨b, rfl⟩ := exists_cubeVertex_eq so shift (m + 1) u ((mem_cubeLayer_iff _ _ _).2 hh)
    refine Eq.trans ?_ (cubeChain_apply_cubeVertex D L so h shift (m + 1) _ b ℓ').symm
    refine Eq.trans ?_ (congrFun (π_cubeComplex_d D h Fin.instLinearOrder so shift m z b).symm
      (L _ ℓ'))
    exact (Finset.sum_apply _ _ _).symm
  · rw [cubeChain_apply_of_notMem D L so h shift (m + 1) _ (y := ⟨u, ℓ'⟩) hh]
    refine Finset.sum_eq_zero fun a _ => ?_
    have he : ¬ IsCubeEdge (cubeVertex so shift m a) u := fun he => hh <| by
      have h4 := (mem_cubeLayer_iff _ _ _).1 (cubeVertex_mem so shift m a)
      have h5 : (cubeHeight (show D.State from u) : ℤ) =
          (cubeHeight (cubeVertex so shift m a) : ℤ) + 1 := by exact_mod_cast he.2
      refine h5.trans ?_
      omega
    exact (map_cubeEdge_apply D _ _ (show D.State from u) _ _).trans (if_neg he)

omit hedge

/-- The code of a diagram computes its Khovanov homology: in every bidegree the group
`H^{i,j}` of the diagram is that of the enhanced states of the code, over the integers. -/
theorem nonempty_khovanovHomologyPart_linearEquiv (i j : ℤ) :
    Nonempty (↥(khovanovHomologyPart D Fin.instLinearOrder so i j) ≃ₗ[ℤ]
      KhovanovB.homology ℤ D.toCode.1 D.toCode.2 i j) := by
  obtain ⟨L, hdeg, hedge⟩ := D.exists_labelEquiv
  obtain ⟨h, hΩ⟩ := exists_toKob_obj_khovanovBracket D Fin.instLinearOrder so
  unfold khovanovHomologyPart
  rw [show (toKob 0).obj (khovanovBracket D Fin.instLinearOrder so) = _ from hΩ]
  show Nonempty (_ ≃ₗ[ℤ] KhovanovB.bracketHomology ℤ (toPD D)
    (i + (Finset.univ.filter fun c : Fin (toPD D).numCrossings =>
      (toPD D).sign (toOrientation D) c = -1).card)
    (j - (Finset.univ.filter fun c : Fin (toPD D).numCrossings =>
        (toPD D).sign (toOrientation D) c = 1).card +
      2 * (Finset.univ.filter fun c : Fin (toPD D).numCrossings =>
        (toPD D).sign (toOrientation D) c = -1).card))
  rw [D.numNegative_toPD, D.numPositive_toPD]
  have hB := map_cubeChain D L so h D.numNegative hdeg
  obtain ⟨e⟩ := nonempty_map_comap_linearEquiv_quotient
    (tqftComplex ⟨cubeComplex D.cubeEdgeMap h Fin.instLinearOrder so D.numNegative,
      finiteLength_cubeComplex _ h _ so _⟩) (i - 1) i (by ring)
    (KhovanovB.differential ℤ (toPD D)) (cubeChain D L so h D.numNegative)
    (cubeChain_injective D L so h D.numNegative)
    (differential_cubeChain D L hedge so h D.numNegative)
    (fun n q => ⨅ a : Fin (cubeLayer D.Crossing D.numNegative n).card, Submodule.comap
      (Limits.biproduct.π (fun a => (khovanovTQFT ⋙ GradedModuleCatB.forget).obj
        (Cob3l.of (D.smoothing (cubeVertex so D.numNegative n a)))) a).hom
      ((khovanovTQFT.obj (Cob3l.of (D.smoothing (cubeVertex so D.numNegative n a)))).part
        (q - (n + D.numNegative))))
    (fun n z => by
      obtain ⟨t, v, hv, hsum⟩ := exists_sum_eq_of_forall_π_mem
        (fun p => (khovanovTQFT ⋙ GradedModuleCatB.forget).obj
          (Cob3l.of (D.smoothing (cubeVertex so D.numNegative n p))))
        (fun p q => (khovanovTQFT.obj
          (Cob3l.of (D.smoothing (cubeVertex so D.numNegative n p)))).part
            (q - (n + D.numNegative)))
        (fun p w => exists_sum_eq_of_mem_part _ (n + D.numNegative) w) z
      exact ⟨t, v, fun q => (mem_iInf_comap_π_iff _ _ _).2 (hv q), hsum⟩)
    (fun n t v hv h0 => eq_zero_of_sum_eq_zero_of_forall_π_mem
      (fun p => (khovanovTQFT ⋙ GradedModuleCatB.forget).obj
        (Cob3l.of (D.smoothing (cubeVertex so D.numNegative n p))))
      (fun p q => (khovanovTQFT.obj
        (Cob3l.of (D.smoothing (cubeVertex so D.numNegative n p)))).part
          (q - (n + D.numNegative)))
      (fun p t u hu h0 => eq_zero_of_sum_eq_zero_of_mem_part _ (n + D.numNegative) t u hu h0) t v
      (fun q hq => (mem_iInf_comap_π_iff _ _ _).1 (hv q hq)) h0)
    (fun n q z hz => (mem_iInf_comap_π_iff _ _ _).2 fun b => by
      have hb := π_cubeComplex_d_mem_part D h Fin.instLinearOrder so D.numNegative n
        (q - (n + D.numNegative)) z ((mem_iInf_comap_π_iff _ _ _).1 hz) b
      rwa [show q - (n + (D.numNegative : ℤ)) - 1 = q - (n + 1 + D.numNegative) by ring] at hb)
    (j - D.numPositive + 2 * D.numNegative)
    (fun n => KhovanovB.bracketPiece ℤ (toPD D) (n + D.numNegative)
      (j - D.numPositive + 2 * D.numNegative))
    (fun n => hB n _)
  have hi : i - 1 + (D.numNegative : ℤ) = i + D.numNegative - 1 := by ring
  have hq : j - (D.numPositive : ℤ) + 2 * D.numNegative - (i + D.numNegative) =
      j - (i + D.numPositive - D.numNegative) := by ring
  unfold homologyPart homogeneousChains
  rw [← hq]
  show Nonempty (_ ≃ₗ[ℤ] ↥(LinearMap.ker (KhovanovB.differential ℤ (toPD D)) ⊓
      KhovanovB.bracketPiece ℤ (toPD D) (i + D.numNegative)
        (j - D.numPositive + 2 * D.numNegative)) ⧸
    ((KhovanovB.bracketPiece ℤ (toPD D) (i + D.numNegative - 1)
        (j - D.numPositive + 2 * D.numNegative)).map (KhovanovB.differential ℤ (toPD D))).comap
      (LinearMap.ker (KhovanovB.differential ℤ (toPD D)) ⊓
        KhovanovB.bracketPiece ℤ (toPD D) (i + D.numNegative)
          (j - D.numPositive + 2 * D.numNegative)).subtype)
  rw [← hi]
  exact ⟨e.toIntLinearEquiv⟩

end OrientedTangleDiagram

end

end BarNatan
