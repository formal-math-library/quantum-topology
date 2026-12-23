/-
The chains of a translated code as the chains on the enhanced states of the code, with the dots.
-/
import Canon.Bridge.Proofs.LevineZemke.PointOperator
import Canon.Bridge.Proofs.LinkHomology.Generators
import Canon.Khovanov.BasepointAction
import Canon.Lemmas.Khovanov.IsoHomology

/-!
# The chains of a translated code

Khovanov's chains of the diagram read from an oriented code are the chains on the enhanced states
of the code: the states and labels correspond through the relabelling and through the generators,
and the signs of the two cubes differ by a sign of each state.  The dot at a marked point becomes
multiplication by `x` at its arc, and the bidegrees are those of the bracket, shifted.

## Main results

* `KhovanovB.differentialCoeff_generatorEquiv`: the two signs of the cube.
* `KhovanovB.exists_codeChains`: the chains, with the differential, the dots and the bidegrees.
-/

noncomputable section

open Canon.LinkHomology

namespace KhovanovB

open Diagram Diagram.PD

section unoriented

variable (E : Canon.UnorientedDiagram) (hE : E.IsPlanar)

/-- The sign between the two cubes at a state. -/
def stateTwist (x : EnhancedState (ofUnoriented E hE)) : ℤ :=
  (-1) ^ (trueSet x.state).card.choose 2

/-- **The two differentials differ by the twist.** -/
theorem differentialCoeff_generatorEquiv (x y : EnhancedState (ofUnoriented E hE)) :
    stateTwist E hE y * KhovanovGenerator.differentialCoeff (0 : ℤ) 0 (generatorEquiv E hE x)
        (generatorEquiv E hE y) = stateTwist E hE x * incidence _ x y := by
  classical
  rw [incidence, cubeIncidence, KhovanovGenerator.differentialCoeff, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun c => fun _ => ?_
  set B : Finset (Fin E.numCrossings) := trueSet (n := E.numCrossings) x.state with hB
  have hmem : ∀ d, d ∈ B ↔ x.state d = true := fun d => by simp [hB, trueSet]
  by_cases hc : x.state c = false ∧ y.state = Function.update x.state c true
  · have hc' : c ∉ B := fun hm => by simpa [hc.1] using (hmem c).1 hm
    have hins : (trueSet y.state : Finset (Fin E.numCrossings)) = insert c B := by
      rw [hc.2]
      exact trueSet_update _ _
    rw [if_pos (show c ∉ (generatorEquiv E hE x).state ∧
        (generatorEquiv E hE y).state = insert c (generatorEquiv E hE x).state from ⟨hc', hins⟩),
      edgeCoeff_generatorEquiv E hE hc.1 hc.2, ← mul_assoc, ← mul_assoc]
    congr 1
    have hlo : edgeSign x.state c = (-1 : ℤ) ^ (B.filter fun b => b < c).card := by
      refine congrArg ((-1 : ℤ) ^ ·) (Finset.card_bij (fun k _ => k) (fun k hk => ?_)
        (fun _ _ _ _ h => h) fun k hk => ⟨k, ?_, rfl⟩)
      · exact Finset.mem_filter.2 ⟨(hmem k).2 (Finset.mem_filter.1 hk).2.2,
          (Finset.mem_filter.1 hk).2.1⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hk).2,
          (hmem k).1 (Finset.mem_filter.1 hk).1⟩
    rw [hlo]
    show (-1 : ℤ) ^ (trueSet y.state : Finset (Fin E.numCrossings)).card.choose 2 *
        (-1) ^ (B.filter fun b => c < b).card =
      (-1) ^ B.card.choose 2 * (-1) ^ (B.filter fun b => b < c).card
    have hsplit : B.card = (B.filter fun b => b < c).card + (B.filter fun b => c < b).card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2
        fun (a : Fin E.numCrossings) _ (h : a < c) => h.le.not_gt)]
      refine congrArg Finset.card (Finset.ext fun a => ?_)
      simp only [Finset.mem_union, Finset.mem_filter]
      refine ⟨fun ha => ?_, fun ha => ha.elim And.left And.left⟩
      rcases lt_trichotomy a c with h | rfl | h
      exacts [Or.inl ⟨ha, h⟩, absurd ha hc', Or.inr ⟨ha, h⟩]
    rw [hins, Finset.card_insert_of_notMem hc', Nat.choose_succ_succ, Nat.choose_one_right,
      ← pow_add, ← pow_add]
    refine neg_one_pow_congr ?_
    rw [hsplit]
    simp only [Nat.even_add]
    tauto
  · have he : edgeIncidence mulCoeff comulCoeff (ofUnoriented E hE) c x y = 0 :=
      if_neg fun h => hc ⟨h.1, h.2.1⟩
    rw [he, mul_zero, mul_zero, if_neg, mul_zero]
    rintro ⟨h1, h2⟩
    refine hc ⟨Bool.eq_false_iff.2 fun h => h1 ((hmem c).2 h), trueSet_injective ?_⟩
    exact h2.trans (trueSet_update _ _).symm

end unoriented

/-- A label changed on the circle of an arc, carried along a relabelling. -/
theorem isoEquiv_update {D D' : PD} {e : D.Crossing ≃ D'.Crossing} {r : D.Crossing → ZMod 4}
    (h : D.IsIsoVia D' e r) (x : EnhancedState D) (z : D.Edge) (b : Bool) :
    EnhancedState.isoEquiv h ⟨x.state, Function.update x.label (D.circleOf x.state z) b⟩ =
      ⟨(EnhancedState.isoEquiv h x).state, Function.update (EnhancedState.isoEquiv h x).label
        (D'.circleOf (EnhancedState.isoEquiv h x).state (h.edgeMap z)) b⟩ := by
  set x' : EnhancedState D := ⟨x.state, Function.update x.label (D.circleOf x.state z) b⟩
  set s' := (EnhancedState.isoEquiv h x).state
  have key : ∀ w, (EnhancedState.isoEquiv h x').label
      (D'.circleOf (EnhancedState.isoEquiv h x').state (h.edgeMap w)) =
      Function.update (EnhancedState.isoEquiv h x).label (D'.circleOf s' (h.edgeMap z)) b
        (D'.circleOf s' (h.edgeMap w)) := fun w => by
    rw [EnhancedState.isoEquiv_label]
    show Function.update x.label (D.circleOf x.state z) b (D.circleOf x.state w) = _
    by_cases hw : D.circleOf x.state w = D.circleOf x.state z
    · rw [hw, Function.update_self,
        show D'.circleOf s' (h.edgeMap w) = D'.circleOf s' (h.edgeMap z) from
          (h.circleOf_edgeMap_eq_iff x.state w z).1 hw, Function.update_self]
    · have hne : D'.circleOf s' (h.edgeMap w) ≠ D'.circleOf s' (h.edgeMap z) := fun e' =>
        hw ((h.circleOf_edgeMap_eq_iff x.state w z).2 e')
      rw [Function.update_of_ne hw, Function.update_of_ne hne]
      exact (EnhancedState.isoEquiv_label h x w).symm
  refine (EnhancedState.eq_iff_label _ _).2 ⟨rfl, fun d => ?_, fun l => ?_⟩
  · obtain ⟨w, hw⟩ := h.edgeMap_surjective (D'.edgeOf d)
    have := key w
    rw [hw] at this
    exact this
  · obtain ⟨w, hw⟩ := h.edgeMap_surjective (.inr l)
    have := key w
    rw [hw] at this
    exact this

/-- The arc of a marked point. -/
def pointEdge (D : Canon.LinkDiagram) (hD : D.IsPlanar) :
    MarkedPoint D.toUnorientedDiagram → (ofUnoriented D.toUnorientedDiagram hD).Edge :=
  Sum.elim (ofUnoriented D.toUnorientedDiagram hD).edgeOf Sum.inr

/-- The circle of a state through a marked point. -/
theorem circleEquivOfUnoriented_pointEdge (D : Canon.LinkDiagram) (hD : D.IsPlanar)
    (p : MarkedPoint D.toUnorientedDiagram) (s : (ofUnoriented D.toUnorientedDiagram hD).State) :
    circleEquivOfUnoriented D.toUnorientedDiagram hD s
      ((ofUnoriented D.toUnorientedDiagram hD).circleOf s (pointEdge D hD p)) =
        markedCircle p (trueSet s) := by
  rcases p with d | l
  · exact ((Equiv.symm_apply_eq _).1
      (circleEquivOfUnoriented_symm_circleThrough D.toUnorientedDiagram hD s d)).symm
  · exact ((Equiv.symm_apply_eq _).1
      (circleEquivOfUnoriented_symm_inr D.toUnorientedDiagram hD s l)).symm

/-- The dot at a marked point, at the generator of an enhanced state. -/
theorem pointDot_generatorEquiv {R : Type*} [CommRing R] (D : Canon.LinkDiagram) (hD : D.IsPlanar)
    (p : MarkedPoint D.toUnorientedDiagram) (v : Chains R D)
    (x : EnhancedState (ofUnoriented D.toUnorientedDiagram hD)) :
    pointDot R D p v (generatorEquiv _ hD x) =
      if x.label ((ofUnoriented D.toUnorientedDiagram hD).circleOf x.state (pointEdge D hD p)) =
        true then v (generatorEquiv _ hD ⟨x.state, Function.update x.label
          ((ofUnoriented D.toUnorientedDiagram hD).circleOf x.state (pointEdge D hD p)) false⟩)
      else 0 := by
  classical
  set C₀ := (ofUnoriented D.toUnorientedDiagram hD).circleOf x.state (pointEdge D hD p)
  set φ := circleEquivOfUnoriented D.toUnorientedDiagram hD x.state
  have hC : markedCircle p (trueSet x.state) = φ C₀ :=
    (circleEquivOfUnoriented_pointEdge D hD p x.state).symm
  show pointDot R D p v ⟨trueSet x.state, fun C => labelEquiv (x.label (φ.symm C))⟩ = _
  rw [pointDot_apply, hC, Equiv.symm_apply_apply]
  by_cases hb : x.label C₀ = true
  · rw [if_pos hb, if_pos (by rw [hb]; rfl)]
    refine congrArg v (congrArg (KhovanovGenerator.mk _) (funext fun C => ?_))
    obtain ⟨C', rfl⟩ := φ.surjective C
    show _ = labelEquiv (Function.update x.label C₀ false (φ.symm (φ C')))
    simp only [Function.update_apply, Equiv.apply_eq_iff_eq, Equiv.symm_apply_apply]
    split_ifs <;> rfl
  · rw [if_neg hb, if_neg (by simp [Bool.eq_false_iff.2 hb, labelEquiv])]

variable (R : Type) [CommRing R] (P : PD) (o : P.Orientation)

/-- The entries of the differential are integers. -/
theorem cast_differentialCoeff {D : Canon.LinkDiagram}
    (g g' : KhovanovGenerator D.toUnorientedDiagram) :
    KhovanovGenerator.differentialCoeff (0 : R) 0 g g' =
      (KhovanovGenerator.differentialCoeff (0 : ℤ) 0 g g' : ℤ) := by
  simp only [KhovanovGenerator.differentialCoeff, Int.cast_sum]
  exact Finset.sum_congr rfl fun a _ => by split <;> simp [Canon.LinkHomology.cast_edgeCoeff]

/-- **The chains of the diagram read from a code are those of the code**: an equivalence that
commutes with the differentials, takes the dot at each marked point to multiplication by `x` at
an arc, every arc arising so, and keeps the bidegrees. -/
theorem exists_codeChains :
    ∃ (Ψ : Chains R (P.toLinkDiagram o) ≃ₗ[R] (EnhancedState P → R))
      (η : MarkedPoint (P.toLinkDiagram o).toUnorientedDiagram → P.Edge),
      Function.Surjective η ∧
      (∀ v, Ψ (khovanovDifferential R _ v) = differential R P (Ψ v)) ∧
      (∀ p v, Ψ (pointDot R _ p v) = basepointMap R P (η p) (Ψ v)) ∧
      ∀ r q v, v ∈ khovanovChains R (P.toLinkDiagram o) r q ↔ Ψ v ∈ bracketPiece R P
        (r + ((Finset.univ.filter fun c => P.sign o c = -1).card : ℤ))
        (q - ((Finset.univ.filter fun c => P.sign o c = 1).card : ℤ) +
          2 * ((Finset.univ.filter fun c => P.sign o c = -1).card : ℤ)) := by
  classical
  let D := P.toLinkDiagram o
  have hpl := P.toLinkDiagram_isPlanar o
  let Q := ofUnoriented D.toUnorientedDiagram hpl
  let oQ := ofLinkOrientation D hpl
  obtain ⟨hl, e, r, he, ho, hdir⟩ := P.isoCarrying_ofUnoriented_toLinkDiagram o
  have h : Q.IsIsoVia P e r := ⟨hl, he, ho⟩
  have hcard : ∀ ε : ℤ, (Finset.univ.filter fun c => P.sign o c = ε).card =
      (Finset.univ.filter fun c => Q.sign oQ c = ε).card := fun ε => by
    rw [← h.card_filter_sign oQ ε]
    congr 1
    ext c'
    have hout : ∀ d', o.out d' = (h.mapOrientation oQ).out d' := fun d' => by
      obtain ⟨⟨c, k⟩, rfl⟩ := h.dartEquiv.surjective d'
      rw [h.mapOrientation_out, PD.IsIsoVia.dartEquiv_apply]
      exact hdir c k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, PD.sign, hout]
    exact ⟨fun hc => Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩,
      fun hc => (Finset.mem_filter.1 hc).2⟩
  -- the enhanced states
  let G : EnhancedState P ≃ KhovanovGenerator D.toUnorientedDiagram :=
    (EnhancedState.isoEquiv h).symm.trans (generatorEquiv D.toUnorientedDiagram hpl)
  let σ : EnhancedState P → ℤ := fun y =>
    CubeRelabel.reorderSign e ((EnhancedState.isoEquiv h).symm y).state *
      stateTwist _ hpl ((EnhancedState.isoEquiv h).symm y)
  have hσ : ∀ y, σ y * σ y = 1 := fun y => by
    simp only [σ, stateTwist]
    rw [mul_mul_mul_comm, CubeRelabel.reorderSign_mul_self, one_mul, ← pow_add, ← two_mul,
      pow_mul, neg_one_sq, one_pow]
  let Ψ : Chains R D ≃ₗ[R] (EnhancedState P → R) :=
    { toFun := fun v y => (σ y : R) * v (G y)
      map_add' := fun v w => funext fun y => by simp [mul_add]
      map_smul' := fun a v => funext fun y => by simp [mul_left_comm]
      invFun := fun z g => (σ (G.symm g) : R) * z (G.symm g)
      left_inv := fun v => funext fun g => by
        simp only [Equiv.apply_symm_apply, ← mul_assoc, ← Int.cast_mul, hσ, Int.cast_one, one_mul]
      right_inv := fun z => funext fun y => by
        simp only [Equiv.symm_apply_apply, ← mul_assoc, ← Int.cast_mul, hσ, Int.cast_one, one_mul] }
  refine ⟨Ψ, fun p => h.edgeMap (pointEdge D hpl p), fun a => ?_, fun v => funext fun y => ?_,
    fun p v => funext fun y => ?_, fun i q v => ?_⟩
  · obtain ⟨z, rfl⟩ := h.edgeMap_surjective a
    induction z using Q.edge_cases with
    | dart d => exact ⟨.inl d, rfl⟩
    | loop l => exact ⟨.inr l, rfl⟩
  · rw [differential_apply]
    show (σ y : R) * khovanovDifferential R D v (G y) = _
    simp only [khovanovDifferential, bracketDifferential, Matrix.mulVecLin_apply, Matrix.mulVec,
      dotProduct, Matrix.of_apply, Finset.mul_sum]
    rw [← Equiv.sum_comp G]
    refine Finset.sum_congr rfl fun x _ => ?_
    obtain ⟨a, rfl⟩ := (EnhancedState.isoEquiv h).surjective x
    obtain ⟨b, rfl⟩ := (EnhancedState.isoEquiv h).surjective y
    have hinc : incidence P (EnhancedState.isoEquiv h a) (EnhancedState.isoEquiv h b) =
        CubeRelabel.reorderSign e a.state * CubeRelabel.reorderSign e b.state *
          incidence Q a b := by
      rw [incidence_eq_planarCube (h.isPlanar_iff.1 Q.isPlanar),
        incidence_eq_planarCube Q.isPlanar]
      simp only [EnhancedState.isoEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
      exact PlanarCube.incidence_isoEquiv h Q.isPlanar _ _
    show _ = (σ _ : R) * v (G (EnhancedState.isoEquiv h a)) * _
    have hd := differentialCoeff_generatorEquiv D.toUnorientedDiagram hpl a b
    simp only [G, σ, Equiv.trans_apply, Equiv.symm_apply_apply, hinc]
    rw [cast_differentialCoeff R (D := D)]
    have hd' := congrArg (Int.cast : ℤ → R) hd
    have hrs := congrArg (Int.cast : ℤ → R) (CubeRelabel.reorderSign_mul_self e a.state)
    push_cast at hd' hrs ⊢
    linear_combination (CubeRelabel.reorderSign e b.state : R) *
        v (generatorEquiv D.toUnorientedDiagram hpl a) * hd' -
      (CubeRelabel.reorderSign e b.state : R) * v (generatorEquiv D.toUnorientedDiagram hpl a) *
        (stateTwist D.toUnorientedDiagram hpl a : R) * (incidence Q a b : R) * hrs
  · obtain ⟨b, rfl⟩ := (EnhancedState.isoEquiv h).surjective y
    rw [basepointMap_apply, EnhancedState.isoEquiv_label, ← isoEquiv_update]
    show (σ _ : R) * pointDot R D p v (G (EnhancedState.isoEquiv h b)) = if _ then
      (σ _ : R) * v (G (EnhancedState.isoEquiv h _)) else 0
    simp only [G, σ, Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [pointDot_generatorEquiv, mul_ite, mul_zero]
    rfl
  · have hdeg : ∀ y, (G y).homologicalDegree + ((Finset.univ.filter fun c => P.sign o c = -1).card
          : ℤ) = y.height ∧
        (G y).quantumDegree - ((Finset.univ.filter fun c => P.sign o c = 1).card : ℤ) +
          2 * ((Finset.univ.filter fun c => P.sign o c = -1).card : ℤ) = y.qDegree := fun y => by
      obtain ⟨b, rfl⟩ := (EnhancedState.isoEquiv h).surjective y
      have hG : G (EnhancedState.isoEquiv h b) = generatorEquiv D.toUnorientedDiagram hpl b :=
        congrArg (generatorEquiv D.toUnorientedDiagram hpl)
          ((EnhancedState.isoEquiv h).symm_apply_apply b)
      have hn : (Finset.univ.filter fun c => P.sign o c = -1).card = D.numNegative :=
        (hcard _).trans (card_sign_eq_neg_one_ofLinkOrientation D hpl)
      have hp : (Finset.univ.filter fun c => P.sign o c = 1).card = D.numPositive :=
        (hcard _).trans (card_sign_eq_one_ofLinkOrientation D hpl)
      have hh : (EnhancedState.isoEquiv h b).height = b.height := by
        rw [height_eq_cube, EnhancedState.isoEquiv, Equiv.trans_apply, Equiv.trans_apply,
          Equiv.apply_symm_apply, PlanarCube.height_isoEquiv, ← height_eq_cube]
      have hq : (EnhancedState.isoEquiv h b).qDegree = b.qDegree := by
        rw [qDegree_eq_cube, EnhancedState.isoEquiv, Equiv.trans_apply, Equiv.trans_apply,
          Equiv.apply_symm_apply, PlanarCube.qDegree_isoEquiv, ← qDegree_eq_cube]
      rw [hG, hn, hp, hh, hq]
      constructor
      · show ((trueSet (n := D.numCrossings) b.state).card : ℤ) - D.numNegative + D.numNegative = _
        rw [sub_add_cancel]
        rfl
      · simp only [KhovanovGenerator.quantumDegree, bracketDegree_generatorEquiv]
        ring
    constructor
    · intro hv y hy
      have hg : v (G y) ≠ 0 := fun h0 => hy (by show _ * v (G y) = 0; rw [h0, mul_zero])
      have := not_not.1 fun hn => hg (hv _ hn)
      obtain ⟨h1, h2⟩ := hdeg y
      rw [← h1, ← h2, this.1, this.2]
      exact ⟨rfl, rfl⟩
    · intro hv g hg
      obtain ⟨y, rfl⟩ := G.surjective g
      by_contra h0
      obtain ⟨h1, h2⟩ := hdeg y
      have := hv y fun hy => h0 (by
        have h3 : (σ y : R) * ((σ y : R) * v (G y)) = 0 := by
          rw [show (σ y : R) * v (G y) = 0 from hy, mul_zero]
        rwa [← mul_assoc, ← Int.cast_mul, hσ, Int.cast_one, one_mul] at h3)
      exact hg ⟨by omega, by omega⟩

end KhovanovB

end
