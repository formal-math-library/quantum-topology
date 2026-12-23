/-
Pair stretches read from the other side.
-/
import Canon.Bridge.Proofs.BarNatan.CarriedCrossing.TwinSymm
import Canon.Bridge.Proofs.Lasagna.CableBraid.PairStretch.Stretch

/-!
# Pair stretches read from the other side

A link that reverses some crossings of a drawn link has them reversed back by the drawn link:
switching a set of crossings twice gives the diagram and the drawing again.  So a pair stretch of
two surfaces is one of the two in the other order, with the switched drawings as the drawings.

## Main definitions

* `LinkDiagram.Drawing.Switching.back`: the drawn link as a switching of the switched drawing.

## Main results

* `LinkDiagram.switchSet_switchSet_self`;
* `LinkCobordism.HasPairStretch.back`.
-/

noncomputable section

namespace Canon

open LinkHomology CategoryTheory BarNatan UnorientedVirtualTangleDiagram
open VirtualTangleDiagram (ofLinkDiagram)

namespace LinkDiagram

variable {D : LinkDiagram}

/-- Switching a set of crossings twice changes nothing. -/
theorem switchSet_switchSet_self (D : LinkDiagram) (T : Finset (Fin D.numCrossings)) :
    (D.switchSet T).switchSet T = D := by
  have h : ∀ z, D.rotateSlots (D.switchTurn T)
      ((D.switchSet T).rotateSlots ((D.switchSet T).switchTurn T) z) = z := by
    rintro ⟨d, s⟩
    change Fin D.numCrossings at d
    show (d, s + (if d ∈ T then (if (D.switchSet T).isPositive d then 3 else 1) else 0) +
      D.switchTurn T d) = (d, s)
    refine Prod.ext rfl ?_
    show s + _ + _ = s
    by_cases hd : d ∈ T
    · cases hp : D.isPositive d <;>
        simp [switchTurn, isPositive_switchSet, hd, hp, add_assoc]
    · simp [switchTurn, hd]
  refine mk_congr rfl (Equiv.ext fun x => ?_) (funext fun d => ?_)
  · show ((D.switchSet T).rotateSlots _).symm ((D.rotateSlots _).symm (D.edge
      (D.rotateSlots (D.switchTurn T) ((D.switchSet T).rotateSlots _ x)))) = _
    exact (Equiv.symm_apply_eq _).2 ((Equiv.symm_apply_eq _).2
      ((congrArg D.edge (h x)).trans (h _).symm))
  · change Fin D.numCrossings at d
    show (if d ∈ T then !(if d ∈ T then !D.isPositive d else D.isPositive d)
      else (if d ∈ T then !D.isPositive d else D.isPositive d)) = _
    split_ifs <;> simp

/-- Switching a set twice gives the marked points back. -/
theorem switchPoint_switchPoint (D : LinkDiagram) (T : Finset (Fin D.numCrossings))
    (p : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles) :
    (D.switchSet T).switchPoint T (D.switchPoint T p) = p := by
  rcases p with ⟨d, s⟩ | k
  · refine congrArg Sum.inl (Prod.ext rfl ?_)
    show s - D.switchTurn T d -
      (if d ∈ T then (if (D.switchSet T).isPositive d then 3 else 1) else 0) = s
    by_cases hd : d ∈ T
    · cases hp : D.isPositive d <;> simp [switchTurn, isPositive_switchSet, hd, hp, sub_sub]
    · simp [switchTurn, hd]
  · rfl

namespace Drawing

/-- Drawings with the same strands and the same free circles are equal. -/
theorem eq_of_strand_eq {L : Link} {V V' : D.Drawing L} (hs : V.strand = V'.strand)
    (hf : ∀ k, (V.freeCircle k).1 = (V'.freeCircle k).1) : V = V' := by
  obtain ⟨⟨_, s, _, _, _, _, _, _, _⟩, f⟩ := V
  obtain ⟨⟨_, s', _, _, _, _, _, _, _⟩, f'⟩ := V'
  obtain rfl : s = s' := hs
  congr 1
  exact Equiv.ext fun k => Subtype.ext (hf k)

/-- So are, up to the equality, drawings of equal diagrams. -/
theorem heq_of_strand_eq {L : Link} {D' : LinkDiagram} (e : D' = D) {V' : D'.Drawing L}
    {V : D.Drawing L} (hs : ∀ x y, HEq x y → V'.strand x = V.strand y)
    (hf : ∀ k l, HEq k l → ((V'.freeCircle k).1 : Fin L.numComponents) = (V.freeCircle l).1) :
    HEq V' V := by
  subst e
  exact heq_of_eq (eq_of_strand_eq (funext fun x => hs x x HEq.rfl) fun k => hf k k HEq.rfl)

namespace Switching

variable {L L' : Link} {V : D.Drawing L} {T : Finset (Fin D.numCrossings)}

/-- The drawn link reverses the same crossings of the switched drawing. -/
def back (S : V.Switching T L') : S.drawing.Switching T L where
  component := S.component.symm
  shadow_eq j := by rw [← S.shadow_eq, S.component.apply_symm_apply]
  lt (c : Fin D.numCrossings) := by
    show L.curve (S.component.symm (S.component
        (V.strand (switchVisits T (switchVisits T (c, false)))).1))
        (V.strand (switchVisits T (switchVisits T (c, false)))).2 2 <
      L.curve (S.component.symm (S.component
        (V.strand (switchVisits T (switchVisits T (c, true)))).1))
        (V.strand (switchVisits T (switchVisits T (c, true)))).2 2
    rw [switchVisits_involutive T, switchVisits_involutive T, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply]
    exact V.higher c

variable (S : V.Switching T L')

/-- The strands of the drawing switched back are those of the drawing. -/
theorem back_drawing_strand (x : Fin D.numCrossings × Bool) :
    S.back.drawing.strand x = V.strand x := by
  show (S.component.symm (S.component (V.strand (switchVisits T (switchVisits T x))).1),
    (V.strand (switchVisits T (switchVisits T x))).2) = _
  rw [switchVisits_involutive T, Equiv.symm_apply_apply]

/-- The drawing switched back is the drawing. -/
theorem back_drawing_heq : HEq S.back.drawing V :=
  heq_of_strand_eq (D.switchSet_switchSet_self T)
    (fun x y h => by obtain rfl := eq_of_heq h; exact S.back_drawing_strand x)
    fun k l h => by
      obtain rfl := eq_of_heq h
      exact S.component.symm_apply_apply _

end Switching

end Drawing

end LinkDiagram

namespace LinkHomology.Twin

variable {D D' : LinkDiagram}

/-- Twins between equal diagrams with the same data are equal. -/
theorem heq_of_fields {D₀ : LinkDiagram} (e : D₀ = D') {τ : Twin D D₀} {σ : Twin D D'}
    (hc : ∀ c, HEq (τ.crossing c) (σ.crossing c)) (ha : τ.arc = σ.arc) (ho : τ.odd = σ.odd)
    (hp : ∀ p, HEq (τ.point p) (σ.point p)) : HEq τ σ := by
  subst e
  obtain ⟨c, a, o, p, _, _⟩ := τ
  obtain ⟨c', a', o', p', _, _⟩ := σ
  obtain rfl : c = c' := Equiv.ext fun x => eq_of_heq (hc x)
  obtain rfl : p = p' := Equiv.ext fun x => eq_of_heq (hp x)
  subst ha ho
  rfl

/-- A twin read backwards twice is the twin. -/
theorem symm_symm (τ : Twin D D') : τ.symm.symm = τ := by
  refine eq_of_heq (heq_of_fields rfl (fun _ => HEq.rfl) ?_ ?_ fun _ => HEq.rfl)
  · show (τ.arc.map τ.crossing.toEmbedding).map τ.crossing.symm.toEmbedding = τ.arc
    simp [Finset.map_map]
  · funext x
    exact congrArg τ.odd (τ.crossing.symm_apply_apply x)

/-- Pair twins of twins are pair twins of the twins read backwards, with the maps exchanged. -/
theorem IsPairTwinMap.symm {E E' : LinkDiagram} {τ : Twin D D'} {τ' : Twin E E'} {k : Type*}
    [CommRing k] {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar}
    {hE : (ofLinkDiagram E).IsPlanar} {hE' : (ofLinkDiagram E').IsPlanar}
    {F : allStates k hD ⟶ allStates k hE} {F' : allStates k hD' ⟶ allStates k hE'}
    (h : IsPairTwinMap τ τ' k F F') : IsPairTwinMap τ.symm τ'.symm k F' F :=
  IsPairTwinMap.of_symm (by rwa [symm_symm, symm_symm])

/-- Switching the switched crossings again is the switching read backwards. -/
theorem switchSet_switchSet_heq_symm (D : LinkDiagram) (T : Finset (Fin D.numCrossings))
    (odd : Fin D.numCrossings → Bool) :
    HEq (switchSet (D.switchSet T) T odd) (switchSet D T odd).symm := by
  refine heq_of_fields (D.switchSet_switchSet_self T) (fun _ => HEq.rfl) ?_ rfl fun p => ?_
  · exact (Finset.map_refl (s := T)).symm
  · refine heq_of_eq ?_
    obtain ⟨p, rfl⟩ := (D.switchPoint T).surjective p
    exact (D.switchPoint_switchPoint T p).trans ((D.switchPoint T).symm_apply_apply p).symm

end LinkHomology.Twin

namespace LinkCobordism

variable {A B A' B' : Link} {T : LinkCobordism A B} {T' : LinkCobordism A' B'} {t t' : ℝ}
  {D E : LinkDiagram} {L L' N N' : Link} {W : D.Drawing N} {W' : E.Drawing N'}

/-- The same along equalities of diagrams and drawings. -/
private theorem back_aux {D' E' D₁ E₁ : LinkDiagram} (eD : D₁ = D) (eE : E₁ = E)
    {V : D'.Drawing L} {V' : E'.Drawing L'} {W₁ : D₁.Drawing N} {W₁' : E₁.Drawing N'}
    (hW : HEq W₁ W) (hW' : HEq W₁' W') {σ : Twin D' D} {σ' : Twin E' E} {σ₁ : Twin D' D₁}
    {σ₁' : Twin E' E₁} (hσ : HEq σ₁ σ) (hσ' : HEq σ₁' σ') {J : Movie T' t W t' W'}
    {J' : Movie T t V t' V'}
    {G : allStates ℤ W.isPlanar_ofLinkDiagram ⟶ allStates ℤ W'.isPlanar_ofLinkDiagram}
    {G' : allStates ℤ V.isPlanar_ofLinkDiagram ⟶ allStates ℤ V'.isPlanar_ofLinkDiagram}
    (hJ : J.HasNoMorseStep) (hJ' : J'.HasNoMorseStep) (hG : J.HasMatrix G)
    (hG' : J'.HasMatrix G') (hpair : Twin.IsPairTwinMap σ σ' ℤ G' G) :
    ∃ (J : Movie T t V t' V') (J' : Movie T' t W₁ t' W₁')
      (G : allStates ℤ V.isPlanar_ofLinkDiagram ⟶ allStates ℤ V'.isPlanar_ofLinkDiagram)
      (G' : allStates ℤ W₁.isPlanar_ofLinkDiagram ⟶ allStates ℤ W₁'.isPlanar_ofLinkDiagram),
      J.HasNoMorseStep ∧ J'.HasNoMorseStep ∧ J.HasMatrix G ∧ J'.HasMatrix G' ∧
        Twin.IsPairTwinMap σ₁ σ₁' ℤ G G' := by
  subst eD eE
  obtain rfl := eq_of_heq hW
  obtain rfl := eq_of_heq hW'
  obtain rfl := eq_of_heq hσ
  obtain rfl := eq_of_heq hσ'
  exact ⟨J', J, G', G, hJ', hJ, hG', hG, hpair⟩

variable {U : Finset (Fin D.numCrossings)} {U' : Finset (Fin E.numCrossings)}
  {S : W.Switching U L} {S' : W'.Switching U' L'} {odd : Fin D.numCrossings → Bool}
  {odd' : Fin E.numCrossings → Bool}

/-- **A pair stretch is a pair stretch read from the other side**, between the switched drawings,
with the same crossings and parities. -/
theorem HasPairStretch.back (h : HasPairStretch T' T t t' S S' odd odd') :
    HasPairStretch T T' t t' S.back S'.back odd odd' := by
  obtain ⟨J, J', G, G', hJ, hJ', hG, hG', hpair⟩ := h
  exact back_aux (D.switchSet_switchSet_self U) (E.switchSet_switchSet_self U')
    S.back_drawing_heq S'.back_drawing_heq (Twin.switchSet_switchSet_heq_symm D U odd)
    (Twin.switchSet_switchSet_heq_symm E U' odd') hJ hJ' hG hG' hpair.symm

end LinkCobordism

end Canon

end
