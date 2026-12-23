import Canon.Lemmas.Diagram.CurlBlackboard
import Canon.Lemmas.Diagram.LinkOfCode
import Canon.Lemmas.Diagram.MarkedFaceRegion
import Canon.Lemmas.Diagram.PresentsIso
import Canon.Virtual.DiagramMoves

/-!
# Virtual link diagrams as pictures in the plane

A virtual link diagram is drawn as a family of generic closed curves in the plane: some of the
double points are virtual crossings, and at each of the others one branch passes over the other.
`Virtual.LinkDiagram` records the code of such a picture. Every picture has a code, the code is
unique up to isotopy, and every code comes from a picture. An isotopy of the plane keeps the code.
-/

open scoped ContDiff Manifold

namespace Checks.VirtualPicture

open Diagram Virtual

/-- A virtual link diagram with `k` components as it is drawn: closed curves in the plane with
transversal double points as their only singularities, a set of double points that are virtual, and
at every other double point a branch that passes over. -/
structure Picture (k : ℕ) where
  /-- The curves, of period `2π`. -/
  curve : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)
  contDiff : ∀ i, ContDiff ℝ ∞ (curve i)
  periodic : ∀ i, Function.Periodic (curve i) (2 * Real.pi)
  deriv_ne_zero : ∀ i t, deriv (curve i) t ≠ 0
  transversal : ∀ i j s t, curve i s = curve j t → ¬ SameParam i j s t →
    LinearIndependent ℝ ![deriv (curve i) s, deriv (curve j) t]
  no_triple : ∀ i j l s t u, curve i s = curve j t → curve j t = curve l u →
    SameParam i j s t ∨ SameParam j l t u ∨ SameParam i l s u
  /-- The virtual crossings. -/
  virtualCrossings : Set (EuclideanSpace ℝ (Fin 2))
  exists_of_virtual : ∀ p ∈ virtualCrossings,
    ∃ i j s t, curve i s = p ∧ curve j t = p ∧ ¬ SameParam i j s t
  /-- The branch through the parameter `s` of the `i`-th curve passes over at a classical
  crossing. -/
  IsOver : Fin k → ℝ → Prop
  isOver_periodic : ∀ i t, IsOver i (t + 2 * Real.pi) ↔ IsOver i t
  isOver_crossing : ∀ i s, IsOver i s →
    curve i s ∉ virtualCrossings ∧ ∃ j t, curve i s = curve j t ∧ ¬ SameParam i j s t
  isOver_xor : ∀ i j s t, curve i s = curve j t → ¬ SameParam i j s t →
    curve i s ∉ virtualCrossings → (IsOver i s ↔ ¬ IsOver j t)

variable {k : ℕ}

/-- The oriented virtual link diagram `X` is read off the picture `W`: it is the code of the curves,
its virtual crossings are those of `W`, and so are its over strands at the classical crossings. -/
def IsCode (X : OrientedDiagram) (W : Picture k) : Prop :=
  ∃ (D : PlaneDiagram k) (comp : X.code.Dart → Fin k) (par : X.code.Dart → ℝ),
    D.toFun = W.curve ∧
    (∀ i t, W.curve i t ∉ W.virtualCrossings → (D.IsOver i t ↔ W.IsOver i t)) ∧
    X.code.IsMarking X.orientation D comp par ∧
    ∀ c, X.isVirtual c = true ↔ W.curve (comp (c, 0)) (par (c, 0)) ∈ W.virtualCrossings

/-- The code `P` with its over strands chosen anew. -/
def withOver (P : PD) (b : P.Crossing → Bool) : PD :=
  { P with isOver := PD.overOfOdd b, isOver_rot := PD.overOfOdd_rot b }

/-- The over strands of a code may be changed together with those of the plane diagram. -/
theorem isMarking_withOver {P : PD} {o : P.Orientation} {D D' : PlaneDiagram k}
    {comp : P.Dart → Fin k} {par : P.Dart → ℝ} (h : P.IsMarking o D comp par)
    (hD : D'.toFun = D.toFun) {b : P.Crossing → Bool}
    (hb : ∀ c, b c = true ↔ D'.IsOver (comp (c, 1)) (par (c, 1))) :
    (withOver P b).IsMarking ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩ D' comp par := by
  obtain ⟨f, _, _, _, _, _, I, _, _, _⟩ := D
  obtain ⟨f', _, _, _, _, _, I', _, _, _⟩ := D'
  obtain rfl : f' = f := hD
  refine ⟨h.1, h.2.1, fun c => Iff.trans ?_ (hb c), h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2⟩
  simp [withOver, PD.oddOver, PD.overOfOdd]

namespace Picture

variable (W : Picture k)

/-- Parameters of one curve that differ by full periods give the same point. -/
theorem curve_eq {i j : Fin k} {s t : ℝ} (h : SameParam i j s t) : W.curve i s = W.curve j t := by
  obtain ⟨rfl, m, hm⟩ := h
  rw [show s = t + m * (2 * Real.pi) by linarith]
  exact (W.periodic i).int_mul m t

/-- The picture `W` with the branch through the point `q p` of the curves chosen at each virtual
crossing `p`. -/
def choose (q : W.virtualCrossings → Fin k × ℝ) (hq : ∀ p, W.curve (q p).1 (q p).2 = p) :
    PlaneDiagram k where
  toFun := W.curve
  contDiff' := W.contDiff
  periodic' := W.periodic
  deriv_ne_zero' := W.deriv_ne_zero
  transversal' := W.transversal
  no_triple' := W.no_triple
  IsOver i s := W.IsOver i s ∨ ∃ p, SameParam i (q p).1 s (q p).2
  isOver_periodic' i t := by
    rw [W.isOver_periodic]
    refine or_congr_right (exists_congr fun p => and_congr_right fun _ => ⟨?_, ?_⟩)
    · rintro ⟨m, hm⟩
      exact ⟨m - 1, by push_cast; linarith⟩
    · rintro ⟨m, hm⟩
      exact ⟨m + 1, by push_cast; linarith⟩
  isOver_crossing' i s h := by
    rcases h with h | ⟨p, h⟩
    · exact (W.isOver_crossing i s h).2
    · obtain ⟨j, l, t, u, ht, hu, hne⟩ := W.exists_of_virtual p p.2
      have hp : W.curve i s = p := (W.curve_eq h).trans (hq p)
      by_cases hs : SameParam i j s t
      · exact ⟨l, u, hp.trans hu.symm, fun h' => hne (hs.symm.trans h')⟩
      · exact ⟨j, t, hp.trans ht.symm, hs⟩
  isOver_xor' i j s t h hne := by
    have key {i : Fin k} {s : ℝ} (p) (h : SameParam i (q p).1 s (q p).2) : W.curve i s = p :=
      (W.curve_eq h).trans (hq p)
    by_cases hv : W.curve i s ∈ W.virtualCrossings
    · have hi : ¬ W.IsOver i s := fun h' => (W.isOver_crossing i s h').1 hv
      have hj : ¬ W.IsOver j t := fun h' => (W.isOver_crossing j t h').1 (h ▸ hv)
      simp only [hi, hj, false_or]
      refine ⟨fun ⟨p, hp⟩ ⟨p', hp'⟩ => ?_, fun h₂ => ⟨⟨_, hv⟩, ?_⟩⟩
      · obtain rfl : p = p' := Subtype.ext (((key p hp).symm.trans h).trans (key p' hp'))
        exact hne (hp.trans hp'.symm)
      · rcases W.no_triple i j _ s t _ h (h.symm.trans (hq ⟨_, hv⟩).symm) with h' | h' | h'
        · exact absurd h' hne
        · exact absurd ⟨_, h'⟩ h₂
        · exact h'
    · have hi : ¬ ∃ p, SameParam i (q p).1 s (q p).2 := fun ⟨p, hp⟩ => hv (key p hp ▸ p.2)
      have hj : ¬ ∃ p, SameParam j (q p).1 t (q p).2 := fun ⟨p, hp⟩ =>
        hv (h.trans (key p hp) ▸ p.2)
      simpa only [hi, hj, or_false] using W.isOver_xor i j s t h hne hv

end Picture

/-- **Every picture is recorded by a virtual link diagram.** -/
theorem exists_isCode (W : Picture k) : ∃ X : OrientedDiagram, IsCode X W := by
  classical
  have h₁ (p : W.virtualCrossings) : ∃ q : Fin k × ℝ, W.curve q.1 q.2 = p := by
    obtain ⟨i, -, s, -, hs, -⟩ := W.exists_of_virtual p p.2
    exact ⟨(i, s), hs⟩
  choose q₁ hq₁ using h₁
  obtain ⟨P, o, comp, par, hm⟩ := PD.exists_presents (W.choose q₁ hq₁)
  have h₂ (p : W.virtualCrossings) : ∃ c : P.Crossing, W.curve (comp (c, 0)) (par (c, 0)) = p := by
    obtain ⟨c, -, hc⟩ := hm.bijOn.surjOn (W.exists_of_virtual p p.2)
    exact ⟨c, hc⟩
  choose c hc using h₂
  let D := W.choose (fun p => (comp (c p, 0), par (c p, 0))) hc
  let b (x : P.Crossing) : Bool := decide (D.IsOver (comp (x, 1)) (par (x, 1)))
  refine ⟨⟨⟨withOver P b, fun x => decide (W.curve (comp (x, 0)) (par (x, 0)) ∈ W.virtualCrossings),
    fun x hx => ?_⟩, ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩⟩, D, comp, par, rfl, fun i t h => ?_,
    isMarking_withOver (D' := D) (b := b) hm rfl fun x => decide_eq_true_iff,
    fun x => decide_eq_true_iff⟩
  · have hx' : W.curve (comp (x, 1)) (par (x, 1)) ∈ W.virtualCrossings :=
      Set.mem_of_eq_of_mem (hm.apply_eq x).symm (of_decide_eq_true hx)
    suffices ¬ D.IsOver (comp (x, 1)) (par (x, 1)) by
      simp [withOver, PD.oddOver, PD.overOfOdd, b, this]
    rintro (h | ⟨p, h⟩)
    · exact (W.isOver_crossing _ _ h).1 hx'
    · obtain rfl : c p = x := hm.bijOn.injOn (Set.mem_univ _) (Set.mem_univ _)
        ((W.curve_eq h).symm.trans (hm.apply_eq x).symm)
      exact hm.not_sameParam _ h.symm
  · exact or_iff_left fun ⟨p, hp⟩ => h (((W.curve_eq hp).trans (hc p)).symm ▸ p.2)

/-- **Two records of one picture differ by an isotopy only.** -/
theorem IsCode.isPlanarIsotopic {X Y : OrientedDiagram} {W : Picture k} (hX : IsCode X W)
    (hY : IsCode Y W) : X.IsPlanarIsotopic Y := by
  classical
  obtain ⟨D, comp, par, hD, hDo, hm, hv⟩ := hX
  obtain ⟨D', comp', par', hD', hDo', hm', hv'⟩ := hY
  let b (c : Y.code.Crossing) : Bool := decide (D.IsOver (comp' (c, 1)) (par' (c, 1)))
  obtain ⟨hl, e, r, hedge, hover, hout, hpt⟩ : X.code.loops = Y.code.loops ∧
      ∃ (e : X.code.Crossing ≃ Y.code.Crossing) (r : X.code.Crossing → ZMod 4),
        (∀ x i, Y.code.edge (e x, i + r x) =
          (e (X.code.edge (x, i)).1, (X.code.edge (x, i)).2 + r (X.code.edge (x, i)).1)) ∧
        (∀ x i, PD.overOfOdd b (e x, i + r x) = X.code.isOver (x, i)) ∧
        (∀ x i, Y.orientation.out (e x, i + r x) = X.orientation.out (x, i)) ∧
        ∀ x, D (comp' (e x, 0)) (par' (e x, 0)) = D (comp (x, 0)) (par (x, 0)) :=
    PD.exists_relabelling_of_marking_point hm
      (isMarking_withOver (b := b) hm' (hD.trans hD'.symm) fun x => decide_eq_true_iff)
  have hvirt (x : X.code.Crossing) : Y.isVirtual (e x) = X.isVirtual x := by
    rw [Bool.eq_iff_iff, hv, hv', ← hD, hpt]
  refine ⟨hl, e, r, hedge, hvirt, fun x i hx => ?_, hout⟩
  have h₁ : W.curve (comp' (e x, 1)) (par' (e x, 1)) ∉ W.virtualCrossings := by
    rw [← hD', ← hm'.apply_eq, hD', ← hv', hvirt, hx]
    exact Bool.false_ne_true
  have h₂ : Y.code.oddOver (e x) = b (e x) := by
    rw [Bool.eq_iff_iff, hm'.oddOver_iff, decide_eq_true_iff, hDo _ _ h₁, hDo' _ _ h₁]
  rw [← hover x i, PD.isOver_eq, h₂, PD.overOfOdd]

/-- **An isotopy of the plane carries the code along.** -/
theorem IsCode.of_isotopy {X : OrientedDiagram} {W W' : Picture k} (hX : IsCode X W)
    (ψ : ℝ → EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2))
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      fun p : ℝ × EuclideanSpace ℝ (Fin 2) => ψ p.1 p.2)
    (hψ0 : ψ 0 = Diffeomorph.refl 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ∞)
    (hc : ∀ i t, W'.curve i t = ψ 1 (W.curve i t))
    (hv : W'.virtualCrossings = ψ 1 '' W.virtualCrossings)
    (ho : ∀ i t, W'.IsOver i t ↔ W.IsOver i t) : IsCode X W' := by
  obtain ⟨D, comp, par, hD, hDo, hm, hvirt⟩ := hX
  have hmem : ∀ i t, W'.curve i t ∈ W'.virtualCrossings ↔ W.curve i t ∈ W.virtualCrossings :=
    fun i t => by rw [hc, hv]; exact (ψ 1).injective.mem_set_image
  refine ⟨D.mapDiffeo (ψ 1), comp, par, ?_, fun i t h => ?_, hm.mapDiffeo ψ hψ hψ0,
    fun c => (hvirt c).trans (hmem _ _).symm⟩
  · funext i t
    exact (congrArg (ψ 1) (congrFun (congrFun hD i) t)).trans (hc i t).symm
  · exact (hDo i t (mt (hmem i t).2 h)).trans (ho i t).symm

/-- **Diagrams that differ by an isotopy record the same pictures.** -/
theorem IsCode.of_isPlanarIsotopic {X Y : OrientedDiagram} {W : Picture k} (hX : IsCode X W)
    (h : X.IsPlanarIsotopic Y) : IsCode Y W := by
  classical
  obtain ⟨D, comp, par, hD, hDo, hm, hvirt⟩ := hX
  obtain ⟨hl, e, r, hedge, hV, hover, hout⟩ := h
  have hcurve : ∀ i t, W.curve i t = D i t := fun i t => (congrFun (congrFun hD i) t).symm
  -- the over strands of `Y` on the crossings of `X`
  let b (x : X.code.Crossing) : Bool := Y.code.isOver (e x, 1 + r x)
  -- the crossing at a virtual point
  have h₁ (p : W.virtualCrossings) :
      ∃ c : X.code.Crossing, W.curve (comp (c, 0)) (par (c, 0)) = p := by
    obtain ⟨i, j, s, t, hs, ht, hne⟩ := W.exists_of_virtual p p.2
    have hp : (p : EuclideanSpace ℝ (Fin 2)) ∈ D.crossings :=
      ⟨i, j, s, t, by rw [← hcurve, hs], by rw [← hcurve, ht], hne⟩
    obtain ⟨c, -, hc⟩ := hm.bijOn.surjOn hp
    exact ⟨c, (hcurve _ _).trans hc⟩
  choose c hc using h₁
  let q (p : W.virtualCrossings) : X.code.Dart := (c p, if b (c p) then 1 else 0)
  have hq (p : W.virtualCrossings) : W.curve (comp (q p)) (par (q p)) = p := by
    refine Eq.trans ?_ (hc p)
    rw [hcurve, hcurve]
    exact PD.marking_point hm.1 hm.2.1 _ _
  let D' := W.choose (fun p => (comp (q p), par (q p))) hq
  have hpt (x : X.code.Crossing) : W.curve (comp (x, 1)) (par (x, 1)) =
      W.curve (comp (x, 0)) (par (x, 0)) := by
    rw [hcurve, hcurve]
    exact (hm.apply_eq x).symm
  have hb (x : X.code.Crossing) : b x = true ↔ D'.IsOver (comp (x, 1)) (par (x, 1)) := by
    by_cases hx : X.isVirtual x = true
    · have hx' : W.curve (comp (x, 1)) (par (x, 1)) ∈ W.virtualCrossings :=
        hpt x ▸ (hvirt x).1 hx
      have hcx (p : W.virtualCrossings) (hp : W.curve (comp (x, 1)) (par (x, 1)) = p) : c p = x :=
        hm.bijOn.injOn (Set.mem_univ _) (Set.mem_univ _) (by
          show D _ _ = D _ _
          rw [← hcurve, ← hcurve, hc, ← hp, hpt])
      constructor
      · intro h
        refine .inr ⟨⟨_, hx'⟩, ?_⟩
        have := hcx ⟨_, hx'⟩ rfl
        simp only [q, this, h, if_true]
        exact SameParam.refl _ _
      · rintro (h | ⟨p, h⟩)
        · exact absurd hx' (W.isOver_crossing _ _ h).1
        · have := hcx p ((W.curve_eq h).trans (hq p))
          by_contra hbx
          simp only [q, this, hbx] at h
          exact hm.not_sameParam x h.symm
    · have hx' : W.curve (comp (x, 1)) (par (x, 1)) ∉ W.virtualCrossings :=
        hpt x ▸ mt (hvirt x).2 hx
      have h₂ : D'.IsOver (comp (x, 1)) (par (x, 1)) ↔ W.IsOver (comp (x, 1)) (par (x, 1)) :=
        or_iff_left fun ⟨p, hp⟩ => hx' (((W.curve_eq hp).trans (hq p)).symm ▸ p.2)
      rw [h₂, ← hDo _ _ hx', ← hm.oddOver_iff]
      exact Bool.eq_iff_iff.1 (hover x 1 (by simpa using hx))
  have hm' := isMarking_withOver (D' := D') (b := b) hm hD.symm hb
  have hiso : (withOver X.code b).IsIsoVia Y.code e r := by
    have key : ∀ f : ZMod 4 → Bool, (∀ j, f (j + 1) = !f j) →
        ∀ j, f j = (decide (j = 1 ∨ j = 3) == f 1) := by decide
    refine ⟨hl, hedge, fun x i => key (fun j => Y.code.isOver (e x, j + r x)) (fun j => ?_) i⟩
    rw [add_right_comm]
    exact Y.code.isOver_rot _ _
  refine ⟨D', _, _, rfl, fun i t h => ?_, (hiso.isMarking hm').congr_out fun d => ?_, fun x => ?_⟩
  · exact or_iff_left fun ⟨p, hp⟩ => h (((W.curve_eq hp).trans (hq p)).symm ▸ p.2)
  · obtain ⟨d, rfl⟩ := hiso.dartEquiv.surjective d
    exact (hout d.1 d.2).trans
      (congrArg X.orientation.out (hiso.dartEquiv.symm_apply_apply d).symm)
  · obtain ⟨x, rfl⟩ := e.surjective x
    have h₀ : hiso.dartEquiv.symm (e x, 0) = (x, 0 - r x) :=
      Prod.ext (e.symm_apply_apply x) (congrArg (fun y => 0 - r y) (e.symm_apply_apply x))
    have h₁ : W.curve (comp (x, 0 - r x)) (par (x, 0 - r x)) =
        W.curve (comp (x, 0)) (par (x, 0)) := by
      rw [hcurve, hcurve]
      exact PD.marking_point hm.1 hm.2.1 _ _
    rw [hV, hvirt, ← h₁]
    exact (congrArg (fun d => W.curve (comp d) (par d) ∈ W.virtualCrossings) h₀).symm.to_iff

/-- **Every virtual link diagram records a picture.** -/
theorem exists_picture (X : OrientedDiagram) : ∃ (k : ℕ) (W : Picture k), IsCode X W := by
  obtain ⟨k, -, D, ⟨comp, par, hm⟩, -⟩ := X.code.exists_isDiagramOf X.orientation
  let V : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | ∃ c, X.isVirtual c = true ∧ D (comp (c, 0)) (par (c, 0)) = p}
  refine ⟨k, ⟨D, D.contDiff, D.periodic, D.deriv_ne_zero, D.transversal', D.no_triple', V, ?_,
    fun i s => D.IsOver i s ∧ D i s ∉ V, fun i t => ?_, fun i s h => ⟨h.2, D.isOver_crossing h.1⟩,
    fun i j s t h hne hV => ?_⟩, D, comp, par, rfl, fun i t h => (and_iff_left h).symm, hm,
    fun c => ⟨fun h => ⟨c, h, rfl⟩, ?_⟩⟩
  · rintro _ ⟨c, -, rfl⟩
    exact hm.bijOn.mapsTo (Set.mem_univ c)
  · rw [D.isOver_periodic, D.periodic i t]
  · rw [and_iff_left hV, and_iff_left (h ▸ hV), D.isOver_xor h hne]
  · rintro ⟨c', h, hc⟩
    obtain rfl : c' = c := hm.bijOn.injOn (Set.mem_univ _) (Set.mem_univ _) hc
    exact h

/-- **Every virtual link diagram without directions records a picture**, in all its directions. -/
theorem exists_picture_linkDiagram (X : LinkDiagram) (o : X.code.Orientation) :
    ∃ (k : ℕ) (W : Picture k), IsCode ⟨X, o⟩ W :=
  exists_picture ⟨X, o⟩

end Checks.VirtualPicture
