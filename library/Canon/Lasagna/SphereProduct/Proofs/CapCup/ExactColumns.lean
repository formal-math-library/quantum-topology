/-
Two saddles over one disc on the Khovanov homologies of drawn links.
-/
import Canon.Lasagna.SphereProduct.Proofs.CapCup.ExactEntries
import Canon.Lasagna.SphereProduct.Proofs.CapCup.ExactHomology
import Canon.Lasagna.SphereProduct.Proofs.CapCup.ExactLocal
import Canon.Lasagna.SphereProduct.Proofs.CapCup.SaddleColumn

/-!
# Two saddles over one disc

Over a disc let a drawn link have one crossing, a positive one of two components.  One saddle over
the disc removes it, and another one ends at the link with one of the two components reversed.  What
the first saddle kills on Khovanov homology has a non-zero multiple that comes, with the components
reversed, through the second one.

## Main definitions and results

* `StatementNotions.IsSingleCrossing`, `StatementNotions.IsSimpleOver`: links over a disc.
* `StatementNotions.exists_khMap_eq_smul_of_columns`: the two saddles.
-/

noncomputable section

open Canon (Link openRoundDisc VirtualTangleDiagram)
open Canon.BarNatan Lasagna Lasagna.DrawnRecord
open scoped Manifold

namespace StatementNotions

/-! ### Links over a disc -/

section link

variable {L : Link} {c : ℝ × ℝ} {r : ℝ}

/-- Two strands of different components cross over the open disc, the first one above, nothing else
crosses there, and no component lies over the disc. -/
structure IsSingleCrossing (L : Link) (c : ℝ × ℝ) (r : ℝ) (i₀ j₀ : Fin L.numComponents)
    (s₀ t₀ : ℝ) : Prop where
  ne : i₀ ≠ j₀
  shadow_eq : L.shadow i₀ s₀ = L.shadow j₀ t₀
  mem : L.shadow i₀ s₀ ∈ openRoundDisc c r
  lt : L.curve j₀ t₀ 2 < L.curve i₀ s₀ 2
  eq_or_eq : ∀ i j s t, L.shadow i s ∈ openRoundDisc c r → L.shadow i s = L.shadow j t →
    L.curve i s = L.curve j t ∨ L.shadow i s = L.shadow i₀ s₀
  exists_notMem : ∀ i, ∃ s, L.shadow i s ∉ openRoundDisc c r

/-- Nothing crosses over the open disc, and no component lies over it. -/
structure IsSimpleOver (L : Link) (c : ℝ × ℝ) (r : ℝ) : Prop where
  eq : ∀ i j s t, L.shadow i s ∈ openRoundDisc c r → L.shadow i s = L.shadow j t →
    L.curve i s = L.curve j t
  exists_notMem : ∀ i, ∃ s, L.shadow i s ∉ openRoundDisc c r

end link

/-! ### Reversed components -/

section reorient

variable {n : ℕ} (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
  (a : Fin n → Bool)

theorem curve_toPeriodOne_reorient (i : Fin n) (t : ℝ) :
    (L.reorient a).toPeriodOne.curve i t =
      L.toPeriodOne.curve i (Knot.Link.flip (a i) t) := by
  show L.toFun i (Knot.Link.flip (a i) (2 * Real.pi * t)) =
    L.toFun i (2 * Real.pi * Knot.Link.flip (a i) t)
  cases a i <;> simp [Knot.Link.flip]

theorem shadow_toPeriodOne_reorient (i : Fin n) (t : ℝ) :
    (L.reorient a).toPeriodOne.shadow i t =
      L.toPeriodOne.shadow i (Knot.Link.flip (a i) t) := by
  unfold Link.shadow
  rw [curve_toPeriodOne_reorient]

theorem deriv_shadow_toPeriodOne_reorient (i : Fin n) (t : ℝ) :
    deriv ((L.reorient a).toPeriodOne.shadow i) (Knot.Link.flip (a i) t) =
      (if a i then (-1 : ℝ) else 1) • deriv (L.toPeriodOne.shadow i) t := by
  rw [show (L.reorient a).toPeriodOne.shadow i =
    fun t => L.toPeriodOne.shadow i (Knot.Link.flip (a i) t) from
      funext fun t => shadow_toPeriodOne_reorient L a i t]
  cases a i
  · simp [Knot.Link.flip]
  · simpa [Knot.Link.flip] using deriv_comp_neg (L.toPeriodOne.shadow i) (-t)

variable {L}

/-- The same strands cross when components are reversed. -/
theorem IsSingleCrossing.reorient {c : ℝ × ℝ} {r : ℝ} {i₀ j₀ : Fin n} {s₀ t₀ : ℝ}
    (h : IsSingleCrossing L.toPeriodOne c r i₀ j₀ s₀ t₀) :
    IsSingleCrossing (L.reorient a).toPeriodOne c r i₀ j₀ (Knot.Link.flip (a i₀) s₀)
      (Knot.Link.flip (a j₀) t₀) := by
  have hs := shadow_toPeriodOne_reorient L a
  have hc := curve_toPeriodOne_reorient L a
  have hflip : ∀ (i : Fin n) t, (L.reorient a).toPeriodOne.shadow i (Knot.Link.flip (a i) t) =
      L.toPeriodOne.shadow i t := fun i t => by rw [hs, Knot.Link.flip_flip]
  refine ⟨h.ne, (hflip _ _).trans (h.shadow_eq.trans (hflip _ _).symm), hflip i₀ s₀ ▸ h.mem, ?_,
    fun i j s t hi hij => ?_, fun i => ?_⟩
  · rw [hc, hc, Knot.Link.flip_flip, Knot.Link.flip_flip]
    exact h.lt
  · rw [hflip]
    exact (h.eq_or_eq i j (Knot.Link.flip (a i) s) (Knot.Link.flip (a j) t) (hs i s ▸ hi)
      ((hs i s).symm.trans (hij.trans (hs j t)))).imp
        (fun e => (hc i s).trans (e.trans (hc j t).symm)) ((hs i s).trans ·)
  · obtain ⟨s, hi⟩ := h.exists_notMem i
    exact ⟨Knot.Link.flip (a i) s, fun h' => hi (hflip i s ▸ h')⟩

end reorient

/-! ### The codes over the disc of a column -/

section column

open Canon UnorientedVirtualTangleDiagram

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {p : ℝ × ℝ} {ρ a b : ℝ} {X Y : DrawnDiagram}
  (K : T.ColumnCut p ρ a b X.drawing Y.drawing)

/-- The piece over the disc at the first time fills it. -/
theorem isFilling_disc : X.link.IsFilling (.disc p ρ) (K.hole K.discHole) (K.tangle K.discHole)
    (K.point _) (K.ends _) (K.innerCircle _) := by
  simpa [PictureRegion.ofDisc] using K.isFilling K.discHole

/-- The piece over the disc at the last time fills it. -/
theorem isFilling_disc' : Y.link.IsFilling (.disc p ρ)
    (fun j => Prod.map K.motion.spaceMap id (K.hole K.discHole j)) (K.tangle' K.discHole)
    (K.point' _) (K.ends' _) (K.innerCircle' _) := by
  simpa [PictureRegion.ofDisc, PictureHole.map] using K.isFilling' K.discHole

variable {n : ℕ} {T : VirtualTangleDiagram n}

/-- A code with one crossing has its sign for the sum of signs. -/
theorem signSum_of_single {x₀ : Fin T.numCrossings} (hx₀ : ∀ x, x = x₀) :
    T.signSum = if T.isPositive x₀ then 1 else -1 := by
  have hcard : ∀ (p : Fin T.numCrossings → Prop) [DecidablePred p],
      (Finset.univ.filter p).card = if p x₀ then 1 else 0 := fun p _ => by
    rw [show (Finset.univ : Finset (Fin T.numCrossings)) = {x₀} from
      Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ _, fun x _ => hx₀ x⟩,
      Finset.filter_singleton]
    split_ifs <;> rfl
  have h₁ : T.numPositive = if T.isPositive x₀ = true then 1 else 0 := hcard _
  have h₂ : T.numNegative = if T.isPositive x₀ = false then 1 else 0 := hcard _
  rw [VirtualTangleDiagram.signSum, h₁, h₂]
  cases T.isPositive x₀ <;> simp

/-- A code without crossings has no signs. -/
theorem signSum_of_isEmpty (h : IsEmpty (Fin T.numCrossings)) : T.signSum = 0 := by
  have h₁ : T.numPositive = 0 := Finset.card_eq_zero.2 (Finset.eq_empty_of_isEmpty _)
  have h₂ : T.numNegative = 0 := Finset.card_eq_zero.2 (Finset.eq_empty_of_isEmpty _)
  rw [VirtualTangleDiagram.signSum, h₁, h₂]
  rfl

end column

/-- A primitive map is not zero. -/
theorem ne_zero_of_isPrimitiveMap {n : ℕ}
    {K L : CochainComplex (CategoryTheory.Mat_ (UndottedCob ℤ n)) ℤ} {d : ℤ} {f : K ⟶ L}
    (h : IsPrimitiveMap d f) : f ≠ 0 := by
  rintro rfl
  have := h.eq_one_or_neg_one 2 0 ⟨Homotopy.ofEq (by simp)⟩
  omega

/-! ### The two saddles -/

variable {so : StateOrders} {X Y Z : DrawnRecord} {a : Fin X.frame.n → Bool} {c : ℝ × ℝ} {r : ℝ}
  {i₀ j₀ : Fin X.frame.n} {s₀ t₀ : ℝ}

/-- Crossings are drawn at the same points when components are reversed. -/
theorem crossingPoint_flipRecord (x : Fin X.diagram.numCrossings) :
    (X.flipRecord a).frame.toDrawing.crossingPoint x = X.frame.toDrawing.crossingPoint x := by
  refine ((X.flipRecord a).frame.crossingPoint_toDrawing (x, 0)).trans
    ((congrArg _root_.Diagram.coordPairL ?_).trans (X.frame.crossingPoint_toDrawing (x, 0)).symm)
  show X.frame.diagram.reorient a (X.frame.comp (x, 0))
    (_root_.Diagram.PlaneDiagram.flipParam (a (X.frame.comp (x, 0))) (X.frame.par (x, 0))) =
      X.frame.diagram (X.frame.comp (x, 0)) (X.frame.par (x, 0))
  rw [_root_.Diagram.PlaneDiagram.reorient_apply,
    _root_.Diagram.PlaneDiagram.flipParam_flipParam]

/-- **Two saddles over one disc.**  The first one removes a positive crossing of two components, the
second one ends at the link with one of these reversed.  What the first one kills has a non-zero
multiple that comes, with the components reversed, through the second one. -/
theorem exists_khMap_eq_smul_of_columns {S₁ : Knot.LinkCobordism X.link Y.link}
    {S₂ : Knot.LinkCobordism Z.link (X.flipRecord a).link}
    (h₁ : S₁.toSlab.IsElementaryColumn c r 0 1 (-1))
    (h₂ : S₂.toSlab.IsElementaryColumn c r 0 1 (-1))
    (hX : IsSingleCrossing X.link.toPeriodOne c r i₀ j₀ s₀ t₀)
    (hpos : 0 < Link.planeCross (deriv (X.link.toPeriodOne.shadow i₀) s₀)
      (deriv (X.link.toPeriodOne.shadow j₀) t₀)) (ha : a i₀ ≠ a j₀)
    (hY : IsSimpleOver Y.link.toPeriodOne c r) (hZ : IsSimpleOver Z.link.toPeriodOne c r)
    (p p' : ℤ) (hp : X.flipShift a + p = p') (x : khTotal so X.diagram p')
    (hx : (khMap so X Y S₁ p').hom x = 0) :
    ∃ n : ℤ, n ≠ 0 ∧ ∃ z, (khMap so Z (X.flipRecord a) S₂ p).hom z =
      n • (X.flipIso a so p p' hp).inv.hom x := by
  obtain ⟨T, K, f, -, hf, hval⟩ := exists_primitive_value (X := X.frame.drawnDiagram)
    (Y := Y.frame.drawnDiagram) h₁
  obtain ⟨T', K', f', -, hf', hval'⟩ := exists_primitive_value (X := Z.frame.drawnDiagram)
    (Y := (X.flipRecord a).frame.drawnDiagram) h₂
  -- the codes over the disc
  have hX' : IsSingleCrossing (X.flipRecord a).link.toPeriodOne c r i₀ j₀
      (Knot.Link.flip (a i₀) s₀) (Knot.Link.flip (a j₀) t₀) := hX.reorient a
  obtain ⟨x₀, hx₀, hpt, hsign, hcirc⟩ := exists_single_crossing (K.isPlanar _) (isFilling_disc K)
    hX.ne hX.shadow_eq hX.mem hX.lt hX.eq_or_eq hX.exists_notMem
  obtain ⟨hnone, hcirc'⟩ := isEmpty_crossings_of_simple (K.isPlanar' _) (isFilling_disc' K) hY.eq
    hY.exists_notMem
  obtain ⟨y₀, hy₀, hpt', hsign', hcirc₂⟩ := exists_single_crossing (K'.isPlanar' _)
    (isFilling_disc' K') hX'.ne hX'.shadow_eq hX'.mem hX'.lt hX'.eq_or_eq hX'.exists_notMem
  obtain ⟨hnone', hcirc₂'⟩ := isEmpty_crossings_of_simple (K'.isPlanar _) (isFilling_disc K') hZ.eq
    hZ.exists_notMem
  have hneg : (K'.tangle' K'.discHole).isPositive y₀ = false := by
    rw [Bool.eq_false_iff, Ne, hsign', not_lt]
    refine le_of_eq_of_le (congrArg₂ Link.planeCross
      (deriv_shadow_toPeriodOne_reorient X.link a i₀ s₀)
      (deriv_shadow_toPeriodOne_reorient X.link a j₀ t₀)) ?_
    unfold Link.planeCross at hpos ⊢
    cases hi : a i₀ <;> cases hj : a j₀ <;>
      simp only [hi, hj, ne_eq, not_true_eq_false] at ha <;> simp <;> linarith
  have hcross : K.cut.crossing ⟨K.discHole, x₀⟩ = K'.cut'.crossing ⟨K'.discHole, y₀⟩ := by
    refine X.frame.toDrawing.crossingPoint_injective ((K.crossingPoint_cut _ _).trans
      (hpt.trans (Eq.trans ?_ (hpt'.symm.trans ((K'.crossingPoint_cut' _ _).symm.trans
        (crossingPoint_flipRecord _))))))
    have e := shadow_toPeriodOne_reorient X.link a i₀ (Knot.Link.flip (a i₀) s₀)
    rw [Knot.Link.flip_flip] at e
    exact e.symm
  -- the values on labelled states
  have hf₀ : IsHomogeneousMap 0 f := by
    have h := hf.isHomogeneous
    rwa [Canon.LinkCobordism.ColumnCut.signShift, signSum_of_single hx₀, signSum_of_isEmpty hnone,
      hsign.2 hpos] at h
  have hf₀' : IsHomogeneousMap 0 f' := by
    have h := hf'.isHomogeneous
    rwa [Canon.LinkCobordism.ColumnCut.signShift, signSum_of_single hy₀, signSum_of_isEmpty hnone',
      hneg] at h
  obtain ⟨ψ₁, m₁, hψ₁, hm₁, hker₁, hrange₁⟩ := SingleEntry.exists_labelMap_of_positive K hx₀
    (hsign.2 hpos) hnone hcirc hcirc' hf₀ (ne_zero_of_isPrimitiveMap hf)
  obtain ⟨ψ₂, m₂, hψ₂, hm₂, hker₂, hrange₂⟩ := SingleEntry.exists_labelMap_of_negative K' hy₀ hneg
    hnone' hcirc₂' hcirc₂ hf₀' (ne_zero_of_isPrimitiveMap hf')
  rw [← hψ₁] at hval
  rw [← hψ₂] at hval'
  refine exists_khMap_eq_smul_flipIso (m := m₁ * m₂) hval hval' (mul_ne_zero hm₁ hm₂)
    (K.cut.crossing ⟨K.discHole, x₀⟩) hker₁ (fun r v => ?_) hker₂ (fun r v hv => ?_) p p' hp x hx
  · obtain ⟨w, hw⟩ := hrange₁ r v
    exact ⟨m₂ • w, by rw [map_zsmul, hw, smul_smul, mul_comm]⟩
  · obtain ⟨w, hw⟩ := hrange₂ r v fun B hB => hv B (hcross ▸ hB)
    exact ⟨m₁ • w, by rw [map_zsmul, hw, smul_smul]⟩

end StatementNotions
