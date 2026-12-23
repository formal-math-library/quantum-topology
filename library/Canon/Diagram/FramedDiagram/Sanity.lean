/-
Tests for diagrams of framed links.
-/
import Canon.Diagram.FramedDiagram
import Canon.Braid.ClosureDiagram
import Canon.Diagram.Linking.Sanity
import Canon.Knot.Standard
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Braid.ClosureBridge
import Canon.Lemmas.Braid.ClosureComponents
import Canon.Lemmas.Diagram.FramedOfPresents
import Canon.Lemmas.Diagram.FramedUnlink
import Canon.Lemmas.Diagram.HopfProjection
import Canon.Lemmas.Diagram.PresentsSelfWrithe
import Canon.Lemmas.Knot.FlatLink
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.PositiveDiagrams

namespace Diagram.FramedDiagramSanity

open scoped Manifold ContDiff
open Diagram

/-- The crossingless code with `k` circles. -/
def circles (k : ℕ) : PD :=
  ⟨0, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
    PD.overOfOdd (fun c => c.elim0), PD.overOfOdd_rot _, k⟩

/-- Example. The crossingless diagram with `k` circles, with any integers written on the circles,
is a diagram of the trivial link with `k` components (`k ≥ 0`, so the empty diagram and the empty
link are included) framed by these integers: for framings `g` of the link there is a matching `e`
of the circles with the components such that the integers `g ∘ e` on the circles work. -/
theorem isFramedDiagramOfSphere_unlink :
    ∀ (k : ℕ) (g : Fin k → ℤ) (o : (circles k).Orientation),
      ∃ e : (circles k).Component ≃ Fin k,
        (circles k).IsFramedDiagramOfSphere o (fun s => g (e s))
          ⟨(Knot.unlink k).toSphere, g⟩ :=
  fun k g o => PD.isFramedDiagramOfSphere_unlink k g o

/-- Example. The round circle with the integer `n` written on it is a diagram of the unknot with
framing `n`, for every integer `n`; in particular for `n = 1` and `n = -1`. -/
theorem isFramedDiagramOfSphere_unknot :
    ∀ (n : ℤ) (o : (circles 1).Orientation),
      (circles 1).IsFramedDiagramOfSphere o (fun _ => n)
        ⟨(Knot.unlink 1).toSphere, fun _ => n⟩ := by
  intro n o
  obtain ⟨e, h⟩ := isFramedDiagramOfSphere_unlink 1 (fun _ => n) o
  exact h

/-- Property. Forgetting the integers, a diagram of a framed link is a diagram of its link. -/
theorem isDiagramOfSphere_of_isFramedDiagramOfSphere :
    ∀ (k : ℕ) (P : PD) (o : P.Orientation) (f : P.Component → ℤ)
      (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k),
      P.IsFramedDiagramOfSphere o f L → P.IsDiagramOfSphere o L.toLink := by
  rintro k P o f L ⟨K, D, comp, par, e, hiso, hproj, hmark, -, -⟩
  exact ⟨K, hiso, D, ⟨comp, par, hmark⟩, K, Knot.Link.IsotopicB.refl K, hproj⟩

/-- Property. The integers on the diagram are exactly the framings of the link: every integer
written on a component is the framing of a component of the link, every framing of the link is
written on some component, and the diagram has as many components as the link. -/
theorem framing_of_isFramedDiagramOfSphere :
    ∀ (k : ℕ) (P : PD) (o : P.Orientation) (f : P.Component → ℤ)
      (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k),
      P.IsFramedDiagramOfSphere o f L →
        Fintype.card P.Component = k ∧ (∀ s, ∃ i, f s = L.framing i) ∧ ∀ i, ∃ s, f s = L.framing i := by
  rintro k P o f L ⟨K, D, comp, par, e, -, -, -, -, hf⟩
  refine ⟨by simpa using Fintype.card_congr e, fun s => ⟨e s, hf s⟩, fun i => ⟨e.symm i, ?_⟩⟩
  rw [hf, Equiv.apply_symm_apply]

/-- Non-example. The round circle with the integer `0` is not a diagram of the unknot with
framing `1`: the integer on the diagram has to be the framing of the link. -/
theorem not_isFramedDiagramOfSphere_unknot :
    ∀ o : (circles 1).Orientation,
      ¬ (circles 1).IsFramedDiagramOfSphere o (fun _ => 0)
        ⟨(Knot.unlink 1).toSphere, fun _ => 1⟩ := by
  rintro o ⟨K, D, comp, par, e, -, -, -, -, hf⟩
  have h := hf (Sum.inr (0 : Fin 1) : (circles 1).Component)
  simp at h

/-- Non-example. Two circles are not a diagram of a knot, whatever the integers: the components
of the diagram have to match the components of the link. -/
theorem not_isFramedDiagramOfSphere_two_circles :
    ∀ (o : (circles 2).Orientation) (f : (circles 2).Component → ℤ)
      (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
      ¬ (circles 2).IsFramedDiagramOfSphere o f L := by
  rintro o f L ⟨K, D, comp, par, e, -, -, -, -, -⟩
  have h1 : (Sum.inr (0 : Fin 2) : (circles 2).Component) = Sum.inr (1 : Fin 2) :=
    e.injective (Subsingleton.elim _ _)
  have h2 : (0 : Fin 2) = 1 := Sum.inr_injective h1
  exact absurd h2 (by decide)

/-- Property. The relation depends on the framed link only through its isotopy class with labels
and directions kept: a framed link with the same framings whose link is isotopic has the same
diagrams. -/
theorem isFramedDiagramOfSphere_of_isotopic :
    ∀ (k : ℕ) (P : PD) (o : P.Orientation) (f : P.Component → ℤ)
      (L L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k),
      L'.toLink.IsotopicB L.toLink → L'.framing = L.framing →
        P.IsFramedDiagramOfSphere o f L → P.IsFramedDiagramOfSphere o f L' := by
  rintro k P o f L L' hiso hfr ⟨K, D, comp, par, e, h1, h2, h3, h4, h5⟩
  exact ⟨K, D, comp, par, e, hiso.trans h1, h2, h3, h4, fun s => by rw [hfr]; exact h5 s⟩

/-! ### Diagrams with crossings -/

/-- Example with crossings. The standard code of the left-handed trefoil has three crossings, all
negative, so writhe `-3`; carrying the integer `p`, it is a diagram of the left-handed trefoil
knot with framing `q` exactly when `p = q`: the integer on the diagram is the framing, whatever
the writhe of the diagram. -/
theorem isFramedDiagramOfSphere_trefoilCode_iff :
    (Example.trefoilCode true).numCrossings = 3 ∧
      (Example.trefoilCode true).writhe (Example.trefoilCodeOrientation true) = -3 ∧
      ∀ p q : ℤ,
        (Example.trefoilCode true).IsFramedDiagramOfSphere (Example.trefoilCodeOrientation true)
            (fun _ => p) ⟨Knot.leftTrefoil.toSphere, fun _ => q⟩ ↔ p = q := by
  refine ⟨rfl, by decide, fun p q => ⟨?_, ?_⟩⟩
  · rintro ⟨K, D, comp, par, e, -, -, -, -, hf⟩
    exact hf ((Example.trefoilCode true).componentOf ((0 : Fin 3), (0 : ZMod 4)))
  · rintro rfl
    exact (PD.isDiagramOf_trefoilCode_leftTrefoil.toSphere).isFramedDiagramOfSphere_knot p

/-- Non-example with crossings. The standard code of the left-handed trefoil, with any integer
on it, is not a diagram of a framed unknot: the code has to draw the link, and the Jones
polynomial of this code is not `1`. -/
theorem not_isFramedDiagramOfSphere_trefoilCode_unknot :
    ∀ (f : (Example.trefoilCode true).Component → ℤ) (g : Fin 1 → ℤ),
      ¬ (Example.trefoilCode true).IsFramedDiagramOfSphere (Example.trefoilCodeOrientation true) f
          ⟨(Knot.unlink 1).toSphere, g⟩ := by
  intro f g h
  have h1 := isDiagramOfSphere_of_isFramedDiagramOfSphere 1 _ _ f _ h
  let o₀ : (circles 1).Orientation :=
    ⟨fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0, fun _ => true⟩
  have h2 : (circles 1).IsDiagramOfSphere o₀ (Knot.unlink 1).toSphere :=
    PD.isDiagramOfSphere_unlink_of_numCrossings_eq_zero (circles 1) o₀ rfl
  have h3 := h1.jones_eq h2 (Knot.Link.IsotopicB.refl _)
  rw [PD.jones_trefoilCode, LinkPoly.jones_of_crossingless_of_loops_eq_one _ _ rfl rfl,
    ← LaurentPolynomial.T_zero] at h3
  have hc := congrArg (fun f : LaurentPolynomial ℤ => f.coeff (-8)) h3
  simp [LaurentPolynomial.T_apply, -LaurentPolynomial.T_zero] at hc

/-- Example with a crossing. The circle drawn with one kink has one crossing, positive, so
writhe `1`; carrying the integer `p`, it is a diagram of the unknot with framing `q` exactly when
`p = q`: with the integer `0` it is a diagram of the unknot with framing `0`, not `1` or `-1`. -/
theorem isFramedDiagramOfSphere_kinkCode_iff :
    (kinkCode 0).numCrossings = 1 ∧ (kinkCode 0).writhe (kinkOrientation 0) = 1 ∧
      ∀ p q : ℤ,
        (kinkCode 0).IsFramedDiagramOfSphere (kinkOrientation 0) (fun _ => p)
            ⟨(Knot.unlink 1).toSphere, fun _ => q⟩ ↔ p = q := by
  refine ⟨rfl, ?_, fun p q => ⟨?_, ?_⟩⟩
  · unfold PD.writhe
    rw [Fin.sum_univ_one]
    exact sign_kinkCode 0
  · rintro ⟨K, D, comp, par, e, -, -, -, -, hf⟩
    exact hf ((kinkCode 0).componentOf ((0 : Fin 1), (0 : ZMod 4)))
  · rintro rfl
    exact (PD.IsDiagramOf.toSphere ⟨kinkedUnlinkDiagram 0, presents_kinkCode 0,
      kinkedUnlinkDiagram_isDiagramOf 0⟩).isFramedDiagramOfSphere_knot p

/-- Example with a crossing and several components. The kinked circle together with `n` round
circles, a code with one crossing, is a diagram of the trivial link with `n + 1` components
framed by any integers `g`, once these integers are written on the matching components of the
code. -/
theorem isFramedDiagramOfSphere_kinkCode_unlink :
    ∀ (n : ℕ) (g : Fin (n + 1) → ℤ),
      (kinkCode n).numCrossings = 1 ∧ (kinkCode n).loops = n ∧
        ∃ e : (kinkCode n).Component ≃ Fin (n + 1),
          (kinkCode n).IsFramedDiagramOfSphere (kinkOrientation n) (fun s => g (e s))
            ⟨(Knot.unlink (n + 1)).toSphere, g⟩ := by
  intro n g
  obtain ⟨f, K, D, comp, par, e, h1, h2, h3, h4, h5⟩ :=
    PD.IsDiagramOfSphere.exists_isFramedDiagramOfSphere
      (L := (⟨(Knot.unlink (n + 1)).toSphere, g⟩ : Knot.IntFramedLink (𝓡 3) _ (n + 1)))
      (PD.IsDiagramOf.toSphere ⟨kinkedUnlinkDiagram n, presents_kinkCode n,
        kinkedUnlinkDiagram_isDiagramOf n⟩)
  exact ⟨rfl, rfl, e, K, D, comp, par, e, h1, h2, h3, h4, fun _ => rfl⟩

/-! ### The matching of the components -/

/-- Property. The linking matrix read off a framed diagram is the linking matrix of the framed
link: under a matching of the components of the code with the components of the link, the
integer on a component is the framing, and the linking number `Diagram.PD.linking` of two
different components of the code is the linking number of the two components of the link. -/
theorem exists_equiv_linkingMatrix_eq_of_isFramedDiagramOfSphere :
    ∀ (k : ℕ) (P : PD) (o : P.Orientation) (f : P.Component → ℤ)
      (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k),
      P.IsFramedDiagramOfSphere o f L →
        ∃ e : P.Component ≃ Fin k, ∀ a b,
          (if a = b then f a else P.linking o a b) =
            L.toLink.linkingMatrix L.framing (e a) (e b) := by
  rintro k P o f L ⟨K, D, comp, par, e, hiso, hproj, hm, he, hf⟩
  refine ⟨e, fun a b => ?_⟩
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl, Knot.Link.linkingMatrix_apply_self, hf]
  have hne : e a ≠ e b := fun hc => hab (e.injective hc)
  rw [if_neg hab, Knot.Link.linkingMatrix_apply_of_ne _ _ hne,
    Knot.Link.sphereLinkingNumber_eq_of_isotopic_toSphere hiso]
  -- a curve without crossings has linking number zero with every other curve
  have hloop : ∀ l t, D (e (P.loopComponent l)) t ∉ D.crossings := by
    intro l t ht
    obtain ⟨d, hd⟩ := hm.exists_comp_eq ht
    exact P.componentOf_ne_loopComponent d l (e.injective ((he d).trans hd))
  have hzero : ∀ i j : Fin k, i ≠ j →
      ((∀ t, D i t ∉ D.crossings) ∨ ∀ t, D j t ∉ D.crossings) → K.linkingNumber i j = 0 := by
    intro i j hij hno
    have h2 := hproj.two_mul_linkingNumber_eq hij
    have hempty : D.crossings ∩ (Set.range (D i) ∩ Set.range (D j)) = ∅ := by
      ext p
      simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hp, ⟨s, rfl⟩, ⟨t, ht⟩⟩
      rcases hno with hno | hno
      · exact hno s hp
      · exact hno t (ht ▸ hp)
    rw [hempty, finsum_mem_empty] at h2
    omega
  rcases P.exists_eq_componentOf_or_loopComponent a with ⟨d, rfl⟩ | ⟨l, rfl⟩
  · rcases P.exists_eq_componentOf_or_loopComponent b with ⟨d', rfl⟩ | ⟨l', rfl⟩
    · rw [he, he] at hne ⊢
      exact PD.LinkingSanity.linking_eq_linkingNumber_of_isMarking hm hproj hne
    · rw [(PD.LinkingSanity.linking_loopComponent P o l' _).2, hzero _ _ hne (Or.inr (hloop l'))]
  · rw [(PD.LinkingSanity.linking_loopComponent P o l _).1, hzero _ _ hne (Or.inl (hloop l))]

/-- The braid word `σ₀ σ₀` on three strands: its closure is the Hopf link together with a third
circle, the closure of the strand that meets no crossing. -/
def hopfSplitWord : List (Fin (3 - 1) × Bool) := [(0, true), (0, true)]

/-- The closure of the braid word `σ₀ σ₀` on three strands, as a code. -/
def hopfSplitCode : PD := Braid.closureDiagram hopfSplitWord

/-- The closure of the braid word `σ₀ σ₀` on three strands, directed down the braid. -/
def hopfSplitOrientation : hopfSplitCode.Orientation := Braid.closureOrientation hopfSplitWord

/-- Non-example. The right integers on the wrong components: the closure of the word `σ₀ σ₀` on
three strands has two crossings, on two circles with linking number `1`, and a third circle
without crossings.  There are a link `L` drawn by this code, framings of `L` and a matching `e`
of the components of the code with the components of `L` such that the code with the integer
`L.framing (e s)` on each component `s` is not a diagram of the framed link `L`, although the
code with other integers is: the integers have to be matched with the framings by the
drawing. -/
theorem exists_not_isFramedDiagramOfSphere_of_equiv :
    hopfSplitCode.numCrossings = 2 ∧ hopfSplitCode.loops = 1 ∧
      hopfSplitCode.linking hopfSplitOrientation
          (hopfSplitCode.componentOf ((0 : Fin 2), (0 : ZMod 4)))
          (hopfSplitCode.componentOf ((0 : Fin 2), (1 : ZMod 4))) = 1 ∧
      ∃ (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
        (f : hopfSplitCode.Component → ℤ) (e : hopfSplitCode.Component ≃ Fin m),
        hopfSplitCode.IsDiagramOfSphere hopfSplitOrientation L.toLink ∧
          (∀ s, f s = L.framing (e s)) ∧
          ¬ hopfSplitCode.IsFramedDiagramOfSphere hopfSplitOrientation f L ∧
          ∃ f' : hopfSplitCode.Component → ℤ,
            hopfSplitCode.IsFramedDiagramOfSphere hopfSplitOrientation f' L := by
  classical
  refine ⟨by decide, by decide, by decide, ?_⟩
  obtain ⟨L₀, hL₀⟩ := Braid.ClosedBraid.exists_isClosedBraid hopfSplitWord
  have hS : hopfSplitCode.IsDiagramOfSphere hopfSplitOrientation L₀.toSphere :=
    hL₀.isDiagramOf.toSphere
  obtain ⟨e₀, he₀⟩ := PD.LinkingSanity.exists_equiv_linking_eq_sphereLinkingNumber hS
  have hloops : 0 < hopfSplitCode.loops := by decide
  have hab : hopfSplitCode.componentOf ((0 : Fin 2), (0 : ZMod 4)) ≠
      hopfSplitCode.componentOf ((0 : Fin 2), (1 : ZMod 4)) := by decide
  have hlk : hopfSplitCode.linking hopfSplitOrientation
      (hopfSplitCode.componentOf ((0 : Fin 2), (0 : ZMod 4)))
      (hopfSplitCode.componentOf ((0 : Fin 2), (1 : ZMod 4))) = 1 := by decide
  have has : hopfSplitCode.componentOf ((0 : Fin 2), (0 : ZMod 4)) ≠
      hopfSplitCode.loopComponent ⟨0, hloops⟩ := hopfSplitCode.componentOf_ne_loopComponent _ _
  -- framing `0` on the component drawn by the circle without crossings, `1` on the others;
  -- the matching exchanges the circle without crossings and a linked circle
  refine ⟨_, ⟨L₀.toSphere, fun i => if i = e₀ (hopfSplitCode.loopComponent ⟨0, hloops⟩) then 0
      else 1⟩,
    fun s => if (e₀.trans (Equiv.swap (e₀ (hopfSplitCode.loopComponent ⟨0, hloops⟩))
        (e₀ (hopfSplitCode.componentOf ((0 : Fin 2), (0 : ZMod 4)))))) s =
          e₀ (hopfSplitCode.loopComponent ⟨0, hloops⟩) then 0 else 1,
    e₀.trans (Equiv.swap (e₀ (hopfSplitCode.loopComponent ⟨0, hloops⟩))
      (e₀ (hopfSplitCode.componentOf ((0 : Fin 2), (0 : ZMod 4))))), hS, fun _ => rfl, ?_,
    hS.exists_isFramedDiagramOfSphere⟩
  rintro ⟨K, D, comp, par, e₁, hiso, hproj, hm, he₁, hf⟩
  -- the integer on the linked circle through the dart `(0, 0)` is `0`, so this circle draws
  -- the component with framing `0`
  have h1 : comp ((0 : Fin 2), (0 : ZMod 4)) = e₀ (hopfSplitCode.loopComponent ⟨0, hloops⟩) := by
    have h := hf (hopfSplitCode.componentOf ((0 : Fin 2), (0 : ZMod 4)))
    rw [he₁] at h
    simp only [Equiv.trans_apply, Equiv.swap_apply_right, if_true] at h
    by_contra hc
    rw [if_neg hc] at h
    exact absurd h (by decide)
  -- but the two circles through the crossing `0` are linked in the drawing
  have hne : comp ((0 : Fin 2), (0 : ZMod 4)) ≠ comp ((0 : Fin 2), (1 : ZMod 4)) := by
    rw [← he₁, ← he₁]
    exact fun hc => hab (e₁.injective hc)
  have key := PD.LinkingSanity.linking_eq_linkingNumber_of_isMarking hm hproj hne
  rw [hlk, ← Knot.Link.sphereLinkingNumber_eq_of_isotopic_toSphere hiso, h1] at key
  -- and the component of the circle without crossings is linked with no other
  have hb : e₀.symm (comp ((0 : Fin 2), (1 : ZMod 4))) ≠
      hopfSplitCode.loopComponent ⟨0, hloops⟩ := by
    intro hc
    apply hne
    rw [h1, ← hc, Equiv.apply_symm_apply]
  have h0 := he₀ _ _ (Ne.symm hb)
  rw [(PD.LinkingSanity.linking_loopComponent hopfSplitCode hopfSplitOrientation _ _).1,
    Equiv.apply_symm_apply] at h0
  rw [← h0] at key
  exact absurd key (by decide)

/-! ### The diagrams of the source: the framing field parallel to the plane -/

/-- The notion of the source back.  Let `K` be a framed link in `ℝ³` in the sense of a link with
a normal vector field, let the field be parallel to the plane of the diagram and perpendicular to
the link, and let the code `(P, o)` be placed on the vertical projection `D` of `K`.  The field
gives each component `i` an integer `n i`: for every small `ε > 0` the component and its push-off
by `ε` along the field form a link with linking number `n i`.  Then the diagram alone gives these
integers: under a matching `e` of the components of the code with the components of the link,
`n` of a component is its writhe `P.linking o s s` in the code.  And the code with the writhes of
its components written on them is a diagram of the link framed by the integers `n`. -/
theorem isFramedDiagramOfSphere_of_horizontal_framing :
    ∀ (k : ℕ) (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k) (D : PlaneDiagram k) (P : PD)
      (o : P.Orientation) (comp : P.Dart → Fin k) (par : P.Dart → ℝ),
      D.IsProjectionOf K.toLink → P.IsMarking o D comp par →
      (∀ i t, K.framing i t 2 = 0 ∧ inner ℝ (K.framing i t) (deriv (K.toFun i) t) = 0) →
      ∃ (n : Fin k → ℤ) (e : P.Component ≃ Fin k) (ε₀ : ℝ), 0 < ε₀ ∧
        (∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ i, ∃ Q : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2,
          Q 0 = K.toFun i ∧ Q 1 = K.pushoff i ε ∧ Q.linkingNumber 0 1 = n i) ∧
        (∀ s, P.linking o s s = n (e s)) ∧
        P.IsFramedDiagramOfSphere o (fun s => P.linking o s s) ⟨K.toLink.toSphere, n⟩ := by
  intro k K D P o comp par hD hm hK
  obtain ⟨ε₀, hε₀, hQ⟩ := hD.exists_pos_linkingNumber_pushoff_eq hK
  obtain ⟨e, he⟩ := hm.exists_componentEquiv
  have hn : ∀ s, P.linking o s s = ∑ᶠ p ∈ D.overCrossings (e s) (e s), D.localWrithe p := by
    intro s
    rcases P.exists_eq_componentOf_or_loopComponent s with ⟨d, rfl⟩ | ⟨l, rfl⟩
    · rw [he d]
      exact hm.linking_self_eq_finsum d
    · -- a curve without crossings has no self-crossings
      have hempty : D.overCrossings (e (P.loopComponent l)) (e (P.loopComponent l)) = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun p hp => ?_
        have hcr := D.overCrossings_subset _ _ hp
        obtain ⟨s, t, rfl, -, -, -⟩ := hp
        obtain ⟨d, hd⟩ := hm.exists_comp_eq hcr
        exact P.componentOf_ne_loopComponent d l (e.injective ((he d).trans hd))
      rw [hempty, finsum_mem_empty, (PD.LinkingSanity.linking_loopComponent P o l _).1]
  exact ⟨fun i => ∑ᶠ p ∈ D.overCrossings i i, D.localWrithe p, e, ε₀, hε₀, hQ, hn,
    K.toLink, D, comp, par, e, Knot.Link.IsotopicB.refl _, hD, hm, he, hn⟩

/-! ### Framed links with the data of the examples of the source -/

/-- Property. A diagram of a link in the 3-sphere, with any integers written on its components,
is a diagram of that link with a framing: the framing of a component of the link is the integer
written on the component of the code that draws it. -/
theorem exists_framing_isFramedDiagramOfSphere :
    ∀ (k : ℕ) (P : PD) (o : P.Orientation) (f : P.Component → ℤ)
      (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k),
      P.IsDiagramOfSphere o K → ∃ g : Fin k → ℤ, P.IsFramedDiagramOfSphere o f ⟨K, g⟩ := by
  rintro k P o f K ⟨K₀, hK, D, ⟨comp, par, hm⟩, K', hK', hproj⟩
  obtain ⟨e, he⟩ := hm.exists_componentEquiv
  exact ⟨fun i => f (e.symm i), K', D, comp, par, e, hK.trans hK'.toSphere, hproj, hm, he,
    fun s => by simp⟩

/-- The braid word `σ₀ σ₀` on two strands.  Its closure consists of two circles that cross
twice, both crossings positive: a diagram of the Hopf link, directed so that the linking number
is `1`. -/
def hopfWord : List (Fin (2 - 1) × Bool) := [(0, true), (0, true)]

/-- The closure of the braid word `σ₀ σ₀` on two strands, as a code: two circles that cross
twice. -/
def hopfClosureCode : PD := Braid.closureDiagram hopfWord

/-- The closure of the braid word `σ₀ σ₀` on two strands, directed down the braid. -/
def hopfClosureOrientation : hopfClosureCode.Orientation := Braid.closureOrientation hopfWord

/-- The two circles of the closure of `σ₀ σ₀`: the closures of the strand that starts on the
left and of the strand that starts on the right. -/
def hopfCircle (i : Fin 2) : hopfClosureCode.Component :=
  hopfClosureCode.componentOf ((0 : Fin 2), if i = 0 then (2 : ZMod 4) else 1)

set_option maxRecDepth 100000 in
/-- The code `hopfClosureCode`, directed by `hopfClosureOrientation`, is the closure of the word
`σ₀ σ₀` on two strands, directed down the braid.  It has two crossings, both positive, and its
components are the two circles `hopfCircle 0` and `hopfCircle 1`. -/
theorem hopfClosureCode_crossings :
    hopfWord = [(0, true), (0, true)] ∧ hopfClosureCode = Braid.closureDiagram hopfWord ∧
      hopfClosureOrientation = Braid.closureOrientation hopfWord ∧
      hopfClosureCode.numCrossings = 2 ∧ Function.Bijective hopfCircle ∧
      ∀ c, hopfClosureCode.sign hopfClosureOrientation c = 1 :=
  ⟨rfl, rfl, rfl, by decide⟩

set_option maxRecDepth 100000 in
/-- Example (a framed Hopf link with the framings `0` and `n`, the framed link of the exercise of
the source on two 2-handles).  For every integer `n` the closure of `σ₀ σ₀` on two strands, with
`0` written on its first circle and `n` on the second, is a diagram of a closed braid of this
word with a framing. -/
theorem isFramedDiagramOfSphere_hopfClosure :
    ∀ n : ℤ, ∃ (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2)
      (g : Fin 2 → ℤ), Braid.IsClosedBraid hopfWord K ∧
        hopfClosureCode.IsFramedDiagramOfSphere hopfClosureOrientation
          (fun s => if s = hopfCircle 0 then 0 else n) ⟨K.toSphere, g⟩ := by
  intro n
  obtain ⟨K, hK⟩ := Braid.ClosedBraid.exists_isClosedBraid_of_card hopfWord (k := 2) (by decide)
  obtain ⟨g, hg⟩ := exists_framing_isFramedDiagramOfSphere 2 hopfClosureCode
    hopfClosureOrientation (fun s => if s = hopfCircle 0 then 0 else n) K.toSphere
    hK.isDiagramOf.toSphere
  exact ⟨K, g, hK, hg⟩

set_option maxRecDepth 100000 in
/-- Value (the linking matrix of a framed Hopf link with the framings `0` and `n`).  Every
framed link drawn by the closure of `σ₀ σ₀` with the integers `0` and `n` on its two circles has
the linking matrix `[0 1; 1 n]`, its components taken in the order of the circles. -/
theorem linkingMatrix_of_isFramedDiagramOfSphere_hopfClosure :
    ∀ (n : ℤ) (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2),
      hopfClosureCode.IsFramedDiagramOfSphere hopfClosureOrientation
          (fun s => if s = hopfCircle 0 then 0 else n) L →
        ∃ e : Fin 2 ≃ Fin 2,
          (L.toLink.linkingMatrix L.framing).submatrix e e = !![0, 1; 1, n] := by
  intro n L hL
  have hbij : Function.Bijective hopfCircle := hopfClosureCode_crossings.2.2.2.2.1
  obtain ⟨e, he⟩ := exists_equiv_linkingMatrix_eq_of_isFramedDiagramOfSphere 2 _ _ _ L hL
  have h01 : hopfCircle 0 ≠ hopfCircle 1 := by decide
  have h00 := he (hopfCircle 0) (hopfCircle 0)
  have h11 := he (hopfCircle 1) (hopfCircle 1)
  have hl01 := he (hopfCircle 0) (hopfCircle 1)
  have hl10 := he (hopfCircle 1) (hopfCircle 0)
  rw [if_pos rfl, if_pos rfl] at h00
  rw [if_pos rfl, if_neg h01.symm] at h11
  rw [if_neg h01, show hopfClosureCode.linking hopfClosureOrientation (hopfCircle 0)
    (hopfCircle 1) = 1 by decide] at hl01
  rw [if_neg h01.symm, show hopfClosureCode.linking hopfClosureOrientation (hopfCircle 1)
    (hopfCircle 0) = 1 by decide] at hl10
  refine ⟨(Equiv.ofBijective hopfCircle hbij).trans e, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · simpa using h00.symm
  · simpa using hl01.symm
  · simpa using hl10.symm
  · simpa using h11.symm

/-- Example and value (the standard Hopf link with the framings `0` and `n`).  The two-crossing
code of the Hopf link `Knot.hopfLink`, whose circles are directed so that both crossings are
negative, is a diagram of this link framed by `0` and `n`, once `0` and `n` are written on the
circles that draw the components `0` and `1`.  The linking matrix of this framed link is
`[0 -1; -1 n]`: it is the matrix `[0 1; 1 n]` of the closure of `σ₀ σ₀` with one circle turned
round. -/
theorem isFramedDiagramOfSphere_hopfLink :
    ∀ n : ℤ, ∃ e : Example.hopfCode.Component ≃ Fin 2,
      Example.hopfCode.IsFramedDiagramOfSphere Example.hopfCodeOrientation
          (fun s => ![0, n] (e s)) ⟨Knot.hopfLink.toSphere, ![0, n]⟩ ∧
        Knot.hopfLink.toSphere.linkingMatrix ![0, n] = !![0, -1; -1, n] := by
  intro n
  obtain ⟨f, K, D, comp, par, e, h1, h2, h3, h4, h5⟩ :=
    PD.IsDiagramOfSphere.exists_isFramedDiagramOfSphere
      (L := (⟨Knot.hopfLink.toSphere, ![0, n]⟩ : Knot.IntFramedLink (𝓡 3) _ 2))
      (PD.IsDiagramOf.toSphere PD.isDiagramOf_hopfCode_hopfLink)
  refine ⟨e, ⟨K, D, comp, par, e, h1, h2, h3, h4, fun _ => rfl⟩, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · simp
  · simp [Knot.Link.linkingMatrix_apply_of_ne, Knot.Link.linkingNumber_hopfLink]
  · simp [Knot.Link.linkingMatrix_apply_of_ne, Knot.Link.linkingNumber_hopfLink]
  · simp

/-- The braid word `σ₀⁴ σ₁² σ₁⁻²` on three strands.  Its closure has the crossings that the
source describes in its example of a link with three components `K₁`, `K₂`, `K₃`: four crossings
between `K₁` and `K₂`, all positive; an unknotted circle `K₃` that meets `K₁` in crossings whose
signs cancel; no crossing between `K₂` and `K₃`. -/
def threeCircleWord : List (Fin (3 - 1) × Bool) :=
  [(0, true), (0, true), (0, true), (0, true), (1, true), (1, true), (1, false), (1, false)]

/-- The closure of the braid word `σ₀⁴ σ₁² σ₁⁻²` on three strands, as a code with eight
crossings on three circles. -/
def threeCircleCode : PD := Braid.closureDiagram threeCircleWord

/-- The closure of the braid word `σ₀⁴ σ₁² σ₁⁻²` on three strands, directed down the braid. -/
def threeCircleOrientation : threeCircleCode.Orientation :=
  Braid.closureOrientation threeCircleWord

/-- The three circles of the closure of `σ₀⁴ σ₁² σ₁⁻²`, in the order `K₁`, `K₂`, `K₃`: the
closures of the middle strand, of the strand on the left and of the strand on the right. -/
def threeCircle (i : Fin 3) : threeCircleCode.Component :=
  threeCircleCode.componentOf
    (if i = 0 then ((0 : Fin 8), (1 : ZMod 4)) else if i = 1 then ((0 : Fin 8), (2 : ZMod 4))
      else ((4 : Fin 8), (1 : ZMod 4)))

/-- The code `threeCircleCode`, directed by `threeCircleOrientation`, is the closure of the word
`σ₀⁴ σ₁² σ₁⁻²` on three strands, directed down the braid. -/
theorem threeCircleCode_eq :
    threeCircleWord = [(0, true), (0, true), (0, true), (0, true), (1, true), (1, true),
        (1, false), (1, false)] ∧
      threeCircleCode = Braid.closureDiagram threeCircleWord ∧
      threeCircleOrientation = Braid.closureOrientation threeCircleWord :=
  ⟨rfl, rfl, rfl⟩

set_option maxRecDepth 100000 in
/-- The closure of `σ₀⁴ σ₁² σ₁⁻²` on three strands has eight crossings on three circles `K₁`,
`K₂`, `K₃`: four crossings between `K₁` and `K₂`, all positive, four between `K₁` and `K₃`, two
positive and two negative, and none between `K₂` and `K₃`. -/
theorem threeCircleCode_crossings :
    threeCircleCode.numCrossings = 8 ∧ Function.Bijective threeCircle ∧
      ∀ c : threeCircleCode.Crossing,
        (c.val < 4 → s(threeCircleCode.overComponent c, threeCircleCode.underComponent c) =
            s(threeCircle 0, threeCircle 1) ∧ threeCircleCode.sign threeCircleOrientation c = 1) ∧
          (4 ≤ c.val → s(threeCircleCode.overComponent c, threeCircleCode.underComponent c) =
            s(threeCircle 0, threeCircle 2) ∧
            threeCircleCode.sign threeCircleOrientation c = if c.val < 6 then 1 else -1) := by
  decide

set_option maxRecDepth 100000 in
/-- Values (the linking numbers that the source computes for a link with these crossings).
Whatever integers are written on the circles of the closure of `σ₀⁴ σ₁² σ₁⁻²`, a framed link
that this code draws has, its components taken in the order of the circles `K₁`, `K₂`, `K₃`, the
linking numbers `lk(K₁, K₂) = 2`, `lk(K₁, K₃) = 0` and `lk(K₂, K₃) = 0`, and its framings are
the integers on the circles. -/
theorem sphereLinkingNumber_of_isFramedDiagramOfSphere_threeCircleCode :
    ∀ (f : threeCircleCode.Component → ℤ)
      (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3),
      threeCircleCode.IsFramedDiagramOfSphere threeCircleOrientation f L →
        ∃ e : Fin 3 ≃ Fin 3, L.toLink.sphereLinkingNumber (e 0) (e 1) = 2 ∧
          L.toLink.sphereLinkingNumber (e 0) (e 2) = 0 ∧
          L.toLink.sphereLinkingNumber (e 1) (e 2) = 0 ∧
          ∀ i, L.framing (e i) = f (threeCircle i) := by
  intro f L hL
  have hbij : Function.Bijective threeCircle := threeCircleCode_crossings.2.1
  obtain ⟨e, he⟩ := exists_equiv_linkingMatrix_eq_of_isFramedDiagramOfSphere 3 _ _ _ L hL
  have h01 : threeCircle 0 ≠ threeCircle 1 := by decide
  have h02 : threeCircle 0 ≠ threeCircle 2 := by decide
  have h12 : threeCircle 1 ≠ threeCircle 2 := by decide
  have hl01 := he (threeCircle 0) (threeCircle 1)
  have hl02 := he (threeCircle 0) (threeCircle 2)
  have hl12 := he (threeCircle 1) (threeCircle 2)
  rw [if_neg h01, Knot.Link.linkingMatrix_apply_of_ne _ _ fun hc => h01 (e.injective hc),
    show threeCircleCode.linking threeCircleOrientation (threeCircle 0) (threeCircle 1) = 2 by
      decide] at hl01
  rw [if_neg h02, Knot.Link.linkingMatrix_apply_of_ne _ _ fun hc => h02 (e.injective hc),
    show threeCircleCode.linking threeCircleOrientation (threeCircle 0) (threeCircle 2) = 0 by
      decide] at hl02
  rw [if_neg h12, Knot.Link.linkingMatrix_apply_of_ne _ _ fun hc => h12 (e.injective hc),
    show threeCircleCode.linking threeCircleOrientation (threeCircle 1) (threeCircle 2) = 0 by
      decide] at hl12
  refine ⟨(Equiv.ofBijective threeCircle hbij).trans e, hl01.symm, hl02.symm, hl12.symm,
    fun i => ?_⟩
  have h := he (threeCircle i) (threeCircle i)
  rw [if_pos rfl, Knot.Link.linkingMatrix_apply_self] at h
  exact h.symm

set_option maxRecDepth 100000 in
/-- Example (a framed link with three components and the framings `6`, `0`, `-1` of the example
of the source).  The closure of `σ₀⁴ σ₁² σ₁⁻²` on three strands, with the integers `6`, `0`, `-1`
written on its circles `K₁`, `K₂`, `K₃`, is a diagram of a closed braid of this word with a
framing.  No circle crosses itself, so the writhes of the three circles in the code are `0`: the
integers on a diagram are not read off its crossings. -/
theorem isFramedDiagramOfSphere_threeCircleCode :
    (∃ (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 3)
        (g : Fin 3 → ℤ), Braid.IsClosedBraid threeCircleWord K ∧
        threeCircleCode.IsFramedDiagramOfSphere threeCircleOrientation
          (fun s => if s = threeCircle 0 then 6 else if s = threeCircle 1 then 0 else -1)
          ⟨K.toSphere, g⟩) ∧
      ∀ i, threeCircleCode.linking threeCircleOrientation (threeCircle i) (threeCircle i) = 0 := by
  refine ⟨?_, by decide⟩
  obtain ⟨K, hK⟩ :=
    Braid.ClosedBraid.exists_isClosedBraid_of_card threeCircleWord (k := 3) (by decide)
  obtain ⟨g, hg⟩ := exists_framing_isFramedDiagramOfSphere 3 threeCircleCode
    threeCircleOrientation
    (fun s => if s = threeCircle 0 then 6 else if s = threeCircle 1 then 0 else -1) K.toSphere
    hK.isDiagramOf.toSphere
  exact ⟨K, g, hK, hg⟩

/-- Value (the linking matrix that the source computes for these linking numbers and framings).
Every framed link drawn by the closure of `σ₀⁴ σ₁² σ₁⁻²` with the integers `6`, `0`, `-1` on its
circles has, its components taken in the order of the circles, the linking matrix with the rows
`(6, 2, 0)`, `(2, 0, 0)`, `(0, 0, -1)`. -/
theorem linkingMatrix_of_isFramedDiagramOfSphere_threeCircleCode :
    ∀ L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3,
      threeCircleCode.IsFramedDiagramOfSphere threeCircleOrientation
          (fun s => if s = threeCircle 0 then 6 else if s = threeCircle 1 then 0 else -1) L →
        ∃ e : Fin 3 ≃ Fin 3, (L.toLink.linkingMatrix L.framing).submatrix e e =
          !![6, 2, 0; 2, 0, 0; 0, 0, -1] := by
  intro L hL
  obtain ⟨e, h01, h02, h12, hf⟩ :=
    sphereLinkingNumber_of_isFramedDiagramOfSphere_threeCircleCode _ L hL
  have hne : ∀ i j : Fin 3, i ≠ j → e i ≠ e j := fun i j hij hc => hij (e.injective hc)
  have hsymm : ∀ i j : Fin 3, L.toLink.sphereLinkingNumber (e i) (e j) =
      L.toLink.sphereLinkingNumber (e j) (e i) := fun i j =>
    Knot.Link.sphereLinkingNumber_symm _ _ _
  have hd10 : threeCircle 1 ≠ threeCircle 0 := by decide
  have hd20 : threeCircle 2 ≠ threeCircle 0 := by decide
  have hd21 : threeCircle 2 ≠ threeCircle 1 := by decide
  refine ⟨e, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · simpa using hf 0
  · simpa [Knot.Link.linkingMatrix_apply_of_ne _ _ (hne 0 1 (by decide))] using h01
  · simpa [Knot.Link.linkingMatrix_apply_of_ne _ _ (hne 0 2 (by decide))] using h02
  · simpa [Knot.Link.linkingMatrix_apply_of_ne _ _ (hne 1 0 (by decide)), hsymm 1 0] using h01
  · simpa [hd10] using hf 1
  · simpa [Knot.Link.linkingMatrix_apply_of_ne _ _ (hne 1 2 (by decide))] using h12
  · simpa [Knot.Link.linkingMatrix_apply_of_ne _ _ (hne 2 0 (by decide)), hsymm 2 0] using h02
  · simpa [Knot.Link.linkingMatrix_apply_of_ne _ _ (hne 2 1 (by decide)), hsymm 2 1] using h12
  · simpa [hd20, hd21] using hf 2

end Diagram.FramedDiagramSanity
