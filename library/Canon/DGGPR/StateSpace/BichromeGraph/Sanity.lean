import Canon.DGGPR.StateSpace.BichromeGraph
import Canon.DGGPR.StateSpace.BichromeGraph.Witnesses.Tadpole
import Canon.Lemmas.CGP.SpherePresentation
import Canon.Lemmas.DGGPR.Bichrome.Barbell
import Canon.Lemmas.DGGPR.Bichrome.Deformed
import Canon.Lemmas.DGGPR.Bichrome.RedLinks
import Canon.Lemmas.Lyubashenko.LabelledLine
import Canon.Lemmas.Pivotal.RigidDuals
import Canon.Lemmas.RibbonGraph.Deformation
import Canon.Lemmas.RibbonGraph.RoundAnnulus
import Canon.Lyubashenko.RenormalizedInvariant.Sanity

/-!
# Tests for bichrome graphs

* The end: the dual of the coend with `DGGPR.endLeg` has the universal property of the end of
  `X ⊗ Xᘁ`.
* Bichrome graphs: the barbell, two red arcs closed by bichrome coupons and joined by a blue edge,
  is one for the structure morphisms and for no others; a circle is one if it is red or blue;
  boundary vertices are blue; a coupon with a red edge has two of them on one base, one directed to
  the coupon and one away from it.
* Red cycles and labels: the barbell has two cycles, an arc with its coupon each, and its labelled
  graphs have the structure morphisms at the labels of the two cycles.
* Values: those of a blue graph are those of Lyubashenko's invariant, which may be nonzero when the
  Reshetikhin–Turaev scalar is zero; a value with red links is one of Lyubashenko's cuts along them;
  through a bichrome coupon a red cycle brings the integral to its blue edge; a split red circle of
  framing `±1` multiplies by `Δ±`, a blue graph beside the cut edge by its scalar; deformable graphs
  have the same values.
* Values in closed manifolds: in the 3-sphere the value in space is divided by `D`; a red knot of
  framing `f` gives `D⁻² δ^(-sign f)`; surgery along a split red circle of framing `±1` changes
  nothing; the cut edge is a blue edge of the graph; `Δ₊`, `Δ₋`, `D` and `δ` are nonzero.
* Numbers: lines over `ℚ`, where `n` red cycles give `2 ^ n`, and `δ = i` for lines graded by
  `ℤ/3`.
-/

noncomputable section

open CategoryTheory MonoidalCategory RibbonGraphB Set
open scoped ContDiff Topology

universe w v' u' v u

namespace DGGPR.BichromeTest

open BichromeColour

section End

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}

/-- The structure morphisms of the end are the mates of those of the coend. -/
theorem endLeg_evaluation (X : C) :
    endLeg i X ▷ (X ⊗ (ᘁX : C)) ≫ ε_ (X ⊗ (ᘁX : C)) (X ⊗ (Xᘁ : C)) =
      (Fᘁ : C) ◁ i X ≫ ε_ F (Fᘁ : C) := by
  have h := Pivotal.RigidDuals.rightDualIso_hom_whiskerRight_evaluation (X := X ⊗ (ᘁX : C))
    HasRightDual.exact (ExactPairing.tensor (X₁ := X) (X₂ := (ᘁX : C)) (Y₁ := Xᘁ) (Y₂ := X))
  rw [endLeg, comp_whiskerRight, Category.assoc, rightDualTensorIso, h,
    rightAdjointMate_comp_evaluation]

theorem whiskerLeft_mate_evaluation {A B : C} (f : A ⟶ B) :
    (B ◁ (fᘁ : (Bᘁ : C) ⟶ Aᘁ)) ▷ (A ⊗ (ᘁB : C)) ≫ ε_ (A ⊗ (ᘁB : C)) (B ⊗ (Aᘁ : C)) =
      (B ⊗ (Bᘁ : C)) ◁ (f ▷ (ᘁB : C)) ≫ ε_ (B ⊗ (ᘁB : C)) (B ⊗ (Bᘁ : C)) := by
  rw [ExactPairing.tensor_evaluation, ExactPairing.tensor_evaluation]
  calc _ = 𝟙 _ ⊗≫ B ◁ ((fᘁ ▷ A ≫ ε_ A (Aᘁ : C)) ▷ (ᘁB : C)) ⊗≫ ε_ (ᘁB : C) B := by monoidal
    _ = _ := by rw [rightAdjointMate_comp_evaluation]; monoidal

theorem whiskerRight_mate_evaluation {A B : C} (f : A ⟶ B) :
    (f ▷ (Aᘁ : C)) ▷ (A ⊗ (ᘁB : C)) ≫ ε_ (A ⊗ (ᘁB : C)) (B ⊗ (Aᘁ : C)) =
      (A ⊗ (Aᘁ : C)) ◁ (A ◁ (ᘁf)) ≫ ε_ (A ⊗ (ᘁA : C)) (A ⊗ (Aᘁ : C)) := by
  rw [ExactPairing.tensor_evaluation, ExactPairing.tensor_evaluation]
  calc _ = 𝟙 _ ⊗≫ (f ▷ (((Aᘁ : C) ⊗ A) ⊗ (ᘁB : C)) ≫ B ◁ (ε_ A (Aᘁ : C) ▷ (ᘁB : C))) ⊗≫
        ε_ (ᘁB : C) B := by monoidal
    _ = 𝟙 _ ⊗≫ A ◁ (ε_ A (Aᘁ : C) ▷ (ᘁB : C)) ⊗≫ (f ▷ (ᘁB : C) ≫ ε_ (ᘁB : C) B) := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ (ε_ A (Aᘁ : C) ▷ (ᘁB : C) ≫ 𝟙_ C ◁ (ᘁf)) ⊗≫ ε_ (ᘁA : C) A := by
      rw [← leftAdjointMate_comp_evaluation]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- The family is dinatural. -/
theorem endLeg_dinatural (hi : TensorCat.IsDualCoend (𝟭 C) F i) {A B : C} (f : A ⟶ B) :
    endLeg i A ≫ f ▷ (Aᘁ : C) = endLeg i B ≫ B ◁ (fᘁ) := by
  refine Pivotal.RigidDuals.eq_of_whiskerRight_comp_evaluation_eq (B := A ⊗ (ᘁB : C)) ?_
  rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
    whiskerRight_mate_evaluation, whiskerLeft_mate_evaluation, ← whisker_exchange_assoc,
    ← whisker_exchange_assoc, endLeg_evaluation, endLeg_evaluation,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
  exact congrArg (fun g => (Fᘁ : C) ◁ g ≫ ε_ F (Fᘁ : C)) (hi.1 f).symm

/-- **The end**: the dual of the coend `F` with the structure morphisms `endLeg i X` is the end of
`X ⊗ Xᘁ`. -/
theorem endLeg_universal (hi : TensorCat.IsDualCoend (𝟭 C) F i) {Z : C}
    (j : ∀ X : C, Z ⟶ X ⊗ (Xᘁ : C))
    (hj : ∀ ⦃A B : C⦄ (f : A ⟶ B), j A ≫ f ▷ (Aᘁ : C) = j B ≫ B ◁ (fᘁ)) :
    ∃! u : Z ⟶ (Fᘁ : C), ∀ X, u ≫ endLeg i X = j X := by
  let g : ∀ X : C, Z ⊗ (X ⊗ (ᘁX : C)) ⟶ 𝟙_ C := fun X =>
    j X ▷ (X ⊗ (ᘁX : C)) ≫ ε_ (X ⊗ (ᘁX : C)) (X ⊗ (Xᘁ : C))
  have hg : ∀ ⦃A B : C⦄ (f : A ⟶ B), Z ◁ (f ▷ (ᘁB : C)) ≫ g B = Z ◁ (A ◁ (ᘁf)) ≫ g A := by
    intro A B f
    simp only [g]
    rw [whisker_exchange_assoc, whisker_exchange_assoc, ← whiskerRight_mate_evaluation,
      ← whiskerLeft_mate_evaluation, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, hj]
  let E := fun Y : C => tensorLeftHomEquiv Y (ᘁZ : C) Z (𝟙_ C)
  have hE : ∀ {Y Y' : C} (p : Y ⟶ Y') (q : Z ⊗ Y' ⟶ 𝟙_ C), E Y (Z ◁ p ≫ q) = p ≫ E Y' q := by
    intro Y Y' p q
    apply (E Y).symm.injective
    simp only [E, Equiv.symm_apply_apply, tensorLeftHomEquiv_symm_naturality]
  obtain ⟨h, hh, huniq⟩ := hi.2 (fun X => E _ (g X)) fun A B f =>
    (hE _ _).symm.trans ((congrArg (E _) (hg f)).trans (hE _ _))
  have key : ∀ (u : Z ⟶ (Fᘁ : C)) (X : C), u ≫ endLeg i X = j X ↔
      i X ≫ E F (u ▷ F ≫ ε_ F (Fᘁ : C)) = E _ (g X) := by
    intro u X
    rw [← hE, (E _).injective.eq_iff, whisker_exchange_assoc, ← endLeg_evaluation,
      ← comp_whiskerRight_assoc]
    exact ⟨fun e => e ▸ rfl, fun e => Pivotal.RigidDuals.eq_of_whiskerRight_comp_evaluation_eq e⟩
  let u : Z ⟶ (Fᘁ : C) := tensorRightHomEquiv Z F (Fᘁ : C) (𝟙_ C) ((E F).symm h) ≫ (λ_ _).hom
  have hu : u ▷ F ≫ ε_ F (Fᘁ : C) = (E F).symm h :=
    (tensorRightHomEquiv Z F (Fᘁ : C) (𝟙_ C)).injective <| by
      rw [tensorRightHomEquiv_whiskerRight_comp_evaluation]
      simp [u]
  refine ⟨u, fun X => (key u X).2 (by rw [hu, Equiv.apply_symm_apply]; exact hh X),
    fun u' hu' => ?_⟩
  refine Pivotal.RigidDuals.eq_of_whiskerRight_comp_evaluation_eq (B := F) ?_
  rw [hu, Equiv.eq_symm_apply]
  exact huniq _ fun X => (key u' X).1 (hu' X)

end End

section Colours

variable {C : Type u} [Category.{v} C]

/-- Red edges are not blue, and blue edges have one label. -/
theorem red_notMem_range_blue [Nontrivial C] : red C ∉ range (blue : C → BichromeColour C) ∧
    Function.Injective (blue : C → BichromeColour C) :=
  ⟨fun ⟨V, h⟩ => red_ne_blue V h.symm, blue_injective⟩

end Colours

section Legs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {A B : Boundary (BichromeColour C)} {D : Diagram A B}

/-- **Boundary vertices** are blue. -/
theorem exists_eq_blue_of_mem_pts (h : IsBichrome i D) (top : Bool) {a}
    (ha : a ∈ (if top then B else A).pts) : ∃ V, a.2.2.1 = blue V := by
  obtain ⟨b, hb, e⟩ := D.boundary_covered top a ha
  obtain ⟨top', a', ha', hc, -, h', -⟩ := D.free_end b hb
  have e' := e.symm.trans h'
  simp only [Prod.mk.injEq] at e'
  obtain ⟨e₁, e₂, e₃⟩ := e'
  obtain rfl : top = top' := by
    cases top <;> cases top' <;> simp_all [level]
  obtain rfl := Boundary.position_injective _ a ha a' ha' (Prod.ext e₁ e₂)
  exact hc ▸ h.boundary b hb

/-- **Smoothing**: red edges end at coupons in pairs, on one base, one directed up and one down, and
the other edge of such a coupon is blue. -/
theorem exists_eq_pair_of_mem_legs [Nontrivial C] (h : IsBichrome i D)
    {c : Fin D.graph.coupons} {top : Bool} {b : Fin D.graph.ribbons × Bool}
    (hb : b ∈ D.graph.legs c top)
    (hr : D.colouring.ribbon b.1 = red C) :
    ∃ b₁ b₂ b₃ V, D.graph.legs c top = [b₁, b₂] ∧ D.colouring.ribbon b₁.1 = red C ∧
      D.colouring.ribbon b₂.1 = red C ∧ D.graph.upward b₁ (!top) = top ∧
      D.graph.upward b₂ (!top) = !top ∧ D.graph.legs c (!top) = [b₃] ∧
      D.colouring.ribbon b₃.1 = blue V := by
  have h1 : ∀ {l : List (Fin D.graph.ribbons × Bool)} {x : BichromeColour C × Bool}
      {f : Fin D.graph.ribbons × Bool → Bool},
        l.map (fun b => (D.colouring.ribbon b.1, f b)) = [x] →
          ∃ b, l = [b] ∧ D.colouring.ribbon b.1 = x.1 := by
    intro l x f e
    obtain ⟨b, l', rfl, rfl, e'⟩ := List.map_eq_cons_iff.1 e
    exact ⟨b, by rw [List.map_eq_nil_iff.1 e'], rfl⟩
  have h2 : ∀ {l : List (Fin D.graph.ribbons × Bool)} {x y : BichromeColour C × Bool}
      {f : Fin D.graph.ribbons × Bool → Bool},
        l.map (fun b => (D.colouring.ribbon b.1, f b)) = [x, y] →
          ∃ b b', l = [b, b'] ∧ D.colouring.ribbon b.1 = x.1 ∧ D.colouring.ribbon b'.1 = y.1 ∧
            f b = x.2 ∧ f b' = y.2 := by
    intro l x y f e
    obtain ⟨b, l', rfl, rfl, e'⟩ := List.map_eq_cons_iff.1 e
    obtain ⟨b', l'', rfl, rfl, e''⟩ := List.map_eq_cons_iff.1 e'
    exact ⟨b, b', by rw [List.map_eq_nil_iff.1 e''], rfl, rfl, rfl, rfl⟩
  rcases h.coupon c with ⟨h', -⟩ | ⟨hl, hl', -⟩ | ⟨hl, hl', -⟩
  · obtain ⟨V, hV⟩ := h' top b hb
    exact (red_ne_blue V (hr.symm.trans hV)).elim
  · obtain ⟨b₃, h₃, c₃⟩ := h1 hl'
    obtain ⟨b₁, b₂, h₁, c₁, c₂, u₁, u₂⟩ := h2 hl
    cases top
    · exact ⟨b₁, b₂, b₃, F, h₁, c₁, c₂, u₁, u₂, h₃, c₃⟩
    · rw [h₃, List.mem_singleton] at hb
      exact (red_ne_blue F (hr.symm.trans (hb ▸ c₃))).elim
  · obtain ⟨b₃, h₃, c₃⟩ := h1 hl
    obtain ⟨b₁, b₂, h₁, c₁, c₂, u₁, u₂⟩ := h2 hl'
    cases top
    · rw [h₃, List.mem_singleton] at hb
      exact (red_ne_blue _ (hr.symm.trans (hb ▸ c₃))).elim
    · exact ⟨b₁, b₂, b₃, _, h₁, c₁, c₂, u₁, u₂, h₃, c₃⟩

variable (i) in
/-- **Closed edges** are red or blue too: a circle coloured by a family `c` of objects is a bichrome
graph exactly when `c` is one of the two kinds of colours. -/
theorem isBichrome_roundAnnulus_iff (c : BichromeColour C) (d : Bool) :
    IsBichrome i (Diagram.roundAnnulus c d) ↔ c = red C ∨ ∃ V, c = blue V := by
  refine ⟨fun h => h.ribbon (0 : Fin 1), fun h => ⟨fun _ => h, fun b hb => ?_, fun c => c.elim0⟩⟩
  obtain ⟨top, a, ha, -⟩ := (Diagram.roundAnnulus c d).free_end b hb
  cases top <;> exact ha.elim

end Legs

section Red

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {A B : Boundary (BichromeColour C)}

/-- The end of an edge on a coupon is a point of the coupon. -/
theorem strand_level_mem (D : Diagram A B) {r : Fin D.graph.ribbons} {e top : Bool}
    {c : Fin D.graph.coupons} (h : (r, e) ∈ D.graph.legs c top) :
    D.strand r (level e) ∈ D.plaque c '' unitSquare := by
  obtain ⟨xs, -, hx, hl⟩ := D.legs_attached c top
  obtain ⟨j, hj, hj'⟩ := List.getElem_of_mem h
  have hj2 : j < xs.length := hl.length_eq ▸ hj
  have h1 := (List.forall₂_iff_get.1 hl).2 j hj hj2
  simp only [List.get_eq_getElem, hj'] at h1
  exact ⟨_, ⟨Ioo_subset_Icc_self (hx _ (List.getElem_mem hj2)), level_mem_Icc top⟩, h1.1.symm⟩

/-- **The red part** consists of the red edges and of the coupons at their ends. -/
theorem mem_redPart_iff (D : Diagram A B) (p : ℝ × ℝ × ℝ) :
    p ∈ redPart D.figure ↔ ∃ r, D.colouring.ribbon r = red C ∧ (p ∈ D.strand r '' Icc 0 1 ∨
      ∃ c top e, (r, e) ∈ D.graph.legs c top ∧ p ∈ D.plaque c '' unitSquare) := by
  constructor
  · rintro ⟨z, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, hr, rfl | ⟨w, ⟨c', rfl⟩, ⟨q, hq⟩, ⟨q', rfl⟩⟩⟩
    · exact ⟨r, hr, .inl ⟨s, hs, rfl⟩⟩
    · obtain ⟨e, top, h, -, -⟩ := D.strand_plaque r c' s q hs q.2 hq.symm
      exact ⟨r, hr, .inr ⟨c', top, e, h, ⟨q', q'.2, rfl⟩⟩⟩
  · have hz : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ∃ z ∈ D.figure.1, z.1 = D.strand r s ∧
        z.2.2.2 = D.colouring.ribbon r := fun r s hs =>
      ⟨_, ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl, rfl⟩
    rintro ⟨r, hr, ⟨s, hs, rfl⟩ | ⟨c, top, e, h, ⟨q, hq, rfl⟩⟩⟩
    · obtain ⟨z, hz, h1, h2⟩ := hz r s hs
      exact ⟨z, hz, h2.trans hr, .inl h1⟩
    · obtain ⟨z, hz, h1, h2⟩ := hz r _ (level_mem_Icc e)
      obtain ⟨q', hq', h3⟩ := strand_level_mem D h
      exact ⟨z, hz, h2.trans hr, .inr ⟨_, ⟨c, rfl⟩, ⟨⟨q', hq'⟩, h3.trans h1.symm⟩, ⟨⟨q, hq⟩, rfl⟩⟩⟩

end Red

section Barbell

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F)

/-- **The barbell**: a red arc has its two ends at the bottom of the coupon `f`, a blue edge goes
from the top of `f` to the coupon `g`, another one from there to the coupon `h`, and a second red
arc has its two ends at the top of `h`. -/
theorem isCoupon_barbell (f : ((red C)ᘁ : BichromeColour C) ⊗ red C ⟶ blue F)
    (g : blue F ⟶ blue (Fᘁ : C)) (h : blue (Fᘁ : C) ⟶ red C ⊗ ((red C)ᘁ : BichromeColour C)) :
    IsCoupon (barbell f g h) (0 : Fin 3) [(red C, false), (red C, true)] [(blue F, true)]
        (Arrow.mk f) ∧
      IsCoupon (barbell f g h) (1 : Fin 3) [(blue F, true)] [(blue (Fᘁ : C), true)] (Arrow.mk g) ∧
      IsCoupon (barbell f g h) (2 : Fin 3) [(blue (Fᘁ : C), true)] [(red C, true), (red C, false)]
        (Arrow.mk h) :=
  ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

/-- **Example**: two red cycles, each through a bichrome coupon, joined by a blue edge with a
morphism `m` from the coend to the end. -/
def redBarbell (m : F ⟶ (Fᘁ : C)) :
    Diagram (Boundary.empty : Boundary (BichromeColour C)) Boundary.empty :=
  barbell (R := red C) (R' := red C) (Z := blue F) (Z' := blue (Fᘁ : C))
    (Discrete.natTrans fun X => TensorCat.toRightCoendLeg i X.as)
    ((Functor.const (Discrete C)).map m) (Discrete.natTrans fun X => endLeg i X.as)

theorem isBichrome_redBarbell (m : F ⟶ (Fᘁ : C)) : IsBichrome i (redBarbell i m) where
  ribbon r := by
    fin_cases r
    exacts [.inl rfl, .inr ⟨_, rfl⟩, .inr ⟨_, rfl⟩, .inl rfl]
  boundary b hb := (not_isFree_barbellGraph b hb).elim
  coupon c := by
    fin_cases c
    · exact .inr (.inl ⟨rfl, rfl, rfl⟩)
    · refine .inl ⟨?_, Arrow.mk m, fun X => rfl⟩
      rintro (_ | _) b hb
      · obtain rfl := List.mem_singleton.1 hb
        exact ⟨F, rfl⟩
      · obtain rfl := List.mem_singleton.1 hb
        exact ⟨_, rfl⟩
    · exact .inr (.inr ⟨rfl, rfl, rfl⟩)

/-- **Bichrome coupons are rigid**: the barbell with other morphisms on its coupons is not a
bichrome graph. -/
theorem isBichrome_barbell_iff [Nontrivial C] (f : ((red C)ᘁ : BichromeColour C) ⊗ red C ⟶ blue F)
    (g : blue F ⟶ blue (Fᘁ : C)) (h : blue (Fᘁ : C) ⟶ red C ⊗ ((red C)ᘁ : BichromeColour C)) :
    IsBichrome i (barbell f g h) ↔ (∀ X, f.app ⟨X⟩ = TensorCat.toRightCoendLeg i X) ∧
      (∃ m : F ⟶ (Fᘁ : C), ∀ X, g.app ⟨X⟩ = m) ∧ ∀ X, h.app ⟨X⟩ = endLeg i X := by
  constructor
  · intro H
    refine ⟨?_, ?_, ?_⟩
    · rcases H.coupon (0 : Fin 3) with ⟨h', -⟩ | ⟨-, -, h'⟩ | ⟨h', -⟩
      · obtain ⟨V, hV⟩ := h' false ((0 : Fin 4), false) List.mem_cons_self
        exact (red_ne_blue V hV).elim
      · have e : f = Discrete.natTrans fun X => TensorCat.toRightCoendLeg i X.as :=
          Arrow.mk_injective _ _ h'
        intro X
        rw [e]
        rfl
      · exact absurd (congrArg List.length h') (by show ¬ 2 = 1; decide)
    · rcases H.coupon (1 : Fin 3) with ⟨-, m, hm⟩ | ⟨h', -⟩ | ⟨-, h', -⟩
      · exact ⟨g.app ⟨Classical.arbitrary C⟩, fun X =>
          Arrow.mk_injective _ _ ((hm ⟨X⟩).trans (hm ⟨Classical.arbitrary C⟩).symm)⟩
      · exact absurd (congrArg List.length h') (by show ¬ 1 = 2; decide)
      · exact absurd (congrArg List.length h') (by show ¬ 1 = 2; decide)
    · rcases H.coupon (2 : Fin 3) with ⟨h', -⟩ | ⟨h', -⟩ | ⟨-, -, h'⟩
      · obtain ⟨V, hV⟩ := h' true ((3 : Fin 4), false) List.mem_cons_self
        exact (red_ne_blue V hV).elim
      · exact absurd (congrArg List.length h') (by show ¬ 1 = 2; decide)
      · have e : h = Discrete.natTrans fun X => endLeg i X.as := Arrow.mk_injective _ _ h'
        intro X
        rw [e]
        rfl
  · rintro ⟨hf, ⟨m, hm⟩, hh⟩
    have e : barbell f g h = redBarbell i m := by
      unfold redBarbell
      congr 1 <;> ext X
      exacts [hf _, hm _, hh _]
    rw [e]
    exact isBichrome_redBarbell i m

/-- The red part of the barbell: two arcs, each with its bichrome coupon. -/
theorem redPart_redBarbell [Nontrivial C] (m : F ⟶ (Fᘁ : C)) :
    redPart (redBarbell i m).figure = lowerCycle ∪ upperCycle :=
  touch_barbell (red_ne_blue F).symm (red_ne_blue _).symm _ _ _

/-- **The red cycles** of the barbell are its two arcs, each with its bichrome coupon. -/
theorem areCycles_redBarbell [Nontrivial C] (m : F ⟶ (Fᘁ : C)) :
    AreCycles (redBarbell i m).figure ![lowerCycle, upperCycle] := by
  refine ⟨fun j j' h => ?_, ?_⟩
  · fin_cases j <;> fin_cases j'
    exacts [rfl, (lowerCycle_ne_upperCycle h).elim, (lowerCycle_ne_upperCycle h.symm).elim, rfl]
  · rw [redPart_redBarbell, connectedComponentIn_cycles, Matrix.range_cons, Matrix.range_cons,
      Matrix.range_empty, union_empty]
    rfl

/-- **The number of red cycles** of the barbell is two. -/
theorem eq_two_of_areCycles_redBarbell [Nontrivial C] (m : F ⟶ (Fᘁ : C)) {n : ℕ}
    {Z : Fin n → Set (ℝ × ℝ × ℝ)} (h : AreCycles (redBarbell i m).figure Z) : n = 2 := by
  have h1 := congrArg Set.ncard h.2
  rw [redPart_redBarbell, connectedComponentIn_cycles, ncard_pair lowerCycle_ne_upperCycle,
    ← image_univ, ncard_image_of_injective _ h.1, ncard_univ, Nat.card_fin] at h1
  exact h1

/-- **Labels**: with the labels `X 0` and `X 1` of its cycles the barbell has the structure
morphisms of the coend and of the end on its coupons. -/
theorem isLabelled_redBarbell (m : F ⟶ (Fᘁ : C)) (X : Fin 2 → C) :
    IsLabelled (redBarbell i m).figure ![lowerCycle, upperCycle] X
      (barbell (TensorCat.toRightCoendLeg i (X 0)) m (endLeg i (X 1))).figure := by
  have hj : ∀ {p : ℝ × ℝ × ℝ} {Y : C}, (p.2.2 ≤ 6 / 16 → Y = X 0) → (9 / 16 ≤ p.2.2 → Y = X 1) →
      ∀ j, p ∈ (![lowerCycle, upperCycle] : Fin 2 → Set (ℝ × ℝ × ℝ)) j → Y = X j := by
    intro p Y h h' j hj
    fin_cases j
    exacts [h (lowerCycle_height hj), h' (upperCycle_height hj)]
  have h0 : ∀ {t : ℝ} {P : Prop}, t ≤ 6 / 16 → 9 / 16 ≤ t → P := fun h h' => by linarith
  constructor
  · ext z
    constructor
    · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
      have hY : ∃ Y : C, ((barbellStrand r s).2.2 ≤ 6 / 16 → Y = X 0) ∧
          (9 / 16 ≤ (barbellStrand r s).2.2 → Y = X 1) := by
        by_cases h : (barbellStrand r s).2.2 ≤ 6 / 16
        · exact ⟨X 0, fun _ => rfl, fun h' => h0 h h'⟩
        · exact ⟨X 1, fun h' => (h h').elim, fun _ => rfl⟩
      obtain ⟨Y, hY, hY'⟩ := hY
      refine ⟨(redBarbell i m).colouring.ribbon r, Y, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩,
        hj hY hY', ?_⟩
      fin_cases r
      · exact (hY (lowerCycle_height (.inl ⟨s, hs, rfl⟩))).symm
      · rfl
      · rfl
      · exact (hY' (upperCycle_height (.inl ⟨s, hs, rfl⟩))).symm
    · obtain ⟨p, τ, ν, W⟩ := z
      rintro ⟨c, Y, ⟨r, s, hs, a, ha, b, hb, c', h⟩, hZ, hc⟩
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      obtain rfl : W = _ := hc
      refine ⟨r, s, hs, a, ha, b, hb, c', ?_⟩
      fin_cases r
      · obtain rfl : Y = X 0 := hZ 0 (.inl ⟨s, hs, rfl⟩)
        rfl
      · rfl
      · rfl
      · obtain rfl : Y = X 1 := hZ 1 (.inl ⟨s, hs, rfl⟩)
        rfl
  · ext w
    constructor
    · rintro ⟨c, rfl⟩
      have hc : ∀ c : Fin 3, ∃ Y : C, (∀ q : unitSquare, ((barbellPlaque c q).2.2 ≤ 6 / 16 →
          Y = X 0) ∧ (9 / 16 ≤ (barbellPlaque c q).2.2 → Y = X 1)) ∧ (c = 0 → Y = X 0) ∧
          (c = 2 → Y = X 1) := by
        intro c
        fin_cases c
        · exact ⟨X 0, fun q => ⟨fun _ => rfl, fun h =>
            absurd (h.trans (barbellPlaque_height 0 q.2).2)
              (by show ¬ (9 / 16 : ℝ) ≤ 6 / 16; norm_num)⟩, fun _ => rfl, by simp⟩
        · exact ⟨X 0, fun q => ⟨fun _ => rfl, fun h =>
            absurd (h.trans (barbellPlaque_height 1 q.2).2)
              (by show ¬ (9 / 16 : ℝ) ≤ 8 / 16; norm_num)⟩, fun _ => rfl, by simp⟩
        · exact ⟨X 1, fun q => ⟨fun h => absurd ((barbellPlaque_height 2 q.2).1.trans h)
            (by show ¬ (9 / 16 : ℝ) ≤ 6 / 16; norm_num), fun _ => rfl⟩, by simp, fun _ => rfl⟩
      obtain ⟨Y, hY, h1, h2⟩ := hc c
      refine ⟨Arrow.mk ((redBarbell i m).colouring.coupon c), Y, ⟨c, rfl⟩,
        fun j q => hj (hY q).1 (hY q).2 j, ?_⟩
      fin_cases c
      · obtain rfl := h1 rfl
        rfl
      · rfl
      · obtain rfl := h2 rfl
        rfl
    · obtain ⟨κ, f'⟩ := w
      rintro ⟨f, Y, ⟨c, h⟩, hZ, hc⟩
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain rfl : f' = _ := hc
      refine ⟨c, ?_⟩
      have hq : ((1 / 2, 1 / 2) : ℝ × ℝ) ∈ unitSquare := by norm_num [unitSquare]
      fin_cases c
      · obtain rfl : Y = X 0 := hZ 0 ⟨_, hq⟩ (.inr ⟨_, hq, rfl⟩)
        rfl
      · rfl
      · obtain rfl : Y = X 1 := hZ 1 ⟨_, hq⟩ (.inr ⟨_, hq, rfl⟩)
        rfl

end Barbell

section Coupon

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Nontrivial C] [RigidCategory C] {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {hF : TensorCat.IsDualCoend (𝟭 C) F i} {Λ : 𝟙_ C ⟶ F}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}

/-- **A value through a bichrome coupon**: a red cycle through a bichrome coupon, whose blue edge
ends at a coupon `g` on a strand of the projective colour `V`, gives the value
`t_V (g ∘ (Λ ⊗ V))`. -/
theorem exists_isGraphValueAt_redTadpole (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t)
    (hΛ : Lyubashenko.IsNonzeroIntegral hF Λ) {V : C} (hV : isProjective C V) (g : F ⊗ V ⟶ V) :
    ∃ G : Diagram (Boundary.empty : Boundary (BichromeColour C)) Boundary.empty,
      G.figure = (redTadpole i g).figure ∧ AreCycles G.figure (fun _ : Fin 1 => redPart G.figure) ∧
        IsGraphValueAt k θ hF Λ t G V (t ⟨V, hV⟩ ((λ_ V).inv ≫ Λ ▷ V ≫ g)) :=
  exists_isGraphValueAt k ht hΛ hV g

/-- **Non-example**: a closed graph in which the two ends of a red edge and a blue strand meet at
one coupon has no value, whatever its coupon: it is not a bichrome graph. -/
theorem not_isGraphValueAt_of_mixedCoupon {V : C}
    (h : RibbonDiagramB.obj (Lyubashenko.bottomRow 1 (fun _ => red C) (blue V)) ⟶ blue V)
    {G : Diagram (Boundary.empty : Boundary (BichromeColour C)) Boundary.empty}
    (hG : G.figure = (RibbonDiagramB.closure ((Lyubashenko.bottomArcs 1 (fun _ => red C)
      (blue V)).comp (.coupon _ (.of (blue V, true)) h))).figure) (W : C) (x : k) :
    ¬ IsGraphValueAt k θ hF Λ t G W x := by
  rintro ⟨-, -, hB, -⟩
  obtain ⟨c, hc⟩ := RibbonDiagramB.exists_couponRow_eq_of_mem_couponRows (X := .unit) (Y := .unit)
    _ hG (x := ([(red C, false), (red C, true), (blue V, true)], [(blue V, true)], _))
    (.inr (.inl (.inl (.inl (.inr rfl)))))
  have h1 : (G.graph.legs c false).map (fun b => (G.colouring.ribbon b.1, G.graph.upward b true)) =
      [(red C, false), (red C, true), (blue V, true)] := congrArg Prod.fst hc
  rcases hB.coupon c with ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩
  · obtain ⟨b, hb, e⟩ := List.mem_map.1 (h1.symm ▸ List.mem_cons_self)
    obtain ⟨W, hW⟩ := h' false b hb
    exact red_ne_blue W ((congrArg Prod.fst e).symm.trans hW)
  · exact absurd (congrArg List.length (h1.symm.trans h')) (by simp)
  · exact absurd (congrArg List.length (h1.symm.trans h')) (by simp)

end Coupon

section Values

open scoped Manifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Nontrivial C] [RigidCategory C] {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {hF : TensorCat.IsDualCoend (𝟭 C) F i} {Λ : 𝟙_ C ⟶ F}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}

/-- The figure of the graph `G₀` with the ribbons `κ j` in red and everything else in blue. -/
def redFigure (G₀ : Diagram (Boundary.empty : Boundary C) Boundary.empty) {n : ℕ}
    (κ : Fin n → Fin G₀.graph.ribbons) : Figure (BichromeColour C) :=
  ({z | ∃ V, (z.1, z.2.1, z.2.2.1, V) ∈ G₀.figure.1 ∧
      ((∃ j, z.1 ∈ G₀.strand (κ j) '' Icc 0 1) ∧ z.2.2.2 = red C ∨
        (∀ j, z.1 ∉ G₀.strand (κ j) '' Icc 0 1) ∧ z.2.2.2 = blue V)},
    (fun w => (w.1, Arrow.mk ((Functor.const (Discrete C)).map w.2.hom))) '' G₀.figure.2)

/-- **Red links in blue graphs**: when closed ribbons `κ j` of a `C`-coloured graph `G₀` are red and
the others blue, a value is one of Lyubashenko's cuts of `G₀` along the ribbons `κ j`. -/
theorem exists_isCutValueAt_of_isGraphValueAt
    {G₀ : Diagram (Boundary.empty : Boundary C) Boundary.empty} {n : ℕ}
    {κ : Fin n → Fin G₀.graph.ribbons} (hκ : Function.Injective κ)
    (hann : ∀ j, G₀.graph.annular (κ j) = true)
    {G : Diagram (Boundary.empty : Boundary (BichromeColour C)) Boundary.empty}
    (hG : G.figure = redFigure G₀ κ) {V : C} {x : k} (h : IsGraphValueAt k θ hF Λ t G V x) :
    ∃ σ : Equiv.Perm (Fin n), Lyubashenko.IsCutValueAt k θ hF Λ t G₀ (κ ∘ σ) V x :=
  Supplements.Bichrome.exists_isCutValueAt hκ hann (Prod.ext_iff.1 hG) h

/-- **Blue graphs in closed manifolds**: a value is one of Lyubashenko's renormalised invariant. -/
theorem isRenormalizedValueAt_of_blue {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M} {D δ : k}
    {T : InManifold (BichromeColour C) o} {T₀ : InManifold C o}
    (hT : T.figure = ((fun z => ⟨z.1, z.2.1, z.2.2.1, blue z.2.2.2⟩) '' T₀.figure.1,
      (fun w => (w.1, Arrow.mk ((Functor.const (Discrete C)).map w.2.hom))) '' T₀.figure.2))
    {V : C} {z : k} (h : IsRenormalizedValueAt k θ hF Λ t D δ T V z) :
    Lyubashenko.IsRenormalizedValueAt k θ hF Λ t D δ T₀ V z :=
  (isRenormalizedValueAt_iff hT V z).1 h

omit [Nontrivial C] in
/-- **Value in the 3-sphere**: the value in space divided by `D`. -/
theorem isRenormalizedValueAt_sphereGraph {D δ : k}
    (hN : Lyubashenko.IsRenormalizationPair k θ i Λ D δ)
    {G : Diagram (Boundary.empty : Boundary (BichromeColour C)) Boundary.empty} {V : C} {x : k}
    (h : IsGraphValueAt k θ hF Λ t G V x) :
    IsRenormalizedValueAt k θ hF Λ t D δ (sphereGraph G) V (D⁻¹ * x) := by
  refine ⟨hN, 0, CGP.emptyLink, CGP.emptyTube, id, G, Fin.elim0, x,
    CGP.isSurgeryPresentation_sphereGraph G _, fun j => j.elim0, h, ?_⟩
  simp [Matrix.signature, Matrix.posInertia_of_isEmpty, Matrix.negInertia_of_isEmpty]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {T : InManifold (BichromeColour C) o} {D δ : k}

omit [Nontrivial C] in
/-- **Value**: a red knot of framing `f`, beside other red cycles, contributes
`D⁻² δ^(-sign f)`. -/
theorem isRenormalizedValueAt_knot (hN : Lyubashenko.IsRenormalizationPair k θ i Λ D δ)
    {G : Diagram (Boundary.empty : Boundary (BichromeColour C)) Boundary.empty}
    {κ : Fin 1 → Fin G.graph.ribbons} (hκ : G.colouring.ribbon (κ 0) = red C) {f : ℤ}
    (hP : Lyubashenko.RenormalizedTest.IsKnotSurgery G κ f T) {V : C} {x : k}
    (h : IsGraphValueAt k θ hF Λ t G V x) :
    IsRenormalizedValueAt k θ hF Λ t D δ T V (D ^ (-2 : ℤ) * δ ^ (-f.sign) * x) := by
  obtain ⟨L, Tb, φ, hP, rfl⟩ := hP
  refine ⟨hN, 1, L, Tb, φ, G, κ, x, hP, fun j => Subsingleton.elim 0 j ▸ hκ, h, ?_⟩
  rw [Matrix.signature_map_intCast_of_subsingleton _ 0]
  simp [Knot.Link.linkingMatrix]

omit [Nontrivial C] in
/-- **The constants are not zero**: only twist non-degenerate categories have values, and `D` and
`δ` are nonzero with `D² = Δ₊ Δ₋` and `δ = D / Δ₋ = Δ₊ / D`. -/
theorem exists_ne_zero_of_isRenormalizedValueAt {V : C} {z : k}
    (h : IsRenormalizedValueAt k θ hF Λ t D δ T V z) :
    ∃ dp dm : k, Lyubashenko.IsStabilizationPair k θ i Λ dp dm ∧ dp ≠ 0 ∧ dm ≠ 0 ∧ D ≠ 0 ∧ δ ≠ 0 ∧
      D ^ 2 = dp * dm ∧ δ = D / dm ∧ δ = dp / D := by
  obtain ⟨⟨dp, dm, hS, hD, rfl⟩, -⟩ := h
  obtain ⟨-, -, -, -, -, -, hp, hm⟩ := id hS
  have h0 : D ≠ 0 := fun h => mul_ne_zero hp hm (by rw [← hD, h, zero_pow two_ne_zero])
  exact ⟨dp, dm, hS, hp, hm, h0, div_ne_zero h0 hm, hD, rfl, by
    rw [div_eq_div_iff hm h0, ← hD, pow_two]⟩

/-- **The cut edge belongs to the graph**: the surgery link is red, so a value at an edge of the
colour `V` needs a blue edge of this colour in `T`. -/
theorem exists_eq_blue_of_isRenormalizedValueAt {V : C} {z : k}
    (h : IsRenormalizedValueAt k θ hF Λ t D δ T V z) : ∃ p ∈ T.figure.1, p.2.2.2 = blue V := by
  obtain ⟨-, n, L, Tb, φ, G, κ, x, ⟨-, -, hκ, hT⟩, hr, ⟨-, -, -, _, _, _, _, _, hG, -⟩, -⟩ := h
  obtain ⟨D', hD', h⟩ := hG
  obtain ⟨z, hz, hV⟩ : blue V ∈ G.figure.colours :=
    RibbonDiagramB.mem_colours_figure_of_deformable_closure (.refl _) hD' h
  refine ⟨_, (congrArg Prod.fst hT).superset ⟨_, ⟨hz, fun j s' e => ?_⟩, rfl⟩, hV⟩
  obtain ⟨r, s, hs, a, ha, b, hb, c, rfl⟩ := hz
  obtain ⟨s₁, hs₁, e₁⟩ := exists_mem_Icc_of_annular G (hκ j).1 s'
  have := (G.strand_injective _ _ s s₁ hs hs₁ (e.trans e₁.symm)).1
  exact red_ne_blue V ((hr j).symm.trans (this ▸ hV))

end Values

section Lines

open scoped Manifold

open LatticeConjectures.Skein (mapFigure mapFigure_image mapSpaceFigure)
open Lyubashenko Lyubashenko.LabelledLine

/-- **Example**: for the integral `2` in the lines over `ℚ` a red cycle through a bichrome coupon,
whose blue edge ends at a coupon `3`, gives `6`. -/
theorem exists_isGraphValueAt_line :
    ∃ G : Diagram (Boundary.empty : Boundary (BichromeColour Line)) Boundary.empty,
      IsGraphValueAt ℚ (Iso.refl (𝟭 Line)) isDualCoend (ofScalar 2) scalarForm G (𝟙_ Line) 6 := by
  obtain ⟨G, -, -, h⟩ := exists_isGraphValueAt_redTadpole (k := ℚ) isRightTrace
    isNonzeroIntegral_two (projective (𝟙_ Line)) (ofScalar 3)
  refine ⟨G, ?_⟩
  convert h
  show (6 : ℚ) = 1 * (2 * 3)
  norm_num

/-- **Example**: its value in the 3-sphere is `3`, as `D = 2`. -/
theorem exists_isRenormalizedValueAt_line :
    ∃ G : Diagram (Boundary.empty : Boundary (BichromeColour Line)) Boundary.empty,
      IsRenormalizedValueAt ℚ (Iso.refl (𝟭 Line)) isDualCoend (ofScalar 2) scalarForm 2 1
        (sphereGraph G) (𝟙_ Line) 3 := by
  obtain ⟨G, h⟩ := exists_isGraphValueAt_line
  refine ⟨G, ?_⟩
  convert isRenormalizedValueAt_sphereGraph isRenormalizationPair_two h
  norm_num

/-- **The value of a blue graph** without coupons in the 3-sphere is `1 / 2` and no other number. -/
theorem eq_half_of_isRenormalizedValueAt_line
    {G : Diagram (Boundary.empty : Boundary (BichromeColour Line)) Boundary.empty}
    (hG : G.figure.2 = ∅) (hb : ∀ r, ∃ V, G.colouring.ribbon r = blue V) {V : Line} {z : ℚ}
    (h : IsRenormalizedValueAt ℚ (Iso.refl (𝟭 Line)) isDualCoend (ofScalar 2) scalarForm 2 1
      (sphereGraph G) V z) : z = 1 / 2 := by
  have h0 : (allLabelled G (𝟙_ Line)).figure.2 = ∅ := by
    rw [figure_allLabelled]
    exact (congrArg _ hG).trans (image_empty _)
  refine eq_half_of_isRenormalizedValueAt (T := sphereGraph (allLabelled G (𝟙_ Line))) ?_
    ((isRenormalizedValueAt_iff ?_ V z).1 h)
  · exact eq_empty_of_forall_notMem fun w ⟨w₀, hw₀, _⟩ => notMem_empty w₀ (h0 ▸ hw₀)
  · have h1 : G.figure = mapSpaceFigure (Functor.const (Discrete Line))
        (allLabelled G (𝟙_ Line)).figure := by
      rw [figure_allLabelled]
      refine Prod.ext ?_ ((hG.trans (image_empty _).symm).trans (congrArg _ ?_))
      · refine ((image_image _ _ _).trans ((image_congr ?_).trans (image_id _))).symm
        rintro z ⟨r, s, hs, a, ha, b, hb', c, rfl⟩
        obtain ⟨W, hW⟩ := hb r
        exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl
          ((congrArg (fun c : BichromeColour Line => blue (c.obj ⟨𝟙_ Line⟩)) hW).trans hW.symm)))
      · exact ((congrArg _ hG).trans (image_empty _)).symm
    exact (congrArg (Figure.image (𝓡 3) fun p => Knot.stereoInv !₂[p.1, p.2.1, p.2.2]) h1).trans
      (mapFigure_image _ _ _).symm

end Lines

end DGGPR.BichromeTest

namespace Supplements.BichromeTest

open DGGPR DGGPR.BichromeColour DGGPR.BichromeTest RibbonDiagramB
open Lyubashenko.RenormalizedTest (splitCircle twistedCircle circle IsKnotSurgery)

section Deformation

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {hF : TensorCat.IsDualCoend (𝟭 C) F i} {Λ : 𝟙_ C ⟶ F}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}

/-- **Invariance**: deformable graphs have the same values. -/
theorem isGraphValueAt_of_isDeformableTo
    {G G' : Diagram (Boundary.empty : Boundary (BichromeColour C)) Boundary.empty}
    (hG : G.IsDeformableTo G') {V : C} {x : k} (h : IsGraphValueAt k θ hF Λ t G V x) :
    IsGraphValueAt k θ hF Λ t G' V x :=
  Bichrome.isGraphValueAt_of_isDeformableTo h hG

end Deformation

section Circle

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- All points of a circle beside a strand of another colour are joined to the bottom. -/
theorem hangs_circle (b : Option Bool) (R V : C) : Hangs R ∅ false (circle b (fun _ => R) V) := by
  have h : Hangs R ∅ false (splitCircle (fun _ => R) V) :=
    ((hangs_cap R).tensor (hangs_id _ _)).comp (hangs_struct _ _)
  rcases b with _ | _ | _
  exacts [h, (((hangs_twistInv _ _).tensor (hangs_id _ _)).tensor (hangs_id _ _)).comp h,
    (((hangs_twist _ _).tensor (hangs_id _ _)).tensor (hangs_id _ _)).comp h]

/-- The circle beside the strand with other colours. -/
theorem recolour_circle {C' : Type u'} [Category.{v'} C'] [MonoidalCategory C'] [RigidCategory C']
    (φ : C' → C) (ψ : Arrow C' → Arrow C) (b : Option Bool) (R V : C') :
    (circle b (fun _ => φ R) (φ V)).figure = recolour φ ψ (circle b (fun _ => R) V).figure := by
  have h : (splitCircle (fun _ => φ R) (φ V)).figure =
      recolour φ ψ (splitCircle (fun _ => R) V).figure :=
    recolour_comp (recolour_tensor (recolour_cap φ ψ R) (recolour_id φ ψ (.of (V, true))))
      (recolour_struct φ ψ (X := .tensor .unit (.of (V, true))) (Y := .of (V, true))
        (λ_ (FreeMonoidalCategory.of (φ V, true))).hom (λ_ _).hom)
  have h' := recolour_id φ ψ (.of (R, true))
  have h'' := recolour_id φ ψ (.of (V, true))
  rcases b with _ | _ | _
  exacts [h, recolour_comp (recolour_tensor (recolour_tensor
      (recolour_twistInv φ ψ (.of (R, false))) h') h'') h,
    recolour_comp (recolour_tensor (recolour_tensor
      (recolour_twist φ ψ (.of (R, false))) h') h'') h]

variable {F : C}

/-- A red circle of framing `0` or `±1` beside a closed blue strand is a bichrome graph. -/
theorem isBichrome_circle (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) (b : Option Bool) (V : C)
    {G : Diagram (Boundary.empty : Boundary (BichromeColour C)) Boundary.empty}
    (hG : G.figure = (platTrace (circle b (fun _ => red C) (blue V))).figure) :
    IsBichrome i G := by
  have hs : strandColours (platTrace (circle b (fun _ => red C) (blue V))) ⊆ {red C, blue V} := by
    rcases b with _ | _ | _ <;>
      simp only [circle, Option.elim, splitCircle, twistedCircle, platTrace, RibbonDiagramB.closure,
        nestedCup, nestedCap, dualRow, Lyubashenko.bottomArcs, Lyubashenko.bottomRow, strandColours,
        endColours_tensor, endColours_of] <;>
      · intro W
        have := notMem_unit (V := W)
        simp only [mem_union, mem_singleton_iff, mem_insert_iff]
        tauto
  have hr : couponRows (platTrace (circle b (fun _ => red C) (blue V))) = ∅ := by
    rcases b with _ | _ | _ <;>
      simp [circle, Option.elim, splitCircle, twistedCircle, platTrace, RibbonDiagramB.closure,
        nestedCup, nestedCap, dualRow, Lyubashenko.bottomArcs, couponRows]
  refine ⟨fun r => ?_, fun b hb => ?_, fun c => ?_⟩
  · have h : G.colouring.ribbon r ∈ G.figure.colours :=
      ⟨_, ⟨r, 0, by simp, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩
    exact (hs (colours_figure_subset_strandColours _ (hG ▸ h))).imp_right fun h => ⟨V, h⟩
  · obtain ⟨top, a, ha, -⟩ := G.free_end b hb
    cases top <;> exact ha.elim
  · exact (notMem_empty _ (hr ▸ couponRow_mem_couponRows (X := .unit) (Y := .unit) _ hG c)).elim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {T : InManifold (BichromeColour C) o}

/-- The graph `T` is a closed blue strand of colour `V` in a manifold that is given by surgery along
a red circle of framing `1` or `-1` beside the strand. -/
def IsRedCircleSurgery (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) (b : Bool) (V : C)
    (T : InManifold (BichromeColour C) o) : Prop :=
  ∃ (G : Diagram (Boundary.empty : Boundary (BichromeColour C)) Boundary.empty)
    (κ : Fin 1 → Fin G.graph.ribbons), IsBichrome i G ∧
      G.IsPresentedBy (platTrace (circle (some b) (fun _ => red C) (blue V))) ∧
        G.colouring.ribbon (κ 0) = red C ∧ IsKnotSurgery G κ (cond b 1 (-1)) T

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [BraidedCategory C] [Nontrivial C] {θ : 𝟭 C ≅ 𝟭 C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {hF : TensorCat.IsDualCoend (𝟭 C) F i} {Λ : 𝟙_ C ⟶ F}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}

/-- **Value**: a split red circle of framing `±1` multiplies the value of a blue strand by `Δ±`. -/
theorem isGraphValueAt_circle (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t)
    (hΛ : Lyubashenko.IsNonzeroIntegral hF Λ) {dp dm : k}
    (hs : Lyubashenko.IsStabilizationPair k θ i Λ dp dm) (b : Bool) {V : C} (hV : isProjective C V)
    {G : Diagram (Boundary.empty : Boundary (BichromeColour C)) Boundary.empty}
    (hB : IsBichrome i G)
    (hG : G.IsPresentedBy (platTrace (circle (some b) (fun _ => red C) (blue V)))) :
    IsGraphValueAt k θ hF Λ t G V (cond b dp dm * t ⟨V, hV⟩ (𝟙 V)) := by
  obtain ⟨ε, θF, hε, hθ, hp, hm, -, -⟩ := hs
  obtain ⟨D, hD, h⟩ := hG
  have hθ' : ∀ X : C, i X ≫ θF.inv = ((θ.inv.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X := fun X => by
    rw [Iso.comp_inv_eq, Category.assoc, hθ X, ← comp_whiskerRight_assoc]
    erw [Iso.inv_hom_id_app]
    simp
  let φ : F ≅ F := cond b θF θF.symm
  let ψ : 𝟭 C ≅ 𝟭 C := cond b θ θ.symm
  have hφ : ∀ X : C, i X ≫ φ.hom = ((ψ.hom.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X := fun X => by
    cases b
    exacts [hθ' X, hθ X]
  have hc : Λ ≫ φ.hom ≫ ε = cond b dp dm • 𝟙 (𝟙_ C) := by
    cases b
    exacts [hm, hp]
  have key : ∀ X : C, TensorCat.toRightCoendLeg i X ≫ φ.hom ≫ ε =
      ((ψ.hom.app (Xᘁ : C) : (Xᘁ : C) ⟶ (Xᘁ : C)) ▷ X) ≫ ε_ X (Xᘁ : C) := fun X => by
    have h := hε.2 (Xᘁ : C)
    simp only [Functor.id_map] at h
    rw [TensorCat.toRightCoendLeg, Category.assoc, reassoc_of% (hφ (Xᘁ : C)), h,
      whisker_exchange_assoc,
      ← TensorCat.whiskerLeft_leftDualOfRightDualIso_hom_comp_evaluation]
    simp
  have hf := isGraphValueAt_of_hangs (i := i) (hF := hF) k ht hΛ hV
    (hangs_circle (some b) (red C) (blue V)) (T' := fun Y => circle (some b) (fun _ => Y) V)
    (fun Y => recolour_circle (fun c : BichromeColour C => c.obj ⟨Y⟩)
      (fun f => Arrow.mk (f.hom.app ⟨Y⟩)) (some b) (red C) (blue V)) hD (isBichrome_circle i _ V hD)
    hB h (f := ((φ.hom ≫ ε) ▷ V) ≫ (λ_ V).hom) fun Y => ?_
  · convert hf using 1
    rw [← smul_eq_mul, ← map_smul, ← comp_whiskerRight_assoc, hc]
    simp [MonoidalLinear.smul_whiskerRight]
  · rw [← comp_whiskerRight_assoc, key, comp_whiskerRight, Category.assoc, ← tensorHom_id,
      ← tensorHom_id, ← tensorHom_id]
    cases b <;> rfl

variable {D δ : k}

/-- **Stabilisation**: surgery along a split red circle of framing `±1` leaves the value of a blue
strand in the 3-sphere, `D⁻¹ t_V(id)`, unchanged, as `δ^(-σ) Δ± = D`. -/
theorem isRenormalizedValueAt_circle (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t)
    (hΛ : Lyubashenko.IsNonzeroIntegral hF Λ) (hN : Lyubashenko.IsRenormalizationPair k θ i Λ D δ)
    {b : Bool} {V : C} (hV : isProjective C V) (hT : IsRedCircleSurgery i b V T) :
    IsRenormalizedValueAt k θ hF Λ t D δ T V (D⁻¹ * t ⟨V, hV⟩ (𝟙 V)) := by
  obtain ⟨G, κ, hB, hG, hκ, hT⟩ := hT
  obtain ⟨dp, dm, hS, hD, rfl⟩ := id hN
  obtain ⟨-, -, -, -, -, -, hp, hm⟩ := id hS
  have h0 : D ≠ 0 := fun h => mul_ne_zero hp hm (by rw [← hD, h, zero_pow two_ne_zero])
  convert isRenormalizedValueAt_knot hN hκ hT (isGraphValueAt_circle ht hΛ hS b hV hB hG) using 1
  rw [← mul_assoc]
  congr 1
  cases b
  · simp only [cond_false, Int.sign_neg, Int.sign_one, neg_neg, zpow_one, zpow_neg]
    field_simp
  · simp only [cond_true, Int.sign_one, zpow_neg, zpow_one]
    field_simp
    linear_combination hD

end Circle

section Graded

open scoped Manifold
open TensorCat TensorCat.VecG groupCohomology
open groupCohomology.mulAbelianCocycles₃ (toCocycle)
open Lyubashenko.RenormalizedTest

/-- **Value with `δ = i`**: for lines graded by `ℤ/3`, surgery along a split red circle of framing
`±1` beside a blue strand of the unit gives the value `1`, as the 3-sphere does. -/
theorem isRenormalizedValueAt_circle_three {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {b : Bool}
    {T : InManifold (BichromeColour (VecG ℂ (toCocycle cyclicThreeComplex))) o}
    (hT : IsRedCircleSurgery coendι b (𝟙_ _) T) :
    IsRenormalizedValueAt ℂ (twist cyclicThreeComplex) (isDualCoend_coendObj (k := ℂ))
      (coendUniform cyclicThreeComplex cyclicThreeScalar) (gradedTrace cyclicThreeComplex)
      1 Complex.I T (𝟙_ _) 1 := by
  have : Nontrivial (VecG ℂ (toCocycle cyclicThreeComplex)) := ⟨_, _, single_ne_unit_three⟩
  have h := isRenormalizedValueAt_circle (hF := isDualCoend_coendObj (k := ℂ))
    (isRightTrace_gradedTrace _) (isNonzeroIntegral_graded _ cyclicThreeComplex_assoc fun e => by
      have := cyclicThreeScalar_mul; rw [e, zero_mul] at this; exact Complex.I_ne_zero this.symm)
    isRenormalizationPair_three (isProjective_graded cyclicThreeComplex (𝟙_ _)) hT
  rwa [gradedTrace_id_unit, inv_one, one_mul] at h

end Graded

section Lines

open Lyubashenko Lyubashenko.LabelledLine

/-- **The values of lines**: for the integral `2` a bichrome graph without coupons that has `n` red
cycles has the value `2 ^ n` and no other. -/
theorem eq_two_pow_of_isGraphValueAt
    {G : Diagram (Boundary.empty : Boundary (BichromeColour Line)) Boundary.empty}
    (hG : G.figure.2 = ∅) {n : ℕ} {Z : Fin n → Set (ℝ × ℝ × ℝ)} (hZ : AreCycles G.figure Z)
    {V : Line} {x : ℚ}
    (h : IsGraphValueAt ℚ (Iso.refl (𝟭 Line)) isDualCoend (ofScalar 2) scalarForm G V x) :
    x = 2 ^ n := by
  obtain ⟨-, -, hB, m, T, hV, W, f, ⟨D, hD, hd⟩, hW, hX, rfl⟩ := h
  have hn : m = n := by
    obtain ⟨-, W', hW', -⟩ := Bichrome.exists_isLabelled_of_isDeformableTo
      (Bichrome.exists_isLabelled_of_isDeformableTo hB hd.symm hZ).1 hd (hD ▸ hW)
    have h1 := congrArg Set.ncard (hW'.2.trans hZ.2.symm)
    simpa [← image_univ, ncard_image_of_injective _ hW'.1, ncard_image_of_injective _ hZ.1] using h1
  obtain ⟨T', hT', hf⟩ := hX fun _ => 𝟙_ Line
  have h0 : (platTrace T).figure.2 = ∅ := by
    have h1 : D.figure.couponColours = ∅ := by
      rw [Figure.couponColours, hd.couponColours_eq, hG, image_empty]
    exact hD ▸ image_eq_empty.1 h1
  have hc : (platTrace T').figure.couponColours = ∅ := by
    rw [Figure.couponColours, hT'.2]
    refine image_eq_empty.2 (eq_empty_of_forall_notMem ?_)
    rintro w ⟨f, Y, hw, -⟩
    exact notMem_empty _ (h0 ▸ hw)
  simp only [platTrace, RibbonDiagramB.closure, RibbonDiagramB.figure, Figure.couponColours_sup,
    Figure.couponColours_map, union_empty_iff] at hc
  have he : v (bottomLegs legs m (fun _ => 𝟙_ Line) V) * v f = 1 :=
    (congrArg v hf).trans (v_eval T' (image_eq_empty.1 hc.2.1.1.1.2))
  rw [v_bottomLegs, one_mul] at he
  show 1 * (v (powPoint (ofScalar 2) m) * v f) = _
  rw [he, v_powPoint, one_mul, mul_one, v_ofScalar, hn]

end Lines

section Blue

open Lyubashenko.RenormalizedTest (beside exists_isCutValueAt exists_isCutValueAt_union)

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
  {hF : TensorCat.IsDualCoend (𝟭 C) F i} {Λ : 𝟙_ C ⟶ F}

/-- The figure `S` in blue. -/
abbrev blueFigure (S : Figure C) : Figure (BichromeColour C) :=
  ((fun z => (z.1, z.2.1, z.2.2.1, blue z.2.2.2)) '' S.1,
    (fun w => (w.1, Arrow.mk ((Functor.const (Discrete C)).map w.2.hom))) '' S.2)

/-- **Blue graphs**: the values of the graph `G₀` in blue are those of Lyubashenko's invariant. -/
theorem isGraphValueAt_blue_iff [Preadditive C] [Linear k C] [Nontrivial C]
    {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
    {G₀ : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    {G : Diagram (Boundary.empty : Boundary (BichromeColour C)) Boundary.empty}
    (hG : G.figure = blueFigure G₀.figure) (V : C) (x : k) : IsGraphValueAt k θ hF Λ t G V x ↔
      Lyubashenko.IsCutValueAt k θ hF Λ t G₀ (fun j : Fin 0 => j.elim0) V x := by
  have hκ : ∀ j : Fin 0, G₀.graph.annular (j.elim0 : Fin G₀.graph.ribbons) = true :=
    fun j => j.elim0
  have hR := isRedAlong_redAlong G₀ hκ
  have h : G.figure = (redAlong G₀ hκ).figure :=
    hG.trans (Bichrome.figure_eq_of_isRedAlong hR).symm
  rw [isGraphValueAt_iff_isCutValueAt (fun j => j.elim0) hκ (by rwa [IsRedAlong, h])
    (isBichrome_of_figure_eq h.symm (isBichrome_redAlong i G₀ hκ)) V x]
  exact ⟨fun ⟨σ, h⟩ => by convert h, fun h => ⟨1, h⟩⟩

omit [BraidedCategory C] in
/-- The graph in blue exists. -/
theorem exists_figure_eq_blueFigure (G₀ : Diagram (Boundary.empty : Boundary C) Boundary.empty) :
    ∃ G : Diagram (Boundary.empty : Boundary (BichromeColour C)) Boundary.empty,
      G.figure = blueFigure G₀.figure :=
  ⟨redAlong G₀ (κ := fun j : Fin 0 => j.elim0) fun j => j.elim0,
    Bichrome.figure_eq_of_isRedAlong (isRedAlong_redAlong G₀ _)⟩

/-- **The renormalised invariant is not the usual one**: if the unit is not projective, a closed
blue graph with the Reshetikhin–Turaev scalar `0` has a value that is not zero.  The graph is a
strand of colour `V` with coupons `V ⟶ 𝟙` and `𝟙 ⟶ V`. -/
theorem exists_isGraphValueAt_ne_zero [Abelian C] [Linear k C] [MonoidalPreadditive C]
    [Simple (𝟙_ C)] [EnoughProjectives C] (hns : ¬ Projective (𝟙_ C))
    {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t) (ht0 : t ≠ 0)
    (hΛ : Lyubashenko.IsNonzeroIntegral hF Λ) :
    ∃ (L : RibbonDiagramB C .unit .unit)
      (G : Diagram (Boundary.empty : Boundary (BichromeColour C)) Boundary.empty) (V : C) (x : k),
      RibbonDiagramB.eval θ L = 0 ∧ G.figure = blueFigure L.figure ∧
        IsGraphValueAt k θ hF Λ t G V x ∧ x ≠ 0 := by
  let V := Projective.over (𝟙_ C)
  let p : V ⟶ 𝟙_ C := Projective.π (𝟙_ C)
  have : Nontrivial C := ⟨V, 𝟙_ C, fun h => hns (h ▸ inferInstanceAs (Projective V))⟩
  obtain ⟨P, f, hf⟩ : ∃ P f, t P f ≠ 0 := by
    by_contra! h
    exact ht0 (funext fun P => LinearMap.ext (h P))
  have : Projective P.obj := P.property
  have : Epi (p ▷ P.obj ≫ (λ_ P.obj).hom) := by
    have := (tensorRightAdjunction P.obj (P.objᘁ)).isLeftAdjoint
    have : Epi (p ▷ P.obj) := inferInstanceAs (Epi ((tensorRight P.obj).map p))
    exact epi_comp _ _
  let s : P.obj ⟶ V ⊗ P.obj := Projective.factorThru (𝟙 P.obj) (p ▷ P.obj ≫ (λ_ P.obj).hom)
  have hs : s ≫ p ▷ P.obj ≫ (λ_ P.obj).hom = 𝟙 P.obj := Projective.factorThru_comp _ _
  let b : 𝟙_ C ⟶ V := ModifiedTrace.rightPartialTrace θ P.obj ((λ_ P.obj).hom ≫ f ≫ s)
  have hV : isProjective C V := inferInstanceAs (Projective V)
  have hx : t ⟨V, hV⟩ (p ≫ b) = t P f := by
    have h : isProjective C (V ⊗ P.obj) := (ht.2.1.2 V P.obj hV).1
    rw [show p ≫ b = _ from (ModifiedTrace.rightPartialTrace_whiskerRight_comp θ P.obj p _).symm,
      ← ht.2.2.2 ⟨V, hV⟩ P.obj h, ← Category.assoc, ← Category.assoc]
    refine (ht.2.2.1 ⟨_, h⟩ P ((p ▷ P.obj ≫ (λ_ P.obj).hom) ≫ f) s).trans ?_
    rw [← Category.assoc, hs, Category.id_comp]
  have hbp : b ≫ p = 0 := by
    by_contra h
    have := isIso_of_hom_simple h
    exact hns (Retract.mk (i := inv (b ≫ p) ≫ b) (r := p) (by simp)).projective
  obtain ⟨G₀, hG₀, h⟩ := exists_isCutValueAt k θ hF Λ t ht hΛ hV
    ((RibbonDiagramB.isDrawn_coupon (.of (V, true)) .unit p).comp
      (RibbonDiagramB.isDrawn_coupon .unit (.of (V, true)) b))
  obtain ⟨G, hG⟩ := exists_figure_eq_blueFigure G₀
  refine ⟨_, G, V, _, ?_, hG.trans (congrArg blueFigure hG₀), (isGraphValueAt_blue_iff hG V _).2 h,
    ?_⟩
  · rw [RibbonDiagramB.eval_closure_eq_ribbonTrace]
    change TensorCat.ribbonTrace θ (𝟙 V ≫ p ≫ b) = 0
    rw [Category.id_comp, TensorCat.ribbonTrace_comm, hbp]
    simp [TensorCat.ribbonTrace_eq_braiding_comp_evaluation]
  · exact hx ▸ hf

/-- **Products**: a closed blue graph `L` with the Reshetikhin–Turaev scalar `c` beside a strand of
colour `V` multiplies its value by `c`. -/
theorem exists_isGraphValueAt_beside [Preadditive C] [Linear k C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [Nontrivial C]
    {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t) (hΛ : Lyubashenko.IsNonzeroIntegral hF Λ)
    {V : C} (hV : isProjective C V) {L : RibbonDiagramB C .unit .unit} (hL : L.IsDrawn) {c : k}
    (hc : RibbonDiagramB.eval θ L = c • 𝟙 (𝟙_ C))
    {T : RibbonDiagramB C (.of (V, true)) (.of (V, true))} (hT : T.IsDrawn) :
    ∃ G : Diagram (Boundary.empty : Boundary (BichromeColour C)) Boundary.empty,
      G.figure = blueFigure (beside L T).figure ∧
        IsGraphValueAt k θ hF Λ t G V (c * t ⟨V, hV⟩ (RibbonDiagramB.eval θ T)) := by
  obtain ⟨G₀, hG₀, h⟩ := exists_isCutValueAt_union k θ hF Λ t ht hΛ hV hL hc hT
  obtain ⟨G, hG⟩ := exists_figure_eq_blueFigure G₀
  exact ⟨G, hG.trans (congrArg blueFigure hG₀), (isGraphValueAt_blue_iff hG V _).2 h⟩

end Blue

end Supplements.BichromeTest

end
