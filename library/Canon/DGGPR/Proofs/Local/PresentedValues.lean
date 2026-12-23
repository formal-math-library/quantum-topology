/-
Cut values of presentations that differ in one cube.
-/
import Canon.DGGPR.Proofs.Local.PresentedExpression
import Canon.Lemmas.RibbonDiagram.CubeClass
import Canon.Lemmas.RibbonGraph.Pushdown.Drawn
import Canon.Lyubashenko.Proofs.Bichrome.ExpressionValue
import Canon.Lyubashenko.RenormalizedInvariant.Proofs

/-!
# Cut values of presentations that differ in one cube

Let surgery presentations show expressions `E i` with a projective colour at an end in one cube
away from their links and agree outside it, and let a combination of the Reshetikhin–Turaev
values of the `E i` vanish.  Then the same combination of their cut values vanishes: with one
fresh red colour on the links, the cut values are bichrome values of expressions that hold the
`E i` in the same surroundings, and these are linear in the part.

## Main results

* `RibbonGraphB.Diagram.isCubePicture_recolourAnnuli`: recoloured links keep pictures in a cube.
* `DGGPR.Spanning.sum_mul_cutValue_eq_zero`.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **Recolouring outside a cube keeps pictures in it**: annuli off the cube, with the same
points in all diagrams, may get one colour each. -/
theorem isCubePicture_recolourAnnuli {m n : ℕ} {ε : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ}
    {F : Fin m → Figure C} {G : Fin m → Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (κ : ∀ a, Fin n → Fin (G a).graph.ribbons) (hκ : ∀ a, Function.Injective (κ a))
    (hann : ∀ a j, (G a).graph.annular (κ a j) = true) (V : C)
    (h : SurfaceDiagram.IsCubePicture ε F fun a => (G a).toSurface)
    (hoff : ∀ a j, ∀ s ∈ Icc (0 : ℝ) 1,
      ((((G a).strand (κ a j) s).1, ((G a).strand (κ a j) s).2.1),
        ((G a).strand (κ a j) s).2.2) ∉ ε '' Icc 0 1)
    (hsame : ∀ a a' j, (G a).strand (κ a j) '' Icc 0 1 = (G a').strand (κ a' j) '' Icc 0 1) :
    SurfaceDiagram.IsCubePicture ε F
      fun a => ((G a).recolourAnnuli (hann a) fun _ => V).toSurface := by
  set G' := fun a => (G a).recolourAnnuli (hann a) fun _ => V with hG'
  have h₂ : ∀ a, (G' a).toSurface.figure.2 = (G a).toSurface.figure.2 := fun a => by
    rw [figure_toSurface, figure_toSurface, Figure.toSurface, Figure.toSurface,
      ((G a).figure_recolourAnnuli (hκ a) (hann a) _).1]
  have h₁ : ∀ a z, z ∈ (G' a).toSurface.figure.1 ↔ ∃ X : C,
      (z.1, z.2.1, z.2.2.1, X) ∈ (G a).toSurface.figure.1 ∧
        ((∀ j, ∀ s ∈ Icc (0 : ℝ) 1, z.1 ≠ ((((G a).strand (κ a j) s).1,
            ((G a).strand (κ a j) s).2.1), ((G a).strand (κ a j) s).2.2)) ∧ z.2.2.2 = X ∨
          ∃ j, ∃ s ∈ Icc (0 : ℝ) 1, z.1 = ((((G a).strand (κ a j) s).1,
            ((G a).strand (κ a j) s).2.1), ((G a).strand (κ a j) s).2.2) ∧ z.2.2.2 = V) := by
    intro a z
    rw [figure_toSurface, figure_toSurface, Figure.toSurface, Figure.toSurface,
      ((G a).figure_recolourAnnuli (hκ a) (hann a) _).2]
    constructor
    · rintro ⟨w, ⟨X, hX, hc⟩, rfl⟩
      refine ⟨X, ⟨_, hX, rfl⟩, ?_⟩
      rcases hc with ⟨hne, hY⟩ | ⟨j, s, hs, hp, hY⟩
      · exact Or.inl ⟨fun j s hs e => hne j s hs (surfacePt_injective e), hY⟩
      · exact Or.inr ⟨j, s, hs, congrArg surfacePt hp, hY⟩
    · rintro ⟨X, ⟨w, hw, e⟩, hc⟩
      refine ⟨(w.1, w.2.1, w.2.2.1, z.2.2.2), ⟨X, ?_, ?_⟩, ?_⟩
      · exact (show w.2.2.2 = X from congrArg (fun p => p.2.2.2) e) ▸ hw
      · have hp : surfacePt w.1 = z.1 := congrArg Prod.fst e
        rcases hc with ⟨hne, hY⟩ | ⟨j, s, hs, hj, hY⟩
        · exact Or.inl ⟨fun j s hs hj => hne j s hs (hp.symm.trans (congrArg surfacePt hj)), hY⟩
        · exact Or.inr ⟨j, s, hs, surfacePt_injective (hp.trans hj), hY⟩
      · exact Prod.ext (congrArg Prod.fst e :) (Prod.ext (congrArg (fun p => p.2.1) e :)
          (Prod.ext (congrArg (fun p => p.2.2.1) e :) rfl))
  refine ⟨h.cube, fun a => Prod.ext ?_ ?_, fun a a' => Prod.ext ?_ ?_⟩
  · rw [← congrArg Prod.fst (h.inside_eq a)]
    refine Set.ext fun z => ⟨?_, fun hz => ⟨(h₁ a z).2 ⟨z.2.2.2, hz.1, Or.inl ⟨?_, rfl⟩⟩, hz.2⟩⟩
    · rintro ⟨hz, hi⟩
      obtain ⟨X, hX, ⟨-, hY⟩ | ⟨j, s, hs, hp, -⟩⟩ := (h₁ a z).1 hz
      · subst hY
        exact ⟨hX, hi⟩
      · exact absurd (hp ▸ hi) (hoff a j s hs)
    · intro j s hs e
      exact hoff a j s hs (e ▸ hz.2)
  · refine Eq.trans (Set.ext fun w => ?_) (congrArg Prod.snd (h.inside_eq a))
    exact and_congr_left' (Set.ext_iff.1 (h₂ a) w)
  · suffices H : ∀ a a', ((G' a).toSurface.figure.outside (ε '' Icc 0 1)).1 ⊆
        ((G' a').toSurface.figure.outside (ε '' Icc 0 1)).1 from (H a a').antisymm (H a' a)
    rintro b b' z ⟨hz, ho⟩
    obtain ⟨X, hX, hc⟩ := (h₁ b z).1 hz
    have hX' : (z.1, z.2.1, z.2.2.1, X) ∈ ((G b').toSurface.figure.outside (ε '' Icc 0 1)).1 :=
      h.outside_eq b b' ▸ ⟨hX, ho⟩
    refine ⟨(h₁ b' z).2 ⟨X, hX'.1, ?_⟩, ho⟩
    rcases hc with ⟨hne, hY⟩ | ⟨j, s, hs, hp, hY⟩
    · refine Or.inl ⟨fun j s hs e => ?_, hY⟩
      obtain ⟨s', hs', e'⟩ := hsame b' b j ▸ mem_image_of_mem ((G b').strand (κ b' j)) hs
      exact hne j s' hs' (e.trans (congrArg surfacePt e'.symm))
    · obtain ⟨s', hs', e'⟩ := hsame b b' j ▸ mem_image_of_mem ((G b).strand (κ b j)) hs
      exact Or.inr ⟨j, s', hs', hp.trans (congrArg surfacePt e'.symm), hY⟩
  · have e : ∀ b, ((G' b).toSurface.figure.outside (ε '' Icc 0 1)).2 =
        ((G b).toSurface.figure.outside (ε '' Icc 0 1)).2 := fun b =>
      Set.ext fun w => and_congr_left' (Set.ext_iff.1 (h₂ b) w)
    exact (e a).trans ((congrArg Prod.snd (h.outside_eq a a')).trans (e a').symm)

end RibbonGraphB.Diagram

namespace DGGPR.Spanning

open Canon TensorCat Lyubashenko Lyubashenko.Contraction Lyubashenko.Bichrome
open RibbonDiagramB.OtherBridge (rowsReading forgetWord sliced_eq_forget line)

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [BraidedCategory C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
  {m : F ⊗ F ⟶ F} {ε : F ⟶ 𝟙_ C} {Λ : 𝟙_ C ⟶ F}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {n : ℕ} {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {Tb : Knot.Tube L} {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

/-- A cut value is the value of every expression that presents the presentation with a fresh
red colour on the link. -/
theorem cutValue_eq_exprValue (hC : IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C))
    (hθ : IsRibbon θ) (hu : IsDistinguishedInvertible (𝟙_ C)) (hF : IsDualCoend (𝟭 C) F i)
    (hm : IsDualCoendMul (𝟭 C) hF m) (hε : IsCoendCounit (𝟭 C) F i ε)
    (hΛi : IsTwoSidedIntegral m ε Λ) (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t)
    {G : Diagram (Boundary.empty : Boundary C) Boundary.empty} {κ : Fin n → Fin G.graph.ribbons}
    {T : InManifold C o} (h : CGP.IsSurgeryPresentation Tb φ G κ T)
    (hT : ∃ e ∈ T.strands, Projective e.2.2.2) {V : C} {x : k}
    (hx : IsCutValueAt k θ hF Λ t G κ V x) {ρ : C} (hρV : ρ ≠ V)
    (hρ : ∀ r, G.colouring.ribbon r ≠ ρ)
    {E : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (hE : (G.recolourAnnuli (fun j => (h.2.2.1 j).1) fun _ => ρ).IsPresentedBy E) :
    letI := toOtherRibbonCategory θ hθ
    x = exprValue (toRightCoendLeg i) Λ (fun W => W = ρ) (fun P f => t P f) E := by
  let _ := toOtherRibbonCategory θ hθ
  obtain ⟨e, he, hP⟩ := hT
  obtain ⟨R⟩ := h.rest.exists_realisation
  rw [cutValue_eq_graphValue hC h1 hθ hu hF hm hε hΛi ht h R he hP hx hρV fun r _ => hρ r]
  have hj := isRightDualCoend_toRightCoendLeg hF
  obtain ⟨d, hd⟩ := Quotient.exists_rep (rowsReading.value E)
  obtain ⟨G₀, hiso, hdraw⟩ := exists_isDrawing_withLoops h R (fun _ => ρ)
    ⟨((G.figure_recolourAnnuli h.2.1 _ _).1), (G.figure_recolourAnnuli h.2.1 _ _).2⟩ hE d hd.symm
  have hA : IsAdmissibleGraph (fun W => W = ρ) (isProjective C) (RibbonValue.withLoops
      (restGraph h R) (G.annuliLink h.2.1 fun j => (h.2.2.1 j).1).toFramedLink (fun _ => ρ)
      (disjoint_framedLink_restGraph h R)) :=
    (isAdmissibleGraph_restGraph h R (fun r _ => hρ r) he hP).withLoops _ _ _
  have hadm := isAdmissible_of_isDrawing (hA.of_isIsotopic hiso) hdraw
  rw [graphValue_eq_of_isDrawing hj ht.2.1 ht.2.2.1 hA hiso hdraw,
    exprValue_eq hj ht.2.1 ht.2.2.1 (forgetWord d) (sliced_eq_forget hd.symm)]
  rw [slices_mapDiagram_idTransfer] at hadm ⊢
  exact (if_pos hadm).symm

/-- **Cut values are linear in a cube.**  Presentations that show expressions `E i` with a
projective colour at an end in one cube away from the link and agree outside have vanishing
combinations of cut values where the Reshetikhin–Turaev values of the `E i` do. -/
theorem sum_mul_cutValue_eq_zero (hC : IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C))
    (hθ : IsRibbon θ) (hu : IsDistinguishedInvertible (𝟙_ C)) (hF : IsDualCoend (𝟭 C) F i)
    (hm : IsDualCoendMul (𝟭 C) hF m) (hε : IsCoendCounit (𝟭 C) F i ε)
    (hΛi : IsTwoSidedIntegral m ε Λ) (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t)
    {ι : Type*} [Fintype ι] {X Y : FreeMonoidalCategory (C × Bool)}
    (E : ι → RibbonDiagramB C X Y) (c : ι → k)
    (hP : ∃ e ∈ (line X).ends ++ (line Y).ends, Projective e.1)
    (hsum : ∑ a, c a • RibbonDiagramB.eval θ (E a) = 0) {T : ι → InManifold C o}
    (hT : ∀ a, ∃ e ∈ (T a).strands, Projective e.2.2.2)
    (G : ι → Diagram (Boundary.empty : Boundary C) Boundary.empty)
    (κ : ∀ a, Fin n → Fin (G a).graph.ribbons)
    (hG : ∀ a, CGP.IsSurgeryPresentation Tb φ (G a) (κ a) (T a))
    (D : ι → Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y))
    (hD : ∀ a, (D a).figure = RibbonDiagramB.figure (E a)) {δ : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ}
    (hpic : ∀ {l : ℕ} (f : Fin l → ι),
      SurfaceDiagram.IsCubePicture δ (fun b => (D (f b)).figure) fun b => (G (f b)).toSurface)
    (hoff : ∀ a j, ∀ s ∈ Icc (0 : ℝ) 1,
      ((((G a).strand (κ a j) s).1, ((G a).strand (κ a j) s).2.1),
        ((G a).strand (κ a j) s).2.2) ∉ δ '' Icc 0 1)
    (hsame : ∀ a a' j, (G a).strand (κ a j) '' Icc 0 1 = (G a').strand (κ a' j) '' Icc 0 1)
    {V : ι → C} {x : ι → k} (hx : ∀ a, IsCutValueAt k θ hF Λ t (G a) (κ a) (V a) (x a)) :
    ∑ a, c a * x a = 0 := by
  let _ := toOtherRibbonCategory θ hθ
  have hj := isRightDualCoend_toRightCoendLeg hF
  obtain ⟨S, hS, hlin⟩ := exists_sum_mul_exprValue_eq_zero (α := Λ) hj ht.2.1 t ht.2.2.1
    (θ := θ) (fun _ => rfl) E c hP hsum
  obtain ⟨ρ, hρ⟩ := exists_freshColour hC h1
    (S := S ∪ range V ∪ ⋃ a, range (G a).colouring.ribbon)
    ((hS.union (finite_range V)).union (finite_iUnion fun _ => finite_range _))
  simp only [mem_union, mem_range, mem_iUnion, not_or, not_exists] at hρ
  let G' := fun a => (G a).recolourAnnuli (fun j => ((hG a).2.2.1 j).1) fun _ => ρ
  choose E' hE' using fun a => (G' a).exists_isPresentedBy_expression
  have hval : ∀ a, x a = exprValue (toRightCoendLeg i) Λ (fun W => W = ρ) (fun P f => t P f)
      (E' a) := fun a =>
    cutValue_eq_exprValue hC h1 hθ hu hF hm hε hΛi ht (hG a) (hT a) (hx a)
      (fun e => hρ.1.2 a e.symm) (fun r e => hρ.2 a r e) (hE' a)
  let f := (Fintype.equivFin ι).symm
  rw [← f.sum_comp]
  simp only [hval]
  exact RibbonDiagramB.sum_mul_eq_zero_of_isCubePicture hθ _ (fun _ _ h => exprValue_congr h)
    (fun b => G' (f b)) (fun b => E (f b)) (fun b => D (f b)) (fun b => hD _)
    (Diagram.isCubePicture_recolourAnnuli (fun b => κ (f b)) (fun b => (hG _).2.1)
      (fun b j => ((hG _).2.2.1 j).1) ρ (hpic f) (fun b => hoff _) fun b b' => hsame _ _)
    (fun b => E' (f b)) (fun b => hE' _) (fun b => c (f b)) fun Z A B =>
      (f.sum_comp fun a => c a * exprValue (toRightCoendLeg i) Λ (fun W => W = ρ)
        (fun P g => t P g) (A.comp (((RibbonDiagramB.id Z).tensor (E a)).comp B))).trans
        (hlin (fun W => W = ρ) (fun W hW e => hρ.1.1 (e ▸ hW)) Z A B)

end DGGPR.Spanning

end
