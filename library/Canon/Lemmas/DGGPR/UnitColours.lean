/-
Closed ribbon graphs of vector spaces whose edges are coloured by the unit object.
-/
import Canon.Lemmas.Lyubashenko.VectCoend
import Canon.Lemmas.RibbonDiagram.VectorSpaces
import Canon.Lemmas.RibbonGraph.Deformation
import Canon.Lyubashenko.RenormalizedInvariant

/-!
# Ribbon graphs with the unit as their only colour

Without coupons and with lines as colours the Reshetikhin–Turaev functor of vector spaces has the
matrix entry one.  So every ribbon graph without coupons in a closed manifold whose edges have the
unit as their colour has one renormalised value only: the modified trace of the identity of the
unit, whatever the manifold.

## Main results

* `RibbonDiagramB.VectorSpaces.matrix_eval_eq_one`: the value of an expression in lines.
* `Lyubashenko.eval_bottomArcs_comp_bottomLegs`: the little arcs below a cut and the legs of the
  coend.
* `Lyubashenko.eq_of_isRenormalizedValueAt_unit`: the renormalised value.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace RibbonDiagramB.VectorSpaces

variable {k : Type u} [Field k]

/-- A row of lines has at most one index. -/
theorem index_eq : ∀ {X : Row k}, (∀ V ∈ endColours X, Module.finrank k V = 1) →
    ∀ a b : Index X, a = b
  | .of x, h, a, b => by
    have h1 : Module.finrank k x.1 = 1 := h x.1 (by rw [endColours_of]; rfl)
    exact Fin.ext (by have := a.2; have := b.2; omega)
  | .unit, _, _, _ => rfl
  | .tensor X Y, h, a, b => by
    rw [endColours_tensor] at h
    exact Prod.ext (index_eq (fun V hV => h V (Or.inl hV)) a.1 b.1)
      (index_eq (fun V hV => h V (Or.inr hV)) a.2 b.2)

/-- A row of lines has an index. -/
theorem nonempty_index : ∀ {X : Row k}, (∀ V ∈ endColours X, Module.finrank k V = 1) →
    Nonempty (Index X)
  | .of x, h => ⟨⟨0, by rw [h x.1 (by rw [endColours_of]; rfl)]; exact one_pos⟩⟩
  | .unit, _ => ⟨()⟩
  | .tensor X Y, h => by
    rw [endColours_tensor] at h
    obtain ⟨a⟩ := nonempty_index fun V hV => h V (Or.inl hV)
    obtain ⟨b⟩ := nonempty_index fun V hV => h V (Or.inr hV)
    exact ⟨(a, b)⟩

/-- **The value of an expression in lines without coupons** has the matrix entry one. -/
theorem matrix_eval_eq_one : ∀ {X Y : Row k} (D : RibbonDiagramB (FGModuleCat k) X Y),
    (∀ V ∈ strandColours D, Module.finrank k V = 1) → D.figure.2 = ∅ →
    ∀ (a : Index X) (b : Index Y), matrix (eval (Iso.refl (𝟭 (FGModuleCat k))) D) b a = 1
  | _, _, .id X, h, _, a, b => by
    rw [index_eq h a b]
    exact (congrFun₂ matrix_id b b).trans (Matrix.one_apply_eq b)
  | _, _, .comp (Y := Y) f g, h, h2, a, b => by
    obtain ⟨h3, h4⟩ := union_empty_iff.1 h2
    have hf := fun V hV => h V (Or.inl hV)
    have hg := fun V hV => h V (Or.inr hV)
    have hY : ∀ V ∈ endColours Y, Module.finrank k V = 1 := fun V hV =>
      hf V ((endColours_subset_strandColours f).2 hV)
    obtain ⟨c⟩ := nonempty_index hY
    refine (congrFun₂ (matrix_comp _ _) b a).trans (Matrix.mul_apply.trans ?_)
    rw [Finset.sum_eq_single c (fun d _ hd => (hd (index_eq hY d c)).elim)
      fun hc => (hc (Finset.mem_univ c)).elim,
      matrix_eval_eq_one f hf (image_eq_empty.1 h3) a c,
      matrix_eval_eq_one g hg (image_eq_empty.1 h4) c b, one_mul]
  | _, _, .tensor f g, h, h2, a, b => by
    obtain ⟨h3, h4⟩ := union_empty_iff.1 h2
    refine (congrFun₂ (matrix_tensor _ _) b a).trans ?_
    exact (congrArg₂ (· * ·)
      (matrix_eval_eq_one f (fun V hV => h V (Or.inl hV)) (image_eq_empty.1 h3) a.1 b.1)
      (matrix_eval_eq_one g (fun V hV => h V (Or.inr hV)) (image_eq_empty.1 h4) a.2 b.2)).trans
        (one_mul 1)
  | X, Y, .struct s, h, _, a, b => by
    obtain ⟨φ, -, hφ⟩ := exists_struct s
    have hY : ∀ V ∈ endColours Y, Module.finrank k V = 1 := by
      rw [endColours_eq_of_hom s]
      exact h
    exact (matrix_of_basis hφ a b).trans (if_pos (index_eq hY _ _))
  | _, _, .crossing X Y, h, _, a, b => by
    refine (matrix_crossing a.1 a.2 b.1 b.2).trans (if_pos ?_)
    exact Prod.ext (index_eq (fun V hV => h V (Or.inr hV)) _ _)
      (index_eq (fun V hV => h V (Or.inl hV)) _ _)
  | _, _, .crossingInv X Y, h, _, a, b => by
    refine (matrix_crossing a.1 a.2 b.1 b.2).trans (if_pos ?_)
    exact Prod.ext (index_eq (fun V hV => h V (Or.inl hV)) _ _)
      (index_eq (fun V hV => h V (Or.inr hV)) _ _)
  | _, _, .twist X, h, _, a, b => by
    rw [index_eq h a b]
    exact (congrFun₂ matrix_id b b).trans (Matrix.one_apply_eq b)
  | _, _, .twistInv X, h, _, a, b => by
    rw [index_eq h a b]
    exact (congrFun₂ matrix_id b b).trans (Matrix.one_apply_eq b)
  | _, _, .cup V, h, _, a, b => by
    exact (matrix_cup V b.1 b.2).trans (if_pos (index_eq (X := .of (V, true))
      (by rwa [endColours_of]) b.1 b.2))
  | _, _, .cap V, h, _, a, b => by
    exact (matrix_cap V a.1 a.2).trans (if_pos (index_eq (X := .of (V, true))
      (by rwa [endColours_of]) a.1 a.2))
  | _, _, .coupon X Y f, _, h2, _, _ => by
    rw [RibbonDiagramB.figure] at h2
    exact absurd (union_empty_iff.1 h2).2 (singleton_ne_empty _)

/-- An expression in lines without coupons, from a row to itself, has the value one. -/
theorem eval_eq_id {X : Row k} (D : RibbonDiagramB (FGModuleCat k) X X)
    (h : ∀ V ∈ strandColours D, Module.finrank k V = 1) (h2 : D.figure.2 = ∅) :
    eval (Iso.refl (𝟭 (FGModuleCat k))) D = 𝟙 (obj X) := by
  have h1 : matrix (eval (Iso.refl (𝟭 (FGModuleCat k))) D) = matrix (𝟙 (obj X)) := by
    ext b a
    rw [matrix_eval_eq_one D h h2 a b, matrix_id,
      index_eq (fun V hV => h V ((endColours_subset_strandColours D).1 hV)) a b,
      Matrix.one_apply_eq]
  exact ObjectProperty.hom_ext _
    (ModuleCat.hom_ext ((LinearMap.toMatrix (basis X) (basis X)).injective h1))

end RibbonDiagramB.VectorSpaces

namespace Lyubashenko

section Cuts

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]

omit [RigidCategory C] [BraidedCategory C] in
/-- One more pair of ends beside a strand. -/
theorem tensor_comp_tensor_assoc_inv {F P V W Z : C} {a : 𝟙_ C ⟶ Z} {l : Z ⟶ F} {b : V ⟶ W}
    {m : W ⟶ P ⊗ V} {q : 𝟙_ C ⟶ P} {Λ : 𝟙_ C ⟶ F} (h : a ≫ l = Λ)
    (h' : b ≫ m = (λ_ V).inv ≫ (q ▷ V)) :
    ((λ_ V).inv ≫ (a ⊗ₘ b)) ≫ (l ⊗ₘ m) ≫ (α_ F P V).inv =
      (λ_ V).inv ≫ (((λ_ (𝟙_ C)).inv ≫ (Λ ⊗ₘ q)) ▷ V) := by
  rw [Category.assoc, tensorHom_comp_tensorHom_assoc, h, h']
  simp [MonoidalCategory.tensorHom_def]

/-- The little arcs below a cut, followed by the legs of the coend, when closing one component
gives `Λ`. -/
theorem eval_bottomArcs_comp_bottomLegs (θ : 𝟭 C ≅ 𝟭 C) {F : C} (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F)
    (Λ : 𝟙_ C ⟶ F) (V : C) : ∀ (n : ℕ) (X : Fin n → C),
    (∀ j, RibbonDiagramB.eval θ (RibbonDiagramB.nestedCup (.of (X j, false))) ≫
      TensorCat.toRightCoendLeg i (X j) = Λ) →
    RibbonDiagramB.eval θ (bottomArcs n X V) ≫ bottomLegs i n X V =
      (λ_ V).inv ≫ (powPoint Λ n ▷ V)
  | 0, _, _ => by
    show 𝟙 V ≫ (λ_ V).inv = (λ_ V).inv ≫ (𝟙 (𝟙_ C) ▷ V)
    simp
  | n + 1, X, h => tensor_comp_tensor_assoc_inv (h 0)
    (eval_bottomArcs_comp_bottomLegs θ i Λ V n (fun j => X j.succ) fun j => h j.succ)

variable {k : Type*} [Field k] [Preadditive C] [Linear k C]

/-- The value of a cut is the modified trace of the value of a graph that closes to the recoloured
graph, at colours for which closing one component gives the integral. -/
theorem IsCutValueAt.exists_eval {θ : 𝟭 C ≅ 𝟭 C} {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
    {hF : TensorCat.IsDualCoend (𝟭 C) F i} {Λ : 𝟙_ C ⟶ F}
    {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
    {G : Diagram (Boundary.empty : Boundary C) Boundary.empty} {n : ℕ}
    {κ : Fin n → Fin G.graph.ribbons} {V : C} {x : k} (h : IsCutValueAt k θ hF Λ t G κ V x)
    (X : Fin n → C) (hX : ∀ j, RibbonDiagramB.eval θ (RibbonDiagramB.nestedCup (.of (X j, false))) ≫
      TensorCat.toRightCoendLeg i (X j) = Λ) :
    ∃ (E : RibbonDiagramB C (.of (V, true)) (.of (V, true)))
      (G' : Diagram (Boundary.empty : Boundary C) Boundary.empty) (hV : isProjective C V),
      G.IsRecolouring κ X G' ∧ G'.IsPresentedBy E.closure ∧
        x = t ⟨V, hV⟩ (RibbonDiagramB.eval θ E) := by
  obtain ⟨-, -, hV, T, f, hG, hf, rfl⟩ := h
  obtain ⟨G', h1, h2⟩ := hG X
  have e := eval_bottomArcs_comp_bottomLegs θ i Λ V n X hX
  exact ⟨_, G', hV, h1, h2, congrArg _ ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ f) e.symm).trans ((Category.assoc _ _ _).trans
      (congrArg (RibbonDiagramB.eval θ (bottomArcs n X V) ≫ ·) (hf X)))))⟩

end Cuts

section Colours

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {T : InManifold C o} {n : ℕ}
  {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}
  {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {G G' : Diagram (Boundary.empty : Boundary C) Boundary.empty} {κ : Fin n → Fin G.graph.ribbons}

/-- The colours of a surgery presentation of a graph, with new colours on the surgery link. -/
theorem colours_subset_of_isSurgeryPresentation (h : CGP.IsSurgeryPresentation Tb φ G κ T)
    {X : Fin n → C} (hG : G.IsRecolouring κ X G') {S : Set C} (hT : ∀ e ∈ T.strands, e.2.2.2 ∈ S)
    (hX : ∀ i, X i ∈ S) : G'.figure.colours ⊆ S := by
  rintro _ ⟨z, hz, rfl⟩
  rw [hG.2] at hz
  obtain ⟨Y, hY, ⟨h1, h2⟩ | ⟨i, s, -, -, h2⟩⟩ := hz
  · have h3 : ∀ i s, z.1 ≠ G.strand (κ i) s := fun i s e => by
      obtain ⟨s', hs, e'⟩ := (G.annular_periodic (κ i) (h.2.2.1 i).1).1.exists_mem_Ico₀ one_pos s
      exact h1 i s' (Ico_subset_Icc_self hs) (e.trans e')
    exact h2 ▸ hT _ ((congrArg Prod.fst h.2.2.2).ge ⟨_, ⟨hY, h3⟩, rfl⟩)
  · exact h2 ▸ hX i

/-- A surgery presentation of a graph without coupons has no coupons. -/
theorem coupons_eq_empty_of_isSurgeryPresentation (h : CGP.IsSurgeryPresentation Tb φ G κ T)
    (hT : T.coupons = ∅) : G.figure.2 = ∅ :=
  eq_empty_of_forall_notMem fun w hw => by
    have h1 : (φ ∘ CGP.sphereChart ∘ w.1, w.2) ∈ T.figure.2 := by
      rw [h.2.2.2]
      exact ⟨w, hw, rfl, IsSameCoupon.refl _⟩
    exact (hT.le h1 :)

end Colours

section VectorSpaces

open CategoryTheory.VectCoend

attribute [local instance] VectCoend.rigidV VectCoend.dualUnit

/-- A circle of the colour of the unit has the value one. -/
theorem eval_nestedCup_comp_toRightCoendLeg_unit :
    RibbonDiagramB.eval (Iso.refl (𝟭 V)) (RibbonDiagramB.nestedCup (.of (𝟙_ V, false))) ≫
      TensorCat.toRightCoendLeg (fun L : V => ε_ (ᘁL : V) L) (𝟙_ V) = 𝟙 (𝟙_ V) := by
  have h : TensorCat.toRightCoendLeg (fun L : V => ε_ (ᘁL : V) L) (𝟙_ V) =
      ε_ (𝟙_ V) ((𝟙_ V)ᘁ : V) := by
    rw [TensorCat.toRightCoendLeg,
      ← TensorCat.whiskerLeft_leftDualOfRightDualIso_hom_comp_evaluation,
      ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]
  rw [h]
  have h1 := RibbonDiagramB.VectorSpaces.eval_eq_id
    ((RibbonDiagramB.nestedCup (.of (𝟙_ V, false))).comp (.cap (𝟙_ V))) ?_ ?_
  · exact h1
  · intro W hW
    have : W = 𝟙_ V := by
      simpa [RibbonDiagramB.strandColours, RibbonDiagramB.nestedCup,
        RibbonDiagramB.endColours_of] using hW
    rw [this]
    exact Module.finrank_self ℂ
  · simp [RibbonDiagramB.nestedCup, RibbonDiagramB.figure, Figure.map, Boundary.tubeFigure_snd,
      Boundary.cylinder, RibbonDiagramB.arcsFigure_point, arcFigure]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- **The value of a graph with the unit as its only colour.**  A ribbon graph without coupons in a
closed manifold, whose edges have the unit object as their colour, has no other renormalised value
than the modified trace of the identity of the unit. -/
theorem eq_of_isRenormalizedValueAt_unit
    {t : ∀ P : (isProjective V).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ} {T : InManifold V o}
    (h2 : T.coupons = ∅) (hc : ∀ e ∈ T.strands, e.2.2.2 = 𝟙_ V) {U : V} {z : ℂ}
    (h : IsRenormalizedValueAt ℂ (Iso.refl (𝟭 V)) isDualCoend_vect (𝟙 _) t 1 1 T U z) :
    ∃ hP : isProjective V (𝟙_ V), z = t ⟨𝟙_ V, hP⟩ (𝟙 _) := by
  obtain ⟨-, n, L, Tb, φ, G, κ, x, hG, hx, rfl⟩ := h
  obtain ⟨D, G', hU, hG', ⟨D', hD', hdef⟩, rfl⟩ := hx.exists_eval (fun _ => 𝟙_ V) fun _ =>
    eval_nestedCup_comp_toRightCoendLeg_unit
  have hcol : RibbonDiagramB.strandColours D.closure ⊆ {𝟙_ V} := by
    refine (RibbonDiagramB.strandColours_subset_colours_figure _).trans ?_
    rw [← hD', hdef.colours_eq]
    exact colours_subset_of_isSurgeryPresentation hG hG' hc fun _ => rfl
  have h3 : D.closure.figure.2 = ∅ := by
    rw [← hD', ← image_eq_empty (f := Prod.snd), hdef.couponColours_eq, hG'.1,
      coupons_eq_empty_of_isSurgeryPresentation hG h2, image_empty]
  have h4 := image_eq_empty.1 (union_empty_iff.1 (image_eq_empty.1 (union_empty_iff.1 h3).2)).1
  have h5 := image_eq_empty.1 (union_empty_iff.1 (image_eq_empty.1 (union_empty_iff.1 h4).1)).1
  obtain rfl : U = 𝟙_ V := hcol (RibbonDiagramB.mem_strandColours_closure D)
  refine ⟨hU, ?_⟩
  rw [one_zpow, one_zpow, one_mul, one_mul, RibbonDiagramB.VectorSpaces.eval_eq_id D ?_ h5]
  · rfl
  · intro W hW
    have : W = 𝟙_ V := hcol (Or.inr (Or.inl (Or.inl (Or.inl hW))))
    rw [this]
    exact Module.finrank_self ℂ

end VectorSpaces

end Lyubashenko
