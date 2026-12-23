/-
Tests for foams with ribbon graphs of bimodules with crossings.
-/
import Canon.DefectTQFT.Orbifold.CrossingCategory.Sanity
import Canon.DefectTQFT.Orbifold.DualGraph.Ribbonisation.Sanity
import Canon.Lemmas.DGGPR.PlainCobordism
import Canon.Lemmas.DefectTQFT.Orbifold.PointedRibbonisation
import Canon.Lemmas.DefectTQFT.Orbifold.SphereDual.Removal
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.CouponNumbers
import Canon.Lemmas.RibbonDiagram.UnitCoupons
import Canon.Lemmas.RibbonGraph.Pushdown.Drawn
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.PlainFoams
import Canon.FurtherTheorems.GeneralisedOrbifolds.Calculus.Sanity
import Canon.FurtherTheorems.GeneralisedOrbifolds.Foam
import Canon.FurtherTheorems.GeneralisedOrbifolds.PointLabel.Sanity

/-!
# Tests for foams with ribbon graphs

* A skeleton is a triangulation with the punctures of the surface at points dual to its triangles,
  of the right sign and framing.  Its points have the colour `T`, and `X ⊗ T` at a puncture `X`.
* Strands and coupons of any kind along the dual of the boundary of the 4-simplex are a ribbon
  diagram of a graph in the 3-sphere.  The 3-sphere without graph has the one with the labels of the
  datum.  The labels of the points join those of the four lines that meet there.
* All these ribbon diagrams have foams, in which the lines have the colours of their labels.
* Over `ℤ/2` a graph whose coupons are all `1` has only ribbon diagrams and foams of this kind.  With
  the inverse twist of `C_A` there are no ribbon diagrams.
-/

noncomputable section

open BordismB CategoryTheory DGGPR MonoidalCategory RibbonGraphB Set DefectTQFT
open DefectTQFT.SpecialOrbifoldDatum
open scoped Manifold

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds.FoamSanity

section Skeleta

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : SpecialOrbifoldDatum k θ} {S : DecoratedSurface D.CrossingObject}

/-- A triangle has the puncture `X` of a skeleton exactly if the surface has it at the dual point.
-/
theorem mem_puncture_iff (G : Skeleton S) {F : G.triangulation.toTriangulation.Simplex 2}
    {X : D.CrossingObject} :
    X ∈ G.puncture F ↔ dualPuncture G.triangulation F X ∈ S.marks := by
  refine ⟨fun h => G.marks_eq ▸ ⟨F, X, h, rfl⟩, fun h => ?_⟩
  rw [G.marks_eq] at h
  obtain ⟨F', X', h, e⟩ := h
  obtain rfl := triangleLine_zero_injective (congrArg MarkedPoint.pt e)
  obtain rfl : X = X' := congrArg MarkedPoint.colour e
  exact h

/-- **The triangulation determines the skeleton.** -/
theorem triangulation_injective :
    Function.Injective (Skeleton.triangulation : Skeleton S → OrderedTriangulation S.surface) := by
  rintro ⟨τ, x, h⟩ ⟨τ', x', h'⟩ (rfl : τ = τ')
  obtain rfl : x = x' := funext fun F => Option.ext fun X =>
    (mem_puncture_iff (⟨τ, x, h⟩ : Skeleton S)).trans
      (mem_puncture_iff (⟨τ, x', h'⟩ : Skeleton S)).symm
  rfl

/-- **Without punctures** the skeleta are the ordered triangulations, and all their points have the
colour `T`. -/
theorem bijective_triangulation (S : ExtendedSurface) :
    Function.Bijective fun G : Skeleton (D := D) (DecoratedSurface.ofExtended S) =>
      G.triangulation := by
  refine ⟨triangulation_injective, fun τ =>
    ⟨(⟨τ, fun _ => none, ?_⟩ : Skeleton (DecoratedSurface.ofExtended S)), rfl⟩⟩
  refine (eq_empty_of_forall_notMem fun p hp => ?_).symm
  obtain ⟨F, X, h, -⟩ := hp
  cases h

theorem surface_ofExtended {S : ExtendedSurface}
    (G : Skeleton (D := D) (DecoratedSurface.ofExtended S)) :
    G.surface = surfaceWithDualPoints D S G.triangulation := by
  have h : G.puncture = fun _ => none := funext fun F =>
    Option.eq_none_iff_forall_ne_some.2 fun X h => ((mem_puncture_iff G).1 h).elim
  obtain ⟨τ, x, hx⟩ := G
  obtain rfl : x = fun _ => none := h
  rfl

/-- The surface `S` with one puncture. -/
def pierced (S : ExtendedSurface) (p : MarkedPoint D.CrossingObject S.surface) :
    DecoratedSurface D.CrossingObject where
  toExtendedSurface := S
  marks := {p}
  finite_marks := finite_singleton p
  injOn_pt := injOn_singleton _ p

/-- **One puncture** at the point dual to a triangle: the surface has a skeleton on this
triangulation, whose points are coloured `X ⊗ T` there and `T` elsewhere. -/
theorem exists_skeleton_pierced (S : ExtendedSurface) (τ : OrderedTriangulation S.surface)
    (F : τ.toTriangulation.Simplex 2) (X : D.CrossingObject) :
    ∃ G : Skeleton (pierced S (dualPuncture τ F X)), G.triangulation = τ ∧
      G.surface.marks = insert (dualPuncture τ F (X.X ⊗ D.T))
        {p | ∃ F' ≠ F, p = dualPuncture τ F' D.T} := by
  classical
  refine ⟨⟨τ, fun F' => if F' = F then some X else none, ?_⟩, rfl, ?_⟩
  · ext p
    constructor
    · rintro rfl
      exact ⟨F, X, if_pos rfl, rfl⟩
    · rintro ⟨F', X', h, rfl⟩
      split_ifs at h with hF
      · cases h
        rw [hF]
        rfl
      · cases h
  · have h : ∀ F' : τ.toTriangulation.Simplex 2,
        dualPuncture τ F' (lineWith (if F' = F then some X else none)) =
          if F' = F then dualPuncture τ F (X.X ⊗ D.T) else dualPuncture τ F' D.T := fun F' => by
      split_ifs with h
      · rw [h]
        rfl
      · rfl
    ext p
    constructor
    · rintro ⟨F', rfl⟩
      refine (congrArg (· ∈ _) (h F')).mpr ?_
      split_ifs with h'
      exacts [Or.inl rfl, Or.inr ⟨F', h', rfl⟩]
    · rintro (rfl | ⟨F', h', rfl⟩)
      exacts [⟨F, (h F).trans (if_pos rfl)⟩, ⟨F', (h F').trans (if_neg h')⟩]

/-- **The wrong sign**: a puncture at the same point with the other sign has no skeleton on this
triangulation. -/
theorem not_exists_skeleton_pierced (S : ExtendedSurface) (τ : OrderedTriangulation S.surface)
    (p : MarkedPoint D.CrossingObject S.surface)
    (h : ∀ F X, p ≠ dualPuncture τ F X) :
    ¬ ∃ G : Skeleton (pierced S p), G.triangulation = τ := by
  rintro ⟨⟨σ, x, hx⟩, e⟩
  obtain rfl : σ = τ := e
  obtain ⟨F, X, -, e⟩ := hx.le (mem_singleton p)
  exact h F X e

end Skeleta

section Diagrams

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}
  [MonoidalCategory D.CrossingObject] [BraidedCategory D.CrossingObject]
  [RightRigidCategory D.CrossingObject] {θ' : 𝟭 D.CrossingObject ≅ 𝟭 D.CrossingObject}
  {L : (CrossingObject.forget D).LaxMonoidal} {S S' : DecoratedSurface D.CrossingObject}

/-- Graphs that are equal by graphical calculus have the same ribbon diagrams. -/
theorem isRibbonDiagram_congr {τ : OrderedTriangulation S.surface}
    {τ' : OrderedTriangulation S'.surface} {W : BordismB S.surface S'.surface}
    {R R' : CobordismGraph (S := S) (S' := S') W} {w : ℤ}
    (h : IsEqualInCalculus k θ' ⟨W, R, w⟩ ⟨W, R', w⟩) (t : BordismTriangulation W τ τ')
    {m : t.toTriangulation.Simplex 2 → D.LineLabel} {γ : t.toTriangulation.Simplex 1 → (D.A ⟶ D.A)}
    {a : t.toTriangulation.Simplex 3 → Arrow C} :
    IsRibbonDiagram θ' L ⟨W, R, w⟩ t m γ a ↔ IsRibbonDiagram θ' L ⟨W, R', w⟩ t m γ a := by
  constructor
  · rintro ⟨hL, G, line, point, x, hG, h'⟩
    exact ⟨hL, G, line, point, x,
      isEqualInCalculus_equivalence.trans (isEqualInCalculus_equivalence.symm h) hG, h'⟩
  · rintro ⟨hL, G, line, point, x, hG, h'⟩
    exact ⟨hL, G, line, point, x, isEqualInCalculus_equivalence.trans h hG, h'⟩

/-- **The labels fit together**: that of the point of a tetrahedron goes from two of its lines to the
other two, in the order of the source for its sign. -/
theorem exists_label {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
    {M : DecoratedCobordism S S'} {t : BordismTriangulation M.toBordismB τ τ'}
    {m : t.toTriangulation.Simplex 2 → D.LineLabel} {γ : t.toTriangulation.Simplex 1 → (D.A ⟶ D.A)}
    {a : t.toTriangulation.Simplex 3 → Arrow C} (h : IsRibbonDiagram θ' L M t m γ a)
    (s : t.toTriangulation.Simplex 3) :
    ∃ g : tensorList ((legFaces (t.sign s) false).map fun i => (m (s.face i)).1) ⟶
      tensorList ((legFaces (t.sign s) true).map fun i => (m (s.face i)).1), a s = Arrow.mk g := by
  obtain ⟨-, R, line, point, x, -, -, -, -, hm, -, ha⟩ := h
  obtain rfl : m = fun F => lineLabel (x F) := funext hm
  obtain ⟨c, rfl⟩ := point.surjective s
  have h := ha c
  rcases Int.units_eq_one_or (t.sign (point c)) with e | e
  · rw [e] at h ⊢
    simp only [IsPointLabel, if_true] at h
    obtain ⟨-, -, a₀, -, -, h, -⟩ := h
    exact ⟨a₀, h⟩
  · rw [e] at h ⊢
    simp only [IsPointLabel, if_neg (show (-1 : ℤˣ) ≠ 1 by decide)] at h
    obtain ⟨-, -, a₀, -, -, h, -⟩ := h
    exact ⟨a₀, h⟩

/-- **The 3-sphere without graph** is drawn on the dual of the boundary of the 4-simplex without
strands and with identities as coupons: the labels are those of the datum. -/
theorem isRibbonDiagram_sphere (hL : D.IsCanonicalStructure θ' L)
    (hθ : θ'.hom.app (𝟙_ _) = 𝟙 (𝟙_ _)) (n : ℤ) :
    IsRibbonDiagram θ' L (DecoratedCobordism.plain (S := DecoratedSurface.empty)
      (S' := DecoratedSurface.empty) rfl rfl (BordismB.sphere 2) n) SphereModel.bordism
        (fun _ => ⟨D.T, D.bimodule⟩) (D.discLabel _) (D.pointLabel _) := by
  have hnil : ∀ l : List (SphereModel.bordism.toTriangulation.Simplex 2),
      l.filterMap (fun _ => (none : Option D.CrossingObject)) = [] := fun l => by simp
  have hid : ∀ {X Y : D.CrossingObject} (h : X = 𝟙_ _) (h' : X = Y),
      Arrow.mk (eqToHom h') = Arrow.mk (𝟙 (𝟙_ D.CrossingObject)) := by
    rintro _ _ rfl rfl
    rfl
  obtain ⟨K, line, point, hA, hl, -, hc⟩ := SphereDual.exists_isAlongDual_inSphere
    (C := D.CrossingObject) (fun _ => none) ∅ ∅
      fun s => eqToHom (congrArg tensorList ((hnil _).trans (hnil _).symm))
  have hf : ∀ c, Arrow.mk (K.colouring.coupon c) = Arrow.mk (𝟙 (𝟙_ D.CrossingObject)) := fun c =>
    (hc c).trans (hid (congrArg tensorList (hnil _)) _)
  obtain ⟨E, Λ, hΛ, hdef⟩ := Diagram.exists_isDeformableTo_drawn (X := FreeMonoidalCategory.unit)
    (Y := FreeMonoidalCategory.unit) K
  have hE : RibbonDiagramB.eval θ' E = 𝟙 (𝟙_ D.CrossingObject) := by
    refine RibbonDiagramB.eval_eq_id_of_unit_coupons θ' hθ E ?_ ?_
    · rw [← hΛ]
      refine eq_empty_of_forall_notMem fun z hz => ?_
      have hz' : z.2.2.2 ∈ K.figure.colours := hdef.colours_eq.ge ⟨z, hz, rfl⟩
      rw [Diagram.colours_figure_eq_range] at hz'
      obtain ⟨ρ, -⟩ := hz'
      cases hl ρ
    · rw [← RibbonDiagramB.arrows_figure, ← hΛ]
      intro g hg
      obtain ⟨_, ⟨c, rfl⟩, rfl⟩ := hdef.couponColours_eq.ge hg
      exact hf c
  refine isRibbonDiagram_plain hL (R := SphereDual.inSphere ∅ ∅ K) (line := line) (point := point)
    ⟨BordismB.Equiv.refl _, ?_⟩ hA ⟨fun ρ => by cases hl ρ⟩ hf
  have h0 : (RibbonDiagramB.id FreeMonoidalCategory.unit :
      RibbonDiagramB D.CrossingObject _ _).figure = (∅, ∅) :=
    (Boundary.cylinder_eq_bot_iff Boundary.empty).2 rfl
  have := CalculusSanity.sum_closed_mem (S := DecoratedSurface.empty) (S' := DecoratedSurface.empty)
    (W := BordismB.sphere 2) (β := FurtherTheory.DualSphere.chart)
    ⟨FurtherTheory.DualSphere.contMDiff_chart, FurtherTheory.DualSphere.preserves_chart,
      FurtherTheory.DualSphere.injective_chart.injOn⟩ (k := k) (θ := θ') ![1, -1]
    ![Diagram.void rfl rfl, K] ![RibbonDiagramB.id FreeMonoidalCategory.unit, E]
    (Fin.forall_fin_two.2 ⟨⟨_, (Diagram.void_figure rfl rfl).trans h0.symm, .refl _⟩, Λ, hΛ,
      hdef.symm⟩) (by
        rw [Fin.sum_univ_two]
        exact (congrArg₂ (· + ·) (one_smul k _) ((neg_smul (1 : k) _).trans (congrArg Neg.neg
          ((one_smul k _).trans hE)))).trans (add_neg_cancel (𝟙 (𝟙_ D.CrossingObject))))
    ![CobordismGraph.withoutRibbons rfl rfl _, SphereDual.inSphere ∅ ∅ K]
    (Fin.forall_fin_two.2 ⟨(CobordismGraph.figure_withoutRibbons rfl rfl _).trans
      ((congrArg (Figure.image _ _) (Diagram.void_figure rfl rfl)).trans
        (Figure.image_empty _)).symm, CalculusSanity.figure_eq_image _ univ_nonempty rfl rfl⟩) n
  rw [Fin.sum_univ_two] at this
  refine (congrArg (· ∈ _) ?_).mp this
  simp [sub_eq_add_neg, DecoratedCobordism.plain]

/-- Every coupon of `C_A` that joins the strands at the point of a tetrahedron has a label there. -/
theorem exists_isPointLabel (hL : D.IsCanonicalStructure θ' L) (ε : ℤˣ)
    (x : Fin 4 → Option D.CrossingObject)
    (f : tensorList ((legFaces ε false).filterMap x) ⟶
      tensorList ((legFaces ε true).filterMap x)) :
    ∃ a, IsPointLabel L ε x (Arrow.mk f) a := by
  have key : ∀ i j : Fin 4, [i, j].filterMap x = (x i).toList ++ (x j).toList := fun i j => by
    cases hi : x i <;> cases hj : x j <;> simp [hi, hj]
  have conj : ∀ {X Y X' Y' : D.CrossingObject} (h : X' = X) (h' : Y = Y') (g : X ⟶ Y),
      Arrow.mk (eqToHom h ≫ g ≫ eqToHom h') = Arrow.mk g := by
    rintro X Y _ _ rfl rfl g
    simp
  rcases Int.units_eq_one_or ε with rfl | rfl
  · have e1 : tensorList ((legFaces 1 false).filterMap x) = _ := congrArg tensorList (key 2 0)
    have e2 : tensorList ((legFaces 1 true).filterMap x) = _ := congrArg tensorList (key 1 3)
    obtain ⟨a, ha, -⟩ := (existsUnique_isPointLabel hL x).1
      ((mergeUnits (x 2) (x 0)).hom ≫ (eqToHom e1.symm ≫ f ≫ eqToHom e2) ≫
        (mergeUnits (x 1) (x 3)).inv)
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc,
      conj] at ha
    exact ⟨a, ha⟩
  · have e1 : tensorList ((legFaces (-1) false).filterMap x) = _ := congrArg tensorList (key 1 3)
    have e2 : tensorList ((legFaces (-1) true).filterMap x) = _ := congrArg tensorList (key 2 0)
    obtain ⟨a, ha, -⟩ := (existsUnique_isPointLabel hL x).2
      ((mergeUnits (x 1) (x 3)).hom ≫ (eqToHom e1.symm ≫ f ≫ eqToHom e2) ≫
        (mergeUnits (x 2) (x 0)).inv)
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc,
      conj] at ha
    exact ⟨a, ha⟩

/-- **Any strands and coupons** that fit together along the dual of the boundary of the 4-simplex
form the ribbon diagram of a graph in the 3-sphere. -/
theorem exists_isRibbonDiagram (hL : D.IsCanonicalStructure θ' L)
    (x : SphereModel.bordism.toTriangulation.Simplex 2 → Option D.CrossingObject)
    (f : ∀ s : SphereModel.bordism.toTriangulation.Simplex 3,
      tensorList ((legFaces (SphereModel.bordism.sign s) false).filterMap fun i => x (s.face i)) ⟶
        tensorList ((legFaces (SphereModel.bordism.sign s) true).filterMap fun i => x (s.face i)))
    (n : ℤ) : ∃ G a, IsRibbonDiagram (S := DecoratedSurface.empty) (S' := DecoratedSurface.empty) θ'
      L ⟨BordismB.sphere 2, G, n⟩ SphereModel.bordism (fun F => lineLabel (x F)) (D.discLabel _) a ∧
        ∀ s, IsPointLabel L (SphereModel.bordism.sign s) (fun i => x (s.face i)) (Arrow.mk (f s))
          (a s) := by
  have hx : ∀ (s : SphereModel.bordism.toTriangulation.Simplex 3) top,
      ((legFaces (SphereModel.bordism.sign s) top).map s.face).filterMap x =
        (legFaces (SphereModel.bordism.sign s) top).filterMap fun i => x (s.face i) := fun s top =>
    List.filterMap_map
  have conj : ∀ {X Y X' Y' : D.CrossingObject} (h : X' = X) (h' : Y = Y') (g : X ⟶ Y),
      Arrow.mk (eqToHom h ≫ g ≫ eqToHom h') = Arrow.mk g := by
    rintro X Y _ _ rfl rfl g
    simp
  obtain ⟨G, line, point, h1, h2, h3, h4⟩ := SphereDual.exists_isAlongDual x ∅ ∅ fun s =>
    eqToHom (congrArg tensorList (hx s false)) ≫ f s ≫
      eqToHom (congrArg tensorList (hx s true).symm)
  choose a ha using fun s => exists_isPointLabel hL (SphereModel.bordism.sign s)
    (fun i => x (s.face i)) (f s)
  exact ⟨G, a, ⟨hL, G, line, point, x, isEqualInCalculus_equivalence.refl _, h1, fun ρ => h2 ρ, h3,
    fun _ => rfl, fun _ => rfl, fun c => ((h4 c).trans (conj _ _ (f _))).symm ▸ ha (point c)⟩, ha⟩

/-- **Every ribbon diagram in the 3-sphere has a foam**, on the dual of the boundary of the
4-simplex. In it the line dual to a triangle has the colour of its label. -/
theorem exists_isFoamification
    {R : CobordismGraph (S := DecoratedSurface.empty) (S' := DecoratedSurface.empty)
      (BordismB.sphere 2)} {n : ℤ}
    {m : SphereModel.bordism.toTriangulation.Simplex 2 → D.LineLabel}
    {γ : SphereModel.bordism.toTriangulation.Simplex 1 → (D.A ⟶ D.A)}
    {a : SphereModel.bordism.toTriangulation.Simplex 3 → Arrow C}
    (h : IsRibbonDiagram (S := DecoratedSurface.empty) (S' := DecoratedSurface.empty) θ' L
      ⟨BordismB.sphere 2, R, n⟩ SphereModel.bordism m γ a)
    (G G' : Skeleton (D := D) DecoratedSurface.empty)
    (hG : G.triangulation = EmptyModel.triangulation _)
    (hG' : G'.triangulation = EmptyModel.triangulation _) :
    ∃ t Γ, IsFoamification θ' L (G := G) (G' := G') ⟨BordismB.sphere 2, R, n⟩ t Γ ∧
      ∀ F, ∃ z ∈ Γ.figure.1, z.2.2.2 = (m F).1 := by
  obtain ⟨τ, y, hy⟩ := G
  obtain ⟨τ', y', hy'⟩ := G'
  obtain rfl : τ = _ := hG
  obtain rfl : τ' = _ := hG'
  choose b hb using exists_label h
  obtain rfl : a = fun s => Arrow.mk (b s) := funext hb
  obtain ⟨Γ, hΓ⟩ := SphereDual.exists_isRibbonisation D _ _ m γ b
  exact ⟨SphereModel.bordism, Γ, ⟨m, γ, _, h, hΓ⟩, RibbonisationSanity.exists_line_of_triangle hΓ⟩

end Diagrams

section Numbers

open TensorCat TensorCat.Pointed PointedLines SpecialDatumSanity
open CrossingCategorySanity (lineObject)

attribute [local instance] FrobeniusObj.instTensorUnit Pointed.fact_prime_seven
  PointedLines.monoidal PointedLines.braided PointedLines.rigid

variable {G : Type u} [AddCommGroup G] {b : Bicharacter G (ZMod 2)} {g : G} {c : (ZMod 2)ˣ}

/-- The numbers of the morphisms of `C_A` over `ℤ/2`. -/
theorem isNumbering : IsNumbering fun f : Arrow (Cat b g c) => scalar f.hom.1 where
  id _ := rfl
  comp f f' := scalar_comp' f f'
  tensor f f' := scalar_pair f f'
  add _ _ := rfl

/-- Over `ℤ/2` the label of a point has the number of its coupon. -/
theorem scalar_label {ε : ℤˣ} {x : Fin 4 → Option (Cat b g c)} {f : Arrow (Cat b g c)}
    {a : Arrow (Pointed b)} (h : IsPointLabel lax ε x f a) : scalar a.hom = scalar f.hom.1 := by
  have hu : ∀ u : (ZMod 2)ˣ, (u : ZMod 2) = 1 := by decide
  have hx : x = fun i => ((x i).map fun X => X.X.deg).map (lineObject b g c) := funext fun i => by
    cases hi : x i with
    | none => rfl
    | some X => exact congrArg some (eq_of_deg_eq rfl)
  rw [hx] at h
  rcases Int.units_eq_one_or ε with rfl | rfl
  · have h1 : scalar (pointedDatum b g c).alpha = (1 : ZMod 2) :=
      (CrossingCategorySanity.scalar_datum_alpha b g c).trans (hu _)
    rw [scalar_label_pos h, h1, hu, mul_one, mul_one]
  · have h1 : scalar (pointedDatum b g c).alphaBar = (1 : ZMod 2) :=
      (show _ = ((b.toFun g g * (c ^ 2)⁻¹ : (ZMod 2)ˣ) : ZMod 2) from rfl).trans (hu _)
    rw [scalar_label_neg h, h1, hu, hu, mul_one, mul_one, mul_one]

/-- **The wrong twist**: over `ℤ/7` there are no ribbon diagrams with the inverse of the twist of
`C_A`. -/
theorem not_isRibbonDiagram_inverseTwist
    {S S' : DecoratedSurface (Cat bicharThree 1 1)} {τ : OrderedTriangulation S.surface}
    {τ' : OrderedTriangulation S'.surface} {M : DecoratedCobordism S S'}
    {t : BordismTriangulation M.toBordismB τ τ'}
    {m : t.toTriangulation.Simplex 2 → (pointedDatum bicharThree 1 1).LineLabel}
    {γ : t.toTriangulation.Simplex 1 →
      ((pointedDatum bicharThree 1 1).A ⟶ (pointedDatum bicharThree 1 1).A)}
    {a : t.toTriangulation.Simplex 3 → Arrow (Pointed bicharThree)} :
    ¬ IsRibbonDiagram (autOfUnits fun h => (bicharThree.quadratic h)⁻¹) lax M t m γ a := fun h =>
  CrossingCategorySanity.not_isCanonicalStructure_inverseTwist h.1

/-- **What is no ribbon diagram**: over `ℤ/2` a graph whose coupons are all `1` has only ribbon
diagrams in which the labels of the points are `1`, too. -/
theorem scalar_label_eq_one {S S' : DecoratedSurface (Cat b g c)}
    {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
    {M : DecoratedCobordism S S'} {t : BordismTriangulation M.toBordismB τ τ'}
    {m : t.toTriangulation.Simplex 2 → (pointedDatum b g c).LineLabel}
    {γ : t.toTriangulation.Simplex 1 → ((pointedDatum b g c).A ⟶ (pointedDatum b g c).A)}
    {a : t.toTriangulation.Simplex 3 → Arrow (Pointed b)}
    (h : IsRibbonDiagram (twist b g c) lax M t m γ a)
    (hM : IsOne (fun f : Arrow (Cat b g c) => scalar f.hom.1) M.graph.figure)
    (s : t.toTriangulation.Simplex 3) : scalar (a s).hom = 1 := by
  obtain ⟨-, R, line, point, x, hR, -, -, -, -, -, ha⟩ := h
  obtain ⟨i, rfl⟩ := point.surjective s
  rw [scalar_label (ha i)]
  exact isOne_figure_iff.1 (isOne_of_isEqualInCalculus isNumbering hR hM) i

/-- The foams of such a graph have coupons of the product `1`. -/
theorem prod_coupon_eq_one {S S' : DecoratedSurface (Cat b g c)} {G₁ : Skeleton S}
    {G₂ : Skeleton S'} {M : DecoratedCobordism S S'}
    {t : BordismTriangulation M.toBordismB G₁.triangulation G₂.triangulation}
    {Γ : CobordismGraph (S := G₁.surface) (S' := G₂.surface) M.toBordismB}
    (h : IsFoamification (twist b g c) lax M t Γ)
    (hM : IsOne (fun f : Arrow (Cat b g c) => scalar f.hom.1) M.graph.figure) :
    ∏ i, scalar (Γ.diagram.colouring.coupon i) = 1 := by
  obtain ⟨m, γ, a, h, hΓ⟩ := h
  have hγ : γ = (pointedDatum b g c).discLabel t := by
    obtain ⟨-, _, _, _, _, -, -, -, -, -, hγ, -⟩ := h
    exact funext hγ
  have hu : ∀ u : (ZMod 2)ˣ, (u : ZMod 2) = 1 := by decide
  refine (prod_scalar_coupon (hγ ▸ hΓ)).trans ?_
  rw [Finset.prod_eq_one fun s _ => scalar_label_eq_one h hM s, Finset.prod_eq_one fun e _ => ?_,
    mul_one]
  rw [scalar_discLabel, hu, one_pow]

end Numbers

end FurtherTheorems.GeneralisedOrbifolds.FoamSanity

end
