/-
The ribbon graphs of a dual foam with skeleta have the map of its ribbonisations.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.GraphValue
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.Proofs.Assembly
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.Proofs.DrawnIn
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.Proofs.DualCubes
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.Proofs.Recoloured

/-!
# The maps of the ribbon graphs of foams with skeleta

The ribbonisation of a foam is its ribbon graph with the lines of skeleta of its discs as further
ribbons (`DefectTQFT.SpecialOrbifoldDatum.IsSkeletonGraph`).  For a foam dual to a triangulation
there is such a graph for all admissible skeleta, and its map in a Reshetikhin–Turaev theory is that
of the ribbonisations in the sense of `DefectTQFT.SpecialOrbifoldDatum.IsRibbonisation`.

## Main results

* `DefectTQFT.exists_isSkeletonGraph`: ribbon graphs with any admissible skeleta.
* `DefectTQFT.SpecialOrbifoldDatum.IsSkeletonGraph.isRibbonisationBy`: their value by graphical
  calculus.
* `DefectTQFT.isSkeletonGraph_map_eq_isRibbonisation`: their map is that of the ribbonisations.
-/

open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set RibbonDiagramB
open FurtherTheorems.GeneralisedOrbifolds
open Supplements (surfaceWithPunctures)
open scoped Manifold

noncomputable section

universe w v u

namespace DefectTQFT

section Lines

variable {X Y : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y} {τ : OrderedTriangulation X}
  {τ' : OrderedTriangulation Y} {t : BordismTriangulation W τ τ'}

/-- A line begins at a point if and only if the sign there is negative. -/
theorem lineBegins_iff {s : t.toTriangulation.Simplex 3} {i : Fin 4} :
    LineBegins t s i ↔ t.sign s * (-1) ^ (i : ℕ) = -1 := by
  unfold LineBegins
  obtain h | h := Int.units_eq_one_or (t.sign s) <;> rw [h] <;> fin_cases i <;> decide

/-- A line that does not end at an end of the bordism runs from one point to another. -/
theorem isInnerLine_of_notMem_endFaces {F : t.toTriangulation.Simplex 2} (hF : F.1 ∉ t.endFaces) :
    IsInnerLine t F := by
  obtain ⟨σ, σ', -, hall, hsign⟩ := t.exists_pair_of_notMem_endFaces F hF
  obtain ⟨i, hi⟩ := TriangulationB.Simplex.exists_face_eq ((hall σ).2 (Or.inl rfl))
  obtain ⟨j, hj⟩ := TriangulationB.Simplex.exists_face_eq ((hall σ').2 (Or.inr rfl))
  have h := hsign i j (congrArg Subtype.val hi) (congrArg Subtype.val hj)
  obtain h' | h' := Int.units_eq_one_or (t.sign σ * (-1) ^ (i : ℕ))
  · refine ⟨⟨σ', j, hj, lineBegins_iff.2 ?_⟩, σ, i, hi, fun hb => ?_⟩
    · rw [← neg_eq_iff_eq_neg.2 h, h']
    · rw [lineBegins_iff.1 hb] at h'
      exact absurd h' (by decide)
  · refine ⟨⟨σ, i, hi, lineBegins_iff.2 h'⟩, σ', j, hj, fun hb => ?_⟩
    rw [lineBegins_iff.1 hb, h'] at h
    exact absurd h (by decide)

/-- No strands run along the lines that end at the ends of the bordism. -/
theorem strands_eq_zero {K : ∀ e, DiscSkeleton t e} (hK : ∀ e, (K e).IsAdmissible)
    {F : t.toTriangulation.Simplex 2} (hF : ¬IsInnerLine t F) :
    (fun j => (K (F.face j)).strands F) = fun _ => 0 :=
  funext fun _ => (hK _).strands_eq_zero F
    (not_not.1 fun h => hF (isInnerLine_of_notMem_endFaces h))

end Lines

section Rows

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Isomorphisms of four lines, side by side. -/
@[reassoc]
theorem rowMap_inv_comp_hom {R R' : Fin 4 → FreeMonoidalCategory (C × Bool)}
    (w : ∀ i, RibbonDiagramB.obj (R i) ≅ RibbonDiagramB.obj (R' i)) (side : Bool) :
    rowMap (fun i => (w i).inv) side ≫ rowMap (fun i => (w i).hom) side = 𝟙 _ := by
  cases side
  exacts [((w 2) ⊗ᵢ (w 0)).inv_hom_id, ((w 1) ⊗ᵢ (w 3)).inv_hom_id]

variable {A : C} [FrobeniusObj A] {X Y : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y}
  {τ : OrderedTriangulation X} {τ' : OrderedTriangulation Y} {t : BordismTriangulation W τ τ'}

/-- The ribbon graph at a tetrahedron does not depend on the names of the numbers of strands. -/
theorem arrow_graph_cornersAt (K : ∀ e, DiscSkeleton t e) (s : t.toTriangulation.Simplex 3)
    (β : Fin 4 → Fin 4 → (A ⟶ A)) (L : Fin 4 → RibbonLine A)
    (f : lineProduct (fun i => (L i).row) (!decide (t.sign s = 1)) ⟶
      lineProduct (fun i => (L i).row) (decide (t.sign s = 1))) :
    Arrow.mk ((cornersAt K s).graph β L f) = Arrow.mk ((skeletonCorners K s).graph β L f) := by
  have key {x y : Fin 4 → Fin 3 → ℕ} {positive : Bool} (c : SkeletonCorners positive x) (h : x = y)
      (f : lineProduct (fun i => (L i).row) (!positive) ⟶
        lineProduct (fun i => (L i).row) positive) :
      Arrow.mk ((c.cast h).graph β L f) = Arrow.mk (c.graph β L f) := by
    subst h
    rfl
  exact key _ _ _

end Rows

section Main

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}
  {R R' : DGGPR.DecoratedSurface C} {W : BordismB R.surface R'.surface}
  {τ : OrderedTriangulation R.surface} {τ' : OrderedTriangulation R'.surface}
  {t : BordismTriangulation W τ τ'} {K : ∀ e, DiscSkeleton t e}
  {m : t.toTriangulation.Simplex 2 → D.LineLabel}
  {γ : t.toTriangulation.Simplex 1 → (D.A ⟶ D.A)} {a : PointMaps t fun F => (m F).1}
  {G : DGGPR.CobordismGraph (S := R) (S' := R') W}

/-- **The ribbon graph of a foam with admissible skeleta** is a ribbonisation by these skeleta: by
graphical calculus the skeleta near each point become one coupon. -/
theorem SpecialOrbifoldDatum.IsSkeletonGraph.isRibbonisationBy (hK : ∀ e, (K e).IsAdmissible)
    (h : D.IsSkeletonGraph t K m γ a G) : D.IsRibbonisationBy t K m γ a G := by
  obtain ⟨ball, tube, Γ, P, ⟨hc, ⟨line, point, hd, hM, -⟩, hΓ⟩, hP, hG, ho⟩ := h
  have hs {F} (hF : ¬IsInnerLine t F) := strands_eq_zero hK hF
  obtain ⟨G', line', point', hd', hM', hf', hG', ho'⟩ := hΓ.exists_isAlongDual hc hd hM
    (M' := drawnColour K m) (fun F hF => by rw [drawnColour, hs hF])
    (skeletonMaps θ K (fun F => D.actedLine (m F)) γ a)
  let r : TensorCat.RibbonStructure C := ⟨θ, D.isRibbon⟩
  let w (F : t.toTriangulation.Simplex 2) := rowIso r (D.actedLine (m F))
    fun j => (K (F.face j)).strands F
  obtain ⟨G₂, hG₂, ho₂, h₂⟩ := hG'.exists_pictures k θ hc P (fun F => (w F).hom)
    (fun F => (w F).inv) fun F hF => by
      have key (L : ActedLine D.A) {x} (hx : x = fun _ => 0) :
          ∃ h : L.ribbonLine.rowWith x = .of (L.colour x, true),
            (rowIso r L x).hom = eqToHom (congrArg RibbonDiagramB.obj h) ∧
            (rowIso r L x).inv = eqToHom (congrArg RibbonDiagramB.obj h.symm) := by
        subst hx
        exact ⟨rfl, rfl, rfl⟩
      exact key _ (hs hF)
  have hfig : G₂.figure = G.figure := hG₂.figure_eq hG (ho₂.trans (ho'.trans ho.symm))
  refine ⟨G', line', point', hd', hM', fun c => (hf' c).trans
    (arrow_skeletonMaps K (fun F => D.actedLine (m F)) γ a _),
    isEqualInCalculus_equivalence.trans (isEqualInCalculus_of_figure_eq hfig.symm 0)
      (isEqualInCalculus_equivalence.symm (h₂ (fun F => (w F).hom_inv_id) (fun s => ?_) 0))⟩
  have h := (cornersAt K s).eval_comp_rowMap r
    (fun i j => if h : i < j then γ (s.edge i j h) else 𝟙 _)
    (fun i => D.isMultimodule_actedLine (m (s.face i))) D.symmetric (a s) (P s)
    ((Arrow.mk_inj _ _).1 ((hP s).trans (arrow_graph_cornersAt K s _ _ _).symm))
  rw [h]
  exact rowMap_inv_comp_hom_assoc (R' := fun i => .of (drawnColour K m (s.face i), true))
    (fun i => w (s.face i)) _ _

end Main

section Exists

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}
  {S S' : BordismB.ExtendedSurface} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
  {t : BordismTriangulation W τ τ'} {M₀ : τ.toTriangulation.Simplex 2 → C}
  {M₁ : τ'.toTriangulation.Simplex 2 → C} {K : ∀ e, DiscSkeleton t e}
  {m : t.toTriangulation.Simplex 2 → D.LineLabel}
  {γ : t.toTriangulation.Simplex 1 → (D.A ⟶ D.A)} {a : PointMaps t fun F => (m F).1}

/-- **A foam has a ribbon graph with any admissible skeleta**, if its lines have the colours of the
points at the two ends of the bordism. -/
theorem exists_isSkeletonGraph (hK : ∀ e, (K e).IsAdmissible)
    (h₀ : ∀ s F, F.1 = s.1.image t.inVertex → M₀ s = (m F).1)
    (h₁ : ∀ s F, F.1 = s.1.image t.outVertex → M₁ s = (m F).1) :
    ∃ G : DGGPR.CobordismGraph (S := surfaceWithPunctures S τ M₀)
        (S' := surfaceWithPunctures S' τ' M₁) W,
      D.IsSkeletonGraph (R := surfaceWithPunctures S τ M₀)
        (R' := surfaceWithPunctures S' τ' M₁) t K m γ a G := by
  obtain ⟨Γ, line, point, ball, tube, hd, hM, hf, hc, hΓ⟩ := exists_areDualCubes t a h₀ h₁
  choose P hP using fun s => GraphCat.Hom.mk_surjective ((cornersAt K s).graph
    (fun i j => if h : i < j then γ (s.edge i j h) else 𝟙 _)
    (fun i => (D.actedLine (m (s.face i))).ribbonLine) (pointGraph _ (a s)))
  obtain ⟨G, hG, ho⟩ := hΓ.exists_pictures_of_eq (S := surfaceWithPunctures S τ M₀)
    (S' := surfaceWithPunctures S' τ' M₁) hc (R := fun F =>
      (D.actedLine (m F)).ribbonLine.rowWith fun j => (K (F.face j)).strands F) P fun F hF => by
    rw [strands_eq_zero hK hF]
    rfl
  exact ⟨G, ball, tube, Γ, P, ⟨hc, ⟨line, point, hd, hM, hf⟩, hΓ⟩,
    fun s => (congrArg Arrow.mk (hP s)).trans (arrow_graph_cornersAt K s _ _ _), hG, ho⟩

end Exists

section Map

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} {D : SpecialOrbifoldDatum k θ}
  {S S' : BordismB.ExtendedSurface} {τ : OrderedTriangulation S.surface}
  {τ' : OrderedTriangulation S'.surface} {M₀ : τ.toTriangulation.Simplex 2 → C}
  {M₁ : τ'.toTriangulation.Simplex 2 → C}
  {W : BordismB (surfaceWithPunctures S τ M₀).surface (surfaceWithPunctures S' τ' M₁).surface}
  {t : BordismTriangulation W τ τ'} {m : t.toTriangulation.Simplex 2 → D.LineLabel}
  {γ : t.toTriangulation.Simplex 1 → (D.A ⟶ D.A)} {a : PointMaps t fun F => (m F).1}

/-- **The ribbon graphs of a foam with skeleta have the map of its ribbonisations.**  Every disc has
an admissible skeleton.  For any choice of such skeleta the foam has a ribbon graph with them if and
only if it has a ribbonisation, and then all these graphs and all ribbonisations have the same map
in a Reshetikhin–Turaev theory. -/
theorem isSkeletonGraph_map_eq_isRibbonisation (hθ : TensorCat.IsModular k θ)
    (hd : d ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ d) (hγ : ∀ e, IsCentralEnd (γ e))
    (ha : ∀ s : t.toTriangulation.Simplex 3,
      IsPointLabel (fun i => D.actedLine (m (s.face i))) (a s)) :
    (∃ K : ∀ e, DiscSkeleton t e, ∀ e, (K e).IsAdmissible) ∧
    ∀ K : ∀ e, DiscSkeleton t e, (∀ e, (K e).IsAdmissible) →
      ((∃ G, D.IsSkeletonGraph t K m γ a G) ↔
        ∃ Γ, D.IsRibbonisation t m γ (fun s => Arrow.mk (a s)) Γ) ∧
      ∀ G Γ, D.IsSkeletonGraph t K m γ a G →
        D.IsRibbonisation t m γ (fun s => Arrow.mk (a s)) Γ →
          ∀ n : ℤ, Z.map ⟨W, G, n⟩ = Z.map ⟨W, Γ, n⟩ := by
  refine ⟨Classical.skolem.1 DiscSkeleton.exists_isAdmissible, fun K hK => ⟨⟨?_, ?_⟩,
    fun G Γ hG hΓ n => map_eq_of_isRibbonisationBy hθ hd Z hK hγ ha (hG.isRibbonisationBy hK) hΓ n⟩⟩
  · rintro ⟨G, hG⟩
    exact exists_isRibbonisation_of_isRibbonisationBy hK (hG.isRibbonisationBy hK)
  · rintro ⟨Γ, Γ', line, point, -, -, -, h, hM, -⟩
    exact exists_isSkeletonGraph hK
      (fun s F hF => (colour_eq_in (M := fun F => (m F).1) h hM F s hF).symm)
      fun s F hF => (colour_eq_out (M := fun F => (m F).1) h hM F s hF).symm

end Map

end DefectTQFT

end
