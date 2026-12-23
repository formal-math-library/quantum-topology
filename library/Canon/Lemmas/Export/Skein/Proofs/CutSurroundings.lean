/-
Diagrams pictured in a cube as drawings of expressions with common surroundings.
-/
import Canon.Lemmas.Export.Skein.CutSurroundings.DualRow
import Canon.Lemmas.Export.Skein.CutSurroundings.SlabBand
import Canon.Lemmas.Export.Skein.CutSurroundings.SlabTensor
import Canon.Lemmas.Export.Skein.DeformedStack
import Canon.Lemmas.Export.Skein.DeformedTensor
import Canon.Lemmas.RibbonGraph.RowJoin
import Canon.RibbonGraph.EmptyBoundary
import Canon.Lemmas.RibbonGraph.Pushdown.Drawn
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.PictureValue

/-!
# Common surroundings of parts in a cube

Closed diagrams that agree outside a cube and show parts between two rows in it deform into
drawings of expressions that differ only in the expressions of the parts: the cube becomes a slab
of vertical ribbons and a small box between common diagrams, the slab a juxtaposition, and the
vertical ribbons are turned round into the turned row of the source of the parts.

## Main results

* `Export.exists_diagrams_around_part`: the juxtapositions between common diagrams.
* `Export.exists_surroundings`: the common expressions, for parts between any rows.
* `Export.exists_drawn_surroundings`: the same with the turned row of the source of the parts.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB

universe v u

noncomputable section

namespace Export

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **Parts between common diagrams.**  Diagrams between centred boundaries that agree outside a
cube deform into stacks of one diagram, juxtapositions of one object of centred vertical ribbons
with their parts, and one diagram. -/
theorem exists_diagrams_around_part {A B X Y : Boundary C} (hA : A.IsCentred) (hB : B.IsCentred)
    {n : ℕ} (i₀ : Fin n) (T : Fin n → Diagram A B) (E : Fin n → Diagram X Y)
    {ε : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ}
    (h : SurfaceDiagram.IsCubePicture ε (fun i => (E i).figure) fun i => (T i).toSurface) :
    ∃ (P : Boundary C) (F : Diagram P P) (H : Fin n → Diagram (P.tensor X) (P.tensor Y))
      (a : Diagram A (P.tensor X)) (b : Diagram (P.tensor Y) B) (T' : Fin n → Diagram A B),
      F.IsVertical ∧ (∀ i, F.IsTensor (E i) (H i)) ∧ (∀ i, (T i).IsDeformableTo (T' i)) ∧
      ∀ i, (T' i).toHom ℤ = RibbonCat.stackHom ℤ (a.toHom ℤ)
        (RibbonCat.stackHom ℤ ((H i).toHom ℤ) (b.toHom ℤ)) := by
  obtain ⟨c₀, s, T₁, hs, hT₁, hpic⟩ := Diagram.exists_affineBox_picture T E h
  obtain ⟨l, u, S₂, hl, hlu, hu, hiso, hpic₂, hfree⟩ := hpic.exists_free_band
    (fun i w hw q => by obtain ⟨d, rfl⟩ := hw; exact (E i).plaque_mem_openCube d q q.2) i₀
    (show c₀.2 < c₀.2 + s / 4 by linarith)
  choose T₂ hT₂ using fun i => Diagram.surfaceEquiv.surjective (S₂ i)
  obtain rfl : S₂ = fun i => (T₂ i).toSurface := funext fun i => (hT₂ i).symm
  obtain ⟨Q, hc₀, hQ, hband⟩ := exists_diagrams_around_slab ℤ T₂ E hpic₂ i₀ hs hl hlu hu hfree
  obtain ⟨P, F, s₀, -, hF, hs₀, htensor⟩ := exists_diagrams_tensor_of_slab ℤ Q hc₀ hQ
  obtain ⟨σ, hσ, A', B', L, R, S, hA', hB', hS, T₃, hT₃, hTS⟩ := hband s₀ hs₀
  obtain ⟨H, a, b, hH, hSH⟩ := htensor σ hσ E S hA' hB' hS
  obtain ⟨L', hL'⟩ := L.exists_isStack a
  obtain ⟨R', hR'⟩ := b.exists_isStack R
  refine ⟨P, F, H, L', R', T₃, hF, hH, fun i => ?_, fun i => ?_⟩
  · exact ((hT₁ i).trans ((Diagram.isomorphic_of_toSurface (hiso i)).isDeformableTo hA
      hB)).trans
      (hT₃ i)
  · rw [hTS i, hSH i, ← RibbonCat.stackHom_toHom ℤ hL', ← RibbonCat.stackHom_toHom ℤ hR']
    simp only [RibbonCat.stackHom_assoc]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The dual of the boundary of a row is the boundary of a row. -/
theorem exists_boundary_eq_dual : ∀ X : FreeMonoidalCategory (C × Bool),
    ∃ R : FreeMonoidalCategory (C × Bool), boundary R = (boundary X).dual
  | .of e => ⟨.of (e.1, !e.2), (dual_point_eq e).symm⟩
  | .unit => ⟨.unit, dual_empty_eq.symm⟩
  | .tensor X Y => by
    obtain ⟨R, hR⟩ := exists_boundary_eq_dual X
    obtain ⟨S, hS⟩ := exists_boundary_eq_dual Y
    exact ⟨.tensor R S, (congrArg₂ Boundary.tensor hR hS).trans (dual_tensor_eq _ _).symm⟩

attribute [local instance] RibbonCat.monoidalCategory RibbonCat.braidedCategory
  RibbonCat.rightRigidCategory

/-- **Common expressions around parts.**  Closed diagrams that agree outside a cube, with parts
in it between the rows `X` and `Y` that deform into drawings of the expressions `D i`, deform into
drawings of `b ∘ (D i ⊗ id) ∘ a` for two expressions `b` and `a` of their own. -/
theorem exists_drawn_surroundings_of_iso {n : ℕ} (i₀ : Fin n)
    (G : Fin n → Diagram (∅ : Boundary C) ∅) {X Y R : FreeMonoidalCategory (C × Bool)}
    (u : Iso (C := RibbonCat ℤ C) (boundary R) (boundary X).dual)
    (hu : IsDiagramHom u.hom) (hu' : IsDiagramHom u.inv)
    {ε : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ} (D : Fin n → RibbonDiagramB C X Y)
    (E E' : Fin n → Diagram (boundary X) (boundary Y))
    (hE : ∀ i, (E i).IsDeformableTo (E' i)) (hE' : ∀ i, (E' i).figure = (D i).figure)
    (h : SurfaceDiagram.IsCubePicture ε (fun i => (E i).figure) fun i => (G i).toSurface) :
    ∃ (b : RibbonDiagramB C .unit (X.tensor R)) (a : RibbonDiagramB C (Y.tensor R) .unit),
      ∀ i, ∃ G' : Diagram (∅ : Boundary C) ∅,
        G'.figure = ((b.comp ((D i).tensor (RibbonDiagramB.id _))).comp a).figure ∧
          (G i).IsDeformableTo G' := by
  obtain ⟨P, F, H, a₀, b₀, T, hF, hH, hGT, hT⟩ := exists_diagrams_around_part
    Boundary.isCentred_empty Boundary.isCentred_empty i₀ G E h
  obtain ⟨a₁, b₁, ⟨A, rfl⟩, ⟨B, rfl⟩, hab⟩ := exists_turned_surroundings (P := (P : RibbonCat ℤ C))
    (X := (boundary X : RibbonCat ℤ C)) (Y := (boundary Y : RibbonCat ℤ C)) u hu hu'
    (a := a₀.toHom ℤ) (b := b₀.toHom ℤ) ⟨a₀, rfl⟩ ⟨b₀, rfl⟩
  -- expressions of the common diagrams
  obtain ⟨b, Db, hDb, hAb⟩ := Diagram.exists_isDeformableTo_drawn
    (X := FreeMonoidalCategory.unit) (Y := X.tensor R) A
  obtain ⟨a, Da, hDa, hBa⟩ := Diagram.exists_isDeformableTo_drawn
    (X := Y.tensor R) (Y := FreeMonoidalCategory.unit) B
  refine ⟨b, a, fun i => ?_⟩
  obtain ⟨V, hV⟩ := (boundary R).exists_isVertical
  obtain ⟨M, hM⟩ := (E i).exists_isTensor V
  obtain ⟨M', hM'⟩ := (E' i).exists_isTensor V
  obtain ⟨S, hS⟩ := A.exists_isStack M
  obtain ⟨S₁, hS₁⟩ := S.exists_isStack B
  obtain ⟨S', hS'⟩ := Db.exists_isStack M'
  obtain ⟨G', hG'⟩ := S'.exists_isStack Da
  refine ⟨G', ?_, (hGT i).trans ((Diagram.Isomorphic.isDeformableTo ?_
    Boundary.isCentred_empty Boundary.isCentred_empty).trans (isDeformableTo_of_isStack
      (isDeformableTo_of_isStack hAb (isDeformableTo_of_isTensor (hE i)
        (Diagram.IsDeformableTo.refl V) hM hM') hS hS') hBa hS₁ hG'))⟩
  · have hM'f : M'.figure = ((D i).tensor (RibbonDiagramB.id R)).figure := by
      rw [(hM' : _ = _), hE' i, (hV : _ = _)]
      rfl
    have hS'f : S'.figure = (b.comp ((D i).tensor (RibbonDiagramB.id R))).figure := by
      refine (Prod.ext hS'.1 hS'.2 : S'.figure =
        Db.figure.map (squeeze false) ⊔ M'.figure.map (squeeze true)).trans ?_
      rw [hDb, hM'f]
      rfl
    refine (Prod.ext hG'.1 hG'.2 : G'.figure =
      S'.figure.map (squeeze false) ⊔ Da.figure.map (squeeze true)).trans ?_
    rw [hS'f, hDa]
    rfl
  · refine RibbonCat.isomorphic_of_toHom_eq ?_
    have e₁ : RibbonCat.tensorHom ℤ (RibbonCat.idHom ℤ P) ((E i).toHom ℤ) = (H i).toHom ℤ := by
      rw [RibbonCat.idHom_eq ℤ hF, RibbonCat.tensorHom_toHom ℤ (hH i)]
    have e₂ : RibbonCat.tensorHom ℤ ((E i).toHom ℤ) (RibbonCat.idHom ℤ (boundary R)) =
        M.toHom ℤ := by
      rw [RibbonCat.idHom_eq ℤ hV, RibbonCat.tensorHom_toHom ℤ hM]
    refine (hT i).trans (((congrArg (fun x => RibbonCat.stackHom ℤ (a₀.toHom ℤ)
      (RibbonCat.stackHom ℤ x (b₀.toHom ℤ))) e₁).symm.trans ((hab ((E i).toHom ℤ) :))).trans ?_)
    refine (congrArg (fun x => RibbonCat.stackHom ℤ (A.toHom ℤ)
      (RibbonCat.stackHom ℤ x (B.toHom ℤ))) e₂).trans ?_
    exact (RibbonCat.stackHom_assoc ℤ (A.toHom ℤ) (M.toHom ℤ) (B.toHom ℤ)).symm.trans
      ((congrArg (fun x => RibbonCat.stackHom ℤ x (B.toHom ℤ))
        (RibbonCat.stackHom_toHom ℤ hS)).trans (RibbonCat.stackHom_toHom ℤ hS₁))

/-- **Common expressions around parts**, for parts between any rows. -/
theorem exists_surroundings {n : ℕ} (i₀ : Fin n)
    (G : Fin n → Diagram (∅ : Boundary C) ∅) {X Y : FreeMonoidalCategory (C × Bool)}
    {ε : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ} (D : Fin n → RibbonDiagramB C X Y)
    (E E' : Fin n → Diagram (boundary X) (boundary Y))
    (hE : ∀ i, (E i).IsDeformableTo (E' i)) (hE' : ∀ i, (E' i).figure = (D i).figure)
    (h : SurfaceDiagram.IsCubePicture ε (fun i => (E i).figure) fun i => (G i).toSurface) :
    ∃ (R : FreeMonoidalCategory (C × Bool)) (b : RibbonDiagramB C .unit (X.tensor R))
      (a : RibbonDiagramB C (Y.tensor R) .unit), ∀ i, ∃ G' : Diagram (∅ : Boundary C) ∅,
        G'.figure = ((b.comp ((D i).tensor (RibbonDiagramB.id _))).comp a).figure ∧
          (G i).IsDeformableTo G' := by
  obtain ⟨R, hR⟩ := exists_boundary_eq_dual X
  exact ⟨R, exists_drawn_surroundings_of_iso i₀ G (eqToIso (C := RibbonCat ℤ C) hR)
    (isDiagramHom_eqToHom hR) (isDiagramHom_eqToHom hR.symm) D E E' hE hE' h⟩

/-- **Common expressions around parts.**  Closed diagrams that agree outside a cube, with parts
in it from the row of `s` to the row of `t` that deform into drawings of the expressions `D i`,
deform into drawings of `b ∘ (D i ⊗ id) ∘ a` for two expressions `b` and `a` of their own. -/
theorem exists_drawn_surroundings {n : ℕ} (i₀ : Fin n)
    (G : Fin n → Diagram (∅ : Boundary C) ∅) (s t : List (C × Bool))
    {ε : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ}
    (D : Fin n → RibbonDiagramB C
      (s.foldr (fun e X => (FreeMonoidalCategory.of e).tensor X) FreeMonoidalCategory.unit)
      (t.foldr (fun e X => (FreeMonoidalCategory.of e).tensor X) FreeMonoidalCategory.unit))
    (E E' : Fin n → Diagram
      (boundary (s.foldr (fun e X => (FreeMonoidalCategory.of e).tensor X)
        FreeMonoidalCategory.unit))
      (boundary (t.foldr (fun e X => (FreeMonoidalCategory.of e).tensor X)
        FreeMonoidalCategory.unit)))
    (hE : ∀ i, (E i).IsDeformableTo (E' i)) (hE' : ∀ i, (E' i).figure = (D i).figure)
    (h : SurfaceDiagram.IsCubePicture ε (fun i => (E i).figure) fun i => (G i).toSurface) :
    ∃ (b : RibbonDiagramB C FreeMonoidalCategory.unit
        ((s.foldr (fun e X => (FreeMonoidalCategory.of e).tensor X)
            FreeMonoidalCategory.unit).tensor
          ((s.reverse.map fun e => (e.1, !e.2)).foldr
            (fun e X => (FreeMonoidalCategory.of e).tensor X) FreeMonoidalCategory.unit)))
      (a : RibbonDiagramB C
        ((t.foldr (fun e X => (FreeMonoidalCategory.of e).tensor X)
            FreeMonoidalCategory.unit).tensor
          ((s.reverse.map fun e => (e.1, !e.2)).foldr
            (fun e X => (FreeMonoidalCategory.of e).tensor X) FreeMonoidalCategory.unit))
        FreeMonoidalCategory.unit),
      ∀ i, ∃ G' : Diagram (∅ : Boundary C) ∅,
        G'.figure = ((b.comp ((D i).tensor (RibbonDiagramB.id _))).comp a).figure ∧
          (G i).IsDeformableTo G' := by
  obtain ⟨u, hu, hu'⟩ := exists_dualRow (k := ℤ) s
  exact exists_drawn_surroundings_of_iso i₀ G u hu hu' D E E' hE hE' h

end Export

end
