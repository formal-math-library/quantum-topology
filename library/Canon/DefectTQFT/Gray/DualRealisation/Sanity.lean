/-
Tests of the Gray category with duals of a defect theory.
-/
import Canon.DefectTQFT.Gray.DualEvaluation.Sanity
import Canon.DefectTQFT.Gray.DualRealisation
import Canon.DefectTQFT.Gray.Realisation.Sanity
import Canon.Lemmas.FurtherTheory.Gray.IdentificationUniqueness

/-!
Every defect theory has a linear Gray category with duals of this kind, and any two are isomorphic
by a functor that keeps the names of all cells and the duals. The dual of a surface is the surface
with the other orientation, the dual of a line is the line turned around, and the fold of a surface
is one bend. For the constant theory evaluations, coevaluations and triangulators are the scalar
one. For the theory that colours the lines the evaluation of a line is the pairing of colours, which
shows a Gray category with duals that does not belong to the constant theory.
-/

noncomputable section

open CategoryTheory Bicategory FurtherTheory FurtherTheory.SphereValues

namespace DefectTQFT.DualGrayRealisationSanity

universe v u

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {k : Type v} [Field k]
  {Z : DefectObj D ⥤ ModuleCat.{v} k} [Z.Braided] {T T' : GrayCategory.{v, u, u, u}}
  [∀ a b (f g : T.Hom a b), Preadditive (f ⟶ g)] [∀ a b (f g : T.Hom a b), Linear k (f ⟶ g)]
  [∀ a b (f g : T'.Hom a b), Preadditive (f ⟶ g)] [∀ a b (f g : T'.Hom a b), Linear k (f ⟶ g)]
  {E : T.Duals} {E' : T'.Duals} {a b : A.data.D3} {f g : SurfaceWord A.data a b}

/-- Every theory has a linear Gray category with duals. -/
theorem exists_duals (A : AdjacencyReading D) (Z : DefectObj D ⥤ ModuleCat.{v} k) [Z.Braided] :
    ∃ (T : GrayCategory.{v, u, u, u}) (_ : ∀ a b (f g : T.Hom a b), Preadditive (f ⟶ g))
      (_ : ∀ a b (f g : T.Hom a b), Linear k (f ⟶ g)) (E : T.Duals),
      T.IsLinear k ∧ Nonempty (DualGrayRealisation A Z E) :=
  exists_dualRealisation A Z

/-- The Gray category with duals is determined by the theory: two of them are isomorphic, by a
strict linear functor that keeps the names of all cells and the duals. -/
theorem exists_isomorphism_preservesDuals (R : DualGrayRealisation A Z E)
    (S : DualGrayRealisation A Z E') :
    ∃ F : T.StrictFunctor T', GrayComparison.IsBijective F ∧ F.IsLinear k ∧
      KeepsNames R.toGrayRealisation S.toGrayRealisation F ∧ F.PreservesDuals E E' :=
  exists_dualIsomorphism R S

/-- The names of the cells determine the duals: two structures with the same names have the same
duals, folds, evaluations, coevaluations and triangulators. -/
theorem duals_unique {E' : T.Duals} (R : DualGrayRealisation A Z E) (S : DualGrayRealisation A Z E')
    (h : R.toGrayRealisation = S.toGrayRealisation) {p q : T.Obj} (x y : T.Hom p q) (s : x ⟶ y) :
    E.sharp x = E'.sharp x ∧ HEq (E.fold x) (E'.fold x) ∧
      (E.pivotal _ _).dual s = (E'.pivotal _ _).dual s ∧
      HEq ((E.pivotal _ _).adj s).counit ((E'.pivotal _ _).adj s).counit ∧
      HEq ((E.pivotal _ _).adj s).unit ((E'.pivotal _ _).adj s).unit ∧
      HEq (E.triangulator x).hom (E'.triangulator x).hom := by
  obtain ⟨P⟩ := nonempty_dualPresentation A
  obtain ⟨R, r₁, r₂, r₃, r₄, r₅, r₆⟩ := R
  obtain ⟨S, s₁, s₂, s₃, s₄, s₅, s₆⟩ := S
  obtain rfl : R = S := h
  obtain ⟨p, rfl⟩ := R.obj.surjective p
  obtain ⟨q, rfl⟩ := R.obj.surjective q
  obtain ⟨x, rfl⟩ := R.hom.surjective x
  obtain ⟨y, rfl⟩ := R.hom.surjective y
  obtain ⟨X, rfl⟩ := R.hom₂.surjective s
  refine ⟨(r₁ x).symm.trans (s₁ x), (r₃ x).symm.trans (s₃ x), (r₂ X).symm.trans (s₂ X), ?_, ?_, ?_⟩
  · exact (map_arch ⟨R, r₁, r₂, r₃, r₄, r₅, r₆⟩ P X).symm.trans
      (map_arch ⟨R, s₁, s₂, s₃, s₄, s₅, s₆⟩ P X)
  · exact (map_valley ⟨R, r₁, r₂, r₃, r₄, r₅, r₆⟩ P X).symm.trans
      (map_valley ⟨R, s₁, s₂, s₃, s₄, s₅, s₆⟩ P X)
  · exact (map_straightening ⟨R, r₁, r₂, r₃, r₄, r₅, r₆⟩ P x).symm.trans
      (map_straightening ⟨R, s₁, s₂, s₃, s₄, s₅, s₆⟩ P x)

section Cells

variable (R : DualGrayRealisation A Z E)

/-- The dual of a surface is the surface with the other orientation. -/
theorem sharp_surface (x : A.data.D2) (w : SurfaceWord A.data a b) (w' : SurfaceWord A.data b a)
    (s : ℤˣ) (h : w.letters = [(x, s)]) (h' : w'.letters = [(x, -s)]) :
    E.sharp (R.hom w) = R.hom w' := by
  rw [← R.hom_reverse]
  exact congrArg R.hom (SurfaceWord.ext' (by simp [SurfaceWord.reverse, h, h']))

/-- The dual of a composite is the composite of the duals in the opposite order. -/
theorem dual_comp {h : SurfaceWord A.data a b} (X : FoldedSequence f g) (Y : FoldedSequence g h) :
    (E.pivotal _ _).dual (R.hom₂ X ≫ R.hom₂ Y) =
      (E.pivotal _ _).dual (R.hom₂ Y) ≫ (E.pivotal _ _).dual (R.hom₂ X) := by
  rw [← R.hom₂_comp, ← R.hom₂_dagger, ← R.hom₂_dagger, ← R.hom₂_dagger, ← R.hom₂_comp]
  exact congrArg R.hom₂ (FoldedSequence.dagger_comp X Y)

/-- The dual of a line is the line turned around. -/
theorem dual_line (v : LineVertex f g) :
    (E.pivotal _ _).dual (R.hom₂ (.single ⟨a, b, .id a, f, g, .id b, .inl (.inl v),
      f.comp_id.symm, g.comp_id.symm⟩)) =
    R.hom₂ (.single ⟨a, b, .id a, g, f, .id b, .inl (.inr v), g.comp_id.symm,
      f.comp_id.symm⟩) :=
  (R.hom₂_dagger _).symm

/-- The fold of a surface is one bend. -/
theorem fold_surface (x : A.data.D2 × ℤˣ) :
    HEq (E.fold (R.hom (SurfaceWord.single x)))
      (R.hom₂ (.single (FoldedSequence.birth x (.id _)))) :=
  (R.hom₂_coev _).symm

end Cells

section Constant

variable {E : T.Duals} (R : DualGrayRealisation A (ConstantTheory.theory D k) E)

/-- For the constant theory evaluations are the scalar one. -/
theorem constant_ev (X : FoldedSequence f g)
    (r : SphereDiagram FoldedLabel.glyph (X.comp (FoldedSequence.dagger X)) .nil) :
    HEq (R.hom₃ r (1 : k)) ((E.pivotal _ _).adj (R.hom₂ X)).counit := by
  obtain ⟨v, ⟨⟨B, hB⟩, h⟩, e⟩ := R.ev_eq X r
  rw [← h B hB] at e
  exact e

/-- So are coevaluations. -/
theorem constant_coev (X : FoldedSequence f g)
    (r : SphereDiagram FoldedLabel.glyph .nil (StepSequence.comp (FoldedSequence.dagger X) X)) :
    HEq (R.hom₃ r (1 : k)) ((E.pivotal _ _).adj (R.hom₂ X)).unit := by
  obtain ⟨v, ⟨⟨B, hB⟩, h⟩, e⟩ := R.coev_eq X r
  rw [← h B hB] at e
  exact e

/-- So are triangulators. -/
theorem constant_triangulator
    (r : SphereDiagram FoldedLabel.glyph (FoldedSequence.zorro f) (FoldedSequence.straight f)) :
    HEq (R.hom₃ r (1 : k)) (E.triangulator (R.hom f)).hom := by
  obtain ⟨v, ⟨⟨B, hB⟩, h⟩, e⟩ := R.triangulator_eq f r
  rw [← h B hB] at e
  exact e

/-- The Gray category with duals of a wall between two phases. The Z of the wall is not the straight
wall, so the triangulator is not an identity. -/
theorem exists_wall_example :
    ∃ (A : AdjacencyReading SingleWall.wall) (T : GrayCategory.{0, 0, 0, 0})
      (_ : ∀ a b (f g : T.Hom a b), Preadditive (f ⟶ g))
      (_ : ∀ a b (f g : T.Hom a b), Linear ℚ (f ⟶ g)) (E : T.Duals)
      (R : DualGrayRealisation A (ConstantTheory.theory SingleWall.wall ℚ) E),
      R.hom₂ (FoldedSequence.zorro (SurfaceWord.single (D := A.data) ((), 1))) ≠
        R.hom₂ (FoldedSequence.straight (SurfaceWord.single ((), 1))) := by
  obtain ⟨A, -, -⟩ := SingleWall.exists_reading
  obtain ⟨T, p, i, E, -, ⟨R⟩⟩ := exists_dualRealisation A (ConstantTheory.theory SingleWall.wall ℚ)
  refine ⟨A, T, p, i, E, R, fun h => ?_⟩
  exact absurd (congrArg (fun X => (StepSequence.gens X).length) (R.hom₂.injective h))
    (show (2 : ℕ) ≠ 0 by decide)

end Constant

section Colours

open DefectColours ColourModel TensorValue ChartedSphere

variable {Γ : Type} [Inhabited Γ] [Finite Γ] {K : Type} [Field K] {T : GrayCategory.{0, u, u, u}}
  [∀ a b (f g : T.Hom a b), Preadditive (f ⟶ g)] [∀ a b (f g : T.Hom a b), Linear K (f ⟶ g)]
  {E : T.Duals} {a b : D.Label 3} {f g : SurfaceWord A.data a b}

/-- For the theory that colours the lines the evaluation of a line is the pairing of the colours at
the two feet of its arch. -/
theorem colour_ev (R : DualGrayRealisation A (colours D Γ K) E) (s : Step FoldedLabel f g)
    {l : D.Label 1} {σ : ℤˣ} (hl : FoldedLabel.glyph s.gen = .line l σ) :
    let X := StepSequence.single (G := FoldedLabel) s
    ∃ (r : SphereDiagram FoldedLabel.glyph (X.comp (FoldedSequence.dagger X)) .nil)
      (v : (colours D Γ K).obj r.obj),
      HEq (R.hom₃ r v) ((E.pivotal _ _).adj (R.hom₂ X)).counit ∧
        ∃ p q : ℕ, p ≠ q ∧ (∀ u, IsLow r.obj.complex {u} ↔ u = p ∨ u = q) ∧
          ∀ θ : State r.obj Γ, open Classical in
            coeff v θ = if θ.toFun p = θ.toFun q then 1 else 0 := by
  intro X
  obtain ⟨P⟩ := nonempty_dualPresentation A
  exact ⟨sphere P.toPresentation FoldedLabel.isLineOrFold_glyph _ _, vec _ (P.evBall X).toHom,
    map_arch R P X, DualEvaluationSanity.colour_ev_line P s hl⟩

/-- A Gray category with duals of a theory that is not constant, for a line on which one surface
begins. It does not belong to the constant theory. -/
theorem exists_colour_example :
    ∃ (A : AdjacencyReading strips) (a : A.data.D3) (g : SurfaceWord A.data a a)
      (_ : LineVertex (.id a) g) (T : GrayCategory.{0, 0, 0, 0})
      (_ : ∀ a b (f g : T.Hom a b), Preadditive (f ⟶ g))
      (_ : ∀ a b (f g : T.Hom a b), Linear ℚ (f ⟶ g)) (E : T.Duals), g.letters = [((), 1)] ∧
      Nonempty (DualGrayRealisation A (colours strips Bool ℚ) E) ∧
      IsEmpty (DualGrayRealisation A (ConstantTheory.theory strips ℚ) E) := by
  obtain ⟨A, a, g, l, -, -, -, hl, -, hg⟩ := exists_strip
  let x : LineVertex (.id a) g := ⟨l.label, l.fold_eq.trans (if_neg (by rw [hl]; decide))⟩
  obtain ⟨P⟩ := nonempty_dualPresentation A
  obtain ⟨T, p, i, E, -, ⟨R⟩⟩ := exists_dualRealisation A (colours strips Bool ℚ)
  refine ⟨A, a, g, x, T, p, i, E, hg, ⟨R⟩, ⟨fun S => ?_⟩⟩
  let s : Step (FoldedLabel (D := A.data)) (.id a) g := alone (.inl (.inl x))
  let X := StepSequence.single s
  let N := P.sphere (StepSequence.comp X (FoldedSequence.dagger X)) .nil
  obtain ⟨v, v', hne, hlow, he⟩ := DualEvaluationSanity.colour_ev_line (Γ := Bool) (K := ℚ) P s rfl
  let e : (colours strips Bool ℚ).obj N := (P.dualOperations (colours strips Bool ℚ)).ev X
  let θ : State N Bool := .ofFun _ fun _ => true
  let θ' : State N Bool := .ofFun _ fun u => decide (u = v)
  have h1 : coeff (N := N) e θ = 1 := (he θ).trans (if_pos (by
    rw [State.ofFun_apply _ ((hlow v).2 (.inl rfl)), State.ofFun_apply _ ((hlow v').2 (.inr rfl))]))
  have h0 : coeff (N := N) e θ' = 0 := (he θ').trans (if_neg (by
    rw [State.ofFun_apply _ ((hlow v).2 (.inl rfl)), State.ofFun_apply _ ((hlow v').2 (.inr rfl))]
    simp [hne.symm]))
  have hd : Module.finrank ℚ ((colours strips Bool ℚ).obj N) = 1 :=
    (R.hom₃ (sphere P.toPresentation FoldedLabel.isLineOrFold_glyph _ _)).finrank_eq.trans
      (GrayRealisationSanity.constant_finrank S.toGrayRealisation _ _)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' e fun h => by
    rw [h] at h1
    exact zero_ne_one h1).1 hd (Finsupp.single θ' 1 : State N Bool →₀ ℚ)
  have h : c * coeff (N := N) e θ' = 1 :=
    (DFunLike.congr_fun (F := State N Bool →₀ ℚ) hc θ').trans Finsupp.single_eq_same
  rw [h0, mul_zero] at h
  exact zero_ne_one h

end Colours

end DefectTQFT.DualGrayRealisationSanity

end
