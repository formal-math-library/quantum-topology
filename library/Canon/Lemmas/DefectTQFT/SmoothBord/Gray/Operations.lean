/-
The operations on 3-morphisms of a theory on manifolds with smooth strata.
-/
import Canon.DefectTQFT.Gray.DualCategory
import Canon.Lemmas.DefectTQFT.SmoothBord.Gray.Limit

/-!
# The operations of a theory on manifolds with smooth strata

A theory `Z` on decorated manifolds with smooth strata has values on the balls whose boundary and
holes are spheres between diagrams.  These values are compatible with the cylinders between the
spheres, so they are operations on the spaces of 3-morphisms: there is exactly one map that agrees
with `Z` on all balls of a kind.  With the diagrams as cells of lower dimension, these are the
operations of the Gray category `T'_Z` and of the Gray category with duals `T_Z`.

## Main definitions

* `DefectTQFT.smoothOperations H hglyph Z`: the operations for any family of steps.
* `DefectTQFT.smoothDualOperations H Z`: those with duals, for diagrams with folds.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace DefectTQFT

open StratifiedComplex TensorValue SmoothSphere

universe v u

variable {D : DefectData.{u} 3} {F : (adjacencyLevel.{u} 3).Maps D.Label} {A : AdjacencyReading D}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {a b a₁ b₁ a₂ b₂ : A.data.D3} {f g : SurfaceWord A.data a b} {f₁ g₁ : SurfaceWord A.data a₁ b₁}
  {f₂ g₂ : SurfaceWord A.data a₂ b₂} {glyph : Glyph A G} {X X' : StepSequence G f g}
  {Y Y' : StepSequence G f₁ g₁} {W W' : StepSequence G f₂ g₂}

variable (H : TriangulationsMatch D F) {k : Type v} [Field k]
  (Z : DecoratedClosed F ⥤ ModuleCat.{v} k) [Z.Braided]

/-- The vector of a morphism is that of one that triangulates it. -/
theorem map_comparison_vec {S : SmoothSphere F glyph X X'} {r : S.Drawing}
    {V : 𝟙_ (DefectObj D) ⟶ r.1.obj} {h : 𝟙_ (DecoratedClosed F) ⟶ S.surface}
    (hh : Triangulates (Triangulation.empty D F) r.mark V h) :
    Z.map (r.comparison H) (vec (H.matching.functor ⋙ Z) V) = vec Z h := by
  rw [H.matching.vec_functor_comp, ← vec_comp]
  congr 1
  refine (H.matching.hom_comp _ _ _ _ _).trans (Eq.trans ?_ (H.matching.hom_eq hh))
  rw [Category.comp_id]
  rfl

/-- The bilinear map of a morphism is that of one that triangulates it. -/
theorem map_comparison_bilin {R : SmoothSphere F glyph X X'} {S : SmoothSphere F glyph Y Y'}
    {T : SmoothSphere F glyph W W'} {r : R.Drawing} {s : S.Drawing} {t : T.Drawing}
    {V : r.1.obj ⊗ s.1.obj ⟶ t.1.obj} {h : R.surface ⊗ S.surface ⟶ T.surface}
    (hh : Triangulates (r.mark.tensor s.mark) t.mark V h)
    (x : Z.obj (H.matching.functor.obj r.1.obj)) (y : Z.obj (H.matching.functor.obj s.1.obj)) :
    Z.map (t.comparison H) (bilin (H.matching.functor ⋙ Z) V x y) =
      bilin Z h (Z.map (r.comparison H) x) (Z.map (s.comparison H) y) := by
  rw [H.matching.bilin_functor_comp, ← bilin_comp, ← bilin_tensorHom]
  congr 3
  refine (H.matching.hom_comp _ _ _ _ _).trans (Eq.trans ?_
    ((H.matching.hom_comp _ _ _ _ _).symm.trans (congrArg₂ (· ≫ ·)
      (H.matching.hom_tensorHom _ _ _ _ _ _) (H.matching.hom_eq hh).symm).symm))
  simp

/-- A 3-morphism agrees with a theory on the balls with smooth strata that a family of balls of
complexes triangulates if and only if it agrees with the restriction of the theory on these. -/
theorem forall_eq_vec_iff
    {P : ∀ r : SphereDiagram glyph X X', DefectBordism (DefectObj.empty D) r.obj → Prop}
    {φ : smoothThreeMorphisms glyph Z X X'} : (∀ (S : SmoothSphere F glyph X X')
        (h : 𝟙_ (DecoratedClosed F) ⟶ S.surface), (∃ (r : S.Drawing)
          (V : DefectBordism (DefectObj.empty D) r.1.obj), P r.1 V ∧
            Triangulates (Triangulation.empty D F) r.mark V.toHom h) → φ.1 S = vec Z h) ↔
      ∀ r V, P r V →
        (smoothLimitEquiv H Z X X' φ).1 r = vec (H.matching.functor ⋙ Z) V.toHom := by
  refine ⟨fun hφ r V hV => (hφ (ofDiagram H r) _ ⟨drawing H r, V, hV, ?_⟩).trans
    (H.matching.vec_functor_comp Z V.toHom).symm, fun hφ S h ⟨r, V, hV, hh⟩ => ?_⟩
  · rw [mark_drawing]
    exact H.matching.rel_hom _ _ _
  · rw [← map_comparison_vec H Z hh, ← map_comparison_smoothLimitEquiv H Z φ r]
    exact congrArg _ (hφ r.1 V hV)

/-- The compositions of the 3-morphisms of a theory are those of its restriction. -/
def smoothBilinEquiv (X X' : StepSequence G f g) (Y Y' : StepSequence G f₁ g₁)
    (W W' : StepSequence G f₂ g₂) :
    (smoothThreeMorphisms glyph Z X X' →ₗ[k] smoothThreeMorphisms glyph Z Y Y' →ₗ[k]
      smoothThreeMorphisms glyph Z W W') ≃ₗ[k]
    (threeMorphisms glyph (H.matching.functor ⋙ Z) X X' →ₗ[k]
      threeMorphisms glyph (H.matching.functor ⋙ Z) Y Y' →ₗ[k]
        threeMorphisms glyph (H.matching.functor ⋙ Z) W W') :=
  (smoothLimitEquiv H Z X X').arrowCongr
    ((smoothLimitEquiv H Z Y Y').arrowCongr (smoothLimitEquiv H Z W W'))

theorem smoothBilinEquiv_apply (Φ : smoothThreeMorphisms glyph Z X X' →ₗ[k]
      smoothThreeMorphisms glyph Z Y Y' →ₗ[k] smoothThreeMorphisms glyph Z W W')
    (φ : smoothThreeMorphisms glyph Z X X') (ψ : smoothThreeMorphisms glyph Z Y Y') :
    smoothBilinEquiv H Z X X' Y Y' W W' Φ (smoothLimitEquiv H Z X X' φ)
      (smoothLimitEquiv H Z Y Y' ψ) = smoothLimitEquiv H Z W W' (Φ φ ψ) :=
  congrArg₂ (fun φ ψ => smoothLimitEquiv H Z W W' (Φ φ ψ))
    ((smoothLimitEquiv H Z X X').symm_apply_apply φ)
    ((smoothLimitEquiv H Z Y Y').symm_apply_apply ψ)

/-- A composition agrees with a theory on the balls with smooth strata that a family of balls of
complexes with two holes triangulates if and only if it agrees with the restriction of the theory on
these. -/
theorem forall_eq_bilin_iff
    {P : ∀ (r : SphereDiagram glyph X X') (s : SphereDiagram glyph Y Y')
      (t : SphereDiagram glyph W W'), DefectBordism (r.obj.tensor s.obj) t.obj → Prop}
    {Φ : smoothThreeMorphisms glyph Z X X' →ₗ[k] smoothThreeMorphisms glyph Z Y Y' →ₗ[k]
      smoothThreeMorphisms glyph Z W W'} :
    (∀ φ ψ (R : SmoothSphere F glyph X X') (S : SmoothSphere F glyph Y Y')
        (T : SmoothSphere F glyph W W') (h : R.surface ⊗ S.surface ⟶ T.surface),
        (∃ (r : R.Drawing) (s : S.Drawing) (t : T.Drawing)
          (V : DefectBordism (r.1.obj.tensor s.1.obj) t.1.obj), P r.1 s.1 t.1 V ∧
            Triangulates (r.mark.tensor s.mark) t.mark V.toHom h) →
          (Φ φ ψ).1 T = bilin Z h (φ.1 R) (ψ.1 S)) ↔
      ∀ φ ψ r s t V, P r s t V → (smoothBilinEquiv H Z X X' Y Y' W W' Φ φ ψ).1 t =
        bilin (H.matching.functor ⋙ Z) V.toHom (φ.1 r) (ψ.1 s) := by
  constructor
  · intro hΦ φ' ψ' r s t V hV
    obtain ⟨φ, rfl⟩ := (smoothLimitEquiv H Z X X').surjective φ'
    obtain ⟨ψ, rfl⟩ := (smoothLimitEquiv H Z Y Y').surjective ψ'
    rw [smoothBilinEquiv_apply, H.matching.bilin_functor_comp]
    refine hΦ φ ψ (ofDiagram H r) (ofDiagram H s) (ofDiagram H t) _
      ⟨drawing H r, drawing H s, drawing H t, V, hV, ?_⟩
    rw [mark_drawing, mark_drawing, mark_drawing]
    exact H.matching.rel_hom _ _ _
  · rintro hΦ φ ψ R S T h ⟨r, s, t, V, hV, hh⟩
    rw [← map_comparison_smoothLimitEquiv H Z φ r, ← map_comparison_smoothLimitEquiv H Z ψ s,
      ← map_comparison_smoothLimitEquiv H Z _ t, ← map_comparison_bilin H Z hh,
      ← smoothBilinEquiv_apply]
    exact congrArg _ (hΦ _ _ _ _ _ V hV)

/-- A vector that agrees with a theory on a family of balls of complexes gives one that agrees with
it on the balls with smooth strata that they triangulate. -/
theorem existsUnique_smoothVec
    {P : ∀ r : SphereDiagram glyph X X', DefectBordism (DefectObj.empty D) r.obj → Prop}
    (h : ∃! φ : threeMorphisms glyph (H.matching.functor ⋙ Z) X X', ∀ r V, P r V →
      φ.1 r = vec (H.matching.functor ⋙ Z) V.toHom) :
    ∃! φ : smoothThreeMorphisms glyph Z X X', ∀ (S : SmoothSphere F glyph X X')
      (h : 𝟙_ (DecoratedClosed F) ⟶ S.surface), (∃ (r : S.Drawing)
        (V : DefectBordism (DefectObj.empty D) r.1.obj), P r.1 V ∧
          Triangulates (Triangulation.empty D F) r.mark V.toHom h) → φ.1 S = vec Z h :=
  ((smoothLimitEquiv H Z X X').toEquiv.existsUnique_congr fun _ => forall_eq_vec_iff H Z).2 h

/-- A bilinear map that agrees with a theory on a family of balls of complexes with two holes gives
one that agrees with it on the balls with smooth strata that they triangulate. -/
theorem existsUnique_smoothBilin
    {P : ∀ (r : SphereDiagram glyph X X') (s : SphereDiagram glyph Y Y')
      (t : SphereDiagram glyph W W'), DefectBordism (r.obj.tensor s.obj) t.obj → Prop}
    (h : ∃! Φ : threeMorphisms glyph (H.matching.functor ⋙ Z) X X' →ₗ[k]
        threeMorphisms glyph (H.matching.functor ⋙ Z) Y Y' →ₗ[k]
          threeMorphisms glyph (H.matching.functor ⋙ Z) W W',
      ∀ φ ψ r s t V, P r s t V → (Φ φ ψ).1 t =
        bilin (H.matching.functor ⋙ Z) V.toHom (φ.1 r) (ψ.1 s)) :
    ∃! Φ : smoothThreeMorphisms glyph Z X X' →ₗ[k] smoothThreeMorphisms glyph Z Y Y' →ₗ[k]
        smoothThreeMorphisms glyph Z W W',
      ∀ φ ψ (R : SmoothSphere F glyph X X') (S : SmoothSphere F glyph Y Y')
        (T : SmoothSphere F glyph W W') (h : R.surface ⊗ S.surface ⟶ T.surface),
        (∃ (r : R.Drawing) (s : S.Drawing) (t : T.Drawing)
          (V : DefectBordism (r.1.obj.tensor s.1.obj) t.1.obj), P r.1 s.1 t.1 V ∧
            Triangulates (r.mark.tensor s.mark) t.mark V.toHom h) →
          (Φ φ ψ).1 T = bilin Z h (φ.1 R) (ψ.1 S) :=
  ((smoothBilinEquiv H Z X X' Y Y' W W').toEquiv.existsUnique_congr fun _ =>
    forall_eq_bilin_iff H Z).2 h

/-- The restriction of a theory has the restricted vector. -/
theorem smoothLimitEquiv_choose
    {P : ∀ r : SphereDiagram glyph X X', DefectBordism (DefectObj.empty D) r.obj → Prop}
    (h : ∃! φ : threeMorphisms glyph (H.matching.functor ⋙ Z) X X', ∀ r V, P r V →
      φ.1 r = vec (H.matching.functor ⋙ Z) V.toHom) :
    smoothLimitEquiv H Z X X' (existsUnique_smoothVec H Z h).choose = h.choose :=
  h.choose_spec.2 _ ((forall_eq_vec_iff H Z).1 (existsUnique_smoothVec H Z h).choose_spec.1)

/-- The restriction of a theory has the restricted composition. -/
theorem smoothLimitEquiv_choose_apply
    {P : ∀ (r : SphereDiagram glyph X X') (s : SphereDiagram glyph Y Y')
      (t : SphereDiagram glyph W W'), DefectBordism (r.obj.tensor s.obj) t.obj → Prop}
    (h : ∃! Φ : threeMorphisms glyph (H.matching.functor ⋙ Z) X X' →ₗ[k]
        threeMorphisms glyph (H.matching.functor ⋙ Z) Y Y' →ₗ[k]
          threeMorphisms glyph (H.matching.functor ⋙ Z) W W',
      ∀ φ ψ r s t V, P r s t V → (Φ φ ψ).1 t =
        bilin (H.matching.functor ⋙ Z) V.toHom (φ.1 r) (ψ.1 s))
    (φ : smoothThreeMorphisms glyph Z X X') (ψ : smoothThreeMorphisms glyph Z Y Y') :
    smoothLimitEquiv H Z W W' ((existsUnique_smoothBilin H Z h).choose φ ψ) =
      h.choose (smoothLimitEquiv H Z X X' φ) (smoothLimitEquiv H Z Y Y' ψ) := by
  rw [← h.choose_spec.2 _
    ((forall_eq_bilin_iff H Z).1 (existsUnique_smoothBilin H Z h).choose_spec.1),
    smoothBilinEquiv_apply]

/-- The operations that a theory `Z` on decorated manifolds with smooth strata gives to the diagrams
with steps of the family `G`. A 3-morphism from `X` to `X'` is an element of the limit of the values
of `Z` on the spheres with smooth strata between them. The identity and the tensorator are the
elements that agree with `Z` on every cube over `X` and on every cube in which `X` and `Y` cross,
and the three compositions are the bilinear maps that agree with `Z` on every box with two small
cubes removed in which the two 3-morphisms stand on each other, side by side, or one behind the
other. By the lemmas quoted there is exactly one such map in each case. -/
def smoothOperations (hglyph : glyph.IsLineOrFold) :
    GrayOperations.{max 1 u v, u, u, u} k False where
  Obj := A.data.D3
  Hom₁ := SurfaceWord A.data
  Hom₂ f g := StepSequence G f g
  Hom₃ X X' := smoothThreeMorphisms glyph Z X X'
  id₁ := SurfaceWord.id
  comp₁ := SurfaceWord.comp
  id₂ _ := .nil
  comp₂ X Y := X.comp Y
  box₂ X Y := X.box Y
  id₃ X := (existsUnique_smoothVec H Z (existsUnique_identity hglyph _ X) :
    ∃! φ : smoothThreeMorphisms glyph Z X X, ∀ S h,
      S.IsBall (productMark glyph X) ![1, 1, 1] h → φ.1 S = vec Z h).choose
  comp₃ {_ _ _ _ X Y W} := (existsUnique_smoothBilin H Z (existsUnique_vcomp hglyph _ X Y W) :
    ∃! Φ : smoothThreeMorphisms glyph Z X Y →ₗ[k] smoothThreeMorphisms glyph Z Y W →ₗ[k]
        smoothThreeMorphisms glyph Z X W,
      ∀ φ ψ R S T h, T.IsBallWithHoles (vcompMark glyph X Y W) ![1, 1, 2] R 0 S (Pi.single 2 1) h →
        (Φ φ ψ).1 T = bilin Z h (φ.1 R) (ψ.1 S)).choose
  hcomp₃ {_ _ _ _ _ X X' Y Y'} :=
    (existsUnique_smoothBilin H Z (existsUnique_hcomp hglyph _ X X' Y Y') :
    ∃! Φ : smoothThreeMorphisms glyph Z X X' →ₗ[k] smoothThreeMorphisms glyph Z Y Y' →ₗ[k]
        smoothThreeMorphisms glyph Z (X.comp Y) (X'.comp Y'),
      ∀ φ ψ R S T h, T.IsBallWithHoles (hcompMark (cellPicture glyph X X') (cellPicture glyph Y Y'))
        ![1, 2, 1] R (Pi.single 1 1) S 0 h → (Φ φ ψ).1 T = bilin Z h (φ.1 R) (ψ.1 S)).choose
  box₃ {_ _ _ _ _ _ _ X X' Y Y'} :=
    (existsUnique_smoothBilin H Z (existsUnique_box hglyph _ X X' Y Y') :
    ∃! Φ : smoothThreeMorphisms glyph Z X X' →ₗ[k] smoothThreeMorphisms glyph Z Y Y' →ₗ[k]
        smoothThreeMorphisms glyph Z (X.box Y) (X'.box Y'),
      ∀ φ ψ R S T h, T.IsBallWithHoles (boxMark glyph X X' Y Y') ![2, 2, 1] R
        (Pi.single 0 1 + Pi.single 1 1) S 0 h → (Φ φ ψ).1 T = bilin Z h (φ.1 R) (ψ.1 S)).choose
  tensorator {_ _ _ f f' p p'} X Y :=
    (existsUnique_smoothVec H Z (existsUnique_crossing hglyph _ X Y) :
    ∃! φ : smoothThreeMorphisms glyph Z
        ((X.box (.nil (f := p))).comp (StepSequence.box (.nil (f := f')) Y))
        ((StepSequence.box (.nil (f := f)) Y).comp (X.box (.nil (f := p')))),
      ∀ S h, S.IsBall (crossingMark glyph X Y) ![2, 2, 1] h → φ.1 S = vec Z h).choose

/-- The operations with duals that a theory `Z` on decorated manifolds with smooth strata gives to
the diagrams with folds: those of `smoothOperations`, with the reversed word as dual of a
1-morphism, the diagram turned round as dual of a 2-morphism and the U-shaped diagram as fold. The
evaluation, the coevaluation and the triangulator are the elements of the limits of 3-morphisms that
agree with `Z` on every cube over `X` bent into an arch, on every one bent into a valley, and on
every ball in which the Z of a 1-morphism is pulled straight. -/
def smoothDualOperations : GrayDualOperations.{max 1 u v, u, u, u} k False where
  toGrayOperations := smoothOperations (A := D.reading) H Z FoldedLabel.isLineOrFold_glyph
  sharp := SurfaceWord.reverse
  dagger X := FoldedSequence.dagger X
  ev X := (existsUnique_smoothVec H Z (existsUnique_ev _ X) :
    ∃! φ : smoothThreeMorphisms FoldedLabel.glyph Z (X.comp (FoldedSequence.dagger X)) .nil,
      ∀ S h, S.IsBall (evMark X) ![1, 1, 1] h → φ.1 S = vec Z h).choose
  coev X := (existsUnique_smoothVec H Z (existsUnique_coev _ X) :
    ∃! φ : smoothThreeMorphisms FoldedLabel.glyph Z .nil
        (StepSequence.comp (FoldedSequence.dagger X) X),
      ∀ S h, S.IsBall (coevMark X) ![1, 1, 1] h → φ.1 S = vec Z h).choose
  fold f := FoldedSequence.coev f
  zorro f := FoldedSequence.zorro f
  straight f := FoldedSequence.straight f
  zorro_eq f := FoldedSequence.zorro_eq_cast f
  straight_eq f := FoldedSequence.straight_eq_cast f
  triangulator f := (existsUnique_smoothVec H Z (existsUnique_triangulator _ f) :
    ∃! φ : smoothThreeMorphisms FoldedLabel.glyph Z (FoldedSequence.zorro f)
        (FoldedSequence.straight f),
      ∀ S h, S.IsStraighteningBall h → φ.1 S = vec Z h).choose

end DefectTQFT

end
