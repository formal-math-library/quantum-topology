/-
The operations of a theory on its spaces of 3-morphisms.
-/
import Canon.Lemmas.FurtherTheory.Gray.SphereValues

/-!
# Operations on the spaces of 3-morphisms

A 3-morphism is a compatible family of vectors, one for each sphere between two diagrams. The values
of a theory on the balls between such spheres are compatible with the cylinders that join the
spheres, so they are operations on these families: for each of them there is exactly one map that
agrees with the theory on all balls with the picture of the operation.

## Main definitions

* `DefectTQFT.limitEquiv`: the 3-morphisms are the vectors on the sphere of a presentation.

## Main results

* `DefectTQFT.existsUnique_identity`, `existsUnique_vcomp`, `existsUnique_hcomp`,
  `existsUnique_box`, `existsUnique_crossing`: the operations of the Gray category.
* `DefectTQFT.existsUnique_ev`, `existsUnique_coev`, `existsUnique_triangulator`: those of the
  duals.
-/

noncomputable section

open CategoryTheory MonoidalCategory FurtherTheory

namespace DefectTQFT

universe v u

open TensorValue SphereValues

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b c : A.data.D3}
  {f g : SurfaceWord A.data a b}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {k : Type v} [Field k]

variable {glyph : Glyph A G} (hglyph : glyph.IsLineOrFold) (P : Presentation glyph)
  (Z : DefectObj D ⥤ ModuleCat.{v} k)

/-- The comparison of the sphere of a presentation with itself is the identity. -/
theorem value_sphere {X X' : StepSequence G f g} (x : Z.obj (P.sphere X X')) :
    value P Z (sphere P hglyph X X') x = x := by
  have h : (toSphere P (sphere P hglyph X X')).hom = 𝟙 (P.sphere X X') :=
    (isTransition_toSphere P (sphere P hglyph X X')).unique (SphereDiagram.isTransition_id _)
  change Z.map (toSphere P (sphere P hglyph X X')).hom x = x
  rw [h, Z.map_id]
  rfl

variable [Z.Braided]

/-- The 3-morphisms from `X` to `X'` are the vectors on the sphere of a presentation. -/
def limitEquiv (X X' : StepSequence G f g) :
    threeMorphisms glyph Z X X' ≃ₗ[k] Z.obj (P.sphere X X') where
  toFun φ := φ.1 (sphere P hglyph X X')
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨fun r => (value P Z r).symm v, fun r r' t ht => by
    rw [LinearEquiv.eq_symm_apply, value_map P Z ht, LinearEquiv.apply_symm_apply]⟩
  left_inv φ := Subtype.ext <| funext fun r => by
    change (value P Z r).symm (φ.1 (sphere P hglyph X X')) = φ.1 r
    rw [LinearEquiv.symm_apply_eq]
    exact (φ.2 _ _ _ (isTransition_toSphere P r)).symm
  right_inv v := by
    change (value P Z (sphere P hglyph X X')).symm v = v
    rw [LinearEquiv.symm_apply_eq, value_sphere]

/-- Every member of a compatible family is sent to its member on the sphere of a presentation. -/
theorem value_apply {X X' : StepSequence G f g} (φ : threeMorphisms glyph Z X X')
    (r : SphereDiagram glyph X X') :
    value P Z r (φ.1 r) = limitEquiv hglyph P Z X X' φ :=
  φ.2 _ _ _ (isTransition_toSphere P r)

include hglyph in
/-- A vector that a theory gives to a family of balls, one on each sphere, is one element of the
limit. -/
theorem existsUnique_vec {X X' : StepSequence G f g} (v : Z.obj (P.sphere X X'))
    (B : ∀ r : SphereDiagram glyph X X', DefectBordism (DefectObj.empty D) r.obj → Prop)
    (hex : ∀ r, ∃ V, B r V) (hv : ∀ r V, B r V → value P Z r (vec Z V.toHom) = v) :
    ∃! φ : threeMorphisms glyph Z X X', ∀ r V, B r V → φ.1 r = vec Z V.toHom := by
  refine ⟨(limitEquiv hglyph P Z X X').symm v, fun r V hV => ?_, fun φ hφ => ?_⟩
  · refine (value P Z r).injective ?_
    rw [value_apply hglyph, LinearEquiv.apply_symm_apply, hv r V hV]
  · obtain ⟨V, hV⟩ := hex (sphere P hglyph X X')
    rw [LinearEquiv.eq_symm_apply, ← value_apply hglyph P Z φ (sphere P hglyph X X'), hφ _ V hV,
      hv _ V hV]

include hglyph in
/-- The bilinear maps that a theory gives to a family of balls with two holes, one for any three
spheres, are one bilinear map of the limits. -/
theorem existsUnique_bilin {a₁ b₁ a₂ b₂ : A.data.D3} {f₁ g₁ : SurfaceWord A.data a₁ b₁}
    {f₂ g₂ : SurfaceWord A.data a₂ b₂} {X X' : StepSequence G f₁ g₁} {Y Y' : StepSequence G f₂ g₂}
    {W W' : StepSequence G f g}
    (F : Z.obj (P.sphere X X') →ₗ[k] Z.obj (P.sphere Y Y') →ₗ[k] Z.obj (P.sphere W W'))
    (B : ∀ (r : SphereDiagram glyph X X') (s : SphereDiagram glyph Y Y')
      (t : SphereDiagram glyph W W'), DefectBordism (r.obj.tensor s.obj) t.obj → Prop)
    (hex : ∀ r s t, ∃ V, B r s t V)
    (hF : ∀ r s t V, B r s t V → ∀ x y, value P Z t (bilin Z V.toHom x y) =
      F (value P Z r x) (value P Z s y)) :
    ∃! Φ : threeMorphisms glyph Z X X' →ₗ[k] threeMorphisms glyph Z Y Y' →ₗ[k]
        threeMorphisms glyph Z W W',
      ∀ φ ψ r s t V, B r s t V → (Φ φ ψ).1 t = bilin Z V.toHom (φ.1 r) (ψ.1 s) := by
  refine ⟨(F.compl₁₂ (limitEquiv hglyph P Z X X').toLinearMap
    (limitEquiv hglyph P Z Y Y').toLinearMap).compr₂ (limitEquiv hglyph P Z W W').symm.toLinearMap,
    fun φ ψ r s t V hV => ?_, fun Φ hΦ => ?_⟩
  · refine (value P Z t).injective ?_
    rw [value_apply hglyph, hF r s t V hV, value_apply hglyph, value_apply hglyph]
    exact LinearEquiv.apply_symm_apply _ _
  · refine LinearMap.ext fun φ => LinearMap.ext fun ψ => ?_
    obtain ⟨V, hV⟩ := hex (sphere P hglyph X X') (sphere P hglyph Y Y') (sphere P hglyph W W')
    refine ((limitEquiv hglyph P Z W W').eq_symm_apply).2 ?_
    rw [← value_apply hglyph P Z (Φ φ ψ) (sphere P hglyph W W'), hΦ φ ψ _ _ _ V hV, hF _ _ _ V hV,
      value_apply hglyph, value_apply hglyph]
    rfl

section Operations

include hglyph

/-- The identity of `X`: the values of `Z` on the cubes over `X` are one element of the limit. -/
theorem existsUnique_identity (X : StepSequence G f g) :
    ∃! φ : threeMorphisms glyph Z X X, ∀ (r : SphereDiagram glyph X X)
      (V : DefectBordism (DefectObj.empty D) r.obj),
      V.IsBall (productMark glyph X) ![1, 1, 1] r.chart → φ.1 r = vec Z V.toHom := by
  obtain ⟨P⟩ := nonempty_presentation hglyph
  exact existsUnique_vec hglyph P Z _ _ (fun r => BallExistence.product hglyph r.chart)
    fun _ _ hV => value_product P Z hV

/-- Vertical composition: the values of `Z` on the boxes in which the cube between `Y` and `W`
stands on that between `X` and `Y` are one bilinear map of the limits. -/
theorem existsUnique_vcomp (X Y W : StepSequence G f g) :
    ∃! Φ : threeMorphisms glyph Z X Y →ₗ[k] threeMorphisms glyph Z Y W →ₗ[k]
        threeMorphisms glyph Z X W,
      ∀ φ ψ (r : SphereDiagram glyph X Y) (s : SphereDiagram glyph Y W)
        (t : SphereDiagram glyph X W) (V : DefectBordism (r.obj.tensor s.obj) t.obj),
        V.IsBallWithHoles (vcompMark glyph X Y W) ![1, 1, 2] t.chart r.chart 0 s.chart
          (Pi.single 2 1) → (Φ φ ψ).1 t = bilin Z V.toHom (φ.1 r) (ψ.1 s) := by
  obtain ⟨P⟩ := nonempty_presentation hglyph
  exact existsUnique_bilin hglyph P Z _ _
    (fun r s t => BallExistence.vcomp hglyph r.chart s.chart t.chart)
    fun _ _ _ _ hV => value_vcomp P Z hV

/-- Horizontal composition: the values of `Z` on the boxes in which the cube between `Y` and `Y'`
stands beside that between `X` and `X'` are one bilinear map of the limits. -/
theorem existsUnique_hcomp {h : SurfaceWord A.data a b} (X X' : StepSequence G f g)
    (Y Y' : StepSequence G g h) :
    ∃! Φ : threeMorphisms glyph Z X X' →ₗ[k] threeMorphisms glyph Z Y Y' →ₗ[k]
        threeMorphisms glyph Z (X.comp Y) (X'.comp Y'),
      ∀ φ ψ (r : SphereDiagram glyph X X') (s : SphereDiagram glyph Y Y')
        (t : SphereDiagram glyph (X.comp Y) (X'.comp Y'))
        (V : DefectBordism (r.obj.tensor s.obj) t.obj),
        V.IsBallWithHoles (hcompMark (cellPicture glyph X X') (cellPicture glyph Y Y')) ![1, 2, 1]
          t.chart r.chart (Pi.single 1 1) s.chart 0 →
          (Φ φ ψ).1 t = bilin Z V.toHom (φ.1 r) (ψ.1 s) := by
  obtain ⟨P⟩ := nonempty_presentation hglyph
  exact existsUnique_bilin hglyph P Z _ _
    (fun r s t => BallExistence.hcomp hglyph r.chart s.chart t.chart)
    fun _ _ _ _ hV => value_hcomp P Z hV

variable {f' : SurfaceWord A.data a b} {h h' : SurfaceWord A.data b c}

/-- The Gray product: the values of `Z` on the boxes in which the cube between `Y` and `Y'` stands
behind that between `X` and `X'` are one bilinear map of the limits. -/
theorem existsUnique_box (X X' : StepSequence G f f') (Y Y' : StepSequence G h h') :
    ∃! Φ : threeMorphisms glyph Z X X' →ₗ[k] threeMorphisms glyph Z Y Y' →ₗ[k]
        threeMorphisms glyph Z (X.box Y) (X'.box Y'),
      ∀ φ ψ (r : SphereDiagram glyph X X') (s : SphereDiagram glyph Y Y')
        (t : SphereDiagram glyph (X.box Y) (X'.box Y'))
        (V : DefectBordism (r.obj.tensor s.obj) t.obj),
        V.IsBallWithHoles (boxMark glyph X X' Y Y') ![2, 2, 1] t.chart r.chart
          (Pi.single 0 1 + Pi.single 1 1) s.chart 0 →
          (Φ φ ψ).1 t = bilin Z V.toHom (φ.1 r) (ψ.1 s) := by
  obtain ⟨P⟩ := nonempty_presentation hglyph
  exact existsUnique_bilin hglyph P Z _ _
    (fun r s t => BallExistence.box hglyph r.chart s.chart t.chart)
    fun _ _ _ _ hV => value_box P Z hV

/-- The tensorator: the values of `Z` on the cubes in which `X` and `Y` cross are one element of
the limit. -/
theorem existsUnique_crossing (X : StepSequence G f f') (Y : StepSequence G h h') :
    ∃! φ : threeMorphisms glyph Z
        ((X.box (.nil (f := h))).comp (StepSequence.box (.nil (f := f')) Y))
        ((StepSequence.box (.nil (f := f)) Y).comp (X.box (.nil (f := h')))),
      ∀ r (V : DefectBordism (DefectObj.empty D) r.obj),
        V.IsBall (crossingMark glyph X Y) ![2, 2, 1] r.chart → φ.1 r = vec Z V.toHom := by
  obtain ⟨P⟩ := nonempty_presentation hglyph
  exact existsUnique_vec hglyph P Z _ _ (fun r => BallExistence.crossing hglyph r.chart)
    fun _ _ hV => value_crossing P Z hV

end Operations

section Duals

variable {f g : SurfaceWord A.data a b}

/-- The evaluation of `X`: the values of `Z` on the cubes over `X` bent into an arch are one
element of the limit. -/
theorem existsUnique_ev (X : FoldedSequence f g) :
    ∃! φ : threeMorphisms FoldedLabel.glyph Z (X.comp (FoldedSequence.dagger X)) .nil,
      ∀ r (V : DefectBordism (DefectObj.empty D) r.obj),
        V.IsBall (evMark X) ![1, 1, 1] r.chart → φ.1 r = vec Z V.toHom := by
  obtain ⟨P⟩ := nonempty_dualPresentation A
  exact existsUnique_vec FoldedLabel.isLineOrFold_glyph P.toPresentation Z _ _
    (fun r => BallExistence.arch r.chart) fun _ _ hV => value_arch P Z hV

/-- The coevaluation of `X`: the values of `Z` on the cubes over `X` bent into a valley are one
element of the limit. -/
theorem existsUnique_coev (X : FoldedSequence f g) :
    ∃! φ : threeMorphisms FoldedLabel.glyph Z .nil (StepSequence.comp (FoldedSequence.dagger X) X),
      ∀ r (V : DefectBordism (DefectObj.empty D) r.obj),
        V.IsBall (coevMark X) ![1, 1, 1] r.chart → φ.1 r = vec Z V.toHom := by
  obtain ⟨P⟩ := nonempty_dualPresentation A
  exact existsUnique_vec FoldedLabel.isLineOrFold_glyph P.toPresentation Z _ _
    (fun r => BallExistence.valley r.chart) fun _ _ hV => value_valley P Z hV

/-- The triangulator of `f`: the values of `Z` on the balls in which the Z of `f` is pulled straight
are one element of the limit. -/
theorem existsUnique_triangulator (f : SurfaceWord A.data a b) :
    ∃! φ : threeMorphisms FoldedLabel.glyph Z (FoldedSequence.zorro f) (FoldedSequence.straight f),
      ∀ r (V : DefectBordism (DefectObj.empty D) r.obj),
        V.IsStraighteningBall f r.chart → φ.1 r = vec Z V.toHom := by
  obtain ⟨P⟩ := nonempty_dualPresentation A
  exact existsUnique_vec FoldedLabel.isLineOrFold_glyph P.toPresentation Z _ _
    (fun r => BallExistence.straightening r.chart) fun _ _ hV => value_straightening P Z hV

end Duals

end DefectTQFT

end
