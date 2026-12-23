import Canon.Bridge.Proofs.HigherBord.Natural.Framed
import Canon.CobordismLow.Structured.Proofs.Opens.Fields
import Canon.Lemmas.HigherCat.ExtendedSingular

/-!
# Frames and continuous framed bordisms

A family of points of a space `P` with an action of the orthogonal group, over a topological
simplex, turns a family of framed bordisms over it into a family of bordisms with fields of
classes: at a point the class of the point of `P` at its parameter and of the framing there.
With simplices of `P` on extended simplices this is a pairing, natural in the indices and
unchanged when the framings and the points are moved by the same orthogonal matrices.

## Main definitions

* `CobordismLow.frameFamily u σ`: a framed family with the structure of a family of points.
* `CobordismLow.pointPairing P d`: the pairing at an index.

## Main results

* `CobordismLow.frameFamily_changeBy`: invariance under the orthogonal group.
* `CobordismLow.pointPairing_natural`: naturality in the indices.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord Canon Canon.Bordism

namespace CobordismLow

variable {n m m' : ℕ} {k k' : Fin n → ℕ} {a b : SimplexCategory}
  {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]
  [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) P] [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) Q]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) Q]

/-- A family of points of `P` and a framed family give a family with fields of classes. -/
noncomputable def frameFamily (u : C(Canon.TopologicalSimplex a.len, P))
    (σ : StructuredFamily (framingStructure n) m k a) :
    StructuredFamily (fieldStructure (structureClassType n P)) m k a :=
  ⟨σ.family,
    TangentialStructure.toTangentField (TangentialStructure.ofFraming u (σ.str : Framing _))⟩

/-- Families with structures from points are reindexed with the family of points pulled back. -/
theorem frameFamily_reindex (u : C(Canon.TopologicalSimplex b.len, P))
    (σ : StructuredFamily (framingStructure n) m k b) (φ : Fin m → Option (Fin m'))
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) :
    (frameFamily u σ).reindex φ g f =
      frameFamily (u.comp (Canon.TopologicalSimplex.map f)) (σ.reindex φ g f) :=
  rfl

/-- Over the same simplex, with the same family of points. -/
theorem frameFamily_reindex_id (u : C(Canon.TopologicalSimplex a.len, P))
    (σ : StructuredFamily (framingStructure n) m k a) (φ : Fin m → Option (Fin m'))
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) :
    (frameFamily u σ).reindex φ g (𝟙 a) = frameFamily u (σ.reindex φ g (𝟙 a)) :=
  (frameFamily_reindex u σ φ g (𝟙 a)).trans (congrArg (frameFamily · (σ.reindex φ g (𝟙 a)))
    (by rw [Canon.TopologicalSimplex.map_id, ContinuousMap.comp_id]))

/-- Moving the points and the framings by the same matrices changes nothing. -/
theorem frameFamily_changeBy
    (g : C(Canon.TopologicalSimplex a.len, Matrix.orthogonalGroup (Fin n) ℝ))
    (u : C(Canon.TopologicalSimplex a.len, P)) (σ : StructuredFamily (framingStructure n) m k a) :
    frameFamily ⟨fun s ↦ g s • u s, g.continuous.smul u.continuous⟩
        ⟨σ.family, (σ.str : Framing _).changeBy g⟩ = frameFamily u σ :=
  congrArg (fun τ ↦ (⟨σ.family, TangentialStructure.toTangentField τ⟩ :
      StructuredFamily (fieldStructure (structureClassType n P)) m k a))
    (TangentialStructure.ofFraming_changeBy g u (σ.str : Framing _))

/-- An equivariant map of spaces of points, on classes. -/
def mapPoint (c : C(P, Q)) (hc : ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) x, c (g • x) = g • c x) :
    C((structureClassType n P).Value, (structureClassType n Q).Value) where
  toFun := Quotient.map (fun z ↦ (c z.1, z.2)) fun _ _ ⟨g, h₁, h₂⟩ ↦
    ⟨g, (hc g _).symm.trans (congrArg c h₁), h₂⟩
  continuous_toFun := Continuous.quotient_map'
    ((c.continuous.comp continuous_fst).prodMk continuous_snd) _

/-- Equivariant maps keep classes admissible. -/
theorem isAdmissible_mapPoint (c : C(P, Q))
    (hc : ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) x, c (g • x) = g • c x)
    (W : Submodule ℝ (Canon.Bordism.Ambient n)) (x : (structureClassType n P).Value)
    (h : (structureClassType n P).IsAdmissible W x) :
    (structureClassType n Q).IsAdmissible W (mapPoint c hc x) := by
  induction x using Quotient.inductionOn with | _ z =>
  intro u v e
  obtain ⟨g, -, hg⟩ := Quotient.exact e
  exact h (g • z.1) v (Quotient.sound ⟨g, rfl, hg⟩)

/-- A simplex on an extended simplex, on the topological simplex. -/
def stdRestrict {l : ℕ} (u : C(ExtSimplex l, P)) : C(Canon.TopologicalSimplex l, P) :=
  u.comp ⟨stdToExt, continuous_stdToExt⟩

/-- Restriction to topological simplices commutes with the affine maps. -/
theorem stdRestrict_map (u : C(ExtSimplex b.len, P)) (f : a ⟶ b) :
    stdRestrict (u.comp ⟨ExtSimplex.map f.toOrderHom, ExtSimplex.continuous_map f.toOrderHom⟩) =
      (stdRestrict u).comp (Canon.TopologicalSimplex.map f) :=
  ContinuousMap.ext fun s ↦ congrArg u (stdToExt_map f s).symm

variable (P) in
/-- The pairing of continuous framed bordisms with the simplices of `P` into bordisms with fields
of classes. -/
noncomputable def pointPairing (d : Local.Index n) :
    (Functor.uncurry.obj (Bridge.ofGammaSpace (Canon.PBordFr n))).obj d ⊗
        ContinuousMap.yonedaPresheaf extSimplexTop P ⟶
      (Opens.fieldBord (structureClassType n P)).obj d where
  app L := ↾fun z ↦ frameFamily (a := L.unop) (stdRestrict z.2) z.1
  naturality L L' f := by
    ext z
    exact (congrArg (fun w ↦ frameFamily (a := L'.unop) w
      (((Functor.uncurry.obj (Bridge.ofGammaSpace (Canon.PBordFr n))).obj d).map f z.1 :
        StructuredFamily (framingStructure n) _ _ _))
      (stdRestrict_map z.2 f.unop)).trans
        (frameFamily_reindex (stdRestrict z.2) z.1 some (fun _ ↦ OrderHom.id) f.unop).symm

variable (P) in
/-- The pairing is natural in the indices. -/
theorem pointPairing_natural (d d' : Local.Index n) (f : d ⟶ d') :
    (Functor.uncurry.obj (Bridge.ofGammaSpace (Canon.PBordFr n))).map f ▷ _ ≫
        pointPairing P d' =
      pointPairing P d ≫ (Opens.fieldBord (structureClassType n P)).map f := by
  ext L z
  exact (congrArg (frameFamily (stdRestrict z.2)) (Opens.gammaSpace_map_apply f z.1)).trans
    ((frameFamily_reindex_id (stdRestrict z.2) z.1 _ _).symm.trans
      (Opens.fieldBord_map_apply f _).symm)

end CobordismLow
