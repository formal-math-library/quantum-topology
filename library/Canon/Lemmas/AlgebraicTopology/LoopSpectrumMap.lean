/-
Maps of loop spectra over the line, and the maps they induce on the points of the level `ℝ`.
-/
import Canon.Lemmas.AlgebraicTopology.BasedSpaceSpectrum
import Canon.Lemmas.AlgebraicTopology.LoopSpectrum

/-!
# Maps of loop spectra over the line

The loop spectrum `CoordinateFree.LoopSpectrum.loopSpec x₀` of a based space `(X, x₀)` over the
line has the space `Ω X` on the level `0` and the space `X`, as the based maps `S⁰ → X`, on the
level `ℝ`.

* `CoordinateFree.LoopSpectrum.loopMap`: the map of loop spectra of a based map, with
  `loopMap_comp` and `loopMap_id`.
* `CoordinateFree.LoopSpectrum.levelPoint`: a point of `X` as a point of the level `ℝ`.
* `CoordinateFree.LoopSpectrum.levelMap`: the map `X → Y` that a map of loop spectra induces on
  the points of the level `ℝ`; it is based (`levelMap_base`), turns the identity and composites
  into the identity and composites (`levelMap_id`, `levelMap_comp`), gives back a based map from
  its map of loop spectra (`levelMap_loopMap`), depends continuously on the map of spectra
  (`continuous_levelMap_apply`) and, for a discrete `Y`, is the same at the two ends of a
  homotopy (`levelMap_eq_of_continuous`).
-/

noncomputable section

namespace CoordinateFree.LoopSpectrum

open CategoryTheory OnePoint

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {x₀ : X} {y₀ : Y} {z₀ : Z}

/-- The map of loop spectra over the line of a based map `φ : (X, x₀) → (Y, y₀)`: on both
levels the loops are composed with `φ`. -/
def loopMap (φ : C(X, Y)) (hφ : φ x₀ = y₀) : loopSpec x₀ ⟶ loopSpec y₀ :=
  ObjectProperty.homMk
    { map := fun V => loopPush _ φ hφ V
      map_base := fun V => loopPush_base _ φ hφ V
      map_structureMap := fun _ _ _ _ => rfl }

/-- The map of loop spectra of a composite of based maps is the composite. -/
theorem loopMap_comp (φ : C(X, Y)) (hφ : φ x₀ = y₀) (ψ : C(Y, Z)) (hψ : ψ y₀ = z₀) :
    loopMap φ hφ ≫ loopMap ψ hψ = loopMap (ψ.comp φ) ((congrArg ψ hφ).trans hψ) :=
  rfl

/-- The map of loop spectra of the identity is the identity. -/
theorem loopMap_id : loopMap (ContinuousMap.id X) rfl = 𝟙 (loopSpec x₀) :=
  rfl

/-- The orthogonal complement of the line in itself is zero. -/
theorem eq_zero_of_top (b : ↥((⊤ : Submodule ℝ ℝ) ⊓ (topIdx.1)ᗮ)) : b = 0 :=
  Subtype.ext ((Submodule.mem_bot ℝ).1 ((⊤ : Submodule ℝ ℝ).inf_orthogonal_eq_bot ▸ b.2))

/-- The sphere `S^{ℝ - ℝ}` of the level `ℝ` of the line has two points and is discrete. -/
theorem discreteTopology_sphere_top :
    DiscreteTopology (OnePoint ↥((⊤ : Submodule ℝ ℝ) ⊓ (topIdx.1)ᗮ)) := by
  have : Subsingleton ↥((⊤ : Submodule ℝ ℝ) ⊓ (topIdx.1)ᗮ) :=
    ⟨fun a b => (eq_zero_of_top a).trans (eq_zero_of_top b).symm⟩
  have : Finite (OnePoint ↥((⊤ : Submodule ℝ ℝ) ⊓ (topIdx.1)ᗮ)) :=
    inferInstanceAs (Finite (Option _))
  infer_instance

variable (x₀) in
/-- A point `x` of `X` as a point of the level `ℝ` of the loop spectrum: the based map
`S⁰ → X` with the value `x` at the origin. -/
def levelPoint (x : X) : (loopSpec x₀).obj.space topIdx :=
  ⟨⟨fun a => a.elim x₀ fun _ => x,
    haveI := discreteTopology_sphere_top
    continuous_of_discreteTopology⟩, rfl⟩

/-- The point of the level `ℝ` given by `x` has the value `x` at the origin. -/
theorem evalZero_levelPoint (x : X) : evalZero x₀ ⊤ (levelPoint x₀ x) = x :=
  rfl

/-- A point of the level `ℝ` is given by its value at the origin. -/
theorem levelPoint_evalZero (γ : (loopSpec x₀).obj.space topIdx) :
    levelPoint x₀ (evalZero x₀ ⊤ γ) = γ :=
  Subtype.ext (ContinuousMap.ext fun a => by
    induction a using OnePoint.rec with
    | infty => exact γ.2.symm
    | coe b =>
      obtain rfl := eq_zero_of_top b
      rfl)

/-- The base point of `X` gives the base point of the level `ℝ`. -/
theorem levelPoint_base : levelPoint x₀ x₀ = (loopSpec x₀).obj.base topIdx :=
  Subtype.ext (ContinuousMap.ext fun a => by
    induction a using OnePoint.rec <;> rfl)

/-- The map `X → Y` that a map of loop spectra over the line induces on the points of the
level `ℝ`. -/
def levelMap (f : loopSpec x₀ ⟶ loopSpec y₀) : X → Y :=
  fun x => evalZero y₀ ⊤ (f.hom.map topIdx (levelPoint x₀ x))

/-- The map on the points of the level `ℝ` is based. -/
theorem levelMap_base (f : loopSpec x₀ ⟶ loopSpec y₀) : levelMap f x₀ = y₀ := by
  unfold levelMap
  rw [levelPoint_base, f.hom.map_base]
  rfl

/-- The identity induces the identity on the points of the level `ℝ`. -/
theorem levelMap_id : levelMap (𝟙 (loopSpec x₀)) = id :=
  rfl

/-- A composite induces the composite on the points of the level `ℝ`. -/
theorem levelMap_comp (f : loopSpec x₀ ⟶ loopSpec y₀) (g : loopSpec y₀ ⟶ loopSpec z₀) :
    levelMap (f ≫ g) = levelMap g ∘ levelMap f :=
  funext fun x => congrArg (fun γ => evalZero z₀ ⊤ (g.hom.map topIdx γ))
    (levelPoint_evalZero (f.hom.map topIdx (levelPoint x₀ x))).symm

/-- The map of loop spectra of a based map `φ` induces `φ` on the points of the level `ℝ`. -/
theorem levelMap_loopMap (φ : C(X, Y)) (hφ : φ x₀ = y₀) : levelMap (loopMap φ hφ) = φ :=
  rfl

/-- The value of the induced map at a point depends continuously on the map of spectra. -/
theorem continuous_levelMap_apply (x : X) :
    Continuous fun f : loopSpec x₀ ⟶ loopSpec y₀ => levelMap f x :=
  (evalZero y₀ ⊤).continuous.comp (Spectrum.continuous_hom_apply topIdx (levelPoint x₀ x))

/-- Along a family of maps of loop spectra into the loop spectrum of a discrete space, indexed
by the unit interval and continuous on the level `ℝ`, the induced map on the points of that
level does not change. -/
theorem levelMap_eq_of_continuous [DiscreteTopology Y]
    (h : unitInterval → (loopSpec x₀ ⟶ loopSpec y₀))
    (hc : Continuous fun p : unitInterval × (loopSpec x₀).obj.space topIdx =>
      (h p.1).hom.map topIdx p.2) : levelMap (h 0) = levelMap (h 1) :=
  funext fun x => PreconnectedSpace.constant inferInstance
    ((evalZero y₀ ⊤).continuous.comp
      (hc.comp (Continuous.prodMk continuous_id (continuous_const (y := levelPoint x₀ x)))))
    (x := 0) (y := 1)

end CoordinateFree.LoopSpectrum

end
