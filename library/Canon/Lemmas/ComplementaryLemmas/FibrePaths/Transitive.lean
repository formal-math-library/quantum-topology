/-
Paths between the fibre functors of finite étale covers act transitively on connected covers.
-/
import Canon.Lemmas.ComplementaryLemmas.FibrePaths.Basic

/-!
# Paths act transitively on the fibres of connected covers

Let `Y` be a connected finite étale cover of a connected scheme `X`.  For any points `s` and `t` of
its fibres over two geometric points there is a path that carries `s` to `t`.  In particular the
étale fundamental group acts transitively on the fibres of `Y`.

## Main results

All names are in `ComplementaryLemmas.FibrePaths`.

* `fib_surjective`: a map from a nonempty cover to a connected one is surjective on fibres.
* `exists_path_app_eq`: there is a path with a given effect on one point.
-/

open CategoryTheory Limits AlgebraicGeometry

universe u

noncomputable section

namespace ComplementaryLemmas.FibrePaths

variable {X : Scheme.{u}}

/-- A map of covers from a nonempty one to a connected one is surjective on fibres. -/
theorem fib_surjective {P Y : X.FiniteEtale} [Nonempty P.left] [PreconnectedSpace Y.left]
    (f : P ⟶ Y) (y : X.GeometricPoint) : Function.Surjective (fib y f) := by
  intro t
  have hf : f.left ≫ proj Y = proj P := MorphismProperty.Over.w f
  have h₁ : IsFinite (f.left ≫ proj Y) := hf ▸ inferInstance
  have h₂ : Etale (f.left ≫ proj Y) := hf ▸ inferInstance
  have : IsFinite f.left := IsFinite.of_comp f.left (proj Y)
  have : Etale f.left := Etale.of_comp f.left (proj Y)
  let Q : Y.left.FiniteEtale := MorphismProperty.Over.mk ⊤ f.left ⟨inferInstance, inferInstance⟩
  have : Nonempty Q.left := ‹Nonempty P.left›
  obtain ⟨s⟩ := nonempty_fib (X := Y.left) ⟨y.field, toHom t⟩ Q
  let s' : Spec (.of y.field) ⟶ P.left := toHom (X := Y.left) s
  have hs : s' ≫ f.left = toHom t := toHom_proj (X := Y.left) s
  refine ⟨ofHom s' ?_, toHom_injective hs⟩
  rw [← hf]
  exact ((reassoc_of% hs) (proj Y)).trans (toHom_proj t)

variable [PreconnectedSpace X] {x y : X.GeometricPoint}

/-- There is a compatible system of points over `ȳ` with a given point on one connected cover. -/
theorem exists_isCompatible_eq (P : PointedCover x) (t : Fib y P.cover) :
    ∃ s : ∀ Q : PointedCover x, Fib y Q.cover, IsCompatible s ∧ s P = t := by
  let F : PointedCover x ⥤ Type u :=
    ObjectProperty.ι _ ⋙ CategoryOfElements.π _ ⋙ Scheme.FiniteEtale.fiberFunctor y
  have (Q : PointedCover x) : Finite (F.obj Q) := finite_fib y Q.cover
  have (Q : PointedCover x) : Nonempty (F.obj Q) := nonempty_fib y Q.cover
  obtain ⟨s, hs⟩ := F.eval_section_surjective_of_surjective
    (fun Q R f ↦ fib_surjective (PointedCover.toCover f) y) P t
  exact ⟨s.1, fun f ↦ s.2 f, hs⟩

/-- **Paths act transitively**: for points `s` and `t` of the fibres of a connected cover over two
geometric points there is a path that carries `s` to `t`. -/
theorem exists_path_app_eq {Y : X.FiniteEtale} [ConnectedSpace Y.left] (s : Fib x Y)
    (t : Fib y Y) : ∃ γ : Scheme.FiniteEtale.fiberFunctor x ≅ Scheme.FiniteEtale.fiberFunctor y,
      γ.hom.app Y s = t := by
  let P : PointedCover x := PointedCover.mk Y ‹_› s
  obtain ⟨z, hz, hP⟩ := exists_isCompatible_eq P t
  obtain ⟨γ, hγ⟩ := hz.exists_path
  exact ⟨γ, (hγ P).trans hP⟩

end ComplementaryLemmas.FibrePaths
