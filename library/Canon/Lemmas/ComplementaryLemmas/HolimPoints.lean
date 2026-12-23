import Canon.AlgebraicTopology.HomotopyLimit.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj

/-!
# The points of a homotopy limit of spaces

A point of the homotopy limit of a diagram `D` of spaces on a small category `I` is a family of
continuous maps, one from the topological `n`-simplex to `D (iₙ)` for every chain
`i₀ ⟶ ⋯ ⟶ iₙ` of `I`, that is compatible with the faces and degeneracies of chains. The homotopy
limit carries the subspace topology of the product of the compact-open topologies.

## Main results

* `ComplementaryLemmas.holimHomeomorph`: the homeomorphism.
-/

universe u

open CategoryTheory Limits Opposite Simplicial

namespace ComplementaryLemmas

variable {I : Type u} [SmallCategory I] (D : I ⥤ TopCat.{u})

/-- The families of continuous maps from the topological `n`-simplices to the last values of the
chains of length `n`, compatible with all monotone maps of indices. -/
abbrev HolimPoints : Type u :=
  {θ : ∀ (n : ℕ) (E : ComposableArrows I n),
      C(stdSimplex ℝ (Fin (n + 1)), D.obj (E.obj (Fin.last n))) //
    ∀ (k n : ℕ) (α : Fin (k + 1) →o Fin (n + 1)) (E : ComposableArrows I n)
      (t : stdSimplex ℝ (Fin (k + 1))),
      θ n E (stdSimplex.map α t) = D.map (E.map (homOfLE (Fin.le_last (α (Fin.last k)))))
        (θ k (α.monotone.functor ⋙ E) t)}

/-- The maps from the realised simplices to the levels of the cosimplicial replacement that belong
to a point of the homotopy limit. -/
noncomputable def holimLevel (n : ℕ) (x : TopCat.holim D) :
    C(SSet.toTop.{u}.obj (SSet.stdSimplex.obj ⦋n⦌), D.cosimplicialReplacementCobar.obj ⦋n⦌) :=
  end_.π (functorCotensorProductDiagram TopCat.sSetCotensor SSet.stdSimplex
    D.cosimplicialReplacementCobar) ⦋n⦌ x

/-- These maps depend continuously on the point. -/
theorem continuous_holimLevel (n : ℕ) : Continuous (holimLevel D n) :=
  (end_.π (functorCotensorProductDiagram TopCat.sSetCotensor SSet.stdSimplex
    D.cosimplicialReplacementCobar) ⦋n⦌).hom.continuous

/-- These maps are compatible with the faces and degeneracies. -/
theorem holimLevel_map {k n : ℕ} (g : ⦋k⦌ ⟶ ⦋n⦌) (x : TopCat.holim D)
    (t : SSet.toTop.{u}.obj (SSet.stdSimplex.obj ⦋k⦌)) :
    D.cosimplicialReplacementCobar.map g (holimLevel D k x t) =
      holimLevel D n x (SSet.toTop.map (SSet.stdSimplex.map g) t) :=
  congrArg (fun φ : C(SSet.toTop.{u}.obj (SSet.stdSimplex.obj ⦋k⦌),
    D.cosimplicialReplacementCobar.obj ⦋n⦌) ↦ φ t)
    (ConcreteCategory.congr_hom (end_.condition (functorCotensorProductDiagram TopCat.sSetCotensor
      SSet.stdSimplex D.cosimplicialReplacementCobar) g) x)

/-- The projection of a level of the cosimplicial replacement to the factor of a chain. -/
noncomputable def replacementProj (n : ℕ) (E : ComposableArrows I n) :
    D.cosimplicialReplacementCobar.obj ⦋n⦌ ⟶ D.obj (E.obj (Fin.last n)) :=
  Pi.π _ E

/-- The faces and degeneracies of the cosimplicial replacement, on the factor of a chain. -/
theorem map_replacementProj {k n : ℕ} (g : ⦋k⦌ ⟶ ⦋n⦌) (E : ComposableArrows I n) :
    D.cosimplicialReplacementCobar.map g ≫ replacementProj D n E =
      replacementProj D k (g.toOrderHom.monotone.functor ⋙ E) ≫
        D.map (E.map (homOfLE (Fin.le_last (g.toOrderHom (Fin.last k))))) :=
  (Pi.lift_π _ _).trans (congrArg (_ ≫ ·) (Category.id_comp _))

/-- A point of a level of the cosimplicial replacement is given by its coordinates. -/
theorem replacement_ext {n : ℕ} {a b : D.cosimplicialReplacementCobar.obj ⦋n⦌}
    (h : ∀ E, replacementProj D n E a = replacementProj D n E b) : a = b :=
  ConcreteCategory.congr_hom (Pi.hom_ext (X := TopCat.of PUnit.{u + 1})
    (TopCat.ofHom (ContinuousMap.const _ a)) (TopCat.ofHom (ContinuousMap.const _ b))
    fun E ↦ TopCat.ext fun _ ↦ h E) PUnit.unit

/-- The coordinates of a point of the homotopy limit. -/
noncomputable def holimToPoints (x : TopCat.holim D) : HolimPoints D :=
  ⟨fun n E ↦ (replacementProj D n E).hom.comp ((holimLevel D n x).comp
    (⟨_, ⦋n⦌.toTopHomeo.{u}.symm.continuous⟩ : C(stdSimplex ℝ (Fin (n + 1)), _))),
    fun k n α E t ↦ by
      let g : ⦋k⦌ ⟶ ⦋n⦌ := SimplexCategory.Hom.mk α
      have h₁ : ⦋n⦌.toTopHomeo.{u}.symm (stdSimplex.map α t) =
          SSet.toTop.map (SSet.stdSimplex.map g) (⦋k⦌.toTopHomeo.symm t) :=
        SimplexCategory.toTopHomeo_symm_naturality_apply g t
      refine (congrArg (fun p ↦ replacementProj D n E (holimLevel D n x p)) h₁).trans ?_
      refine (congrArg (replacementProj D n E) (holimLevel_map D g x _)).symm.trans ?_
      exact ConcreteCategory.congr_hom (map_replacementProj D g E) _⟩

/-- The coordinates depend continuously on the point of the homotopy limit. -/
theorem continuous_holimToPoints : Continuous (holimToPoints D) :=
  Continuous.subtype_mk (continuous_pi fun n ↦ continuous_pi fun _ ↦
    (ContinuousMap.continuous_postcomp _).comp ((ContinuousMap.continuous_precomp _).comp
      (continuous_holimLevel D n))) _

/-- A point of the homotopy limit is given by its coordinates. -/
theorem holimToPoints_injective : Function.Injective (holimToPoints D) := by
  intro x y h
  refine ConcreteCategory.congr_hom (end_.hom_ext (X := TopCat.of PUnit.{u + 1})
    (f := TopCat.ofHom (ContinuousMap.const _ x)) (g := TopCat.ofHom (ContinuousMap.const _ y))
    fun n ↦ TopCat.ext fun _ ↦ ?_) PUnit.unit
  refine ContinuousMap.ext fun p ↦ replacement_ext D fun E ↦ ?_
  obtain ⟨q, rfl⟩ := n.toTopHomeo.symm.surjective p
  exact congrArg (fun θ : HolimPoints D ↦ θ.1 n.len E q) h

/-- The value of a coordinate of a compatible family depends continuously on the family and on the
point of the simplex. -/
theorem continuous_holimCoordinate (n : ℕ) (E : ComposableArrows I n) :
    Continuous fun p : HolimPoints D × SSet.toTop.{u}.obj (SSet.stdSimplex.obj ⦋n⦌) ↦
      p.1.1 n E (⦋n⦌.toTopHomeo p.2) := by
  have h : Continuous fun p : HolimPoints D × SSet.toTop.{u}.obj (SSet.stdSimplex.obj ⦋n⦌) ↦
      p.1.1 n E :=
    (continuous_apply E).comp ((continuous_apply n).comp
      (continuous_subtype_val.comp continuous_fst))
  exact h.eval (⦋n⦌.toTopHomeo.continuous.comp continuous_snd)

/-- The map to a level of the cosimplicial replacement that belongs to a compatible family. -/
noncomputable def pointsLevel (n : ℕ) :
    TopCat.of (HolimPoints D × SSet.toTop.{u}.obj (SSet.stdSimplex.obj ⦋n⦌)) ⟶
      D.cosimplicialReplacementCobar.obj ⦋n⦌ :=
  Pi.lift fun E : ComposableArrows I n ↦ TopCat.ofHom ⟨_, continuous_holimCoordinate D n E⟩

/-- The coordinates of this map. -/
theorem replacementProj_pointsLevel (n : ℕ) (E : ComposableArrows I n) (θ : HolimPoints D)
    (p : SSet.toTop.{u}.obj (SSet.stdSimplex.obj ⦋n⦌)) :
    replacementProj D n E (pointsLevel D n (θ, p)) = θ.1 n E (⦋n⦌.toTopHomeo p) :=
  ConcreteCategory.congr_hom (f := pointsLevel D n ≫ replacementProj D n E)
    (g := TopCat.ofHom ⟨_, continuous_holimCoordinate D n E⟩) (Pi.lift_π _ E) (θ, p)

/-- The point of the homotopy limit with given compatible coordinates. -/
noncomputable def pointsToHolim : TopCat.of (HolimPoints D) ⟶ TopCat.holim D :=
  end_.lift (F := functorCotensorProductDiagram TopCat.sSetCotensor SSet.stdSimplex
    D.cosimplicialReplacementCobar) (fun n ↦ TopCat.ofHom (pointsLevel D n.len).hom.curry)
    fun i j g ↦ TopCat.ext fun θ ↦ ContinuousMap.ext fun p ↦ replacement_ext D fun E ↦ by
      refine (ConcreteCategory.congr_hom (map_replacementProj D g E)
        (pointsLevel D i.len (θ, p))).trans ?_
      refine (congrArg (D.map (E.map (homOfLE (Fin.le_last (g.toOrderHom (Fin.last i.len))))))
        (replacementProj_pointsLevel D i.len (g.toOrderHom.monotone.functor ⋙ E) θ p)).trans ?_
      refine (θ.2 i.len j.len g.toOrderHom E (i.toTopHomeo p)).symm.trans ?_
      refine Eq.trans ?_ (replacementProj_pointsLevel D j.len E θ _).symm
      exact (congrArg (θ.1 j.len E) (SimplexCategory.toTopHomeo_naturality_apply g p)).symm

/-- The levels of this point. -/
theorem pointsToHolim_π (n : ℕ) :
    pointsToHolim D ≫ end_.π (functorCotensorProductDiagram TopCat.sSetCotensor SSet.stdSimplex
      D.cosimplicialReplacementCobar) ⦋n⦌ = TopCat.ofHom (pointsLevel D n).hom.curry :=
  end_.lift_π _ _ ⦋n⦌

/-- A compatible family consists of the coordinates of its point. -/
theorem holimToPoints_pointsToHolim (θ : HolimPoints D) :
    holimToPoints D (pointsToHolim D θ) = θ := by
  refine Subtype.ext (funext fun n ↦ funext fun E ↦ ContinuousMap.ext fun t ↦ ?_)
  refine (congrArg (fun φ : C(SSet.toTop.{u}.obj (SSet.stdSimplex.obj ⦋n⦌),
    D.cosimplicialReplacementCobar.obj ⦋n⦌) ↦ replacementProj D n E (φ (⦋n⦌.toTopHomeo.symm t)))
    (ConcreteCategory.congr_hom (pointsToHolim_π D n) θ)).trans ?_
  refine (replacementProj_pointsLevel D n E θ _).trans ?_
  exact congrArg (θ.1 n E) (⦋n⦌.toTopHomeo.apply_symm_apply t)

/-- **The points of a homotopy limit of spaces** are the compatible families of singular simplices,
one for every chain, with the subspace topology of the product of the compact-open topologies. -/
noncomputable def holimHomeomorph : TopCat.holim D ≃ₜ HolimPoints D where
  toFun := holimToPoints D
  invFun := pointsToHolim D
  left_inv _ := holimToPoints_injective D (holimToPoints_pointsToHolim D _)
  right_inv := holimToPoints_pointsToHolim D
  continuous_toFun := continuous_holimToPoints D
  continuous_invFun := (pointsToHolim D).hom.continuous

end ComplementaryLemmas
