import Canon.InfinityCat.AlgebraObjects
import Canon.InfinityCat.LeftModuleObject
import Canon.InfinityCat.LinearFunctors

/-!
# Infinity-categories of left modules

For an infinity-category left tensored over a monoidal infinity-category `p : A ⟶ N(Δᵒᵖ)`,
given by `r : M ⟶ A`, a left module is a section of `r ≫ p` whose image in `A` is an algebra
and that sends the inclusions of intervals keeping the last vertex to coCartesian edges.

## Main definitions

* `InfinityCat.IsLeftModule p r F`: the section `F` is a left module.
* `InfinityCat.leftModules p r`: the infinity-category `LMod(M)`.
* `InfinityCat.leftModulesToAlgebras p r`: a module to the algebra that acts on it.
* `InfinityCat.leftModulesOver p r a`: the infinity-category `LMod_a(M)`.
* `InfinityCat.leftModulesForget p r a`: a module to its underlying object.
* `InfinityCat.IsRestrictionOfScalars p r f G`: `G` is restriction along `f`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {A M : SSet.{u}} (p : A ⟶ NDelta.{u} 1) (r : M ⟶ A)

/-- A map `F : N(Δᵒᵖ) ⟶ M` is a *left module* in the infinity-category left tensored over
`p : A ⟶ N(Δᵒᵖ)` by `r : M ⟶ A` if `F ≫ r` is an algebra, so that `F` is a section of `r ≫ p`,
and `F` sends every inclusion of an interval that keeps the last vertex to an edge that is
coCartesian over `N(Δᵒᵖ)`.

See more: lurie-ha p.519 ; lurie-ha p.516
Convention: modules are taken in the model over `N(Δᵒᵖ)`; `p` and `r` may be any maps. -/
structure IsLeftModule (F : NDelta.{u} 1 ⟶ M) : Prop where
  /-- The image in the monoidal infinity-category is an algebra. -/
  isAlgebra : IsDeltaAlg (𝟙 (NDelta.{u} 1)) p (F ≫ r)
  /-- The inclusions of intervals that keep the last vertex go to coCartesian edges. -/
  isCoCartesianEdge :
    ∀ e, NDelta.IsLastVertexEdge e → IsCoCartesianEdge (r ≫ p) (F.app _ e)

/-- The infinity-category `LMod(M)` of left modules: the full simplicial subset of the sections
of `r ≫ p` spanned by the left modules.

See more: lurie-ha p.519 ; lurie-ha p.516
Convention: as for a single left module, the model is that over `N(Δᵒᵖ)`. -/
noncomputable def leftModules : ((ihom (NDelta.{u} 1)).obj M).Subcomplex :=
  fibre ((ihom (NDelta.{u} 1)).map (r ≫ p))
      (homVertexEquiv (NDelta.{u} 1) (NDelta.{u} 1) (𝟙 _)) ⊓
    fullSubcomplex ((ihom (NDelta.{u} 1)).obj M)
      {x | IsLeftModule p r ((homVertexEquiv (NDelta.{u} 1) M).symm x)}

/-- The vertices of the maps into `A` are carried to composites. -/
theorem homVertexEquiv_symm_map (x : ((ihom (NDelta.{u} 1)).obj M) _⦋0⦌) :
    (homVertexEquiv (NDelta.{u} 1) A).symm (((ihom (NDelta.{u} 1)).map r).app _ x) =
      (homVertexEquiv (NDelta.{u} 1) M).symm x ≫ r := by
  obtain ⟨F, rfl⟩ := (homVertexEquiv (NDelta.{u} 1) M).surjective x
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_eq, homVertexEquiv_eq_yonedaEquiv,
    homVertexEquiv_eq_yonedaEquiv, ← yonedaEquiv_comp, ← MonoidalClosed.curry_natural_right,
    Category.assoc]

/-- The image of a left module is an algebra, in every dimension. -/
theorem range_leftModules_le :
    Subcomplex.range ((leftModules p r).ι ≫ (ihom (NDelta.{u} 1)).map r) ≤
      DeltaAlg (𝟙 (NDelta.{u} 1)) p := by
  rintro Δ _ ⟨x, rfl⟩
  refine ⟨?_, fun v => ?_⟩
  · have h := x.2.1
    rw [Functor.map_comp] at h
    exact h
  · have h := (x.2.2 v).isAlgebra
    rw [← homVertexEquiv_symm_map r, NatTrans.naturality_apply] at h
    exact h

/-- The forgetful map `θ : LMod(M) → Alg(A)` that sends a module to the algebra acting on it.

See more: lurie-ha p.518
Convention: in the model over `N(Δᵒᵖ)` the restriction to the algebra is composition with `r`; `p` and `r` may be any maps. -/
noncomputable def leftModulesToAlgebras :
    (leftModules p r : SSet.{u}) ⟶ (algebraObjects p) :=
  Subcomplex.lift ((leftModules p r).ι ≫ (ihom (NDelta.{u} 1)).map r) (range_leftModules_le p r)

/-- The infinity-category `LMod_a(M)` of left modules over the algebra `a`: the fibre of the
forgetful map over `a`.

See more: lurie-ha p.516 ; lurie-ha p.517
Convention: the strict fibre of the forgetful map, in the model over `N(Δᵒᵖ)`. -/
noncomputable abbrev leftModulesOver (a : (algebraObjects p) _⦋0⦌) : SSet.{u} :=
  fibre (leftModulesToAlgebras p r) a

/-- The map from `LMod(M)` to the underlying infinity-category: evaluation at `[0]`. -/
noncomputable def leftModulesUnderlyingMap :
    (leftModules p r : SSet.{u}) ⟶ tensoredUnderlying p r :=
  Subcomplex.lift ((leftModules p r).ι ≫ evalVertex M (NDelta.pt fun _ => ⦋0⦌))
    (range_evalVertex_le (r ≫ p) (𝟙 _) (NDelta.pt fun _ => ⦋0⦌) inf_le_left)

/-- The forgetful map `LMod_a(M) → M` that sends a module to its underlying object.

See more: lurie-ha p.530
Convention: in the model over `N(Δᵒᵖ)` evaluation at the module point is evaluation at `[0]`, with values in the fibre over it; `p` and `r` may be any maps. -/
noncomputable def leftModulesForget
    (a : (algebraObjects p) _⦋0⦌) :
    leftModulesOver p r a ⟶ tensoredUnderlying p r :=
  Subcomplex.ι _ ≫ leftModulesUnderlyingMap p r

variable {p r}

/-- For an edge `f` of algebras from `a` to `b`, a map `G : LMod_b(M) ⟶ LMod_a(M)` is *restriction
along `f`* if there is a natural transformation in `LMod(M)`, lying over `f`, from `G` to the
inclusion of `LMod_b(M)` whose components are invertible on underlying objects.

See more: lurie-ha p.527
Convention: the functor between fibres of the Cartesian fibration `θ : LMod(M) → Alg(A)` that corresponds to `f`, its Cartesian edges taken in the form of the source's criterion: those that are invertible in `M`. -/
def IsRestrictionOfScalars {a b : (algebraObjects p) _⦋0⦌}
    (f : Edge a b) (G : leftModulesOver p r b ⟶ leftModulesOver p r a) : Prop :=
  ∃ h : leftModulesOver p r b ⊗ Δ[1] ⟶ (leftModules p r : SSet.{u}),
    h ≫ leftModulesToAlgebras p r =
        snd (leftModulesOver p r b) Δ[1] ≫ yonedaEquiv.symm f.edge ∧
      ι₀ ≫ h = G ≫ Subcomplex.ι _ ∧ ι₁ ≫ h = Subcomplex.ι _ ∧
      IsInvertibleTransformation (h ≫ leftModulesUnderlyingMap p r)

end InfinityCat
