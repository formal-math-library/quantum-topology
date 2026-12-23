import Canon.AlgebraicTopology.Spectrum.Symmetric.Truncation.CoSemifree.Instance

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet.SymmetricSpectrum.CoSemifreeInstanceSanity

open SSet.OpenCube

/-- Instance presence. -/
example (m : ℕ) : (SSet.SymmetricSpectrum.evaluation.{0} m).IsLeftAdjoint := inferInstance

/-- Check 1 (instance presence), in every universe: `ev_m` is a left adjoint, found by instance
search alone. -/
theorem evaluation_isLeftAdjoint_found.{u} (m : ℕ) :
    (SSet.SymmetricSpectrum.evaluation.{u} m).IsLeftAdjoint :=
  inferInstance

/-- The sphere spectrum `S` of simplicial sets. -/
noncomputable abbrev sph : SSet.SymmetricSpectrum.{0} := SSet.SymmetricSpectrum.sphereSpectrum

/-- The simplicial circle `S¹ = ev₁ S`, as a based `Σ₁`-simplicial set. -/
noncomputable abbrev circle : Under (𝟙_ (Action SSet.{0} (Equiv.Perm (Fin 1)))) :=
  (evaluation.{0} 1).obj sph

/-- The non-base simplex of `S⁰` in degree `j` (the empty tuple). -/
noncomputable abbrev s₀ (j : SimplexCategoryᵒᵖ) : (sph.X 0).obj j :=
  Option.some ⟨Fin.elim0, fun i => i.elim0⟩

/-- The interior `1`-simplex `id : [1] → [1]` of `Δ[1]`. -/
noncomputable abbrev t₁ : (Δ[1] : SSet.{0}).obj (op ⦋1⦌) := SSet.stdSimplex.objMk .id

/-- `t₁` is off `∂Δ[1]`. -/
theorem t₁_interior : CubeInterior (op ⦋1⦌) t₁ := SSet.stdSimplex.notMem_boundary 1

/-- The vertex of `Δ[0]` in degree `1` (the constant map `[1] → [0]`). -/
noncomputable abbrev y₀ : (SSet.stdSimplex.obj ⦋0⦌ : SSet.{0}).obj (op ⦋1⦌) :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)

/-- Every tuple of length `0` normalises to the non-base simplex of `S⁰`. -/
theorem normalize_zero {j : SimplexCategoryᵒᵖ} (w : Fin 0 → (Δ[1] : SSet.{0}).obj j) :
    OpenCube.normalize w = s₀ j :=
  (dif_pos fun i => i.elim0).trans (congrArg Option.some (Subtype.ext (funext fun i => i.elim0)))

/-- `[t₁] ≠ ∗` in `S¹`. -/
theorem normalize_t₁_ne_none : OpenCube.normalize (fun _ : Fin 1 => t₁) ≠ none := by
  rw [show OpenCube.normalize (fun _ : Fin 1 => t₁) = some ⟨fun _ => t₁, fun _ => t₁_interior⟩
    from dif_pos fun _ => t₁_interior]
  exact Option.some_ne_none _

/-- The unit of `ev₁ ⊣ P₁` at `S`, level `0`, read by its formula at the vertex `y₀` and the
interior `1`-simplex `t₁`: `η(∗₀)(y₀, t₁) = σ(∗₀, t₁) = [t₁]`, not the basepoint (a constant unit,
or one that evaluates at a face, fails). -/
theorem unitTrans_sphere_value :
    (((((coSemifreeUnitTrans 1).app sph).app 0).app (op ⦋0⦌) (s₀ _)) ⟨Nat.zero_le 1⟩).1.app
      (op ⦋1⦌) (y₀, fun _ => t₁) = OpenCube.normalize (fun _ : Fin 1 => t₁) := by
  refine (coSemifreeUnitTrans_apply 1 sph 0 (op ⦋0⦌) (s₀ _) (Nat.zero_le 1) (op ⦋1⦌) y₀
    (fun _ => t₁)).trans ?_
  have hy : (sph.X 0).map (SSet.stdSimplex.objEquiv y₀).op (s₀ (op ⦋0⦌)) = s₀ (op ⦋1⦌) :=
    normalize_zero _
  change iterStructureMap sph.σ 0 (op ⦋1⦌) 1
    ((sph.X 0).map (SSet.stdSimplex.objEquiv y₀).op (s₀ (op ⦋0⦌))) (fun _ => t₁) = _
  rw [hy]
  exact congrArg OpenCube.normalize (funext fun i => by fin_cases i; rfl)

/-- So the unit's vertex `η(∗₀)` of `(P₁ S¹)₀` is not the basepoint. -/
theorem unitTrans_sphere_ne_base :
    (((coSemifreeUnitTrans 1).app sph).app 0).app (op ⦋0⦌) (s₀ _) ≠
      ((coSemifreeObj 1 circle).base 0).app _ PUnit.unit := fun h => by
  have e := congrArg (fun z : ((coSemifreeObj 1 circle).X 0).obj (op ⦋0⦌) =>
    (z ⟨Nat.zero_le 1⟩).1.app (op ⦋1⦌) (y₀, fun _ => t₁)) h
  refine normalize_t₁_ne_none (unitTrans_sphere_value.symm.trans (e.trans ?_))
  rfl

/-- The counit of `ev₁ ⊣ P₁` at `S¹` inverts `map(S⁰, S¹) ≅ S¹`: it sends the map
`(y, ()) ↦ y^* x` back to `x` (evaluation at the identity simplex, not at a face). -/
theorem counitTrans_zeroIso (x : (circle.right.V).obj (op ⦋1⦌)) :
    ((coSemifreeCounitTrans 1).app circle).right.hom.app (op ⦋1⦌)
      (fun h => (equivariantSphereMapZeroIso circle (tailPerm h.down)).inv.app _ x) = x := by
  refine (coSemifreeCounitTrans_apply 1 circle (op ⦋1⦌) _).trans ?_
  exact (congrArg SSet.yonedaEquiv (Category.id_comp (SSet.yonedaEquiv.symm x))).trans
    (SSet.yonedaEquiv.apply_symm_apply x)

/-- The counit of `evaluationAdjunction 1` at `S¹`, on the class of `t₁`: `[t₁] ↦ [t₁] ≠ ∗`. -/
theorem adjunction_counit_t₁ :
    ((evaluationAdjunction 1).counit.app circle).right.hom.app (op ⦋1⦌)
      (fun h => (equivariantSphereMapZeroIso circle (tailPerm h.down)).inv.app _
        (OpenCube.normalize (fun _ : Fin 1 => t₁))) ≠ none := fun h =>
  normalize_t₁_ne_none ((counitTrans_zeroIso _).symm.trans h)

/-- The unit of `evaluationAdjunction 1` at `S`: the vertex `η(∗₀)` of `(P₁ S¹)₀` is not the
basepoint. -/
theorem adjunction_unit_ne_base :
    ((((evaluationAdjunction 1).unit.app sph).app 0).app (op ⦋0⦌) (s₀ _)) ≠
      ((coSemifreeObj 1 circle).base 0).app _ PUnit.unit :=
  unitTrans_sphere_ne_base

/-- The left triangle of `evaluationAdjunction 1` at `S`, on the class `[t₁]` of `S¹ = S₁`:
`ε(ev₁(η)[t₁]) = [t₁]`. -/
theorem adjunction_triangle_t₁ :
    ((evaluationAdjunction 1).counit.app circle).right.hom.app (op ⦋1⦌)
      (((((evaluationAdjunction 1).unit.app sph).app 1).app (op ⦋1⦌)
        (OpenCube.normalize (fun _ : Fin 1 => t₁)))) =
      OpenCube.normalize (fun _ : Fin 1 => t₁) := by
  have h := congrArg (fun g => g.right.hom.app (op ⦋1⦌) (OpenCube.normalize (fun _ : Fin 1 => t₁)))
    ((evaluationAdjunction 1).left_triangle_components sph)
  exact h

/-- `Δ[1]¹ → Δ[1]`, the coordinate `v ↦ v₀`. -/
def evalZero : sphereCube.{0} 1 ⟶ Δ[1] where
  app _ := TypeCat.ofHom fun v => v 0

/-- The identity of `S¹` as a `j`-simplex of `map_{ι}(S¹, S¹)`: `(y, v) ↦ [v₀]`. -/
noncomputable def idMapι (ι : Equiv.Perm (Fin 1) →* Equiv.Perm (Fin 1)) (j : SimplexCategoryᵒᵖ) :
    (equivariantSphereMap circle 1 ι).obj j :=
  ⟨snd _ _ ≫ evalZero ≫ sphereLevelι₁, fun i _ v hv => dif_neg fun h' => hv fun c => by
      rw [Fin.fin_one_eq_zero c]
      exact h' 0,
    fun π i y v => by
      rw [Subsingleton.elim π 1, map_one, map_one]
      rfl⟩

/-- On the constructed `P₁ S¹`, the identity vertex of level `0` is not the basepoint. -/
theorem idVertex_ne_base :
    (fun _ => idMapι _ _ : ((coSemifreeObj 1 circle).X 0).obj (op ⦋0⦌)) ≠
      ((coSemifreeObj 1 circle).base 0).app _ PUnit.unit := fun h => by
  have h1 := congrArg (fun f : ((coSemifreeObj 1 circle).X 0).obj (op ⦋0⦌) =>
    (f ⟨Nat.zero_le 1⟩).1.app (op ⦋1⦌)
      (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0), fun _ => t₁)) h
  change normalize (fun _ => t₁) = none at h1
  exact normalize_t₁_ne_none h1

/-- Check 2 carried along any isomorphism `Y ≅ P₁ S¹`: level `0` of `Y` has the constant vertex
and a vertex different from it (the image of the identity vertex). -/
theorem two_vertices_of_iso (Y : SSet.SymmetricSpectrum.{0}) (e : Y ≅ coSemifreeObj 1 circle) :
    ∃ f₀ f₁ : (Y.X 0).obj (op ⦋0⦌), f₀ = (Y.base 0).app _ PUnit.unit ∧ f₁ ≠ f₀ := by
  let z : ((coSemifreeObj 1 circle).X 0).obj (op ⦋0⦌) := fun _ => idMapι _ _
  refine ⟨_, (e.inv.app 0).app (op ⦋0⦌) z, rfl, fun hf => ?_⟩
  have h1 : (e.hom.app 0).app (op ⦋0⦌) ((e.inv.app 0).app (op ⦋0⦌) z) = z :=
    congrArg (fun φ : coSemifreeObj 1 circle ⟶ coSemifreeObj 1 circle => (φ.app 0).app (op ⦋0⦌) z)
      e.inv_hom_id
  have h2 : (e.hom.app 0).app (op ⦋0⦌) ((Y.base 0).app _ PUnit.unit) =
      ((coSemifreeObj 1 circle).base 0).app _ PUnit.unit :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (e.hom.base 0) (op ⦋0⦌)) PUnit.unit
  rw [hf, h2] at h1
  exact idVertex_ne_base h1.symm

/-- The below-`m` case for the standing `coSemifree`, with no hypothesis, proved through
the isomorphism `coSemifreeIso 1` and not by unfolding: `(P₁ S¹)₀` has the constant vertex and
a vertex different from it (the image of the identity vertex of the constructed `P₁ S¹`). -/
theorem coSemifree_one_level_zero_two_vertices :
    ∃ f₀ f₁ : (((coSemifree 1).obj circle).X 0).obj (op ⦋0⦌),
      f₀ = (((coSemifree 1).obj circle).base 0).app _ PUnit.unit ∧ f₁ ≠ f₀ :=
  two_vertices_of_iso _ ((coSemifreeIso.{0} 1).app circle)

theorem coSemifree_one_level_zero_not_subsingleton :
    ¬Subsingleton ((((coSemifree 1).obj circle).X 0).obj (op ⦋0⦌)) := fun hs => by
  obtain ⟨f₀, f₁, -, hne⟩ := coSemifree_one_level_zero_two_vertices
  exact hne (hs.elim _ _)

/-- Check 4 at `m = 1`, `n = 0`, `L = S¹`, with no hypothesis: `(P₁ S¹)₀ ≅ map_{1×Σ₁}(S¹, S¹)`. -/
theorem coSemifree_one_level_zero_iso :
    Nonempty (((coSemifree 1).obj circle).X 0 ≅
      equivariantSphereMap circle (1 - 0) (tailPerm (Nat.zero_le 1))) :=
  coSemifree_level_le 1 circle 0 (Nat.zero_le 1)

/-- Check 4 at `m = 2`, `n = 1`, `L = S² = ev₂ S`: `(P₂ S²)₁ ≅ map_{1×Σ₁}(S¹, S²)`. -/
theorem coSemifree_two_level_one_iso :
    Nonempty (((coSemifree 2).obj ((evaluation.{0} 2).obj sph)).X 1 ≅
      equivariantSphereMap ((evaluation.{0} 2).obj sph) (2 - 1) (tailPerm (by omega : 1 ≤ 2))) :=
  coSemifree_level_le 2 _ 1 (by omega)

/-- The pointed simplicial circle `S¹ = Δ[1]/∂Δ[1]`, level `1` of the sphere spectrum. -/
noncomputable abbrev circlePt : PointedSSet.{0} := Under.mk (sphereSpectrum.{0}.base 1)

/-- The simplex of `(R₁ S¹)₁ = map(S⁰, map(Σ₁₊, S¹))` that is the constant family `[t₁]`. -/
noncomputable def coFreeSimplex : (((coFreeFunctor 1).obj circlePt).X 1).obj (op ⦋1⦌) :=
  fun _ => (equivariantSphereMapZeroIso ((coinduced 1).obj circlePt)
    (tailPerm (le_refl 1))).inv.app (op ⦋1⦌) (fun _ => sphereLevelι₁.app _ t₁)

/-- The binder-free `R₁` at the circle: `coFreeSimplex` differs from the basepoint. -/
theorem coFreeSimplex_ne_base :
    coFreeSimplex ≠ (((coFreeFunctor 1).obj circlePt).base 1).app _ PUnit.unit := fun h => by
  let x : ((coinduced 1).obj circlePt).right.V.obj (op ⦋1⦌) := fun _ => sphereLevelι₁.app _ t₁
  have h1 := congrArg (fun f : (((coFreeFunctor 1).obj circlePt).X 1).obj (op ⦋1⦌) =>
    (f ⟨le_refl 1⟩).1.app (op ⦋1⦌)
      (SSet.yonedaEquiv (𝟙 _), fun c => (Fin.cast (Nat.sub_self 1) c).elim0)) h
  change (SSet.yonedaEquiv.symm x).app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 _)) = _ at h1
  rw [yonedaEquiv_symm_app_id] at h1
  have h4 := congrFun h1 1
  change normalize (fun _ => t₁) = none at h4
  exact normalize_t₁_ne_none h4

/-- Any symmetric spectrum isomorphic to `R₁ S¹` is not a point at level `1`. -/
theorem coFree_not_subsingleton_of_iso (Y : SSet.SymmetricSpectrum.{0})
    (e : Y ≅ (coFreeFunctor 1).obj circlePt) : ¬Subsingleton ((Y.X 1).obj (op ⦋1⦌)) :=
  fun hs => by
  have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app (e.hom.base 1) (op ⦋1⦌)) PUnit.unit
  have h3 : (e.hom.app 1).app (op ⦋1⦌) ((e.inv.app 1).app (op ⦋1⦌) coFreeSimplex) =
      coFreeSimplex :=
    congrArg (fun φ : (coFreeFunctor 1).obj circlePt ⟶ (coFreeFunctor 1).obj circlePt =>
      (φ.app 1).app (op ⦋1⦌) coFreeSimplex) e.inv_hom_id
  rw [hs.elim ((e.inv.app 1).app (op ⦋1⦌) coFreeSimplex) ((Y.base 1).app _ PUnit.unit)] at h3
  exact coFreeSimplex_ne_base (h3.symm.trans h2)

/-- The standing `coFree 1` at the circle is not a point at level `1`, through the isomorphism
`coFreeIso 1`; no hypothesis. -/
theorem coFree_level_one_not_subsingleton :
    ¬Subsingleton ((((coFree 1).obj circlePt).X 1).obj (op ⦋1⦌)) :=
  coFree_not_subsingleton_of_iso _ ((coFreeIso.{0} 1).app circlePt)

/-- `iterStructureMap_hom_app` at the unit `f = η : S ⟶ P₁ S¹`, level `0`, `p = 1`, the
non-base vertex `∗₀` in degree `1` and the tuple `(t₁)`. -/
theorem hom_app_unit_sphere :
    ((coSemifreeUnit sph 1).app (0 + 1)).app (op ⦋1⦌)
        (iterStructureMap sph.σ 0 (op ⦋1⦌) 1 (s₀ _) (fun _ => t₁)) =
      iterStructureMap (coSemifreeObj 1 circle).σ 0 (op ⦋1⦌) 1
        (((coSemifreeUnit sph 1).app 0).app (op ⦋1⦌) (s₀ _)) (fun _ => t₁) :=
  iterStructureMap_hom_app (coSemifreeUnit sph 1) 0 (op ⦋1⦌) 1 (s₀ _) (fun _ => t₁)

/-- `levelCast_hom_app` at the unit `η : S ⟶ P₁ S¹` and `0 + 1 = 1` (degenerate: the transport
along a closed equation of numerals is the identity). -/
theorem levelCast_unit_sphere :
    (eqToHom (congrArg (coSemifreeObj 1 circle).X (Nat.zero_add 1))).app (op ⦋1⦌)
        (((coSemifreeUnit sph 1).app (0 + 1)).app (op ⦋1⦌) (normalize fun _ => t₁)) =
      ((coSemifreeUnit sph 1).app 1).app (op ⦋1⦌)
        ((eqToHom (congrArg sph.X (Nat.zero_add 1))).app (op ⦋1⦌) (normalize fun _ => t₁)) :=
  levelCast_hom_app (coSemifreeUnit sph 1) (Nat.zero_add 1) (op ⦋1⦌) _

/-- `coSemifreeUnit_naturality` at `f = η_S : S ⟶ P₁ S¹` (a map that is not an isomorphism). -/
theorem unit_naturality_sphere :
    coSemifreeUnit sph 1 ≫ coSemifreeUnit (coSemifreeObj 1 circle) 1 =
      coSemifreeUnit sph 1 ≫
        (coSemifreeFunctor 1).map ((evaluation 1).map (coSemifreeUnit sph 1)) :=
  coSemifreeUnit_naturality 1 (coSemifreeUnit sph 1)

/-- `coSemifreeCounit_naturality` at `φ = ε_{S¹} : ev₁ (P₁ S¹) ⟶ S¹`. -/
theorem counit_naturality_circle :
    (evaluation 1).map ((coSemifreeFunctor 1).map (coSemifreeCounit 1 circle)) ≫
        coSemifreeCounit 1 circle =
      coSemifreeCounit 1 ((evaluation 1).obj (coSemifreeObj 1 circle)) ≫
        coSemifreeCounit 1 circle :=
  coSemifreeCounit_naturality 1 (coSemifreeCounit 1 circle)

/-- `coSemifreeCounitTrans_apply` at `L = S¹`, on the class of `t₁` in `map(S⁰, S¹)`. -/
theorem counitTrans_apply_circle :
    ((coSemifreeCounitTrans 1).app circle).right.hom.app (op ⦋1⦌)
        (fun h => (equivariantSphereMapZeroIso circle (tailPerm h.down)).inv.app _
          (normalize fun _ => t₁)) =
      (((equivariantSphereMapZeroIso circle (tailPerm (le_refl 1))).inv.app _
          (normalize fun _ => t₁))).1.app (op ⦋1⦌)
        (SSet.yonedaEquiv (𝟙 _), fun c => (Fin.cast (Nat.sub_self 1) c).elim0) :=
  coSemifreeCounitTrans_apply 1 circle (op ⦋1⦌) _

end SSet.SymmetricSpectrum.CoSemifreeInstanceSanity
