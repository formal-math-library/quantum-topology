import Canon.AlgebraicTopology.Spectrum.Symmetric.Truncation.CoSemifree.Adjunction

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet.SymmetricSpectrum.CoSemifreeAdjunctionSanity

open SSet.OpenCube

/-- The simplicial circle `S¹` of the sphere spectrum, as a based `Σ₁`-simplicial set `ev₁ S`. -/
noncomputable abbrev circle : Under (𝟙_ (Action SSet.{0} (Equiv.Perm (Fin 1)))) :=
  (evaluation.{0} 1).obj SSet.SymmetricSpectrum.sphereSpectrum

/-- The interior `1`-simplex `id : [1] → [1]` of `Δ[1]`. -/
noncomputable abbrev t₁ : (Δ[1] : SSet.{0}).obj (op ⦋1⦌) := SSet.stdSimplex.objMk .id

/-- `t₁` is off `∂Δ[1]`. -/
theorem t₁_interior : CubeInterior (op ⦋1⦌) t₁ := SSet.stdSimplex.notMem_boundary 1

/-- The coordinate `v ↦ v₀`, `Δ[1]¹ → Δ[1]`. -/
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
  rw [show normalize (fun _ : Fin 1 => t₁) = some ⟨fun _ => t₁, fun _ => t₁_interior⟩ from
    dif_pos fun _ => t₁_interior] at h1
  exact Option.some_ne_none _ h1

/-- An isomorphism of symmetric spectra is levelwise inverse on simplices. -/
theorem iso_hom_inv_apply {X Y : SSet.SymmetricSpectrum.{0}} (e : X ≅ Y) (n : ℕ)
    (j : SimplexCategoryᵒᵖ) (z : (Y.X n).obj j) :
    (e.hom.app n).app j ((e.inv.app n).app j z) = z := by
  have h := congrArg (fun φ : Y ⟶ Y => (φ.app n).app j z) e.inv_hom_id
  exact h

/-- Check 2 transported along any isomorphism `Y ≅ P₁ S¹`: level `0` of `Y` has the constant
vertex and a vertex different from it (the image of the identity vertex). -/
theorem two_vertices_of_iso (Y : SSet.SymmetricSpectrum.{0}) (e : Y ≅ coSemifreeObj 1 circle) :
    ∃ f₀ f₁ : (Y.X 0).obj (op ⦋0⦌), f₀ = (Y.base 0).app _ PUnit.unit ∧ f₁ ≠ f₀ := by
  let z : ((coSemifreeObj 1 circle).X 0).obj (op ⦋0⦌) := fun _ => idMapι _ _
  refine ⟨_, (e.inv.app 0).app (op ⦋0⦌) z, rfl, fun hf => ?_⟩
  have h1 : (e.hom.app 0).app (op ⦋0⦌) ((e.inv.app 0).app (op ⦋0⦌) z) = z :=
    iso_hom_inv_apply e 0 (op ⦋0⦌) z
  have h2 : (e.hom.app 0).app (op ⦋0⦌) ((Y.base 0).app _ PUnit.unit) =
      ((coSemifreeObj 1 circle).base 0).app _ PUnit.unit :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (e.hom.base 0) (op ⦋0⦌)) PUnit.unit
  rw [hf, h2] at h1
  exact idVertex_ne_base h1.symm

/-- For the standing `coSemifree`, proved through the bridge
isomorphism: `(P₁ S¹)₀` has the constant vertex and a vertex different from it (the image of the
identity vertex of the constructed `P₁ S¹`). Hypothesis: an adjunction
`evaluation 1 ⊣ coSemifreeFunctor 1` and the instance. -/
theorem coSemifree_one_level_zero_two_vertices_of_adjunction
    [(evaluation.{0} 1).IsLeftAdjoint] (adj : evaluation.{0} 1 ⊣ coSemifreeFunctor 1) :
    ∃ f₀ f₁ : (((coSemifree 1).obj circle).X 0).obj (op ⦋0⦌),
      f₀ = (((coSemifree 1).obj circle).base 0).app _ PUnit.unit ∧ f₁ ≠ f₀ :=
  two_vertices_of_iso _ ((coSemifreeIsoOfAdjunction 1 adj).app circle)

/-- Hypothesis as for check 2. -/
theorem coSemifree_one_level_zero_not_subsingleton_of_adjunction
    [(evaluation.{0} 1).IsLeftAdjoint] (adj : evaluation.{0} 1 ⊣ coSemifreeFunctor 1) :
    ¬Subsingleton ((((coSemifree 1).obj circle).X 0).obj (op ⦋0⦌)) := fun hs => by
  obtain ⟨f₀, f₁, -, hne⟩ := coSemifree_one_level_zero_two_vertices_of_adjunction adj
  exact hne (hs.elim _ _)

/-- Check 4 at `m = 1`, `n = 0`, `L = S¹`, through the bridge: `(P₁ S¹)₀ ≅ map_{1×Σ₁}(S¹, S¹)`.
Hypothesis as for check 2. -/
theorem coSemifree_one_level_zero_iso_of_adjunction
    [(evaluation.{0} 1).IsLeftAdjoint] (adj : evaluation.{0} 1 ⊣ coSemifreeFunctor 1) :
    Nonempty (((coSemifree 1).obj circle).X 0 ≅
      equivariantSphereMap circle (1 - 0) (tailPerm (Nat.zero_le 1))) :=
  coSemifree_level_le_of_adjunction 1 adj circle 0 (Nat.zero_le 1)

/-- The adjunct of `g : ev_m X → L` under `evaluationAdjunctionOfUnitCounit` is
the one these formulas give; Schwede prints none:
`x ↦ ((y, w) ↦ g(σ^{m−n}(y^* x, w)))` (transported along `n + (m − n) = m`). Hypotheses: the unit
and counit with their formulas. -/
theorem evaluationAdjunction_homEquiv_apply (m : ℕ)
    (η : 𝟭 SSet.SymmetricSpectrum.{0} ⟶ evaluation m ⋙ coSemifreeFunctor m)
    (ε : coSemifreeFunctor.{0} m ⋙ evaluation m ⟶ 𝟭 _)
    (hη : ∀ (X : SSet.SymmetricSpectrum.{0}) (n : ℕ) (j : SimplexCategoryᵒᵖ) (x : (X.X n).obj j)
      (h : n ≤ m) (i : SimplexCategoryᵒᵖ) (y : (SSet.stdSimplex.obj j.unop : SSet.{0}).obj i)
      (w : (sphereCube.{0} (m - n)).obj i),
      ((((η.app X).app n).app j x) ⟨h⟩).1.app i (y, w) =
        (eqToHom (congrArg X.X (Nat.add_sub_cancel' h))).app i
          (iterStructureMap X.σ n i (m - n) ((X.X n).map (SSet.stdSimplex.objEquiv y).op x) w))
    (hε : ∀ (L : Under (𝟙_ (Action SSet.{0} (Equiv.Perm (Fin m))))) (j : SimplexCategoryᵒᵖ)
      (f : (coSemifreeLevel m L m).obj j),
      (ε.app L).right.hom.app j f = (f ⟨le_refl m⟩).1.app j
        (SSet.yonedaEquiv (𝟙 _), fun c => (Fin.cast (Nat.sub_self m) c).elim0))
    (X : SSet.SymmetricSpectrum.{0}) (L : Under (𝟙_ (Action SSet.{0} (Equiv.Perm (Fin m)))))
    (g : (evaluation m).obj X ⟶ L) (n : ℕ) (j : SimplexCategoryᵒᵖ) (x : (X.X n).obj j)
    (h : n ≤ m) (i : SimplexCategoryᵒᵖ) (y : (SSet.stdSimplex.obj j.unop : SSet.{0}).obj i)
    (w : (sphereCube.{0} (m - n)).obj i) :
    (((((evaluationAdjunctionOfUnitCounit m η ε hη hε).homEquiv X L g).app n).app j x)
      ⟨h⟩).1.app i (y, w) =
      g.right.hom.app i ((eqToHom (congrArg X.X (Nat.add_sub_cancel' h))).app i
        (iterStructureMap X.σ n i (m - n) ((X.X n).map (SSet.stdSimplex.objEquiv y).op x) w)) := by
  rw [Adjunction.homEquiv_unit]
  change g.right.hom.app i (((((η.app X).app n).app j x) ⟨h⟩).1.app i (y, w)) = _
  rw [hη]

/-- The adjunct of `f : X → P_m L` under `evaluationAdjunctionOfUnitCounit` evaluates `f_m` at
the identity simplex of `map(S⁰, L) = L` (not at a face). Hypotheses: the unit and counit with
their formulas. -/
theorem evaluationAdjunction_homEquiv_symm_apply (m : ℕ)
    (η : 𝟭 SSet.SymmetricSpectrum.{0} ⟶ evaluation m ⋙ coSemifreeFunctor m)
    (ε : coSemifreeFunctor.{0} m ⋙ evaluation m ⟶ 𝟭 _)
    (hη : ∀ (X : SSet.SymmetricSpectrum.{0}) (n : ℕ) (j : SimplexCategoryᵒᵖ) (x : (X.X n).obj j)
      (h : n ≤ m) (i : SimplexCategoryᵒᵖ) (y : (SSet.stdSimplex.obj j.unop : SSet.{0}).obj i)
      (w : (sphereCube.{0} (m - n)).obj i),
      ((((η.app X).app n).app j x) ⟨h⟩).1.app i (y, w) =
        (eqToHom (congrArg X.X (Nat.add_sub_cancel' h))).app i
          (iterStructureMap X.σ n i (m - n) ((X.X n).map (SSet.stdSimplex.objEquiv y).op x) w))
    (hε : ∀ (L : Under (𝟙_ (Action SSet.{0} (Equiv.Perm (Fin m))))) (j : SimplexCategoryᵒᵖ)
      (f : (coSemifreeLevel m L m).obj j),
      (ε.app L).right.hom.app j f = (f ⟨le_refl m⟩).1.app j
        (SSet.yonedaEquiv (𝟙 _), fun c => (Fin.cast (Nat.sub_self m) c).elim0))
    (X : SSet.SymmetricSpectrum.{0}) (L : Under (𝟙_ (Action SSet.{0} (Equiv.Perm (Fin m)))))
    (f : X ⟶ (coSemifreeFunctor m).obj L) (j : SimplexCategoryᵒᵖ) (x : (X.X m).obj j) :
    (((evaluationAdjunctionOfUnitCounit m η ε hη hε).homEquiv X L).symm f).right.hom.app j x =
      (((f.app m).app j x) ⟨le_refl m⟩).1.app j
        (SSet.yonedaEquiv (𝟙 _), fun c => (Fin.cast (Nat.sub_self m) c).elim0) := by
  rw [Adjunction.homEquiv_counit]
  change (ε.app L).right.hom.app j ((f.app m).app j x) = _
  exact hε L j _

/-- The pointed simplicial circle `S¹ = Δ[1]/∂Δ[1]`, level `1` of the sphere spectrum. -/
noncomputable abbrev circlePt : PointedSSet.{0} := Under.mk (sphereSpectrum.{0}.base 1)

/-- The simplex of `(R₁ S¹)₁ = map(S⁰, map(Σ₁₊, S¹))` that is the constant family `[t₁]`. -/
noncomputable def coFreeSimplex : (((coFreeFunctor 1).obj circlePt).X 1).obj (op ⦋1⦌) :=
  fun _ => (equivariantSphereMapZeroIso ((coinduced 1).obj circlePt)
    (tailPerm (le_refl 1))).inv.app (op ⦋1⦌) (fun _ => sphereLevelι₁.app _ t₁)

/-- The binder-free `R₁` at the circle is not a point at level `m = 1`: the simplex
`coFreeSimplex` differs from the basepoint (a reading of `R_m` that collapses every level, or
that forgets the coinduction, fails here). -/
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
  rw [show normalize (fun _ : Fin 1 => t₁) = some ⟨fun _ => t₁, fun _ => t₁_interior⟩ from
    dif_pos fun _ => t₁_interior] at h4
  exact Option.some_ne_none _ h4

/-- The standing `coFree 1` at the circle is not a point at level `1`, through the bridge
`coFreeIsoOfAdjunction`. Hypothesis: an adjunction `evaluation 1 ⊣ coSemifreeFunctor 1` and
the instance. -/
theorem coFree_level_one_not_subsingleton_of_adjunction
    [(evaluation.{0} 1).IsLeftAdjoint] (adj : evaluation.{0} 1 ⊣ coSemifreeFunctor 1) :
    ¬Subsingleton ((((coFree 1).obj circlePt).X 1).obj (op ⦋1⦌)) := fun hs => by
  let e := (coFreeIsoOfAdjunction 1 adj).app circlePt
  have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app (e.hom.base 1) (op ⦋1⦌)) PUnit.unit
  have h3 := iso_hom_inv_apply e 1 (op ⦋1⦌) coFreeSimplex
  rw [hs.elim ((e.inv.app 1).app (op ⦋1⦌) coFreeSimplex)
    ((((coFree 1).obj circlePt).base 1).app _ PUnit.unit)] at h3
  exact coFreeSimplex_ne_base (h3.symm.trans h2)

/-- The helper `eqToHom_iterStructureMap_of_eq_zero` at the sphere spectrum, level `1`, `p = 0`:
the transport of `σ⁰(x) = x` is `x`, for the interior `1`-simplex of `S¹`. -/
theorem sphere_iter_zero :
    (eqToHom (congrArg sphereSpectrum.X (Nat.add_sub_cancel' (le_refl 1)))).app (op ⦋1⦌)
      (iterStructureMap sphereSpectrum.σ 1 (op ⦋1⦌) (1 - 1) (sphereLevelι₁.app _ t₁)
        fun c => (Fin.cast (Nat.sub_self 1) c).elim0) = sphereLevelι₁.app _ t₁ :=
  eqToHom_iterStructureMap_of_eq_zero sphereSpectrum 1 (op ⦋1⦌) _ (1 - 1) (Nat.sub_self 1) _ _

/-- The helper `stdSimplex_map_objEquiv_id` at the vertex `1` of `Δ[1]`: `Δ[θ]` for the vertex
map `θ : [0] → [1]`, `0 ↦ 1`, sends the identity simplex of `Δ[0]` to that vertex. -/
theorem stdSimplex_map_vertex :
    (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv
      (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) :
        (Δ[1] : SSet.{0}).obj (op ⦋0⦌)))).app (op ⦋0⦌)
      (SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.obj ⦋0⦌))) =
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) :=
  stdSimplex_map_objEquiv_id _

end SSet.SymmetricSpectrum.CoSemifreeAdjunctionSanity
