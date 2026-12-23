import Canon.AlgebraicTopology.Spectrum.Symmetric.Truncation.CoSemifree

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet.SymmetricSpectrum.CoSemifreeSanity

open SSet.OpenCube

/-- The simplicial circle `S¹` of the sphere spectrum, as a based `Σ₁`-simplicial set `ev₁ S`. -/
noncomputable abbrev circle : Under (𝟙_ (Action SSet.{0} (Equiv.Perm (Fin 1)))) :=
  (evaluation.{0} 1).obj SSet.SymmetricSpectrum.sphereSpectrum

/-- The interior `1`-simplex `id : [1] → [1]` of `Δ[1]`. -/
noncomputable abbrev t₁ : (Δ[1] : SSet.{0}).obj (op ⦋1⦌) := SSet.stdSimplex.objMk .id

/-- `t₁` is off `∂Δ[1]`. -/
theorem t₁_interior : CubeInterior (op ⦋1⦌) t₁ := SSet.stdSimplex.notMem_boundary 1

/-- Every vertex of the cube `Δ[1]ᵏ⁺¹` lies on the fat boundary (every vertex of `Δ[1]` is in
`∂Δ[1]`), so `Sᵏ⁺¹` has a single vertex. -/
theorem fatBoundary_vertex (k : ℕ) (v : (sphereCube.{0} (k + 1)).obj (op ⦋0⦌)) :
    FatBoundary v := fun h => h 0 (by rw [SSet.boundary_obj_eq_univ 0 1]; trivial)

/-- The diagonal tuple `(t₁, …, t₁)` of interior `1`-simplices is off the fat boundary. -/
theorem not_fatBoundary_diagonal (k : ℕ) :
    ¬FatBoundary (fun _ => t₁ : (sphereCube.{0} k).obj (op ⦋1⦌)) :=
  fun h => h fun _ => t₁_interior

/-- The coordinate `v ↦ v₀`, `Δ[1]¹ → Δ[1]`. -/
def evalZero : sphereCube.{0} 1 ⟶ Δ[1] where
  app _ := TypeCat.ofHom fun v => v 0

/-- The identity of `S¹` as a `j`-simplex of `map_{ι}(S¹, S¹)`: `(y, v) ↦ [v₀]` (any `ι`, since
`Σ₁` is trivial). -/
noncomputable def idMapι (ι : Equiv.Perm (Fin 1) →* Equiv.Perm (Fin 1)) (j : SimplexCategoryᵒᵖ) :
    (equivariantSphereMap circle 1 ι).obj j :=
  ⟨snd _ _ ≫ evalZero ≫ sphereLevelι₁, fun i _ v hv => dif_neg fun h' => hv fun c => by
      rw [Fin.fin_one_eq_zero c]
      exact h' 0,
    fun π i y v => by
      rw [Subsingleton.elim π 1, map_one, map_one]
      rfl⟩

/-- The identity of `S¹` as a `j`-simplex of `map(S¹, S¹)`: `(y, v) ↦ [v₀]`. -/
noncomputable def idMap (j : SimplexCategoryᵒᵖ) :
    (equivariantSphereMap circle 1 (MonoidHom.id _)).obj j :=
  ⟨snd _ _ ≫ evalZero ≫ sphereLevelι₁, fun i _ v hv => dif_neg fun h' => hv fun c => by
      rw [Fin.fin_one_eq_zero c]
      exact h' 0,
    fun π i y v => by
      rw [Subsingleton.elim π 1, map_one, map_one]
      rfl⟩

/-- Below `m`: `map_{1×Σ₁}(S¹, S¹)`, the level `(P₁ S¹)₀`, has the constant
vertex and the identity vertex, and they differ (the identity vertex sends the interior
`1`-simplex to a non-base simplex). -/
theorem circleMap_two_vertices :
    ∃ f₀ f₁ : (equivariantSphereMap circle 1 (MonoidHom.id _)).obj (op ⦋0⦌),
      f₀ = (equivariantSphereMapBase circle 1 (MonoidHom.id _)).app _ PUnit.unit ∧ f₁ ≠ f₀ := by
  refine ⟨_, idMap _, rfl, fun h => ?_⟩
  have h1 := congrArg (fun f : (equivariantSphereMap circle 1 (MonoidHom.id _)).obj (op ⦋0⦌) =>
    f.1.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0),
      fun _ => t₁)) h
  change normalize (fun _ => t₁) = none at h1
  rw [show normalize (fun _ : Fin 1 => t₁) = some ⟨fun _ => t₁, fun _ => t₁_interior⟩ from
    dif_pos fun _ => t₁_interior] at h1
  exact Option.some_ne_none _ h1

/-- The compatibility `ι' (1 ⊕ π) = ι π` for `Σ₀ → Σ₁` and `Σ₁ → Σ₁` (both groups trivial). -/
theorem hι_circle (π : Equiv.Perm (Fin 0)) :
    (MonoidHom.id (Equiv.Perm (Fin 1))) (permConsZero rfl π) =
      (1 : Equiv.Perm (Fin 0) →* Equiv.Perm (Fin 1)) π :=
  Subsingleton.elim _ _

/-- `σ` evaluates in the sphere coordinate: `σ(id, t₁) ∈ map(S⁰, S¹) ≅ S¹` is `[t₁]`, not the
basepoint. A reading of `σ` as restriction to a face of the cube gives the basepoint here. -/
theorem σ_id_interior_ne_base :
    (equivariantSphereMapZeroIso circle 1).hom.app (op ⦋1⦌)
      ((equivariantSphereMapσ circle 0 rfl 1 (MonoidHom.id _) hι_circle).app (op ⦋1⦌)
        (idMap _, t₁)) ≠ none := by
  intro h
  have hy : (SSet.yonedaEquiv.symm t₁).app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 _)) = t₁ :=
    (congrArg SSet.yonedaEquiv (Category.id_comp (SSet.yonedaEquiv.symm t₁))).trans
      (SSet.yonedaEquiv.apply_symm_apply t₁)
  change normalize (fun _ => (SSet.yonedaEquiv.symm t₁).app (op ⦋1⦌)
    (SSet.yonedaEquiv (𝟙 _))) = none at h
  rw [hy, show normalize (fun _ : Fin 1 => t₁) = some ⟨fun _ => t₁, fun _ => t₁_interior⟩ from
    dif_pos fun _ => t₁_interior] at h
  exact Option.some_ne_none _ h

/-- `map(S⁰, S¹) ≅ S¹`: the non-base `1`-simplex `[t₁]` of `S¹` goes to a non-base `1`-simplex of
`map(S⁰, S¹)`, and back to `[t₁]`. -/
theorem zeroIso_inv_ne_base :
    (equivariantSphereMapZeroIso circle 1).inv.app (op ⦋1⦌) (sphereLevelι₁.app _ t₁) ≠
      (equivariantSphereMapBase circle 0 1).app _ PUnit.unit := by
  intro h
  have e : (equivariantSphereMapZeroIso circle 1).hom.app (op ⦋1⦌)
      ((equivariantSphereMapZeroIso circle 1).inv.app (op ⦋1⦌) (sphereLevelι₁.app _ t₁)) =
        sphereLevelι₁.app _ t₁ := ConcreteCategory.congr_hom
    (NatTrans.congr_app (equivariantSphereMapZeroIso circle 1).inv_hom_id (op ⦋1⦌)) _
  have h1 := (e.symm.trans (congrArg ((equivariantSphereMapZeroIso circle 1).hom.app (op ⦋1⦌))
    h)).trans (rfl : _ = none)
  change normalize (fun _ => t₁) = none at h1
  rw [show normalize (fun _ : Fin 1 => t₁) = some ⟨fun _ => t₁, fun _ => t₁_interior⟩ from
    dif_pos fun _ => t₁_interior] at h1
  exact Option.some_ne_none _ h1

/-- `1 ⊕ π` fixes the new first coordinate and moves `c + 1` to `π c + 1`: the loop coordinate
is the first, and `Σₖ` acts on the remaining ones (the last `k` letters of `k + 1`; the loop
coordinate is not last). -/
theorem permConsZero_apply {k : ℕ} (π : Equiv.Perm (Fin k)) (c : Fin k) :
    permConsZero rfl π 0 = 0 ∧ permConsZero rfl π c.succ = (π c).succ := by
  simp only [permConsZero, Equiv.permCongr_apply, finCongr_symm, finCongr_apply,
    Fin.cast_eq_self, Equiv.Perm.decomposeFin_symm_apply_zero,
    Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply, and_self]

/-- `(t, v) ↦ (t, v)` lands on the fat boundary exactly when `t ∈ ∂Δ[1]` or `v` is on the fat
boundary of `Δ[1]ᵏ`. -/
theorem sphereCubeCons_fatBoundary {k : ℕ} {i : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{0}).obj i)
    (v : (sphereCube.{0} k).obj i) :
    FatBoundary ((sphereCubeCons rfl).app i (t, v)) ↔ ¬CubeInterior i t ∨ FatBoundary v := by
  constructor
  · intro h
    by_contra h'
    refine h fun c => ?_
    refine Fin.cases ?_ (fun c => ?_) c
    · exact not_not.mp (not_or.mp h').1
    · exact not_not.mp (not_or.mp h').2 c
  · rintro (ht | hv) h
    · exact ht (h 0)
    · exact hv fun c => h c.succ

/-- `1 × Σ₂ ≤ Σ₃` sends the transposition of `Σ₂` to the transposition of the last two letters
(not of the first two). -/
theorem tailPerm_swap : tailPerm (show 1 ≤ 3 by omega) (Equiv.swap 0 1) = Equiv.swap 1 2 := by
  decide

/-- `Σ₂ × 1 ≤ Σ₃` sends the transposition of `Σ₂` to the transposition of the first two letters. -/
theorem headPerm_swap : headPerm (show 2 ≤ 3 by omega) (Equiv.swap 0 1) = Equiv.swap 0 1 := by
  decide

/-- The constructed co-semifree spectrum `P₁ S¹`. -/
noncomputable abbrev pOneCircle : SSet.SymmetricSpectrum.{0} := coSemifreeObj 1 circle

/-- On the constructed `P₁`: `(P₁ S¹)₀ = map_{1×Σ₁}(S¹, S¹)` has the
constant vertex and the identity vertex, and they differ. -/
theorem coSemifree_one_level_zero_two_vertices :
    ∃ f₀ f₁ : (pOneCircle.X 0).obj (op ⦋0⦌),
      f₀ = (pOneCircle.base 0).app _ PUnit.unit ∧ f₁ ≠ f₀ := by
  refine ⟨_, fun _ => idMapι _ _, rfl, fun h => ?_⟩
  have h1 := congrArg (fun f : (pOneCircle.X 0).obj (op ⦋0⦌) =>
    (f ⟨Nat.zero_le 1⟩).1.app (op ⦋1⦌)
      (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0), fun _ => t₁)) h
  change normalize (fun _ => t₁) = none at h1
  rw [show normalize (fun _ : Fin 1 => t₁) = some ⟨fun _ => t₁, fun _ => t₁_interior⟩ from
    dif_pos fun _ => t₁_interior] at h1
  exact Option.some_ne_none _ h1

theorem coSemifree_one_level_zero_not_subsingleton :
    ¬Subsingleton ((pOneCircle.X 0).obj (op ⦋0⦌)) := fun hs => by
  obtain ⟨f₀, f₁, -, hne⟩ := coSemifree_one_level_zero_two_vertices
  exact hne (hs.elim _ _)

/-- Above level `m` the constructed `P_m L` is a point. -/
theorem coSemifreeObj_level_subsingleton (m : ℕ)
    (L : Under (𝟙_ (Action SSet.{0} (Equiv.Perm (Fin m))))) (n : ℕ) (hn : m < n)
    (j : SimplexCategoryᵒᵖ) : Subsingleton (((coSemifreeObj m L).X n).obj j) :=
  ⟨fun _ _ => funext fun h => absurd h.down (by omega)⟩

/-- `σ₀ : (P₁ S¹)₀ ∧ S¹ → (P₁ S¹)₁ = map(S⁰, S¹) ≅ S¹` sends `(id, t₁)` to `[t₁] ≠ ∗`: the
structure map of the constructed spectrum evaluates in the sphere coordinate. -/
theorem coSemifreeσ_id_interior_ne_base :
    (equivariantSphereMapZeroIso circle (tailPerm (show 1 ≤ 1 by omega))).hom.app (op ⦋1⦌)
      (((coSemifreeObj 1 circle).σ 0).app (op ⦋1⦌) (fun _ => idMapι _ _, t₁) ⟨le_refl 1⟩) ≠
        none := by
  intro h
  have hy : (SSet.yonedaEquiv.symm t₁).app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 _)) = t₁ :=
    (congrArg SSet.yonedaEquiv (Category.id_comp (SSet.yonedaEquiv.symm t₁))).trans
      (SSet.yonedaEquiv.apply_symm_apply t₁)
  change normalize (fun _ => (SSet.yonedaEquiv.symm t₁).app (op ⦋1⦌)
    (SSet.yonedaEquiv (𝟙 _))) = none at h
  rw [hy, show normalize (fun _ : Fin 1 => t₁) = some ⟨fun _ => t₁, fun _ => t₁_interior⟩ from
    dif_pos fun _ => t₁_interior] at h
  exact Option.some_ne_none _ h

/-- The map `S¹ → S¹` constant at the basepoint, a map of based `Σ₁`-simplicial sets. -/
noncomputable def collapse : circle ⟶ circle :=
  Under.homMk ⟨toUnit _ ≫ circle.hom.hom, fun g => by
      rw [comp_toUnit_assoc, Category.assoc]
      exact (congrArg (fun f => toUnit _ ≫ f)
        ((circle.hom.comm g).symm.trans (Category.id_comp _))).symm⟩
    (Action.Hom.ext (by
      change circle.hom.hom ≫ toUnit _ ≫ circle.hom.hom = circle.hom.hom
      rw [← Category.assoc, toUnit_unique (circle.hom.hom ≫ toUnit _) (𝟙 _), Category.id_comp]))

/-- `P₁` of the collapse map sends the identity vertex of `(P₁ S¹)₀` to the constant vertex, so
`P₁(collapse) ≠ P₁(id)`: the functor acts on maps by post-composition. -/
theorem coSemifreeFunctor_map_collapse :
    (coSemifreeFunctor 1).map collapse ≠ 𝟙 pOneCircle := by
  intro h
  obtain ⟨f₀, f₁, h₀, hne⟩ := coSemifree_one_level_zero_two_vertices
  have e := congrArg (fun φ : pOneCircle ⟶ pOneCircle => (φ.app 0).app (op ⦋0⦌) f₁) h
  refine hne ((e.symm.trans ?_).trans h₀.symm)
  exact funext fun _ => Subtype.ext (comp_toUnit_assoc _ _)

/-- The coinduced `Σ₂`-simplicial set `map(Σ₂₊, S¹) = ∏_{Σ₂} S¹`, `(γ · φ)(δ) = φ(δγ)`. -/
noncomputable abbrev coindCircle : Under (𝟙_ (Action SSet.{0} (Equiv.Perm (Fin 2)))) :=
  (coinduced 2).obj (Under.mk (SSet.SymmetricSpectrum.sphereSpectrum.{0}.base 1))

/-- The restricted `Σ₂`-action on `(P₂ L)₂ = map(S⁰, L) ≅ L`, `L = map(Σ₂₊, S¹)`, is not trivial:
the transposition moves the `1`-simplex `φ` with `φ(1) = [t₁]` and `φ((0 1)) = ∗`. -/
theorem coSemifreeAct_swap_ne :
    ∃ f : ((coSemifreeObj 2 coindCircle).X 2).obj (op ⦋1⦌),
      ((coSemifreeObj 2 coindCircle).act 2 (Equiv.swap 0 1)).hom.app _ f ≠ f := by
  let φ : (coindCircle.right.V).obj (op ⦋1⦌) := fun δ =>
    if δ = 1 then sphereLevelι₁.app _ t₁ else none
  refine ⟨fun h => (equivariantSphereMapZeroIso coindCircle (tailPerm h.down)).inv.app _ φ,
    fun he => ?_⟩
  have e := congrArg (fun f : ((coSemifreeObj 2 coindCircle).X 2).obj (op ⦋1⦌) =>
    (f ⟨le_refl 2⟩).1.app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 _), fun c => c.elim0) 1) he
  have hy : (SSet.yonedaEquiv.symm φ).app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 _)) = φ :=
    (congrArg SSet.yonedaEquiv (Category.id_comp (SSet.yonedaEquiv.symm φ))).trans
      (SSet.yonedaEquiv.apply_symm_apply φ)
  have hs : headPerm (le_refl 2) (Equiv.swap (0 : Fin 2) 1) = Equiv.swap 0 1 := by decide
  change (coindCircle.right.ρ (headPerm (le_refl 2) (Equiv.swap 0 1))).app (op ⦋1⦌)
    ((SSet.yonedaEquiv.symm φ).app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 _))) 1 =
      (SSet.yonedaEquiv.symm φ).app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 _)) 1 at e
  rw [hy, hs] at e
  change φ (1 * Equiv.swap 0 1) = φ 1 at e
  have h1 : (1 : Equiv.Perm (Fin 2)) * Equiv.swap 0 1 ≠ 1 := by decide
  have e1 : φ (1 * Equiv.swap 0 1) = none := if_neg h1
  have e2 : φ 1 = normalize (fun _ => t₁) := if_pos rfl
  have e3 : normalize (fun _ : Fin 1 => t₁) = some ⟨fun _ => t₁, fun _ => t₁_interior⟩ :=
    dif_pos fun _ => t₁_interior
  exact Option.some_ne_none _ (e3.symm.trans (e2.symm.trans (e.symm.trans e1)))

/-- Check 4 on the constructed `P_m`, by unfolding (the version against the standing
`coSemifree` waits for the adjunction): `(P_m L)ₙ ≅ map_{1×Σ_{m−n}}(S^{m−n}, L)` for `n ≤ m`. -/
theorem coSemifreeObj_level_le (m : ℕ) (L : Under (𝟙_ (Action SSet.{0} (Equiv.Perm (Fin m)))))
    (n : ℕ) (hn : n ≤ m) :
    Nonempty ((coSemifreeObj m L).X n ≅ equivariantSphereMap L (m - n) (tailPerm hn)) :=
  ⟨{ hom := { app := fun _ => TypeCat.ofHom fun y => y ⟨hn⟩ }
     inv := { app := fun _ => TypeCat.ofHom fun x _ => x } }⟩

end SSet.SymmetricSpectrum.CoSemifreeSanity
