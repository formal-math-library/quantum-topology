import Canon.AlgebraicTopology.Spectrum.Symmetric.Truncation.CoSemifree.Unit

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet.SymmetricSpectrum.CoSemifreeUnitSanity

open SSet.OpenCube

/-- The sphere spectrum `S` of simplicial sets. -/
noncomputable abbrev sph : SSet.SymmetricSpectrum.{0} := SSet.SymmetricSpectrum.sphereSpectrum

/-- The non-base simplex of `S⁰` in degree `j` (the empty tuple). -/
noncomputable abbrev s₀ (j : SimplexCategoryᵒᵖ) : (sph.X 0).obj j :=
  Option.some ⟨Fin.elim0, fun i => i.elim0⟩

/-- The interior `1`-simplex `id : [1] → [1]` of `Δ[1]`. -/
noncomputable abbrev t₁ : (Δ[1] : SSet.{0}).obj (op ⦋1⦌) := SSet.stdSimplex.objMk .id

/-- `t₁` is off `∂Δ[1]`. -/
theorem t₁_interior : CubeInterior (op ⦋1⦌) t₁ := SSet.stdSimplex.notMem_boundary 1

/-- `σ²` of the sphere spectrum, read as a map `S⁰ ⊗ Δ[1]² ⟶ S²`, sends the non-base simplex and a
pair `v = (v₀, v₁)` to the class of the tuple `v` itself, in this order (`[v]`, the basepoint when
a coordinate lies on `∂Δ[1]`). -/
theorem iterStructureMapHom_sphere_two (j : SimplexCategoryᵒᵖ)
    (v : Fin 2 → (Δ[1] : SSet.{0}).obj j) :
    (iterStructureMapHom sph 0 2).app j ((s₀ j, v) : (sph.X 0 ⊗ sphereCube.{0} 2).obj j) =
      normalize v := by
  have e1 : (Fin.snoc (α := fun _ => (Δ[1] : SSet.{0}).obj j) (Fin.elim0 : Fin 0 → _) (v 0)) =
      fun _ => v 0 := funext fun i => by fin_cases i; rfl
  have e2 : (Fin.snoc (α := fun _ => (Δ[1] : SSet.{0}).obj j)
      (fun _ : Fin 1 => v 0) (v 1)) = v := funext fun i => by fin_cases i <;> rfl
  change lift (fun w => Fin.snoc (α := fun _ => (Δ[1] : SSet.{0}).obj j) w (v 1))
    (lift (fun w => Fin.snoc (α := fun _ => (Δ[1] : SSet.{0}).obj j) w (v 0)) (s₀ j)) =
      OpenCube.normalize v
  by_cases h0 : CubeInterior j (v 0)
  · have n1 : lift (fun w => Fin.snoc (α := fun _ => (Δ[1] : SSet.{0}).obj j) w (v 0)) (s₀ j) =
        Option.some ⟨fun _ => v 0, fun _ => h0⟩ :=
      (congrArg OpenCube.normalize e1).trans (dif_pos fun _ => h0)
    refine (congrArg (lift fun w => Fin.snoc (α := fun _ => (Δ[1] : SSet.{0}).obj j) w (v 1))
      n1).trans ?_
    exact congrArg OpenCube.normalize e2
  · have n1 : lift (fun w => Fin.snoc (α := fun _ => (Δ[1] : SSet.{0}).obj j) w (v 0)) (s₀ j) =
        none :=
      (congrArg OpenCube.normalize e1).trans (dif_neg fun h => h0 (h 0))
    refine (congrArg (lift fun w => Fin.snoc (α := fun _ => (Δ[1] : SSet.{0}).obj j) w (v 1))
      n1).trans ?_
    exact (dif_neg fun h => h0 (h 0) : OpenCube.normalize v = none).symm

/-- The interior `2`-simplex `(0, 0, 1)` of `Δ[1]`. -/
noncomputable abbrev a₁ : (Δ[1] : SSet.{0}).obj (op ⦋2⦌) :=
  SSet.stdSimplex.objMk ⟨![0, 0, 1], Fin.monotone_iff_le_succ.2 (by decide)⟩

/-- The interior `2`-simplex `(0, 1, 1)` of `Δ[1]`. -/
noncomputable abbrev a₂ : (Δ[1] : SSet.{0}).obj (op ⦋2⦌) :=
  SSet.stdSimplex.objMk ⟨![0, 1, 1], Fin.monotone_iff_le_succ.2 (by decide)⟩

/-- `a₁` is off `∂Δ[1]`. -/
theorem a₁_interior : CubeInterior (op ⦋2⦌) a₁ := fun h => by
  obtain ⟨j, hj⟩ := (SSet.mem_boundary_iff_notMem_range a₁).1 h
  fin_cases j
  · exact hj ⟨0, rfl⟩
  · exact hj ⟨2, rfl⟩

/-- `a₂` is off `∂Δ[1]`. -/
theorem a₂_interior : CubeInterior (op ⦋2⦌) a₂ := fun h => by
  obtain ⟨j, hj⟩ := (SSet.mem_boundary_iff_notMem_range a₂).1 h
  fin_cases j
  · exact hj ⟨0, rfl⟩
  · exact hj ⟨2, rfl⟩

/-- `a₁ ≠ a₂` (they differ at the vertex `1`). -/
theorem a₁_ne_a₂ : a₁ ≠ a₂ := fun h => by
  have e := congrArg (fun s : (Δ[1] : SSet.{0}).obj (op ⦋2⦌) => s 1) h
  exact absurd e (by decide)

/-- `σ²` keeps the order of the circle coordinates: `σ²(∗₀, (a₁, a₂)) ≠ σ²(∗₀, (a₂, a₁))` in
`S²` (a reading symmetric in the coordinates fails). -/
theorem iterStructureMapHom_sphere_order :
    (iterStructureMapHom sph 0 2).app (op ⦋2⦌)
        ((s₀ _, ![a₁, a₂]) : (sph.X 0 ⊗ sphereCube.{0} 2).obj (op ⦋2⦌)) ≠
      (iterStructureMapHom sph 0 2).app (op ⦋2⦌)
        ((s₀ _, ![a₂, a₁]) : (sph.X 0 ⊗ sphereCube.{0} 2).obj (op ⦋2⦌)) := by
  rw [iterStructureMapHom_sphere_two, iterStructureMapHom_sphere_two]
  have hi : ∀ (b c : (Δ[1] : SSet.{0}).obj (op ⦋2⦌)), CubeInterior (op ⦋2⦌) b →
      CubeInterior (op ⦋2⦌) c → ∀ i, CubeInterior (op ⦋2⦌) (![b, c] i) := fun b c hb hc i => by
    fin_cases i
    · exact hb
    · exact hc
  intro h
  have h' := (dif_pos (hi a₁ a₂ a₁_interior a₂_interior)).symm.trans
    (h.trans (dif_pos (hi a₂ a₁ a₂_interior a₁_interior)))
  have e := congrArg (fun x : Option (OpenCube.{0} 2 (op ⦋2⦌)) => x.map fun w => w.1 0) h'
  exact a₁_ne_a₂ (Option.some_injective _ e)

/-- The vertex `∗ → Δ[0]` of `Δ[0]` in degree `1` (the constant map `[1] → [0]`). -/
noncomputable abbrev y₀ : (SSet.stdSimplex.obj ⦋0⦌ : SSet.{0}).obj (op ⦋1⦌) :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)

/-- Every tuple of length `0` normalises to the non-base simplex of `S⁰`. -/
theorem normalize_zero {j : SimplexCategoryᵒᵖ} (w : Fin 0 → (Δ[1] : SSet.{0}).obj j) :
    OpenCube.normalize w = s₀ j :=
  (dif_pos fun i => i.elim0).trans (congrArg Option.some (Subtype.ext (funext fun i => i.elim0)))

/-- The value of the unit simplex `η(∗₀) ∈ map(S¹, S¹)` (`X = S`, `m = 1`, `n = 0`) at the vertex
`y₀` and the interior `1`-simplex `t₁`: `σ(∗₀, t₁) = [t₁]`, not the basepoint. So `η(∗₀)` is the
identity vertex of `(P₁ S¹)₀` (a vertex of `(P₁ S¹)₀` other than the basepoint). -/
theorem unitSimplex_vertex :
    (coSemifreeUnitSimplex sph 1 0 (Nat.zero_le 1) (op ⦋0⦌) (s₀ _)).1.app (op ⦋1⦌)
        (y₀, fun _ => t₁) =
      OpenCube.normalize (fun _ : Fin 1 => t₁) := by
  have hy : (SSet.yonedaEquiv.symm (s₀ (op ⦋0⦌))).app (op ⦋1⦌) y₀ = s₀ (op ⦋1⦌) :=
    normalize_zero _
  change iterStructureMap sph.σ 0 (op ⦋1⦌) 1
    ((SSet.yonedaEquiv.symm (s₀ (op ⦋0⦌))).app (op ⦋1⦌) y₀) (fun _ => t₁) = _
  refine (congrArg (fun z => iterStructureMap sph.σ 0 (op ⦋1⦌) 1 z (fun _ => t₁)) hy).trans ?_
  exact congrArg OpenCube.normalize (funext fun i => by fin_cases i; rfl)

/-- `[t₁] ≠ ∗` in `S¹`. -/
theorem normalize_t₁_ne_none : OpenCube.normalize (fun _ : Fin 1 => t₁) ≠ none := by
  rw [show OpenCube.normalize (fun _ : Fin 1 => t₁) = some ⟨fun _ => t₁, fun _ => t₁_interior⟩
    from dif_pos fun _ => t₁_interior]
  exact Option.some_ne_none _

/-- The level-`0` component of the unit separates the two vertices of `S⁰`: `η₀(∗₀) ≠ η₀(∗)`
(a constant unit, or one that forgets `σ`, fails). -/
theorem unitLevel_separates :
    (coSemifreeUnitLevel sph 1 0).app (op ⦋0⦌) (s₀ _) ≠
      (coSemifreeUnitLevel sph 1 0).app (op ⦋0⦌) none := by
  intro h
  have e := congrArg (fun z : (coSemifreeLevel 1 ((evaluation.{0} 1).obj sph) 0).obj (op ⦋0⦌) =>
    (z ⟨Nat.zero_le 1⟩).1.app (op ⦋1⦌) (y₀, fun _ => t₁)) h
  change (coSemifreeUnitSimplex sph 1 0 (Nat.zero_le 1) (op ⦋0⦌) (s₀ _)).1.app (op ⦋1⦌)
    (y₀, fun _ => t₁) = none at e
  rw [unitSimplex_vertex] at e
  exact normalize_t₁_ne_none e

/-- Through the unit: `η : S ⟶ P₁ (ev₁ S)` sends the non-base vertex of `S⁰` to a vertex
of `(P₁ S¹)₀` other than the basepoint (the constant vertex). -/
theorem unit_zero_ne_base :
    ((coSemifreeUnit sph 1).app 0).app (op ⦋0⦌) (s₀ _) ≠
      ((coSemifreeObj 1 ((evaluation.{0} 1).obj sph)).base 0).app _ PUnit.unit := by
  intro h
  have e := congrArg (fun z : ((coSemifreeObj 1 ((evaluation.{0} 1).obj sph)).X 0).obj (op ⦋0⦌) =>
    (z ⟨Nat.zero_le 1⟩).1.app (op ⦋1⦌) (y₀, fun _ => t₁)) h
  change (coSemifreeUnitSimplex sph 1 0 (Nat.zero_le 1) (op ⦋0⦌) (s₀ _)).1.app (op ⦋1⦌)
    (y₀, fun _ => t₁) = none at e
  rw [unitSimplex_vertex] at e
  exact normalize_t₁_ne_none e

/-- The circle `S¹ = ev₁ S` as a based `Σ₁`-simplicial set. -/
noncomputable abbrev circle : Under (𝟙_ (Action SSet.{0} (Equiv.Perm (Fin 1)))) :=
  (evaluation.{0} 1).obj sph

/-- The counit's level map `(P₁ S¹)₁ = map(S⁰, S¹) → S¹` inverts `map(S⁰, S¹) ≅ S¹`: it sends
the map `(y, ()) ↦ y^* x` back to `x`. -/
theorem counitLevel_zeroIso (x : (circle.right.V).obj (op ⦋1⦌)) :
    (coSemifreeCounitLevel 1 circle).app (op ⦋1⦌)
      (fun h => (equivariantSphereMapZeroIso circle (tailPerm h.down)).inv.app _ x) = x :=
  (congrArg SSet.yonedaEquiv (Category.id_comp (SSet.yonedaEquiv.symm x))).trans
    (SSet.yonedaEquiv.apply_symm_apply x)

/-- The counit's level map on the class of the interior `1`-simplex: `[t₁] ↦ [t₁] ≠ ∗`. -/
theorem counitLevel_t₁ :
    (coSemifreeCounitLevel 1 circle).app (op ⦋1⦌) (fun h =>
      (equivariantSphereMapZeroIso circle (tailPerm h.down)).inv.app _
        (OpenCube.normalize (fun _ : Fin 1 => t₁))) ≠ none := fun h =>
  normalize_t₁_ne_none ((counitLevel_zeroIso _).symm.trans h)

/-- A triangle identity at `X = S`, `m = 1`: `ε ∘ ev₁(η) = id` on `S¹ = S₁`, simplex by simplex. -/
theorem counit_unit_sphere (j : SimplexCategoryᵒᵖ) (x : (sph.X 1).obj j) :
    (coSemifreeCounit 1 circle).right.hom.app j (((coSemifreeUnit sph 1).app 1).app j x) = x :=
  (congrArg SSet.yonedaEquiv (Category.id_comp (SSet.yonedaEquiv.symm x))).trans
    (SSet.yonedaEquiv.apply_symm_apply x)

/-- The same triangle on the non-base `1`-simplex `[t₁]` of `S¹`: the value is `[t₁] ≠ ∗`. -/
theorem counit_unit_t₁ :
    (coSemifreeCounit 1 circle).right.hom.app (op ⦋1⦌)
      (((coSemifreeUnit sph 1).app 1).app (op ⦋1⦌)
        (OpenCube.normalize (fun _ : Fin 1 => t₁))) ≠ none :=
  fun h => normalize_t₁_ne_none ((counit_unit_sphere _ _).symm.trans h)

/-- `σ¹(σ(∗₀, a₁), a₂) = σ²(∗₀, (a₁, a₂)) = [(a₁, a₂)]` in the sphere spectrum
(`iterStructureMap_σ_cons` at `X = S`, `n = 0`, `k = 1`). -/
theorem σ_cons_sphere :
    (eqToHom (congrArg sph.X (show 0 + 1 + 1 = 0 + (1 + 1) by omega))).app (op ⦋2⦌)
        (iterStructureMap sph.σ (0 + 1) (op ⦋2⦌) 1 ((sph.σ 0).app (op ⦋2⦌) ⟨s₀ _, a₁⟩)
          (fun _ => a₂)) =
      OpenCube.normalize ![a₁, a₂] :=
  (iterStructureMap_σ_cons sph 0 (op ⦋2⦌) 1 (s₀ _) a₁ (fun _ => a₂)).trans
    ((iterStructureMapHom_sphere_two (op ⦋2⦌) _).trans
      (congrArg OpenCube.normalize (funext fun i => by fin_cases i <;> rfl)))

/-- `iterStructureMap_σ_cons_cast` at `X = S`, `n = 0`, `k = 1`, `k₁ = N = 2`. -/
theorem σ_cons_cast_sphere :
    (eqToHom (congrArg sph.X (show 0 + 1 + 1 = 2 by omega))).app (op ⦋2⦌)
        (iterStructureMap sph.σ (0 + 1) (op ⦋2⦌) 1 ((sph.σ 0).app (op ⦋2⦌) ⟨s₀ _, a₁⟩)
          (fun _ => a₂)) =
      (eqToHom (congrArg sph.X (show 0 + 2 = 2 by omega))).app (op ⦋2⦌)
        (iterStructureMap sph.σ 0 (op ⦋2⦌) 2 (s₀ _) (fun c =>
          Fin.cons (α := fun _ => (Δ[1] : SSet.{0}).obj (op ⦋2⦌)) a₁ (fun _ => a₂)
            (Fin.cast (show 1 + 1 = 2 by omega).symm c))) :=
  iterStructureMap_σ_cons_cast sph 0 1 (by omega) (by omega) (by omega) (op ⦋2⦌) (s₀ _) a₁
    (fun _ => a₂)

/-- `iterStructureMap_perm_right` at `X = S`, `n = 0`, `p = 2`, `τ` the transposition,
`v = (a₁, a₂)` (the two sides are `[(a₂, a₁)] ≠ [(a₁, a₂)]`). -/
theorem perm_right_sphere :
    iterStructureMap sph.σ 0 (op ⦋2⦌) 2 (s₀ _) (fun i => ![a₁, a₂] ((Equiv.swap 0 1).symm i)) =
      (sph.act (0 + 2) (Equiv.Perm.blockSum 0 2 (1, Equiv.swap 0 1))).hom.app (op ⦋2⦌)
        (iterStructureMap sph.σ 0 (op ⦋2⦌) 2 (s₀ _) ![a₁, a₂]) :=
  iterStructureMap_perm_right sph 0 2 _ _ _ _

/-- `iterStructureMap_perm_left` at `X = S`, `n = 2`, `p = 1`, `γ` the transposition,
`x = [(a₁, a₂)]`. -/
theorem perm_left_sphere :
    iterStructureMap sph.σ 2 (op ⦋2⦌) 1
        ((sph.act 2 (Equiv.swap 0 1)).hom.app (op ⦋2⦌) (OpenCube.normalize ![a₁, a₂]))
        (fun _ => a₁) =
      (sph.act (2 + 1) (Equiv.Perm.blockSum 2 1 (Equiv.swap 0 1, 1))).hom.app (op ⦋2⦌)
        (iterStructureMap sph.σ 2 (op ⦋2⦌) 1 (OpenCube.normalize ![a₁, a₂]) (fun _ => a₁)) :=
  iterStructureMap_perm_left sph 2 1 _ _ _ _

/-- `iterStructureMap_sub_self` at `X = S`, `m = 1`, `x = [t₁]`. -/
theorem sub_self_sphere (w : Fin (1 - 1) → (Δ[1] : SSet.{0}).obj (op ⦋1⦌)) :
    (eqToHom (congrArg sph.X (Nat.add_sub_cancel' (le_refl 1)))).app (op ⦋1⦌)
      (iterStructureMap sph.σ 1 (op ⦋1⦌) (1 - 1) (OpenCube.normalize fun _ => t₁) w) =
        OpenCube.normalize (fun _ : Fin 1 => t₁) :=
  iterStructureMap_sub_self sph 1 _ _ w

/-- `headPerm_self` at the transposition of `Σ₂`. -/
theorem headPerm_self_swap : headPerm (le_refl 2) (Equiv.swap (0 : Fin 2) 1) = Equiv.swap 0 1 :=
  headPerm_self _

/-- `levelCast_act_apply` at `X = S`, `0 + 2 = 2`, the transposition, `z = [(a₁, a₂)]`. -/
theorem levelCast_act_sphere :
    (eqToHom (congrArg sph.X (Nat.zero_add 2))).app (op ⦋2⦌)
        ((sph.act (0 + 2) (Equiv.swap 0 1)).hom.app (op ⦋2⦌) (OpenCube.normalize ![a₁, a₂])) =
      (sph.act 2 ((finCongr (Nat.zero_add 2)).permCongr (Equiv.swap 0 1))).hom.app (op ⦋2⦌)
        ((eqToHom (congrArg sph.X (Nat.zero_add 2))).app (op ⦋2⦌)
          (OpenCube.normalize ![a₁, a₂])) :=
  levelCast_act_apply sph _ _ _ _

/-- `levelCast_base_apply` at `X = S`, `0 + 2 = 2`. -/
theorem levelCast_base_sphere :
    (eqToHom (congrArg sph.X (Nat.zero_add 2))).app (op ⦋2⦌)
      ((sph.base (0 + 2)).app (op ⦋2⦌) PUnit.unit) = (sph.base 2).app (op ⦋2⦌) PUnit.unit :=
  levelCast_base_apply sph (Nat.zero_add 2) _

/-- `levelCast_σ_apply` at `X = S`, `0 + 1 = 1`, `z = [t₁]`, `t = t₁`. -/
theorem levelCast_σ_sphere :
    (sph.σ 1).app (op ⦋1⦌)
        ⟨(eqToHom (congrArg sph.X (Nat.zero_add 1))).app (op ⦋1⦌)
          (OpenCube.normalize fun _ => t₁), t₁⟩ =
      (eqToHom (congrArg sph.X (congrArg (· + 1) (Nat.zero_add 1)))).app (op ⦋1⦌)
        ((sph.σ (0 + 1)).app (op ⦋1⦌) ⟨OpenCube.normalize fun _ => t₁, t₁⟩) :=
  levelCast_σ_apply sph (Nat.zero_add 1) _ _ _

end SSet.SymmetricSpectrum.CoSemifreeUnitSanity
