import Canon.Lemmas.ClassicalLanglands.CurveBridge.GenericFibre

/-!
# Maps of generic fibres

A map of modules on an integral scheme gives a linear map of the generic fibres, compatible with
sections and carrying stalks into stalks.

## Main definitions

* `CurveBridge.fibreMap`.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace ClassicalLanglands.CurveBridge

variable {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] {M N : X.Modules} (φ : M ⟶ N)

/-- The map of stalks at the generic point, as a map of groups. -/
def fibreMapAux : GenericFibre M →+ GenericFibre N :=
  ((TopCat.Presheaf.stalkFunctor Ab.{u} (genericPoint X)).map φ.mapPresheaf).hom

/-- The map of generic fibres sends the vector of a section to that of its image. -/
theorem fibreMapAux_toFibre (U : X.Opens) [Nonempty U] (s : Γ(M, U)) :
    fibreMapAux φ (toFibre M U s) = toFibre N U (φ.app U s) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U (genericPoint X) (genericPoint_mem U)
    φ.mapPresheaf s

/-- Every element of the function field is a function on some non-empty open. -/
theorem exists_nonempty_germToFunctionField_eq (c : X.functionField) :
    ∃ (W : X.Opens) (hW : genericPoint X ∈ W) (a : Γ(X, W)),
      haveI : Nonempty W := ⟨⟨_, hW⟩⟩
      X.germToFunctionField W a = c :=
  X.presheaf.exists_germ_eq c

/-- The linear map of generic fibres of a map of modules. -/
def fibreMap : GenericFibre M →ₗ[X.functionField] GenericFibre N where
  toFun := fibreMapAux φ
  map_add' := map_add _
  map_smul' c v := by
    obtain ⟨W, hW, a, rfl⟩ := exists_nonempty_germToFunctionField_eq c
    obtain ⟨U, hU, s, rfl⟩ := exists_toFibre_eq_of_fibre v
    have : Nonempty W := ⟨⟨_, hW⟩⟩
    have : Nonempty U := ⟨⟨_, hU⟩⟩
    have : Nonempty (W ⊓ U : X.Opens) := ⟨⟨_, hW, hU⟩⟩
    have ha : X.germToFunctionField W a =
        X.germToFunctionField (W ⊓ U) (X.presheaf.map (homOfLE inf_le_left).op a) :=
      (TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE inf_le_left) _ _ a).symm
    rw [RingHom.id_apply, ha, fibreMapAux_toFibre φ U s, ← toFibre_res (inf_le_right : W ⊓ U ≤ U) s,
      ← toFibre_smul, fibreMapAux_toFibre, Scheme.Modules.Hom.app_smul, toFibre_smul]
    refine congrArg _ ?_
    rw [← fibreMapAux_toFibre, toFibre_res, fibreMapAux_toFibre]

/-- The map of generic fibres on the vector of a section. -/
theorem fibreMap_toFibre (U : X.Opens) [Nonempty U] (s : Γ(M, U)) :
    fibreMap φ (toFibre M U s) = toFibre N U (φ.app U s) :=
  fibreMapAux_toFibre φ U s

/-- The map of generic fibres carries stalks into stalks. -/
theorem fibreMap_mem_stalkSubgroup {x : X} {v : GenericFibre M} (hv : v ∈ stalkSubgroup M x) :
    fibreMap φ v ∈ stalkSubgroup N x := by
  obtain ⟨U, hx, s, rfl⟩ := mem_stalkSubgroup.mp hv
  have : Nonempty U := ⟨⟨_, hx⟩⟩
  rw [fibreMap_toFibre]
  exact toFibre_mem_stalkSubgroup _ hx

/-- A linear map agreeing with a map of modules on sections is its map of generic fibres. -/
theorem fibreMap_eq {g : GenericFibre M →+ GenericFibre N}
    (hg : ∀ (U : X.Opens) [Nonempty U] (s : Γ(M, U)), g (toFibre M U s) = toFibre N U (φ.app U s))
    (v : GenericFibre M) : fibreMap φ v = g v := by
  obtain ⟨U, hU, s, rfl⟩ := exists_toFibre_eq_of_fibre v
  have : Nonempty U := ⟨⟨_, hU⟩⟩
  rw [fibreMap_toFibre, hg]

/-- The map of generic fibres of a composite. -/
theorem fibreMap_comp {P : X.Modules} (ψ : N ⟶ P) :
    fibreMap (φ ≫ ψ) = fibreMap ψ ∘ₗ fibreMap φ := by
  ext v
  refine fibreMap_eq (φ ≫ ψ) (g := (fibreMap ψ ∘ₗ fibreMap φ).toAddMonoidHom)
    (fun U _ s ↦ ?_) v
  exact (congrArg (fibreMap ψ) (fibreMap_toFibre φ U s)).trans (fibreMap_toFibre ψ U _)

/-- The map of generic fibres of the identity. -/
theorem fibreMap_id : fibreMap (𝟙 M) = LinearMap.id := by
  ext v
  exact fibreMap_eq (𝟙 M) (g := AddMonoidHom.id _) (fun _ _ _ ↦ rfl) v

end ClassicalLanglands.CurveBridge
