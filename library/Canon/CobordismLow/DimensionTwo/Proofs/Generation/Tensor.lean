import Canon.CobordismLow.DimensionTwo.Proofs.Generation.Extension

/-!
# Extensions over components in families

A map out of the product of a diagram with a simplicial set is a family of maps out of the
diagram.  If maps out of the diagram in given components extend along a map, then so do families
all of whose members lie in these components, along the product of the map with the simplicial
set.

## Main definitions

* `CobordismLow.Local.pointClasses T L`: the components of families whose members lie in `T`.

## Main results

* `CobordismLow.Local.ExtendsOver.whiskerRight`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat
open Canon (mapSpace)

namespace CobordismLow.Local

variable {N : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N} {X Y : Diagram N}

/-- The members of the families parametrised by a simplicial set. -/
noncomputable def member (X Z : Diagram N) (L : SSet.{0}) :
    L ⊗ mapSpace (X ⋙ tensorRight L) Z ⟶ mapSpace X Z :=
  mapSpace.tensorEquiv X Z L _ (𝟙 _)

/-- The tensor correspondence is natural in the parameters of maps. -/
theorem tensorEquiv_precompose {Z : Diagram N} (L : SSet.{0}) {A B : SSet.{0}} (i : A ⟶ B)
    (ψ : B ⟶ mapSpace (X ⋙ tensorRight L) Z) :
    mapSpace.tensorEquiv X Z L A (i ≫ ψ) = L ◁ i ≫ mapSpace.tensorEquiv X Z L B ψ := by
  have h := mapSpace.tensorEquiv_comp (X := X) (Z := Z) (𝟙 L) i ψ
  rw [id_tensorHom, show Functor.whiskerLeft X ((tensoringRight SSet.{0}).map (𝟙 L)) = 𝟙 _ by
    ext j : 2; simp, Canon.mapSpace.precomp_id, Category.comp_id] at h
  exact h

/-- The tensor correspondence takes the members of a family of maps. -/
theorem tensorEquiv_eq_member {Z : Diagram N} {L A : SSet.{0}}
    (ψ : A ⟶ mapSpace (X ⋙ tensorRight L) Z) :
    mapSpace.tensorEquiv X Z L A ψ = L ◁ ψ ≫ member X Z L := by
  rw [member, ← tensorEquiv_precompose, Category.comp_id]

/-- The components of the families all of whose members lie in `T`. -/
noncomputable def pointClasses (T : Set (SSet.π₀ (mapSpace X (model C)))) (L : SSet.{0}) :
    Set (SSet.π₀ (mapSpace (X ⋙ tensorRight L) (model C))) :=
  ⋂ s : L _⦋0⦌, SSet.mapπ₀
    (CartesianMonoidalCategory.lift (SSet.const s) (𝟙 _) ≫ member X (model C) L) ⁻¹' T

/-- A family is over `T` when its members are. -/
theorem mk_mem_pointClasses {T : Set (SSet.π₀ (mapSpace X (model C)))} {L : SSet.{0}}
    {y : (mapSpace (X ⋙ tensorRight L) (model C)) _⦋0⦌} :
    SSet.π₀.mk y ∈ pointClasses T L ↔
      ∀ s : L _⦋0⦌, SSet.π₀.mk ((member X (model C) L).app (op ⦋0⦌) (s, y)) ∈ T := by
  simp only [pointClasses, Set.mem_iInter, Set.mem_preimage, SSet.mapπ₀_mk]
  refine forall_congr' fun s ↦ Iff.of_eq (congrArg (fun z ↦ SSet.π₀.mk z ∈ T) ?_)
  rw [NatTrans.comp_app_apply]
  refine congrArg _ (Prod.ext ?_ rfl)
  change L.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op s = s
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from by ext i; fin_cases i; rfl,
    op_id, Functor.map_id_apply]

/-- A family with members over `T` gives, at each parameter and vertex, a map in `T`. -/
theorem mk_tensorEquiv_mem {T : Set (SSet.π₀ (mapSpace X (model C)))} {L B : SSet.{0}}
    {v : B ⟶ mapSpace (X ⋙ tensorRight L) (model C)}
    (hv : ∀ b, SSet.π₀.mk (v.app (op ⦋0⦌) b) ∈ pointClasses T L) (z : (L ⊗ B) _⦋0⦌) :
    SSet.π₀.mk ((mapSpace.tensorEquiv X (model C) L B v).app (op ⦋0⦌) z) ∈ T := by
  rw [tensorEquiv_eq_member]
  exact mk_mem_pointClasses.1 (hv z.2) z.1

variable {T : Set (SSet.π₀ (mapSpace X (model C)))}

/-- **Extension in families.** When maps in `T` extend along `α`, the families with members in
`T` extend along the product of `α` with the parameters. -/
theorem ExtendsOver.whiskerRight {α : X ⟶ Y} (h : ExtendsOver C T α) (L : SSet.{0}) :
    ExtendsOver C (pointClasses T L) (Functor.whiskerRight α (tensorRight L)) := by
  intro A B i _ u v e hv
  have : Mono (L ◁ i) := (NatTrans.mono_iff_mono_app _).2 fun n ↦ (mono_iff_injective _).2
    fun x y hxy ↦ Prod.ext (congrArg Prod.fst hxy :)
      ((mono_iff_injective _).1 (inferInstanceAs (Mono (i.app n))) (congrArg Prod.snd hxy :))
  obtain ⟨w, hw, hw'⟩ := h (L ◁ i) (mapSpace.tensorEquiv Y (model C) L A u)
    (mapSpace.tensorEquiv X (model C) L B v)
    (by rw [← mapSpace.tensorEquiv_precomp, e, tensorEquiv_precompose]) (mk_tensorEquiv_mem hv)
  refine ⟨(mapSpace.tensorEquiv Y (model C) L B).symm w, ?_, ?_⟩
  · refine (mapSpace.tensorEquiv Y (model C) L A).injective ?_
    rw [tensorEquiv_precompose, Equiv.apply_symm_apply, hw]
  · refine (mapSpace.tensorEquiv X (model C) L B).injective ?_
    rw [mapSpace.tensorEquiv_precomp, Equiv.apply_symm_apply, hw']

end CobordismLow.Local
