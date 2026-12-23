import Canon.CobordismLow.Structured.Proofs.Local.Diagonal
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Invariance

/-!
# The diagonal of a degreewise local map

A map `α : W ⟶ Z` of simplicial diagrams is the start of its mapping cylinder followed by a
retraction onto `Z`. If `α` is local in each degree, both ends of the cylinder are degreewise
local monomorphisms, so their diagonals are local, and so is the diagonal of `α`.

## Main results

* `CobordismLow.Local.isLocal_diagonal_map_of_isLocal`: the diagonal of a degreewise
  local map is local.
* `CobordismLow.Local.isLocal_diagonal_map_of_levelwise`: so is the diagonal of a map
  which is a levelwise weak equivalence in each degree.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat

namespace CobordismLow.Local

variable {N : ℕ}

namespace DiagonalCylinder

/-- The start of the cylinder of a diagram. -/
noncomputable def start (X : (Diagram N)) : X ⟶ X ⋙ tensorRight Δ[1] where
  app _ := SSet.ι₀
  naturality _ _ _ := rfl

/-- The end of the cylinder of a diagram. -/
noncomputable def finish (X : (Diagram N)) : X ⟶ X ⋙ tensorRight Δ[1] where
  app _ := SSet.ι₁
  naturality _ _ _ := rfl

/-- The projection of the cylinder of a diagram. -/
noncomputable def cylinderFst (X : (Diagram N)) : X ⋙ tensorRight Δ[1] ⟶ X where
  app d := CartesianMonoidalCategory.fst (X.obj d) Δ[1]
  naturality _ _ _ := rfl

instance (X : (Diagram N)) : Mono (start X) :=
  mono_of_mono_fac (show start X ≫ cylinderFst X = 𝟙 X from rfl)

/-- The start of the cylinder is local. -/
theorem isLocal_start (X : (Diagram N)) : IsLocal (start X) :=
  isLocal_of_levelwise fun d ↦
    (HigherCat.Bridge.isWeakEquivalence_iff _).1 (Canon.isWeakEquivalence_ι (X.obj d)).1

variable {W Z : SimplexCategoryᵒᵖ ⥤ (Diagram N)} (α : W ⟶ Z)

variable (W) in
/-- The cylinders of the degrees of a simplicial diagram. -/
noncomputable abbrev cylinder : SimplexCategoryᵒᵖ ⥤ (Diagram N) :=
  W ⋙ (Functor.whiskeringRight (Index N) SSet.{0} SSet.{0}).obj (tensorRight Δ[1])

variable (W) in
/-- The start of the cylinders of a simplicial diagram. -/
noncomputable def startMap : W ⟶ cylinder W where
  app a := start (W.obj a)
  naturality _ _ _ := rfl

variable (W) in
/-- The end of the cylinders of a simplicial diagram. -/
noncomputable def finishMap : W ⟶ cylinder W where
  app a := finish (W.obj a)
  naturality _ _ _ := rfl

variable (W) in
/-- The projection of the cylinders. -/
noncomputable def project : cylinder W ⟶ W where
  app a := cylinderFst (W.obj a)
  naturality _ _ _ := rfl

/-- The mapping cylinder of a map of simplicial diagrams. -/
noncomputable abbrev mapCylinder : SimplexCategoryᵒᵖ ⥤ (Diagram N) :=
  pushout (startMap W) α

/-- The square of a mapping cylinder in one degree. -/
theorem isPushout_app (a : SimplexCategoryᵒᵖ) :
    IsPushout (start (W.obj a)) (α.app a) ((pushout.inl (startMap W) α).app a)
      ((pushout.inr (startMap W) α).app a) :=
  (IsPushout.of_hasPushout (startMap W) α).map ((evaluation _ (Diagram N)).obj a)

/-- The start of the source in the mapping cylinder. -/
noncomputable def source : W ⟶ mapCylinder α :=
  finishMap W ≫ pushout.inl _ _

/-- The retraction of the mapping cylinder. -/
noncomputable def retract : mapCylinder α ⟶ Z :=
  pushout.desc (project W ≫ α) (𝟙 Z) (by ext a d l x; rfl)

/-- The source followed by the retraction is the map. -/
theorem source_retract : source α ≫ retract α = α := by
  rw [source, Category.assoc, retract, pushout.inl_desc]
  rfl

instance (a : SimplexCategoryᵒᵖ) : Mono ((pushout.inr (startMap W) α).app a) :=
  mono_of_mono_fac (show (pushout.inr (startMap W) α).app a ≫ (retract α).app a = 𝟙 (Z.obj a) by
    rw [← NatTrans.comp_app, retract, pushout.inr_desc]; rfl)

/-- The source is a monomorphism in each degree. -/
instance mono_source (a : SimplexCategoryᵒᵖ) : Mono ((source α).app a) := by
  have : ∀ d, Mono (((source α).app a).app d) := fun d ↦ by
    have : ∀ l, Mono ((((source α).app a).app d).app l) := fun l ↦ by
      have hp := ((isPushout_app α a).map ((evaluation _ SSet.{0}).obj d)).map
        ((evaluation _ (Type 0)).obj l)
      let f : ((W.obj a ⋙ tensorRight Δ[1]).obj d).obj l ⟶ Option (((W.obj a).obj d).obj l) :=
        ↾fun z ↦ if SSet.stdSimplex.asOrderHom z.2 0 = 1 then some z.1 else none
      let g : ((Z.obj a).obj d).obj l ⟶ Option (((W.obj a).obj d).obj l) := ↾fun _ ↦ none
      obtain ⟨r, hr, -⟩ := hp.exists_desc f g (by
        refine ConcreteCategory.hom_ext _ _ fun w ↦ ?_
        exact if_neg (t := some w) (show ¬ ((0 : Fin 2) = 1) by decide))
      refine (mono_iff_injective _).2 fun x y e ↦ Option.some_injective _ ?_
      have key : ∀ w, r ((((source α).app a).app d).app l w) = some w := fun w ↦
        (ConcreteCategory.congr_hom hr _).trans (if_pos (e := none) (show (1 : Fin 2) = 1 from rfl))
      exact (key x).symm.trans ((congrArg (fun z ↦ r z) e).trans (key y))
    exact NatTrans.mono_of_mono_app _
  exact NatTrans.mono_of_mono_app _

end DiagonalCylinder

open DiagonalCylinder

/-- The diagonal of a map of simplicial diagrams that is local in each degree is local. -/
theorem isLocal_diagonal_map_of_isLocal {W Z : SimplexCategoryᵒᵖ ⥤ (Diagram N)} (α : W ⟶ Z)
    (h : ∀ a, IsLocal (α.app a)) : IsLocal (diagonal.map α) := by
  have hinr : ∀ a, IsLocal ((pushout.inr (startMap W) α).app a) := fun a ↦
    (isLocal_start (W.obj a)).of_isPushout (isPushout_app α a).flip
  have hretr : ∀ a, IsLocal ((retract α).app a) := fun a ↦ (hinr a).of_comp_left (by
    rw [← NatTrans.comp_app, retract, pushout.inr_desc]
    exact isLocal_of_isIso _)
  have hsource : ∀ a, IsLocal ((source α).app a) := fun a ↦ (hretr a).of_comp_right (by
    rw [← NatTrans.comp_app, source_retract]
    exact h a)
  have hdiag : IsLocal (diagonal.map (retract α)) :=
    (isLocal_diagonal_map (pushout.inr (startMap W) α) hinr).of_comp_left (by
      rw [← Functor.map_comp, retract, pushout.inr_desc]
      exact isLocal_of_isIso _)
  rw [← source_retract α, Functor.map_comp]
  exact (isLocal_diagonal_map _ hsource).comp hdiag

/-- The diagonal of a map of simplicial diagrams that is a levelwise weak equivalence in each
degree is local. -/
theorem isLocal_diagonal_map_of_levelwise {W Z : SimplexCategoryᵒᵖ ⥤ (Diagram N)} (α : W ⟶ Z)
    (h : ∀ a d, IsWeakEquivalence ((α.app a).app d)) : IsLocal (diagonal.map α) :=
  isLocal_diagonal_map_of_isLocal α fun a ↦ isLocal_of_levelwise (h a)

end CobordismLow.Local
