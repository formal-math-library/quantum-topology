import Canon.Lemmas.ComplementaryLemmas.WSpace.FreeSmash

/-!
# The map `λ` of free W-spaces

For a finite based CW-space `A` the map `λ : F_{ΣA} S¹ → F_A S⁰` of free W-spaces sends `f ∧ v`, for
a based map `f : ΣA → B` and a point `v` of `S¹`, to the map `a ↦ f(a ∧ v)` from `A` to `B`.  Other
choices of the suspension and of the free W-spaces give an isomorphic map.

## Main statements

* `ComplementaryLemmas.WSpaceRepresented.suspensionLambda_apply`: the values of the map.
* `ComplementaryLemmas.WSpaceRepresented.exists_iso_suspensionLambda`: independence of the choices.
-/

open CategoryTheory PointedTop MatrixGroupSpectrum WSpace

noncomputable section

namespace ComplementaryLemmas.WSpaceRepresented

/-- A universal pairing with its factors exchanged is universal. -/
theorem isUniversal_swap {K L M : PointedTop.{0}} {φ : Pairing K L M} (h : φ.IsUniversal) :
    φ.swap.IsUniversal := fun N ψ => by
  obtain ⟨g, hg, hu⟩ := h N ψ.swap
  exact ⟨g, fun l k => hg k l, fun g' hg' => hu g' fun k l => hg' l k⟩

section Values

variable {A B C : FiniteCW.{0}} (φ : Pairing A.obj ((sphere ℝ).level 1) B.obj)
  (P : FreeOn B ((sphere ℝ).level 1)) (Q : FreeOn A ((sphere ℝ).level 0))

/-- The map `F_B S¹ → F_A S⁰` given by a pairing `A ∧ S¹ → B` sends the image of a point `v` of `S¹`
to the image of `1` under `a ↦ a ∧ v`. -/
theorem lambda_unit (v : (sphere ℝ).level 1) :
    ((lambda φ P Q).hom.app B).1 (P.unit.1 v) =
      (Q.obj.map (ObjectProperty.homMk (φ.slice v) : A ⟶ B)).1 (Q.unit.1 one) :=
  congrArg (fun k => k.1 v) (P.lift_unit ((Q.obj.assembly φ).swap.slice (Q.unit.1 one)))

/-- The map `F_B S¹ → F_A S⁰` given by a pairing `A ∧ S¹ → B` sends the image of `v` under
`f : B → C` to the image of `1` under `a ↦ f(a ∧ v)`. -/
theorem lambda_apply (f : B ⟶ C) (v : (sphere ℝ).level 1) :
    ((lambda φ P Q).hom.app C).1 ((P.obj.map f).1 (P.unit.1 v)) =
      (Q.obj.map (ObjectProperty.homMk (φ.slice v) ≫ f : A ⟶ C)).1 (Q.unit.1 one) := by
  have h1 := congrArg (fun k => k.1 (P.unit.1 v)) ((lambda φ P Q).hom.naturality f)
  have h2 := congrArg (fun k => k.1 (Q.unit.1 one))
    (Q.obj.map_comp (ObjectProperty.homMk (φ.slice v) : A ⟶ B) f)
  exact h1.trans ((congrArg (Q.obj.map f).1 (lambda_unit φ P Q v)).trans h2.symm)

/-- **The map `λ`.** On the values at `C`, the map `λ : F_{ΣA} S¹ → F_A S⁰` is the map
`W(ΣA, C) ∧ S¹ → W(A, C) ∧ S⁰` which sends `f ∧ v` to `(a ↦ f(a ∧ v)) ∧ 1`. -/
theorem suspensionLambda_apply (E : SuspensionPrespectrum A)
    (P : FreeOn E.suspension ((sphere ℝ).level 1)) (f : E.suspension ⟶ C)
    (v : (sphere ℝ).level 1) :
    freeHomeomorph Q C (((suspensionLambda E P Q).hom.app C).1
      ((freeHomeomorph P C).symm (SmashProduct.mk _ _ f.hom v))) =
        SmashProduct.mk _ _ ((E.smash 1).swap.slice v ≫ f.hom) one := by
  have h1 := lambda_apply (E.smash 1).swap P Q f v
  have h2 := freeHomeomorph_apply Q
    (ObjectProperty.homMk ((E.smash 1).swap.slice v) ≫ f : A ⟶ C) one
  rw [← freeHomeomorph_apply P f v, Homeomorph.symm_apply_apply]
  exact (congrArg (freeHomeomorph Q C) h1).trans h2

end Values

/-- A free W-space on `K` at `B'` is a free W-space on `K` at an isomorphic space `B`. -/
def freeOfIso {B B' : FiniteCW.{0}} {K : PointedTop.{0}} (e : B ≅ B') (P : FreeOn B' K) :
    FreeOn B K where
  obj := P.obj
  unit := P.unit ≫ P.obj.map e.inv
  lift {Y} g := P.lift (g ≫ Y.map e.hom)
  lift_unit {Y} g := by
    rw [Category.assoc, (P.lift (g ≫ Y.map e.hom)).hom.naturality, ← Category.assoc, P.lift_unit,
      Category.assoc, ← Y.map_comp, e.hom_inv_id, Y.map_id, Category.comp_id]
  lift_unique {Y} g φ h := P.lift_unique _ φ (by
    rw [← h, Category.assoc, Category.assoc, ← φ.hom.naturality, ← P.obj.map_comp_assoc,
      e.inv_hom_id, P.obj.map_id, Category.id_comp])

/-- Two universal pairings of the same based spaces have isomorphic targets. -/
theorem exists_iso_of_isUniversal {K L M N : PointedTop.{0}} {φ : Pairing K L M} {ψ : Pairing K L N}
    (hφ : φ.IsUniversal) (hψ : ψ.IsUniversal) :
    ∃ u : M ≅ N, ∀ k l, u.inv.1 (ψ.toFun k l) = φ.toFun k l := by
  obtain ⟨f, hf, -⟩ := hφ N ψ
  obtain ⟨g, hg, -⟩ := hψ M φ
  refine ⟨⟨f, g, (hφ M φ).unique (fun k l => ?_) (fun _ _ => rfl),
    (hψ N ψ).unique (fun k l => ?_) (fun _ _ => rfl)⟩, hg⟩
  · exact (congrArg g.1 (hf k l)).trans (hg k l)
  · exact (congrArg f.1 (hg k l)).trans (hf k l)

/-- The map `F_B S¹ → F_A S⁰` given by a pairing `A ∧ S¹ → B` agrees, under the isomorphisms of free
W-spaces, with the one given by an isomorphic pairing. -/
theorem freeIso_comp_lambda {A B B' : FiniteCW.{0}} {φ : Pairing A.obj ((sphere ℝ).level 1) B.obj}
    {φ' : Pairing A.obj ((sphere ℝ).level 1) B'.obj} (e : B ≅ B')
    (he : ∀ a v, e.inv.hom.1 (φ'.toFun a v) = φ.toFun a v)
    (P : FreeOn B ((sphere ℝ).level 1)) (P' : FreeOn B' ((sphere ℝ).level 1))
    (Q Q' : FreeOn A ((sphere ℝ).level 0)) :
    (freeIso P (freeOfIso e P')).hom ≫ lambda φ' P' Q' = lambda φ P Q ≫ (freeIso Q Q').hom := by
  refine (P.lift_unique _ _ rfl).trans (P.lift_unique _ _ (Subtype.ext (ContinuousMap.ext fun v =>
    ?_))).symm
  have hf : (ObjectProperty.homMk (φ'.slice v) : A ⟶ B') ≫ e.inv =
      ObjectProperty.homMk (φ.slice v) :=
    ObjectProperty.hom_ext _ (Subtype.ext (ContinuousMap.ext fun a => he a v))
  have h1 : ((freeIso Q Q').hom.hom.app B).1
      ((Q.obj.map (ObjectProperty.homMk (φ.slice v) : A ⟶ B)).1 (Q.unit.1 one)) =
        (Q'.obj.map (ObjectProperty.homMk (φ.slice v) : A ⟶ B)).1 (Q'.unit.1 one) :=
    (congrArg (fun k => k.1 (Q.unit.1 one))
      ((freeIso Q Q').hom.hom.naturality (ObjectProperty.homMk (φ.slice v) : A ⟶ B))).trans
        (congrArg (fun k => (Q'.obj.map (ObjectProperty.homMk (φ.slice v) : A ⟶ B)).1 (k.1 one))
          (Q.lift_unit Q'.unit))
  have h2 := (lambda_apply φ' P' Q' e.inv v).trans
    (congrArg (fun g => (Q'.obj.map g).1 (Q'.unit.1 one)) hf)
  have h3 : ((freeIso P (freeOfIso e P')).hom.hom.app B).1 (P.unit.1 v) =
      (P'.obj.map e.inv).1 (P'.unit.1 v) :=
    congrArg (fun k => k.1 v) (P.lift_unit (freeOfIso e P').unit)
  show ((freeIso Q Q').hom.hom.app B).1 (((lambda φ P Q).hom.app B).1 (P.unit.1 v)) =
    ((lambda φ' P' Q').hom.app B).1 (((freeIso P (freeOfIso e P')).hom.hom.app B).1 (P.unit.1 v))
  rw [lambda_unit, h1, h3, h2]

/-- Other choices of the prespectrum `{Sⁿ ∧ A}` and of the free W-spaces give an isomorphic map. -/
theorem exists_iso_suspensionLambda {A : FiniteCW.{0}} (E E' : SuspensionPrespectrum A)
    (P : FreeOn E.suspension ((sphere ℝ).level 1)) (P' : FreeOn E'.suspension ((sphere ℝ).level 1))
    (Q Q' : FreeOn A ((sphere ℝ).level 0)) :
    Nonempty (Arrow.mk (suspensionLambda E P Q) ≅ Arrow.mk (suspensionLambda E' P' Q')) := by
  obtain ⟨u, hu⟩ := exists_iso_of_isUniversal (E.isUniversal 1) (E'.isUniversal 1)
  have h := freeIso_comp_lambda (B := E.suspension) (B' := E'.suspension) (φ := (E.smash 1).swap)
    (φ' := (E'.smash 1).swap) (IsFiniteCW.isoMk u) (fun a v => hu v a) P P' Q Q'
  exact ⟨Arrow.isoMk _ _ h⟩

end ComplementaryLemmas.WSpaceRepresented
