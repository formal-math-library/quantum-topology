import Canon.Lemmas.DefectTQFT.RTDefect.PiProduct
import Canon.Lemmas.Pivotal.Ribbon

/-!
# Duals, twists and the places of the linear product of a family

In the linear product of a family of ribbon categories duals and twists are taken factor by
factor; the insertions into the places are braided and linear, respect the twists and centralise
each other.
-/

open CategoryTheory MonoidalCategory TensorCat

noncomputable section

universe v u

namespace DefectTQFT.RTDefect.PiLinearProduct

variable {k : Type v} [Field k] {ι : Type} {C : ι → Type u}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, MonoidalPreadditive (C i)] [∀ i, MonoidalLinear k (C i)]

section Rigid

variable [∀ i, RightRigidCategory (C i)]

/-- The dual of a family is the family of the duals. -/
@[instance_reducible]
def piExactPairing (p : PiLinearProduct k C) :
    ExactPairing p (⟨fun i => (p.obj i)ᘁ⟩ : PiLinearProduct k C) where
  coevaluation' := homMk (p := 𝟙_ _) (q := p ⊗ ⟨fun i => (p.obj i)ᘁ⟩)
    fun i => η_ (p.obj i) (p.obj i)ᘁ
  evaluation' := homMk (p := ⟨fun i => (p.obj i)ᘁ⟩ ⊗ p) (q := 𝟙_ _)
    fun i => ε_ (p.obj i) (p.obj i)ᘁ
  coevaluation_evaluation' := by
    refine Eq.trans ?_ (homMk_comp_homMk _ _).symm
    refine (congrArg₂ (fun a b => a ≫ (α_ _ _ _).inv ≫ b) (tensorHomₗ_homMk _ _)
      (tensorHomₗ_homMk _ _)).trans ?_
    refine ((congrArg _ (homMk_comp_homMk _ _)).trans (homMk_comp_homMk _ _)).trans
      (congrArg homMk (funext fun i => ?_))
    exact show (𝟙 ((p.obj i)ᘁ : C i) ⊗ₘ η_ (p.obj i) (p.obj i)ᘁ) ≫
        (α_ ((p.obj i)ᘁ : C i) (p.obj i) (p.obj i)ᘁ).inv ≫
          (ε_ (p.obj i) (p.obj i)ᘁ ⊗ₘ 𝟙 ((p.obj i)ᘁ : C i)) =
        (ρ_ ((p.obj i)ᘁ : C i)).hom ≫ (λ_ ((p.obj i)ᘁ : C i)).inv by simp
  evaluation_coevaluation' := by
    refine Eq.trans ?_ (homMk_comp_homMk _ _).symm
    refine (congrArg₂ (fun a b => a ≫ (α_ _ _ _).hom ≫ b) (tensorHomₗ_homMk _ _)
      (tensorHomₗ_homMk _ _)).trans ?_
    refine ((congrArg _ (homMk_comp_homMk _ _)).trans (homMk_comp_homMk _ _)).trans
      (congrArg homMk (funext fun i => ?_))
    exact show (η_ (p.obj i) (p.obj i)ᘁ ⊗ₘ 𝟙 (p.obj i)) ≫
        (α_ (p.obj i) ((p.obj i)ᘁ : C i) (p.obj i)).hom ≫
          (𝟙 (p.obj i) ⊗ₘ ε_ (p.obj i) (p.obj i)ᘁ) = (λ_ (p.obj i)).hom ≫ (ρ_ (p.obj i)).inv by
      simp

/-- The families have duals, factor by factor. -/
@[instance_reducible]
def piRightRigid : RightRigidCategory (PiLinearProduct k C) where
  rightDual p := { rightDual := ⟨fun i => (p.obj i)ᘁ⟩, exact := piExactPairing p }

end Rigid

/-- The automorphism `⊗ᵢ θ i` of the families. -/
def piTwist (θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)) :
    𝟭 (PiLinearProduct k C) ≅ 𝟭 (PiLinearProduct k C) :=
  NatIso.ofComponents (fun p => isoMk fun i => (θ i).app (p.obj i))
    (fun {p q} s => by
      induction s using hom_induction with
      | add s s' hs hs' =>
        simp only [Functor.id_map] at hs hs' ⊢
        rw [Preadditive.add_comp, Preadditive.comp_add, hs, hs']
      | smul_homMk a f =>
        simp only [Functor.id_map, isoMk_hom, Iso.app_hom]
        erw [Linear.smul_comp, Linear.comp_smul, homMk_comp_homMk, homMk_comp_homMk]
        exact congrArg (fun x => a • homMk x) (funext fun i => (θ i).hom.naturality (f i)))

variable [∀ i, BraidedCategory (C i)]

/-- The product of twists is a twist. -/
theorem isTwist_piTwist {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)} (h : ∀ i, IsTwist (θ i)) :
    IsTwist (piTwist (k := k) θ) := fun p q => by
  refine Eq.trans ?_ (congrArg (fun x => (β_ p q).hom ≫ (β_ q p).hom ≫ x)
    (tensorHomₗ_homMk _ _)).symm
  refine Eq.trans ?_ ((congrArg _ (homMk_comp_homMk _ _)).trans (homMk_comp_homMk _ _)).symm
  exact congrArg homMk (funext fun i => h i (p.obj i) (q.obj i))

variable [DecidableEq ι]

omit [∀ i, Preadditive (C i)] [∀ i, BraidedCategory (C i)] in
/-- In its own place the insertion is the identity functor. -/
theorem slot_self (j : ι) : slot (C := C) j j = 𝟭 (C j) := by
  have h : ∀ d : Decidable (j = j), slotOf (C := C) j j d = 𝟭 (C j)
    | .isTrue _ => rfl
    | .isFalse h => absurd rfl h
  exact h _

omit [∀ i, Preadditive (C i)] [∀ i, BraidedCategory (C i)] in
/-- In another place the insertion is constant at the unit. -/
theorem slot_ne {j l : ι} (hjl : j ≠ l) :
    slot (C := C) j l = (Functor.const (C j)).obj (𝟙_ (C l)) := by
  have h : ∀ d : Decidable (j = l), slotOf (C := C) j l d = (Functor.const (C j)).obj (𝟙_ (C l))
    | .isTrue h => absurd h hjl
    | .isFalse _ => rfl
  exact h _

/-- The insertion in its own place, compared with the identity. -/
def slotSelfIso (j : ι) : slot (C := C) j j ≅ 𝟭 (C j) := eqToIso (slot_self j)

/-- The insertion in another place, compared with the unit. -/
def slotNeIso {j l : ι} (hjl : j ≠ l) :
    slot (C := C) j l ≅ (Functor.const (C j)).obj (𝟙_ (C l)) :=
  eqToIso (slot_ne hjl)

omit [∀ i, Preadditive (C i)] [DecidableEq ι] in
/-- For either answer the insertion is braided. -/
theorem slotOf_braided (j l : ι) : ∀ (d : Decidable (j = l)) (X Y : C j),
    letI := slotOfMonoidal (C := C) j l d
    Functor.LaxMonoidal.μ (slotOf (C := C) j l d) X Y ≫ (slotOf j l d).map (β_ X Y).hom =
      (β_ ((slotOf j l d).obj X) ((slotOf j l d).obj Y)).hom ≫
        Functor.LaxMonoidal.μ (slotOf (C := C) j l d) Y X
  | .isTrue h, X, Y => by subst h; exact Functor.LaxBraided.braided (F := 𝟭 (C j)) X Y
  | .isFalse _, X, Y => (Functor.constUnitBraided (C j) (D := C l)).braided X Y

/-- Inserting into a place is braided on the families. -/
@[instance_reducible]
def placeBraided (j : ι) : (place (k := k) (C := C) j).Braided where
  braided X Y := by
    have hμ : ∀ A B : C j, Functor.LaxMonoidal.μ (place (k := k) (C := C) j) A B =
        homMk (p := (place (k := k) j).obj A ⊗ (place (k := k) j).obj B)
          (q := (place (k := k) j).obj (A ⊗ B))
          fun l => Functor.LaxMonoidal.μ (slot (C := C) j l) A B := fun A B => by
      erw [Functor.LaxMonoidal.comp_μ]
      exact Category.id_comp _
    rw [hμ, hμ]
    refine (homMk_comp_homMk _ _).trans ((congrArg homMk (funext fun l => ?_)).trans
      (homMk_comp_homMk _ _).symm)
    exact slotOf_braided j l _ X Y

omit [∀ i, BraidedCategory (C i)] [∀ i, MonoidalPreadditive (C i)]
  [∀ i, MonoidalLinear k (C i)] in
/-- The morphisms into a place form one coordinate of the multilinear map. -/
theorem place_map_eq_update {j : ι} {X Y : C j} (f g : X ⟶ Y) :
    (place (k := k) (C := C) j).map f = homMk (Function.update
      (fun l => (slot (C := C) j l).map g) j ((slot (C := C) j j).map f)) := by
  refine congrArg homMk (funext fun l => ?_)
  change (slot (C := C) j l).map f = _
  rcases eq_or_ne l j with rfl | hl
  · exact (Function.update_self (f := fun l' => (slot (C := C) l l').map g) l
      ((slot (C := C) l l).map f)).symm
  · refine Eq.trans ?_ (Function.update_of_ne (f := fun l' => (slot (C := C) j l').map g) hl
      ((slot (C := C) j j).map f)).symm
    have := slot_ne (C := C) hl.symm
    generalize slot (C := C) j l = F at this
    subst this
    rfl

omit [∀ i, BraidedCategory (C i)] [∀ i, MonoidalPreadditive (C i)]
  [∀ i, MonoidalLinear k (C i)] in
/-- Inserting into a place is additive. -/
theorem place_additive (j : ι) : (place (k := k) (C := C) j).Additive where
  map_add {X Y f g} := by
    rw [place_map_eq_update (f + g) f, place_map_eq_update f f, place_map_eq_update g f]
    have := slot_self (C := C) j
    have : (slot (C := C) j j).Additive := this ▸ inferInstance
    rw [Functor.map_add]
    exact (PiTensorProduct.tprod k).map_update_add _ j _ _

omit [∀ i, BraidedCategory (C i)] [∀ i, MonoidalPreadditive (C i)]
  [∀ i, MonoidalLinear k (C i)] in
/-- Inserting into a place is linear. -/
theorem place_linear (j : ι) :
    haveI := place_additive (k := k) (C := C) j
    (place (k := k) (C := C) j).Linear k :=
  haveI := place_additive (k := k) (C := C) j
  { map_smul := fun {X Y} f r => by
      have hs := slot_self (C := C) j
      have : (slot (C := C) j j).Additive := hs ▸ inferInstance
      have : (slot (C := C) j j).Linear k := by
        revert this; rw [hs]; intro; infer_instance
      rw [place_map_eq_update (r • f) f, place_map_eq_update f f, Functor.map_smul]
      exact (PiTensorProduct.tprod k).map_update_smul _ j r _ }

omit [∀ i, MonoidalPreadditive (C i)] [∀ i, MonoidalLinear k (C i)] in
/-- On a family concentrated in one place the twist is the image of the twist of that factor. -/
theorem piTwist_place {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)} (h : ∀ i, IsTwist (θ i)) (j : ι) (X : C j) :
    (piTwist (k := k) θ).hom.app ((place (k := k) j).obj X) =
      (place (k := k) j).map ((θ j).hom.app X) := by
  refine congrArg homMk (funext fun l => ?_)
  change (θ l).hom.app ((slot (C := C) j l).obj X) = (slot (C := C) j l).map ((θ j).hom.app X)
  rcases eq_or_ne j l with rfl | hl
  · have := slot_self (C := C) j
    generalize slot (C := C) j j = F at this
    subst this
    rfl
  · have := slot_ne (C := C) hl
    generalize slot (C := C) j l = F at this
    subst this
    exact IsTwist.app_unit (h l)

/-- Families in different places centralise each other. -/
theorem braiding_place {i j : ι} (hij : i ≠ j) (X : C i) (Y : C j) :
    (β_ ((place (k := k) i).obj X) ((place (k := k) j).obj Y)).hom ≫
      (β_ ((place (k := k) j).obj Y) ((place (k := k) i).obj X)).hom = 𝟙 _ := by
  refine (homMk_comp_homMk _ _).trans (congrArg homMk (funext fun l => ?_))
  change (β_ ((slot (C := C) i l).obj X) ((slot (C := C) j l).obj Y)).hom ≫
    (β_ ((slot (C := C) j l).obj Y) ((slot (C := C) i l).obj X)).hom = 𝟙 _
  rcases eq_or_ne i l with rfl | hl
  · rw [slot_ne hij.symm, Functor.const_obj_obj]
    simp [braiding_tensorUnit_left, braiding_tensorUnit_right]
  · rw [slot_ne hl, Functor.const_obj_obj]
    simp [braiding_tensorUnit_left, braiding_tensorUnit_right]

end DefectTQFT.RTDefect.PiLinearProduct

end
