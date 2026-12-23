import Canon.CategoryTheory.Monoidal.Fusion.Autoequivalence
import Canon.CategoryTheory.Monoidal.Fusion.Autoequivalence.Widening.CheckUnitIffEquivalence
import Canon.Lemmas.CategoryTheory.LaxBraidedExamples
import Canon.Lemmas.TensorCat.PointedSkelGalois
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
import Mathlib.Data.Complex.Basic
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Basic

namespace CategoryTheory

open MonoidalCategory MonoidalCategory.MonoidalLeftAction MonoidalCategory.MonoidalRightAction

section DiscreteHelpers

variable {G : Type} [Group G]

/-- The strong monoidal endofunctor of `Discrete G` given by a group endomorphism. -/
def strongOf (φ : G →* G) : (LaxMonoidalFunctor.isStrong (Discrete G)).FullSubcategory :=
  ⟨{ toFunctor := Discrete.monoidalFunctor φ }, ⟨inferInstance, fun _ _ => inferInstance⟩⟩

/-- In `Discrete G` the class of a strong endofunctor is determined by its objects. -/
theorem toSkeleton_eq_of_obj {A B : (LaxMonoidalFunctor.isStrong (Discrete G)).FullSubcategory}
    (h : ∀ X, A.obj.toFunctor.obj X = B.obj.toFunctor.obj X) : toSkeleton A = toSkeleton B :=
  toSkeleton_eq_toSkeleton_iff.2 ⟨ObjectProperty.isoMk _ (LaxMonoidalFunctor.isoOfComponents
    (fun X => eqToIso (h X)) (fun _ => Subsingleton.elim _ _) (Subsingleton.elim _ _)
    (fun _ _ => Subsingleton.elim _ _))⟩

/-- Isomorphic strong endofunctors of `Discrete G` agree on objects. -/
theorem obj_eq_of_toSkeleton_eq {A B : (LaxMonoidalFunctor.isStrong (Discrete G)).FullSubcategory}
    (h : toSkeleton A = toSkeleton B) (X : Discrete G) :
    A.obj.toFunctor.obj X = B.obj.toFunctor.obj X :=
  Discrete.ext (Discrete.eq_of_hom ((toSkeleton_eq_toSkeleton_iff.1 h).some.hom.hom.hom.app X))

/-- The element of `Aut⊗(Discrete G)` given by an automorphism of `G`. -/
noncomputable def autOf (φ : MulAut G) : TensorAut (Discrete G) where
  val := toSkeleton (strongOf φ.toMonoidHom)
  inv := toSkeleton (strongOf φ.symm.toMonoidHom)
  val_inv := by
    rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq]
    exact toSkeleton_eq_of_obj fun X => Discrete.ext (by
      first | exact φ.apply_symm_apply X.as | exact φ.symm_apply_apply X.as)
  inv_val := by
    rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq]
    exact toSkeleton_eq_of_obj fun X => Discrete.ext (by
      first | exact φ.symm_apply_apply X.as | exact φ.apply_symm_apply X.as)

/-- The class `[g]` of the invertible object `g` in `(Skeleton (Discrete G))ˣ`. -/
noncomputable def unitOf (g : G) : (Skeleton (Discrete G))ˣ where
  val := toSkeleton (Discrete.mk g)
  inv := toSkeleton (Discrete.mk g⁻¹)
  val_inv := by
    rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq]
    exact congrArg toSkeleton (Discrete.ext (mul_inv_cancel g))
  inv_val := by
    rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq]
    exact congrArg toSkeleton (Discrete.ext (inv_mul_cancel g))

/-- Conjugation by `g` on `Discrete G` is conjugation by the object `g`. -/
def conjIso (g : G) :
    (Discrete.monoidalFunctor (MulAut.conj g).toMonoidHom).ConjugationIso (Discrete.mk g) where
  exists_inverse := ⟨Discrete.mk g⁻¹, ⟨Discrete.eqToIso (mul_inv_cancel g)⟩,
    ⟨Discrete.eqToIso (inv_mul_cancel g)⟩⟩
  iso := NatIso.ofComponents
    (fun X => Discrete.eqToIso (inv_mul_cancel_right (g * X.as) g).symm)
    (fun _ => Subsingleton.elim _ _)
  iso_hom_tensor _ _ := Subsingleton.elim _ _
  iso_hom_unit := Subsingleton.elim _ _

/-- The identity functor of `Discrete G` as a left module functor. -/
def idLeftLinear : (𝟭 (Discrete G)).LeftLinear (Discrete G) where
  μₗ _ _ := 𝟙 _
  δₗ _ _ := 𝟙 _
  μₗ_naturality_left := by intros; exact Subsingleton.elim _ _
  μₗ_naturality_right := by intros; exact Subsingleton.elim _ _
  μₗ_associativity := by intros; exact Subsingleton.elim _ _
  μₗ_unitality := by intros; exact Subsingleton.elim _ _
  δₗ_naturality_left := by intros; exact Subsingleton.elim _ _
  δₗ_naturality_right := by intros; exact Subsingleton.elim _ _
  δₗ_associativity := by intros; exact Subsingleton.elim _ _
  δₗ_unitality_inv := by intros; exact Subsingleton.elim _ _
  μₗ_comp_δₗ := by intros; exact Subsingleton.elim _ _
  δₗ_comp_μₗ := by intros; exact Subsingleton.elim _ _

variable (G) in
/-- `G` acting trivially on the left (the twist by the trivial endomorphism) and by
multiplication on the right. -/
def TrivialLeft : Type := Discrete G

instance : Category (TrivialLeft G) := inferInstanceAs (Category (Discrete G))

instance : MonoidalLeftAction (Discrete G) (TrivialLeft G) :=
  MonoidalLeftAction.twist (Discrete G) (Discrete G) (Discrete.monoidalFunctor (1 : G →* G))

instance : MonoidalRightAction (Discrete G) (TrivialLeft G) :=
  inferInstanceAs (MonoidalRightAction (Discrete G) (Discrete G))

instance (a b : TrivialLeft G) : Subsingleton (a ⟶ b) :=
  inferInstanceAs (Subsingleton ((show Discrete G from a) ⟶ (show Discrete G from b)))

instance : BimoduleAction (Discrete G) (Discrete G) (TrivialLeft G) where
  middleAssoc _ _ _ := Discrete.eqToIso (mul_assoc _ _ _)
  middleAssoc_naturality_left := by intros; exact Subsingleton.elim _ _
  middleAssoc_naturality_mid := by intros; exact Subsingleton.elim _ _
  middleAssoc_naturality_right := by intros; exact Subsingleton.elim _ _
  pentagon_left := by intros; exact Subsingleton.elim _ _
  pentagon_right := by intros; exact Subsingleton.elim _ _
  triangle_left := by intros; exact Subsingleton.elim _ _
  triangle_right := by intros; exact Subsingleton.elim _ _

variable {H : Type} [CommGroup H]

/-- Multiplication by `z` on `Discrete H` is left linear for the regular action. -/
def mulLeftLinear (z : H) :
    (Discrete.equivalence (Equiv.mulLeft z)).functor.LeftLinear (Discrete H) where
  μₗ c m := Discrete.eqToHom (mul_left_comm c.as z m.as)
  δₗ c m := Discrete.eqToHom (mul_left_comm z c.as m.as)
  μₗ_naturality_left := by intros; exact Subsingleton.elim _ _
  μₗ_naturality_right := by intros; exact Subsingleton.elim _ _
  μₗ_associativity := by intros; exact Subsingleton.elim _ _
  μₗ_unitality := by intros; exact Subsingleton.elim _ _
  δₗ_naturality_left := by intros; exact Subsingleton.elim _ _
  δₗ_naturality_right := by intros; exact Subsingleton.elim _ _
  δₗ_associativity := by intros; exact Subsingleton.elim _ _
  δₗ_unitality_inv := by intros; exact Subsingleton.elim _ _
  μₗ_comp_δₗ := by intros; exact Subsingleton.elim _ _
  δₗ_comp_μₗ := by intros; exact Subsingleton.elim _ _

/-- Multiplication by `z` on `Discrete H` is right linear for the regular action. -/
def mulRightLinear (z : H) :
    (Discrete.equivalence (Equiv.mulLeft z)).functor.RightLinear (Discrete H) where
  μᵣ m d := Discrete.eqToHom (mul_assoc z m.as d.as)
  δᵣ m d := Discrete.eqToHom (mul_assoc z m.as d.as).symm
  μᵣ_naturality_left := by intros; exact Subsingleton.elim _ _
  μᵣ_naturality_right := by intros; exact Subsingleton.elim _ _
  μᵣ_associativity := by intros; exact Subsingleton.elim _ _
  μᵣ_unitality := by intros; exact Subsingleton.elim _ _
  δᵣ_naturality_left := by intros; exact Subsingleton.elim _ _
  δᵣ_naturality_right := by intros; exact Subsingleton.elim _ _
  δᵣ_associativity := by intros; exact Subsingleton.elim _ _
  δᵣ_unitality_inv := by intros; exact Subsingleton.elim _ _
  μᵣ_comp_δᵣ := by intros; exact Subsingleton.elim _ _
  δᵣ_comp_μᵣ := by intros; exact Subsingleton.elim _ _

/-- The bimodule autoequivalence `m ↦ z * m` of the regular bimodule of abelian `H`. -/
def mulBimoduleAuto (z : H) : BimoduleAutoequivalence (Discrete H) (Discrete H) where
  toEquivalence := Discrete.equivalence (Equiv.mulLeft z)
  leftLinear := mulLeftLinear z
  rightLinear := mulRightLinear z
  middle_compat _ _ _ := Subsingleton.elim _ _

/-- The class of `m ↦ z * m` in `BimoduleAut` of the regular bimodule of abelian `H`,
with inverse the class of `m ↦ z⁻¹ * m`. -/
noncomputable def bimoduleAutOf (z : H) : BimoduleAut (Discrete H) (Discrete H) where
  val := toSkeleton (mulBimoduleAuto z).toBimoduleEndofunctor
  inv := toSkeleton (mulBimoduleAuto z⁻¹).toBimoduleEndofunctor
  val_inv := by
    rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq]
    exact toSkeleton_eq_toSkeleton_iff.2 ⟨BimoduleEndofunctor.isoMk
      (NatIso.ofComponents (fun X => Discrete.eqToIso (inv_mul_cancel_left z X.as))
        (fun _ => Subsingleton.elim _ _))
      (fun _ _ => Subsingleton.elim _ _) (fun _ _ => Subsingleton.elim _ _)⟩
  inv_val := by
    rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq]
    exact toSkeleton_eq_toSkeleton_iff.2 ⟨BimoduleEndofunctor.isoMk
      (NatIso.ofComponents (fun X => Discrete.eqToIso (mul_inv_cancel_left z X.as))
        (fun _ => Subsingleton.elim _ _))
      (fun _ _ => Subsingleton.elim _ _) (fun _ _ => Subsingleton.elim _ _)⟩

end DiscreteHelpers

section TensorAut

/-- Multiplication in `Aut⊗` is composition `Φ ∘ Ψ`: on `Discrete G` the class of `φ` times the
class of `ψ` is the class of `φ * ψ = φ ∘ ψ`.
Catalogue: rt-def-group-tensor-autoequivalences-fusion-category. -/
theorem autOf_mul {G : Type} [Group G] (φ ψ : MulAut G) : autOf φ * autOf ψ = autOf (φ * ψ) := by
  ext
  rw [Units.val_mul]
  change toSkeleton _ * toSkeleton _ = toSkeleton _
  rw [← Skeleton.toSkeleton_tensorObj]
  exact toSkeleton_eq_of_obj fun _ => rfl

/-- Inversion on `ℤ/3` is a nontrivial tensor autoequivalence of `Discrete (ℤ/3)`.
Catalogue: rt-def-group-tensor-autoequivalences-fusion-category. -/
theorem autOf_inv_ne_one : autOf (MulEquiv.inv (Multiplicative (ZMod 3))) ≠ 1 := by
  intro h
  have h' := congrArg Units.val h
  rw [Units.val_one, Skeleton.one_eq] at h'
  have h'' := congrArg Discrete.as
    (obj_eq_of_toSkeleton_eq h' (Discrete.mk (Multiplicative.ofAdd 1)))
  change (Multiplicative.ofAdd (1 : ZMod 3))⁻¹ = Multiplicative.ofAdd 1 at h''
  exact absurd h'' (by decide)

/-- `Aut⊗(Id)` of `ModuleCat ℚ` is trivial (a monoidal automorphism of `𝟭` is the identity on the
unit `ℚ`, hence everywhere), although `Aut(𝟭) ≅ ℚˣ` is not.
Catalogue: rt-not-group-tensor-automorphisms-identity-functor. -/
theorem tensorAutIdentity_moduleCat_subsingleton :
    Subsingleton (TensorAutIdentity (ModuleCat.{0} ℚ)) := by
  have key : ∀ (η : TensorAutIdentity (ModuleCat.{0} ℚ)) (M : ModuleCat.{0} ℚ),
      η.hom.hom.app M = 𝟙 M := by
    intro η M
    have hu : η.hom.hom.app (𝟙_ (ModuleCat.{0} ℚ)) = 𝟙 _ :=
      (Category.id_comp _).symm.trans η.hom.isMonoidal.unit
    ext m
    let f : 𝟙_ (ModuleCat.{0} ℚ) ⟶ M := ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ M m)
    have hn : f ≫ η.hom.hom.app M = f := by
      have h := η.hom.hom.naturality f
      rw [hu] at h
      exact h.trans (Category.id_comp _)
    have h := congrArg (fun g => g.hom (1 : ℚ)) hn
    change (η.hom.hom.app M).hom (f.hom 1) = f.hom 1 at h
    have e : f.hom 1 = m := LinearMap.toSpanSingleton_apply_one (R := ℚ) (M := M) m
    rw [e] at h
    exact h
  exact ⟨fun a b => Iso.ext (LaxMonoidalFunctor.hom_ext
    (NatTrans.ext (funext fun M => (key a M).trans (key b M).symm)))⟩

/-- A monoidal automorphism of the identity has identity component at the unit object.
Catalogue: rt-not-group-tensor-automorphisms-identity-functor. -/
theorem tensorAutIdentity_app_unit {C : Type} [Category C] [MonoidalCategory C]
    (η : TensorAutIdentity C) : η.hom.hom.app (𝟙_ C) = 𝟙 _ :=
  (Category.id_comp _).symm.trans η.hom.isMonoidal.unit

/-- The induced automorphism of invertible classes: `Φ_φ` sends `[g]` to `[φ g]`.
Catalogue: rt-con-automorphism-n-induced-tensor-autoequivalence-d. -/
theorem inducedAut_autOf {G : Type} [Group G] (φ : MulAut G) (g : G) :
    (TensorAut.inducedAut _ (autOf φ) (unitOf g)).val = toSkeleton (Discrete.mk (φ g)) := by
  have e := fromSkeletonToSkeletonIso (strongOf φ.toMonoidHom)
  have h : ((fromSkeleton _).obj (toSkeleton (strongOf φ.toMonoidHom))).obj.toFunctor.obj
      (Discrete.mk g) = Discrete.mk (φ g) :=
    Discrete.ext (Discrete.eq_of_hom (e.hom.hom.hom.app (Discrete.mk g)))
  rw [← h]
  exact Functor.mapSkeleton_obj_toSkeleton _ _

/-- Inversion on `ℤ/3` sends the invertible class `[1]` to `[2]`.
Catalogue: rt-con-automorphism-n-induced-tensor-autoequivalence-d. -/
theorem inducedAut_inv_zmod3 :
    (TensorAut.inducedAut _ (autOf (MulEquiv.inv (Multiplicative (ZMod 3))))
      (unitOf (Multiplicative.ofAdd 1))).val = toSkeleton (Discrete.mk (Multiplicative.ofAdd 2)) :=
  (inducedAut_autOf _ _).trans (congrArg toSkeleton (Discrete.ext (by decide)))

/-- `isStrong` asks only that `ε` and `μ` be invertible: the tensor functor `g ↦ 1` of
`Discrete (ℤ/3)` is strong although it is not an equivalence. Would fail if `isStrong` also
demanded an equivalence.
Catalogue: rt-def-group-tensor-autoequivalences-fusion-category. -/
theorem isStrong_discrete_trivial :
    LaxMonoidalFunctor.isStrong (Discrete (Multiplicative (ZMod 3)))
      { toFunctor := Discrete.monoidalFunctor (1 : Multiplicative (ZMod 3) →* _) } :=
  ⟨inferInstance, fun _ _ => inferInstance⟩

/-- `isTensorAutoequivalence` asks for an invertible class, not only strength: the strong functor
`g ↦ 1` of `Discrete (ℤ/3)` (`isStrong_discrete_trivial`) is not a tensor autoequivalence, since
any composite `(g ↦ 1) ∘ Ψ` is constant. Would fail if `isTensorAutoequivalence := isStrong`.
Catalogue: rt-def-group-tensor-autoequivalences-fusion-category. -/
theorem not_isTensorAutoequivalence_discrete_trivial :
    ¬ LaxMonoidalFunctor.isTensorAutoequivalence (Discrete (Multiplicative (ZMod 3)))
      { toFunctor := Discrete.monoidalFunctor (1 : Multiplicative (ZMod 3) →* _) } := by
  rintro ⟨h, ⟨u, hu⟩⟩
  have e := u.val_inv
  rw [hu, ← toSkeleton_fromSkeleton_obj u.inv, ← Skeleton.toSkeleton_tensorObj,
    Skeleton.one_eq] at e
  have h' := congrArg Discrete.as
    (obj_eq_of_toSkeleton_eq e (Discrete.mk (Multiplicative.ofAdd 1)))
  change (1 : Multiplicative (ZMod 3)) = Multiplicative.ofAdd 1 at h'
  exact absurd h' (by decide)

/-- `Φ_φ` is a tensor autoequivalence for every automorphism `φ` of `G`.
Catalogue: rt-def-group-tensor-autoequivalences-fusion-category. -/
theorem isTensorAutoequivalence_strongOf {G : Type} [Group G] (φ : MulAut G) :
    LaxMonoidalFunctor.isTensorAutoequivalence (Discrete G) (strongOf φ.toMonoidHom).obj :=
  ⟨(strongOf φ.toMonoidHom).property, (autOf φ).isUnit⟩

/-- `Φ_φ` as an object of `Aut⊗(Discrete G)`. -/
def tensorAutObj {G : Type} [Group G] (φ : MulAut G) : MonoidalAutGroupoid (Discrete G) :=
  ⟨⟨(strongOf φ.toMonoidHom).obj, isTensorAutoequivalence_strongOf φ⟩⟩

/-- The tensor product of `Aut⊗(Discrete G)` is composition: `Φ_φ ⊗ Φ_ψ` sends `g` to `φ (ψ g)`.
Catalogue: rt-def-group-tensor-autoequivalences-fusion-category. -/
theorem monoidalAutGroupoid_tensorObj_obj {G : Type} [Group G] (φ ψ : MulAut G) (g : G) :
    (tensorAutObj φ ⊗ tensorAutObj ψ).of.obj.toFunctor.obj (Discrete.mk g) =
      Discrete.mk (φ (ψ g)) :=
  rfl

/-- `Aut⊗(Discrete (ℤ/3))` does not collapse: inversion and the identity are not isomorphic
objects.
Catalogue: rt-def-group-tensor-autoequivalences-fusion-category. -/
theorem isEmpty_monoidalAutGroupoid_hom_inv_one :
    IsEmpty (tensorAutObj (MulEquiv.inv (Multiplicative (ZMod 3))) ⟶ tensorAutObj 1) := by
  refine ⟨fun f => ?_⟩
  have h := Discrete.eq_of_hom (f.iso.hom.hom.hom.app (Discrete.mk (Multiplicative.ofAdd 1)))
  change (Multiplicative.ofAdd (1 : ZMod 3))⁻¹ = Multiplicative.ofAdd 1 at h
  exact absurd h (by decide)

/-- `Aut⊗(C)` is a groupoid: every morphism of `MonoidalAutGroupoid C` (a monoidal natural
transformation between monoidal autoequivalences) is invertible. Would fail if the core were
dropped.
Catalogue: rt-def-group-tensor-autoequivalences-fusion-category. -/
theorem monoidalAutGroupoid_isIso {C : Type} [Category C] [MonoidalCategory C]
    {X Y : MonoidalAutGroupoid C} (f : X ⟶ Y) : IsIso f :=
  inferInstance

end TensorAut

section Conjugation

/-- Conjugation by the transposition `(0 1)` of `Perm (Fin 3)` is conjugation by that object.
Catalogue: rt-con-conjugation-autoequivalence-c-n-homomorphism-con. -/
theorem conj_swap_conjugationIso :
    Nonempty ((Discrete.monoidalFunctor (MulAut.conj (Equiv.swap (0 : Fin 3) 1)).toMonoidHom
      ).ConjugationIso (Discrete.mk (Equiv.swap (0 : Fin 3) 1))) :=
  ⟨conjIso _⟩

/-- The identity is not conjugation by the non-central transposition `(0 1)` of `Perm (Fin 3)`.
Catalogue: rt-con-conjugation-autoequivalence-c-n-homomorphism-con. -/
theorem isEmpty_conjugationIso_id_swap :
    IsEmpty ((𝟭 (Discrete (Equiv.Perm (Fin 3)))).ConjugationIso
      (Discrete.mk (Equiv.swap (0 : Fin 3) 1))) := by
  refine ⟨fun c => ?_⟩
  have h := Discrete.eq_of_hom (c.iso.hom.app (Discrete.mk (Equiv.swap 1 2)))
  change (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) =
    Equiv.swap 1 2 * Equiv.swap 0 1 at h
  revert h
  decide

/-- Conjugation needs an invertible object: in the commutative `Discrete (Multiplicative ℕ)` the
identity is not ⸢conjugation⸣ by the non-invertible object `ofAdd 1`, though `V ⊗ X = X ⊗ V`.
Catalogue: rt-con-conjugation-autoequivalence-c-n-homomorphism-con. -/
theorem isEmpty_conjugationIso_noninvertible :
    IsEmpty ((𝟭 (Discrete (Multiplicative ℕ))).ConjugationIso
      (Discrete.mk (Multiplicative.ofAdd 1))) := by
  refine ⟨fun c => ?_⟩
  obtain ⟨W, ⟨e⟩, -⟩ := c.exists_inverse
  have h : Multiplicative.ofAdd 1 * W.as = 1 := Discrete.eq_of_hom e.hom
  have h' := congrArg Multiplicative.toAdd h
  simp at h'

/-- In the non-thin `ModuleCat ℚ`, `𝟭` is conjugation by `𝟙` in exactly one way: the unit law pins
`u_𝟙`, and naturality against `ℚ ⟶ M` pins every `u_M`. Plain natural isomorphisms
`𝟙 ⊗ - ≅ - ⊗ 𝟙` form a copy of `ℚˣ`, so this fails if the coherence laws are dropped.
Catalogue: rt-con-conjugation-autoequivalence-c-n-homomorphism-con. -/
theorem conjugationIso_moduleCat_unit_subsingleton :
    Subsingleton ((𝟭 (ModuleCat.{0} ℚ)).ConjugationIso (𝟙_ (ModuleCat.{0} ℚ))) := by
  have step : ∀ (c : (𝟭 (ModuleCat.{0} ℚ)).ConjugationIso (𝟙_ (ModuleCat.{0} ℚ)))
      (M : ModuleCat.{0} ℚ) (f : 𝟙_ (ModuleCat.{0} ℚ) ⟶ M),
      f ≫ (λ_ M).inv ≫ c.iso.hom.app M ≫ (ρ_ M).hom =
        (λ_ _).inv ≫ c.iso.hom.app (𝟙_ _) ≫ (ρ_ _).hom ≫ f := by
    intro c M f
    have na : _ ◁ f ≫ c.iso.hom.app M = c.iso.hom.app _ ≫ f ▷ _ := c.iso.hom.naturality f
    rw [leftUnitor_inv_naturality_assoc, reassoc_of% na, rightUnitor_naturality]
    rfl
  refine ⟨fun a b => ?_⟩
  have hu : a.iso.hom.app (𝟙_ _) = b.iso.hom.app (𝟙_ _) := a.iso_hom_unit.trans b.iso_hom_unit.symm
  have key : ∀ M, a.iso.hom.app M = b.iso.hom.app M := by
    intro M
    rw [← cancel_epi (λ_ M).inv, ← cancel_mono (ρ_ M).hom, Category.assoc, Category.assoc]
    ext m
    let f : 𝟙_ (ModuleCat.{0} ℚ) ⟶ M := ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ M m)
    have e : f.hom 1 = m := LinearMap.toSpanSingleton_apply_one (R := ℚ) (M := M) m
    have h : f ≫ (λ_ M).inv ≫ a.iso.hom.app M ≫ (ρ_ M).hom =
        f ≫ (λ_ M).inv ≫ b.iso.hom.app M ≫ (ρ_ M).hom := by
      rw [step a, step b, hu]
    rw [← e]
    exact congrArg (fun g => g.hom (1 : ℚ)) h
  have hiso : a.iso = b.iso := Iso.ext (NatTrans.ext (funext key))
  cases a
  cases b
  congr

end Conjugation

section Outer

/-- Conjugation by `(0 1)` is a nontrivial element of `Aut⊗(Discrete (Perm (Fin 3)))`.
Catalogue: rt-def-group-outer-autoequivalences-fusion-category. -/
theorem autOf_conj_swap_ne_one : autOf (MulAut.conj (Equiv.swap (0 : Fin 3) 1)) ≠ 1 := by
  intro h
  have h' := congrArg Units.val h
  rw [Units.val_one, Skeleton.one_eq] at h'
  have h'' := congrArg Discrete.as (obj_eq_of_toSkeleton_eq h' (Discrete.mk (Equiv.swap 1 2)))
  change Equiv.swap 0 1 * Equiv.swap 1 2 * (Equiv.swap 0 1)⁻¹ =
    (Equiv.swap 1 2 : Equiv.Perm (Fin 3)) at h''
  revert h''
  decide

/-- ... but it is trivial in `Out`: `ξ` kills conjugation by an invertible object.
Catalogue: rt-def-group-outer-autoequivalences-fusion-category. -/
theorem toOuter_autOf_conj_swap :
    TensorAut.toOuter _ (autOf (MulAut.conj (Equiv.swap (0 : Fin 3) 1))) = 1 := by
  rw [TensorAut.toOuter, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  exact Subgroup.subset_normalClosure ⟨strongOf _, Discrete.mk (Equiv.swap 0 1), rfl, ⟨conjIso _⟩⟩

/-- For the abelian group `ℤ/3`, inversion survives in `Out(Discrete (ℤ/3))`: every inner class is
trivial there, so `ξ(inv) ≠ 1`.
Catalogue: rt-con-truncation-homomorphism-eq-out. -/
theorem toOuter_autOf_inv_ne_one :
    TensorAut.toOuter _ (autOf (MulEquiv.inv (Multiplicative (ZMod 3)))) ≠ 1 := by
  rw [TensorAut.toOuter, QuotientGroup.mk'_apply, Ne, QuotientGroup.eq_one_iff]
  intro hx
  have hle : Subgroup.normalClosure (innerTensorAut (Discrete (Multiplicative (ZMod 3)))) ≤ ⊥ := by
    refine Subgroup.normalClosure_le_normal ?_
    rintro y ⟨F, V, hF, ⟨c⟩⟩
    rw [SetLike.mem_coe, Subgroup.mem_bot]
    refine Units.ext ?_
    rw [← hF, Units.val_one, Skeleton.one_eq]
    refine toSkeleton_eq_of_obj fun X => Discrete.ext ?_
    have h := Discrete.eq_of_hom (c.iso.hom.app X)
    change V.as * X.as = (F.obj.toFunctor.obj X).as * V.as at h
    change (F.obj.toFunctor.obj X).as = X.as
    exact mul_right_cancel (h.symm.trans (mul_comm _ _))
  exact autOf_inv_ne_one (Subgroup.mem_bot.1 (hle hx))

end Outer

section Modules

/-- Twisting the regular action of `Discrete ℤ` by inversion: `1 ⊗_t 0 = -1`.
Catalogue: rt-con-twisted-module-category-tensor-autoequivalence. -/
theorem twist_inv_actionObj :
    (MonoidalLeftAction.twist (Discrete (Multiplicative ℤ)) (Discrete (Multiplicative ℤ))
      (Discrete.monoidalFunctor (MulEquiv.inv (Multiplicative ℤ)).toMonoidHom)).actionObj
      (Discrete.mk (Multiplicative.ofAdd 1)) (Discrete.mk (Multiplicative.ofAdd 0)) =
      Discrete.mk (Multiplicative.ofAdd (-1)) :=
  rfl

/-- Twisting by the trivial endomorphism gives the trivial action `c ⊗_t m = m`.
Catalogue: rt-con-twisted-module-category-tensor-autoequivalence. -/
theorem twist_one_actionObj (c m : Discrete (Multiplicative ℤ)) :
    (MonoidalLeftAction.twist (Discrete (Multiplicative ℤ)) (Discrete (Multiplicative ℤ))
      (Discrete.monoidalFunctor (1 : Multiplicative ℤ →* Multiplicative ℤ))).actionObj c m = m :=
  Discrete.ext (one_mul m.as)

open Functor.LaxLeftLinear in
/-- `ν^t = ν`: a natural transformation compatible with the lineators of `F` and `G` is
compatible with those of `F^t` and `G^t` (`Functor.LeftLinear.twist`), with the same components.
Catalogue: rt-con-twisted-module-category-tensor-autoequivalence. -/
theorem leftLinear_twist_natTrans {C : Type} [Category C] [MonoidalCategory C]
    {M N : Type} [Category M] [Category N] [MonoidalLeftAction C M] [MonoidalLeftAction C N]
    (t : C ⥤ C) [t.Monoidal] (F G : M ⥤ N) [F.LeftLinear C] [G.LeftLinear C] (ν : F ⟶ G)
    (hν : ∀ (c : C) (m : M), c ⊴ₗ ν.app m ≫ μₗ G c m = μₗ F c m ≫ ν.app (c ⊙ₗ m)) :
    letI := Functor.LeftLinear.twist t F
    letI := Functor.LeftLinear.twist t G
    letI := MonoidalLeftAction.twist C M t
    letI := MonoidalLeftAction.twist C N t
    ∀ (c : C) (m : M), c ⊴ₗ ν.app m ≫ μₗ G c m = μₗ F c m ≫ ν.app (c ⊙ₗ m) :=
  fun c m => hν (t.obj c) m

/-- `(F ⋙ G)^t = F^t ⋙ G^t`: the lineator of `Functor.LeftLinear.twist t (F ⋙ G)` is that of
`Functor.LeftLinear.comp F G` built from the twisted structures `F^t` and `G^t` (the source's
compatibility of twisting with composites).
Catalogue: rt-con-twisted-module-category-tensor-autoequivalence. -/
theorem leftLinear_twist_comp_μₗ {C : Type} [Category C] [MonoidalCategory C]
    {M N P : Type} [Category M] [Category N] [Category P] [MonoidalLeftAction C M]
    [MonoidalLeftAction C N] [MonoidalLeftAction C P] (t : C ⥤ C) [t.Monoidal] (F : M ⥤ N)
    (G : N ⥤ P) [F.LeftLinear C] [G.LeftLinear C] (c : C) (m : M) :
    letI L := Functor.LeftLinear.twist t (F ⋙ G)
    letI := Functor.LeftLinear.twist t F
    letI := Functor.LeftLinear.twist t G
    letI := MonoidalLeftAction.twist C M t
    letI := MonoidalLeftAction.twist C N t
    letI := MonoidalLeftAction.twist C P t
    Functor.LaxLeftLinear.μₗ (F := F ⋙ G) (self := L.toLaxLeftLinear) c m =
      Functor.LaxLeftLinear.μₗ (F := F ⋙ G)
        (self := (Functor.LeftLinear.comp F G).toLaxLeftLinear) c m :=
  rfl

/-- `(𝟭 M)^t = 𝟭 (M^t)`: the twist of the identity functor has identity lineator. That is, the
lineator `μₗ` of the twisted identity functor is `𝟙 _`, which holds by `rfl` (the source's
statement on identities).
Catalogue: rt-con-twisted-module-category-tensor-autoequivalence. -/
theorem leftLinear_twist_id_μₗ {C : Type} [Category C] [MonoidalCategory C]
    {M : Type} [Category M] [MonoidalLeftAction C M] (t : C ⥤ C) [t.Monoidal] (c : C) (m : M) :
    letI L := Functor.LeftLinear.twist t (𝟭 M)
    letI := MonoidalLeftAction.twist C M t
    Functor.LaxLeftLinear.μₗ (F := 𝟭 M) (self := L.toLaxLeftLinear) c m = 𝟙 _ :=
  rfl

/-- The regular bimodule is quasi-trivial.
Catalogue: rt-def-quasi-trivial-invertible-bimodule-category. -/
theorem isQuasiTrivial_regular :
    BimoduleAction.IsQuasiTrivial (Discrete (Multiplicative (ZMod 2)))
      (Discrete (Multiplicative (ZMod 2))) :=
  ⟨Equivalence.refl, ⟨idLeftLinear⟩⟩

/-- `ℤ/2` acting trivially on the left and regularly on the right is equivalent to `Discrete (ℤ/2)`
as a category, but not as a left module category: not quasi-trivial.
Catalogue: rt-def-quasi-trivial-invertible-bimodule-category. -/
theorem not_isQuasiTrivial_trivialLeft :
    ¬ BimoduleAction.IsQuasiTrivial (Discrete (Multiplicative (ZMod 2)))
      (TrivialLeft (Multiplicative (ZMod 2))) := by
  rintro ⟨e, ⟨L⟩⟩
  have h1 := Discrete.eq_of_hom (Functor.LaxLeftLinear.μₗ e.functor
    (Discrete.mk (Multiplicative.ofAdd (1 : ZMod 2))) (Discrete.mk (1 : Multiplicative (ZMod 2))))
  change (1 : Multiplicative (ZMod 2)) * Discrete.as (e.functor.obj (Discrete.mk 1)) =
    Discrete.as (e.functor.obj (Discrete.mk (Multiplicative.ofAdd (1 : ZMod 2) * 1))) at h1
  rw [one_mul, mul_one] at h1
  have h3 := Discrete.eq_of_hom ((e.unitIso.app (Discrete.mk 1)).hom ≫
    e.inverse.map (Discrete.eqToHom h1) ≫ (e.unitIso.app _).inv)
  exact absurd h3 (by decide)

namespace AutoequivalenceSanity

open Functor.LaxLeftLinear Functor.OplaxLeftLinear

section Regular

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- `R : C ⥤ Fun_C(C, C)` of the regular bimodule is faithful. -/
theorem rightMulRegular_faithful : (BimoduleAction.rightMul C C C).Faithful where
  map_injective {X Y} f g h := by
    have h1 : 𝟙_ C ◁ f = 𝟙_ C ◁ g := congrArg (fun τ => τ.1.app (𝟙_ C)) h
    apply (cancel_epi (λ_ X).hom).1
    rw [← leftUnitor_naturality, h1, leftUnitor_naturality]

/-- A family `t m : m ⊗ X ⟶ m ⊗ Y` natural along `ρ` and compatible with the associator
is `m ◁ f` for `f = t 𝟙` (up to `λ`). -/
theorem eq_whiskerLeft_of_compat {X Y : C} (t : ∀ m : C, m ⊗ X ⟶ m ⊗ Y)
    (h1 : ∀ m, (ρ_ m).hom ▷ X ≫ t m = t (m ⊗ 𝟙_ C) ≫ (ρ_ m).hom ▷ Y)
    (h2 : ∀ m, m ◁ t (𝟙_ C) ≫ (α_ m (𝟙_ C) Y).inv = (α_ m (𝟙_ C) X).inv ≫ t (m ⊗ 𝟙_ C))
    (m : C) : m ◁ ((λ_ X).inv ≫ t (𝟙_ C) ≫ (λ_ Y).hom) = t m := by
  rw [← cancel_epi ((ρ_ m).hom ▷ X), h1, ← cancel_epi (α_ m (𝟙_ C) X).inv,
    ← reassoc_of% (h2 m)]
  monoidal

/-- `R : C ⥤ Fun_C(C, C)` of the regular bimodule is full. -/
theorem rightMulRegular_full : (BimoduleAction.rightMul C C C).Full where
  map_surjective {X Y} τ := by
    refine ⟨(λ_ X).inv ≫ τ.1.app (𝟙_ C) ≫ (λ_ Y).hom, LeftModuleEndofunctor.hom_ext ?_⟩
    ext m
    exact CategoryTheory.AutoequivalenceSanity.eq_whiskerLeft_of_compat (fun m => τ.1.app m)
      (fun m => τ.1.naturality (ρ_ m).hom) (fun m => τ.2 m (𝟙_ C)) m

/-- Every left `C`-module endofunctor `F` of `C` is `- ⊗ F(𝟙)`. -/
noncomputable def rightMulRegularIso (F : LeftModuleEndofunctor C C) :
    (BimoduleAction.rightMul C C C).obj (F.toFunctor.obj (𝟙_ C)) ≅ F :=
  LeftModuleEndofunctor.isoMk
    (NatIso.ofComponents
      (fun m => Functor.LeftLinear.μₗIso F.toFunctor m (𝟙_ C) ≪≫ F.toFunctor.mapIso (ρ_ m))
      (fun {m m'} g => by
        have hN := μₗ_naturality_left F.toFunctor g (𝟙_ C)
        change g ▷ F.toFunctor.obj (𝟙_ C) ≫ μₗ F.toFunctor m' (𝟙_ C) ≫
          F.toFunctor.map (ρ_ m').hom =
          (μₗ F.toFunctor m (𝟙_ C) ≫ F.toFunctor.map (ρ_ m).hom) ≫ F.toFunctor.map g
        have hL : F.toFunctor.map (g ▷ 𝟙_ C) ≫ F.toFunctor.map (ρ_ m').hom =
            F.toFunctor.map (ρ_ m).hom ≫ F.toFunctor.map g := by
          rw [← F.toFunctor.map_comp, ← F.toFunctor.map_comp, rightUnitor_naturality]
        exact ((reassoc_of% hN) _).trans ((congrArg _ hL).trans (Category.assoc _ _ _).symm)))
    (fun c m => by
      have hA := μₗ_associativity F.toFunctor c m (𝟙_ C)
      have hN := μₗ_naturality_right F.toFunctor c (ρ_ m).hom
      change c ◁ (μₗ F.toFunctor m (𝟙_ C) ≫ F.toFunctor.map (ρ_ m).hom) ≫
          μₗ F.toFunctor c m = (α_ c m (F.toFunctor.obj (𝟙_ C))).inv ≫
          μₗ F.toFunctor (c ⊗ m) (𝟙_ C) ≫ F.toFunctor.map (ρ_ (c ⊗ m)).hom
      have hR : (α_ c m (F.toFunctor.obj (𝟙_ C))).inv ≫
          μₗ F.toFunctor (c ⊗ m) (𝟙_ C) ≫ F.toFunctor.map (ρ_ (c ⊗ m)).hom =
          c ◁ μₗ F.toFunctor m (𝟙_ C) ≫ μₗ F.toFunctor c (m ⊗ 𝟙_ C) ≫
            F.toFunctor.map (c ◁ (ρ_ m).hom) := by
        have e : (ρ_ (c ⊗ m)).hom = (α_ c m (𝟙_ C)).hom ≫ c ◁ (ρ_ m).hom := by monoidal
        rw [e, F.toFunctor.map_comp]
        change _ ≫ μₗ F.toFunctor (c ⊗ m) (𝟙_ C) ≫ F.toFunctor.map (αₗ c m (𝟙_ C)).hom ≫ _ = _
        rw [reassoc_of% hA]
        exact Iso.inv_hom_id_assoc (α_ c m (F.toFunctor.obj (𝟙_ C))) _
      rw [hR, MonoidalCategory.whiskerLeft_comp, Category.assoc]
      exact congrArg _ hN)

/-- `R : C ⥤ Fun_C(C, C)` of the regular bimodule is an equivalence. -/
theorem rightMulRegular_isEquivalence : (BimoduleAction.rightMul C C C).IsEquivalence where
  faithful := CategoryTheory.AutoequivalenceSanity.rightMulRegular_faithful
  full := CategoryTheory.AutoequivalenceSanity.rightMulRegular_full
  essSurj := ⟨fun F => ⟨_, ⟨CategoryTheory.AutoequivalenceSanity.rightMulRegularIso F⟩⟩⟩

end Regular

section TrivialRight

variable (G : Type) [Group G]

/-- `G` acting by multiplication on the left and trivially on the right, `m ⊙ᵣ d = m`
(the right action through `G → 1 → G`). -/
def TrivialRight : Type := Discrete G

instance : Category (TrivialRight G) := inferInstanceAs (Category (Discrete G))

instance (a b : TrivialRight G) : Subsingleton (a ⟶ b) :=
  inferInstanceAs (Subsingleton ((show Discrete G from a) ⟶ (show Discrete G from b)))

instance : MonoidalLeftAction (Discrete G) (TrivialRight G) :=
  inferInstanceAs (MonoidalLeftAction (Discrete G) (Discrete G))

instance : MonoidalRightAction (Discrete G) (TrivialRight G) where
  actionObj m _ := m
  actionHomRight m _ _ _ := 𝟙 m
  actionHomLeft f _ := f
  actionAssocIso _ _ _ := Iso.refl _
  actionUnitIso _ := Iso.refl _
  actionHom_def := by intros; exact Subsingleton.elim _ _
  actionHomRight_id := by intros; exact Subsingleton.elim _ _
  id_actionHomLeft := by intros; exact Subsingleton.elim _ _
  actionHom_comp := by intros; exact Subsingleton.elim _ _
  actionAssocIso_hom_naturality := by intros; exact Subsingleton.elim _ _
  actionUnitIso_hom_naturality := by intros; exact Subsingleton.elim _ _
  actionHomRight_whiskerRight := by intros; exact Subsingleton.elim _ _
  whiskerRight_actionHomLeft := by intros; exact Subsingleton.elim _ _
  actionHom_associator := by intros; exact Subsingleton.elim _ _
  actionHom_leftUnitor := by intros; exact Subsingleton.elim _ _
  actionHom_rightUnitor := by intros; exact Subsingleton.elim _ _

instance : BimoduleAction (Discrete G) (Discrete G) (TrivialRight G) where
  middleAssoc _ _ _ := Iso.refl _
  middleAssoc_naturality_left := by intros; exact Subsingleton.elim _ _
  middleAssoc_naturality_mid := by intros; exact Subsingleton.elim _ _
  middleAssoc_naturality_right := by intros; exact Subsingleton.elim _ _
  pentagon_left := by intros; exact Subsingleton.elim _ _
  pentagon_right := by intros; exact Subsingleton.elim _ _
  triangle_left := by intros; exact Subsingleton.elim _ _
  triangle_right := by intros; exact Subsingleton.elim _ _

/-- The identity `Discrete G ≌ TrivialRight G`. -/
def trivialRightEquiv : Discrete G ≌ TrivialRight G := Equivalence.refl

/-- The identity `Discrete G ≌ TrivialRight G` is left linear. -/
@[instance_reducible]
def trivialRightLeftLinear :
    (CategoryTheory.AutoequivalenceSanity.trivialRightEquiv G).functor.LeftLinear (Discrete G) where
  μₗ _ _ := 𝟙 _
  δₗ _ _ := 𝟙 _
  μₗ_naturality_left := by intros; exact Subsingleton.elim _ _
  μₗ_naturality_right := by intros; exact Subsingleton.elim _ _
  μₗ_associativity := by intros; exact Subsingleton.elim _ _
  μₗ_unitality := by intros; exact Subsingleton.elim _ _
  δₗ_naturality_left := by intros; exact Subsingleton.elim _ _
  δₗ_naturality_right := by intros; exact Subsingleton.elim _ _
  δₗ_associativity := by intros; exact Subsingleton.elim _ _
  δₗ_unitality_inv := by intros; exact Subsingleton.elim _ _
  μₗ_comp_δₗ := by intros; exact Subsingleton.elim _ _
  δₗ_comp_μₗ := by intros; exact Subsingleton.elim _ _

/-- On `TrivialRight G`, `R : C ⥤ Fun_C(M, M)` is not full when `G` is nontrivial:
`R a` and `R b` are both `𝟭` with identity lineators, while `Discrete G` has no `a ⟶ b`. -/
theorem trivialRight_not_full {a b : G} (hab : a ≠ b) :
    ¬ (BimoduleAction.rightMul (Discrete G) (Discrete G) (TrivialRight G)).Full := by
  intro hF
  let τ : (BimoduleAction.rightMul (Discrete G) (Discrete G) (TrivialRight G)).obj ⟨a⟩ ⟶
      (BimoduleAction.rightMul (Discrete G) (Discrete G) (TrivialRight G)).obj ⟨b⟩ :=
    ⟨{ app := fun m => (𝟙 m : m ⟶ m)
       naturality := by intros; exact Subsingleton.elim _ _ },
      fun _ _ => Subsingleton.elim _ _⟩
  exact hab (Discrete.eq_of_hom
    ((BimoduleAction.rightMul (Discrete G) (Discrete G) (TrivialRight G)).preimage τ))

end TrivialRight

end AutoequivalenceSanity

/-- The regular bimodule of any monoidal `C` is quasi-trivial invertible: `R : C ⥤ Fun_C(C, C)`
is an equivalence, every left `C`-module endofunctor `F` being `- ⊗ F(𝟙)`.
Catalogue: rt-def-quasi-trivial-invertible-bimodule-category. -/
theorem isQuasiTrivialInvertible_regular (C : Type*) [Category C] [MonoidalCategory C] :
    BimoduleAction.IsQuasiTrivialInvertible C C :=
  ⟨⟨Equivalence.refl, ⟨(inferInstance : (𝟭 C).LeftLinear C)⟩⟩,
    CategoryTheory.AutoequivalenceSanity.rightMulRegular_isEquivalence⟩

/-- There is a `(ℤ/2, ℤ/2)`-bimodule category that is equivalent to `Discrete (ℤ/2)` as a left
module category and is not quasi-trivial invertible: `ℤ/2` acting by multiplication on the left
and trivially on the right, where `R : C ⥤ Fun_C(M, M)` is not full (`R 1 = R g = 𝟭`).
Catalogue: rt-def-quasi-trivial-invertible-bimodule-category. -/
theorem exists_quasiTrivial_not_invertible :
    ∃ (M : Type) (_ : Category.{0} M)
      (_ : MonoidalLeftAction (Discrete (Multiplicative (ZMod 2))) M)
      (_ : MonoidalRightAction (Discrete (Multiplicative (ZMod 2))) M)
      (_ : BimoduleAction (Discrete (Multiplicative (ZMod 2))) (Discrete (Multiplicative (ZMod 2)))
        M),
      BimoduleAction.IsQuasiTrivial (Discrete (Multiplicative (ZMod 2))) M ∧
        ¬ BimoduleAction.IsQuasiTrivialInvertible (Discrete (Multiplicative (ZMod 2))) M :=
  ⟨CategoryTheory.AutoequivalenceSanity.TrivialRight (Multiplicative (ZMod 2)), inferInstance,
    inferInstance, inferInstance, inferInstance,
    ⟨CategoryTheory.AutoequivalenceSanity.trivialRightEquiv _,
      ⟨CategoryTheory.AutoequivalenceSanity.trivialRightLeftLinear _⟩⟩,
    fun h => CategoryTheory.AutoequivalenceSanity.trivialRight_not_full (Multiplicative (ZMod 2))
      (a := 1) (b := Multiplicative.ofAdd 1) (by decide) h.2.full⟩

/-- A bimodule endofunctor `F` of the regular bimodule `Discrete G` (`BimoduleAction.regular`) has
`F(1)` central: the lineators give `c · F 1 = F c = F 1 · c`. Would fail if a lineator were
dropped: `m ↦ (0 1) · m` on `Perm (Fin 3)` is right linear only.
Catalogue: rt-not-z-g-group-d-bimodule-autoequivalences-grading-component. -/
theorem bimoduleEndofunctor_central {G : Type} [Group G]
    (F : BimoduleEndofunctor (Discrete G) (Discrete G)) (c : G) :
    c * (F.toFunctor.obj (Discrete.mk 1)).as = (F.toFunctor.obj (Discrete.mk 1)).as * c := by
  have h1 := Discrete.eq_of_hom
    (Functor.LaxLeftLinear.μₗ F.toFunctor (Discrete.mk c) (Discrete.mk 1))
  have h2 := Discrete.eq_of_hom
    (Functor.LaxRightLinear.μᵣ F.toFunctor (Discrete.mk 1) (Discrete.mk c))
  change c * _ = (F.toFunctor.obj (Discrete.mk (c * 1))).as at h1
  change _ * c = (F.toFunctor.obj (Discrete.mk (1 * c))).as at h2
  rw [mul_one] at h1
  rw [one_mul] at h2
  rw [h1, h2]

/-- A bimodule autoequivalence `F` of the regular bimodule `Discrete G` has `F(1)` central.
Catalogue: rt-not-z-g-group-d-bimodule-autoequivalences-grading-component. -/
theorem bimoduleAutoequivalence_central {G : Type} [Group G]
    (e : BimoduleAutoequivalence (Discrete G) (Discrete G)) (c : G) :
    c * (e.toEquivalence.functor.obj (Discrete.mk 1)).as =
      (e.toEquivalence.functor.obj (Discrete.mk 1)).as * c := by
  have h1 := Discrete.eq_of_hom
    (Functor.LaxLeftLinear.μₗ e.toEquivalence.functor (Discrete.mk c) (Discrete.mk 1))
  have h2 := Discrete.eq_of_hom
    (Functor.LaxRightLinear.μᵣ e.toEquivalence.functor (Discrete.mk 1) (Discrete.mk c))
  change c * _ = (e.toEquivalence.functor.obj (Discrete.mk (c * 1))).as at h1
  change _ * c = (e.toEquivalence.functor.obj (Discrete.mk (1 * c))).as at h2
  rw [mul_one] at h1
  rw [one_mul] at h2
  rw [h1, h2]

/-- No bimodule autoequivalence of the regular `Perm (Fin 3)`-bimodule sends `1` to `(0 1)`.
Catalogue: rt-not-z-g-group-d-bimodule-autoequivalences-grading-component. -/
theorem bimoduleAutoequivalence_perm_ne_swap
    (e : BimoduleAutoequivalence (Discrete (Equiv.Perm (Fin 3))) (Discrete (Equiv.Perm (Fin 3)))) :
    (e.toEquivalence.functor.obj (Discrete.mk 1)).as ≠ Equiv.swap 0 1 := by
  intro h
  have := bimoduleAutoequivalence_central e (Equiv.swap 1 2)
  rw [h] at this
  revert this
  decide

/-- `Z_g` is not collapsed: over `ℤ/2` the identity and multiplication by the generator are
distinct classes of bimodule autoequivalences of the regular bimodule (they differ at `1`).
Catalogue: rt-not-z-g-group-d-bimodule-autoequivalences-grading-component. -/
theorem bimoduleAut_one_ne_generator :
    bimoduleAutOf (1 : Multiplicative (ZMod 2)) ≠ bimoduleAutOf (Multiplicative.ofAdd 1) := by
  intro h
  obtain ⟨e⟩ := toSkeleton_eq_toSkeleton_iff.1 (congrArg Units.val h)
  have h' := Discrete.eq_of_hom (e.hom.1.app (Discrete.mk 1))
  change (1 : Multiplicative (ZMod 2)) * 1 = Multiplicative.ofAdd 1 * 1 at h'
  exact absurd h' (by decide)

end Modules

section LinearModel

open Functor.LaxMonoidal

/-- The `k`-linear category of the simple objects of `Vec_G`: objects the elements of `G`,
`End(g) = k`, and `Hom(g, h) = 0` for `g ≠ h`; tensor product the product of `G`. -/
@[ext]
structure LinDisc (k : Type) (G : Type) where
  /-- The underlying group element. -/
  as : G

namespace LinDisc

variable {k : Type} [Field k] {G : Type}

/-- The hom-space `Hom(X, Y) ⊆ k`, zero unless `X = Y`. -/
def homSub (X Y : LinDisc k G) : Submodule k k where
  carrier := {f | X.as ≠ Y.as → f = 0}
  add_mem' {a b} (ha : X.as ≠ Y.as → a = 0) (hb : X.as ≠ Y.as → b = 0) h := by
    rw [ha h, hb h, add_zero]
  zero_mem' _ := rfl
  smul_mem' c f (hf : X.as ≠ Y.as → f = 0) h := by
    rw [hf h, smul_zero]

instance category : Category (LinDisc k G) where
  Hom X Y := homSub X Y
  id X := ⟨1, fun h => absurd rfl h⟩
  comp {X Y Z} f g := ⟨f.1 * g.1, fun h => by
    by_cases hXY : X.as = Y.as
    · rw [g.2 (fun e => h (hXY.trans e)), mul_zero]
    · rw [f.2 hXY, zero_mul]⟩
  id_comp f := Subtype.ext (one_mul _)
  comp_id f := Subtype.ext (mul_one _)
  assoc f g h := Subtype.ext (mul_assoc _ _ _)

variable {X Y Z : LinDisc k G}

/-- Morphisms of `LinDisc k G` are determined by their scalar. -/
theorem hom_ext {f g : X ⟶ Y} (h : f.1 = g.1) : f = g := Subtype.ext h

/-- Composition multiplies scalars. -/
@[simp] theorem comp_val (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).1 = f.1 * g.1 := rfl

/-- The identity is the scalar `1`. -/
@[simp] theorem id_val (X : LinDisc k G) : (𝟙 X : X ⟶ X).1 = 1 := rfl

/-- A morphism between different objects is zero. -/
theorem eq_zero (f : X ⟶ Y) (h : X.as ≠ Y.as) : f.1 = 0 := f.2 h

/-- The scalar `c` as a morphism between objects with the same underlying element. -/
def homOfEq (h : X.as = Y.as) (c : k) : X ⟶ Y := ⟨c, fun h' => absurd h h'⟩

/-- The scalar of `homOfEq`. -/
@[simp] theorem homOfEq_val (h : X.as = Y.as) (c : k) : (homOfEq h c).1 = c := rfl

/-- The isomorphism between objects with the same underlying element. -/
def isoOfEq (h : X.as = Y.as) : X ≅ Y where
  hom := homOfEq h 1
  inv := homOfEq h.symm 1
  hom_inv_id := hom_ext (mul_one 1)
  inv_hom_id := hom_ext (mul_one 1)

/-- The scalar of `isoOfEq`. -/
@[simp] theorem isoOfEq_hom_val (h : X.as = Y.as) : (isoOfEq (k := k) h).hom.1 = 1 := rfl

/-- The scalar of the inverse of `isoOfEq`. -/
@[simp] theorem isoOfEq_inv_val (h : X.as = Y.as) : (isoOfEq (k := k) h).inv.1 = 1 := rfl

instance isIso_homOfEq (h : X.as = Y.as) : IsIso (homOfEq h (1 : k)) := (isoOfEq h).isIso_hom

/-- Isomorphic objects have the same underlying element. -/
theorem as_eq_of_iso (e : X ≅ Y) : X.as = Y.as := by
  by_contra h
  have := congrArg Subtype.val e.hom_inv_id
  rw [comp_val, eq_zero e.hom h, zero_mul, id_val] at this
  exact zero_ne_one this

instance preadditive : Preadditive (LinDisc k G) where
  homGroup X Y := inferInstanceAs (AddCommGroup (homSub X Y))
  add_comp _ _ _ f f' g := hom_ext (add_mul f.1 f'.1 g.1)
  comp_add _ _ _ f g g' := hom_ext (mul_add f.1 g.1 g'.1)

instance linear : Linear k (LinDisc k G) where
  homModule X Y := inferInstanceAs (Module k (homSub X Y))
  smul_comp _ _ _ r f g := hom_ext (mul_assoc r f.1 g.1)
  comp_smul _ _ _ f r g := hom_ext (mul_left_comm f.1 r g.1)

variable [Group G]

instance monoidalCategoryStruct : MonoidalCategoryStruct (LinDisc k G) where
  tensorObj X Y := ⟨X.as * Y.as⟩
  whiskerLeft X _ _ f := ⟨f.1, fun h => f.2 fun e => h (congrArg (X.as * ·) e)⟩
  whiskerRight f Y := ⟨f.1, fun h => f.2 fun e => h (congrArg (· * Y.as) e)⟩
  tensorHom {X₁ Y₁ X₂ Y₂} f g := ⟨f.1 * g.1, fun h => by
    by_cases h₁ : X₁.as = Y₁.as
    · rw [g.2 (fun e => h (by change X₁.as * X₂.as = Y₁.as * Y₂.as; rw [h₁, e])), mul_zero]
    · rw [f.2 h₁, zero_mul]⟩
  tensorUnit := ⟨1⟩
  associator X Y Z := isoOfEq (mul_assoc X.as Y.as Z.as)
  leftUnitor X := isoOfEq (one_mul X.as)
  rightUnitor X := isoOfEq (mul_one X.as)

/-- The tensor product of morphisms multiplies scalars. -/
@[simp] theorem tensorHom_val {X₁ Y₁ X₂ Y₂ : LinDisc k G} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (f ⊗ₘ g).1 = f.1 * g.1 := rfl

/-- Left whiskering keeps the scalar. -/
@[simp] theorem whiskerLeft_val (X : LinDisc k G) (f : Y ⟶ Z) : (X ◁ f).1 = f.1 := rfl

/-- Right whiskering keeps the scalar. -/
@[simp] theorem whiskerRight_val (f : Y ⟶ Z) (X : LinDisc k G) : (f ▷ X).1 = f.1 := rfl

/-- The associator is the scalar `1`. -/
@[simp] theorem associator_hom_val : (α_ X Y Z).hom.1 = 1 := rfl

/-- The inverse associator is the scalar `1`. -/
@[simp] theorem associator_inv_val : (α_ X Y Z).inv.1 = 1 := rfl

/-- The left unitor is the scalar `1`. -/
@[simp] theorem leftUnitor_hom_val : (λ_ X).hom.1 = 1 := rfl

/-- The inverse left unitor is the scalar `1`. -/
@[simp] theorem leftUnitor_inv_val : (λ_ X).inv.1 = 1 := rfl

/-- The right unitor is the scalar `1`. -/
@[simp] theorem rightUnitor_hom_val : (ρ_ X).hom.1 = 1 := rfl

/-- The inverse right unitor is the scalar `1`. -/
@[simp] theorem rightUnitor_inv_val : (ρ_ X).inv.1 = 1 := rfl

instance monoidalCategory : MonoidalCategory (LinDisc k G) where
  tensorHom_def _ _ := hom_ext (by simp)
  id_tensorHom_id _ _ := hom_ext (by simp)
  tensorHom_comp_tensorHom _ _ _ _ := hom_ext (by simp [mul_comm, mul_left_comm])
  whiskerLeft_id _ _ := hom_ext (by simp)
  id_whiskerRight _ _ := hom_ext (by simp)
  associator_naturality _ _ _ := hom_ext (by simp [mul_comm, mul_left_comm])
  leftUnitor_naturality _ := hom_ext (by simp)
  rightUnitor_naturality _ := hom_ext (by simp)
  pentagon _ _ _ _ := hom_ext (by simp)
  triangle _ _ := hom_ext (by simp)

/-- The tensor autoequivalence of `LinDisc k G` given by a group endomorphism `φ`. -/
def mapFunctor (φ : G →* G) : LinDisc k G ⥤ LinDisc k G where
  obj X := ⟨φ X.as⟩
  map f := ⟨f.1, fun h => f.2 fun e => h (congrArg φ e)⟩

/-- `mapFunctor φ` keeps scalars. -/
@[simp] theorem mapFunctor_map_val (φ : G →* G) (f : X ⟶ Y) :
    ((mapFunctor φ).map f).1 = f.1 := rfl

instance (φ : G →* G) : (mapFunctor (k := k) φ).LaxMonoidal where
  ε := homOfEq φ.map_one.symm 1
  μ X Y := homOfEq (φ.map_mul X.as Y.as).symm 1
  μ_natural_left _ _ := hom_ext (by simp [homOfEq])
  μ_natural_right _ _ := hom_ext (by simp [homOfEq])
  associativity _ _ _ := hom_ext (by simp [homOfEq])
  left_unitality _ := hom_ext (by simp [homOfEq])
  right_unitality _ := hom_ext (by simp [homOfEq])

instance (φ : G →* G) : (mapFunctor (k := k) φ).Additive where
  map_add := hom_ext rfl

instance (φ : G →* G) : (mapFunctor (k := k) φ).Linear k where
  map_smul _ _ := hom_ext rfl

end LinDisc

open LinDisc

variable {k : Type} [Field k] {G : Type} [Group G]

/-- The strong `k`-linear monoidal endofunctor of `LinDisc k G` of a group endomorphism. -/
def strongLinOf (φ : G →* G) :
    (LaxMonoidalFunctor.isStrong (LinDisc k G) ⊓
      LaxMonoidalFunctor.isLinear k (LinDisc k G)).FullSubcategory :=
  ⟨LaxMonoidalFunctor.of (mapFunctor φ),
    ⟨⟨isIso_homOfEq _, fun _ _ => isIso_homOfEq _⟩,
      ⟨inferInstanceAs (mapFunctor (k := k) φ).Additive,
        inferInstanceAs ((mapFunctor (k := k) φ).Linear k)⟩⟩⟩

/-- In `LinDisc k G` two monoidal endofunctors with the same objects and the same scalars
on morphisms, `ε` and `μ` have the same class. -/
theorem linDisc_toSkeleton_eq
    {P : ObjectProperty (LaxMonoidalFunctor (LinDisc k G) (LinDisc k G))} [P.IsMonoidal]
    {A B : P.FullSubcategory} (hobj : ∀ X, (A.obj.obj X).as = (B.obj.obj X).as)
    (hmap : ∀ {X Y : LinDisc k G} (f : X ⟶ Y), (A.obj.map f).1 = (B.obj.map f).1)
    (hε : (ε A.obj.toFunctor).1 = (ε B.obj.toFunctor).1)
    (hμ : ∀ X Y, (μ A.obj.toFunctor X Y).1 = (μ B.obj.toFunctor X Y).1) :
    toSkeleton A = toSkeleton B :=
  toSkeleton_eq_toSkeleton_iff.2 ⟨ObjectProperty.isoMk _ (LaxMonoidalFunctor.isoOfComponents
    (fun X => isoOfEq (hobj X)) (fun f => hom_ext (by simp [hmap f]))
    (hom_ext (by simp [hε])) (fun X Y => hom_ext (by simp [hμ X Y])))⟩

/-- In `LinDisc k G` monoidal endofunctors of the same class agree on objects. -/
theorem linDisc_obj_as_eq
    {P : ObjectProperty (LaxMonoidalFunctor (LinDisc k G) (LinDisc k G))} [P.IsMonoidal]
    {A B : P.FullSubcategory} (h : toSkeleton A = toSkeleton B) (X : LinDisc k G) :
    (A.obj.obj X).as = (B.obj.obj X).as :=
  let e := (ObjectProperty.ι P).mapIso (toSkeleton_eq_toSkeleton_iff.1 h).some
  as_eq_of_iso
    { hom := e.hom.hom.app X
      inv := e.inv.hom.app X
      hom_inv_id := by
        rw [← NatTrans.comp_app, ← LaxMonoidalFunctor.comp_hom, e.hom_inv_id]; rfl
      inv_hom_id := by
        rw [← NatTrans.comp_app, ← LaxMonoidalFunctor.comp_hom, e.inv_hom_id]; rfl }

/-- The element of the `k`-linear `Aut⊗(LinDisc k G)` given by an automorphism of `G`. -/
noncomputable def linAutOf (φ : MulAut G) : LinearTensorAut k (LinDisc k G) where
  val := toSkeleton (strongLinOf φ.toMonoidHom)
  inv := toSkeleton (strongLinOf φ.symm.toMonoidHom)
  val_inv := by
    rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq]
    exact linDisc_toSkeleton_eq (fun X => φ.apply_symm_apply X.as) (fun _ => rfl)
      (mul_one _) (fun _ _ => mul_one _)
  inv_val := by
    rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq]
    exact linDisc_toSkeleton_eq (fun X => φ.symm_apply_apply X.as) (fun _ => rfl)
      (mul_one _) (fun _ _ => mul_one _)

/-- The class `[g]` of the invertible object `g` in `(Skeleton (LinDisc k G))ˣ`. -/
noncomputable def linUnitOf (g : G) : (Skeleton (LinDisc k G))ˣ where
  val := toSkeleton (LinDisc.mk g)
  inv := toSkeleton (LinDisc.mk g⁻¹)
  val_inv := by
    rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq]
    exact congrArg toSkeleton (LinDisc.ext (mul_inv_cancel g))
  inv_val := by
    rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq]
    exact congrArg toSkeleton (LinDisc.ext (inv_mul_cancel g))

/-- Conjugation by `g` on `LinDisc k G` is conjugation by the object `g`. -/
def linConjIso (g : G) :
    (mapFunctor (k := k) (MulAut.conj g).toMonoidHom).ConjugationIso (LinDisc.mk g) where
  exists_inverse := ⟨LinDisc.mk g⁻¹, ⟨isoOfEq (mul_inv_cancel g)⟩,
    ⟨isoOfEq (inv_mul_cancel g)⟩⟩
  iso := NatIso.ofComponents (fun X => isoOfEq (inv_mul_cancel_right (g * X.as) g).symm)
    (fun _ => hom_ext (by simp [isoOfEq, homOfEq]))
  iso_hom_tensor _ _ := hom_ext (by simp [isoOfEq, homOfEq]; rfl)
  iso_hom_unit := hom_ext (by simp [isoOfEq, homOfEq]; rfl)

/-- The value of the induced automorphism on an invertible class, computed on any strong
`k`-linear endofunctor `F` in the class `x`. -/
theorem linInducedAut_val (x : LinearTensorAut k (LinDisc k G))
    (F : (LaxMonoidalFunctor.isStrong (LinDisc k G) ⊓
      LaxMonoidalFunctor.isLinear k (LinDisc k G)).FullSubcategory)
    (hF : toSkeleton F = x.val) (u : (Skeleton (LinDisc k G))ˣ) (X : LinDisc k G)
    (hX : toSkeleton X = u.val) :
    (LinearTensorAut.inducedAut k _ x u).val = toSkeleton (F.obj.obj X) := by
  have hR : toSkeleton ((fromSkeleton _).obj (LinearTensorAut.toTensorAut k _ x).val) =
      toSkeleton ((ObjectProperty.ιOfLE inf_le_left).obj F) := by
    rw [toSkeleton_fromSkeleton_obj, ← Functor.mapSkeleton_obj_toSkeleton, hF]
    rfl
  have hY : (fromSkeleton (LinDisc k G)).obj u.val = X := by
    refine LinDisc.ext (as_eq_of_iso ?_)
    rw [← hX]
    exact fromSkeletonToSkeletonIso X
  refine ((congrArg _ (toSkeleton_fromSkeleton_obj u.val).symm).trans
    (Functor.mapSkeleton_obj_toSkeleton _ _)).trans (congrArg toSkeleton (LinDisc.ext ?_))
  rw [linDisc_obj_as_eq hR, hY]
  rfl

/-- The induced automorphism of invertible classes, `k`-linear version: `Φ_φ` sends `[g]` to
`[φ g]`.
Catalogue: rt-con-automorphism-n-induced-tensor-autoequivalence-d. -/
theorem linearInducedAut_linAutOf (φ : MulAut G) (g : G) :
    (LinearTensorAut.inducedAut k _ (linAutOf φ) (linUnitOf g)).val =
      toSkeleton (LinDisc.mk (k := k) (φ g)) :=
  linInducedAut_val _ (strongLinOf φ.toMonoidHom) rfl _ (LinDisc.mk g) rfl

/-- Conjugation by `(0 1)` is a nontrivial element of the `ℚ`-linear `Aut⊗` of
`LinDisc ℚ (Perm (Fin 3))`.
Catalogue: rt-def-group-outer-autoequivalences-fusion-category. -/
theorem linAutOf_conj_swap_ne_one :
    linAutOf (k := ℚ) (MulAut.conj (Equiv.swap (0 : Fin 3) 1)) ≠ 1 := by
  intro h
  have h' := congrArg Units.val h
  rw [Units.val_one, Skeleton.one_eq] at h'
  have h'' := linDisc_obj_as_eq h' (LinDisc.mk (Equiv.swap 1 2))
  change Equiv.swap 0 1 * Equiv.swap 1 2 * (Equiv.swap 0 1)⁻¹ =
    (Equiv.swap 1 2 : Equiv.Perm (Fin 3)) at h''
  revert h''
  decide

/-- ... but it is trivial in the `ℚ`-linear `Out`: `ξ` kills conjugation by an invertible object.
Catalogue: rt-def-group-outer-autoequivalences-fusion-category. -/
theorem linearToOuter_linAutOf_conj_swap :
    LinearTensorAut.toOuter ℚ _ (linAutOf (MulAut.conj (Equiv.swap (0 : Fin 3) 1))) = 1 := by
  rw [LinearTensorAut.toOuter, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  exact Subgroup.subset_normalClosure
    ⟨strongLinOf _, LinDisc.mk (Equiv.swap 0 1), rfl, ⟨linConjIso _⟩⟩

/-- For the abelian group `ℤ/3`, inversion survives in the `ℚ`-linear `Out(LinDisc ℚ (ℤ/3))`: every
inner class induces the identity on invertible classes, inversion does not, so `ξ(inv) ≠ 1`.
Catalogue: rt-con-truncation-homomorphism-eq-out. -/
theorem linearToOuter_linAutOf_inv_ne_one :
    LinearTensorAut.toOuter ℚ _ (linAutOf (MulEquiv.inv (Multiplicative (ZMod 3)))) ≠ 1 := by
  rw [LinearTensorAut.toOuter, QuotientGroup.mk'_apply, Ne, QuotientGroup.eq_one_iff]
  intro hx
  have hle : Subgroup.normalClosure
      (linearInnerTensorAut ℚ (LinDisc ℚ (Multiplicative (ZMod 3)))) ≤
        (LinearTensorAut.inducedAut ℚ _).ker := by
    refine Subgroup.normalClosure_le_normal ?_
    rintro y ⟨F, V, hF, ⟨c⟩⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker]
    refine MulEquiv.ext fun u => Units.ext ?_
    rw [linInducedAut_val y F hF u _ (toSkeleton_fromSkeleton_obj u.val)]
    refine (congrArg toSkeleton (LinDisc.ext ?_)).trans (toSkeleton_fromSkeleton_obj u.val)
    have h := as_eq_of_iso (c.iso.app ((fromSkeleton _).obj u.val))
    change V.as * _ = (F.obj.obj _).as * V.as at h
    exact mul_right_cancel (h.symm.trans (mul_comm _ _))
  have h := congrArg Units.val (DFunLike.congr_fun (hle hx)
    (linUnitOf (Multiplicative.ofAdd 1)))
  rw [linearInducedAut_linAutOf] at h
  have h' := as_eq_of_iso (Quotient.exact h).some
  change (Multiplicative.ofAdd (1 : ZMod 3))⁻¹ = Multiplicative.ofAdd 1 at h'
  exact absurd h' (by decide)

/-- `Φ_φ` is a `ℚ`-linear tensor autoequivalence of `LinDisc ℚ G` for every automorphism `φ` of `G`.
Catalogue: rt-def-group-tensor-autoequivalences-fusion-category. -/
theorem isLinearTensorAutoequivalence_strongLinOf (φ : MulAut G) :
    LaxMonoidalFunctor.isLinearTensorAutoequivalence ℚ (LinDisc ℚ G)
      (strongLinOf (k := ℚ) φ.toMonoidHom).obj :=
  ⟨(strongLinOf (k := ℚ) φ.toMonoidHom).property, (linAutOf (k := ℚ) φ).isUnit⟩

/-- `isLinearTensorAutoequivalence` asks for an invertible class, not only strength and linearity:
the strong `ℚ`-linear functor `g ↦ 1` of `LinDisc ℚ (ℤ/3)` is not a `ℚ`-linear tensor
autoequivalence, since any composite `(g ↦ 1) ∘ Ψ` is constant. Would fail if
`isLinearTensorAutoequivalence := isStrong C ⊓ isLinear k C`.
Catalogue: rt-def-group-tensor-autoequivalences-fusion-category. -/
theorem not_isLinearTensorAutoequivalence_linDisc_trivial :
    ¬ LaxMonoidalFunctor.isLinearTensorAutoequivalence ℚ (LinDisc ℚ (Multiplicative (ZMod 3)))
      (strongLinOf (k := ℚ) (1 : Multiplicative (ZMod 3) →* Multiplicative (ZMod 3))).obj := by
  rintro ⟨h, ⟨u, hu⟩⟩
  have e := u.val_inv
  rw [hu, ← toSkeleton_fromSkeleton_obj u.inv, ← Skeleton.toSkeleton_tensorObj,
    Skeleton.one_eq] at e
  have h' := linDisc_obj_as_eq e (LinDisc.mk (Multiplicative.ofAdd 1))
  change (1 : Multiplicative (ZMod 3)) = Multiplicative.ofAdd 1 at h'
  exact absurd h' (by decide)

/-- `Φ_φ` as an object of the `ℚ`-linear categorical group `Eq(LinDisc ℚ G)`. -/
def linTensorAutObj (φ : MulAut G) : LinearTensorAutGroupoid ℚ (LinDisc ℚ G) :=
  ⟨⟨(strongLinOf (k := ℚ) φ.toMonoidHom).obj, isLinearTensorAutoequivalence_strongLinOf φ⟩⟩

/-- The tensor product of the `ℚ`-linear `Eq(LinDisc ℚ G)` is composition: `Φ_φ ⊗ Φ_ψ` sends `g`
to `φ (ψ g)`.
Catalogue: rt-def-group-tensor-autoequivalences-fusion-category. -/
theorem linearTensorAutGroupoid_tensorObj_obj (φ ψ : MulAut G) (g : G) :
    ((linTensorAutObj φ ⊗ linTensorAutObj ψ).of.obj.obj (LinDisc.mk g)).as = φ (ψ g) :=
  rfl

/-- The `ℚ`-linear `Eq(LinDisc ℚ (ℤ/3))` does not collapse: inversion and the identity are not
isomorphic objects.
Catalogue: rt-def-group-tensor-autoequivalences-fusion-category. -/
theorem isEmpty_linearTensorAutGroupoid_hom_inv_one :
    IsEmpty (linTensorAutObj (MulEquiv.inv (Multiplicative (ZMod 3))) ⟶ linTensorAutObj 1) := by
  refine ⟨fun f => ?_⟩
  have h := linDisc_obj_as_eq (toSkeleton_eq_toSkeleton_iff.2 ⟨f.iso⟩)
    (LinDisc.mk (Multiplicative.ofAdd 1))
  change (Multiplicative.ofAdd (1 : ZMod 3))⁻¹ = Multiplicative.ofAdd 1 at h
  exact absurd h (by decide)

end LinearModel

section Models

open LinDisc

/-- Conjugation by the transposition `(0 1)` on the simple objects of `Vec_{S₃}` over `ℚ`
(`LinDisc ℚ (Perm (Fin 3))`, `End = ℚ`): the functor `V_a ↦ V_{(01) a (01)}` is conjugation by the
invertible object `V_{(01)}`, the autoequivalence `C_n` of the source at `n = (0 1)`.
ENO, Fusion categories and homotopy theory, §11.2, p. 62.
Catalogue: rt-con-conjugation-autoequivalence-c-n-homomorphism-con. -/
def linConjIsoSwap :
    (mapFunctor (k := ℚ) (MulAut.conj (Equiv.swap (0 : Fin 3) 1)).toMonoidHom).ConjugationIso
      (LinDisc.mk (Equiv.swap (0 : Fin 3) 1)) :=
  linConjIso _

variable {k : Type} [Field k] {H : Type} [CommGroup H]

/-- Tensoring on the left with the simple object `z` of `Vec_H`, an autoequivalence of
`LinDisc k H` with inverse tensoring with `z⁻¹`. -/
def linTensorEquiv (z : H) : LinDisc k H ≌ LinDisc k H :=
  CategoryTheory.Equivalence.mk (tensorLeft (LinDisc.mk z)) (tensorLeft (LinDisc.mk z⁻¹))
    (NatIso.ofComponents (fun X => isoOfEq (inv_mul_cancel_left z X.as).symm)
      (fun _ => hom_ext (by simp [isoOfEq, homOfEq])))
    (NatIso.ofComponents (fun X => isoOfEq (mul_inv_cancel_left z X.as))
      (fun _ => hom_ext (by simp [isoOfEq, homOfEq])))

/-- `z ⊗ -` keeps scalars. -/
@[simp] theorem linTensorEquiv_map_val (z : H) {X Y : LinDisc k H} (f : X ⟶ Y) :
    ((linTensorEquiv z).functor.map f).1 = f.1 := rfl

/-- The left lineator `c ⊗ (z ⊗ m) ≅ z ⊗ (c ⊗ m)` of `z ⊗ -` (the half-braiding of the
central object `z`, trivial since `H` is abelian). -/
instance linTensorEquiv_leftLinear (z : H) :
    (linTensorEquiv (k := k) z).functor.LeftLinear (LinDisc k H) where
  μₗ c m := homOfEq (mul_left_comm c.as z m.as) 1
  δₗ c m := homOfEq (mul_left_comm z c.as m.as) 1
  μₗ_naturality_left := by intros; exact hom_ext (by simp [homOfEq])
  μₗ_naturality_right := by intros; exact hom_ext (by simp [homOfEq])
  μₗ_associativity := by intros; exact hom_ext (by simp [homOfEq])
  μₗ_unitality := by intros; exact hom_ext (by simp [homOfEq])
  δₗ_naturality_left := by intros; exact hom_ext (by simp [homOfEq])
  δₗ_naturality_right := by intros; exact hom_ext (by simp [homOfEq])
  δₗ_associativity := by intros; exact hom_ext (by simp [homOfEq])
  δₗ_unitality_inv := by intros; exact hom_ext (by simp [homOfEq])
  μₗ_comp_δₗ := by intros; exact hom_ext (by simp [homOfEq])
  δₗ_comp_μₗ := by intros; exact hom_ext (by simp [homOfEq])

/-- The right lineator `(z ⊗ m) ⊗ d ≅ z ⊗ (m ⊗ d)` of `z ⊗ -`, the associator. -/
instance linTensorEquiv_rightLinear (z : H) :
    (linTensorEquiv (k := k) z).functor.RightLinear (LinDisc k H) where
  μᵣ m d := homOfEq (mul_assoc z m.as d.as) 1
  δᵣ m d := homOfEq (mul_assoc z m.as d.as).symm 1
  μᵣ_naturality_left := by intros; exact hom_ext (by simp [homOfEq])
  μᵣ_naturality_right := by intros; exact hom_ext (by simp [homOfEq])
  μᵣ_associativity := by intros; exact hom_ext (by simp [homOfEq])
  μᵣ_unitality := by intros; exact hom_ext (by simp [homOfEq])
  δᵣ_naturality_left := by intros; exact hom_ext (by simp [homOfEq])
  δᵣ_naturality_right := by intros; exact hom_ext (by simp [homOfEq])
  δᵣ_associativity := by intros; exact hom_ext (by simp [homOfEq])
  δᵣ_unitality_inv := by intros; exact hom_ext (by simp [homOfEq])
  μᵣ_comp_δᵣ := by intros; exact hom_ext (by simp [homOfEq])
  δᵣ_comp_μᵣ := by intros; exact hom_ext (by simp [homOfEq])

/-- `z ⊗ -` as a bimodule autoequivalence of the regular `Vec_H`-bimodule, `H` abelian. -/
def linTensorBimoduleAuto (z : H) :
    BimoduleAutoequivalence (LinDisc k H) (LinDisc k H) where
  toEquivalence := linTensorEquiv z
  middle_compat _ _ _ := hom_ext rfl

/-- An element of `Z = Aut_D(D)` for `D = Vec_{ℤ/2}` over `ℚ` (simple objects, `End = ℚ`):
tensoring with the non-trivial simple object (the generator of `ℤ/2`, central as `ℤ/2` is
abelian) is a bimodule autoequivalence of the regular bimodule.
ENO, Fusion categories and homotopy theory, §8.2, p. 42.
Catalogue: rt-not-z-g-group-d-bimodule-autoequivalences-grading-component. -/
def vecZ2BimoduleAuto :
    BimoduleAutoequivalence (LinDisc ℚ (Multiplicative (ZMod 2)))
      (LinDisc ℚ (Multiplicative (ZMod 2))) :=
  linTensorBimoduleAuto (Multiplicative.ofAdd 1)

/-- The underlying bimodule endofunctor `z ⊗ -` of the regular `Vec_{ℤ/2}`-bimodule over `ℚ`, `z`
the generator.
ENO, Fusion categories and homotopy theory, §8.2, p. 42.
Catalogue: rt-not-z-g-group-d-bimodule-autoequivalences-grading-component. -/
def vecZ2BimoduleEndofunctor :
    BimoduleEndofunctor (LinDisc ℚ (Multiplicative (ZMod 2)))
      (LinDisc ℚ (Multiplicative (ZMod 2))) :=
  vecZ2BimoduleAuto.toBimoduleEndofunctor

/-- The `Vec_{ℤ/2}` model is not the identity: it sends the unit object to the generator.
Catalogue: rt-not-z-g-group-d-bimodule-autoequivalences-grading-component. -/
theorem vecZ2BimoduleEndofunctor_obj_one :
    (vecZ2BimoduleEndofunctor.toFunctor.obj (LinDisc.mk 1)).as = Multiplicative.ofAdd 1 :=
  mul_one _

end Models

section Linearity

/-- Linearity is part of the source's carrier: restriction of scalars along complex conjugation
(a strong monoidal autoequivalence of `ModuleCat ℂ`) is not `ℂ`-linear.
Catalogue: rt-def-group-tensor-autoequivalences-fusion-category. -/
theorem not_isLinear_restrictScalars_conj :
    ¬ LaxMonoidalFunctor.isLinear ℂ (ModuleCat.{0} ℂ)
      (LaxMonoidalFunctor.of (ModuleCat.restrictScalars (starRingEnd ℂ))) := by
  rintro ⟨_, hL⟩
  have h := congrArg (fun f => f.hom (1 : ℂ))
    (hL.map_smul (𝟙 (ModuleCat.of ℂ ℂ)) Complex.I)
  change Complex.I • (1 : ℂ) = (starRingEnd ℂ Complex.I) • (1 : ℂ) at h
  rw [Complex.conj_I, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h
  have h' := congrArg Complex.im h
  norm_num at h'

/-- ... so it is not a `ℂ`-linear tensor autoequivalence of `ModuleCat ℂ` (not an object of the
`ℂ`-linear `Eq(ModuleCat ℂ)`).
Catalogue: rt-def-group-tensor-autoequivalences-fusion-category. -/
theorem not_isLinearTensorAutoequivalence_restrictScalars_conj :
    ¬ LaxMonoidalFunctor.isLinearTensorAutoequivalence ℂ (ModuleCat.{0} ℂ)
      (LaxMonoidalFunctor.of (ModuleCat.restrictScalars (starRingEnd ℂ))) :=
  fun ⟨h, _⟩ => not_isLinear_restrictScalars_conj h.2

/-- The `k`-linear `Aut⊗(C)` is a subgroup of the linearity-free one: `toTensorAut` is injective.
Catalogue: rt-def-group-tensor-autoequivalences-fusion-category. -/
theorem linearTensorAut_toTensorAut_injective (k : Type) [Semiring k] (C : Type) [Category C]
    [MonoidalCategory C] [Preadditive C] [Linear k C] :
    Function.Injective (LinearTensorAut.toTensorAut k C) :=
  fun _ _ h => Units.ext (Functor.mapSkeleton_injective _ (congrArg Units.val h))

/-- Over `ℚ` the carriers agree on additive functors: a monoidal endofunctor of `ModuleCat ℚ` is
`ℚ`-linear iff it is additive (contrast `not_isLinear_restrictScalars_conj` over `ℂ`).
Catalogue: rt-def-group-tensor-autoequivalences-fusion-category. -/
theorem isLinear_moduleCat_rat_iff (F : LaxMonoidalFunctor (ModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)) :
    LaxMonoidalFunctor.isLinear ℚ (ModuleCat.{0} ℚ) F ↔ F.toFunctor.Additive :=
  ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, inferInstance⟩⟩

end Linearity

section Strength

open Functor.LaxMonoidal

/-- Strength alone does not make a tensor autoequivalence: some strong monoidal endofunctor of
`Discrete (ℤ/3)` (the constant functor `g ↦ 1`) is not one.
Catalogue: rt-def-group-tensor-autoequivalences-fusion-category. -/
theorem exists_isStrong_not_isTensorAutoequivalence :
    ∃ F : LaxMonoidalFunctor (Discrete (Multiplicative (ZMod 3)))
        (Discrete (Multiplicative (ZMod 3))),
      LaxMonoidalFunctor.isStrong _ F ∧ ¬ LaxMonoidalFunctor.isTensorAutoequivalence _ F :=
  ⟨_, isStrong_discrete_trivial, not_isTensorAutoequivalence_discrete_trivial⟩

/-- Strength and linearity do not make a `ℚ`-linear tensor autoequivalence: there are a
`ℚ`-linear monoidal category and a strong `ℚ`-linear monoidal endofunctor of it whose class is
not invertible (the functor `g ↦ 1` of `LinDisc ℚ (ℤ/3)`).
Catalogue: rt-def-group-tensor-autoequivalences-fusion-category. -/
theorem exists_isStrong_isLinear_not_isLinearTensorAutoequivalence :
    ∃ (C : Type) (_ : Category.{0} C) (_ : MonoidalCategory C) (_ : Preadditive C)
      (_ : Linear ℚ C) (F : LaxMonoidalFunctor C C),
      (LaxMonoidalFunctor.isStrong C ⊓ LaxMonoidalFunctor.isLinear ℚ C) F ∧
        ¬ LaxMonoidalFunctor.isLinearTensorAutoequivalence ℚ C F :=
  ⟨LinDisc ℚ (Multiplicative (ZMod 3)), inferInstance, inferInstance, inferInstance,
    inferInstance, _, (strongLinOf 1).property,
    not_isLinearTensorAutoequivalence_linDisc_trivial⟩

/-- `isStrong` asks for an invertible `ε`: the zero endofunctor of `ModuleCat ℚ` is lax monoidal
with every `μ : 0 ⊗ 0 ⟶ 0` invertible, but it is not strong, since `ε : ℚ ⟶ 0` is not
invertible.
Catalogue: rt-def-group-tensor-autoequivalences-fusion-category. -/
theorem not_isStrong_zeroModuleFunctor :
    ¬ LaxMonoidalFunctor.isStrong (ModuleCat.{0} ℚ) (LaxMonoidalFunctor.of zeroModuleFunctor) :=
  fun h => not_isIso_ε_zeroModuleFunctor h.1

/-- Invertibility of every `μ` does not make a lax monoidal endofunctor strong.
Catalogue: rt-def-group-tensor-autoequivalences-fusion-category. -/
theorem exists_isIso_μ_not_isStrong :
    ∃ F : LaxMonoidalFunctor (ModuleCat.{0} ℚ) (ModuleCat.{0} ℚ),
      (∀ X Y, IsIso (μ F.toFunctor X Y)) ∧ ¬ LaxMonoidalFunctor.isStrong (ModuleCat.{0} ℚ) F :=
  ⟨LaxMonoidalFunctor.of zeroModuleFunctor, isIso_μ_zeroModuleFunctor,
    not_isStrong_zeroModuleFunctor⟩

/-- `isStrong` asks for every `μ` to be invertible: the nonempty-subsets endofunctor of `Type`,
with `μ` the product of subsets, is lax monoidal with `ε` invertible, but it is not strong, since
the diagonal of `Bool × Bool` is not a product of two subsets.
Catalogue: rt-def-group-tensor-autoequivalences-fusion-category. -/
theorem not_isStrong_nonemptySetFunctor :
    ¬ LaxMonoidalFunctor.isStrong Type (LaxMonoidalFunctor.of nonemptySetFunctor) :=
  fun h => not_isIso_μ_nonemptySetFunctor (h.2 _ _)

/-- Invertibility of `ε` does not make a lax monoidal endofunctor strong.
Catalogue: rt-def-group-tensor-autoequivalences-fusion-category. -/
theorem exists_isIso_ε_not_isStrong :
    ∃ F : LaxMonoidalFunctor Type Type,
      IsIso (ε F.toFunctor) ∧ ¬ LaxMonoidalFunctor.isStrong Type F :=
  ⟨LaxMonoidalFunctor.of nonemptySetFunctor, isIso_ε_nonemptySetFunctor,
    not_isStrong_nonemptySetFunctor⟩

end Strength

section Conjugate

open Functor.LaxMonoidal TensorProduct

/-- An element of a complex vector space, read in its complex conjugate. -/
def toConj (M : ModuleCat.{0} ℂ) (m : M) :
    (ModuleCat.restrictScalars.{0} (starRingEnd ℂ)).obj M := m

/-- `toConj` is conjugate-linear. -/
theorem toConj_smul (M : ModuleCat.{0} ℂ) (r : ℂ) (m : M) :
    toConj M (r • m) = starRingEnd ℂ r • toConj M m := by
  change r • m = starRingEnd ℂ (starRingEnd ℂ r) • m
  rw [Complex.conj_conj]

/-- The additive map `M₁ ⊗ M₂ → conj M₁ ⊗ conj M₂`, `m₁ ⊗ m₂ ↦ m₁ ⊗ m₂`. -/
noncomputable def conjTensorInv (M₁ M₂ : ModuleCat.{0} ℂ) :
    (M₁ ⊗[ℂ] M₂) →+
      ((ModuleCat.restrictScalars.{0} (starRingEnd ℂ)).obj M₁ ⊗[ℂ]
        (ModuleCat.restrictScalars.{0} (starRingEnd ℂ)).obj M₂) :=
  TensorProduct.liftAddHom
    { toFun := fun m₁ =>
        { toFun := fun m₂ => toConj M₁ m₁ ⊗ₜ[ℂ] toConj M₂ m₂
          map_zero' := TensorProduct.tmul_zero _ _
          map_add' := fun a b => TensorProduct.tmul_add (toConj M₁ m₁) (toConj M₂ a) (toConj M₂ b) }
      map_zero' := by ext m₂; exact TensorProduct.zero_tmul _ _
      map_add' := fun a b => by
        ext m₂
        exact TensorProduct.add_tmul (toConj M₁ a) (toConj M₁ b) (toConj M₂ m₂) }
    (fun r m₁ m₂ => by
      change toConj M₁ (r • m₁) ⊗ₜ[ℂ] toConj M₂ m₂ = toConj M₁ m₁ ⊗ₜ[ℂ] toConj M₂ (r • m₂)
      rw [toConj_smul, toConj_smul, TensorProduct.smul_tmul])

/-- The comparison `conj M₁ ⊗ conj M₂ ⟶ conj (M₁ ⊗ M₂)`, `m₁ ⊗ m₂ ↦ m₁ ⊗ m₂`, of complex
conjugation is a bijection, with inverse `conjTensorInv`. -/
theorem isIso_μ_restrictScalars_conj (M₁ M₂ : ModuleCat.{0} ℂ) :
    IsIso (μ (ModuleCat.restrictScalars.{0} (starRingEnd ℂ)) M₁ M₂) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  have hμ (x : (ModuleCat.restrictScalars.{0} (starRingEnd ℂ)).obj M₁)
      (y : (ModuleCat.restrictScalars.{0} (starRingEnd ℂ)).obj M₂) :
      μ (ModuleCat.restrictScalars.{0} (starRingEnd ℂ)) M₁ M₂ (x ⊗ₜ[ℂ] y) =
        toConj (M₁ ⊗ M₂) ((show M₁ from x) ⊗ₜ[ℂ] (show M₂ from y)) :=
    ModuleCat.restrictScalars_μ_tmul _ M₁ M₂ x y
  refine Function.bijective_iff_has_inverse.2
    ⟨fun s => conjTensorInv M₁ M₂ s, fun t => ?_, fun s => ?_⟩
  · induction t using TensorProduct.induction_on with
    | zero =>
      have h := congrArg (conjTensorInv M₁ M₂)
        (map_zero (μ (ModuleCat.restrictScalars.{0} (starRingEnd ℂ)) M₁ M₂).hom)
      exact h.trans (map_zero (conjTensorInv M₁ M₂))
    | tmul x y =>
      have h := congrArg (conjTensorInv M₁ M₂) (hμ x y)
      exact h.trans (TensorProduct.liftAddHom_tmul _ _ _ _)
    | add a b ha hb =>
      have h := congrArg (conjTensorInv M₁ M₂)
        (map_add (μ (ModuleCat.restrictScalars.{0} (starRingEnd ℂ)) M₁ M₂).hom a b)
      exact (h.trans (map_add (conjTensorInv M₁ M₂) _ _)).trans (congrArg₂ (· + ·) ha hb)
  · have key : ∀ s : M₁ ⊗[ℂ] M₂,
        μ (ModuleCat.restrictScalars.{0} (starRingEnd ℂ)) M₁ M₂ (conjTensorInv M₁ M₂ s) =
          toConj (M₁ ⊗ M₂) s := by
      intro s
      induction s using TensorProduct.induction_on with
      | zero =>
        have h := congrArg (μ (ModuleCat.restrictScalars.{0} (starRingEnd ℂ)) M₁ M₂).hom
          (map_zero (conjTensorInv M₁ M₂))
        exact h.trans (map_zero (μ (ModuleCat.restrictScalars.{0} (starRingEnd ℂ)) M₁ M₂).hom)
      | tmul x y =>
        have h := congrArg (μ (ModuleCat.restrictScalars.{0} (starRingEnd ℂ)) M₁ M₂).hom
          (show conjTensorInv M₁ M₂ (x ⊗ₜ[ℂ] y) = toConj M₁ x ⊗ₜ[ℂ] toConj M₂ y from
            TensorProduct.liftAddHom_tmul _ _ _ _)
        exact h.trans (hμ (toConj M₁ x) (toConj M₂ y))
      | add a b ha hb =>
        have h := congrArg (μ (ModuleCat.restrictScalars.{0} (starRingEnd ℂ)) M₁ M₂).hom
          (map_add (conjTensorInv M₁ M₂) a b)
        exact (h.trans (map_add (μ (ModuleCat.restrictScalars.{0} (starRingEnd ℂ)) M₁ M₂).hom
          _ _)).trans (congrArg₂ (· + ·) ha hb)
    exact key s

/-- Complex conjugation on `ModuleCat ℂ` (restriction of scalars along conjugation) is a strong
monoidal endofunctor: a tensor functor of `Vec` over `ℂ` that is not `ℂ`-linear
(`not_isLinear_restrictScalars_conj`).
Catalogue: rt-def-group-tensor-autoequivalences-fusion-category. -/
theorem isStrong_restrictScalars_conj :
    LaxMonoidalFunctor.isStrong (ModuleCat.{0} ℂ)
      (LaxMonoidalFunctor.of (ModuleCat.restrictScalars (starRingEnd ℂ))) := by
  refine ⟨?_, isIso_μ_restrictScalars_conj⟩
  change IsIso (ε (ModuleCat.restrictScalars.{0} (starRingEnd ℂ)))
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · intro a b h
    have h' : ε (ModuleCat.restrictScalars.{0} (starRingEnd ℂ)) a =
        ε (ModuleCat.restrictScalars.{0} (starRingEnd ℂ)) b := h
    rw [ModuleCat.restrictScalars_η, ModuleCat.restrictScalars_η] at h'
    exact (starRingEnd ℂ).injective h'
  · intro b
    have key (c d : ℂ) (h : d = starRingEnd ℂ c) :
        ε (ModuleCat.restrictScalars.{0} (starRingEnd ℂ)) d = c := by
      subst h
      exact (ModuleCat.restrictScalars_η _ _).trans (Complex.conj_conj c)
    exact ⟨_, key b _ rfl⟩

end Conjugate

section ToTensorAut

open Functor.LaxMonoidal LinDisc

/-- The value of `toTensorAut` on a class: the class of a strong `k`-linear monoidal endofunctor
`F` goes to the class of the same functor among all strong monoidal endofunctors.
Catalogue: rt-def-group-tensor-autoequivalences-fusion-category. -/
theorem toTensorAut_val_toSkeleton (k : Type*) [Semiring k] (C : Type*) [Category C]
    [MonoidalCategory C] [Preadditive C] [Linear k C] (x : LinearTensorAut k C)
    (F : (LaxMonoidalFunctor.isStrong C ⊓ LaxMonoidalFunctor.isLinear k C).FullSubcategory)
    (hF : toSkeleton F = x.val) :
    (LinearTensorAut.toTensorAut k C x).val =
      toSkeleton (⟨F.obj, F.property.1⟩ : (LaxMonoidalFunctor.isStrong C).FullSubcategory) := by
  change (ObjectProperty.ιOfLE _).mapSkeleton.obj x.val = _
  rw [← hF, Functor.mapSkeleton_obj_toSkeleton]
  rfl

/-- `k`-linearity passes along an isomorphism of lax monoidal functors. -/
theorem isLinear_of_iso {k : Type*} [Semiring k] {C : Type*} [Category C] [MonoidalCategory C]
    [Preadditive C] [Linear k C] {A B : LaxMonoidalFunctor C C} (e : A ≅ B)
    (hA : LaxMonoidalFunctor.isLinear k C A) : LaxMonoidalFunctor.isLinear k C B := by
  obtain ⟨hadd, hlin⟩ := hA
  have key {X Y : C} (f : X ⟶ Y) :
      B.map f = e.inv.hom.app X ≫ A.map f ≫ e.hom.hom.app Y := by
    rw [e.hom.hom.naturality f, ← Category.assoc, ← NatTrans.comp_app,
      ← LaxMonoidalFunctor.comp_hom, e.inv_hom_id, LaxMonoidalFunctor.id_hom, NatTrans.id_app,
      Category.id_comp]
  have hB : B.toFunctor.Additive :=
    ⟨by intros; rw [key, key, key, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]⟩
  exact ⟨hB, ⟨by intros; rw [key, key, Functor.map_smul, Linear.smul_comp, Linear.comp_smul]⟩⟩

/-- The image of `toTensorAut` consists of `k`-linear classes: every strong monoidal endofunctor
whose class is `toTensorAut x` is `k`-linear.
Catalogue: rt-def-group-tensor-autoequivalences-fusion-category. -/
theorem isLinear_of_toSkeleton_eq_toTensorAut (k : Type*) [Semiring k] (C : Type*) [Category C]
    [MonoidalCategory C] [Preadditive C] [Linear k C] (x : LinearTensorAut k C)
    (F : (LaxMonoidalFunctor.isStrong C).FullSubcategory)
    (hF : toSkeleton F = (LinearTensorAut.toTensorAut k C x).val) :
    LaxMonoidalFunctor.isLinear k C F.obj := by
  rw [toTensorAut_val_toSkeleton k C x _ (toSkeleton_fromSkeleton_obj x.val)] at hF
  obtain ⟨e⟩ := toSkeleton_eq_toSkeleton_iff.1 hF
  exact isLinear_of_iso ((ObjectProperty.ι _).mapIso e.symm)
    ((fromSkeleton _).obj x.val).property.2

/-- `toTensorAut` misses complex conjugation: the class of the strong monoidal endofunctor
`conj` of `ModuleCat ℂ` (`isStrong_restrictScalars_conj`) is not the value of `toTensorAut` at
any `ℂ`-linear class.
Catalogue: rt-def-group-tensor-autoequivalences-fusion-category. -/
theorem toTensorAut_val_ne_restrictScalars_conj (x : LinearTensorAut ℂ (ModuleCat.{0} ℂ)) :
    (LinearTensorAut.toTensorAut ℂ (ModuleCat.{0} ℂ) x).val ≠
      toSkeleton (⟨_, isStrong_restrictScalars_conj⟩ :
        (LaxMonoidalFunctor.isStrong (ModuleCat.{0} ℂ)).FullSubcategory) :=
  fun e => not_isLinear_restrictScalars_conj
    (isLinear_of_toSkeleton_eq_toTensorAut ℂ _ x ⟨_, isStrong_restrictScalars_conj⟩ e.symm)

variable {k : Type} [Field k] {G : Type} [Group G]

/-- Multiplication in the `k`-linear `Aut⊗` is composition: on `LinDisc k G` the class of `φ`
times the class of `ψ` is the class of `φ * ψ = φ ∘ ψ`.
Catalogue: rt-def-group-tensor-autoequivalences-fusion-category. -/
theorem linAutOf_mul (φ ψ : MulAut G) :
    linAutOf (k := k) φ * linAutOf ψ = linAutOf (φ * ψ) := by
  ext
  rw [Units.val_mul]
  change toSkeleton _ * toSkeleton _ = toSkeleton _
  rw [← Skeleton.toSkeleton_tensorObj]
  exact linDisc_toSkeleton_eq (fun _ => rfl) (fun _ => rfl) (mul_one _) (fun _ _ => mul_one _)

/-- The value of `toTensorAut` on the class of `Φ_φ`: the class of `Φ_φ` among the strong monoidal
endofunctors of `LinDisc k G`.
Catalogue: rt-def-group-tensor-autoequivalences-fusion-category. -/
theorem toTensorAut_linAutOf (φ : MulAut G) :
    (LinearTensorAut.toTensorAut k (LinDisc k G) (linAutOf φ)).val =
      toSkeleton (⟨LaxMonoidalFunctor.of (mapFunctor φ.toMonoidHom),
        (strongLinOf (k := k) φ.toMonoidHom).property.1⟩ :
          (LaxMonoidalFunctor.isStrong (LinDisc k G)).FullSubcategory) :=
  toTensorAut_val_toSkeleton k _ _ (strongLinOf φ.toMonoidHom) rfl

/-- `toTensorAut` is not trivial: the class of inversion on `ℤ/3` has a nontrivial image.
Catalogue: rt-def-group-tensor-autoequivalences-fusion-category. -/
theorem toTensorAut_linAutOf_inv_ne_one :
    LinearTensorAut.toTensorAut ℚ _ (linAutOf (MulEquiv.inv (Multiplicative (ZMod 3)))) ≠ 1 := by
  intro h
  have h1 : linAutOf (k := ℚ) (MulEquiv.inv (Multiplicative (ZMod 3))) = 1 :=
    linearTensorAut_toTensorAut_injective ℚ _ (h.trans (map_one _).symm)
  exact linearToOuter_linAutOf_inv_ne_one (by rw [h1, map_one])

/-- `toTensorAut` is not the trivial homomorphism: some `ℚ`-linear tensor autoequivalence class
of some `ℚ`-linear monoidal category has a nontrivial image.
Catalogue: rt-def-group-tensor-autoequivalences-fusion-category. -/
theorem exists_toTensorAut_ne_one :
    ∃ (C : Type) (_ : Category.{0} C) (_ : MonoidalCategory C) (_ : Preadditive C)
      (_ : Linear ℚ C) (x : LinearTensorAut ℚ C), LinearTensorAut.toTensorAut ℚ C x ≠ 1 :=
  ⟨LinDisc ℚ (Multiplicative (ZMod 3)), inferInstance, inferInstance, inferInstance,
    inferInstance, _, toTensorAut_linAutOf_inv_ne_one⟩

/-- Complex conjugation on the scalars of `LinDisc ℂ G`, the identity on objects. -/
def conjScalars : LinDisc ℂ G ⥤ LinDisc ℂ G where
  obj X := X
  map f := ⟨starRingEnd ℂ f.1, fun h => by rw [eq_zero f h, map_zero]⟩
  map_id _ := hom_ext (map_one _)
  map_comp _ _ := hom_ext (map_mul _ _ _)

omit [Group G] in
/-- `conjScalars` conjugates scalars. -/
@[simp] theorem conjScalars_map_val {X Y : LinDisc ℂ G} (f : X ⟶ Y) :
    ((conjScalars (G := G)).map f).1 = starRingEnd ℂ f.1 := rfl

noncomputable instance : (conjScalars (G := G)).LaxMonoidal where
  ε := homOfEq rfl 1
  μ X Y := homOfEq rfl 1
  μ_natural_left _ _ := hom_ext (by simp [homOfEq])
  μ_natural_right _ _ := hom_ext (by simp [homOfEq])
  associativity _ _ _ := hom_ext (by simp [homOfEq])
  left_unitality _ := hom_ext (by simp [homOfEq])
  right_unitality _ := hom_ext (by simp [homOfEq])

/-- Conjugation of scalars as a strong monoidal endofunctor of `LinDisc ℂ G`. -/
noncomputable def strongConjScalars :
    (LaxMonoidalFunctor.isStrong (LinDisc ℂ G)).FullSubcategory :=
  ⟨LaxMonoidalFunctor.of conjScalars, ⟨isIso_homOfEq _, fun _ _ => isIso_homOfEq _⟩⟩

/-- The class of conjugation of scalars in `Aut⊗(LinDisc ℂ G)`, its own inverse. -/
noncomputable def conjScalarsAut : TensorAut (LinDisc ℂ G) where
  val := toSkeleton strongConjScalars
  inv := toSkeleton strongConjScalars
  val_inv := by
    rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq]
    exact linDisc_toSkeleton_eq (fun _ => rfl) (fun f => Complex.conj_conj f.1)
      (by change (1 : ℂ) * starRingEnd ℂ 1 = 1; simp)
      (fun _ _ => by change (1 : ℂ) * starRingEnd ℂ 1 = 1; simp)
  inv_val := by
    rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq]
    exact linDisc_toSkeleton_eq (fun _ => rfl) (fun f => Complex.conj_conj f.1)
      (by change (1 : ℂ) * starRingEnd ℂ 1 = 1; simp)
      (fun _ _ => by change (1 : ℂ) * starRingEnd ℂ 1 = 1; simp)

/-- `toTensorAut` is not surjective: conjugation of scalars is a tensor autoequivalence of
`LinDisc ℂ G` whose class is not the image of any `ℂ`-linear class.
Catalogue: rt-def-group-tensor-autoequivalences-fusion-category. -/
theorem conjScalarsAut_notMem_range_toTensorAut :
    conjScalarsAut (G := G) ∉ Set.range (LinearTensorAut.toTensorAut ℂ (LinDisc ℂ G)) := by
  rintro ⟨x, hx⟩
  obtain ⟨_, hL⟩ := isLinear_of_toSkeleton_eq_toTensorAut ℂ _ x strongConjScalars
    (congrArg Units.val hx).symm
  have h := congrArg Subtype.val
    (hL.map_smul (𝟙 (LinDisc.mk (k := ℂ) (1 : G))) Complex.I)
  change starRingEnd ℂ (Complex.I * 1) = Complex.I * starRingEnd ℂ 1 at h
  rw [mul_one, map_one, mul_one, Complex.conj_I] at h
  have h' := congrArg Complex.im h
  norm_num at h'

open TensorCat TensorCat.PointedSkel in
/-- The group is that of the linear autoequivalences only: in the complex category with one
simple object the functor of every class keeps the scalars, so the conjugation of scalars,
which is a tensor autoequivalence, has no class in the group. -/
theorem linearTensorAut_map_scalar :
    ∀ (x : LinearTensorAut ℂ (PointedSkel ℂ Unit))
      (f : 𝟙_ (PointedSkel ℂ Unit) ⟶ 𝟙_ (PointedSkel ℂ Unit)),
      (((fromSkeleton _).obj x.val).obj.map f).1 = f.1 := by
  intro x f
  obtain ⟨_, _⟩ := ((fromSkeleton _).obj x.val).property.2
  exact map_val_of_eq ((fromSkeleton _).obj x.val).obj.toFunctor rfl f

open TensorCat TensorCat.PointedSkel in
/-- The group of the complex category with one simple object is trivial: a linear tensor
autoequivalence keeps the scalars and its tensor structure is one scalar, which an isomorphism
with the identity functor absorbs. Without linearity the automorphisms of the field would remain. -/
theorem subsingleton_linearTensorAut_pointedSkel_unit :
    Subsingleton (LinearTensorAut ℂ (PointedSkel ℂ Unit)) := by
  refine subsingleton_of_forall_eq 1 fun x => Units.ext ?_
  obtain ⟨F, hF⟩ : ∃ F, toSkeleton F = x.val :=
    ⟨(fromSkeleton _).obj x.val, toSkeleton_fromSkeleton_obj x.val⟩
  obtain ⟨_, _⟩ := F.property.2
  rw [Units.val_one, ← hF, Skeleton.one_eq]
  have hεμ : (ε F.obj.toFunctor).1 * (μ F.obj.toFunctor (𝟙_ _) (𝟙_ _)).1 = 1 := by
    have h := congrArg Subtype.val
      (Functor.LaxMonoidal.left_unitality F.obj.toFunctor (𝟙_ (PointedSkel ℂ Unit)))
    have hmap : (F.obj.toFunctor.map (λ_ (𝟙_ (PointedSkel ℂ Unit))).hom).1 = 1 :=
      map_val_of_eq F.obj.toFunctor rfl _
    simp only [PointedSkel.comp_val, PointedSkel.whiskerRight_val,
      PointedSkel.leftUnitor_hom_val, hmap, mul_one] at h
    exact h.symm
  refine congr_toSkeleton_of_iso (ObjectProperty.isoMk _ (LaxMonoidalFunctor.isoOfComponents
    (fun X => PointedSkel.scalarIso rfl
      (Units.mkOfMulEqOne _ _ (by rw [mul_comm]; exact hεμ) : ℂˣ))
    (fun {X Y} f => PointedSkel.hom_ext ?_) (PointedSkel.hom_ext ?_)
    (fun X Y => PointedSkel.hom_ext ?_)))
  · have hm : (F.obj.map f).1 = f.1 :=
      map_val_of_eq F.obj.toFunctor (by cases X; cases Y; rfl : X = Y) f
    refine (congrArg (· * _) hm).trans ?_
    exact mul_comm _ _
  · exact hεμ
  · change (μ F.obj.toFunctor (𝟙_ _) (𝟙_ _)).1 * (μ F.obj.toFunctor (𝟙_ _) (𝟙_ _)).1 =
      (μ F.obj.toFunctor (𝟙_ _) (𝟙_ _)).1 * (μ F.obj.toFunctor (𝟙_ _) (𝟙_ _)).1 * 1
    rw [mul_one]

end ToTensorAut

section LinearGroupoid

open Functor.LaxMonoidal LinDisc

/-- Linearity is part of the objects of the `ℂ`-linear categorical group: restriction of scalars
along complex conjugation, a strong monoidal autoequivalence of `ModuleCat ℂ`
(`isStrong_restrictScalars_conj`), underlies no object of it. -/
theorem linearTensorAutGroupoid_obj_ne_restrictScalars_conj
    (X : LinearTensorAutGroupoid ℂ (ModuleCat.{0} ℂ)) :
    X.of.obj ≠ LaxMonoidalFunctor.of (ModuleCat.restrictScalars (starRingEnd ℂ)) :=
  fun h => not_isLinearTensorAutoequivalence_restrictScalars_conj (h ▸ X.of.property)

/-- The linear categorical group has fewer objects than the linearity-free one: there are a
`ℂ`-linear monoidal category and an object of its linearity-free categorical group (conjugation
of scalars on `LinDisc ℂ (ℤ/3)`, a tensor autoequivalence) whose functor underlies no object of
the `ℂ`-linear categorical group. -/
theorem exists_monoidalAutGroupoid_obj_ne_linear :
    ∃ (C : Type) (_ : Category.{0} C) (_ : MonoidalCategory C) (_ : Preadditive C)
      (_ : Linear ℂ C) (Y : MonoidalAutGroupoid C),
      ∀ X : LinearTensorAutGroupoid ℂ C, X.of.obj ≠ Y.of.obj := by
  refine ⟨LinDisc ℂ (Multiplicative (ZMod 3)), inferInstance, inferInstance, inferInstance,
    inferInstance, ⟨⟨(strongConjScalars (G := Multiplicative (ZMod 3))).obj,
      strongConjScalars.property, (conjScalarsAut (G := Multiplicative (ZMod 3))).isUnit⟩⟩,
    fun X hX => ?_⟩
  obtain ⟨⟨_, hlin⟩, _⟩ := X.of.property
  rw [hX] at hlin
  obtain ⟨_, hL⟩ := hlin
  have h := congrArg Subtype.val
    (hL.map_smul (𝟙 (LinDisc.mk (k := ℂ) (1 : Multiplicative (ZMod 3)))) Complex.I)
  change starRingEnd ℂ (Complex.I * 1) = Complex.I * starRingEnd ℂ 1 at h
  rw [mul_one, map_one, mul_one, Complex.conj_I] at h
  have h' := congrArg Complex.im h
  norm_num at h'

end LinearGroupoid

section Equivalences

namespace AutoequivalenceSanity

section UnitIff

open LaxMonoidalFunctor Functor.LaxMonoidal

universe v u w

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- If the class of `X` is a unit of the monoid of isomorphism classes of a monoidal full
subcategory `P` of lax monoidal endofunctors of `C` (composition as tensor product), the
underlying functor of `X` is an equivalence of categories: an inverse class gives a quasi-inverse.
Catalogue: rt-def-group-tensor-autoequivalences-fusion-category. -/
theorem isEquivalence_of_isUnit (P : ObjectProperty (LaxMonoidalFunctor C C)) [P.IsMonoidal]
    (X : P.FullSubcategory) (hX : IsUnit (toSkeleton X)) : X.obj.toFunctor.IsEquivalence := by
  obtain ⟨u, hu⟩ := hX
  let Y := (fromSkeleton P.FullSubcategory).obj (u⁻¹).val
  have hY : toSkeleton Y = (u⁻¹).val := toSkeleton_fromSkeleton_obj _
  have e₁ : X ⊗ Y ≅ 𝟙_ _ := Skeleton.isoOfEq (by
    rw [Skeleton.toSkeleton_tensorObj, hY, ← Skeleton.one_eq, ← hu, Units.mul_inv])
  have e₂ : Y ⊗ X ≅ 𝟙_ _ := Skeleton.isoOfEq (by
    rw [Skeleton.toSkeleton_tensorObj, hY, ← Skeleton.one_eq, ← hu, Units.inv_mul])
  let f {A B : P.FullSubcategory} (i : A ≅ B) : A.obj.toFunctor ≅ B.obj.toFunctor :=
    { hom := i.hom.hom.hom
      inv := i.inv.hom.hom
      hom_inv_id := congrArg (fun t => t.hom.hom) i.hom_inv_id
      inv_hom_id := congrArg (fun t => t.hom.hom) i.inv_hom_id }
  exact (Equivalence.mk X.obj.toFunctor Y.obj.toFunctor (f e₂).symm (f e₁)).isEquivalence_functor

/-- For a strong `k`-linear monoidal endofunctor `F` of a `k`-linear monoidal category `C`, the
class of `F` is a unit of the monoid of isomorphism classes of strong `k`-linear
monoidal endofunctors iff `F` is an equivalence of categories.
Catalogue: rt-def-group-tensor-autoequivalences-fusion-category. -/
theorem isUnit_toSkeleton_linear_iff_isEquivalence [Preadditive C] [Linear k C]
    (F : LaxMonoidalFunctor C C) (h : (isStrong C ⊓ isLinear k C) F) :
    IsUnit (toSkeleton (⟨F, h⟩ : (isStrong C ⊓ isLinear k C).FullSubcategory)) ↔
      F.toFunctor.IsEquivalence := by
  refine ⟨isEquivalence_of_isUnit (isStrong C ⊓ isLinear k C) ⟨F, h⟩, fun hE => ?_⟩
  obtain ⟨⟨h₁, h₂⟩, ⟨hA, hL⟩⟩ := id h
  have : IsIso (ε F.toFunctor) := h₁
  have : ∀ X Y, IsIso (μ F.toFunctor X Y) := h₂
  let e := F.toFunctor.asEquivalence
  let : e.functor.Monoidal := Functor.Monoidal.ofLaxMonoidal F.toFunctor
  let : e.functor.Additive := hA
  let : e.functor.Linear k := hL
  let : e.inverse.Monoidal := e.inverseMonoidal
  have : e.IsMonoidal := ⟨rfl, fun _ _ => rfl⟩
  have hc : NatTrans.IsMonoidal e.counitIso.hom := inferInstanceAs (NatTrans.IsMonoidal e.counit)
  have : NatTrans.IsMonoidal e.unitIso.hom := inferInstanceAs (NatTrans.IsMonoidal e.unit)
  have hu : NatTrans.IsMonoidal e.unitIso.symm.hom :=
    inferInstanceAs (NatTrans.IsMonoidal e.unitIso.inv)
  have hG : (isStrong C ⊓ isLinear k C) (LaxMonoidalFunctor.of e.inverse) :=
    ⟨⟨inferInstanceAs (IsIso (ε e.inverse)), fun X Y => inferInstanceAs (IsIso (μ e.inverse X Y))⟩,
      ⟨e.inverse_additive, e.inverseLinear k⟩⟩
  let X : (isStrong C ⊓ isLinear k C).FullSubcategory := ⟨F, h⟩
  let Y : (isStrong C ⊓ isLinear k C).FullSubcategory := ⟨_, hG⟩
  have hXY : X ⊗ Y ≅ 𝟙_ _ :=
    ObjectProperty.isoMk _ (@LaxMonoidalFunctor.isoMk _ _ _ _ _ _ _ _ e.counitIso hc)
  have hYX : Y ⊗ X ≅ 𝟙_ _ :=
    ObjectProperty.isoMk _ (@LaxMonoidalFunctor.isoMk _ _ _ _ _ _ _ _ e.unitIso.symm hu)
  refine ⟨⟨toSkeleton X, toSkeleton Y, ?_, ?_⟩, rfl⟩
  · rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq]
    exact congr_toSkeleton_of_iso hXY
  · rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq]
    exact congr_toSkeleton_of_iso hYX

/-- The source's notion back: a lax monoidal endofunctor of a `k`-linear monoidal category is a
`k`-linear tensor autoequivalence iff it is strong, `k`-linear and an equivalence of categories.
Catalogue: rt-def-group-tensor-autoequivalences-fusion-category. -/
theorem isLinearTensorAutoequivalence_iff [Preadditive C] [Linear k C]
    (F : LaxMonoidalFunctor C C) :
    isLinearTensorAutoequivalence k C F ↔
      ∃ _ : (isStrong C ⊓ isLinear k C) F, F.toFunctor.IsEquivalence :=
  ⟨fun ⟨h, hu⟩ => ⟨h, (isUnit_toSkeleton_linear_iff_isEquivalence F h).1 hu⟩,
    fun ⟨h, hE⟩ => ⟨h, (isUnit_toSkeleton_linear_iff_isEquivalence F h).2 hE⟩⟩

end UnitIff

end AutoequivalenceSanity

/-- The objects of `Eq(C)` are exactly the `k`-linear tensor autoequivalences in the source's
sense: the strong `k`-linear monoidal endofunctors whose underlying functor is an equivalence of
categories. -/
theorem linearTensorAutGroupoid_obj_iff (k : Type) [Semiring k] (C : Type) [Category C]
    [MonoidalCategory C] [Preadditive C] [Linear k C] (F : LaxMonoidalFunctor C C) :
    (∃ X : LinearTensorAutGroupoid k C, X.of.obj = F) ↔
      LaxMonoidalFunctor.isStrong C F ∧ LaxMonoidalFunctor.isLinear k C F ∧
        F.toFunctor.IsEquivalence := by
  constructor
  · rintro ⟨X, rfl⟩
    obtain ⟨h, hE⟩ :=
      (AutoequivalenceSanity.isLinearTensorAutoequivalence_iff (k := k) _).1 X.of.property
    exact ⟨h.1, h.2, hE⟩
  · rintro ⟨hS, hL, hE⟩
    exact ⟨⟨⟨F, (AutoequivalenceSanity.isLinearTensorAutoequivalence_iff F).2 ⟨⟨hS, hL⟩, hE⟩⟩⟩,
      rfl⟩

/-- The group `Eq(C)` is the set of isomorphism classes of the objects of the categorical group
`Eq(C)`, with composition: the class map from `k`-linear tensor autoequivalences to
`LinearTensorAut k C`, a functor to its class among strong `k`-linear endofunctors, is onto,
identifies exactly the isomorphic objects, and carries `F ⊗ G = F ∘ G` to the product and the
identity functor to `1`. -/
theorem exists_linearTensorAutGroupoid_class (k : Type) [Semiring k] (C : Type) [Category C]
    [MonoidalCategory C] [Preadditive C] [Linear k C] :
    ∃ cls : LinearTensorAutGroupoid k C → LinearTensorAut k C,
      Function.Surjective cls ∧ (∀ X Y, cls X = cls Y ↔ Nonempty (X ≅ Y)) ∧
        (∀ X Y, cls (X ⊗ Y) = cls X * cls Y) ∧ cls (𝟙_ _) = 1 ∧
          ∀ X, ∃ h, ((cls X : LinearTensorAut k C) :
            Skeleton (LaxMonoidalFunctor.isStrong C ⊓
              LaxMonoidalFunctor.isLinear k C).FullSubcategory) = toSkeleton ⟨X.of.obj, h⟩ := by
  let P := LaxMonoidalFunctor.isStrong C ⊓ LaxMonoidalFunctor.isLinear k C
  let cls : LinearTensorAutGroupoid k C → LinearTensorAut k C :=
    fun X => X.of.property.choose_spec.unit
  have hcls : ∀ X : LinearTensorAutGroupoid k C, ∀ h : P X.of.obj,
      ((cls X : LinearTensorAut k C) : Skeleton P.FullSubcategory) = toSkeleton ⟨X.of.obj, h⟩ :=
    fun X h => X.of.property.choose_spec.unit_spec
  refine ⟨cls, fun x => ?_, fun X Y => ⟨fun h => ?_, fun ⟨e⟩ => ?_⟩, fun X Y => ?_, ?_,
    fun X => ⟨X.of.property.choose, hcls X _⟩⟩
  · let F : P.FullSubcategory := (fromSkeleton P.FullSubcategory).obj x.val
    have hF : toSkeleton F = x.val := toSkeleton_fromSkeleton_obj _
    have hu : IsUnit (toSkeleton (⟨F.obj, F.property⟩ : P.FullSubcategory)) := hF ▸ x.isUnit
    exact ⟨⟨⟨F.obj, F.property, hu⟩⟩, Units.ext ((hcls _ F.property).trans hF)⟩
  · have h' := congrArg Units.val h
    rw [hcls X X.of.property.choose, hcls Y Y.of.property.choose] at h'
    obtain ⟨e⟩ := toSkeleton_eq_toSkeleton_iff.1 h'
    exact ⟨Core.isoMk (ObjectProperty.isoMk _ (P.ι.mapIso e))⟩
  · refine Units.ext ?_
    rw [hcls X X.of.property.choose, hcls Y Y.of.property.choose]
    exact congr_toSkeleton_of_iso (ObjectProperty.isoMk _
      ((LaxMonoidalFunctor.isLinearTensorAutoequivalence k C).ι.mapIso
        ((Core.inclusion _).mapIso e)))
  · refine Units.ext ?_
    rw [Units.val_mul, hcls X X.of.property.choose, hcls Y Y.of.property.choose,
      ← Skeleton.toSkeleton_tensorObj]
    exact hcls (X ⊗ Y) _
  · refine Units.ext ?_
    rw [Units.val_one, Skeleton.one_eq]
    exact hcls (𝟙_ _) _

end Equivalences

/-! ### The category `Aut⊗(C)` of monoidal autoequivalences -/

section MonoidalAut

open Functor.LaxMonoidal

/-- The source's objects back: a lax monoidal endofunctor of a monoidal category `C` underlies an
object of `Aut⊗(C)` exactly when its structure morphisms are isomorphisms, so that it is a
monoidal functor, and its underlying functor is an equivalence of categories. -/
theorem monoidalAutGroupoid_obj_iff (C : Type) [Category C] [MonoidalCategory C]
    (F : LaxMonoidalFunctor C C) :
    (∃ X : MonoidalAutGroupoid C, X.of.obj = F) ↔
      (IsIso (ε F.toFunctor) ∧ ∀ A B : C, IsIso (μ F.toFunctor A B)) ∧
        F.toFunctor.IsEquivalence := by
  constructor
  · rintro ⟨X, rfl⟩
    obtain ⟨h, hE⟩ :=
      (AutoequivalenceUnitIff.isTensorAutoequivalence_iff X.of.obj).1 X.of.property
    exact ⟨h, hE⟩
  · rintro ⟨h, hE⟩
    exact ⟨⟨⟨F, (AutoequivalenceUnitIff.isTensorAutoequivalence_iff F).2 ⟨h, hE⟩⟩⟩, rfl⟩

/-- The source's morphisms back: the morphisms `X ⟶ Y` of `Aut⊗(C)` are the monoidal natural
isomorphisms. A natural transformation between the underlying functors underlies a morphism
exactly when it is invertible and monoidal. -/
theorem monoidalAutGroupoid_exists_hom_iff {C : Type} [Category C] [MonoidalCategory C]
    (X Y : MonoidalAutGroupoid C) (α : X.of.obj.toFunctor ⟶ Y.of.obj.toFunctor) :
    (∃ f : X ⟶ Y, f.iso.hom.hom.hom = α) ↔ IsIso α ∧ NatTrans.IsMonoidal α := by
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨⟨f.iso.inv.hom.hom, ?_, ?_⟩, f.iso.hom.hom.isMonoidal⟩
    · exact congrArg (fun t => t.hom.hom) f.iso.hom_inv_id
    · exact congrArg (fun t => t.hom.hom) f.iso.inv_hom_id
  · rintro ⟨hα, hm⟩
    have : NatTrans.IsMonoidal (asIso α).hom := hm
    exact ⟨⟨ObjectProperty.isoMk _ (LaxMonoidalFunctor.isoMk (asIso α))⟩, rfl⟩

/-- A morphism of `Aut⊗(C)` is determined by its natural transformation. -/
theorem monoidalAutGroupoid_hom_ext {C : Type} [Category C] [MonoidalCategory C]
    {X Y : MonoidalAutGroupoid C} (f g : X ⟶ Y)
    (h : f.iso.hom.hom.hom = g.iso.hom.hom.hom) : f = g :=
  Core.hom_ext (ObjectProperty.hom_ext _ (LaxMonoidalFunctor.hom_ext h))

/-- The tensor product of `Aut⊗(C)` is the composition of monoidal functors, in general: the
functor of `X ⊗ Y` is that of `Y` followed by that of `X`, its structure morphisms are those of
the composite, `ε_X ≫ X(ε_Y)` and `μ_X ≫ X(μ_Y)`, and the unit object is the identity functor
with identities as structure morphisms. -/
theorem monoidalAutGroupoid_tensorObj {C : Type} [Category C] [MonoidalCategory C]
    (X Y : MonoidalAutGroupoid C) (A B : C) :
    (X ⊗ Y).of.obj.toFunctor = Y.of.obj.toFunctor ⋙ X.of.obj.toFunctor ∧
      ε (X ⊗ Y).of.obj.toFunctor =
        ε X.of.obj.toFunctor ≫ X.of.obj.toFunctor.map (ε Y.of.obj.toFunctor) ∧
      μ (X ⊗ Y).of.obj.toFunctor A B =
        μ X.of.obj.toFunctor (Y.of.obj.toFunctor.obj A) (Y.of.obj.toFunctor.obj B) ≫
          X.of.obj.toFunctor.map (μ Y.of.obj.toFunctor A B) ∧
      (𝟙_ (MonoidalAutGroupoid C)).of.obj.toFunctor = 𝟭 C ∧
      ε (𝟙_ (MonoidalAutGroupoid C)).of.obj.toFunctor = 𝟙 (𝟙_ C) ∧
      μ (𝟙_ (MonoidalAutGroupoid C)).of.obj.toFunctor A B = 𝟙 (A ⊗ B) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The tensor product of two morphisms of `Aut⊗(C)` is the horizontal composite of the natural
transformations: the component of `f ⊗ g` at `A` is the component of `f` at `Y A` followed by
the image under `X'` of the component of `g` at `A`. -/
theorem monoidalAutGroupoid_tensorHom_app {C : Type} [Category C] [MonoidalCategory C]
    {X X' Y Y' : MonoidalAutGroupoid C} (f : X ⟶ X') (g : Y ⟶ Y') (A : C) :
    (f ⊗ₘ g).iso.hom.hom.hom.app A =
      f.iso.hom.hom.hom.app (Y.of.obj.toFunctor.obj A) ≫
        X'.of.obj.toFunctor.map (g.iso.hom.hom.hom.app A) :=
  rfl

/-- Non-example: the functor `g ↦ 1` of the discrete monoidal category of `ℤ/3` is a monoidal
functor, its structure morphisms being isomorphisms, but it is no equivalence, and it
underlies no object of `Aut⊗`. -/
theorem not_exists_monoidalAutGroupoid_obj_discrete_trivial :
    LaxMonoidalFunctor.isStrong (Discrete (Multiplicative (ZMod 3)))
        { toFunctor := Discrete.monoidalFunctor (1 : Multiplicative (ZMod 3) →* _) } ∧
      ¬ ∃ X : MonoidalAutGroupoid (Discrete (Multiplicative (ZMod 3))),
        X.of.obj = { toFunctor := Discrete.monoidalFunctor (1 : Multiplicative (ZMod 3) →* _) } :=
  ⟨isStrong_discrete_trivial, fun ⟨X, hX⟩ =>
    not_isTensorAutoequivalence_discrete_trivial (hX ▸ X.of.property)⟩

/-- Every `k`-linear monoidal autoequivalence is a monoidal autoequivalence: the functor of an
object of `LinearTensorAutGroupoid k C` underlies an object of `Aut⊗(C)`. The converse fails
(`exists_monoidalAutGroupoid_obj_ne_linear`). -/
theorem linearTensorAutGroupoid_obj_monoidalAutGroupoid (k : Type) [Semiring k] (C : Type)
    [Category C] [MonoidalCategory C] [Preadditive C] [Linear k C]
    (X : LinearTensorAutGroupoid k C) : ∃ Y : MonoidalAutGroupoid C, Y.of.obj = X.of.obj := by
  obtain ⟨h, hE⟩ :=
    (AutoequivalenceSanity.isLinearTensorAutoequivalence_iff (k := k) _).1 X.of.property
  exact (monoidalAutGroupoid_obj_iff C _).2 ⟨h.1, hE⟩

/-- The identity is the only monoidal autoequivalence of the discrete monoidal category of
`ℤ/2`: an equivalence is injective on objects and a monoidal functor keeps the unit. -/
theorem subsingleton_monoidalAutGroupoid_discrete_zmod_two :
    Subsingleton (MonoidalAutGroupoid (Discrete (Multiplicative (ZMod 2)))) := by
  suffices key : ∀ F : LaxMonoidalFunctor (Discrete (Multiplicative (ZMod 2)))
      (Discrete (Multiplicative (ZMod 2))),
      (IsIso (ε F.toFunctor) ∧ ∀ A B, IsIso (μ F.toFunctor A B)) ∧ F.toFunctor.IsEquivalence →
        F = LaxMonoidalFunctor.of (𝟭 _) by
    refine ⟨?_⟩
    rintro ⟨⟨F, hF⟩⟩ ⟨⟨F', hF'⟩⟩
    obtain rfl := key F ((monoidalAutGroupoid_obj_iff _ F).1 ⟨⟨⟨F, hF⟩⟩, rfl⟩)
    obtain rfl := key F' ((monoidalAutGroupoid_obj_iff _ F').1 ⟨⟨⟨F', hF'⟩⟩, rfl⟩)
    rfl
  have key' : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → b = a := by decide
  have eq_of_ne_one : ∀ a b : Multiplicative (ZMod 2), a ≠ 1 → b ≠ 1 → b = a :=
    fun a b => key' a.toAdd b.toAdd
  rintro ⟨F, l⟩ ⟨-, hE⟩
  have hone : (F.obj (Discrete.mk 1)).as = 1 := (Discrete.eq_of_hom (ε F)).symm
  obtain rfl : F = 𝟭 _ := by
    refine CategoryTheory.Functor.ext (fun X => Discrete.ext ?_) fun _ _ _ => Subsingleton.elim _ _
    obtain ⟨a⟩ := X
    change (F.obj (Discrete.mk a)).as = a
    by_cases ha : a = 1
    · rw [ha, hone]
    · have hne : (F.obj (Discrete.mk a)).as ≠ 1 := fun h => ha (Discrete.eq_of_hom
        (F.preimageIso (X := Discrete.mk a) (Y := Discrete.mk 1)
          (eqToIso (Discrete.ext (h.trans hone.symm)))).hom)
      revert ha hne
      generalize (F.obj (Discrete.mk a)).as = b
      intro ha hb
      exact eq_of_ne_one a b ha hb
  obtain rfl : l = Functor.Monoidal.toLaxMonoidal (F := 𝟭 _) :=
    Functor.LaxMonoidal.ext (Subsingleton.elim _ _)
      (funext fun _ => funext fun _ => Subsingleton.elim _ _)
  rfl

open TensorCat in
/-- The identity is the only linear monoidal autoequivalence of the lines of `ℤ/2` over the
field of two elements: it is injective on objects and keeps the unit, and the one invertible
scalar leaves no choice for its structure morphisms. -/
theorem subsingleton_linearTensorAutGroupoid_pointedSkel_zmod_two :
    Subsingleton (LinearTensorAutGroupoid (ZMod 2)
      (PointedSkel (ZMod 2) (Multiplicative (ZMod 2)))) := by
  suffices key : ∀ F : LaxMonoidalFunctor (PointedSkel (ZMod 2) (Multiplicative (ZMod 2)))
      (PointedSkel (ZMod 2) (Multiplicative (ZMod 2))),
      LaxMonoidalFunctor.isStrong _ F ∧ LaxMonoidalFunctor.isLinear (ZMod 2) _ F ∧
        F.toFunctor.IsEquivalence → F = LaxMonoidalFunctor.of (𝟭 _) by
    refine ⟨?_⟩
    rintro ⟨⟨F, hF⟩⟩ ⟨⟨F', hF'⟩⟩
    obtain rfl := key F ((linearTensorAutGroupoid_obj_iff _ _ F).1 ⟨⟨⟨F, hF⟩⟩, rfl⟩)
    obtain rfl := key F' ((linearTensorAutGroupoid_obj_iff _ _ F').1 ⟨⟨⟨F', hF'⟩⟩, rfl⟩)
    rfl
  have scalar : ∀ {X Y : PointedSkel (ZMod 2) (Multiplicative (ZMod 2))} (f : X ⟶ Y),
      IsIso f → f.1 = 1 := fun f _ => by
    have h : f.1 * (inv f).1 = 1 := congrArg Subtype.val (IsIso.hom_inv_id f)
    revert h
    generalize f.1 = a
    generalize (inv f).1 = b
    revert a b
    decide
  have key' : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → b = a := by decide
  have eq_of_ne_one : ∀ a b : Multiplicative (ZMod 2), a ≠ 1 → b ≠ 1 → b = a :=
    fun a b => key' a.toAdd b.toAdd
  rintro ⟨F, l⟩ ⟨⟨hε, hμ⟩, ⟨_, _⟩, hE⟩
  have hone : (F.obj ⟨1⟩).as = 1 :=
    (PointedSkel.as_eq_of_iso (@asIso _ _ _ _ (ε F) hε)).symm
  have hobj : ∀ X, F.obj X = X := fun ⟨a⟩ => by
    suffices h : (F.obj ⟨a⟩).as = a from congrArg PointedSkel.mk h
    by_cases ha : a = 1
    · rw [ha, hone]
    · have hne : (F.obj ⟨a⟩).as ≠ 1 := fun h => ha (PointedSkel.as_eq_of_iso
        (F.preimageIso (X := ⟨a⟩) (Y := ⟨1⟩) (PointedSkel.scalarIso (h.trans hone.symm) 1)))
      revert ha hne
      generalize (F.obj ⟨a⟩).as = b
      intro ha hb
      exact eq_of_ne_one a b ha hb
  have conj : ∀ {X X' Y Y' : PointedSkel (ZMod 2) (Multiplicative (ZMod 2))} (p : X' = X)
      (q : Y = Y') (f : X ⟶ Y), (eqToHom p ≫ f ≫ eqToHom q).1 = f.1 := by
    intros X X' Y Y' p q f
    subst p q
    simp
  obtain rfl : F = 𝟭 _ := by
    refine CategoryTheory.Functor.ext hobj fun X Y f => PointedSkel.hom_ext ?_
    rw [conj]
    change (F.map f).1 = f.1
    by_cases h : X = Y
    · exact PointedSkel.map_val_of_eq F h f
    · have hf : f = 0 := PointedSkel.hom_ext
        (PointedSkel.val_eq_zero f fun e => h (congrArg PointedSkel.mk e))
      rw [hf, F.map_zero]
      rfl
  obtain rfl : l = Functor.Monoidal.toLaxMonoidal (F := 𝟭 _) :=
    Functor.LaxMonoidal.ext
      (PointedSkel.hom_ext ((scalar _ hε).trans (PointedSkel.id_val _).symm))
      (funext fun A => funext fun B => PointedSkel.hom_ext
        ((scalar _ (hμ A B)).trans (PointedSkel.id_val _).symm))
  rfl

/-- The group `TensorAut C` is the set of isomorphism classes of the objects of `Aut⊗(C)`, with
the composition: the class map, from a monoidal autoequivalence to its class among the monoidal
endofunctors, is onto, identifies exactly the isomorphic objects, and carries `F ⊗ G = F ∘ G` to
the product and the identity functor to `1`. -/
theorem exists_monoidalAutGroupoid_class (C : Type) [Category C] [MonoidalCategory C] :
    ∃ cls : MonoidalAutGroupoid C → TensorAut C,
      Function.Surjective cls ∧ (∀ X Y, cls X = cls Y ↔ Nonempty (X ≅ Y)) ∧
        (∀ X Y, cls (X ⊗ Y) = cls X * cls Y) ∧ cls (𝟙_ _) = 1 ∧
          ∀ X, ∃ h, ((cls X : TensorAut C) :
            Skeleton (LaxMonoidalFunctor.isStrong C).FullSubcategory) =
              toSkeleton ⟨X.of.obj, h⟩ := by
  let P := LaxMonoidalFunctor.isStrong C
  let cls : MonoidalAutGroupoid C → TensorAut C := fun X => X.of.property.choose_spec.unit
  have hcls : ∀ X : MonoidalAutGroupoid C, ∀ h : P X.of.obj,
      ((cls X : TensorAut C) : Skeleton P.FullSubcategory) = toSkeleton ⟨X.of.obj, h⟩ :=
    fun X h => X.of.property.choose_spec.unit_spec
  refine ⟨cls, fun x => ?_, fun X Y => ⟨fun h => ?_, fun ⟨e⟩ => ?_⟩, fun X Y => ?_, ?_,
    fun X => ⟨X.of.property.choose, hcls X _⟩⟩
  · let F : P.FullSubcategory := (fromSkeleton P.FullSubcategory).obj x.val
    have hF : toSkeleton F = x.val := toSkeleton_fromSkeleton_obj _
    have hu : IsUnit (toSkeleton (⟨F.obj, F.property⟩ : P.FullSubcategory)) := hF ▸ x.isUnit
    exact ⟨⟨⟨F.obj, F.property, hu⟩⟩, Units.ext ((hcls _ F.property).trans hF)⟩
  · have h' := congrArg Units.val h
    rw [hcls X X.of.property.choose, hcls Y Y.of.property.choose] at h'
    obtain ⟨e⟩ := toSkeleton_eq_toSkeleton_iff.1 h'
    exact ⟨Core.isoMk (ObjectProperty.isoMk _ (P.ι.mapIso e))⟩
  · refine Units.ext ?_
    rw [hcls X X.of.property.choose, hcls Y Y.of.property.choose]
    exact congr_toSkeleton_of_iso (ObjectProperty.isoMk _
      ((LaxMonoidalFunctor.isTensorAutoequivalence C).ι.mapIso
        ((Core.inclusion _).mapIso e)))
  · refine Units.ext ?_
    rw [Units.val_mul, hcls X X.of.property.choose, hcls Y Y.of.property.choose,
      ← Skeleton.toSkeleton_tensorObj]
    exact hcls (X ⊗ Y) _
  · refine Units.ext ?_
    rw [Units.val_one, Skeleton.one_eq]
    exact hcls (𝟙_ _) _

end MonoidalAut

/-! ### A fusion category, and a twist of the tensor structure -/

section FiniteDimensional

open Functor.LaxMonoidal

variable {k : Type} [Field k]

/-- The linear map `k → V` with value `v` at `1`, as a morphism out of the unit. -/
def vecPoint (V : FGModuleCat.{0} k) (v : V) : 𝟙_ (FGModuleCat.{0} k) ⟶ V :=
  ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.toSpanSingleton k V v))

/-- The value of `vecPoint` at `1`. -/
theorem vecPoint_one (V : FGModuleCat.{0} k) (v : V) :
    (vecPoint V v).hom.hom (1 : k) = v :=
  LinearMap.toSpanSingleton_apply_one (R := k) (M := V) v

/-- A morphism out of the unit is determined by its value at `1`. -/
theorem vecHom_ext {V : FGModuleCat.{0} k} {f g : 𝟙_ (FGModuleCat.{0} k) ⟶ V}
    (h : f.hom.hom (1 : k) = g.hom.hom (1 : k)) : f = g :=
  FGModuleCat.hom_ext (LinearMap.ext_ring h)

/-- Finite-dimensional vector spaces, the fusion category `Vec`, have no linear tensor
autoequivalence beside the identity, up to monoidal isomorphism. -/
theorem linearTensorAut_fgModuleCat_subsingleton (k : Type) [Field k] :
    Subsingleton (LinearTensorAut k (FGModuleCat.{0} k)) := by
  refine subsingleton_of_forall_eq 1 fun x => Units.ext ?_
  let P := LaxMonoidalFunctor.isStrong (FGModuleCat.{0} k) ⊓
    LaxMonoidalFunctor.isLinear k (FGModuleCat.{0} k)
  let X : P.FullSubcategory := (fromSkeleton _).obj x.val
  have hX : toSkeleton X = x.val := toSkeleton_fromSkeleton_obj _
  have : X.obj.toFunctor.IsEquivalence :=
    AutoequivalenceUnitIff.isEquivalence_of_isUnit P X (hX.symm ▸ x.isUnit)
  obtain ⟨⟨hε, hμ⟩, ⟨_, _⟩⟩ := X.property
  let F := X.obj.toFunctor
  let f (V : FGModuleCat.{0} k) : V →ₗ[k] F.obj V :=
    { toFun := fun v => (ε F ≫ F.map (vecPoint V v)).hom.hom (1 : k)
      map_add' := fun v w => by
        have e : vecPoint V (v + w) = vecPoint V v + vecPoint V w :=
          vecHom_ext ((vecPoint_one V _).trans
            (congrArg₂ (· + ·) (vecPoint_one V v) (vecPoint_one V w)).symm)
        rw [e, F.map_add, Preadditive.comp_add]; rfl
      map_smul' := fun r v => by
        have e : vecPoint V (r • v) = r • vecPoint V v :=
          vecHom_ext ((vecPoint_one V _).trans (congrArg (r • ·) (vecPoint_one V v)).symm)
        rw [e, F.map_smul, Linear.comp_smul]; rfl }
  have hinj (V : FGModuleCat.{0} k) : Function.Bijective (f V) := by
    refine ⟨fun v w h => ?_, fun y => ?_⟩
    · have := F.map_injective ((cancel_epi (ε F)).1 (vecHom_ext h))
      rw [← vecPoint_one V v, this, vecPoint_one]
    · obtain ⟨g, hg⟩ := F.map_surjective (inv (ε F) ≫ vecPoint (F.obj V) y)
      refine ⟨g.hom.hom (1 : k), ?_⟩
      change (ε F ≫ F.map (vecPoint V (g.hom.hom (1 : k)))).hom.hom (1 : k) = y
      rw [vecHom_ext (vecPoint_one V _), hg, IsIso.hom_inv_id_assoc, vecPoint_one]
  let η (V : FGModuleCat.{0} k) : V ≅ F.obj V :=
    (LinearEquiv.ofBijective (f V) (hinj V)).toFGModuleCatIso
  rw [← hX, Units.val_one, Skeleton.one_eq]
  refine (congr_toSkeleton_of_iso (ObjectProperty.isoMk _
    (LaxMonoidalFunctor.isoOfComponents η ?_ ?_ ?_))).symm
  · intro V W g
    refine FGModuleCat.hom_ext (LinearMap.ext fun v => ?_)
    change (ε F ≫ F.map (vecPoint W (g.hom.hom v))).hom.hom (1 : k) =
      (F.map g).hom.hom ((ε F ≫ F.map (vecPoint V v)).hom.hom (1 : k))
    have e : vecPoint W (g.hom.hom v) = vecPoint V v ≫ g :=
      vecHom_ext ((vecPoint_one W _).trans (congrArg g.hom.hom (vecPoint_one V v)).symm)
    rw [e, F.map_comp]; rfl
  · refine vecHom_ext ?_
    change (ε F ≫ F.map (vecPoint (𝟙_ _) (1 : k))).hom.hom (1 : k) = (ε F).hom.hom (1 : k)
    have e : vecPoint (𝟙_ (FGModuleCat.{0} k)) (1 : k) = 𝟙 _ := vecHom_ext (vecPoint_one _ _)
    rw [e, F.map_id, Category.comp_id]
  · intro V W
    refine FGModuleCat.hom_ext (TensorProduct.ext' fun v w => ?_)
    change (ε F ≫ F.map (vecPoint (V ⊗ W) (v ⊗ₜ[k] w))).hom.hom (1 : k) =
      (μ F V W).hom.hom ((f V v) ⊗ₜ[k] (f W w))
    have e : vecPoint (V ⊗ W) (v ⊗ₜ[k] w) =
        (λ_ (𝟙_ _)).inv ≫ (vecPoint V v ⊗ₘ vecPoint W w) := vecHom_ext (by
      rw [vecPoint_one]
      change _ = (vecPoint V v).hom.hom (1 : k) ⊗ₜ[k] (vecPoint W w).hom.hom (1 : k)
      rw [vecPoint_one, vecPoint_one])
    have e' : ε F ≫ F.map (vecPoint (V ⊗ W) (v ⊗ₜ[k] w)) =
        (λ_ (𝟙_ _)).inv ≫ (ε F ≫ F.map (vecPoint V v) ⊗ₘ ε F ≫ F.map (vecPoint W w)) ≫ μ F V W := by
      rw [← tensorHom_comp_tensorHom, Category.assoc, μ_natural, e, F.map_comp,
        ← left_unitality_inv, tensorHom_def' (f := ε F)]
      simp only [Category.assoc]
      rw [← leftUnitor_inv_naturality_assoc]
    rw [e']; rfl

end FiniteDimensional


section CocycleTwist

open Functor.LaxMonoidal TensorCat TensorCat.PointedSkel

/-- The 2-cocycle on `ℤ/2` with the value `-1` at the pair of generators and `1` elsewhere. -/
def signCocycle (a b : Multiplicative (ZMod 2)) : ℚ :=
  if a = 1 ∨ b = 1 then 1 else -1

/-- `signCocycle` takes its values in `{1, -1}`. -/
theorem signCocycle_mul_self (a b : Multiplicative (ZMod 2)) :
    signCocycle a b * signCocycle a b = 1 := by
  unfold signCocycle; split_ifs <;> norm_num

/-- The value of `signCocycle` at an integer level, by cases on the two elements. -/
theorem signCocycle_assoc : ∀ a b c : Multiplicative (ZMod 2),
    signCocycle a b * signCocycle (a * b) c = signCocycle b c * signCocycle a (b * c) := by
  intro a b c
  revert a b c
  simp only [Multiplicative.forall]
  decide +kernel

/-- The identity of objects and morphisms of `Vec_{ℤ/2}` over `ℚ`, to carry the twisted tensor
structure. -/
def twistFunctor :
    PointedSkel ℚ (Multiplicative (ZMod 2)) ⥤ PointedSkel ℚ (Multiplicative (ZMod 2)) where
  obj X := X
  map f := f

instance : twistFunctor.Additive where

instance : twistFunctor.Linear ℚ where

/-- The tensor structure of `twistFunctor`: multiplication by `signCocycle`. -/
instance : twistFunctor.LaxMonoidal where
  ε := 𝟙 _
  μ X Y := signCocycle X.as Y.as • 𝟙 (X ⊗ Y)
  μ_natural_left {X Y} f X' := hom_ext (by
    rcases eq_or_ne X.as Y.as with h | h
    · simp [twistFunctor, h, mul_comm]
    · simp [twistFunctor, val_eq_zero f h])
  μ_natural_right {X Y} X' f := hom_ext (by
    rcases eq_or_ne X.as Y.as with h | h
    · simp [twistFunctor, h, mul_comm]
    · simp [twistFunctor, val_eq_zero f h])
  associativity X Y Z := hom_ext (by
    simpa [twistFunctor, mul_comm] using signCocycle_assoc X.as Y.as Z.as)
  left_unitality X := hom_ext (by simp [twistFunctor, signCocycle])
  right_unitality X := hom_ext (by simp [twistFunctor, signCocycle])

/-- The twist of the identity by `signCocycle`, a strong linear monoidal endofunctor. -/
def twistObj : (LaxMonoidalFunctor.isStrong (PointedSkel ℚ (Multiplicative (ZMod 2))) ⊓
    LaxMonoidalFunctor.isLinear ℚ (PointedSkel ℚ (Multiplicative (ZMod 2)))).FullSubcategory :=
  ⟨LaxMonoidalFunctor.of twistFunctor,
    ⟨inferInstanceAs (IsIso (𝟙 _)), fun X Y => ⟨signCocycle X.as Y.as • 𝟙 (X ⊗ Y),
      hom_ext (show signCocycle X.as Y.as * 1 * (signCocycle X.as Y.as * 1) = 1 by
        simpa using signCocycle_mul_self X.as Y.as),
      hom_ext (show signCocycle X.as Y.as * 1 * (signCocycle X.as Y.as * 1) = 1 by
        simpa using signCocycle_mul_self X.as Y.as)⟩⟩,
    ⟨inferInstanceAs twistFunctor.Additive, inferInstanceAs (twistFunctor.Linear ℚ)⟩⟩

/-- The class of the twist, its own inverse. -/
noncomputable def twistClass : LinearTensorAut ℚ (PointedSkel ℚ (Multiplicative (ZMod 2))) :=
  have h : toSkeleton twistObj * toSkeleton twistObj = 1 := by
    rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq]
    exact congr_toSkeleton_of_iso (ObjectProperty.isoMk _ (LaxMonoidalFunctor.isoOfComponents
      (fun X => Iso.refl _) (fun f => (Category.comp_id _).trans (Category.id_comp _).symm)
      (hom_ext (show (1 : ℚ) * 1 * 1 = 1 by norm_num))
      (fun X Y => hom_ext (show signCocycle X.as Y.as * 1 * (signCocycle X.as Y.as * 1) * 1 =
        (1 * 1) * 1 by simpa using signCocycle_mul_self X.as Y.as))))
  ⟨toSkeleton twistObj, toSkeleton twistObj, h, h⟩

/-- The tensor structure matters: in `Vec_{ℤ/2}` over `ℚ` there is a nontrivial class of linear
tensor autoequivalences each member of which fixes all objects, namely the identity functor
twisted by the nontrivial 2-cocycle of `ℤ/2`. Trivialising it would take a square root of `-1`. -/
theorem exists_linearTensorAut_fixing_objects_ne_one :
    ∃ x : LinearTensorAut ℚ (PointedSkel ℚ (Multiplicative (ZMod 2))),
      (∀ X, (((fromSkeleton _).obj x.val).obj.obj X).as = X.as) ∧ x ≠ 1 := by
  refine ⟨twistClass, fun X => ?_, fun h => ?_⟩
  · let e := (ObjectProperty.ι _).mapIso (fromSkeletonToSkeletonIso twistObj)
    by_contra hX
    have h1 := congrArg (fun t => (t.hom.app X).1) e.inv_hom_id
    simp only [LaxMonoidalFunctor.comp_hom, NatTrans.comp_app, comp_val] at h1
    rw [val_eq_zero (e.hom.hom.app X) hX, mul_zero] at h1
    exact zero_ne_one h1
  · have h' := congrArg Units.val h
    rw [Units.val_one, Skeleton.one_eq] at h'
    obtain ⟨e⟩ := toSkeleton_eq_toSkeleton_iff.1 h'
    let η := e.hom.hom
    let g : PointedSkel ℚ (Multiplicative (ZMod 2)) := ⟨Multiplicative.ofAdd 1⟩
    have h1 : (η.hom.app (𝟙_ _)).1 = 1 := by
      have := congrArg Subtype.val η.isMonoidal.unit
      change (1 : ℚ) * _ = 1 at this
      simpa using this
    have h2 : (-1 : ℚ) * (η.hom.app (g ⊗ g)).1 = (η.hom.app g).1 * (η.hom.app g).1 := by
      have := congrArg Subtype.val (η.isMonoidal.tensor g g)
      change signCocycle g.as g.as * 1 * _ = _ * _ * 1 at this
      have hg : g.as ≠ 1 := by decide
      simpa [signCocycle, hg] using this
    have h3 : g ⊗ g = 𝟙_ (PointedSkel ℚ (Multiplicative (ZMod 2))) :=
      congrArg PointedSkel.mk (by decide)
    rw [h3, h1] at h2
    nlinarith [mul_self_nonneg (η.hom.app g).1]

/-- The group of `Vec_{ℤ/2}` over `ℚ` is not trivial, although `ℤ/2` has no automorphism: its
second cohomology with values in `ℚˣ` gives classes. With strict functors it would be trivial. -/
theorem exists_ne_linearTensorAut_pointedSkel_zmod_two :
    ∃ x y : LinearTensorAut ℚ (PointedSkel ℚ (Multiplicative (ZMod 2))), x ≠ y :=
  let ⟨x, _, hx⟩ := exists_linearTensorAut_fixing_objects_ne_one
  ⟨x, 1, hx⟩

end CocycleTwist

end CategoryTheory
