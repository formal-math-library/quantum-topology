/-
The centre of a rigid category is isomorphic to the modules of its central Hopf monad.
-/
import Canon.CategoryTheory.Monad.CentralHopfMonad.Statements
import Canon.CategoryTheory.Monad.CentralHopfMonad.Proofs.ModulesBraiding
import Canon.Lemmas.CategoryTheory.CentralMonad.Bimonad
import Canon.Lemmas.CategoryTheory.CentralMonad.CentreIso

/-!
# The centre as modules over the central Hopf monad

* `CategoryTheory.Centralizer.center_isomorphic_modules_proved`.
-/

open CategoryTheory MonoidalCategory CentralMonad

universe w w' v u

namespace CategoryTheory.Centralizer

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable [RigidCategory C] {Z : Centralizer C} (s : Z.Structure)

namespace Structure

/-- The actions of half-braidings form a natural transformation. -/
noncomputable def centerActionNatTrans :
    Center.forget C ⋙ s.toMonad.toFunctor ⟶ Center.forget C where
  app M := actionOfBraiding Z.conjCoend M.2
  naturality M N f := by
    show Z.map f.f ≫ _ = _ ≫ f.f
    rw [map_eq]
    exact (map_comp_actionOfBraiding_iff _ M.2 N.2 f.f).2 f.comm

/-- The actions of half-braidings are unital. -/
theorem centerActionNatTrans_unit (M : Center C) :
    s.toMonad.η.app ((Center.forget C).obj M) ≫ s.centerActionNatTrans.app M = 𝟙 _ := by
  show s.η.app M.1 ≫ actionOfBraiding Z.conjCoend M.2 = _
  rw [η_app]
  exact ι_actionOfBraiding _ M.2

/-- The actions of half-braidings are associative. -/
theorem centerActionNatTrans_assoc (M : Center C) :
    s.toMonad.μ.app ((Center.forget C).obj M) ≫ s.centerActionNatTrans.app M =
      s.toMonad.map (s.centerActionNatTrans.app M) ≫
        s.centerActionNatTrans.app M := by
  show s.μ.app M.1 ≫ actionOfBraiding Z.conjCoend M.2 =
    Z.map (actionOfBraiding Z.conjCoend M.2) ≫ actionOfBraiding Z.conjCoend M.2
  rw [μ_app, map_eq]
  exact actionOfBraiding_assoc _ M.2

/-- The functor from the centre to the modules of the central Hopf monad. -/
noncomputable abbrev toModules : Center C ⥤ s.toMonad.Algebra :=
  s.toMonad.liftToAlgebra (Center.forget C) (s.centerActionNatTrans)
    (s.centerActionNatTrans_unit) (s.centerActionNatTrans_assoc)

/-- The functor from modules of the central Hopf monad to the centre. -/
noncomputable def toCenter : s.toMonad.Algebra ⥤ Center C where
  obj M := ⟨M.A, halfBraidingOfAction Z.conjCoend M.a (s.algebra_unit M) (s.algebra_assoc M)⟩
  map {M N} f :=
    { f := f.f
      comm := (map_comp_action_iff Z.conjCoend M.a N.a f.f).1 (s.algebra_hom f) }

/-- The underlying morphism of an equality of modules. -/
theorem algebra_eqToHom {M N : s.toMonad.Algebra} (e : M = N) :
    (eqToHom e).f = eqToHom (congrArg Monad.Algebra.A e) := by
  subst e
  rfl

/-- From the centre to modules and back is the identity. -/
theorem toModules_comp_toCenter : s.toModules ⋙ s.toCenter = 𝟭 (Center C) := by
  refine Functor.ext (fun M => ?_) fun M N f => ?_
  · exact Sigma.ext rfl <| heq_of_eq <| CenterInduction.halfBraiding_ext fun Y =>
      u_actionOfBraiding Z.conjCoend M.2 Y
  · ext
    rw [Center.comp_f, Center.comp_f]
    erw [center_eqToHom_f, center_eqToHom_f]
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- From modules to the centre and back is the identity. -/
theorem toCenter_comp_toModules : s.toCenter ⋙ s.toModules = 𝟭 s.toMonad.Algebra := by
  refine Functor.ext (fun M => ?_) fun M N f => ?_
  · obtain ⟨A, a, hu, ha⟩ := M
    have e : actionOfBraiding Z.conjCoend (s.toCenter.obj ⟨A, a, hu, ha⟩).2 = a :=
      actionOfBraiding_eq Z.conjCoend fun Y => rfl
    show Monad.Algebra.mk A _ _ _ = _
    congr 1
  · ext
    rw [Monad.Algebra.comp_f, Monad.Algebra.comp_f, algebra_eqToHom, algebra_eqToHom]
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm

variable [s.toMonad.IsBimonad]

attribute [local instance] Monad.Algebra.monoidalCategory

/-- The functor to modules is strict monoidal. -/
noncomputable def toModulesCoreMonoidal : s.toModules.CoreMonoidal where
  εIso := Monad.Algebra.isoMk (Iso.refl _) (by
    show Z.map (𝟙 _) ≫ actionOfBraiding Z.conjCoend (𝟙_ (Center C)).2 = s.ε ≫ 𝟙 _
    rw [Z.map_id, actionOfBraiding_unit Z.conjCoend s.ε
      (fun Y => (Z.ι_comp_ε_iff Y _).1 (s.ι_ε Y))]
    exact (Category.id_comp _).trans (Category.comp_id _).symm)
  μIso M N := Monad.Algebra.isoMk (Iso.refl _) (by
    show Z.map (𝟙 _) ≫ actionOfBraiding Z.conjCoend (M ⊗ N).2 =
      (s.δ M.1 N.1 ≫ (actionOfBraiding Z.conjCoend M.2 ⊗ₘ actionOfBraiding Z.conjCoend N.2)) ≫ 𝟙 _
    rw [Z.map_id, actionOfBraiding_tensor Z.conjCoend M N (s.δ M.1 N.1)
      (fun Y => (Z.ι_comp_δ_iff M.1 N.1 Y _).1 (s.ι_δ M.1 N.1 Y))]
    exact (Category.id_comp _).trans (Category.comp_id _).symm)
  μIso_hom_natural_left {M N} f X := Monad.Algebra.Hom.ext (by
    show (f.f ⊗ₘ 𝟙 X.1) ≫ 𝟙 _ = 𝟙 _ ≫ f.f ▷ X.1
    simp)
  μIso_hom_natural_right {M N} X f := Monad.Algebra.Hom.ext (by
    show (𝟙 X.1 ⊗ₘ f.f) ≫ 𝟙 _ = 𝟙 _ ≫ X.1 ◁ f.f
    simp)
  associativity L M N := Monad.Algebra.Hom.ext (by
    show (𝟙 (L.1 ⊗ M.1) ⊗ₘ 𝟙 N.1) ≫ 𝟙 _ ≫ (α_ L.1 M.1 N.1).hom =
      (α_ L.1 M.1 N.1).hom ≫ (𝟙 L.1 ⊗ₘ 𝟙 (M.1 ⊗ N.1)) ≫ 𝟙 _
    simp)
  left_unitality M := Monad.Algebra.Hom.ext (by
    show (λ_ M.1).hom = (𝟙 (𝟙_ C) ⊗ₘ 𝟙 M.1) ≫ 𝟙 _ ≫ (λ_ M.1).hom
    simp)
  right_unitality M := Monad.Algebra.Hom.ext (by
    show (ρ_ M.1).hom = (𝟙 M.1 ⊗ₘ 𝟙 (𝟙_ C)) ≫ 𝟙 _ ≫ (ρ_ M.1).hom
    simp)

/-- The functor to modules carries the braiding of the centre to the braiding of modules. -/
@[instance_reducible]
noncomputable def toModulesBraided :
    letI := s.modulesBraiding
    s.toModules.Braided :=
  letI := s.modulesBraiding
  letI := s.toModulesCoreMonoidal.toMonoidal
  { braided := fun M N => Monad.Algebra.Hom.ext (by
      show 𝟙 _ ≫ (M.2.β N.1).hom =
        (s.rMatrix M.1 N.1 ≫
          (actionOfBraiding Z.conjCoend N.2 ⊗ₘ actionOfBraiding Z.conjCoend M.2)) ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id, rMatrix_eq]
      exact braiding_hom_f_eq_tauHom Z.conjCoend M N) }

end Structure

/-- The centre of a rigid category is isomorphic, as a braided monoidal category over `C`, to
the category of modules of its central Hopf monad.

Route: the source's proof of the isomorphism, for the identity functor. Its lemma that a natural
family factors uniquely through the centralizer is the universal property of
`Centralizer.conjCoend`: the coends are turned into universal natural families
`V ⊗ Y ⟶ Y ⊗ Z V`. By its next two lemmas
half-braidings correspond to actions (`CentralMonad.actionOfBraiding`,
`CentralMonad.halfBraidingOfAction`, inverses of half-braidings coming from left duals by
`LaxHalfBraiding.toHalfBraiding`) and morphisms of the centre to linear maps
(`CentralMonad.map_comp_actionOfBraiding_iff`), so the two functors are inverse
(`Structure.toModules_comp_toCenter`, `Structure.toCenter_comp_toModules`). That the centralizer is
a bimonad is `Structure.isBimonad`, with the one structure of `Centralizer.uniqueStructure`; the
functor is strict monoidal by the universal property of the comonoidal maps
(`CentralMonad.actionOfBraiding_tensor`, `CentralMonad.actionOfBraiding_unit`) and carries the
braiding to that of the R-matrix (`CentralMonad.braiding_hom_f_eq_tauHom`).
Departures: the centralizer of a general bimonad and the centre relative to it are not formed, the
monoidal structure of the centre is Mathlib's, and the braided part, which the source gets from its
theorem on doubles of Hopf monads, is checked directly. -/
theorem center_isomorphic_modules_proved (Z : Centralizer C) :
    Nonempty (Unique Z.Structure) ∧
    ∀ s : Z.Structure, ∃ _ : s.toMonad.IsBimonad,
      letI := Monad.Algebra.monoidalCategory (T := s.toMonad)
      (∀ M : Center C, ∃! r : (Z.cowedge M.1).pt ⟶ M.1,
        ∀ Y : C, Z.ι M.1 Y ≫ r =
          (α_ _ _ _).hom ≫ (Yᘁ : C) ◁ (M.2.β Y).hom ≫ (α_ _ _ _).inv ≫ ε_ Y Yᘁ ▷ M.1 ≫
            (λ_ M.1).hom) ∧
      ∃ (b : BraidedCategory s.toMonad.Algebra)
        (r : Center.forget C ⋙ s.toMonad.toFunctor ⟶ Center.forget C)
        (hu : ∀ M, s.toMonad.η.app ((Center.forget C).obj M) ≫ r.app M = 𝟙 _)
        (ha : ∀ M, s.toMonad.μ.app ((Center.forget C).obj M) ≫ r.app M =
          s.toMonad.map (r.app M) ≫ r.app M),
        (∀ M N : s.toMonad.Algebra,
          (b.braiding M N).hom.f = s.rMatrix M.A N.A ≫ (N.a ⊗ₘ M.a)) ∧
        (∀ M : Center C, r.app M = Z.centerAction M) ∧
        letI := b
        let F := s.toMonad.liftToAlgebra (Center.forget C) r hu ha
        F ⋙ s.toMonad.forget = Center.forget C ∧
        (∃ G : s.toMonad.Algebra ⥤ Center C, F ⋙ G = 𝟭 _ ∧ G ⋙ F = 𝟭 _) ∧
        ∃ _ : F.Braided,
          (Functor.LaxMonoidal.ε F).f = 𝟙 (𝟙_ C) ∧
          ∀ M N : Center C, (Functor.LaxMonoidal.μ F M N).f = 𝟙 (M.1 ⊗ N.1) := by
  refine ⟨⟨Z.uniqueStructure⟩, fun s => ?_⟩
  have := s.isBimonad
  exact ⟨s.isBimonad, fun M => ⟨_, Z.ι_centerAction M,
    fun r hr => Z.hom_ext fun Y => (hr Y).trans (Z.ι_centerAction M Y).symm⟩,
    s.modulesBraiding, s.centerActionNatTrans, s.centerActionNatTrans_unit,
    s.centerActionNatTrans_assoc, fun M N => rfl, fun M => (Z.centerAction_eq M).symm,
    rfl, ⟨s.toCenter, s.toModules_comp_toCenter, s.toCenter_comp_toModules⟩,
    s.toModulesBraided, rfl, fun M N => rfl⟩

end CategoryTheory.Centralizer
