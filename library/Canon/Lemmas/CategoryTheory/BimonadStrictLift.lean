/-
Bimonad structures are the monoidal structures on modules over which the forgetful functor is
strict monoidal.
-/
import Canon.Lemmas.CategoryTheory.BimonadModules

/-!
# Bimonad structures and strictly lifted monoidal structures

Let `T` be a monad on a monoidal category `C`. A monoidal structure on the category of modules of
`T` lies strictly over `C` when the forgetful functor takes its tensor product, unit, tensor
products of morphisms, associators and unitors to those of `C`
(`CategoryTheory.Monad.LiesStrictlyOver`).

## Main statements

* `CategoryTheory.Monad.liesStrictlyOver_monoidalCategory`: the monoidal structure of the modules
  of a bimonad lies strictly over `C`.
* `CategoryTheory.Monad.existsUnique_monoidalCategory_eq`: conversely every monoidal structure
  that lies strictly over `C` is that of exactly one bimonad structure on `T`.
-/

universe v u

namespace CategoryTheory.Monad

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (T : Monad C)

/-- A monoidal structure on the modules of `T` lies strictly over `C`: the forgetful functor is
strict monoidal. -/
def LiesStrictlyOver (m : MonoidalCategory T.Algebra) : Prop :=
  letI := m
  ∃ (ho : ∀ M N : T.Algebra, (M ⊗ N).A = M.A ⊗ N.A) (hu : (𝟙_ T.Algebra).A = 𝟙_ C),
    (∀ {M M' N N' : T.Algebra} (f : M ⟶ M') (g : N ⟶ N'),
      eqToHom (ho M N).symm ≫ (f ⊗ₘ g).f ≫ eqToHom (ho M' N') = f.f ⊗ₘ g.f) ∧
    (∀ M N P : T.Algebra,
      eqToHom (show (M.A ⊗ N.A) ⊗ P.A = ((M ⊗ N) ⊗ P).A by rw [ho, ho]) ≫ (α_ M N P).hom.f ≫
        eqToHom (show (M ⊗ N ⊗ P).A = M.A ⊗ N.A ⊗ P.A by rw [ho, ho]) =
      (α_ M.A N.A P.A).hom) ∧
    (∀ M : T.Algebra,
      eqToHom (show 𝟙_ C ⊗ M.A = (𝟙_ T.Algebra ⊗ M).A by rw [ho, hu]) ≫ (λ_ M).hom.f =
        (λ_ M.A).hom) ∧
    ∀ M : T.Algebra,
      eqToHom (show M.A ⊗ 𝟙_ C = (M ⊗ 𝟙_ T.Algebra).A by rw [ho, hu]) ≫ (ρ_ M).hom.f =
        (ρ_ M.A).hom

/-- The monoidal structure of the modules of a bimonad lies strictly over `C`. -/
theorem liesStrictlyOver_monoidalCategory [T.toFunctor.OplaxMonoidal] [T.IsBimonad] :
    T.LiesStrictlyOver (Algebra.monoidalCategory (T := T)) := by
  refine ⟨fun _ _ => rfl, rfl, fun f g => ?_, fun M N P => ?_, fun M => ?_, fun M => ?_⟩
  · exact (Category.id_comp _).trans (Category.comp_id _)
  · exact (Category.id_comp _).trans (Category.comp_id _)
  · exact Category.id_comp _
  · exact Category.id_comp _

/-- Bimonad structures with the same tensor products and unit of modules are equal. -/
theorem oplax_eq_of_tensor_eq (S S' : T.toFunctor.OplaxMonoidal) (hS : letI := S; T.IsBimonad)
    (hS' : letI := S'; T.IsBimonad)
    (hu : S.η = S'.η)
    (ht : ∀ M N : T.Algebra, S.δ M.A N.A ≫ (M.a ⊗ₘ N.a) = S'.δ M.A N.A ≫ (M.a ⊗ₘ N.a)) :
    S = S' := by
  have hδ : S.δ = S'.δ := funext fun X => funext fun Y =>
    (@bimonad_comul_eq _ _ _ T S X Y).trans <|
      ((T.map _) ≫= ht (T.free.obj X) (T.free.obj Y)).trans
        (@bimonad_comul_eq _ _ _ T S' X Y).symm
  cases S; cases S'
  cases hu; cases hδ
  rfl

/-- A monoidal structure on the modules that lies strictly over `C` is the monoidal structure of
exactly one bimonad structure on `T`. -/
theorem existsUnique_monoidalCategory_eq (m : MonoidalCategory T.Algebra)
    (hm : T.LiesStrictlyOver m) :
    ∃! S : T.toFunctor.OplaxMonoidal, letI := S
      ∃ _ : T.IsBimonad, Algebra.monoidalCategory (T := T) = m := by
  obtain ⟨ho, hu, htH, hα, hl, hr⟩ := hm
  obtain @⟨⟨tO, wl, wr, tH, tU, as, lu, ru⟩, tH_def, _, _, wl_id, wr_id, _, _, _, _, _⟩ := m
  change ∀ M N, (tO M N).A = M.A ⊗ N.A at ho
  change tU.A = 𝟙_ C at hu
  have ex : ∀ X : T.Algebra, ∀ A : C, X.A = A → ∃ a h₁ h₂, X = ⟨A, a, h₁, h₂⟩ := by
    rintro X A rfl
    exact ⟨X.a, X.unit, X.assoc, rfl⟩
  choose ten ten_unit ten_assoc hten using fun M N => ex (tO M N) _ (ho M N)
  obtain ⟨uu, uu_unit, uu_assoc, rfl⟩ := ex tU _ hu
  obtain rfl : tO = fun M N => ⟨_, ten M N, ten_unit M N, ten_assoc M N⟩ :=
    funext fun M => funext (hten M)
  replace htH : ∀ {M M' N N' : T.Algebra} (f : M ⟶ M') (g : N ⟶ N'),
      (tH f g).f = f.f ⊗ₘ g.f :=
    fun f g => ((Category.id_comp _).trans (Category.comp_id _)).symm.trans (htH f g)
  replace hα : ∀ M N P, (as M N P).hom.f = (α_ M.A N.A P.A).hom :=
    fun M N P => ((Category.id_comp _).trans (Category.comp_id _)).symm.trans (hα M N P)
  replace hl : ∀ M, (lu M).hom.f = (λ_ M.A).hom :=
    fun M => (Category.id_comp _).symm.trans (hl M)
  replace hr : ∀ M, (ru M).hom.f = (ρ_ M.A).hom :=
    fun M => (Category.id_comp _).symm.trans (hr M)
  have h : T.IsModuleTensor ten uu :=
    { unit := ten_unit
      assoc := ten_assoc
      unit_unit := uu_unit
      unit_assoc := uu_assoc
      natural := fun f g => by
        have := (tH f g).h
        rw [htH] at this
        exact this
      associator := fun M N P => by
        have := (as M N P).hom.h
        rw [hα] at this
        exact this
      leftUnitor := fun M => by
        have := (lu M).hom.h
        rw [hl] at this
        exact this
      rightUnitor := fun M => by
        have := (ru M).hom.h
        rw [hr] at this
        exact this }
  obtain ⟨S, hS, hη, hδ⟩ := h.exists_bimonad
  refine ⟨S, ⟨hS, ?_⟩, fun S' hS'' => ?_⟩
  · let _ := S
    obtain rfl : ten = fun M N : T.Algebra => S.δ M.A N.A ≫ (M.a ⊗ₘ N.a) :=
      funext fun M => funext fun N => (hδ M N).symm
    obtain rfl : uu = S.η := hη.symm
    obtain rfl : @tH = fun {M M' N N'} f g =>
        (Algebra.monoidalCategory (T := T)).tensorHom f g :=
      funext fun M => funext fun M' => funext fun N => funext fun N' => funext fun f => funext
        fun g => Algebra.Hom.ext (htH f g)
    obtain rfl : as = fun M N P => (Algebra.monoidalCategory (T := T)).associator M N P :=
      funext fun M => funext fun N => funext fun P => Iso.ext (Algebra.Hom.ext (hα M N P))
    obtain rfl : lu = fun M => (Algebra.monoidalCategory (T := T)).leftUnitor M :=
      funext fun M => Iso.ext (Algebra.Hom.ext (hl M))
    obtain rfl : ru = fun M => (Algebra.monoidalCategory (T := T)).rightUnitor M :=
      funext fun M => Iso.ext (Algebra.Hom.ext (hr M))
    obtain rfl : @wl = fun M {N N'} g =>
        (Algebra.monoidalCategory (T := T)).tensorHom (𝟙 M) g :=
      funext fun M => funext fun N => funext fun N' => funext fun g =>
        ((tH_def (𝟙 M) g).trans ((congrArg (· ≫ _) (wr_id M N)).trans (Category.id_comp _))).symm
    obtain rfl : @wr = fun {M M'} f N =>
        (Algebra.monoidalCategory (T := T)).tensorHom f (𝟙 N) :=
      funext fun M => funext fun M' => funext fun f => funext fun N =>
        ((tH_def f (𝟙 N)).trans
          ((congrArg (_ ≫ ·) (wl_id M' N)).trans (Category.comp_id _))).symm
    rfl
  · obtain ⟨hS', e⟩ := hS''
    refine T.oplax_eq_of_tensor_eq S' S hS' hS ?_ fun M N => ?_
    · refine Eq.trans ?_ hη.symm
      have := congrArg (fun m : MonoidalCategory T.Algebra => m.tensorUnit) e
      injection this
    · refine Eq.trans ?_ (hδ M N).symm
      have := congrArg (fun m : MonoidalCategory T.Algebra => m.tensorObj M N) e
      injection this

end CategoryTheory.Monad
