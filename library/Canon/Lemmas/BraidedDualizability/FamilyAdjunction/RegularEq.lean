/-
The regular central algebra of families is the central algebra along the identity maps.
-/
import Canon.Lemmas.BraidedDualizability.FamilyDual.Regular

/-!
# The regular central algebra of families, as one along index maps

* `FamilyDual.regular_eq_famAlg`: for families, whose braiding is symmetric, the regular central
  algebra equals `famAlg id id`.
-/

namespace BraidedDualizability.FamilyDual

open CategoryTheory MonoidalCategory PrTensor

universe u

attribute [local instance] famPreadditive famLinear

variable {k : Type u} [Field k] {S : Type u}

/-- Monoidal structures on a functor to a centre with the same underlying unit and tensorators
are equal, also along an equality of functors. -/
theorem heq_monoidal_center {C : Type (u + 1)} [Category.{u} C] [MonoidalCategory C]
    {D : Type (u + 1)} [Category.{u} D] [MonoidalCategory D] {F G : C ⥤ Center D} (h : F = G)
    (M : F.Monoidal) (N : G.Monoidal)
    (hε : HEq M.toLaxMonoidal.ε.f N.toLaxMonoidal.ε.f)
    (hμ : ∀ p q, HEq (M.toLaxMonoidal.μ p q).f (N.toLaxMonoidal.μ p q).f) : HEq M N := by
  subst h
  have hε' : M.toLaxMonoidal.ε = N.toLaxMonoidal.ε := Center.ext _ _ (eq_of_heq hε)
  have hμ' : M.toLaxMonoidal.μ = N.toLaxMonoidal.μ :=
    funext fun p => funext fun q => Center.ext _ _ (eq_of_heq (hμ p q))
  refine heq_of_eq (Functor.Monoidal.ext hε' hμ' ?_ ?_)
  · exact congrArg Iso.inv (Iso.ext hε' : @Functor.Monoidal.εIso _ _ _ _ _ _ F M =
      @Functor.Monoidal.εIso _ _ _ _ _ _ F N)
  · funext p q
    exact congrArg Iso.inv (Iso.ext (congrFun (congrFun hμ' p) q) :
      @Functor.Monoidal.μIso _ _ _ _ _ _ F M p q = @Functor.Monoidal.μIso _ _ _ _ _ _ F N p q)

/-- An object with a half-braiding is determined by the object and the half-braiding. -/
theorem centerObj_ext {D : Type (u + 1)} [Category.{u} D] [MonoidalCategory D] {A B : Center D}
    (h : A.1 = B.1)
    (hβ : ∀ c, (A.2.β c).hom = eqToHom (by rw [h]) ≫ (B.2.β c).hom ≫ eqToHom (by rw [h])) :
    A = B := by
  obtain ⟨X, βA, _, _⟩ := A
  obtain ⟨Y, βB, _, _⟩ := B
  obtain rfl : X = Y := h
  obtain rfl : βA = βB := funext fun c => Iso.ext (by simpa using hβ c)
  rfl

/-- Morphisms of a centre with the same underlying morphism are equal, also along equalities of
their ends. -/
theorem centerHom_heq {D : Type (u + 1)} [Category.{u} D] [MonoidalCategory D]
    {A A' B B' : Center D}
    (hA : A = A') (hB : B = B') {f : A ⟶ B} {g : A' ⟶ B'} (h : HEq f.f g.f) : HEq f g := by
  subst hA hB
  exact heq_of_eq (Center.ext _ _ (eq_of_heq h))

/-- The central functor of families along the identity maps is the regular one. -/
theorem centralFunctor_eq :
    CentralAlg.regular.centralFunctor (famBr k S) =
      famTensor (k := k) (id : S → S) id ⋙ Center.ofBraided (Fam k S) :=
  have obj_eq : ∀ p, (CentralAlg.regular.centralFunctor (famBr k S)).obj p =
      (famTensor (k := k) (id : S → S) id ⋙ Center.ofBraided (Fam k S)).obj p := fun p =>
    centerObj_ext rfl fun c => by
      have h : (((CentralAlg.regular.centralFunctor (famBr k S)).obj p).2.β c).hom =
          (β_ (p.1 ⊗ p.2 : Fam k S) c).hom := funext fun s => regular_β p c s
      exact h.trans ((Category.id_comp _).trans (Category.comp_id _)).symm
  CategoryTheory.Functor.hext obj_eq
    (fun p q f => centerHom_heq (obj_eq p) (obj_eq q) (heq_of_eq rfl))

/-- A central algebra is determined by its tensor category and its monoidal central functor. -/
theorem centralAlg_ext {A B : BrTensCat k} (C : CentralAlg A B)
    (F : A.carrier × B.bop.carrier ⥤ Center C.carrier) (M : F.Monoidal)
    (hF : TensorCat.IsProdBraided F)
    (hF' : IsCocontinuousBilinear k (Functor.curry.obj (F ⋙ Center.forget C.carrier)))
    (h : C.functor = F) (hM : HEq C.monoidal M) :
    C = { toTensCat := C.toTensCat, functor := F, monoidal := M, isProdBraided := hF,
          isCocontinuousBilinear := hF' } := by
  obtain ⟨T, F', hb, hc⟩ := C
  dsimp only at h hM ⊢
  subst h
  obtain rfl := eq_of_heq hM
  rfl

/-- For families the regular central algebra is the one along the identity maps. -/
theorem regular_eq_famAlg :
    CentralAlg.regular (famBr k S) = famAlg (k := k) (id : S → S) id := by
  have h := heq_monoidal_center (centralFunctor_eq (k := k) (S := S))
    (CentralAlg.regular (famBr k S)).monoidal
    (famAlg (k := k) (id : S → S) id).monoidal (heq_of_eq ?_) fun p q => heq_of_eq ?_
  · exact centralAlg_ext (CentralAlg.regular (famBr k S)) (famAlg (k := k) (id : S → S) id).functor
      (famAlg (k := k) (id : S → S) id).monoidal _ _ centralFunctor_eq h
  · have hε : ((CentralAlg.regular (famBr k S)).monoidal.toLaxMonoidal.ε).f =
        Functor.LaxMonoidal.ε (famTensor (k := k) (id : S → S) id) :=
      funext fun s => regular_ε_f s
    exact hε.trans (Category.id_comp _).symm
  · have hμ : ((CentralAlg.regular (famBr k S)).monoidal.toLaxMonoidal.μ p q).f =
        Functor.LaxMonoidal.μ (famTensor (k := k) (id : S → S) id) p q :=
      funext fun s => regular_μ_f p q s
    exact hμ.trans (Category.id_comp _).symm

end BraidedDualizability.FamilyDual
