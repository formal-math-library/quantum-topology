/-
The regular boundary: whiskering by a module of rank one detects automorphisms.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.WhiskerDetects
import Canon.Lemmas.FusionFieldTheory.Boundary.RegularTranslations
import Canon.Lemmas.FusionFieldTheory.Labels.VectObjects
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.EndProductMonoidal

/-!
# Whiskering the regular boundary by a module of rank one

For a finite tensor category `E` with simple unit, the bimodule endofunctors of `E` from vector
spaces to `E` are `E` itself, so the identity has a division ring of endomorphisms. If a bimodule
category composes with this boundary to vector spaces, as a fibre functor does, whiskering by it
detects the automorphisms of the identity of the boundary.

* `FusionFieldTheory.Colour.exists_witness_detects_vectRegular`: the statement.
-/

universe w

open CategoryTheory Limits MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace TensorCat
  TensorCat.FinBimodCat
open TensorCat.FinTensorCat (vect)

namespace FusionFieldTheory.Colour

variable {k : Type w} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
  (P : TCPresentation k A) {E : FinTensorCat.{w, w, w + 1} k}

omit [PerfectField k] in
/-- The value at the unit is an equivalence from the endofunctors of the regular boundary. -/
theorem exists_evalEquivalence (E : FinTensorCat.{w, w, w + 1} k) :
    ∃ F : (vectRegular E ⟶ vectRegular E) ⥤ E.carrier, F.IsEquivalence ∧
      (F.obj (𝟙 _) = 𝟙_ E.carrier) ∧
      ∀ {f g : vectRegular E ⟶ vectRegular E} (η : f ⟶ g), F.map η = 0 → η = 0 := by
  let F : (vectRegular E ⟶ vectRegular E) ⥤ E.carrier :=
    { obj := fun f => f.toFunctor.obj (𝟙_ E.carrier)
      map := fun η => η.1.app (𝟙_ E.carrier) }
  have hu := fun {f g : vectRegular E ⟶ vectRegular E} φ =>
    Boundary.existsUnique_hom_of_obj_unit (f := f) (g := g) φ
  have hf : F.Full := ⟨fun φ => ⟨(hu φ).exists.choose, (hu φ).exists.choose_spec⟩⟩
  have hF : F.Faithful := ⟨fun {f g η θ} h => (hu (F.map θ)).unique h rfl⟩
  have : F.EssSurj := ⟨fun b => by
    obtain ⟨f, ⟨i⟩⟩ := Boundary.exists_obj_unit (E := E) (N := vectRegular E) b
    exact ⟨f, ⟨i⟩⟩⟩
  exact ⟨F, { }, rfl, fun {f g} η h => hF.map_injective (h.trans rfl)⟩

/-- **Whiskering the regular boundary by a module of rank one detects automorphisms.** -/
theorem exists_witness_detects_vectRegular (hE : Simple (𝟙_ E.carrier))
    {N : FinBimodCat k E (vect k)}
    (c : FinBimodCat.Composite (vectRegular E) N (FinBimodCat.regular (vect k))) :
    ∃ t : ((A.obj (1 : ℕ)).compSpace (P.obj (vect k)) (P.obj E) (P.obj (vect k))).Obj,
      IsEquivalentObj (oneHom (A.obj (1 : ℕ)) (P.obj (vect k)) (P.obj E))
        (objMap ((A.obj (1 : ℕ)).compFirst _ _ _) t) (P.one (vectRegular E)) ∧
      IsEquivalentObj (oneHom (A.obj (1 : ℕ)) (P.obj E) (P.obj (vect k)))
        (objMap ((A.obj (1 : ℕ)).compSecond _ _ _) t) (P.one N) ∧
      IsEquivalentObj (oneHom (A.obj (1 : ℕ)) (P.obj (vect k)) (P.obj (vect k)))
        (objMap ((A.obj (1 : ℕ)).compComposite _ _ _) t)
        (P.one (FinBimodCat.regular (vect k))) ∧
      ∀ γ : (hoCat.mk (((A.obj (1 : ℕ)).compSpace (P.obj (vect k)) (P.obj E)
            (P.obj (vect k))).idHom t) :
          hoCat (((A.obj (1 : ℕ)).compSpace (P.obj (vect k)) (P.obj E)
            (P.obj (vect k))).homSpace t t)) ≅
          hoCat.mk (((A.obj (1 : ℕ)).compSpace (P.obj (vect k)) (P.obj E)
            (P.obj (vect k))).idHom t),
        (hoCat.map (homSpaceMap ((A.obj (1 : ℕ)).compSecond (P.obj (vect k)) (P.obj E)
            (P.obj (vect k))) t t)).map γ.hom = 𝟙 _ →
        (hoCat.map (homSpaceMap ((A.obj (1 : ℕ)).compComposite (P.obj (vect k)) (P.obj E)
            (P.obj (vect k))) t t)).map γ.hom = 𝟙 _ →
          γ.hom = 𝟙 _ := by
  let M : FinBimodCat k (vect k) E := vectRegular E
  obtain ⟨F, hF, hF₁, hF₀⟩ := exists_evalEquivalence E
  have := E.isFiniteAbelian.abelian
  have : HasFiniteBiproducts E.carrier := Abelian.hasFiniteBiproducts
  have : HasBinaryProducts (M ⟶ M) := Adjunction.hasLimitsOfShape_of_equivalence F
  have : HasBinaryBiproducts (M ⟶ M) := HasBinaryBiproducts.of_hasBinaryProducts
  obtain ⟨z, hz⟩ := HasZeroObject.zero (C := E.carrier)
  have : HasZeroObject (M ⟶ M) := ((IsZero.iff_id_eq_zero _).2
    (hF₀ _ ((F.map_id _).trans ((hz.of_iso (F.objObjPreimageIso z)).eq_of_src _ _)))).hasZeroObject
  have hdiv : ∀ a : 𝟙 M ⟶ 𝟙 M, a ≠ 0 → IsIso a := fun a ha => by
    have : Simple (F.obj (𝟙 M)) := by rw [hF₁]; exact hE
    have := isIso_of_hom_simple (fun h => ha (hF₀ a h) : F.map a ≠ 0)
    exact isIso_of_reflects_iso a F
  let e := c.endProdUnit
  have := isEquivalence_evalUnit_vect (k := k) (FinBimodCat.regular (vect k))
  let U := evalUnit (FinBimodCat.regular (vect k))
  refine exists_witness_detects P c hdiv (fun h => ?_) fun a b => ?_
  · have h1 : 𝟙 (𝟙 (FinBimodCat.regular (vect k))) = 0 := by
      simpa using congrArg (fun x => e.hom ≫ x ≫ e.inv) h
    have h2 : (LinearMap.id : k →ₗ[k] k) = 0 := congrArg
      (fun η : 𝟙 (FinBimodCat.regular (vect k)) ⟶ 𝟙 (FinBimodCat.regular (vect k)) =>
        (show 𝟙_ (FGModuleCat k) ⟶ 𝟙_ (FGModuleCat k) from U.map η).hom.hom) h1
    exact one_ne_zero (LinearMap.congr_fun h2 1)
  · have key : ∀ x y : 𝟙 (FinBimodCat.regular (vect k)) ⟶ 𝟙 (FinBimodCat.regular (vect k)),
        x ≫ y = y ≫ x := fun x y => U.map_injective <| by
      rw [U.map_comp, U.map_comp]
      exact FGModuleCat.hom_ext (LinearMap.ext_ring (by
        let f : k →ₗ[k] k :=
          (show 𝟙_ (FGModuleCat k) ⟶ 𝟙_ (FGModuleCat k) from U.map x).hom.hom
        let g : k →ₗ[k] k :=
          (show 𝟙_ (FGModuleCat k) ⟶ 𝟙_ (FGModuleCat k) from U.map y).hom.hom
        change g (f 1) = f (g 1)
        conv_lhs => rw [← mul_one (f 1), ← smul_eq_mul, g.map_smul]
        conv_rhs => rw [← mul_one (g 1), ← smul_eq_mul, f.map_smul]
        simp [mul_comm]))
    have := key (e.hom ≫ a ≫ e.inv) (e.hom ≫ b ≫ e.inv)
    simp only [Category.assoc, Iso.inv_hom_id_assoc, cancel_epi] at this
    exact (cancel_mono e.inv).1 (by simpa using this)

end FusionFieldTheory.Colour
