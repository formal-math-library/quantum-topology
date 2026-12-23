import Canon.Lemmas.HigherCat.ContractibleDiagonal
import Canon.Lemmas.HigherCat.HomotopyPullback
import Canon.Lemmas.CobordismGeneral.Localisation.SmallUniverse
import Canon.Other.Proofs.Lemmas.HigherCategory.Diagram.Ulift
import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Comparison.UliftWeakEquivalence

/-!
# Spaces of a larger universe with small sets of simplices

The lift of simplicial sets to a larger universe commutes with path spaces and homotopy fibre
products, and reflects Kan complexes, weak equivalences and homotopy pullback squares.

## Main results

* `CobordismLurie.AnyUniverse.hoPullbackUliftIso`
* `CobordismLurie.AnyUniverse.isWeakEquivalence_of_uliftFunctor_map`
* `CobordismLurie.AnyUniverse.isHomotopyPullback_of_uliftFunctor`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  HigherCat

noncomputable section

namespace CobordismLurie.AnyUniverse

/-- Lifting simplicial sets to a larger universe is fully faithful. -/
def uliftFunctorFullyFaithful : (SSet.uliftFunctor.{u, 0}).FullyFaithful :=
  fullyFaithfulULiftFunctor.{u, 0}.whiskeringRight SimplexCategoryᵒᵖ

/-- A map out of a lifted space is an isomorphism when composition with it is bijective on maps
out of small simplicial sets. -/
theorem isIso_of_bijective_map_comp {A : SSet.{0}} {B : SSet.{u}}
    (t : SSet.uliftFunctor.{u}.obj A ⟶ B)
    (h : ∀ K : SSet.{0}, Function.Bijective fun g : K ⟶ A ↦ SSet.uliftFunctor.{u}.map g ≫ t) :
    IsIso t := by
  have : ∀ m, IsIso (t.app m) := fun m ↦ by
    induction m using Opposite.rec with
    | op m =>
      induction m using SimplexCategory.rec with
      | _ m =>
        rw [isIso_iff_bijective]
        have key : ∀ x : A _⦋m⦌, t.app (op ⦋m⦌) ⟨x⟩ = SSet.yonedaEquiv
            ((SSet.stdSimplexUliftIso.{u} m).inv ≫
              SSet.uliftFunctor.{u}.map (SSet.yonedaEquiv.symm x) ≫ t) := by
          intro x
          refine congrArg (t.app (op ⦋m⦌)) (ULift.ext _ _ ?_)
          exact (SSet.yonedaEquiv.apply_symm_apply x).symm
        constructor
        · intro a b hab
          have hab' := (key a.down).symm.trans (hab.trans (key b.down))
          exact ULift.ext _ _ (SSet.yonedaEquiv.symm.injective
            ((h _).1 ((cancel_epi _).1 (SSet.yonedaEquiv.injective hab'))))
        · intro b
          obtain ⟨g, hg⟩ := (h _).2 ((SSet.stdSimplexUliftIso.{u} m).hom ≫
            SSet.yonedaEquiv.symm b)
          refine ⟨⟨SSet.yonedaEquiv g⟩, (key _).trans ?_⟩
          rw [Equiv.symm_apply_apply, show SSet.uliftFunctor.{u}.map g ≫ t = _ from hg,
            Iso.inv_hom_id_assoc, Equiv.apply_symm_apply]
  exact NatIso.isIso_of_isIso_app t

section PathSpace

/-- The lifted cylinder is the cylinder of the lift. -/
def intervalTensorUliftIso (K : SSet.{0}) : (Δ[1] : SSet.{u}) ⊗ SSet.uliftFunctor.{u}.obj K ≅
    SSet.uliftFunctor.{u}.obj (Δ[1] ⊗ K) :=
  tensorIso (SSet.stdSimplexUliftIso 1).symm (Iso.refl _) ≪≫ (SSet.tensorUliftIso _ _).symm

/-- The comparison of the lifted path space with the path space of the lift. -/
def pathUlift (Z : SSet.{0}) : SSet.uliftFunctor.{u}.obj (pathSpace Z) ⟶
    pathSpace (SSet.uliftFunctor.{u}.obj Z) :=
  curry ((intervalTensorUliftIso _).hom ≫ SSet.uliftFunctor.{u}.map ((ihom.ev Δ[1]).app Z))

/-- A lifted family of paths, as a map out of a cylinder. -/
theorem uncurry_map_comp_pathUlift {K Z : SSet.{0}} (g : K ⟶ pathSpace Z) :
    uncurry (SSet.uliftFunctor.{u}.map g ≫ pathUlift.{u} Z) = (intervalTensorUliftIso K).hom ≫
      SSet.uliftFunctor.{u}.map (uncurry g) := by
  rw [uncurry_natural_left, pathUlift, uncurry_curry, MonoidalClosed.uncurry_eq, Functor.map_comp]
  rfl

/-- The lifted families of paths are the families of paths of the lift. -/
theorem bijective_map_comp_pathUlift (K Z : SSet.{0}) :
    Function.Bijective fun g : K ⟶ pathSpace Z ↦ SSet.uliftFunctor.{u}.map g ≫ pathUlift.{u} Z := by
  refine ⟨fun g g' h ↦ uncurry_injective (uliftFunctorFullyFaithful.{u}.map_injective
    ((cancel_epi (intervalTensorUliftIso K).hom).1 ?_)), fun φ ↦ ?_⟩
  · rw [← uncurry_map_comp_pathUlift, ← uncurry_map_comp_pathUlift]
    exact congrArg uncurry h
  · refine ⟨curry (uliftFunctorFullyFaithful.{u}.preimage
      ((intervalTensorUliftIso K).inv ≫ uncurry φ)), uncurry_injective ?_⟩
    rw [uncurry_map_comp_pathUlift, uncurry_curry, Functor.FullyFaithful.map_preimage,
      Iso.hom_inv_id_assoc]

/-- The comparison of path spaces is compatible with evaluation at the ends. -/
theorem pathUlift_ev (Z : SSet.{0}) (i : Fin 2) :
    pathUlift.{u} Z ≫ pathSpace.ev (SSet.uliftFunctor.{u}.obj Z) i =
      SSet.uliftFunctor.{u}.map (pathSpace.ev Z i) := by
  rw [pathSpace.comp_ev, pathUlift, uncurry_curry]
  rfl

/-- The comparison of path spaces is natural. -/
theorem map_pathUlift {Z Z' : SSet.{0}} (γ : Z ⟶ Z') :
    SSet.uliftFunctor.{u}.map ((ihom Δ[1]).map γ) ≫ pathUlift.{u} Z' =
      pathUlift.{u} Z ≫ (ihom Δ[1]).map (SSet.uliftFunctor.{u}.map γ) := by
  apply uncurry_injective
  rw [uncurry_map_comp_pathUlift, uncurry_natural_right, pathUlift, uncurry_curry, Category.assoc,
    ← Functor.map_comp, MonoidalClosed.uncurry_eq, ihom.ev_naturality]

/-- The comparison of path spaces is compatible with constant paths. -/
theorem const_pathUlift (Z : SSet.{0}) :
    SSet.uliftFunctor.{u}.map (pathSpace.const Z) ≫ pathUlift.{u} Z =
      pathSpace.const (SSet.uliftFunctor.{u}.obj Z) := by
  apply uncurry_injective
  rw [uncurry_map_comp_pathUlift, pathSpace.const, pathSpace.const, uncurry_curry, uncurry_curry]
  rfl

end PathSpace

section HoPullback

variable {W X Y Z X' Y' Z' : SSet.{0}} (f : X ⟶ Z) (g : Y ⟶ Z)

/-- The comparison of the lifted homotopy fibre product with that of the lifts. -/
def hoPullbackUlift : SSet.uliftFunctor.{u}.obj (hoPullback f g) ⟶
    hoPullback (SSet.uliftFunctor.{u}.map f) (SSet.uliftFunctor.{u}.map g) :=
  hoPullback.mk (SSet.uliftFunctor.{u}.map (hoPullback.fst f g))
    (SSet.uliftFunctor.{u}.map (hoPullback.snd f g))
    (SSet.uliftFunctor.{u}.map (hoPullback.path f g) ≫ pathUlift Z)
    (by rw [Category.assoc, pathUlift_ev, ← Functor.map_comp, ← Functor.map_comp,
      hoPullback.condition₀])
    (by rw [Category.assoc, pathUlift_ev, ← Functor.map_comp, ← Functor.map_comp,
      hoPullback.condition₁])

/-- The comparison of homotopy fibre products is an isomorphism. -/
theorem isIso_hoPullbackUlift : IsIso (hoPullbackUlift.{u} f g) := by
  refine isIso_of_bijective_map_comp _ fun K ↦ ⟨fun p q h ↦ ?_, fun φ ↦ ?_⟩
  · refine hoPullback.hom_ext (uliftFunctorFullyFaithful.{u}.map_injective ?_)
      (uliftFunctorFullyFaithful.{u}.map_injective ?_)
      ((bijective_map_comp_pathUlift.{u} K Z).1 ?_)
    · simpa [hoPullbackUlift] using h =≫ hoPullback.fst _ _
    · simpa [hoPullbackUlift] using h =≫ hoPullback.snd _ _
    · simpa [hoPullbackUlift] using h =≫ hoPullback.path _ _
  · obtain ⟨p, hp⟩ := (bijective_map_comp_pathUlift.{u} K Z).2 (φ ≫ hoPullback.path _ _)
    refine ⟨hoPullback.mk (uliftFunctorFullyFaithful.{u}.preimage (φ ≫ hoPullback.fst _ _))
      (uliftFunctorFullyFaithful.{u}.preimage (φ ≫ hoPullback.snd _ _)) p ?_ ?_,
      hoPullback.hom_ext ?_ ?_ ?_⟩
    · refine uliftFunctorFullyFaithful.{u}.map_injective ?_
      rw [Functor.map_comp, Functor.map_comp, Functor.FullyFaithful.map_preimage, Category.assoc,
        hoPullback.condition₀, ← reassoc_of% hp, pathUlift_ev]
    · refine uliftFunctorFullyFaithful.{u}.map_injective ?_
      rw [Functor.map_comp, Functor.map_comp, Functor.FullyFaithful.map_preimage, Category.assoc,
        hoPullback.condition₁, ← reassoc_of% hp, pathUlift_ev]
    · simp [hoPullbackUlift, ← Functor.map_comp]
    · simp [hoPullbackUlift, ← Functor.map_comp]
    · rw [hoPullbackUlift, Category.assoc, hoPullback.mk_path, ← Functor.map_comp_assoc,
        hoPullback.mk_path]
      exact hp

/-- The homotopy fibre product commutes with the lift to a larger universe. -/
def hoPullbackUliftIso : SSet.uliftFunctor.{u}.obj (hoPullback f g) ≅
    hoPullback (SSet.uliftFunctor.{u}.map f) (SSet.uliftFunctor.{u}.map g) :=
  @asIso _ _ _ _ (hoPullbackUlift f g) (isIso_hoPullbackUlift f g)

variable {f g}

/-- The comparison of homotopy fibre products is natural in the cospan. -/
@[reassoc]
theorem map_hoPullbackUlift {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'} (α : X ⟶ X') (β : Y ⟶ Y')
    (γ : Z ⟶ Z') (hf : f ≫ γ = α ≫ f') (hg : g ≫ γ = β ≫ g') :
    SSet.uliftFunctor.{u}.map (hoPullback.map α β γ hf hg) ≫ hoPullbackUlift f' g' =
      hoPullbackUlift f g ≫ hoPullback.map (SSet.uliftFunctor.{u}.map α)
        (SSet.uliftFunctor.{u}.map β) (SSet.uliftFunctor.{u}.map γ)
        (by rw [← Functor.map_comp, ← Functor.map_comp, hf])
        (by rw [← Functor.map_comp, ← Functor.map_comp, hg]) := by
  refine hoPullback.hom_ext ?_ ?_ ?_
  · simp [hoPullbackUlift, ← Functor.map_comp]
  · simp [hoPullbackUlift, ← Functor.map_comp]
  · rw [Category.assoc, Category.assoc, hoPullback.map_path, hoPullbackUlift, hoPullbackUlift,
      hoPullback.mk_path, hoPullback.mk_path_assoc, ← Functor.map_comp_assoc, hoPullback.map_path,
      Functor.map_comp_assoc, map_pathUlift, Category.assoc]

/-- The comparison of homotopy fibre products carries the lifted map of a square to the map of the
lifted square. -/
theorem map_lift_hoPullbackUlift {a : W ⟶ X} {b : W ⟶ Y} (w : a ≫ f = b ≫ g) :
    SSet.uliftFunctor.{u}.map (hoPullback.lift w) ≫ hoPullbackUlift.{u} f g =
      hoPullback.lift (a := SSet.uliftFunctor.{u}.map a) (b := SSet.uliftFunctor.{u}.map b)
        (by rw [← Functor.map_comp, ← Functor.map_comp, w]) := by
  refine hoPullback.hom_ext ?_ ?_ ?_
  · simp [hoPullbackUlift, ← Functor.map_comp]
  · simp [hoPullbackUlift, ← Functor.map_comp]
  · rw [hoPullback.lift_path, hoPullbackUlift, Category.assoc, hoPullback.mk_path,
      ← Functor.map_comp_assoc, hoPullback.lift_path, Functor.map_comp, Functor.map_comp,
      Category.assoc, Category.assoc, const_pathUlift]

end HoPullback

section Reflection

/-- The lift to a larger universe reflects Kan complexes. -/
theorem kanComplex_of_uliftFunctor (X : SSet.{0}) [SSet.KanComplex (SSet.uliftFunctor.{u}.obj X)] :
    SSet.KanComplex X := by
  rw [SSet.KanComplex.iff]
  intro n i f hf
  let g : ∀ (j : Fin (n + 2)) (_ : j ≠ i), Δ[n] ⟶ SSet.uliftFunctor.{u}.obj X := fun j hj ↦
    SSet.yonedaEquiv.symm (⟨SSet.yonedaEquiv (f j hj)⟩ : (SSet.uliftFunctor.{u}.obj X) _⦋n⦌)
  have hg : SSet.horn.IsCompatible g := by
    cases n with
    | zero => trivial
    | succ n =>
      intro j k hj hk hjk
      apply SSet.yonedaEquiv.injective
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp]
      refine (congrArg _ (Equiv.apply_symm_apply SSet.yonedaEquiv _)).trans
        (Eq.trans ?_ (congrArg _ (Equiv.apply_symm_apply SSet.yonedaEquiv _)).symm)
      have := congrArg SSet.yonedaEquiv (hf j k hj hk hjk)
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp] at this
      exact congrArg ULift.up this
  obtain ⟨φ, hφ⟩ := SSet.KanComplex.iff.1 inferInstance g hg
  refine ⟨SSet.yonedaEquiv.symm (SSet.yonedaEquiv φ).down, fun j hj ↦ ?_⟩
  apply SSet.yonedaEquiv.injective
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
  have := congrArg SSet.yonedaEquiv (hφ j hj)
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp] at this
  exact congrArg ULift.down (this.trans (Equiv.apply_symm_apply SSet.yonedaEquiv _))

/-- Maps of small simplicial sets are homotopic exactly when their lifts are. -/
theorem homotopyClass_mk_map_eq_iff {K W : SSet.{0}} (a b : K ⟶ W) :
    HomotopyClass.mk (SSet.uliftFunctor.{u}.map a) =
        HomotopyClass.mk (SSet.uliftFunctor.{u}.map b) ↔
      HomotopyClass.mk a = HomotopyClass.mk b := by
  let c : SSet.uliftFunctor.{u}.obj (K ⊗ Δ[1]) ≅ SSet.uliftFunctor.{u}.obj K ⊗ Δ[1] :=
    SSet.tensorUliftIso _ _ ≪≫ tensorIso (Iso.refl _) (SSet.stdSimplexUliftIso 1)
  have h₀ : SSet.uliftFunctor.{u}.map (SSet.ι₀ : K ⟶ K ⊗ Δ[1]) ≫ c.hom = SSet.ι₀ := rfl
  have h₁ : SSet.uliftFunctor.{u}.map (SSet.ι₁ : K ⟶ K ⊗ Δ[1]) ≫ c.hom = SSet.ι₁ := rfl
  constructor
  · let d : HomotopyClass (SSet.uliftFunctor.{u}.obj K) (SSet.uliftFunctor.{u}.obj W) →
        HomotopyClass K W :=
      Quot.lift (fun g ↦ HomotopyClass.mk (uliftFunctorFullyFaithful.{u}.preimage g)) <| by
        rintro g g' ⟨H⟩
        refine HomotopyClass.mk_eq_of_homotopy (homotopyOfEnds
          (uliftFunctorFullyFaithful.{u}.preimage (c.hom ≫ H.h)) ?_ ?_)
        · refine uliftFunctorFullyFaithful.{u}.map_injective ?_
          rw [Functor.map_comp, Functor.FullyFaithful.map_preimage,
            Functor.FullyFaithful.map_preimage, reassoc_of% h₀, H.h₀]
        · refine uliftFunctorFullyFaithful.{u}.map_injective ?_
          rw [Functor.map_comp, Functor.FullyFaithful.map_preimage,
            Functor.FullyFaithful.map_preimage, reassoc_of% h₁, H.h₁]
    intro h
    simpa [d, HomotopyClass.mk, Functor.FullyFaithful.preimage_map] using congrArg d h
  · intro h
    refine Quot.eqvGen_sound ?_
    refine (HomotopyClass.mk_eq_mk_iff.1 h).rec (fun x y ⟨H⟩ ↦ .rel _ _ ⟨homotopyOfEnds
      (c.inv ≫ SSet.uliftFunctor.{u}.map H.h) ?_ ?_⟩) (fun _ ↦ .refl _) (fun _ _ _ h ↦ .symm _ _ h)
      (fun _ _ _ _ _ h h' ↦ .trans _ _ _ h h')
    · rw [← h₀, Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp, H.h₀]
    · rw [← h₁, Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp, H.h₁]

/-- The lift to a larger universe reflects weak equivalences. -/
theorem isWeakEquivalence_of_uliftFunctor_map {A B : SSet.{0}} {f : A ⟶ B}
    (h : IsWeakEquivalence (SSet.uliftFunctor.{u}.map f)) : IsWeakEquivalence f := by
  intro W _
  have := CobordismGeneral.Localisation.kanComplex_ulift.{u} W
  refine ⟨fun x y hxy ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := HomotopyClass.mk_surjective x
    obtain ⟨b, rfl⟩ := HomotopyClass.mk_surjective y
    refine (homotopyClass_mk_map_eq_iff.{u} a b).1 ((h (SSet.uliftFunctor.{u}.obj W)).1 ?_)
    rw [HomotopyClass.precomp_mk, HomotopyClass.precomp_mk, ← Functor.map_comp, ← Functor.map_comp]
    exact (homotopyClass_mk_map_eq_iff.{u} _ _).2 hxy
  · obtain ⟨a, rfl⟩ := HomotopyClass.mk_surjective z
    obtain ⟨y, hy⟩ :=
      (h (SSet.uliftFunctor.{u}.obj W)).2 (HomotopyClass.mk (SSet.uliftFunctor.{u}.map a))
    obtain ⟨b, rfl⟩ := HomotopyClass.mk_surjective y
    obtain ⟨b, rfl⟩ := uliftFunctorFullyFaithful.{u}.map_surjective b
    refine ⟨HomotopyClass.mk b, (homotopyClass_mk_map_eq_iff.{u} _ _).1 ?_⟩
    rw [Functor.map_comp]
    exact hy

/-- The lift to a larger universe reflects homotopy pullback squares of Kan complexes. -/
theorem isHomotopyPullback_of_uliftFunctor {W X Y Z : SSet.{0}} [SSet.KanComplex X]
    [SSet.KanComplex Y] [SSet.KanComplex Z] {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsHomotopyPullback (SSet.uliftFunctor.{u}.map a) (SSet.uliftFunctor.{u}.map b)
      (SSet.uliftFunctor.{u}.map f) (SSet.uliftFunctor.{u}.map g)) :
    IsHomotopyPullback a b f g := by
  have := CobordismGeneral.Localisation.kanComplex_ulift.{u} X
  have := CobordismGeneral.Localisation.kanComplex_ulift.{u} Y
  have := CobordismGeneral.Localisation.kanComplex_ulift.{u} Z
  have w : a ≫ f = b ≫ g := uliftFunctorFullyFaithful.{u}.map_injective
    (by simpa only [Functor.map_comp] using h.w)
  refine .of_isWeakEquivalence_lift w (isWeakEquivalence_of_uliftFunctor_map.{u}
    (IsWeakEquivalence.of_comp_right (isWeakEquivalence_of_isIso (hoPullbackUliftIso f g).hom) ?_))
  change IsWeakEquivalence (SSet.uliftFunctor.{u}.map _ ≫ hoPullbackUlift f g)
  rw [map_lift_hoPullbackUlift]
  exact h.isWeakEquivalence_lift

/-- The lift to a larger universe keeps homotopy pullback squares of Kan complexes. -/
theorem isHomotopyPullback_uliftFunctor {W X Y Z : SSet.{0}} [SSet.KanComplex X]
    [SSet.KanComplex Y] [SSet.KanComplex Z] {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsHomotopyPullback a b f g) :
    IsHomotopyPullback (SSet.uliftFunctor.{u}.map a) (SSet.uliftFunctor.{u}.map b)
      (SSet.uliftFunctor.{u}.map f) (SSet.uliftFunctor.{u}.map g) := by
  have := CobordismGeneral.Localisation.kanComplex_ulift.{u} X
  have := CobordismGeneral.Localisation.kanComplex_ulift.{u} Y
  have := CobordismGeneral.Localisation.kanComplex_ulift.{u} Z
  refine .of_isWeakEquivalence_lift (by rw [← Functor.map_comp, ← Functor.map_comp, h.w]) ?_
  rw [← map_lift_hoPullbackUlift h.w]
  exact (CobordismGeneral.Localisation.isWeakEquivalence_uliftFunctor_map
    h.isWeakEquivalence_lift).comp (isWeakEquivalence_of_isIso (hoPullbackUliftIso f g).hom)

end Reflection

end CobordismLurie.AnyUniverse

end
