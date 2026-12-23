import Canon.Lemmas.ComplementaryLemmas.UpperShriek.Unique

/-!
# D-crystals do not depend on the system of exceptional inverse images

Two systems of exceptional inverse images are isomorphic by exactly one isomorphism, so they have
the same D-crystals (`crystalEquivalence`).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace ComplementaryLemmas.UpperShriek

variable {k : CommRingCat.{u}} {X : Scheme.{u}} {π : X ⟶ Spec k}

instance {T T' : X.Crystalline π} (φ : T ⟶ T') : IsQuasiFinite φ.hom.ringHom :=
  ⟨φ.hom.quasiFinite, φ.hom.finiteType⟩

variable [IsLocallyNoetherian X] {sh sh' : CommRingCat.UpperShriek.{u}}

/-- The modules of a D-crystal for `sh` form a D-crystal for `sh'`, for comparisons `α` of the
pullbacks that are compatible with composition. -/
def crystalFunctor (α : ∀ {A B : CommRingCat.{u}} [IsNoetherianRing A] (f : A ⟶ B)
    [IsQuasiFinite f], Comparison sh sh' f)
    (hα : ∀ {A B C : CommRingCat.{u}} [IsNoetherianRing A] [IsNoetherianRing B] (f : A ⟶ B)
      (g : B ⟶ C) [IsQuasiFinite f] [IsQuasiFinite g], α (f ≫ g) = (α f).comp (α g)) :
    X.DCrystal sh π ⥤ X.DCrystal sh' π where
  obj M := {
    obj := M.obj
    iso φ := M.iso φ ≪≫ (α φ.hom.ringHom).app _
    iso_comp {T T' T''} φ ψ := by
      refine Iso.ext ((Iso.eq_comp_inv ((pullComp sh' ψ.hom.ringHom φ.hom.ringHom).app
        (M.obj T''))).1 ?_)
      have h1 : (M.iso (φ ≫ ψ)).hom ≫
          (pullComp sh ψ.hom.ringHom φ.hom.ringHom).hom.app (M.obj T'') = (M.iso φ).hom ≫
            (pull sh φ.hom.ringHom).map (M.iso ψ).hom := congrArg Iso.hom (M.iso_comp φ ψ)
      have h2 : (M.iso (φ ≫ ψ)).hom ≫ (α (ψ.hom.ringHom ≫ φ.hom.ringHom)).hom.app (M.obj T'') =
          ((M.iso φ).hom ≫ (α φ.hom.ringHom).hom.app (M.obj T') ≫ (pull sh' φ.hom.ringHom).map
            ((M.iso ψ).hom ≫ (α ψ.hom.ringHom).hom.app (M.obj T''))) ≫
            (pullComp sh' ψ.hom.ringHom φ.hom.ringHom).inv.app (M.obj T'') := by
        rw [hα, Comparison.comp_hom_app, reassoc_of% h1, ← (α φ.hom.ringHom).hom.naturality]
        simp only [Functor.map_comp, Category.assoc]
      exact h2.trans (congrArg (· ≫ _) (Category.assoc _ _ _).symm) }
  map f := ⟨f.app, fun {T T'} φ => by
    have h := (α φ.hom.ringHom).hom.naturality (f.app T')
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (f.naturality φ)).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans (Category.assoc _ _ _).symm)))⟩

/-- The way back and forth leaves a D-crystal as it is. -/
def crystalFunctorCompIso (α : ∀ {A B : CommRingCat.{u}} [IsNoetherianRing A] (f : A ⟶ B)
    [IsQuasiFinite f], Comparison sh sh' f)
    (hα : ∀ {A B C : CommRingCat.{u}} [IsNoetherianRing A] [IsNoetherianRing B] (f : A ⟶ B)
      (g : B ⟶ C) [IsQuasiFinite f] [IsQuasiFinite g], α (f ≫ g) = (α f).comp (α g))
    (β : ∀ {A B : CommRingCat.{u}} [IsNoetherianRing A] (f : A ⟶ B) [IsQuasiFinite f],
      Comparison sh' sh f)
    (hβ : ∀ {A B C : CommRingCat.{u}} [IsNoetherianRing A] [IsNoetherianRing B] (f : A ⟶ B)
      (g : B ⟶ C) [IsQuasiFinite f] [IsQuasiFinite g], β (f ≫ g) = (β f).comp (β g))
    (h : ∀ {A B : CommRingCat.{u}} [IsNoetherianRing A] (f : A ⟶ B) [IsQuasiFinite f],
      α f ≪≫ β f = Iso.refl _) :
    𝟭 (X.DCrystal sh π) ≅ crystalFunctor α hα ⋙ crystalFunctor β hβ :=
  have key (M : X.DCrystal sh π) {T T' : X.Crystalline π} (φ : T ⟶ T') :
      (((crystalFunctor α hα ⋙ crystalFunctor β hβ).obj M).iso φ).hom = (M.iso φ).hom :=
    (Category.assoc _ _ _).trans ((congrArg ((M.iso φ).hom ≫ ·)
      (congr(($(h φ.hom.ringHom)).hom.app (M.obj T')))).trans (Category.comp_id _))
  NatIso.ofComponents (fun M => {
    hom := ⟨fun T => 𝟙 (M.obj T), fun φ => (Category.id_comp _).trans ((key M φ).trans
      ((Category.comp_id _).symm.trans (congrArg _ (CategoryTheory.Functor.map_id _ _).symm)))⟩
    inv := ⟨fun T => 𝟙 (M.obj T), fun φ => (Category.id_comp _).trans ((key M φ).symm.trans
      ((Category.comp_id _).symm.trans (congrArg _ (CategoryTheory.Functor.map_id _ _).symm)))⟩
    hom_inv_id := Scheme.DCrystal.Hom.ext (funext fun _ => Category.comp_id _)
    inv_hom_id := Scheme.DCrystal.Hom.ext (funext fun _ => Category.comp_id _) })
    fun _ => Scheme.DCrystal.Hom.ext (funext fun _ =>
      (Category.comp_id _).trans (Category.id_comp _).symm)

/-- Comparisons between the pullbacks that are compatible with composition give an equivalence of
the categories of D-crystals. -/
def crystalEquivalenceOf (α : ∀ {A B : CommRingCat.{u}} [IsNoetherianRing A] (f : A ⟶ B)
    [IsQuasiFinite f], Comparison sh sh' f)
    (hα : ∀ {A B C : CommRingCat.{u}} [IsNoetherianRing A] [IsNoetherianRing B] (f : A ⟶ B)
      (g : B ⟶ C) [IsQuasiFinite f] [IsQuasiFinite g], α (f ≫ g) = (α f).comp (α g)) :
    X.DCrystal sh π ≌ X.DCrystal sh' π :=
  have hβ {A B C : CommRingCat.{u}} [IsNoetherianRing A] [IsNoetherianRing B] (f : A ⟶ B)
      (g : B ⟶ C) [IsQuasiFinite f] [IsQuasiFinite g] :
      (α (f ≫ g)).symm = Comparison.comp (sh := sh') (sh' := sh) (α f).symm (α g).symm := by
    rw [Comparison.symm_comp, hα]
  .mk (crystalFunctor α hα) (crystalFunctor (fun f => (α f).symm) hβ)
    (crystalFunctorCompIso α hα _ hβ fun f => (α f).self_symm_id)
    (crystalFunctorCompIso _ hβ α hα fun f => (α f).symm_self_id).symm

variable (sh sh') in
/-- Any two systems of exceptional inverse images have the same D-crystals. -/
def crystalEquivalence : X.DCrystal sh π ≌ X.DCrystal sh' π :=
  crystalEquivalenceOf (Comparison.canonical sh sh') Comparison.canonical_comp

end ComplementaryLemmas.UpperShriek
