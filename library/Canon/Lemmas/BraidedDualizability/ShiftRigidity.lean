/-
The associativity constraint of composition determines the identifications of central functors
of the inner presentations.
-/
import Canon.BraidedDualizability.CentralAdjunction
import Canon.Lemmas.BraidedDualizability.CompositeTwist

/-!
# Rigidity of the inner presentations in associated composites

For presentations of the regular central algebra of `A` as its own composite and an
automorphism `θ` of its central functor.

* `BraidedDualizability.aut_left_eq_id_of_isAssociatedComposite`: if an associated quadruple
  stays associated after the twist of `c₂₃` by `θ`, trivial at the pairs `(𝟙, b)`, then `θ` is
  trivial at the pairs `(a, 𝟙)`: the clause on the first balancing sees it.
* `BraidedDualizability.aut_right_eq_id_of_isAssociatedComposite`: the same for `c₁₂` with the
  sides exchanged and the clause on the second balancing.
-/

namespace BraidedDualizability

open CategoryTheory MonoidalCategory PrTensor

open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction

universe u

attribute [local instance] endofunctorMonoidalCategory sectLMonoidal sectRMonoidal

attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction
  CentralAlg.Composite.monoidal

variable {k : Type u} [Field k]

section Shift

variable {A₁ A₂ A₃ : BrTensCat k} {G : CentralAlg A₁ A₂} {H : CentralAlg A₂ A₃}
  {GH : CentralAlg A₁ A₃}

/-- The comparison of a left action on a factor with that on the composite is invertible. -/
theorem isIso_compositeLeftShift (c : CentralAlg.Composite G H GH) (a : A₁.carrier)
    (g : G.carrier) (h : H.carrier) : IsIso (compositeLeftShift c a g h) := by
  have : IsIso (ε H.functor).f :=
    ((Center.forget _).mapIso (Functor.Monoidal.εIso H.functor)).isIso_hom
  have : IsIso (c.centralIso.hom.app (a, 𝟙_ A₃.carrier)) :=
    (c.centralIso.app (a, 𝟙_ A₃.bop.carrier)).isIso_hom
  have h₁ : IsIso ((λ_ h).inv ≫ (ε H.functor).f ▷ h) :=
    IsIso.comp_isIso' inferInstance (whiskerRightIso (asIso (ε H.functor).f) h).isIso_hom
  exact IsIso.comp_isIso' (Functor.map_isIso _ _) (IsIso.comp_isIso'
    (Functor.Monoidal.μIso (Functor.uncurry.obj c.balanced.functor) _ _).isIso_inv
    (whiskerRightIso (asIso (c.centralIso.hom.app (a, 𝟙_ A₃.carrier))) _).isIso_hom)

/-- The comparison of a right action on a factor with that on the composite is invertible. -/
theorem isIso_compositeRightShift (c : CentralAlg.Composite G H GH) (g : G.carrier)
    (h : H.carrier) (a : A₃.carrier) : IsIso (compositeRightShift c g h a) := by
  have : IsIso (ε G.functor).f :=
    ((Center.forget _).mapIso (Functor.Monoidal.εIso G.functor)).isIso_hom
  have : IsIso (c.centralIso.hom.app (𝟙_ A₁.carrier, a)) :=
    (c.centralIso.app (𝟙_ A₁.carrier, (a : A₃.bop.carrier))).isIso_hom
  have h₁ : IsIso ((ρ_ g).inv ≫ g ◁ (ε G.functor).f) :=
    IsIso.comp_isIso' inferInstance (whiskerLeftIso g (asIso (ε G.functor).f)).isIso_hom
  have h₂ : IsIso ((c.balanced.functor.map ((ρ_ g).inv ≫ g ◁ (ε G.functor).f)).app (h ⊙ᵣ a)) :=
    ((c.balanced.functor.mapIso (asIso ((ρ_ g).inv ≫ g ◁ (ε G.functor).f))).app _).isIso_hom
  exact IsIso.comp_isIso' h₂ (IsIso.comp_isIso'
    (Functor.Monoidal.μIso (Functor.uncurry.obj c.balanced.functor) _ _).isIso_inv
    (whiskerLeftIso _ (asIso (c.centralIso.hom.app (𝟙_ A₁.carrier, a)))).isIso_hom)

/-- The twist by `θ` follows the left shift by the component of `θ` at `(a, 𝟙)`. -/
theorem compositeLeftShift_twistComposite (c : CentralAlg.Composite G H GH)
    (θ : GH.functor ≅ GH.functor) [NatTrans.IsMonoidal θ.hom] (a : A₁.carrier) (g : G.carrier)
    (h : H.carrier) :
    compositeLeftShift (twistComposite c θ) a g h =
      compositeLeftShift c a g h ≫
        (θ.hom.app (a, 𝟙_ A₃.bop.carrier)).f ▷ (c.balanced.functor.obj g).obj h :=
  (congrArg (fun t => _ ≫ _ ≫ t) (comp_whiskerRight _ _ _)).trans
    ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm)

/-- The twist by `θ` follows the right shift by the component of `θ` at `(𝟙, a)`. -/
theorem compositeRightShift_twistComposite (c : CentralAlg.Composite G H GH)
    (θ : GH.functor ≅ GH.functor) [NatTrans.IsMonoidal θ.hom] (g : G.carrier) (h : H.carrier)
    (a : A₃.carrier) :
    compositeRightShift (twistComposite c θ) g h a =
      compositeRightShift c g h a ≫
        (c.balanced.functor.obj g).obj h ◁ (θ.hom.app (𝟙_ A₁.carrier, a)).f :=
  (congrArg (fun t => _ ≫ _ ≫ t) (MonoidalCategory.whiskerLeft_comp _ _ _)).trans
    ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm)

end Shift

section Unit

variable {M : Type*} [Category M] [MonoidalCategory M]

/-- An endomorphism is the identity if its whiskering by an object isomorphic to the unit is. -/
theorem eq_id_of_whiskerRight_unit {X Y : M} (i : 𝟙_ M ≅ Y) {t : X ⟶ X} (h : t ▷ Y = 𝟙 _) :
    t = 𝟙 X := by
  have h' : t ▷ 𝟙_ M = 𝟙 _ := by
    refine (cancel_mono (X ◁ i.hom)).1 ?_
    rw [← whisker_exchange, h, Category.comp_id, Category.id_comp]
  rw [MonoidalCategory.whiskerRight_id] at h'
  refine (cancel_mono (ρ_ X).inv).1 ((cancel_epi (ρ_ X).hom).1 ?_)
  simpa using h'

/-- An endomorphism is the identity if an object isomorphic to the unit whiskered with it is. -/
theorem eq_id_of_whiskerLeft_unit {X Y : M} (i : 𝟙_ M ≅ Y) {t : X ⟶ X} (h : Y ◁ t = 𝟙 _) :
    t = 𝟙 X := by
  have h' : 𝟙_ M ◁ t = 𝟙 _ := by
    refine (cancel_mono (i.hom ▷ X)).1 ?_
    rw [whisker_exchange, h, Category.comp_id, Category.id_comp]
  rw [MonoidalCategory.id_whiskerLeft] at h'
  refine (cancel_mono (λ_ X).inv).1 ((cancel_epi (λ_ X).hom).1 ?_)
  simpa using h'

end Unit

variable {A : BrTensCat k}
  {c₁₂ cL c₂₃ cR : CentralAlg.Composite (CentralAlg.regular A) (CentralAlg.regular A)
    (CentralAlg.regular A)}

/-- If an associated quadruple stays associated when the presentation `c₂₃` is twisted by `θ`
with `θ (𝟙, b) = 𝟙`, and `cR` is a left unit constraint, then `θ (a, 𝟙) = 𝟙`. -/
theorem aut_left_eq_id_of_isAssociatedComposite
    (θ : (CentralAlg.regular A).functor ≅ (CentralAlg.regular A).functor)
    [NatTrans.IsMonoidal θ.hom] (hθ : ∀ b : A.bop.carrier, θ.hom.app (𝟙_ A.carrier, b) = 𝟙 _)
    (hu : IsLeftUnitComposite cR) (h₀ : IsAssociatedComposite c₁₂ cL c₂₃ cR)
    (h : IsAssociatedComposite c₁₂ cL (twistComposite c₂₃ θ) cR) (a : A.carrier) :
    θ.hom.app (a, 𝟙_ A.bop.carrier) = 𝟙 _ := by
  obtain ⟨φ₀, n₀, -, -, b₀, b₀', e₀⟩ := h₀
  obtain ⟨φ, n, -, -, b, b', e⟩ := h
  let F := CentralAlg.regular A
  let L (a : A.carrier) : F.carrier := (F.left.obj a).1
  let R (a : A.bop.carrier) : F.carrier := (F.right.obj a).1
  have move : ∀ {f f' g g' x x' : F.carrier}, (f ≅ f') → (g ≅ g') → (x ≅ x') →
      (φ f g x).hom = (φ₀ f g x).hom → (φ f' g' x').hom = (φ₀ f' g' x').hom := by
    intro f f' g g' x x' u v w hfgx
    refine (cancel_epi ((cL.balanced.functor.mapIso
      ((c₁₂.balanced.functor.mapIso u).app g ≪≫ (c₁₂.balanced.functor.obj f').mapIso v)).app x
        ≪≫ (cL.balanced.functor.obj ((c₁₂.balanced.functor.obj f').obj g')).mapIso w).hom).1 ?_
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine (n u.hom v.hom w.hom).trans (Eq.trans ?_ (n₀ u.hom v.hom w.hom).symm)
    exact congrArg (· ≫ _) hfgx
  have h₁ : ∀ z x : F.carrier, (φ z (𝟙_ _) x).hom = (φ₀ z (𝟙_ _) x).hom := by
    intro z x
    refine move (show L z ≅ z from ρ_ z) (Iso.refl _) (show R x ≅ x from λ_ x) ?_
    have ht : (twistComposite c₂₃ θ).centralIso.hom.app (𝟙_ A.carrier, x) =
        c₂₃.centralIso.hom.app (𝟙_ A.carrier, x) :=
      (congrArg (_ ≫ ·) (congrArg Center.Hom.f (hθ x))).trans (Category.comp_id _)
    refine (cancel_mono ((cR.balanced.functor.obj (L z)).mapIso
        ((c₂₃.balanced.functor.mapIso
            ((Center.forget _).mapIso (Functor.Monoidal.εIso F.functor))).app (R x) ≪≫
          c₂₃.centralIso.app (𝟙_ A.carrier, x)) ≪≫ cR.centralIso.app (z, x)).hom).1 ?_
    exact ((e (z, x)).trans (congrArg (fun t => _ ≫ (cR.balanced.functor.obj _).map (_ ≫ t) ≫ _)
      ht)).symm.trans (e₀ (z, x))
  have h₂ : ∀ z y x : F.carrier, (φ z y x).hom = (φ₀ z y x).hom := by
    intro z y x
    refine move (Iso.refl _) (λ_ (R y) ≪≫ (show R y ≅ y from λ_ y)) (Iso.refl x) ?_
    refine (cancel_mono ((cR.balanced.functor.obj z).mapIso
      (c₂₃.balanced.balancing (𝟙_ A.carrier) y x)).hom).1 ?_
    refine (b' z (𝟙_ A.carrier) y x).symm.trans (Eq.trans ?_ (b₀' z (𝟙_ A.carrier) y x))
    exact congrArg (fun t => _ ≫ _ ≫ t) (h₁ _ _)
  let X := (c₂₃.balanced.functor.obj (𝟙_ F.carrier)).obj (𝟙_ F.carrier)
  let t := (θ.hom.app (a, 𝟙_ A.bop.carrier)).f
  let j := (cR.balanced.functor.obj (𝟙_ F.carrier))
  have hS := isIso_compositeLeftShift c₂₃ a (𝟙_ F.carrier) (𝟙_ F.carrier)
  have ht : j.map (t ▷ X) = 𝟙 _ := by
    have e₁ := (b (𝟙_ A.carrier) a (𝟙_ A.carrier) (𝟙_ A.carrier)).trans
      ((congrArg (· ≫ _) (h₂ _ _ _)).trans (b₀ _ a _ _).symm)
    have e₂ := (cancel_epi ((cL.balanced.functor.mapIso
      (c₁₂.balanced.balancing (𝟙_ A.carrier) a (𝟙_ A.carrier))).app (𝟙_ A.carrier)).hom).1 e₁
    have e₃ := (cancel_epi (φ₀ _ _ _).hom).1 ((congrArg (· ≫ _) (h₂ _ _ _).symm).trans e₂)
    refine (cancel_epi (j.map (compositeLeftShift c₂₃ a (𝟙_ _) (𝟙_ _)))).1 ?_
    refine (j.map_comp _ _).symm.trans ?_
    exact ((congrArg j.map (compositeLeftShift_twistComposite c₂₃ θ a _ _)).symm.trans e₃).trans
      (Category.comp_id _).symm
  obtain ⟨ψ, nψ, -⟩ := hu
  have hX : t ▷ X = 𝟙 _ := (cancel_epi (ψ _).hom).1
    ((nψ _).symm.trans ((congrArg (· ≫ _) ht).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm)))
  exact Center.Hom.ext (eq_id_of_whiskerRight_unit
    (Functor.Monoidal.εIso (Functor.uncurry.obj c₂₃.balanced.functor)) hX)

/-- If an associated quadruple stays associated when the presentation `c₁₂` is twisted by `θ`
with `θ (a, 𝟙) = 𝟙`, and `cL` is a right unit constraint, then `θ (𝟙, b) = 𝟙`. -/
theorem aut_right_eq_id_of_isAssociatedComposite
    (θ : (CentralAlg.regular A).functor ≅ (CentralAlg.regular A).functor)
    [NatTrans.IsMonoidal θ.hom] (hθ : ∀ a : A.carrier, θ.hom.app (a, 𝟙_ A.bop.carrier) = 𝟙 _)
    (hu : IsRightUnitComposite cL) (h₀ : IsAssociatedComposite c₁₂ cL c₂₃ cR)
    (h : IsAssociatedComposite (twistComposite c₁₂ θ) cL c₂₃ cR) (a : A.bop.carrier) :
    θ.hom.app (𝟙_ A.carrier, a) = 𝟙 _ := by
  obtain ⟨φ₀, n₀, -, -, b₀, b₀', e₀⟩ := h₀
  obtain ⟨φ, n, -, -, b, b', e⟩ := h
  let F := CentralAlg.regular A
  let L (a : A.carrier) : F.carrier := (F.left.obj a).1
  let R (a : A.bop.carrier) : F.carrier := (F.right.obj a).1
  have move : ∀ {f f' g g' x x' : F.carrier}, (f ≅ f') → (g ≅ g') → (x ≅ x') →
      (φ f g x).hom = (φ₀ f g x).hom → (φ f' g' x').hom = (φ₀ f' g' x').hom := by
    intro f f' g g' x x' u v w hfgx
    refine (cancel_epi ((cL.balanced.functor.mapIso
      ((c₁₂.balanced.functor.mapIso u).app g ≪≫ (c₁₂.balanced.functor.obj f').mapIso v)).app x
        ≪≫ (cL.balanced.functor.obj ((c₁₂.balanced.functor.obj f').obj g')).mapIso w).hom).1 ?_
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine (n u.hom v.hom w.hom).trans (Eq.trans ?_ (n₀ u.hom v.hom w.hom).symm)
    exact congrArg (· ≫ _) hfgx
  have h₁ : ∀ z x : F.carrier, (φ z (𝟙_ _) x).hom = (φ₀ z (𝟙_ _) x).hom := by
    intro z x
    refine move (show L z ≅ z from ρ_ z) (Iso.refl _) (show R x ≅ x from λ_ x) ?_
    have ht : (twistComposite c₁₂ θ).centralIso.hom.app (z, 𝟙_ A.carrier) =
        c₁₂.centralIso.hom.app (z, 𝟙_ A.carrier) :=
      (congrArg (_ ≫ ·) (congrArg Center.Hom.f (hθ z))).trans (Category.comp_id _)
    refine (cancel_mono ((cR.balanced.functor.obj (L z)).mapIso
        ((c₂₃.balanced.functor.mapIso
            ((Center.forget _).mapIso (Functor.Monoidal.εIso F.functor))).app (R x) ≪≫
          c₂₃.centralIso.app (𝟙_ A.carrier, x)) ≪≫ cR.centralIso.app (z, x)).hom).1 ?_
    exact ((congrArg (fun t => (cL.balanced.functor.map (_ ≫ t)).app _ ≫ _) ht).symm.trans
      (e (z, x))).symm.trans (e₀ (z, x))
  have h₂ : ∀ z y x : F.carrier, (φ z y x).hom = (φ₀ z y x).hom := by
    intro z y x
    refine move (Iso.refl z) (ρ_ (L y) ≪≫ (show L y ≅ y from ρ_ y)) (Iso.refl x) ?_
    have := isIso_compositeLeftShift c₂₃ y (𝟙_ A.carrier) x
    refine (cancel_mono ((cR.balanced.functor.obj z).map
      (compositeLeftShift c₂₃ y (𝟙_ A.carrier) x))).1 ?_
    refine (cancel_epi ((cL.balanced.functor.mapIso
      (c₁₂.balanced.balancing z y (𝟙_ A.carrier))).app x).hom).1 ?_
    refine (b z y (𝟙_ A.carrier) x).trans (Eq.trans ?_ (b₀ z y (𝟙_ A.carrier) x).symm)
    exact congrArg (· ≫ _) (h₁ _ _)
  let X := (c₁₂.balanced.functor.obj (𝟙_ F.carrier)).obj (𝟙_ F.carrier)
  let t := (θ.hom.app (𝟙_ A.carrier, a)).f
  have hS := isIso_compositeRightShift c₁₂ (𝟙_ F.carrier) (𝟙_ F.carrier) a
  have ht : (cL.balanced.functor.map (X ◁ t)).app (𝟙_ F.carrier) = 𝟙 _ := by
    have e₁ := ((congrArg (fun s => _ ≫ _ ≫ s) (h₂ _ _ _)).symm.trans
        (b' (𝟙_ A.carrier) (𝟙_ A.carrier) a (𝟙_ A.carrier))).trans
      ((congrArg (· ≫ _) (h₂ _ _ _)).trans (b₀' _ _ a _).symm)
    have e₂ := (cancel_mono (cL.balanced.balancing _ a (𝟙_ A.carrier)).hom).1
      ((cancel_mono (φ₀ _ _ _).hom).1 ((Category.assoc _ _ _).trans
        (e₁.trans (Category.assoc _ _ _).symm)))
    refine (cancel_epi ((cL.balanced.functor.mapIso
      (asIso (compositeRightShift c₁₂ (𝟙_ _) (𝟙_ _) a))).app (𝟙_ F.carrier)).hom).1 ?_
    refine (NatTrans.comp_app _ _ _).symm.trans ((congrArg (fun s : cL.balanced.functor.obj _ ⟶ _ =>
      s.app (𝟙_ F.carrier)) ?_).trans (e₂.trans (Category.comp_id _).symm))
    exact (cL.balanced.functor.map_comp _ _).symm.trans
      (congrArg cL.balanced.functor.map (compositeRightShift_twistComposite c₁₂ θ _ _ a)).symm
  obtain ⟨ψ, nψ, -⟩ := hu
  have hX : X ◁ t = 𝟙 _ := (cancel_epi (ψ _).hom).1
    ((nψ _).symm.trans ((congrArg (· ≫ _) ht).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm)))
  exact Center.Hom.ext (eq_id_of_whiskerLeft_unit
    (Functor.Monoidal.εIso (Functor.uncurry.obj c₁₂.balanced.functor)) hX)

end BraidedDualizability
