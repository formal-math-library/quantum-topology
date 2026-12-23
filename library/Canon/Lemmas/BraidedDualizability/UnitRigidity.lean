/-
The constraints of composition of central algebras determine the identifications of central
functors of the composites.
-/
import Canon.BraidedDualizability.CentralAdjunction
import Canon.Lemmas.BraidedDualizability.CompositeTwist

/-!
# Rigidity of the constraints of composition

For presentations of the regular central algebra of `A` as its own composite: if a presentation
and its twist by an automorphism `θ` of the central functor are both unit constraints, or both
complete one associated quadruple, and `θ` is the identity at the pairs `(𝟙, b)`, then `θ` is
the identity.
-/

namespace BraidedDualizability

open CategoryTheory MonoidalCategory PrTensor

open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction

universe u v w

section Aux

variable {M : Type w} [Category.{v} M]

/-- An endomorphism after an isomorphism that changes nothing is the identity. -/
theorem eq_id_of_iso_comp_self {X Y : M} (i : X ≅ Y) {t : Y ⟶ Y} (h : i.hom ≫ t = i.hom) :
    t = 𝟙 Y :=
  (cancel_epi i.hom).1 (h.trans (Category.comp_id _).symm)

/-- Cancelling isomorphisms on both sides of a middle morphism. -/
theorem eq_of_conj_comp_id {X X' Y Z W : M} (P : X ≅ X') (P' : X' ≅ Y) {q q' : Y ⟶ Z}
    (S : Z ≅ W) {t : W ⟶ W} (ht : t = 𝟙 W)
    (h : (P.hom ≫ P'.hom ≫ q ≫ S.hom) ≫ t = P.hom ≫ P'.hom ≫ q' ≫ S.hom) : q' = q := by
  subst ht
  rw [Category.comp_id] at h
  exact ((cancel_mono S.hom).1 ((cancel_epi P'.hom).1 ((cancel_epi P.hom).1 h))).symm

/-- Cancelling isomorphisms after a first morphism. -/
theorem eq_of_comp_iso_id {X Y Z W : M} {l : X ⟶ W} {q q' : X ⟶ Y} 
    (S : Y ≅ Z) (S' : Z ≅ W) {t : W ⟶ W} (ht : t = 𝟙 W) (h₀ : l = q ≫ S.hom ≫ S'.hom)
    (h : l = q' ≫ S.hom ≫ S'.hom ≫ t) : q' = q := by
  subst ht
  rw [Category.comp_id] at h
  exact (cancel_mono (S.hom ≫ S'.hom)).1 (h.symm.trans h₀)

end Aux

variable {k : Type u} [Field k] {A : BrTensCat k}

attribute [local instance] endofunctorMonoidalCategory sectLMonoidal sectRMonoidal

attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction
  CentralAlg.Composite.monoidal

/-- If a presentation of the regular central algebra as its square and its twist by `θ` are
both right unit constraints and `θ` is trivial at `(𝟙, b)`, then `θ` is trivial. -/
theorem aut_app_eq_id_of_isRightUnitComposite
    (c : CentralAlg.Composite (CentralAlg.regular A) (CentralAlg.regular A)
      (CentralAlg.regular A))
    (θ : (CentralAlg.regular A).functor ≅ (CentralAlg.regular A).functor)
    [NatTrans.IsMonoidal θ.hom]
    (hθ : ∀ b : A.bop.carrier, θ.hom.app (𝟙_ A.carrier, b) = 𝟙 _)
    (h₀ : IsRightUnitComposite c) (h : IsRightUnitComposite (twistComposite c θ))
    (p : A.carrier × A.bop.carrier) : θ.hom.app p = 𝟙 _ := by
  obtain ⟨ψ₀, n₀, -, -, e₀⟩ := h₀
  obtain ⟨ψ, n, -, -, e⟩ := h
  let F := CentralAlg.regular A
  let j (b : A.carrier) : 𝟙_ A.carrier ⊗ b ≅ (b ⊗ 𝟙_ A.carrier) ⊗ 𝟙_ A.carrier :=
    λ_ b ≪≫ (ρ_ b).symm ≪≫ whiskerRightIso (ρ_ b).symm (𝟙_ A.carrier)
  have key : ∀ (a : A.carrier) (b : A.carrier), (θ.hom.app (a, b)).f = 𝟙 _ →
      (ψ ((F.left.obj a).1 ⊙ᵣ b)).hom = (ψ₀ ((F.left.obj a).1 ⊙ᵣ b)).hom := fun a b ht =>
    eq_of_conj_comp_id
      ((c.balanced.functor.obj (F.left.obj a).1).mapIso (j b))
      (c.balanced.balancing (F.left.obj a).1 b (𝟙_ A.carrier)).symm
      ((Center.forget _).mapIso
        (Functor.Monoidal.μIso F.functor (a, 𝟙_ A.bop.carrier) (𝟙_ A.carrier, b) ≪≫
          F.functor.mapIso (Iso.prod (ρ_ a) (λ_ (b : A.bop.carrier)))))
      ht ((congrArg (· ≫ _) (e₀ a b)).symm.trans (e a b))
  have hψ : ∀ x : A.carrier, (ψ x).hom = (ψ₀ x).hom := by
    intro x
    have i : (F.left.obj (𝟙_ A.carrier)).1 ⊙ᵣ x ≅ x :=
      (whiskerRightIso (λ_ (𝟙_ A.carrier)) (𝟙_ A.carrier ⊗ x) ≪≫ λ_ _ ≪≫ λ_ x :
        ((𝟙_ A.carrier ⊗ 𝟙_ A.carrier) ⊗ (𝟙_ A.carrier ⊗ x)) ≅ x)
    refine (cancel_epi ((c.balanced.functor.mapIso i).app (𝟙_ A.carrier)).hom).1 ?_
    refine (n i.hom).trans (Eq.trans (congrArg (· ≫ i.hom) ?_) (n₀ i.hom).symm)
    exact key _ x (congrArg Center.Hom.f (hθ x))
  obtain ⟨a, b⟩ := p
  refine Center.Hom.ext (eq_id_of_iso_comp_self (c.centralIso.app (a, b)) ?_)
  refine (e a b).trans (Eq.trans ?_ (e₀ a b).symm)
  exact congrArg (fun t => _ ≫ _ ≫ t ≫ _) (hψ _)

/-- If a presentation of the regular central algebra as its square and its twist by `θ` are
both left unit constraints and `θ` is trivial at `(𝟙, b)`, then `θ` is trivial. -/
theorem aut_app_eq_id_of_isLeftUnitComposite
    (c : CentralAlg.Composite (CentralAlg.regular A) (CentralAlg.regular A)
      (CentralAlg.regular A))
    (θ : (CentralAlg.regular A).functor ≅ (CentralAlg.regular A).functor)
    [NatTrans.IsMonoidal θ.hom]
    (hθ : ∀ b : A.bop.carrier, θ.hom.app (𝟙_ A.carrier, b) = 𝟙 _)
    (h₀ : IsLeftUnitComposite c) (h : IsLeftUnitComposite (twistComposite c θ))
    (p : A.carrier × A.bop.carrier) : θ.hom.app p = 𝟙 _ := by
  obtain ⟨ψ₀, n₀, -, -, e₀⟩ := h₀
  obtain ⟨ψ, n, -, -, e⟩ := h
  let F := CentralAlg.regular A
  let j (a : A.carrier) : a ⊗ 𝟙_ A.carrier ≅ 𝟙_ A.carrier ⊗ (𝟙_ A.carrier ⊗ a) :=
    ρ_ a ≪≫ (λ_ a).symm ≪≫ whiskerLeftIso (𝟙_ A.carrier) (λ_ a).symm
  have key : ∀ (a : A.carrier) (b : A.carrier), (θ.hom.app (a, b)).f = 𝟙 _ →
      (ψ (a ⊙ₗ (F.right.obj b).1)).hom = (ψ₀ (a ⊙ₗ (F.right.obj b).1)).hom := fun a b ht =>
    eq_of_conj_comp_id ((c.balanced.functor.mapIso (j a)).app (F.right.obj b).1)
      (c.balanced.balancing (𝟙_ A.carrier) a (F.right.obj b).1)
      ((Center.forget _).mapIso
        (Functor.Monoidal.μIso F.functor (a, 𝟙_ A.bop.carrier) (𝟙_ A.carrier, b) ≪≫
          F.functor.mapIso (Iso.prod (ρ_ a) (λ_ (b : A.bop.carrier)))))
      ht ((congrArg (· ≫ _) (e₀ a b)).symm.trans (e a b))
  have hψ : ∀ x : A.carrier, (ψ x).hom = (ψ₀ x).hom := by
    intro x
    have i : ((𝟙_ A.carrier ⊗ 𝟙_ A.carrier) ⊗ (𝟙_ A.carrier ⊗ x)) ≅ x :=
      whiskerRightIso (λ_ (𝟙_ A.carrier)) (𝟙_ A.carrier ⊗ x) ≪≫ λ_ _ ≪≫ λ_ x
    refine (cancel_epi ((c.balanced.functor.obj (𝟙_ A.carrier)).mapIso i).hom).1 ?_
    refine (n i.hom).trans (Eq.trans (congrArg (· ≫ i.hom) ?_) (n₀ i.hom).symm)
    exact key _ x (congrArg Center.Hom.f (hθ x))
  obtain ⟨a, b⟩ := p
  refine Center.Hom.ext (eq_id_of_iso_comp_self (c.centralIso.app (a, b)) ?_)
  refine (e a b).trans (Eq.trans ?_ (e₀ a b).symm)
  exact congrArg (fun t => _ ≫ _ ≫ t ≫ _) (hψ _)

/-- If two presentations that differ by the twist by `θ` complete the same three presentations
of composites of regular central algebras to associated ones and `θ` is trivial at `(𝟙, b)`,
then `θ` is trivial. -/
theorem aut_app_eq_id_of_isAssociatedComposite
    (c₁₂ cL c₂₃ cR : CentralAlg.Composite (CentralAlg.regular A) (CentralAlg.regular A)
      (CentralAlg.regular A))
    (θ : (CentralAlg.regular A).functor ≅ (CentralAlg.regular A).functor)
    [NatTrans.IsMonoidal θ.hom]
    (hθ : ∀ b : A.bop.carrier, θ.hom.app (𝟙_ A.carrier, b) = 𝟙 _)
    (h₀ : IsAssociatedComposite c₁₂ cL c₂₃ cR)
    (h : IsAssociatedComposite c₁₂ cL c₂₃ (twistComposite cR θ))
    (p : A.carrier × A.bop.carrier) : θ.hom.app p = 𝟙 _ := by
  obtain ⟨φ₀, n₀, -, -, b₀, b₀', e₀⟩ := h₀
  obtain ⟨φ, n, -, -, b, b', e⟩ := h
  let F := CentralAlg.regular A
  let L (a : A.carrier) : A.carrier := (F.left.obj a).1
  let R (a : A.bop.carrier) : A.carrier := (F.right.obj a).1
  -- equal isomorphisms at a triple are equal at every isomorphic triple
  have move : ∀ {f f' g g' x x' : A.carrier}, (f ≅ f') → (g ≅ g') → (x ≅ x') →
      (φ f g x).hom = (φ₀ f g x).hom → (φ f' g' x').hom = (φ₀ f' g' x').hom := by
    intro f f' g g' x x' u v w hfgx
    refine (cancel_epi ((cL.balanced.functor.mapIso
      ((c₁₂.balanced.functor.mapIso u).app g ≪≫ (c₁₂.balanced.functor.obj f').mapIso v)).app x
        ≪≫ (cL.balanced.functor.obj ((c₁₂.balanced.functor.obj f').obj g')).mapIso w).hom).1 ?_
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine (n u.hom v.hom w.hom).trans (Eq.trans ?_ (n₀ u.hom v.hom w.hom).symm)
    exact congrArg (· ≫ _) hfgx
  let i : L (𝟙_ A.carrier) ≅ 𝟙_ A.carrier := λ_ (𝟙_ A.carrier)
  let j (x : A.carrier) : R x ≅ x := λ_ x
  have h₁ : ∀ x : A.carrier,
      (φ (𝟙_ A.carrier) (𝟙_ A.carrier) x).hom = (φ₀ (𝟙_ A.carrier) (𝟙_ A.carrier) x).hom := by
    intro x
    refine move i (Iso.refl _) (j x) ?_
    have ht : (θ.hom.app (𝟙_ A.carrier, x)).f = 𝟙 _ := congrArg Center.Hom.f (hθ x)
    exact eq_of_comp_iso_id
      ((cR.balanced.functor.obj (L (𝟙_ A.carrier))).mapIso
        ((c₂₃.balanced.functor.mapIso
            ((Center.forget _).mapIso (Functor.Monoidal.εIso F.functor))).app (R x) ≪≫
          c₂₃.centralIso.app (𝟙_ A.carrier, x)))
      (cR.centralIso.app (𝟙_ A.carrier, x)) ht (e₀ (𝟙_ A.carrier, x)) (e (𝟙_ A.carrier, x))
  have h₂ : ∀ y x : A.carrier,
      (φ (𝟙_ A.carrier) y x).hom = (φ₀ (𝟙_ A.carrier) y x).hom := by
    intro y x
    refine move (Iso.refl _) (λ_ (R y) ≪≫ j y) (Iso.refl x) ?_
    refine (cancel_mono ((cR.balanced.functor.obj (𝟙_ A.carrier)).mapIso
      (c₂₃.balanced.balancing (𝟙_ A.carrier) y x)).hom).1 ?_
    refine (b' (𝟙_ A.carrier) (𝟙_ A.carrier) y x).symm.trans
      (Eq.trans ?_ (b₀' (𝟙_ A.carrier) (𝟙_ A.carrier) y x))
    exact congrArg (fun t => _ ≫ _ ≫ t)
      (move (Iso.refl _) (Iso.refl _) (Iso.refl _) (h₁ _))
  have h₃ : ∀ z y x : A.carrier, (φ z y x).hom = (φ₀ z y x).hom := by
    intro z y x
    refine move (λ_ (R z) ≪≫ j z) (Iso.refl _) (Iso.refl x) ?_
    refine (cancel_mono (cR.balanced.balancing (𝟙_ A.carrier) z
      ((c₂₃.balanced.functor.obj y).obj x)).hom).1 ?_
    refine (b (𝟙_ A.carrier) z y x).symm.trans (Eq.trans ?_ (b₀ (𝟙_ A.carrier) z y x))
    exact congrArg (fun t => _ ≫ t ≫ _) (h₂ _ _)
  refine Center.Hom.ext (eq_id_of_iso_comp_self
    ((φ₀ (L p.1) (𝟙_ A.carrier) (R p.2)) ≪≫
      (cR.balanced.functor.obj (L p.1)).mapIso
        ((c₂₃.balanced.functor.mapIso
            ((Center.forget _).mapIso (Functor.Monoidal.εIso F.functor))).app (R p.2) ≪≫
          c₂₃.centralIso.app (𝟙_ A.carrier, p.2)) ≪≫
      cR.centralIso.app p) ?_)
  refine Eq.trans ?_ ((e p).symm.trans (e₀ p))
  refine Eq.trans ?_ (congrArg (fun t => t ≫ _) (h₃ _ _ _)).symm
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))

end BraidedDualizability
