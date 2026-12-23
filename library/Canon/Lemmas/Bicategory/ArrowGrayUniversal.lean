import Canon.Lemmas.Bicategory.ArrowGrayLift

/-!
# The universal property of the Gray square

The homomorphism `CategoryTheory.Bicategory.ArrowGray.univ` from the product of the arrow with
itself to the Gray square is universal among cubical homomorphisms into strict 2-categories:

* `CategoryTheory.Bicategory.ArrowGray.univ_comp_lift`: a cubical homomorphism `F` is `univ`
  followed by the strict 2-functor `lift F` that it induces;
* `CategoryTheory.Bicategory.ArrowGray.lift_univ_comp`, `lift_unique`: a strict 2-functor on
  the Gray square is the one induced by its composite with `univ`, so two strict 2-functors
  with the same composite are equal.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace CategoryTheory.PrelaxFunctor

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- Two prelax functors with the same action on objects and 1-cells that agree on 2-cells are
equal. -/
theorem ext_of_heq {P Q : PrelaxFunctor B C} (h : P.toPrefunctor = Q.toPrefunctor)
    (h₂ : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g), HEq (P.map₂ η) (Q.map₂ η)) : P = Q := by
  obtain ⟨⟨P, P₂⟩, _, _⟩ := P
  obtain ⟨⟨Q, Q₂⟩, _, _⟩ := Q
  simp only at h
  subst h
  congr
  funext a b f g η
  exact eq_of_heq (h₂ η)

end CategoryTheory.PrelaxFunctor

namespace CategoryTheory

/-- Conjugating by identities written as transports changes nothing. -/
theorem eqToHom_comp_comp_eqToHom_self {C : Type u₁} [Category.{v₁} C] {X Y : C} (φ : X ⟶ Y)
    (h : X = X) (h' : Y = Y) : eqToHom h ≫ φ ≫ eqToHom h' = φ := by
  simp

/-- Two pairs of transports with the same ends give the same composite. -/
theorem eqToHom_comp_eqToHom_comp_congr {C : Type u₁} [Category.{v₁} C] {S B P E T : C}
    (a : S = B) (c : B = E) (b : S = P) (d : P = E) (ψ : E ⟶ T) :
    eqToHom a ≫ eqToHom c ≫ ψ = eqToHom b ≫ eqToHom d ≫ ψ := by
  rw [← Category.assoc, ← Category.assoc, eqToHom_trans, eqToHom_trans]

/-- The composite of two isomorphisms into the same object that start with transports. -/
theorem trans_hom_comp_trans_inv {C : Type u₁} [Category.{v₁} C] {X X' Y Y' Z : C} (a : X = X')
    (b : Y = Y') (φ : X' ≅ Z) (ψ : Y' ≅ Z) :
    (eqToIso a ≪≫ φ).hom ≫ (eqToIso b ≪≫ ψ).inv =
      eqToHom a ≫ (φ.hom ≫ ψ.inv) ≫ eqToHom b.symm := by
  simp

/-- Transports between equal pairs of objects are heterogeneously equal. -/
theorem eqToIso_heq {C : Type u₁} [Category.{v₁} C] {X Y X' Y' : C} (e : X = Y) (e' : X' = Y')
    (hX : X = X') (hY : Y = Y') : HEq (eqToIso e) (eqToIso e') := by
  subst hX hY
  rfl

end CategoryTheory

namespace CategoryTheory.Bicategory.ArrowGray

variable {D : Type u₂} [Bicategory.{w₂, v₂} D] (F : ArrowTwoCat × ArrowTwoCat ⥤ᵖ D)

instance (x y : ArrowTwoCat × ArrowTwoCat) : Subsingleton (x ⟶ y) :=
  ⟨fun _ _ =>
    Prod.ext (Discrete.ext (Subsingleton.elim _ _)) (Discrete.ext (Subsingleton.elim _ _))⟩

theorem liftIso_hom_of_up_false {x y : ArrowGray} (p : x ⟶ y) (h : p.up = false) :
    (liftIso F p).hom = eqToHom (liftMap_of_up_false F p h) := by
  obtain ⟨p₁, p₂, pu, hpu⟩ := p
  simp only at h
  subst h
  rfl

theorem liftIso_inv_of_up_true {x y : ArrowGray} (p : x ⟶ y) (h : p.up = true) :
    (liftIso F p).inv =
      (F.mapComp (prodHom (x := x) (y := ⟨x.fst, y.snd⟩) le_rfl p.le_snd)
        (prodHom (x := ⟨x.fst, y.snd⟩) (y := y) p.le_fst le_rfl)).hom ≫
      eqToHom (liftMap_of_up_true F p h).symm := by
  obtain ⟨p₁, p₂, pu, hpu⟩ := p
  simp only at h
  subst h
  exact (Category.comp_id _).symm

theorem liftIso_hom_of_up_true {x y : ArrowGray} (p : x ⟶ y) (h : p.up = true) :
    (liftIso F p).hom = eqToHom (liftMap_of_up_true F p h) ≫
      (F.mapComp (prodHom (x := x) (y := ⟨x.fst, y.snd⟩) le_rfl p.le_snd)
        (prodHom (x := ⟨x.fst, y.snd⟩) (y := y) p.le_fst le_rfl)).inv := by
  obtain ⟨p₁, p₂, pu, hpu⟩ := p
  simp only at h
  subst h
  exact (Category.id_comp _).symm

theorem lift₂_eq_eqToHom {x y : ArrowGray} {p q : x ⟶ y} (h : p = q) :
    lift₂ F p q = eqToHom (by rw [h]) := by
  subst h
  simp

section Cubical

variable [Bicategory.Strict D] (h₁ : ∀ x, ∃ e, F.mapId x = eqToIso e)
  (h₂ : ∀ {a a' b b' b'' : ArrowTwoCat} (f : a ⟶ a') (g₁ : b ⟶ b') (g₂ : b' ⟶ b''),
    ∃ e, F.mapComp (f ×ₘ g₁) (𝟙 a' ×ₘ g₂) = eqToIso e)
  (h₃ : ∀ {a a' a'' b b' : ArrowTwoCat} (f₁ : a ⟶ a') (f₂ : a' ⟶ a'') (g : b ⟶ b'),
    ∃ e, F.mapComp (f₁ ×ₘ 𝟙 b) (f₂ ×ₘ g) = eqToIso e)

include h₁ h₂ h₃ in
/-- The image under the induced 2-functor of the composition cell of the universal
homomorphism is the composition cell of `F`. -/
theorem lift₂_univ_mapComp {x y z : ArrowTwoCat × ArrowTwoCat} (f : x ⟶ y) (g : y ⟶ z) :
    lift₂ F (univ.map (f ≫ g)) (univ.map f ≫ univ.map g) ≫
        eqToHom (liftMap_comp F h₁ h₂ h₃ (univ.map f) (univ.map g)) =
      (F.mapComp f g).hom := by
  cases ht : turn (univ.obj x) (univ.obj y) (univ.obj z)
  · have hfg : univ.map (f ≫ g) = univ.map f ≫ univ.map g := Hom.ext (by simp [ht])
    obtain ⟨e, he⟩ := mapComp_eq_eqToIso_of_turn F h₂ h₃ (univ.map f).le_fst (univ.map f).le_snd
      (univ.map g).le_fst (univ.map g).le_snd ht
    have he' : F.mapComp f g = eqToIso e := he
    rw [lift₂_eq_eqToHom F hfg, he', eqToHom_trans]
    rfl
  · obtain ⟨x₁, x₂⟩ := x
    obtain ⟨y₁, y₂⟩ := y
    obtain ⟨z₁, z₂⟩ := z
    have hy := eq_of_turn (univ.map f) (univ.map g) ht
    obtain rfl : y₁ = x₁ := LocallyDiscrete.ext (congrArg ArrowGray.fst hy)
    obtain rfl : y₂ = z₂ := LocallyDiscrete.ext (congrArg ArrowGray.snd hy)
    have hq : (univ.map f ≫ univ.map g).up = true := by simp [ht]
    unfold lift₂
    rw [liftIso_inv_of_up_true F _ hq, liftIso_hom_of_up_false F _ rfl]
    have hf : x₂.as ≤ y₂.as := (univ.map f).le_snd
    have hg : y₁.as ≤ z₁.as := (univ.map g).le_fst
    obtain rfl : f = prodHom (x := univ.obj (y₁, x₂)) (y := ⟨y₁.as, y₂.as⟩) le_rfl hf :=
      Subsingleton.elim _ _
    obtain rfl : g = prodHom (x := ⟨y₁.as, y₂.as⟩) (y := univ.obj (z₁, y₂)) hg le_rfl :=
      Subsingleton.elim _ _
    rw [Category.assoc, Category.assoc, eqToHom_trans]
    exact eqToHom_comp_comp_eqToHom_self _ _ _

include h₁ h₂ h₃ in
/-- The universal homomorphism followed by the 2-functor induced by `F` is `F`. -/
theorem univ_comp_lift : univ.comp (lift F h₁ h₂ h₃).toPseudofunctor = F := by
  refine Pseudofunctor.ext_of_heq (PrelaxFunctor.ext_of_heq rfl fun {x y m m'} η => heq_of_eq ?_)
    (fun x => heq_of_eq ?_) (fun f g => heq_of_eq ?_)
  · obtain rfl : m = m' := Subsingleton.elim _ _
    obtain rfl : η = 𝟙 m := Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    exact (lift₂_self F _).trans (F.map₂_id m).symm
  · obtain ⟨e, he⟩ := h₁ x
    obtain ⟨e', he'⟩ := Pseudofunctor.comp_strict_mapId univ (lift F h₁ h₂ h₃) (univ_mapId x)
    exact he'.trans he.symm
  · refine Iso.ext ?_
    rw [← lift₂_univ_mapComp F h₁ h₂ h₃ f g]
    change (lift F h₁ h₂ h₃).map₂ (univ.mapComp f g).hom ≫
      ((lift F h₁ h₂ h₃).mapComp (univ.map f) (univ.map g)).hom = _
    rw [StrictPseudofunctor.mapComp_eq_eqToIso]
    rfl

end Cubical

section Unique

variable (G : StrictPseudofunctor ArrowGray D)

/-- Any two parallel 1-cells of the Gray square are isomorphic, by the unique 2-cells. -/
def parallelIso {x y : ArrowGray} (p q : x ⟶ y) : p ≅ q :=
  ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩

theorem turn_of_up {x y : ArrowGray} (p : x ⟶ y) (h : p.up = true) :
    turn x ⟨x.fst, y.snd⟩ y = true := by
  have key : ∀ x₁ x₂ y₁ y₂ : Fin 2, (x₁ = 0 ∧ x₂ = 0) ∧ y₁ = 1 ∧ y₂ = 1 →
      turn ⟨x₁, x₂⟩ ⟨x₁, y₂⟩ ⟨y₁, y₂⟩ = true := by decide
  exact key _ _ _ _ (p.up_eq h)

/-- A 1-cell of the Gray square that goes right first is the image of a pair of 1-cells. -/
theorem univ_map_prodHom {x y : ArrowGray} (p : x ⟶ y) (h : p.up = false) :
    univ.map (prodHom p.le_fst p.le_snd) = p :=
  Hom.ext h.symm

/-- A 1-cell of the Gray square that goes up first is the composite of the images of its
vertical and its horizontal edge. -/
theorem univ_map_comp_univ_map {x y : ArrowGray} (p : x ⟶ y) (h : p.up = true) :
    univ.map (prodHom (x := x) (y := ⟨x.fst, y.snd⟩) le_rfl p.le_snd) ≫
      univ.map (prodHom (x := ⟨x.fst, y.snd⟩) (y := y) p.le_fst le_rfl) = p :=
  Hom.ext (by
    change (false || false || turn x ⟨x.fst, y.snd⟩ y) = p.up
    rw [turn_of_up p h, h]
    rfl)

/-- The 2-functor induced by the composite of the universal homomorphism with `G` agrees with
`G` on 1-cells. -/
theorem liftMap_univ_comp {x y : ArrowGray} (p : x ⟶ y) :
    liftMap (univ.comp G.toPseudofunctor) p = G.map p := by
  cases h : p.up
  · rw [liftMap_of_up_false _ p h]
    exact congrArg G.map (univ_map_prodHom p h)
  · rw [liftMap_of_up_true _ p h]
    exact (G.map_comp _ _).symm.trans (congrArg G.map (univ_map_comp_univ_map p h))

/-- The comparison cells of the 2-functor induced by the composite of the universal
homomorphism with `G` are the images under `G` of the 2-cells of the Gray square. -/
theorem liftIso_univ_comp {x y : ArrowGray} (p : x ⟶ y) :
    liftIso (univ.comp G.toPseudofunctor) p = eqToIso (liftMap_univ_comp G p) ≪≫
      G.map₂Iso (parallelIso p (univ.map (prodHom p.le_fst p.le_snd))) := by
  refine Iso.ext ?_
  cases h : p.up
  · have hp : univ.map (prodHom p.le_fst p.le_snd) = p := univ_map_prodHom p h
    have key : G.map₂ (parallelIso p (univ.map (prodHom p.le_fst p.le_snd))).hom =
        eqToHom (congrArg G.map hp.symm) :=
      G.toPrelaxFunctor.map₂_eqToHom _ _ hp.symm
    exact (liftIso_hom_of_up_false _ p h).trans
      ((eqToHom_trans (liftMap_univ_comp G p) (congrArg G.map hp.symm)).symm.trans
        (congrArg (fun t => eqToHom (liftMap_univ_comp G p) ≫ t) key.symm))
  · have hp := univ_map_comp_univ_map p h
    have key : G.map₂ (parallelIso p (univ.map (prodHom p.le_fst p.le_snd))).hom =
        eqToHom (congrArg G.map hp.symm) ≫ G.map₂ (univ.mapComp
          (prodHom (x := x) (y := ⟨x.fst, y.snd⟩) le_rfl p.le_snd)
          (prodHom (x := ⟨x.fst, y.snd⟩) (y := y) p.le_fst le_rfl)).inv :=
      (G.map₂_comp _ _).trans
        (congrArg (fun t => t ≫ G.map₂ _) (G.toPrelaxFunctor.map₂_eqToHom _ _ hp.symm))
    have hc : (G.mapComp (univ.map (prodHom (x := x) (y := ⟨x.fst, y.snd⟩) le_rfl p.le_snd))
        (univ.map (prodHom (x := ⟨x.fst, y.snd⟩) (y := y) p.le_fst le_rfl))).inv =
        eqToHom (G.map_comp _ _).symm := by
      rw [G.mapComp_eq_eqToIso]
      rfl
    have hmc : ((univ.comp G.toPseudofunctor).mapComp
        (prodHom (x := x) (y := ⟨x.fst, y.snd⟩) le_rfl p.le_snd)
        (prodHom (x := ⟨x.fst, y.snd⟩) (y := y) p.le_fst le_rfl)).inv =
        eqToHom (G.map_comp _ _).symm ≫ G.map₂ (univ.mapComp
          (prodHom (x := x) (y := ⟨x.fst, y.snd⟩) le_rfl p.le_snd)
          (prodHom (x := ⟨x.fst, y.snd⟩) (y := y) p.le_fst le_rfl)).inv :=
      eq_whisker hc _
    refine (liftIso_hom_of_up_true _ p h).trans ?_
    refine (whisker_eq _ hmc).trans ?_
    refine Eq.trans ?_ (whisker_eq _ key.symm)
    exact eqToHom_comp_eqToHom_comp_congr _ _ (liftMap_univ_comp G p) (congrArg G.map hp.symm) _

/-- The composite of the universal homomorphism with a strict 2-functor is strictly unital. -/
theorem univ_comp_mapId (x : ArrowTwoCat × ArrowTwoCat) :
    ∃ e, (univ.comp G.toPseudofunctor).mapId x = eqToIso e :=
  Pseudofunctor.comp_strict_mapId univ G (univ_mapId x)

/-- The first cubical clause for the composite of the universal homomorphism with a strict
2-functor. -/
theorem univ_comp_mapComp_snd {a a' b b' b'' : ArrowTwoCat} (f : a ⟶ a') (g₁ : b ⟶ b')
    (g₂ : b' ⟶ b'') :
    ∃ e, (univ.comp G.toPseudofunctor).mapComp (f ×ₘ g₁) (𝟙 a' ×ₘ g₂) = eqToIso e :=
  Pseudofunctor.comp_strict_mapComp univ G (univ_mapComp_snd f g₁ g₂)

/-- The second cubical clause for the composite of the universal homomorphism with a strict
2-functor. -/
theorem univ_comp_mapComp_fst {a a' a'' b b' : ArrowTwoCat} (f₁ : a ⟶ a') (f₂ : a' ⟶ a'')
    (g : b ⟶ b') :
    ∃ e, (univ.comp G.toPseudofunctor).mapComp (f₁ ×ₘ 𝟙 b) (f₂ ×ₘ g) = eqToIso e :=
  Pseudofunctor.comp_strict_mapComp univ G (univ_mapComp_fst f₁ f₂ g)

variable [Bicategory.Strict D]

/-- A strict 2-functor on the Gray square is the one induced by its composite with the
universal homomorphism. -/
theorem lift_univ_comp :
    lift (univ.comp G.toPseudofunctor) (univ_comp_mapId G) (univ_comp_mapComp_snd G)
      (univ_comp_mapComp_fst G) = G := by
  refine StrictPseudofunctor.toPseudofunctor_injective (Pseudofunctor.ext_of_heq
    (PrelaxFunctor.ext_of_heq (Prefunctor.ext (fun _ => rfl) fun _ _ p => liftMap_univ_comp G p)
      fun {x y p q} η => ?_) (fun x => ?_) (fun f g => ?_))
  · refine (conj_eqToHom_iff_heq _ _ (liftMap_univ_comp G p) (liftMap_univ_comp G q)).1 ?_
    have hη : (parallelIso p (univ.map (prodHom p.le_fst p.le_snd))).hom ≫
        (parallelIso q (univ.map (prodHom q.le_fst q.le_snd))).inv = η := rfl
    have h₁ := congrArg Iso.hom (liftIso_univ_comp G p)
    have h₂ := congrArg Iso.inv (liftIso_univ_comp G q)
    refine (congrArg₂ (· ≫ ·) h₁ h₂).trans ?_
    subst hη
    exact (trans_hom_comp_trans_inv _ _ _ _).trans
      (whisker_eq _ (eq_whisker (G.toPrelaxFunctor.map₂_comp _ _).symm _))
  · exact (heq_of_eq ((lift (univ.comp G.toPseudofunctor) (univ_comp_mapId G)
      (univ_comp_mapComp_snd G) (univ_comp_mapComp_fst G)).mapId_eq_eqToIso x)).trans
      ((eqToIso_heq _ _ (liftMap_univ_comp G (𝟙 x)) rfl).trans
        (heq_of_eq (G.mapId_eq_eqToIso x).symm))
  · exact (heq_of_eq ((lift (univ.comp G.toPseudofunctor) (univ_comp_mapId G)
      (univ_comp_mapComp_snd G) (univ_comp_mapComp_fst G)).mapComp_eq_eqToIso f g)).trans
      ((eqToIso_heq _ _ (liftMap_univ_comp G (f ≫ g))
        (congrArg₂ (· ≫ ·) (liftMap_univ_comp G f) (liftMap_univ_comp G g))).trans
        (heq_of_eq (G.mapComp_eq_eqToIso f g).symm))

/-- Two strict 2-functors on the Gray square with the same composite with the universal
homomorphism are equal. -/
theorem lift_unique {G G' : StrictPseudofunctor ArrowGray D}
    (h : univ.comp G.toPseudofunctor = univ.comp G'.toPseudofunctor) : G = G' := by
  have key : ∀ (F F' : ArrowTwoCat × ArrowTwoCat ⥤ᵖ D) (_ : F = F') a b c a' b' c',
      lift F a b c = lift F' a' b' c' := by
    rintro F _ rfl _ _ _ _ _ _
    rfl
  rw [← lift_univ_comp G, ← lift_univ_comp G']
  exact key _ _ h _ _ _ _ _ _

end Unique

end CategoryTheory.Bicategory.ArrowGray
