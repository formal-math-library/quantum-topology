/-
Coherent comparisons of the values of a cocone on half planes exist.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.AtIdentity

/-!
# The values form an algebra

For balanced braided cocontinuous coefficients every morphism of families of half planes has one
comparison after it fixed at the identity and commuting with the generators, so the values at
composites are coherently compared with the composites of the values.

## Main definitions

* `FactorizationHomology.Bridge.HalfPlane.valComparison`: the coherent comparisons.

## Main results

* `HalfPlane.exists_isSubstitution`: every morphism has a substitution.
-/

open CategoryTheory Limits MonoidalCategory Canon

noncomputable section

namespace FactorizationHomology.Bridge.HalfPlane

universe w v u

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  (σ : DiscCocone k A A orientation) (ψ : σ.oneDisc whole ≅ 𝟭 A)

variable {l m n p r : ℕ}

/-- A substitution, read as one with the value as functor. -/
theorem exists_isSubstitution_of_iso {h : Mor m n} {L : (Fin m → A) ⥤ (Fin n → A)}
    {θ : PostIso σ h L} {e : valAt σ h ≅ L} (hθ : IsSubstitution σ ψ θ e) :
    ∃ θ' : PostIso σ h (valAt σ h), IsSubstitution σ ψ θ' (Iso.refl _) :=
  ⟨θ.convert e.symm, hθ.convert e.symm e.self_symm_id.symm⟩

/-- Renumberings have substitutions. -/
theorem exists_isSubstitution_inert (q : Fin m → Option (Fin n)) (hq : Mor.IsInert q) :
    ∃ θ : PostIso σ (Mor.inert q hq) (valAt σ (Mor.inert q hq)),
      IsSubstitution σ ψ θ (Iso.refl _) :=
  exists_isSubstitution_of_iso σ ψ (θ := inertPost σ q hq) (e := inertAt σ ψ q hq)
    { atId := atId_inertPost σ ψ q hq
      inert := commutes_inertPost_inert σ q hq
      pair := commutes_inertPost_pair σ q hq
      drop := commutes_inertPost_drop σ q hq }

/-- Forgettings have substitutions. -/
theorem exists_isSubstitution_drop (r : ℕ) :
    ∃ θ : PostIso σ (dropMor r) (valAt σ (dropMor r)), IsSubstitution σ ψ θ (Iso.refl _) :=
  exists_isSubstitution_of_iso σ ψ (θ := dropPost σ ψ r) (e := dropAt σ ψ r)
    { atId := atId_dropPost σ ψ
      inert := commutes_dropPost_inert σ ψ
      pair := commutes_dropPost_pair σ ψ
      drop := commutes_dropPost_drop σ ψ }

variable [MonoidalPreadditive A] [MonoidalLinear k A]
  [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)]

/-- Splittings have substitutions. -/
theorem exists_isSubstitution_pair (r : ℕ) :
    ∃ θ : PostIso σ (pairMor r) (valAt σ (pairMor r)), IsSubstitution σ ψ θ (Iso.refl _) :=
  exists_isSubstitution_of_iso σ ψ (θ := pairPost σ ψ r) (e := mergeAt σ ψ r)
    { atId := atId_pairPost σ ψ
      inert := commutes_pairPost_inert σ ψ
      pair := commutes_pairPost_pair σ ψ
      drop := commutes_pairPost_drop σ ψ }

/-- Every morphism has a substitution. -/
theorem exists_isSubstitution (h : Mor m n) :
    ∃ θ : PostIso σ h (valAt σ h), IsSubstitution σ ψ θ (Iso.refl _) := by
  refine Mor.induction (P := fun {m n} h =>
      ∃ θ : PostIso σ h (valAt σ h), IsSubstitution σ ψ θ (Iso.refl _))
    (fun n => exists_isSubstitution_inert σ ψ _ Mor.isInert_some) ?_ ?_ ?_ ?_ h
  · rintro m n f g ⟨γ⟩ ⟨θ, hθ⟩
    exact exists_isSubstitution_of_iso σ ψ (hθ.move γ)
  · rintro l m n q hq f ⟨θ, hθ⟩
    obtain ⟨θa, ha⟩ := exists_isSubstitution_inert σ ψ q hq
    exact ⟨_, ha.trans hθ⟩
  · rintro r n f ⟨θ, hθ⟩
    obtain ⟨θa, ha⟩ := exists_isSubstitution_pair σ ψ r
    exact ⟨_, ha.trans hθ⟩
  · rintro r n f ⟨θ, hθ⟩
    obtain ⟨θa, ha⟩ := exists_isSubstitution_drop σ ψ r
    exact ⟨_, ha.trans hθ⟩

/-- The substitution of a morphism. -/
def substitution (h : Mor m n) : PostIso σ h (valAt σ h) :=
  (exists_isSubstitution σ ψ h).choose

theorem isSubstitution_substitution (h : Mor m n) :
    IsSubstitution σ ψ (substitution σ ψ h) (Iso.refl _) :=
  (exists_isSubstitution σ ψ h).choose_spec

/-- The comparison at a composite. -/
def compAtMor (f : Mor l m) (g : Mor m n) : valAt σ (f.comp g) ≅ valAt σ f ⋙ valAt σ g :=
  postAppIso (substitution σ ψ g) f

/-- The comparisons are associative, target by target. -/
theorem compAtMor_assoc (f : Mor l m) (g : Mor m n) (h : Mor n p) (X : Fin l → A) :
    (compAtMor σ ψ (f.comp g) h).hom.app X ≫
        (valAt σ h).map ((compAtMor σ ψ f g).hom.app X) =
      (valCast σ (Mor.comp_assoc f g h)).app X ≫ (compAtMor σ ψ f (g.comp h)).hom.app X ≫
        (compAtMor σ ψ g h).hom.app ((valAt σ f).obj X) := by
  have hu := congr_app (((isSubstitution_substitution σ ψ g).trans
    (isSubstitution_substitution σ ψ h)).unique (isSubstitution_substitution σ ψ (g.comp h)) f) X
  rw [postApp_trans] at hu
  show (postApp (substitution σ ψ h) (f.comp g)).app X ≫
      (valAt σ h).map ((postApp (substitution σ ψ g) f).app X) = (valCast σ _).app X ≫
        (postApp (substitution σ ψ (g.comp h)) f).app X ≫ _
  rw [← hu, Category.assoc, Category.assoc, Category.assoc]
  show _ = _ ≫ _ ≫ _ ≫ _ ≫ (postAppIso (substitution σ ψ h) g).inv.app _ ≫
    (postAppIso (substitution σ ψ h) g).hom.app _
  rw [Iso.inv_hom_id_app]
  simp

/-- The comparison with an identity first. -/
theorem compAtMor_id_comp (g : Mor m n) (X : Fin m → A) :
    (compAtMor σ ψ (Mor.id m) g).hom.app X ≫ (valAt σ g).map ((idAt σ ψ m).hom.app X) =
      (valCast σ (Mor.id_comp g)).app X :=
  ((isSubstitution_substitution σ ψ g).atId X).trans (Category.comp_id _)

/-- The comparison with an identity last. -/
theorem compAtMor_comp_id (f : Mor m n) (X : Fin m → A) :
    (compAtMor σ ψ f (Mor.id n)).hom.app X ≫ (idAt σ ψ n).hom.app ((valAt σ f).obj X) =
      (valCast σ (Mor.comp_id f)).app X := by
  have : (valAt σ (Mor.id n)).Faithful := Functor.Faithful.of_iso (idAt σ ψ n).symm
  have h₁ := compAtMor_assoc σ ψ f (Mor.id n) (Mor.id n) X
  have h₂ := compAtMor_id_comp σ ψ (Mor.id n) ((valAt σ f).obj X)
  have h₃ := postApp_congr (substitution σ ψ (Mor.id n)) (Mor.comp_id f) X
  have h₄ : ∀ {g g' : Mor n n} (e : g = g'),
      (compAtMor σ ψ f g).hom.app X ≫ (valCast σ e).app ((valAt σ f).obj X) =
        (valCast σ (congrArg f.comp e)).app X ≫ (compAtMor σ ψ f g').hom.app X := by
    intro g g' e
    subst e
    simp
  have h₅ := congrArg (· ≫ (valAt σ (Mor.id n)).map ((idAt σ ψ n).hom.app ((valAt σ f).obj X))) h₁
  simp only [Category.assoc] at h₅
  rw [h₂] at h₅
  erw [h₄, valCast_trans_assoc] at h₅
  have h₆ : (valCast σ (congrArg (Mor.comp · (Mor.id n)) (Mor.comp_id f))).app X ≫
      (compAtMor σ ψ f (Mor.id n)).hom.app X =
        (compAtMor σ ψ (f.comp (Mor.id n)) (Mor.id n)).hom.app
        X ≫ (valAt σ (Mor.id n)).map ((valCast σ (Mor.comp_id f)).app X) := h₃
  erw [h₆] at h₅
  exact (valAt σ (Mor.id n)).map_injective ((Functor.map_comp _ _ _).trans
    ((cancel_epi _).1 h₅))

/-- At a generator the comparisons extend its action. -/
theorem compAtMor_gen {b : Mor l m} {Lb : (Fin l → A) ⥤ (Fin m → A)} {γ : PreIso σ b Lb}
    (g : Mor m n) (hb : Commutes (substitution σ ψ g) γ) :
    (compAtMor σ ψ b g).hom ≫ Functor.whiskerRight (genAt σ ψ γ).hom _ = (γ n).hom.app ⟨g⟩ := by
  ext X : 2
  exact ((isSubstitution_substitution σ ψ g).at_gen hb X).trans (Category.comp_id _)

/-- At a forgetting the comparisons extend its action. -/
theorem compAtMor_drop (g : Mor (r + 1) n) :
    (compAtMor σ ψ (dropMor r) g).hom ≫ Functor.whiskerRight (dropAt σ ψ r).hom _ =
      (dropIso σ r).hom.app ⟨g⟩ := by
  have h := compAtMor_gen σ ψ g (b := dropMor r) (isSubstitution_substitution σ ψ g).drop
  rw [genAt_dropIso] at h
  exact h

/-- At a splitting the comparisons extend its action. -/
theorem compAtMor_pair (g : Mor (r + 1) n) :
    (compAtMor σ ψ (pairMor r) g).hom ≫ Functor.whiskerRight (mergeAt σ ψ r).hom _ =
      (pairIso σ r).hom.app ⟨g⟩ := by
  have h := compAtMor_gen σ ψ g (b := pairMor r) (isSubstitution_substitution σ ψ g).pair
  rw [genAt_pairIso] at h
  exact h

/-- At a renumbering the comparisons extend its action. -/
theorem compAtMor_inert (q : Fin l → Option (Fin m)) (hq : Mor.IsInert q) (g : Mor m n) :
    (compAtMor σ ψ (Mor.inert q hq) g).hom ≫ Functor.whiskerRight (inertAt σ ψ q hq).hom _ =
      (inertIso σ q hq).hom.app ⟨g⟩ := by
  have h := compAtMor_gen σ ψ g (b := Mor.inert q hq)
    ((isSubstitution_substitution σ ψ g).inert q hq)
  rw [show genAt σ ψ (b := Mor.inert q hq) (Lb := inertLabel q hq) (fun _ => inertIso σ q hq) =
    inertAt σ ψ q hq from rfl] at h
  exact h

/-- The comparisons follow paths of the second morphism. -/
theorem compAtMor_right (f : Mor l m) {g g' : Mor m n} (γ : Path g g') :
    valPath σ (Mor.pathPre f γ) ≫ (compAtMor σ ψ f g').hom =
      (compAtMor σ ψ f g).hom ≫ Functor.whiskerLeft _ (valPath σ γ) := by
  have hm := ((isSubstitution_substitution σ ψ g).move γ).convert
    ((asIso (valPath σ γ)).symm ≪≫ Iso.refl _).symm (Iso.self_symm_id _).symm
  ext X : 2
  have h₁ := congr_app ((isSubstitution_substitution σ ψ g').unique hm f) X
  rw [postApp_convert, postApp_move] at h₁
  show (valPath σ (Mor.pathPre f γ)).app X ≫ (postApp (substitution σ ψ g') f).app X =
    (postApp (substitution σ ψ g) f).app X ≫ (valPath σ γ).app ((valAt σ f).obj X)
  rw [h₁, NatTrans.comp_app, Category.assoc, NatIso.isIso_inv_app, IsIso.hom_inv_id_assoc]
  simp

/-- The comparisons are associative. -/
theorem compAtMor_assoc' (f : Mor l m) (g : Mor m n) (h : Mor n p) :
    (compAtMor σ ψ (f.comp g) h).hom ≫ Functor.whiskerRight (compAtMor σ ψ f g).hom _ ≫
        (Functor.associator _ _ _).hom =
      valCast σ (Mor.comp_assoc f g h) ≫ (compAtMor σ ψ f (g.comp h)).hom ≫
        Functor.whiskerLeft _ (compAtMor σ ψ g h).hom := by
  ext X : 2
  exact (congrArg (_ ≫ ·) (Category.comp_id _)).trans (compAtMor_assoc σ ψ f g h X)

/-- The identity first is absorbed. -/
theorem compAtMor_id_comp' (g : Mor m n) :
    (compAtMor σ ψ (Mor.id m) g).hom ≫ Functor.whiskerRight (idAt σ ψ m).hom _ ≫
        (Functor.leftUnitor _).hom = valCast σ (Mor.id_comp g) := by
  ext X : 2
  exact (congrArg (_ ≫ ·) (Category.comp_id _)).trans (compAtMor_id_comp σ ψ g X)

/-- The identity last is absorbed. -/
theorem compAtMor_comp_id' (f : Mor m n) :
    (compAtMor σ ψ f (Mor.id n)).hom ≫ Functor.whiskerLeft _ (idAt σ ψ n).hom ≫
        (Functor.rightUnitor _).hom = valCast σ (Mor.comp_id f) := by
  ext X : 2
  exact (congrArg (_ ≫ ·) (Category.comp_id _)).trans (compAtMor_comp_id σ ψ f X)

/-- The coherent comparisons. -/
def valComparison : ValComparison σ ψ where
  comp f g := compAtMor σ ψ f g
  comp_left γ g := (substitution σ ψ g _).hom.naturality (Path.Homotopic.Quotient.mk γ)
  comp_right f _ _ γ := compAtMor_right σ ψ f γ
  assoc f g h := compAtMor_assoc' σ ψ f g h
  id_comp g := compAtMor_id_comp' σ ψ g
  comp_id f := compAtMor_comp_id' σ ψ f
  comp_inert q hq g := compAtMor_inert σ ψ q hq g
  comp_pair g := compAtMor_pair σ ψ g
  comp_drop g := compAtMor_drop σ ψ g

end FactorizationHomology.Bridge.HalfPlane

end
