/-
Braided functors out of pairs with one image.
-/
import Canon.Lemmas.FieldTheoryResults.Dicategory.StrictPairs

/-!
# Braided functors out of pairs with one image

A functor on the pairs with one image of two strictly monoidal functors is braided once its value
at a pair of tensor products is split as the tensor product of the values, naturally and
compatibly with reassociation, exchange and removal of the units. When a strictly monoidal
functor takes the splittings to identities, the composite with it has the structure of the
composite with a projection that it equals.

## Main definitions

* `FieldTheoryResults.StrictPullback.Splitting`: splittings.
* `FieldTheoryResults.StrictPullback.Splitting.braided`: the braided structure.

## Main results

* `FieldTheoryResults.StrictPullback.Splitting.comp_eq`: composites with strictly monoidal functors.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal (ε μ μ_natural)

noncomputable section

namespace FieldTheoryResults

universe u v

/-- Braided functors that are equal and have the same comparisons are equal with their
structures. -/
theorem sigma_braided_ext {X E : Type u} [Category.{v} X] [Category.{v} E]
    [MonoidalCategory X] [BraidedCategory X] [MonoidalCategory E] [BraidedCategory E]
    {J K : X ⥤ E} [hJ : J.Braided] [hK : K.Braided] (h : J = K)
    (hε : ε J ≫ eqToHom (congrArg (fun L : X ⥤ E => L.obj (𝟙_ X)) h) = ε K)
    (hμ : ∀ x y, μ J x y ≫ eqToHom (congrArg (fun L : X ⥤ E => L.obj (x ⊗ y)) h) =
      eqToHom (congrArg₂ (· ⊗ ·) (Functor.congr_obj h x) (Functor.congr_obj h y)) ≫ μ K x y) :
    (⟨J, hJ⟩ : Σ L : X ⥤ E, L.Braided) = ⟨K, hK⟩ := by
  subst h
  refine congrArg (Sigma.mk J) (Functor.Braided.toMonoidal_injective J
    (Functor.Monoidal.toLaxMonoidal_injective J (Functor.LaxMonoidal.ext ?_
      (funext fun x => funext fun y => ?_))))
  · simpa using hε
  · simpa using hμ x y

namespace StrictPullback

open IsStrictlyMonoidal

variable {A B C D : Type u} [Category.{v} A] [Category.{v} B] [Category.{v} C]
  [Category.{v} D] [MonoidalCategory A] [SymmetricCategory A] [MonoidalCategory B]
  [SymmetricCategory B] [MonoidalCategory C] [SymmetricCategory C] [MonoidalCategory D]
  [SymmetricCategory D] {F : A ⥤ B} {G : C ⥤ B} [F.Braided] [G.Braided] [IsStrictlyMonoidal F]
  [IsStrictlyMonoidal G] [IsIsofibration G]

/-- A splitting of a functor on pairs: its value at a pair of tensor products is the tensor
product of the values, compatibly with the constraints of the components. -/
structure Splitting (H : StrictPullback F G ⥤ D) where
  /-- The comparison. -/
  split (x y : StrictPullback F G) : H.obj (tensorPair x y) ≅ H.obj x ⊗ H.obj y
  /-- The comparison of units. -/
  unit : H.obj unitPair ≅ 𝟙_ D
  /-- It is natural. -/
  natural {x x' y y' : StrictPullback F G} (f : x ⟶ x') (g : y ⟶ y') :
    (split x y).hom ≫ (H.map f ⊗ₘ H.map g) = H.map (tensorPairMap f g) ≫ (split x' y').hom
  /-- It commutes with moving brackets. -/
  split_assoc (x y z : StrictPullback F G)
    (χ : tensorPair (tensorPair x y) z ⟶ tensorPair x (tensorPair y z))
    (h₁ : χ.fst = (α_ x.fst y.fst z.fst).hom) (h₂ : χ.snd = (α_ x.snd y.snd z.snd).hom) :
    (split (tensorPair x y) z).hom ≫ ((split x y).hom ▷ H.obj z) ≫ (α_ _ _ _).hom =
      H.map χ ≫ (split x (tensorPair y z)).hom ≫ (H.obj x ◁ (split y z).hom)
  /-- It commutes with exchanging the factors. -/
  split_braiding (x y : StrictPullback F G) (χ : tensorPair x y ⟶ tensorPair y x)
    (h₁ : χ.fst = (β_ x.fst y.fst).hom) (h₂ : χ.snd = (β_ x.snd y.snd).hom) :
    (split x y).hom ≫ (β_ _ _).hom = H.map χ ≫ (split y x).hom
  /-- It commutes with removing the units. -/
  split_removal (x : StrictPullback F G) (χ : tensorPair x unitPair ⟶ x)
    (h₁ : χ.fst = (ρ_ x.fst).hom) (h₂ : χ.snd = (ρ_ x.snd).hom) :
    (split x unitPair).hom ≫ (H.obj x ◁ unit.hom) ≫ (ρ_ (H.obj x)).hom = H.map χ

namespace Splitting

variable {H : StrictPullback F G ⥤ D} (S : Splitting H)

/-- The comparison of values with tensor products. -/
def μIso (x y : StrictPullback F G) : H.obj x ⊗ H.obj y ≅ H.obj (x ⊗ y) :=
  (S.split x y).symm ≪≫ H.mapIso (tensorIso x y).symm

/-- The comparison of the unit with the value at the unit. -/
def εIso : 𝟙_ D ≅ H.obj (𝟙_ (StrictPullback F G)) :=
  S.unit.symm ≪≫ H.mapIso unitIso.symm

omit [IsIsofibration G] in
/-- The inverse of the splitting is natural. -/
theorem inv_natural {x x' y y' : StrictPullback F G} (f : x ⟶ x') (g : y ⟶ y') :
    (H.map f ⊗ₘ H.map g) ≫ (S.split x' y').inv =
      (S.split x y).inv ≫ H.map (tensorPairMap f g) := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, S.natural]

/-- The comparisons are natural. -/
theorem μIso_natural {x x' y y' : StrictPullback F G} (f : x ⟶ x') (g : y ⟶ y') :
    (H.map f ⊗ₘ H.map g) ≫ (S.μIso x' y').hom = (S.μIso x y).hom ≫ H.map (f ⊗ₘ g) := by
  simp only [μIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  rw [← Category.assoc, S.inv_natural, Category.assoc, Category.assoc, ← H.map_comp,
    ← H.map_comp, tensorPairMap_comp_inv]

/-- The comparisons commute with the associators. -/
theorem μIso_associator (x y z : StrictPullback F G) :
    ((S.μIso x y).hom ▷ H.obj z) ≫ (S.μIso (x ⊗ y) z).hom ≫ H.map (α_ x y z).hom =
      (α_ _ _ _).hom ≫ (H.obj x ◁ (S.μIso y z).hom) ≫ (S.μIso x (y ⊗ z)).hom := by
  have h := S.split_assoc x y z (reassociation x y z) (reassociation_fst x y z)
    (reassociation_snd x y z)
  have hl : H.map (tensorIso x y).inv ▷ H.obj z ≫ (S.split (x ⊗ y) z).inv =
      (S.split (tensorPair x y) z).inv ≫ H.map (tensorPairMap (tensorIso x y).inv (𝟙 z)) := by
    rw [← S.inv_natural, H.map_id, tensorHom_id]
  have hr : H.obj x ◁ H.map (tensorIso y z).inv ≫ (S.split x (y ⊗ z)).inv =
      (S.split x (tensorPair y z)).inv ≫ H.map (tensorPairMap (𝟙 x) (tensorIso y z).inv) := by
    rw [← S.inv_natural, H.map_id, id_tensorHom]
  have hc : tensorPairMap (tensorIso x y).inv (𝟙 z) ≫ (tensorIso (x ⊗ y) z).inv ≫
      (α_ x y z).hom = reassociation x y z ≫ tensorPairMap (𝟙 x) (tensorIso y z).inv ≫
        (tensorIso x (y ⊗ z)).inv := by
    simp only [reassociation, Category.assoc]
    have e : tensorPairMap (𝟙 x) (tensorIso y z).hom ≫ tensorPairMap (𝟙 x) (tensorIso y z).inv =
        𝟙 _ := by
      refine hom_ext ?_ ?_
      · show (𝟙 x.fst ⊗ₘ 𝟙 (y.fst ⊗ z.fst)) ≫ (𝟙 x.fst ⊗ₘ 𝟙 (y.fst ⊗ z.fst)) = 𝟙 _
        simp
      · show (𝟙 x.snd ⊗ₘ (sndIso y z).hom) ≫ (𝟙 x.snd ⊗ₘ (sndIso y z).inv) = 𝟙 _
        simp
    rw [reassoc_of% e, Iso.hom_inv_id, Category.comp_id]
  simp only [μIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, comp_whiskerRight,
    whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% hl, reassoc_of% hr]
  simp only [← H.map_comp]
  rw [hc, H.map_comp, H.map_comp, ← cancel_epi ((S.split x y).hom ▷ H.obj z),
    ← cancel_epi (S.split (tensorPair x y) z).hom]
  simp only [hom_inv_whiskerRight_assoc, Iso.hom_inv_id_assoc]
  rw [reassoc_of% h]
  simp

/-- The comparisons commute with the braidings. -/
theorem μIso_braiding (x y : StrictPullback F G) :
    (S.μIso x y).hom ≫ H.map (β_ x y).hom = (β_ _ _).hom ≫ (S.μIso y x).hom := by
  have h := S.split_braiding x y (exchange x y) (exchange_fst x y) (exchange_snd x y)
  have hc : exchange x y ≫ (tensorIso y x).inv = (tensorIso x y).inv ≫ (β_ x y).hom := by
    simp [exchange]
  simp only [μIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc, ← H.map_comp]
  rw [← hc, ← cancel_epi (S.split x y).hom, Iso.hom_inv_id_assoc, reassoc_of% h,
    Iso.hom_inv_id_assoc, H.map_comp]

/-- The comparisons commute with the right unitors. -/
theorem μIso_rightUnitor (x : StrictPullback F G) :
    (H.obj x ◁ S.εIso.hom) ≫ (S.μIso x (𝟙_ _)).hom ≫ H.map (ρ_ x).hom =
      (ρ_ (H.obj x)).hom := by
  have h := S.split_removal x (removal x) (removal_fst x) (removal_snd x)
  have hr : H.obj x ◁ H.map unitIso.inv ≫ (S.split x (𝟙_ _)).inv =
      (S.split x unitPair).inv ≫ H.map (tensorPairMap (𝟙 x) unitIso.inv) := by
    rw [← S.inv_natural, H.map_id, id_tensorHom]
  simp only [μIso, εIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, whiskerLeft_comp,
    Category.assoc]
  rw [reassoc_of% hr]
  simp only [← H.map_comp]
  show _ ≫ _ ≫ H.map (removal x) = _
  rw [← h]
  simp

/-- **The braided structure of a split functor on pairs.** -/
@[instance_reducible]
def braided : H.Braided where
  toMonoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := S.εIso
      μIso := S.μIso
      μIso_hom_natural_left := fun f y => by
        rw [← tensorHom_id, ← tensorHom_id, ← H.map_id]
        exact S.μIso_natural f (𝟙 y)
      μIso_hom_natural_right := fun y f => by
        rw [← id_tensorHom, ← id_tensorHom, ← H.map_id]
        exact S.μIso_natural (𝟙 y) f
      associativity := S.μIso_associator
      left_unitality := fun x => by
        rw [← braiding_rightUnitor, ← braiding_rightUnitor x, H.map_comp,
          reassoc_of% S.μIso_braiding, ← Category.assoc (_ ▷ _),
          BraidedCategory.braiding_naturality_left, Category.assoc, S.μIso_rightUnitor]
      right_unitality := fun x => (S.μIso_rightUnitor x).symm }
  braided x y := S.μIso_braiding x y

/-- **A composite with a strictly monoidal functor.** When it takes the splittings to identities,
it is, with its structure, any equal functor whose comparisons are read on pairs. -/
theorem comp_eq {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
    {K : D ⥤ E} [K.Braided] [IsStrictlyMonoidal K] {P : StrictPullback F G ⥤ E} [hP : P.Braided]
    (h : H ⋙ K = P) (hu : ∃ e, K.map S.unit.hom = eqToHom e)
    (hσ : ∀ x y, ∃ e, K.map (S.split x y).hom = eqToHom e)
    (hPε : ∃ e, ε P = eqToHom e ≫ P.map unitIso.inv)
    (hPμ : ∀ x y, ∃ e, μ P x y = eqToHom e ≫ P.map (tensorIso x y).inv) :
    letI := S.braided
    (⟨H ⋙ K, inferInstance⟩ : Σ J : StrictPullback F G ⥤ E, J.Braided) = ⟨P, hP⟩ := by
  let := S.braided
  have hmap : ∀ {a b : StrictPullback F G} (φ : a ⟶ b), K.map (H.map φ) =
      eqToHom (Functor.congr_obj h a) ≫ P.map φ ≫ eqToHom (Functor.congr_obj h b).symm :=
    fun φ => Functor.congr_hom h φ
  refine sigma_braided_ext h ?_ fun x y => ?_
  · obtain ⟨e, he⟩ := hu
    obtain ⟨e', he'⟩ := hPε
    have hi : K.map S.unit.inv = eqToHom e.symm := by
      rw [← cancel_epi (K.map S.unit.hom), ← K.map_comp, Iso.hom_inv_id, K.map_id, he,
        eqToHom_trans, eqToHom_refl]
    show (ε K ≫ K.map (S.unit.inv ≫ H.map unitIso.inv)) ≫ _ = ε P
    rw [he', K.map_comp, hi, hmap, IsStrictlyMonoidal.ε_eq]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
      eqToHom_trans_assoc]
  · obtain ⟨e, he⟩ := hσ x y
    obtain ⟨e', he'⟩ := hPμ x y
    have hi : K.map (S.split x y).inv = eqToHom e.symm := by
      rw [← cancel_epi (K.map (S.split x y).hom), ← K.map_comp, Iso.hom_inv_id, K.map_id, he,
        eqToHom_trans, eqToHom_refl]
    show (μ K _ _ ≫ K.map ((S.split x y).inv ≫ H.map (tensorIso x y).inv)) ≫ _ = _
    rw [he', K.map_comp, hi, hmap, IsStrictlyMonoidal.μ_eq]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
      eqToHom_trans_assoc]

end Splitting

/-- A strictly monoidal functor after the first projection has comparisons read on pairs. -/
theorem comparisons_fst {E : Type u} [Category.{v} E] [MonoidalCategory E]
    [BraidedCategory E] (L : A ⥤ E) [L.Braided] [IsStrictlyMonoidal L] :
    (∃ e, ε (π₁ F G ⋙ L) = eqToHom e ≫ (π₁ F G ⋙ L).map unitIso.inv) ∧
      ∀ x y, ∃ e, μ (π₁ F G ⋙ L) x y = eqToHom e ≫ (π₁ F G ⋙ L).map (tensorIso x y).inv :=
  ⟨⟨_, congrArg₂ (· ≫ ·) (IsStrictlyMonoidal.ε_eq (F := L)) (congrArg L.map ε_fst)⟩, fun x y =>
    ⟨_, congrArg₂ (· ≫ ·) (IsStrictlyMonoidal.μ_eq (F := L) x.fst y.fst)
      (congrArg L.map (μ_fst x y))⟩⟩

/-- A strictly monoidal functor after the second projection has comparisons read on pairs. -/
theorem comparisons_snd {E : Type u} [Category.{v} E] [MonoidalCategory E]
    [BraidedCategory E] (L : C ⥤ E) [L.Braided] [IsStrictlyMonoidal L] :
    (∃ e, ε (π₂ F G ⋙ L) = eqToHom e ≫ (π₂ F G ⋙ L).map unitIso.inv) ∧
      ∀ x y, ∃ e, μ (π₂ F G ⋙ L) x y = eqToHom e ≫ (π₂ F G ⋙ L).map (tensorIso x y).inv :=
  ⟨⟨_, congrArg₂ (· ≫ ·) (IsStrictlyMonoidal.ε_eq (F := L)) (congrArg L.map ε_snd)⟩, fun x y =>
    ⟨_, congrArg₂ (· ≫ ·) (IsStrictlyMonoidal.μ_eq (F := L) x.snd y.snd)
      (congrArg L.map (μ_snd x y))⟩⟩

end StrictPullback

end FieldTheoryResults
