/-
Endomorphisms of identities slide out of the pasting of a cut surface.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.FoldSlab
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.SlabComparison

/-!
# Central cells at a cut surface

The endomorphisms of the identity of an object act on the 1-morphisms at either side of it, and
these actions commute with all cells.  So when the outer parts of a surface cut in three are
changed by endomorphisms of the identities of the four vertices, those of the inner vertices go
into the middle part, which changes by a factor that does not depend on the outer parts or on
what is composed before it, and those of the outer vertices act on the whole surface.  A reading
in bimodule functors whose unit has scalar endomorphisms takes the latter to a multiple.

## Main results

* `FusionFieldTheory.Handles.exists_slide_paste`: **central cells slide out of a pasting.**
* `FusionFieldTheory.Handles.exists_reading_slide_eq_smul`: **and are read as a multiple.**
-/

open CategoryTheory CategoryTheory.Bicategory TensorCat TensorCat.FinBimodCat
open TensorCat.FinTensorCat (vect)
open scoped CategoryTheory.Bicategory

universe w

noncomputable section

namespace FusionFieldTheory.Handles

section Bicategory

variable {B : Type*} [Bicategory B] {a₀ a₁ a₂ a₃ o : B}

/-- An endomorphism of the identity of the source acting on a 1-morphism. -/
def slideLeft (la : 𝟙 a₀ ⟶ 𝟙 a₀) (f : a₀ ⟶ a₁) : f ⟶ f :=
  (λ_ f).inv ≫ la ▷ f ≫ (λ_ f).hom

/-- An endomorphism of the identity of the target acting on a 1-morphism. -/
def slideRight (f : a₀ ⟶ a₁) (om : 𝟙 a₁ ⟶ 𝟙 a₁) : f ⟶ f :=
  (ρ_ f).inv ≫ f ◁ om ≫ (ρ_ f).hom

/-- The action of the source commutes with every cell. -/
theorem slideLeft_naturality (la : 𝟙 a₀ ⟶ 𝟙 a₀) {f g : a₀ ⟶ a₁} (η : f ⟶ g) :
    slideLeft la f ≫ η = η ≫ slideLeft la g := by
  simp only [slideLeft, Category.assoc, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
    leftUnitor_naturality]

/-- The action of the target commutes with every cell. -/
theorem slideRight_naturality {f g : a₀ ⟶ a₁} (η : f ⟶ g) (om : 𝟙 a₁ ⟶ 𝟙 a₁) :
    slideRight f om ≫ η = η ≫ slideRight g om := by
  simp only [slideRight, Category.assoc, rightUnitor_inv_naturality_assoc,
    ← rightUnitor_naturality, whisker_exchange_assoc]

theorem slideLeft_whiskerRight (la : 𝟙 a₀ ⟶ 𝟙 a₀) (f : a₀ ⟶ a₁) (g : a₁ ⟶ a₂) :
    slideLeft la f ▷ g = slideLeft la (f ≫ g) := by
  simp only [slideLeft]
  bicategory

theorem slideRight_whiskerRight (f : a₀ ⟶ a₁) (om : 𝟙 a₁ ⟶ 𝟙 a₁) (g : a₁ ⟶ a₂) :
    slideRight f om ▷ g = f ◁ slideLeft om g := by
  simp only [slideLeft, slideRight]
  bicategory

theorem whiskerLeft_slideRight (f : a₀ ⟶ a₁) (g : a₁ ⟶ a₂) (om : 𝟙 a₂ ⟶ 𝟙 a₂) :
    f ◁ slideRight g om = slideRight (f ≫ g) om := by
  simp only [slideRight]
  bicategory

/-- **Central cells slide out of a pasting.**  Let `v` be pasted from outer parts changed by
endomorphisms of the identities of the four vertices, around a middle part after a cell `L`.
Then those of the inner vertices go into the middle part and those of the outer vertices act on
the whole of a surface `v₁` pasted from the unchanged outer parts.  The new middle part depends
on the old one and the inner endomorphisms alone. -/
theorem exists_slide_paste {b₁ : a₁ ⟶ o} {d : a₁ ⟶ a₂} {b₂ : a₂ ⟶ o} (om : 𝟙 a₁ ⟶ 𝟙 a₁)
    (la' : 𝟙 a₂ ⟶ 𝟙 a₂) (mid' : b₁ ⟶ d ≫ b₂) :
    ∃ mid : b₁ ⟶ d ≫ b₂, ∀ {t : a₀ ⟶ a₃} {f : a₀ ⟶ a₁} {k : a₂ ⟶ a₃} {c : a₃ ⟶ o}
      {x : a₀ ⟶ o} (E : t ≅ f ≫ d ≫ k) (la : 𝟙 a₀ ⟶ 𝟙 a₀) (mu : 𝟙 a₃ ⟶ 𝟙 a₃)
      (gp : x ⟶ f ≫ b₁) (g : b₂ ⟶ k ≫ c) (L : b₁ ⟶ b₁) (v : x ⟶ t ≫ c),
      let e := whiskerRightIso E c ≪≫ α_ f (d ≫ k) c ≪≫ whiskerLeftIso f (α_ d k c)
      v ≫ e.hom = (gp ≫ (slideLeft la f ≫ slideRight f om) ▷ b₁) ≫
          f ◁ ((L ≫ mid') ≫ d ◁ (g ≫ (slideLeft la' k ≫ slideRight k mu) ▷ c)) →
      ∃ v₁ : x ⟶ t ≫ c, v₁ ≫ e.hom = gp ≫ f ◁ ((L ≫ mid) ≫ d ◁ g) ∧
        v = slideLeft la x ≫ v₁ ≫ slideRight t mu ▷ c := by
  refine ⟨slideLeft om b₁ ≫ mid' ≫ d ◁ slideLeft la' b₂,
    fun {t f k c x} E la mu gp g L v => ?_⟩
  intro e hv
  refine ⟨(gp ≫ f ◁ ((L ≫ slideLeft om b₁ ≫ mid' ≫ d ◁ slideLeft la' b₂) ≫ d ◁ g)) ≫ e.inv,
    by simp, ?_⟩
  have he : slideRight t mu ▷ c ≫ e.hom = e.hom ≫ f ◁ d ◁ (slideRight k mu ▷ c) := by
    simp only [e, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, ← comp_whiskerRight_assoc,
      slideRight_naturality E.hom mu, ← whiskerLeft_slideRight f (d ≫ k) mu,
      ← whiskerLeft_slideRight d k mu]
    bicategory
  have hgp : gp ≫ slideLeft la (f ≫ b₁) = slideLeft la x ≫ gp :=
    (slideLeft_naturality la gp).symm
  have hL : slideLeft om b₁ ≫ L = L ≫ slideLeft om b₁ := slideLeft_naturality om L
  have hg : g ≫ slideLeft la' (k ≫ c) = slideLeft la' b₂ ≫ g :=
    (slideLeft_naturality la' g).symm
  rw [← cancel_mono e.hom]
  simp only [Category.assoc, he, Iso.inv_hom_id_assoc, hv]
  simp only [comp_whiskerRight, Category.assoc, slideLeft_whiskerRight la f b₁,
    slideLeft_whiskerRight la' k c, slideRight_whiskerRight f om b₁, reassoc_of% hgp,
    reassoc_of% hg, whiskerLeft_comp]
  simp only [← whiskerLeft_comp]
  simp only [reassoc_of% hL]

end Bicategory

section Reading

variable {k : Type w} [Field k] {S : Type*} [Bicategory S] {a : Option (Fin 4) → S}
  {Q₂ : FinBimodCat k (vect k) (vect k)} (R : HomReading a (slabCats (regular (vect k)) Q₂))

/-- Where the unit has scalar endomorphisms, an endomorphism of the identity of the source is
read as a multiple. -/
theorem HomReading.exists_map_slideLeft {ι : Type*} {a : ι → S}
    {c : ι → FinBimodCat k (vect k) (vect k)} (R : HomReading a c) (i : ι)
    (hi : ∀ φ : 𝟙 (c i) ⟶ 𝟙 (c i), ∃ r : k, φ = r • 𝟙 (𝟙 (c i))) (la : 𝟙 (a i) ⟶ 𝟙 (a i)) :
    ∃ r : k, ∀ {n : ι} (x : a i ⟶ a n),
      (R.hom i n).map (slideLeft la x) = r • 𝟙 ((R.hom i n).obj x) := by
  obtain ⟨r, hr⟩ := hi ((R.idIso i).hom ≫ (R.hom i i).map la ≫ (R.idIso i).inv)
  have h : (R.hom i i).map la = r • 𝟙 _ := by
    rw [← cancel_epi (R.idIso i).hom, ← cancel_mono (R.idIso i).inv, Category.assoc, hr]
    simp
  refine ⟨r, fun {n} x => ?_⟩
  have hm : (R.hom i n).map (la ▷ x) = r • 𝟙 _ := by
    have hw : (r • 𝟙 ((R.hom i i).obj (𝟙 (a i)))) ▷ (R.hom i n).obj x =
        r • 𝟙 ((R.hom i i).obj (𝟙 (a i)) ≫ (R.hom i n).obj x) :=
      ((postcomp _ ((R.hom i n).obj x)).map_smul _ _).trans
        (congrArg (r • ·) ((postcomp _ ((R.hom i n).obj x)).map_id _))
    have := R.compIso_natural_left la x
    rw [h, hw, Linear.smul_comp, Category.id_comp] at this
    rw [← cancel_epi (R.compIso (𝟙 (a i)) x).hom]
    exact this.symm.trans ((Linear.comp_smul _ _ _ _ _ _).trans
      (congrArg (r • ·) (Category.comp_id _))).symm
  refine ((R.hom i n).map_comp _ _).trans ?_
  refine (congrArg (_ ≫ ·) (((R.hom i n).map_comp _ _).trans ((congrArg (· ≫ _) hm).trans
    ((Linear.smul_comp _ _ _ _ _ _).trans (congrArg (r • ·) (Category.id_comp _)))))).trans ?_
  refine (Linear.comp_smul _ _ _ _ _ _).trans (congrArg (r • ·) ?_)
  exact ((R.hom i n).map_comp _ _).symm.trans
    ((congrArg (R.hom i n).map (λ_ x).inv_hom_id).trans ((R.hom i n).map_id _))

/-- Where the unit has scalar endomorphisms, an endomorphism of the identity of the target is
read, after any further side, as a multiple. -/
theorem HomReading.exists_map_slideRight {ι : Type*} {a : ι → S}
    {c : ι → FinBimodCat k (vect k) (vect k)} (R : HomReading a c) (i : ι)
    (hi : ∀ φ : 𝟙 (c i) ⟶ 𝟙 (c i), ∃ r : k, φ = r • 𝟙 (𝟙 (c i))) (mu : 𝟙 (a i) ⟶ 𝟙 (a i)) :
    ∃ r : k, ∀ {m n : ι} (t : a m ⟶ a i) (u : a i ⟶ a n),
      (R.hom m n).map (slideRight t mu ▷ u) = r • 𝟙 ((R.hom m n).obj (t ≫ u)) := by
  obtain ⟨r, hr⟩ := R.exists_map_slideLeft i hi mu
  refine ⟨r, fun {m n} t u => ?_⟩
  have := R.compIso_natural_right t (slideLeft mu u)
  rw [hr u, show (R.hom m i).obj t ◁ (r • 𝟙 ((R.hom i n).obj u)) = r • 𝟙 _ from
    ((precomp _ ((R.hom m i).obj t)).map_smul _ _).trans
      (congrArg (r • ·) ((precomp _ ((R.hom m i).obj t)).map_id _)),
    Linear.smul_comp, Category.id_comp] at this
  rw [slideRight_whiskerRight, ← cancel_epi (R.compIso t u).hom]
  exact this.symm.trans ((Linear.comp_smul _ _ _ _ _ _).trans
    (congrArg (r • ·) (Category.comp_id _))).symm

/-- **Central cells at the outer vertices are read as a multiple**, the same for all surfaces
between the given sides. -/
theorem exists_reading_slide_eq_smul (la : 𝟙 (a (some 0)) ⟶ 𝟙 (a (some 0)))
    (mu : 𝟙 (a (some 3)) ⟶ 𝟙 (a (some 3))) :
    ∃ r : k, ∀ {c₃ : a (some 3) ⟶ a none}
      (u₃ : (R.hom (some 3) none).obj c₃ ≅ 𝟙 (regular (vect k)))
      {c₀ : a (some 0) ⟶ a none}
      (u₀ : 𝟙 (regular (vect k)) ⟶ (R.hom (some 0) none).obj c₀)
      {t : a (some 0) ⟶ a (some 3)} (v₁ : c₀ ⟶ t ≫ c₃),
      let out : (regular (vect k) ⟶ regular (vect k)) := (R.hom (some 0) (some 3)).obj t
      let vec : (c₀ ⟶ t ≫ c₃) → (𝟙 (regular (vect k)) ⟶ out) := fun v =>
        (u₀ ≫ (R.hom (some 0) none).map v ≫ (R.legIso u₃ t).hom) ≫ (ρ_ _).hom
      vec (slideLeft la c₀ ≫ v₁ ≫ slideRight t mu ▷ c₃) = r • vec v₁ := by
  obtain ⟨r₀, hr₀⟩ := R.exists_map_slideLeft (some 0) exists_eq_smul_id_regular la
  obtain ⟨r₃, hr₃⟩ := R.exists_map_slideRight (some 3) exists_eq_smul_id_regular mu
  refine ⟨r₀ * r₃, fun {c₃} u₃ {c₀} u₀ {t} v₁ => ?_⟩
  intro out vec
  have hmap : (R.hom (some 0) none).map (slideLeft la c₀ ≫ v₁ ≫ slideRight t mu ▷ c₃) =
      (r₀ * r₃) • (R.hom (some 0) none).map v₁ := by
    refine ((R.hom (some 0) none).map_comp _ _).trans ((congrArg₂ (· ≫ ·) (hr₀ c₀)
      (((R.hom (some 0) none).map_comp _ _).trans ((congrArg (_ ≫ ·) (hr₃ t c₃)).trans
        ((Linear.comp_smul _ _ _ _ _ _).trans (congrArg (r₃ • ·) (Category.comp_id _)))))).trans ?_)
    refine (Linear.smul_comp _ _ _ _ _ _).trans ?_
    rw [Category.id_comp, smul_smul]
  simp only [vec]
  rw [hmap]
  refine (congrArg (· ≫ (ρ_ out).hom) ((congrArg (u₀ ≫ ·) (Linear.smul_comp _ _ _ _ _ _)).trans
    (Linear.comp_smul _ _ _ _ _ _))).trans (Linear.smul_comp _ _ _ _ _ _)

end Reading

end FusionFieldTheory.Handles
