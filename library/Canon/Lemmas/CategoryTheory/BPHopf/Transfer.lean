/-
Transport of BP Hopf algebras along braided functors.
-/
import Canon.CategoryTheory.Monoidal.BPHopf.Factorizable
import Canon.CategoryTheory.Monoidal.BPHopf.StructureMaps
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Transport of BP Hopf algebras

A braided monoidal functor and an isomorphism of the image of the underlying object carry a BP
Hopf algebra to a BP Hopf algebra.  The proof follows equations along squares `Sq`, which are
closed under composition and tensor product and hold for all coherence maps and braidings.

## Main results

* `CategoryTheory.BPHopfObj.Transfer.exists_image`: the images of the structure maps along the
  isomorphism form a BP Hopf algebra.
* `CategoryTheory.BPHopfObj.exists_hasStructureMaps_of_iso`: eight morphisms that correspond to
  those of a BP Hopf algebra form one, to which it is carried.
-/

universe v u v' u'

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped MonObj ComonObj HopfObj

noncomputable section

namespace CategoryTheory.BPHopfObj

namespace Transfer

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [BraidedCategory D]
  (F : C ⥤ D) [F.Braided]

/-- A morphism `g` is the image of `f` read through the identifications `a` and `b`. -/
def Sq {A B : C} {A' B' : D} (a : F.obj A ≅ A') (b : F.obj B ≅ B') (f : A ⟶ B) (g : A' ⟶ B') :
    Prop :=
  F.map f ≫ b.hom = a.hom ≫ g

/-- The identification of the unit. -/
def unitIso : F.obj (𝟙_ C) ≅ 𝟙_ D := (Functor.Monoidal.εIso F).symm

/-- The identification of a tensor product. -/
def tensorIso' {A B : C} {A' B' : D} (a : F.obj A ≅ A') (b : F.obj B ≅ B') :
    F.obj (A ⊗ B) ≅ A' ⊗ B' :=
  (Functor.Monoidal.μIso F A B).symm ≪≫ (a ⊗ᵢ b)

variable {A B E : C} {A' B' E' : D} {a : F.obj A ≅ A'} {b : F.obj B ≅ B'} {c : F.obj E ≅ E'}

/-- The image of a morphism read through two identifications. -/
def tr (a : F.obj A ≅ A') (b : F.obj B ≅ B') (f : A ⟶ B) : A' ⟶ B' := a.inv ≫ F.map f ≫ b.hom

omit [MonoidalCategory C] [BraidedCategory C] [MonoidalCategory D] [BraidedCategory D]
  [F.Braided] in
/-- The image read through the identifications is one. -/
theorem Sq.mk (f : A ⟶ B) : Sq F a b f (tr F a b f) := (Iso.hom_inv_id_assoc a _).symm

omit [MonoidalCategory C] [BraidedCategory C] [MonoidalCategory D] [BraidedCategory D]
  [F.Braided] in
/-- The image of a morphism is unique. -/
theorem Sq.eq {f f' : A ⟶ B} {g g' : A' ⟶ B'} (h : Sq F a b f g) (h' : Sq F a b f' g')
    (e : f = f') : g = g' := by
  subst e
  exact (cancel_epi a.hom).1 (h.symm.trans h')

omit [MonoidalCategory C] [BraidedCategory C] [MonoidalCategory D] [BraidedCategory D]
  [F.Braided] in
/-- Identities correspond. -/
theorem Sq.id : Sq F a a (𝟙 A) (𝟙 A') := by simp [Sq]

omit [MonoidalCategory C] [BraidedCategory C] [MonoidalCategory D] [BraidedCategory D]
  [F.Braided] in
/-- Composites of corresponding morphisms correspond. -/
theorem Sq.comp {f : A ⟶ B} {g : A' ⟶ B'} {f' : B ⟶ E} {g' : B' ⟶ E'} (h : Sq F a b f g)
    (h' : Sq F b c f' g') : Sq F a c (f ≫ f') (g ≫ g') := by
  rw [Sq, F.map_comp, Category.assoc, h', ← Category.assoc, h, Category.assoc]

variable {A₁ B₁ : C} {A₁' B₁' : D} {a₁ : F.obj A₁ ≅ A₁'} {b₁ : F.obj B₁ ≅ B₁'}

/-- Tensor products of corresponding morphisms correspond. -/
theorem Sq.tensor {f : A ⟶ B} {g : A' ⟶ B'} {f₁ : A₁ ⟶ B₁} {g₁ : A₁' ⟶ B₁'} (h : Sq F a b f g)
    (h₁ : Sq F a₁ b₁ f₁ g₁) :
    Sq F (tensorIso' F a a₁) (tensorIso' F b b₁) (f ⊗ₘ f₁) (g ⊗ₘ g₁) := by
  simp only [Sq, tensorIso', Iso.trans_hom, Iso.symm_hom, tensorIso_hom,
    Functor.Monoidal.μIso_inv, Category.assoc]
  rw [← Functor.OplaxMonoidal.δ_natural_assoc, tensorHom_comp_tensorHom, h, h₁,
    ← tensorHom_comp_tensorHom]

/-- Whiskerings on the left correspond. -/
theorem Sq.whiskerLeft {f₁ : A₁ ⟶ B₁} {g₁ : A₁' ⟶ B₁'} (h₁ : Sq F a₁ b₁ f₁ g₁) :
    Sq F (tensorIso' F a a₁) (tensorIso' F a b₁) (A ◁ f₁) (A' ◁ g₁) := by
  simpa only [id_tensorHom] using Sq.tensor F (Sq.id F (a := a)) h₁

/-- Whiskerings on the right correspond. -/
theorem Sq.whiskerRight {f : A ⟶ B} {g : A' ⟶ B'} (h : Sq F a b f g) :
    Sq F (tensorIso' F a a₁) (tensorIso' F b a₁) (f ▷ A₁) (g ▷ A₁') := by
  simpa only [tensorHom_id] using Sq.tensor F h (Sq.id F (a := a₁))

omit [MonoidalCategory C] [BraidedCategory C] [MonoidalCategory D] [BraidedCategory D]
  [F.Braided] in
/-- Inverses of corresponding isomorphisms correspond. -/
theorem Sq.symm {f : A ≅ B} {g : A' ≅ B'} (h : Sq F a b f.hom g.hom) :
    Sq F b a f.inv g.inv := by
  rw [Sq, ← cancel_mono g.hom, Category.assoc, Category.assoc, g.inv_hom_id, Category.comp_id,
    ← h, ← F.map_comp_assoc, f.inv_hom_id, F.map_id, Category.id_comp]

/-- Associators correspond. -/
theorem Sq.associator : Sq F (tensorIso' F (tensorIso' F a b) c)
    (tensorIso' F a (tensorIso' F b c)) (α_ A B E).hom (α_ A' B' E').hom := by
  simp only [Sq, tensorIso', Iso.trans_hom, Iso.symm_hom, tensorIso_hom,
    Functor.Monoidal.μIso_inv, Category.assoc, Functor.Monoidal.map_associator,
    Functor.Monoidal.μ_δ_assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
    ← Category.assoc (Functor.LaxMonoidal.μ F B E), Functor.Monoidal.μ_δ]
  rw [← associator_naturality, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp]

/-- Inverse associators correspond. -/
theorem Sq.associatorInv : Sq F (tensorIso' F a (tensorIso' F b c))
    (tensorIso' F (tensorIso' F a b) c) (α_ A B E).inv (α_ A' B' E').inv :=
  (Sq.associator F).symm

/-- Left unitors correspond. -/
theorem Sq.leftUnitor : Sq F (tensorIso' F (unitIso F) a) a (λ_ A).hom (λ_ A').hom := by
  simp only [Sq, tensorIso', unitIso, Iso.trans_hom, Iso.symm_hom, tensorIso_hom,
    Functor.Monoidal.μIso_inv, Functor.Monoidal.εIso_inv, Category.assoc,
    Functor.Monoidal.map_leftUnitor, tensorHom_def, leftUnitor_naturality]

/-- Right unitors correspond. -/
theorem Sq.rightUnitor : Sq F (tensorIso' F a (unitIso F)) a (ρ_ A).hom (ρ_ A').hom := by
  simp only [Sq, tensorIso', unitIso, Iso.trans_hom, Iso.symm_hom, tensorIso_hom,
    Functor.Monoidal.μIso_inv, Functor.Monoidal.εIso_inv, Category.assoc,
    Functor.Monoidal.map_rightUnitor, tensorHom_def', rightUnitor_naturality]

/-- Inverse left unitors correspond. -/
theorem Sq.leftUnitorInv : Sq F a (tensorIso' F (unitIso F) a) (λ_ A).inv (λ_ A').inv :=
  (Sq.leftUnitor F).symm

/-- Inverse right unitors correspond. -/
theorem Sq.rightUnitorInv : Sq F a (tensorIso' F a (unitIso F)) (ρ_ A).inv (ρ_ A').inv :=
  (Sq.rightUnitor F).symm

/-- Braidings correspond. -/
theorem Sq.braiding : Sq F (tensorIso' F a b) (tensorIso' F b a) (β_ A B).hom (β_ A' B').hom := by
  simp only [Sq, tensorIso', Iso.trans_hom, Iso.symm_hom, tensorIso_hom,
    Functor.Monoidal.μIso_inv, Category.assoc]
  rw [BraidedCategory.braiding_naturality, Functor.map_braiding, Category.assoc, Category.assoc,
    Functor.Monoidal.μ_δ_assoc]

/-- Inverse braidings correspond. -/
theorem Sq.braidingInv :
    Sq F (tensorIso' F b a) (tensorIso' F a b) (β_ A B).inv (β_ A' B').inv :=
  (Sq.braiding F).symm

/-- The images of the structure maps along an isomorphism form a BP Hopf algebra. -/
theorem exists_image {X : C} {Y : D} (H : BPHopfObj X) (e : F.obj X ≅ Y) :
    ∃ K : BPHopfObj Y,
      letI := H.hopf
      letI := K.hopf
      μ[Y] = tr F (tensorIso' F e e) e μ[X] ∧ η[Y] = tr F (unitIso F) e η[X] ∧
        Δ[Y] = tr F e (tensorIso' F e e) Δ[X] ∧ ε[Y] = tr F e (unitIso F) ε[X] ∧
        HopfObj.antipode (X := Y) = tr F e e (HopfObj.antipode (X := X)) ∧
        K.ribbon.hom = tr F e e H.ribbon.hom ∧ K.integral = tr F e (unitIso F) H.integral ∧
        K.cointegral = tr F (unitIso F) e H.cointegral ∧
        K.copairing = tr F (unitIso F) (tensorIso' F e e) H.copairing := by
  let := H.hopf
  let r : Y ≅ Y := (e.symm ≪≫ F.mapIso H.ribbon ≪≫ e)
  have hr : Sq F e e H.ribbon.hom r.hom := Sq.mk F _
  have hri : Sq F e e H.ribbon.inv r.inv := hr.symm
  refine ⟨{
    hopf :=
      { mul := tr F (tensorIso' F e e) e μ[X]
        one := tr F (unitIso F) e η[X]
        comul := tr F e (tensorIso' F e e) Δ[X]
        counit := tr F e (unitIso F) ε[X]
        one_mul := Sq.eq F (a := tensorIso' F (unitIso F) e) (b := e) ?_ ?_ (MonObj.one_mul X)
        mul_one := Sq.eq F (a := tensorIso' F e (unitIso F)) (b := e) ?_ ?_ (MonObj.mul_one X)
        mul_assoc := Sq.eq F (a := tensorIso' F (tensorIso' F e e) e) (b := e)
          ?_ ?_ (MonObj.mul_assoc X)
        counit_comul := Sq.eq F (a := e) (b := tensorIso' F (unitIso F) e)
          ?_ ?_ (ComonObj.counit_comul X)
        comul_counit := Sq.eq F (a := e) (b := tensorIso' F e (unitIso F))
          ?_ ?_ (ComonObj.comul_counit X)
        comul_assoc := Sq.eq F (a := e) (b := tensorIso' F e (tensorIso' F e e))
          ?_ ?_ (ComonObj.comul_assoc X)
        mul_comul := Sq.eq F (a := tensorIso' F e e) (b := tensorIso' F e e)
          ?_ ?_ (BimonObj.mul_comul X)
        one_comul := Sq.eq F (a := unitIso F) (b := tensorIso' F e e) ?_ ?_ (BimonObj.one_comul X)
        mul_counit := Sq.eq F (a := tensorIso' F e e) (b := unitIso F) ?_ ?_ (BimonObj.mul_counit X)
        one_counit := Sq.eq F (a := unitIso F) (b := unitIso F) ?_ ?_ (BimonObj.one_counit X)
        antipode := tr F e e (HopfObj.antipode (X := X))
        antipode_left := Sq.eq F (a := e) (b := e) ?_ ?_ (HopfObj.antipode_left X)
        antipode_right := Sq.eq F (a := e) (b := e) ?_ ?_ (HopfObj.antipode_right X) }
    antipodeInv := tr F e e H.antipodeInv
    antipode_antipodeInv := Sq.eq F (a := e) (b := e) ?_ ?_ (H.antipode_antipodeInv)
    antipodeInv_antipode := Sq.eq F (a := e) (b := e) ?_ ?_ (H.antipodeInv_antipode)
    integral := tr F e (unitIso F) H.integral
    cointegral := tr F (unitIso F) e H.cointegral
    ribbon := r
    copairing := tr F (unitIso F) (tensorIso' F e e) H.copairing
    comul_integral := Sq.eq F (a := e) (b := e) ?_ ?_ (H.comul_integral)
    cointegral_mul := Sq.eq F (a := e) (b := e) ?_ ?_ (H.cointegral_mul)
    cointegral_integral := Sq.eq F (a := unitIso F) (b := unitIso F) ?_ ?_ (H.cointegral_integral)
    cointegral_antipode := Sq.eq F (a := unitIso F) (b := e) ?_ ?_ (H.cointegral_antipode)
    antipode_integral := Sq.eq F (a := e) (b := unitIso F) ?_ ?_ (H.antipode_integral)
    ribbon_antipode := Sq.eq F (a := e) (b := e) ?_ ?_ (H.ribbon_antipode)
    ribbon_counit := Sq.eq F (a := e) (b := unitIso F) ?_ ?_ (H.ribbon_counit)
    ribbon_mul := Sq.eq F (a := tensorIso' F e e) (b := e) ?_ ?_ (H.ribbon_mul)
    copairing_eq := Sq.eq F (a := unitIso F) (b := tensorIso' F e e) ?_ ?_ (H.copairing_eq)
    copairing_comul := Sq.eq F (a := unitIso F) (b := tensorIso' F e (tensorIso' F e e))
      ?_ ?_ (H.copairing_comul)
    ribbonInv_comul := Sq.eq F (a := e) (b := tensorIso' F e e) ?_ ?_ (H.ribbonInv_comul)
    braiding_eq := Sq.eq F (a := tensorIso' F e e) (b := tensorIso' F e e) ?_ ?_ (H.braiding_eq) },
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  all_goals repeat' first
    | exact Sq.mk F _ | exact Sq.id F | exact Sq.associator F | exact Sq.associatorInv F
    | exact Sq.leftUnitor F | exact Sq.rightUnitor F | exact Sq.leftUnitorInv F
    | exact Sq.rightUnitorInv F | exact Sq.braiding F | exact Sq.braidingInv F
    | exact hr | exact hri
    | apply Sq.comp F | apply Sq.tensor F | apply Sq.whiskerLeft F | apply Sq.whiskerRight F

end Transfer

open Transfer in
/-- Eight morphisms on `Y` that an isomorphism with `F.obj X` matches with the structure maps of
a BP Hopf algebra on `X` are those of one, to which `F` carries it. -/
theorem exists_hasStructureMaps_of_iso {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [BraidedCategory D]
    (F : C ⥤ D) [F.Braided] {X : C} {Y : D} {m₀ : X ⊗ X ⟶ X} {u₀ : 𝟙_ C ⟶ X} {d₀ : X ⟶ X ⊗ X}
    {c₀ : X ⟶ 𝟙_ C} {s₀ v₀ : X ⟶ X} {l₀ : X ⟶ 𝟙_ C} {L₀ : 𝟙_ C ⟶ X}
    {H : BPHopfObj X} (hH : H.HasStructureMaps m₀ u₀ d₀ c₀ s₀ v₀ l₀ L₀) (e : F.obj X ≅ Y)
    {m : Y ⊗ Y ⟶ Y} {u : 𝟙_ D ⟶ Y} {d : Y ⟶ Y ⊗ Y} {c : Y ⟶ 𝟙_ D} {s v : Y ⟶ Y}
    {l : Y ⟶ 𝟙_ D} {L : 𝟙_ D ⟶ Y}
    (h₁ : Functor.LaxMonoidal.μ F X X ≫ F.map m₀ ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ m)
    (h₂ : Functor.LaxMonoidal.ε F ≫ F.map u₀ ≫ e.hom = u)
    (h₃ : F.map d₀ ≫ Functor.OplaxMonoidal.δ F X X ≫ (e.hom ⊗ₘ e.hom) = e.hom ≫ d)
    (h₄ : F.map c₀ ≫ Functor.OplaxMonoidal.η F = e.hom ≫ c)
    (h₅ : F.map s₀ ≫ e.hom = e.hom ≫ s) (h₆ : F.map v₀ ≫ e.hom = e.hom ≫ v)
    (h₇ : F.map l₀ ≫ Functor.OplaxMonoidal.η F = e.hom ≫ l)
    (h₈ : Functor.LaxMonoidal.ε F ≫ F.map L₀ ≫ e.hom = L) :
    ∃ K : BPHopfObj Y, K.HasStructureMaps m u d c s v l L ∧ H.IsMappedTo F K := by
  obtain ⟨K, k₁, k₂, k₃, k₄, k₅, k₆, k₇, k₈, k₉⟩ := exists_image F H e
  let := H.hopf
  let := K.hopf
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈⟩ := hH
  have j₁ : μ[Y] = m := by
    rw [k₁, e₁]
    simp [tr, tensorIso', h₁]
  have j₂ : η[Y] = u := by
    rw [k₂, e₂]
    simp [tr, unitIso, h₂]
  have j₃ : Δ[Y] = d := by
    rw [k₃, e₃]
    simp [tr, tensorIso', h₃]
  have j₄ : ε[Y] = c := by
    rw [k₄, e₄]
    simp [tr, unitIso, h₄]
  have j₅ : HopfObj.antipode (X := Y) = s := by
    rw [k₅, e₅]
    simp [tr, h₅]
  have j₆ : K.ribbon.hom = v := by
    rw [k₆, e₆]
    simp [tr, h₆]
  have j₇ : K.integral = l := by
    rw [k₇, e₇]
    simp [tr, unitIso, h₇]
  have j₈ : K.cointegral = L := by
    rw [k₈, e₈]
    simp [tr, unitIso, h₈]
  refine ⟨K, ⟨j₁, j₂, j₃, j₄, j₅, j₆, j₇, j₈⟩, e, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [k₁, k₂, k₃, k₄, k₅, k₆, k₇, k₈, k₉] <;>
    simp [tr, tensorIso', unitIso]

end CategoryTheory.BPHopfObj
