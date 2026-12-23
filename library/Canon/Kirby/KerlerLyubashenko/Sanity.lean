/-
Tests for Kerler–Lyubashenko functors.
-/
import Canon.Kirby.KerlerLyubashenko
import Canon.Kirby.HandlebodyGenerators.Sanity
import Canon.Lemmas.CategoryTheory.BPHopf.Transfer
import Canon.Lemmas.CategoryTheory.Monoidal.CrossedRelation.Shifted
import Canon.Lemmas.Kirby.GenusGrading
import Canon.Lemmas.Kirby.HandleColouringFunctor
import Canon.Lemmas.TensorCat.LyubashenkoEndExistence

/-!
# Tests for Kerler–Lyubashenko functors

The grading by the change of genus, a functor to a ribbon category with one object and the
integers as endomorphisms, is a Kerler–Lyubashenko functor exactly for the integral and the
cointegral of degree zero; the identification of the object `1` with the end then has degree `-1`,
so it is not the identity.  Being such a functor does not depend on the chosen end.  In every
ribbon category such functors are the braided monoidal functors that carry the BP Hopf algebra of
handles on `1` to a BP Hopf algebra on the end with its operations and the chosen pair.

Linking colourings in a commutative group `A` give a functor to crossed relations over `A`, whose
end is the pairs of a degree and an element: it is a Kerler–Lyubashenko functor for the normalised
integral and cointegral, so all eight structure morphisms are compared, the antipode and the ribbon
morphism among them.  Colourings in the cyclic group of order nine, read over the elementary
group of order nine, give a functor that is not one: no bijection carries its product to that of
the end.  Neither is the first functor after a change of the twist, which alters the ribbon morphism
of the end only.  Only normalised pairs occur: the counit of the end, say, is not an integral, so no
functor belongs to it.
-/

namespace Kirby.KerlerLyubashenkoTests

open CategoryTheory MonoidalCategory GenusGrading HandlebodyCat
open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- The grading is a Kerler–Lyubashenko functor exactly for the forms of degree zero. -/
theorem isKerlerLyubashenko_iff (l L : Multiplicative ℤ) :
    IsKerlerLyubashenko GenusGrading.functor theEnd l L ↔ l = 1 ∧ L = 1 := by
  constructor
  · rintro ⟨-, -, -, e, -, h1, -, -, -, -, h7, h8⟩
    obtain ⟨x, hx⟩ : ∃ x : Multiplicative ℤ, x = e.hom := ⟨_, rfl⟩
    replace h1 : 1 * (degree (𝟙_ HandlebodyCat) one * x) = 1 := hx ▸ h1
    replace h7 : degree one (𝟙_ HandlebodyCat) * 1 = x * l := hx ▸ h7
    replace h8 : 1 * (degree (𝟙_ HandlebodyCat) one * x) = L := hx ▸ h8
    refine ⟨?_, h8.symm.trans h1⟩
    have hd : degree one (𝟙_ HandlebodyCat) * degree (𝟙_ HandlebodyCat) one = 1 := by
      simp [degree]
    rw [one_mul] at h1
    rw [mul_one, eq_inv_of_mul_eq_one_right h1, eq_inv_of_mul_eq_one_left hd] at h7
    exact mul_eq_left.1 h7.symm
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, ⟨(Multiplicative.ofAdd (-1) : Multiplicative ℤ),
      (Multiplicative.ofAdd 1 : Multiplicative ℤ), rfl, rfl⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- For forms of degree zero the grading is a Kerler–Lyubashenko functor. -/
theorem isKerlerLyubashenko_one :
    IsKerlerLyubashenko GenusGrading.functor theEnd (1 : Multiplicative ℤ) (1 : Multiplicative ℤ) :=
  (isKerlerLyubashenko_iff _ _).2 ⟨rfl, rfl⟩

/-- An integral of another degree is not the image of the integral form. -/
theorem not_isKerlerLyubashenko_integral :
    ¬ IsKerlerLyubashenko GenusGrading.functor theEnd (Multiplicative.ofAdd 1 : Multiplicative ℤ)
      (1 : Multiplicative ℤ) := fun h => by
  simpa using ((isKerlerLyubashenko_iff _ _).1 h).1

/-- A cointegral of another degree is not the image of the integral element. -/
theorem not_isKerlerLyubashenko_cointegral :
    ¬ IsKerlerLyubashenko GenusGrading.functor theEnd (1 : Multiplicative ℤ)
      (Multiplicative.ofAdd 1 : Multiplicative ℤ) := fun h => by
  simpa using ((isKerlerLyubashenko_iff _ _).1 h).2

section Colouring

open HandleColouringFunctor

variable (A : Type) [CommGroup A]

/-- Linking colourings in a commutative group are a Kerler–Lyubashenko functor for the end of
crossed relations, its integral at the elements one and its cointegral in degree one. -/
theorem isKerlerLyubashenko_colouring :
    IsKerlerLyubashenko (HandleColouringFunctor.functor A A) (AbelianCrossedRel.fullEnd A)
      endIntegral endCointegral := by
  refine ⟨endIntegral_isTwoSidedIntegral, endCointegral_isTwoSidedCointegral,
    endCointegral_endIntegral, singleIso A A, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    refine AbelianCrossedRel.hom_ext fun x y => ?_
  · obtain ⟨x, x'⟩ := x
    obtain ⟨s, rfl⟩ := (rowsSingle A).surjective x
    obtain ⟨t, rfl⟩ := (rowsSingle A).surjective x'
    constructor
    · rintro ⟨w, h, w', h', rfl⟩
      obtain ⟨u, rfl⟩ := (rowsSingle A).surjective w'
      obtain ⟨h₁, h₂, h₃⟩ := (map_mulHandle_rel s t u).1 ⟨w, h, h'⟩
      exact ⟨(s, t), ⟨rfl, rfl⟩, h₁, Prod.ext h₂ h₃⟩
    · rintro ⟨⟨s', t'⟩, ⟨(hs : s' = s), (ht : t' = t)⟩, (h₁ : s'.1 = t'.1),
        (rfl : y = (t'.1, s'.2 * t'.2))⟩
      subst hs ht
      obtain ⟨w, h, h'⟩ := (map_mulHandle_rel (G := A) (A := A) s' t' (t'.1, s'.2 * t'.2)).2
        ⟨h₁, rfl, rfl⟩
      exact ⟨w, h, _, h', rfl⟩
  · constructor
    · rintro ⟨w, h, w', h', rfl⟩
      obtain ⟨u, rfl⟩ := (rowsSingle A).surjective w'
      exact (map_unitHandle_rel x u).1 ⟨w, h, h'⟩
    · intro h
      obtain ⟨w, h, h'⟩ := (map_unitHandle_rel x y).2 h
      exact ⟨w, h, _, h', rfl⟩
  · obtain ⟨s, rfl⟩ := (rowsSingle A).surjective x
    constructor
    · rintro ⟨w, h, ⟨w₁, w₂⟩, h', hy⟩
      obtain ⟨u, rfl⟩ := (rowsSingle A).surjective w₁
      obtain ⟨v, rfl⟩ := (rowsSingle A).surjective w₂
      obtain ⟨h₁, h₂, h₃⟩ := (map_comulHandle_rel s u v).1 ⟨w, h, h'⟩
      obtain rfl : y = (u, v) := Prod.ext hy.1 hy.2
      exact ⟨s, rfl, h₃, h₂, h₁⟩
    · rintro ⟨s', (rfl : s' = s), h₁, h₂, h₃⟩
      obtain ⟨w, h, h'⟩ := (map_comulHandle_rel (G := A) (A := A) s' y.1 y.2).2 ⟨h₃, h₂, h₁⟩
      exact ⟨w, h, _, h', rfl, rfl⟩
  · obtain ⟨s, rfl⟩ := (rowsSingle A).surjective x
    exact ⟨fun h => ⟨s, rfl, (map_counitHandle_rel s y).1 h⟩,
      fun ⟨s', (e : s' = s), h⟩ => (map_counitHandle_rel s y).2 (e ▸ h)⟩
  · obtain ⟨s, rfl⟩ := (rowsSingle A).surjective x
    constructor
    · rintro ⟨w, h, rfl⟩
      obtain ⟨u, rfl⟩ := (rowsSingle A).surjective w
      obtain ⟨h₁, h₂⟩ := (map_antipodeHandle_rel s u).1 h
      exact ⟨s, rfl, Prod.ext h₁ h₂⟩
    · rintro ⟨s', (rfl : s' = s), (rfl : y = (s'.1⁻¹, s'.2⁻¹))⟩
      exact ⟨_, (map_antipodeHandle_rel (G := A) (A := A) s' (s'.1⁻¹, s'.2⁻¹)).2 ⟨rfl, rfl⟩, rfl⟩
  · obtain ⟨s, rfl⟩ := (rowsSingle A).surjective x
    constructor
    · rintro ⟨w, h, rfl⟩
      obtain ⟨u, rfl⟩ := (rowsSingle A).surjective w
      obtain ⟨h₁, h₂⟩ := (map_ribbonHandle_rel s u).1 h
      exact ⟨s, rfl, Prod.ext h₁ (h₂.trans (mul_comm _ _))⟩
    · rintro ⟨s', (rfl : s' = s), (rfl : y = (s'.1, s'.1 * s'.2))⟩
      exact ⟨_, (map_ribbonHandle_rel (G := A) (A := A) s' (s'.1, s'.1 * s'.2)).2
        ⟨rfl, mul_comm _ _⟩, rfl⟩
  · obtain ⟨s, rfl⟩ := (rowsSingle A).surjective x
    exact ⟨fun h => ⟨s, rfl, (map_integralHandle_rel s y).1 h⟩,
      fun ⟨s', (e : s' = s), h⟩ => (map_integralHandle_rel s y).2 (e ▸ h)⟩
  · constructor
    · rintro ⟨w, h, w', h', rfl⟩
      obtain ⟨u, rfl⟩ := (rowsSingle A).surjective w'
      exact (map_cointegralHandle_rel x u).1 ⟨w, h, h'⟩
    · intro h
      obtain ⟨w, h, h'⟩ := (map_cointegralHandle_rel x y).2 h
      exact ⟨w, h, _, h', rfl⟩

/-- Colourings in the cyclic group of order nine, read over the elementary group of order nine,
are not a Kerler–Lyubashenko functor: no bijection carries the product to that of the end. -/
theorem not_isKerlerLyubashenko_cyclic
    (l : AbelianCrossedRel.fullObj (Multiplicative (ZMod 3 × ZMod 3)) ⟶
      𝟙_ (AbelianCrossedRel (Multiplicative (ZMod 3 × ZMod 3))))
    (L : 𝟙_ (AbelianCrossedRel (Multiplicative (ZMod 3 × ZMod 3))) ⟶
      AbelianCrossedRel.fullObj (Multiplicative (ZMod 3 × ZMod 3))) :
    ¬ IsKerlerLyubashenko (HandleColouringFunctor.functor (Multiplicative (ZMod 9))
      (Multiplicative (ZMod 3 × ZMod 3))) (AbelianCrossedRel.fullEnd _) l L := by
  rintro ⟨-, -, -, e, hmul, hone, -⟩
  obtain ⟨f, hf⟩ := exists_equiv_of_iso e
  let g : Multiplicative (ZMod 9) →
      Multiplicative (ZMod 3 × ZMod 3) × Multiplicative (ZMod 3 × ZMod 3) :=
    fun k => f (rowsSingle _ ((1 : Multiplicative (ZMod 9)), k))
  have hm : ∀ k k', (g k).1 = (g k').1 ∧ g (k * k') = ((g k').1, (g k).2 * (g k').2) := by
    intro k k'
    obtain ⟨w, h, h'⟩ := (map_mulHandle_rel (A := Multiplicative (ZMod 3 × ZMod 3)) (1, k) (1, k')
      (1, k * k')).2 ⟨rfl, rfl, rfl⟩
    obtain ⟨⟨p, q⟩, ⟨hp, hq⟩, h₁, h₂⟩ := (iff_of_eq (congrArg (fun r => r.val.rel
      (rowsSingle _ ((1 : Multiplicative (ZMod 9)), k),
        rowsSingle _ ((1 : Multiplicative (ZMod 9)), k'))
      (g (k * k'))) hmul)).1 ⟨w, h, _, h', (hf _ _).2 rfl⟩
    obtain rfl : p = g k := (hf _ _).1 hp
    obtain rfl : q = g k' := (hf _ _).1 hq
    exact ⟨h₁, h₂⟩
  have h₁ : (g 1).2 = 1 := by
    obtain ⟨w, h, h'⟩ := (map_unitHandle_rel (A := Multiplicative (ZMod 3 × ZMod 3)) PUnit.unit
      ((1 : Multiplicative (ZMod 9)), 1)).2 rfl
    exact (iff_of_eq (congrArg (fun r => r.val.rel PUnit.unit (g 1)) hone)).1
      ⟨w, h, _, h', (hf _ _).2 rfl⟩
  have h₃ : ∀ a : Multiplicative (ZMod 3 × ZMod 3), a * a * a = 1 := by decide
  let c : Multiplicative (ZMod 9) := Multiplicative.ofAdd 1
  have hc : g (c * c * c) = g 1 := by
    rw [(hm (c * c) c).2, (hm c c).2, h₃]
    exact Prod.ext (hm c 1).1 h₁.symm
  exact absurd (congrArg Prod.snd ((rowsSingle _).injective (f.injective hc))) (by decide)

/-- The ribbon morphism is compared: adding an element of order two to the twist of crossed
relations keeps the other operations of the end, and linking colourings no longer give a
Kerler–Lyubashenko functor. -/
theorem not_isKerlerLyubashenko_shifted {z : A} (hz : z * z = 1) (hz' : z ≠ 1)
    (l : AbelianCrossedRel.fullObj A ⟶ 𝟙_ (AbelianCrossedRel A))
    (L : 𝟙_ (AbelianCrossedRel A) ⟶ AbelianCrossedRel.fullObj A) :
    ¬ @IsKerlerLyubashenko (AbelianCrossedRel A) _ _ _ _ (AbelianCrossedRel.ribbonShift z hz)
      (HandleColouringFunctor.functor A A) _ (AbelianCrossedRel.shiftedEnd z hz) l L := by
  rintro ⟨-, -, -, e, -, -, -, hcounit, -, hrib, -, -⟩
  obtain ⟨f, hf⟩ := exists_equiv_of_iso e
  let s : A × A := (1, 1)
  obtain ⟨p, hp, h₁⟩ := (iff_of_eq (congrArg (fun r => r.val.rel (rowsSingle A s) PUnit.unit)
    hcounit)).1 ((map_counitHandle_rel s _).2 rfl)
  obtain rfl := (hf _ _).1 hp
  replace h₁ : (f (rowsSingle A s)).1 = 1 := h₁
  obtain ⟨q, hq, h₂⟩ := (iff_of_eq (congrArg (fun r => r.val.rel (rowsSingle A s)
    (f (rowsSingle A s))) hrib)).1 ⟨rowsSingle A s,
      (map_ribbonHandle_rel s s).2 ⟨rfl, (mul_one _).symm⟩, (hf _ _).2 rfl⟩
  obtain rfl := (hf _ _).1 hq
  have h₃ : (f (rowsSingle A s)).2 = z * (f (rowsSingle A s)).1 * (f (rowsSingle A s)).2 :=
    congrArg Prod.snd h₂
  rw [h₁, mul_one] at h₃
  exact hz' (mul_eq_right.1 h₃.symm)

/-- No functor belongs to the counit of the end of crossed relations over a nontrivial group, as
it is not an integral. -/
theorem not_isKerlerLyubashenko_counit
    (J : HandlebodyCat ⥤ AbelianCrossedRel (Multiplicative (ZMod 3))) [J.Braided]
    (L : 𝟙_ (AbelianCrossedRel (Multiplicative (ZMod 3))) ⟶
      AbelianCrossedRel.fullObj (Multiplicative (ZMod 3))) :
    ¬ IsKerlerLyubashenko J (AbelianCrossedRel.fullEnd _) (AbelianCrossedRel.fullEnd _).counit
      L := by
  rintro ⟨⟨h, -⟩, -⟩
  have e := congrArg (fun r => r.val.rel
    ((1 : Multiplicative (ZMod 3)), Multiplicative.ofAdd (1 : ZMod 3))
    ((1 : Multiplicative (ZMod 3)), Multiplicative.ofAdd (1 : ZMod 3))) h
  simp [AbelianCrossedRel.fullEnd] at e

end Colouring

section Choice

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [RibbonCategory C]

/-- Being a Kerler–Lyubashenko functor does not depend on the chosen end: where the pairs
`π_X ⊗ π_Y` of projections are jointly monic, as they are when the tensor product is exact, the
comparison of two ends, which is unique, carries the structure morphisms of one to those of the
other. -/
theorem isKerlerLyubashenko_of_comparison {J : HandlebodyCat ⥤ C} [J.Braided]
    {E F : RibbonCategory.LyubashenkoEnd C} {l : E.obj ⟶ 𝟙_ C} {L : 𝟙_ C ⟶ E.obj}
    (h : IsKerlerLyubashenko J E l L) (i : E.obj ≅ F.obj) (hi : ∀ X, i.hom ≫ F.π X = E.π X)
    (hF : ∀ {M : C} (r s : M ⟶ F.obj ⊗ F.obj),
      (∀ X Y, r ≫ (F.π X ⊗ₘ F.π Y) = s ≫ (F.π X ⊗ₘ F.π Y)) → r = s) :
    IsKerlerLyubashenko J F (i.inv ≫ l) (L ≫ i.hom) := by
  have key : ∀ {M : C} (r s : M ⟶ F.obj), (∀ X, r ≫ F.π X = s ≫ F.π X) → r = s :=
    fun {M} r s hrs => (F.universal M (fun X => s ≫ F.π X)
      (fun f => by rw [Category.assoc, F.dinatural, Category.assoc])).unique hrs fun _ => rfl
  have hmul : E.mul ≫ i.hom = (i.hom ⊗ₘ i.hom) ≫ F.mul := key _ _ fun X => by
    rw [Category.assoc, hi, E.mul_π, Category.assoc, F.mul_π,
      MonoidalCategory.tensorHom_comp_tensorHom_assoc, hi]
  have hone : E.one ≫ i.hom = F.one := key _ _ fun X => by
    rw [Category.assoc, hi, E.one_π, F.one_π]
  have hcounit : i.hom ≫ F.counit = E.counit := by
    have e : (i.hom ≫ F.counit) ≫
        (RightRigidCategory.rightDual (𝟙_ C)).exact.coevaluation = E.counit ≫
        (RightRigidCategory.rightDual (𝟙_ C)).exact.coevaluation := by
      rw [Category.assoc, ← F.counit_π, hi, E.counit_π]
    have := @RibbonCategory.EndConstruction.isIso_coevaluation_unit C _ _ _
      (RightRigidCategory.rightDual (𝟙_ C)).exact
    exact (cancel_mono _).1 e
  have hcomul : E.comul ≫ (i.hom ⊗ₘ i.hom) = i.hom ≫ F.comul := hF _ _ fun X Y => by
    rw [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, hi, hi, E.comul_π,
      Category.assoc, F.comul_π, reassoc_of% hi]
  have hantipode : E.antipode ≫ i.hom = i.hom ≫ F.antipode := key _ _ fun X => by
    have e := E.antipode_π X
    rw [← hi Xᘁ, ← F.antipode_π X, ← hi X] at e
    refine (cancel_mono (RibbonCategory.EndConstruction.pivotalSwap X Xᘁ)).1 ?_
    simpa only [RibbonCategory.EndConstruction.pivotalSwap, Category.assoc] using e
  have hribbon : E.ribbon.hom ≫ i.hom = i.hom ≫ F.ribbon.hom := key _ _ fun X => by
    rw [Category.assoc, hi, E.ribbon_π, Category.assoc, F.ribbon_π, ← Category.assoc, hi]
  obtain ⟨⟨hl, hl'⟩, ⟨hL, hL'⟩, hLl, e, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hcomul' : F.comul = i.inv ≫ E.comul ≫ (i.hom ⊗ₘ i.hom) := by
    rw [hcomul, i.inv_hom_id_assoc]
  have hmul' : F.mul = (i.inv ⊗ₘ i.inv) ≫ E.mul ≫ i.hom := by
    rw [hmul, MonoidalCategory.tensorHom_comp_tensorHom_assoc]
    simp
  have hcounit' : F.counit = i.inv ≫ E.counit := by rw [← hcounit, i.inv_hom_id_assoc]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, by simp [hLl], e ≪≫ i, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcomul', ← hone, Category.assoc, Category.assoc, ← MonoidalCategory.id_tensorHom,
      MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.comp_id, i.hom_inv_id_assoc,
      MonoidalCategory.tensorHom_def'_assoc, rightUnitor_naturality, reassoc_of% hl]
    simp
  · rw [hcomul', ← hone, Category.assoc, Category.assoc, ← MonoidalCategory.tensorHom_id,
      MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.comp_id, i.hom_inv_id_assoc,
      MonoidalCategory.tensorHom_def_assoc, leftUnitor_naturality, reassoc_of% hl']
    simp
  · rw [hmul', hcounit', ← MonoidalCategory.tensorHom_id,
      MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.assoc,
      i.hom_inv_id, Category.comp_id, MonoidalCategory.tensorHom_def'_assoc,
      ← leftUnitor_inv_naturality_assoc, reassoc_of% hL]
    simp
  · rw [hmul', hcounit', ← MonoidalCategory.id_tensorHom,
      MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.assoc,
      i.hom_inv_id, Category.comp_id, MonoidalCategory.tensorHom_def_assoc,
      ← rightUnitor_inv_naturality_assoc, reassoc_of% hL']
    simp
  · simp only [Iso.trans_hom, ← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc, ← hmul]
    rw [← reassoc_of% h1]
  · rw [Iso.trans_hom, reassoc_of% h2, hone]
  · simp only [Iso.trans_hom, ← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc, ← hcomul]
    rw [reassoc_of% h3]
  · rw [Iso.trans_hom, h4, Category.assoc, hcounit]
  · rw [Iso.trans_hom, reassoc_of% h5, hantipode, Category.assoc]
  · rw [Iso.trans_hom, reassoc_of% h6, hribbon, Category.assoc]
  · rw [h7, Iso.trans_hom, Category.assoc, i.hom_inv_id_assoc]
  · rw [Iso.trans_hom, reassoc_of% h8]

end Choice

section Image

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [RibbonCategory C]

/-- A Kerler–Lyubashenko functor is a braided monoidal functor that carries the BP Hopf algebra of
handles to a BP Hopf algebra on the end: product, unit, coproduct, counit, antipode and ribbon
morphism are those of the end, the integral form and element are the given two-sided pair. -/
theorem isKerlerLyubashenko_iff_bpHopf (J : HandlebodyCat ⥤ C) [J.Braided]
    (E : RibbonCategory.LyubashenkoEnd C) (l : E.obj ⟶ 𝟙_ C) (L : 𝟙_ C ⟶ E.obj) :
    IsKerlerLyubashenko J E l L ↔ E.IsTwoSidedIntegral l ∧ E.IsTwoSidedCointegral L ∧
      ∃ (H : BPHopfObj one) (K : BPHopfObj E.obj),
        H.HasStructureMaps mulHandle unitHandle comulHandle counitHandle antipodeHandle
          ribbonHandle integralHandle cointegralHandle ∧
        K.HasStructureMaps E.mul E.one E.comul E.counit E.antipode E.ribbon.hom l L ∧
        BPHopfObj.IsMappedTo J H K := by
  constructor
  · rintro ⟨hl, hL, -, e, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩
    obtain ⟨H, hH⟩ := HandlebodyGeneratorsTests.exists_bpHopf
    obtain ⟨K, hK, hJ⟩ :=
      BPHopfObj.exists_hasStructureMaps_of_iso J hH e h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    exact ⟨hl, hL, H, K, hH, hK, hJ⟩
  · rintro ⟨hl, hL, H, K, hH, hK, hJ⟩
    obtain ⟨m, u, d, c, s, v, i, j⟩ := hH
    obtain ⟨m', u', d', c', s', v', i', j'⟩ := hK
    obtain ⟨e, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, -⟩ := hJ
    simp only [m, u, d, c, s, v, i, j, m', u', d', c', s', v', i', j'] at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    exact ⟨hl, hL, by rw [← i', ← j']; exact K.cointegral_integral,
      e, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩

end Image

end Kirby.KerlerLyubashenkoTests
