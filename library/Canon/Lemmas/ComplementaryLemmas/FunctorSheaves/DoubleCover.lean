/-
The direct image of a constant sheaf along a double cover, in characteristic two.
-/
import Canon.Lemmas.ComplementaryLemmas.FunctorSheaves.Basic
import Canon.Lemmas.StatementNotions.WebsterWilliamson.FunctorExact
import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Double covers in characteristic two

Let `f : X ⟶ Y` be a map of functors to sets whose fibres have two elements and are transported by
bijections.  In characteristic two the direct image of a constant sheaf along `f` is an extension of
the constant sheaf by itself, by the diagonal and the sum.

## Main results

* `ComplementaryLemmas.FunctorSheaves.shortExact_doubleCover`: the extension.
-/

universe w v₁ u₁ v u

open CategoryTheory Limits

noncomputable section

namespace ComplementaryLemmas.FunctorSheaves

variable {J : Type u₁} [Category.{v₁} J] {V : Type u} [Category.{v} V] [HasCoproducts.{w} V]
  {X Y : J ⥤ Type w} (f : X ⟶ Y) (W : V)

/-- The constant sheaf. -/
abbrev constant (X : J ⥤ Type w) : X.Elements ⥤ V :=
  (Functor.const X.Elements).obj W

/-- The inclusion of the value of a constant sheaf at a point of the fibre. -/
def inclConstant (y : Y.Elements) (x : Fiber f y) : W ⟶ (pushObj f (constant W X)).obj y :=
  incl f (constant W X) y x

variable {W} in
/-- A map out of the direct image of a constant sheaf. -/
def descConstant (y : Y.Elements) {T : V} (k : Fiber f y → (W ⟶ T)) :
    (pushObj f (constant W X)).obj y ⟶ T :=
  desc k

variable {W} in
@[reassoc (attr := simp)]
theorem inclConstant_desc (y : Y.Elements) {T : V} (k : Fiber f y → (W ⟶ T)) (x : Fiber f y) :
    inclConstant f W y x ≫ descConstant f y k = k x :=
  incl_desc (M := constant W X) k x

/-- The transport of the summands of the direct image of a constant sheaf. -/
@[reassoc]
theorem inclConstant_map {y y' : Y.Elements} (φ : y ⟶ y') (x : Fiber f y) :
    inclConstant f W y x ≫ (pushObj f (constant W X)).map φ = inclConstant f W y' (x.map f φ) :=
  (incl_pushObj_map f (constant W X) φ x).trans (Category.id_comp _)

/-- The sum over the fibres, from the direct image of a constant sheaf to the constant sheaf. -/
def traceMap : pushObj f (constant W X) ⟶ constant W Y where
  app y := descConstant f y fun _ => 𝟙 W
  naturality y y' φ := hom_ext fun x => by
    change inclConstant f W y x ≫ _ = inclConstant f W y x ≫ _
    rw [inclConstant_map_assoc, inclConstant_desc, inclConstant_desc_assoc]
    exact (Category.comp_id _).symm

variable [Abelian V] [∀ y, Fintype (Fiber f y)] (hf : ∀ {y y' : Y.Elements} (φ : y ⟶ y'),
  Function.Bijective (Fiber.map f φ))

/-- The diagonal, from a constant sheaf to the direct image of the constant sheaf. -/
def diagonal : constant W Y ⟶ pushObj f (constant W X) where
  app y := ∑ x : Fiber f y, inclConstant f W y x
  naturality y y' φ := by
    rw [Preadditive.sum_comp, ← (hf φ).sum_comp]
    exact (Category.id_comp _).trans
      (Finset.sum_congr rfl fun x _ => (inclConstant_map f W φ x).symm)

include hf in
/-- **Double covers in characteristic two**: the direct image of a constant sheaf is an extension of
the constant sheaf by itself. -/
theorem shortExact_doubleCover (hcard : ∀ y, Fintype.card (Fiber f y) = 2)
    (h2 : 𝟙 W + 𝟙 W = 0) : ∃ w : diagonal f W hf ≫ traceMap f W = 0,
      (ShortComplex.mk (diagonal f W hf) (traceMap f W) w).ShortExact := by
  have hi (y : Y.Elements) (x : Fiber f y) :
      inclConstant f W y x ≫ (traceMap f W).app y = 𝟙 W := inclConstant_desc f y _ x
  have w : diagonal f W hf ≫ traceMap f W = 0 := by
    ext y
    refine (Preadditive.sum_comp _ _ _).trans ((Finset.sum_congr rfl fun x _ => hi y x).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, hcard, two_nsmul, h2]
    rfl
  refine ⟨w, ?_⟩
  have hs (y : Y.Elements) : Nonempty ((ShortComplex.mk (diagonal f W hf) (traceMap f W) w).map
      ((evaluation _ V).obj y)).Splitting := by
    classical
    obtain ⟨x₁, x₂, hne, huniv⟩ := Finset.card_eq_two.1 ((Finset.card_univ).trans (hcard y))
    have hd : (diagonal f W hf).app y = inclConstant f W y x₁ + inclConstant f W y x₂ := by
      refine Eq.trans ?_ (Finset.sum_pair hne)
      rw [← huniv]
      rfl
    let r := descConstant (W := W) f y fun x => if x = x₁ then 𝟙 W else 0
    have hr₁ : inclConstant f W y x₁ ≫ r = 𝟙 W := (inclConstant_desc f y _ x₁).trans (if_pos rfl)
    have hr₂ : inclConstant f W y x₂ ≫ r = 0 :=
      (inclConstant_desc f y _ x₂).trans (if_neg hne.symm)
    have hid (x : Fiber f y) : inclConstant f W y x ≫ (r ≫ (inclConstant f W y x₁ +
        inclConstant f W y x₂) + (traceMap f W).app y ≫ inclConstant f W y x₂) =
        inclConstant f W y x := by
      have h2' : inclConstant f W y x₂ + inclConstant f W y x₂ = 0 := by
        have := congrArg (· ≫ inclConstant f W y x₂) h2
        simpa only [Preadditive.add_comp, Category.id_comp, zero_comp] using this
      have hx : x = x₁ ∨ x = x₂ := by simpa [huniv] using Finset.mem_univ x
      rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc, hi]
      obtain rfl | rfl := hx
      · rw [hr₁, Category.id_comp, Category.id_comp, add_assoc, h2', add_zero]
      · rw [hr₂, zero_comp, zero_add, Category.id_comp]
    exact ⟨{ r := r
             s := inclConstant f W y x₂
             f_r := (congrArg (· ≫ r) hd).trans ((Preadditive.add_comp _ _ _ _ _ _).trans
               ((congrArg₂ (· + ·) hr₁ hr₂).trans (add_zero _)))
             s_g := hi y x₂
             id := hom_ext fun x => (congrArg (fun a => inclConstant f W y x ≫ (r ≫ a +
               (traceMap f W).app y ≫ inclConstant f W y x₂)) hd).trans
                 ((hid x).trans (Category.comp_id _).symm) }⟩
  have hm : Mono (diagonal f W hf) := by
    have : ∀ y, Mono ((diagonal f W hf).app y) := fun y => (hs y).some.shortExact.mono_f
    exact NatTrans.mono_of_mono_app (diagonal f W hf)
  have he : Epi (traceMap f W) := by
    have : ∀ y, Epi ((traceMap f W).app y) := fun y => (hs y).some.shortExact.epi_g
    exact NatTrans.epi_of_epi_app (traceMap f W)
  exact ⟨WebsterWilliamson.exact_of_evaluation fun y => (hs y).some.exact⟩

end ComplementaryLemmas.FunctorSheaves
