/-
Functors on `Cob³/l(B)` that are bijective on the morphisms between smoothings without circles.
-/
import Canon.Lemmas.BarNatan.DiskCob3.CircleInduction
import Canon.Lemmas.BarNatan.DiskCob3l.Window

/-!
# Reduction to smoothings without circles

If the set `B` of boundary points is not empty, the identity of a smoothing with a circle factors,
modulo the local relations, through the smoothing without this circle.  So an additive functor on
`Cob³/l(B)` is fully faithful as soon as it is so on the smoothings without circles.

## Main results

* `BarNatan.DiskCob3l.bijective_map`: an additive functor that is bijective on the morphisms between
  smoothings without circles is bijective on all morphisms.
-/

open CategoryTheory

section

variable {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] [Preadditive 𝒞] [Preadditive 𝒟] (F : 𝒞 ⥤ 𝒟)
  [F.Additive] {X X' Y : 𝒞} {a b : X ⟶ X'} {c d : X' ⟶ X}

/-- If the identity of `X` is a sum of morphisms that factor through `X'`, then an additive functor
that is bijective on the morphisms from `X'` to `Y` is bijective on those from `X` to `Y`. -/
theorem CategoryTheory.Functor.bijective_map_of_id_eq_add_left (h : 𝟙 X = a ≫ c + b ≫ d)
    (hF : Function.Bijective (F.map : (X' ⟶ Y) → _)) :
    Function.Bijective (F.map : (X ⟶ Y) → _) := by
  have key : ∀ f : X ⟶ Y, f = a ≫ c ≫ f + b ≫ d ≫ f := fun f => by
    rw [← Category.assoc, ← Category.assoc, ← Preadditive.add_comp, ← h, Category.id_comp]
  refine ⟨fun f g hfg => ?_, fun φ => ?_⟩
  · rw [key f, key g, hF.1 (a₁ := c ≫ f) (a₂ := c ≫ g) (by rw [F.map_comp, hfg, F.map_comp]),
      hF.1 (a₁ := d ≫ f) (a₂ := d ≫ g) (by rw [F.map_comp, hfg, F.map_comp])]
  · obtain ⟨f, hf⟩ := hF.2 (F.map c ≫ φ)
    obtain ⟨g, hg⟩ := hF.2 (F.map d ≫ φ)
    refine ⟨a ≫ f + b ≫ g, ?_⟩
    rw [F.map_add, F.map_comp, F.map_comp, hf, hg, ← Category.assoc, ← Category.assoc,
      ← Preadditive.add_comp, ← F.map_comp, ← F.map_comp, ← F.map_add, ← h, F.map_id,
      Category.id_comp]

/-- If the identity of `X` is a sum of morphisms that factor through `X'`, then an additive functor
that is bijective on the morphisms from `Y` to `X'` is bijective on those from `Y` to `X`. -/
theorem CategoryTheory.Functor.bijective_map_of_id_eq_add_right (h : 𝟙 X = a ≫ c + b ≫ d)
    (hF : Function.Bijective (F.map : (Y ⟶ X') → _)) :
    Function.Bijective (F.map : (Y ⟶ X) → _) := by
  have key : ∀ f : Y ⟶ X, f = (f ≫ a) ≫ c + (f ≫ b) ≫ d := fun f => by
    rw [Category.assoc, Category.assoc, ← Preadditive.comp_add, ← h, Category.comp_id]
  refine ⟨fun f g hfg => ?_, fun φ => ?_⟩
  · rw [key f, key g, hF.1 (a₁ := f ≫ a) (a₂ := g ≫ a) (by rw [F.map_comp, hfg, F.map_comp]),
      hF.1 (a₁ := f ≫ b) (a₂ := g ≫ b) (by rw [F.map_comp, hfg, F.map_comp])]
  · obtain ⟨f, hf⟩ := hF.2 (φ ≫ F.map a)
    obtain ⟨g, hg⟩ := hF.2 (φ ≫ F.map b)
    refine ⟨f ≫ c + g ≫ d, ?_⟩
    rw [F.map_add, F.map_comp, F.map_comp, hf, hg, Category.assoc, Category.assoc,
      ← Preadditive.comp_add, ← F.map_comp, ← F.map_comp, ← F.map_add, ← h, F.map_id,
      Category.comp_id]

end

namespace BarNatan.DiskCob3l

variable {B : Set ℂ} {𝒟 : Type*} [Category* 𝒟] [Preadditive 𝒟] (F : DiskCob3l B ⥤ 𝒟) [F.Additive]

/-- **Reduction to smoothings without circles**: if the set `B` is not empty, an additive functor on
`Cob³/l(B)` that is bijective on the morphisms between smoothings without circles is bijective on
the morphisms between any two smoothings. -/
theorem bijective_map (hne : B.Nonempty)
    (h : ∀ S T : DiskCob3 B, S.IsCircleFree → T.IsCircleFree →
      Function.Bijective (F.map : ((proj B).obj S ⟶ (proj B).obj T) → _)) (S T : DiskCob3 B) :
    Function.Bijective (F.map : ((proj B).obj S ⟶ (proj B).obj T) → _) := by
  have hcurve (S : DiskCob3 B) : S.curve.Nonempty := by
    obtain ⟨b, hb⟩ := hne
    exact ⟨b, (S.mem_curve_of_norm_eq_one (mem_sphere_zero_iff_norm.1 (S.subset_sphere hb))).2 hb⟩
  induction S using DiskCob3.induction_circles with
  | h0 S hS =>
    induction T using DiskCob3.induction_circles with
    | h0 T hT => exact h S T hS hT
    | h1 hT ih =>
      obtain ⟨f, g, e⟩ := hT.id_eq_add (hcurve _)
      exact F.bijective_map_of_id_eq_add_right e ih
  | h1 hS ih =>
    obtain ⟨f, g, e⟩ := hS.id_eq_add (hcurve _)
    exact F.bijective_map_of_id_eq_add_left e ih

end BarNatan.DiskCob3l
