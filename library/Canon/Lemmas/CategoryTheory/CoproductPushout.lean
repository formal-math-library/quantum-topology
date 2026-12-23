import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Coproducts and pushouts over a base

Let every map of a category be cocartesian over another one.  Then coproducts stay coproducts after
a change of one of the summands, if the map to the base is a pushout.

## Main result

* `CategoryTheory.nonempty_isColimit_of_isPushout_map`
-/

open CategoryTheory Limits

namespace CategoryTheory

variable {J A : Type*} [Category* J] [Category* A] (α : J ⥤ A)

/-- Let every map of `J` be cocartesian over `A`.  If a square lies over a pushout, then it takes
coproducts to coproducts. -/
theorem nonempty_isColimit_of_isPushout_map (hα : ∀ {N N' Z : J} (c : N ⟶ N') (z : N ⟶ Z)
      {χ : α.obj N' ⟶ α.obj Z}, α.map c ≫ χ = α.map z → ∃! m : N' ⟶ Z, c ≫ m = z ∧ α.map m = χ)
    {N N₂ U V V₂ : J} {c : N ⟶ N₂} {u : N ⟶ V} {v : U ⟶ V} {m : V ⟶ V₂} {a : N₂ ⟶ V₂}
    (w : u ≫ m = c ≫ a) (hp : IsPushout (α.map u) (α.map c) (α.map m) (α.map a))
    (h : IsColimit (BinaryCofan.mk u v)) : Nonempty (IsColimit (BinaryCofan.mk a (v ≫ m))) := by
  have hd {Z : J} (z : N₂ ⟶ Z) (z' : U ⟶ Z) : ∃! n : V₂ ⟶ Z, a ≫ n = z ∧ (v ≫ m) ≫ n = z' := by
    obtain ⟨n₀, hn, hn'⟩ : ∃ n₀ : V ⟶ Z, u ≫ n₀ = c ≫ z ∧ v ≫ n₀ = z' :=
      ⟨_, (BinaryCofan.IsColimit.desc' h (c ≫ z) z').2⟩
    have e : α.map u ≫ α.map n₀ = α.map c ≫ α.map z := by
      rw [← α.map_comp, ← α.map_comp, ← hn]
    obtain ⟨n, ⟨hm, hχ⟩, hu⟩ := hα m n₀ (hp.inl_desc _ _ e)
    refine ⟨n, ⟨(hα c (c ≫ z) (χ := α.map z) (α.map_comp _ _).symm).unique ⟨?_, ?_⟩ ⟨rfl, rfl⟩, ?_⟩,
      fun n' ⟨h₁, h₂⟩ => ?_⟩
    · rw [← Category.assoc, ← w, Category.assoc, hm, hn]
    · rw [α.map_comp, hχ, hp.inr_desc]
    · rw [Category.assoc, hm, hn']
    · have h₃ : m ≫ n' = n₀ := by
        refine BinaryCofan.IsColimit.hom_ext h ?_ ?_
        · change u ≫ m ≫ n' = u ≫ n₀
          rw [← Category.assoc, w, Category.assoc, h₁, hn]
        · change v ≫ m ≫ n' = v ≫ n₀
          rw [← Category.assoc, h₂, hn']
      exact hu n' ⟨h₃, hp.hom_ext (by rw [hp.inl_desc, ← α.map_comp, h₃])
        (by rw [hp.inr_desc, ← α.map_comp, h₁])⟩
  choose d hd hd' using @hd
  exact ⟨BinaryCofan.IsColimit.mk _ d (fun u v => (hd u v).1) (fun u v => (hd u v).2)
    fun u v m h h' => hd' u v m ⟨h, h'⟩⟩

end CategoryTheory
