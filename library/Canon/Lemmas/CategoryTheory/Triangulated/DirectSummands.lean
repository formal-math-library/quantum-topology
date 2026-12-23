import Mathlib.CategoryTheory.ObjectProperty.Retract
import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# Direct summands in triangulated categories with countable coproducts

A triangulated property that is closed under countable coproducts is closed under direct summands.

See more: Krause, Localization theory for triangulated categories, arXiv:0806.1324, Section 4.5.
-/

universe w v u

open CategoryTheory Limits Pretriangulated

namespace SatakeTheory

/-- **Triangulated properties closed under countable coproducts are closed under direct
summands**: the sum of countably many copies of an object absorbs each of its summands. -/
theorem isStableUnderRetracts_of_coproducts {C : Type u} [Category.{v} C] [HasShift C ℤ]
    [HasZeroObject C] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    [HasCoproductsOfShape (ULift.{w} ℕ) C] (Q : ObjectProperty C) [Q.IsTriangulated]
    [Q.IsClosedUnderIsomorphisms] [Q.IsClosedUnderColimitsOfShape (Discrete (ULift.{w} ℕ))] :
    Q.IsStableUnderRetracts := by
  refine ⟨fun {X Y} r hY => ?_⟩
  let S := ∐ fun _ : ULift.{w} ℕ => Y
  let ι : ℕ → (Y ⟶ S) := fun n => Sigma.ι (fun _ : ULift.{w} ℕ => Y) ⟨n⟩
  have hι : ∀ {f g : S ⟶ S}, ι 0 ≫ f = ι 0 ≫ g → (∀ n, ι (n + 1) ≫ f = ι (n + 1) ≫ g) → f = g := by
    intro f g h₀ h
    refine Sigma.hom_ext _ _ ?_
    rintro ⟨_ | n⟩
    exacts [h₀, h n]
  obtain ⟨e, he⟩ : ∃ e, r.r ≫ r.i = e := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, e + f = 𝟙 Y := ⟨_, add_sub_cancel _ _⟩
  have hee : e ≫ e = e := by simp [← he]
  have hef : e ≫ f = 0 := by simpa [hee] using congrArg (e ≫ ·) hf
  have hfe : f ≫ e = 0 := by simpa [hee] using congrArg (· ≫ e) hf
  have hff : f ≫ f = f := by simpa [hef] using congrArg (· ≫ f) hf
  have hif : r.i ≫ f = 0 := by simpa [← he] using congrArg (r.i ≫ ·) hf
  have h1 : ∀ n, e ≫ ι n + f ≫ ι n = ι n := fun n => by
    rw [← Preadditive.add_comp, hf, Category.id_comp]
  let b : S ⟶ S := Sigma.desc fun n => f ≫ ι n.down + n.down.rec 0 fun m _ => e ≫ ι m
  let c : S ⟶ X := Sigma.desc fun n => n.down.rec r.r fun _ _ => 0
  let d : S ⟶ S := Sigma.desc fun n => e ≫ ι (n.down + 1) + f ≫ ι n.down
  have hb₀ : ι 0 ≫ b = f ≫ ι 0 := (Sigma.ι_desc _ _).trans (add_zero _)
  have hb : ∀ n, ι (n + 1) ≫ b = f ≫ ι (n + 1) + e ≫ ι n := fun n => Sigma.ι_desc _ _
  have hc₀ : ι 0 ≫ c = r.r := Sigma.ι_desc _ _
  have hc : ∀ n, ι (n + 1) ≫ c = 0 := fun n => Sigma.ι_desc _ _
  have hd : ∀ n, ι n ≫ d = e ≫ ι (n + 1) + f ≫ ι n := fun n => Sigma.ι_desc _ _
  have hdb : d ≫ b = 𝟙 S := hι
    (by simp [reassoc_of% hd, hb, hb₀, reassoc_of% hee, reassoc_of% hef, reassoc_of% hff, h1])
    fun n => by simp [reassoc_of% hd, hb, reassoc_of% hee, reassoc_of% hef, reassoc_of% hff,
      reassoc_of% hfe, h1]
  have hbd : c ≫ r.i ≫ ι 0 + b ≫ d = 𝟙 S := hι
    (by simp [reassoc_of% hc₀, reassoc_of% hb₀, hd, reassoc_of% he, reassoc_of% hff,
      reassoc_of% hfe, h1])
    fun n => by simp [reassoc_of% hc, reassoc_of% hb, hd, reassoc_of% hee, reassoc_of% hef,
      reassoc_of% hff, reassoc_of% hfe, add_comm (f ≫ _), h1]
  have hac : (r.i ≫ ι 0) ≫ c = 𝟙 X := by rw [Category.assoc, hc₀, r.retract]
  have hab : (r.i ≫ ι 0) ≫ b = 0 := by
    rw [Category.assoc, hb₀, ← Category.assoc, hif, zero_comp]
  have hS : Q S := Q.prop_colimit _ fun _ => hY
  obtain ⟨Z, π, δ, hT⟩ := distinguished_cocone_triangle (r.i ≫ ι 0)
  have hπ : r.i ≫ ι 0 ≫ π = 0 := (Category.assoc _ _ _).symm.trans
    (comp_distTriang_mor_zero₁₂ _ hT)
  have hbπ : b ≫ d ≫ π = π := by simpa [hπ] using congrArg (· ≫ π) hbd
  obtain ⟨g, hg⟩ : ∃ g, b = π ≫ g := Triangle.yoneda_exact₂ _ hT _ hab
  have : Epi π := Triangle.epi₂ _ hT (Triangle.mor₃_eq_zero_of_mono₁ _ hT
    (SplitMono.mono ⟨c, hac⟩))
  have hZ : Q Z := Q.prop_of_iso ⟨d ≫ π, g, by rw [Category.assoc, ← hg, hdb], by
    rw [← cancel_epi π, ← reassoc_of% hg, hbπ, Category.comp_id]⟩ hS
  exact Q.ext_of_isTriangulatedClosed₁ _ hT hS hZ

end SatakeTheory
