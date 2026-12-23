/-
A split subcomplex of a split subcomplex is a split subcomplex.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Extension

/-!
# Composing split extensions

* `BarNatan.TwistedSum.Splitting.trans`: if `K` contains `K'` with quotient `Q` and `K'` contains
  `A` with quotient `B`, both split in every degree, then `K` contains `A` with quotient the
  extension of `Q` by `B`.
-/

open CategoryTheory Limits

noncomputable section

namespace BarNatan

universe v u

namespace TwistedSum

variable {C : Type u} [Category.{v} C] [Preadditive C] {c : ComplexShape ℤ}
  {M M' N N' K L : Mat_ C}

/-- The map into a sum with the given parts. -/
def intoSum (f : K ⟶ M) (g : K ⟶ N) : K ⟶ sumObj M N :=
  fun x y => Sum.rec (motive := fun y => K.X x ⟶ (sumObj M N).X y)
    (fun y => f x y) (fun y => g x y) y

/-- The map out of a sum with the given parts. -/
def fromSum (u : M ⟶ L) (v : N ⟶ L) : sumObj M N ⟶ L
  | Sum.inl x, y => u x y
  | Sum.inr x, y => v x y

/-- A map into a sum followed by one out of it. -/
theorem intoSum_comp_fromSum (f : K ⟶ M) (g : K ⟶ N) (u : M ⟶ L) (v : N ⟶ L) :
    intoSum f g ≫ fromSum u v = f ≫ u + g ≫ v := by
  ext x y
  rw [Mat_.comp_apply, Fintype.sum_sum_type, Mat_.add_apply, Mat_.comp_apply, Mat_.comp_apply]
  rfl

/-- A map out of a sum followed by one into a sum, entry by entry. -/
theorem fromSum_comp_intoSum (u : M ⟶ L) (v : N ⟶ L) (f : L ⟶ M') (g : L ⟶ N')
    (h : u ≫ g = 0) : fromSum u v ≫ intoSum f g = triHom (u ≫ f) (v ≫ f) (v ≫ g) := by
  ext x y
  rcases x with x | x <;> rcases y with y | y
  · exact (Mat_.comp_apply u f x y).symm.trans rfl
  · exact (Mat_.comp_apply u g x y).symm.trans (congrFun (congrFun h x) y)
  · exact (Mat_.comp_apply v f x y).symm.trans rfl
  · exact (Mat_.comp_apply v g x y).symm.trans rfl

/-- A map into a sum followed by a diagonal matrix. -/
theorem intoSum_comp_triHom (f : K ⟶ M) (g : K ⟶ N) (a : M ⟶ M') :
    intoSum f g ≫ triHom a 0 (𝟙 N) = intoSum (f ≫ a) g := by
  ext x y
  rw [Mat_.comp_apply, Fintype.sum_sum_type]
  rcases y with y | y
  · refine (congrArg (_ + ·) (Finset.sum_eq_zero fun w _ => comp_zero)).trans
      ((add_zero _).trans ?_)
    exact (Mat_.comp_apply f a x y).symm
  · refine (congrArg (· + _) (Finset.sum_eq_zero fun w _ => comp_zero)).trans
      ((zero_add _).trans ?_)
    exact (Mat_.comp_apply g (𝟙 N) x y).symm.trans
      (congrFun (congrFun (Category.comp_id g) x) y)

/-- A map into a sum after a map. -/
theorem comp_intoSum {J : Mat_ C} (h : J ⟶ K) (f : K ⟶ M) (g : K ⟶ N) :
    h ≫ intoSum f g = intoSum (h ≫ f) (h ≫ g) := by
  ext x y
  rcases y with y | y <;> exact rfl

/-- A map into a sum with both parts zero. -/
theorem intoSum_zero : intoSum (0 : K ⟶ M) (0 : K ⟶ N) = 0 := by
  ext x y
  rcases y with y | y <;> exact rfl

namespace Splitting

variable {A B Q W T : HomologicalComplex (Mat_ C) c}

/-- **A split subcomplex of a split subcomplex**, with the extension of the two quotients. -/
def trans (s₁ : Splitting A B W) (s₂ : Splitting W Q T) :
    Splitting A (twistedSum (s₂.twist.post s₁.proj)) T where
  incl := s₁.incl ≫ s₂.incl
  proj := s₂.iso.hom ≫ postMap s₂.twist s₁.proj
  ret i := s₂.ret i ≫ s₁.ret i
  sec i := fromSum (s₁.sec i ≫ s₂.incl.f i) (s₂.sec i)
  incl_ret i := by
    rw [HomologicalComplex.comp_f, Category.assoc, reassoc_of% (s₂.incl_ret i), s₁.incl_ret]
  sec_proj i := by
    rw [show (s₂.iso.hom ≫ postMap s₂.twist s₁.proj).f i =
        intoSum (s₂.ret i ≫ s₁.proj.f i) (s₂.proj.f i) from intoSum_comp_triHom _ _ _]
    refine (fromSum_comp_intoSum _ _ _ _ (by rw [Category.assoc, s₂.incl_proj, comp_zero])).trans
      ?_
    rw [Category.assoc, reassoc_of% (s₂.incl_ret i), s₁.sec_proj, reassoc_of% (s₂.sec_ret i),
      zero_comp, s₂.sec_proj]
    exact triHom_id
  total i := by
    rw [show (s₂.iso.hom ≫ postMap s₂.twist s₁.proj).f i =
        intoSum (s₂.ret i ≫ s₁.proj.f i) (s₂.proj.f i) from intoSum_comp_triHom _ _ _]
    erw [intoSum_comp_fromSum]
    rw [HomologicalComplex.comp_f, ← add_assoc]
    simp only [Category.assoc]
    rw [← Preadditive.comp_add, ← Category.assoc (s₁.ret i), ← Category.assoc (s₁.proj.f i),
      ← Preadditive.add_comp, s₁.total, Category.id_comp, s₂.total]
  incl_proj i := by
    rw [show (s₂.iso.hom ≫ postMap s₂.twist s₁.proj).f i =
        intoSum (s₂.ret i ≫ s₁.proj.f i) (s₂.proj.f i) from intoSum_comp_triHom _ _ _,
      HomologicalComplex.comp_f]
    erw [comp_intoSum]
    simp only [Category.assoc]
    rw [reassoc_of% (s₂.incl_ret i), s₁.incl_proj, s₂.incl_proj, comp_zero]
    exact intoSum_zero

end Splitting

end TwistedSum

end BarNatan

end
