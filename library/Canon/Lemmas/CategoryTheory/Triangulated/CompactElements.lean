import Canon.Lemmas.CategoryTheory.Triangulated.CompactLocalizing
import Canon.Lemmas.CategoryTheory.Triangulated.CompactThick
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
import Mathlib.CategoryTheory.Triangulated.TriangleShift

/-!
# Elements of homological functors come from compact objects

Let `h` be a homological functor to abelian groups on a compactly generated triangulated category
such that every element at a coproduct is supported on finitely many summands.  Then every element
at an object is the image of an element at a compact object mapping to it, and one killed by such a
map is killed at a compact stage: `h` is the left Kan extension of its restriction to compact
objects (Krause, *Smashing subcategories and the telescope conjecture*, Proposition 2.3).

## Main results

* `CategoryTheory.Triangulated.exists_compact_element`.
-/

universe w v v' u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated.CompactThick

noncomputable section

namespace CategoryTheory.Triangulated

variable {T : Type u} [Category.{v} T] [Preadditive T] [HasShift T ℤ] [HasZeroObject T]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
  (h : T ⥤ AddCommGrpCat.{v'})

/-- The elements at `Y` come from compact objects, and those killed by a map from a compact object
are killed at a compact stage. -/
def compactElements : ObjectProperty T := fun Y =>
  (∀ x : h.obj Y, ∃ a, factorsFiniteSums.{w} T a ∧
    ∃ (g : a ⟶ Y) (z : h.obj a), h.map g z = x) ∧
  ∀ a, factorsFiniteSums.{w} T a → ∀ (g : a ⟶ Y) (z : h.obj a), h.map g z = 0 →
    ∃ c, factorsFiniteSums.{w} T c ∧
      ∃ (e : a ⟶ c) (m : c ⟶ Y), e ≫ m = g ∧ h.map e z = 0

omit [Preadditive T] [HasShift T ℤ] [HasZeroObject T] [∀ n : ℤ, (shiftFunctor T n).Additive]
  [Pretriangulated T] in
private lemma map_comp_element {X Y Z : T} (f : X ⟶ Y) (g : Y ⟶ Z) (z : h.obj X) :
    h.map (f ≫ g) z = h.map g (h.map f z) := by
  rw [h.map_comp, ConcreteCategory.comp_apply]

variable {h}

omit [HasShift T ℤ] [HasZeroObject T] [∀ n : ℤ, (shiftFunctor T n).Additive]
  [Pretriangulated T] in
instance isClosedUnderIsomorphisms_compactElements :
    (compactElements.{w} h).IsClosedUnderIsomorphisms where
  of_iso {X Y} i := fun ⟨hs, hi⟩ => by
    refine ⟨fun x => ?_, fun a ha g z hz => ?_⟩
    · obtain ⟨a, ha, g, z, hz⟩ := hs (h.map i.inv x)
      exact ⟨a, ha, g ≫ i.hom, z, by
        rw [map_comp_element, hz, ← map_comp_element, i.inv_hom_id, h.map_id]; rfl⟩
    · obtain ⟨c, hc, e, m, hm, he⟩ := hi a ha (g ≫ i.inv) z
        (by rw [map_comp_element, hz, map_zero])
      exact ⟨c, hc, e, m ≫ i.hom, by
        rw [← Category.assoc, hm, Category.assoc, i.inv_hom_id, Category.comp_id], he⟩

omit [HasShift T ℤ] [HasZeroObject T] [∀ n : ℤ, (shiftFunctor T n).Additive]
  [Pretriangulated T] in
/-- A compact object has the property. -/
lemma compactElements_of_compact {X : T} (hX : factorsFiniteSums.{w} T X) :
    compactElements.{w} h X :=
  ⟨fun x => ⟨X, hX, 𝟙 X, x, by rw [h.map_id]; rfl⟩,
    fun _ _ g _ hz => ⟨X, hX, g, 𝟙 X, Category.comp_id g, hz⟩⟩

variable [h.IsHomological]

private lemma exists_eq_of_map_eq_zero {S : Triangle T} (hS : S ∈ distTriang T) {x : h.obj S.obj₂}
    (hx : h.map S.mor₂ x = 0) : ∃ y, h.map S.mor₁ y = x :=
  (ShortComplex.ab_exact_iff _).1 (h.map_distinguished_exact S hS) x hx

private lemma biprod_compact {a b : T} (ha : factorsFiniteSums.{w} T a)
    (hb : factorsFiniteSums.{w} T b) : factorsFiniteSums.{w} T (a ⊞ b) :=
  (factorsFiniteSums.{w} T).ext_of_isTriangulatedClosed₂ _
    (binaryBiproductTriangle_distinguished a b) ha hb

variable [HasCoproducts.{w} T]

/-- The property passes to the middle term of a triangle. -/
lemma compactElements_obj₂ (S : Triangle T) (hS : S ∈ distTriang T)
    (h₁ : compactElements.{w} h S.obj₁) (h₁' : compactElements.{w} h (S.obj₁⟦(1 : ℤ)⟧))
    (h₃ : compactElements.{w} h S.obj₃) (h₃' : compactElements.{w} h (S.obj₃⟦(-1 : ℤ)⟧)) :
    compactElements.{w} h S.obj₂ := by
  refine ⟨fun x => ?_, fun a ha g z hz => ?_⟩
  · obtain ⟨a₃, ha₃, g₃, z₃, hz₃⟩ := h₃.1 (h.map S.mor₂ x)
    have hw : h.map (g₃ ≫ S.mor₃) z₃ = 0 := by
      rw [map_comp_element, hz₃, ← map_comp_element, comp_distTriang_mor_zero₂₃ _ hS, h.map_zero]
      rfl
    obtain ⟨c, hc, e, m, hm, he⟩ := h₁'.2 a₃ ha₃ _ z₃ hw
    obtain ⟨a, p, r, hU⟩ := distinguished_cocone_triangle₁ e
    have ha : factorsFiniteSums.{w} T a :=
      (factorsFiniteSums.{w} T).ext_of_isTriangulatedClosed₁ _ hU ha₃ hc
    obtain ⟨z, hz⟩ : ∃ z : h.obj a, h.map p z = z₃ := exists_eq_of_map_eq_zero hU he
    have hpe : p ≫ e = 0 := comp_distTriang_mor_zero₁₂ _ hU
    obtain ⟨g₂, hg₂⟩ := Triangle.coyoneda_exact₃ S hS (p ≫ g₃) (by
      rw [Category.assoc, ← hm, ← Category.assoc, hpe, zero_comp])
    obtain ⟨y, hy⟩ := exists_eq_of_map_eq_zero hS (x := x - h.map g₂ z) (by
      rw [map_sub, ← map_comp_element, ← hg₂, map_comp_element, hz, hz₃, sub_self])
    obtain ⟨a₁, ha₁, g₁, z₁, rfl⟩ := h₁.1 y
    refine ⟨a ⊞ a₁, biprod_compact ha ha₁, biprod.desc g₂ (g₁ ≫ S.mor₁),
      h.map biprod.inl z + h.map biprod.inr z₁, ?_⟩
    rw [map_add, ← map_comp_element, ← map_comp_element, biprod.inl_desc, biprod.inr_desc,
      map_comp_element, hy, add_sub_cancel]
  · obtain ⟨c, hc, e, m, hm, he⟩ := h₃.2 a ha (g ≫ S.mor₂) z
      (by rw [map_comp_element, hz, map_zero])
    obtain ⟨a', p, r, hU⟩ := distinguished_cocone_triangle₁ e
    have ha' : factorsFiniteSums.{w} T a' :=
      (factorsFiniteSums.{w} T).ext_of_isTriangulatedClosed₁ _ hU ha hc
    obtain ⟨z', hz'⟩ : ∃ z' : h.obj a', h.map p z' = z := exists_eq_of_map_eq_zero hU he
    have hpe : p ≫ e = 0 := comp_distTriang_mor_zero₁₂ _ hU
    obtain ⟨g₁, hg₁⟩ := Triangle.coyoneda_exact₂ S hS (p ≫ g) (by
      rw [Category.assoc, ← hm, ← Category.assoc, hpe, zero_comp])
    let d : S.obj₃⟦(-1 : ℤ)⟧ ⟶ S.obj₁ := S.invRotate.mor₁
    obtain ⟨y, hy⟩ : ∃ y, h.map d y = h.map g₁ z' :=
      exists_eq_of_map_eq_zero (inv_rot_of_distTriang _ hS) (by
        change h.map S.mor₁ (h.map g₁ z') = 0
        rw [← map_comp_element, ← hg₁, map_comp_element, hz', hz])
    obtain ⟨a₃, ha₃, g₃, z₃, rfl⟩ := h₃'.1 y
    let f₁ : a' ⊞ a₃ ⟶ S.obj₁ := biprod.desc g₁ (-(g₃ ≫ d))
    let zz : h.obj (a' ⊞ a₃) := h.map biprod.inl z' + h.map biprod.inr z₃
    have hzz : h.map f₁ zz = 0 := by
      rw [map_add, ← map_comp_element, ← map_comp_element, biprod.inl_desc, biprod.inr_desc,
        ← hy, h.map_neg, ← map_comp_element]
      exact add_neg_cancel _
    obtain ⟨c₁, hc₁, e₁, m₁, hm₁, he₁⟩ := h₁.2 _ (biprod_compact ha' ha₃) f₁ zz hzz
    let π : a' ⊞ a₃ ⟶ a := biprod.desc p 0
    have hπ : h.map π zz = z := by
      rw [map_add, ← map_comp_element, ← map_comp_element, biprod.inl_desc, biprod.inr_desc, hz',
        h.map_zero]
      exact add_zero _
    obtain ⟨c₂, q, r₂, hV⟩ := distinguished_cocone_triangle (biprod.lift π (-e₁))
    have hc₂ : factorsFiniteSums.{w} T c₂ := (factorsFiniteSums.{w} T).ext_of_isTriangulatedClosed₃
      _ hV (biprod_compact ha' ha₃) (biprod_compact ha hc₁)
    obtain ⟨m₂, hm₂⟩ : ∃ m₂ : c₂ ⟶ S.obj₂, biprod.desc g (m₁ ≫ S.mor₁) = q ≫ m₂ :=
      Triangle.yoneda_exact₂ _ hV (biprod.desc g (m₁ ≫ S.mor₁)) (by
      change biprod.lift π (-e₁) ≫ biprod.desc g (m₁ ≫ S.mor₁) = 0
      rw [biprod.lift_desc, Preadditive.neg_comp, ← Category.assoc, hm₁, add_neg_eq_zero]
      refine biprod.hom_ext' _ _ ?_ ?_
      · rw [biprod.inl_desc_assoc, biprod.inl_desc_assoc, hg₁]
      · rw [biprod.inr_desc_assoc, biprod.inr_desc_assoc, zero_comp, Preadditive.neg_comp,
          Category.assoc, show d ≫ S.mor₁ = 0 from
            comp_distTriang_mor_zero₁₂ _ (inv_rot_of_distTriang _ hS), comp_zero, neg_zero])
    refine ⟨c₂, hc₂, biprod.inl ≫ q, m₂, ?_, ?_⟩
    · rw [Category.assoc, ← hm₂, biprod.inl_desc]
    · have hk : π ≫ biprod.inl ≫ q = e₁ ≫ biprod.inr ≫ q := by
        have h0 : biprod.lift π (-e₁) ≫ q = 0 := comp_distTriang_mor_zero₁₂ _ hV
        rw [biprod.lift_eq, Preadditive.add_comp, Category.assoc, Category.assoc,
          Preadditive.neg_comp, add_neg_eq_zero] at h0
        exact h0
      rw [← hπ, ← map_comp_element, hk, map_comp_element, he₁, map_zero]

variable (hsupp : ∀ (J : Type w) (W : J → T) (x : h.obj (∐ W)),
  ∃ s : Finset J, x = ∑ i ∈ s, h.map (CompactLocalizing.proj W i ≫ Sigma.ι W i) x)

include hsupp

/-- A coproduct of objects with the property has it. -/
lemma compactElements_sigma {J : Type w} (W : J → T) (hW : ∀ j, compactElements.{w} h (W j)) :
    compactElements.{w} h (∐ W) := by
  refine ⟨fun x => ?_, fun a ha g z hz => ?_⟩
  · obtain ⟨s, hs⟩ := hsupp J W x
    rw [hs]
    refine Finset.sum_induction _ (fun x => ∃ a, factorsFiniteSums.{w} T a ∧
      ∃ (g : a ⟶ ∐ W) (z : h.obj a), h.map g z = x) ?_ ?_ fun i _ => ?_
    · rintro _ _ ⟨a, ha, g, z, rfl⟩ ⟨a', ha', g', z', rfl⟩
      exact ⟨a ⊞ a', biprod_compact ha ha', biprod.desc g g',
        h.map biprod.inl z + h.map biprod.inr z', by
          rw [map_add, ← map_comp_element, ← map_comp_element, biprod.inl_desc, biprod.inr_desc]⟩
    · obtain ⟨o, ho, ho'⟩ := (factorsFiniteSums.{w} T).exists_prop_of_containsZero
      exact ⟨o, ho', 0, 0, map_zero _⟩
    · obtain ⟨a, ha, g, z, hz⟩ := (hW i).1 (h.map (CompactLocalizing.proj W i) x)
      exact ⟨a, ha, g ≫ Sigma.ι W i, z, by rw [map_comp_element, hz, ← map_comp_element]⟩
  · obtain ⟨s, hs⟩ := ha W g
    rw [← hs, sigmaRestrict, Preadditive.comp_sum]
    refine Finset.sum_induction _ (fun f => ∃ c, factorsFiniteSums.{w} T c ∧
      ∃ (e : a ⟶ c) (m : c ⟶ ∐ W), e ≫ m = f ∧ h.map e z = 0) ?_ ?_ fun i _ => ?_
    · rintro _ _ ⟨c, hc, e, m, rfl, he⟩ ⟨c', hc', e', m', rfl, he'⟩
      refine ⟨c ⊞ c', biprod_compact hc hc', biprod.lift e e', biprod.desc m m',
        biprod.lift_desc, ?_⟩
      rw [biprod.lift_eq, h.map_add, AddCommGrpCat.hom_add_apply, map_comp_element,
        map_comp_element, he, he', map_zero, map_zero, add_zero]
    · obtain ⟨o, ho, ho'⟩ := (factorsFiniteSums.{w} T).exists_prop_of_containsZero
      exact ⟨o, ho', 0, 0, zero_comp, by rw [h.map_zero]; rfl⟩
    · obtain ⟨c, hc, e, m, hm, he⟩ := (hW i).2 a ha (g ≫ sigmaProj W i) z
        (by rw [map_comp_element, hz, map_zero])
      exact ⟨c, hc, e, m ≫ Sigma.ι W i, by rw [← Category.assoc, hm, Category.assoc], he⟩

/-- **Every element comes from a compact object.** -/
theorem exists_compact_element [IsTriangulated T] [LocallySmall.{w} T] {ι : Type w} (G : ι → T)
    (hG : ∀ i, factorsFiniteSums.{w} T (G i))
    (hgen : ∀ X, (∀ (i : ι) (n : ℤ) (f : (G i)⟦n⟧ ⟶ X), f = 0) → IsZero X)
    (Y : T) (x : h.obj Y) :
    ∃ a, factorsFiniteSums.{w} T a ∧ ∃ (g : a ⟶ Y) (z : h.obj a), h.map g z = x := by
  let C := factorsFiniteSums.{w} T
  let P : ObjectProperty T := fun Y => ∀ n : ℤ, compactElements.{w} h (Y⟦n⟧)
  have hiso : P.IsClosedUnderIsomorphisms :=
    ⟨fun i hX n => (compactElements.{w} h).prop_of_iso ((shiftFunctor T n).mapIso i) (hX n)⟩
  have hc : ∀ X, C X → P X := fun X hX n => compactElements_of_compact (C.le_shift n X hX)
  have hshift : P.IsStableUnderShift ℤ := ⟨fun n => ⟨fun X hX m =>
    (compactElements.{w} h).prop_of_iso ((shiftFunctorAdd T n m).app X) (hX (n + m))⟩⟩
  have : P.IsTriangulatedClosed₂ := .mk' fun S hS h₁ h₃ n => by
    refine compactElements_obj₂ _ (Triangle.shift_distinguished S hS n) (h₁ n)
      ((compactElements.{w} h).prop_of_iso ((shiftFunctorAdd T n 1).app S.obj₁) (h₁ _))
      (h₃ n) ((compactElements.{w} h).prop_of_iso ((shiftFunctorAdd T n (-1)).app S.obj₃) (h₃ _))
  have : P.IsTriangulated :=
    { exists_zero := by
        obtain ⟨o, ho, ho'⟩ := C.exists_prop_of_containsZero
        exact ⟨o, ho, hc o ho'⟩ }
  have : ∀ J : Type w, P.IsClosedUnderColimitsOfShape (Discrete J) := fun J => by
    refine ⟨fun X ⟨p⟩ n => ?_⟩
    have hs := compactElements_sigma hsupp (fun j => (p.diag.obj ⟨j⟩)⟦n⟧)
      fun j => p.prop_diag_obj ⟨j⟩ n
    exact (compactElements.{w} h).prop_of_iso ((colimit.isColimit
      (Discrete.functor fun j => (p.diag.obj ⟨j⟩)⟦n⟧)).coconePointsIsoOfNatIso
      (isColimitOfPreserves (shiftFunctor T n) p.isColimit)
      (Discrete.natIso fun j => Iso.refl _)) hs
  have hfin : ∀ (i : ι) (n : ℤ), CompactLocalizing.finitelySupported.{w} T ((G i)⟦n⟧) :=
    fun i n J W f => by
      obtain ⟨s, hs⟩ := C.le_shift n _ (hG i) W f
      refine ⟨s, hs.symm.trans ?_⟩
      rw [sigmaRestrict, Preadditive.comp_sum]
      exact Finset.sum_congr rfl fun _ _ => (Category.assoc _ _ _).symm
  exact ((compactElements.{w} h).prop_of_iso ((shiftFunctorZero T ℤ).app Y)
    (CompactLocalizing.prop_of_compact_generators P G hfin (fun i => hc _ (hG i)) hgen Y 0)).1 x

end CategoryTheory.Triangulated

end
