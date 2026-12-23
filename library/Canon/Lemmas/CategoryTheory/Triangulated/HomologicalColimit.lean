import Canon.Lemmas.CategoryTheory.Triangulated.CompactLocalizing
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor

/-!
# Homological functors are colimits over compact objects

Let `H` be a homological functor to abelian groups on a triangulated category, with elements of
`H` of a coproduct supported on finitely many summands, and `K` a triangulated class of compact
objects. If `K` contains a detecting family then every element of `H X` comes from an object of
`K` over `X`, and an element that dies in `X` already dies in such an object: `H X` is the
colimit of the values of `H` on `K` over `X`.

For ind-coherent sheaves this computes the cohomology of the image in quasi-coherent sheaves from
coherent sheaves, with no use of filtered colimits.

## Main results

* `CategoryTheory.Triangulated.good_of_compact_generators`: elements and relations come from
  compact objects.
-/

universe w v v' u

namespace CategoryTheory.Triangulated

open Category Limits Pretriangulated CompactLocalizing

namespace HomologicalColimit

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ] [HasZeroObject C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  (H : C ⥤ AddCommGrpCat.{v'}) [H.IsHomological] [H.Additive]
  (K : ObjectProperty C) [K.IsTriangulated] [K.IsClosedUnderIsomorphisms]

/-- Every element of `H X` comes from an object of `K` over `X`, and an element of such an object
that dies in `X` dies in another one over it. -/
def Good (X : C) : Prop :=
  (∀ x : H.obj X, ∃ (A : C) (u : A ⟶ X) (z : H.obj A), K A ∧ H.map u z = x) ∧
  ∀ (A : C) (u : A ⟶ X) (z : H.obj A), K A → H.map u z = 0 →
    ∃ (A' : C) (s : A ⟶ A') (u' : A' ⟶ X), K A' ∧ s ≫ u' = u ∧ H.map s z = 0

omit [H.IsHomological] [H.Additive] [K.IsTriangulated] [K.IsClosedUnderIsomorphisms]
  [Preadditive C] [HasShift C ℤ] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] in
/-- Being good is invariant under isomorphisms. -/
lemma good_of_iso {X Y : C} (e : X ≅ Y) (h : Good H K X) : Good H K Y := by
  refine ⟨fun y => ?_, fun A u z hA hz => ?_⟩
  · obtain ⟨A, u, z, hA, hu⟩ := h.1 (H.map e.inv y)
    refine ⟨A, u ≫ e.hom, z, hA, ?_⟩
    rw [Functor.map_comp, ConcreteCategory.comp_apply, hu, ← ConcreteCategory.comp_apply,
      ← Functor.map_comp, e.inv_hom_id, H.map_id, ConcreteCategory.id_apply]
  · obtain ⟨A', s, u', hA', hs, hs0⟩ := h.2 A (u ≫ e.inv) z hA (by
      rw [Functor.map_comp, ConcreteCategory.comp_apply, hz, map_zero])
    exact ⟨A', s, u' ≫ e.hom, hA', by rw [← assoc, hs, assoc, e.inv_hom_id, comp_id], hs0⟩

omit [K.IsTriangulated] [K.IsClosedUnderIsomorphisms] [H.Additive] in
/-- An element that dies in the third object of a triangle comes from the first. -/
lemma exists_of_map_mor₂_eq_zero {T : Triangle C} (hT : T ∈ distTriang C) (x : H.obj T.obj₂)
    (hx : H.map T.mor₂ x = 0) : ∃ y, H.map T.mor₁ y = x :=
  (ShortComplex.ab_exact_iff _).1 (H.map_distinguished_exact T hT) x hx

omit [H.IsHomological] [K.IsTriangulated] [K.IsClosedUnderIsomorphisms]
  [HasShift C ℤ] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
/-- The value on a difference of maps. -/
lemma map_sub_apply {X Y : C} (f g : X ⟶ Y) (x : H.obj X) :
    H.map (f - g) x = H.map f x - H.map g x := by
  rw [Functor.map_sub]; rfl

omit [H.IsHomological] [K.IsTriangulated] [K.IsClosedUnderIsomorphisms]
  [HasShift C ℤ] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
/-- The value on a sum of maps. -/
lemma map_add_apply {X Y : C} (f g : X ⟶ Y) (x : H.obj X) :
    H.map (f + g) x = H.map f x + H.map g x := by
  rw [Functor.map_add]; rfl

/-- Goodness passes to extensions. -/
lemma good_ext₂ {T : Triangle C} (hT : T ∈ distTriang C) (h₁ : Good H K T.obj₁)
    (h₁' : Good H K (T.obj₁⟦(1 : ℤ)⟧)) (h₃ : Good H K T.obj₃)
    (h₃' : Good H K (T.invRotate.obj₁)) : Good H K T.obj₂ := by
  refine ⟨fun x => ?_, fun A u z hA hz => ?_⟩
  · obtain ⟨A₃, u₃, z₃, hA₃, hu₃⟩ := h₃.1 (H.map T.mor₂ x)
    have hδ : H.map (u₃ ≫ T.mor₃) z₃ = 0 := by
      rw [Functor.map_comp, ConcreteCategory.comp_apply, hu₃, ← ConcreteCategory.comp_apply,
        ← Functor.map_comp, comp_distTriang_mor_zero₂₃ _ hT, H.map_zero]
      rfl
    obtain ⟨A₁, s, u', hA₁, hsu, hs0⟩ := h₁'.2 A₃ _ z₃ hA₃ hδ
    obtain ⟨F, i, d, hF⟩ := distinguished_cocone_triangle₁ s
    have hFK : K F := K.ext_of_isTriangulatedClosed₁ _ hF hA₃ hA₁
    obtain ⟨z', hz'⟩ : ∃ z', H.map i z' = z₃ := exists_of_map_mor₂_eq_zero H hF z₃ hs0
    obtain ⟨w, hw⟩ : ∃ w : F ⟶ T.obj₂, i ≫ u₃ = w ≫ T.mor₂ := Triangle.coyoneda_exact₃ _ hT _ (by
      rw [assoc, ← hsu, ← assoc, show i ≫ s = 0 from comp_distTriang_mor_zero₁₂ _ hF, zero_comp])
    obtain ⟨y, hy⟩ := exists_of_map_mor₂_eq_zero H hT (x - H.map w z') (by
      rw [map_sub, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← hw, Functor.map_comp,
        ConcreteCategory.comp_apply, hz', hu₃, sub_self])
    obtain ⟨L, u₁, z₁, hL, hu₁⟩ := h₁.1 y
    refine ⟨F ⊞ L, biprod.desc w (u₁ ≫ T.mor₁),
      H.map biprod.inl z' + H.map biprod.inr z₁,
      K.ext_of_isTriangulatedClosed₂ _ (binaryBiproductTriangle_distinguished F L) hFK hL, ?_⟩
    rw [map_add, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← Functor.map_comp, ← Functor.map_comp, biprod.inl_desc, biprod.inr_desc,
      Functor.map_comp, ConcreteCategory.comp_apply, hu₁, hy]
    abel
  · obtain ⟨A₃, s₃, u₃, hA₃, hs₃, hs₃0⟩ := h₃.2 A (u ≫ T.mor₂) z hA (by
      rw [Functor.map_comp, ConcreteCategory.comp_apply, hz, map_zero])
    obtain ⟨F, i, d, hF⟩ := distinguished_cocone_triangle₁ s₃
    have hFK : K F := K.ext_of_isTriangulatedClosed₁ _ hF hA hA₃
    obtain ⟨z', hz'⟩ : ∃ z', H.map i z' = z := exists_of_map_mor₂_eq_zero H hF z hs₃0
    obtain ⟨v, hv⟩ : ∃ v : F ⟶ T.obj₁, i ≫ u = v ≫ T.mor₁ := Triangle.coyoneda_exact₂ _ hT _ (by
      rw [assoc, ← hs₃, ← assoc, show i ≫ s₃ = 0 from comp_distTriang_mor_zero₁₂ _ hF, zero_comp])
    obtain ⟨y, hy⟩ : ∃ y, H.map T.invRotate.mor₁ y = H.map v z' :=
      exists_of_map_mor₂_eq_zero H (inv_rot_of_distTriang _ hT) (H.map v z') (by
        change H.map T.mor₁ (H.map v z') = 0
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← hv, Functor.map_comp,
          ConcreteCategory.comp_apply, hz', hz])
    obtain ⟨L, h, y₀, hL, hy₀⟩ := h₃'.1 y
    let c : L ⟶ T.obj₁ := h ≫ T.invRotate.mor₁
    have hc : c ≫ T.mor₁ = 0 := by
      have h0 : T.invRotate.mor₁ ≫ T.mor₁ = 0 :=
        comp_distTriang_mor_zero₁₂ _ (inv_rot_of_distTriang _ hT)
      exact (assoc h _ _).trans ((congrArg (h ≫ ·) h0).trans comp_zero)
    let e : H.obj (F ⊞ L) := H.map biprod.inl z' - H.map biprod.inr y₀
    obtain ⟨M, s₁, r, hM, hs₁, hs₁0⟩ := h₁.2 (F ⊞ L) (biprod.desc v c) e
      (K.ext_of_isTriangulatedClosed₂ _ (binaryBiproductTriangle_distinguished F L) hFK hL) (by
        rw [map_sub, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
          ← Functor.map_comp, ← Functor.map_comp, biprod.inl_desc, biprod.inr_desc,
          sub_eq_zero]
        change H.map v z' = H.map (h ≫ T.invRotate.mor₁) y₀
        rw [Functor.map_comp, ConcreteCategory.comp_apply, hy₀, hy])
    -- glue the two relations
    let φ : F ⊞ L ⟶ A ⊞ M := biprod.lift (biprod.desc i 0) (-s₁)
    obtain ⟨A', p, q, hA'⟩ := distinguished_cocone_triangle φ
    have hFL : K (F ⊞ L) :=
      K.ext_of_isTriangulatedClosed₂ _ (binaryBiproductTriangle_distinguished F L) hFK hL
    have hAM : K (A ⊞ M) :=
      K.ext_of_isTriangulatedClosed₂ _ (binaryBiproductTriangle_distinguished A M) hA hM
    have hA'K : K A' := K.ext_of_isTriangulatedClosed₃ _ hA' hFL hAM
    obtain ⟨u', hu'⟩ : ∃ u' : A' ⟶ T.obj₂, biprod.desc u (r ≫ T.mor₁) = p ≫ u' :=
      Triangle.yoneda_exact₂ _ hA' _ (by
        change φ ≫ _ = 0
        rw [biprod.lift_desc, Preadditive.neg_comp, ← assoc s₁, hs₁, ← sub_eq_add_neg,
          sub_eq_zero]
        refine biprod.hom_ext' _ _ ?_ ?_
        · simp only [biprod.inl_desc_assoc]
          exact hv
        · simp only [biprod.inr_desc_assoc, zero_comp]
          exact hc.symm)
    refine ⟨A', biprod.inl ≫ p, u', hA'K, by rw [assoc, ← hu', biprod.inl_desc], ?_⟩
    have hfst : H.map (biprod.desc i 0) e = z := by
      rw [map_sub, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
        ← Functor.map_comp, ← Functor.map_comp, biprod.inl_desc, biprod.inr_desc, H.map_zero,
        hz']
      simp
    have hφ : φ = biprod.desc i 0 ≫ biprod.inl - s₁ ≫ biprod.inr := by
      refine biprod.hom_ext _ _ ?_ ?_ <;> simp [φ]
    have hzero : H.map p (H.map φ e) = 0 := by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp,
        show φ ≫ p = 0 from comp_distTriang_mor_zero₁₂ _ hA', H.map_zero]
      rfl
    rw [hφ, map_sub_apply, Functor.map_comp,
      Functor.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hfst, hs₁0,
      map_zero, sub_zero] at hzero
    rwa [Functor.map_comp, ConcreteCategory.comp_apply]

omit [H.IsHomological] [H.Additive] [K.IsTriangulated] [K.IsClosedUnderIsomorphisms]
  [Preadditive C] [HasShift C ℤ] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] in
/-- Objects of `K` are good. -/
lemma good_of_mem {X : C} (hX : K X) : Good H K X :=
  ⟨fun x => ⟨X, 𝟙 X, x, hX, by rw [H.map_id, ConcreteCategory.id_apply]⟩,
    fun A u _ _ hz => ⟨X, u, 𝟙 X, hX, comp_id u, hz⟩⟩

variable [HasCoproducts.{w} C]

/-- Goodness passes to coproducts. -/
lemma good_sigma (hK : K ≤ finitelySupported.{w} C) {J : Type w} (Y : J → C)
    (hsupp : ∀ x : H.obj (∐ Y),
      ∃ s : Finset J, x = ∑ j ∈ s, H.map (proj Y j ≫ Sigma.ι Y j) x)
    (hY : ∀ j, Good H K (Y j)) : Good H K (∐ Y) := by
  classical
  have hzeroObj : ∃ Z, IsZero Z ∧ K Z := K.exists_prop_of_containsZero
  refine ⟨fun x => ?_, fun A u z hA hz => ?_⟩
  · obtain ⟨s, hs⟩ := hsupp x
    suffices h : ∀ t : Finset J, ∃ (A : C) (u : A ⟶ ∐ Y) (z : H.obj A), K A ∧
        H.map u z = ∑ j ∈ t, H.map (proj Y j ≫ Sigma.ι Y j) x by
      rw [hs]; exact h s
    intro t
    induction t using Finset.induction_on with
    | empty =>
      obtain ⟨Z, hZ, hZK⟩ := hzeroObj
      exact ⟨Z, 0, 0, hZK, by simp⟩
    | insert j t hj ih =>
      obtain ⟨A, u, z, hA, hu⟩ := ih
      obtain ⟨B, v, y, hB, hv⟩ := (hY j).1 (H.map (proj Y j) x)
      refine ⟨B ⊞ A, biprod.desc (v ≫ Sigma.ι Y j) u, H.map biprod.inl y + H.map biprod.inr z,
        K.ext_of_isTriangulatedClosed₂ _ (binaryBiproductTriangle_distinguished B A) hB hA, ?_⟩
      rw [map_add, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
        ← Functor.map_comp, ← Functor.map_comp, biprod.inl_desc, biprod.inr_desc, hu,
        Functor.map_comp, ConcreteCategory.comp_apply, hv, Finset.sum_insert hj,
        Functor.map_comp, ConcreteCategory.comp_apply]
  · obtain ⟨s, hs⟩ := hK A hA Y u
    suffices h : ∀ t : Finset J, ∃ (A' : C) (r : A ⟶ A') (u' : A' ⟶ ∐ Y), K A' ∧
        r ≫ u' = ∑ j ∈ t, (u ≫ proj Y j) ≫ Sigma.ι Y j ∧ H.map r z = 0 by
      obtain ⟨A', r, u', hA', hr, hr0⟩ := h s
      exact ⟨A', r, u', hA', hr.trans hs.symm, hr0⟩
    intro t
    induction t using Finset.induction_on with
    | empty =>
      obtain ⟨Z, hZ, hZK⟩ := hzeroObj
      exact ⟨Z, 0, 0, hZK, by simp, by simp⟩
    | insert j t hj ih =>
      obtain ⟨A', r, u', hA', hr, hr0⟩ := ih
      obtain ⟨B, q, v, hB, hq, hq0⟩ := (hY j).2 A (u ≫ proj Y j) z hA (by
        rw [Functor.map_comp, ConcreteCategory.comp_apply, hz, map_zero])
      refine ⟨B ⊞ A', biprod.lift q r, biprod.desc (v ≫ Sigma.ι Y j) u',
        K.ext_of_isTriangulatedClosed₂ _ (binaryBiproductTriangle_distinguished B A') hB hA',
        ?_, ?_⟩
      · rw [biprod.lift_desc, hr, ← assoc, hq, Finset.sum_insert hj]
      · have : biprod.lift q r = q ≫ biprod.inl + r ≫ biprod.inr := by
          refine biprod.hom_ext _ _ ?_ ?_ <;> simp
        rw [this, map_add_apply,
          Functor.map_comp, Functor.map_comp, ConcreteCategory.comp_apply,
          ConcreteCategory.comp_apply, hq0, hr0, map_zero, map_zero, add_zero]

end HomologicalColimit

open HomologicalColimit

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ] [HasZeroObject C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  [HasCoproducts.{w} C] [LocallySmall.{w} C]
  (H : C ⥤ AddCommGrpCat.{v'}) [H.IsHomological] [H.Additive]
  (K : ObjectProperty C) [K.IsTriangulated] [K.IsClosedUnderIsomorphisms]

/-- All objects are good for a homological functor with finitely supported elements on
coproducts, when `K` consists of compact objects and contains a detecting family. -/
theorem good_of_compact_generators (hK : K ≤ finitelySupported.{w} C) {ι : Type w} (G : ι → C)
    (hG : ∀ i, K (G i))
    (hgen : ∀ X : C, (∀ (i : ι) (n : ℤ) (f : (G i)⟦n⟧ ⟶ X), f = 0) → IsZero X)
    (hsupp : ∀ (J : Type w) (Y : J → C) (x : H.obj (∐ Y)),
      ∃ s : Finset J, x = ∑ j ∈ s, H.map (proj Y j ≫ Sigma.ι Y j) x)
    (X : C) : Good H K X := by
  let Q : ObjectProperty C := fun X => ∀ n : ℤ, Good H K (X⟦n⟧)
  have : Q.IsClosedUnderIsomorphisms :=
    ⟨fun e hX n => good_of_iso H K ((shiftFunctor C n).mapIso e) (hX n)⟩
  have : Q.IsStableUnderShift ℤ :=
    { isStableUnderShiftBy := fun a => ⟨fun X hX n =>
        good_of_iso H K ((shiftFunctorAdd C a n).app X) (hX (a + n))⟩ }
  have : Q.IsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ n => by
    let T' := (Triangle.shiftFunctor C n).obj T
    refine good_ext₂ H K (T := T') (Triangle.shift_distinguished T hT n) (h₁ n) ?_ (h₃ n) ?_
    · exact good_of_iso H K ((shiftFunctorAdd C n 1).app T.obj₁) (h₁ (n + 1))
    · exact good_of_iso H K ((shiftFunctorAdd C n (-1)).app T.obj₃) (h₃ (n + -1))
  have : Q.IsTriangulated :=
    { exists_zero := by
        obtain ⟨Z, hZ, hZK⟩ := K.exists_prop_of_containsZero
        exact ⟨Z, hZ, fun n => good_of_mem H K (K.le_shift n _ hZK)⟩ }
  have : ∀ J : Type w, Q.IsClosedUnderColimitsOfShape (Discrete J) := fun J => ⟨fun X ⟨p⟩ n => by
    let Y : J → C := fun j => (p.diag.obj ⟨j⟩)⟦n⟧
    have hY : ∀ j, Good H K (Y j) := fun j => p.prop_diag_obj ⟨j⟩ n
    let e : ∐ Y ≅ X⟦n⟧ :=
      HasColimit.isoOfNatIso (Discrete.natIsoFunctor (F := p.diag ⋙ shiftFunctor C n)).symm ≪≫
        IsColimit.coconePointUniqueUpToIso (colimit.isColimit _)
          (isColimitOfPreserves (shiftFunctor C n) p.isColimit)
    exact good_of_iso H K e (good_sigma H K hK Y (hsupp J Y) hY)⟩
  exact good_of_iso H K ((shiftFunctorZero C ℤ).app X)
    (prop_of_compact_generators Q G (fun i n => hK _ (K.le_shift n _ (hG i)))
      (fun i n => good_of_mem H K (K.le_shift n _ (hG i))) hgen X 0)

end CategoryTheory.Triangulated
