import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.EssentiallySmall
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products
import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
import Mathlib.CategoryTheory.Triangulated.Opposite.Subcategory

/-!
# Compact generators generate under triangles and coproducts

Let `G i` be objects of a triangulated category with coproducts such that each shift of each
`G i` is compact and such that they detect zero objects. Then every triangulated property which
is closed under coproducts and holds at each `G i` holds everywhere. So an exact transformation
between functors which preserve coproducts is invertible as soon as it is invertible on compact
generators; this is how base change and the projection formula are checked on perfect objects.

A category whose morphism sets are small only up to a bijection is allowed, as the homotopy
category of a large infinity-category is of this kind.

## Main results

* `CategoryTheory.Triangulated.CompactLocalizing.trW_sigmaMap`: a coproduct of morphisms with cones
  in a localising property has its cone in it.
* `CategoryTheory.Triangulated.CompactLocalizing.isIso_oneSubShift`: a sequence whose steps kill
  all maps from compact generators has telescope zero.
* `CategoryTheory.Triangulated.CompactLocalizing.prop_of_compact_generators`: compact generators lie
  in no proper localising property.
-/

universe w v u

open CategoryTheory Limits Pretriangulated Opposite

open scoped CategoryTheory.Pretriangulated.Opposite

namespace CategoryTheory.Triangulated.CompactLocalizing

variable {C : Type u} [Category.{v} C] [HasShift C ℤ] [HasZeroObject C] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  (Q : ObjectProperty C) [Q.IsTriangulated] [Q.IsClosedUnderIsomorphisms]

omit [Q.IsClosedUnderIsomorphisms] in
/-- A coproduct of morphisms whose cones satisfy a triangulated property closed under such
coproducts has its cone in this property. -/
theorem trW_sigmaMap {J : Type w} [HasColimitsOfShape (Discrete J) C]
    [Q.IsClosedUnderColimitsOfShape (Discrete J)]
    {X Y : J → C} (f : ∀ j, X j ⟶ Y j) (hf : ∀ j, Q.trW (f j)) :
    Q.trW (Limits.Sigma.map f) := by
  have : Q.IsClosedUnderColimitsOfShape (Discrete J)ᵒᵖ :=
    Q.isClosedUnderColimitsOfShape_iff_of_equivalence (Discrete.opposite J).symm |>.1 inferInstance
  have : HasLimitsOfShape (Discrete J) Cᵒᵖ := hasProductsOfShape_opposite J
  have hop : ∀ j, Q.op.trW (f j).op := fun j => (Q.trW_op_iff).2 (hf j)
  have hpi : Q.op.trW (Limits.Pi.map fun j => (f j).op) := by
    choose Z a b hT hZ using fun j => hop j
    exact ObjectProperty.trW.mk _ (productTriangle_distinguished _ hT) (Q.op.prop_pi _ hZ)
  have hmap : (Limits.Sigma.map f).op ≫ (opCoproductIsoProduct X).hom =
      (opCoproductIsoProduct Y).hom ≫ Limits.Pi.map fun j => (f j).op := by
    ext j
    simp [← op_comp]
  have hs : Q.op.trW (Limits.Sigma.map f).op :=
    (Q.op.trW.arrow_mk_iso_iff (Arrow.isoMk (opCoproductIsoProduct Y)
      (opCoproductIsoProduct X) hmap.symm)).2 hpi
  exact Q.trW_of_op hs

variable [HasCoproducts.{w} C]

section Finite

variable {J : Type w} (Y : J → C)

open scoped Classical in
/-- The projection from a coproduct to a summand, killing the other summands. -/
noncomputable def proj (j : J) : ∐ Y ⟶ Y j := Sigma.π Y j

omit Q in
omit [HasShift C ℤ] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
/-- The projection to a summand on that summand. -/
lemma ι_proj_self (j : J) : Sigma.ι Y j ≫ proj Y j = 𝟙 (Y j) := by
  classical
  rw [proj]
  convert Sigma.ι_π_eq_id (f := Y) j

omit Q in
omit [HasShift C ℤ] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
/-- The projection to a summand on another summand. -/
lemma ι_proj_of_ne {i j : J} (h : i ≠ j) : Sigma.ι Y i ≫ proj Y j = 0 := by
  classical
  rw [proj]
  convert Sigma.ι_π_of_ne (f := Y) h

end Finite

variable (C) in
/-- The compact objects: each map to a small coproduct is a finite sum of its components. -/
def finitelySupported : ObjectProperty C := fun X =>
  ∀ ⦃J : Type w⦄ (Y : J → C) (f : X ⟶ ∐ Y),
    ∃ s : Finset J, f = ∑ j ∈ s, (f ≫ proj Y j) ≫ Sigma.ι Y j

section Telescope

variable (W : ℕ → C) (t : ∀ n, W n ⟶ W (n + 1))

/-- One minus the shift on the coproduct of a sequence. -/
noncomputable def oneSubShift :
    (∐ fun n : ULift.{w} ℕ => W n.down) ⟶ ∐ fun n : ULift.{w} ℕ => W n.down :=
  Sigma.desc fun n => Sigma.ι (fun n : ULift.{w} ℕ => W n.down) n -
    t n.down ≫ Sigma.ι (fun n : ULift.{w} ℕ => W n.down) ⟨n.down + 1⟩

omit [HasShift C ℤ] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
/-- One minus the shift on a summand. -/
lemma ι_oneSubShift (k : ℕ) :
    Sigma.ι (fun n : ULift.{w} ℕ => W n.down) ⟨k⟩ ≫ oneSubShift.{w} W t =
      Sigma.ι (fun n : ULift.{w} ℕ => W n.down) ⟨k⟩ -
        t k ≫ Sigma.ι (fun n : ULift.{w} ℕ => W n.down) ⟨k + 1⟩ :=
  Sigma.ι_desc _ _

omit Q in
omit [HasShift C ℤ] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
/-- One minus the shift followed by the first projection. -/
lemma oneSubShift_proj_zero :
    oneSubShift.{w} W t ≫ proj (fun n : ULift.{w} ℕ => W n.down) ⟨0⟩ =
      proj (fun n : ULift.{w} ℕ => W n.down) ⟨0⟩ := by
  refine Sigma.hom_ext _ _ fun ⟨k⟩ => ?_
  rw [← Category.assoc, ι_oneSubShift, Preadditive.sub_comp, Category.assoc,
    ι_proj_of_ne _ (fun e => k.succ_ne_zero (congrArg ULift.down e)), comp_zero, sub_zero]

omit Q in
omit [HasShift C ℤ] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
/-- One minus the shift followed by a later projection. -/
lemma oneSubShift_proj_succ (j : ℕ) :
    oneSubShift.{w} W t ≫ proj (fun n : ULift.{w} ℕ => W n.down) ⟨j + 1⟩ =
      proj (fun n : ULift.{w} ℕ => W n.down) ⟨j + 1⟩ -
        proj (fun n : ULift.{w} ℕ => W n.down) ⟨j⟩ ≫ t j := by
  refine Sigma.hom_ext _ _ fun ⟨k⟩ => ?_
  rw [← Category.assoc, ι_oneSubShift, Preadditive.sub_comp, Category.assoc,
    Preadditive.comp_sub, ← Category.assoc _ _ (t j)]
  congr 1
  by_cases h : k = j
  · subst h
    rw [ι_proj_self, ι_proj_self, Category.comp_id, Category.id_comp]
  · rw [ι_proj_of_ne _ (fun e => h (Nat.succ_injective (congrArg ULift.down e))),
      ι_proj_of_ne _ (fun e => h (congrArg ULift.down e)), comp_zero, zero_comp]

omit Q in
omit [HasShift C ℤ] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
/-- One minus the shift is injective on the maps out of a compact object. -/
lemma eq_zero_of_comp_oneSubShift {X : C} (hX : finitelySupported.{w} C X)
    (g : X ⟶ ∐ fun k : ULift.{w} ℕ => W k.down) (hg : g ≫ oneSubShift.{w} W t = 0) : g = 0 := by
  have hk : ∀ k, g ≫ proj (fun n : ULift.{w} ℕ => W n.down) ⟨k⟩ = 0 := by
    intro k
    induction k with
    | zero =>
      rw [← oneSubShift_proj_zero W t, ← Category.assoc, hg, zero_comp]
    | succ k ih =>
      have h : g ≫ (oneSubShift.{w} W t ≫ proj (fun n : ULift.{w} ℕ => W n.down) ⟨k + 1⟩) = 0 := by
        rw [← Category.assoc, hg, zero_comp]
      rwa [oneSubShift_proj_succ, Preadditive.comp_sub, ← Category.assoc, ih, zero_comp,
        sub_zero] at h
  obtain ⟨a, ha⟩ := hX (fun n : ULift.{w} ℕ => W n.down) g
  rw [ha]
  exact Finset.sum_eq_zero fun ⟨k⟩ _ => by rw [hk, zero_comp]

variable {ι : Type*} (G : ι → C)

omit Q in
/-- If every step of a sequence kills all maps from the shifts of a detecting family of compact
objects, then one minus the shift is invertible on the coproduct of the sequence. -/
theorem isIso_oneSubShift (hc : ∀ (i : ι) (n : ℤ), finitelySupported.{w} C ((G i)⟦n⟧))
    (hgen : ∀ X : C, (∀ (i : ι) (n : ℤ) (f : (G i)⟦n⟧ ⟶ X), f = 0) → IsZero X)
    (ht : ∀ (i : ι) (n : ℤ) (k : ℕ) (f : (G i)⟦n⟧ ⟶ W k), f ≫ t k = 0) :
    IsIso (oneSubShift.{w} W t) := by
  let T : ULift.{w} ℕ → C := fun k => W k.down
  obtain ⟨Z, φ, δ, hT⟩ := distinguished_cocone_triangle (oneSubShift.{w} W t)
  refine (Triangle.isZero₃_iff_isIso₁ _ hT).1 (hgen Z fun i n f => ?_)
  have hφ : ∀ k : ℕ, Sigma.ι T ⟨k⟩ ≫ φ = t k ≫ Sigma.ι T ⟨k + 1⟩ ≫ φ := fun k => by
    have h0 : oneSubShift.{w} W t ≫ φ = 0 := comp_distTriang_mor_zero₁₂ _ hT
    have h2 : (Sigma.ι T ⟨k⟩ - t k ≫ Sigma.ι T ⟨k + 1⟩) ≫ φ = 0 := by
      rw [← ι_oneSubShift, Category.assoc, h0, comp_zero]
    rw [Preadditive.sub_comp, Category.assoc] at h2
    exact sub_eq_zero.1 h2
  have hfδ : f ≫ δ = 0 := by
    let a := (shiftEquiv C (1 : ℤ)).symm.toAdjunction
    have hzero : ∀ A B : C, (a.homEquiv A B).symm 0 = 0 := fun A B => by
      rw [Adjunction.homEquiv_counit, Functor.map_zero, zero_comp]
    have h1 : δ ≫ (oneSubShift.{w} W t)⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hT
    let e : (G i)⟦n + (-1)⟧ ≅ ((G i)⟦n⟧)⟦(-1 : ℤ)⟧ := (shiftFunctorAdd C n (-1)).app _
    apply (a.homEquiv _ (∐ T)).symm.injective
    refine Eq.trans ?_ (hzero _ _).symm
    refine (cancel_epi e.hom).1 (Eq.trans ?_ comp_zero.symm)
    refine eq_zero_of_comp_oneSubShift W t (hc i (n + (-1))) _ ?_
    refine (Category.assoc _ _ _).trans ((congrArg (e.hom ≫ ·) ?_).trans comp_zero)
    refine (a.homEquiv_naturality_right_symm (f ≫ δ) _).symm.trans ?_
    refine (congrArg (a.homEquiv _ (∐ T)).symm ?_).trans (hzero _ _)
    exact (Category.assoc f δ _).trans ((congrArg (f ≫ ·) h1).trans comp_zero)
  obtain ⟨g, hg⟩ : ∃ g : (G i)⟦n⟧ ⟶ ∐ T, f = g ≫ φ := Triangle.coyoneda_exact₃ _ hT f hfδ
  obtain ⟨a, ha⟩ := hc i n T g
  rw [hg, ha, Preadditive.sum_comp]
  refine Finset.sum_eq_zero fun ⟨k⟩ _ => ?_
  rw [Category.assoc]
  refine (congrArg (_ ≫ ·) (hφ k)).trans ?_
  rw [← Category.assoc, ht i n k, zero_comp]

end Telescope

omit Q in
/-- For a constant sequence with identity steps the object is the cone of one minus the shift. -/
theorem exists_triangle_oneSubShift_const (X : C) :
    ∃ δ : X ⟶ (∐ fun _ : ULift.{w} ℕ => X)⟦(1 : ℤ)⟧,
      Triangle.mk (oneSubShift.{w} (fun _ => X) fun _ => 𝟙 X)
        (Sigma.desc fun _ => 𝟙 X) δ ∈ distTriang C := by
  let T : ULift.{w} ℕ → C := fun _ => X
  let d : ∐ T ⟶ ∐ T := oneSubShift.{w} (fun _ => X) fun _ => 𝟙 X
  let p : ∐ T ⟶ X := Sigma.desc fun _ => 𝟙 X
  have hd : ∀ k, Sigma.ι T ⟨k⟩ ≫ d = Sigma.ι T ⟨k⟩ - Sigma.ι T ⟨k + 1⟩ := fun k =>
    (Sigma.ι_desc _ _).trans (congrArg (_ - ·) (Category.id_comp _))
  have hp : ∀ k, Sigma.ι T k ≫ p = 𝟙 X := fun k => Sigma.ι_desc _ _
  have hdp : d ≫ p = 0 := Sigma.hom_ext _ _ fun ⟨k⟩ => by
    rw [← Category.assoc, hd, Preadditive.sub_comp, hp, hp, sub_self, comp_zero]
  let r : ∐ T ⟶ ∐ T := Sigma.desc fun k => -∑ j ∈ Finset.range k.down, Sigma.ι T ⟨j⟩
  have hr : ∀ k, Sigma.ι T ⟨k⟩ ≫ r = -∑ j ∈ Finset.range k, Sigma.ι T ⟨j⟩ :=
    fun k => Sigma.ι_desc _ _
  have hdr : d ≫ r = 𝟙 _ := Sigma.hom_ext _ _ fun ⟨k⟩ => by
    rw [← Category.assoc, hd, Preadditive.sub_comp, hr, hr, Finset.sum_range_succ]
    simp [T]
  have hrd : r ≫ d = 𝟙 _ - p ≫ Sigma.ι T ⟨0⟩ := Sigma.hom_ext _ _ fun ⟨k⟩ => by
    rw [← Category.assoc, hr, Preadditive.comp_sub, ← Category.assoc, hp, Category.id_comp,
      Category.comp_id, Preadditive.neg_comp, Preadditive.sum_comp]
    simp only [hd]
    let F : ℕ → (X ⟶ ∐ T) := fun j => Sigma.ι T ⟨j⟩
    refine Eq.trans (congrArg Neg.neg (Finset.sum_range_sub' F k)) ?_
    simp only [F]
    abel
  obtain ⟨Z, φ, δ, hT⟩ := distinguished_cocone_triangle d
  obtain ⟨q, hq⟩ : ∃ q : Z ⟶ X, p = φ ≫ q := Triangle.yoneda_exact₂ _ hT p hdp
  have h1 : Sigma.ι T ⟨0⟩ ≫ φ ≫ q = 𝟙 X := by rw [← hq, hp]
  have hδ : δ = 0 := by
    have h : δ ≫ d⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hT
    have : δ ≫ d⟦(1 : ℤ)⟧' ≫ r⟦(1 : ℤ)⟧' = 0 := by rw [← Category.assoc, h, zero_comp]
    rwa [← Functor.map_comp, hdr, CategoryTheory.Functor.map_id, Category.comp_id] at this
  have : Epi φ := (Triangle.epi₂ _ hT) hδ
  have hpφ : p ≫ Sigma.ι T ⟨0⟩ ≫ φ = φ := by
    have h : d ≫ φ = 0 := comp_distTriang_mor_zero₁₂ _ hT
    have : (r ≫ d) ≫ φ = 0 := by rw [Category.assoc, h, comp_zero]
    rw [hrd, Preadditive.sub_comp, Category.id_comp, sub_eq_zero, Category.assoc] at this
    exact this.symm
  have h2 : q ≫ Sigma.ι T ⟨0⟩ ≫ φ = 𝟙 Z := by
    rw [← cancel_epi φ, Category.comp_id, ← Category.assoc, ← hq, hpφ]
  let e : Z ≅ X :=
    { hom := q
      inv := Sigma.ι T ⟨0⟩ ≫ φ
      hom_inv_id := h2
      inv_hom_id := (Category.assoc _ _ _).trans h1 }
  exact ⟨e.inv ≫ δ, isomorphic_distinguished _ hT _
    (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) e.symm
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      (hpφ.trans (Category.id_comp _).symm)
      (((congrArg (_ ≫ ·) ((shiftFunctor C (1 : ℤ)).map_id _)).trans (Category.comp_id _)).trans
        rfl))⟩

variable [IsTriangulated C]

omit [Q.IsClosedUnderIsomorphisms] [HasCoproducts.{w} C] in
/-- If a composite and its second factor have cones in a triangulated property, so does the
first factor. -/
theorem trW_of_postcomp [Q.IsClosedUnderIsomorphisms] {A B B' : C} (f : A ⟶ B) (g : B ⟶ B')
    (hg : Q.trW g) (hfg : Q.trW (f ≫ g)) : Q.trW f := by
  obtain ⟨Z₂₃, a₂, b₂, h₂₃, hZ₂₃⟩ := hg
  obtain ⟨Z₁₃, a₃, b₃, h₁₃, hZ₁₃⟩ := hfg
  obtain ⟨Z₁₂, a₁, b₁, h₁₂⟩ := distinguished_cocone_triangle f
  have H := Triangulated.someOctahedron rfl h₁₂ h₂₃ h₁₃
  exact ⟨Z₁₂, a₁, b₁, h₁₂, Q.ext_of_isTriangulatedClosed₁ _ H.mem hZ₁₃ hZ₂₃⟩

/-- Compact objects which detect zero objects, and from whose shifts the maps to each object form
small sets, lie in no proper triangulated property closed under coproducts. -/
theorem prop_of_compact_generators_of_small {ι : Type w} (G : ι → C)
    [∀ (i : ι) (n : ℤ) (Y : C), Small.{w} ((G i)⟦n⟧ ⟶ Y)]
    [∀ J : Type w, Q.IsClosedUnderColimitsOfShape (Discrete J)]
    (hc : ∀ (i : ι) (n : ℤ), finitelySupported.{w} C ((G i)⟦n⟧)) (hG : ∀ i, Q (G i))
    (hgen : ∀ X : C, (∀ (i : ι) (n : ℤ) (f : (G i)⟦n⟧ ⟶ X), f = 0) → IsZero X) (X : C) :
    Q X := by
  have hkill : ∀ Y : C, ∃ (Y' : C) (p : Y ⟶ Y'), Q.trW p ∧
      ∀ (i : ι) (n : ℤ) (f : (G i)⟦n⟧ ⟶ Y), f ≫ p = 0 := by
    intro Y
    let I := Σ i : ι, Σ n : ULift.{w} ℤ, Shrink.{w} ((G i)⟦n.down⟧ ⟶ Y)
    let q : (∐ fun a : I => (G a.1)⟦a.2.1.down⟧) ⟶ Y :=
      Sigma.desc fun a => (equivShrink _).symm a.2.2
    obtain ⟨Y', p, δ, hT⟩ := distinguished_cocone_triangle q
    refine ⟨Y', p, ObjectProperty.trW.mk' _ hT
      (Q.prop_colimit _ fun a => Q.le_shift _ _ (hG a.as.1)), fun i n f => ?_⟩
    have h0 : q ≫ p = 0 := comp_distTriang_mor_zero₁₂ _ hT
    have hf : Sigma.ι (fun a : I => (G a.1)⟦a.2.1.down⟧) ⟨i, ⟨n⟩, equivShrink _ f⟩ ≫ q = f :=
      (Sigma.ι_desc _ _).trans ((equivShrink _).symm_apply_apply f)
    rw [← hf, Category.assoc, h0, comp_zero]
  choose next p hp hp0 using hkill
  let W : ℕ → C := fun n => Nat.rec X (fun _ Y => next Y) n
  let t : ∀ n, W n ⟶ W (n + 1) := fun n => p (W n)
  let a : ∀ n, X ⟶ W n := fun n =>
    Nat.rec (motive := fun n => X ⟶ W n) (𝟙 X) (fun k g => g ≫ t k) n
  have ha : ∀ n, Q.trW (a n) := by
    intro n
    induction n with
    | zero => exact MorphismProperty.id_mem _ _
    | succ n ih => exact MorphismProperty.comp_mem _ _ _ ih (hp (W n))
  let u : (∐ fun _ : ULift.{w} ℕ => X) ⟶ ∐ fun n : ULift.{w} ℕ => W n.down :=
    Limits.Sigma.map fun n => a n.down
  have hu : Q.trW u := trW_sigmaMap Q _ fun n => ha n.down
  have hcomm : (oneSubShift.{w} (fun _ => X) fun _ => 𝟙 X) ≫ u = u ≫ oneSubShift.{w} W t := by
    refine Sigma.hom_ext _ _ fun ⟨n⟩ => ?_
    simp only [u, oneSubShift, Sigma.ι_desc_assoc, Preadditive.sub_comp, Category.id_comp,
      Sigma.ι_map, Sigma.ι_map_assoc, Sigma.ι_desc, Preadditive.comp_sub]
    rw [← Category.assoc]
  have := isIso_oneSubShift W t G hc hgen fun i n k f => hp0 (W k) i n f
  have hd : Q.trW (oneSubShift.{w} (fun _ => X) fun _ => 𝟙 X) := by
    refine trW_of_postcomp Q _ u hu ?_
    rw [hcomm]
    exact MorphismProperty.RespectsIso.postcomp Q.trW (oneSubShift.{w} W t) u hu
  obtain ⟨δ, hT⟩ := exists_triangle_oneSubShift_const.{w} X
  exact (Q.trW_iff_of_distinguished _ hT).1 hd

/-- Compact objects which detect zero objects lie in no proper triangulated property closed
under coproducts. -/
theorem prop_of_compact_generators [LocallySmall.{w} C] {ι : Type w} (G : ι → C)
    [∀ J : Type w, Q.IsClosedUnderColimitsOfShape (Discrete J)]
    (hc : ∀ (i : ι) (n : ℤ), finitelySupported.{w} C ((G i)⟦n⟧)) (hG : ∀ i, Q (G i))
    (hgen : ∀ X : C, (∀ (i : ι) (n : ℤ) (f : (G i)⟦n⟧ ⟶ X), f = 0) → IsZero X) (X : C) :
    Q X :=
  prop_of_compact_generators_of_small Q G hc hG hgen X

end CategoryTheory.Triangulated.CompactLocalizing
