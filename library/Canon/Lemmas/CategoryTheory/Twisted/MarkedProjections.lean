/-
Marked categories from projections of the complexes of morphisms.
-/
import Canon.Lemmas.CategoryTheory.Twisted.MarkedFamilies
import Canon.Lemmas.CategoryTheory.Twisted.MarkedRetraction
import Canon.Lemmas.CategoryTheory.Twisted.MorphismProjections

/-!
# Marked categories from projections

Projections `P i` of the complexes of morphisms of a category give classes of morphisms, those that
`P i` takes to boundaries. The reduction of the category has as morphisms the common values of the
projections.

## Main definitions

* `CategoryTheory.MarkedCategory.ofProjections`
* `CategoryTheory.MarkedCategory.IsReduction`

## Main results

* `CategoryTheory.MarkedCategory.IsReduction.quasiIsomorphicOver`
-/

universe u

noncomputable section

namespace CategoryTheory

open ChainDGCategory ChainFactorization DerivedExtension DGSymmetricMonoidalCategory
  FurtherNotions.OpenCategory StatementNotions.OpenModuli

variable {K : Type u} [Field K] {S : Type u} {o : S} {I : Type u} {C : Type u} [Category.{u} C]
  [Preadditive C] [Linear K C] [ChainDGCategory K C] [DGSymmetricMonoidalCategory K C]

namespace MorphismProjection

theorem app_mem_range (P : MorphismProjection K C) {X Y : C} {f : X ⟶ Y}
    (hf : f ∈ LinearMap.range (d X Y)) : P.app X Y f ∈ LinearMap.range (d X Y) := by
  obtain ⟨k, rfl⟩ := hf
  exact ⟨P.app X Y k, P.d_app k⟩

/-- The morphisms that the projection takes to boundaries. -/
def negligible (P : MorphismProjection K C) : MorphismProperty C := fun X Y f =>
  P.app X Y f ∈ LinearMap.range (d X Y)

theorem isHomological_negligible (P : MorphismProjection K C) : IsHomological K P.negligible where
  add_d {X Y f} h hf := by
    show P.app X Y (f + _) ∈ _
    rw [map_add]
    exact add_mem hf (P.app_mem_range ⟨h, rfl⟩)
  homCongr {X X' Y Y' f a b} ha hb hf := by
    obtain ⟨k, hk⟩ := hf
    have h {X Y : C} {f : X ⟶ Y} (hf : closedDegZero C f) : closedDegZero C (P.app X Y f) :=
      ⟨P.app_mem hf.1, by rw [P.d_app, hf.2, map_zero]⟩
    refine ⟨P.app _ _ a.inv ≫ k ≫ P.app _ _ b.hom, ?_⟩
    rw [d_comp_of_left (h (closedDegZero_iso_inv _ ha)), d_comp_of_right _ (h hb), hk,
      Iso.homCongr_apply, P.app_comp, P.app_comp]

end MorphismProjection

namespace MarkedCategory

/-- The marked category with the morphisms that the projection `P i` takes to boundaries, between
the objects with indices in `T i`. -/
abbrev ofProjections (x : S → C) (hx : IsSelfUnit (R := K) (x o)) (T : I → Set S)
    (P : I → MorphismProjection K C) : MarkedCategory K o I :=
  ofClasses x hx T fun i => (P i).isHomological_negligible

variable {x : S → C} {T : I → Set S} {P : I → MorphismProjection K C}

/-- Closed morphisms from `V` to `W` are boundaries if their compositions with values of `P i` at
closed morphisms from and to the objects with indices in `T i` are, for one `i`. -/
def Detects (x : S → C) (T : I → Set S) (P : I → MorphismProjection K C) (V W : C) : Prop :=
  ∀ i (f : V ⟶ W), d V W f = 0 → (∀ s ∈ T i, ∀ t ∈ T i, ∀ (a : x s ⟶ V) (b : W ⟶ x t),
    d _ _ a = 0 → d _ _ b = 0 → (P i).app _ _ a = a → (P i).app _ _ b = b →
      a ≫ f ≫ b ∈ LinearMap.range (d (x s) (x t))) → f ∈ LinearMap.range (d V W)

variable {P₀ : MorphismProjection K C} {A : Type u} [Category.{u} A] [Preadditive A] [Linear K A]
  [ChainDGCategory K A] [DGSymmetricMonoidalCategory K A] {F : DGSymmetricMonoidalFunctor K A C}

/-- The functor `F` identifies `A` with the values of the projection `P₀`, which is a composition of
two of the projections `P i`, and closed morphisms between its objects are detected by the objects
`x s`. -/
structure IsReduction (F : DGSymmetricMonoidalFunctor K A C) (x : S → C) (T : I → Set S)
    (P : I → MorphismProjection K C) (P₀ : MorphismProjection K C) : Prop where
  isImage : P₀.IsImage F
  exists_comp : ∃ i j, i ≠ j ∧
    ∀ {V W : C} (f : V ⟶ W), (P j).app V W ((P i).app V W f) = P₀.app _ _ f
  app_app : ∀ i {V W : C} (f : V ⟶ W), P₀.app V W ((P i).app V W f) = P₀.app _ _ f
  detects : ∀ a b, Detects x T P (F.obj a) (F.obj b)

variable [Fintype I] {hx : IsSelfUnit (R := K) (x o)}

/-- The ideal between the objects `F a` consists of the morphisms that `P₀` takes to boundaries. -/
theorem IsReduction.mem_ideal_iff (h : IsReduction F x T P P₀) {a b : A} {f : F.obj a ⟶ F.obj b}
    (hf : d _ _ f = 0) : f ∈ (ofProjections x hx T P).ideal (F.obj a) (F.obj b) ↔
      P₀.app _ _ f ∈ LinearMap.range (d (F.obj a) (F.obj b)) := by
  obtain ⟨i, j, hij, hP⟩ := h.exists_comp
  constructor
  · rintro ⟨g, hg, hfg⟩
    have key (i : I) : (P i).app _ _ (g i) ∈ LinearMap.range (d (F.obj a) (F.obj b)) := by
      refine h.detects a b i _ (by rw [(P i).d_app, (hg i).1, map_zero])
        fun s hs t ht a b ha hb ha' hb' => ?_
      have : (P i).app _ _ (a ≫ g i ≫ b) ∈ LinearMap.range (d _ _) := (hg i).2 s t a b ha hb hs ht
      rwa [(P i).app_comp, (P i).app_comp, ha', hb'] at this
    have h₁ : P₀.app _ _ (∑ i, g i) ∈ LinearMap.range (d (F.obj a) (F.obj b)) := by
      rw [map_sum]
      exact sum_mem fun i _ => h.app_app i (g i) ▸ P₀.app_mem_range (key i)
    have h₂ := add_mem (P₀.app_mem_range hfg) h₁
    rwa [map_sub, sub_add_cancel] at h₂
  · intro hf'
    classical
    let g : I → (F.obj a ⟶ F.obj b) := Pi.single i (f - (P i).app _ _ f) +
      Pi.single j ((P i).app _ _ f - P₀.app _ _ f)
    have hg (k : I) : d _ _ (g k) = 0 ∧ (P k).app _ _ (g k) = 0 := by
      have h₁ : (P j).app _ _ (P₀.app _ _ f) = P₀.app _ _ f := by rw [← hP, (P j).app_app]
      obtain rfl | hi := eq_or_ne k i
      · simp [g, hij, hf, (P k).d_app, (P k).app_app]
      obtain rfl | hj := eq_or_ne k j
      · simp [g, hi, hf, hP, h₁, (P i).d_app, P₀.d_app]
      · simp [g, hi, hj]
    refine ⟨g, fun k => ⟨(hg k).1, fun s t a b _ _ _ _ => ?_⟩, ?_⟩
    · show (P k).app _ _ (a ≫ g k ≫ b) ∈ LinearMap.range (d _ _)
      rw [(P k).app_comp, (P k).app_comp, (hg k).2, Limits.zero_comp, Limits.comp_zero]
      exact zero_mem _
    · have : f - ∑ k, g k = P₀.app _ _ f := by simp [g, Finset.sum_add_distrib]
      rw [AreHomologous, this]
      exact hf'

theorem _root_.CategoryTheory.DGSymmetricMonoidalFunctor.map_closed {a b : A} {f : a ⟶ b}
    (hf : d a b f = 0) : d _ _ (F.map f) = 0 := by
  rw [← F.map_d, hf]
  exact map_zero (mapLinear F a b)

theorem IsReduction.isComplement (h : IsReduction F x T P P₀) :
    IsComplement (A := ofProjections x hx T P) F := fun a b => by
  refine ⟨fun f hf hf' => ?_, fun g hg => ⟨h.isImage.lift g, ?_, ?_⟩⟩
  · obtain ⟨k, hk⟩ := (h.mem_ideal_iff (F.map_closed hf)).1 hf'
    exact ⟨h.isImage.lift k, by rw [← h.isImage.lift_d, hk, h.isImage.app_map, h.isImage.lift_map]⟩
  · rw [← h.isImage.lift_d, hg]
    simpa using h.isImage.lift_smul 0 (0 : F.obj a ⟶ F.obj b)
  · refine (h.mem_ideal_iff ?_).2 ?_
    · rw [h.isImage.map_lift, map_sub, hg, P₀.d_app, hg, map_zero, sub_zero]
    · rw [h.isImage.map_lift, map_sub, P₀.app_app, sub_self]
      exact zero_mem _

theorem IsReduction.isQuotient [∀ a b, IsIso (F.μ a b)] (h : IsReduction F x T P P₀) :
    IsQuotient (B := ofProjections x hx T P) h.isImage.retraction := fun a b => by
  let H := h.isImage
  constructor
  · intro (f : F.obj a.val ⟶ F.obj b.val) hf
    refine Iff.trans ⟨?_, ?_⟩ (h.mem_ideal_iff hf).symm
    · rintro ⟨k, hk⟩
      exact ⟨F.map k, (F.map_d k).symm.trans ((congrArg F.map hk).trans (H.map_lift f))⟩
    · rintro ⟨k, hk⟩
      refine ⟨H.lift k, (H.lift_d k).symm.trans ((congrArg H.lift hk).trans ?_)⟩
      rw [← H.map_lift, H.lift_map]
      rfl
  · intro (g : a.val ⟶ b.val) hg
    refine ⟨F.map g, F.map_closed hg, ?_⟩
    show g - H.lift (F.map g) ∈ _
    rw [H.lift_map, sub_self]
    exact zero_mem _

/-- **Removing the kernels of projections.** Let two marked categories given by projections be
joined by quasi-isomorphisms. Then their reductions are quasi-isomorphic, by functors that respect
the corresponding objects, if the objects of the first one are the unions of copies of one object
`a` and a unit `u`. -/
theorem IsReduction.quasiIsomorphicOver [CharZero K] {C' : Type u} [Category.{u} C']
    [Preadditive C'] [Linear K C'] [ChainDGCategory K C'] [DGSymmetricMonoidalCategory K C']
    {x' : S → C'}
    {hx' : IsSelfUnit (R := K) (x' o)} {P' : I → MorphismProjection K C'}
    {P₀' : MorphismProjection K C'} {A' : Type u} [Category.{u} A'] [Preadditive A'] [Linear K A']
    [ChainDGCategory K A'] [DGSymmetricMonoidalCategory K A']
    {F' : DGSymmetricMonoidalFunctor K A' C'} [∀ a b, IsIso (F.μ a b)] [∀ a b, IsIso (F'.μ a b)]
    (h : IsReduction F x T P P₀) (h' : IsReduction F' x' T P' P₀')
    (hj : Joined (ofProjections x hx T P) (ofProjections x' hx' T P')) {u a : A} {c : S}
    (hu : IsSelfUnit (R := K) u) (hFu : ClosedIso (F.obj u) (x o)) (ha : ClosedIso (F.obj a) (x c))
    {n : A' → ℕ} (hn : ∀ s t, n (tensorObj (R := K) s t) = n s + n t)
    (hn' : Function.Bijective fun t => power a (n t) u)
    (hF' : ∀ t, ClosedIso (power (x' c) (n t) (x' o)) (F'.obj t)) :
    QuasiIsomorphicOver (K := K) ⟨⟨A⟩, fun t => power a (n t) u⟩ ⟨⟨A'⟩, id⟩ :=
  have : ∀ s t, IsIso (h'.isImage.retraction.μ s t) := fun _ _ => inferInstanceAs (IsIso (𝟙 _))
  hj.quasiIsomorphicOver_of_isComplement h.isComplement hu hFu ha hn hn' hF' h'.isQuotient
    ⟨fun _ _ e => ObjectFamily.Index.ext e, fun t => ⟨⟨t⟩, rfl⟩⟩

end MarkedCategory

end CategoryTheory
