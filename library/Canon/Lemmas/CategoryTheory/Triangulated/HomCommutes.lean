import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Maps out of an object and filtered cocones

For a functor `Φ : T ⥤ C` and a cocone `c` in `T` over a filtered category, `HomCommutes Φ c x`
says that the maps from `x` to the image of the vertex are the colimit of the maps from `x` to the
images of the values. It is invariant under isomorphisms and adjunctions, and passes to the middle
of a natural distinguished triangle: this is the five lemma for filtered colimits.

## Main results

* `CategoryTheory.Triangulated.HomCommutes.of_triangle₂`: the five lemma, for the middle object.
* `CategoryTheory.Triangulated.HomCommutes.of_triangle₁`: the five lemma, for the first object.
-/

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace CategoryTheory.Triangulated

open Category Limits Pretriangulated

variable {J : Type u₁} [Category.{v₁} J] {T : Type u₂} [Category.{v₂} T] {D : J ⥤ T}
  {C : Type u₃} [Category.{v₃} C] [Preadditive C]

/-- The maps from `x` to the image of the vertex of `c` come from the values, and those that
vanish at the vertex vanish at a later value. -/
def HomCommutes (Φ : T ⥤ C) (c : Cocone D) (x : C) : Prop :=
  (∀ f : x ⟶ Φ.obj c.pt, ∃ (k : J) (g : x ⟶ Φ.obj (D.obj k)), g ≫ Φ.map (c.ι.app k) = f) ∧
    ∀ (k : J) (g : x ⟶ Φ.obj (D.obj k)), g ≫ Φ.map (c.ι.app k) = 0 →
      ∃ (k' : J) (l : k ⟶ k'), g ≫ Φ.map (D.map l) = 0

namespace HomCommutes

variable {Φ Φ' : T ⥤ C} {c : Cocone D} {x x' : C}

/-- Invariance under an isomorphism of the functor. -/
theorem of_natIso (e : Φ ≅ Φ') (h : HomCommutes Φ c x) : HomCommutes Φ' c x := by
  refine ⟨fun f => ?_, fun k g hg => ?_⟩
  · obtain ⟨k, g, hg⟩ := h.1 (f ≫ e.inv.app _)
    refine ⟨k, g ≫ e.hom.app _, ?_⟩
    rw [assoc, ← e.hom.naturality, ← assoc, hg, assoc]
    exact (congrArg (f ≫ ·) (e.inv_hom_id_app c.pt)).trans (comp_id f)
  · obtain ⟨k', l, hl⟩ := h.2 k (g ≫ e.inv.app _) (by
      rw [assoc, ← e.inv.naturality, ← assoc, hg, zero_comp])
    refine ⟨k', l, (cancel_mono (e.inv.app _)).1 ?_⟩
    rw [assoc, e.inv.naturality, ← assoc, hl, zero_comp]

/-- Invariance under an isomorphism of the source. -/
theorem of_iso (e : x ≅ x') (h : HomCommutes Φ c x) : HomCommutes Φ c x' := by
  refine ⟨fun f => ?_, fun k g hg => ?_⟩
  · obtain ⟨k, g, hg⟩ := h.1 (e.hom ≫ f)
    exact ⟨k, e.inv ≫ g, by rw [assoc, hg, e.inv_hom_id_assoc]⟩
  · obtain ⟨k', l, hl⟩ := h.2 k (e.hom ≫ g) (by rw [assoc, hg, comp_zero])
    exact ⟨k', l, (cancel_epi e.hom).1 (by rw [← assoc, hl, comp_zero])⟩

variable {C' : Type u₄} [Category.{v₄} C'] [Preadditive C'] {L : C ⥤ C'} {R : C' ⥤ C}

/-- Maps out of `L x` commute with the cocone if and only if maps out of `x` do after applying
the right adjoint. -/
theorem comp_iff (adj : L ⊣ R) [L.Additive] (Ψ : T ⥤ C') :
    HomCommutes (Ψ ⋙ R) c x ↔ HomCommutes Ψ c (L.obj x) := by
  have := adj.right_adjoint_additive
  constructor <;> intro h <;> refine ⟨fun f => ?_, fun k g hg => ?_⟩
  · obtain ⟨k, g, hg⟩ := h.1 (adj.homEquiv _ _ f)
    refine ⟨k, (adj.homEquiv _ _).symm g, (adj.homEquiv _ _).injective ?_⟩
    rw [adj.homEquiv_naturality_right, Equiv.apply_symm_apply]
    exact hg
  · obtain ⟨k', l, hl⟩ := h.2 k (adj.homEquiv _ _ g) (by
      refine (adj.homEquiv_naturality_right g _).symm.trans ?_
      rw [hg, adj.homEquiv_unit, R.map_zero, comp_zero])
    refine ⟨k', l, (adj.homEquiv _ _).injective ?_⟩
    rw [adj.homEquiv_naturality_right, adj.homEquiv_unit _ _ 0, R.map_zero, comp_zero]
    exact hl
  · obtain ⟨k, g, hg⟩ := h.1 ((adj.homEquiv _ _).symm f)
    refine ⟨k, adj.homEquiv _ _ g, ?_⟩
    refine (adj.homEquiv_naturality_right g _).symm.trans ?_
    exact (congrArg _ hg).trans (Equiv.apply_symm_apply _ f)
  · obtain ⟨k', l, hl⟩ := h.2 k ((adj.homEquiv _ _).symm g) (by
      refine (adj.homEquiv_naturality_right_symm g _).symm.trans ?_
      rw [show g ≫ R.map (Ψ.map (c.ι.app k)) = 0 from hg, adj.homEquiv_counit, L.map_zero,
        zero_comp])
    refine ⟨k', l, (adj.homEquiv _ _).symm.injective ?_⟩
    change (adj.homEquiv _ _).symm (g ≫ R.map (Ψ.map (D.map l))) = _
    rw [adj.homEquiv_naturality_right_symm, hl, adj.homEquiv_counit _ _ 0, L.map_zero, zero_comp]

end HomCommutes

section Triangle

variable [HasShift C ℤ] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [IsFilteredOrEmpty J] {c : Cocone D}
  (Ξ : T ⥤ Triangle C) (hΞ : ∀ M, Ξ.obj M ∈ distTriang C)

include hΞ

/-- The five lemma for filtered cocones, with the four neighbours of the middle object. -/
theorem homCommutes_triangle₂_aux {x : C} (h₁ : HomCommutes (Ξ ⋙ Triangle.π₁) c x)
    (h₁' : HomCommutes ((Ξ ⋙ Triangle.π₁) ⋙ shiftFunctor C (1 : ℤ)) c x)
    (h₃ : HomCommutes (Ξ ⋙ Triangle.π₃) c x)
    (h₃' : HomCommutes ((Ξ ⋙ Triangle.π₃) ⋙ shiftFunctor C (-1 : ℤ)) c x) :
    HomCommutes (Ξ ⋙ Triangle.π₂) c x := by
  let p₁ {M N : T} (φ : M ⟶ N) : (Ξ.obj M).obj₁ ⟶ (Ξ.obj N).obj₁ := (Ξ.map φ).hom₁
  let p₂ {M N : T} (φ : M ⟶ N) : (Ξ.obj M).obj₂ ⟶ (Ξ.obj N).obj₂ := (Ξ.map φ).hom₂
  let p₃ {M N : T} (φ : M ⟶ N) : (Ξ.obj M).obj₃ ⟶ (Ξ.obj N).obj₃ := (Ξ.map φ).hom₃
  have hcomp₂ : ∀ {M N P : T} (φ : M ⟶ N) (ψ : N ⟶ P), p₂ φ ≫ p₂ ψ = p₂ (φ ≫ ψ) :=
    fun φ ψ => ((Ξ ⋙ Triangle.π₂).map_comp φ ψ).symm
  have hcomp₁ : ∀ {M N P : T} (φ : M ⟶ N) (ψ : N ⟶ P), p₁ φ ≫ p₁ ψ = p₁ (φ ≫ ψ) :=
    fun φ ψ => ((Ξ ⋙ Triangle.π₁).map_comp φ ψ).symm
  let ι (k : J) : D.obj k ⟶ c.pt := c.ι.app k
  have hι : ∀ {k k' : J} (l : k ⟶ k'), D.map l ≫ ι k' = ι k := c.w
  have hw₁ : ∀ {k k' : J} (l : k ⟶ k'),
      p₁ (D.map l) ≫ p₁ (ι k') = p₁ (ι k) := fun l => by rw [hcomp₁, hι]
  have hw₂ : ∀ {k k' : J} (l : k ⟶ k'),
      p₂ (D.map l) ≫ p₂ (ι k') = p₂ (ι k) := fun l => by rw [hcomp₂, hι]
  have n₁ : ∀ {M N : T} (φ : M ⟶ N), (Ξ.obj M).mor₁ ≫ p₂ φ = p₁ φ ≫ (Ξ.obj N).mor₁ :=
    fun φ => (Ξ.map φ).comm₁
  have n₂ : ∀ {M N : T} (φ : M ⟶ N), (Ξ.obj M).mor₂ ≫ p₃ φ = p₂ φ ≫ (Ξ.obj N).mor₂ :=
    fun φ => (Ξ.map φ).comm₂
  have n₃ : ∀ {M N : T} (φ : M ⟶ N), (Ξ.obj M).mor₃ ≫ (p₁ φ)⟦1⟧' = p₃ φ ≫ (Ξ.obj N).mor₃ :=
    fun φ => (Ξ.map φ).comm₃
  have s₁ : ∀ e : x ⟶ (Ξ.obj c.pt).obj₁, ∃ (k : J) (g : x ⟶ (Ξ.obj (D.obj k)).obj₁),
      g ≫ p₁ (ι k) = e := h₁.1
  have i₁ : ∀ (k : J) (g : x ⟶ (Ξ.obj (D.obj k)).obj₁), g ≫ p₁ (ι k) = 0 →
      ∃ (k' : J) (l : k ⟶ k'), g ≫ p₁ (D.map l) = 0 := h₁.2
  have i₁' : ∀ (k : J) (g : x ⟶ (Ξ.obj (D.obj k)).obj₁⟦(1 : ℤ)⟧),
      g ≫ (p₁ (ι k))⟦(1 : ℤ)⟧' = 0 →
      ∃ (k' : J) (l : k ⟶ k'), g ≫ (p₁ (D.map l))⟦(1 : ℤ)⟧' = 0 := h₁'.2
  have s₃ : ∀ e : x ⟶ (Ξ.obj c.pt).obj₃, ∃ (k : J) (g : x ⟶ (Ξ.obj (D.obj k)).obj₃),
      g ≫ p₃ (ι k) = e := h₃.1
  have i₃ : ∀ (k : J) (g : x ⟶ (Ξ.obj (D.obj k)).obj₃), g ≫ p₃ (ι k) = 0 →
      ∃ (k' : J) (l : k ⟶ k'), g ≫ p₃ (D.map l) = 0 := h₃.2
  have s₃' : ∀ e : x ⟶ (Ξ.obj c.pt).obj₃⟦(-1 : ℤ)⟧,
      ∃ (k : J) (g : x ⟶ (Ξ.obj (D.obj k)).obj₃⟦(-1 : ℤ)⟧),
        g ≫ (p₃ (ι k))⟦(-1 : ℤ)⟧' = e := h₃'.1
  refine ⟨fun (f : x ⟶ (Ξ.obj c.pt).obj₂) => ?_,
    fun k (g : x ⟶ (Ξ.obj (D.obj k)).obj₂) hg => ?_⟩
  · obtain ⟨k, g₃, hg₃⟩ := s₃ (f ≫ (Ξ.obj c.pt).mor₂)
    obtain ⟨k', l, hl⟩ := i₁' k (g₃ ≫ (Ξ.obj (D.obj k)).mor₃) (by
      rw [assoc, n₃, ← assoc, hg₃, assoc,
        comp_distTriang_mor_zero₂₃ _ (hΞ _), comp_zero])
    obtain ⟨g₂, hg₂⟩ := Triangle.coyoneda_exact₃ _ (hΞ (D.obj k')) (g₃ ≫ p₃ (D.map l)) (by
      rw [assoc, ← n₃, ← assoc]; exact hl)
    obtain ⟨e, he⟩ := Triangle.coyoneda_exact₂ _ (hΞ c.pt)
      (f - g₂ ≫ p₂ (ι k')) (by
        rw [Preadditive.sub_comp, assoc, ← n₂, ← assoc, ← hg₂, assoc, sub_eq_zero]
        refine hg₃.symm.trans (congrArg (g₃ ≫ ·) ?_)
        exact ((congrArg p₃ (hι l)).symm.trans ((Ξ ⋙ Triangle.π₃).map_comp _ _)))
    obtain ⟨k'', g₁, hg₁⟩ := s₁ e
    refine ⟨IsFiltered.max k' k'', g₂ ≫ p₂ (D.map (IsFiltered.leftToMax k' k'')) +
      g₁ ≫ p₁ (D.map (IsFiltered.rightToMax k' k'')) ≫ (Ξ.obj _).mor₁, ?_⟩
    change (_ + _) ≫ p₂ _ = f
    rw [Preadditive.add_comp, assoc, assoc, assoc, hw₂, n₁, ← assoc (p₁ _) (p₁ _), hw₁,
      ← assoc g₁, hg₁, ← he, add_sub_cancel]
  · replace hg : g ≫ p₂ (ι k) = 0 := hg
    obtain ⟨k₁, l₁, hl₁⟩ := i₃ k (g ≫ (Ξ.obj (D.obj k)).mor₂) (by
      rw [assoc, n₂, ← assoc, hg, zero_comp])
    obtain ⟨a, ha⟩ := Triangle.coyoneda_exact₂ _ (hΞ (D.obj k₁))
      (g ≫ p₂ (D.map l₁)) (by
      rw [assoc, ← n₂, ← assoc]; exact hl₁)
    obtain ⟨e, he⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ (hΞ c.pt))
      (a ≫ p₁ (ι k₁)) (by
        change (a ≫ p₁ _) ≫ (Ξ.obj c.pt).mor₁ = 0
        rw [assoc, ← n₁, ← assoc, ← ha, assoc, hw₂, hg])
    obtain ⟨k₂, b, hb⟩ := s₃' e
    let d {M : T} : (Ξ.obj M).obj₃⟦(-1 : ℤ)⟧ ⟶ (Ξ.obj M).obj₁ := (Ξ.obj M).invRotate.mor₁
    have nd : ∀ {M N : T} (φ : M ⟶ N), d ≫ p₁ φ = (p₃ φ)⟦(-1 : ℤ)⟧' ≫ d :=
      fun φ => ((invRotate C).map (Ξ.map φ)).comm₁
    have hd : ∀ M, (d (M := M)) ≫ (Ξ.obj M).mor₁ = 0 := fun M =>
      comp_distTriang_mor_zero₁₂ _ (inv_rot_of_distTriang _ (hΞ M))
    let m := IsFiltered.max k₁ k₂
    obtain ⟨k₃, l₃, hl₃⟩ := i₁ m (a ≫ p₁ (D.map (IsFiltered.leftToMax k₁ k₂)) -
      b ≫ d ≫ p₁ (D.map (IsFiltered.rightToMax k₁ k₂))) (by
        rw [Preadditive.sub_comp, assoc, assoc, assoc, hw₁, hw₁, nd, ← assoc b,
          hb, sub_eq_zero]
        exact he)
    refine ⟨k₃, l₁ ≫ IsFiltered.leftToMax k₁ k₂ ≫ l₃, ?_⟩
    change g ≫ p₂ (D.map _) = 0
    rw [D.map_comp, ← hcomp₂, ← assoc, ha, assoc, n₁, D.map_comp, ← hcomp₁]
    rw [Preadditive.sub_comp, sub_eq_zero] at hl₃
    calc a ≫ (p₁ (D.map (IsFiltered.leftToMax k₁ k₂)) ≫ p₁ (D.map l₃)) ≫ (Ξ.obj _).mor₁
        = ((b ≫ d ≫ p₁ (D.map (IsFiltered.rightToMax k₁ k₂))) ≫ p₁ (D.map l₃)) ≫
            (Ξ.obj _).mor₁ := by rw [← hl₃]; simp only [assoc]
      _ = 0 := by
        rw [assoc, assoc, assoc, ← assoc (p₁ _) (p₁ _), hcomp₁, ← n₁, ← assoc d, hd, zero_comp,
          comp_zero]

omit [HasZeroObject C] [Pretriangulated C] [IsFilteredOrEmpty J] hΞ in
/-- Maps out of `x` into a shifted functor are maps out of the shift of `x`. -/
theorem HomCommutes.comp_shift {Φ : T ⥤ C} {x : C} {n m : ℤ} (h : n + m = 0)
    (hx : HomCommutes Φ c (x⟦n⟧)) : HomCommutes (Φ ⋙ shiftFunctor C m) c x :=
  (HomCommutes.comp_iff (L := shiftFunctor C n) (R := shiftFunctor C m)
    (shiftEquiv' C n m h).toAdjunction Φ).2 hx

/-- Maps out of the shifts of `x` commute with the middle object of a natural triangle if they do
with the outer ones. -/
theorem HomCommutes.of_triangle₂ {x : C}
    (h₁ : ∀ n : ℤ, HomCommutes (Ξ ⋙ Triangle.π₁) c (x⟦n⟧))
    (h₃ : ∀ n : ℤ, HomCommutes (Ξ ⋙ Triangle.π₃) c (x⟦n⟧)) (n : ℤ) :
    HomCommutes (Ξ ⋙ Triangle.π₂) c (x⟦n⟧) :=
  homCommutes_triangle₂_aux Ξ hΞ (h₁ n)
    (HomCommutes.comp_shift (n := -1) (by omega)
      (HomCommutes.of_iso ((shiftFunctorAdd C n (-1)).app x) (h₁ _)))
    (h₃ n)
    (HomCommutes.comp_shift (n := 1) (by omega)
      (HomCommutes.of_iso ((shiftFunctorAdd C n 1).app x) (h₃ _)))

/-- Maps out of the shifts of `x` commute with the first object of a natural triangle if they do
with the other two. -/
theorem HomCommutes.of_triangle₁ {x : C}
    (h₂ : ∀ n : ℤ, HomCommutes (Ξ ⋙ Triangle.π₂) c (x⟦n⟧))
    (h₃ : ∀ n : ℤ, HomCommutes (Ξ ⋙ Triangle.π₃) c (x⟦n⟧)) (n : ℤ) :
    HomCommutes (Ξ ⋙ Triangle.π₁) c (x⟦n⟧) :=
  HomCommutes.of_triangle₂ (Ξ ⋙ invRotate C) (fun M => inv_rot_of_distTriang _ (hΞ M))
    (fun m => HomCommutes.comp_shift (Φ := Ξ ⋙ Triangle.π₃) (n := 1) (by omega)
      (HomCommutes.of_iso ((shiftFunctorAdd C m 1).app x) (h₃ _)))
    h₂ n

end Triangle

end CategoryTheory.Triangulated
