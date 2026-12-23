import Canon.Lemmas.CategoryTheory.Triangulated.FilteredGluing
import Canon.Lemmas.CategoryTheory.Triangulated.HomCommutes

/-!
# Commuting with filtered colimits is local on a finite cover

Let finitely many localisations `l i ⊣ r i` of a triangulated category jointly detect zero
objects, each of them preserving what the others kill. If, for every composite `W` of the
endofunctors `r j ∘ l j`, the maps out of the shifts of `l i x` commute with the image of a
filtered cocone under `l i ∘ W`, then the maps out of the shifts of `x` commute with the cocone.
For a finite affine cover this makes the structure sheaf compact.

## Main results

* `CategoryTheory.Triangulated.homCommutes_of_family`: the local criterion.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Triangulated

open Category Limits Pretriangulated

variable {T : Type u₁} [Category.{v₁} T] [Preadditive T] [HasShift T ℤ] [HasZeroObject T]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
  {ι : Type*} {B : ι → Type u₂} [∀ i, Category.{v₂} (B i)] [∀ i, Preadditive (B i)]
  [∀ i, HasShift (B i) ℤ] [∀ i, HasZeroObject (B i)]
  [∀ i, ∀ n : ℤ, (shiftFunctor (B i) n).Additive] [∀ i, Pretriangulated (B i)]
  (l : ∀ i, T ⥤ B i) (r : ∀ i, B i ⥤ T)

/-- The composite of the endofunctors `r j ∘ l j` along a list of indices. -/
def localisationWord : List ι → T ⥤ T
  | [] => 𝟭 T
  | j :: w => (l j ⋙ r j) ⋙ localisationWord w

variable [∀ i, (l i).CommShift ℤ] [∀ i, (l i).IsTriangulated] [∀ i, (r i).CommShift ℤ]
  [∀ i, (r i).IsTriangulated]

noncomputable instance (w : List ι) : (localisationWord l r w).CommShift ℤ := by
  induction w with
  | nil => exact inferInstanceAs ((𝟭 T).CommShift ℤ)
  | cons j w _ => exact inferInstanceAs (((l j ⋙ r j) ⋙ localisationWord l r w).CommShift ℤ)

instance (w : List ι) : (localisationWord l r w).IsTriangulated := by
  induction w with
  | nil => exact inferInstanceAs (𝟭 T).IsTriangulated
  | cons j w _ => exact inferInstanceAs ((l j ⋙ r j) ⋙ localisationWord l r w).IsTriangulated

variable {l r} (adj : ∀ i, l i ⊣ r i) [∀ i, (r i).Full] [∀ i, (r i).Faithful]
  (hcover : ∀ M, (∀ i, IsZero ((l i).obj M)) → IsZero M)
  (hcomm : ∀ i j M, IsZero ((l j).obj M) → IsZero ((l j).obj ((r i).obj ((l i).obj M))))
  {J : Type u₃} [Category.{v₃} J] [IsFiltered J] {D : J ⥤ T} {c : Cocone D} {x : T}

include adj hcover hcomm in
/-- **Commuting with filtered colimits is local on a finite cover.** -/
theorem homCommutes_of_family [Finite ι]
    (hx : ∀ (w : List ι) (i : ι) (n : ℤ),
      HomCommutes (localisationWord l r w ⋙ l i) c (((l i).obj x)⟦n⟧)) (n : ℤ) :
    HomCommutes (𝟭 T) c (x⟦n⟧) := by
  suffices main : ∀ (t : List ι) (F : T ⥤ T), (∀ j, j ∉ t → ∀ M, IsZero ((l j).obj (F.obj M))) →
      (∀ (w : List ι) (i : ι) (n : ℤ),
        HomCommutes (F ⋙ localisationWord l r w ⋙ l i) c (((l i).obj x)⟦n⟧)) →
      ∀ n : ℤ, HomCommutes F c (x⟦n⟧) by
    have := Fintype.ofFinite ι
    exact main Finset.univ.toList (𝟭 T) (fun j hj => absurd (by simp) hj)
      (fun w i m => .of_natIso (Functor.leftUnitor _).symm (hx w i m)) n
  intro t
  induction t with
  | nil =>
    intro F hF _ n
    have h0 : ∀ M, IsZero (F.obj M) := fun M => hcover _ fun i => hF i List.not_mem_nil M
    exact ⟨fun f => ⟨IsFiltered.nonempty.some, 0, (h0 _).eq_of_tgt _ _⟩,
      fun k _ _ => ⟨k, 𝟙 k, (h0 _).eq_of_tgt _ _⟩⟩
  | cons j t ih =>
    intro F hF hok n
    obtain ⟨Ξ, hΞ, hΞ₀, ⟨e₂⟩, ⟨e₃⟩⟩ := exists_fibreFunctor (adj j)
    refine .of_natIso (Functor.associator F Ξ _ ≪≫ Functor.isoWhiskerLeft F e₂ ≪≫
      F.rightUnitor) (HomCommutes.of_triangle₂ (F ⋙ Ξ) (fun M => hΞ _) (fun m => ?_)
        (fun m => ?_) n)
    · refine ih ((F ⋙ Ξ) ⋙ Triangle.π₁) (fun k hk M => ?_) (fun w i q => ?_) m
      · rcases eq_or_ne k j with rfl | hkj
        · exact hΞ₀ _
        · have hk₀ : IsZero ((l k).obj (F.obj M)) := hF k (by simp [hk, hkj]) M
          refine Triangle.isZero₁_of_isZero₂₃ _ ((l k).map_distinguished _ (hΞ (F.obj M))) ?_ ?_
          · exact hk₀.of_iso ((l k).mapIso (e₂.app _))
          · exact (hcomm j k _ hk₀).of_iso ((l k).mapIso (e₃.app _))
      · refine HomCommutes.of_triangle₁ (F ⋙ Ξ ⋙ (localisationWord l r w ⋙ l i).mapTriangle)
          (fun M => (localisationWord l r w ⋙ l i).map_distinguished _ (hΞ _))
          (fun q => ?_) (fun q => ?_) q
        · exact .of_natIso (Functor.isoWhiskerLeft F
            (Functor.isoWhiskerRight e₂.symm (localisationWord l r w ⋙ l i))) (hok w i q)
        · exact .of_natIso (Functor.isoWhiskerLeft F
            (Functor.isoWhiskerRight e₃.symm (localisationWord l r w ⋙ l i))) (hok (j :: w) i q)
    · refine .of_natIso (Functor.associator F Ξ _ ≪≫ Functor.isoWhiskerLeft F e₃).symm ?_
      have := (adj j).left_adjoint_additive
      refine (HomCommutes.comp_iff (adj j) (F ⋙ l j)).2 ?_
      exact .of_iso (((l j).commShiftIso m).app x).symm (hok [] j m)

end CategoryTheory.Triangulated
