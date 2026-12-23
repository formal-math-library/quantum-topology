/-
Extensions of a unit object: invertibility and indecomposability.
-/
import Canon.Lemmas.CategoryTheory.Triangulated.TwoTriangles
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Invertible extensions of a unit object

In a pretriangulated category let `P ⟶ U ⟶ Q ⟶` and `Q' ⟶ T ⟶ P ⟶` be distinguished triangles, as
for the kernels of the two crossings of Cautis and Kamnitzer, where `P` is the kernel of the
identity and `Q`, `Q'` are twists of the cap–cup kernel.  Composition with `U` is a triangulated
functor taking `P` to `U`, and we show that it takes `T` to `P` as soon as it takes `Q'` to `Q⟦-1⟧`;
likewise for composition with `T`.  No coherence of the composition is used, only functors and
isomorphisms of objects.  An object taken by an additive functor to one without idempotents, as an
invertible kernel is, is no sum of two nonzero objects, so such an extension is never split.

## Main results

* `CategoryTheory.Pretriangulated.nonempty_obj_iso_of_extensions`
* `CategoryTheory.Pretriangulated.nonempty_obj_iso_of_extensions'`
* `CategoryTheory.Functor.isEmpty_iso_biprod`
-/

namespace CategoryTheory

open Category Limits Pretriangulated

/-- An object sent by an additive functor to one whose only idempotents are zero and the identity
is no biproduct of two objects that the functor keeps nonzero. -/
theorem Functor.isEmpty_iso_biprod {C D : Type*} [Category* C] [Category* D] [Preadditive C]
    [Preadditive D] [HasBinaryBiproducts C] [HasBinaryBiproducts D] (F : C ⥤ D) [F.Additive]
    {U X Z : C} {P : D} (i : F.obj U ≅ P) (hP : ∀ e : P ⟶ P, e ≫ e = e → e = 0 ∨ e = 𝟙 P)
    (hX : ¬ IsZero (F.obj X)) (hZ : ¬ IsZero (F.obj Z)) : IsEmpty (U ≅ X ⊞ Z) := by
  refine ⟨fun j => ?_⟩
  have := preservesBinaryBiproduct_of_preservesBinaryProduct F (X := X) (Y := Z)
  let k : P ≅ F.obj X ⊞ F.obj Z := i.symm ≪≫ F.mapIso j ≪≫ F.mapBiprod X Z
  let e : P ⟶ P := k.hom ≫ (biprod.fst ≫ biprod.inl) ≫ k.inv
  have he : e ≫ e = e := by simp [e]
  rcases hP e he with h | h
  · apply hX
    rw [IsZero.iff_id_eq_zero]
    calc 𝟙 (F.obj X) = biprod.inl ≫ (k.inv ≫ e ≫ k.hom) ≫ biprod.fst := by simp [e]
      _ = 0 := by simp [h]
  · apply hZ
    rw [IsZero.iff_id_eq_zero]
    calc 𝟙 (F.obj Z) = biprod.inr ≫ (k.inv ≫ e ≫ k.hom) ≫ biprod.snd := by simp [h]
      _ = 0 := by simp [e]

namespace Pretriangulated

variable {C D : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Category* D] [Preadditive D]

/-- **One side of the inverse**: let `P ⟶ U ⟶ Q ⟶` and `Q' ⟶ T ⟶ P ⟶` be distinguished and `F` a
triangulated functor with `F P ≅ U` and `(F Q')⟦1⟧ ≅ Q`.  If there is no nonzero morphism `P ⟶ Q`
and only automorphisms and zero on `Q`, then `F T ≅ P`, provided some functor `G` sees that `U` is
no direct summand of `F T`. -/
theorem nonempty_obj_iso_of_extensions {P T U Q Q' : C} {ι : P ⟶ U} {π : U ⟶ Q}
    {δ : Q ⟶ P⟦(1 : ℤ)⟧} (hU : Triangle.mk ι π δ ∈ distTriang C)
    {j : Q' ⟶ T} {p : T ⟶ P} {δ' : P ⟶ Q'⟦(1 : ℤ)⟧} (hT : Triangle.mk j p δ' ∈ distTriang C)
    (F : C ⥤ C) [F.CommShift ℤ] [F.IsTriangulated] (i : F.obj P ≅ U)
    (k : (F.obj Q')⟦(1 : ℤ)⟧ ≅ Q) (h₁ : ∀ f : P ⟶ Q, f = 0)
    (hend : ∀ f : Q ⟶ Q, f ≠ 0 → IsIso f) (G : C ⥤ D) [G.Additive] (hG : ¬ IsZero (G.obj U))
    (h₂ : ∀ f : G.obj (F.obj T) ⟶ G.obj U, f = 0) : Nonempty (F.obj T ≅ P) := by
  have hS := rot_of_distTriang _ (F.map_distinguished _ hT)
  let W := (F.mapTriangle.obj (Triangle.mk j p δ')).rotate
  let d : U ⟶ Q := i.inv ≫ W.mor₂ ≫ k.hom
  have h' : Triangle.mk (W.mor₁ ≫ i.hom) d (k.inv ≫ W.mor₃) ∈ distTriang C :=
    distinguished_replace₂₃ hS i k
  have hd : d ≠ 0 := by
    intro hd
    have hepi : Epi (W.mor₁ ≫ i.hom) := Triangle.epi₁ _ h' hd
    have := isSplitEpi_of_epi (W.mor₁ ≫ i.hom)
    apply hG
    rw [IsZero.iff_id_eq_zero, ← G.map_id, ← IsSplitEpi.id (W.mor₁ ≫ i.hom), G.map_comp]
    exact (congrArg (_ ≫ ·) (h₂ _)).trans comp_zero
  obtain ⟨c, hc⟩ : ∃ c : Q ⟶ Q, d = π ≫ c := Triangle.yoneda_exact₂ _ hU d (h₁ _)
  have hc0 : c ≠ 0 := fun h0 => hd (by rw [hc, h0, comp_zero])
  have := hend c hc0
  obtain ⟨r⟩ := nonempty_iso₁_of_mor₂ hU h' (Iso.refl U) (@asIso _ _ Q Q c this)
    (hc.symm.trans (id_comp d).symm)
  exact ⟨r.symm⟩

/-- **The other side of the inverse**: let `P ⟶ U ⟶ Q ⟶` and `Q' ⟶ T ⟶ P ⟶` be distinguished and
`F` a triangulated functor with `F P ≅ T` and `F Q ≅ Q'⟦1⟧`.  If there is no nonzero morphism
`Q' ⟶ P` and only automorphisms and zero on `Q'`, then `F U ≅ P`, provided some functor `G` sees
that `T` is no direct summand of `F U`. -/
theorem nonempty_obj_iso_of_extensions' {P T U Q Q' : C} {ι : P ⟶ U} {π : U ⟶ Q}
    {δ : Q ⟶ P⟦(1 : ℤ)⟧} (hU : Triangle.mk ι π δ ∈ distTriang C)
    {j : Q' ⟶ T} {p : T ⟶ P} {δ' : P ⟶ Q'⟦(1 : ℤ)⟧} (hT : Triangle.mk j p δ' ∈ distTriang C)
    (F : C ⥤ C) [F.CommShift ℤ] [F.IsTriangulated] (i : F.obj P ≅ T)
    (k : F.obj Q ≅ Q'⟦(1 : ℤ)⟧) (h₁ : ∀ f : Q' ⟶ P, f = 0)
    (hend : ∀ f : Q' ⟶ Q', f ≠ 0 → IsIso f) (G : C ⥤ D) [G.Additive] (hG : ¬ IsZero (G.obj T))
    (h₂ : ∀ f : G.obj T ⟶ G.obj (F.obj U), f = 0) : Nonempty (F.obj U ≅ P) := by
  have hS := F.map_distinguished _ hU
  let W : F.obj Q ⟶ (F.obj P)⟦(1 : ℤ)⟧ := (F.mapTriangle.obj (Triangle.mk ι π δ)).mor₃
  let d : Q'⟦(1 : ℤ)⟧ ⟶ T⟦(1 : ℤ)⟧ := k.inv ≫ W ≫ i.hom⟦(1 : ℤ)⟧'
  have h' := distinguished_replace₁ (distinguished_replace₂₃
    (rot_of_distTriang _ (rot_of_distTriang _ hS))
    ((shiftFunctor C (1 : ℤ)).mapIso i) (Iso.refl ((F.obj U)⟦(1 : ℤ)⟧))) k
  let e : Q' ⟶ T := (shiftFunctor C (1 : ℤ)).preimage d
  have he : e⟦(1 : ℤ)⟧' = d := (shiftFunctor C (1 : ℤ)).map_preimage d
  have hd : d ≠ 0 := by
    intro hd
    have hW : W = 0 := by
      rw [← cancel_epi k.inv, ← cancel_mono (i.hom⟦(1 : ℤ)⟧' )]
      simpa [d] using hd
    have hmono : Mono (F.map ι) := Triangle.mono₁ _ hS hW
    have := isSplitMono_of_mono (F.map ι)
    apply hG
    have hid : 𝟙 T = (i.inv ≫ F.map ι) ≫ (retraction (F.map ι) ≫ i.hom) := by simp
    rw [IsZero.iff_id_eq_zero, ← G.map_id, hid, G.map_comp]
    exact (congrArg (· ≫ _) (h₂ _)).trans zero_comp
  obtain ⟨c, hc⟩ : ∃ c : Q' ⟶ Q', e = c ≫ j := Triangle.coyoneda_exact₂ _ hT e (h₁ _)
  have hc0 : c ≠ 0 := fun h0 => hd (by rw [← he, hc, h0, zero_comp, Functor.map_zero])
  have := hend c hc0
  let E : Q'⟦(1 : ℤ)⟧ ≅ Q'⟦(1 : ℤ)⟧ :=
    ⟨-(c⟦(1 : ℤ)⟧' ), -((inv c)⟦(1 : ℤ)⟧' ), by simp, by simp⟩
  obtain ⟨r⟩ := @nonempty_iso₃_of_mor₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h'
    (rot_of_distTriang _ (rot_of_distTriang _ (rot_of_distTriang _ hT))) E.hom E.isIso_hom (by
      change k.inv ≫ W ≫ i.hom⟦(1 : ℤ)⟧' = (-(c⟦(1 : ℤ)⟧' )) ≫ (-(j⟦(1 : ℤ)⟧' ))
      rw [show k.inv ≫ W ≫ i.hom⟦(1 : ℤ)⟧' = d from rfl, ← he, hc]
      simp)
  exact ⟨(shiftFunctor C (1 : ℤ)).preimageIso r⟩

end Pretriangulated

end CategoryTheory
