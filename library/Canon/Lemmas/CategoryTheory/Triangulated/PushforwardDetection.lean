import Canon.Lemmas.CategoryTheory.Triangulated.AdjunctionDevissage
import Canon.Lemmas.CategoryTheory.Triangulated.IsoDetection
import Mathlib.CategoryTheory.Triangulated.Orthogonal

/-!
# Detection by pushforwards from a finite cover

Let finitely many localisations `L i ⊣ R i` of a triangulated category jointly detect zero
objects and commute, and let every `R i` have a further right adjoint `S i`.  If the shifts of
objects `g i a` detect zero objects in the `i`-th target, their images under `R i` detect zero
objects and isomorphisms: dévissage writes every object through images of the `R i`, and the maps
out of these are seen by the `S i`.  For a separated scheme these are the direct images of the
structure sheaves of the members of a finite affine cover.

## Main results

* `CategoryTheory.Triangulated.isZero_of_forall_hom_pushforward`: detection of zero objects.
* `CategoryTheory.Triangulated.isIso_of_forall_hom_pushforward`: detection of isomorphisms.
-/

universe v

namespace CategoryTheory.Triangulated

open Limits Pretriangulated

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {ι : Type*} [Finite ι] {D : ι → Type*} [∀ i, Category.{v} (D i)] [∀ i, HasZeroObject (D i)]
  [∀ i, HasShift (D i) ℤ] [∀ i, Preadditive (D i)]
  [∀ i (n : ℤ), (shiftFunctor (D i) n).Additive] [∀ i, Pretriangulated (D i)]
  {L : ∀ i, C ⥤ D i} {R : ∀ i, D i ⥤ C} {S : ∀ i, C ⥤ D i}
  (adj : ∀ i, L i ⊣ R i) (adj' : ∀ i, R i ⊣ S i)
  [∀ i, (L i).CommShift ℤ] [∀ i, (L i).IsTriangulated]
  [∀ i, (R i).Full] [∀ i, (R i).Faithful]
  (hker : ∀ i j X, IsZero ((L j).obj X) → IsZero ((L j).obj ((R i).obj ((L i).obj X))))
  (hzero : ∀ X : C, (∀ i, IsZero ((L i).obj X)) → IsZero X)
  {κ : ι → Type*} (g : ∀ i, κ i → D i)
  (hg : ∀ i (Z : D i), (∀ (a : κ i) (n : ℤ) (φ : (g i a)⟦n⟧ ⟶ Z), φ = 0) → IsZero Z)

include adj adj' hker hzero hg in
/-- **Pushforwards from a finite cover detect zero objects.** -/
theorem isZero_of_forall_hom_pushforward [∀ i, (R i).CommShift ℤ] (Z : C)
    (h : ∀ (i : ι) (a : κ i) (n : ℤ) (φ : (R i).obj ((g i a)⟦n⟧) ⟶ Z), φ = 0) : IsZero Z := by
  let Q : ObjectProperty C := fun W => ∃ n : ℤ, Nonempty (W ≅ Z⟦n⟧)
  have : Q.IsStableUnderShift ℤ := ⟨fun m => ⟨fun W ⟨n, ⟨e⟩⟩ =>
    ⟨n + m, ⟨(shiftFunctor C m).mapIso e ≪≫ ((shiftFunctorAdd C n m).app Z).symm⟩⟩⟩⟩
  have hR : ∀ i y, Q.leftOrthogonal ((R i).obj y) := fun i y W φ ⟨n, ⟨e⟩⟩ => by
    have hW : IsZero ((S i).obj W) := hg i _ fun a m ψ => by
      refine ((adj' i).homEquiv _ W).symm.injective ?_
      generalize ((adj' i).homEquiv _ W).symm ψ = χ
      generalize ((adj' i).homEquiv _ W).symm (0 : (g i a)⟦m⟧ ⟶ (S i).obj W) = χ₀
      suffices ∀ χ : (R i).obj ((g i a)⟦m⟧) ⟶ W, χ = 0 from (this χ).trans (this χ₀).symm
      intro χ
      let c : (R i).obj ((g i a)⟦m + -n⟧) ≅ ((R i).obj ((g i a)⟦m⟧))⟦-n⟧ :=
        (R i).mapIso ((shiftFunctorAdd (D i) m (-n)).app _) ≪≫ ((R i).commShiftIso (-n)).app _
      have h₀ := h i a (m + -n) (c.hom ≫ (χ ≫ e.hom)⟦-n⟧' ≫
        ((shiftFunctorCompIsoId C n (-n) (add_neg_cancel n)).app Z).hom)
      rw [← cancel_mono e.hom, zero_comp]
      refine (shiftFunctor C (-n)).map_injective ?_
      rw [Functor.map_zero, ← cancel_epi c.hom, comp_zero,
        ← cancel_mono ((shiftFunctorCompIsoId C n (-n) (add_neg_cancel n)).app Z).hom, zero_comp,
        Category.assoc]
      exact h₀
    exact ((adj' i).homEquiv y W).injective (hW.eq_of_tgt _ _)
  have hZ : Q.leftOrthogonal Z :=
    prop_of_jointly_zero_detecting adj hker hzero Q.leftOrthogonal hR Z
  exact (IsZero.iff_id_eq_zero Z).2
    (hZ (𝟙 Z) ⟨0, ⟨((shiftFunctorZero C ℤ).app Z).symm⟩⟩)

include adj adj' hker hzero hg in
/-- **Pushforwards from a finite cover detect isomorphisms.** -/
theorem isIso_of_forall_hom_pushforward [∀ i, (R i).CommShift ℤ] {X Y : C} (f : X ⟶ Y)
    (hf : ∀ (i : ι) (a : κ i) (n : ℤ),
      Function.Bijective fun γ : (R i).obj ((g i a)⟦n⟧) ⟶ X => γ ≫ f) : IsIso f :=
  isIso_of_bijective_of_detects (fun p : Σ i, κ i × ℤ => (R p.1).obj ((g p.1 p.2.1)⟦p.2.2⟧))
    (fun ⟨i, a, n⟩ m => ⟨⟨i, a, n + m⟩, ⟨(R i).mapIso ((shiftFunctorAdd (D i) n m).app _) ≪≫
      ((R i).commShiftIso m).app _⟩⟩)
    (fun Z hZ => isZero_of_forall_hom_pushforward adj adj' hker hzero g hg Z
      fun i a n => hZ ⟨i, a, n⟩)
    f fun ⟨i, a, n⟩ => hf i a n

end CategoryTheory.Triangulated
