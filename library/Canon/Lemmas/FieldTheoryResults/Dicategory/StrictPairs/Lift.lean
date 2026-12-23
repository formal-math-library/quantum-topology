/-
Composites of split functors with functors between pairs with one image.
-/
import Canon.Lemmas.FieldTheoryResults.Dicategory.StrictPairs.Braided

/-!
# Split functors after functors between pairs with one image

A functor between pairs with one image whose components have comparisons read on pairs takes the
comparison of a tensor product of pairs to that of their images. So a split functor followed by a
strictly monoidal functor that takes its splittings to those of a second split functor is, with
its structure, the second one after such a functor.

## Main results

* `FieldTheoryResults.StrictPullback.comparisons_lift`: the comparisons of a lift into pairs.
* `FieldTheoryResults.StrictPullback.Splitting.comp_eq_comp`: the equality of the composites.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal (ε μ)

noncomputable section

namespace FieldTheoryResults

universe u v

namespace StrictPullback

variable {A B C A' B' C' D E : Type u} [Category.{v} A] [Category.{v} B] [Category.{v} C]
  [Category.{v} A'] [Category.{v} B'] [Category.{v} C'] [Category.{v} D] [Category.{v} E]
  [MonoidalCategory A] [SymmetricCategory A] [MonoidalCategory B] [SymmetricCategory B]
  [MonoidalCategory C] [SymmetricCategory C] [MonoidalCategory A'] [SymmetricCategory A']
  [MonoidalCategory B'] [SymmetricCategory B'] [MonoidalCategory C'] [SymmetricCategory C']
  [MonoidalCategory D] [SymmetricCategory D] [MonoidalCategory E] [SymmetricCategory E]
  {F : A ⥤ B} {G : C ⥤ B} [F.Braided] [G.Braided] [IsStrictlyMonoidal F] [IsStrictlyMonoidal G]
  [IsIsofibration G] {F' : A' ⥤ B'} {G' : C' ⥤ B'} [F'.Braided] [G'.Braided]
  [IsStrictlyMonoidal F'] [IsStrictlyMonoidal G'] [IsIsofibration G']
  {J : StrictPullback F G ⥤ StrictPullback F' G'} [J.Braided]

/-- The comparisons of a functor into pairs are read on pairs when those of both components
are. -/
theorem comparisons_comp (eu : J.obj unitPair = unitPair)
    (et : ∀ x y, J.obj (tensorPair x y) = tensorPair (J.obj x) (J.obj y))
    (h₁ : (∃ e, ε (J ⋙ π₁ F' G') = eqToHom e ≫ (J ⋙ π₁ F' G').map unitIso.inv) ∧
      ∀ x y, ∃ e, μ (J ⋙ π₁ F' G') x y = eqToHom e ≫ (J ⋙ π₁ F' G').map (tensorIso x y).inv)
    (h₂ : (∃ e, ε (J ⋙ π₂ F' G') = eqToHom e ≫ (J ⋙ π₂ F' G').map unitIso.inv) ∧
      ∀ x y, ∃ e, μ (J ⋙ π₂ F' G') x y = eqToHom e ≫ (J ⋙ π₂ F' G').map (tensorIso x y).inv) :
    unitIso.inv ≫ ε J = eqToHom eu.symm ≫ J.map unitIso.inv ∧
      ∀ x y, (tensorIso (J.obj x) (J.obj y)).inv ≫ μ J x y =
        eqToHom (et x y).symm ≫ J.map (tensorIso x y).inv := by
  obtain ⟨⟨e, he⟩, h₁⟩ := h₁
  obtain ⟨⟨e', he'⟩, h₂⟩ := h₂
  refine ⟨hom_ext ?_ ?_, fun x y => hom_ext ?_ ?_⟩
  · rw [comp_fst, comp_fst, eqToHom_fst, ← ε_fst]
    exact he
  · rw [comp_snd, comp_snd, eqToHom_snd, ← ε_snd]
    exact he'
  · obtain ⟨e, he⟩ := h₁ x y
    rw [comp_fst, comp_fst, eqToHom_fst, ← μ_fst]
    exact he
  · obtain ⟨e, he⟩ := h₂ x y
    rw [comp_snd, comp_snd, eqToHom_snd, ← μ_snd]
    exact he

attribute [local instance] ConcreteTwoCategory.liftBraided in
/-- A lift of two functors with comparisons read on pairs has comparisons read on pairs. -/
theorem comparisons_lift {L : StrictPullback F G ⥤ A'} {M : StrictPullback F G ⥤ C'} [L.Braided]
    [M.Braided] (h : L ⋙ F' = M ⋙ G') [NatTrans.IsMonoidal (eqToHom h)]
    (eu : (lift L M h).obj unitPair = unitPair)
    (et : ∀ x y, (lift L M h).obj (tensorPair x y) =
      tensorPair ((lift L M h).obj x) ((lift L M h).obj y))
    (h₁ : (∃ e, ε L = eqToHom e ≫ L.map unitIso.inv) ∧
      ∀ x y, ∃ e, μ L x y = eqToHom e ≫ L.map (tensorIso x y).inv)
    (h₂ : (∃ e, ε M = eqToHom e ≫ M.map unitIso.inv) ∧
      ∀ x y, ∃ e, μ M x y = eqToHom e ≫ M.map (tensorIso x y).inv) :
    unitIso.inv ≫ ε (lift L M h) = eqToHom eu.symm ≫ (lift L M h).map unitIso.inv ∧
      ∀ x y, (tensorIso ((lift L M h).obj x) ((lift L M h).obj y)).inv ≫ μ (lift L M h) x y =
        eqToHom (et x y).symm ≫ (lift L M h).map (tensorIso x y).inv := by
  obtain ⟨⟨e, he⟩, hL⟩ := h₁
  obtain ⟨⟨e', he'⟩, hM⟩ := h₂
  have hl := ConcreteTwoCategory.liftBraided_fst F' G' h
  have hr := ConcreteTwoCategory.liftBraided_snd F' G' h
  exact comparisons_comp eu et
    ⟨⟨e, (congrArg (fun c : L.Braided => c.toLaxMonoidal.ε) hl).trans he⟩, fun x y =>
      (hL x y).elim fun d hd =>
        ⟨d, (congrArg (fun c : L.Braided => c.toLaxMonoidal.μ x y) hl).trans hd⟩⟩
    ⟨⟨e', (congrArg (fun c : M.Braided => c.toLaxMonoidal.ε) hr).trans he'⟩, fun x y =>
      (hM x y).elim fun d hd =>
        ⟨d, (congrArg (fun c : M.Braided => c.toLaxMonoidal.μ x y) hr).trans hd⟩⟩

/-- The second projection has comparisons read on pairs. -/
theorem comparisons_π₂ :
    (∃ e, ε (π₂ F G) = eqToHom e ≫ (π₂ F G).map unitIso.inv) ∧
      ∀ x y, ∃ e, μ (π₂ F G) x y = eqToHom e ≫ (π₂ F G).map (tensorIso x y).inv :=
  ⟨⟨rfl, ε_snd.trans (Category.id_comp _).symm⟩, fun x y =>
    ⟨rfl, (μ_snd x y).trans (Category.id_comp _).symm⟩⟩

/-- The first projection has comparisons read on pairs. -/
theorem comparisons_π₁ :
    (∃ e, ε (π₁ F G) = eqToHom e ≫ (π₁ F G).map unitIso.inv) ∧
      ∀ x y, ∃ e, μ (π₁ F G) x y = eqToHom e ≫ (π₁ F G).map (tensorIso x y).inv :=
  ⟨⟨rfl, ε_fst.trans (Category.id_comp _).symm⟩, fun x y =>
    ⟨rfl, (μ_fst x y).trans (Category.id_comp _).symm⟩⟩

namespace Splitting

/-- **A composite with a strictly monoidal functor that takes splittings to splittings.** It is,
with its structure, the second split functor after the functor of pairs. -/
theorem comp_eq_comp {H : StrictPullback F G ⥤ D} (S : Splitting H)
    {H' : StrictPullback F' G' ⥤ E} (S' : Splitting H') {K : D ⥤ E} [K.Braided]
    [IsStrictlyMonoidal K] (h : H ⋙ K = J ⋙ H') (eu : J.obj unitPair = unitPair)
    (et : ∀ x y, J.obj (tensorPair x y) = tensorPair (J.obj x) (J.obj y))
    (hu : ∃ e e', K.map S.unit.hom = eqToHom e ≫ S'.unit.hom ≫ eqToHom e')
    (hσ : ∀ x y, ∃ e e',
      K.map (S.split x y).hom = eqToHom e ≫ (S'.split (J.obj x) (J.obj y)).hom ≫ eqToHom e')
    (hJ : unitIso.inv ≫ ε J = eqToHom eu.symm ≫ J.map unitIso.inv ∧
      ∀ x y, (tensorIso (J.obj x) (J.obj y)).inv ≫ μ J x y =
        eqToHom (et x y).symm ≫ J.map (tensorIso x y).inv) :
    letI := S.braided
    letI := S'.braided
    (⟨H ⋙ K, inferInstance⟩ : Σ L : StrictPullback F G ⥤ E, L.Braided) =
      ⟨J ⋙ H', inferInstance⟩ := by
  let := S.braided
  let := S'.braided
  have hmap : ∀ {a b : StrictPullback F G} (φ : a ⟶ b), K.map (H.map φ) =
      eqToHom (Functor.congr_obj h a) ≫ H'.map (J.map φ) ≫
        eqToHom (Functor.congr_obj h b).symm :=
    fun φ => Functor.congr_hom h φ
  refine sigma_braided_ext h ?_ fun x y => ?_
  · obtain ⟨e, e', he⟩ := hu
    have hi : K.map S.unit.inv = eqToHom e'.symm ≫ S'.unit.inv ≫ eqToHom e.symm := by
      rw [← cancel_epi (K.map S.unit.hom), ← K.map_comp, Iso.hom_inv_id, K.map_id, he]
      simp
    show (ε K ≫ K.map (S.unit.inv ≫ H.map unitIso.inv)) ≫ _ =
      (S'.unit.inv ≫ H'.map unitIso.inv) ≫ H'.map (ε J)
    rw [Category.assoc S'.unit.inv, ← H'.map_comp, hJ.1, H'.map_comp, eqToHom_map, K.map_comp,
      hi, hmap, IsStrictlyMonoidal.ε_eq]
    simp
  · obtain ⟨e, e', he⟩ := hσ x y
    have hi : K.map (S.split x y).inv =
        eqToHom e'.symm ≫ (S'.split (J.obj x) (J.obj y)).inv ≫ eqToHom e.symm := by
      rw [← cancel_epi (K.map (S.split x y).hom), ← K.map_comp, Iso.hom_inv_id, K.map_id, he]
      simp
    show (μ K _ _ ≫ K.map ((S.split x y).inv ≫ H.map (tensorIso x y).inv)) ≫ _ =
      _ ≫ (((S'.split (J.obj x) (J.obj y)).inv ≫ H'.map (tensorIso (J.obj x) (J.obj y)).inv) ≫
        H'.map (μ J x y))
    rw [Category.assoc (S'.split (J.obj x) (J.obj y)).inv, ← H'.map_comp, hJ.2 x y, H'.map_comp,
      eqToHom_map, K.map_comp, hi, hmap, IsStrictlyMonoidal.μ_eq]
    simp

end Splitting

end StrictPullback

end FieldTheoryResults
