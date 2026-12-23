/-
When a functor induces an equivalence of additive envelopes.
-/
import Canon.Lemmas.CategoryTheory.MatMonoidal.Mono
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Retract

/-!
# Equivalences of additive envelopes

A fully faithful additive functor `F : C ⥤ D` induces an equivalence of the additive envelopes when
every object of `D` is a retract of a value of `F` and idempotents split in the envelope of `C`.

## Main results

* `CategoryTheory.Mat_.isEquivalence_mapMat`
-/

open CategoryTheory

universe v u₁ u₂

namespace CategoryTheory.Mat_

variable {C : Type u₁} [Category.{v} C] [Preadditive C] {D : Type u₂} [Category.{v} D]
  [Preadditive D] (F : C ⥤ D) [F.Additive] [F.Full] [F.Faithful]

/-- A fully faithful functor induces an equivalence of additive envelopes if every object of the
target is a retract of a value and idempotents split in the envelope of the source. -/
theorem isEquivalence_mapMat [IsIdempotentComplete (Mat_ C)]
    (h : ∀ Y : D, ∃ X : C, Nonempty (Retract Y (F.obj X))) : F.mapMat_.IsEquivalence := by
  have : F.mapMat_.Faithful :=
    ⟨fun h => funext fun i => funext fun j => F.map_injective (congrFun (congrFun h i) j)⟩
  have : F.mapMat_.Full :=
    ⟨fun g => ⟨fun i j => F.preimage (g i j), funext fun i => funext fun j => F.map_preimage _⟩⟩
  have : F.mapMat_.EssSurj := by
    refine ⟨fun M => ?_⟩
    choose X r using fun i => h (M.X i)
    let N : Mat_ C := ⟨M.ι, X⟩
    let i : M ⟶ F.mapMat_.obj N := mono (M := M) (N := F.mapMat_.obj N) id fun a => (r a).some.i
    let p : F.mapMat_.obj N ⟶ M := mono (M := F.mapMat_.obj N) (N := M) id fun a => (r a).some.r
    have hip : i ≫ p = 𝟙 M := by
      refine (mono_comp_mono (M := M) (N := F.mapMat_.obj N) (K := M) id _ id _).trans ?_
      rw [id_eq_mono]
      exact mono_congr fun a => ⟨rfl, (Category.comp_id _).trans (r a).some.retract⟩
    -- the idempotent of the retract comes from the envelope of `C` and splits there
    obtain ⟨f, hf⟩ := F.mapMat_.map_surjective (p ≫ i)
    obtain ⟨Q, j, q, hjq, hqj⟩ := IsIdempotentComplete.idempotents_split N f
      (F.mapMat_.map_injective (by rw [F.mapMat_.map_comp, hf, Category.assoc, reassoc_of% hip]))
    refine ⟨Q, ⟨⟨F.mapMat_.map j ≫ p, i ≫ F.mapMat_.map q, ?_, ?_⟩⟩⟩
    · rw [Category.assoc, ← reassoc_of% hf, ← F.mapMat_.map_comp, ← F.mapMat_.map_comp, ← hqj]
      simp [hjq]
    · rw [Category.assoc, ← F.mapMat_.map_comp_assoc, hqj, hf, Category.assoc, hip,
        Category.comp_id, hip]
  exact {}

end CategoryTheory.Mat_
