/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.CategoryTheory.StableSystem
import Canon.Lemmas.CategoryTheory.StableSystem.Limits
import Mathlib.Data.Nat.Basic

/-!
# Maps of stable systems from one level

A map of the members of two stable systems at a level at which both are stable extends in one way
to the higher levels, so it gives a map of the systems, an isomorphism if it is one; when the
functors are faithful and it is not zero, the map of systems is not zero either.

## Main results

* `CategoryTheory.StableSystem.exists_compatibleFrom`,
  `CategoryTheory.StableSystem.CompatibleFrom.eq_of_eq`: the extension.
* `CategoryTheory.StableSystemCat.nonempty_iso_of_iso`: isomorphic members give isomorphic
  systems.
* `CategoryTheory.StableSystemCat.germ_ne_zero`: non-zero members give non-zero maps.
-/

noncomputable section

universe w v u

namespace CategoryTheory

variable {R : Type w} [CommRing R] {C : ℕ → Type u} [∀ n, Category.{v} (C n)]
  [∀ n, Preadditive (C n)] [∀ n, Linear R (C n)]
  {F : ∀ n, C n ⥤ C (n + 1)} [∀ n, (F n).Additive] [∀ n, (F n).Linear R]

namespace StableSystem

omit [∀ n, Linear R (C n)] [∀ n, (F n).Additive] [∀ n, (F n).Linear R]

variable {A B : StableSystem F} {n : ℕ}

omit [∀ n, Preadditive (C n)] in
/-- Compatible families that agree at a level agree above it. -/
theorem CompatibleFrom.eq_of_eq {f g : ∀ i, A.obj i ⟶ B.obj i} (hf : A.CompatibleFrom B n f)
    (hg : A.CompatibleFrom B n g) (hA : A.start ≤ n) (hB : B.start ≤ n) (h : f n = g n) {i : ℕ}
    (hi : n ≤ i) : f i = g i := by
  induction i, hi using Nat.le_induction with
  | base => exact h
  | succ i hi ih =>
    have h₁ := hf i hi (hA.trans hi) (hB.trans hi)
    rw [ih, hg i hi (hA.trans hi) (hB.trans hi)] at h₁
    exact ((cancel_epi _).1 h₁).symm

/-- A map at a level extends to a family compatible from that level. -/
theorem exists_compatibleFrom (hA : A.start ≤ n) (hB : B.start ≤ n) (g : A.obj n ⟶ B.obj n) :
    ∃ f : ∀ i, A.obj i ⟶ B.obj i, f n = g ∧ A.CompatibleFrom B n f := by
  let f : ∀ i, A.obj i ⟶ B.obj i := fun i => if h : n ≤ i then
    Nat.leRec (motive := fun i _ => A.obj i ⟶ B.obj i) g
      (fun i hi g' => (A.iso i (hA.trans hi)).inv ≫ (F i).map g' ≫ (B.iso i (hB.trans hi)).hom) h
    else 0
  refine ⟨f, by simp [f], fun i hi hA' hB' => ?_⟩
  simp only [f, dif_pos hi, dif_pos (hi.trans i.le_succ)]
  rw [Nat.leRec_succ _ _ hi, Iso.hom_inv_id_assoc]

end StableSystem

namespace StableSystemCat

open StableSystem

variable {A B : StableSystemCat R F} {n : ℕ}

/-- A map at a level is a member of a map of systems. -/
theorem exists_germ_extend (hA : StableSystem.start A ≤ n) (hB : StableSystem.start B ≤ n)
    (g : StableSystem.obj A n ⟶ StableSystem.obj B n) :
    ∃ f : compatibleFamilies R A B, f.1 n = g ∧ StableSystem.CompatibleFrom A B n f.1 :=
  let ⟨f, hf, hc⟩ := StableSystem.exists_compatibleFrom hA hB g
  ⟨⟨f, n, hc⟩, hf, hc⟩

/-- Maps of systems compatible from a level and equal there are equal. -/
theorem germ_eq_of_eq (hA : StableSystem.start A ≤ n) (hB : StableSystem.start B ≤ n)
    {f g : compatibleFamilies R A B} (hf : StableSystem.CompatibleFrom A B n f.1)
    (hg : StableSystem.CompatibleFrom A B n g.1) (h : f.1 n = g.1 n) : germ f = germ g :=
  Hom.mk_eq_mk.2 ⟨n, fun _ hi => hf.eq_of_eq hg hA hB h hi⟩

/-- The composite of families compatible from a level is compatible from it. -/
theorem compatibleFrom_comp {D : StableSystemCat R F} (hB : StableSystem.start B ≤ n)
    {f : compatibleFamilies R A B} {g : compatibleFamilies R B D}
    (hf : StableSystem.CompatibleFrom A B n f.1) (hg : StableSystem.CompatibleFrom B D n g.1) :
    StableSystem.CompatibleFrom A D n (compFamily f g).1 := fun i hi hA hD => by
  change (F i).map (f.1 i ≫ g.1 i) ≫ _ = _ ≫ f.1 (i + 1) ≫ g.1 (i + 1)
  rw [Functor.map_comp, Category.assoc, hg i hi (hB.trans hi) hD, ← Category.assoc,
    hf i hi hA (hB.trans hi), Category.assoc]

/-- A map compatible from a level and invertible there is an isomorphism. -/
theorem isIso_germ (hA : StableSystem.start A ≤ n) (hB : StableSystem.start B ≤ n)
    {f : compatibleFamilies R A B} (hf : StableSystem.CompatibleFrom A B n f.1)
    [IsIso (f.1 n)] : IsIso (germ f) := by
  obtain ⟨g, hg, hgc⟩ := exists_germ_extend (R := R) hB hA (inv (f.1 n))
  refine ⟨germ g, (germ_comp_germ f g).trans (germ_eq_of_eq hA hA (g := ⟨fun i => 𝟙 _, n, ?_⟩)
    (compatibleFrom_comp hB hf hgc) ?_ ?_),
    (germ_comp_germ g f).trans (germ_eq_of_eq hB hB (g := ⟨fun i => 𝟙 _, n, ?_⟩)
      (compatibleFrom_comp hA hgc hf) ?_ ?_)⟩
  all_goals try exact fun i _ h _ => by simp
  · change f.1 n ≫ g.1 n = 𝟙 _
    rw [hg, IsIso.hom_inv_id]
  · change g.1 n ≫ f.1 n = 𝟙 _
    rw [hg, IsIso.inv_hom_id]

/-- **Systems with isomorphic members at one level are isomorphic.** -/
theorem nonempty_iso_of_iso (hA : StableSystem.start A ≤ n) (hB : StableSystem.start B ≤ n)
    (e : StableSystem.obj A n ≅ StableSystem.obj B n) : Nonempty (A ≅ B) := by
  obtain ⟨f, hf, hfc⟩ := exists_germ_extend (R := R) hA hB e.hom
  have : IsIso (f.1 n) := hf ▸ inferInstance
  have := isIso_germ hA hB hfc
  exact ⟨asIso (germ f)⟩

/-- With faithful functors a non-zero member gives a non-zero map. -/
theorem germ_ne_zero [∀ i, (F i).Faithful] (hA : StableSystem.start A ≤ n)
    (hB : StableSystem.start B ≤ n) {f : compatibleFamilies R A B}
    (hf : StableSystem.CompatibleFrom A B n f.1) (h : f.1 n ≠ 0) : germ f ≠ 0 := by
  rw [Ne, germ_hom_eq_zero_iff]
  rintro ⟨m, hm⟩
  have hstep : ∀ i, n ≤ i → f.1 i ≠ 0 := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact h
    | succ i hi ih =>
      intro h0
      have h₁ := hf i hi (hA.trans hi) (hB.trans hi)
      rw [h0, Limits.comp_zero] at h₁
      exact ih ((F i).map_injective
        (((cancel_mono (StableSystem.iso B i (hB.trans hi)).hom).1
          (h₁.trans Limits.zero_comp.symm)).trans ((F i).map_zero _ _).symm))
  exact hstep (max n m) (le_max_left _ _) (hm _ (le_max_right _ _))

end StableSystemCat

end CategoryTheory

end
