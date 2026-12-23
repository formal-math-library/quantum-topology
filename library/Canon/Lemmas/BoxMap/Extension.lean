/-
Extension of families of collections of little boxes.
-/
import Canon.Lemmas.BoxMap.Comp
import Canon.Lemmas.LittleBoxes.BoxExtension
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.UnitInterval

/-!
# Families of collections of little boxes

This file proves the extension property of the space `BoxMap.Config k s` of collections of
little boxes that the construction of spatial refinements uses.

## Main results

* `BoxMap.Config.exists_extension`: for `d < k` and finitely many labels, a continuous family
  of collections of `k`-dimensional boxes on a closed subset of the cube `[0, 1]^d` extends to
  a continuous family on the whole cube. With the boundary of the cube as the closed subset,
  this is the connectivity of the space of little boxes (Lawson, Lipshitz, Sarkar, *Khovanov
  homotopy type, Burnside category, and products*, Lemma 5.18) in the form in which it is
  used; with the empty subset, it says that a collection of boxes exists.
-/

open Set

namespace BoxMap

namespace Config

/-- The cube `[0, 1]^d` has Hausdorff dimension at most `d`. -/
theorem dimH_cube_le (d : ℕ) : dimH (univ : Set (Fin d → unitInterval)) ≤ d := by
  have hiso : Isometry (Pi.map fun (_ : Fin d) (x : unitInterval) => (x : ℝ)) :=
    Isometry.piMap _ fun _ => isometry_subtype_coe
  rw [← hiso.dimH_image, ← Real.dimH_univ_pi_fin d]
  exact dimH_mono (subset_univ _)

/-- **Extension of families of little boxes.** For `d < k` and finitely many labels, a
continuous family of collections of `k`-dimensional little boxes parametrised by a closed
subset of the cube `[0, 1]^d` extends to a continuous family on the whole cube. -/
theorem exists_extension {d k : ℕ} (hd : d < k) {A : Type*} {X : Type*} [Finite A] (s : A → X)
    (T : Set (Fin d → unitInterval)) (hT : IsClosed T) (g : T → Config k s)
    (hg : Continuous g) :
    ∃ G : C(Fin d → unitInterval, Config k s), ∀ t : T, G t = g t := by
  classical
  have hdim : dimH (univ : Set (Fin d → unitInterval)) < k :=
    (dimH_cube_le d).trans_lt (by exact_mod_cast hd)
  let g' : (Fin d → unitInterval) → A → (Fin k → ℝ) × (Fin k → ℝ) := fun y a =>
    if h : y ∈ T then ((g ⟨y, h⟩).lower a, (g ⟨y, h⟩).upper a) else 0
  have hg't : ∀ (y : Fin d → unitInterval) (h : y ∈ T) (a : A),
      g' y a = ((g ⟨y, h⟩).lower a, (g ⟨y, h⟩).upper a) := fun y h a => dif_pos h
  have hg' : ContinuousOn g' T := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hrest : T.domRestrict g' = fun (t : T) (a : A) => ((g t).lower a, (g t).upper a) := by
      funext t a
      exact hg't t.1 t.2 a
    rw [hrest]
    have h := continuous_iff.1 hg
    exact continuous_pi fun a =>
      ((continuous_apply a).comp h.1).prodMk ((continuous_apply a).comp h.2)
  obtain ⟨G, hGc, hGT, hGbox, hGdisj⟩ := LittleBoxes.exists_box_extension s hdim hT g' hg'
    (fun y hy a i => by
      rw [hg't y hy a]
      exact ⟨(g ⟨y, hy⟩).lower_nonneg a i, (g ⟨y, hy⟩).lower_lt_upper a i,
        (g ⟨y, hy⟩).upper_le_one a i⟩)
    (fun y hy a b hab hs => by
      rw [hg't y hy a, hg't y hy b]
      exact (g ⟨y, hy⟩).disjoint a b hab hs)
  let G' : (Fin d → unitInterval) → Config k s := fun x =>
    { lower := fun a => (G x a).1
      upper := fun a => (G x a).2
      lower_lt_upper := fun a j => (hGbox x a j).2.1
      subset_unit := fun a =>
        Icc_subset_Icc (fun j => (hGbox x a j).1) (fun j => (hGbox x a j).2.2)
      disjoint := fun a b hab hs => hGdisj x a b hab hs }
  have hG' : Continuous G' := by
    rw [continuous_iff]
    exact ⟨continuous_pi fun a => continuous_fst.comp ((continuous_apply a).comp hGc),
      continuous_pi fun a => continuous_snd.comp ((continuous_apply a).comp hGc)⟩
  refine ⟨⟨G', hG'⟩, fun t => ext' ?_ ?_⟩
  · funext a
    change (G t a).1 = (g t).lower a
    rw [hGT t t.2, hg't t.1 t.2 a]
  · funext a
    change (G t a).2 = (g t).upper a
    rw [hGT t t.2, hg't t.1 t.2 a]

end Config

end BoxMap
