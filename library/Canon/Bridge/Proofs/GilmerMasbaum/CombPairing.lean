/-
The probe pairing is diagonal on lollipop combs.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.CombConcat
import Canon.Bridge.Proofs.GilmerMasbaum.CombReflect

/-!
# The probe pairing on combs

A bilinear form on the state space that is, on petal vectors with colours up to `2 m - 2` in all,
the probe value times the closure trace of one morphism, the band and the reflection of the other,
is diagonal on the lollipop combs, with the weights of the combs as entries.

## Main results

* `Canon.BHMVPlanar.apply_lollipopVector_of_probe`.
-/

noncomputable section

open Polynomial CategoryTheory
open Canon.PlanarMatching (petalSize)
open scoped Manifold

namespace Canon.BHMVPlanar

variable {g m : ℕ} {A : ℂˣ} {δ : ℂ}

/-- **The probe pairing is diagonal on combs.** -/
theorem apply_lollipopVector_of_probe (hm : 1 ≤ m)
    (hord : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1)))
    (hδ : δ = -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2)) (hδ0 : δ ≠ 0)
    {R : ∀ n k : ℕ, (TLCat.of δ n ⟶ TLCat.of δ k) →ₗ[ℂ] (TLCat.of δ k ⟶ TLCat.of δ n)}
    (hR : ∀ n k (D : PlanarMatching n k), R n k (TL.diagram δ D) = TL.diagram δ D.reflect)
    {Φ : bhmvStateSpace ℂ A [g] →ₗ[ℂ] bhmvStateSpace ℂ A [g] →ₗ[ℂ] ℂ}
    (hΦ : ∀ a b : Fin g → ℕ, (∀ j, a j + b j ≤ 2 * m - 2) →
      ∀ (f : TLCat.of δ 0 ⟶ TLCat.of δ (petalSize a))
        (f' : TLCat.of δ 0 ⟶ TLCat.of δ (petalSize b)),
      Φ (Submodule.mkQ _ (petalVector A δ a f)) (Submodule.mkQ _ (petalVector A δ b f')) =
        (probePoly A m).eval δ ^ g *
          TL.closureTrace (f ≫ TL.petalBand δ a b ≫ R 0 (petalSize b) f'))
    (x z : LollipopPath (2 * m - 1) m g) :
    Φ (lollipopVector A hδ0 x) (lollipopVector A hδ0 z) =
      if x = z then combWeight A hδ0 x else 0 := by
  obtain ⟨hδq, hq, hu, hG⟩ := qInt_chebyshevS_gramMatrix_ne_zero hm hord hδ
  have hfix : ∀ w : LollipopPath (2 * m - 1) m g,
      TL.stableOf (TL.petalIdem δ fun j => (w.1.1 j : ℕ)) *
        (TL.stableStrands δ).lollipopForkPath (A ^ 2) w.loops w.sticks w.colours g =
      (TL.stableStrands δ).lollipopForkPath (A ^ 2) w.loops w.sticks w.colours g := fun w =>
    TL.stableOf_petalIdem_mul_lollipopForkPath hδq hq _ w.loops_eq w.colours_zero
      (fun t ht => w.truncatedCG_sticks ht) fun t ht => w.truncatedCG_colours ht
  set f := TL.stableClose hδ0 (petalSize fun j => (x.1.1 j : ℕ))
    ((TL.stableStrands δ).lollipopForkPath (A ^ 2) x.loops x.sticks x.colours g) with hf
  set f' := TL.stableClose hδ0 (petalSize fun j => (z.1.1 j : ℕ))
    ((TL.stableStrands δ).lollipopForkPath (A ^ 2) z.loops z.sticks z.colours g) with hf'
  have hsf := stableOf_stableClose_lollipopForkPath x hm hord hδ hδ0
  have hsf' := stableOf_stableClose_lollipopForkPath z hm hord hδ hδ0
  rw [← hf] at hsf
  rw [← hf'] at hsf'
  have hfP : f ≫ TL.petalIdem δ (fun j => (x.1.1 j : ℕ)) = f :=
    TL.stableOf_injective hδ0 (by rw [← TL.stableOf_mul, hsf, hfix])
  have hPR : TL.petalIdem δ (fun j => (z.1.1 j : ℕ)) ≫ R 0 _ f' = R 0 _ f' := by
    have h := congrArg (R 0 _) (TL.stableOf_injective hδ0 (by rw [← TL.stableOf_mul, hsf', hfix]) :
      f' ≫ TL.petalIdem δ (fun j => (z.1.1 j : ℕ)) = f')
    rwa [TL.reflect_comp_of_diagram hR, TL.stableOf_injective hδ0
      (TL.stableOf_reflect_petalIdem hR hδq fun j => (z.1.1 j : ℕ))] at h
  rw [lollipopVector, lollipopVector, ← hf, ← hf', hΦ _ _ (fun j => by
    have := (x.1.1 j).isLt; have := (z.1.1 j).isLt; omega)]
  rw [show f ≫ TL.petalBand δ _ _ ≫ R 0 _ f' = (f ≫ (TL.petalIdem δ (fun j => (x.1.1 j : ℕ)) ≫
      TL.petalBand δ _ _ ≫ TL.petalIdem δ (fun j => (z.1.1 j : ℕ)))) ≫ R 0 _ f' by
    simp only [Category.assoc]; rw [hPR, reassoc_of% hfP],
    TL.petalIdem_comp_petalBand_comp hu (fun j => by have := (x.1.1 j).isLt; omega)
      (fun j => by have := (z.1.1 j).isLt; omega) hG]
  by_cases ha : (fun j => (x.1.1 j : ℕ)) = fun j => (z.1.1 j : ℕ)
  swap
  · rw [dif_neg ha, if_neg fun e => ha (by rw [e])]
    simp
  rw [dif_pos ha]
  simp only [Linear.comp_smul, Linear.smul_comp, map_smul, smul_eq_mul, ← Category.assoc, hfP]
  have hloops : z.loops = x.loops := funext fun t => by
    by_cases ht : t < g
    · rw [x.loops_eq ⟨t, ht⟩, z.loops_eq ⟨t, ht⟩, congrFun ha ⟨t, ht⟩]
    · simp [LollipopPath.loops, ht]
  have hstable : TL.stableOf ((f ≫ eqToHom (TL.of_congr (congrArg petalSize ha))) ≫ R 0 _ f') =
      (TL.stableStrands δ).lollipopMergePath (A ^ 2) x.loops z.sticks z.colours g *
        (TL.stableStrands δ).lollipopForkPath (A ^ 2) x.loops x.sticks x.colours g := by
    rw [← TL.stableOf_mul, TL.stableOf_reflect_eq_lollipopMergePath hR hsf', hloops]
    congr 1
    rw [← hsf, ← TL.stableOf_castHom rfl (congrArg petalSize ha) f]
    simp [TL.castHom]
  have h1 : TL.closureTrace (TL.stableClose hδ0 0 (1 : TL.StableTangle δ)) = 1 := by
    rw [← TL.stableOf_id 0, TL.stableClose_stableOf, TL.closureTrace_id, pow_zero]
  rw [← TL.stableClose_stableOf hδ0 ((f ≫ _) ≫ R 0 _ f'), hstable]
  by_cases hxz : x = z
  · subst hxz
    rw [if_pos rfl, combWeight, combNorm]
  rw [if_neg hxz]
  obtain ⟨c, hc, hc0, -⟩ := TL.exists_lollipopMergePath_mul_forkPath (R := (⊤ : Subring ℂ))
    (a := x.loops) (r := 2 * m + 1) (fun d _ => ⟨Subring.mem_top _, Subring.mem_top _⟩) hδq hq
    (le_of_eq (by omega)) x.colours_zero z.colours_zero
    (fun t ht => x.truncatedCG_sticks (t := t) ht)
    (fun t ht => hloops ▸ z.truncatedCG_sticks (t := t) ht) (N := g)
    (fun t ht => x.truncatedCG_colours (t := t) ht) fun t ht => z.truncatedCG_colours (t := t) ht
  rw [hc, hc0 fun e => hxz (LollipopPath.ext_of_eq
      (fun j => Fin.ext (congrFun ha j)) (fun t ht => (e.1 t ht).symm) fun t ht => (e.2 t ht).symm)]
  simp

end Canon.BHMVPlanar

end
