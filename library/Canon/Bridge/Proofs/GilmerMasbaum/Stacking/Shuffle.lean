/-
Stacking vectors of petals.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.LatticeProduct
import Canon.Bridge.Proofs.GilmerMasbaum.Stacking.InitialLayering
import Canon.Bridge.Proofs.GilmerMasbaum.Stacking.ShuffleInduction

/-!
# Stacking as a shuffle

In the stacking algebra of the standard handlebody the product of two vectors of petals is the
vector of the two morphisms side by side followed by resolved crossings that carry each strand to
a place of its own petal in the row of the sum.

## Main results

* `Canon.BHMVPlanar.exists_stateMul_petalVector`
-/

noncomputable section

open Set Function CategoryTheory
open Canon.PlanarMatching (petalSize petalLabel blockShuffle)
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

variable {g : ℕ} {R : Type*} [CommRing R] {A : Rˣ} {δ : R}

/-- A word of crossings and a morphism before it, moved to equal numbers of points. -/
lemma exists_word_cast {m N : ℕ} (h : m = N) (w : List (Fin (m - 1))) :
    ∃ w' : List (Fin (N - 1)),
      (∀ x, TL.wordPerm w' (Fin.cast h x) = Fin.cast h (TL.wordPerm w x)) ∧
      TL.crossingWord A δ w ≫ eqToHom (congrArg (TLCat.of δ) h) =
        eqToHom (congrArg (TLCat.of δ) h) ≫ TL.crossingWord A δ w' := by
  subst h
  exact ⟨w, fun x => rfl, by simp⟩

/-- A cast diagram is the diagram followed by the identification of the points. -/
lemma diagram_cast {m N : ℕ} (h : m = N) (P : PlanarMatching 0 m) :
    TL.diagram δ (P.cast rfl h) = TL.diagram δ P ≫ eqToHom (congrArg (TLCat.of δ) h) := by
  subst h
  simp [PlanarMatching.cast]

/-- **Stacking vectors of petals.** The product of two vectors of petals is the vector of the
morphisms side by side followed by a word of crossings carrying each strand into its petal. -/
theorem exists_stateMul_petalVector (hδ : δ = -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2)
    (a a' : Fin g → ℕ) :
    ∃ (h : petalSize a + petalSize a' = petalSize (a + a'))
      (w : List (Fin (petalSize (a + a') - 1))),
      (∀ x, petalLabel (a + a') (TL.wordPerm w (Fin.cast h x)) =
        Fin.append (petalLabel a) (petalLabel a') x) ∧
      ∀ (f : TLCat.of δ 0 ⟶ TLCat.of δ (petalSize a))
        (f' : TLCat.of δ 0 ⟶ TLCat.of δ (petalSize a')),
        stateMul g R A (Submodule.mkQ _ (petalVector A δ a f))
            (Submodule.mkQ _ (petalVector A δ a' f')) =
          Submodule.mkQ _ (petalVector A δ (a + a')
            (TL.tensorHom δ f f' ≫ eqToHom (congrArg (TLCat.of δ) h) ≫
              TL.crossingWord A δ w)) := by
  set h := PlanarMatching.petalSize_add a a'
  set ι : TLCat.of δ (petalSize a + petalSize a') ⟶ TLCat.of δ (petalSize (a + a')) :=
    eqToHom (congrArg (TLCat.of δ) h)
  set val : (TLCat.of δ 0 ⟶ TLCat.of δ (petalSize a + petalSize a')) →ₗ[R]
      SkeinModule (standardHandlebodyOrientation [g]) R A :=
    (petalVector A δ (a + a')).comp (Linear.rightComp R (TLCat.of δ 0) ι) with hval
  obtain ⟨w₀, hw₀, hmk⟩ := exists_word_of_isShuffle (A := A)
    (y := petalRow (a + a') ∘ Fin.cast h)
    (Q := ((PlanarMatching.petalNest (a + a')).cast rfl h.symm).reflect) val
    (fun P c L hL => by
      rw [mk_of_isBandedNet_petalRow hδ h hL, diagram_cast]
      rfl)
    (PlanarMatching.isShuffle_blockShuffle a a')
  obtain ⟨w, hw, hword⟩ := exists_word_cast (A := A) (δ := δ) h w₀
  refine ⟨h, w, fun x => ?_, fun f f' => ?_⟩
  · rw [hw, hw₀, PlanarMatching.cast_blockShuffle]
    induction x using Fin.addCases <;> simp
  induction f using TL.hom_induction with
  | h0 => simp [TL.zero_tensorHom]
  | hadd f₁ f₂ h₁ h₂ =>
    simp only [map_add, LinearMap.add_apply, TL.add_tensorHom, Preadditive.add_comp, h₁, h₂]
  | hsingle D c =>
    induction f' using TL.hom_induction with
    | h0 => simp [TL.tensorHom_zero]
    | hadd f₁ f₂ h₁ h₂ =>
      simp only [map_add, TL.tensorHom_add, Preadditive.add_comp, h₁, h₂]
    | hsingle D' c' =>
      simp only [map_smul, LinearMap.smul_apply, TL.smul_tensorHom, TL.tensorHom_smul,
        TL.tensorHom_diagram, Linear.smul_comp]
      obtain ⟨V, b, μ, T, L, hV, hL, he⟩ :=
        exists_initial_layering (A := A) (δ := δ) a a' D D'
      rw [stateMul_mkQ, he, hmk D D' _ b μ T _ 0 V L hV hL, pow_zero, one_smul, TL.diagram_id,
        Category.comp_id, hval, LinearMap.comp_apply, Linear.rightComp_apply, Category.assoc,
        hword]

end Canon.BHMVPlanar

end
