import Canon.Lemmas.CobordismProgram.Fold.Algebra
import Canon.Lemmas.CobordismProgram.Fold.Family
import Canon.Lemmas.CobordismProgram.Fold.Frame

/-!
# Framed families pulled back along folds

A field of frames of a framed family along a fold, given in the coordinates before the shear of
the fold and crossing the hyperplane where the fold is singular, lifts to a framing of the pulled
back family.

## Main results

* `CobordismProgram.Fold.exists_strSimplex_preimage`: the pulled back framed family and its graph.
-/

open Bundle HigherBord
open scoped ContDiff

namespace CobordismProgram.Fold

noncomputable section

variable {r n d l : ℕ} {k : Fin d → ℕ}
  {X : ℝ × (Fin d → ℝ) × (Fin (l + 1) → ℝ) → ℝ} {W : Set ((Fin d → ℝ) × (Fin (l + 1) → ℝ))}

/-- A framed family pulled back along a fold: the frames `e` before the shear are lifted along the
fold, and the graph consists of their combinations. -/
theorem exists_strSimplex_preimage
    (σ : StrSimplex (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (r + 1) (n + 1) d k l)
    (hW : IsOpen W) (hX : ContDiffOn ℝ ∞ X (Set.univ ×ˢ W))
    (hbox : ∀ q ∈ boxFamily σ.I, (q.1, q.2.1) ∈ W)
    (hbd : Bornology.IsBounded (Prod.fst '' (foldPoint X ⁻¹' σ.M)))
    (e : ↥(foldPoint X ⁻¹' σ.M) → Fin (n + 1) → (Fin (r + 1) → ℝ) × (Fin d → ℝ))
    (he : Continuous e)
    (heT : ∀ (x : ↥(foldPoint X ⁻¹' σ.M)) i,
      shear X x.1 (e x i) ∈ verticalSpace σ.M (foldPoint X x.1))
    (hli : ∀ x, LinearIndependent ℝ (e x))
    (hok : ∀ x : ↥(foldPoint X ⁻¹' σ.M), multiplier X x.1 ≠ 0 ∨
      ((∀ j ≠ Fin.last n, vecCoord r d (e x j) = 0) ∧ vecCoord r d (e x (Fin.last n)) ≠ 0))
    (hcut : ∀ i j, ∀ x ∈ foldPoint X ⁻¹' σ.M, (σ.I i).a j x.2.2 ≤ x.2.1 i →
      x.2.1 i ≤ (σ.I i).b j x.2.2 → multiplier X x ≠ 0 ∨
      ∃ u ∈ verticalSpace σ.M (foldPoint X x),
        (∀ j', i ≤ j' → u.2 j' = 0) ∧ u.1 0 ≠ slope X x u.2) :
    ∃ τ : StrSimplex (EuclideanSpace ℝ (Fin (n + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (r + 1) (n + 1) d k l,
      τ.I = σ.I ∧ τ.M = foldPoint X ⁻¹' σ.M ∧
      τ.graphInf = {z | ∃ x : ↥(foldPoint X ⁻¹' σ.M), z.1.1 = x.1.toInf ∧
        z.1.2 = extendZeroProd (r + 1) d
          (∑ i, (show EuclideanSpace ℝ (Fin (n + 1)) from z.2.2) i •
            liftVec (vecCoord r d) (vecUnit r d) (multiplier X x.1) (e x) i)} := by
  have hh := vecCoord_vecUnit r d
  have hfst : ∀ (x : Total (r + 1) d l) (u : (Fin (r + 1) → ℝ) × (Fin d → ℝ)),
      (shear X x u).1 0 = vecCoord r d u + slope X x u.2 := fun x u => by
    simp [shear, vecCoord, vecUnit]
  have hsnd : ∀ (x : Total (r + 1) d l) (u : (Fin (r + 1) → ℝ) × (Fin d → ℝ)),
      (shear X x u).2 = u.2 := fun x u => by simp [shear, vecUnit]
  have hcross : ∀ x ∈ foldPoint X ⁻¹' σ.M, multiplier X x ≠ 0 ∨
      ∃ u ∈ verticalSpace σ.M (foldPoint X x), u.1 0 ≠ slope X x u.2 := fun x hx =>
    (hok ⟨x, hx⟩).imp_right fun h => ⟨_, heT ⟨x, hx⟩ (Fin.last n), by
      rw [hfst, hsnd]
      simpa using h.2⟩
  let τ := preimage σ.toPBordSimplex hW hX hbox hbd hcross hcut
  let L : τ.M → Fin (n + 1) → (Fin (r + 1) → ℝ) × (Fin d → ℝ) := fun x =>
    liftVec (vecCoord r d) (vecUnit r d) (multiplier X x.1) (e x)
  have hc : Continuous fun x : τ.M => multiplier X x.1 := by
    have h1 : ContinuousOn (fderiv ℝ X) (Set.univ ×ˢ W) :=
      hX.continuousOn_fderiv_of_isOpen (isOpen_univ.prod hW) (by simp)
    refine (h1.comp_continuous (f := fun x : τ.M => baseProj r d l x.1.toAmbient) ?_ fun x =>
      ⟨trivial, hbox _ (σ.subset_box (foldPoint X x.1) x.2)⟩).clm_apply continuous_const
    exact (baseProj r d l).continuous.comp
      (Total.continuous_toAmbient.comp continuous_subtype_val)
  have hpos : ∀ x : τ.M, sqSum (vecCoord r d) (e x) + |multiplier X x.1| ≠ 0 := fun x => by
    rcases hok x with h | h
    · exact (add_pos_of_nonneg_of_pos (sqSum_nonneg _ _) (abs_pos.2 h)).ne'
    · exact (add_pos_of_pos_of_nonneg (sqSum_pos _ h.2) (abs_nonneg _)).ne'
  have hmem : ∀ (x : τ.M) i, L x i ∈ verticalSpace τ.M x := fun x i => by
    refine (mem_verticalSpace_foldPoint_preimage σ.toPBordSimplex hW hX hbox x.2 (hcross _ x.2)
      _).2 ?_
    have h1 : vertMap X x.1 (L x i) =
        shear X x.1 (foldVec (vecCoord r d) (vecUnit r d) (multiplier X x.1) (L x i)) := rfl
    rw [h1, ← Submodule.mem_comap]
    exact foldVec_liftVec_mem hh (hpos x) (T := (verticalSpace σ.M _).comap (shear X x.1))
      (fun j => heT x j) i
  obtain ⟨ρ, hρ, hG⟩ := exists_strSimplex_frame τ L
    (continuous_pi fun i => continuous_liftVec hh (vecCoord r d).continuous_of_finiteDimensional
      hc he hok i)
    hmem fun x => linearIndependent_liftVec hh (hli x) (hok x)
  exact ⟨ρ, hρ.symm ▸ rfl, hρ.symm ▸ rfl, hG⟩

end

end CobordismProgram.Fold
