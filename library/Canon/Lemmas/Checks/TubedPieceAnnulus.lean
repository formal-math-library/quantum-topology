/-
Tubed pieces of a tetrahedron are annuli.
-/
import Canon.Lemmas.NormalSurfaces.Tube.Ends
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Tubed pieces are annuli

A tubed piece of a tetrahedron is a properly embedded annulus, and its two boundary circles are
those of two disjoint normal discs.

## Main results

* `Checks.TubedPiece.exists_annulus`: the annulus.
-/

open Set NormalSurface NormalSurfaces unitInterval

noncomputable section

namespace Checks.TubedPiece

variable {π : Equiv.Perm (Fin 4)} {c d : Fin 4 → ℝ} {r : ℝ}

/-- The strip of a tubed piece closes up after one turn. -/
theorem periodic_tubePoint {C D : Fin 4 → ℝ} (h : IsTube C D r) (u : ℝ) :
    Function.Periodic (fun s => tubePoint (π := π) h ⟨s, u⟩) 1 := by
  intro s
  have ha : tubeAngle (s + 1) = tubeAngle s + 2 * Real.pi := by simp [tubeAngle]; ring
  refine stdSimplex.ext (funext fun i => ?_)
  change tubeCoords C D r (s + 1) _ _ = tubeCoords C D r s _ _
  simp only [tubeCoords, tubeDist, boundaryRadius, boundaryRate, flatSlope, ha,
    Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The map of the annulus to the tetrahedron. -/
def annulusMap {C D : Fin 4 → ℝ} (h : IsTube C D r) (p : AddCircle (1 : ℝ) × I) :
    stdSimplex ℝ (Fin 4) :=
  (periodic_tubePoint (π := π) h (3 * p.2)).lift p.1

/-- The annulus map at the angle `s` and the height `t` is the point of the tube with the parameters
`s` and `3 t`. -/
theorem annulusMap_coe {C D : Fin 4 → ℝ} (h : IsTube C D r) (s : ℝ) (t : I) :
    annulusMap (π := π) h (s, t) = tubePoint (π := π) h ⟨s, 3 * t⟩ :=
  (periodic_tubePoint h _).lift_coe s

/-- The parameter `3 t` lies between `0` and `3`. -/
theorem three_mul_mem (t : I) : 3 * (t : ℝ) ∈ Icc (0 : ℝ) 3 :=
  ⟨by linarith [t.2.1], by linarith [t.2.2]⟩

/-- The annulus map is continuous. -/
theorem continuous_annulusMap {C D : Fin 4 → ℝ} (h : IsTube C D r) :
    Continuous (annulusMap (π := π) h) := by
  refine (QuotientAddGroup.isOpenQuotientMap_mk.prodMap
    (IsOpenQuotientMap.id (X := I))).isQuotientMap.continuous_iff.2 ?_
  have h1 : Continuous fun p : ℝ × I => Complex.equivRealProdCLM.symm (p.1, 3 * (p.2 : ℝ)) := by
    fun_prop
  exact ((continuous_tubePoint (π := π) h).comp h1).congr fun p => (annulusMap_coe h p.1 p.2).symm

/-- The annulus map is injective. -/
theorem injective_annulusMap {C D : Fin 4 → ℝ} (h : IsTube C D r) :
    Function.Injective (annulusMap (π := π) h) := by
  rintro ⟨x, u⟩ ⟨y, v⟩ e
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
  have e' : tubePoint (π := π) h ⟨s, 3 * u⟩ = tubePoint h ⟨t, 3 * v⟩ :=
    (annulusMap_coe h s u).symm.trans (e.trans (annulusMap_coe h t v))
  obtain ⟨⟨m, rfl⟩, huv⟩ := h.tubeCoords_inj (three_mul_mem u) (three_mul_mem v) (s := s) (t := t)
    (funext fun k => by
      have := congrArg (fun y : stdSimplex ℝ (Fin 4) => (y : Fin 4 → ℝ) (π k)) e'
      simpa only [tubePoint_apply h (z := ⟨s, 3 * u⟩) (three_mul_mem u),
        tubePoint_apply h (z := ⟨t, 3 * v⟩) (three_mul_mem v)] using this)
  refine Prod.ext ?_ (Subtype.ext (by linarith))
  refine (AddCircle.coe_add 1 t m).trans (add_eq_left.2 ?_)
  exact AddCircle.coe_eq_zero_iff 1 |>.2 ⟨m, by simp⟩

/-- **Tubed pieces are properly embedded annuli**, whose boundary circles are those of two disjoint
normal discs. -/
theorem exists_annulus {A : Set (stdSimplex ℝ (Fin 4))} (h : IsTubedPiece A) :
    ∃ e : AddCircle (1 : ℝ) × I ≃ₜ A,
      (∀ p, (e p : stdSimplex ℝ (Fin 4)) ∈ simplexBoundary ↔ p.2 = 0 ∨ p.2 = 1) ∧
      ∃ D E : Set (stdSimplex ℝ (Fin 4)), IsNormalDisc D ∧ IsNormalDisc E ∧ Disjoint D E ∧
        range (fun x => (e (x, 0) : stdSimplex ℝ (Fin 4))) = D ∩ simplexBoundary ∧
        range (fun x => (e (x, 1) : stdSimplex ℝ (Fin 4))) = E ∩ simplexBoundary := by
  obtain ⟨φ, π, c, d, r, hφ, hdata, rfl⟩ := h
  have hT := isTube_of_isTubeData hdata
  have hemb := (((φ.continuous.comp (continuous_annulusMap (π := π) hT)).isClosedEmbedding
    (φ.injective.comp (injective_annulusMap (π := π) hT)))).isEmbedding
  have hcoe : ∀ x : AddCircle (1 : ℝ), ∃ s ∈ Icc (0 : ℝ) 1, (s : AddCircle (1 : ℝ)) = x := by
    intro x
    have h1 := (AddCircle.coe_image_Icc_eq (1 : ℝ) 0).symm ▸ mem_univ x
    simpa using h1
  have hrange : range (φ ∘ annulusMap (π := π) hT) = φ '' tubedModel π c d r := by
    rw [← image_tubeStrip hdata, range_comp]
    congr 1
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨x, t⟩, rfl⟩
      obtain ⟨s, hs, rfl⟩ := hcoe x
      exact ⟨⟨s, 3 * t⟩, ⟨hs, three_mul_mem t⟩, (annulusMap_coe hT s t).symm⟩
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨(z.re, ⟨z.im / 3, by linarith [hz.2.1], by linarith [hz.2.2]⟩), ?_⟩
      rw [annulusMap_coe]
      exact congrArg _ (Complex.ext rfl (mul_div_cancel₀ _ (by norm_num)))
  have hb : ∀ y, φ y ∈ simplexBoundary ↔ y ∈ simplexBoundary := fun y =>
    exists_congr fun a => hφ y a
  have hend : ∀ (t : I) (f : Fin 4 → ℝ), (fun s => tubePoint (π := π) hT ⟨s, 3 * t⟩) '' Icc 0 1 =
      {x | affineValue f x = 0} ∩ simplexBoundary →
      range (fun x => φ (annulusMap (π := π) hT (x, t))) =
        φ '' {x | affineValue f x = 0} ∩ simplexBoundary := by
    intro t f hf
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      obtain ⟨s, hs, rfl⟩ := hcoe x
      have h1 := hf.subset (mem_image_of_mem _ hs)
      change φ (annulusMap hT (s, t)) ∈ _
      rw [annulusMap_coe]
      exact ⟨mem_image_of_mem φ h1.1, (hb _).2 h1.2⟩
    · rintro _ ⟨⟨y, hy, rfl⟩, hy'⟩
      obtain ⟨s, -, rfl⟩ := hf.symm.subset ⟨hy, (hb y).1 hy'⟩
      exact ⟨s, congrArg φ (annulusMap_coe hT s t)⟩
  refine ⟨hemb.toHomeomorph.trans (Homeomorph.setCongr hrange), ?_, φ '' {x | affineValue c x = 0},
    φ '' {x | affineValue d x = 0}, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x, t⟩
    obtain ⟨s, -, rfl⟩ := hcoe x
    change φ (annulusMap hT (s, t)) ∈ simplexBoundary ↔ _
    rw [hb, annulusMap_coe, tubePoint_mem_simplexBoundary_iff hT (three_mul_mem t), Subtype.ext_iff,
      Subtype.ext_iff]
    exact or_congr (by simp) ⟨fun h => by simpa using h, fun h => by simpa using h⟩
  · exact ⟨φ, c, hφ, fun i => (hdata.1 i).1, ⟨_, hdata.2.1⟩, ⟨_, hdata.2.2.1⟩, rfl⟩
  · exact ⟨φ, d, hφ, fun i => (hdata.1 i).2, ⟨_, hdata.2.2.2.1⟩, ⟨_, hdata.2.2.2.2.1⟩, rfl⟩
  · exact disjoint_image_of_injective φ.injective
      (disjoint_left.2 fun x hx hx' => hdata.2.2.2.2.2.1 x hx hx')
  · exact hend 0 c (by simpa using image_tubeEnd_start hdata)
  · exact hend 1 d (by simpa using image_tubeEnd_finish hdata)

end Checks.TubedPiece

end
