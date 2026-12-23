/-
The germs of the free faces of a system between a pattern and a smooth flag complex.
-/
import Canon.Bordism.Ends
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.Legs
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.FlagTriangulation
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.VertexWeight

/-!
# The germs at the ends of a collar system

The levels `0` and `1` of the cylinder are its ends.  So near its barycentre a free face at the
top is a germ of a triangle of the pattern, and one that is a triangle of a flag complex with
smooth triangles is a smooth germ too.

## Main results

* `FieldTheoryResults.Orbifold.SurfacePattern.IsTop.eventually_chart_eq_outEnd`: the germs at the top.
* `FieldTheoryResults.Orbifold.exists_germ_inEnd`: the germs at the bottom.
-/

open Set Filter Topology DefectTQFT
open DefectTQFT.TetraSystem (inward faceWeights faceWeights_mem)
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {S : BordismB.ClosedOrientedManifold 2}

/-- Level one is the outgoing end. -/
theorem cylinderLevel_one (z : S.carrier) :
    cylinderLevel S (⟨1, right_mem_Icc.2 zero_le_one⟩, z) = (BordismB.cylinder S).outEnd z := by
  refine (BordismB.cylinderDiffeomorph S).injective
    ((SurfacePattern.cylinderDiffeomorph_level _).trans (Eq.symm ?_))
  show BordismB.cylinderOutCollar S.carrier (Manifold.halfLineMk 0, z) = _
  refine Prod.ext (Subtype.ext ((BordismB.cylinderOutCollar_fst_eq_one_iff _).2 ?_)) rfl
  show Manifold.halfLineCoord (Manifold.halfLineMk 0) = 0
  simp

/-- Level zero is the incoming end. -/
theorem cylinderLevel_zero (z : S.carrier) :
    cylinderLevel S (⟨0, left_mem_Icc.2 zero_le_one⟩, z) = (BordismB.cylinder S).inEnd z := by
  refine (BordismB.cylinderDiffeomorph S).injective
    ((SurfacePattern.cylinderDiffeomorph_level _).trans (Eq.symm ?_))
  show BordismB.cylinderInCollar S.carrier (Manifold.halfLineMk 0, z) = _
  refine Prod.ext (Subtype.ext ((BordismB.cylinderInCollar_fst_eq_zero_iff _).2 ?_)) rfl
  show Manifold.halfLineCoord (Manifold.halfLineMk 0) = 0
  simp

/-- Small coordinates at the barycentre. -/
theorem eventually_small :
    ∀ᶠ z : ℝ × ℝ in 𝓝 0, |z.1| < 1 / 6 ∧ |z.2| < 1 / 6 :=
  ((continuous_fst.abs.tendsto' 0 0 (by simp)).eventually (Iio_mem_nhds (by norm_num))).and
    ((continuous_snd.abs.tendsto' 0 0 (by simp)).eventually (Iio_mem_nhds (by norm_num)))

namespace SurfacePattern

variable {P : SurfacePattern S} {T : TetraSystem (BordismB.cylinder S).carrier
    ((𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier)}
  {face : Fin P.card → Fin T.card × Fin 4}

/-- **The germs of the faces at the top.** -/
theorem IsTop.eventually_chart_eq_outEnd (hT : P.IsTop T face) (i : Fin P.card) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 0, T.chart (face i).1 (inward (face i).2 z.1 z.2 0) =
      (BordismB.cylinder S).outEnd (P.centreGerm i z) := by
  filter_upwards [eventually_small] with z hz
  rw [T.chart_inward_face (face i) hz.1 hz.2, hT.cell_apply, cylinderLevel_one]
  refine congrArg _ ?_
  unfold centreGerm
  split_ifs with h
  · rfl
  · exact absurd (faceWeights_mem hz.1 hz.2) h

end SurfacePattern

variable {T : TetraSystem (BordismB.cylinder S).carrier
    ((𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier)}
  {F : Type} {K : FlagComplex S.carrier F}

/-- The weights at the colours `1` and `2` near the barycentre, from the coordinates there. -/
def colourCoords : (ℝ × ℝ) ≃ₘ⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ) where
  toFun z := (1 / 3 + z.2, 1 / 3 - z.1 - z.2)
  invFun w := (2 / 3 - w.1 - w.2, w.1 - 1 / 3)
  left_inv z := by ext <;> simp <;> ring
  right_inv w := by ext <;> simp <;> ring
  contMDiff_toFun := ContDiff.contMDiff
    (show ContDiff ℝ ∞ fun z : ℝ × ℝ => (1 / 3 + z.2, 1 / 3 - z.1 - z.2) by fun_prop)
  contMDiff_invFun := ContDiff.contMDiff
    (show ContDiff ℝ ∞ fun w : ℝ × ℝ => (2 / 3 - w.1 - w.2, w.1 - 1 / 3) by fun_prop)

/-- **The germs of the faces at the bottom.**  A free face that is a triangle of a flag complex
with smooth triangles is a smooth germ in the incoming end. -/
theorem exists_germ_inEnd (hK : K.HasSmoothTriangles) {a : Fin T.card × Fin 4} {f : F}
    (ha : ∀ q, T.cell a.1 (stdSimplex.map a.2.succAbove q) =
      (BordismB.cylinder S).inEnd (K.tri f q)) :
    ∃ g : ℝ × ℝ → S.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
      ∀ᶠ z : ℝ × ℝ in 𝓝 0,
        T.chart a.1 (inward a.2 z.1 z.2 0) = (BordismB.cylinder S).inEnd (g z) := by
  let b : stdSimplex ℝ (Fin 3) := ⟨_, faceWeights_mem (u := 0) (v := 0) (by norm_num) (by norm_num)⟩
  obtain ⟨g, hg, hev⟩ := hK f b
  have hb : colourCoords 0 = (b 1, b 2) := by
    show ((1 : ℝ) / 3 + 0, (1 : ℝ) / 3 - 0 - 0) = (faceWeights 0 0 1, faceWeights 0 0 2)
    simp [faceWeights]
  refine ⟨g ∘ colourCoords, (colourCoords.isLocalDiffeomorph 0).comp (K := 𝓡 2) (P := S.carrier)
    (by rw [hb]; exact hg), ?_⟩
  obtain ⟨U, hU, hUS⟩ := (mem_nhds_induced Subtype.val _ _).1 hev
  have hc : Continuous fun z : ℝ × ℝ => faceWeights z.1 z.2 :=
    continuous_pi fun i => by fin_cases i <;> simp [faceWeights] <;> fun_prop
  filter_upwards [eventually_small, hc.continuousAt.preimage_mem_nhds (x := (0 : ℝ × ℝ)) hU]
    with z hz hzU
  rw [T.chart_inward_face a hz.1 hz.2, ha]
  exact congrArg _ (hUS (show (⟨_, faceWeights_mem hz.1 hz.2⟩ : stdSimplex ℝ (Fin 3)) ∈
    Subtype.val ⁻¹' U from hzU)).symm

end FieldTheoryResults.Orbifold
