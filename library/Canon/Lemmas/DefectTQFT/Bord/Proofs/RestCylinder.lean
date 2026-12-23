/-
The mapping cylinders of automorphisms of a decorated complex, in the ball on it.
-/
import Canon.Lemmas.DefectTQFT.Bord.ConeAnnulus
import Canon.Lemmas.DefectTQFT.Bord.ConeIso
import Canon.Lemmas.FurtherTheory.RTDefect.IsoAlong

/-!
# Mapping cylinders are what embeddings of balls leave

An automorphism of a decorated complex extends to the ball on it, and half of this map is an
embedding of the ball into itself.  What it leaves of the ball is an annulus, the mapping cylinder
of the automorphism.

## Main results

* `FurtherTheory.PointDefects.exists_annulus_of_isoAlong`: mapping cylinders as annuli.
* `FurtherTheory.PointDefects.exists_isRest_cylinder`
-/

open Set Topology DefectTQFT DefectTQFT.StratifiedComplex FurtherTheory.RTDefect

universe u

namespace FurtherTheory.PointDefects

variable {n : ℕ} {D : DefectTQFT.DefectData.{u} n} {S : DefectObj D}

/-- A mapping cylinder is an annulus in the ball. -/
theorem exists_annulus_of_isoAlong {e : S.complex.Space → S.complex.Space} {U : DefectBordism S S}
    (hU : IsoAlong U.toPrebordism (Prebordism.cylinder S) e id) {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    ∃ j : U.complex.Space → S.complex.cone (Iic 1),
      U.complex.coordinates.IsStratifiedEmbedding (S.complex.coneCoordinates _) j ∧
      range j = {y | y.1 ∈ S.complex.cone (Iio r)}ᶜ ∧
      (∀ (x : S.complex.Space) (z : U.complex.Space),
        z.1 = markPoint U.inMap S.complex.vertexFinset x.1 → (j z).1 = r • (e x).1) ∧
      ∀ (x : S.complex.Space) (z : U.complex.Space),
        z.1 = markPoint U.outMap S.complex.vertexFinset x.1 → (j z).1 = x.1 := by
  obtain ⟨i, hi, ho⟩ := hU
  obtain ⟨j, hj, hr, hin, hout⟩ := exists_annulus S.complex h0 h1
  exact ⟨j ∘ i.toHomeomorph,
    hj.comp (Coordinates.isStratifiedEmbedding_of_keepsAt i.keepsAt i.symm.keepsAt),
    (i.toHomeomorph.surjective.range_comp j).trans hr, fun x z hz => hin _ _ (hi x z hz),
    fun x z hz => hout _ _ (ho x z hz)⟩

/-- Every mapping cylinder of an automorphism of a decorated complex is what an embedding of the
ball into itself leaves of the ball. -/
theorem exists_isRest_cylinder (e : Iso S.complex S.complex) {U : DefectBordism S S}
    (hU : IsoAlong U.toPrebordism (Prebordism.cylinder S) e.toHomeomorph id) :
    ∃ f : BallEmbedding S.complex, f.IsRest U := by
  obtain ⟨u, hu, hu'⟩ := e.exists_cone (Iio (1 + 1))
  obtain ⟨j, hj, hr, hin, hout⟩ := exists_annulus_of_isoAlong hU (r := 2⁻¹) (by norm_num)
    (by norm_num)
  have h2 : (0 : ℝ) < 2⁻¹ := by norm_num
  let s (y : S.complex.cone (Iio (1 + 1))) : S.complex.cone (Iic 1) :=
    ⟨(2⁻¹ : ℝ) • y.1, smul_mem_cone h2.le (fun t ht => by
      have := mem_Iio.1 ht
      exact mem_Iic.2 (by linarith)) y.2⟩
  have hs (x : S.complex.Space) {t : ℝ} (h0 : 0 ≤ t) (ht : t < 1 + 1) {y} (hy : y.1 = t • x.1) :
      (s (u y)).1 = (2⁻¹ * t) • (e.toHomeomorph x).1 := by
    obtain rfl : y = ⟨t • x.1, x, t, ht, h0, rfl⟩ := Subtype.ext hy
    rw [mul_smul, ← hu' x t ht h0]
  refine ⟨⟨1, one_pos, s ∘ u, (isStratifiedEmbedding_smul h2 fun _ => rfl).comp hu⟩, j, hj,
    hr.trans (congrArg compl (ext fun y => ⟨?_, ?_⟩)), hout, fun x z y hz hy => Subtype.ext ?_⟩
  · rintro ⟨x, t, ht, h0, hy⟩
    have h1 : 2 * t < 1 := by
      have := mem_Iio.1 ht
      linarith
    have h0' : 0 ≤ 2 * t := by linarith
    refine ⟨⟨_, e.toHomeomorph.symm x, 2 * t, h1.trans (by norm_num), h0', rfl⟩,
      ⟨_, _, h1, h0', rfl⟩, Subtype.ext ((hs _ h0' (h1.trans (by norm_num)) rfl).trans ?_)⟩
    rw [e.toHomeomorph.apply_symm_apply, inv_mul_cancel_left₀ two_ne_zero, hy]
  · rintro ⟨y, ⟨x, t, ht, h0, hy⟩, rfl⟩
    have := mem_Iio.1 ht
    exact ⟨_, _, mem_Iio.2 (by linarith), by positivity, (hs x h0 (by linarith) hy.symm).symm⟩
  · refine (hin x z hz).trans ((hs x zero_le_one (by norm_num) ?_).trans ?_).symm
    · rw [hy, one_smul]
    · rw [mul_one]

end FurtherTheory.PointDefects
