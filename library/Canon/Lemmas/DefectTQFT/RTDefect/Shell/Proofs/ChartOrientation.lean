/-
Charts of triangulated spheres and the orientation of the sphere.
-/
import Canon.Lemmas.Bordism.EuclideanPlane
import Canon.Lemmas.DefectTQFT.Bord.IsoFrame
import Canon.Lemmas.DefectTQFT.RTDefect.DualDrawing.Signs
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.IsoIsotopic
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.Proofs.ShellMap
import Canon.Lemmas.PlanarDomain.PreservesOrientation
import Canon.Lemmas.FieldTheoryResults.RTDefect.RealisedSpace
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Orientation

/-!
# Charts of triangulated spheres

A chart of a decorated sphere that draws the triangles with their own orientations gives an
orientation-preserving map of every surface that the decorated sphere triangulates.

## Main results

* `DefectTQFT.RTDefect.preservesOrientationAt_rowChart`: the chart of a row of punctures.
* `DefectTQFT.RTDefect.homeomorphPreserves_realise`: the map of the surface.
-/

open BordismPresentation.ModularFunctor Set Filter TriangulationB
open DefectTQFT.StratifiedComplex FurtherNotions.RTDefect
open scoped Manifold Topology OnePoint

noncomputable section

universe u

namespace DefectTQFT.RTDefect

theorem preservesOrientationAt_rowChart (N : ℕ) (z : ℂ) : Surface.PreservesOrientationAt
    (BordismB.ClosedOrientedManifold.sphere 2).orientation (fun w : ℂ => rowChart N w) z := by
  set π := wordPlacement N
  have hc : Continuous fun w : ℂ => π.planeHomeo (2 * w) :=
    π.planeHomeo.continuous.comp (by fun_prop)
  refine (preservesOrientationAt_spherePoint (π.planeHomeo (2 * z))).comp_right
    (g := fun w => π.planeHomeo (2 * w))
    (isOrientationPreservingAt_of_segment one_pos hc.continuousOn fun t ht w hw h => hw.2 ?_)
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  have key {a b : ℝ} (h : (1 - t) * a + t * b = 0) (hp : 0 < a ↔ 0 < b) (hn : a < 0 ↔ b < 0) :
      b = 0 := by
    have h3 := sub_nonneg.2 ht.2
    by_contra hb
    rcases ht.1.eq_or_lt with h4 | h4
    · subst h4
      simp only [sub_zero, one_mul, zero_mul, add_zero] at h
      subst h
      exact hb (le_antisymm (not_lt.1 (hp.not.1 (lt_irrefl 0))) (not_lt.1 (hn.not.1 (lt_irrefl 0))))
    · rcases lt_or_gt_of_ne hb with h5 | h5
      · nlinarith [mul_neg_of_pos_of_neg h4 h5, mul_nonneg h3 (neg_nonneg.2 (hn.2 h5).le)]
      · nlinarith [mul_pos h4 h5, mul_nonneg h3 (hp.2 h5).le]
  simp only [Placement.planeHomeo_apply, Complex.add_re, Complex.add_im, Complex.smul_re,
    Complex.smul_im, Complex.sub_re, Complex.sub_im, smul_eq_mul, Complex.zero_re, Complex.zero_im]
    at h1 h2
  have hp := π.strictMono_profile
  refine Complex.ext (sub_eq_zero.1 (key h1 ?_ ?_)) (sub_eq_zero.1 (key h2 ?_ ?_))
  · rw [sub_pos, sub_pos, hp.lt_iff_lt]
    simp
  · rw [sub_neg, sub_neg, hp.lt_iff_lt]
    simp
  · simp
  · simp

section Realised

variable {D : DefectData.{u} 3} {S : StratifiedComplex D.Label 1}
  {M : BordismB.ClosedOrientedManifold 2} {T : TriangulationB M.carrier}
  {v : Fin T.numVertices → ℕ}

/-- A realised complex has a positive triangle. -/
theorem exists_positive_triangle (hT : IsRealisation S T v M.orientation 2) {s : Finset ℕ}
    (hs : s ∈ S.faces) (hs3 : s.card = 3) :
    ∃ i j k, IsTri S 1 (v i) (v j) (v k) ∧ HasSimplexSign T M.orientation ![i, j, k] 1 := by
  choose a ha using fun l => hT.2.2.2.1 s hs (Finset.mem_coe.2 (s.orderEmbOfFin_mem hs3 l))
  have hva : v ∘ a = s.orderEmbOfFin hs3 := funext ha
  have hs' : Finset.univ.image (v ∘ a) = s := by
    rw [hva, ← Finset.coe_inj]
    simp
  have h := hT.2.2.2.2 a (hva ▸ (s.orderEmbOfFin hs3).strictMono)
    ((hT.2.2.1 _).2 (by rwa [Finset.image_image, hs']))
  obtain ⟨i, j, k, rfl⟩ : ∃ i j k, a = ![i, j, k] :=
    ⟨a 0, a 1, a 2, funext fun x => by fin_cases x <;> rfl⟩
  have hmono : StrictMono (v ∘ ![i, j, k]) := hva ▸ (s.orderEmbOfFin hs3).strictMono
  have hij : v i < v j := hmono (a := 0) (b := 1) (by decide)
  have hjk : v j < v k := hmono (a := 1) (b := 2) (by decide)
  have he : Finset.univ.image (v ∘ ![i, j, k]) = {v i, v j, v k} := by
    rw [← Finset.image_image, image_vecCons_three, Finset.image_insert, Finset.image_insert,
      Finset.image_singleton]
  rw [he] at h
  obtain rfl := he.symm.trans hs'
  have ht : IsTri S (S.orient {v i, v j, v k}) (v i) (v j) (v k) :=
    ⟨by simp [hij.ne, hjk.ne, (hij.trans hjk).ne], hs, by
      simp [shuffleSign_singleton_right, Finset.filter_singleton, Finset.filter_insert,
        hij.not_gt, hjk.not_gt, (hij.trans hjk).not_gt]⟩
  rcases Int.units_eq_one_or (S.orient {v i, v j, v k}) with h1 | h1 <;> rw [h1] at ht h
  · exact ⟨i, j, k, ht, h⟩
  · exact ⟨i, k, j, ht.swap, h.swap⟩

/-- A chart of sign `1` preserves the orientation of a surface that the complex triangulates. -/
theorem homeomorphPreserves_realise [ConnectedSpace M.carrier]
    (hT : IsRealisation S T v M.orientation 2) {s : Finset ℕ} (hs : s ∈ S.faces) (hs3 : s.card = 3)
    {c : S.Space ≃ₜ OnePoint ℂ} (hc : HasChartSign c 1) (N : ℕ) :
    M.orientation.HomeomorphPreserves (BordismB.ClosedOrientedManifold.sphere 2).orientation
      ((FieldTheoryResults.RTDefect.realise hT).symm.trans (c.trans (rowChart N))) := by
  obtain ⟨i, j, k, ⟨hn, hf, ho⟩, hsign⟩ := exists_positive_triangle hT hs hs3
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  have ht : T.IsTriangle i j k := ⟨fun h => hn.1.1 (h ▸ rfl), fun h => hn.1.2 (h ▸ rfl),
    fun h => hn.2.1 (h ▸ rfl),
    (hT.2.2.1 _).2 (by simpa only [Finset.image_insert, Finset.image_singleton] using hf)⟩
  have hcard : ({v i, v j, v k} : Finset ℕ).card = 3 :=
    Finset.card_eq_three.2 ⟨_, _, _, hn.1.1, hn.1.2, hn.2.1, rfl⟩
  -- the triangle as the hull of its vertices
  have hm (l) : ![v i, v j, v k] l ∈ ({v i, v j, v k} : Finset ℕ) := by fin_cases l <;> simp
  let p (l : Fin 3) : S.Space := ⟨_, single_mem_points (mem_vertices_of_mem hf (hm l))⟩
  have hps (l) : S.support (p l).1 ⊆ {v i, v j, v k} := fun x hx => by
    by_contra hxs
    exact (Finset.mem_filter.1 hx).2
      (Pi.single_eq_of_ne (ne_of_mem_of_not_mem (hm l) hxs).symm _)
  have hdet : ((S.orient {v i, v j, v k} : ℤ) : ℝ) *
      frameDet {v i, v j, v k} hcard (fun l => (p l).1) = 1 := by
    have h := frameDet_triple hn.1.1 hn.1.2 hn.2.1 hcard fun l => (p l).1
    rw [mul_assoc, mul_eq_one_iff_eq_inv, Int.units_inv_eq_self] at ho
    rw [ho, h]
    refine (congrArg Matrix.det ?_).trans Matrix.det_one
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [p, Pi.single_apply, hn.1.1, hn.1.2, hn.2.1, Ne.symm hn.1.1, Ne.symm hn.1.2,
        Ne.symm hn.2.1]
  obtain ⟨Y, hY⟩ := exists_hullMap hf p hps
  have h₀ : frameDet {v i, v j, v k} hcard (fun l => (p l).1) ≠ 0 :=
    right_ne_zero_of_mul_eq_one hdet
  obtain ⟨hYc, hYi⟩ := hullMap_spec h₀ hY
  obtain ⟨z, hz, hcz⟩ : ∃ z ∈ openTriangle, c (Y z) ≠ ∞ := by
    have hi : (Y '' openTriangle).Infinite := Set.Infinite.image hYi
      (infinite_of_mem_nhds ⟨1 / 4, 1 / 4⟩ (isOpen_openTriangle.mem_nhds fun i => by
        fin_cases i <;> norm_num [weights]))
    obtain ⟨_, ⟨z, hz, rfl⟩, h⟩ := hi.exists_notMem_finite (Set.finite_singleton (c.symm ∞))
    exact ⟨z, hz, fun e => h (by rw [mem_singleton_iff, ← e, c.symm_apply_apply])⟩
  have hκ : IsOrientationPreservingAt (fun w => (c (Y w)).elim 0 id) z := by
    have h := hc hcard hf hps h₀ hY hz hcz
    rw [hdet, mul_one, one_mul, Complex.localSign] at h
    by_contra hn
    rw [if_neg hn] at h
    linarith
  -- the triangle in the surface
  let R : ℂ → EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  have hRw (w : ℂ) : R w 0 = w.re ∧ R w 1 = w.im := by
    simp [R, Complex.orthonormalBasisOneI_repr_apply]
  have hR (w : ℂ) (hw : w ∈ openTriangle) : R w ∈ openSimplex 2 := by
    rw [mem_openSimplex_two, (hRw w).1, (hRw w).2]
    have h0 := hw 0
    have h1 := hw 1
    have h2 := hw 2
    simp only [weights, Matrix.cons_val] at h0 h1 h2
    exact ⟨h1, h2, by linarith⟩
  have hφ (w : ℂ) (hw : w ∈ openTriangle) :
      FieldTheoryResults.RTDefect.realise hT (Y w) = T.triangleMap i j k (R w) := by
    refine T.ext_coord fun l => ?_
    rw [coord_triangleMap ht (mem_of_mem_nhds (cornerTriangle_mem_nhds_of_mem (hR w hw)))]
    have h1 : T.coord (FieldTheoryResults.RTDefect.realise hT (Y w)) l = (Y w).1 (v l) :=
      congrFun (congrArg Subtype.val (T.toHomeomorph.symm_apply_apply
        (FieldTheoryResults.RTDefect.readCoords hT (Y w)))) l
    obtain ⟨hi, hj, hk, hl⟩ := trianglePoint_apply ht (R w)
    have h2 (x : Fin T.numVertices) :
        (Pi.single (v x) 1 : ℕ → ℝ) (v l) = if l = x then 1 else 0 := by
      simp only [Pi.single_apply, hT.2.1.eq_iff]
    simp only [h1, hY w hw, Fin.sum_univ_three, weights, p, Matrix.cons_val, Pi.add_apply,
      Pi.smul_apply, h2, smul_eq_mul]
    rw [(hRw w).1, (hRw w).2] at hi
    rw [(hRw w).1] at hj
    rw [(hRw w).2] at hk
    by_cases h3 : l = i
    · subst h3
      simp [hi, ht.ne_ab, ht.ne_ac]
    by_cases h4 : l = j
    · subst h4
      simp [hj, h3, ht.ne_bc]
    by_cases h5 : l = k
    · subst h5
      simp [hk, h3, h4]
    simp [h3, h4, h5, hl l (by simp [h3, h4, h5])]
  have hopen : ∀ᶠ w in 𝓝 z, w ∈ openTriangle := isOpen_openTriangle.mem_nhds hz
  have hφz : Surface.PreservesOrientationAt M.orientation
      (fun w => FieldTheoryResults.RTDefect.realise hT (Y w)) z := by
    have h1 := (hasSimplexSign_iff_preservesAt ht hT.1).1 hsign (R z) (hR z hz)
    rw [if_pos rfl] at h1
    have h2 : MDifferentiableAt (𝓡 2) (𝓡 2) (T.triangleMap i j k) (R z) :=
      (contMDiffAt_triangleMap hT.1 ht (hR z hz)).mdifferentiableAt one_ne_zero
    have h3 : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) R z :=
      Complex.orthonormalBasisOneI.repr.differentiable.differentiableAt.mdifferentiableAt
    refine Surface.PreservesOrientationAt.congr
      (BordismPresentation.OneHoledTorus.preservesOrientationAt_of_preservesAt
        (f := T.triangleMap i j k ∘ R) (h2.comp z h3) ?_
        (h1.comp (BordismB.preserves_complexToEuclidean z) h2 h3)) ?_
    · filter_upwards [hopen] with w hw
      exact (contMDiffAt_triangleMap hT.1 ht (hR w hw)).continuousAt.comp
        Complex.orthonormalBasisOneI.repr.continuous.continuousAt
    · filter_upwards [hopen] with w hw
      exact (hφ w hw).symm
  refine homeomorphPreserves_of_preservesOrientationAt
    ((FieldTheoryResults.RTDefect.realise hT).continuous.continuousAt.comp (hYc.continuousAt hopen)) hφz
    (((preservesOrientationAt_rowChart N _).comp_right hκ).congr ?_)
  have hne : ∀ᶠ w in 𝓝 z, c (Y w) ≠ ∞ :=
    (c.continuous.continuousAt.comp (hYc.continuousAt hopen)).eventually
      (isClosed_singleton.isOpen_compl.mem_nhds hcz)
  filter_upwards [hne] with w hw
  simp only [Function.comp_apply, Homeomorph.trans_apply, Homeomorph.symm_apply_apply, coe_elim hw]

end Realised

end DefectTQFT.RTDefect

end
