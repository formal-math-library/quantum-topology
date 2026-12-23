/-
Triangulations of manifolds with labelled strata by isomorphic complexes.
-/
import Canon.Lemmas.DefectTQFT.Bord.Suspension
import Canon.Lemmas.DefectTQFT.SmoothBord.IsoOrientation
import Canon.Lemmas.DefectTQFT.SmoothBord.OpenSimplex
import Canon.Lemmas.DefectTQFT.SmoothBord.SameComplex
import Canon.Lemmas.DefectTQFT.SmoothBord.Triangulation

/-!
# Triangulations and isomorphisms of complexes

A complex that is piecewise linearly isomorphic to one that triangulates a manifold with labelled
smooth strata triangulates the same manifold, and likewise for bordisms.

## Main results

* `DefectTQFT.StratifiedComplex.IsLabelledTriangulation.trans_iso`
* `DefectTQFT.Prebordism.IsTriangulation.of_isoRelEnds`
-/

open Set Filter Topology SignedModel OrientedStratified

universe u v

namespace DefectTQFT

open StratifiedComplex

variable {n c d : ℕ} {L : Fin (n + 1) → Type v} {T : Type u} [TopologicalSpace T]
  {C : ∀ j, Set (Fin j → ℝ)} {K K' : StratifiedComplex L c} {S : Stratification C d T}
  {k : T → Σ i, L i} {h : K.Space ≃ₜ T}

/-- A complex that is isomorphic to one that triangulates a manifold triangulates it too. -/
theorem StratifiedComplex.IsLabelledTriangulation.trans_iso
    (hk : ∀ x, ∃ j, j + c = ((k x).1 : ℕ) ∧ x ∈ S.stratum j)
    (hh : K.IsLabelledTriangulation S k h) (e : StratifiedComplex.Iso K' K) :
    K'.IsLabelledTriangulation S k (e.toHomeomorph.trans h) := by
  have hl : ∀ x, K'.labelAt x = some (k (h (e.toHomeomorph x))) := fun x =>
    (e.labelAt_eq x).symm.trans (hh.labelAt_eq _)
  refine ⟨hl, fun {j s} hs hT x hx => ?_⟩
  have hmem : h (e.toHomeomorph x) ∈ S.stratum j := by
    obtain ⟨i, hi, hxi⟩ := hk (h (e.toHomeomorph x))
    obtain ⟨y, hy, hc⟩ := hT
    have h1 : K'.labelAt x = K'.label s := congrArg K'.label hx
    obtain rfl := Option.some_inj.1 (hy.symm.trans (h1.symm.trans (hl x)))
    rwa [show j = i by omega]
  obtain ⟨c, hc, hxc⟩ := (S.strataAtlas j).exists_mem_source ⟨_, hmem⟩
  have hp := hh.isPart hk j
  have hz : K'.support (e.symm.toHomeomorph (h.symm (h (e.toHomeomorph x)))).1 = s :=
    (congrArg (fun x : K'.Space => K'.support x.1) ((congrArg _ (h.symm_apply_apply _)).trans
      (e.toHomeomorph.symm_apply_apply x))).trans hx
  obtain ⟨g, hg⟩ := (hh.isOriented hc).comp_iso hp e.symm hs hT _ hxc hz
    ((hp.comp e.symm.toHomeomorph e.symm.labelAt_eq).mem_interior (by exact hz.symm ▸ hT) hxc)
  exact ⟨hmem, c, hc, hxc, g, hg⟩

/-- Whether a bordism of complexes triangulates a labelled stratified bordism depends on it only up
to isomorphism relative to the ends. -/
theorem Prebordism.IsTriangulation.of_isoRelEnds {m : ℕ} {D : DefectData.{v} n} {M N : DefectObj D}
    {X Y : LabelledClosed.{u} (Σ i, D.Label i) m} {W W' : Prebordism M N} {B : LabelledBord X Y}
    (hB : ∀ x, x ∈ B.strat.stratum (B.label x).1) {a : M.complex.Space ≃ₜ X.carrier}
    {b : N.complex.Space ≃ₜ Y.carrier} {f : W.complex.Space ≃ₜ B.carrier}
    (hf : W.IsTriangulation B a b f) (h : W.IsoRelEnds W') :
    ∃ g, W'.IsTriangulation B a b g := by
  obtain ⟨e, hin, hout⟩ := h
  have key {c : ℕ} {K : StratifiedComplex D.Label c} {r r' : ℕ → ℕ} (he : e.Fixes K.faces r r')
      (x : K.Space) {y : W.complex.Space} (hy : y.1 = markPoint r K.vertexFinset x.1) :
      (e.toHomeomorph y).1 = markPoint r' K.vertexFinset x.1 := by
    have hs := x.2.2.2.1
    have h0 : ∀ r, markPoint r K.vertexFinset x.1 = markPoint r (K.support x.1) x.1 := fun r =>
      markPoint_eq_of_subset (subset_vertexFinset hs) fun v _ hv =>
        eq_zero_of_support_subset x subset_rfl hv
    obtain ⟨z, hz, hez⟩ := he _ hs x.1 x.2.1 (sum_eq_one K x (subset_vertexFinset hs) subset_rfl)
    rw [h0, ← hez, show y = z from Subtype.ext (by rw [hy, hz, h0])]
  refine ⟨_, hf.toIsLabelledTriangulation.trans_iso (fun x => ⟨_, rfl, hB x⟩) e.symm,
    fun x => key hin x (hf.symm_in x), fun x => key hout x (hf.symm_out x)⟩

end DefectTQFT
