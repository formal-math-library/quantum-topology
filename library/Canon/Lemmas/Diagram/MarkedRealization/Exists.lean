/-
Every marked diagram on a surface has a framed link, with any admissible cores.
-/
import Canon.Lemmas.Skein.MarkedReidemeister.Framed
import Canon.Lemmas.Skein.IsotopyExtension.Main
import Canon.Lemmas.Diagram.MarkedRealization.Core
import Canon.Lemmas.Diagram.MarkedRealization.Germ
import Canon.Lemmas.Diagram.MarkedRealization.ThinBand

/-!
# Every marked diagram has a framed link

Let `M` be an oriented three-manifold which is a smooth `I`-bundle with zero section over a
Hausdorff surface `F`, and `D` a marked diagram on `F`.

* `Diagram.MarkedDiagram.IsMarkedShadow.exists_isRealizationBand`: pairwise disjoint embedded
  closed curves in the interior of `M` of which `D` is a marked shadow are the cores of a family
  of bands which realises `D`: pairwise disjoint embedded annuli and Möbius bands whose
  projections to `F` are immersed, with the coordinates at the vertices which the definition of
  a framed link of `D` asks for.
* `Diagram.MarkedDiagram.IsRealizationBand.thinBand`: thinner bands realise the diagram too.
* `Diagram.MarkedDiagram.exists_isRealizationBand`: every marked diagram has a family of bands
  which realises it, hence a framed link (`Diagram.MarkedDiagram.isRealization_iff`).

Around each core there is a germ of a band with immersed shadow
(`Diagram.MarkedRealization.exists_contMDiff_bandGerm`), thin bands inside the germs are
pairwise disjoint and embedded (`Skein.exists_isTwistedBandFamily_thinBand`), and the
coordinates at the vertices are those of `Diagram.MarkedDiagram.exists_vertexChart`; the cores
for the existence are the lifts of `Diagram.MarkedDiagram.exists_cores`.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Diagram

namespace MarkedDiagram

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [T2Space F]
  [ChartedSpace H' F] [IsManifold J ∞ F] {n : ℕ}
  {D : MarkedDiagram J F n} {o : Manifold.Orientation I M} {p : M → F} {s : F → M}

/-- **Framed links with prescribed cores.**  Let `M` be an oriented three-manifold which is a
smooth `I`-bundle with zero section over a Hausdorff surface `F`, with projection `p`, and let
the marked diagram `D` on `F` be a marked shadow of the smooth closed curves `c i`, of period
`2π`, pairwise disjoint and embedded in the interior of `M`.  Then the curves `c i` are the
cores of a family of bands which realises `D`. -/
theorem IsMarkedShadow.exists_isRealizationBand {c : Fin n → ℝ → M}
    (hsh : D.IsMarkedShadow o p c) (hE : Module.finrank ℝ E = 3)
    (hE' : Module.finrank ℝ E' = 2) (hps : Manifold.IsIBundleWithZeroSection I J p s)
    (hc : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (c i)) (hper : ∀ i, Function.Periodic (c i) (2 * Real.pi))
    (hint : ∀ i u, I.IsInteriorPoint (c i u))
    (hinj : ∀ i j u t, c i u = c j t → SameParam i j u t) :
    ∃ b, IsRealizationBand D o p b ∧ ∀ i u, b i (u, 0) = c i u := by
  have hp : ContMDiff I J ∞ p := hps.contMDiff_proj
  have hpi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hfib : Skein.Fibred.IsFibred o p :=
    Skein.Fibred.isFibred_of_isIBundleWithZeroSection hE hE' hps o
  have hpc := hsh.1
  -- germs of bands with immersed shadow around the cores
  have himm : ∀ i t, Function.Injective (mfderiv 𝓘(ℝ, ℝ) J (fun t => p (c i t)) t) := by
    intro i t
    have e1 : (fun t => p (c i t)) = D i := funext (hpc i)
    rw [e1]
    have h2 : Function.Injective (mfderiv 𝓘(ℝ, ℝ) J (D i) t : ℝ →L[ℝ] E') :=
      Manifold.clm_real_injective_of_ne_zero (E := E') (f := mfderiv 𝓘(ℝ, ℝ) J (D i) t)
        (D.mfderiv_ne_zero' i t)
    exact h2
  have hgerm := fun i => Diagram.MarkedRealization.exists_contMDiff_bandGerm hE hE' o hps hpi
    (hc i) (hper i) (hint i) (himm i)
  choose G hG hGc hGper hGimm using hgerm
  obtain ⟨ε, hε, hband, hshadow⟩ := Skein.exists_isTwistedBandFamily_thinBand hG hGper
    (fun i j u u' h => hinj i j u u' (by rw [← hGc i u, ← hGc j u', h]))
    (fun i u => by rw [hGc]; exact hint i u) hp hGimm
  have hcore : ∀ i u, Skein.thinBand ε G i (u, 0) = c i u := fun i u => by
    rw [Skein.thinBand_apply, mul_zero, hGc]
  refine ⟨Skein.thinBand ε G, ⟨hband, fun i u => by rw [hcore, hpc], hshadow,
    fun i j u t h hne => ?_⟩, hcore⟩
  -- the coordinates at a vertex
  obtain ⟨e, ψ, hfc, hsrc⟩ := hfib (c i u) (hint i u)
  rw [hpc] at hsrc
  obtain ⟨Ψ, hΨ, hΨp, hΨo, hΨc⟩ := D.exists_vertexChart hc hint hpc hfc h hsrc
    (hsh.planeDet_mul_chartHeight_sub_pos hint hinj hfc h hne hsrc)
  refine ⟨Ψ, hΨ, hΨp, fun z _ => hΨo z, ?_⟩
  filter_upwards [hΨc] with τ hτ
  rw [hcore, hcore]
  exact hτ

omit [T2Space F] [IsManifold J ∞ F] in
/-- Thinner bands of a family of bands which realises a marked diagram realise the diagram. -/
theorem IsRealizationBand.thinBand {b : Fin n → ℝ × ℝ → M} (hb : IsRealizationBand D o p b)
    (hp : ContMDiff I J ∞ p) {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    IsRealizationBand D o p fun i q => b i (q.1, w * q.2) := by
  obtain ⟨h1, h2, h3, h4⟩ := hb
  refine ⟨h1.thinBand hw hw1, fun i u => ?_, fun i u t ht => ?_, fun i j u t h hne => ?_⟩
  · show p (b i (u, w * 0)) = D i u
    rw [mul_zero]
    exact h2 i u
  · have hcomp : (fun x : ℝ × ℝ => p (b i (x.1, w * x.2))) =
        fun x => p (b i (Skein.widthAffine 0 w x)) := by
      funext x
      simp [Skein.widthAffine]
    rw [hcomp]
    refine Skein.injective_mfderiv_comp_widthAffine (f := fun x => p (b i x))
      (hp.comp (h1.1 i)) 0 hw.ne' (u, t) ?_
    rw [Skein.widthAffine_apply, zero_add]
    exact h3 i u (w * t) ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
  · obtain ⟨Ψ, hΨ, hfib, hpres, hev⟩ := h4 i j u t h hne
    refine ⟨Ψ, hΨ, hfib, hpres, ?_⟩
    filter_upwards [hev] with τ hτ
    show Ψ !₂[τ, 0, 1] = b i (u + D.aheadSign i u * τ, w * 0) ∧
      Ψ !₂[0, τ, 0] = b j (t + D.aheadSign j t * τ, w * 0)
    rw [mul_zero]
    exact hτ

/-- **Every marked diagram is realised by a family of bands.**  Let `M` be an oriented
three-manifold which is a smooth `I`-bundle with zero section over a Hausdorff surface `F`, with
projection `p`.  Every marked diagram on `F` is realised by a family of bands in `M`. -/
theorem exists_isRealizationBand (hE : Module.finrank ℝ E = 3) (hE' : Module.finrank ℝ E' = 2)
    (o : Manifold.Orientation I M) (hps : Manifold.IsIBundleWithZeroSection I J p s)
    (D : MarkedDiagram J F n) : ∃ b, IsRealizationBand D o p b := by
  obtain ⟨c, hc, hper, hint, hinj, hsh⟩ := D.exists_cores hE hE' o hps
  obtain ⟨b, hb, -⟩ := hsh.exists_isRealizationBand hE hE' hps hc hper hint hinj
  exact ⟨b, hb⟩

end MarkedDiagram

end Diagram
