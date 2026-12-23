import Canon.Lemmas.ComplementaryLemmas.OperadOverL.SphereProduct
import Canon.Lemmas.FoundationalLemmas.ThomSectionSpectrum
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# The products of the sphere spectrum depend continuously on the isometry

For a compact Hausdorff family of isometries `Uⁿ → E` the products of points that depend on the
parameter form a continuous family: they are the values of a product in the spectrum of sections
over the family.

## Main statements

* `ComplementaryLemmas.Sphere.continuous_mul`: the continuity.
-/

universe u

open CategoryTheory CoordinateFree OnePoint Topology
open CoordinateFree.IndexingSet (mapIsometry piLevel)
open FoundationalLemmas (ThomSection.sections ThomSection.evalLevel)
open FoundationalLemmas.SphereLSpectrum (allLevels spherePrespectrum)
open FoundationalLemmas.ThomBundle (Bundle imageSpan)

noncomputable section

namespace ComplementaryLemmas.Sphere

/-- A map on `X⁺ × K`, based on `∞ × K`, restricts along the graph of `π : X → K` to a based map
on `X⁺`. -/
theorem continuous_graph {X K Z : Type*} [TopologicalSpace X] [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace Z] {f : OnePoint X × K → Z} (hf : Continuous f) {z₀ : Z}
    (h : ∀ k, f (∞, k) = z₀) {π : X → K} (hπ : Continuous π) :
    Continuous fun q : OnePoint X => q.elim z₀ fun x => f (OnePoint.some x, π x) := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  induction q using OnePoint.rec with
  | coe x =>
    rw [OnePoint.continuousAt_coe]
    exact (hf.comp (OnePoint.continuous_coe.prodMk hπ)).continuousAt
  | infty =>
    refine fun s hs => Filter.mem_map.2 ?_
    have hz : z₀ ∈ s := mem_of_mem_nhds hs
    filter_upwards [isCompact_univ.eventually_forall_of_forall_eventually
      (P := fun q k => f (q, k) ∈ s) fun k _ => hf.continuousAt ((h k).symm ▸ hs)] with q hq
    induction q using OnePoint.rec with
    | infty => exact hz
    | coe x => exact hq (π x) (Set.mem_univ _)

variable {U E E' : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] {P : Type u}
  [TopologicalSpace P] [CompactSpace P] [T2Space P]

/-- The unit of the sphere spectrum, as a section over a compact family of isometries. -/
theorem exists_unit_section (ξ : C(P, LinearIsometrySpace E' E)) :
    ∃ s : (ThomSection.sections ξ (sphere E)).obj.space zeroLevel, ∀ p,
      ThomSection.evalLevel ξ (sphere E) zeroLevel p s =
        point (mapIsometry (ξ p).toLinearIsometry zeroLevel) 0 := by
  let W := imageSpan ξ zeroLevel
  have : FiniteDimensional ℝ W.1 := W.2
  have hc : IsClosedEmbedding (Subtype.val : Bundle ξ zeroLevel W → P × W.1) :=
    (FoundationalLemmas.ThomBundle.isClosed_bundle ξ zeroLevel W).isClosedEmbedding_subtypeVal
  have hg : Continuous (OnePoint.map fun z : Bundle ξ zeroLevel W => z.1.2) := by
    refine OnePoint.continuous_map (continuous_snd.comp continuous_subtype_val) ?_
    rw [Filter.coclosedCompact_eq_cocompact, Filter.coclosedCompact_eq_cocompact]
    exact (isProperMap_iff_tendsto_cocompact.1
      (isProperMap_snd_of_compactSpace.comp hc.isProperMap)).2
  refine ⟨⟨⟨fun q => (spherePrespectrum (allLevels E)).toSpectrification.map W
      (OnePoint.map (fun z : Bundle ξ zeroLevel W => z.1.2) q),
    ((spherePrespectrum (allLevels E)).toSpectrification.map W).continuous.comp hg⟩,
      (spherePrespectrum (allLevels E)).toSpectrification.map_base W⟩, fun p => ?_⟩
  refine ((sphere E).property _ _
    (FoundationalLemmas.ThomBundle.map_le_imageSpan ξ zeroLevel p)).injective
    (Subtype.ext (ContinuousMap.ext fun w => ?_))
  refine (FoundationalLemmas.ThomSection.structureMap_evalLevel ξ (sphere E) zeroLevel p _
    w).trans ?_
  induction w using OnePoint.rec with
  | infty =>
    exact ((spherePrespectrum (allLevels E)).toSpectrification.map_base W).trans
      ((sphere E).obj.structureMap_infty _ _ _ _).symm
  | coe w => exact ((structureMap_point _ _ w).trans (congrArg (point W)
      (Subtype.ext (zero_add _)))).symm

/-- The value at `p` of a section, as a point of `Y`. -/
def value (ξ : C(P, LinearIsometrySpace E' E)) (Y : Spectrum.{u, u} (allLevels E)) (p : P)
    (z : LevelPoint (ThomSection.sections ξ Y).obj) : LevelPoint Y.obj :=
  LevelPoint.push (ξ p).toLinearIsometry
    (LevelPoint.map (FoundationalLemmas.ThomSection.eval ξ Y p) z)

/-- A continuous family of sections, evaluated on the diagonal and spread over the Thom space of the
complements, is continuous. -/
theorem continuous_diagonal (ξ : C(P, LinearIsometrySpace E' E)) {Y : Spectrum.{u, u} (allLevels E)}
    {V : allLevels E'} (z : C(P, (ThomSection.sections ξ Y).obj.space V)) {W : allLevels E}
    (hW : ∀ p, (mapIsometry (ξ p).toLinearIsometry V).1 ≤ W.1)
    {y : ∀ p, Y.obj.space (mapIsometry (ξ p).toLinearIsometry V)}
    (hy : ∀ p, value ξ Y p ⟨V, z p⟩ = ⟨_, y p⟩) :
    Continuous fun q : OnePoint (Bundle ξ V W) =>
      q.elim (Y.obj.base W) fun w => Y.obj.structureMap _ W (hW w.1.1)
        (y w.1.1, OnePoint.some ⟨w.1.2, w.1.2.2, w.2⟩) := by
  obtain rfl : (fun p => ThomSection.evalLevel ξ Y V p (z p)) = y :=
    funext fun p => sigma_mk_injective (hy p)
  have hS : (imageSpan ξ V).1 ≤ W.1 := iSup_le hW
  let F (p : P) : FoundationalLemmas.ThomSection.Maps ξ Y V W :=
    FoundationalLemmas.ThomSection.extend ξ Y hS (z p)
  have hF : Continuous F :=
    (FoundationalLemmas.ThomSection.extend ξ Y hS).continuous.comp z.continuous
  have hF' : Continuous fun q : OnePoint (Bundle ξ V W) × P => (F q.2).1 q.1 :=
    continuous_eval.comp ((continuous_subtype_val.comp (hF.comp continuous_snd)).prodMk
      continuous_fst)
  have hπ : Continuous fun w : Bundle ξ V W => w.1.1 :=
    continuous_fst.comp continuous_subtype_val
  refine (continuous_graph hF' (fun p => (F p).2) hπ).congr fun q => ?_
  induction q using OnePoint.rec with
  | infty => rfl
  | coe w => exact FoundationalLemmas.ThomSection.extend_apply ξ Y hS (z w.1.1) w

/-- The product of `n` points of the sphere spectrum, spread over the Thom space of the complements
of its levels, is continuous in the isometry and the points. -/
theorem continuous_mul {n : ℕ} (ξ : C(P, LinearIsometrySpace (PiLp 2 fun _ : Fin n => U) E))
    (V : Fin n → allLevels U) (x : C(P, ∀ i, (sphere U).obj.space (V i))) (W : allLevels E)
    (hW : ∀ p, (mapIsometry (ξ p).toLinearIsometry (piLevel V)).1 ≤ W.1)
    (y : ∀ p, (sphere E).obj.space (mapIsometry (ξ p).toLinearIsometry (piLevel V)))
    (hy : ∀ p, mul (ξ p).toLinearIsometry (fun i => ⟨V i, x p i⟩) = ⟨_, y p⟩) :
    Continuous fun q : OnePoint (Bundle ξ (piLevel V) W) =>
      q.elim ((sphere E).obj.base W) fun z => (sphere E).obj.structureMap _ W (hW z.1.1)
        (y z.1.1, OnePoint.some ⟨z.1.2, z.1.2.2, z.2⟩) := by
  obtain hP | ⟨⟨p₀⟩⟩ := isEmpty_or_nonempty P
  · have : IsEmpty (Bundle ξ (piLevel V) W) := ⟨fun z => hP.false z.1.1⟩
    refine continuous_const.congr (f := fun _ => (sphere E).obj.base W) fun q => ?_
    induction q using OnePoint.rec with
    | infty => rfl
    | coe z => exact isEmptyElim z
  obtain ⟨s, hs⟩ := exists_unit_section ξ
  obtain ⟨L, z, hz⟩ := exists_continuous_power (Z := ThomSection.sections ξ (sphere E))
    (i := summand) inner_summand
    (fun j => ⟨fun p => x p j, (continuous_apply j).comp x.continuous⟩) (List.nodup_finRange n)
    (ContinuousMap.const P s) fun _ _ _ => orthogonal_zeroLevel _
  obtain rfl : piLevel V = L :=
    (level_power _ _).symm.trans (congrArg Sigma.fst (hz p₀))
  refine continuous_diagonal ξ z hW fun p => Eq.trans ?_ (hy p)
  let f : ThomSection.sections ξ (sphere E) ⟶
      (Spectrum.pullback (ξ p).toLinearIsometry).obj (sphere E) :=
    ObjectProperty.homMk (FoundationalLemmas.ThomSection.eval ξ (sphere E) p)
  have hu : LevelPoint.map f.hom ⟨zeroLevel, s⟩ = unitPoint (ξ p).toLinearIsometry :=
    congrArg (Sigma.mk zeroLevel) (hs p)
  have h := map_power (i := summand) f (fun j => ⟨V j, x p j⟩) (List.finRange n) ⟨zeroLevel, s⟩
  rw [hu] at h
  exact (congrArg (value ξ (sphere E) p) (hz p).symm).trans
    (congrArg (LevelPoint.push (ξ p).toLinearIsometry) h)

end ComplementaryLemmas.Sphere
