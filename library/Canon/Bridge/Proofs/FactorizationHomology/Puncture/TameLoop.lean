/-
The loop of the disc nearer to a puncture, in the tame planes of the punctured surface.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Puncture.CollarLoop
import Canon.Bridge.Proofs.FactorizationHomology.Smooth.SmoothModel
import Canon.Bridge.Proofs.FactorizationHomology.Smooth.CollarTwice
import Canon.Lemmas.FactorizationHomology.PunctureLift

/-!
# The loop near a puncture in tame planes

In the chart at the puncture the two planes of the loop are given by formulas smooth in the stage
of the shrinking, the angle and the point, so they are a tame family of the surface. A family of
planes of the punctured surface is tame as soon as it is after the inclusion, so the loop lifts to
a loop of tame planes at two planes attached one after the other along the collar, and the
morphism it gives is the lift of the loop of two discs.

## Main definitions

* `FactorizationHomology.Bridge.twoPlanesHom`: two copies of the plane as the family of two planes.

## Main results

* `FactorizationHomology.Bridge.TamePlanes.continuous_of_comp`.
* `FactorizationHomology.Bridge.Puncture.exists_tameLoop`: the loop at the two attached planes.
-/

open Set CategoryTheory Topology InfinityCat InfinityCat.OperadicNerve
open FactorizationHomology.IncreasingMap (mix bounded beyond)
open FactorizationHomology.Mfld2Op (farMap nearMap nearComponent twoPlanes twoNearLoop singleHom)
open Canon (DiscConfiguration)
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace FactorizationHomology.Bridge

universe u

open Disk2Op

variable {M N : Surface.{u} false} {r : ℕ}

/-- Planes read in an embedded plane are read the same after a morphism. -/
theorem planeRead_comp (j : M ⟶ N) {χ f : Surface.plane.{u} false ⟶ M} {v : ℂ}
    (hv : embeddedPlane f v ∈ range (embeddedPlane χ)) :
    planeRead (χ ≫ j) (f ≫ j) v = planeRead χ f v := by
  obtain ⟨z, hz⟩ := hv
  simp only [planeRead, Function.comp_apply, embeddedPlane_comp, ← hz]
  rw [← embeddedPlane_comp, embeddedPlaneChart_apply, embeddedPlaneChart_apply]

/-- A family of planes is tame when it is tame after a morphism. -/
theorem TamePlanes.continuous_of_comp [BoundarylessManifold M.corners M] {T : Type*}
    [TopologicalSpace T] (j : M ⟶ N) {F : T → TamePlanes M r} {G : T → TamePlanes N r}
    (hG : Continuous G) (h : ∀ t i, (F t).planes.1 i ≫ j = (G t).planes.1 i) : Continuous F := by
  have hp : Continuous fun t => (F t).planes := continuous_planesInto fun i =>
    (Surface.Hom.isOpenEmbedding j).isInducing.continuous_iff.2
      ((continuous_embeddedPlane (continuous_planes.comp hG) i).congr fun q => by
        simp only [Function.comp_apply, ← h, embeddedPlane_comp])
  refine continuous_iff.2 ⟨hp, fun χ i => ?_⟩
  refine ((continuousOn_fderiv_planeRead hG (χ ≫ j) i).mono ?_).congr fun q hq => ?_
  · rintro q ⟨z, hz⟩
    exact ⟨z, by rw [← h, embeddedPlane_comp, embeddedPlane_comp, hz]⟩
  refine Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem
    ((isOpen_preimage_range χ _).mem_nhds hq) fun v hv => ?_)
  rw [← h, planeRead_comp j hv]

theorem twoPlanesHom_injective (i : Fin 2) :
    Function.Injective ((Surface.forget.{u} false).map
      (Fin.cases (motive := fun i => Surface.plane.{u} false ⟶ twoPlanes.2 i) (𝟙 _)
        (Fin.cases (𝟙 _) fun k => k.elim0) i)) :=
  Surface.injective_forget_false_map _

/-- Two copies of the plane as the family of two planes. -/
def twoPlanesHom : planes.{u} 2 ⟶ twoPlanes :=
  Fam.Hom.ofIndexed (Y := twoPlanes) id
    (Fin.cases (motive := fun i => Surface.plane.{u} false ⟶ twoPlanes.2 i) (𝟙 _)
      (Fin.cases (𝟙 _) fun k => k.elim0))
    twoPlanesHom_injective fun _ _ h _ _ => Fam.sigma_mk_ne_of_fst h.ne _ _

/-- Two copies of the plane, to the two planes and to the discs beside a surface, are the two
planes of the discs. -/
theorem twoPlanesHom_discsHom {S : Surface.{u + 1} false} :
    twoPlanesHom ≫ Mfld2Op.discsHom S = twiceDiscs S := by
  refine Subtype.ext (funext fun i => ?_)
  refine (Fam.comp_apply _ _ i).trans ?_
  fin_cases i <;> exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Category.comp_id _)))

namespace Puncture

/-- The two planes of the loop in the coordinates of the chart, at a stage of the shrinking and an
angle. -/
def loopCoord : Fin 2 → (ℝ × ℝ) × ℂ → ℂ :=
  ![fun q => collarSector
      ⟨farMap q.2.re, (1 - q.1.1) * q.2.im + q.1.1 * bounded q.2.im⟩,
    fun q =>
      let w := Complex.exp ((-q.1.2 : ℝ) * Complex.I) * q.2
      Complex.exp (q.1.2 * Complex.I) * collarSector
        ⟨(1 - q.1.1) * beyond w.re + q.1.1 * nearMap w.re,
          (1 - q.1.1) * w.im + q.1.1 * bounded w.im⟩]

theorem contDiff_complexMk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : E → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) : ContDiff ℝ ∞ fun x => (⟨a x, b x⟩ : ℂ) :=
  Complex.equivRealProdCLM.symm.contDiff.comp (ha.prodMk hb)

theorem contDiff_collarSector : ContDiff ℝ ∞ collarSector := by
  have hre : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  exact contDiff_complexMk (hre.add (him.pow 2)).neg.exp.neg
    ((hre.add (him.pow 2)).neg.exp.mul (Real.contDiff_arctan.comp him))

theorem collarSector_ne_zero (w : ℂ) : collarSector w ≠ 0 := fun h => by
  have := congrArg Complex.re h
  simp [collarSector, Real.exp_ne_zero] at this

theorem contDiff_loopCoord (i : Fin 2) : ContDiff ℝ ∞ (loopCoord i) := by
  have hs : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℂ => q.1.1 := contDiff_fst.comp contDiff_fst
  have hθ : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℂ => q.1.2 := contDiff_snd.comp contDiff_fst
  have hexp : ∀ {a : (ℝ × ℝ) × ℂ → ℝ}, ContDiff ℝ ∞ a →
      ContDiff ℝ ∞ fun q => Complex.exp ((a q : ℂ) * Complex.I) := fun ha =>
    Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp ha).mul contDiff_const)
  have hmix : ∀ (a b : IncreasingMap) {f : (ℝ × ℝ) × ℂ → ℝ}, ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ fun q => (1 - q.1.1) * a (f q) + q.1.1 * b (f q) := fun a b _ hf =>
    ((contDiff_const.sub hs).mul (a.contDiff.comp hf)).add (hs.mul (b.contDiff.comp hf))
  fin_cases i
  · exact contDiff_collarSector.comp (contDiff_complexMk
      (farMap.contDiff.comp (Complex.reCLM.contDiff.comp contDiff_snd))
      (hmix IncreasingMap.id bounded (Complex.imCLM.contDiff.comp contDiff_snd)))
  · exact (hexp hθ).mul (contDiff_collarSector.comp (contDiff_complexMk
      (hmix beyond nearMap (Complex.reCLM.contDiff.comp ((hexp hθ.neg).mul contDiff_snd)))
      (hmix IncreasingMap.id bounded
        (Complex.imCLM.contDiff.comp ((hexp hθ.neg).mul contDiff_snd)))))

variable (e : Surface.plane.{u} false ⟶ M)

/-- The two planes of the loop near a puncture. -/
def loopPlanesAt (t : I) : PlanesInto M 2 :=
  ⟨nearPlane e (mix (LoopTime.shrink t) IncreasingMap.id bounded)
      (mix (LoopTime.shrink t) beyond nearMap) (LoopTime.angle t), by
    have hd := disjoint_range_iff.2 (Mfld2Op.nearComponent_ne e (Mfld2Op.nearDisjoint_loop t))
    intro i i' hii'
    fin_cases i <;> fin_cases i'
    exacts [absurd rfl hii', hd, hd.symm, absurd rfl hii']⟩

theorem embeddedPlane_loopPlanesAt (t : I) (i : Fin 2) (z : ℂ) :
    embeddedPlane ((loopPlanesAt e t).1 i) z =
      embeddedPlane e (loopCoord i ((LoopTime.shrink t, LoopTime.angle t), z)) := by
  fin_cases i
  · change embeddedPlane (Surface.planeProd farMap _ ≫ Surface.punctureMap ≫ e) z = _
    rw [embeddedPlane_planeProd, embeddedPlane_punctureMap]
    rfl
  · change embeddedPlane (Surface.planeRot _ ≫ Surface.planeProd _ _ ≫ Surface.punctureMap ≫
      Surface.planeRot _ ≫ e) z = _
    rw [embeddedPlane_planeRot, embeddedPlane_planeProd, embeddedPlane_punctureMap,
      embeddedPlane_planeRot]
    rfl

theorem continuous_loopPlanesAt :
    Continuous fun t : I => (⟨loopPlanesAt e t⟩ : TamePlanes M 2) := by
  have hφ : Continuous fun t : I => ((LoopTime.shrink t : ℝ), LoopTime.angle t) :=
    (continuous_subtype_val.comp (LoopTime.continuous_shrink.comp continuous_subtype_val)).prodMk
      (LoopTime.continuous_angle.comp continuous_subtype_val)
  have hc : ∀ i, Continuous fun q : I × ℂ =>
      loopCoord i (((LoopTime.shrink q.1 : ℝ), LoopTime.angle q.1), q.2) := fun i =>
    (contDiff_loopCoord i).continuous.comp ((hφ.comp continuous_fst).prodMk continuous_snd)
  refine continuous_induced_rng.2 ((continuous_planesInto fun i => ?_).prodMk
    (continuous_pi fun i => ContinuousMap.continuous_of_continuous_uncurry _ ?_))
  · exact ((isOpenEmbedding_embeddedPlane e).continuous.comp (hc i)).congr fun q =>
      (embeddedPlane_loopPlanesAt e q.1 i q.2).symm
  · have hd := continuous_fderiv_family (F := loopCoord i) hφ fun t z =>
      ((contDiff_loopCoord i).of_le (by simp)).contDiffAt
    refine ((planeTangent e).continuous.comp (((hc i).comp
      (f := fun q : I × ℂ × ℂ => (q.1, q.2.1)) (by fun_prop)).prodMk
        ((hd.comp (f := fun q : I × ℂ × ℂ => (q.1, q.2.1)) (by fun_prop)).clm_apply
          continuous_snd.snd))).congr fun q => ?_
    have hr : planeRead e ((loopPlanesAt e q.1).1 i) =
        fun z => loopCoord i (((LoopTime.shrink q.1 : ℝ), LoopTime.angle q.1), z) :=
      funext fun z => by
        rw [planeRead, Function.comp_apply, embeddedPlane_loopPlanesAt, embeddedPlaneChart_apply]
    refine ((planeTangent_eq (χ := e) (f := (loopPlanesAt e q.1).1 i) (v := q.2.1)
      ⟨_, (embeddedPlane_loopPlanesAt e q.1 i q.2.1).symm⟩ q.2.2).trans ?_).symm
    rw [hr]
    rfl

variable {M' : Surface.{u} false} {e} {j : M' ⟶ M} {c : Surface.plane.{u} false ⟶ M'}
  (hc : Surface.IsPlaneBesidePuncture e j c) (hp : Surface.IsProperAtEnd c)

include hc in
/-- The loop misses the puncture. -/
theorem range_loopPlanesAt_subset (t : I) (i : Fin 2) :
    range (Surface.Hom.toContinuousMap ((loopPlanesAt e t).1 i)) ⊆
      range (Surface.Hom.toContinuousMap j) := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨v, rfl⟩ : ∃ v, ModelDisk.ofPlane (planePoint v) = x :=
    ⟨planePoint.symm (ModelDisk.toPlane x),
      (congrArg ModelDisk.ofPlane (planePoint.apply_symm_apply _)).trans
        (ModelDisk.ofPlane_toPlane x)⟩
  refine hc.1.symm.subset fun hx => ?_
  have h0 : loopCoord i (((LoopTime.shrink t : ℝ), LoopTime.angle t), v) = 0 := by
    refine (isOpenEmbedding_embeddedPlane e).injective
      ((embeddedPlane_loopPlanesAt e t i v).symm.trans (hx.trans ?_))
    rw [embeddedPlane, map_zero]
    rfl
  fin_cases i <;> simp [loopCoord, collarSector_ne_zero] at h0

end Puncture

namespace Puncture

universe w

variable {M M' : Surface.{w + 1} false} {e : Surface.plane.{w + 1} false ⟶ M} {j : M' ⟶ M}
  {c : Surface.plane.{w + 1} false ⟶ M'} (hc : Surface.IsPlaneBesidePuncture e j c)
  (hp : Surface.IsProperAtEnd c)

include hc in
/-- The loop of the nearer plane round the puncture lifts to a loop of tame planes at two planes
attached one after the other. -/
theorem exists_tameLoop [BoundarylessManifold M'.corners M'] (y₀ : TamePlanes M' 0) :
    ∃ δ : Path ((DiscSystem.smooth M').pre (DiscConfiguration.relabel (Canon.swapFirst 0))
        (TamePlanes.attach c hp 1 (TamePlanes.attach c hp 0 y₀)))
      ((DiscSystem.smooth M').pre (DiscConfiguration.relabel (Canon.swapFirst 0))
        (TamePlanes.attach c hp 1 (TamePlanes.attach c hp 0 y₀))),
      ∀ t i, (δ t).planes.1 i ≫ j = (loopPlanesAt e t).1 i := by
  choose g hg using fun t i => Surface.exists_comp_eq_of_range_subset j ((loopPlanesAt e t).1 i)
    (range_loopPlanesAt_subset hc t i)
  have hd : ∀ t, Pairwise (Function.onFun Disjoint fun i =>
      range (Surface.Hom.toContinuousMap (g t i))) := fun t i i' hii' => by
    refine disjoint_range_iff.2 fun x x' he => disjoint_range_iff.1 ((loopPlanesAt e t).2 hii')
      x x' ?_
    simp only [← hg, Surface.Hom.toContinuousMap_comp, ContinuousMap.comp_apply, he]
  let F : I → TamePlanes M' 2 := fun t => ⟨⟨g t, hd t⟩⟩
  have hend : ∀ t : I, LoopTime.shrink t = 0 →
      (Real.cos (LoopTime.angle t) = 1 ∧ Real.sin (LoopTime.angle t) = 0) →
      (DiscSystem.smooth M').pre (DiscConfiguration.relabel (Canon.swapFirst 0))
        (TamePlanes.attach c hp 1 (TamePlanes.attach c hp 0 y₀)) = F t := fun t hs hθ =>
    TamePlanes.ext ((assocPlanesAt_one y₀ c hp).symm.trans (Subtype.ext (funext fun i =>
      Surface.hom_eq_of_comp_eq j ((congrArg (fun g : PlanesInto M' 2 => g.1 i ≫ j)
        ((nearStage_zero c).symm.trans (congrArg (nearStage c) hs.symm))).trans
          ((nearStage_comp hc _ hθ.1 hθ.2 i).trans (hg t i).symm)))))
  refine ⟨⟨⟨F, TamePlanes.continuous_of_comp j (continuous_loopPlanesAt e) fun t => hg t⟩,
    (hend 0 ?_ ?_).symm, (hend 1 ?_ ?_).symm⟩, fun t => hg t⟩
  · exact LoopTime.shrink_of_le le_rfl
  · simp [LoopTime.angle_of_le]
  · exact LoopTime.shrink_of_ge le_rfl
  · simp [LoopTime.angle_of_ge (show (2 : ℝ) / 3 ≤ 1 by norm_num)]

/-- Planes over the loop give the lift of the loop of two discs. -/
theorem toHom_of_comp {t : I} {g : PlanesInto M' 2}
    (hg : ∀ i, g.1 i ≫ j = (loopPlanesAt e t).1 i) {G : twoPlanes.{w + 1} ⟶ Mfld2Op.single M'}
    (hG : G ≫ singleHom j = twoNearLoop e t) : g.toHom = twoPlanesHom ≫ G := by
  refine Mfld2Op.eq_of_comp_singleHom j ?_
  rw [Category.assoc, hG]
  refine Subtype.ext (funext fun i => ?_)
  refine (Fam.comp_apply _ _ i).trans (Eq.trans ?_ (Fam.comp_apply _ _ i).symm)
  fin_cases i <;>
    exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq ((hg _).trans (Category.id_comp _).symm)))

end Puncture

end FactorizationHomology.Bridge

end
