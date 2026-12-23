/-
The split path of a regular path is regular for the model of a stabilised diagram.
-/
import Canon.Lemmas.FloerAnalysis.CONT.HatRegular
import Canon.Lemmas.FloerAnalysis.REG.TorusChart.Diagram
import Canon.Lemmas.FloerAnalysis.Stab.GlueRegular
import Canon.Lemmas.FloerAnalysis.Stab.ModelSplit

/-!
# Regular split paths on the model of a stabilised diagram

When the cut-off is one near the crossing of the two new circles, a split path is regular for the
hat complex of the model as soon as the path is regular for that of the diagram: the discs of the
classes that avoid the basepoints are old discs with the crossing added (Ozsváth–Szabó, the proof
of Theorem 10.1).

## Main results

* `FloerAnalysis.Stab.exists_crossingCoord_model`: the coordinate at the crossing.
* `FloerAnalysis.Stab.isHatRegular_model`: regularity for the model.
-/

open Set Metric Topology SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerAnalysis.Stab

variable {D : PointedDiagram} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}

/-- An angle is `0` at the unit alone. -/
theorem arg_div_one_eq_zero_iff (v : Circle) : ((v / 1 : Circle) : ℂ).arg = 0 ↔ v = 1 := by
  rw [div_one]
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  rw [← Circle.exp_arg v, h, Circle.exp_zero]

include hc in
/-- The angles about the crossing of the two new circles of the model form a crossing coordinate
inside a given neighbourhood. -/
theorem exists_crossingCoord_model {O : Set (ModelSurface c)} (hO : IsOpen O)
    (hcO : newMap c (AngleTorus.mk 1 1) ∈ O) :
    ∃ φ, IsCrossingCoord φ (torusBand c) (range (newMap c ∘ torusLower))
      (range (newMap c ∘ torusUpper)) (newMap c (AngleTorus.mk 1 1)) ∧ φ.source ⊆ O := by
  set y₀ := AngleTorus.mk (1 : Circle) 1 with hy₀
  have hy : y₀ ∈ (newMap c).source := torusCircles_subset_source c hc (Or.inl ⟨1, rfl⟩)
  have hW : newMap c y₀ ∈ torusBand c :=
    newMap_mem_torusBand c hc (mk_notMem_torusCoord_source 1).1
  refine ⟨((newMap c).symm.trans (chartAt ℂ y₀)).restrOpen (O ∩ torusBand c)
    (hO.inter (isOpen_torusBand c)),
    { mem_source := ?_
      apply_self := ?_
      source_subset := fun p hp => hp.2.2
      contMDiffOn := ?_
      contMDiffOn_symm := ?_
      mem_left_iff := ?_
      mem_right_iff := ?_ }, fun p hp => hp.2.1⟩
  · refine ⟨⟨(newMap c).map_source hy, ?_⟩, hcO, hW⟩
    show (newMap c).symm (newMap c y₀) ∈ (chartAt ℂ y₀).source
    rw [(newMap c).left_inv hy]
    exact mem_chart_source ℂ y₀
  · show chartAt ℂ y₀ ((newMap c).symm (newMap c y₀)) = 0
    rw [(newMap c).left_inv hy, hy₀, AngleTorus.chartAt_mk_apply]
    simp
  · exact (contMDiffOn_chart (I := 𝓘(ℂ)) (n := ω) (x := y₀)).comp
      (ContMDiffOn.mono (contMDiffOn_newMap c).2
        (show (((newMap c).symm.trans (chartAt ℂ y₀)).restrOpen (O ∩ torusBand c)
          (hO.inter (isOpen_torusBand c))).source ⊆ _ from fun p hp => hp.1.1))
      fun p hp => hp.1.2
  · exact (contMDiffOn_newMap c).1.comp
      (ContMDiffOn.mono (contMDiffOn_chart_symm (I := 𝓘(ℂ)) (n := ω) (x := y₀))
        (show (((newMap c).symm.trans (chartAt ℂ y₀)).restrOpen (O ∩ torusBand c)
          (hO.inter (isOpen_torusBand c))).target ⊆ _ from fun z hz => hz.1.1))
      fun z hz => hz.1.2
  all_goals
    rintro p ⟨⟨hp, -⟩, -⟩
    obtain ⟨u, v, hys, rfl⟩ : ∃ u v, AngleTorus.mk u v ∈ (newMap c).source ∧
        newMap c (AngleTorus.mk u v) = p :=
      ⟨_, _, (newMap c).map_target hp, (newMap c).right_inv hp⟩
  · show _ ↔ (chartAt ℂ y₀ ((newMap c).symm (newMap c (AngleTorus.mk u v)))).im = 0
    rw [(newMap c).left_inv hys, hy₀, AngleTorus.chartAt_mk_apply]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, mul_zero, add_zero, zero_add, arg_div_one_eq_zero_iff]
    refine ⟨?_, by rintro rfl; exact ⟨u, rfl⟩⟩
    rintro ⟨t, ht⟩
    exact (congrArg Prod.snd
      ((newMap c).injOn (torusCircles_subset_source c hc (Or.inl ⟨t, rfl⟩)) hys ht)).symm
  · show _ ↔ (chartAt ℂ y₀ ((newMap c).symm (newMap c (AngleTorus.mk u v)))).re = 0
    rw [(newMap c).left_inv hys, hy₀, AngleTorus.chartAt_mk_apply]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, mul_zero, add_zero, sub_self, arg_div_one_eq_zero_iff]
    refine ⟨?_, by rintro rfl; exact ⟨v, rfl⟩⟩
    rintro ⟨t, ht⟩
    exact (congrArg Prod.fst
      ((newMap c).injOn (torusCircles_subset_source c hc (Or.inr ⟨t, rfl⟩)) hys ht)).symm

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {A : AnalyticData D}
  {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {χ : ModelSurface c → ℝ}

/-- **A split path of a regular path is regular for the model**, when its cut-off is one near the
crossing of the new circles. -/
theorem isHatRegular_model (hp : 2 < p) (hp' : p ≠ ⊤) (hJ : A.IsPath J)
    (h : IsSplitPair (oldPiece c) (torusBand c) (range (newMap c ∘ torusLower))
      (range (newMap c ∘ torusUpper)) (newMap c (AngleTorus.mk 1 1)) (range ∘ D.lower)
      (range ∘ D.upper) D.w J (range ∘ (modelDiagram D c hc hdis).lower)
      (range ∘ (modelDiagram D c hc hdis).upper) (modelDiagram D c hc hdis).w
      (splitPath (oldPiece c) (isOpen_torusBand c) (disjoint_oldPiece_torusBand c) χ J))
    (hχ1 : ∀ᶠ e in 𝓝 (newMap c (AngleTorus.mk 1 1)), χ e = 1)
    (hold : D.IsHatRegular p J) :
    (modelDiagram D c hc hdis).IsHatRegular p
      (splitPath (oldPiece c) (isOpen_torusBand c) (disjoint_oldPiece_torusBand c) χ J) := by
  obtain ⟨φ, hφ, hφO⟩ := exists_crossingCoord_model (hc := hc) (O := interior {e | χ e = 1})
    isOpen_interior (mem_interior_iff_mem_nhds.2 hχ1)
  obtain ⟨J₀, ⟨-, -, -, hVd, -, -, hg⟩, -⟩ := A.exists_isNearlySymmetric
  intro x y ψ hψ
  obtain ⟨x, rfl⟩ := (modelGenerator hc hdis).surjective x
  obtain ⟨y, rfl⟩ := (modelGenerator hc hdis).surjective y
  intro v hv hne
  refine h.isRegularDisc_of_isWFree hp hp' hφ
    (fun z hz => TorusChart.exists_straightening_lower A.toNearlySymmetricData hJ hz)
    (fun z hz => TorusChart.exists_straightening_upper A.toNearlySymmetricData hJ hz)
    (K := fun s e z => Scaling.scaleToI (χ e) (Scaling.modelMap (J s z))) ?_ ?_ x.2.1 y.2.1
    (fun ψ hψ u hu hne => hold x y ψ hψ u hu hne) hψ hv hne
  · intro s _ q hq v τ
    exact splitPath_apply (oldPiece c) (isOpen_torusBand c) (disjoint_oldPiece_torusBand c)
      (contMDiffOn_oldPiece c).1 (contMDiffOn_oldPiece c).2 (χ := χ) (J := J) s
      (x := q.1) (e := q.2) ((mem_splitChart_source _ _ _).2 hq) v τ
  · intro s hs q hq z _
    have hq1 : χ q = 1 := interior_subset (s := {e | χ e = 1}) (hφO hq)
    show Scaling.scaleToI (χ q) (Scaling.modelMap (J s z)) = J s z
    rw [hq1]
    exact Scaling.scaleToI_one (ContinuousLinearMap.ext fun v => hJ.1.1 s hs z v)
      (isUnit_scaling hVd hg hJ hs (t := 1) ⟨zero_le_one, le_rfl⟩ z).1

end FloerAnalysis.Stab
