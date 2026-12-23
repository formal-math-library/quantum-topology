/-
The graphs of a family of heights as an edge of bordisms.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.Retime

/-!
# Families of heights

The graphs of a smooth family of heights, with the parameter retimed by the step, are a
one-simplex of bordisms over intervals that may move.  Its two vertices are the graphs of the two
heights at the ends with the coordinates of space as frames, and a face without points of the
family in its box is empty.

## Main definitions

* `FusionFieldTheory.heightFamilyEquation`: the equation of the graphs.
* `FusionFieldTheory.heightGraphIn`: the graph of a height in boxes with its frames.

## Main results

* `FusionFieldTheory.exists_heightFamilyEdge`: the edge with its vertices.
* `FusionFieldTheory.map_heightGraphIn`, `FusionFieldTheory.eq_of_heightGraphIn`: faces and
  degeneracies of a vertex which is a graph of a height are graphs of it, and the intervals
  determine it.
-/

open Bundle Module Set CategoryTheory Opposite Simplicial HigherBord
open scoped ContDiff

noncomputable section

namespace FusionFieldTheory

/-- The equation of the graphs of a family of heights. -/
def heightFamilyEquation (T : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (v : Ambient 1 3 1) : ℝ :=
  v.2.1 2 - T (retimeStep v) (heightSpace 1 v)

variable {T : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}

/-- The derivative of the equation of a family of heights on a vertical vector. -/
theorem fderiv_heightFamilyEquation (hT : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => T p.1 p.2)
    (y : Ambient 1 3 1) (v : (Fin 1 → ℝ) × (Fin 3 → ℝ)) :
    fderiv ℝ (heightFamilyEquation T) y (v.1, v.2, 0) =
      v.2 2 - fderiv ℝ (T (retimeStep y)) (heightSpace 1 y) (heightProjection v) := by
  let G : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ := fun p => T p.1 p.2
  have hG : HasFDerivAt G (fderiv ℝ G (retimeStep y, heightSpace 1 y))
      (retimeStep y, heightSpace 1 y) := ((hT.differentiable (by simp)) _).hasFDerivAt
  have hs : HasFDerivAt retimeStep
      ((deriv Real.smoothTransition (y.2.2 1)) • coordS 1 3 1 1) y :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
      |>.comp_hasFDerivAt y (coordS 1 3 1 1).hasFDerivAt
  have hpart : HasFDerivAt (T (retimeStep y))
      ((fderiv ℝ G (retimeStep y, heightSpace 1 y)).comp
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 3)))) (heightSpace 1 y) := by
    have h : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => (retimeStep y, q))
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 3))) (heightSpace 1 y) :=
      hasFDerivAt_prodMk_right _ _
    exact hG.comp (heightSpace 1 y) h
  have h : HasFDerivAt (heightFamilyEquation T) _ y :=
    (coordT 1 3 1 2).hasFDerivAt.sub
      (hG.comp (f := fun v : Ambient 1 3 1 => (retimeStep v, heightSpace 1 v)) y
        (hs.prodMk (heightSpace 1).hasFDerivAt))
  rw [h.fderiv, hpart.fderiv]
  simp [heightSpace]

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]

/-- The graph of a height in boxes with the coordinates of space as frames. -/
def heightGraphIn (T₀ : EuclideanSpace ℝ (Fin 3) → ℝ) {K : Fin 3 → ℕ}
    (I : ∀ i, IntSimplex (K i) 0)
    (e : EuclideanSpace ℝ (Fin 3) → OrthonormalFrameB 3 E) :
    Set (GraphInf (EuclideanSpace ℝ (Fin 3)) E 3 0) :=
  {w | ∃ q u, (heightPoint T₀ q).2 ∈ boxFamily I ∧
    w = ((Total.toInf (heightPoint T₀ q), (extendZero 1 fun _ => u 2, heightTangent T₀ q u)),
      (⟨(e q).proj, (e q).basis.repr.symm u⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E))}

variable [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]

/-- **The edge of a family of heights.** If the points of the family in the boxes are bounded
and submersive to the free coordinates at every cut, its graphs are an edge of bordisms: the
vertices are the graphs of the two heights at the ends, and a face with no points of the family
in its box is empty. -/
theorem exists_heightFamilyEdge
    (hT : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => T p.1 p.2)
    {L : Fin 3 → SimplexCategory} (I : ∀ i, IntSimplex (L i).len 1) {R : ℝ}
    (hR : ∀ x : Total 1 3 1, x.2 ∈ boxFamily I → heightFamilyEquation T x.toAmbient = 0 →
      ‖heightSpace 1 x.toAmbient‖ ≤ R)
    (hcut : ∀ x : Total 1 3 1, x.2 ∈ boxFamily I → heightFamilyEquation T x.toAmbient = 0 →
      ∀ i j, (I i).a j x.2.2 ≤ x.2.1 i → x.2.1 i ≤ (I i).b j x.2.2 →
      ∃ u : EuclideanSpace ℝ (Fin 3),
        fderiv ℝ (T (retimeStep x.toAmbient)) (heightSpace 1 x.toAmbient) u ≠ 0 ∧
          ∀ i', i ≤ i' → ![u 1, u 0, 0] i' = 0)
    (e : C(EuclideanSpace ℝ (Fin 3), OrthonormalFrameB 3 E)) :
    ∃ σ : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj (op L)) _⦋1⦌,
      σ.1.1 = I ∧
      (∀ k : Fin 2,
        ((((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj (op L)).map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ k).op σ).1.2 0 =
            heightGraphIn (T (k : ℕ)) (fun i => (I i).spatial fun _ : Fin 1 => k) e) ∧
      ∀ {L' : Fin 3 → SimplexCategory} (g : L' ⟶ L),
        (∀ x : Total 1 3 1, x.2 ∈ boxFamily I → heightFamilyEquation T x.toAmbient = 0 →
          x.2 ∉ boxFamily fun i => (I i).reindex (g i).toOrderHom) →
        ((((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map g.op).app
          (op ⦋1⦌) σ).1.2 0 = ∅ := by
  have hF : ContDiff ℝ ∞ (heightFamilyEquation T) :=
    (coordT 1 3 1 2).contDiff.sub
      (hT.comp (f := fun v : Ambient 1 3 1 => (retimeStep v, heightSpace 1 v))
        (contDiff_retimeStep.prodMk (heightSpace 1).contDiff))
  have hco : ∀ x : Total 1 3 1, x.1 0 = heightSpace 1 x.toAmbient 2 ∧
      x.2.1 0 = heightSpace 1 x.toAmbient 1 ∧ x.2.1 1 = heightSpace 1 x.toAmbient 0 := fun x =>
    ⟨rfl, rfl, rfl⟩
  obtain ⟨σ, hσI, -, hσ⟩ := exists_equationSimplex hF I
    ((Metric.isBounded_closedBall (x := (0 : Fin 1 → ℝ)) (r := R)).subset (by
      rintro _ ⟨x, ⟨h1, h2⟩, rfl⟩
      rw [mem_closedBall_zero_iff, Pi.norm_def]
      refine le_trans ?_ (hR x h1 h2)
      rw [← Pi.norm_def, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro i
      obtain rfl : i = 0 := Fin.fin_one_eq_zero i
      exact PiLp.norm_apply_le (heightSpace 1 (Total.toAmbient x)) 2))
    (fun x _ _ => ⟨0, ![0, 0, 1], by
      rw [fderiv_heightFamilyEquation hT x.toAmbient (0, ![0, 0, 1]),
        show heightProjection ((0 : Fin 1 → ℝ), ![(0 : ℝ), 0, 1]) = 0 by
          ext i
          fin_cases i <;> simp [heightProjection]]
      simp⟩)
    (fun x h1 h2 i j h3 h4 => by
      obtain ⟨u, hu, hu'⟩ := hcut x h1 h2 i j h3 h4
      refine ⟨fun _ => u 2, ![u 1, u 0, 0], hu', ?_⟩
      rw [fderiv_heightFamilyEquation hT x.toAmbient (fun _ => u 2, ![u 1, u 0, 0])]
      rw [show heightProjection (fun _ => u 2, ![u 1, u 0, 0]) = u by
        ext i
        fin_cases i <;> simp [heightProjection]]
      simpa using hu)
    (fun _ => heightProjection) (heightProjection.continuous.comp continuous_snd)
    (fun x _ _ v hv h => by
      rw [fderiv_heightFamilyEquation hT, h, map_zero, sub_zero] at hv
      have h3 := fun i => congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w i) h
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · obtain rfl : i = 0 := Fin.fin_one_eq_zero i
        simpa [heightProjection] using h3 2
      · fin_cases i
        · simpa [heightProjection] using h3 1
        · simpa [heightProjection] using h3 0
        · exact hv)
    (e.comp ⟨fun x => heightSpace 1 x.1.toAmbient,
      (heightSpace 1).continuous.comp ((continuous_fst.prodMk ((continuous_fst.comp
        continuous_snd).prodMk (continuous_subtype_val.comp (continuous_snd.comp
          continuous_snd)))).comp continuous_subtype_val)⟩)
  refine ⟨⟨(I, fun _ => σ.graphInf), ⟨1, fun _ => ⟨σ, hσI, rfl⟩⟩,
    fun β β' h => absurd (Subsingleton.elim (α := Fin 1) β β') h⟩, rfl, fun k => ?_,
    fun {L'} g hg => ?_⟩
  · refine (congrArg (fun G => GraphInf.map (fun _ : Fin 1 => k) ⁻¹' G) hσ).trans
      (Set.ext fun w => ?_)
    have hk : Real.smoothTransition
        ((ExtSimplex.map (fun _ : Fin 1 => k) (ExtSimplex.vertex (0 : Fin 1))).1 1) =
          ((k : ℕ) : ℝ) := by
      rw [ExtSimplex.map_vertex]
      fin_cases k <;> simp [ExtSimplex.vertex]
    have hbox : ∀ t : Fin 3 → ℝ,
        (t, ExtSimplex.map (fun _ : Fin 1 => k) (ExtSimplex.vertex 0)) ∈ boxFamily I ↔
          (t, ExtSimplex.vertex 0) ∈ boxFamily fun i => (I i).spatial fun _ : Fin 1 => k :=
      fun t => Iff.rfl
    constructor
    · rintro ⟨x, v, hv, hw⟩
      have hx : x.1.2.2 = ExtSimplex.map (fun _ : Fin 1 => k) (ExtSimplex.vertex 0) := by
        have := congrArg (fun z : GraphInf (EuclideanSpace ℝ (Fin 3)) E 3 1 => z.1.1.2.2) hw
        exact this.symm.trans (congrArg (ExtSimplex.map fun _ : Fin 1 => k)
          (Subsingleton.elim _ _))
      have hφ : retimeStep x.1.toAmbient = ((k : ℕ) : ℝ) := by
        show Real.smoothTransition (x.1.2.2.1 1) = _
        rw [hx, hk]
      have ht : x.1.2.1 2 = T ((k : ℕ) : ℝ) (heightSpace 1 x.1.toAmbient) := by
        have h := x.2.2
        simp only [heightFamilyEquation, hφ] at h
        exact sub_eq_zero.1 h
      have hpt : x.1.2.1 = (heightPoint (T ((k : ℕ) : ℝ)) (heightSpace 1 x.1.toAmbient)).2.1 := by
        funext i
        fin_cases i
        exacts [(hco x.1).2.1, (hco x.1).2.2, ht]
      refine ⟨heightSpace 1 x.1.toAmbient, heightProjection v, ?_, ?_⟩
      · have h := x.2.1
        rw [show x.1.2 = (x.1.2.1, x.1.2.2) from rfl, hx, hpt] at h
        exact (hbox _).1 h
      rw [fderiv_heightFamilyEquation hT, hφ, sub_eq_zero] at hv
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · have h1 := congrArg (fun z : GraphInf (EuclideanSpace ℝ (Fin 3)) E 3 1 => z.1.1.1) hw
        have h2 := congrArg (fun z : GraphInf (EuclideanSpace ℝ (Fin 3)) E 3 1 => z.1.1.2.1) hw
        refine Prod.ext (h1.trans (congrArg (extendZero 1) (funext fun i => ?_)))
          (Prod.ext (h2.trans hpt) (Subsingleton.elim _ _))
        obtain rfl : i = 0 := Fin.fin_one_eq_zero i
        exact (hco x.1).1
      · refine (congrArg (fun z : GraphInf (EuclideanSpace ℝ (Fin 3)) E 3 1 => z.1.2) hw).trans ?_
        refine Prod.ext (congrArg (extendZero 1) (show v.1 = fun _ => heightProjection v 2 from
          funext fun i => ?_)) (show v.2 = heightTangent _ _ (heightProjection v) from
          funext fun i => ?_)
        · obtain rfl : i = 0 := Fin.fin_one_eq_zero i
          simp [heightProjection]
        · fin_cases i <;> simp [heightTangent, heightProjection]
          simpa [heightProjection] using hv
      · exact congrArg (fun z : GraphInf (EuclideanSpace ℝ (Fin 3)) E 3 1 => z.2) hw
    · rintro ⟨q, u, hb, rfl⟩
      let y : Total 1 3 1 := ((heightPoint (T ((k : ℕ) : ℝ)) q).1,
        (heightPoint (T ((k : ℕ) : ℝ)) q).2.1,
        ExtSimplex.map (fun _ : Fin 1 => k) (ExtSimplex.vertex 0))
      have hy : heightSpace 1 y.toAmbient = q := by
        ext i
        fin_cases i <;> simp [y, heightPoint, heightSpace, heightProjection, Total.toAmbient]
      have hyφ : retimeStep y.toAmbient = ((k : ℕ) : ℝ) := hk
      have hy0 : heightFamilyEquation T y.toAmbient = 0 := by
        simp only [heightFamilyEquation, hy, hyφ]
        simp [y, heightPoint, Total.toAmbient]
      refine ⟨⟨y, (hbox _).2 hb, hy0⟩, (fun _ => u 2, heightTangent (T ((k : ℕ) : ℝ)) q u), ?_,
        Prod.ext rfl ?_⟩
      · rw [fderiv_heightFamilyEquation hT, hy, hyφ, heightProjection_heightTangent]
        simp [heightTangent]
      · dsimp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, GraphInf.map]
        rw [heightProjection_heightTangent]
        exact congrArg (fun f : OrthonormalFrameB 3 E =>
          (⟨f.proj, f.basis.repr.symm u⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E))
          (congrArg e hy).symm
  · refine eq_empty_iff_forall_notMem.2 fun z hz => ?_
    obtain ⟨hz1, hz2⟩ := hz
    obtain ⟨x, v, -, hw⟩ := hσ.subset hz1
    have h : z.1.1.2 = x.1.2 :=
      congrArg (fun z : GraphInf (EuclideanSpace ℝ (Fin 3)) E 3 1 => z.1.1.2) hw
    exact hg x.1 x.2.1 x.2.2 (h ▸ hz2)

variable {T₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
  {e : EuclideanSpace ℝ (Fin 3) → OrthonormalFrameB 3 E}
  {L L' : Fin 3 → SimplexCategory}
  {p : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj (op L)) _⦋0⦌}

/-- A selection of intervals of a vertex which is a graph of a height is the graph in them. -/
theorem map_heightGraphIn (g : L' ⟶ L) (hp : p.1.2 0 = heightGraphIn T₀ p.1.1 e) :
    ((((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map g.op).app
        (op ⦋0⦌) p).1.2 0 =
      heightGraphIn T₀ ((((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map
        g.op).app (op ⦋0⦌) p).1.1 e := by
  show p.1.2 0 ∩ {z | z.1.1.2 ∈ boxFamily fun i => (p.1.1 i).reindex (g i).toOrderHom} =
    heightGraphIn T₀ (fun i => (p.1.1 i).reindex (g i).toOrderHom) e
  rw [hp]
  ext z
  constructor
  · rintro ⟨⟨q, u, -, rfl⟩, hb⟩
    exact ⟨q, u, hb, rfl⟩
  · rintro ⟨q, u, hb, rfl⟩
    refine ⟨⟨q, u, fun i => ?_, rfl⟩, hb⟩
    exact ⟨((p.1.1 i).a_mono _ _ (Fin.zero_le _) _).trans_lt (hb i).1,
      (hb i).2.trans_le ((p.1.1 i).b_mono _ _ (Fin.le_last _) _)⟩

/-- The intervals determine a vertex which is the graph of a height. -/
theorem eq_of_heightGraphIn
    {p' : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj (op L)) _⦋0⦌}
    (hp : p.1.2 0 = heightGraphIn T₀ p.1.1 e) (hp' : p'.1.2 0 = heightGraphIn T₀ p'.1.1 e)
    (hI : p.1.1 = p'.1.1) : p = p' :=
  Subtype.ext (Prod.ext hI (funext fun β => by
    obtain rfl : β = 0 := Fin.fin_one_eq_zero β
    rw [hp, hp', hI]))

omit [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E] in
/-- The graph over a band of space whose points lie in the boxes is the graph in the boxes. -/
theorem heightGraph_eq_heightGraphIn {K : Fin 3 → ℕ} (I : ∀ i, IntSimplex (K i) 0)
    (hbox : ∀ q, (I 2).a 0 (ExtSimplex.vertex 0) < T₀ q →
      T₀ q < (I 2).b (Fin.last _) (ExtSimplex.vertex 0) → ∀ i : Fin 3, i ≠ 2 →
      (I i).a 0 (ExtSimplex.vertex 0) < ![q 1, q 0, T₀ q] i ∧
        ![q 1, q 0, T₀ q] i < (I i).b (Fin.last _) (ExtSimplex.vertex 0))
    (f : C(EuclideanSpace ℝ (Fin 3), OrthonormalFrameB 3 E)) :
    heightGraph T₀ (f.comp ⟨Subtype.val, continuous_subtype_val⟩ :
        C({q : EuclideanSpace ℝ (Fin 3) // (I 2).a 0 (ExtSimplex.vertex 0) < T₀ q ∧
          T₀ q < (I 2).b (Fin.last _) (ExtSimplex.vertex 0)}, OrthonormalFrameB 3 E)) =
      heightGraphIn T₀ I f := by
  ext z
  constructor
  · rintro ⟨⟨q, hq⟩, u, rfl⟩
    refine ⟨q, u, fun i => ?_, rfl⟩
    by_cases hi : i = 2
    · subst hi
      exact hq
    · exact hbox q hq.1 hq.2 i hi
  · rintro ⟨q, u, hb, rfl⟩
    exact ⟨⟨q, hb 2⟩, u, rfl⟩

end FusionFieldTheory
