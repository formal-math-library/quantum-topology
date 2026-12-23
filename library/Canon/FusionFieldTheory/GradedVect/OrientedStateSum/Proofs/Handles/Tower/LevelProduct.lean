/-
Products of a level of a height with an interval, joined along families of structures.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.Cells
import Canon.Lemmas.Tangle.Higher.PointIntervals

/-!
# Products over a level

A level `T = c` of a height on space times intervals of the last direction is a bordism in
`ℝ × ℝ³`. Linear maps to `ℝ³` injective on the tangent vectors of the level and the speed,
followed by frames of a bundle, are a structure on it, and continuous families of both join the
structures at their ends, also when the intervals move.

## Main definitions

* `FusionFieldTheory.levelProductGraph`: the graph of such a product.

## Main results

* `FusionFieldTheory.exists_levelProductEdge`: **two products over a level, joined.**
-/

open Bundle Module Set CategoryTheory Opposite Simplicial HigherBord
open scoped ContDiff

noncomputable section

namespace FusionFieldTheory

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]

/-- The graph of the product of the level `c` of a height with the intervals of the last
direction in the boxes: the vector `u` tangent to the level with the speed `τ` goes to the vector
with coordinates `A q (u, τ)` in the frame `e q`. -/
def levelProductGraph (T : EuclideanSpace ℝ (Fin 3) → ℝ) (c : ℝ) {L : Fin 3 → ℕ}
    (I : ∀ i, IntSimplex (L i) 0) {P : EuclideanSpace ℝ (Fin 3) → Prop}
    (A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3))
    (e : Subtype P → OrthonormalFrameB 3 E) :
    Set (GraphInf (EuclideanSpace ℝ (Fin 3)) E 3 0) :=
  {w | ∃ q u, ∃ t τ : ℝ, T q.1 = c ∧ fderiv ℝ T q.1 u = 0 ∧
    (![q.1 1, q.1 0, t], ExtSimplex.vertex 0) ∈ boxFamily I ∧
    w = ((Total.toInf ((fun _ => q.1 2, ![q.1 1, q.1 0, t], ExtSimplex.vertex 0) :
        Total 1 3 0), (extendZero 1 fun _ => u 2, ![u 1, u 0, τ])),
      (⟨(e q).proj, (e q).basis.repr.symm (A q.1 (u, τ))⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin 3)) E))}

variable {T : EuclideanSpace ℝ (Fin 3) → ℝ} {c : ℝ}

/-- **Two products over a level, joined.** When the level is regular in the boxes of the segment
of two families of intervals, submersive at their cuts and lies there over a bounded part `P` of
space, continuous families of injective linear maps and of frames over `P` give a vertex over
either family with the structure at the end of the families, and the two share a component. -/
theorem exists_levelProductEdge (hT : ContDiff ℝ ∞ T) {L : Fin 3 → SimplexCategory}
    (I I' : ∀ i, IntSimplex (L i).len 0) {P : EuclideanSpace ℝ (Fin 3) → Prop}
    (hP : Bornology.IsBounded {q | P q})
    (hmem : ∀ x : Total 1 3 1, x.2 ∈ boxFamily (fun i => (I i).segment (I' i)) →
      T (heightSpace 1 x.toAmbient) = c → P (heightSpace 1 x.toAmbient))
    (hreg : ∀ q, P q → T q = c → fderiv ℝ T q ≠ 0)
    (hcut : ∀ x : Total 1 3 1, x.2 ∈ boxFamily (fun i => (I i).segment (I' i)) →
      T (heightSpace 1 x.toAmbient) = c → ∀ i j,
      ((I i).segment (I' i)).a j x.2.2 ≤ x.2.1 i → x.2.1 i ≤ ((I i).segment (I' i)).b j x.2.2 →
      ∃ u : EuclideanSpace ℝ (Fin 3), fderiv ℝ T (heightSpace 1 x.toAmbient) u ≠ 0 ∧
        ∀ i', i ≤ i' → ![u 1, u 0, 0] i' = 0)
    (A : ℝ → EuclideanSpace ℝ (Fin 3) →
      (EuclideanSpace ℝ (Fin 3) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)))
    (hA : Continuous fun z : (ℝ × EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3) × ℝ) =>
      A z.1.1 z.1.2 z.2)
    (hAinj : ∀ s q, P q → T q = c → ∀ u τ, fderiv ℝ T q u = 0 → A s q (u, τ) = 0 →
      u = 0 ∧ τ = 0)
    (e : C(ℝ × Subtype P, OrthonormalFrameB 3 E)) :
    ∃ p p' : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj (op L)) _⦋0⦌,
      p.1.1 = I ∧ p.1.2 0 = levelProductGraph T c I (fun q => A 0 q) (fun q => e (0, q)) ∧
      p'.1.1 = I' ∧ p'.1.2 0 = levelProductGraph T c I' (fun q => A 1 q) (fun q => e (1, q)) ∧
      SSet.π₀.mk p = SSet.π₀.mk p' := by
  classical
  let B := ((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj (op L)
  let I₁ : ∀ i, IntSimplex (L i).len 1 := fun i => (I i).segment (I' i)
  let F : Ambient 1 3 1 → ℝ := fun v => T (heightSpace 1 v) - c
  let par : Ambient 1 3 1 → ℝ := fun v => v.2.2 1
  have hpar : Continuous par :=
    (continuous_apply (1 : Fin 2)).comp (continuous_snd.comp continuous_snd)
  have hF : ContDiff ℝ ∞ F := (hT.comp (heightSpace 1).contDiff).sub contDiff_const
  have hdF : ∀ (y : Ambient 1 3 1) (v : (Fin 1 → ℝ) × (Fin 3 → ℝ)),
      fderiv ℝ F y (v.1, v.2, 0) = fderiv ℝ T (heightSpace 1 y) (heightProjection v) :=
    fun y v => by
    have h : HasFDerivAt F _ y :=
      (((hT.differentiable (by simp)) _).hasFDerivAt.comp y (heightSpace 1).hasFDerivAt).sub_const c
    rw [h.fderiv]
    simp [heightSpace]
  have hlift : ∀ u : EuclideanSpace ℝ (Fin 3),
      heightProjection (fun _ => u 2, ![u 1, u 0, 0]) = u := fun u => by
    ext i
    fin_cases i <;> simp [heightProjection]
  have hzero : ∀ x : Total 1 3 1, F x.toAmbient = 0 → T (heightSpace 1 x.toAmbient) = c :=
    fun x h => sub_eq_zero.1 h
  have hamb : Continuous fun x : Total 1 3 1 => heightSpace 1 x.toAmbient :=
    (heightSpace 1).continuous.comp (continuous_fst.prodMk ((continuous_fst.comp
      continuous_snd).prodMk (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))
  let proj : (Fin 1 → ℝ) × (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) × ℝ :=
    heightProjection.prod
      ((ContinuousLinearMap.proj 2).comp (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) _))
  obtain ⟨σ, hσI, -, hσ⟩ := exists_equationSimplex hF I₁ (by
      have hp : Continuous fun q : EuclideanSpace ℝ (Fin 3) => (fun _ : Fin 1 => q 2) :=
        continuous_pi fun _ => by fun_prop
      refine (hP.isCompact_closure.image hp).isBounded.subset ?_
      rintro _ ⟨x, ⟨h1, h2⟩, rfl⟩
      refine ⟨_, subset_closure (hmem x h1 (hzero x h2)), funext fun i => ?_⟩
      obtain rfl : i = 0 := Fin.fin_one_eq_zero i
      simp [heightSpace, heightProjection, Total.toAmbient])
    (fun x h1 h2 => by
      obtain ⟨u, hu⟩ : ∃ u, fderiv ℝ T (heightSpace 1 x.toAmbient) u ≠ 0 := by
        by_contra h
        push Not at h
        exact hreg _ (hmem x h1 (hzero x h2)) (hzero x h2) (ContinuousLinearMap.ext h)
      exact ⟨fun _ => u 2, ![u 1, u 0, 0], by rwa [hdF x.toAmbient (fun _ => u 2, _), hlift]⟩)
    (fun x h1 h2 i j h3 h4 => by
      obtain ⟨u, hu, hu'⟩ := hcut x h1 (hzero x h2) i j h3 h4
      exact ⟨fun _ => u 2, ![u 1, u 0, 0], hu',
        by rwa [hdF x.toAmbient (fun _ => u 2, _), hlift]⟩)
    (fun y => (A (par y) (heightSpace 1 y)).comp proj)
    (hA.comp (((hpar.comp continuous_fst).prodMk
      ((heightSpace 1).continuous.comp continuous_fst)).prodMk
        (proj.continuous.comp continuous_snd)))
    (fun x h1 h2 v hv h => by
      rw [hdF] at hv
      obtain ⟨hu, hτ⟩ := hAinj _ _ (hmem x h1 (hzero x h2)) (hzero x h2) _ _ hv h
      have h3 := fun i => congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w i) hu
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · obtain rfl : i = 0 := Fin.fin_one_eq_zero i
        simpa [heightProjection] using h3 2
      · fin_cases i
        · simpa [heightProjection] using h3 1
        · simpa [heightProjection] using h3 0
        · exact hτ)
    (e.comp ⟨fun x => (par x.1.toAmbient, ⟨_, hmem x.1 x.2.1 (hzero x.1 x.2.2)⟩),
      (hpar.comp ((continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))).comp
          continuous_subtype_val)).prodMk ((hamb.comp continuous_subtype_val).subtype_mk _)⟩)
  let q : B _⦋1⦌ := ⟨(I₁, fun _ => σ.graphInf), ⟨1, fun _ => ⟨σ, hσI, rfl⟩⟩,
    fun β β' h => absurd (Subsingleton.elim (α := Fin 1) β β') h⟩
  -- the structure at a vertex
  have hend : ∀ (k : Fin 2) (J : ∀ i, IntSimplex (L i).len 0), (∀ i j,
      (I₁ i).a j (ExtSimplex.vertex k) = (J i).a j (ExtSimplex.vertex 0) ∧
        (I₁ i).b j (ExtSimplex.vertex k) = (J i).b j (ExtSimplex.vertex 0)) →
      GraphInf.map (fun _ : Fin 1 => k) ⁻¹' σ.graphInf =
        levelProductGraph T c J (fun p => A ((ExtSimplex.vertex k).1 1) p)
          (fun p => e ((ExtSimplex.vertex k).1 1, p)) := by
    intro k J hJ
    have hco : ∀ (x : Total 1 3 1) i, x.2.1 i =
        ![(heightSpace 1 x.toAmbient) 1, (heightSpace 1 x.toAmbient) 0, x.2.1 2] i := fun x i => by
      fin_cases i <;> simp [heightSpace, heightProjection, Total.toAmbient]
    have hbox : ∀ x : Total 1 3 1, x.2.2 = ExtSimplex.vertex k → (x.2 ∈ boxFamily I₁ ↔
        (![(heightSpace 1 x.toAmbient) 1, (heightSpace 1 x.toAmbient) 0, x.2.1 2],
          ExtSimplex.vertex 0) ∈ boxFamily J) := by
      intro x hx
      refine forall_congr' fun i => ?_
      rw [hx, (hJ i _).1, (hJ i _).2, hco x i]
    have hval : ∀ {z z' : ℝ × Subtype P} (d : EuclideanSpace ℝ (Fin 3) × ℝ), z = z' →
        (⟨(e z).proj, (e z).basis.repr.symm (A z.1 z.2.1 d)⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 3)) E) =
          ⟨(e z').proj, (e z').basis.repr.symm (A z'.1 z'.2.1 d)⟩ := fun d h => by rw [h]
    rw [hσ]
    refine Set.ext fun w => ⟨?_, ?_⟩
    · rintro ⟨x, v, hv, hw⟩
      have hx : x.1.2.2 = ExtSimplex.vertex k := by
        have := congrArg (fun z : GraphInf (EuclideanSpace ℝ (Fin 3)) E 3 1 => z.1.1.2.2) hw
        exact this.symm.trans (by
          show ExtSimplex.map _ w.1.1.2.2 = _
          rw [Subsingleton.elim w.1.1.2.2 (ExtSimplex.vertex 0), ExtSimplex.map_vertex])
      have hpx : par x.1.toAmbient = (ExtSimplex.vertex k).1 1 := by
        show x.1.2.2.1 1 = _
        rw [hx]
      rw [hdF] at hv
      refine ⟨⟨_, hmem x.1 x.2.1 (hzero x.1 x.2.2)⟩, heightProjection v, x.1.2.1 2, v.2 2,
        hzero x.1 x.2.2, hv, (hbox _ hx).1 x.2.1, ?_⟩
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · refine Prod.ext ((congrArg (fun z : GraphInf (EuclideanSpace ℝ (Fin 3)) E 3 1 => z.1.1.1)
          hw).trans (congrArg (extendZero 1) (funext fun i => ?_))) (Prod.ext ((congrArg
            (fun z : GraphInf (EuclideanSpace ℝ (Fin 3)) E 3 1 => z.1.1.2.1) hw).trans
              (funext fun i => hco x.1 i)) (Subsingleton.elim _ _))
        obtain rfl : i = 0 := Fin.fin_one_eq_zero i
        simp [heightSpace, heightProjection, Total.toAmbient]
      · refine (congrArg (fun z : GraphInf (EuclideanSpace ℝ (Fin 3)) E 3 1 => z.1.2) hw).trans ?_
        refine Prod.ext (congrArg (extendZero 1) (show v.1 = fun _ => heightProjection v 2 from
          funext fun i => ?_)) (show v.2 = ![heightProjection v 1, heightProjection v 0, v.2 2]
          from funext fun i => ?_)
        · obtain rfl : i = 0 := Fin.fin_one_eq_zero i
          simp [heightProjection]
        · fin_cases i <;> simp [heightProjection]
      · exact (congrArg (fun z : GraphInf (EuclideanSpace ℝ (Fin 3)) E 3 1 => z.2) hw).trans
          (hval (heightProjection v, v.2 2) (Prod.ext hpx rfl))
    · rintro ⟨p, u, t, τ, hTp, hu, hb, rfl⟩
      let y : Total 1 3 1 := (fun _ => p.1 2, ![p.1 1, p.1 0, t],
        ExtSimplex.map (fun _ : Fin 1 => k) (ExtSimplex.vertex 0))
      have hy : heightSpace 1 y.toAmbient = p.1 := by
        ext i
        fin_cases i <;> simp [y, heightSpace, heightProjection, Total.toAmbient]
      have hy0 : F y.toAmbient = 0 := by simp [F, hy, hTp]
      have hyb : y.2 ∈ boxFamily I₁ :=
        (hbox y (ExtSimplex.map_vertex _ _)).2 (by rw [hy]; exact hb)
      have hpy : par y.toAmbient = (ExtSimplex.vertex k).1 1 :=
        congrArg (fun s : ExtSimplex 1 => s.1 1) (ExtSimplex.map_vertex _ _)
      have hproj : proj (fun _ => u 2, ![u 1, u 0, τ]) = (u, τ) := by
        refine Prod.ext ?_ rfl
        ext i
        fin_cases i <;> simp [proj, heightProjection]
      refine ⟨⟨y, hyb, hy0⟩, (fun _ => u 2, ![u 1, u 0, τ]), ?_, Prod.ext rfl ?_⟩
      · rw [hdF, hy]
        refine Eq.trans (congrArg _ ?_) hu
        exact congrArg Prod.fst hproj
      · let z : ℝ × Subtype P :=
          (par y.toAmbient, ⟨heightSpace 1 y.toAmbient, hmem y hyb (hzero y hy0)⟩)
        exact (hval (z' := z) (u, τ) (Prod.ext hpy.symm (Subtype.ext hy.symm))).trans (congrArg
          (fun d => (⟨(e z).proj, (e z).basis.repr.symm (A z.1 z.2.1 d)⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin 3)) E)) hproj.symm)
  have h01 : (ExtSimplex.vertex (0 : Fin 2)).1 1 = 0 ∧
      (ExtSimplex.vertex (1 : Fin 2)).1 1 = 1 := by
    simp [ExtSimplex.vertex]
  have hI₁ : ∀ (i : Fin 3) j,
      ((I₁ i).a j (ExtSimplex.vertex 0) = (I i).a j (ExtSimplex.vertex 0) ∧
        (I₁ i).b j (ExtSimplex.vertex 0) = (I i).b j (ExtSimplex.vertex 0)) ∧
      ((I₁ i).a j (ExtSimplex.vertex 1) = (I' i).a j (ExtSimplex.vertex 0) ∧
        (I₁ i).b j (ExtSimplex.vertex 1) = (I' i).b j (ExtSimplex.vertex 0)) := fun i j => by
    simp [I₁, IntSimplex.segment, ExtSimplex.vertex]
  refine ⟨B.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op q,
    B.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op q,
    funext fun i => IntSimplex.segment_spatial_zero _ _, ?_,
    funext fun i => IntSimplex.segment_spatial_one _ _, ?_, ?_⟩
  · exact (hend 0 I fun i j => (hI₁ i j).1).trans (by rw [h01.1])
  · exact (hend 1 I' fun i j => (hI₁ i j).2).trans (by rw [h01.2])
  · have hδ : ∀ k : Fin 2, SimplexCategory.δ (k.rev) = SimplexCategory.const ⦋0⦌ ⦋1⦌ k := fun k =>
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by
        fin_cases k <;> fin_cases i <;> rfl))
    have h₀ : B.δ 1 q = B.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op q := by
      rw [← hδ 0]
      rfl
    have h₁ : B.δ 0 q = B.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op q := by
      rw [← hδ 1]
      rfl
    exact SSet.π₀.sound (SSet.Edge.mk (X := B) q h₀ h₁)

end FusionFieldTheory
