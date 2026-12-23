/-
Motions of framed arcs inside good bands.
-/
import Canon.Bridge.Proofs.Skein.Marked.Parts
import Canon.Bridge.Proofs.Skein.Marked.Normals
import Canon.Bridge.Proofs.Skein.Marked.LoopReparam
import Canon.Bridge.Proofs.Skein.Marked.Ramp
import Canon.Lemmas.Jordan.Arc
import Canon.Other.Proofs.Lemmas.Analysis.ImplicitSolution
import Canon.Other.Proofs.Lemmas.Skein.Stated.EndTime
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Motions of framed arcs inside good bands

A smooth family of curves in good bands which run forwards from end to end, framed transversally,
is a motion of framed arcs.  Two lines of levels with normals and with the same end points are
joined by such motions, and so are a line of levels in one parametrisation of a band and the line
of levels in another which runs through the same points.

## Main results

* `Skein.MarkedBridge.arcMove_of_graphs`
* `Skein.MarkedBridge.exists_moves_of_normals`
* `Skein.MarkedBridge.exists_moves_of_transition`
-/

noncomputable section

open Set Function Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  {B : Set F} {K : Set (F × ℝ)} {m : ℕ} {g : Fin m → ℝ × ℝ → F × ℝ}

/-- Pairwise disjoint good bands with horizontal ends inside a set. -/
structure IsGoodBands (K : Set (F × ℝ)) {m : ℕ} (g : Fin m → ℝ × ℝ → F × ℝ) : Prop where
  band : ∀ j, IsRectBand (𝓡∂ 2) (g j)
  horizontal : ∀ j, ∀ p ∈ bandRect, ∀ q ∈ bandRect, p.1 = q.1 → p.1 = 0 ∨ p.1 = 1 →
    (g j p).2 = (g j q).2
  good : ∀ j, IsGood (g j)
  disjoint : Pairwise (Disjoint on fun j => g j '' bandRect)
  subset : ∀ j, g j '' bandRect ⊆ K

theorem endTime_eq (b : Bool) : endTime b = 0 ∨ endTime b = 1 := by cases b <;> simp [endTime]

/-- A graph runs forwards with unit speed. -/
theorem derivWithin_fst_graph {ρ : ℝ → ℝ} (hρ : ContDiffOn ℝ ∞ ρ (Icc 0 1)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (derivWithin (fun x => (x, ρ x)) (Icc 0 1) t).1 = 1 := by
  have h : HasDerivWithinAt (fun x => (x, ρ x)) ((1 : ℝ), derivWithin ρ (Icc 0 1) t) (Icc 0 1) t :=
    ((hasDerivAt_id' t).hasDerivWithinAt).prodMk
      (hρ.differentiableOn (by simp) t ht).hasDerivWithinAt
  rw [h.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]

variable [IsManifold (𝓡∂ 2) ∞ F]

/-- **A family of curves running forwards in good bands, framed transversally, is a motion of
arcs.** -/
theorem arcMove_of_graphs (hg : IsGoodBands K g) {p : Fin m → ℝ × ℝ → ℝ × ℝ}
    {X : Fin m → ℝ × ℝ → Vec3}
    (hp : ∀ j, ContDiffOn ℝ ∞ (p j) (Icc 0 1 ×ˢ Icc 0 1))
    (hm : ∀ j, MapsTo (p j) (Icc 0 1 ×ˢ Icc 0 1) bandRect)
    (hX : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞
      (fun z => (⟨g j (p j z), X j z⟩ : FramedPoint F)) (Icc 0 1 ×ˢ Icc 0 1))
    (hpos : ∀ j, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      0 < (derivWithin (fun x => p j (u, x)) (Icc 0 1) t).1)
    (hend : ∀ j, ∀ u ∈ Icc (0 : ℝ) 1, ∀ b, (p j (u, endTime b)).1 = endTime b)
    (hB : ∀ j, ∀ u ∈ Icc (0 : ℝ) 1, ∀ b, (g j (p j (u, endTime b))).1 ∈ B)
    (hind : ∀ j, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
      ![(derivWithin (fun x => p j (u, x)) (Icc 0 1) t).1 • bandVel (g j) (p j (u, t)) +
        (derivWithin (fun x => p j (u, x)) (Icc 0 1) t).2 • bandAcross (g j) (p j (u, t)),
        X j (u, t)])
    (hv : ∀ j, ∀ u ∈ Icc (0 : ℝ) 1, ∀ b, ∃ c > (0 : ℝ), X j (u, endTime b) = (0, c))
    {A A' : Fin m → ℝ → FramedPoint F}
    (hA : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (A j t).proj = g j (p j (0, t)) ∧ (A j t).vector = X j (0, t))
    (hA' : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      (A' j t).proj = g j (p j (1, t)) ∧ (A' j t).vector = X j (1, t)) :
    ArcMove B K A A' := by
  have hline : ∀ u ∈ Icc (0 : ℝ) 1,
      MapsTo (fun x : ℝ => ((u, x) : ℝ × ℝ)) (Icc 0 1) (Icc 0 1 ×ˢ Icc 0 1) :=
    fun u hu x hx => ⟨hu, hx⟩
  have hγ : ∀ j, ∀ u ∈ Icc (0 : ℝ) 1, ContDiffOn ℝ ∞ (fun x => p j (u, x)) (Icc 0 1) :=
    fun j u hu => (hp j).comp (contDiff_const.prodMk contDiff_id).contDiffOn (hline u hu)
  have hmono : ∀ j, ∀ u ∈ Icc (0 : ℝ) 1, StrictMonoOn (fun x => (p j (u, x)).1) (Icc 0 1) := by
    intro j u hu
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (hγ j u hu).continuousOn.fst fun x hx => ?_
    rw [interior_Icc] at hx
    have h1 : HasDerivWithinAt (fun y => (p j (u, y)).1)
        (derivWithin (fun y => p j (u, y)) (Icc 0 1) x).1 (Icc 0 1) x :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt x
      (((hγ j u hu).differentiableOn (by simp)) x (Ioo_subset_Icc_self hx)).hasDerivWithinAt
    rw [(h1.hasDerivAt (Icc_mem_nhds hx.1 hx.2)).deriv]
    exact hpos j u hu x (Ioo_subset_Icc_self hx)
  refine ⟨fun j z => ⟨g j (p j z), X j z⟩, hX,
    fun u hu => ⟨fun j => ?_, fun i j s hs t ht h => ?_, fun j t ht => ?_, fun j t ht => ?_,
      fun j b => ?_, fun j b => hB j u hu b, fun j b => ?_, fun j t ht => ?_,
      fun j b => hv j u hu b⟩,
    fun j t ht => (framedPoint_ext (hA j t ht).1 (hA j t ht).2).symm,
    fun j t ht => (framedPoint_ext (hA' j t ht).1 (hA' j t ht).2).symm⟩
  · exact (hX j).comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn (hline u hu)
  · have hpi := hm i (hline u hu hs)
    have hpj := hm j (hline u hu ht)
    obtain rfl : i = j := by
      by_contra hne
      exact Set.disjoint_left.1 (hg.disjoint hne) (mem_image_of_mem _ hpi) ⟨_, hpj, h.symm⟩
    exact ⟨rfl, (hmono i u hu).injOn hs ht (congrArg Prod.fst ((hg.band i).injOn hpi hpj h))⟩
  · exact hg.subset j (mem_image_of_mem _ (hm j (hline u hu ht)))
  · have hpt := hm j (hline u hu (Ioo_subset_Icc_self ht))
    refine ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint _).resolve_right fun hbd => ?_
    have h01 := ((hg.band j).boundary_iff _ hpt).1 (TangleStack.mem_boundary_prod_real_iff.2 hbd)
    have hl := hmono j u hu (left_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self ht) ht.1
    have hr := hmono j u hu (Ioo_subset_Icc_self ht) (right_mem_Icc.2 zero_le_one) ht.2
    have e0 := hend j u hu false
    have e1 := hend j u hu true
    simp only [endTime, cond_false, cond_true] at e0 e1 hl hr
    rcases h01 with h | h <;> linarith
  · exact TangleStack.mem_boundary_prod_real_iff.1 (((hg.band j).boundary_iff _
      (hm j (hline u hu (endTime_mem b)))).2 (by rw [hend j u hu b]; exact endTime_eq b))
  · have hpt := hm j (hline u hu (endTime_mem b))
    have he : (p j (u, endTime b)).1 = 0 ∨ (p j (u, endTime b)).1 = 1 := by
      rw [hend j u hu b]; exact endTime_eq b
    show (arcVelocity (fun x => g j (p j (u, x))) (endTime b)).1 0 ≠ 0
    rw [arcVelocity_comp (hg.band j).smooth (hγ j u hu)
      (fun x hx => hm j (hline u hu hx)) (endTime_mem b)]
    simp only [Prod.fst_add, Prod.smul_fst, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      (bandAcross_end (hg.band j) (hg.horizontal j) hpt he).1, mul_zero, add_zero]
    exact mul_ne_zero (hpos j u hu _ (endTime_mem b)).ne' (hg.good j _ hpt he)
  · show LinearIndependent ℝ ![arcVelocity (fun x => g j (p j (u, x))) t, X j (u, t)]
    rw [arcVelocity_comp (hg.band j).smooth (hγ j u hu) (fun x hx => hm j (hline u hu hx)) ht]
    exact hind j u hu t ht

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- A curve of levels which runs forwards is transversal, in its band, to every normal. -/
theorem linearIndependent_forwards {A A' X : Vec3} (h : LinearIndependent ℝ ![A, A', X])
    {v : ℝ × ℝ} (hv : 0 < v.1) : LinearIndependent ℝ ![v.1 • A + v.2 • A', X] := by
  simpa using linearIndependent_plane h (v := v) (w := 0) (z := 1)
    (fun e => hv.ne' (congrArg Prod.fst e)) (Or.inr one_ne_zero)

/-- Along every line of levels there is a normal as soon as there is one along some line. -/
theorem exists_isNormal_along [T2Space F] [CompactSpace F] (o : ManifoldOrientation (𝓡∂ 2) F)
    {h : ℝ × ℝ → F × ℝ} (hb : IsRectBand (𝓡∂ 2) h)
    (hh : ∀ p ∈ bandRect, ∀ q ∈ bandRect, p.1 = q.1 → p.1 = 0 ∨ p.1 = 1 → (h p).2 = (h q).2)
    (hgood : IsGood h) {σ σ' : ℝ → ℝ} (hσ : ContDiffOn ℝ ∞ σ (Icc 0 1))
    (hσ' : ContDiffOn ℝ ∞ σ' (Icc 0 1)) (hσm : ∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ Icc (-1 : ℝ) 1)
    (hσm' : ∀ t ∈ Icc (0 : ℝ) 1, σ' t ∈ Icc (-1 : ℝ) 1) {w : ℝ → Vec3} (hw : IsNormal h σ w) :
    ∃ w', IsNormal h σ' w' := by
  obtain ⟨W, -, hW⟩ := exists_isNormal_family o (A := fun _ => h)
    (hb.smooth.comp contDiff_snd.contMDiff.contMDiffOn fun z hz => hz.2)
    (fun _ _ => hb) (fun _ _ => hh) (fun _ _ => hgood)
    (σ := fun u t => (1 - u) * σ t + u * σ' t)
    (((contDiffOn_const.sub contDiffOn_fst).mul (hσ.comp contDiffOn_snd fun z hz => hz.2)).add
      (contDiffOn_fst.mul (hσ'.comp contDiffOn_snd fun z hz => hz.2)))
    (fun u hu t ht => convex_Icc (-1 : ℝ) 1 (hσm t ht) (hσm' t ht) (sub_nonneg.2 hu.2) hu.1
      (sub_add_cancel 1 u)) (w₀ := w) (by simpa using hw)
  exact ⟨W 1, by simpa using hW 1 (right_mem_Icc.2 zero_le_one)⟩

/-- **Two lines of levels with normals and the same end points are joined by motions of arcs.** -/
theorem exists_moves_of_normals [T2Space F] [CompactSpace F]
    (o : ManifoldOrientation (𝓡∂ 2) F) (hg : IsGoodBands K g)
    {σ σ' : Fin m → ℝ → ℝ} {w w' : Fin m → ℝ → Vec3}
    (hσ : ∀ j, ContDiffOn ℝ ∞ (σ j) (Icc 0 1)) (hσ' : ∀ j, ContDiffOn ℝ ∞ (σ' j) (Icc 0 1))
    (hσm : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, σ j t ∈ Icc (-1 : ℝ) 1)
    (hσm' : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, σ' j t ∈ Icc (-1 : ℝ) 1)
    (he : ∀ j b, σ j (endTime b) = σ' j (endTime b))
    (hB : ∀ j b, (g j (endTime b, σ j (endTime b))).1 ∈ B)
    (hw : ∀ j, IsNormal (g j) (σ j) (w j)) (hw' : ∀ j, IsNormal (g j) (σ' j) (w' j))
    {A A' : Fin m → ℝ → FramedPoint F}
    (hA : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (A j t).proj = g j (t, σ j t) ∧ (A j t).vector = w j t)
    (hA' : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (A' j t).proj = g j (t, σ' j t) ∧ (A' j t).vector = w' j t) :
    Relation.EqvGen (ArcMove B K) A A' := by
  set τ : Fin m → ℝ → ℝ → ℝ := fun j u t => (1 - u) * σ j t + u * σ' j t with hτ
  have hτs : ∀ j, ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => τ j z.1 z.2) (Icc 0 1 ×ˢ Icc 0 1) := fun j =>
    ((contDiffOn_const.sub contDiffOn_fst).mul ((hσ j).comp contDiffOn_snd fun z hz => hz.2)).add
      (contDiffOn_fst.mul ((hσ' j).comp contDiffOn_snd fun z hz => hz.2))
  have hτm : ∀ j, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, τ j u t ∈ Icc (-1 : ℝ) 1 :=
    fun j u hu t ht => convex_Icc (-1 : ℝ) 1 (hσm j t ht) (hσm' j t ht) (sub_nonneg.2 hu.2) hu.1
      (sub_add_cancel 1 u)
  have hτ0 : ∀ j, τ j 0 = σ j := fun j => funext fun t => by simp [hτ]
  have hτ1 : ∀ j, τ j 1 = σ' j := fun j => funext fun t => by simp [hτ]
  have hτe : ∀ j u b, τ j u (endTime b) = σ j (endTime b) := fun j u b => by
    simp only [hτ, ← he j b]; ring
  choose W hW hWn using fun j => exists_isNormal_family o (A := fun _ => g j)
    ((hg.band j).smooth.comp contDiff_snd.contMDiff.contMDiffOn fun z hz => hz.2)
    (fun _ _ => hg.band j) (fun _ _ => hg.horizontal j) (fun _ _ => hg.good j) (hτs j) (hτm j)
    (w₀ := w j) (by rw [hτ0]; exact hw j)
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- the line with one normal, then with the other
  have fixed : ∀ {ρ : Fin m → ℝ → ℝ} {v v' : Fin m → ℝ → Vec3}
      {C C' : Fin m → ℝ → FramedPoint F},
      (∀ j, ContDiffOn ℝ ∞ (ρ j) (Icc 0 1)) →
      (∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ρ j t ∈ Icc (-1 : ℝ) 1) →
      (∀ j b, (g j (endTime b, ρ j (endTime b))).1 ∈ B) →
      (∀ j, IsNormal (g j) (ρ j) (v j)) → (∀ j, IsNormal (g j) (ρ j) (v' j)) →
      (∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (C j t).proj = g j (t, ρ j t) ∧ (C j t).vector = v j t) →
      (∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (C' j t).proj = g j (t, ρ j t) ∧ (C' j t).vector = v' j t) →
      ArcMove B K C C' := by
    intro ρ v v' C C' hρ hρm hρB hv hv' hC hC'
    have hint := fun j =>
      isNormal_interpolate o (hg.band j) (hg.horizontal j) (hg.good j) (hρ j) (hρm j) (hv j) (hv' j)
    refine arcMove_of_graphs hg (p := fun j z => (z.2, ρ j z.2))
      (X := fun j z => (1 - z.1) • v j z.2 + z.1 • v' j z.2)
      (fun j => contDiffOn_snd.prodMk ((hρ j).comp contDiffOn_snd fun z hz => hz.2))
      (fun j z hz => ⟨hz.2, hρm j _ hz.2⟩)
      (fun j => (hint j).1.mono (prod_mono (subset_univ _) subset_rfl)) (fun j u _ t ht => ?_)
      (fun j u _ b => rfl) (fun j u _ b => hρB j b) (fun j u hu t ht => ?_)
      (fun j u hu b => ((hint j).2 u hu).2.2 b)
      (fun j t ht => ⟨(hC j t ht).1, by rw [(hC j t ht).2]; exact segment_zero _ _⟩)
      fun j t ht => ⟨(hC' j t ht).1, by rw [(hC' j t ht).2]; exact segment_one _ _⟩
    · rw [derivWithin_fst_graph (hρ j) ht]; exact one_pos
    · refine linearIndependent_forwards (((hint j).2 u hu).2.1 t ht) ?_
      rw [derivWithin_fst_graph (hρ j) ht]; exact one_pos
  let A₁ : Fin m → ℝ → FramedPoint F := fun j t => ⟨g j (t, σ j t), W j 0 t⟩
  let A₂ : Fin m → ℝ → FramedPoint F := fun j t => ⟨g j (t, σ' j t), W j 1 t⟩
  have h1 : ArcMove B K A A₁ :=
    fixed hσ hσm hB hw (fun j => by rw [← hτ0 j]; exact hWn j 0 h01) hA fun j t _ => ⟨rfl, rfl⟩
  have h3 : ArcMove B K A₂ A' :=
    fixed hσ' hσm' (fun j b => by rw [← he j b]; exact hB j b)
      (fun j => by rw [← hτ1 j]; exact hWn j 1 h11) hw' (fun j t _ => ⟨rfl, rfl⟩) hA'
  have h2 : ArcMove B K A₁ A₂ := by
    have hs : ∀ j, ∀ u ∈ Icc (0 : ℝ) 1, ContDiffOn ℝ ∞ (τ j u) (Icc 0 1) := fun j u _ =>
      (contDiffOn_const.mul (hσ j)).add (contDiffOn_const.mul (hσ' j))
    refine arcMove_of_graphs hg (p := fun j z => (z.2, τ j z.1 z.2))
      (X := fun j z => W j z.1 z.2)
      (fun j => contDiffOn_snd.prodMk (hτs j)) (fun j z hz => ⟨hz.2, hτm j _ hz.1 _ hz.2⟩) hW
      (fun j u hu t ht => ?_) (fun j u _ b => rfl) (fun j u _ b => by rw [hτe]; exact hB j b)
      (fun j u hu t ht => ?_) (fun j u hu b => (hWn j u hu).2.2 b)
      (fun j t _ => ⟨by simp [A₁, hτ0], by simp [A₁, FramedPoint.vector]⟩)
      fun j t _ => ⟨by simp [A₂, hτ1], by simp [A₂, FramedPoint.vector]⟩
    · rw [derivWithin_fst_graph (hs j u hu) ht]; exact one_pos
    · refine linearIndependent_forwards ((hWn j u hu).2.1 t ht) ?_
      rw [derivWithin_fst_graph (hs j u hu) ht]; exact one_pos
  exact .trans _ _ _ (.rel _ _ h1) (.trans _ _ _ (.rel _ _ h2) (.rel _ _ h3))

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- A vector transversal to a band is transversal to each parametrisation of it. -/
theorem linearIndependent_of_transition {f h : ℝ × ℝ → F × ℝ} {θ : ℝ × ℝ → ℝ × ℝ}
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ f bandRect)
    (hθ : ContDiffOn ℝ ∞ θ bandRect) (hmaps : MapsTo θ bandRect bandRect)
    (he : ∀ q ∈ bandRect, f (θ q) = h q) {q : ℝ × ℝ} (hq : q ∈ bandRect) {X : Vec3}
    (hX : LinearIndependent ℝ ![bandVel h q, bandAcross h q, X]) :
    LinearIndependent ℝ ![bandVel f (θ q), bandAcross f (θ q), X] := by
  have hD : ∀ v, (mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel h bandRect q v : Vec3) =
      (fderivWithin ℝ θ bandRect q v).1 • bandVel f (θ q) +
        (fderivWithin ℝ θ bandRect q v).2 • bandAcross f (θ q) := fun v => by
    rw [← mfderivWithin_congr_of_mem (f₁ := f ∘ θ) he hq,
      mfderivWithin_comp q ((hf _ (hmaps hq)).mdifferentiableWithinAt (by simp))
        (hθ.differentiableOn (by simp) q hq).mdifferentiableWithinAt hmaps
        (uniqueDiffOn_rect q hq).uniqueMDiffWithinAt, mfderivWithin_eq_fderivWithin]
    exact band_apply f _ _
  set S := Submodule.span ℝ (range ![bandVel f (θ q), bandAcross f (θ q), X])
  have hi : ∀ i, ![bandVel f (θ q), bandAcross f (θ q), X] i ∈ S := fun i =>
    Submodule.subset_span ⟨i, rfl⟩
  refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ (by simp)
  rw [← hX.span_eq_top_of_card_eq_finrank (by simp), Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · show bandVel h q ∈ S
    rw [show bandVel h q = _ from hD _]
    exact S.add_mem (S.smul_mem _ (hi 0)) (S.smul_mem _ (hi 1))
  · show bandAcross h q ∈ S
    rw [show bandAcross h q = _ from hD _]
    exact S.add_mem (S.smul_mem _ (hi 0)) (S.smul_mem _ (hi 1))
  · exact hi 2

/-- **Lines of levels with normals in two parametrisations of the same bands, aligned along the
ends and the lower side, with the same end points, are joined by motions of arcs.** -/
theorem exists_moves_of_transition [T2Space F] [CompactSpace F]
    (o : ManifoldOrientation (𝓡∂ 2) F) (hg : IsGoodBands K g)
    {f : Fin m → ℝ × ℝ → F × ℝ} (hf : IsGoodBands K f) {θ : Fin m → ℝ × ℝ → ℝ × ℝ}
    (hθ : ∀ j, ContDiffOn ℝ ∞ (θ j) bandRect) (hmaps : ∀ j, MapsTo (θ j) bandRect bandRect)
    (h0 : ∀ j, ∀ s ∈ Icc (-1 : ℝ) 1, (θ j (0, s)).1 = 0)
    (h1 : ∀ j, ∀ s ∈ Icc (-1 : ℝ) 1, (θ j (1, s)).1 = 1)
    (hbot : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (θ j (t, -1)).2 = -1)
    (hinj : ∀ j, ∀ q ∈ bandRect, Injective (fderivWithin ℝ (θ j) bandRect q))
    (hfg : ∀ j, ∀ q ∈ bandRect, f j (θ j q) = g j q)
    {σ σ' : Fin m → ℝ → ℝ} {w w' : Fin m → ℝ → Vec3}
    (hσ : ∀ j, ContDiffOn ℝ ∞ (σ j) (Icc 0 1)) (hσ' : ∀ j, ContDiffOn ℝ ∞ (σ' j) (Icc 0 1))
    (hσm : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, σ j t ∈ Icc (-1 : ℝ) 1)
    (hσm' : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, σ' j t ∈ Icc (-1 : ℝ) 1)
    (he : ∀ j b, θ j (endTime b, σ j (endTime b)) = (endTime b, σ' j (endTime b)))
    (hB : ∀ j b, (g j (endTime b, σ j (endTime b))).1 ∈ B)
    (hw : ∀ j, IsNormal (g j) (σ j) (w j)) (hw' : ∀ j, IsNormal (f j) (σ' j) (w' j))
    {A A' : Fin m → ℝ → FramedPoint F}
    (hA : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (A j t).proj = g j (t, σ j t) ∧ (A j t).vector = w j t)
    (hA' : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (A' j t).proj = f j (t, σ' j t) ∧ (A' j t).vector = w' j t) :
    Relation.EqvGen (ArcMove B K) A A' := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hu01 : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  choose G hG hG0 hG1 hGm hGd using fun j => exists_graph_strictMono (hθ j)
    (fun q hq => hmaps j hq) (h0 j) (h1 j) (hbot j) (hinj j) (hσm j 0 h01) (hσm j 1 h11)
  have hGe : ∀ j b, G j (endTime b) = σ j (endTime b) := fun j b => by
    cases b <;> simp [endTime, hG0, hG1]
  choose v hv using fun j => exists_isNormal_along o (hg.band j) (hg.horizontal j) (hg.good j)
    (hσ j) (hG j).contDiffOn (hσm j) (hGm j) (hw j)
  -- the change of parameter
  have hq : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (t, G j t) ∈ bandRect := fun j t ht => ⟨ht, hGm j t ht⟩
  set γ : Fin m → ℝ → ℝ × ℝ := fun j t => θ j (t, G j t)
  set T : Fin m → ℝ → ℝ := fun j t => (γ j t).1
  have hγ : ∀ j, ContDiffOn ℝ ∞ (γ j) (Icc 0 1) := fun j =>
    (hθ j).comp (contDiff_id.prodMk (hG j)).contDiffOn (hq j)
  have hT : ∀ j, ContDiffOn ℝ ∞ (T j) (Icc 0 1) := fun j => contDiff_fst.comp_contDiffOn (hγ j)
  have hTm : ∀ j, StrictMonoOn (T j) (Icc 0 1) := fun j => by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (hT j).continuousOn fun x hx => ?_
    rw [interior_Icc] at hx
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
    exact hGd j x (Ioo_subset_Icc_self hx)
  have hT0 : ∀ j, T j 0 = 0 := fun j => h0 j _ (hGm j 0 h01)
  have hT1 : ∀ j, T j 1 = 1 := fun j => h1 j _ (hGm j 1 h11)
  have hTs : ∀ j, T j '' Icc 0 1 = Icc 0 1 := fun j => by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      exact (hmaps j (hq j t ht)).1
    · intro y hy
      exact intermediate_value_Icc zero_le_one (hT j).continuousOn (by rwa [hT0, hT1])
  set h : Fin m → ℝ → ℝ := fun j => invFunOn (T j) (Icc 0 1)
  have hhm : ∀ j, MapsTo (h j) (Icc 0 1) (Icc 0 1) := fun j t ht =>
    invFunOn_mem (show t ∈ T j '' Icc 0 1 by rwa [hTs])
  have hTh : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, T j (h j t) = t := fun j t ht =>
    invFunOn_eq (show t ∈ T j '' Icc 0 1 by rwa [hTs])
  have hh : ∀ j, ContDiffOn ℝ ∞ (h j) (Icc 0 1) := fun j => by
    refine contDiffOn_of_comp_eq hu01 hu01 contDiffOn_id (hT j) ?_ (hhm j) (hTh j)
      fun x hx => (hGd j x hx).ne'
    have := Jordan.continuousOn_invFunOn (isCompact_Icc (a := (0 : ℝ)) (b := 1))
      (hT j).continuousOn (hTm j).injOn
    rwa [hTs] at this
  have hhend : ∀ j b, h j (endTime b) = endTime b := fun j b => by
    refine (hTm j).injOn (hhm j (endTime_mem b)) (endTime_mem b) ?_
    rw [hTh j _ (endTime_mem b)]
    cases b
    · exact (hT0 j).symm
    · exact (hT1 j).symm
  have hhd : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, 0 < derivWithin (h j) (Icc 0 1) t := fun j t ht => by
    have h2 : HasDerivWithinAt (fun x => T j (h j x))
        (derivWithin (T j) (Icc 0 1) (h j t) * derivWithin (h j) (Icc 0 1) t) (Icc 0 1) t :=
      ((hT j).differentiableOn (by simp) _ (hhm j ht)).hasDerivWithinAt.comp t
        ((hh j).differentiableOn (by simp) t ht).hasDerivWithinAt (hhm j)
    have e := (h2.congr (f₁ := fun x => x) (fun x hx => (hTh j x hx).symm)
      (hTh j t ht).symm).derivWithin (hu01 t ht)
    rw [derivWithin_id' _ _ (hu01 t ht)] at e
    exact pos_of_mul_pos_right (e ▸ one_pos) (hGd j _ (hhm j ht)).le
  set σ₁ : Fin m → ℝ → ℝ := fun j t => (γ j (h j t)).2
  have hpt : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, θ j (h j t, G j (h j t)) = (t, σ₁ j t) := fun j t ht =>
    Prod.ext (hTh j t ht) rfl
  let A₁ : Fin m → ℝ → FramedPoint F := fun j t => ⟨g j (t, G j t), v j t⟩
  let A₂ : Fin m → ℝ → FramedPoint F := fun j t => ⟨g j (h j t, G j (h j t)), v j (h j t)⟩
  have m1 : Relation.EqvGen (ArcMove B K) A A₁ :=
    exists_moves_of_normals o hg hσ (fun j => (hG j).contDiffOn) hσm hGm
      (fun j b => (hGe j b).symm) hB hw hv hA fun j t _ => ⟨rfl, rfl⟩
  -- sliding along the graph
  set η : Fin m → ℝ × ℝ → ℝ := fun j z => (1 - z.1) * z.2 + z.1 * h j z.2
  have hηm : ∀ j, MapsTo (η j) (Icc 0 1 ×ˢ Icc 0 1) (Icc 0 1) := fun j z hz =>
    convex_Icc (0 : ℝ) 1 hz.2 (hhm j hz.2) (sub_nonneg.2 hz.1.2) hz.1.1 (sub_add_cancel 1 z.1)
  have hη : ∀ j, ContDiffOn ℝ ∞ (η j) (Icc 0 1 ×ˢ Icc 0 1) := fun j =>
    ((contDiffOn_const.sub contDiffOn_fst).mul contDiffOn_snd).add
      (contDiffOn_fst.mul ((hh j).comp contDiffOn_snd fun z hz => hz.2))
  have hηe : ∀ j (u : ℝ) b, η j (u, endTime b) = endTime b := fun j u b => by
    simp only [η, hhend]; ring
  have hηd : ∀ j, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      0 < (derivWithin (fun x => (η j (u, x), G j (η j (u, x)))) (Icc 0 1) t).1 := by
    intro j u hu t ht
    have hd : HasDerivWithinAt (fun x => η j (u, x))
        ((1 - u) * 1 + u * derivWithin (h j) (Icc 0 1) t) (Icc 0 1) t :=
      ((hasDerivAt_id' t).hasDerivWithinAt.const_mul (1 - u)).add
        (((hh j).differentiableOn (by simp) t ht).hasDerivWithinAt.const_mul u)
    have hd' : HasDerivWithinAt (fun x => (η j (u, x), G j (η j (u, x)))) _ (Icc 0 1) t :=
      hd.prodMk ((((hG j).differentiable (by simp) _).hasDerivAt).comp_hasDerivWithinAt t hd)
    rw [hd'.derivWithin (hu01 t ht)]
    rcases eq_or_lt_of_le hu.1 with rfl | hu0
    · simp
    · nlinarith [mul_pos hu0 (hhd j t ht), hu.2]
  have m2 : ArcMove B K A₁ A₂ :=
    arcMove_of_graphs hg (p := fun j z => (η j z, G j (η j z))) (X := fun j z => v j (η j z))
      (fun j => (hη j).prodMk ((hG j).comp_contDiffOn (hη j))) (fun j z hz => hq j _ (hηm j hz))
      (fun j => (hv j).1.comp (hη j).contMDiffOn (hηm j)) hηd (fun j u _ b => hηe j u b)
      (fun j u _ b => by rw [hηe, hGe]; exact hB j b)
      (fun j u hu t ht => linearIndependent_forwards ((hv j).2.1 _ (hηm j ⟨hu, ht⟩))
        (hηd j u hu t ht))
      (fun j u _ b => by rw [hηe]; exact (hv j).2.2 b)
      (fun j t _ => ⟨by simp [A₁, η], by simp [A₁, η, FramedPoint.vector]⟩)
      fun j t _ => ⟨by simp [A₂, η], by simp [A₂, η, FramedPoint.vector]⟩
  -- the same curve in the second parametrisation
  have hv₁ : ∀ j, IsNormal (f j) (σ₁ j) fun t => v j (h j t) := fun j => by
    refine ⟨((hv j).1.comp (hh j).contMDiffOn (hhm j)).congr fun t ht => framedPoint_ext ?_ rfl,
      fun t ht => ?_, fun b => by simp only [hhend]; exact (hv j).2.2 b⟩
    · show f j (t, σ₁ j t) = g j (h j t, G j (h j t))
      rw [← hpt j t ht, hfg j _ (hq j _ (hhm j ht))]
    · rw [← hpt j t ht]
      exact linearIndependent_of_transition (hf.band j).smooth (hθ j) (hmaps j) (hfg j)
        (hq j _ (hhm j ht)) ((hv j).2.1 _ (hhm j ht))
  have hσ₁e : ∀ j b, σ₁ j (endTime b) = σ' j (endTime b) := fun j b => by
    have e := (hpt j _ (endTime_mem b)).symm
    rw [hhend, hGe, he] at e
    exact congrArg Prod.snd e
  have m3 : Relation.EqvGen (ArcMove B K) A₂ A' := by
    refine exists_moves_of_normals o hf (σ := σ₁) (fun j => ?_) hσ' (fun j t ht => ?_) hσm' hσ₁e
      (fun j b => ?_) hv₁ hw' (fun j t ht => ⟨?_, rfl⟩) hA'
    · exact contDiff_snd.comp_contDiffOn ((hγ j).comp (hh j) (hhm j))
    · exact (hmaps j (hq j _ (hhm j ht))).2
    · rw [hσ₁e, ← he, hfg j _ ⟨endTime_mem b, hσm j _ (endTime_mem b)⟩]
      exact hB j b
    · show g j (h j t, G j (h j t)) = _
      rw [← hpt j t ht, hfg j _ (hq j _ (hhm j ht))]
  exact .trans _ _ _ m1 (.trans _ _ _ (.rel _ _ m2) m3)

end Skein.MarkedBridge
