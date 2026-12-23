/-
Neighbouring labels differ by one in root monodromy along the core of the meridian.
-/
import Canon.DehnSurgery.Cosmetic.Proofs.AdjacentClasses
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerApplications.Cosmetic.Proofs.ArcMonodromy
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerApplications.Cosmetic.Proofs.LabelGenerators
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerApplications.Cosmetic.Proofs.LabelSegment
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerApplications.Cosmetic.Proofs.LevelClass
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.Geometry

/-!
# The monodromy of neighbouring labels

On the diagram of a surgery of slope `n / q` the generators over one generator of the knot's
diagram at the crossings of two neighbouring strands with a level have labels that differ by one
and are joined by a segment of a lower circle off the upper ones.  So along the core of the
meridian the roots of the difference of their classes have monodromy one, up to sign.

Ozsváth and Szabó, *Knot Floer homology and rational surgeries*, Section 4.

## Main results

* `FarFloer.Cosmetic.exists_neighbour_monodromy`: a run of all residues with such steps.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric Manifold Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FloerAnalysis.Diag HeegaardFloer KnotFloer KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery FurtherProofs.RationalSurgery.FarFloer.Cosmetic
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula FurtherProofs.RationalSurgery.Manifold3

noncomputable section

namespace FarFloer.Cosmetic

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {q : ℕ} {n : ℤ} {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- **The steps of a run of all residues** have monodromy one, up to sign, on the core of the
meridian in the surgery. -/
theorem exists_neighbour_monodromy (G : SurgeryGeometry T q n) (hz : T.IsZeroFramed) (hn : n ≠ 0)
    (hY : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => n)
      (fun _ => (q : ℤ)) o)
    {Hb : Fin (G.t + 1) → ℝ → ℝ} {M : Fin (G.t + 1) → ℝ × ℝ → ℝ} {R : ℝ × ℝ → ℝ} {Hw : ℝ → ℝ}
    (hM : G.F.IsBandLifts Hb M)
    (hHw : IsFractionalLift G.F G.a₀ G.δ₀ q n G.ε G.b
      (fun j θ => G.b + turnLevel q n G.ε j θ) G.γ (M G.F.μ) R Hw)
    (A₁ : AnalyticData G.knotPair) (A : AnalyticData G.surgeryPair)
    {H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {ι : G.S → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hc₁ : IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) (G.t + 1) 1 H₁ H₂
      (fun i : Fin (G.t + 1 + 1 - 1) => ι ∘ G.F.lower i)
      (fun i : Fin (G.t + 1 + 1 - 1) => ι ∘ G.F.core i) (fun _ => ι G.F.wPoint) ι)
    {U₁ U₂ : Set Y} {j : G.S → Y}
    (hc : IsComplexHeegaardDiagram o (G.t + 1) 1 U₁ U₂
      (fun i : Fin (G.t + 1 + 1 - 1) => j ∘ G.F.lower i)
      (fun i : Fin (G.t + 1 + 1 - 1) => j ∘ shiftedFamily G.F G.φ G.γ i) (fun _ => j G.p) j)
    {r : ZMod n.natAbs → SmoothEulerStructure (𝓡 3) Y} (hr : Bijective r)
    (hlab : ∀ i, (G.surgeryDiagram A hc).spinGenerators (r i) =
      {x | (q : ZMod n.natAbs) * surgeryLabel n.natAbs (shiftedFamily G.F G.φ G.γ)
        (update (fun k s => M k (s, shiftHeight G.φ s)) G.F.μ Hw) x.1 = i})
    {m : C(Circle, Y)} (hm : ∀ s, m (Circle.exp s) = j (G.F.band G.F.μ (s, 0)))
    {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) :
    ∃ i₀ : ZMod n.natAbs, ∀ k : ℕ, k + 1 < n.natAbs → ∃ ε : ZMod n.natAbs, (ε = 1 ∨ ε = -1) ∧
      HasRootMonodromy he n.natAbs (r (i₀ + (k + 1 : ℕ))) (r (i₀ + k)) (curvePath m) ε := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have hQ := hY.isRationalHomologySphere hz hn
  have hcard : Manifold3.firstHomologyOrder Y = n.natAbs := by
    rw [hY.firstHomologyOrder_eq_natAbs_det, Matrix.det_fin_one, surgeryRelationMatrix_apply,
      if_pos rfl, Knot.Link.linkingMatrix_apply_self, T.isZeroFramed_iff_corePair.1 hz 0,
      mul_zero, add_zero]
  have D := G.first
  obtain ⟨-, hhp, hh1⟩ := shiftHeight_spec G.φ
  -- one generator of the knot and the strands over its level
  obtain ⟨v⟩ := G.nonempty_generator A₁ hc₁
  have hρ := mk_mem_torus_iff.1 (show SymmetricProductSpace.mk (fun k => G.F.core k
    (torusParam G.F.core v.1 k)) ∈ torus (range ∘ G.F.lower) by
      rw [mk_torusParam v.2.2]; exact v.2.1)
  obtain ⟨P, τ, c, hx, hgen⟩ := exists_strand_generators D.first hhp hM hHw
    (fun s => (hh1 s).trans_lt (by norm_num)) hρ
  set x := coreLevel G.F.s₀ (torusParam G.F.core v.1 G.F.μ)
  have hoff : ∀ l, x ≠ G.b + slotLevel q G.ε l := fun l => by
    simpa using D.level_ne_slot hx (d := 0) ⟨D.neg.le, le_rfl⟩ l 0
  obtain ⟨J, hJ⟩ := exists_consecutive_strands (n := n) G.q_pos D.width_pos D.width_le hoff
  refine ⟨c - (J : ZMod n.natAbs) - ((n.natAbs - 1 : ℕ) : ZMod n.natAbs), fun k hk => ?_⟩
  obtain ⟨θ, hθ, hθx⟩ := hJ (n.natAbs - 2 - k) (by omega)
  obtain ⟨θ', hθ', hθx'⟩ := hJ (n.natAbs - 1 - k) (by omega)
  set j₀ : ℤ := J + (n.natAbs - 2 - k : ℕ)
  rw [show J + ((n.natAbs - 1 - k : ℕ) : ℤ) = j₀ + 1 by omega] at hθx'
  have habs : ∀ {y : ℝ}, y ∈ Ioo (5 / 8 : ℝ) (3 / 4) → |y| < 3 / 4 := fun h =>
    abs_lt.2 ⟨by linarith [h.1], h.2⟩
  -- the two generators
  let τ₀ : Fin (G.t + 1) → Circle := update τ G.F.μ (strandParam G.a₀ G.δ₀ q n j₀ θ)
  let τ₁ : Fin (G.t + 1) → Circle := update τ G.F.μ (strandParam G.a₀ G.δ₀ q n (j₀ + 1) θ')
  obtain ⟨hc₀, hl₀, hlab₀⟩ := hgen j₀ θ (habs hθ) hθx
  obtain ⟨hc', hl₁, hlab₁⟩ := hgen (j₀ + 1) θ' (habs hθ') hθx'
  let gen : ∀ {ν : Fin (G.t + 1) → Circle},
      IsCrossingTuple (range ∘ G.F.lower) (shiftedFamily G.F G.φ G.γ) ν →
      (G.surgeryDiagram A hc).Generator := fun {ν} hν =>
    show ↥(torus (range ∘ G.F.lower) ∩ torus (range ∘ shiftedFamily G.F G.φ G.γ)) from
      ⟨SymmetricProductSpace.mk fun k => shiftedFamily G.F G.φ G.γ k (ν k),
        mk_mem_torus_iff.2 hν, mk_mem_torus _ ν⟩
  have hmem : ∀ {ν : Fin (G.t + 1) → Circle} (hν) {i : ZMod n.natAbs},
      (q : ZMod n.natAbs) * ∑ k, turnLabel n.natAbs
        (update (fun k s => M k (s, shiftHeight G.φ s)) G.F.μ Hw k) (ν k) = i →
      gen hν ∈ (G.surgeryDiagram A hc).spinGenerators (r i) := fun {ν} hν {i} h => by
    rw [hlab i]
    show (q : ZMod n.natAbs) * surgeryLabel n.natAbs (shiftedFamily G.F G.φ G.γ) _
      (SymmetricProductSpace.mk fun k => shiftedFamily G.F G.φ G.γ k (ν k)) = i
    rw [surgeryLabel, torusParam_mk D.isCurveFamily_first]
    exact h
  have h₀ : gen (ν := τ₀) hc₀ ∈ _ := hmem (ν := τ₀) hc₀ hlab₀
  have h₁ : gen (ν := τ₁) hc' ∈ _ := hmem (ν := τ₁) hc' hlab₁
  set i₁ : ZMod n.natAbs := c - (J : ZMod n.natAbs) - ((n.natAbs - 1 : ℕ) : ZMod n.natAbs) + k
    with hi₁
  have e₀ : c - ((j₀ : ℤ) : ZMod n.natAbs) = i₁ + 1 := by
    rw [hi₁, show ((n.natAbs - 1 : ℕ) : ZMod n.natAbs) =
      ((n.natAbs - 2 - k : ℕ) : ZMod n.natAbs) + k + 1 by
        rw [show n.natAbs - 1 = n.natAbs - 2 - k + k + 1 by omega]; push_cast; rfl]
    simp only [j₀]
    push_cast
    ring
  have e₁ : c - ((j₀ + 1 : ℤ) : ZMod n.natAbs) = i₁ := by
    rw [Int.cast_add, Int.cast_one, sub_add_eq_sub_sub, e₀]
    ring
  rw [e₀] at h₀
  rw [e₁] at h₁
  have hne1 : r (i₁ + 1) ≠ r i₁ := fun h => by
    have : Fact (1 < n.natAbs) := ⟨by omega⟩
    exact one_ne_zero (add_eq_left.1 (hr.1 h))
  -- the points and the arc
  let Pt : Fin (G.t + 1) → G.S := fun i => shiftedFamily G.F G.φ G.γ (P.symm i) (τ₀ (P.symm i))
  let Qt : Fin (G.t + 1) → G.S := fun i => shiftedFamily G.F G.φ G.γ (P.symm i) (τ₁ (P.symm i))
  have hPl : ∀ i, Pt i ∈ range (G.F.lower i) := fun i => by
    simpa [Pt, τ₀, shiftedFamily] using hl₀ (P.symm i)
  choose u hu using hPl
  choose s hs using fun i => Circle.exp_surjective (u i)
  choose s' hs' using fun k => Circle.exp_surjective (τ₀ k)
  have hpt : ∀ (l : ℤ) (y : ℝ), |y| < 3 / 4 → G.b + turnLevel q n G.ε l y = x →
      shiftedFamily G.F G.φ G.γ G.F.μ (strandParam G.a₀ G.δ₀ q n l y) = G.F.band G.F.μ (x, y) :=
    fun l y hy hl => by rw [shiftedFamily_self, D.first.apply_strandParam l hy.le, hl]
  have hi₀ : G.F.lower (P G.F.μ) (u (P G.F.μ)) = G.F.band G.F.μ (x, θ) := by
    rw [hu]
    simp only [Pt, τ₀, Equiv.symm_apply_apply, update_self, hpt j₀ θ (habs hθ) hθx]
  obtain ⟨t₀, hne, hlt, hend, harc⟩ := exists_segment_arc D.first D.width_pos D.width_le hn G.φ hx
    hθ hθ' hθx hθx' hi₀ _ (hs _)
  obtain ⟨t₀', ht₀'⟩ := Circle.exp_surjective (strandParam G.a₀ G.δ₀ q n (j₀ + 1) θ')
  -- the class of the map
  obtain ⟨f, hf, hfa, hf1⟩ := exists_levelClass G.F hc.complexStructure.isEmbedding
    hc.complexStructure.range_eq
  let l : C(Circle, ↥(U₁ ∩ U₂)) := ⟨fun w => ⟨j (G.F.core G.F.μ w),
    hc.complexStructure.range_eq.le (mem_range_self _)⟩,
    (hc.complexStructure.isEmbedding.continuous.comp
      (G.F.isSmoothEmbedding_core G.F.μ).contMDiff.continuous).subtype_mk _⟩
  obtain rfl : m = ⟨fun w => (l w : Y), continuous_subtype_val.comp l.continuous⟩ :=
    ContinuousMap.ext fun w => by
      obtain ⟨y, rfl⟩ := Circle.exp_surjective w
      show m (Circle.exp y) = j (G.F.core G.F.μ (Circle.exp y))
      rw [hm, G.F.core_exp]
  have hPmk : SymmetricProductSpace.mk Pt = (gen (ν := τ₀) hc₀).1 :=
    (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨P, funext fun i => by simp [Pt]⟩
  have hQmk : SymmetricProductSpace.mk Qt = (gen (ν := τ₁) hc').1 :=
    (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨P, funext fun i => by simp [Qt]⟩
  have hfs : ∀ i, G.F.lower i (Circle.exp (s i)) = Pt i := fun i => by rw [hs, hu]
  have hfs' : ∀ i, shiftedFamily G.F G.φ G.γ i (Circle.exp (s' i)) = Pt (P i) := fun i => by
    simp [Pt, hs']
  have hPQ : ∀ i, i ≠ P G.F.μ → Qt i = Pt i := fun i hi => by
    simp [Pt, Qt, τ₀, τ₁,
      show P.symm i ≠ G.F.μ from fun h => hi (by rw [← h, P.apply_symm_apply])]
  have hQa : G.F.lower (P G.F.μ) (Circle.exp t₀) = Qt (P G.F.μ) := by
    rw [hend]; simp [Qt, τ₁, hpt (j₀ + 1) θ' (habs hθ') hθx']
  have hQb : shiftedFamily G.F G.φ G.γ (P.symm (P G.F.μ)) (Circle.exp t₀') = Qt (P G.F.μ) := by
    simp [Qt, τ₁, ht₀']
  have hfb : ∀ (i : Fin (G.t + 1)) (l : C(Circle, ↥(U₁ ∩ U₂))),
      (∀ w, (l w : Y) = j (shiftedFamily G.F G.φ G.γ i w)) →
      Bruschlinsky.degree l f = if i = P.symm (P G.F.μ) then n else 0 := fun i l hl => by
    rw [degree_shiftedFamily G.F hf hM hHw l i hl, update_apply, P.symm_apply_apply]
  obtain ⟨ε, hε, H⟩ := exists_hasRootMonodromy_of_generators hQ (G.surgeryDiagram A hc) he
    h₀ h₁ hne1 hPmk hQmk P (s := s) (s' := s') (i₀ := P G.F.μ) (t₀ := t₀) (t₀' := t₀')
    hfs hfs' hPQ hQa hQb hne hlt harc (p := n.natAbs) (Int.natAbs_ne_zero.2 hn) hcard (f := f)
    (fun i l hl => hfa l i hl) (d := n) rfl hfb l
  refine ⟨((ε : ℤ) : ZMod n.natAbs), by rcases hε with rfl | rfl <;> simp, ?_⟩
  have hd : HasRootMonodromy he n.natAbs (r (i₁ + 1)) (r i₁)
      ((Canon.circlePath.map l.continuous).map continuous_subtype_val)
      ((ε * Bruschlinsky.degree l f : ℤ) : ZMod n.natAbs) :=
    H (Canon.circlePath.map l.continuous) fun _ => rfl
  rw [hf1 l fun _ => rfl, mul_one] at hd
  rw [show ((k + 1 : ℕ) : ZMod n.natAbs) = k + 1 by push_cast; rfl, ← add_assoc]
  exact hd

end FarFloer.Cosmetic

end
