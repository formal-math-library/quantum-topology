/-
An ambient isotopy between smooth irreducible curves gives an isotopy of diagrams.
-/
import Canon.Bridge.Proofs.MarkedSkein.Irreducible
import Canon.Bridge.Proofs.MullerSkein.Bracelet.Homotopic.Shadows
import Canon.MarkedSurface.CurveDiagram
import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.ColourClass
import Mathlib.Topology.Covering.AddCircle

/-!
# Topological isotopy gives smooth isotopy

An ambient isotopy fixing the marked points that carries the points of one connected irreducible
smooth diagram to those of another is a homotopy of the curve to a reparametrisation of the
other.  Homotopic arcs have the same cusp pairs and homotopic loops the same growth of letters, so
the two curves have the same colouring, and curves of one colouring are isotopic.

## Main results

* `Canon.MarkedSurface.CurveDiagram.isIsotopic_of_ambientIsotopic`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold

namespace Canon

/-- A loop in the points of a simple loop winds a whole number of times along it. -/
lemma exists_winding {X : Type*} [TopologicalSpace X] [T2Space X] {γ γ' : ℝ → X}
    (hc : Continuous γ) (hper : Periodic γ 1) (hc' : Continuous γ') (hper' : Periodic γ' 1)
    (hinj : ∀ s t, γ' s = γ' t → ∃ k : ℤ, t = s + k) (hsub : range γ ⊆ range γ') :
    ∃ (φ : ℝ → ℝ) (d : ℤ), Continuous φ ∧ (∀ t, φ (t + 1) = φ t + d) ∧ ∀ t, γ' (φ t) = γ t := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  set L : AddCircle (1 : ℝ) → X := hper'.lift
  have hLc : Continuous L := continuous_coinduced_dom.2 hc'
  have hLi : Injective L := by
    intro x y
    induction x using QuotientAddGroup.induction_on with | _ s =>
    induction y using QuotientAddGroup.induction_on with | _ t =>
    intro e
    obtain ⟨k, rfl⟩ := hinj s t e
    exact QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨k, by simp⟩)
  set f : ℝ → AddCircle (1 : ℝ) := fun t => invFun L (γ t)
  have hLf : ∀ t, L (f t) = γ t := fun t => invFun_eq <| by
    obtain ⟨s, hs⟩ := hsub (mem_range_self t)
    exact ⟨(s : AddCircle (1 : ℝ)), hs⟩
  have hf : Continuous f :=
    (hLc.isClosedEmbedding hLi).isInducing.continuous_iff.2 (by simpa [comp_def, hLf] using hc)
  have := (convex_univ (𝕜 := ℝ) (E := ℝ)).contractibleSpace univ_nonempty
  obtain ⟨s₀, hs₀⟩ := QuotientAddGroup.mk_surjective (f 0)
  obtain ⟨F, ⟨-, hF⟩, -⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
    ⟨f, hf⟩ 0 s₀ hs₀
  have hFt : ∀ t, ((F t : ℝ) : AddCircle (1 : ℝ)) = f t := fun t => congrFun hF t
  have he : ∀ t, γ' (F t) = γ t := fun t => by
    rw [← hLf t, ← hFt t]
    rfl
  have hk : ∀ t, ∃ k : ℤ, F (t + 1) = F t + k := fun t =>
    hinj _ _ ((he t).trans ((hper t).symm.trans (he (t + 1)).symm))
  choose k hk using hk
  refine ⟨F, k 0, F.continuous, fun t => ?_, he⟩
  suffices key : ∀ u v, ¬ k u < k v by
    rw [hk t, le_antisymm (not_lt.1 (key 0 t)) (not_lt.1 (key t 0))]
  intro u v hlt
  have hψ : Continuous fun t => F (t + 1) - F t :=
    (F.continuous.comp (continuous_add_const 1)).sub F.continuous
  have hlt' : (k u : ℝ) + 1 ≤ k v := by exact_mod_cast hlt
  obtain ⟨w, -, hw⟩ := isPreconnected_univ.intermediate_value (mem_univ u) (mem_univ v)
    hψ.continuousOn (show (k u : ℝ) + 1 / 2 ∈ _ by
      simp only [hk, add_sub_cancel_left, mem_Icc]
      constructor <;> linarith)
  have h2 : ((2 * k w : ℤ) : ℝ) = ((2 * k u + 1 : ℤ) : ℝ) := by
    push_cast
    simp only [hk, add_sub_cancel_left] at hw
    linarith
  have : 2 * k w = 2 * k u + 1 := by exact_mod_cast h2
  omega

namespace MarkedSurface.CurveDiagram

open Skein IdealTriangulation

variable {S : MarkedSurface} {D D' : CurveDiagram S}

/-- A diagram with one curve consists of its points. -/
lemma image_eq_component (h1 : D.numCurves = 1) (i : Fin D.numCurves) :
    D.image = D.component i := by
  refine Subset.antisymm (iUnion_subset fun j => ?_) (subset_iUnion D.component i)
  rw [show j = i from Fin.ext (by omega)]

/-- An arc of a crossingless diagram is injective between its ends, and these are its only marked
points. -/
lemma IsCrossingless.injOn_and_image_diff (hD : D.IsCrossingless) {i : Fin D.numCurves}
    (hi : D.isArc i = true) :
    InjOn (D.curve i) (Ioo 0 1) ∧
      D.component i \ (S.marked : Set S.carrier) = D.curve i '' Ioo 0 1 := by
  refine ⟨(hD.injOn_Ico i).mono Ioo_subset_Ico_self, ?_⟩
  have hin : ∀ t ∈ Ioo (0 : ℝ) 1, t ∈ innerDomain (D.isArc i) := fun t ht => by rw [hi]; exact ht
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨t, ht, rfl⟩, hM⟩
    rcases mem_innerDomain_or_eq_endParam ht with h | ⟨-, b, rfl⟩
    · rw [hi] at h
      exact ⟨t, h, rfl⟩
    · exact absurd (D.isTransverse.end_mem_marked hi b) hM
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨⟨t, ?_, rfl⟩, D.isTransverse.notMem_marked (hin t ht)⟩
    rw [hi]
    exact Ioo_subset_Icc_self ht

/-- **An ambient isotopy relative to the marked points between connected irreducible diagrams
gives an isotopy of diagrams.** -/
theorem isIsotopic_of_ambientIsotopic (hS : S.BoundaryMarked) (TT : IdealTriangulation S)
    (h1 : D.numCurves = 1) (h1' : D'.numCurves = 1) (hD : D.IsIrreducible)
    (hD' : D'.IsIrreducible)
    (h : _root_.MarkedSurface.AmbientIsotopic (S.marked : Set S.carrier) D.image D'.image) :
    D.IsIsotopic D' := by
  classical
  let : TopologicalSpace (FreeGroup (Fin TT.numEdges)) := ⊥
  have : DiscreteTopology (FreeGroup (Fin TT.numEdges)) := ⟨rfl⟩
  obtain ⟨B⟩ := MarkedSurface.exists_shiftBoxes hS
  obtain ⟨c, hc⟩ := ShiftBoxes.exists_hasNormalColour (B := B) (T := TT) hD
  obtain ⟨c', hc'⟩ := ShiftBoxes.exists_hasNormalColour (B := B) (T := TT) hD'
  suffices c = c' from hc.isIsotopic hS (this ▸ hc')
  obtain ⟨g, hg, hg0, hgM, himg⟩ := h
  set i : Fin D.numCurves := ⟨0, by omega⟩
  set i' : Fin D'.numCurves := ⟨0, by omega⟩
  have hone : ∀ j, j = i := fun j => Fin.ext (by simp only [i]; omega)
  have hone' : ∀ j, j = i' := fun j => Fin.ext (by simp only [i']; omega)
  rw [image_eq_component h1 i, image_eq_component h1' i'] at himg
  have hgm : ∀ l x, g l x ∈ S.marked ↔ x ∈ S.marked := fun l x => by
    refine ⟨fun hx => ?_, fun hx => by rwa [hgM l x hx]⟩
    rwa [← (g l).injective (hgM l _ hx)]
  have hdiff : g 1 '' (D.component i \ (S.marked : Set S.carrier)) =
      D'.component i' \ (S.marked : Set S.carrier) := by
    rw [← himg, image_sdiff (g 1).injective]
    congr 1
    exact Subset.antisymm (image_subset_iff.2 fun x hx => (hgm 1 x).2 hx)
      fun x hx => ⟨x, hx, hgM 1 x hx⟩
  -- the isotopy as a homotopy with times in the line
  set G : ℝ × S.carrier → S.carrier := fun q => g (projIcc 0 1 zero_le_one q.1) q.2
  have hG : Continuous G := hg.comp
    (((continuous_projIcc (h := zero_le_one' ℝ)).comp continuous_fst).prodMk continuous_snd)
  have hG0 : ∀ x, G (0, x) = x := fun x => by
    simp only [G, projIcc_left]
    exact congrArg (fun e : S.carrier ≃ₜ S.carrier => e x) hg0
  have hG1 : ∀ x, G (1, x) = g 1 x := fun x => by simp only [G, projIcc_right]; rfl
  have hGm : ∀ l x, x ∉ S.marked → G (l, x) ∉ S.marked := fun l x hx h => hx ((hgm _ x).1 h)
  -- arcs go to arcs
  have harc : D.isArc i = D'.isArc i' := by
    have hmem : ∀ {E : CurveDiagram S} (j : Fin E.numCurves),
        E.isArc j = true ↔ ∃ x ∈ E.component j, x ∈ S.marked := fun {E} j =>
      ⟨fun hj => ⟨_, E.start_mem j hj⟩, fun ⟨x, hx, hM⟩ => (E.eq_end_of_mem_component j hx hM).1⟩
    refine Bool.eq_iff_iff.2 ((hmem i).trans (Iff.trans ?_ (hmem i').symm))
    rw [← himg]
    constructor
    · rintro ⟨x, hx, hM⟩
      exact ⟨_, mem_image_of_mem _ hx, (hgm 1 x).2 hM⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, hM⟩
      exact ⟨x, hx, (hgm 1 x).1 hM⟩
  rcases hi : D.isArc i with _ | _
  · -- loops
    have hi' : D'.isArc i' = false := harc ▸ hi
    obtain ⟨k, hk, hkc⟩ := hc.exists_hasLoopGrowth_of_loop hone hi
    obtain ⟨k', hk', hkc'⟩ := hc'.exists_hasLoopGrowth_of_loop hone' hi'
    have basics : ∀ {E : CurveDiagram S} (_ : E.IsCrossingless) {j : Fin E.numCurves},
        E.isArc j = false → Continuous (E.curve j) ∧ Periodic (E.curve j) 1 ∧
          (∀ s t, E.curve j s = E.curve j t → ∃ n : ℤ, t = s + n) ∧
          (∀ t, E.curve j t ∉ S.marked) ∧ E.component j = range (E.curve j) := by
      intro E hE j hj
      have hin : ∀ t, t ∈ innerDomain (E.isArc j) := fun t => by rw [hj]; exact mem_univ t
      have hdom : paramDomain (E.isArc j) = univ := by rw [hj]; rfl
      exact ⟨continuousOn_univ.1 (hdom ▸ E.isTransverse.continuousOn j),
        E.isTransverse.periodic hj, fun s t e => (hE j j s (hin s) t (hin t) e).2,
        fun t => E.isTransverse.notMem_marked (hin t),
        by rw [CurveDiagram.component, hdom, image_univ]⟩
    obtain ⟨hγc, hγp, hγi, hγm, hγr⟩ := basics hD.1 hi
    obtain ⟨hδc, hδp, hδi, hδm, hδr⟩ := basics hD'.1 hi'
    set σ : ℝ → S.carrier := fun t => g 1 (D.curve i t)
    have hσk : TT.HasLoopGrowth σ k := by
      have hfam := hasLoopGrowth_iff_of_family (T := TT) (k := k)
        (H := fun q : ℝ × ℝ => G (q.1, D.curve i q.2))
        (hG.comp (continuous_fst.prodMk (hγc.comp continuous_snd))).continuousOn
        (fun q _ => hGm _ _ (hγm _)) fun l _ u => congrArg (fun x => G (l, x)) (hγp u)
      simp only [hG0, hG1] at hfam
      exact hfam.1 hk
    have hσc : Continuous σ := (g 1).continuous.comp hγc
    have hσp : Periodic σ 1 := fun t => congrArg (g 1) (hγp t)
    have hrange : range σ = range (D'.curve i') := by
      rw [← hδr, ← himg, hγr, ← range_comp]
      rfl
    obtain ⟨φ, d, hφ, hd, he⟩ := exists_winding hσc hσp hδc hδp hδi hrange.subset
    obtain ⟨φ', d', hφ', hd', he'⟩ := exists_winding hδc hδp hσc hσp
      (fun s t e => hγi s t ((g 1).injective e)) hrange.symm.subset
    have hkk : k = k' := funext fun e => by
      have e₁ := hσk.eq_natAbs_mul hk' hδc hδp hδm hφ hd he e
      have e₂ := hk'.eq_natAbs_mul hσk hσc hσp
        (fun t hm => hγm t ((hgm 1 _).1 hm)) hφ' hd' he' e
      rcases Nat.eq_zero_or_pos (k' e) with h0 | hpos
      · rw [e₁, h0, mul_zero]
      · rw [e₁, ← mul_assoc] at e₂
        have : 1 ≤ d.natAbs := by
          rcases Nat.eq_zero_or_pos d.natAbs with h0 | h0
          · rw [h0, mul_zero, zero_mul] at e₂; omega
          · exact h0
        have hone : d'.natAbs * d.natAbs = 1 :=
          Nat.eq_of_mul_eq_mul_right hpos (e₂.symm.trans (one_mul _).symm)
        rw [e₁, Nat.eq_one_of_mul_eq_one_left hone, one_mul]
    funext l
    have e := (hkc l).symm.trans (hkk ▸ hkc' l)
    exact_mod_cast e
  · -- arcs
    have hi' : D'.isArc i' = true := harc ▸ hi
    obtain ⟨γ, s, H, t, hcr, hs, ht, hγZ, hz, hcol⟩ := hc.exists_crossesAlong_of_arc hone hi
    obtain ⟨γ', s', H', t', hcr', hs', ht', hγZ', -, hcol'⟩ :=
      hc'.exists_crossesAlong_of_arc hone' hi'
    obtain ⟨hinj, himgI⟩ := hD.1.injOn_and_image_diff hi
    obtain ⟨hinj', himgI'⟩ := hD'.1.injOn_and_image_diff hi'
    have hdom : ∀ {E : CurveDiagram S} {j : Fin E.numCurves}, E.isArc j = true →
        ContinuousOn (E.curve j) (Icc 0 1) := fun {E j} hj => by
      have h := E.isTransverse.continuousOn j
      rw [hj] at h
      exact h
    have hm : ∀ u ∈ Ioo (0 : ℝ) 1, D.curve i u ∉ S.marked := fun u hu =>
      D.isTransverse.notMem_marked (by rw [hi]; exact hu)
    set σ : ℝ → S.carrier := fun u => g 1 (D.curve i u)
    have hhom : IsArcHomotopic (D.curve i) σ :=
      ⟨fun q => G (q.1, D.curve i q.2),
        hG.comp_continuousOn (continuousOn_fst.prodMk ((hdom hi).comp continuousOn_snd
          fun q hq => hq.2)),
        fun u _ => hG0 _, fun u _ => hG1 _,
        fun l _ => ⟨hgM _ _ (D.isTransverse.end_mem_marked hi false),
          hgM _ _ (D.isTransverse.end_mem_marked hi true)⟩,
        fun l _ u hu => hGm _ _ (hm u hu)⟩
    have hend : ∀ b, D.curve i (endParam b) ∈ S.marked := D.isTransverse.end_mem_marked hi
    obtain ⟨φ, hφ, -, hφI, -, hφe, hφσ⟩ := IdealArc.exists_reparam
      (M := (S.marked : Set S.carrier)) (p := σ) (q := D'.curve i')
      ((g 1).continuous.comp_continuousOn (hdom hi)) ((g 1).injective.comp_injOn hinj)
      ((hgm 1 _).2 (hend false)) ((hgm 1 _).2 (hend true)) (hdom hi') hinj'
      (fun u hu hm' => hm u hu ((hgm 1 _).1 hm'))
      (by rw [← himgI', ← hdiff, himgI, image_image])
    have hsub : TT.endCusps γ ⊆ TT.endCusps γ' := by
      rw [hγZ, hγZ', arcCusps_eq_of_isArcHomotopic (hend false) (hend true) hhom]
      exact arcCusps_subset_of_eqOn_comp hφ (fun u hu => hφI ▸ mem_image_of_mem φ hu) hφe
        fun u hu => hφσ u (Ioo_subset_Icc_self hu)
    funext l
    have e := hcol l
    rw [show (fun e => ((TT.side s.1 s.2 :: H.map (fun p => TT.side p.1 p.2) ++
        [TT.side t.1 t.2]).count e : ℤ)) = _ from funext fun e => congrArg Nat.cast
          (hcr.count_eq_of_mem_endCusps hcr' hs ht hs' ht' (hsub hz) e), hcol' l] at e
    exact_mod_cast e.symm

end MarkedSurface.CurveDiagram

end Canon

end
