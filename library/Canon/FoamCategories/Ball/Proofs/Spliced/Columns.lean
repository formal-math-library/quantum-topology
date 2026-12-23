/-
The column of a splice.
-/
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.RestingColumn
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.GenericSlices
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.TracedSlices
import Canon.FoamCategories.Ball.Proofs.HeldLayered.RestingColumns
import Canon.FoamCategories.Ball.Proofs.LocalMapsInputs
import Canon.FoamCategories.Ball.Proofs.StageWindows
import Canon.FoamCategories.Ball.Proofs.Spliced.Splice

/-!
# The column of a splice

The slide of a splice traces a surface from the link at the start to the last slice, at rest
outside the disc and without critical points; a fine surface near it is a column of the disc whose
pair of cuts keeps the marks outside.

## Main results

* `FloerLinks.LocalMaps.exists_spliceColumn`: the column, with every pair of drawings that
  agree outside adapted to its cut.
-/

noncomputable section

open CategoryTheory FoamCat Set Function Canon.LinkCobordism
open scoped Topology ContDiff

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- **The column of a splice.** -/
theorem exists_spliceColumn {L₀ L₁ : Canon.Link} {G : Canon.LinkCobordism L₀ L₁} {c : ℝ × ℝ}
    {r a b : ℝ} (hwin : G.IsWindow c r a b) (hgb : G.IsGenericOver b univ) {L : Canon.Link}
    {V : Canon.DrawnDiagram} (hV : G.IsSliceAt b V.link) (S : G.Splice c r a b L V.link)
    {D : Canon.LinkDiagram} (W : D.Drawing S.link) :
    ∃ (T : Canon.LinkCobordism S.link V.link) (K : T.ColumnCut c r 0 1 W V.drawing),
      T.IsFine ∧ (∀ p ∈ T.carrier, ¬ T.IsCriticalPoint p) ∧ T.IsColumn c r 0 1 ∧
      ∀ {B : Drawn S.link} {A : Drawn V.link} {o : ℝ × ℝ} {ρ : ℝ} {m : ℕ}, 0 < ρ →
        AgreeOutside B.diagram A.diagram (Canon.roundDisc o ρ) m →
        TouchesRimAtEnds B.diagram (Canon.roundDisc o ρ) →
        TouchesRimAtEnds A.diagram (Canon.roundDisc o ρ) →
        B.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r →
        A.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r →
        EqOn B.chart A.chart (Canon.openRoundDisc o ρ)ᶜ →
        SectionsAdapted (X := ⟨S.link, D, W⟩) (Y := V) K 0 1 B A o ρ m := by
  -- the traced surface
  set f : Fin S.link.numComponents → ℝ → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun i τ t => S.slide τ (V.link.curve i t) with hf
  obtain ⟨T₀, hT₀⟩ := exists_isTracedBy (A := S.link) (B := V.link) (c := f)
    (fun i => S.contDiff_slide.comp
      (contDiff_fst.prodMk ((V.link.smooth i).comp contDiff_snd)))
    (fun i τ => (V.link.periodic i).comp (S.slide τ))
    (fun i τ t => by
      show deriv (S.slide τ ∘ V.link.curve i) t ≠ 0
      rw [fderiv_comp_deriv t ((S.contDiff_slide_apply τ).differentiable (by simp) _)
        ((V.link.smooth i).differentiable (by simp) t)]
      exact fun h => V.link.deriv_ne_zero i t
        (S.injective_fderiv_slide τ _ (h.trans (map_zero _).symm)))
    (fun i j τ t t' h => V.link.eq_imp i j t t' (S.injective_slide τ h))
    (fun i => rfl) (Equiv.refl _) (fun _ => .id)
    (fun i t => S.slide_one (V.link.curve i t))
  have hreg₀ : ∀ p ∈ T₀.carrier, ¬ T₀.IsCriticalPoint p := by
    rintro ⟨x, τ⟩ hp hcrit
    obtain ⟨hset, hpos⟩ := hT₀ τ (T₀.mem_slab _ hp)
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 (hset.subset hp)
    obtain ⟨w, hw, hframe⟩ := hpos i t
    exact hw.ne' (hcrit.2 w (T₀.mem_tangentSpan_of_isPositiveFrame hframe).1)
  -- outside the core it rests
  set K : Set (ℝ × ℝ) := Canon.roundDisc c S.core with hK
  have hKc : IsClosed K := isClosed_le (by fun_prop) continuous_const
  have hKd : K ⊆ Canon.openRoundDisc c r := fun P hP =>
    lt_of_le_of_lt (α := ℝ) hP (pow_lt_pow_left₀ S.core_lt S.core_pos.le two_ne_zero)
  have hfix : ∀ τ x, (x 0, x 1) ∉ K → S.slide τ x = x := fun τ x hx =>
    S.slide_of_notMem τ x fun h => hx (le_of_lt (α := ℝ) h)
  have hmem : ∀ τ x, (x 0, x 1) ∉ K → (x ∈ S.slide τ '' V.link.image ↔ x ∈ V.link.image) := by
    refine fun τ x hx => ⟨fun ⟨y, hy, e⟩ => ?_, fun h => ⟨x, h, hfix τ x hx⟩⟩
    rwa [← S.injective_slide τ (e.trans (hfix τ x hx).symm)]
  have hrest : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x, (x 0, x 1) ∉ K →
      ((x, τ) ∈ T₀.carrier ↔ x ∈ S.link.image) := fun τ hτ x hx => by
    have h : (⋃ i, range (f i τ)) = S.slide τ '' V.link.image :=
      (iUnion_congr fun i => range_comp (S.slide τ) (V.link.curve i)).trans image_iUnion.symm
    rw [S.image_link, hmem 0 x hx, ← hmem τ x hx, ← h]
    exact Set.ext_iff.1 (hT₀ τ hτ).1 x
  have hb : b ∈ Icc a b := right_mem_Icc.2 hwin.lt.le
  have hgen₀ : T₀.IsGenericOver 0 univ :=
    IsSliceAt.isGenericOver_univ (T := T₀) T₀.slice_zero S.isGeneric_link
  have hgen₁ : T₀.IsGenericOver 1 univ :=
    IsSliceAt.isGenericOver_univ (T := T₀) T₀.slice_one (hV.isGeneric hgb)
  have hcol₀ : T₀.IsColumn c r 0 1 := by
    refine isColumn_of_resting hwin.radius_pos zero_lt_one subset_rfl hKc hKd hrest
      S.isGeneric_link hgen₀ hgen₁ fun i s hs => ?_
    have hout : (V.link.shadow i s) ∉ Canon.openRoundDisc c r := fun h => by
      by_cases h' : (V.link.shadow i s) ∈ Canon.openRoundDisc c S.core
      · exact (show _ < _ from S.openRoundDisc_core_subset (S.slide_mem (τ := 0) h')).ne hs
      · have e : S.link.curve i s = V.link.curve i s := S.slide_of_notMem 0 _ h'
        have h1 : (V.link.curve i s 0 - c.1) ^ 2 + (V.link.curve i s 1 - c.2) ^ 2 < r ^ 2 := h
        rw [← e] at h1
        exact h1.ne hs
    have hnear : S.link.curve i =ᶠ[𝓝 s] V.link.curve i := by
      filter_upwards [(V.link.contDiff_shadow i).continuous.continuousAt.preimage_mem_nhds
        (hKc.isOpen_compl.mem_nhds fun h => hout (hKd h))] with v hv
      exact hfix 0 _ hv
    have hsh : S.link.shadow i =ᶠ[𝓝 s] V.link.shadow i :=
      hnear.mono fun v hv => by simp [Canon.Link.shadow, hv]
    have hs' : ((V.link.shadow i s).1 - c.1) ^ 2 + ((V.link.shadow i s).2 - c.2) ^ 2 = r ^ 2 := by
      rw [← hsh.self_of_nhds]
      exact hs
    have hVT : ∀ j t, ((V.link.curve j t, b) : Canon.SpaceTime) ∈ G.carrier := fun j t =>
      hV.1.superset (mem_iUnion.2 ⟨j, t, rfl⟩)
    refine ⟨fun h0 => ?_, fun j t he => ?_⟩
    · obtain ⟨w, -, hpos⟩ := hV.2 i s
      have hd := ((V.link.smooth i).differentiable (by simp) s).hasDerivAt
      have e : deriv (V.link.shadow i) s =
          (deriv (V.link.curve i) s 0, deriv (V.link.curve i) s 1) :=
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt s hd).prodMk
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt s hd)).deriv
      simp only [Canon.Link.radialSpeed, hsh.deriv_eq, hsh.self_of_nhds, e] at h0
      exact V.link.deriv_ne_zero i s (congrArg Prod.fst (hwin.rim_transverse (V.link.curve i s, b)
        (hVT i s) hb hs' _ (G.mem_tangentSpan_of_isPositiveFrame hpos).2 rfl h0))
    · have hjout : (V.link.shadow j t) ∉ Canon.openRoundDisc c S.core := fun h => by
        have h1 : S.link.shadow j t ∈ Canon.openRoundDisc c S.core := S.slide_mem (τ := 0) h
        rw [← he] at h1
        exact (show _ < _ from S.openRoundDisc_core_subset h1).ne hs
      have hj : S.link.curve j t = V.link.curve j t := S.slide_of_notMem 0 _ hjout
      have he' : V.link.shadow i s = V.link.shadow j t := by
        rw [← hsh.self_of_nhds, he]
        show (S.link.curve j t 0, S.link.curve j t 1) = _
        rw [hj]
        rfl
      rw [hnear.self_of_nhds, hj]
      exact congrArg Prod.fst (hwin.rim_injective (V.link.curve i s, b) (hVT i s)
        (V.link.curve j t, b) (hVT j t) hb hs' rfl he')
  have hrest' : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x, (x 0, x 1) ∉ Canon.openRoundDisc c r →
      ((x, τ) ∈ T₀.carrier ↔ x ∈ S.link.image) :=
    fun τ hτ x hx => hrest τ hτ x fun h => hx (hKd h)
  obtain ⟨T, K', hfine, hreg, hcol, hK'⟩ :=
    exists_adaptedColumn_of_resting (X := ⟨S.link, D, W⟩) (Y := V) hcol₀ hreg₀ hrest'
  exact ⟨T, K', hfine, hreg, hcol, fun {B A o ρ m} hρ hag hrB hrA hB hA heq =>
    hK' ⟨hρ, hag, hrB, hrA, hB, hA, heq⟩⟩

end FloerLinks.LocalMaps

end
