/-
A drawing in a small disc continued to the outside of another drawing of its link.
-/
import Canon.FoamCategories.Ball.Proofs.GluedDrawings
import Canon.FoamCategories.Ball.Proofs.Transport.EnlargedDiagram
import Canon.FoamCategories.Ball.Proofs.Transport.EnlargedJoins
import Canon.FoamCategories.Ball.Proofs.Transport.EnlargedRuns

/-!
# Enlarged drawings

A drawing with its tangle in a small disc is enlarged by polylines to one that has outside a larger
disc the segments and the chart of a second drawing of the link.  In the small disc the passage to
it keeps the crossing points and moves the free points along their free arcs.

## Main results

* `FloerLinks.LocalMaps.exists_enlargedDrawing`: the drawing.
-/

open Set GlFoam FoamCat
open FloerLinks.Adapted
open FloerLinks.Enlarging (arcFrom Stretches joinedIn_stretched)
open FloerLinks.Transport (IsPolylines)
open FloerLinks.TraceMatching (freeSupport)

noncomputable section

namespace FloerLinks.LocalMaps

/-- A diagram with the segments of another in a disc and those of a third outside has the parts of
the second in a smaller disc. -/
theorem inside_of_glued {E X R : DrawnDiagram} {U₀ U : Set (ℝ × ℝ)} {m₀ m : ℕ}
    (hsub : U₀ ⊆ interior U) (hfitE : FitsDisc E U₀ m) (hfitX : FitsDisc X U m)
    (hEX : SameInside E X U m m) (hRE : SameInside R E U₀ m₀ m) :
    FitsDisc X U₀ m ∧ SameInside R X U₀ m₀ m ∧
      {x | ∃ e, InDisc X U e ∧ ¬InDisc X U₀ e ∧ x = (X.tail e, X.head e)} =
        {x | ∃ e, InDisc E U e ∧ ¬InDisc E U₀ e ∧ x = (E.tail e, E.head e)} := by
  have hU : U₀ ⊆ U := fun x hx => interior_subset (hsub hx)
  have hint : interior U₀ ⊆ interior U := interior_mono hU
  have hnum : E.numCrossings = X.numCrossings := by
    have := hEX.2.1
    omega
  -- the segments in the large disc are shared
  have hto : ∀ e, InDisc X U e → ∃ e', InDisc E U e' ∧ E.tail e' = X.tail e ∧
      E.head e' = X.head e := fun e he => by
    obtain ⟨e', he', hx⟩ := hEX.1.symm.subset ⟨e, he, rfl⟩
    exact ⟨e', he', (congrArg Prod.fst hx).symm, (congrArg Prod.snd hx).symm⟩
  have hfrom : ∀ e, InDisc E U e → ∃ e', InDisc X U e' ∧ X.tail e' = E.tail e ∧
      X.head e' = E.head e := fun e he => by
    obtain ⟨e', he', hx⟩ := hEX.1.subset ⟨e, he, rfl⟩
    exact ⟨e', he', (congrArg Prod.fst hx).symm, (congrArg Prod.snd hx).symm⟩
  refine ⟨⟨hfitX.1, fun e => ?_, fun x hx => ?_, fun x hx => ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · by_cases he : InDisc X U e
    · obtain ⟨e', -, ht, hh⟩ := hto e he
      unfold InDisc
      rw [← ht, ← hh]
      exact hfitE.2.1 e'
    · exact .inr (eq_empty_iff_forall_notMem.2 fun z hz =>
        notMem_interior_of_not_inDisc hfitX he hz.1 (hint hz.2))
  · exact eq_empty_iff_forall_notMem.2 fun z hz =>
      eq_empty_iff_forall_notMem.1 (hfitX.2.2.1 x hx) z ⟨hz.1, hint hz.2⟩
  · obtain ⟨e₁, e₂, e₃, e₄⟩ := hEX.2.2 (Fin.cast hnum.symm x) x hx rfl
    unfold InDisc
    rw [← e₁, ← e₂, ← e₃, ← e₄]
    exact hfitE.2.2.2 _ hx
  · rw [hRE.1]
    ext z
    constructor
    · rintro ⟨e, he, rfl⟩
      obtain ⟨e', -, ht, hh⟩ := hfrom e ⟨hU he.1, hU he.2⟩
      exact ⟨e', ⟨ht ▸ he.1, hh ▸ he.2⟩, by rw [ht, hh]⟩
    · rintro ⟨e, he, rfl⟩
      obtain ⟨e', -, ht, hh⟩ := hto e ⟨hU he.1, hU he.2⟩
      exact ⟨e', ⟨ht ▸ he.1, hh ▸ he.2⟩, by rw [ht, hh]⟩
  · have := hRE.2.1
    omega
  · intro x x' hx hxx
    obtain ⟨a, b, a', b'⟩ := hRE.2.2 x (Fin.cast hnum.symm x') hx hxx
    obtain ⟨e₁, e₂, e₃, e₄⟩ := hEX.2.2 (Fin.cast hnum.symm x') x'
      (show m ≤ (x' : ℕ) by omega) rfl
    exact ⟨a.trans e₁, b.trans e₂, a'.trans e₃, b'.trans e₄⟩
  · ext z
    constructor
    · rintro ⟨e, he, he₀, rfl⟩
      obtain ⟨e', he', ht, hh⟩ := hto e he
      exact ⟨e', he', fun h => he₀ ⟨ht ▸ h.1, hh ▸ h.2⟩, by rw [ht, hh]⟩
    · rintro ⟨e, he, he₀, rfl⟩
      obtain ⟨e', he', ht, hh⟩ := hfrom e he
      exact ⟨e', he', fun h => he₀ ⟨ht ▸ h.1, hh ▸ h.2⟩, by rw [ht, hh]⟩

variable {L : Canon.Link} {o c : ℝ × ℝ} {ρ₀ ρ r : ℝ} {m₀ m n : ℕ} {ι : Type} [Finite ι]
  {rad : ℕ → ℝ} {v : ι → ℕ → ℝ × ℝ} {fwd : ι → Bool} {A A' : Drawn L}

/-- **The enlarged drawing.**  It has outside the large disc the second drawing, in the small one
the tangle of the first, and polylines between; the passage to it keeps the crossing points in the
small disc, moves free points there along free arcs and is outside that between the two charts. -/
theorem exists_enlargedDrawing (hL : L.IsGeneric)
    (hcr : CrossesRim (Knot.Link.ofPeriodOne L (Equiv.refl _)) c r) (hρ₀ : 0 < ρ₀) (hlt : ρ₀ < ρ)
    (hfit : FitsDisc A.diagram (FoamCat.roundDisc o ρ₀) m₀)
    (himg : A.chart '' FoamCat.roundDisc o ρ₀ = FoamCat.roundDisc c r)
    (hfit' : FitsDisc A'.diagram (FoamCat.roundDisc o ρ) m)
    (himg' : A'.chart '' FoamCat.roundDisc o ρ = FoamCat.roundDisc c r)
    (hv : IsPolylines o ρ₀ ρ n rad v) (hl : RimLines A A' o ρ₀ n v fwd) :
    ∃ A₁ : Drawn L,
      AgreeOutside A'.diagram A₁.diagram (FoamCat.roundDisc o ρ) m ∧
      TouchesRimAtEnds A₁.diagram (FoamCat.roundDisc o ρ) ∧
      EqOn A₁.chart A'.chart (interior (FoamCat.roundDisc o ρ))ᶜ ∧
      A₁.chart '' FoamCat.roundDisc o ρ = FoamCat.roundDisc c r ∧
      FitsDisc A₁.diagram (FoamCat.roundDisc o ρ₀) m ∧
      SameInside A.diagram A₁.diagram (FoamCat.roundDisc o ρ₀) m₀ m ∧
      {x | ∃ e, ¬InDisc A₁.diagram (FoamCat.roundDisc o ρ₀) e ∧
          x = (A₁.diagram.tail e, A₁.diagram.head e)} =
        {x | ∃ e, ¬InDisc A'.diagram (FoamCat.roundDisc o ρ) e ∧
          x = (A'.diagram.tail e, A'.diagram.head e)} ∪
          range (Enlarging.Joins.ends (n := n) v fwd) ∧
      (∀ x : Fin A.diagram.numCrossings, m₀ ≤ (x : ℕ) → ∀ p,
        Placement.IsCrossPoint A.diagram x p → A.chart.trans A₁.chart.symm p = p) ∧
      (∀ x ∈ freeSupport A.diagram, x ∈ FoamCat.roundDisc o ρ₀ →
        JoinedIn (freeSupport A₁.diagram) (A.chart.trans A₁.chart.symm x) x) ∧
      (∀ i, arcFrom v n i 0 ⊆ freeSupport A₁.diagram) ∧
      EqOn (A.chart.trans A₁.chart.symm) (A.chart.trans A'.chart.symm)
        (interior (FoamCat.roundDisc o ρ₀))ᶜ := by
  have hρ : 0 < ρ := hρ₀.trans hlt
  have hr := hcr.radius_pos.ne'
  obtain ⟨F, hFU, hFφ, hs⟩ := exists_stretches hcr hfit himg hρ₀ hlt hfit' himg' hv hl
  obtain ⟨E, hEA, hEfit, hEfit₀, hRE, hEring⟩ := hs.toJoins.exists_diagram A.apart A'.apart
  set U₀ := FoamCat.roundDisc o ρ₀ with hU₀
  set U := FoamCat.roundDisc o ρ with hU
  -- the chart in the large disc
  set g := F.symm.trans A.chart with hg
  have hgU : g '' U = FoamCat.roundDisc c r := by
    rw [hg, show ⇑(F.symm.trans A.chart) = ⇑A.chart ∘ ⇑F.symm from rfl, image_comp, ← hFU,
      ← image_comp _ _ U₀, F.symm_comp_self, image_id, himg]
  have hgH : EqOn g A'.chart (frontier U) := fun x hx => by
    rw [← hFU, ← F.image_frontier] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    show A.chart (F.symm (F y)) = _
    rw [F.symm_apply_apply, hFφ hy]
    exact (A'.chart.apply_symm_apply _).symm
  have hcomp : ∀ D : Drawn L, ∀ _ : Fin D.diagram.numEdges, Nonempty (Fin L.numComponents) :=
    fun D e => by
      obtain ⟨-, -, comp, -⟩ := D.draws
      exact ⟨comp e⟩
  obtain ⟨X, hag, hsame, hrim, heqH, heqg, himgX⟩ := exists_drawn_glued hL hρ hcr A'.uncoloured
    A'.apart hfit' hEA hEfit
    (.inl fun x hx => (corners_subset_of_fits hEfit₀ hx).trans hs.subset) A'.draws.1 himg' hgU hgH
    (fun e _ => hcomp A' e)
    (fun f hf => by
      obtain ⟨f', -⟩ := hs.exists_source hRE hEring hf
      exact hcomp A f')
    (fun _ => by
      obtain ⟨co, uo, hrun⟩ := exists_runsAlong_not_inDisc A'.draws hcr himg'
      exact ⟨co, uo, by rwa [← interior_roundDisc_eq hr]⟩)
    (fun hne => by
      obtain ⟨comp, u, hrun⟩ := exists_runsAlong_inDisc A.draws hcr himg hfit.2.1
      exact hs.exists_runsAlong hRE hEring hEfit hEfit₀ hrun)
  have hfitX := hag.2.2.2.2.2.2.1
  obtain ⟨hfitX₀, hRX, hXring⟩ := inside_of_glued hs.subset hEfit₀ hfitX hsame hRE
  rw [hEring] at hXring
  have hU₀U : U₀ ⊆ U := fun x hx => interior_subset (hs.subset hx)
  -- the passage in the small disc
  have hgin : ∀ x ∈ U₀, A.chart.trans X.chart.symm x = F x := fun x hx => by
    show X.chart.symm (A.chart x) = F x
    rw [X.chart.symm_apply_eq, heqg (hFU.subset (mem_image_of_mem F hx))]
    show A.chart x = A.chart (F.symm (F x))
    rw [F.symm_apply_apply]
  set S : Set (ℝ × ℝ) := {p | ∃ x : Fin A.diagram.numCrossings,
    m₀ ≤ (x : ℕ) ∧ Placement.IsCrossPoint A.diagram x p} with hSdef
  have hfree : ∀ f, InDisc A.diagram U₀ f →
      F '' segment ℝ (A.diagram.tail f) (A.diagram.head f) \ S ⊆ freeSupport X.diagram :=
    fun f hf w hw => hs.mem_freeSupport hRX hXring hfitX hFU
      (fun e he x => mem_ends_of_not_inDisc X.draws hcr himgX hfitX he) hf hw.1
      fun x hx hp => hw.2 ⟨x, hx, hp⟩
  refine ⟨X, hag, hrim, heqH, himgX, hfitX₀, hRX, ?_, fun x hx p hp => ?_, fun x hx hxU => ?_,
    fun i => ?_, fun x hx => ?_⟩
  · ext z
    constructor
    · rintro ⟨e, he, rfl⟩
      by_cases hin : InDisc X.diagram U e
      · exact .inr (hXring.subset ⟨e, hin, he, rfl⟩)
      · exact .inl (hag.2.2.2.2.2.2.2.1.symm.subset ⟨e, hin, rfl⟩)
    · rintro (hz | hz)
      · obtain ⟨e, he, rfl⟩ := hag.2.2.2.2.2.2.2.1.subset hz
        exact ⟨e, fun h => he ⟨hU₀U h.1, hU₀U h.2⟩, rfl⟩
      · obtain ⟨e, -, he, rfl⟩ := hXring.symm.subset hz
        exact ⟨e, he, rfl⟩
  · rw [hgin p, hs.cross_fixed x hx p hp]
    have hmem := hfit.2.2.2 x hx
    exact (strictConvex_roundDisc o ρ₀).convex.segment_subset hmem.1.1 hmem.1.2 hp.1
  · obtain ⟨e, hxe⟩ := mem_iUnion.1 hx.1
    obtain ⟨f, hf, hxf⟩ : ∃ f, InDisc A.diagram U₀ f ∧
        x ∈ segment ℝ (A.diagram.tail f) (A.diagram.head f) := by
      by_cases he : InDisc A.diagram U₀ e
      · exact ⟨e, he, hxe⟩
      obtain ⟨htail, hhead⟩ := exists_inDisc_at_rim A.draws hcr himg hfit he
      rcases mem_ends_of_not_inDisc A.draws hcr himg hfit he hxe hxU with rfl | rfl
      · obtain ⟨f, hf, hff⟩ := htail hxU
        exact ⟨f, hf, hff ▸ right_mem_segment ℝ _ _⟩
      · obtain ⟨f, hf, hff⟩ := hhead hxU
        exact ⟨f, hf, hff ▸ left_mem_segment ℝ _ _⟩
    rw [hgin x hxU]
    refine joinedIn_stretched (A.diagram.tail_ne_head f) (hs.segment_subset_image hf)
      (hs.core_order hf) (fun p hp hpF => ?_) (hfree f hf) hxf fun ⟨y, _, hy⟩ => hx.2 y hy
    obtain ⟨y, hy, hp⟩ := hp
    refine ⟨?_, hs.cross_fixed y hy p hp⟩
    rw [hs.image_eq f hf] at hpF
    rcases hpF with hpF | hpF
    · exact hpF
    · obtain ⟨j, -, hj⟩ := mem_iUnion₂.1 hpF
      exact absurd hj (hs.crossPoint_notMem_arcFrom hy hp j 0)
  · obtain ⟨f, hf, hend⟩ : ∃ f, InDisc A.diagram U₀ f ∧
        (v i 0 = A.diagram.tail f ∨ v i 0 = A.diagram.head f) := by
      cases hi : fwd i
      · obtain ⟨f, hf, hfv⟩ := hs.inner_start i hi
        exact ⟨f, hf, .inl hfv.symm⟩
      · obtain ⟨f, hf, hfv⟩ := hs.inner_end i hi
        exact ⟨f, hf, .inr hfv.symm⟩
    exact fun w hw => hfree f hf ⟨hs.arcFrom_subset_image hf hend 0 hw,
      fun ⟨x, hx, hp⟩ => hs.crossPoint_notMem_arcFrom hx hp i 0 hw⟩
  · show X.chart.symm (A.chart x) = A'.chart.symm (A.chart x)
    have hy : A'.chart.symm (A.chart x) ∉ interior U := fun h => hx <| by
      have h' := mem_image_of_mem A'.chart h
      rwa [A'.chart.image_interior, himg', A'.chart.apply_symm_apply, ← himg,
        ← A.chart.image_interior, A.chart.injective.mem_set_image] at h'
    rw [X.chart.symm_apply_eq, heqH hy, A'.chart.apply_symm_apply]

end FloerLinks.LocalMaps

end
