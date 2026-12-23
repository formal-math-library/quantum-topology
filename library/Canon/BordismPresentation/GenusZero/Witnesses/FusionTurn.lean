/-
The turn of the standard four-holed sphere which moves the fusion model to its mirror image.
-/
import Canon.BordismPresentation.GenusZero.Witnesses.FourHoles
import Canon.BordismPresentation.GenusZero.Witnesses.FusionChart
import Canon.Lemmas.BordismPresentation.GenusZero.AxialIsotopy
import Canon.Lemmas.BordismPresentation.GenusZero.ImageMarking
import Canon.Lemmas.BordismPresentation.GenusZero.PantsRotation
import Canon.Lemmas.BordismPresentation.Markings.PieceType.SideModel
import Canon.Surface.LegoGraph.Witnesses.MirrorMarking

/-!
# The turn of the four-holed sphere

An orientation-preserving homeomorphism `r` of the standard four-holed sphere moves its four
circles one step cyclically, lowest points to lowest points, and carries the standard marking with
curve `|z + 1| = 2` exactly onto the mirror one.  Its square differs by a symmetry `A` of the first
marking from a map which commutes with conjugation and fixes the boundary, so is isotopic to the
identity: the mirror marking goes under `r` to the first one, up to isotopy.

## Main results

* `BordismPresentation.GenusZero.exists_fusionTurn`.
-/

open Set Metric Surface
open scoped ComplexConjugate Topology

noncomputable section

namespace BordismPresentation.GenusZero

open Surface.Planar

/-- Two bijections of closed sets which agree where these meet, and whose images meet in the image
of that meeting, glue to one of the unions. -/
theorem exists_glue_bijOn {f g : ℂ → ℂ} {P Q P' Q' : Set ℂ} (hP : IsClosed P) (hQ : IsClosed Q)
    (hf : ContinuousOn f P) (hg : ContinuousOn g Q) (hfb : BijOn f P P') (hgb : BijOn g Q Q')
    (hfg : EqOn f g (P ∩ Q)) (hmeet : P' ∩ Q' ⊆ f '' (P ∩ Q)) :
    ∃ h : ℂ → ℂ, ContinuousOn h (P ∪ Q) ∧ BijOn h (P ∪ Q) (P' ∪ Q') ∧ EqOn h f P ∧ EqOn h g Q := by
  classical
  have hef : EqOn (P.piecewise f g) f P := piecewise_eqOn P f g
  have heg : EqOn (P.piecewise f g) g Q := fun z hz => by
    by_cases h : z ∈ P
    · rw [hef h]
      exact hfg ⟨h, hz⟩
    · exact piecewise_eq_of_notMem P f g h
  refine ⟨P.piecewise f g,
    (hf.congr hef).union_of_isClosed (hg.congr heg) hP hQ, ?_, hef, heg⟩
  have hb1 := hfb.congr hef.symm
  have hb2 := hgb.congr heg.symm
  refine hb1.union hb2 ?_
  rintro z (hz | hz) w (hw | hw) e
  · exact hb1.injOn hz hw e
  · have hm : P.piecewise f g z ∈ f '' (P ∩ Q) :=
      hmeet ⟨hb1.mapsTo hz, e ▸ hb2.mapsTo hw⟩
    obtain ⟨v, ⟨hvP, hvQ⟩, hv⟩ := hm
    have e1 : v = z := hb1.injOn hvP hz ((hef hvP).trans hv)
    exact e1 ▸ hb2.injOn hvQ hw ((hef hvP).trans (hv.trans e))
  · have hm : P.piecewise f g w ∈ f '' (P ∩ Q) :=
      hmeet ⟨hb1.mapsTo hw, e ▸ hb2.mapsTo hz⟩
    obtain ⟨v, ⟨hvP, hvQ⟩, hv⟩ := hm
    have e1 : v = w := hb1.injOn hvP hw ((hef hvP).trans hv)
    exact e1 ▸ hb2.injOn hz hvQ (e.trans ((hef hvP).trans hv).symm)
  · exact hb2.injOn hz hw e

/-- **The turn of the standard four-holed sphere.** -/
theorem exists_fusionTurn :
    ∃ (r : ℂ → ℂ) (g : ℂ ≃ₜ ℂ), ContinuousOn r (holedDisc 4 fourHoles) ∧
      BijOn r (holedDisc 4 fourHoles) (holedDisc 4 fourHoles) ∧
      BijOn r (openHoledDisc 4 fourHoles) (openHoledDisc 4 fourHoles) ∧
      (∀ z ∈ openHoledDisc 4 fourHoles, IsOrientationPreservingAt r z) ∧
      (∀ C ∈ circles 4 fourHoles, r '' C ∈ circles 4 fourHoles) ∧
      MapsTo r (vertices 4 fourHoles) (vertices 4 fourHoles) ∧
      r '' fusionCurve = mirror '' fusionCurve ∧ r fusionPoint = mirror fusionPoint ∧
      (fun s => r '' s) '' fusionSeams = (fun s => mirror '' s) '' fusionSeams ∧
      Homeomorph.IsotopicThrough (Homeomorph.fixing (openHoledDisc 4 fourHoles)ᶜ) g 1 ∧
      g '' fusionCurve = r '' (mirror '' fusionCurve) ∧
      g fusionPoint = r (mirror fusionPoint) ∧
      (fun s => g '' s) '' fusionSeams = (fun s => r '' (mirror '' s)) '' fusionSeams := by
  classical
  obtain ⟨ω, -, hωc, hωi, hωl, hωr, hωout, hωs⟩ := exists_fusionChart
  obtain ⟨ρ, hρc, hρb, -, -, hρconj, hρκ, hρs⟩ := exists_axialPantsRotation
  set K := holedDisc 2 pantsHoles with hK
  set D := holedDisc 4 fourHoles with hD
  set O := openHoledDisc 4 fourHoles with hO
  set P : Set ℂ := {z | ‖z + 1‖ ≤ 2 ∧ 1 / 2 ≤ ‖z + 2‖ ∧ 1 / 2 ≤ ‖z‖} with hPdef
  set Q : Set ℂ := {z | ‖z‖ ≤ 4 ∧ 2 ≤ ‖z + 1‖ ∧ 1 / 2 ≤ ‖z - 2‖} with hQdef
  have hmir : ∀ z : ℂ, ‖mirror z + 1‖ = ‖z - 1‖ := fun z => by
    simpa [mirror, sub_neg_eq_add] using FusionWitness.norm_mirror_sub z (-1)
  have hmir0 : ∀ z : ℂ, ‖mirror z‖ = ‖z‖ := fun z => by simp [mirror]
  have hmir2 : ∀ z : ℂ, ‖mirror z - 2‖ = ‖z + 2‖ ∧ ‖mirror z + 2‖ = ‖z - 2‖ := fun z =>
    ⟨by simpa [mirror, sub_neg_eq_add, map_ofNat] using FusionWitness.norm_mirror_sub z 2,
      by simpa [mirror, sub_neg_eq_add, map_ofNat] using FusionWitness.norm_mirror_sub z (-2)⟩
  have hDPQ : D = P ∪ Q := by
    ext z
    rw [hD, mem_four_iff]
    have n1 : ‖z‖ ≤ ‖z + 1‖ + 1 := by simpa using norm_sub_le (z + 1) 1
    have n2 : ‖z + 1‖ ≤ ‖z + 2‖ + 1 := by
      simpa [show z + 2 - 1 = z + 1 by ring] using norm_sub_le (z + 2) 1
    have n3 : ‖z + 1‖ ≤ ‖z‖ + 1 := by simpa using norm_add_le z 1
    have n4 : 3 ≤ ‖z + 1‖ + ‖z - 2‖ := by
      simpa [show z + 1 - (z - 2) = 3 by ring] using norm_sub_le (z + 1) (z - 2)
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact (le_total ‖z + 1‖ 2).imp (⟨·, h2, h3⟩) (⟨h1, ·, h4⟩)
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;>
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hP : IsClosed P :=
    (isClosed_le (by fun_prop : Continuous fun z : ℂ => ‖z + 1‖) continuous_const).inter
      ((isClosed_le continuous_const (by fun_prop : Continuous fun z : ℂ => ‖z + 2‖)).inter
        (isClosed_le continuous_const continuous_norm))
  have hQ : IsClosed Q :=
    (isClosed_le continuous_norm continuous_const).inter
      ((isClosed_le continuous_const (by fun_prop : Continuous fun z : ℂ => ‖z + 1‖)).inter
        (isClosed_le continuous_const (by fun_prop : Continuous fun z : ℂ => ‖z - 2‖)))
  -- the chart of the outer piece
  have νl : ∀ z : ℂ, ‖z + 1‖ ≤ 2 → ω.symm z = (z - 3) / 4 := fun z hz => by
    rw [Homeomorph.symm_apply_eq, hωl ((z - 3) / 4) ?_]
    · ring
    · rw [show (z - 3) / 4 + 1 = (z + 1) / 4 by ring, norm_div, Complex.norm_ofNat]
      linarith
  have νr : ∀ z : ℂ, ‖z - 2‖ ≤ 1 / 2 → ω.symm z = z - 1 := fun z hz => by
    rw [Homeomorph.symm_apply_eq, hωr (z - 1) (by rwa [show z - 1 - 1 = z - 2 by ring])]
    ring
  have νo : ∀ z : ℂ, 4 ≤ ‖z‖ → ω.symm z = z / 2 := fun z hz => by
    rw [Homeomorph.symm_apply_eq, hωout (z / 2) (by rw [norm_div, Complex.norm_ofNat]; linarith)]
    ring
  have hωmem : ∀ u, ω u ∈ Q ↔ u ∈ K := fun u => by
    have a : ‖ω u‖ ≤ 4 ↔ ‖u‖ ≤ 2 := by
      constructor <;> intro h <;> by_contra hc <;> rw [not_le] at hc
      · rw [hωout u hc.le, norm_mul, Complex.norm_ofNat] at h
        linarith
      · have e := νo _ hc.le
        rw [ω.symm_apply_apply] at e
        have := congrArg norm e
        rw [norm_div, Complex.norm_ofNat] at this
        linarith
    have b : 2 ≤ ‖ω u + 1‖ ↔ 1 / 2 ≤ ‖u + 1‖ := by
      constructor <;> intro h <;> by_contra hc <;> rw [not_le] at hc
      · rw [hωl u hc.le, show 4 * u + 3 + 1 = 4 * (u + 1) by ring, norm_mul,
          Complex.norm_ofNat] at h
        linarith
      · have e := νl _ hc.le
        rw [ω.symm_apply_apply] at e
        rw [e, show (ω u - 3) / 4 + 1 = (ω u + 1) / 4 by ring, norm_div, Complex.norm_ofNat] at h
        linarith
    have c : 1 / 2 ≤ ‖ω u - 2‖ ↔ 1 / 2 ≤ ‖u - 1‖ := by
      constructor <;> intro h <;> by_contra hc <;> rw [not_le] at hc
      · rw [hωr u hc.le, show u + 1 - 2 = u - 1 by ring] at h
        linarith
      · have e := νr _ hc.le
        rw [ω.symm_apply_apply] at e
        rw [e, show ω u - 1 - 1 = ω u - 2 by ring] at h
        linarith
    rw [hK, Markings.mem_closedPants, hQdef, mem_ofPred_eq, a, b, c]
  have hνb : BijOn ω.symm Q K :=
    ⟨fun z hz => (hωmem _).1 (by rwa [ω.apply_symm_apply]), ω.symm.injective.injOn,
      fun u hu => ⟨ω u, (hωmem u).2 hu, ω.symm_apply_apply u⟩⟩
  have hωb : BijOn ω K Q :=
    ⟨fun u hu => (hωmem u).2 hu, ω.injective.injOn,
      fun z hz => ⟨ω.symm z, hνb.mapsTo hz, ω.apply_symm_apply z⟩⟩
  have hsh : BijOn (fun z : ℂ => z + 1) P K := by
    refine ⟨fun z hz => Markings.mem_closedPants.2 ?_, (add_left_injective 1).injOn, fun u hu => ?_⟩
    · rw [show z + 1 + 1 = z + 2 by ring, add_sub_cancel_right]
      exact hz
    · refine ⟨u - 1, ?_, sub_add_cancel u 1⟩
      rw [hPdef, mem_ofPred_eq, sub_add_cancel, show u - 1 + 2 = u + 1 by ring]
      exact Markings.mem_closedPants.1 hu
  have hsh' : BijOn (fun u : ℂ => u - 1) K P :=
    ⟨fun u hu => by
      rw [hPdef, mem_ofPred_eq, sub_add_cancel, show u - 1 + 2 = u + 1 by ring]
      exact Markings.mem_closedPants.1 hu,
     (sub_left_injective).injOn,
     fun z hz => ⟨z + 1, hsh.mapsTo hz, add_sub_cancel_right z 1⟩⟩
  have hmirb : ∀ A : Set ℂ, BijOn mirror (mirror ⁻¹' A) A := fun A =>
    ⟨mapsTo_preimage _ _, FusionWitness.mirrorHomeo.injective.injOn,
      fun z hz => ⟨mirror z, by rwa [mem_preimage, FusionWitness.mirror_mirror],
        FusionWitness.mirror_mirror z⟩⟩
  have hmK : mirror ⁻¹' K = K := by
    ext z
    rw [mem_preimage, hK, Markings.mem_closedPants, Markings.mem_closedPants, hmir0, hmir]
    have : ‖mirror z - 1‖ = ‖z + 1‖ := by
      rw [← hmir (mirror z), FusionWitness.mirror_mirror]
    rw [this]
    tauto
  -- the two maps
  set r₁ : ℂ → ℂ := fun z => z + 2
  set r₂ : ℂ → ℂ := fun z => mirror (ω (mirror (ρ (ρ (ω.symm z))))) with hr₂
  set A₁ : ℂ → ℂ := fun z => ω (ρ (ρ (z + 1))) with hA₁
  set A₂ : ℂ → ℂ := fun z => ρ (ω.symm z) - 1 with hA₂
  have hρρ : BijOn (fun z => ρ (ρ z)) K K := hρb.comp hρb
  have hρρc : ContinuousOn (fun z => ρ (ρ z)) K := hρc.comp hρc hρb.mapsTo
  have hr₁b : BijOn r₁ P (mirror ⁻¹' P) := by
    refine ⟨fun z hz => ?_, (add_left_injective 2).injOn, fun z hz => ?_⟩
    · rw [mem_preimage, hPdef, mem_ofPred_eq, hmir, (hmir2 _).2, hmir0,
        show z + 2 - 1 = z + 1 by ring, add_sub_cancel_right]
      exact ⟨hz.1, hz.2.2, hz.2.1⟩
    · rw [mem_preimage, hPdef, mem_ofPred_eq, hmir, (hmir2 _).2, hmir0] at hz
      refine ⟨z - 2, ?_, sub_add_cancel z 2⟩
      rw [hPdef, mem_ofPred_eq, show z - 2 + 1 = z - 1 by ring, sub_add_cancel]
      exact ⟨hz.1, hz.2.2, hz.2.1⟩
  have hmQ : BijOn mirror Q (mirror ⁻¹' Q) :=
    ⟨fun z hz => by rwa [mem_preimage, FusionWitness.mirror_mirror],
      FusionWitness.mirrorHomeo.injective.injOn,
      fun z hz => ⟨mirror z, hz, FusionWitness.mirror_mirror z⟩⟩
  have hr₂b : BijOn r₂ Q (mirror ⁻¹' Q) :=
    hmQ.comp (hωb.comp ((hmK ▸ hmirb K).comp (hρρ.comp hνb)))
  have hA₁b : BijOn A₁ P Q := hωb.comp (hρρ.comp hsh)
  have hA₂b : BijOn A₂ Q P := hsh'.comp (hρb.comp hνb)
  have hr₂c : ContinuousOn r₂ Q :=
    (FusionWitness.mirrorHomeo.continuous.comp (ω.continuous.comp
      FusionWitness.mirrorHomeo.continuous)).comp_continuousOn
      (hρρc.comp ω.symm.continuous.continuousOn hνb.mapsTo)
  have hA₁c : ContinuousOn A₁ P :=
    ω.continuous.comp_continuousOn (hρρc.comp (continuous_id.add continuous_const).continuousOn
      hsh.mapsTo)
  have hA₂c : ContinuousOn A₂ Q :=
    (hρc.comp ω.symm.continuous.continuousOn hνb.mapsTo).sub continuousOn_const
  -- the values of the rotation on the three circles
  have hrimK : ∀ u : ℂ, ‖u‖ = 2 ∨ ‖u + 1‖ = 1 / 2 ∨ ‖u - 1‖ = 1 / 2 →
      u ∈ K \ openHoledDisc 2 pantsHoles := fun u hu => by
    rw [hK, pants_boundary_eq]
    simp only [mem_union, mem_sphere_iff_norm, sub_zero, sub_neg_eq_add]
    tauto
  have ρO : ∀ u : ℂ, ‖u‖ = 2 → ρ u = 1 - conj u / 4 ∧ ‖ρ u - 1‖ = 1 / 2 := fun u hu => by
    rw [hρκ (hrimK u (Or.inl hu))]
    exact (boundaryTurn_circles u).2.2 hu
  have ρL : ∀ u : ℂ, ‖u + 1‖ = 1 / 2 → ρ u = -4 * conj (u + 1) ∧ ‖ρ u‖ = 2 := fun u hu => by
    rw [hρκ (hrimK u (Or.inr (Or.inl hu)))]
    exact (boundaryTurn_circles u).2.1 hu
  have ρR : ∀ u : ℂ, ‖u - 1‖ = 1 / 2 → ρ u = u - 2 ∧ ‖ρ u + 1‖ = 1 / 2 := fun u hu => by
    rw [hρκ (hrimK u (Or.inr (Or.inr hu)))]
    exact (boundaryTurn_circles u).1 hu
  have cm : ∀ u : ℂ, mirror u = -conj u := fun _ => rfl
  -- on the curve
  have hc₂ : ∀ z : ℂ, ‖z + 1‖ = 2 → r₂ z = z + 2 ∧ A₂ z = -1 - conj (z + 1) := fun z hz => by
    have hu : ‖(z - 3) / 4 + 1‖ = 1 / 2 := by
      rw [show (z - 3) / 4 + 1 = (z + 1) / 4 by ring, norm_div, Complex.norm_ofNat, hz]
      norm_num
    obtain ⟨e1, n1⟩ := ρL _ hu
    obtain ⟨e2, n2⟩ := ρO _ n1
    have n3 : ‖mirror (ρ (ρ ((z - 3) / 4))) + 1‖ ≤ 1 / 2 := by rw [hmir, n2]
    constructor
    · rw [hr₂]
      beta_reduce
      rw [νl z hz.le, hωl _ n3, e2, e1, cm, cm]
      simp [map_ofNat]
      ring
    · rw [hA₂]
      beta_reduce
      rw [νl z hz.le, e1]
      simp [map_ofNat]
      ring
  have hc₁ : ∀ z : ℂ, ‖z + 1‖ = 2 → A₁ z = -1 - conj (z + 1) := fun z hz => by
    obtain ⟨e1, n1⟩ := ρO _ hz
    obtain ⟨e2, n2⟩ := ρR _ n1
    rw [hA₁]
    beta_reduce
    rw [hωl _ n2.le, e2, e1]
    ring
  have hPQ : ∀ z ∈ P ∩ Q, ‖z + 1‖ = 2 := fun z hz => le_antisymm hz.1.1 hz.2.2.1
  obtain ⟨r, hrc, hrb, hr1, hr2⟩ := exists_glue_bijOn hP hQ
    (continuous_id.add continuous_const).continuousOn hr₂c hr₁b hr₂b
    (fun z hz => ((hc₂ z (hPQ z hz)).1).symm) (by
      rintro y ⟨h1, h2⟩
      obtain ⟨x, hx, rfl⟩ := hr₁b.surjOn h1
      refine mem_image_of_mem _ ⟨hx, ?_⟩
      have e : ‖x + 1‖ = 2 := by
        refine le_antisymm hx.1 ?_
        have h := h2.2.1
        rwa [hmir, show r₁ x - 1 = x + 1 by show x + 2 - 1 = x + 1; ring] at h
      refine ⟨?_, e.ge, ?_⟩
      · have := norm_sub_le (x + 1) 1
        rw [add_sub_cancel_right, norm_one] at this
        linarith
      · have := norm_sub_le (x + 1) (x - 2)
        rw [show x + 1 - (x - 2) = (3 : ℂ) by ring, Complex.norm_ofNat] at this
        linarith)
  obtain ⟨A, hAc, hAb, hA1, hA2⟩ := exists_glue_bijOn hP hQ hA₁c hA₂c hA₁b hA₂b
    (fun z hz => by rw [hc₁ z (hPQ z hz), (hc₂ z (hPQ z hz)).2]) (by
      rintro y ⟨h1, h2⟩
      have e : ‖y + 1‖ = 2 := le_antisymm h2.1 h1.2.1
      have e' : ‖-1 - conj (y + 1) + 1‖ = 2 := by
        rw [show -1 - conj (y + 1) + 1 = -conj (y + 1) by ring, norm_neg, Complex.norm_conj, e]
      set x := -1 - conj (y + 1) with hx
      have hxm : x ∈ P ∩ Q := by
        have a1 := norm_sub_le (x + 1) 1
        rw [add_sub_cancel_right, norm_one, e'] at a1
        have a2 := norm_sub_norm_le (x + 1) (-1)
        rw [sub_neg_eq_add, show x + 1 + 1 = x + 2 by ring, norm_neg, norm_one, e'] at a2
        have a3 := norm_sub_norm_le (x + 1) 1
        rw [add_sub_cancel_right, norm_one, e'] at a3
        have a4 := norm_sub_norm_le (3 : ℂ) (x + 1)
        rw [show (3 : ℂ) - (x + 1) = -(x - 2) by ring, norm_neg, Complex.norm_ofNat, e'] at a4
        exact ⟨⟨e'.le, by linarith, by linarith⟩, ⟨by linarith, e'.ge, by linarith⟩⟩
      refine ⟨x, hxm, ?_⟩
      rw [hc₁ x e', hx]
      simp
      ring)
  have hmir' : mirror ⁻¹' P ∪ mirror ⁻¹' Q = D := by
    ext z
    rw [← preimage_union, mem_preimage, ← hDPQ, hD, mem_four_iff, mem_four_iff, hmir0,
      (hmir2 z).1, (hmir2 z).2]
    tauto
  rw [← hDPQ] at hrc hrb hAc hAb
  rw [hmir'] at hrb
  rw [union_comm, ← hDPQ] at hAb
  -- the four circles
  have hPof : ∀ z, ‖z + 2‖ = 1 / 2 ∨ ‖z‖ = 1 / 2 → z ∈ P := fun z hz => by
    have hz' : z ∈ D := (mem_four_rim_iff.2 (by tauto)).1
    refine ((hDPQ.subset hz').resolve_right fun h => ?_)
    have h1 : ‖z + 1‖ ≤ ‖z + 2‖ + 1 := by
      simpa [show z + 2 - 1 = z + 1 by ring] using norm_sub_le (z + 2) 1
    have h2 : ‖z + 1‖ ≤ ‖z‖ + 1 := by simpa using norm_add_le z 1
    rcases hz with e | e <;> linarith [h.2.1]
  have hQof : ∀ z, ‖z‖ = 4 ∨ ‖z - 2‖ = 1 / 2 → z ∈ Q := fun z hz => by
    have hz' : z ∈ D := (mem_four_rim_iff.2 (by tauto)).1
    refine ((hDPQ.subset hz').resolve_left fun h => ?_)
    have h1 : ‖z‖ ≤ ‖z + 1‖ + 1 := by simpa using norm_sub_le (z + 1) 1
    have h2 : 3 ≤ ‖z + 1‖ + ‖z - 2‖ := by
      simpa [show z + 1 - (z - 2) = 3 by ring] using norm_sub_le (z + 1) (z - 2)
    rcases hz with e | e <;> linarith [h.1]
  have ra : ∀ z, ‖z + 2‖ = 1 / 2 → r z = z + 2 ∧ ‖r z‖ = 1 / 2 := fun z hz => by
    rw [hr1 (hPof z (Or.inl hz))]
    exact ⟨rfl, hz⟩
  have rb : ∀ z, ‖z‖ = 1 / 2 → r z = z + 2 ∧ ‖r z - 2‖ = 1 / 2 := fun z hz => by
    rw [hr1 (hPof z (Or.inr hz))]
    exact ⟨rfl, by rw [← hz]; exact congrArg norm (add_sub_cancel_right z 2)⟩
  have rc : ∀ z, ‖z - 2‖ = 1 / 2 → r z = -8 * conj (z - 2) ∧ ‖r z‖ = 4 := fun z hz => by
    obtain ⟨e1, n1⟩ := ρR (z - 1) (by rwa [show z - 1 - 1 = z - 2 by ring])
    obtain ⟨e2, n2⟩ := ρL _ n1
    have e : r z = -8 * conj (z - 2) := by
      rw [hr2 (hQof z (Or.inr hz)), hr₂]
      beta_reduce
      rw [νr z hz.le, hωout _ (by rw [hmir0, n2]), e2, e1, cm, cm]
      simp [map_ofNat]
      ring
    refine ⟨e, ?_⟩
    rw [e, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_conj, hz]
    norm_num
  have rd : ∀ z, ‖z‖ = 4 → r z = -2 - conj z / 8 ∧ ‖r z + 2‖ = 1 / 2 := fun z hz => by
    obtain ⟨e1, n1⟩ := ρO (z / 2) (by rw [norm_div, Complex.norm_ofNat, hz]; norm_num)
    obtain ⟨e2, n2⟩ := ρR _ n1
    have n3 : ‖mirror (ρ (ρ (z / 2))) - 1‖ ≤ 1 / 2 := by
      have := hmir (mirror (ρ (ρ (z / 2))))
      rw [FusionWitness.mirror_mirror] at this
      rw [← this, n2]
    have e : r z = -2 - conj z / 8 := by
      rw [hr2 (hQof z (Or.inl hz)), hr₂]
      beta_reduce
      rw [νo z hz.ge, hωr _ n3, e2, e1, cm, cm]
      simp [map_ofNat]
      ring
    refine ⟨e, ?_⟩
    rw [e, show -2 - conj z / 8 + 2 = -(conj z / 8) by ring, norm_neg, norm_div,
      Complex.norm_conj, Complex.norm_ofNat, hz]
    norm_num
  have hrim : ∀ z ∈ D \ O, r z ∈ D \ O := fun z hz => by
    rw [hD, hO, mem_four_rim_iff] at hz ⊢
    rcases hz with h | h | h | h
    exacts [Or.inr (Or.inl (rd z h).2), Or.inr (Or.inr (Or.inl (ra z h).2)),
      Or.inr (Or.inr (Or.inr (rb z h).2)), Or.inl (rc z h).2]
  have hr4 : ∀ z ∈ D \ O, r (r (r (r z))) = z := fun z hz => by
    rw [hD, hO, mem_four_rim_iff] at hz
    rcases hz with h | h | h | h
    · obtain ⟨e1, n1⟩ := rd z h
      obtain ⟨e2, n2⟩ := ra _ n1
      obtain ⟨e3, n3⟩ := rb _ n2
      rw [(rc _ n3).1, e3, e2, e1]
      simp [map_ofNat]
      ring
    · obtain ⟨e1, n1⟩ := ra z h
      obtain ⟨e2, n2⟩ := rb _ n1
      obtain ⟨e3, n3⟩ := rc _ n2
      rw [(rd _ n3).1, e3, e2, e1]
      simp [map_ofNat]
      ring
    · obtain ⟨e1, n1⟩ := rb z h
      obtain ⟨e2, n2⟩ := rc _ n1
      obtain ⟨e3, n3⟩ := rd _ n2
      rw [(ra _ n3).1, e3, e2, e1]
      simp [map_ofNat]
      ring
    · obtain ⟨e1, n1⟩ := rc z h
      obtain ⟨e2, n2⟩ := rd _ n1
      obtain ⟨e3, n3⟩ := ra _ n2
      rw [(rb _ n3).1, e3, e2, e1]
      simp [map_ofNat]
      ring
  have hA4 : ∀ z ∈ D \ O, r (r (A z)) = z := fun z hz => by
    rw [hD, hO, mem_four_rim_iff] at hz
    rcases hz with h | h | h | h
    · obtain ⟨e1, n1⟩ := ρO (z / 2) (by rw [norm_div, Complex.norm_ofNat, h]; norm_num)
      have e : A z = -conj z / 8 := by
        rw [hA2 (hQof z (Or.inl h)), hA₂]
        beta_reduce
        rw [νo z h.ge, e1]
        simp [map_ofNat]
        ring
      have n : ‖A z‖ = 1 / 2 := by
        rw [e, norm_div, norm_neg, Complex.norm_conj, Complex.norm_ofNat, h]
        norm_num
      obtain ⟨f1, m1⟩ := rb _ n
      rw [(rc _ m1).1, f1, e]
      simp [map_ofNat]
      ring
    · obtain ⟨e1, n1⟩ := ρL (z + 1) (by rwa [show z + 1 + 1 = z + 2 by ring])
      obtain ⟨e2, n2⟩ := ρO _ n1
      have e : A z = z + 4 := by
        rw [hA1 (hPof z (Or.inl h)), hA₁]
        beta_reduce
        rw [hωr _ n2.le, e2, e1]
        simp [map_ofNat]
        ring
      obtain ⟨f1, m1⟩ := rc (A z) (by rw [e, show z + 4 - 2 = z + 2 by ring]; exact h)
      rw [(rd _ m1).1, f1, e]
      simp [map_ofNat]
      ring
    · obtain ⟨e1, n1⟩ := ρR (z + 1) (by rwa [add_sub_cancel_right])
      obtain ⟨e2, n2⟩ := ρL _ n1
      have e : A z = -8 * conj z := by
        rw [hA1 (hPof z (Or.inr h)), hA₁]
        beta_reduce
        rw [hωout _ n2.ge, e2, e1]
        simp [map_ofNat]
        ring
      have n : ‖A z‖ = 4 := by
        rw [e, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_conj, h]
        norm_num
      obtain ⟨f1, m1⟩ := rd _ n
      rw [(ra _ m1).1, f1, e]
      simp [map_ofNat]
      ring
    · obtain ⟨e1, n1⟩ := ρR (z - 1) (by rwa [show z - 1 - 1 = z - 2 by ring])
      have e : A z = z - 4 := by
        rw [hA2 (hQof z (Or.inr h)), hA₂]
        beta_reduce
        rw [νr z h.le, e1]
        ring
      obtain ⟨f1, m1⟩ := ra (A z) (by rw [e, show z - 4 + 2 = z - 2 by ring]; exact h)
      rw [(rb _ m1).1, f1, e]
      ring
  have hOD : O ⊆ D := openHoledDisc_subset 4 fourHoles
  have hropen : BijOn r O O := by
    refine ⟨fun z hz => ?_, hrb.injOn.mono hOD, fun y hy => ?_⟩
    · by_contra hc
      have hy : r z ∈ D \ O := ⟨hrb.mapsTo (hOD hz), hc⟩
      have h3 := hrim _ (hrim _ (hrim _ hy))
      have e := hrb.injOn (hOD hz) h3.1 (hr4 _ hy).symm
      exact (e.symm.subst (motive := (· ∈ D \ O)) h3).2 hz
    · obtain ⟨z, hz, e⟩ := hrb.surjOn (hOD hy)
      refine ⟨z, ?_, e⟩
      by_contra hc
      exact (e ▸ hrim z ⟨hz, hc⟩).2 hy
  -- conjugation and the upper half plane
  obtain ⟨νc, νi⟩ : (∀ z, ω.symm (conj z) = conj (ω.symm z)) ∧
      ∀ z : ℂ, 0 < z.im → 0 < (ω.symm z).im := by
    refine ⟨fun z => by rw [Homeomorph.symm_apply_eq, hωc, ω.apply_symm_apply], fun z hz => ?_⟩
    rcases lt_trichotomy (ω.symm z).im 0 with h | h | h
    · have h' := hωi (conj (ω.symm z)) (by simpa using h)
      rw [hωc, ω.apply_symm_apply, Complex.conj_im] at h'
      linarith
    · have h' := hωc (ω.symm z)
      rw [Complex.conj_eq_iff_im.2 h, ω.apply_symm_apply, eq_comm, Complex.conj_eq_iff_im] at h'
      linarith
    · exact h
  have hconjP : ∀ z, conj z ∈ P ↔ z ∈ P := fun z => by
    have : ∀ a : ℝ, ‖conj z + (a : ℂ)‖ = ‖z + (a : ℂ)‖ := fun a => by
      rw [show conj z + (a : ℂ) = conj (z + (a : ℂ)) by simp, Complex.norm_conj]
    have h1 : ‖conj z + 1‖ = ‖z + 1‖ := by simpa using this 1
    have h2 : ‖conj z + 2‖ = ‖z + 2‖ := by simpa using this 2
    simp only [hPdef, mem_ofPred_eq, h1, h2, Complex.norm_conj]
  have hconjD : ∀ z, conj z ∈ D ↔ z ∈ D := fun z => by
    have : ∀ a : ℝ, ‖conj z + (a : ℂ)‖ = ‖z + (a : ℂ)‖ := fun a => by
      rw [show conj z + (a : ℂ) = conj (z + (a : ℂ)) by simp, Complex.norm_conj]
    have h1 : ‖conj z + 2‖ = ‖z + 2‖ := by simpa using this 2
    have h2 : ‖conj z - 2‖ = ‖z - 2‖ := by simpa [← sub_eq_add_neg] using this (-2)
    rw [hD, mem_four_iff, mem_four_iff, h1, h2, Complex.norm_conj]
  have axial : ∀ {h f₁ f₂ : ℂ → ℂ}, EqOn h f₁ P → EqOn h f₂ Q →
      (∀ z ∈ P, f₁ (conj z) = conj (f₁ z) ∧ (0 < z.im → 0 < (f₁ z).im)) →
      (∀ z ∈ Q, f₂ (conj z) = conj (f₂ z) ∧ (0 < z.im → 0 < (f₂ z).im)) →
      ∀ z ∈ D, h (conj z) = conj (h z) ∧ (0 < z.im → 0 < (h z).im) := by
    intro h f₁ f₂ e₁ e₂ a₁ a₂ z hz
    rcases hDPQ.subset hz with hP' | hQ'
    · rw [e₁ hP', e₁ ((hconjP z).2 hP')]
      exact a₁ z hP'
    · have hQc : conj z ∈ Q := by
        have h1 : ‖conj z + 1‖ = ‖z + 1‖ := by
          rw [show conj z + 1 = conj (z + 1) by simp, Complex.norm_conj]
        have h2 : ‖conj z - 2‖ = ‖z - 2‖ := by
          rw [show conj z - 2 = conj (z - 2) by simp [map_ofNat], Complex.norm_conj]
        simpa only [hQdef, mem_ofPred_eq, h1, h2, Complex.norm_conj] using hQ'
      rw [e₂ hQ', e₂ hQc]
      exact a₂ z hQ'
  have hρ2 : ∀ u ∈ K, ρ (ρ (conj u)) = conj (ρ (ρ u)) ∧ (0 < u.im → 0 < (ρ (ρ u)).im) :=
    fun u hu => ⟨by rw [(hρconj u hu).1, (hρconj _ (hρb.mapsTo hu)).1],
      fun h => (hρconj _ (hρb.mapsTo hu)).2 ((hρconj u hu).2 h)⟩
  have hrax : ∀ z ∈ D, r (conj z) = conj (r z) ∧ (0 < z.im → 0 < (r z).im) := by
    refine axial hr1 hr2 (fun z _ => ?_) (fun z hz => ?_)
    · simp [map_ofNat]
    · obtain ⟨e, hi⟩ := hρ2 _ (hνb.mapsTo hz)
      refine ⟨by simp only [hr₂, νc, e, (mirror_conj_and_im _).1, hωc], fun h => ?_⟩
      simp only [hr₂, (mirror_conj_and_im _).2]
      exact hωi _ (by rw [(mirror_conj_and_im _).2]; exact hi (νi z h))
  have hAax : ∀ z ∈ D, A (conj z) = conj (A z) ∧ (0 < z.im → 0 < (A z).im) := by
    refine axial hA1 hA2 (fun z hz => ?_) (fun z hz => ?_)
    · obtain ⟨e, hi⟩ := hρ2 _ (hsh.mapsTo hz)
      refine ⟨?_, fun h => hωi _ (hi (by simpa using h))⟩
      simp only [hA₁]
      rw [show conj z + 1 = conj (z + 1) by simp, e, hωc]
    · obtain ⟨e, hi⟩ := hρconj _ (hνb.mapsTo hz)
      refine ⟨by simp only [hA₂, νc, e, map_sub, map_one], fun h => ?_⟩
      simpa [hA₂] using hi (νi z h)
  -- the map which fixes the boundary
  set g₀ : ℂ → ℂ := fun z => r (r (A z)) with hg₀
  have hg₀b : BijOn g₀ D D := hrb.comp (hrb.comp hAb)
  have hg₀c : ContinuousOn g₀ D :=
    hrc.comp (hrc.comp hAc hAb.mapsTo) (hrb.mapsTo.comp hAb.mapsTo)
  set k : ℂ → ℂ := D.piecewise g₀ id with hk
  have hkD : EqOn k g₀ D := piecewise_eqOn D _ _
  have hkout : ∀ z, z ∉ O → k z = z := fun z hz => by
    by_cases h : z ∈ D
    · rw [hkD h]
      exact hA4 z ⟨h, hz⟩
    · exact piecewise_eq_of_notMem D _ _ h
  have hkD' : ∀ z, z ∉ D → k z = z := fun z h => piecewise_eq_of_notMem D _ _ h
  have hOopen : IsOpen O := isOpen_openHoledDisc 4 fourHoles
  have hDclosed : IsClosed D :=
    isClosed_closedBall.sdiff (isOpen_biUnion fun _ _ => isOpen_ball)
  have hkc : Continuous k := by
    rw [← continuousOn_univ, show (univ : Set ℂ) = D ∪ Oᶜ from
      (eq_univ_of_forall fun z => (em (z ∈ O)).imp (fun h => hOD h) id).symm]
    exact (hg₀c.congr hkD).union_of_isClosed
      (continuousOn_id.congr fun z hz => hkout z hz) hDclosed hOopen.isClosed_compl
  have hkb : Function.Bijective k := by
    constructor
    · intro a b e
      have side : ∀ {a b : ℂ}, a ∈ D → b ∉ D → k a ≠ k b := fun {a b} ha hb e => by
        rw [hkD' b hb, hkD ha] at e
        exact hb (e ▸ hg₀b.mapsTo ha)
      by_cases ha : a ∈ D <;> by_cases hb : b ∈ D
      · exact hg₀b.injOn ha hb (by rwa [hkD ha, hkD hb] at e)
      · exact absurd e (side ha hb)
      · exact absurd e.symm (side hb ha)
      · rwa [hkD' a ha, hkD' b hb] at e
    · intro y
      by_cases hy : y ∈ D
      · obtain ⟨x, hx, e⟩ := hg₀b.surjOn hy
        exact ⟨x, (hkD hx).trans e⟩
      · exact ⟨y, hkD' y hy⟩
  have hOout : ∀ z : ℂ, 4 ≤ ‖z - ((0 : ℝ) : ℂ)‖ → z ∉ O := fun z hz h => by
    rw [hO, FusionWitness.mem_openHoledDisc_iff] at h
    simp at hz
    linarith [h.1]
  obtain ⟨g, hg⟩ := exists_homeo_of_fixed hkc hkb (a := ((0 : ℝ) : ℂ)) (R := 4) fun z hz =>
    hkout z (hOout z hz)
  have hgD : ∀ z ∈ D, g z = r (r (A z)) := fun z hz => by rw [hg, hkD hz]
  set c : Fin 3 → ℝ := ![-2, 0, 2] with hc
  have hfixset : ∀ z : ℂ, z ∉ O →
      4 ≤ ‖z - ((0 : ℝ) : ℂ)‖ ∨ ∃ i, ‖z - (c i : ℂ)‖ ≤ 1 / 2 := fun z hz => by
    rw [hO, FusionWitness.mem_openHoledDisc_iff] at hz
    simp only [not_and_or, not_lt] at hz
    rcases hz with h | h | h | h
    · exact Or.inl (by simpa using h)
    · exact Or.inr ⟨0, by simpa [hc] using h⟩
    · exact Or.inr ⟨1, by simpa [hc] using h⟩
    · exact Or.inr ⟨2, by simpa [hc] using h⟩
  obtain ⟨F, hF0, hF1, hFt⟩ := exists_axialFamily (a := 0) (R := 4) four_pos (c := c)
    (ρ := fun _ => 1 / 2) (fun i => by fin_cases i <;> norm_num [hc]) (g := g)
    (fun z => by
      by_cases hz : z ∈ D
      · rw [hgD z hz, hgD _ ((hconjD z).2 hz), (hAax z hz).1, (hrax _ (hAb.mapsTo hz)).1,
          (hrax _ (hrb.mapsTo (hAb.mapsTo hz))).1]
      · rw [hg, hkout z fun h => hz (hOD h), hkout _ fun h => hz ((hconjD z).1 (hOD h))])
    (fun z hz => by
      by_cases hzD : z ∈ D
      · rw [hgD z hzD]
        exact (hrax _ (hrb.mapsTo (hAb.mapsTo hzD))).2
          ((hrax _ (hAb.mapsTo hzD)).2 ((hAax z hzD).2 hz))
      · rw [hg, hkout z fun h => hzD (hOD h)]
        exact hz)
    (fun z hz => by
      rw [hg]
      refine hkout z ?_
      rcases hz with h | ⟨i, h⟩
      · exact hOout z h
      · intro h'
        rw [hO, FusionWitness.mem_openHoledDisc_iff] at h'
        fin_cases i <;> simp [hc] at h <;> linarith [h'.2.1, h'.2.2.1, h'.2.2.2])
  have hiso : Homeomorph.IsotopicThrough (Homeomorph.fixing Oᶜ) g 1 := by
    refine Homeomorph.isotopicThrough_iff.2 ⟨F, hF0, hF1, fun t => ?_⟩
    obtain ⟨h, hh, hfixed⟩ := hFt t
    exact ⟨h, fun z hz => hfixed z (by rw [hg]; exact hkout z hz) (hfixset z hz), hh⟩
  -- curve, point and seams
  have hcur : fusionCurve ⊆ P ∩ Q := fun z hz => by
    have h1 : z ∈ D :=
      hOD (hO ▸ FusionWitness.inner_eq ▸ FusionWitness.fusionCurve_subset_inner hz)
    rw [fusionCurve, mem_sphere_iff_norm, sub_neg_eq_add] at hz
    rw [hD, mem_four_iff] at h1
    exact ⟨⟨hz.le, h1.2.1, h1.2.2.1⟩, h1.1, hz.ge, h1.2.2.2⟩
  have hrcur : r '' fusionCurve = mirror '' fusionCurve := by
    rw [image_congr fun z hz => hr1 (hcur hz).1, fusionCurve,
      FusionWitness.mirror_image_sphere]
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [mem_sphere_iff_norm, sub_neg_eq_add] at hz
      rw [mem_sphere_iff_norm, cm]
      simpa [r₁, show z + 2 - 1 = z + 1 by ring] using hz
    · intro hw
      refine ⟨w - 2, ?_, sub_add_cancel w 2⟩
      rw [mem_sphere_iff_norm, cm] at hw
      rw [mem_sphere_iff_norm, show w - 2 - -1 = w - 1 by ring]
      simpa using hw
  have hp : fusionPoint ∈ fusionCurve := FusionWitness.fusionPoint_mem
  have hrp : r fusionPoint = mirror fusionPoint := by
    rw [hr1 (hcur hp).1]
    apply Complex.ext <;> norm_num [fusionPoint, mirror]
  have hAcur : A '' fusionCurve = fusionCurve := by
    have e : ∀ z ∈ fusionCurve, A z = -1 - conj (z + 1) := fun z hz => by
      rw [hA1 (hcur hz).1, hc₁ z (hPQ z (hcur hz))]
    rw [image_congr e]
    ext w
    simp only [fusionCurve, mem_image, mem_sphere_iff_norm, sub_neg_eq_add]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [show -1 - conj (z + 1) + 1 = -conj (z + 1) by ring, norm_neg, Complex.norm_conj, hz]
    · intro hw
      refine ⟨-1 - conj (w + 1), ?_, by simp; ring⟩
      rw [show -1 - conj (w + 1) + 1 = -conj (w + 1) by ring, norm_neg, Complex.norm_conj, hw]
  have hAp : A fusionPoint = fusionPoint := by
    rw [hA1 (hcur hp).1, hc₁ _ (hPQ _ (hcur hp))]
    simp [fusionPoint, map_ofNat]
  have hsegK : ∀ {s}, s ∈ standardSeams → s ⊆ K := fun {s} hs =>
    hK ▸ PantsModel.carrier_eq ▸
      (PantsModel.seams_subset isPantsSeams_standardSeams hs).1
  have hF : fusionSeams = (fun s => (fun u : ℂ => u - 1) '' s) '' standardSeams ∪
      (fun s => ω '' s) '' standardSeams := by
    rw [hωs, FusionWitness.fusionSeams_eq, FusionWitness.outerSeams]
    congr 1
    simp [image_image, image_insert_eq]
  have hmm : ∀ {f : ℂ → ℂ}, (fun s => mirror '' (f '' (mirror '' s))) '' standardSeams =
      (fun s => mirror '' (f '' s)) '' standardSeams := fun {f} => by
    conv_rhs => rw [← image_mirror_standardSeams, image_image]
  have hρρs : (fun s => (fun u => ρ (ρ u)) '' s) '' standardSeams = standardSeams := by
    conv_rhs => rw [← hρs, ← hρs, image_image]
    exact image_congr fun s _ => (image_image ρ ρ s).symm
  have hrs : (fun s => r '' s) '' fusionSeams = (fun s => mirror '' s) '' fusionSeams := by
    rw [hF, image_union, image_union, image_image, image_image, image_image, image_image]
    congr 1
    · rw [← hmm]
      refine image_congr fun s hs => ?_
      rw [image_image, image_image, image_image]
      refine image_congr fun u hu => ?_
      rw [hr1 (hsh'.mapsTo (hsegK hs hu))]
      simp [cm]
      ring
    · rw [← hmm]
      conv_rhs => rw [← hρρs, image_image]
      refine image_congr fun s hs => ?_
      simp only [image_image]
      refine image_congr fun u hu => ?_
      rw [hr2 (hωb.mapsTo (hsegK hs hu)), hr₂]
      beta_reduce
      rw [ω.symm_apply_apply]
  have hAs : (fun s => A '' s) '' fusionSeams = fusionSeams := by
    conv_rhs => rw [hF, union_comm]
    rw [hF, image_union, image_image, image_image]
    congr 1
    · conv_rhs => rw [← hρρs, image_image]
      refine image_congr fun s hs => ?_
      simp only [image_image]
      refine image_congr fun u hu => ?_
      rw [hA1 (hsh'.mapsTo (hsegK hs hu)), hA₁]
      simp
    · conv_rhs => rw [← hρs, image_image]
      refine image_congr fun s hs => ?_
      simp only [image_image]
      refine image_congr fun u hu => ?_
      rw [hA2 (hωb.mapsTo (hsegK hs hu)), hA₂]
      simp
  have hFD : ∀ {s}, s ∈ fusionSeams → s ⊆ D := fun {s} hs => by
    rw [hF] at hs
    rcases hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ <;> rintro _ ⟨u, hu, rfl⟩ <;> rw [hDPQ]
    · exact Or.inl (hsh'.mapsTo (hsegK ht hu))
    · exact Or.inr (hωb.mapsTo (hsegK ht hu))
  -- orientation
  have hori : ∀ z ∈ O, IsOrientationPreservingAt r z := fun z hz => by
    have hv : (-1 : ℂ) + Complex.I ∈ O := by
      rw [hO, FusionWitness.mem_openHoledDisc_iff]
      norm_num [Complex.norm_def, Complex.normSq_apply]
      refine ⟨?_, ?_, ?_⟩ <;>
        first
          | (rw [Real.lt_sqrt (by norm_num)]; norm_num)
          | (rw [Real.sqrt_lt (by norm_num) (by norm_num)]; norm_num)
    have hU : {w : ℂ | ‖w + 1‖ < 2} ∩ O ∈ 𝓝 ((-1 : ℂ) + Complex.I) :=
      Filter.inter_mem ((isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp))
        (hOopen.mem_nhds hv)
    have heq : (fun w : ℂ => w + 2) =ᶠ[𝓝 ((-1 : ℂ) + Complex.I)] r :=
      Filter.eventuallyEq_of_mem hU fun w hw => by
        have h := mem_four_iff.1 (hOD hw.2)
        exact (hr1 ⟨(show ‖w + 1‖ < 2 from hw.1).le, h.2.1, h.2.2.1⟩).symm
    exact LocalDegree.isOrientationPreservingAt_of_isPreconnected
      (by rw [Complex.finrank_real_complex]) hOopen (hrc.mono hOD) hropen.injOn
      isPreconnected_openHoledDisc_four subset_rfl hv hz
      ((isOrientationPreservingAt_add_right _ _).congr heq)
  refine ⟨r, g, hrc, hrb, hropen, hori, fun C hC => ?_, fun v hv => ?_, hrcur, hrp, hrs, hiso,
    ?_, ?_, ?_⟩
  · -- circles
    have himg : ∀ (a b : ℂ) (s t : ℝ), (∀ z ∈ sphere a s, z ∈ D \ O ∧ r z ∈ sphere b t) →
        (∀ y ∈ sphere b t, y ∈ D \ O ∧ r (r (r y)) ∈ sphere a s) →
        r '' sphere a s = sphere b t := fun a b s t h1 h2 =>
      subset_antisymm (by rintro _ ⟨z, hz, rfl⟩; exact (h1 z hz).2)
        fun y hy => ⟨_, (h2 y hy).2, hr4 y (h2 y hy).1⟩
    have s0 : ∀ z : ℂ, z ∈ sphere (0 : ℂ) (4 : ℝ) ↔ ‖z‖ = 4 := fun _ => mem_sphere_zero_iff_norm
    have s1 : ∀ z : ℂ, z ∈ sphere (-2 : ℂ) (1 / 2 : ℝ) ↔ ‖z + 2‖ = 1 / 2 := fun z => by
      rw [mem_sphere_iff_norm, sub_neg_eq_add]
    have s2 : ∀ z : ℂ, z ∈ sphere (0 : ℂ) (1 / 2 : ℝ) ↔ ‖z‖ = 1 / 2 := fun _ =>
      mem_sphere_zero_iff_norm
    have s3 : ∀ z : ℂ, z ∈ sphere (2 : ℂ) (1 / 2 : ℝ) ↔ ‖z - 2‖ = 1 / 2 := fun _ =>
      mem_sphere_iff_norm
    have hm : ∀ z : ℂ, ‖z‖ = 4 ∨ ‖z + 2‖ = 1 / 2 ∨ ‖z‖ = 1 / 2 ∨ ‖z - 2‖ = 1 / 2 → z ∈ D \ O :=
      fun z h => mem_four_rim_iff.2 h
    rw [FusionWitness.circles_four] at hC ⊢
    simp only [mem_insert_iff, mem_singleton_iff] at hC ⊢
    rcases hC with rfl | rfl | rfl | rfl
    · rw [himg 0 (-2) 4 (1 / 2)
        (fun z hz => ⟨hm z (Or.inl ((s0 z).1 hz)), (s1 _).2 (rd z ((s0 z).1 hz)).2⟩)
        fun y hy => ⟨hm y (Or.inr (Or.inl ((s1 y).1 hy))),
          (s0 _).2 (rc _ (rb _ (ra y ((s1 y).1 hy)).2).2).2⟩]
      simp
    · rw [himg (-2) 0 (1 / 2) (1 / 2)
        (fun z hz => ⟨hm z (Or.inr (Or.inl ((s1 z).1 hz))), (s2 _).2 (ra z ((s1 z).1 hz)).2⟩)
        fun y hy => ⟨hm y (Or.inr (Or.inr (Or.inl ((s2 y).1 hy)))),
          (s1 _).2 (rd _ (rc _ (rb y ((s2 y).1 hy)).2).2).2⟩]
      simp
    · rw [himg 0 2 (1 / 2) (1 / 2)
        (fun z hz => ⟨hm z (Or.inr (Or.inr (Or.inl ((s2 z).1 hz)))),
          (s3 _).2 (rb z ((s2 z).1 hz)).2⟩)
        fun y hy => ⟨hm y (Or.inr (Or.inr (Or.inr ((s3 y).1 hy)))),
          (s2 _).2 (ra _ (rd _ (rc y ((s3 y).1 hy)).2).2).2⟩]
      simp
    · rw [himg 2 0 (1 / 2) 4
        (fun z hz => ⟨hm z (Or.inr (Or.inr (Or.inr ((s3 z).1 hz)))),
          (s0 _).2 (rc z ((s3 z).1 hz)).2⟩)
        fun y hy => ⟨hm y (Or.inl ((s0 y).1 hy)),
          (s3 _).2 (rb _ (ra _ (rd y ((s0 y).1 hy)).2).2).2⟩]
      simp
  · -- lowest points
    rw [FusionWitness.vertices_four] at hv ⊢
    simp only [mem_insert_iff, mem_singleton_iff] at hv ⊢
    rcases hv with rfl | rfl | rfl | rfl
    · rw [(rd _ (by simp)).1]
      refine Or.inr (Or.inl ?_)
      simp [map_ofNat]
      ring
    · rw [(ra _ (by rw [show -2 - Complex.I / 2 + 2 = -(Complex.I / 2) by ring]; simp)).1]
      refine Or.inr (Or.inr (Or.inl ?_))
      ring
    · rw [(rb _ (by simp)).1]
      refine Or.inr (Or.inr (Or.inr ?_))
      ring
    · rw [(rc _ (by simp)).1]
      refine Or.inl ?_
      simp [map_ofNat]
      ring
  · rw [image_congr fun z hz => hgD z (hDPQ ▸ Or.inl (hcur hz).1), ← hrcur]
    conv_rhs => rw [← hAcur]
    simp only [image_image]
  · rw [hgD _ (hDPQ ▸ Or.inl (hcur hp).1), hAp, hrp]
  · conv_rhs => rw [← image_image (fun s => r '' s) (fun s => mirror '' s), ← hrs]
    nth_rewrite 2 [← hAs]
    simp only [image_image]
    refine image_congr fun s hs => image_congr fun z hz => ?_
    exact hgD z (hFD hs hz)

end BordismPresentation.GenusZero
