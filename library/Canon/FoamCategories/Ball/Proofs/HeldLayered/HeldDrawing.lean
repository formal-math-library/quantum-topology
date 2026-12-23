/-
Drawings of the diagrams through which held morphisms factor.
-/
import Canon.FoamCategories.Ball.Proofs.HeldLayered.Hybrid
import Canon.FoamCategories.Ball.Proofs.Spliced.Drawing

/-!
# Drawings of held diagrams

Up to a time of a window at which the surface is regular over the disc the germ of the first slice
at the rim is carried onto that of the slice then.  So a diagram with the inside of a drawing of
the first slice and the outside of one of the later, the ends on the rim following the surface,
draws the link that is the carried first slice inside and the later one near the rim and
outside.

## Main results

* `Canon.Link.RimCarry.exists_of_agreesOn`, `exists_of_agreesOn_off`: links that agree near the
  rim, or off a smaller disc, are carried by no motion.
* `FloerLinks.LocalMaps.exists_drawn_carried`: drawings along a motion at a rim.
* `Canon.LinkCobordism.IsWindow.exists_rimCarry_upTo`: the motion up to a time of the window.
* `FloerLinks.LocalMaps.exists_drawn_held`: **the drawing.**
-/

noncomputable section

open Set FoamCat
open FloerLinks.MorseFlat (discFun)
open scoped ContDiff

namespace Canon

/-- The motion that rests carries a link near a rim onto one that agrees with it there. -/
theorem Link.RimCarry.exists_of_agreesOn {L L' : Link} {c : ℝ × ℝ} {r w : ℝ} (hw : 0 < w)
    (h : L.AgreesOn L' {P | |discFun c r P| < w}) :
    ∃ K : L.RimCarry L' c r, ∀ x, K.space x = x :=
  ⟨{
    space := Homeomorph.refl _
    plane := Homeomorph.refl _
    contDiff_space := contDiff_id
    injective_fderiv_space := fun x => by
      change Function.Injective (fderiv ℝ id _)
      rw [fderiv_id]
      exact fun _ _ h => h
    contDiff_plane := contDiff_id
    injective_fderiv_plane := fun P => by
      change Function.Injective (fderiv ℝ id _)
      rw [fderiv_id]
      exact fun _ _ h => h
    exists_isotopy := ⟨FoamCat.PlaneIsotopy.refl, fun _ => rfl⟩
    planeProj_space := fun _ => rfl
    mem_roundDisc := fun _ => Iff.rfl
    mem_openRoundDisc := fun _ => Iff.rfl
    space_lt := fun _ _ _ h => h
    width := w
    width_pos := hw
    agreesOn := h }, fun _ => rfl⟩

/-- The motion that rests carries a link onto one that agrees with it off a smaller disc. -/
theorem Link.RimCarry.exists_of_agreesOn_off {L L' : Link} {c : ℝ × ℝ} {r r₀ : ℝ} (hr₀ : 0 ≤ r₀)
    (hlt : r₀ < r) (h : L.AgreesOn L' (roundDisc c r₀)ᶜ) :
    ∃ K : L.RimCarry L' c r, ∀ x, K.space x = x :=
  exists_of_agreesOn (w := r ^ 2 - r₀ ^ 2) (sub_pos.2 (pow_lt_pow_left₀ hlt hr₀ two_ne_zero))
    (h.mono fun P (hP : |discFun c r P| < r ^ 2 - r₀ ^ 2) (hin : _ ≤ r₀ ^ 2) => by
      have := (abs_lt.1 hP).1
      simp only [discFun] at this
      linarith)

namespace LinkCobordism

variable {L₀ L₁ U V : Link} {G : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b s : ℝ}

/-- The motion of a window near its rim up to a time when the surface is regular over the disc. -/
theorem IsWindow.exists_rimCarry_upTo (hw : G.IsWindow c r a b) (has : a ≤ s) (hsb : s ≤ b)
    (hreg : G.IsGenericOver s (roundDisc c r)) (hU : G.IsSliceAt a U) (hV : G.IsSliceAt s V) :
    ∃ K : U.RimCarry V c r, ∀ ξ : ℝ → EuclideanSpace ℝ (Fin 3), ContinuousOn ξ (Icc a s) →
      (∀ τ ∈ Icc a s,
        (ξ τ, τ) ∈ G.carrier ∧ (ξ τ 0 - c.1) ^ 2 + (ξ τ 1 - c.2) ^ 2 = r ^ 2) →
      K.space (ξ a) = ξ s := by
  rcases has.lt_or_eq with hlt | rfl
  · have hsub : Icc a s ⊆ Icc a b := Icc_subset_Icc le_rfl hsb
    exact IsWindow.exists_rimCarry
      ⟨hw.radius_pos, hlt, hsub.trans hw.subset, hw.regular_start,
        fun p hp hps hpU => (hreg.1 p ⟨hp, hps, hpU⟩).1,
        fun p hp hpt => hw.rim_transverse p hp (hsub hpt),
        fun p hp q hq hpt => hw.rim_injective p hp q hq (hsub hpt)⟩ hU hV
  · obtain ⟨K, hK⟩ :=
      Link.RimCarry.exists_of_agreesOn one_pos ((hU.agreesOn hV).mono (subset_univ _))
    exact ⟨K, fun ξ _ _ => hK _⟩

end LinkCobordism

end Canon

namespace FloerLinks.LocalMaps

open FloerLinks.Adapted

variable {L₀ L₁ : Canon.Link} {G : Canon.LinkCobordism L₀ L₁} {c o : ℝ × ℝ} {r a b s ρ : ℝ}
  {U X : Canon.DrawnDiagram} {A₀ : Drawn U.link} {A : Drawn X.link} {E : GlFoam.DrawnDiagram}
  {m₀ m : ℕ}

/-- What lies off the open disc lies off every smaller closed one. -/
theorem openRoundDisc_compl_subset {r₀ : ℝ} (h₀ : 0 ≤ r₀) (hlt : r₀ < r) :
    (Canon.openRoundDisc c r)ᶜ ⊆ (Canon.roundDisc c r₀)ᶜ := fun _ hP hP' =>
  hP (lt_of_le_of_lt (α := ℝ) hP' (pow_lt_pow_left₀ hlt h₀ two_ne_zero))

/-- A diagram with the inside of a drawing of one link and the outside of one of a second, to
which a motion carries the ends on the rim, draws a link that is the second off a smaller disc and
the carried first over the disc. -/
theorem exists_drawn_carried {L L' : Canon.Link} (K : L.RimCarry L' c r)
    (hcr : CrossesRim (Knot.Link.ofPeriodOne L (Equiv.refl _)) c r)
    (hcr' : CrossesRim (Knot.Link.ofPeriodOne L' (Equiv.refl _)) c r) (hL : L.IsGeneric)
    (hL' : L'.IsGeneric) {A₀ : Drawn L} {A : Drawn L'} {n : ℕ}
    {e e' : Fin n → Canon.PictureEnd} (he' : L'.IsRimList c r e')
    (hends : ∀ j, K.space (e j).1 = (e' j).1)
    (hchart : ∀ j, A.chart (A₀.chart.symm (planeProj (e j).1)) = planeProj (e' j).1) (hρ : 0 < ρ)
    (hdisc₀ : A₀.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r)
    (hdisc : A.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r)
    (hfit : FitsDisc A₀.diagram (Canon.roundDisc o ρ) m₀)
    (hplain : ∀ x : Fin A₀.diagram.numCrossings, m₀ ≤ (x : ℕ) →
      FoamCat.corners A₀.diagram x ⊆ interior (Canon.roundDisc o ρ))
    (hag : AgreeOutside E A.diagram (Canon.roundDisc o ρ) m)
    (hin : SameInside A₀.diagram E (Canon.roundDisc o ρ) m₀ m) :
    ∃ (M : Canon.Link) (B : Drawn M) (r₀ : ℝ), M.IsGeneric ∧ 0 ≤ r₀ ∧ r₀ < r ∧
      M.AgreesOn L' (Canon.roundDisc c r₀)ᶜ ∧ B.diagram = E ∧
      B.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r ∧
      EqOn B.chart A.chart (Canon.openRoundDisc o ρ)ᶜ ∧
      (L.embedded K.contDiff_space K.space.injective K.injective_fderiv_space).AgreesOn M
        (Canon.roundDisc c r) := by
  have hr := hcr.radius_pos
  obtain ⟨M, r₀, R₀, hr₀, hr₀r, hrR₀, hM, hMU, hMX⟩ := K.exists_hybrid hr hL hL'
  have hagree : M.AgreesOn L' (Canon.openRoundDisc c r)ᶜ :=
    hMX.symm.mono (openRoundDisc_compl_subset hr₀.le hr₀r)
  have hΩ : ∀ x, planeProj x ∈ Canon.roundDisc c r →
      planeProj (K.space x) ∈ Canon.openRoundDisc c R₀ := fun x hx => by
    rw [K.planeProj_space]
    exact lt_of_le_of_lt (α := ℝ) ((K.mem_roundDisc _).2 hx)
      (pow_lt_pow_left₀ hrR₀ hr.le two_ne_zero)
  obtain ⟨B, hB, hdiscB, heq⟩ := exists_drawn_spliced hcr hcr' hM hagree (A₀ := A₀) (A := A)
    (ψ := K.space) (φ := K.plane) K.exists_isotopy K.planeProj_space
    (by
      ext P
      refine ⟨?_, fun hP => ⟨K.plane.symm P, (K.mem_roundDisc _).1 ?_, K.plane.apply_symm_apply P⟩⟩
      · rintro ⟨Q, hQ, rfl⟩
        exact (K.mem_roundDisc Q).2 hQ
      · rwa [K.plane.apply_symm_apply])
    K.space_lt
    (fun x hx => by
      refine (hMU.mem_iff _ (hΩ x hx)).trans ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨i, t, ht⟩ := mem_iUnion.1 h
        exact mem_iUnion.2 ⟨i, t, K.space.injective ht⟩
      · obtain ⟨i, t, ht⟩ := mem_iUnion.1 h
        exact mem_iUnion.2 ⟨i, t, congrArg K.space ht⟩)
    (fun i u hu j t hjt => by
      obtain ⟨k, hk, hd⟩ := hMU.exists_pos_smul i u (hΩ _ hu) j t hjt
      refine ⟨k, hk, hd ▸ ?_⟩
      exact ((K.contDiff_space.comp (L.smooth i)).differentiable (by simp) u).hasDerivAt)
    he'.2.1 hends hchart hρ hdisc₀ hdisc hfit hplain hag hin
  exact ⟨M, B, r₀, hM, hr₀.le, hr₀r, hMX.symm, hB, hdiscB, heq, hMU.mono fun _ hP =>
    lt_of_le_of_lt (α := ℝ) hP (pow_lt_pow_left₀ hrR₀ hr.le two_ne_zero)⟩

/-- **The diagram of held morphisms draws a link**: one that is the later slice off a smaller disc
and has the first slice carried inside. -/
theorem exists_drawn_held (hw : G.IsWindow c r a b) (has : a ≤ s) (hsb : s ≤ b)
    (hreg : G.IsGenericOver s (Canon.roundDisc c r)) (hU : G.IsSliceAt a U.link)
    (hX : G.IsSliceAt s X.link) (hfollow : RimFollows G c r a s A₀ A) (hρ : 0 < ρ)
    (hdisc₀ : A₀.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r)
    (hdisc : A.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r)
    (hfit : FitsDisc A₀.diagram (Canon.roundDisc o ρ) m₀)
    (hplain : ∀ x : Fin A₀.diagram.numCrossings, m₀ ≤ (x : ℕ) →
      FoamCat.corners A₀.diagram x ⊆ interior (Canon.roundDisc o ρ))
    (hag : AgreeOutside E A.diagram (Canon.roundDisc o ρ) m)
    (hin : SameInside A₀.diagram E (Canon.roundDisc o ρ) m₀ m) :
    ∃ (M : Canon.Link) (B : Drawn M) (r₀ : ℝ), M.IsGeneric ∧ 0 ≤ r₀ ∧ r₀ < r ∧
      M.AgreesOn X.link (Canon.roundDisc c r₀)ᶜ ∧ B.diagram = E ∧
      B.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r ∧
      EqOn B.chart A.chart (Canon.openRoundDisc o ρ)ᶜ := by
  obtain ⟨K, hK⟩ := hw.exists_rimCarry_upTo has hsb hreg hU hX
  obtain ⟨n, e, e', -, he', hrim, hchart⟩ := hfollow
  obtain ⟨M, B, r₀, hM, hr₀, hr₀r, hMX, hB, hdiscB, heq, -⟩ := exists_drawn_carried K
    (crossesRim_of_rim hw.radius_pos hw.rim_transverse hw.rim_injective
      (left_mem_Icc.2 hw.lt.le) hU)
    (crossesRim_of_rim hw.radius_pos hw.rim_transverse hw.rim_injective ⟨has, hsb⟩ hX)
    U.drawing.generic X.drawing.generic he' (fun j => by
      obtain ⟨-, ξ, hξ, ha, hs, hmem⟩ := hrim j
      rw [← ha, ← hs]
      exact hK ξ hξ hmem)
    hchart hρ hdisc₀ hdisc hfit hplain hag hin
  exact ⟨M, B, r₀, hM, hr₀, hr₀r, hMX, hB, hdiscB, heq⟩

end FloerLinks.LocalMaps

end
