import Canon.Geometry.Manifold.RiemannSurface.Bordered.DBrane
import Canon.Geometry.Manifold.RiemannSurface.Bordered.OpenClosed.Sanity

/-!
# Tests for surfaces with D-branes

Examples: two annuli with a boundary of each of the four kinds and labels in `Bool`, an annulus
with two labelled free circles, and thin annuli and discs. General facts: the free boundary comes
up to both ends of every open boundary, so that its two branes are read from the labels; thin
components respect branes and indices; isomorphic surfaces have the same set of labels.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace OpenClosedRiemannSurface

open BorderedRiemannSurface

variable {CIn COut OIn OOut : Type} {S : OpenClosedRiemannSurface CIn COut OIn OOut}

theorem continuous_arcParam (o : OIn ⊕ OOut) : Continuous (S.arcParam o) := by
  refine ((S.contMDiff_arcParam o).continuousOn.comp_continuous continuous_subtype_val
    fun t => t.2).congr fun t => ?_
  simp [projIcc_val]

theorem continuous_closedParam (c : CIn ⊕ COut) : Continuous (S.closedParam c) := by
  have h : Topology.IsQuotientMap Circle.exp := Circle.isCoveringMap_exp.isQuotientMap
    Circle.exp_surjective
  exact h.continuous_iff.2 (S.contMDiff_closedParam c).continuous

/-- The free boundary comes up to the end point `t ∈ {0, 1}` of an open boundary. -/
theorem arcParam_mem_closure_freeBoundary [Finite CIn] [Finite COut] [Finite OIn] [Finite OOut]
    (o : OIn ⊕ OOut) (t : unitInterval) (ht : t = 0 ∨ t = 1) :
    S.arcParam o t ∈ closure S.freeBoundary := by
  set p := S.arcParam o t with hp
  set e := chartAt (EuclideanHalfSpace 2) p with he
  set σ : ℝ := Sum.elim 1 (-1) o with hσ
  set f : ℝ → ℝ := fun s => (e ((S.arcParam o ∘ projIcc 0 1 zero_le_one) s)).val 1 with hf
  set u₀ : ℝ := (e p).val 1 with hu₀
  have hft : f t = u₀ := by simp [hf, hu₀, hp, projIcc_val]
  have hσ' : 0 < σ * derivWithin f (Icc 0 1) t := by
    have h := S.arcParam_sense o t t.2
    simp only [boundarySpeed, Function.comp_apply, projIcc_val] at h
    exact h
  set η : ℝ := 1 - 2 * (t : ℝ) with hη
  have hside : ∀ s ∈ Icc (0 : ℝ) 1, s ≠ t → 0 < η * (s - t) := by
    intro s hs hne
    rcases ht with rfl | rfl
    · simpa [hη] using hs.1.lt_of_ne (by simpa using hne.symm)
    · have : s < 1 := hs.2.lt_of_ne (by simpa using hne)
      simp only [hη, Icc.coe_one]
      linarith
  have hnear : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1 \ {(t : ℝ)}] (t : ℝ), 0 < η * σ * (f s - u₀) := by
    have hd : DifferentiableWithinAt ℝ f (Icc 0 1) t := by
      by_contra h
      rw [derivWithin_zero_of_not_differentiableWithinAt h] at hσ'
      simp at hσ'
    have h := (hasDerivWithinAt_iff_tendsto_slope.1 hd.hasDerivWithinAt).const_mul σ
    filter_upwards [h.eventually (lt_mem_nhds hσ'), self_mem_nhdsWithin] with s hs hs'
    have h1 : f s - u₀ = slope f t s * (s - t) := by
      rw [slope_def_field, div_mul_cancel₀ _ (sub_ne_zero.2 hs'.2), hft]
    calc (0 : ℝ) < σ * slope f t s * (η * (s - t)) := mul_pos hs (hside s hs'.1 hs'.2)
      _ = η * σ * (f s - u₀) := by rw [h1]; ring
  obtain ⟨O, hO, htO, hOsub⟩ := mem_nhdsWithin.1 hnear
  set K : Set S.carrier := (S.arcParam o '' {s | (s : ℝ) ∉ O}) ∪
    ((⋃ c, range (S.closedParam c)) ∪ ⋃ o' : {o' // o' ≠ o}, range (S.arcParam o')) with hK
  have hKc : IsClosed K := by
    refine (IsCompact.union ?_ (IsCompact.union (isCompact_iUnion fun c => ?_)
      (isCompact_iUnion fun o' => ?_))).isClosed
    · exact (IsClosed.isCompact ((hO.isClosed_compl).preimage continuous_subtype_val)).image
        (continuous_arcParam o)
    · exact isCompact_range (continuous_closedParam c)
    · exact isCompact_range (continuous_arcParam o'.1)
  have hpK : p ∉ K := by
    rintro (⟨s, hs, h⟩ | h | h)
    · obtain ⟨-, rfl⟩ := Prod.ext_iff.1 (@S.injective_arcParam (o, s) (o, t) h)
      exact hs htO
    · obtain ⟨c, hc⟩ := mem_iUnion.1 h
      exact S.arcParam_notMem_closed o t c hc
    · obtain ⟨o', s, h⟩ := mem_iUnion.1 h
      exact o'.2 (Prod.ext_iff.1 (@S.injective_arcParam (o'.1, s) (o, t) h)).1
  have hv : (e p).val 0 = 0 := by
    have h := (𝓡∂ 2).isBoundaryPoint_iff.1 (S.arcParam_mem_boundary o t)
    rw [frontier_range_modelWithCornersEuclideanHalfSpace] at h
    exact h.symm
  let ψ : ℝ → EuclideanHalfSpace 2 := fun r => EuclideanHalfSpace.ofComplex (r : ℂ)
  have hψ : ∀ r, (ψ r).val 0 = 0 ∧ (ψ r).val 1 = r := fun r => by
    simpa [ψ] using EuclideanHalfSpace.ofComplex_val (z := (r : ℂ)) (by simp)
  have hψ₀ : ψ u₀ = e p :=
    Subtype.ext <| PiLp.ext <| Fin.forall_fin_two.2 ⟨(hψ u₀).1.trans hv.symm, (hψ u₀).2⟩
  have hψc : Continuous ψ := EuclideanHalfSpace.continuous_ofComplex.comp Complex.continuous_ofReal
  have hps : p ∈ e.source := mem_chart_source _ p
  have hq : Tendsto (fun r => e.symm (ψ r)) (𝓝 u₀) (𝓝 p) := by
    have h := (e.continuousAt_symm (e.map_source hps))
    rw [← hψ₀] at h
    have h' := h.tendsto.comp hψc.continuousAt
    rw [hψ₀, e.left_inv hps] at h'
    exact h'
  have hη0 : η ≠ 0 := by rcases ht with rfl | rfl <;> norm_num [hη]
  have hσ0 : σ ≠ 0 := left_ne_zero_of_mul hσ'.ne'
  set side : Set ℝ := {r | η * σ * (r - u₀) < 0} with hsideset
  have : (𝓝[side] u₀).NeBot := by
    rcases lt_or_gt_of_ne (mul_ne_zero hη0 hσ0) with h | h
    · have : side = Ioi u₀ := Set.ext fun r => by
        simp only [hsideset, mem_ofPred_eq, mem_Ioi]
        constructor <;> intro _ <;> nlinarith
      rw [this]; infer_instance
    · have : side = Iio u₀ := Set.ext fun r => by
        simp only [hsideset, mem_ofPred_eq, mem_Iio]
        constructor <;> intro _ <;> nlinarith
      rw [this]; infer_instance
  refine mem_closure_of_tendsto (hq.mono_left (nhdsWithin_le_nhds (s := side))) ?_
  filter_upwards [nhdsWithin_le_nhds (hq.eventually (hKc.isOpen_compl.mem_nhds hpK)),
    nhdsWithin_le_nhds (hψc.continuousAt.eventually
      (e.open_target.mem_nhds (hψ₀ ▸ e.map_source hps : ψ u₀ ∈ e.target))),
    self_mem_nhdsWithin] with r hrK hr hrs
  refine ⟨?_, ?_⟩
  · show (𝓡∂ 2).IsBoundaryPoint _
    rw [(𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint, (𝓡∂ 2).isInteriorPoint_iff_of_mem_atlas
      (n := ∞) (by simp) (chart_mem_atlas _ p) (e.map_target hr)]
    intro h
    have h1 : e.extend (𝓡∂ 2) (e.symm (ψ r)) ∈ frontier (range (𝓡∂ 2)) := by
      rw [frontier_range_modelWithCornersEuclideanHalfSpace]
      show (0 : ℝ) = (e (e.symm (ψ r))).val 0
      rw [e.right_inv hr, (hψ r).1]
    refine h1.2 (interior_mono ?_ h)
    rw [OpenPartialHomeomorph.extend_target]
    exact inter_subset_right
  · rintro (h | h) <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h
    · exact hrK (Or.inr (Or.inl (mem_iUnion.2 ⟨i, hi⟩)))
    · by_cases hio : i = o
      · subst hio
        obtain ⟨s, hs⟩ := hi
        by_cases hsO : (s : ℝ) ∈ O
        · have hne : (s : ℝ) ≠ t := fun h => by
            obtain rfl := Subtype.ext h
            have : e p = ψ r := by rw [hp, hs, e.right_inv hr]
            have : u₀ = r := by rw [hu₀, this, (hψ r).2]
            simp [hsideset, ← this] at hrs
          have h := hOsub ⟨hsO, s.2, hne⟩
          have hfs : f s = r := by
            simp only [hf, Function.comp_apply, projIcc_val, hs, e.right_inv hr, (hψ r).2]
          simp only [mem_ofPred_eq, hfs] at h
          exact lt_asymm h hrs
        · exact hrK (Or.inl ⟨s, hsO, hs⟩)
      · exact hrK (Or.inr (Or.inr (mem_iUnion.2 ⟨⟨i, hio⟩, hi⟩)))

end OpenClosedRiemannSurface

namespace DBraneSurface

open OpenClosedRiemannSurface Canon.Models.Annulus

variable {Λ : Type*} {α β : OpenClosedBoundary Λ}

/-- At the start of an open boundary the labels really see its first brane. -/
theorem exists_label_eq_start (S : DBraneSurface α β) (o : S.thin.OpenIn ⊕ S.thin.OpenOut) :
    ∃ x, S.ordinary.label x = Sum.elim (fun i => α.src i.1) (fun i => β.src i.1) o := by
  have : (comap Subtype.val (𝓝 (S.surface.arcParam o 0)) : Filter S.surface.freeBoundary).NeBot :=
    mem_closure_iff_comap_neBot.1 (arcParam_mem_closure_freeBoundary o 0 (Or.inl rfl))
  exact (S.ordinary.label_start o).exists

/-- At the end of an open boundary the labels really see its second brane. -/
theorem exists_label_eq_end (S : DBraneSurface α β) (o : S.thin.OpenIn ⊕ S.thin.OpenOut) :
    ∃ x, S.ordinary.label x = Sum.elim (fun i => α.tgt i.1) (fun i => β.tgt i.1) o := by
  have : (comap Subtype.val (𝓝 (S.surface.arcParam o 1)) : Filter S.surface.freeBoundary).NeBot :=
    mem_closure_iff_comap_neBot.1 (arcParam_mem_closure_freeBoundary o 1 (Or.inr rfl))
  exact (S.ordinary.label_end o).exists

/-- Without branes nothing starts at a closed boundary going out: the component would need a free
boundary or an incoming circle. -/
theorem isEmpty_out_of_no_branes :
    IsEmpty (DBraneSurface (Λ := Empty) ⟨0, 0, Fin.elim0, Fin.elim0⟩
      ⟨1, 0, Fin.elim0, Fin.elim0⟩) :=
  ⟨fun S => by
    let d : S.thin.ClosedOut := ⟨0, fun c => c.elim0⟩
    rcases S.surface.standing (S.surface.closedParam (.inr d) 1) with
      ⟨c, -⟩ | ⟨y, -, hy, hc, ho⟩
    · exact c.1.elim0
    · exact (S.ordinary.label ⟨y, hy, by
        rintro (h | h) <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h
        exacts [hc i hi, ho i hi]⟩).elim⟩

/-- A thin disc cannot join boundaries with different branes. -/
theorem thin_disc_eq_none :
    ∀ S : DBraneSurface (Λ := Bool) ⟨0, 1, fun _ => false, fun _ => false⟩
      ⟨0, 1, fun _ => true, fun _ => false⟩,
      S.thin.disc 0 = none := fun S => by
  cases h : S.thin.disc 0 with
  | none => rfl
  | some p => exact absurd (S.thin.disc_src 0 p h) (by simp)


/-- A thin disc cannot join boundaries whose second branes differ. -/
theorem thin_disc_eq_none_of_tgt :
    ∀ S : DBraneSurface (Λ := Bool) ⟨0, 1, fun _ => false, fun _ => false⟩
      ⟨0, 1, fun _ => false, fun _ => true⟩,
      S.thin.disc 0 = none := fun S => by
  cases h : S.thin.disc 0 with
  | none => rfl
  | some p => exact absurd (S.thin.disc_tgt 0 p h) (by simp)

/-- Two incoming circles cannot both be joined to one outgoing circle by thin annuli. -/
theorem exists_annulus_eq_none :
    ∀ S : DBraneSurface (Λ := Bool) ⟨2, 0, Fin.elim0, Fin.elim0⟩ ⟨1, 0, Fin.elim0, Fin.elim0⟩,
      ∃ c, S.thin.annulus c = none := fun S => by
  rcases h₀ : S.thin.annulus 0 with _ | ⟨d, f⟩
  · exact ⟨0, h₀⟩
  rcases h₁ : S.thin.annulus 1 with _ | ⟨d', f'⟩
  · exact ⟨1, h₁⟩
  exact absurd (S.thin.annulus_injective 0 1 d f f' h₀
    (h₁.trans (by rw [Subsingleton.elim d' d]))) (by decide)

/-! ### Thin morphisms -/

/-- The object with one closed boundary and the one with one open boundary from `a` to `b`. -/
abbrev circleObj : OpenClosedBoundary Λ := ⟨1, 0, Fin.elim0, Fin.elim0⟩

/-- The thin annulus of a diffeomorphism. -/
def thinAnnulus (f : CircleDiffeoPlus) :
    DBraneSurface (circleObj : OpenClosedBoundary Λ) circleObj :=
  let P : Thin (circleObj : OpenClosedBoundary Λ) circleObj :=
    { annulus := fun c => some (c, f)
      annulus_injective := fun c c' _ _ _ _ _ => Subsingleton.elim c c'
      disc := Fin.elim0
      disc_injective := fun o => o.elim0
      disc_src := fun o => o.elim0
      disc_tgt := fun o => o.elim0 }
  haveI : IsEmpty P.ClosedIn := ⟨fun c => Option.some_ne_none _ c.2⟩
  haveI : IsEmpty P.ClosedOut := ⟨fun d => d.2 d.1 f rfl⟩
  haveI : IsEmpty P.OpenIn := ⟨fun o => o.1.elim0⟩
  haveI : IsEmpty P.OpenOut := ⟨fun o => o.1.elim0⟩
  ofThin P

/-- Thin annuli with different diffeomorphisms are different morphisms. -/
theorem mk_thinAnnulus_eq_iff (f g : CircleDiffeoPlus) :
    Moduli.mk (thinAnnulus (Λ := Λ) f) = Moduli.mk (thinAnnulus g) ↔ f = g := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have h' := congrFun (congrArg (fun P => P.annulus) (congrArg Sigma.fst h)) 0
  exact (Prod.ext_iff.1 (Option.some.inj h')).2

/-- The identity has no ordinary component; its thin parts join each boundary to itself, the
annuli by the identity of the circle and the discs keeping the branes. -/
theorem identity_spec (α : OpenClosedBoundary Λ) :
    IsEmpty (identity α).surface.carrier ∧ (∀ c, (identity α).thin.annulus c = some (c, 1)) ∧
      ∀ o, (identity α).thin.disc o = some o :=
  ⟨inferInstanceAs (IsEmpty Empty), fun _ => rfl, fun _ => rfl⟩

/-- Gluing of thin components: the diffeomorphisms of glued annuli compose. -/
def Thin.comp {γ : OpenClosedBoundary Λ} (Q : Thin β γ) (P : Thin α β) : Thin α γ where
  annulus c := (P.annulus c).bind fun df =>
    (Q.annulus df.1).map fun eg => (eg.1, eg.2 * df.2)
  annulus_injective c c' d f f' h h' := by
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h h'
    obtain ⟨⟨m, u⟩, hu, ⟨⟨e, v⟩, hv, rfl, -⟩⟩ := h
    obtain ⟨⟨m', u'⟩, hu', ⟨⟨e', v'⟩, hv', he, -⟩⟩ := h'
    obtain rfl : e' = e := he
    obtain rfl : m' = m := Q.annulus_injective m' m e' v' v hv' hv
    exact P.annulus_injective c c' m' u u' hu hu'
  disc o := (P.disc o).bind Q.disc
  disc_injective o o' q h h' := by
    simp only [Option.bind_eq_some_iff] at h h'
    obtain ⟨m, hm, hq⟩ := h
    obtain ⟨m', hm', hq'⟩ := h'
    obtain rfl : m' = m := Q.disc_injective m' m q hq' hq
    exact P.disc_injective o o' m' hm hm'
  disc_src o q h := by
    obtain ⟨m, hm, hq⟩ := Option.bind_eq_some_iff.1 h
    exact (Q.disc_src m q hq).trans (P.disc_src o m hm)
  disc_tgt o q h := by
    obtain ⟨m, hm, hq⟩ := Option.bind_eq_some_iff.1 h
    exact (Q.disc_tgt m q hq).trans (P.disc_tgt o m hm)

/-- Two thin annuli glue to the thin annulus of the composite diffeomorphism, the one glued first
acting first. -/
theorem thinAnnulus_comp (f g : CircleDiffeoPlus) (c : Fin 1) :
    ∃ h : CircleDiffeoPlus, (∀ x, h.1 x = g.1 (f.1 x)) ∧
      ((thinAnnulus (Λ := Λ) g).thin.comp (thinAnnulus f).thin).annulus c =
        (thinAnnulus (Λ := Λ) h).thin.annulus c :=
  ⟨g * f, fun _ => rfl, rfl⟩

/-- The identity is neutral for the gluing of thin components on either side. -/
theorem thin_comp_identity (P : Thin α β) :
    ((identity β).thin.comp P).annulus = P.annulus ∧ ((identity β).thin.comp P).disc = P.disc ∧
      (P.comp (identity α).thin).annulus = P.annulus ∧ (P.comp (identity α).thin).disc = P.disc := by
  refine ⟨funext fun c => ?_, funext fun o => ?_, funext fun c => ?_, funext fun o => ?_⟩ <;>
    simp only [Thin.comp, identity, ofThin]
  · cases P.annulus c <;> simp
  · cases P.disc o <;> simp
  · cases h : P.annulus c <;> simp [h]
  · simp

/-- The thin annulus of the identity is the identity of the circle. -/
theorem mk_thinAnnulus_one :
    (thinAnnulus (1 : CircleDiffeoPlus) : DBraneSurface (circleObj : OpenClosedBoundary Bool) _).thin.annulus =
      (identity circleObj).thin.annulus :=
  rfl

/-! ### Two annuli with labels -/

/-- Relabelling the indices of the boundaries. -/
def _root_.OpenClosedRiemannSurface.reindex {A B C D A' B' C' D' : Type}
    (S : OpenClosedRiemannSurface A B C D) (a : A' ≃ A) (b : B' ≃ B) (c : C' ≃ C) (d : D' ≃ D) :
    OpenClosedRiemannSurface A' B' C' D' where
  carrier := S.carrier
  closedParam i := S.closedParam (a.sumCongr b i)
  arcParam o := S.arcParam (c.sumCongr d o)
  contMDiff_closedParam _ := S.contMDiff_closedParam _
  injective_closedParam := S.injective_closedParam.comp
    ((a.sumCongr b).injective.prodMap Function.injective_id)
  range_closedParam _ := S.range_closedParam _
  closedParam_sense i t := by
    rcases i with i | i
    exacts [S.closedParam_sense (.inl (a i)) t, S.closedParam_sense (.inr (b i)) t]
  contMDiff_arcParam _ := S.contMDiff_arcParam _
  injective_arcParam := S.injective_arcParam.comp
    ((c.sumCongr d).injective.prodMap Function.injective_id)
  arcParam_mem_boundary _ := S.arcParam_mem_boundary _
  arcParam_notMem_closed _ t _ := S.arcParam_notMem_closed _ t _
  locallyFinite_arcParam := S.locallyFinite_arcParam.comp_injective (c.sumCongr d).injective
  arcParam_sense i := by
    rcases i with i | i
    exacts [S.arcParam_sense (.inl (c i)), S.arcParam_sense (.inr (d i))]
  standing x := by
    rcases S.standing x with ⟨i, ζ, h⟩ | ⟨y, hy, hb, hc, ho⟩
    · exact Or.inl ⟨a.symm i, ζ, by simpa using h⟩
    · exact Or.inr ⟨y, hy, hb, fun i => hc _, fun o => ho _⟩

/-- The thin part with no components. -/
def noThin (α β : OpenClosedBoundary Λ) : Thin α β where
  annulus _ := none
  annulus_injective := by simp
  disc _ := none
  disc_injective := by simp
  disc_src := by simp
  disc_tgt := by simp

/-- One closed boundary and one open boundary with both ends on the brane `l`. -/
abbrev circleAndInterval (l : Bool) : OpenClosedBoundary Bool :=
  ⟨1, 1, fun _ => l, fun _ => l⟩

/-- The brane of a free point of the two annuli: `true` on the top circle of the second one. -/
def bandLabel (x : Ann ⊕ Ann) : Bool := decide (level x = 3)

theorem eventually_bandLabel {p : Ann ⊕ Ann} :
    ∀ᶠ x in comap (Subtype.val : twoAnnuli.freeBoundary → Ann ⊕ Ann) (𝓝 p),
      p ∈ (𝓡∂ 2).boundary (Ann ⊕ Ann) → bandLabel x.1 = bandLabel p := by
  refine (((continuous_level.tendsto p).comp tendsto_comap).eventually
    (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 2))).mono fun x hx hp => ?_
  have h₁ := mapsTo_level x.2.1
  have h₂ := mapsTo_level hp
  change dist (level x.1) (level p) < 1 / 2 at hx
  rw [Real.dist_eq, abs_lt] at hx
  simp only [mem_insert_iff, mem_singleton_iff] at h₁ h₂
  have : level x.1 = level p := by
    rcases h₁ with h₁ | h₁ | h₁ | h₁ <;> rcases h₂ with h₂ | h₂ | h₂ | h₂ <;> linarith
  simp [bandLabel, this]

theorem isLocallyConstant_bandLabel :
    IsLocallyConstant fun x : twoAnnuli.freeBoundary => bandLabel x.1 :=
  (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
    rw [nhds_subtype]
    exact eventually_bandLabel.mono fun y hy => hy x.2.1

theorem bandLabel_arc (o : Fin 1 ⊕ Fin 1) (t : unitInterval) :
    bandLabel (twoAnnuli.arcParam o t) = endOf o := by
  rcases o with o | o <;> simp [bandLabel, level, twoAnnuli, endOf, loopFun, incl, endpt]
  all_goals norm_num

/-- The indices of the band, none of them thin. -/
abbrev bandSurface := twoAnnuli.reindex
  (A' := (noThin (circleAndInterval false) (circleAndInterval true)).ClosedIn)
  (B' := (noThin (circleAndInterval false) (circleAndInterval true)).ClosedOut)
  (C' := (noThin (circleAndInterval false) (circleAndInterval true)).OpenIn)
  (D' := (noThin (circleAndInterval false) (circleAndInterval true)).OpenOut)
  (Equiv.subtypeUnivEquiv fun _ => rfl) (Equiv.subtypeUnivEquiv fun _ _ _ => nofun)
  (Equiv.subtypeUnivEquiv fun _ => rfl) (Equiv.subtypeUnivEquiv fun _ _ => nofun)

theorem freeBoundary_bandSurface : bandSurface.freeBoundary ⊆ twoAnnuli.freeBoundary := by
  rintro x ⟨hb, hx⟩
  refine ⟨hb, fun hh => hx ?_⟩
  rcases hh with hh | hh <;> obtain ⟨i, hi⟩ := mem_iUnion.1 hh
  · exact Or.inl (mem_iUnion.2
      ⟨i.map (fun c => ⟨c, rfl⟩) (fun d => ⟨d, fun _ _ => nofun⟩), by cases i <;> exact hi⟩)
  · exact Or.inr (mem_iUnion.2
      ⟨i.map (fun c => ⟨c, rfl⟩) (fun d => ⟨d, fun _ => nofun⟩), by cases i <;> exact hi⟩)

theorem band_label_near (o : _ ⊕ _) (t : unitInterval) :
    ∀ᶠ x : bandSurface.freeBoundary in comap Subtype.val (𝓝 (bandSurface.arcParam o t)),
      bandLabel x.1 = Sum.elim (fun _ => false) (fun _ => true) o := by
  have h : ∀ᶠ x in 𝓝 (bandSurface.arcParam o t), x ∈ bandSurface.freeBoundary →
      bandLabel x = Sum.elim (fun _ => false) (fun _ => true) o := by
    have h := eventually_bandLabel (p := bandSurface.arcParam o t)
    rw [eventually_comap] at h
    filter_upwards [h] with x hx hxf
    rw [hx ⟨x, freeBoundary_bandSurface hxf⟩ rfl (bandSurface.arcParam_mem_boundary o t)]
    rcases o with o | o
    exacts [bandLabel_arc (.inl o.1) t, bandLabel_arc (.inr o.1) t]
  exact (h.comap _).mono fun x hx => hx x.2

/-- Two annuli as a morphism: a cylinder on the closed boundaries, and a band whose bottom free
interval is labelled `false` and whose top one is labelled `true`. -/
def band : DBraneSurface (circleAndInterval false) (circleAndInterval true) where
  thin := noThin _ _
  ordinary :=
    { surface := bandSurface
      compactSpace := inferInstanceAs (CompactSpace (Ann ⊕ Ann))
      label := fun x => bandLabel x.1
      isLocallyConstant_label := by
        exact isLocallyConstant_bandLabel.comp_continuous
          (f := inclusion freeBoundary_bandSurface) (continuous_inclusion _)
      label_start := fun o => band_label_near o 0
      label_end := fun o => band_label_near o 1 }

/-- On the band the incoming interval starts and ends on `false`, the outgoing one on `true`, and
both branes occur. -/
theorem band_labels :
    (∃ x, band.ordinary.label x = false) ∧ ∃ x, band.ordinary.label x = true :=
  ⟨exists_label_eq_start band (.inl ⟨0, rfl⟩), exists_label_eq_start band (.inr ⟨0, fun _ => nofun⟩)⟩

/-- A component of the free boundary carries one brane. -/
theorem label_eq_of_mem_connectedComponent :
    ∀ (α β : OpenClosedBoundary Bool) (S : DBraneSurface α β) (x y : S.surface.freeBoundary),
      y ∈ connectedComponent x → S.ordinary.label y = S.ordinary.label x := fun _ _ S _ _ hy =>
  S.ordinary.isLocallyConstant_label.apply_eq_of_isPreconnected isPreconnected_connectedComponent
    hy mem_connectedComponent

/-- The empty object. -/
abbrev emptyObj : OpenClosedBoundary Bool := ⟨0, 0, Fin.elim0, Fin.elim0⟩

/-- An annulus with two free circles. -/
def freeAnnulus (P : Thin emptyObj emptyObj) :
    OpenClosedRiemannSurface P.ClosedIn P.ClosedOut P.OpenIn P.OpenOut where
  carrier := Ann
  closedParam := isEmptyElim
  arcParam := isEmptyElim
  contMDiff_closedParam := isEmptyElim
  injective_closedParam p := isEmptyElim p.1
  range_closedParam := isEmptyElim
  closedParam_sense := isEmptyElim
  contMDiff_arcParam := isEmptyElim
  injective_arcParam p := isEmptyElim p.1
  arcParam_mem_boundary := isEmptyElim
  arcParam_notMem_closed := isEmptyElim
  locallyFinite_arcParam := locallyFinite_of_finite _
  arcParam_sense := isEmptyElim
  standing _ := Or.inr ⟨incl (endpt false) 0,
    by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial,
    by rw [boundary_ann_eq]; exact Or.inl ⟨0, rfl⟩, fun c => isEmptyElim c,
    fun o => isEmptyElim o⟩

/-- The free annulus with brane `g false` on the bottom circle and `g true` on the top one. -/
def labelledAnnulus (g : Bool → Bool) : Ordinary (noThin emptyObj emptyObj) where
  surface := freeAnnulus _
  compactSpace := inferInstanceAs (CompactSpace Ann)
  label x := g (side x.1)
  isLocallyConstant_label := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
    have hmem : ∀ y : (freeAnnulus (noThin emptyObj emptyObj)).freeBoundary,
        (y.1.2 : ℝ) = 0 ∨ (y.1.2 : ℝ) = 1 := fun y => (Set.ext_iff.1 boundary_ann _).1 y.2.1
    have hc : Continuous fun y : (freeAnnulus (noThin emptyObj emptyObj)).freeBoundary =>
        (y.1.2 : ℝ) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
    filter_upwards [hc.continuousAt (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 2))]
      with y hy
    simp only [mem_preimage, Metric.mem_ball, Real.dist_eq, abs_lt] at hy
    have : (y.1.2 : ℝ) = x.1.2 := by
      rcases hmem y with h | h <;> rcases hmem x with h' | h' <;> linarith
    simp [side, this]
  label_start := isEmptyElim
  label_end := isEmptyElim

/-- The end circle `b` of the free annulus is free. -/
def endPoint (b : Bool) : (freeAnnulus (noThin emptyObj emptyObj)).freeBoundary :=
  ⟨incl (endpt b) 0, by
    refine ⟨?_, ?_⟩
    · show incl (endpt b) 0 ∈ (𝓡∂ 2).boundary Ann
      rw [boundary_ann_eq]
      cases b
      exacts [Or.inl ⟨0, rfl⟩, Or.inr ⟨0, rfl⟩]
    · rintro (h | h) <;> obtain ⟨i, -⟩ := mem_iUnion.1 h <;> exact isEmptyElim i⟩

theorem range_label_labelledAnnulus (g : Bool → Bool) :
    range (labelledAnnulus g).label = range g :=
  Subset.antisymm (range_subset_iff.2 fun _ => ⟨_, rfl⟩) <| range_subset_iff.2 fun b =>
    ⟨endPoint b, congrArg g (side_endpt b 0)⟩

/-- The set of branes used by the ordinary components is an invariant of the morphism. -/
theorem range_label_eq {α β : OpenClosedBoundary Λ} {P : Thin α β} {S T : Ordinary P}
    (h : Moduli.mk ⟨P, S⟩ = Moduli.mk ⟨P, T⟩) : range S.label = range T.label := by
  let inv : Moduli α β → Set Λ := fun m => Quot.liftOn m.2 (fun U => range U.label) <| by
    rintro U V ⟨Φ, hΦ, hl⟩
    ext l
    constructor
    · rintro ⟨x, rfl⟩
      have hy : Φ x.1 ∈ V.surface.freeBoundary := image_freeBoundary hΦ ▸ mem_image_of_mem Φ x.2
      exact ⟨⟨_, hy⟩, hl x hy⟩
    · rintro ⟨⟨y, hy⟩, rfl⟩
      rw [← image_freeBoundary hΦ] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨⟨x, hx⟩, (hl ⟨x, hx⟩ _).symm⟩
  exact congrArg inv h

/-- The annulus with both circles on `false` and the one with both on `true` are different
morphisms. -/
theorem mk_labelledAnnulus_ne :
    Moduli.mk ⟨_, labelledAnnulus fun _ => false⟩ ≠ Moduli.mk ⟨_, labelledAnnulus fun _ => true⟩ :=
  fun h => by
    have := range_label_eq h
    simp [range_label_labelledAnnulus] at this

/-- Surfaces isomorphic without regard to branes need not give the same morphism. -/
theorem not_forall_mk_eq_of_isoVia :
    ¬ ∀ (P : Thin emptyObj emptyObj) (S T : Ordinary P) (Φ : S.surface.carrier → T.surface.carrier),
      S.surface.IsoVia T.surface Φ → Moduli.mk ⟨P, S⟩ = Moduli.mk ⟨P, T⟩ :=
  fun h => mk_labelledAnnulus_ne <| h _ _ _ id isoVia_id

/-- The identity preserves the labels of a morphism. -/
theorem preservesLabels_id (S : DBraneSurface α β) : PreservesLabels S.ordinary S.ordinary id := fun _ _ => rfl

/-- For an isomorphism the condition on branes is the one of the source: every free point goes to
a free point with the same brane. -/
theorem preservesLabels_iff_of_isoVia {P : Thin α β} {S T : Ordinary P}
    {Φ : S.surface.carrier → T.surface.carrier} (h : S.surface.IsoVia T.surface Φ) :
    PreservesLabels S T Φ ↔ ∀ x : S.surface.freeBoundary,
      ∃ hy : Φ x ∈ T.surface.freeBoundary, T.label ⟨Φ x, hy⟩ = S.label x := by
  refine ⟨fun hl x => ?_, fun hl x hy => (hl x).choose_spec⟩
  have hy : Φ x.1 ∈ T.surface.freeBoundary := image_freeBoundary h ▸ mem_image_of_mem Φ x.2
  exact ⟨hy, hl x hy⟩

/-- An isomorphism which keeps the branes has an inverse which keeps them. -/
theorem exists_preservesLabels_inverse {P : Thin α β} {S T : Ordinary P}
    {Φ : S.surface.carrier → T.surface.carrier} (h : S.surface.IsoVia T.surface Φ)
    (hl : PreservesLabels S T Φ) :
    ∃ Ψ, T.surface.IsoVia S.surface Ψ ∧ PreservesLabels T S Ψ := by
  obtain ⟨Ψ, hΨ, -, hr⟩ := exists_isoVia_symm h
  refine ⟨Ψ, hΨ, fun y hy => ?_⟩
  obtain ⟨hy', e⟩ := (preservesLabels_iff_of_isoVia h).1 hl ⟨Ψ y, hy⟩
  exact e.symm.trans (congrArg T.label (Subtype.ext (hr y.1)))

/-- It is not enough that the same branes occur: each must stay on its free component. -/
theorem not_forall_preservesLabels_of_range_eq :
    ¬ ∀ (α β : OpenClosedBoundary Bool) (S T : DBraneSurface α β)
      (Φ : S.surface.carrier → T.surface.carrier),
      range S.ordinary.label = range T.ordinary.label → PreservesLabels S.ordinary T.ordinary Φ := fun h => by
  have hr : range (labelledAnnulus id).label = range (labelledAnnulus not).label := by
    rw [range_label_labelledAnnulus, range_label_labelledAnnulus, range_id]
    exact (Bool.involutive_not.surjective.range_eq).symm
  have h' := h _ _ ⟨_, labelledAnnulus id⟩ ⟨_, labelledAnnulus not⟩ id hr (endPoint false)
    (endPoint false).2
  have h2 : not (side (incl (endpt false) 0)) = id (side (incl (endpt false) 0)) := h'
  exact Bool.not_ne_self _ h2

/-! ### A strip with two different branes -/

open BorderedRiemannSurface in
theorem boundarySpeed_loopFun_affine (b : Bool) (p q : ℝ) {s : Set ℝ} {t : ℝ}
    (hs : UniqueDiffWithinAt ℝ s t) :
    boundarySpeed (fun u => loopFun b (p * u + q)) s t = p * fl b 1 := by
  obtain ⟨k, hk⟩ := L_eventually (r₀ := p * t + q) (ne_base ((p * t + q : ℝ) : Circ))
  have hside : side (loopFun b (p * t + q)) = b := side_endpt b _
  have he : (fun u => (chartAt (EuclideanHalfSpace 2) (loopFun b (p * t + q))
      (loopFun b (p * u + q))).val 1) =ᶠ[𝓝 t]
      fun u => fl b 1 * (p * u) + fl b 1 * (q + 1 - k - base ((p * t + q : ℝ) : Circ)) := by
    have hcont : Continuous fun u : ℝ => p * u + q :=
      (continuous_const.mul continuous_id).add continuous_const
    filter_upwards [hcont.continuousAt.eventually hk] with u hu
    show vec _ (fl (side (loopFun b (p * t + q)))
      (L (base ((p * t + q : ℝ) : Circ)) _ + 1 - _)) 1 = _
    rw [hside, vec_one]
    show fl b (L (base ((p * t + q : ℝ) : Circ)) ((p * u + q : ℝ) : Circ) + 1 -
      base ((p * t + q : ℝ) : Circ)) = _
    rw [hu]
    cases b <;> simp <;> ring
  have hd := (((((hasDerivAt_id t).const_mul p).const_mul (fl b 1)).add_const
    (fl b 1 * (q + 1 - k - base ((p * t + q : ℝ) : Circ)))).hasDerivWithinAt (s := s))
  rw [boundarySpeed, (he.filter_mono nhdsWithin_le_nhds).derivWithin_eq he.eq_of_nhds]
  simpa [mul_comm] using hd.derivWithin hs

/-- One interval from the brane `false` to the brane `true`. -/
abbrev stringObj : OpenClosedBoundary Bool := ⟨0, 1, fun _ => false, fun _ => true⟩

/-- Where the intervals sit on the bottom circle: the incoming one from `0` to `1/4`, the outgoing
one from `3/4` back to `1/2`. -/
def stripCoeff : (noThin stringObj stringObj).OpenIn ⊕ (noThin stringObj stringObj).OpenOut →
    ℝ × ℝ :=
  Sum.elim (fun _ => (1 / 4, 0)) fun _ => (-(1 / 4), 3 / 4)

theorem stripCoeff_mem (o : (noThin stringObj stringObj).OpenIn ⊕
    (noThin stringObj stringObj).OpenOut) (t : unitInterval) :
    Sum.elim (fun _ => Icc (0 : ℝ) (1 / 4)) (fun _ => Icc (1 / 2 : ℝ) (3 / 4)) o
      ((stripCoeff o).1 * t + (stripCoeff o).2) := by
  have := t.2.1; have := t.2.2
  rcases o with o | o <;> constructor <;> simp only [stripCoeff, Sum.elim_inl, Sum.elim_inr] <;>
    linarith

theorem circ_coe_inj {r r' : ℝ} (h : (r : Circ) = (r' : Circ)) (hr : r ∈ Ico (0 : ℝ) 1)
    (hr' : r' ∈ Ico (0 : ℝ) 1) : r = r' :=
  (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0) (by simpa using hr)
    (by simpa using hr')).1 h

/-- An annulus with both intervals on its bottom circle, cutting it into two free pieces, and a
free top circle. -/
def stripSurface : OpenClosedRiemannSurface (noThin stringObj stringObj).ClosedIn
    (noThin stringObj stringObj).ClosedOut (noThin stringObj stringObj).OpenIn
    (noThin stringObj stringObj).OpenOut where
  carrier := Ann
  closedParam := isEmptyElim
  arcParam o t := loopFun false ((stripCoeff o).1 * t + (stripCoeff o).2)
  contMDiff_closedParam := isEmptyElim
  injective_closedParam p := isEmptyElim p.1
  range_closedParam := isEmptyElim
  closedParam_sense := isEmptyElim
  contMDiff_arcParam o := by
    have h : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞
        fun u => loopFun false ((stripCoeff o).1 * u + (stripCoeff o).2) :=
      fun u => ((loop_affine false _).1).comp u
        ((contDiff_const.mul contDiff_id).add contDiff_const).contMDiff.contMDiffAt
    exact h.contMDiffOn.congr fun u hu => by simp [projIcc_of_mem zero_le_one hu]
  injective_arcParam := by
    rintro ⟨o, t⟩ ⟨o', t'⟩ h
    have hm := stripCoeff_mem o t
    have hm' := stripCoeff_mem o' t'
    rcases o with o | o <;> rcases o' with o' | o' <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at hm hm' <;> obtain ⟨_, _⟩ := hm <;>
      obtain ⟨_, _⟩ := hm'
    · have e := circ_coe_inj (congrArg Prod.fst h) ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩
      simp only [stripCoeff, Sum.elim_inl] at e
      exact Prod.ext (congrArg Sum.inl (Subtype.ext (Subsingleton.elim (α := Fin 1) _ _)))
        (Subtype.ext (by linarith))
    · have e := circ_coe_inj (congrArg Prod.fst h) ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩
      linarith
    · have e := circ_coe_inj (congrArg Prod.fst h) ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩
      linarith
    · have e := circ_coe_inj (congrArg Prod.fst h) ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩
      simp only [stripCoeff, Sum.elim_inr] at e
      exact Prod.ext (congrArg Sum.inr (Subtype.ext (Subsingleton.elim (α := Fin 1) _ _)))
        (Subtype.ext (by linarith))
  arcParam_mem_boundary o t := by
    rw [boundary_ann_eq]
    exact Or.inl ⟨_, rfl⟩
  arcParam_notMem_closed _ _ c := isEmptyElim c
  locallyFinite_arcParam := locallyFinite_of_finite _
  arcParam_sense o t ht := by
    have e : BorderedRiemannSurface.boundarySpeed ((fun v : unitInterval =>
        loopFun false ((stripCoeff o).1 * v + (stripCoeff o).2)) ∘ projIcc 0 1 zero_le_one)
        (Icc 0 1) t = (stripCoeff o).1 * fl false 1 := by
      rw [← boundarySpeed_loopFun_affine false _ (stripCoeff o).2
        (uniqueDiffOn_Icc zero_lt_one t ht)]
      simp only [BorderedRiemannSurface.boundarySpeed, Function.comp_apply]
      rw [projIcc_of_mem _ ht]
      exact derivWithin_congr (fun u hu => by rw [projIcc_of_mem _ hu])
        (by rw [projIcc_of_mem _ ht])
    rw [e]
    rcases o with o | o <;> simp [stripCoeff]
  standing _ := Or.inr ⟨incl (endpt true) 0,
    by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial,
    by rw [boundary_ann_eq]; exact Or.inr ⟨0, rfl⟩, fun c => isEmptyElim c, fun o => by
      rintro ⟨t, h⟩
      exact endpt_ne _ _ h⟩

/-- The classes of the points of an interval. -/
def arcSet (a b : ℝ) : Set Circ := (fun r : ℝ => (r : Circ)) '' Ioo a b

theorem isOpen_arcSet (a b : ℝ) : IsOpen (arcSet a b) :=
  QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo

/-- The points of the bottom piece between the intervals. -/
def middlePiece : Set Ann := {x | (x.2 : ℝ) < 1 / 2 ∧ x.1 ∈ arcSet (1 / 4) (1 / 2)}

/-- A free point of the bottom circle lies on one of the two pieces. -/
theorem stripSurface_bottom (x : stripSurface.freeBoundary) :
    (1 / 2 : ℝ) < x.1.2 ∨ ((x.1.2 : ℝ) < 1 / 2 ∧
      (x.1.1 ∈ arcSet (1 / 4) (1 / 2) ∨ x.1.1 ∈ arcSet (3 / 4) 1)) := by
  rcases (Set.ext_iff.1 boundary_ann _).1 x.2.1 with h | h
  · refine Or.inr ⟨by rw [h]; norm_num, ?_⟩
    obtain ⟨h0, h1⟩ := L_mem 0 x.1.1
    rw [zero_add] at h1
    have hx : ((L 0 x.1.1 : ℝ) : Circ) = x.1.1 := (AddCircle.equivIco 1 0).symm_apply_apply _
    have hon : ∀ (o : _ ⊕ _) (t : unitInterval),
        L 0 x.1.1 ≠ (stripCoeff o).1 * t + (stripCoeff o).2 := fun o t e => x.2.2 <| by
      refine Or.inr (mem_iUnion.2 ⟨o, t, ?_⟩)
      refine Prod.ext ?_ (Subtype.ext ?_)
      · show (((stripCoeff o).1 * t + (stripCoeff o).2 : ℝ) : Circ) = x.1.1
        rw [← e, hx]
      · simp [stripSurface, loopFun, incl, endpt, h]
    by_cases hl : L 0 x.1.1 ≤ 1 / 4
    · exact (hon (.inl ⟨0, rfl⟩) ⟨4 * L 0 x.1.1, by constructor <;> linarith⟩
        (by simp [stripCoeff])).elim
    rcases lt_or_ge (L 0 x.1.1) (1 / 2) with hl' | hl'
    · exact Or.inl ⟨_, ⟨lt_of_not_ge hl, hl'⟩, hx⟩
    by_cases hl'' : L 0 x.1.1 ≤ 3 / 4
    · exact (hon (.inr ⟨0, fun _ => nofun⟩)
        ⟨4 * (3 / 4 - L 0 x.1.1), by constructor <;> linarith⟩
        (by show _ = (-(1 / 4) : ℝ) * (4 * (3 / 4 - L 0 x.1.1)) + 3 / 4; ring)).elim
    exact Or.inr ⟨_, ⟨lt_of_not_ge hl'', h1⟩, hx⟩
  · exact Or.inl (by rw [h]; norm_num)

theorem disjoint_arcSet {a b a' b' c : ℝ} (h : Ioo a b ⊆ Ico c (c + 1))
    (h' : Ioo a' b' ⊆ Ico c (c + 1)) (hd : Disjoint (Ioo a b) (Ioo a' b')) :
    Disjoint (arcSet a b) (arcSet a' b') := by
  refine disjoint_left.2 ?_
  rintro _ ⟨r, hr, rfl⟩ ⟨r', hr', e⟩
  have := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := c) (h' hr') (h hr)).1 e
  exact disjoint_left.1 hd hr (this ▸ hr')

/-- The brane of a free point of the strip: `true` on the bottom piece between the intervals,
`false` on the other bottom piece and on the top circle. -/
def stripLabel (x : Ann) : Bool := @decide (x ∈ middlePiece) (Classical.propDecidable _)

theorem stripLabel_eq_true {x : Ann} : stripLabel x = true ↔ x ∈ middlePiece := by
  simp [stripLabel]

theorem stripLabel_eq_false {x : Ann} : stripLabel x = false ↔ x ∉ middlePiece := by
  simp [stripLabel]

theorem eventually_stripLabel (c : ℝ) (l : Bool)
    (hU : l = false → Disjoint (arcSet (c - 1 / 4) (c + 1 / 4)) (arcSet (1 / 4) (1 / 2)))
    (hV : l = true → Disjoint (arcSet (c - 1 / 4) (c + 1 / 4)) (arcSet (3 / 4) 1)) :
    ∀ᶠ x : stripSurface.freeBoundary in comap Subtype.val (𝓝 (loopFun false c)),
      stripLabel x.1 = l := by
  have h : ∀ᶠ y in 𝓝 (loopFun false c), (y.2 : ℝ) < 1 / 2 ∧ y.1 ∈ arcSet (c - 1 / 4) (c + 1 / 4) :=
    ((isOpen_Iio.preimage (continuous_subtype_val.comp continuous_snd)).inter
      ((isOpen_arcSet _ _).preimage continuous_fst)).mem_nhds
      ⟨by simp [loopFun, incl, endpt], ⟨c, ⟨by linarith, by linarith⟩, rfl⟩⟩
  refine (h.comap _).mono fun x hx => ?_
  rcases stripSurface_bottom x with h' | ⟨-, h'⟩
  · linarith [hx.1]
  cases l
  · exact stripLabel_eq_false.2 fun hm => disjoint_left.1 (hU rfl) hx.2 hm.2
  · refine stripLabel_eq_true.2 ⟨hx.1, h'.resolve_right fun hv => ?_⟩
    exact disjoint_left.1 (hV rfl) hx.2 hv

theorem isLocallyConstant_stripLabel :
    IsLocallyConstant fun x : stripSurface.freeBoundary => stripLabel x.1 := by
  refine (IsLocallyConstant.iff_isOpen_fiber).2 fun b => ?_
  have hopen : IsOpen middlePiece :=
    (isOpen_Iio.preimage (continuous_subtype_val.comp continuous_snd)).inter
      ((isOpen_arcSet _ _).preimage continuous_fst)
  cases b
  · have e : (fun x : stripSurface.freeBoundary => stripLabel x.1) ⁻¹' {false} =
        Subtype.val ⁻¹' ({y : Ann | (1 / 2 : ℝ) < y.2} ∪ Prod.fst ⁻¹' arcSet (3 / 4) 1) := by
      ext x
      refine stripLabel_eq_false.trans ?_
      show _ ↔ x.1 ∈ {y : Ann | (1 / 2 : ℝ) < y.2} ∪ Prod.fst ⁻¹' arcSet (3 / 4) 1
      constructor
      · intro hn
        rcases stripSurface_bottom x with h' | ⟨h, h' | h'⟩
        exacts [Or.inl h', absurd ⟨h, h'⟩ hn, Or.inr h']
      · rintro (h' | h') ⟨h, hm⟩
        · exact lt_asymm (h' : (1 / 2 : ℝ) < x.1.2) h
        · refine disjoint_left.1 (disjoint_arcSet (c := 0) ?_ ?_ ?_) hm h'
          · exact fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
          · exact fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
          · exact disjoint_left.2 fun r hr hr' => by linarith [hr.2, hr'.1]
    rw [e]
    have hh : IsOpen ({y : Ann | (1 / 2 : ℝ) < y.2} ∪ Prod.fst ⁻¹' arcSet (3 / 4) 1) :=
      (isOpen_Ioi.preimage (continuous_subtype_val.comp continuous_snd)).union
        ((isOpen_arcSet _ _).preimage continuous_fst)
    exact isOpen_induced hh
  · have e : (fun x : stripSurface.freeBoundary => stripLabel x.1) ⁻¹' {true} =
        Subtype.val ⁻¹' middlePiece := by
      ext x
      exact stripLabel_eq_true
    rw [e]
    exact isOpen_induced hopen

/-- The annulus as a morphism of the string from `false` to `true` to itself: each interval starts
on a piece labelled `false` and ends on the piece labelled `true`. -/
def strip : DBraneSurface stringObj stringObj where
  thin := noThin _ _
  ordinary :=
    { surface := stripSurface
      compactSpace := inferInstanceAs (CompactSpace Ann)
      label := fun x => stripLabel x.1
      isLocallyConstant_label := isLocallyConstant_stripLabel
      label_start := fun o => by
        rcases o with o | o
        · convert eventually_stripLabel 0 false (fun _ => disjoint_arcSet (c := -1 / 2)
            (fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩)
            (fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩)
            (disjoint_left.2 fun r hr hr' => by linarith [hr.2, hr'.1])) nofun using 3
          all_goals simp [stripSurface, stripCoeff]
        · convert eventually_stripLabel (3 / 4) false (fun _ => disjoint_arcSet (c := 0)
            (fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩)
            (fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩)
            (disjoint_left.2 fun r hr hr' => by linarith [hr.1, hr'.2])) nofun using 3
          all_goals simp [stripSurface, stripCoeff]
      label_end := fun o => by
        rcases o with o | o
        · convert eventually_stripLabel (1 / 4) true nofun (fun _ => disjoint_arcSet (c := 0)
            (fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩)
            (fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩)
            (disjoint_left.2 fun r hr hr' => by linarith [hr.2, hr'.1])) using 3
          all_goals simp [stripSurface, stripCoeff]
        · convert eventually_stripLabel (1 / 2) true nofun (fun _ => disjoint_arcSet (c := 0)
            (fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩)
            (fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩)
            (disjoint_left.2 fun r hr hr' => by linarith [hr.2, hr'.1])) using 3
          all_goals (simp [stripSurface, stripCoeff] <;> norm_num) }

/-- An outgoing interval, too, starts in its parametrisation: arbitrarily near the image of `0`
its label is the first brane even where the two branes differ. -/
theorem exists_outgoing_start :
    ∃ (α β : OpenClosedBoundary Bool) (S : DBraneSurface α β) (p : S.thin.OpenOut),
      β.src p.1 ≠ β.tgt p.1 ∧ ∃ᶠ x in comap Subtype.val (𝓝 (S.surface.arcParam (Sum.inr p) 0)),
        S.ordinary.label x = β.src p.1 := by
  refine ⟨stringObj, stringObj, strip, ⟨0, fun _ => nofun⟩, Bool.false_ne_true, ?_⟩
  have : (comap Subtype.val (𝓝 (strip.surface.arcParam (Sum.inr ⟨0, fun _ => nofun⟩) 0)) :
      Filter strip.surface.freeBoundary).NeBot :=
    mem_closure_iff_comap_neBot.1 (arcParam_mem_closure_freeBoundary _ 0 (Or.inl rfl))
  exact (strip.ordinary.label_start _).frequently

/-! ### The sphere minus four discs -/

open Canon.Models.FourHoledSphere in
/-- The brane of a free point of the sphere minus four discs: `true` on the outer circle. -/
def holesLabel (x : Canon.Models.FourHoledSphere.Surface) : Bool :=
  decide (3 / 4 < ‖val x‖)

open Canon.Models.FourHoledSphere in
theorem holesLabel_circlePoint (k : Fin 4) (ζ : Circle) :
    holesLabel (circlePoint k ζ) = decide (k = 3) := by
  by_cases hk : k = 3
  · subst hk
    simp [holesLabel, val_circlePoint, centre, radius, Circle.norm_coe]
    norm_num
  · rw [holesLabel, decide_eq_false hk, decide_eq_false_iff_not, not_lt, val_circlePoint]
    refine (norm_add_le _ _).trans ?_
    fin_cases k <;> simp [centre, radius, Circle.norm_coe] at hk ⊢ <;> norm_num

open Canon.Models.FourHoledSphere in
/-- The label is constant near each boundary point, on the boundary. -/
theorem eventually_holesLabel {p : Canon.Models.FourHoledSphere.Surface}
    (hp : p ∈ (𝓡∂ 2).boundary Canon.Models.FourHoledSphere.Surface) :
    ∀ᶠ y in 𝓝 p, y ∈ (𝓡∂ 2).boundary Canon.Models.FourHoledSphere.Surface →
      holesLabel y = holesLabel p := by
  have hval : ∀ y ∈ (𝓡∂ 2).boundary Canon.Models.FourHoledSphere.Surface,
      ‖val y‖ ≤ 5 / 8 ∨ ‖val y‖ = 1 := by
    intro y hy
    obtain ⟨k, hk⟩ := (mem_boundary_iff y).1 hy
    obtain ⟨ζ, rfl⟩ := exists_circlePoint hk
    by_cases h3 : k = 3
    · subst h3
      exact Or.inr (by simp [val_circlePoint, centre, radius, Circle.norm_coe])
    · refine Or.inl ((norm_add_le _ _).trans ?_)
      fin_cases k <;> simp [centre, radius, Circle.norm_coe] at h3 ⊢ <;> norm_num
  have hc : Continuous fun y => ‖val y‖ := isEmbedding_val.continuous.norm
  filter_upwards [hc.continuousAt (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 16))]
    with y hy hyb
  simp only [mem_preimage, Metric.mem_ball, Real.dist_eq, abs_lt] at hy
  simp only [holesLabel, decide_eq_decide]
  rcases hval y hyb with h | h <;> rcases hval p hp with h' | h' <;> constructor <;> intro <;>
    linarith [hy.1, hy.2]

/-- The sphere minus four discs with the indices of the band. -/
abbrev holesSurface := fourHoledSphere.reindex
  (A' := (noThin (circleAndInterval false) (circleAndInterval true)).ClosedIn)
  (B' := (noThin (circleAndInterval false) (circleAndInterval true)).ClosedOut)
  (C' := (noThin (circleAndInterval false) (circleAndInterval true)).OpenIn)
  (D' := (noThin (circleAndInterval false) (circleAndInterval true)).OpenOut)
  (Equiv.subtypeUnivEquiv fun _ => rfl) (Equiv.subtypeUnivEquiv fun _ _ _ => nofun)
  (Equiv.subtypeUnivEquiv fun _ => rfl) (Equiv.subtypeUnivEquiv fun _ _ => nofun)

open Canon.Models.FourHoledSphere in
/-- The sphere minus four discs as a morphism: closed in, closed out, an interval in whose free
complement is labelled `false` and an interval out whose free complement is labelled `true`. -/
def fourHoles : DBraneSurface (circleAndInterval false) (circleAndInterval true) where
  thin := noThin _ _
  ordinary :=
    { surface := holesSurface
      compactSpace := inferInstanceAs (CompactSpace Canon.Models.FourHoledSphere.Surface)
      label := fun x => holesLabel x.1
      isLocallyConstant_label := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
        rw [nhds_subtype]
        exact ((eventually_holesLabel x.2.1).comap Subtype.val).mono fun y hy => hy y.2.1
      label_start := fun o => by
        refine ((eventually_holesLabel (holesSurface.arcParam_mem_boundary o 0)).comap
          Subtype.val).mono fun y hy => (hy y.2.1).trans ?_
        rcases o with o | o
        · exact holesLabel_circlePoint 2 _
        · exact holesLabel_circlePoint 3 _
      label_end := fun o => by
        refine ((eventually_holesLabel (holesSurface.arcParam_mem_boundary o 1)).comap
          Subtype.val).mono fun y hy => (hy y.2.1).trans ?_
        rcases o with o | o
        · exact holesLabel_circlePoint 2 _
        · exact holesLabel_circlePoint 3 _ }

/-- It is one component with two branes, on different circles. -/
theorem fourHoles_spec : PreconnectedSpace fourHoles.surface.carrier ∧
    (∃ x, fourHoles.ordinary.label x = false) ∧ ∃ x, fourHoles.ordinary.label x = true :=
  ⟨inferInstanceAs (PreconnectedSpace Canon.Models.FourHoledSphere.Surface),
    exists_label_eq_start fourHoles (.inl ⟨0, rfl⟩),
    exists_label_eq_start fourHoles (.inr ⟨0, fun _ => nofun⟩)⟩

/-! ### Components and classes -/

/-- Morphisms need not be connected: the band is a cylinder next to an annulus. -/
theorem exists_not_preconnectedSpace :
    ∃ (α β : OpenClosedBoundary Bool) (S : DBraneSurface α β),
      ¬ PreconnectedSpace S.surface.carrier :=
  ⟨_, _, band, fun h => by
    have h0 : IsClopen (range (Sum.inl : Ann → Ann ⊕ Ann)) :=
      ⟨isClosed_range_inl, isOpen_range_inl⟩
    have h1 := (@IsClopen.eq_univ (Ann ⊕ Ann) _ h _ h0 ⟨_, incl (endpt false) 0, rfl⟩)
    obtain ⟨x, hx⟩ := h1.ge (mem_univ (Sum.inr (incl (endpt false) 0)))
    exact Sum.inl_ne_inr hx⟩

/-- Branes sit on the components of the free boundary, not on those of the surface: a connected
surface can carry two. -/
theorem exists_component_two_branes :
    ∃ (α β : OpenClosedBoundary Bool) (S : DBraneSurface α β) (x y : S.surface.freeBoundary),
      y.1 ∈ connectedComponent x.1 ∧ S.ordinary.label x ≠ S.ordinary.label y :=
  ⟨_, _, ⟨_, labelledAnnulus id⟩, endPoint false, endPoint true, by
    show incl (endpt true) 0 ∈ connectedComponent (incl (endpt false) 0)
    rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial, by
    show side (incl (endpt false) 0) ≠ side (incl (endpt true) 0)
    simp [incl, side_endpt]⟩

/-- The turn of the annulus which exchanges its two circles. -/
def flip (p : Ann) : Ann := (-p.1, unitInterval.symm p.2)

theorem flip_flip (p : Ann) : flip (flip p) = p := by
  simp [flip]

theorem continuous_flip : Continuous flip :=
  continuous_fst.neg.prodMk (unitInterval.continuous_symm.comp continuous_snd)

theorem flip_achart_symm (a : ℝ) (b : Bool) {y : EuclideanHalfSpace 2} (h : y.1 0 ≤ 1) :
    flip ((achart a b).symm y) = (achart (2 - a) (!b)).symm y := by
  refine Prod.ext ?_ (Subtype.ext ?_)
  · show -((fl b (y.1 1) - 1 + a : ℝ) : Circ) = ((fl (!b) (y.1 1) - 1 + (2 - a) : ℝ) : Circ)
    rw [← AddCircle.coe_neg]
    exact congrArg _ (by cases b <;> simp <;> ring)
  · show (unitInterval.symm (projIcc 0 1 zero_le_one (fs b (y.1 0))) : ℝ) =
      (projIcc 0 1 zero_le_one (fs (!b) (y.1 0)) : ℝ)
    rw [unitInterval.coe_symm_eq, projIcc_of_mem _ (fs_mem ⟨y.2, h⟩),
      projIcc_of_mem _ (fs_mem ⟨y.2, h⟩)]
    cases b <;> simp

/-- Seen from the charts, the turn is `z ↦ ± z + c`. -/
theorem contMDiff_flip : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ flip := fun p => by
  set a := base p.1 with ha
  set b := side p with hb
  set a' := base (flip p).1 with ha'
  set b' := side (flip p) with hb'
  set v : EuclideanHalfSpace 2 := achart a b p with hv
  have hp : p ∈ (achart a b).source := mem_chart_source (EuclideanHalfSpace 2) p
  have hv1 : v.1 0 < 1 := ((achart a b).map_source hp).1
  have h : ((fl (!b) (v.1 1) - 1 + (2 - a) : ℝ) : Circ) ≠ a' := by
    have e : flip p = (achart (2 - a) (!b)).symm v := by
      rw [← flip_achart_symm a b hv1.le, hv, (achart a b).left_inv hp]
    have := congrArg Prod.fst e
    show (((achart (2 - a) (!b)).symm v).1 : Circ) ≠ _
    rw [← this]
    exact ne_base _
  obtain ⟨k, hk⟩ := L_eventually h
  let σ : ℝ := if (!b) = b' then 1 else -1
  refine contMDiffAt_of_written continuous_flip.continuousAt
    (g := fun w => σ • w + vec (fs b' (fs (!b) 0)) (fl b' ((2 - a) - k - a')))
    ((contDiff_id.const_smul σ).add contDiff_const) ?_
  have hang : Continuous fun w : EuclideanSpace ℝ (Fin 2) => fl (!b) (w 1) - 1 + (2 - a) :=
    (((continuous_fl _).comp (PiLp.continuous_apply 2 _ 1)).sub continuous_const).add
      continuous_const
  rw [show range (𝓡∂ 2) = _ from range_eq_halfSpace]
  filter_upwards [nhdsWithin_le_nhds ((hang.continuousAt (x := v.1)).eventually hk),
    nhdsWithin_le_nhds (((PiLp.continuous_apply 2 _ 0).continuousAt (x := v.1)).eventually
      (gt_mem_nhds hv1)), self_mem_nhdsWithin] with w hθ hw1 hw0
  show ((achart a' b') (flip ((achart a b).symm ((𝓡∂ 2).symm w)))).1 = _
  have hw : ((𝓡∂ 2).symm w).1 0 ≤ 1 := by rw [symm_val hw0]; exact hw1.le
  rw [flip_achart_symm a b hw]
  show vec (fs b' (projIcc 0 1 zero_le_one (fs (!b) (((𝓡∂ 2).symm w).1 0)) : ℝ))
    (fl b' (L a' ((fl (!b) (((𝓡∂ 2).symm w).1 1) - 1 + (2 - a) : ℝ) : Circ) + 1 - a')) = _
  rw [symm_val hw0, projIcc_of_mem _ (fs_mem ⟨hw0, hw1.le⟩), hθ]
  refine PiLp.ext <| Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> cases hb0 : b <;> cases hb1 : b' <;>
    simp [σ, hb0, hb1] <;> ring

theorem isHolomorphic_flip : BorderedRiemannSurface.IsHolomorphic flip := by
  refine ⟨continuous_flip, ?_⟩
  rintro _ ⟨⟨a, b⟩, rfl⟩ _ ⟨⟨a', b'⟩, rfl⟩
  refine BorderedRiemannSurface.isHolomorphicInside_of_eventuallyEq fun z hz hs => ?_
  obtain ⟨v0, v1⟩ := EuclideanHalfSpace.ofComplex_val hz.le
  have h1 : z.im < 1 := by rw [← v0]; exact hs.1.1
  have h2 : ((fl (!b) z.re - 1 + (2 - a) : ℝ) : Circ) ≠ a' := by
    have := hs.2.1
    simp only at this
    rw [flip_achart_symm a b (by rw [v0]; exact h1.le)] at this
    rw [← v1]
    exact this
  obtain ⟨C, hC⟩ := BorderedRiemannSurface.achart_trans_eventuallyEq (2 - a) a' (!b) b' hz h1 h2
  refine ⟨fun u => (if (!b) = b' then (1 : ℂ) else -1) * u + C,
    ((differentiable_id.const_mul _).add_const C).differentiableAt, ?_⟩
  filter_upwards [hC, Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz),
    Complex.continuous_im.continuousAt.eventually (gt_mem_nhds h1)] with u hu h0 hu1
  simp only [Function.comp_apply]
  rw [flip_achart_symm a b (by rw [(EuclideanHalfSpace.ofComplex_val h0.le).1]; exact hu1.le)]
  exact hu

/-- The turn as a diffeomorphism. -/
def flipDiffeo : Ann ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ Ann where
  toEquiv := ⟨flip, flip, flip_flip, flip_flip⟩
  contMDiff_toFun := contMDiff_flip
  contMDiff_invFun := contMDiff_flip

theorem side_flip {x : Ann} (hx : x ∈ (𝓡∂ 2).boundary Ann) : side (flip x) = !side x := by
  rcases (Set.ext_iff.1 boundary_ann x).1 hx with h | h <;>
    norm_num [side, flip, unitInterval.coe_symm_eq, h]

/-- The annulus labelled bottom `false`, top `true` and the one labelled the other way round are
different representatives of one morphism: turning the annulus over is a biholomorphism which
keeps the branes. -/
theorem exists_ne_mk_eq :
    ∃ (P : Thin emptyObj emptyObj) (S T : Ordinary P),
      S ≠ T ∧ Moduli.mk ⟨P, S⟩ = Moduli.mk ⟨P, T⟩ := by
  refine ⟨_, labelledAnnulus id, labelledAnnulus not, fun h => ?_, congrArg (Sigma.mk _)
    (Quot.sound ⟨flip, ⟨flipDiffeo, rfl, ⟨isHolomorphic_flip, isHolomorphic_flip⟩,
      fun c => isEmptyElim c, fun o => isEmptyElim o⟩, fun x hy => ?_⟩)⟩
  · injection h with _ hl
    have := congrFun hl (endPoint false)
    exact Bool.not_ne_self _ this.symm
  · show (!side (flip x.1)) = side x.1
    rw [side_flip x.2.1, Bool.not_not]

end DBraneSurface

end
