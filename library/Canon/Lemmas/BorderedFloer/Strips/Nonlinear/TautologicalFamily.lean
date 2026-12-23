/-
Continuity of tautological maps from families that are continuous fibre by fibre.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.PerturbedMap

/-!
# Tautological maps of families continuous fibre by fibre

The tautological map does not see the order of a fibre.  Hence it is continuous in a parameter as
soon as near each fibre some family of maps with these tautological maps is continuous, though no
such family need be continuous everywhere, as where two roots of a quadratic are exchanged.  And
it is the same for two pairs whose fibres are matched over all but finitely many points.

## Main results

* `BorderedFloer.Strips.IsTautological.of_bijOn`: matched fibres give the same tautological map.
* `BorderedFloer.Strips.DeformationData.continuousWithinAt_tautological`: the continuity.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer FloerAnalysis StripCover

noncomputable section

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- **Matched fibres give the same tautological map**: it is enough to match those over the points
off a finite set. -/
theorem IsTautological.of_bijOn {X X' : Type} {Pm Pp : Set X} {Pm' Pp' : Set X'}
    {u : X → H.Surface} {v : X → ℂ} {u' : X' → H.Surface} {v' : X' → ℂ}
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)} {φ : X → X'}
    {B₀ : Set ℂ} (hB₀ : B₀.Finite)
    (hφ : ∀ c : ℂ, c.re ∈ Ioo (0 : ℝ) 1 → c ∉ B₀ →
      BijOn φ {q | q ∉ Pm ∪ Pp ∧ v q = c} {q | q ∉ Pm' ∪ Pp' ∧ v' q = c} ∧
        ∀ q, q ∉ Pm ∪ Pp → v q = c → u' (φ q) = u q)
    (hw : IsTautological H Pm' Pp' u' v' w) : IsTautological H Pm Pp u v w := by
  classical
  obtain ⟨B, hB, hBw⟩ := hw
  refine ⟨B ∪ (fun c : ℂ => (c.re, c.im)) '' B₀, hB.union (hB₀.image _), fun p hp hp1 => ?_⟩
  obtain ⟨s', hs', hsw'⟩ := hBw p (fun h => hp (.inl h)) hp1
  obtain ⟨hbij, hu⟩ := hφ (p.1 + p.2 * Complex.I) (by simpa using hp1)
    fun h => hp (.inr ⟨_, h, by simp⟩)
  have hfin : {q | q ∉ Pm ∪ Pp ∧ v q = p.1 + p.2 * Complex.I}.Finite :=
    .of_finite_image (by rw [hbij.image_eq]; exact s'.finite_toSet.subset fun q hq => (hs' q).2 hq)
      hbij.injOn
  have hinj : InjOn φ (hfin.toFinset : Set X) := by simpa using hbij.injOn
  have hss : hfin.toFinset.image φ = s' := Finset.ext fun q => by
    rw [hs' q, ← Finset.mem_coe, Finset.coe_image, Set.Finite.coe_toFinset, hbij.image_eq]
    rfl
  refine ⟨hfin.toFinset, fun q => hfin.mem_toFinset, ?_⟩
  rw [hsw', ← hss, Finset.image_val_of_injOn hinj, Multiset.map_map]
  refine Multiset.map_congr rfl fun q hq => ?_
  obtain ⟨h1, h2⟩ := hfin.mem_toFinset.1 hq
  exact hu q h1 h2

namespace DeformationData

variable {X : Type} [TopologicalSpace X] [cs : ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] [CompactSpace X] {v : X → ℂ} {ι κ : Type} [Fintype ι] [Fintype κ]
  (D : DeformationData v ι κ) {Pm Pp : Set X}

omit [BorderedRiemannSurface X] [CompactSpace X] [Fintype ι] in
/-- Over a dense set of points the tautological map is given by the tuple of the completed fibre. -/
private theorem dense_eq_map {b : D.Parameter}
    (hb : let w := D.deform b
      ∃ C : ChartedSpace (EuclideanHalfSpace 2) X,
        BorderedRiemannSurface.IsAdapted C (cy := cs) w ∧ @IsStripMap X _ C w Pm Pp)
    {U : X → H.Surface} {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw : IsTautological H Pm Pp U (D.deform b) w)
    {G : C(closedBall (0 : ℂ) 1, SymmetricProductSpace X H.genus)}
    (hG : ∀ z r, r ∈ SymmetricProductSpace.points (G z) ↔
      completion (D.deform b) Pm Pp r = (z : ℂ))
    (hd : Dense {z | (SymmetricProductSpace.points (G z)).Nodup}) :
    Dense {z : closedBall (0 : ℂ) 1 | ∀ ζ : closedBall (0 : ℂ) 1,
      (ζ : ℂ) = Complex.I * z → w z = SymmetricProductSpace.map U (G ζ)} := by
  have hfib : ∀ {c : ℂ}, c.re ∈ Icc (0 : ℝ) 1 → ∀ q,
      completion (D.deform b) Pm Pp q = toDisc c ↔ q ∉ Pm ∪ Pp ∧ D.deform b q = c := by
    intro c hc q
    obtain ⟨C, -, hvC⟩ := hb
    simpa using Set.ext_iff.1 (hvC.completion_fibre hc) q
  obtain ⟨B, hB, hBw⟩ := hw
  set g : ℝ × ℝ → ℂ := fun p => stripMap (p.1 + p.2 * Complex.I)
  refine dense_iff_inter_open.2 fun O hO hne => ?_
  obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.1 hO
  obtain ⟨z₀, hz₀⟩ := hne
  have hd₁ : Dense ((g '' B)ᶜ : Set ℂ) := (hB.image g).countable.dense_compl ℂ
  have hO1 : (O' ∩ ball (0 : ℂ) 1).Nonempty :=
    mem_closure_iff.1 ((closure_ball (0 : ℂ) one_ne_zero).symm.subset z₀.2) O' hO' hz₀
  obtain ⟨z₁, hz₁B, hz₁⟩ := hd₁.exists_mem_open (hO'.inter isOpen_ball) hO1
  have hopen : IsOpen {ζ : closedBall (0 : ℂ) 1 |
      -Complex.I * ζ ∈ (O' ∩ ball (0 : ℂ) 1) \ g '' B} :=
    ((hO'.inter isOpen_ball).sdiff (hB.image g).isClosed).preimage (by fun_prop)
  obtain ⟨ζ, hnd, hζO, hζB⟩ := hd.exists_mem_open hopen
    ⟨⟨Complex.I * z₁, by simpa using (mem_ball_zero_iff.1 hz₁.2).le⟩, by
      show -Complex.I * (Complex.I * z₁) ∈ (O' ∩ ball (0 : ℂ) 1) \ g '' B
      rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
      exact ⟨hz₁, hz₁B⟩⟩
  refine ⟨⟨-Complex.I * ζ, ball_subset_closedBall hζO.2⟩, hζO.1, fun ζ' hζ' => ?_⟩
  have hζe : ζ' = ζ := Subtype.ext (by
    rw [hζ', ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul])
  subst hζe
  have hlt : ‖-Complex.I * (ζ' : ℂ)‖ < 1 := mem_ball_zero_iff.1 hζO.2
  set c := stripInv (-Complex.I * (ζ' : ℂ)) with hc
  have hre : c.re ∈ Ioo (0 : ℝ) 1 := ⟨re_stripInv_pos hlt, re_stripInv_lt_one hlt⟩
  have hgc : g (c.re, c.im) = -Complex.I * ζ' := by
    simp only [g, Complex.re_add_im]
    exact stripMap_stripInv hlt
  have hto : toDisc c = ζ' := by
    have h : toDisc c = Complex.I * stripMap c := by
      rw [stripMap, toDisc, show (Real.pi : ℂ) * Complex.I = Complex.I * Real.pi from mul_comm _ _,
        mul_div_assoc', ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
    rw [h, show stripMap c = _ from stripMap_stripInv hlt, ← mul_assoc, mul_neg, Complex.I_mul_I,
      neg_neg, one_mul]
  obtain ⟨s, hs, hsw⟩ := hBw (c.re, c.im) (fun h => hζB ⟨_, h, hgc⟩) hre
  have hpts : SymmetricProductSpace.points (G ζ') = s.val := by
    refine hnd.ext s.nodup |>.2 fun q => ?_
    rw [hG, ← hto, hfib (Ioo_subset_Icc_self hre), Finset.mem_val, hs q]
    simp [Complex.re_add_im]
  refine SymmetricProductSpace.ext ?_
  rw [SymmetricProductSpace.points_map, hpts, ← hsw, stripForm, diskExtension,
    dif_pos (show stripMap ((c.re : ℂ) + c.im * Complex.I) ∈ closedBall (0 : ℂ) 1 by
      rw [show stripMap ((c.re : ℂ) + c.im * Complex.I) = _ from hgc]
      exact ball_subset_closedBall hζO.2)]
  exact congrArg (fun z => SymmetricProductSpace.points (w z)) (Subtype.ext hgc.symm)

/-- **Tautological maps are continuous** where near every fibre of the limit some family with these
tautological maps is continuous. -/
theorem continuousWithinAt_tautological {α : Type*} [TopologicalSpace α] {S : Set α} {a₁ : α}
    (ha₁ : a₁ ∈ S) (hv : IsStripMap v Pm Pp) (hPm : Pm.ncard = H.genus) {β : α → D.Parameter}
    (hβ : ContinuousWithinAt β S a₁)
    (hadapt : ∀ᶠ a in 𝓝[S] a₁, let w := D.deform (β a)
      ∃ C : ChartedSpace (EuclideanHalfSpace 2) X,
        BorderedRiemannSurface.IsAdapted C (cy := cs) w ∧ @IsStripMap X _ C w Pm Pp)
    {w : α → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (h : ∀ ζ : closedBall (0 : ℂ) 1, ∃ U : α → X → H.Surface,
      (∀ᶠ a in 𝓝[S] a₁, IsTautological H Pm Pp (U a) (D.deform (β a)) (w a)) ∧
        ∀ r, completion (D.deform (β a₁)) Pm Pp r = (ζ : ℂ) →
          Tendsto (fun q : α × X => U q.1 q.2) (𝓝[S] a₁ ×ˢ 𝓝 r) (𝓝 (U a₁ r))) :
    ContinuousWithinAt w S a₁ := by
  have := mem_closure_iff_nhdsWithin_neBot.1 (subset_closure ha₁)
  have : CompactSpace (SymmetricProductSpace H.Surface H.genus) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨hle₁, hcont, G₀, -, -, -⟩ :=
    D.exists_deformTuple (H := H) hPm (hadapt.self_of_nhdsWithin ha₁)
  have : Nonempty C(closedBall (0 : ℂ) 1, SymmetricProductSpace X H.genus) := ⟨G₀⟩
  obtain ⟨G, hG⟩ := Filter.Eventually.choice (r := fun a
      (G : C(closedBall (0 : ℂ) 1, SymmetricProductSpace X H.genus)) =>
      ((∀ z r, r ∈ SymmetricProductSpace.points (G z) ↔
        completion (D.deform (β a)) Pm Pp r = (z : ℂ)) ∧
      Dense {z | (SymmetricProductSpace.points (G z)).Nodup}) ∧
      let w := D.deform (β a)
      ∃ C : ChartedSpace (EuclideanHalfSpace 2) X,
        BorderedRiemannSurface.IsAdapted C (cy := cs) w ∧ @IsStripMap X _ C w Pm Pp) <| by
    filter_upwards [hadapt] with a ha
    obtain ⟨-, -, G, h1, h2, -⟩ := D.exists_deformTuple (H := H) hPm ha
    exact ⟨G, ⟨h1, h2⟩, ha⟩
  obtain ⟨⟨hG₁, hdense⟩, hb₁⟩ := hG.self_of_nhdsWithin ha₁
  have hle : ∀ᶠ a in 𝓝[S] a₁, ∀ r, ‖completion (D.deform (β a)) Pm Pp r‖ ≤ 1 :=
    hadapt.mono fun a ha => (D.exists_deformTuple (H := H) hPm ha).1
  have hstrip : ∀ q ∉ Pm ∪ Pp, (D.deform (β a₁) q).re ∈ Icc (0 : ℝ) 1 := fun q hq => by
    obtain ⟨C, -, hvC⟩ := hb₁
    exact @StripCover.IsStripMap.strip X _ C _ _ _ hvC q hq
  have hunif : TendstoUniformly (fun a => completion (D.deform (β a)) Pm Pp)
      (completion (D.deform (β a₁)) Pm Pp) (𝓝[S] a₁) :=
    tendstoLocallyUniformly_iff_tendstoUniformly_of_compactSpace.1
      (tendstoLocallyUniformly_iff_forall_tendsto.2 fun r =>
        (((hcont.tendsto r).comp tendsto_snd).prodMk_nhds
          ((D.tendsto_completion_deform_at hv hstrip r).comp
            ((hβ.tendsto.comp tendsto_fst).prodMk_nhds tendsto_snd))).mono_right
          (nhds_le_uniformity _))
  have htup := DiscBranchedCover.tendsto_fibreTuples hcont hG₁ (hG.mono fun a ha => ha.1.1) hle
    hunif hdense
  let rot : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) :=
    ⟨fun z => ⟨Complex.I * z, mem_closedBall_zero_iff.2 (by
      rw [norm_mul, Complex.norm_I, one_mul]; exact mem_closedBall_zero_iff.1 z.2)⟩, by fun_prop⟩
  have hjoint : ∀ z, Tendsto (fun a : α × closedBall (0 : ℂ) 1 => w a.1 a.2)
      (𝓝[S] a₁ ×ˢ 𝓝 z) (𝓝 (w a₁ z)) := fun z => by
    obtain ⟨U, hU, hUt⟩ := h (rot z)
    have hm := (SymmetricProductSpace.tendsto_map (g := U a₁) (M := G a₁ (rot z))
      fun r hr => hUt r ((hG₁ _ r).1 hr)).comp (tendsto_fst.prodMk ((htup (rot z)).comp
        (tendsto_fst.prodMk ((rot.continuous.tendsto z).comp tendsto_snd))))
    set m := SymmetricProductSpace.map (U a₁) (G a₁ (rot z))
    -- a closed set about the value holds the map wherever the dense values lie in it
    have key : ∀ K ∈ 𝓝 m, IsClosed K → ∃ O ∈ 𝓝 z,
        ∀ᶠ a in 𝓝[S] a₁, ∀ y ∈ O, w a y ∈ K := fun K hK hKc => by
      obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 (hm.eventually hK)
      refine ⟨interior {y | pb y}, interior_mem_nhds.2 hpb, ?_⟩
      filter_upwards [hpa, hU, hG] with a ha hUa hGa y hy
      have hsub : interior {y | pb y} ∩ {y : closedBall (0 : ℂ) 1 | ∀ ζ : closedBall (0 : ℂ) 1,
          (ζ : ℂ) = Complex.I * y → w a y = SymmetricProductSpace.map (U a) (G a ζ)} ⊆
          w a ⁻¹' K := fun x hx => by
        rw [mem_preimage, hx.2 (rot x) rfl]
        exact hab ha (interior_subset hx.1)
      exact (hKc.preimage (w a).continuous).closure_subset_iff.2 hsub
        ((D.dense_eq_map hGa.2 hUa hGa.1.1 hGa.1.2).open_subset_closure_inter isOpen_interior hy)
    have hval : w a₁ z = m := by_contra fun hne => by
      obtain ⟨K, ⟨hK, hKc⟩, hKsub⟩ := (closed_nhds_basis m).mem_iff.1
        (isOpen_compl_singleton.mem_nhds (Ne.symm hne))
      obtain ⟨O, hO, hev⟩ := key K hK hKc
      exact hKsub (hev.self_of_nhdsWithin ha₁ z (mem_of_mem_nhds hO)) rfl
    rw [hval]
    refine (closed_nhds_basis m).tendsto_right_iff.2 fun K hK => ?_
    obtain ⟨O, hO, hev⟩ := key K hK.1 hK.2
    exact eventually_prod_iff.2 ⟨_, hev, (· ∈ O), hO, fun ha _ hy => ha _ hy⟩
  refine ContinuousMap.tendsto_nhds_compactOpen.2 fun K hK O hO hKO => ?_
  refine hK.induction_on (p := fun s => ∀ᶠ a in 𝓝[S] a₁, MapsTo (w a) s O)
    (.of_forall fun n r hr => hr.elim) (fun s t hst h => h.mono fun n hn => hn.mono_left hst)
    (fun s t hs ht => (hs.and ht).mono fun n hn r hr => hr.elim (fun h => hn.1 h) fun h => hn.2 h)
    fun z hz => ?_
  obtain ⟨pa, hpa, pb, hpb, hab⟩ :=
    eventually_prod_iff.1 ((hjoint z).eventually (hO.mem_nhds (hKO hz)))
  exact ⟨{a | pb a}, mem_nhdsWithin_of_mem_nhds hpb, hpa.mono fun n hn a ha => hab hn ha⟩

end DeformationData

end BorderedFloer.Strips
