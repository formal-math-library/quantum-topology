/-
The figures of a drawn layout and of its splice over a part which both share.
-/
import Canon.DefectTQFT.Proofs.FRS.Existence.SplicedNetwork
import Canon.DefectTQFT.Proofs.FRS.Factorisation.IntervalSquash.Shown
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Splice.Curve

/-!
# Figures of spliced layouts

Networks whose ribbons and coupons over a part of the patch are images of one another have, over
the part, figures which are images of one another.  A layout drawn by a family and its splice
drawn by the same family at the old places are such networks over every part which the dropped and
the new pieces avoid and in which the new segments are parts of removed ones.

## Main results

* `DefectTQFT.FRS.SheetPatch.figureOver_image`: corresponding networks have corresponding figures.
* `DefectTQFT.FRS.Layout.Splice.figureOver_splicedNetwork`: a layout and its splice.
-/

open CategoryTheory MonoidalCategory MonObj Set Filter RibbonGraphB
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X Y : WorldSheet k A}

namespace SheetPatch

variable (P : SheetPatch X Y)

/-- The point `s'` of the ribbon `r'` is the image of the point `s` of the ribbon `r`, with the
direction, the framing up to the velocity and the colour. -/
def IsImagePoint (N : Network X) (N' : Network Y) (r : Fin N.graph.ribbons) (s : ℝ)
    (r' : Fin N'.graph.ribbons) (s' : ℝ) : Prop :=
  N'.strand r' s' = (P.toPart (N.strand r s).1, (N.strand r s).2) ∧
    (∃ t > (0 : ℝ), curveVelocity (N'.strand r') s' = t •
      (P.deriv (N.strand r s).1 (curveVelocity (N.strand r) s).1,
        (curveVelocity (N.strand r) s).2)) ∧
    N'.framing r' s' = (P.deriv (N.strand r s).1 (N.framing r s).1, (N.framing r s).2) ∧
    N'.colouring.ribbon r' = N.colouring.ribbon r

variable {P} {D : Double X} {D' : Double Y}

/-- **Networks whose ribbons and coupons over `Ω` are images of one another have figures over it
which are images of one another.** -/
theorem figureOver_image (hP : P.Matches D D') {N : Network X} {N' : Network Y}
    {Ω : Set X.carrier} (hΩ : Ω ⊆ P.toPart.source)
    (hto : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).1 ∈ Ω →
      ∃ r', ∃ s' ∈ Icc (0 : ℝ) 1, P.IsImagePoint N N' r s r' s')
    (hfrom : ∀ r', ∀ s' ∈ Icc (0 : ℝ) 1, (N'.strand r' s').1 ∈ P.toPart '' Ω →
      ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, (N.strand r s).1 ∈ Ω ∧ P.IsImagePoint N N' r s r' s')
    (hto' : ∀ d, (∀ q ∈ unitSquare, N.plaque d q ∈ Ω) → ∃ d',
      (∀ q ∈ unitSquare, N'.plaque d' q = P.toPart (N.plaque d q)) ∧
        Arrow.mk (N'.colouring.coupon d') = Arrow.mk (N.colouring.coupon d))
    (hfrom' : ∀ d', (∀ q ∈ unitSquare, N'.plaque d' q ∈ P.toPart '' Ω) → ∃ d,
      (∀ q ∈ unitSquare, N.plaque d q ∈ Ω ∧ N'.plaque d' q = P.toPart (N.plaque d q)) ∧
        Arrow.mk (N'.colouring.coupon d') = Arrow.mk (N.colouring.coupon d)) :
    figureOver (P.toPart '' Ω) (N'.strandFigure D'.height, N'.couponFigure) =
      pushRead (fun p : X.carrier × ℝ => (P.toPart p.1, p.2))
        (figureOver Ω (N.strandFigure D.height, N.couponFigure)) := by
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun x => ⟨?_, ?_⟩)
  · rintro ⟨⟨r', s', hs', hlt, a, ha, b, hb, c, rfl⟩, hm⟩
    obtain ⟨r, s, hs, hrm, he, ⟨t, ht, hv⟩, hν, hcol⟩ := hfrom r' s' hs' hm
    have hh := hP.height _ (hΩ hrm)
    refine ⟨⟨N.strand r s, (a * t) • curveVelocity (N.strand r) s,
      b • N.framing r s + (c * t) • curveVelocity (N.strand r) s, N.colouring.ribbon r⟩,
      ⟨⟨r, s, hs, ?_, a * t, mul_pos ha ht, b, hb, c * t, rfl⟩, hrm⟩, ?_⟩
    · rw [he] at hlt
      exact hh ▸ hlt
    · simp only
      erw [(P.hasMFDerivAt_prod (hΩ hrm)).mfderiv]
      set Λ := (P.deriv (N.strand r s).1).prodMap (ContinuousLinearMap.id ℝ ℝ)
      have hv' : curveVelocity (N'.strand r') s' = t • Λ (curveVelocity (N.strand r) s) := hv
      have hν' : N'.framing r' s' = Λ (N.framing r s) := hν
      rw [hv', hν', hcol, he]
      refine congrArg (Sigma.mk _) (Prod.ext ?_ (Prod.ext ?_ rfl))
      · exact (map_smul Λ _ _).trans (mul_smul _ _ _)
      · exact (map_add Λ _ _).trans (congrArg₂ (· + ·) (map_smul Λ _ _)
          ((map_smul Λ _ _).trans (mul_smul _ _ _)))
  · rintro ⟨_, ⟨⟨r, s, hs, hlt, a, ha, b, hb, c, rfl⟩, hm⟩, rfl⟩
    obtain ⟨r', s', hs', he, ⟨t, ht, hv⟩, hν, hcol⟩ := hto r s hs hm
    have hh := hP.height _ (hΩ hm)
    refine ⟨⟨r', s', hs', ?_, a / t, div_pos ha ht, b, hb, c / t, ?_⟩,
      mem_image_of_mem _ hm⟩
    · rw [he]
      exact hh.symm ▸ hlt
    · simp only
      erw [(P.hasMFDerivAt_prod (hΩ hm)).mfderiv]
      set Λ := (P.deriv (N.strand r s).1).prodMap (ContinuousLinearMap.id ℝ ℝ)
      have hv' : curveVelocity (N'.strand r') s' = t • Λ (curveVelocity (N.strand r) s) := hv
      have hν' : N'.framing r' s' = Λ (N.framing r s) := hν
      rw [hv', hν', hcol, he]
      have hdiv : ∀ a' : ℝ, Λ (a' • curveVelocity (N.strand r) s) =
          (a' / t) • t • Λ (curveVelocity (N.strand r) s) := fun a' => by
        rw [map_smul, smul_smul, div_mul_cancel₀ _ ht.ne']
      refine congrArg (Sigma.mk _) (Prod.ext ?_ (Prod.ext ?_ rfl))
      · exact hdiv a
      · exact (map_add Λ _ _).trans (congrArg₂ (· + ·) (map_smul Λ _ _) (hdiv c))
  · rintro ⟨⟨d', harr, ρ, hρ, hend⟩, hm⟩
    obtain ⟨d, hd, he⟩ := hfrom' d' fun q hq => by
      have h1 := hm (ρ.symm ⟨q, hq⟩)
      rw [hρ, Homeomorph.apply_symm_apply] at h1
      exact h1
    refine ⟨(fun q => (N.plaque d (ρ q : ℝ × ℝ), (0 : ℝ)), x.2),
      ⟨⟨d, harr.trans he, ρ, fun _ => rfl, hend⟩, fun q => (hd _ (ρ q).2).1⟩, Prod.ext ?_ rfl⟩
    exact funext fun q => ((hρ q).trans (congrArg (·, (0 : ℝ)) (hd _ (ρ q).2).2)).symm
  · rintro ⟨x, ⟨⟨d, harr, ρ, hρ, hend⟩, hm⟩, rfl⟩
    have hd : ∀ q ∈ unitSquare, N.plaque d q ∈ Ω := fun q hq => by
      have h1 := hm (ρ.symm ⟨q, hq⟩)
      rw [hρ, Homeomorph.apply_symm_apply] at h1
      exact h1
    obtain ⟨d', hd', he⟩ := hto' d hd
    refine ⟨⟨d', harr.trans he.symm, ρ, fun q => ?_, hend⟩, fun q => mem_image_of_mem _ (hm q)⟩
    show (P.toPart (x.1 q).1, (x.1 q).2) = _
    rw [hρ]
    exact (congrArg (·, (0 : ℝ)) (hd' _ (ρ q).2)).symm

end SheetPatch

namespace Layout.Splice

variable {c : BoundaryCollar X.carrier} {L : Layout c} {P : SheetPatch X Y}
  {c' : BoundaryCollar Y.carrier} (S : Splice L P c') {D : Double X} {D' : Double Y}
  {Φ : X.Bulk → ℝ × ℝ → X.carrier} {O : X.Bulk → Set (ℝ × ℝ)}
  {f : ∀ i, (L.piece i).part.Inner → ℝ → X.carrier × ℝ}
  {ν : ∀ i, (L.piece i).part.Inner → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}

/-- The colour at the start of a segment of the spliced layout. -/
theorem layout_col (τ : S.NewSeg) :
    (S.layout.piece (S.layout.ray (.inr τ, false)).1).col (S.layout.ray (.inr τ, false)).2 =
      Sum.elim (fun z => (L.piece z.1).col z.2) (fun z => (S.piece z.1).col z.2)
        (S.slot (τ, false)) := by
  show (S.layout.piece (S.allRay (.inr τ, false)).1).col (S.allRay (.inr τ, false)).2 = _
  rw [show S.slot (τ, false) = S.unplace (S.allRay (.inr τ, false)) from
    (S.unplace_allRay (.inr τ, false)).symm]
  generalize S.allRay (.inr τ, false) = w
  rcases w with ⟨i | n, j⟩ <;> rfl

include S in
/-- The drawn ribbons of a kept piece lie over the part. -/
theorem fst_drawn_mem (hO : ∀ p, MapsTo (Φ p) (O p) P.toPart.source) {i : L.Site}
    (hi : i ∉ S.dropped) (h : (L.piece i).part.IsDrawn D Φ O (f i) (ν i))
    (ρ : (L.piece i).part.Inner) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (f i ρ s).1 ∈ P.toPart.source := by
  by_cases hv : ∀ p above, ¬ (L.piece i).part.IsVertical p above ρ
  · rw [h.planar ρ hv]
    exact (L.piece i).image_subset_source P S.follows (S.region_subset i hi)
      ((L.piece i).part.core_mem_image ρ hs)
  · simp only [not_forall, not_not] at hv
    obtain ⟨p, above, hp⟩ := hv
    obtain ⟨q, hq, e⟩ := (h.column p above ρ hp).2.2.1 s hs
    exact e ▸ hO p hq

variable (hP : P.Matches D D')
  (hΦd : ∀ p p', p ≠ p' → Disjoint (Φ p '' O p) (Φ p' '' O p'))
  (hΦ : ∀ p, IsFieldChart p (Φ p) (O p)) (hO : ∀ p, MapsTo (Φ p) (O p) P.toPart.source)
  (h : ∀ i, (L.piece i).part.IsDrawn D Φ O (f i) (ν i)) (T : S.NewDrawing D')

/-- **A drawn layout and its splice over a shared part.**  Where the dropped and the new pieces
stay off and the new segments are increasing affine restrictions of removed ones which together
cover them, the figure of the spliced network is the image of that of the old one. -/
theorem figureOver_splicedNetwork {Ω : Set X.carrier} (hΩ : Ω ⊆ P.toPart.source)
    (hdrop : ∀ i ∈ S.dropped, ∀ ρ, ∀ s ∈ Icc (0 : ℝ) 1, (f i ρ s).1 ∉ Ω)
    (hdrop' : ∀ i ∈ S.dropped, ∀ d, ∃ q ∈ unitSquare, (L.piece i).part.plaque d q ∉ Ω)
    (hnew : ∀ n ρ, ∀ s ∈ Icc (0 : ℝ) 1, (T.curve n ρ s).1 ∉ P.toPart '' Ω)
    (hnew' : ∀ n d, ∃ q ∈ unitSquare, (S.piece n).part.plaque d q ∉ P.toPart '' Ω)
    (hseg : ∀ τ, (∀ s ∈ Icc (0 : ℝ) 1, c'.push (S.curve τ s) ∉ P.toPart '' Ω) ∨
      ∃ σ ∈ S.removed, ∃ m > (0 : ℝ), ∃ n : ℝ,
        (∀ s ∈ Icc (0 : ℝ) 1, m * s + n ∈ Icc (0 : ℝ) 1 ∧
          L.curve σ (m * s + n) ∈ P.toPart.source ∧
          P.toPart (L.curve σ (m * s + n)) = S.curve τ s) ∧
        Sum.elim (fun z => (L.piece z.1).col z.2) (fun z => (S.piece z.1).col z.2)
            (S.slot (τ, false)) =
          (L.piece (L.ray (σ, false)).1).col (L.ray (σ, false)).2)
    (hcover : ∀ σ ∈ S.removed, ∀ s ∈ Icc (0 : ℝ) 1, c.push (L.curve σ s) ∈ Ω →
      ∃ τ, ∃ s' ∈ Icc (0 : ℝ) 1, S.curve τ s' = P.toPart (L.curve σ s)) :
    figureOver (P.toPart '' Ω)
        ((S.splicedNetwork hP hΦd hΦ hO (fun i _ => h i) T).strandFigure D'.height,
          (S.splicedNetwork hP hΦd hΦ hO (fun i _ => h i) T).couponFigure) =
      pushRead (fun p : X.carrier × ℝ => (P.toPart p.1, p.2))
        (figureOver Ω ((L.drawnNetwork hΦd h).strandFigure D.height,
          (L.drawnNetwork hΦd h).couponFigure)) := by
  set N := L.drawnNetwork hΦd h
  set N' := S.splicedNetwork hP hΦd hΦ hO (fun i _ => h i) T
  have hsrc : ∀ {x : X.carrier}, c.push x ∈ P.toPart.source → x ∈ P.toPart.source := fun hx =>
    (S.follows.push_mem_iff _).1 hx
  have hinner : ∀ (i : {i // i ∉ S.dropped}) ρ, ∀ s ∈ Icc (0 : ℝ) 1,
      P.IsImagePoint N N' (L.ribbon (.inl ⟨i.1, ρ⟩)) s
        (S.layout.ribbon (.inl ⟨.inl i, ρ⟩)) s := by
    intro i ρ s hs
    have e : N.strand (L.ribbon (.inl ⟨i.1, ρ⟩)) = f i.1 ρ := L.drawnNetwork_strand_inl _ _ _ _
    have e' : N'.strand (S.layout.ribbon (.inl ⟨.inl i, ρ⟩)) =
        fun u => (P.toPart (f i.1 ρ u).1, (f i.1 ρ u).2) := S.splicedNetwork_strand_old ..
    refine ⟨by rw [e, e'], ⟨1, one_pos, ?_⟩, ?_, ?_⟩
    · rw [e, e', one_smul]
      exact P.curveVelocity_comp (e ▸ N.strand_contMDiffOn _) hs
        (S.fst_drawn_mem hO i.2 (h i.1) ρ hs)
    · rw [e, show N.framing (L.ribbon (.inl ⟨i.1, ρ⟩)) = ν i.1 ρ from
        L.drawnNetwork_framing_inl _ _ _ _]
      exact congrFun (S.splicedNetwork_framing_old hP hΦd hΦ hO (fun i _ => h i) T i ρ) s
    · exact (S.layout.gluing.network_colour _).trans
        ((L.gluing.network_colour (.inl ⟨i.1, ρ⟩)).trans rfl).symm
  have hkept : ∀ σ : {σ // σ ∉ S.removed}, ∀ s ∈ Icc (0 : ℝ) 1,
      P.IsImagePoint N N' (L.ribbon (.inr σ.1)) s (S.layout.ribbon (.inr (.inl σ))) s := by
    intro σ s hs
    have e : N.strand (L.ribbon (.inr σ.1)) = fun u => (c.push (L.curve σ.1 u), (0 : ℝ)) :=
      L.drawnNetwork_strand_inr _ _ _
    have e' : EqOn (N'.strand (S.layout.ribbon (.inr (.inl σ))))
        (fun u => (P.toPart (c.push (L.curve σ.1 u)), (0 : ℝ))) (Icc 0 1) :=
      Layout.Splice.drawnNetwork_strand_kept L S _ _ σ
    refine ⟨by rw [e, e' hs], ⟨1, one_pos, ?_⟩, ?_, ?_⟩
    · rw [e, one_smul]
      refine Eq.trans ?_ (P.curveVelocity_comp (e ▸ N.strand_contMDiffOn _) hs
        ((S.follows.push_mem_iff _).2 (S.kept_subset σ.1 σ.2 s hs)))
      unfold curveVelocity
      erw [mfderivWithin_congr e' (e' hs)]
      rfl
    · rw [show N.framing (L.ribbon (.inr σ.1)) = fun _ => (0, 1) from
        L.drawnNetwork_framing_inr _ _ _,
        show N'.framing (S.layout.ribbon (.inr (.inl σ))) = fun _ => (0, 1) from
        S.layout.drawnNetwork_framing_inr _ _ _, map_zero]
    · exact (S.layout.gluing.network_colour _).trans
        ((L.gluing.network_colour (.inr σ.1)).trans rfl).symm
  have hmoved : ∀ τ σ, ∀ m > (0 : ℝ), ∀ n : ℝ,
      (∀ s ∈ Icc (0 : ℝ) 1, m * s + n ∈ Icc (0 : ℝ) 1 ∧
        L.curve σ (m * s + n) ∈ P.toPart.source ∧
        P.toPart (L.curve σ (m * s + n)) = S.curve τ s) →
      Sum.elim (fun z => (L.piece z.1).col z.2) (fun z => (S.piece z.1).col z.2)
          (S.slot (τ, false)) = (L.piece (L.ray (σ, false)).1).col (L.ray (σ, false)).2 →
      ∀ s ∈ Icc (0 : ℝ) 1, P.IsImagePoint N N' (L.ribbon (.inr σ)) (m * s + n)
        (S.layout.ribbon (.inr (.inr τ))) s := by
    intro τ σ m hm n hcurve hcol s hs
    have e : N.strand (L.ribbon (.inr σ)) = fun u => (c.push (L.curve σ u), (0 : ℝ)) :=
      L.drawnNetwork_strand_inr _ _ _
    have e' : N'.strand (S.layout.ribbon (.inr (.inr τ))) =
        fun u => (c'.push (S.curve τ u), (0 : ℝ)) := S.layout.drawnNetwork_strand_inr _ _ _
    have heq : EqOn (fun u => (c'.push (S.curve τ u), (0 : ℝ)))
        (fun u => (P.toPart (c.push (L.curve σ (m * u + n))), (0 : ℝ))) (Icc 0 1) := fun u hu =>
      congrArg (·, (0 : ℝ)) ((congrArg c'.push (hcurve u hu).2.2).symm.trans
        (S.follows.push_eq _ (hcurve u hu).2.1))
    refine ⟨by rw [e, e']; exact heq hs, ⟨m, hm, ?_⟩, ?_, ?_⟩
    · have hmaps : MapsTo (fun u : ℝ => m * u + n) (Icc 0 1) (Icc 0 1) := fun u hu =>
        (hcurve u hu).1
      have hsm : ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
          (fun u => (c.push (L.curve σ u), (0 : ℝ))) (Icc 0 1) := e ▸ N.strand_contMDiffOn _
      have hd : HasDerivWithinAt (fun u : ℝ => m * u + n) m (Icc 0 1) s := by
        simpa using ((hasDerivAt_id s).const_mul m).add_const n |>.hasDerivWithinAt
      have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) s := uniqueDiffOn_Icc zero_lt_one s hs
      rw [e, e']
      have haff : ContDiff ℝ ∞ fun u : ℝ => m * u + n :=
        (contDiff_const.mul contDiff_id).add contDiff_const
      have key : curveVelocity
          ((fun u => (c.push (L.curve σ u), (0 : ℝ))) ∘ fun u : ℝ => m * u + n) s =
          m • curveVelocity (fun u => (c.push (L.curve σ u), (0 : ℝ))) (m * s + n) := by
        refine (mfderivWithin_comp_time (r := fun u : ℝ => m * u + n)
          ((hsm _ (hmaps hs)).mdifferentiableWithinAt (by simp)) hd.differentiableWithinAt hu
          hmaps).trans ?_
        rw [hd.derivWithin hu]
        rfl
      refine Eq.trans ?_ ((P.curveVelocity_comp (hsm.comp
        haff.contMDiff.contMDiffOn hmaps) hs
          ((S.follows.push_mem_iff _).2 (hcurve s hs).2.1)).trans ?_)
      · unfold curveVelocity
        erw [mfderivWithin_congr heq (heq hs)]
        rfl
      · rw [key, Prod.smul_fst, Prod.smul_snd, map_smul, Prod.smul_mk]
        rfl
    · rw [show N.framing (L.ribbon (.inr σ)) = fun _ => (0, 1) from
        L.drawnNetwork_framing_inr _ _ _,
        show N'.framing (S.layout.ribbon (.inr (.inr τ))) = fun _ => (0, 1) from
        S.layout.drawnNetwork_framing_inr _ _ _, map_zero]
    · exact ((S.layout.gluing.network_colour (.inr (.inr τ))).trans
        ((S.layout_col τ).trans hcol)).trans
        ((L.gluing.network_colour (.inr σ)).trans rfl).symm
  have hback : ∀ {y : X.carrier}, y ∈ P.toPart.source → P.toPart y ∈ P.toPart '' Ω → y ∈ Ω :=
    fun {y} hy ⟨x, hx, e⟩ => P.toPart.injOn (hΩ hx) hy e ▸ hx
  refine SheetPatch.figureOver_image hP hΩ ?_ ?_ ?_ ?_
  · intro r s hs hm
    obtain ⟨⟨i, ρ⟩ | σ, rfl⟩ := L.gluing.ribbonEquiv.surjective r
    · by_cases hi : i ∈ S.dropped
      · rw [L.drawnNetwork_strand_inl] at hm
        exact absurd hm (hdrop i hi ρ s hs)
      · exact ⟨_, s, hs, hinner ⟨i, hi⟩ ρ s hs⟩
    · by_cases hσ : σ ∈ S.removed
      · rw [L.drawnNetwork_strand_inr] at hm
        obtain ⟨τ, s', hs', hτ⟩ := hcover σ hσ s hs hm
        rcases hseg τ with hoff | ⟨σ', -, m, hmpos, n, hcurve, hcol⟩
        · refine absurd ⟨_, hm, ?_⟩ (hoff s' hs')
          rw [hτ, S.follows.push_eq _ (hsrc (hΩ hm))]
        · obtain ⟨h1, h2, h3⟩ := hcurve s' hs'
          obtain ⟨rfl, rfl⟩ := L.cuts.injective σ' σ _ h1 s hs
            (P.toPart.injOn h2 (hsrc (hΩ hm)) (h3.trans hτ))
          exact ⟨_, s', hs', hmoved τ σ' m hmpos n hcurve hcol s' hs'⟩
      · exact ⟨_, s, hs, hkept ⟨σ, hσ⟩ s hs⟩
  · intro r s hs hm
    obtain ⟨⟨i | n, ρ⟩ | σ | τ, rfl⟩ := S.layout.gluing.ribbonEquiv.surjective r
    · have hp := hinner i ρ s hs
      rw [hp.1] at hm
      refine ⟨_, s, hs, hback ?_ hm, hp⟩
      erw [L.drawnNetwork_strand_inl]
      exact S.fst_drawn_mem hO i.2 (h i.1) ρ hs
    · have e : N'.strand (S.layout.ribbon (.inl ⟨.inr n, ρ⟩)) s = T.curve n ρ s :=
        congrFun (S.layout.drawnNetwork_strand_inl _ _ (.inr n) ρ) s
      exact absurd (show (T.curve n ρ s).1 ∈ _ from e ▸ hm) (hnew n ρ s hs)
    · have hp := hkept σ s hs
      rw [hp.1] at hm
      refine ⟨_, s, hs, hback ?_ hm, hp⟩
      rw [L.drawnNetwork_strand_inr]
      exact (S.follows.push_mem_iff _).2 (S.kept_subset σ.1 σ.2 s hs)
    · rcases hseg τ with hoff | ⟨σ', -, m, hmpos, n, hcurve, hcol⟩
      · have e : N'.strand (S.layout.ribbon (.inr (.inr τ))) s = (c'.push (S.curve τ s), 0) :=
          congrFun (S.layout.drawnNetwork_strand_inr _ _ (.inr τ)) s
        exact absurd (Eq.mp (congrArg (fun z => z.1 ∈ P.toPart '' Ω) e) hm) (hoff s hs)
      · have hp := hmoved τ σ' m hmpos n hcurve hcol s hs
        rw [hp.1] at hm
        refine ⟨_, _, (hcurve s hs).1, hback ?_ hm, hp⟩
        rw [L.drawnNetwork_strand_inr]
        exact (S.follows.push_mem_iff _).2 (hcurve s hs).2.1
  · intro d hd
    obtain ⟨i, d, rfl⟩ := L.exists_coupon d
    by_cases hi : i ∈ S.dropped
    · obtain ⟨q, hq, hout⟩ := hdrop' i hi d
      exact absurd ((L.plaque_coupon i d) ▸ hd q hq) hout
    · exact ⟨S.layout.coupon (.inl ⟨i, hi⟩) d,
        fun q _ => (congrFun (S.layout.plaque_coupon (.inl ⟨i, hi⟩) d) q).trans
          (congrArg P.toPart (congrFun (L.plaque_coupon i d) q)).symm,
        (S.layout.gluing.network_coupon _ _).trans (L.gluing.network_coupon i d).symm⟩
  · intro d hd
    obtain ⟨i | n, d, rfl⟩ := S.layout.exists_coupon d
    · refine ⟨L.coupon i.1 d, fun q hq => ?_,
        (S.layout.gluing.network_coupon _ _).trans (L.gluing.network_coupon i.1 d).symm⟩
      have e : N'.plaque (S.layout.coupon (.inl i) d) q = P.toPart (N.plaque (L.coupon i.1 d) q) :=
        (congrFun (S.layout.plaque_coupon (.inl i) d) q).trans
          (congrArg P.toPart (congrFun (L.plaque_coupon i.1 d) q)).symm
      refine ⟨hback ?_ (e ▸ hd q hq), e⟩
      rw [show N.plaque (L.coupon i.1 d) = _ from L.plaque_coupon i.1 d]
      exact (L.piece i.1).image_subset_source P S.follows (S.region_subset i.1 i.2)
        ((L.piece i.1).part.plaque_mem_image d hq)
    · obtain ⟨q, hq, hout⟩ := hnew' n d
      exact absurd ((congrFun (S.layout.plaque_coupon (.inr n) d) q) ▸ hd q hq) hout

end Layout.Splice

end DefectTQFT.FRS

end
