/-
Composites of equivalent cobordisms of linked balls are equivalent.
-/
import Canon.Lemmas.AdditionalLemmas.LinkedBalls.Equivalence
import Canon.Lemmas.FloerLinks.Ball.Proofs.CompositeUnique
import Canon.Lemmas.FoamCategories.Ball.Witnesses.FramedComposite
import Canon.Lemmas.FurtherNotions.LinkedBalls.Regions

/-!
# Composites of equivalent cobordisms

An equivalence of cobordisms of linked balls may turn the surface at both its ends.  Up to isotopies
that carry the inner ball along, it is composed of an isotopy at rest near the outer sphere, which
turns the inner end, and one at rest near the inner ball, which turns the outer end.  A composite is
straightened at the middle sphere, so it does not notice a turn there, and it is turned along at the
other two.  Hence composites of equivalent cobordisms are equivalent.  All this holds with and
without framings.

## Main results

* `AdditionalLemmas.LinkedBalls.exists_isComposite_of_outer_eq`: composites exist if the framings of the
  middle link agree.
* `AdditionalLemmas.LinkedBalls.isInterchangeable_of_equivalent`: equivalent cobordisms can be
  interchanged in composites.
* `AdditionalLemmas.LinkedBalls.equivalent_of_isComposite`: composites of equivalent cobordisms are
  equivalent.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold FoamCat FloerLinks.LinkedBall FurtherNotions.LinkedBalls

noncomputable section

namespace AdditionalLemmas.LinkedBalls

variable {X Y Z : BallLink} {framed : Bool}

/-- **Composites exist** if the two framings of the middle link agree. -/
theorem exists_isComposite_of_outer_eq {f : BallCobordism X Y framed} {g : BallCobordism Y Z framed}
    (h : f.outer = g.inner) : ∃ c, BallCobordism.IsComposite c f g := by
  cases framed
  · exact exists_isComposite f g
  · exact BallCobordism.exists_isComposite_framed f g h

/-- An isotopy carried along by a diffeomorphism fixes the image of what it fixed. -/
theorem isIsotopyFixing_conj {S : Set Y.space} {ψ : ℝ → Y.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space}
    (hψ : IsIsotopyFixing S ψ) (T : Y.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space) :
    IsIsotopyFixing (T '' S) fun t => (T.symm.trans (ψ t)).trans T := by
  refine ⟨T.contMDiff.comp (hψ.1.comp (contMDiff_fst.prodMk (T.symm.contMDiff.comp
    contMDiff_snd))), fun y => ?_, ?_⟩
  · exact (congrArg T (hψ.2.1 _)).trans (T.apply_symm_apply y)
  · rintro t _ ⟨y, hy, rfl⟩
    exact congrArg T ((congrArg (ψ t) (T.symm_apply_apply y)).trans (hψ.2.2 t y hy))

/-- **The inner end.**  A composite with an inner cobordism that is turned near the inner sphere is
equivalent to one with the cobordism itself: it differs from a composite that is carried along
inside the inner ball only. -/
theorem equivalent_of_isComposite_carry_inner {f : BallCobordism X Y framed}
    {g : BallCobordism Y Z framed} {h k : BallCobordism X Z framed} {V : Set Y.space}
    (hV : IsOpen V) (hbV : (𝓡∂ 4).boundary Y.space ⊆ V) {θ : ℝ → Y.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space}
    (hθ : IsIsotopyFixing (V ∪ f.embedding '' (𝓡∂ 4).boundary X.space) θ)
    (hi : θ 1 '' (f.embedding '' (𝓡∂ 4).interior X.space) =
      f.embedding '' (𝓡∂ 4).interior X.space) (hh : BallCobordism.IsComposite h f g)
    (hk : BallCobordism.IsComposite k (carry f f (θ 1) (fun y hy => hθ.2.2 1 y (Or.inl (hbV hy)))
      (fun _ hx => hθ.2.2 1 _ (Or.inr (mem_image_of_mem _ hx))) hi) g) : h.Equivalent k := by
  have hθV : IsIsotopyFixing V θ := isIsotopyFixing_mono hθ subset_union_left
  have hb : ∀ x ∈ (𝓡∂ 4).boundary X.space, θ 1 (f.embedding x) = f.embedding x := fun _ hx =>
    hθ.2.2 1 _ (Or.inr (mem_image_of_mem _ hx))
  -- the cobordism that is carried along, and a composite with it that has the surface of `k`
  let f₁ := KhovanovStudies.Ball.moved f hV hbV (θ 1) (hθV.2.2 1)
  obtain ⟨b, _, _, _, _, -, -, -, -, -, -, hbe, -⟩ :=
    exists_isComposite_of_outer_eq (f := f₁) hh.framings_eq.2.1
  obtain ⟨U, V', φ, χ, hU, hUe, hφ, hV', hbV', hχ, he, hc, hfr, hn⟩ := hk
  have hkb : ∀ x ∈ (𝓡∂ 4).boundary X.space, k.embedding x = b.embedding x := fun x hx =>
    (he x).trans ((congrArg g.embedding (hb x hx).symm).trans (hbe x).symm)
  let k' := carry k b (Diffeomorph.refl _ _ _) (fun _ _ => rfl) hkb
    (image_interior_eq _ (fun _ _ => rfl) hkb)
  have hk' : BallCobordism.IsComposite k' f₁ g := by
    refine ⟨U, V', φ, χ, hU, ?_, hφ, hV', hbV', hχ, hbe, (image_id' _).trans hc,
      Eq.trans (b := k.surface.frames) ?_ hfr, Eq.trans (b := k.framing) ?_ hn⟩
    · rintro _ ⟨x, rfl⟩
      rcases (𝓡∂ 4).isInteriorPoint_or_isBoundaryPoint x with hx | hx
      · exact hUe (image_subset_range _ _ (hi.le (mem_image_of_mem _ (mem_image_of_mem _ hx))))
      · exact hUe ⟨x, (hb x hx).symm⟩
    · show Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) id) (tangentMap (𝓡∂ 4) (𝓡∂ 4) id) '' _ = _
      simp
    · show tangentMap (𝓡∂ 4) (𝓡∂ 4) id '' _ = _
      simp
  exact Equivalent.trans (isCarriedTo_of_isComposite (KhovanovStudies.Ball.isCarriedTo_moved f hV hbV
    hθV) (.refl g) hh hk').equivalent (Equivalent.symm
      ⟨fun _ => Diffeomorph.refl _ _ _, ⟨contMDiff_snd, fun _ => rfl, fun _ _ _ => rfl⟩,
        fun e => absurd e Bool.false_ne_true, hkb, rfl, rfl, rfl⟩)

/-- **The outer end.**  A composite with an outer cobordism that is turned near the outer sphere is
equivalent to one with the cobordism itself, since it can be turned along. -/
theorem equivalent_of_isComposite_carry_outer {f : BallCobordism X Y framed}
    {g : BallCobordism Y Z framed} {h k : BallCobordism X Z framed} {U : Set Z.space}
    (hgU : range g.embedding ⊆ U) {η : ℝ → Z.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Z.space}
    (hη : IsIsotopyFixing (U ∪ (𝓡∂ 4).boundary Z.space) η) (hh : BallCobordism.IsComposite h f g)
    (hk : BallCobordism.IsComposite k f (carry g g (η 1) (fun z hz => hη.2.2 1 z (Or.inr hz))
      (fun y _ => hη.2.2 1 _ (Or.inl (hgU (mem_range_self y))))
      ((image_congr fun z hz => hη.2.2 1 z (Or.inl (hgU (image_subset_range _ _ hz)))).trans
        (image_id' _)))) : h.Equivalent k := by
  obtain ⟨U₀, V, φ, χ, hU₀, hfU₀, hφ, hV, hbV, hχ, he, hc, hfr, hn⟩ := hh
  have ho : ∀ z ∈ (𝓡∂ 4).boundary Z.space, η 1 z = z := fun z hz => hη.2.2 1 z (Or.inr hz)
  have hg : ∀ y, η 1 (g.embedding y) = g.embedding y := fun y =>
    hη.2.2 1 _ (Or.inl (hgU (mem_range_self y)))
  have hb : ∀ x ∈ (𝓡∂ 4).boundary X.space, η 1 (h.embedding x) = h.embedding x := fun x _ => by
    rw [he, hg]
  let χ' : ℝ → Z.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Z.space := fun t => ((η 1).symm.trans (χ t)).trans (η 1)
  have hχ' : χ' 1 ∘ η 1 = η 1 ∘ χ 1 := funext fun z =>
    congrArg (fun z => η 1 (χ 1 z)) ((η 1).symm_apply_apply z)
  have hgφ : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ fun y => g.embedding (φ 1 y) :=
    g.contMDiff_embedding'.comp (φ 1).contMDiff
  have hηg : (η 1 ∘ fun y => g.embedding (φ 1 y)) = fun y => g.embedding (φ 1 y) :=
    funext fun y => hg _
  refine Equivalent.trans (g := carry h h (η 1) ho hb (image_interior_eq _ ho hb))
    ⟨η, isIsotopyFixing_mono hη subset_union_right, fun e => absurd e Bool.false_ne_true, hb, rfl,
      rfl, rfl⟩ (isCarriedTo_of_isComposite (.refl f) (.refl _) ?_ hk).equivalent
  refine ⟨U₀, η 1 '' V, φ, χ', hU₀, hfU₀, hφ, (η 1).toHomeomorph.isOpenMap _ hV,
    fun z hz => ⟨z, hbV hz, ho z hz⟩, ?_, he, ?_, ?_, ?_⟩
  · have h1 := isIsotopyFixing_conj hχ (η 1)
    rwa [image_union, image_image, image_congr fun y _ => hg y] at h1
  · show η 1 '' h.surface.carrier = χ' 1 '' (η 1 '' g.surface.carrier) ∪ _
    rw [hc, image_union, image_image, ← image_comp, ← image_comp, hχ']
    exact congrArg (_ ∪ ·) (image_congr fun y _ => hg _)
  · show Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (η 1)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (η 1)) '' _ =
      Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (χ' 1)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (χ' 1)) ''
        (Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (η 1)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (η 1)) '' _) ∪ _
    rw [hfr, image_union, image_frames_comp (η 1).contMDiff (χ 1).contMDiff,
      image_frames_comp (η 1).contMDiff hgφ, image_frames_comp (χ' 1).contMDiff (η 1).contMDiff,
      hχ', hηg]
    rfl
  · show tangentMap (𝓡∂ 4) (𝓡∂ 4) (η 1) '' _ = tangentMap (𝓡∂ 4) (𝓡∂ 4) (χ' 1) ''
      (tangentMap (𝓡∂ 4) (𝓡∂ 4) (η 1) '' _) ∪ _
    rw [hn, image_union, image_framing_comp (η 1).contMDiff (χ 1).contMDiff,
      image_framing_comp (η 1).contMDiff hgφ, image_framing_comp (χ' 1).contMDiff (η 1).contMDiff,
      hχ', hηg]
    rfl

/-- Composites with `f` and with `f'`, inside or outside any other cobordism, are equivalent. -/
def IsInterchangeable (f f' : BallCobordism X Y framed) : Prop :=
  (∀ {Z : BallLink} {g : BallCobordism Y Z framed} {h h' : BallCobordism X Z framed},
    BallCobordism.IsComposite h f g → BallCobordism.IsComposite h' f' g → h.Equivalent h') ∧
  ∀ {W : BallLink} {e : BallCobordism W X framed} {h h' : BallCobordism W Y framed},
    BallCobordism.IsComposite h e f → BallCobordism.IsComposite h' e f' → h.Equivalent h'

/-- This is a transitive relation among cobordisms with the same framings of the links, since
composites exist. -/
theorem IsInterchangeable.trans {f f' f'' : BallCobordism X Y framed} (h₁ : IsInterchangeable f f')
    (h₂ : IsInterchangeable f' f'') (hi : f'.inner = f.inner) (ho : f'.outer = f.outer) :
    IsInterchangeable f f'' :=
  ⟨fun hh hh' =>
    let ⟨_, hk⟩ := exists_isComposite_of_outer_eq (ho.trans hh.framings_eq.2.1)
    Equivalent.trans (h₁.1 hh hk) (h₂.1 hk hh'),
  fun hh hh' =>
    let ⟨_, hk⟩ := exists_isComposite_of_outer_eq (hh.framings_eq.2.1.trans hi.symm)
    Equivalent.trans (h₁.2 hh hk) (h₂.2 hk hh')⟩

/-- Cobordisms that are carried to each other along with the inner ball can be interchanged. -/
theorem IsCarriedTo.isInterchangeable {f f' : BallCobordism X Y framed} (h : IsCarriedTo f f') :
    IsInterchangeable f f' :=
  ⟨fun hh hh' => (isCarriedTo_of_isComposite h (.refl _) hh hh').equivalent,
    fun hh hh' => (isCarriedTo_of_isComposite (.refl _) h hh hh').equivalent⟩

/-- **Equivalent cobordisms can be interchanged** in composites. -/
theorem isInterchangeable_of_equivalent {f f' : BallCobordism X Y framed} (h : f.Equivalent f') :
    IsInterchangeable f f' := by
  -- bring the inner ball of the second cobordism back to that of the first one
  obtain ⟨V₀, ψ₀, hV₀, hbV₀, hψ₀, hke⟩ := KhovanovStudies.Ball.exists_isotopy_carrying
    f'.contMDiff_embedding' f.contMDiff_embedding' f'.injective_embedding' f.injective_embedding'
    f'.preserves_embedding' f.preserves_embedding' f'.range_subset_interior'
    f.range_subset_interior'
  let k := carry f' f (ψ₀ 1) (fun y hy => hψ₀.2.2 1 y (hbV₀ hy)) (fun x _ => hke x)
    ((image_image _ _ _).trans (image_congr fun x _ => hke x))
  have hk : IsCarriedTo f' k := ⟨V₀, ψ₀, hV₀, hbV₀, hψ₀, hke, rfl, rfl, rfl⟩
  obtain ⟨D, hD, hDn⟩ := exists_isRegionDiffeomorph (Equivalent.trans h hk.equivalent)
  obtain ⟨θ, φ, η, V, V', U, O, ⟨hV, hbV, hθ, hθi⟩, ⟨hV', hbV', hφ, hφf⟩, ⟨hU, hfU, hη⟩, hO, hfO,
    hd⟩ := hD.exists_isotopies rfl
  let f₁ := carry f f (θ 1) (fun y hy => hθ.2.2 1 y (Or.inl (hbV hy)))
    (fun _ hx => hθ.2.2 1 _ (Or.inr (mem_image_of_mem _ hx))) hθi
  let f₂ := carry f₁ f (φ 1) (fun y hy => hφ.2.2 1 y (hbV' hy)) (fun x _ => hφf x)
    ((image_image _ _ _).trans (image_congr fun x _ => hφf x))
  have h₁ : IsInterchangeable f f₁ :=
    ⟨equivalent_of_isComposite_carry_inner (f := f) hV hbV hθ hθi, fun hh hh' =>
      (isCarriedTo_of_isComposite (.refl _) (.refl _) hh
        (isComposite_of_carry_inner (f := f) hV hbV hθ hθi hh')).equivalent⟩
  have h₂ : IsInterchangeable f₁ f₂ :=
    IsCarriedTo.isInterchangeable ⟨V', φ, hV', hbV', hφ, hφf, rfl, rfl, rfl⟩
  let f₃ := carry f₂ f₂ (η 1) (fun y hy => hη.2.2 1 y (Or.inr hy))
    (fun x _ => hη.2.2 1 _ (Or.inl (hfU (mem_range_self x))))
    ((image_congr fun y hy => hη.2.2 1 y (Or.inl (hfU (image_subset_range _ _ hy)))).trans
      (image_id' _))
  have h₃ : IsInterchangeable f₂ f₃ :=
    ⟨fun hh hh' => (isCarriedTo_of_isComposite (.refl _) (.refl _) hh
      (isComposite_of_carry_outer (f := f₂) hU hfU hη hh')).equivalent,
      equivalent_of_isComposite_carry_outer (g := f₂) hfU hη⟩
  -- the last cobordism has the surface of `k`
  have hs : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (φ 1 ∘ θ 1) := (φ 1).contMDiff.comp (θ 1).contMDiff
  have hs' : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (η 1 ∘ φ 1 ∘ θ 1) := (η 1).contMDiff.comp hs
  obtain ⟨hc, hf⟩ := hD.image_surface hs' hO hfO hd
  have hn : tangentMap (𝓡∂ 4) (𝓡∂ 4) (η 1 ∘ φ 1 ∘ θ 1) '' f.framing = k.framing :=
    Eq.trans (image_congr fun v hv => (tangentMapWithin_eq_of_eqOn hs' hO hd
      ⟨hfO (f.proj_mem_carrier hv), f.surface_subset' (f.proj_mem_carrier hv)⟩).symm) hDn
  have h₄ : IsCarriedTo f₃ k := .of_eq rfl
    (((congrArg _ (image_image _ _ _)).trans (image_image _ _ _)).trans hc)
    (((congrArg _ (image_frames_comp (φ 1).contMDiff (θ 1).contMDiff _)).trans
      (image_frames_comp (η 1).contMDiff hs _)).trans hf)
    (((congrArg _ (image_framing_comp (φ 1).contMDiff (θ 1).contMDiff _)).trans
      (image_framing_comp (η 1).contMDiff hs _)).trans hn)
  have hfk := h₁.trans (h₂.trans (h₃.trans h₄.isInterchangeable rfl rfl) rfl rfl) rfl rfl
  exact hfk.trans ⟨fun hh hh' => Equivalent.symm (hk.isInterchangeable.1 hh' hh),
    fun hh hh' => Equivalent.symm (hk.isInterchangeable.2 hh' hh)⟩ h.framings_eq.1.symm
      h.framings_eq.2.symm

/-- **Composites are well defined up to equivalence.** -/
theorem equivalent_of_isComposite {f f' : BallCobordism X Y framed}
    {g g' : BallCobordism Y Z framed} {h h' : BallCobordism X Z framed} (hf : f.Equivalent f')
    (hg : g.Equivalent g') (hh : BallCobordism.IsComposite h f g)
    (hh' : BallCobordism.IsComposite h' f' g') : h.Equivalent h' :=
  let ⟨_, hk⟩ := exists_isComposite_of_outer_eq (hf.framings_eq.2.symm.trans hh.framings_eq.2.1)
  Equivalent.trans ((isInterchangeable_of_equivalent hf).1 hh hk)
    ((isInterchangeable_of_equivalent hg).2 hk hh')

end AdditionalLemmas.LinkedBalls

end
