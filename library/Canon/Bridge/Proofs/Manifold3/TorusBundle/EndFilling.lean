import Canon.Bridge.Proofs.Manifold3.TorusBundle.SolidEnd
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DehnFilling
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FillingOfGluingMaps

/-!
# Recognising a surgery by the complement of the link

A space whose complement of finitely many circles is the complement of a framed
link, the punctured tubes running into the circles and the framing longitudes going round them zero
times, is the result of surgery on the link.

## Main results

* `Canon.Link.IsSurgeryGluing.exists_homeomorph_of_ends`
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff

namespace Canon.Link.IsSurgeryGluing

open IsOpenTubeFamily Manifold3.TubeTorus

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] {L : Link} {o : ManifoldOrientation (𝓡 3) N}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → N}
  {σ : Fin L.numComponents → ℝ × ℂ → N}
  {M : Type*} [TopologicalSpace M] [T2Space M]

/-- A manifold which off finitely many circles is the complement of the link, the ends of the
tubes running into them and the longitudes winding zero times round them, is the surgered one. -/
theorem exists_homeomorph_of_ends (g : L.IsSurgeryGluing o τ ψ σ)
    {ρ : Fin L.numComponents → Circle × ℂ → M} (hρ : ∀ i, IsOpenEmbedding (ρ i))
    (hd : Pairwise fun i k =>
      Disjoint (range fun z => ρ i (z, 0)) (range fun z => ρ k (z, 0)))
    {Φ : SphereThree → M} (hΦ : IsOpenEmbedding (L.sphereImageᶜ.domRestrict Φ))
    (hΦr : Φ '' L.sphereImageᶜ = (⋃ i, range fun z => ρ i (z, 0))ᶜ)
    (hball : ∀ i, ∀ p ∈ puncturedUnitTube, Φ (sphereTube τ i p) ∈ range (ρ i))
    (hend : ∀ i, ∀ δ > 0, ∃ ε > 0, ∀ p : Circle × ℂ, p.2 ≠ 0 → ‖p.2‖ < ε →
      Φ (sphereTube τ i p) ∈ ρ i '' (univ ×ˢ ball 0 δ))
    (hlong : ∀ i, ∃ a : C(Circle, Circle),
      (∀ z, ∃ b, ρ i (a z, b) = Φ (sphereTube τ i (z, 1))) ∧ a.Nullhomotopic) :
    ∃ F : N ≃ₜ M, ∀ q ∈ tubeExterior (closedTube τ), F (ψ q) = Φ q := by
  set c := fun i => range fun z => ρ i (z, 0) with hc
  set X := tubeExterior (closedTube τ) with hX
  have hcc : ∀ i, IsCompact (c i) := fun i => isCompact_range ((hρ i).continuous.comp (by fun_prop))
  have hXsub : X ⊆ L.sphereImageᶜ := fun q hq hm => by
    obtain ⟨i, a, rfl⟩ := g.tubes.mem_sphereImage_iff.1 hm
    exact hq (mem_iUnion.2 ⟨i, SolidTorus.core a, by simp [SolidTorus.openPart, SolidTorus.core],
      rfl⟩)
  have hclosed : IsClosed X := by
    refine (isOpen_iUnion fun i => ?_).isClosed_compl
    rw [show closedTube τ i = fun p : SolidTorus => sphereTube τ i (p.1, p.2) from rfl,
      image_openPart_eq]
    exact (isOpenEmbedding_sphereTube g.tubes i).isOpenMap _ (isOpen_univ.prod isOpen_ball)
  have : CompactSpace X := isCompact_iff_compactSpace.1 hclosed.isCompact
  let j : X → M := fun q => Φ q
  have hj : Continuous j :=
    hΦ.continuous.comp (f := fun q : X => (⟨q, hXsub q.2⟩ : ↥L.sphereImageᶜ)) (by fun_prop)
  have hinj : InjOn Φ L.sphereImageᶜ := fun p hp q hq e =>
    congrArg Subtype.val (hΦ.injective (show L.sphereImageᶜ.domRestrict Φ ⟨p, hp⟩ =
      L.sphereImageᶜ.domRestrict Φ ⟨q, hq⟩ from e))
  have hnot : ∀ {q}, q ∈ L.sphereImageᶜ → ∀ i, Φ q ∉ c i := fun {q} hq i hm =>
    (hΦr.le (mem_image_of_mem Φ hq) : _) (mem_iUnion.2 ⟨i, hm⟩)
  have hoff : ∀ (i : Fin L.numComponents) (p : Circle × ℂ), p.2 ≠ 0 →
      sphereTube τ i p ∈ L.sphereImageᶜ := fun i p hp => g.tubes.sphereTube_notMem hp
  have hjclosed : IsClosedEmbedding j :=
    hj.isClosedEmbedding fun p q e => Subtype.ext (hinj (hXsub p.2) (hXsub q.2) e)
  -- each circle with its punctured tube is a solid torus
  have hsolid : ∀ i, ∃ f : SolidTorus → M, IsTube f ∧
      range f = c i ∪ (Φ ∘ sphereTube τ i) '' puncturedUnitTube ∧
      ∃ φ : Torus ≃ₜ Torus, (∀ t, f (SolidTorus.boundaryMap t) =
          Φ (sphereTube τ i ((φ t).1, (φ t).2))) ∧
        (Slope.ofCoprime 0 1 isCoprime_one_right).IsRepresentedBy
          (φ '' SolidTorus.meridian) := by
    intro i
    obtain ⟨a, ha, hnull⟩ := hlong i
    refine exists_solidTorus_of_end (hρ i) ?_
      (fun p hp z e => hnot (hoff i p hp) i ⟨z, e⟩) (hball i) (hend i) (fun z => ?_) ha hnull
    · exact hΦ.comp (f := fun x : Torus × ℝ =>
        (⟨sphereTube τ i (unpolar x), hoff i _ (unpolar_snd_ne_zero x)⟩ : ↥L.sphereImageᶜ))
        (IsOpenEmbedding.of_comp_iff _ (L.isClosed_sphereImage.isOpen_compl.isOpenEmbedding_subtypeVal)
          |>.1 ((isOpenEmbedding_sphereTube g.tubes i).comp isOpenEmbedding_unpolar))
    -- nothing else accumulates at the circle
    set A := range j ∪ ⋃ k ∈ ({k | k ≠ i} : Set (Fin L.numComponents)),
      (c k ∪ (Φ ∘ sphereTube τ k) '' puncturedUnitTube) with hA
    have hAc : IsClosed A := by
      refine hjclosed.isClosed_range.union ?_
      refine (toFinite _).isClosed_biUnion fun k hk => ?_
      -- the punctured tube accumulates in the circle only
      rw [isClosed_iff_nhds]
      intro y hy
      by_contra hyn
      rw [mem_union, not_or] at hyn
      obtain ⟨δ, hδ, hδy⟩ : ∃ δ > 0, y ∉ ρ k '' (univ ×ˢ closedBall 0 δ) := by
        by_cases hyr : y ∈ range (ρ k)
        · obtain ⟨⟨b, w⟩, rfl⟩ := hyr
          have hw : w ≠ 0 := fun h => hyn.1 ⟨b, by rw [h]⟩
          refine ⟨‖w‖ / 2, by positivity, ?_⟩
          rintro ⟨⟨b', w'⟩, ⟨-, hw'⟩, e⟩
          obtain ⟨-, rfl⟩ := Prod.mk.inj ((hρ k).injective e)
          have := mem_closedBall_zero_iff.1 hw'
          linarith [norm_pos_iff.2 hw]
        · exact ⟨1, one_pos, fun h => hyr (image_subset_range _ _ h)⟩
      obtain ⟨ε, hε, hεT⟩ := hend k δ hδ
      set K := {p : Circle × ℂ | ε ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ 1} with hK
      have hK0 : ∀ p ∈ K, p.2 ≠ 0 := fun p hp h => by
        have := hp.1; rw [h, norm_zero] at this; linarith
      have hn : Continuous fun p : Circle × ℂ => ‖p.2‖ := by fun_prop
      have hKc : IsCompact K :=
        (isCompact_univ.prod (isCompact_closedBall (0 : ℂ) 1)).of_isClosed_subset
          ((isClosed_le continuous_const hn).inter (isClosed_le hn continuous_const))
          fun p hp => ⟨mem_univ _, mem_closedBall_zero_iff.2 hp.2⟩
      have hKimg : IsCompact ((Φ ∘ sphereTube τ k) '' K) := by
        refine hKc.image_of_continuousOn ?_
        exact (continuousOn_iff_continuous_domRestrict.2 hΦ.continuous).comp
          (isOpenEmbedding_sphereTube g.tubes k).continuous.continuousOn fun p hp => hoff k p (hK0 p hp)
      have hB : IsCompact (ρ k '' (univ ×ˢ closedBall 0 δ)) :=
        (isCompact_univ.prod (isCompact_closedBall _ _)).image (hρ k).continuous
      obtain ⟨x, hx, hx'⟩ := hy _ ((hB.isClosed.union hKimg.isClosed).isOpen_compl.mem_nhds
        (by
          rintro (h | ⟨p, hp, e⟩)
          · exact hδy h
          · exact hyn.2 ⟨p, ⟨hK0 p hp, hp.2⟩, e⟩))
      rcases hx' with ⟨z, rfl⟩ | ⟨p, hp, rfl⟩
      · exact hx (Or.inl ⟨(z, 0), ⟨mem_univ _, mem_closedBall_self hδ.le⟩, rfl⟩)
      · rcases lt_or_ge ‖p.2‖ ε with h | h
        · exact hx (Or.inl (image_mono (prod_mono subset_rfl ball_subset_closedBall)
            (hεT p hp.1 h)))
        · exact hx (Or.inr ⟨p, ⟨h, hp.2⟩, rfl⟩)
    refine mem_interior.2 ⟨Aᶜ, fun y hy => ?_, hAc.isOpen_compl, ?_⟩
    · by_cases hyc : y ∈ ⋃ k, c k
      · obtain ⟨k, hk⟩ := mem_iUnion.1 hyc
        rcases eq_or_ne k i with rfl | hki
        · exact Or.inl hk
        · exact absurd (Or.inr (mem_iUnion₂.2 ⟨k, hki, Or.inl hk⟩)) hy
      · obtain ⟨q, hq, rfl⟩ := hΦr.ge hyc
        by_cases hqX : q ∈ X
        · exact absurd (Or.inl ⟨⟨q, hqX⟩, rfl⟩) hy
        · obtain ⟨k, p, hp, rfl⟩ := mem_iUnion.1 (not_not.1 hqX)
          have hp' : ((p.1, (p.2 : ℂ)) : Circle × ℂ) ∈ puncturedUnitTube :=
            ⟨fun h0 => hq (g.tubes.mem_sphereImage_iff.2 ⟨k, p.1, congrArg (fun w : ℂ => sphereTube τ k (p.1, w)) h0.symm⟩),
              le_of_lt hp⟩
          rcases eq_or_ne k i with rfl | hki
          · exact Or.inr ⟨_, hp', rfl⟩
          · exact absurd (Or.inr (mem_iUnion₂.2 ⟨k, hki, Or.inr ⟨_, hp', rfl⟩⟩)) hy
    · rintro (⟨q, hq⟩ | h)
      · exact hnot (hXsub q.2) i ⟨z, hq.symm⟩
      · obtain ⟨k, hki, h | ⟨p, hp, e⟩⟩ := mem_iUnion₂.1 h
        · exact disjoint_left.1 (hd hki) h (mem_range_self z)
        · exact hnot (hoff k p hp.1) i ⟨z, e.symm⟩
  choose f hf hfV φ hφ hslope using hsolid
  have hfill : IsDehnFillingBy g.tubes.isTubeFamily_closedTube.boundaryTorus
      (fun _ => Slope.ofCoprime 0 1 isCoprime_one_right) j f := by
    have hT := g.tubes.isTubeFamily_closedTube
    refine isDehnFillingBy_of_gluingMaps φ (fun i => ?_) hjclosed
      (fun i => (hf i).isEmbedding.continuous.isClosedEmbedding (hf i).isEmbedding.injective)
      (fun i k hik => ?_) (fun x => ?_) (fun i t => (hφ i t).symm) (fun i q p e => ?_) hslope
    · refine (Continuous.isClosedEmbedding ?_ fun p q e => ?_).isEmbedding
      · exact ((hT.isTube i).isEmbedding.continuous.comp
          SolidTorus.continuous_boundaryMap).subtype_mk _
      · exact SolidTorus.boundaryMap_injective
          ((hT.isTube i).isEmbedding.injective (congrArg Subtype.val e))
    · show Disjoint (range (f i)) (range (f k))
      rw [hfV, hfV, disjoint_left]
      rintro y (h | ⟨p, hp, rfl⟩) (h' | ⟨p', hp', e⟩)
      · exact disjoint_left.1 (hd hik) h h'
      · rw [← e] at h; exact hnot (hoff k p' hp'.1) i h
      · exact hnot (hoff i p hp.1) k h'
      · exact hik (g.tubes.sphereTube_eq (hinj (hoff k p' hp'.1) (hoff i p hp.1) e)).1.symm
    · by_cases hxc : x ∈ ⋃ k, c k
      · obtain ⟨k, hk⟩ := mem_iUnion.1 hxc
        exact Or.inr ⟨k, (hfV k).ge (Or.inl hk)⟩
      · obtain ⟨q, hq, rfl⟩ := hΦr.ge hxc
        by_cases hqX : q ∈ X
        · exact Or.inl ⟨⟨q, hqX⟩, rfl⟩
        · obtain ⟨k, p, hp, rfl⟩ := mem_iUnion.1 (not_not.1 hqX)
          exact Or.inr ⟨k, (hfV k).ge (Or.inr ⟨(p.1, (p.2 : ℂ)),
            ⟨fun h0 => hq (g.tubes.mem_sphereImage_iff.2 ⟨k, p.1, congrArg (fun w : ℂ => sphereTube τ k (p.1, w)) h0.symm⟩),
              le_of_lt hp⟩, rfl⟩)⟩
    · rcases (hfV i).le (mem_range_self p) with h | ⟨x, hx, hxe⟩
      · rw [← e] at h; exact absurd h (hnot (hXsub q.2) i)
      · have hqx : sphereTube τ i x = q := hinj (hoff i x hx.1) (hXsub q.2) (hxe.trans e.symm)
        have hx1 : ‖x.2‖ = 1 := by
          refine le_antisymm hx.2 (not_lt.1 fun hlt => ?_)
          refine q.2 (mem_iUnion.2 ⟨i, (x.1, ⟨x.2, mem_closedBall_zero_iff.2 hx.2⟩), hlt, ?_⟩)
          exact hqx
        refine ⟨(φ i).symm (x.1, ⟨x.2, mem_sphere_zero_iff_norm.2 hx1⟩), ?_⟩
        refine (hf i).isEmbedding.injective ?_
        rw [hφ, Homeomorph.apply_symm_apply, ← e]
        exact congrArg Φ hqx
  obtain ⟨F, hF⟩ := g.isDehnFillingBy.exists_homeomorph hfill
  exact ⟨F, fun q hq => hF ⟨q, hq⟩⟩

end Canon.Link.IsSurgeryGluing

end
