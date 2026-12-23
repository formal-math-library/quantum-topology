/-
Isotopies of the frontier of a side extended to the three-manifold.
-/
import Canon.Lemmas.FloerAnalysis.BP.DiscCarry
import Canon.Lemmas.FloerAnalysis.MOV.IsotopyTrans
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.SurfaceOfSide
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.ImplantOn

/-!
# Isotopies of the frontier of a side extended to the manifold

An isotopy of a surface supported in a disc, placed as the frontier of a side of a three-manifold,
extends by the collar of the frontier to an isotopy of the manifold which keeps the side.  The
image of a link under its end is isotopic to the link.

## Main results

* `FloerAnalysis.Link.isotopicB_mapDiffeo_of_family`: links follow families of diffeomorphisms.
* `FloerAnalysis.Link.exists_collar_of_embedding`: the collar over a parametrised frontier.
* `FloerAnalysis.Link.exists_ambientIsotopy`: the extension.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

open MOV

variable {M : Canon.ClosedOrientedManifold 3}

/-- A link follows a smooth family of diffeomorphisms that starts at the identity by an isotopy. -/
theorem isotopicB_mapDiffeo_of_family {r : ℕ} (L : Knot.Link (𝓡 3) M.carrier r)
    {Φ : ℝ → M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier}
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M.carrier => Φ p.1 p.2)
    (h0 : ∀ x, Φ 0 x = x) : L.IsotopicB (L.mapDiffeo (Φ 1)) :=
  (Knot.Link.IsotopicB.of_eq (Knot.Link.ext fun i t => (h0 (L i t)).symm)).trans
    (Knot.Link.isotopic_of_isSmoothFamily (F := fun u => L.mapDiffeo (Φ u))
      (fun i => hΦ.comp (contMDiff_fst.prodMk ((L.contMDiff i).comp contMDiff_snd))) 0 1)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
  {U : Set M.carrier} {e : S → M.carrier}

/-- The frontier of a side, parametrised by an embedded surface, has a collar over the surface. -/
theorem exists_collar_of_embedding (hU : IsSide U) (hemb : IsEmbedding e)
    (he : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ e)
    (himm : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) e x)) (hr : range e = frontier U) :
    ∃ C : S × ℝ → M.carrier, IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓡 3) ∞ C ∧ Injective C ∧
      (∀ x, C (x, 0) = e x) ∧ ∀ x t, C (x, t) ∈ U ↔ t < 0 := by
  have := hemb.t2Space
  have : CompactSpace S :=
    (⟨hemb, hr ▸ isClosed_frontier⟩ : IsClosedEmbedding e).compactSpace
  obtain ⟨N, hN⟩ := hU
  -- a product neighbourhood of the frontier, with the side at the negative heights
  obtain ⟨C₀, hC₀, hinj, hmem, hlev⟩ : ∃ C : N.middle.surface.carrier × ℝ → M.carrier,
      IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ C ∧ Injective C ∧
        (∀ p t, C (p, t) ∈ U ↔ t < 0) ∧ range (Diag.level C) = frontier U := by
    clear hr
    induction hN with
    | refl =>
      refine ⟨N.middle.collar, N.middle.isLocalDiffeomorph, N.middle.injective, fun p t => ?_, ?_⟩
      · refine ⟨fun h => ?_, fun h => .inr ⟨(p, t), ⟨mem_univ _, h⟩, rfl⟩⟩
        rcases h with h | ⟨⟨q, r⟩, ⟨-, hr⟩, he⟩
        · have : N.middle.collar (p, t) ∈ (N.flow.lowGraph ∪ N.flow.highGraph)ᶜ :=
            N.middle.range_eq ▸ mem_range_self _
          exact absurd (Or.inl h) this
        · obtain ⟨-, rfl⟩ := Prod.ext_iff.1 (N.middle.injective he)
          exact hr
      · rw [N.middle.closure_lowSide.1]
        ext x
        simp [Diag.level]
    | @tail A B _ hAB ih =>
      obtain ⟨ψ, Y, hY, hψ, rfl⟩ := hAB
      obtain ⟨C, hC, hinj, hmem, hr⟩ := ih
      set h := hψ.timeDiffeo 1
      refine ⟨h ∘ C, h.isLocalDiffeomorph_diffeomorph_comp_iff.2 hC, h.injective.comp hinj,
        fun p t => h.injective.mem_set_image.trans (hmem p t), ?_⟩
      rw [show ψ 1 '' A = h '' A from rfl,
        show frontier (h '' A) = h '' frontier A from (h.toHomeomorph.image_frontier A).symm, ← hr]
      exact range_comp h (Diag.level C)
  have hlev' : ∀ x, ∃ p, C₀ (p, 0) = e x := fun x =>
    hlev.ge (hr.le (mem_range_self x))
  have hsur : ∀ p, ∃ x, e x = C₀ (p, 0) := fun p => hr.ge (hlev.le (mem_range_self p))
  choose p hp using hlev'
  choose x hx using hsur
  have hes : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡 3) ∞ e :=
    (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).2 ⟨he, hemb.injective, himm⟩
  let d : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ N.middle.surface.carrier :=
    { toFun := p
      invFun := x
      left_inv := fun y => hemb.injective ((hx _).trans (hp y))
      right_inv := fun q => congrArg Prod.fst (hinj ((hp _).trans (hx q)))
      contMDiff_toFun := fun y => by
        have hl := hC₀ (p y, 0)
        have hev : ∀ᶠ y' in 𝓝 y, (hl.localInverse (e y')).1 = p y' := by
          have h0 : hl.localInverse (C₀ (p y, 0)) = (p y, 0) :=
            hl.localInverse_left_inv hl.localInverse_mem_target
          filter_upwards [he.continuous.continuousAt.preimage_mem_nhds
            (hl.localInverse.open_source.mem_nhds (hp y ▸ hl.localInverse_mem_source))] with y' hy'
          have h1 : C₀ (hl.localInverse (e y')) = e y' := hl.localInverse_right_inv hy'
          exact congrArg Prod.fst (hinj (h1.trans (hp y').symm))
        refine ContMDiffAt.congr_of_eventuallyEq ?_ (hev.mono fun _ h => h.symm)
        refine (contMDiffAt_fst (I := 𝓡 2) (J := 𝓘(ℝ))).comp y ?_
        have h2 : ContMDiffAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) ∞ hl.localInverse (e y) :=
          hp y ▸ hl.localInverse_contMDiffAt
        exact h2.comp y (he y)
      contMDiff_invFun := contMDiff_of_smoothEmbedding_comp hes
        ((funext hx : e ∘ x = fun q => C₀ (q, 0)).symm ▸
          hC₀.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)) }
  refine ⟨fun q => C₀ (d q.1, q.2), fun q => ?_, ?_, fun y => hp y, fun y t => hmem _ t⟩
  · exact IsLocalDiffeomorphAt.comp (𝓡 3) M.carrier
      ((d.isLocalDiffeomorph q.1).prodMap ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph q.2))
      (hC₀ _)
  · exact hinj.comp (d.injective.prodMap injective_id)

/-- An isotopy of a disc of the frontier of a side extends to an isotopy of the manifold which
keeps the side. -/
theorem exists_ambientIsotopy (hU : IsSide U) (hemb : IsEmbedding e)
    (he : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ e)
    (himm : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) e x)) (hr : range e = frontier U)
    {ψ : ℂ → S} {O : Set ℂ} (hψ : BP.IsDisc ψ O) {Θ : ℝ → ℂ → ℂ}
    (hΘ : Manifold.IsSupportedFamily O Θ) :
    ∃ (h : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) (Φ : ℝ → M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier),
      IsOrientationPreservingOn h univ ∧ (∀ z ∈ O, h (ψ z) = ψ (Θ 1 z)) ∧
      (∀ y ∉ ψ '' O, h y = y) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × M.carrier => Φ p.1 p.2) ∧
      (∀ q, Φ 0 q = q) ∧ (∀ t, Φ t '' U = U) ∧ ∀ y, Φ 1 (e y) = e (h y) := by
  have := hemb.t2Space
  obtain ⟨C, hC, hCinj, hC0, hCU⟩ := exists_collar_of_embedding hU hemb he himm hr
  obtain ⟨h, hdet, hhψ, hfix⟩ :=
    BP.exists_diffeomorph_of_supportedFamily hψ (U := O) Subset.rfl hΘ
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  set W : Set (ℂ × ℝ) := O ×ˢ univ
  set q : ℂ × ℝ → M.carrier := fun z => C (ψ z.1, z.2)
  have hW : IsOpen W := hψ.isOpen.prod isOpen_univ
  have hqinj : InjOn q W := fun a ha b hb hab => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hCinj hab)
    exact Prod.ext (hψ.injOn ha.1 hb.1 h1) h2
  have hloc : ∀ z ∈ W, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ q z := fun z hz => by
    have h1 := IsLocalDiffeomorphAt.comp (𝓡 3) M.carrier ((hψ.isLocalDiffeomorphAt hz.1).prodMap
      ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph z.2)) (hC (ψ z.1, z.2))
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact h1
  set χ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  -- the cut off family and its inverse
  let G : (ℝ → ℂ → ℂ) → ℝ × (ℂ × ℝ) → ℂ × ℝ :=
    fun T p => (T (p.1 * χ p.2.2) p.2.1, p.2.2)
  have hG : ∀ {T}, Manifold.IsSupportedFamily O T → ContDiff ℝ ∞ (G T) ∧
      (∀ z, G T (0, z) = z) ∧ (∀ t, ∀ z ∈ W, G T (t, z) ∈ W) ∧
      ∃ K : Set (ℂ × ℝ), IsCompact K ∧ K ⊆ W ∧ ∀ t, ∀ z ∉ K, G T (t, z) = z := fun {T} hT => by
    obtain ⟨C', hC', hC'O, hid⟩ := hT.2.2.2
    refine ⟨(hT.1.comp ((contDiff_fst.mul (χ.contDiff.comp
        (contDiff_snd.comp contDiff_snd))).prodMk (contDiff_fst.comp contDiff_snd))).prodMk
        (contDiff_snd.comp contDiff_snd), fun z => by simp [G, hT.2.1],
      fun t z hz => ⟨hT.mapsTo _ hz.1, trivial⟩,
      C' ×ˢ Metric.closedBall (0 : ℝ) 2, hC'.prod (isCompact_closedBall _ _),
      prod_mono hC'O (subset_univ _), fun t z hz => ?_⟩
    rcases not_and_or.1 hz with hz | hz
    · simp [G, hid _ _ hz]
    · have : χ z.2 = 0 := χ.zero_of_le_dist (by
        rw [Metric.mem_closedBall, not_le] at hz
        exact hz.le)
      simp [G, this, hT.2.1]
  have hsm : ∀ {T}, Manifold.IsSupportedFamily O T →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
        fun p : ℝ × M.carrier => Manifold.implantOn q W (fun z => G T (p.1, z)) p.2 :=
    fun {T} hT => by
      obtain ⟨h1, -, h3, K, hK, hKW, hid⟩ := hG hT
      exact Manifold.contMDiff_implantOn hW hloc hqinj hK hKW h1 hid h3
  have hback : ∀ {T T' : ℝ → ℂ → ℂ}, Manifold.IsSupportedFamily O T →
      (∀ t z, T' t (T t z) = z) → ∀ t x, Manifold.implantOn q W (fun z => G T' (t, z))
        (Manifold.implantOn q W (fun z => G T (t, z)) x) = x := fun {T T'} hT hi t x => by
    by_cases hx : x ∈ q '' W
    · obtain ⟨z, hz, rfl⟩ := hx
      rw [Manifold.implantOn_apply hqinj _ hz, Manifold.implantOn_apply hqinj _
        ((hG hT).2.2.1 t z hz)]
      simp [G, hi]
    · rw [Manifold.implantOn_of_notMem _ hx, Manifold.implantOn_of_notMem _ hx]
  let Φ : ℝ → M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier := fun t =>
    { toFun := Manifold.implantOn q W fun z => G Θ (t, z)
      invFun := Manifold.implantOn q W fun z => G Θ' (t, z)
      left_inv := hback hΘ (fun t z => (hinv t z).1) t
      right_inv := hback hΘ' (fun t z => (hinv t z).2) t
      contMDiff_toFun := (hsm hΘ).comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := (hsm hΘ').comp (contMDiff_const.prodMk contMDiff_id) }
  refine ⟨h, Φ, fun y _ => hdet y, hhψ, hfix, hsm hΘ, fun x => ?_, fun t => ?_, fun y => ?_⟩
  · show Manifold.implantOn q W (fun z => G Θ (0, z)) x = x
    simp only [(hG hΘ).2.1]
    exact Manifold.implantOn_id hqinj x
  · have hiff : ∀ x, Φ t x ∈ U ↔ x ∈ U := fun x => by
      show Manifold.implantOn q W (fun z => G Θ (t, z)) x ∈ U ↔ x ∈ U
      by_cases hx : x ∈ q '' W
      · obtain ⟨z, hz, rfl⟩ := hx
        rw [Manifold.implantOn_apply hqinj _ hz]
        exact (hCU _ _).trans (hCU _ _).symm
      · rw [Manifold.implantOn_of_notMem _ hx]
    refine Subset.antisymm (image_subset_iff.2 fun x hx => (hiff x).2 hx) fun x hx => ?_
    obtain ⟨x', rfl⟩ := (Φ t).surjective x
    exact mem_image_of_mem _ ((hiff x').1 hx)
  · show Manifold.implantOn q W (fun z => G Θ (1, z)) (e y) = e (h y)
    by_cases hy : y ∈ ψ '' O
    · obtain ⟨z, hz, rfl⟩ := hy
      rw [show e (ψ z) = q (z, 0) from (hC0 _).symm, Manifold.implantOn_apply hqinj _
        (show ((z, 0) : ℂ × ℝ) ∈ W from ⟨hz, trivial⟩), hhψ z hz]
      have h1 : χ (0 : ℝ) = 1 := χ.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
      simp [G, q, h1, hC0]
    · rw [hfix y hy, Manifold.implantOn_of_notMem]
      rintro ⟨z, hz, hzy⟩
      obtain ⟨h1, -⟩ := Prod.ext_iff.1 (hCinj (hzy.trans (hC0 y).symm))
      exact hy ⟨z.1, hz.1, h1⟩

end FloerAnalysis.Link

end
