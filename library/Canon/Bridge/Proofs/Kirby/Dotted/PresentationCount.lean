/-
Homomorphisms from the group of a presented closed manifold, read on the word of a framed closure.
-/
import Canon.Bridge.Proofs.Kirby.Dotted.LinkGroup
import Canon.Bridge.Proofs.Kirby.Dotted.PresentationGroup
import Canon.Lemmas.Dichromatic.FixedStates
import Canon.Lemmas.Knot.ExteriorParallel
import Canon.Lemmas.Knot.MilnorSecondOrder

/-!
# Homomorphisms read on a braid word

For a closed 4-manifold presented by a dotted link whose group is read on a braid word, the
homomorphisms from the fundamental group are the labellings of the strands that the word fixes,
that are trivial on the components without a dot and that kill the loops of all components.

## Main results

* `Kirby.IsDottedPresentation.natCard_hom_eq`: the count.
-/

open Set Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace Kirby

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
  [ChartedSpace H W] [IsManifold I 1 W] {o : Manifold.Orientation I W}
  {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : E4) 1) n} {d : Set (Fin n)}

/-- The complement of a link with a tube has a point. -/
theorem nonempty_complement_of_tube {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) n}
    (T : Knot.Tube L) : Nonempty L.complement := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨⟨⟨!₂[1, 0, 0, 0], mem_sphere_zero_iff_norm.2 (by
      simp [EuclideanSpace.norm_eq, Fin.sum_univ_four])⟩, ?_⟩⟩
    exact (L.mem_complement _).2 fun i => i.elim0
  · exact ⟨⟨T ⟨0, hn⟩ (0, 1), T.mem_complement _ 0 one_ne_zero⟩⟩

/-- **The homomorphisms from the group of a presented closed manifold**, on a braid word whose
group is the group of the link, with meridians at the strands and parallels at their loops. -/
theorem IsDottedPresentation.natCard_hom_eq (h : IsDottedPresentation L d W o)
    (hb : I.boundary W = ∅) (hE : Module.finrank ℝ E = 4) {N : ℕ}
    {w : List (Fin (N - 1) × Bool)} {e : Fin n → ReshetikhinTuraev.Component w}
    (he : Function.Bijective e) (G : Type) [Group G]
    (hgroup : ∀ T : Knot.Tube L.toLink,
      (∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i) → ∀ x : L.toLink.complement,
      ∃ θ : PresentedGroup (range (Braid.artinRelator w)) ≃*
          FundamentalGroup L.toLink.complement x,
        (∀ i k, e i = ReshetikhinTuraev.Component.mk w k →
          L.toLink.IsMeridian i (θ (PresentedGroup.of k))⁻¹) ∧
        ∀ (i : Fin n) (γ : C(Circle, L.toLink.complement)),
          (∀ t : ℝ, (γ (Circle.exp t) : sphere (0 : E4) 1) = T i (t, 1)) →
          ∀ k, e i = ReshetikhinTuraev.Component.mk w k →
          ∀ Ψ : FundamentalGroup L.toLink.complement x →* G,
            FundamentalGroup.KillsLoop Ψ γ ↔
              Ψ (θ (PresentedGroup.mk _ (Dichromatic.loopWord w k))) = 1)
    (x : W) :
    Nat.card (FundamentalGroup W x →* G) = Nat.card {ψ : Fin N → G //
      (∀ k, FreeGroup.lift ψ (Braid.artinWordEquiv w (FreeGroup.of k)) = ψ k) ∧
        (∀ k, ReshetikhinTuraev.Component.mk w k ∈ e '' d ∨ ψ k = 1) ∧
          ∀ k, FreeGroup.lift ψ (Dichromatic.loopWord w k) = 1} := by
  obtain ⟨T, c, ε, hS, hd, hlk, hcount⟩ := h.exists_natCard_hom hb hE
  have hd' := fun i hi => (hd i hi).2
  obtain ⟨T', hToff, hTpair, hText, -, hTlk, hnull⟩ :=
    exists_twist_nullhomotopic_parallel T hS hd'
  obtain ⟨F, hF, hFsurj, hFmer, hFfac⟩ := exists_complementToHollowBall.{0} T hS hd'
  obtain ⟨x₀⟩ := nonempty_complement_of_tube T
  obtain ⟨θ, hmer, hpar⟩ := hgroup T' (fun i => by
    by_cases hi : i ∈ d
    · rw [hTlk i hi, (hd i hi).1]
    · rw [hTpair i hi, hlk i hi]) x₀
  let par : Fin n → C(Circle, L.toLink.complement) := fun i =>
    ⟨fun a => ⟨attachingMap T' i (a, ⟨1, by simp⟩),
        T'.mem_complement i _ one_ne_zero⟩,
      ((continuous_attachingMap T' i).comp (continuous_id.prodMk
        (continuous_const (y := (⟨1, by simp⟩ : closedBall (0 : ℂ) 1))))).subtype_mk
          fun a => T'.mem_complement i _ one_ne_zero⟩
  have hpart : ∀ i (t : ℝ), (par i (Circle.exp t) : sphere (0 : E4) 1) = T' i (t, 1) :=
    fun i t => (attachingMap_exp T' i t _).trans rfl
  rw [hcount (fun i => F.comp (par i)) (fun i hi t => by
    rw [ContinuousMap.comp_apply, hF (par i (Circle.exp t)) (by
      rw [hpart, ← hText]; exact T'.apply_one_mem_exterior i t), hpart, hToff i hi]) G (F x₀) x]
  have hslot : ∀ k, ∃ i, e i = ReshetikhinTuraev.Component.mk w k := fun k => he.2 _
  have hundotted : ∀ {i k}, e i = ReshetikhinTuraev.Component.mk w k →
      (ReshetikhinTuraev.Component.mk w k ∈ e '' d ↔ i ∈ d) := fun {i k} hik => by
    rw [← hik, he.1.mem_set_image]
  -- a labelling fixed by the word and a homomorphism from the presented group
  have hrel : ∀ ψ : Fin N → G,
      (∀ k, FreeGroup.lift ψ (Braid.artinWordEquiv w (FreeGroup.of k)) = ψ k) ↔
        ∀ r ∈ range (Braid.artinRelator w), FreeGroup.lift ψ r = 1 := fun ψ => by
    rw [forall_mem_range]
    refine forall_congr' fun k => ?_
    rw [Braid.artinRelator, map_mul, map_inv, FreeGroup.lift_apply_of, inv_mul_eq_one, eq_comm]
  let Φ : {f : FundamentalGroup (hollowBall (c '' d) ε) (F x₀) →* G //
      ∀ i ∉ d, FundamentalGroup.KillsLoop f (F.comp (par i))} → (Fin N → G) := fun f k =>
    f.1 (FundamentalGroup.map F x₀ (θ (PresentedGroup.of k)))
  have hΦ : ∀ f g, FreeGroup.lift (Φ f) g =
      f.1 (FundamentalGroup.map F x₀ (θ (PresentedGroup.mk _ g))) := fun f g =>
    (DFunLike.congr_fun (FreeGroup.ext_hom (((f.1.comp (FundamentalGroup.map F x₀)).comp
      θ.toMonoidHom).comp (PresentedGroup.mk (range (Braid.artinRelator w))))
        (FreeGroup.lift (Φ f)) fun k => by simp [Φ, PresentedGroup.of]) g).symm
  refine Nat.card_eq_of_bijective (fun f => ⟨Φ f, ?_, fun k => ?_, fun k => ?_⟩)
    ⟨fun f f' hff => ?_, fun ψ => ?_⟩
  · refine (hrel _).2 fun r hr => ?_
    rw [hΦ, PresentedGroup.one_of_mem hr, map_one, map_one, map_one]
  · obtain ⟨i, hik⟩ := hslot k
    refine or_iff_not_imp_left.2 fun hk => inv_eq_one.1 ?_
    rw [← map_inv, ← map_inv, hFmer i (fun hi => hk ((hundotted hik).2 hi)) x₀ _ (hmer i k hik),
      map_one]
  · obtain ⟨i, hik⟩ := hslot k
    rw [hΦ]
    refine (hpar i (par i) (hpart i) k hik (f.1.comp (FundamentalGroup.map F x₀))).1 ?_
    refine FundamentalGroup.KillsLoop.comp_map F ?_
    by_cases hi : i ∈ d
    · exact (FundamentalGroup.killsLoop_of_nullhomotopic _
        (hnull F hF i hi (par i) (hpart i)))
    · exact f.2 i hi
  · refine Subtype.ext (MonoidHom.ext fun y => ?_)
    obtain ⟨z, rfl⟩ := hFsurj x₀ y
    obtain ⟨g, rfl⟩ := θ.surjective z
    obtain ⟨g, rfl⟩ := PresentedGroup.mk_surjective _ g
    rw [← hΦ, ← hΦ, show Φ f = Φ f' from congrArg Subtype.val hff]
  · obtain ⟨ψ, hfix, hfree, hloop⟩ := ψ
    let Ψ : FundamentalGroup L.toLink.complement x₀ →* G :=
      (PresentedGroup.toGroup ((hrel ψ).1 hfix)).comp θ.symm.toMonoidHom
    have hΨ : ∀ g, Ψ (θ (PresentedGroup.mk _ g)) = FreeGroup.lift ψ g := fun g => by
      show PresentedGroup.toGroup ((hrel ψ).1 hfix) (θ.symm (θ _)) = _
      rw [θ.symm_apply_apply]
      exact DFunLike.congr_fun (FreeGroup.ext_hom ((PresentedGroup.toGroup ((hrel ψ).1 hfix)).comp
        (PresentedGroup.mk (range (Braid.artinRelator w)))) (FreeGroup.lift ψ) fun k => by
          exact (PresentedGroup.toGroup.of ((hrel ψ).1 hfix)).trans FreeGroup.lift_apply_of.symm) g
    obtain ⟨f, hf⟩ := hFfac G x₀ Ψ (fun i hi g hg => by
      obtain ⟨k, hk⟩ := Quotient.exists_rep (e i)
      have hik : e i = ReshetikhinTuraev.Component.mk w k := hk.symm
      obtain ⟨u, rfl⟩ := (hmer i k hik).exists_conj hg
      rw [map_mul, map_mul, map_inv, map_inv, PresentedGroup.of, hΨ, FreeGroup.lift_apply_of,
        (hfree k).resolve_left fun hm => hi ((hundotted hik).1 hm), inv_one, mul_one,
        mul_inv_cancel])
    refine ⟨⟨f, fun i hi => ?_⟩, Subtype.ext (funext fun k => ?_)⟩
    · obtain ⟨k, hk⟩ := Quotient.exists_rep (e i)
      have hik : e i = ReshetikhinTuraev.Component.mk w k := hk.symm
      have hkill : FundamentalGroup.KillsLoop (f.comp (FundamentalGroup.map F x₀)) (par i) := by
        rw [hf]
        exact (hpar i (par i) (hpart i) k hik Ψ).2 ((hΨ _).trans (hloop k))
      have := hS.pathConnectedSpace_hollowBall
      have : SimplyConnectedSpace (sphere (0 : E4) 1) :=
        EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
      have : PathConnectedSpace L.toLink.complement := isPathConnected_iff_pathConnectedSpace.1
        (L.toLink.complementOf_univ ▸ T.isPathConnected_complementOf Finset.univ)
      exact hkill.of_comp_map F
    · show f (FundamentalGroup.map F x₀ (θ (PresentedGroup.of k))) = ψ k
      rw [← MonoidHom.comp_apply, hf, PresentedGroup.of, hΨ, FreeGroup.lift_apply_of]

end Kirby

end
