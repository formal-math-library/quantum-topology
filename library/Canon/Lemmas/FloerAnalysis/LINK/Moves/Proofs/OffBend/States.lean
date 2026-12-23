/-
Axes of placed diagrams drawn on one fixed parametrisation of the frontier.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.AxesExist
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.OffBend.Arcs
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.PlacedMoves
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.SurfaceFlow
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Family

/-!
# Drawn axes

The diagrams met on the way of moving the axes of a placed diagram off circles live on different
surfaces, all identified with the frontier of the side.  Their marks and axes are drawn on the
surface of the first one.  By pushing the marks, which changes the link by an isotopy only, the
marks avoid any given set with dense complement.

This is bookkeeping of the proof that axes are moved off a bend.

## Main definitions

* `FloerAnalysis.Link.IsDrawn`: a placed diagram that is reached has these marks and axes.

## Main results

* `FloerAnalysis.Link.exists_isDrawn`: the first drawing, marks off a given set.
-/

open Set Function Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

open Canon MOV

variable {M : Canon.ClosedOrientedManifold 3} {r : ℕ}

/-- A member of a family of diffeomorphisms from the identity preserves orientation. -/
private theorem isOrientationPreserving_of_family {Φ : ℝ → M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier}
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M.carrier => Φ p.1 p.2)
    (h0 : ∀ x, Φ 0 x = x) :
    IsOrientationPreserving M.orientation M.orientation (Φ 1) := fun x => by
  have : IsManifold (𝓡 3) 1 M.carrier := IsManifold.of_le (n := ∞) (by simp)
  refine preservesOrientation_family (f := fun z : ℝ × M.carrier => Φ z.1 z.2)
    (fun t => (hΦ.of_le (by simp)).contMDiffAt)
    (fun t => bijective_differential ((Φ t).isLocalDiffeomorph x) (by simp)) _ M.orientation ?_
  rw [show (fun v => Φ ((0, x) : ℝ × M.carrier).1 v) = id from funext h0,
    show Φ ((0, x) : ℝ × M.carrier).1 ((0, x) : ℝ × M.carrier).2 = id x from h0 x]
  exact isOrientationPreserving_id M.orientation x

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]

/-- A diagram placed at `U` for an isotopic link is reached from `X` whose further points,
basepoints and axes, drawn on `S` by the identification over `e₀`, are `x`, `y`, `ξ` and `η`. -/
def IsDrawn (X : OnComponents r) (L₀ : Knot.Link (𝓡 3) M.carrier r) (U : Set M.carrier)
    (e₀ : S → M.carrier) {k : ℕ} (π : Equiv.Perm (Fin k)) (x y : Fin k → S)
    (ξ η : Fin k → ℂ → S) : Prop :=
  ∃ (Q : LinkPointed k) (comp : Fin k → Fin r) (L : Knot.Link (𝓡 3) M.carrier r)
    (e : Q.D.Surface → M.carrier) (φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.D.Surface),
    LeadsTo X ⟨k, Q, comp⟩ ∧ L₀.IsotopicB L ∧ Q.IsPlacedFor L comp U e ∧
      IsOrientationPreservingOn φ univ ∧ (∀ p, e (φ p) = e₀ p) ∧ φ ∘ x = Q.z ∧ φ ∘ y = Q.w ∧
      IsAxes Q.z Q.w (⋃ j, range (Q.D.lower j)) (fun i => φ ∘ ξ i) ∧
      IsAxes Q.w (Q.z ∘ π) (⋃ j, range (Q.D.upper j)) fun i => φ ∘ η i

/-- Both families of drawn axes are axes. -/
theorem IsDrawn.isAxes {X : OnComponents r} {L₀ : Knot.Link (𝓡 3) M.carrier r} {U : Set M.carrier}
    {e₀ : S → M.carrier} {k : ℕ} {π : Equiv.Perm (Fin k)} {x y : Fin k → S}
    {ξ η : Fin k → ℂ → S} (h : IsDrawn X L₀ U e₀ π x y ξ η) :
    IsAxes x y ∅ ξ ∧ IsAxes y (x ∘ π) ∅ η := by
  obtain ⟨Q, comp, L, e, φ, -, -, -, hφ, -, hx, hy, hξ, hη⟩ := h
  have hs : IsOrientationPreservingOn φ.symm univ := fun q _ =>
    BP.det_mfderiv_symm_pos φ (fun p => hφ p (mem_univ p)) q
  have hx' : φ.symm ∘ Q.z = x := funext fun i => by
    rw [← hx, comp_apply, comp_apply, φ.symm_apply_apply]
  have hy' : φ.symm ∘ Q.w = y := funext fun i => by
    rw [← hy, comp_apply, comp_apply, φ.symm_apply_apply]
  have hc : ∀ ζ : Fin k → ℂ → S, (fun i => φ.symm ∘ φ ∘ ζ i) = ζ := fun ζ =>
    funext fun i => funext fun z => φ.symm_apply_apply _
  refine ⟨?_, ?_⟩
  · have h1 := (hξ.map φ.symm hs).mono (empty_subset _)
    rwa [hx', hy', hc] at h1
  · have h1 := (hη.map φ.symm hs).mono (empty_subset _)
    rwa [show φ.symm ∘ (Q.z ∘ π) = x ∘ π from congrArg (· ∘ π) hx', hy', hc] at h1

variable {k : ℕ} {P : LinkPointed k} {L : Knot.Link (𝓡 3) M.carrier r} {comp : Fin k → Fin r}
  {U : Set M.carrier} {e : P.D.Surface → M.carrier}

/-- A finite set of points is pushed off a set with dense complement, the link moving by an
isotopy. -/
private theorem exists_push (h : P.IsPlacedFor L comp U e) {C : Set P.D.Surface}
    (hd : Dense Cᶜ) (F : Finset P.D.Surface) :
    ∃ (H : P.D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ P.D.Surface) (L' : Knot.Link (𝓡 3) M.carrier r),
      IsOrientationPreservingOn H univ ∧ L.IsotopicB L' ∧ P.IsPlacedFor L' comp U (e ∘ H) ∧
        ∀ p ∈ F, H p ∉ C := by
  classical
  induction F using Finset.induction with
  | empty =>
    exact ⟨Diffeomorph.refl _ _ _, L, fun p _ =>
      (BP.isPointedDiffeomorphism_refl P.D).1 p (mem_univ p), Knot.Link.IsotopicB.refl L, h,
      fun p hp => absurd hp (Finset.notMem_empty p)⟩
  | @insert a F ha ih =>
    obtain ⟨H, L', hH, hiso, hpl, hoff⟩ := ih
    set W : Set P.D.Surface := (H '' (F : Set P.D.Surface))ᶜ
    have hW : W ∈ 𝓝 (H a) := (F.finite_toSet.image H).isClosed.isOpen_compl.mem_nhds
      fun ⟨p, hp, hpa⟩ => ha (H.injective hpa ▸ hp)
    obtain ⟨ψ, O, hψ, hO, hψ0, hψW⟩ := BP.exists_disc_within (H a) hW
    have hO' : ball (0 : ℂ) 2 ⊆ O := ball_subset_closedBall.trans hO
    obtain ⟨_, hvC, v, hv, rfl⟩ := hd.exists_mem_open
      (hψ.isOpen_image isOpen_ball ((ball_subset_ball one_le_two).trans hO'))
      ⟨ψ 0, mem_image_of_mem ψ (mem_ball_self one_pos)⟩
    rw [mem_ball_zero_iff] at hv
    obtain ⟨Θ, τ, hΘ, -, -, -, hτ1, -, hev⟩ := Manifold.exists_supportedFamily_extending
      (f := fun s (z : ℂ) => z + s • v) (W := univ) (V := ∅) (isCompact_singleton (x := (0 : ℂ)))
      isOpen_univ (subset_univ _)
      (contDiff_snd.add (contDiff_fst.smul contDiff_const)).contDiffOn (fun z _ => by simp)
      (isOpen_ball (x := (0 : ℂ)) (ε := 2)) isOpen_empty (fun s z hz => hz.1.elim)
      (fun s _ => injOn_singleton _ _)
      (fun s _ z _ => by
        rw [fderiv_add_const, fderiv_fun_id]
        exact bijective_id)
      (fun s hs z hz => Or.inl (by
        rw [mem_singleton_iff.1 hz, mem_ball_zero_iff, zero_add, norm_smul,
          Real.norm_of_nonneg hs.1]
        nlinarith [norm_nonneg v, hs.2]))
    have hψ2 : BP.IsDisc ψ (ball (0 : ℂ) 2) :=
      ⟨isOpen_ball, hψ.contMDiffOn.mono hO', hψ.injOn.mono hO', fun z hz => hψ.det_pos z (hO' hz)⟩
    obtain ⟨g, Φ, hg, hgψ, hgfix, hΦ, hΦ0, hΦU, hΦe⟩ := exists_ambientIsotopy hpl.isSide
      h.isEmbedding
      h.contMDiff h.injective_mfderiv h.range_eq hψ2 hΘ
    refine ⟨H.trans g, L'.mapDiffeo (Φ 1), fun p _ => ?_,
      hiso.trans (isotopicB_mapDiffeo_of_family L' hΦ hΦ0), ?_, fun p hp => ?_⟩
    · exact BP.det_mfderiv_comp_pos (f := H) (g := g) (H.contMDiff.mdifferentiable (by simp) p)
        (g.contMDiff.mdifferentiable (by simp) _) (hH p (mem_univ p)) (hg _ (mem_univ _))
    · have h1 := hpl.mapDiffeo (Φ 1) (isOrientationPreserving_of_family hΦ hΦ0)
      rwa [hΦU 1, show (Φ 1 : M.carrier → M.carrier) ∘ (e ∘ H) = e ∘ (H.trans g) from
        funext fun p => hΦe (H p)] at h1
    · show g (H p) ∉ C
      rcases Finset.mem_insert.1 hp with rfl | hp
      · rw [← hψ0, hgψ 0 (mem_ball_self two_pos),
          (eventually_nhdsSet_iff_forall.1 hev 0 rfl).self_of_nhds 1, hτ1, one_smul, zero_add]
        exact hvC
      · rw [hgfix _ fun hm => hψW (image_mono ball_subset_closedBall hm) (mem_image_of_mem H hp)]
        exact hoff p hp

/-- **The first drawing.**  A placed diagram is drawn on its own surface with the marks off any
set with dense complement. -/
theorem exists_isDrawn (h : P.IsPlacedFor L comp U e) {C : Set P.D.Surface} (hd : Dense Cᶜ) :
    ∃ (π : Equiv.Perm (Fin k)) (x y : Fin k → P.D.Surface) (ξ η : Fin k → ℂ → P.D.Surface),
      IsDrawn ⟨k, P, comp⟩ L U e π x y ξ η ∧ Disjoint (range x ∪ range y) C := by
  classical
  obtain ⟨H, L', hH, hiso, hpl, hoff⟩ := exists_push h hd
    (Finset.univ.image P.z ∪ Finset.univ.image P.w)
  obtain ⟨ξ, hξ⟩ := hpl.exists_lowerAxes
  obtain ⟨π, η, -, hη⟩ := hpl.exists_upperAxes
  have hc : ∀ ζ : Fin k → ℂ → P.D.Surface, (fun i => H.symm ∘ H ∘ ζ i) = ζ := fun ζ =>
    funext fun i => funext fun z => H.symm_apply_apply _
  refine ⟨π, H ∘ P.z, H ∘ P.w, fun i => H ∘ ξ i, fun i => H ∘ η i,
    ⟨P, comp, L', e ∘ H, H.symm, .refl, hiso, hpl, fun q _ =>
      BP.det_mfderiv_symm_pos H (fun p => hH p (mem_univ p)) q,
      fun p => congrArg e (H.apply_symm_apply p),
      funext fun i => H.symm_apply_apply _, funext fun i => H.symm_apply_apply _,
      (hc ξ).symm ▸ hξ, (hc η).symm ▸ hη⟩, disjoint_left.2 ?_⟩
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> exact hoff _ (by simp)

end FloerAnalysis.Link

end
