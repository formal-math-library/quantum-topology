/-
The group of an oriented cusped hyperbolic three-manifold lifts to `SL(2, ℂ)`.
-/
import Canon.Lemmas.FiniteTypeFoundations.SpinLift.Coherence
import Canon.Lemmas.FiniteTypeFoundations.SpinLift.Signs
import Canon.Lemmas.Hyperbolic.LiftedHolonomy
import Canon.Lemmas.Hyperbolic.SiteCells.CuspSites
import Canon.Lemmas.Hyperbolic.GluingCusps
import Canon.Hyperbolic.SimplexSign

/-!
# A lift to spins

A potential of the signed transitions assigns to every tetrahedron a spin that carries the frame
of one of them to its frame. On the translates of that one it gives matrices of `SL(2, ℂ)`, and
as the transitions are equivariant these form a homomorphism.

## Main results

* `FiniteTypeFoundations.SpinLift.exists_lift_of_action`
* `FiniteTypeFoundations.SpinLift.exists_lift_SL2`
-/

noncomputable section

open Filter Topology Set
open Hyperbolic Hyperbolic.SiteCells Hyperbolic.SiteCells.Sites Hyperbolic.CompleteStructure
open scoped MatrixGroups Pointwise

namespace FiniteTypeFoundations.SpinLift

variable {ι : Type*} {S : Sites ι}

/-- All tetrahedra are joined by neighbours. -/
theorem exists_steps (C : S.Centres) (T₀ T : S.Tetrahedron) :
    Relation.ReflTransGen (fun a b => ∃ k, Tetrahedron.neighbour C a k = b) T₀ T := by
  classical
  have := Subtype.preconnectedSpace (convex_future.isPreconnected)
  let P : future → Prop := fun x => ∃ U ∈ starAt C x.1,
    Relation.ReflTransGen (fun a b => ∃ k, Tetrahedron.neighbour C a k = b) T₀ U
  have hjoin : ∀ (x : future), ∀ U ∈ starAt C x.1, ∀ V ∈ starAt C x.1,
      Relation.ReflTransGen (fun a b => ∃ k, Tetrahedron.neighbour C a k = b) U V :=
    fun x U hU V hV => Relation.ReflTransGen.mono (fun _ _ h => h.2) _ _
      (isStepConnected_starAt C x.2 U hU V hV)
  have hconst : IsLocallyConstant P := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      (eventually_starAt_subset C x.2)] with z hz
    refine propext ⟨fun ⟨U, hU, h⟩ => ⟨U, hz hU, h⟩, fun ⟨U, hU, h⟩ => ?_⟩
    obtain ⟨V, hV⟩ := starAt_nonempty C z.2
    exact ⟨V, hV, h.trans (hjoin x U hU V (hz hV))⟩
  have hmem : ∀ U : S.Tetrahedron, ∃ x : future, U ∈ starAt C x.1 := fun U => by
    obtain ⟨hf, w, hw⟩ := U.isRep_positive C (u := fun _ => 1) fun _ => one_pos
    exact ⟨⟨_, hf⟩, hw.mem_coneOn⟩
  obtain ⟨x, hx⟩ := hmem T₀
  obtain ⟨y, hy⟩ := hmem T
  obtain ⟨U, hU, h⟩ : P y := hconst.apply_eq_of_preconnectedSpace x y ▸ ⟨T₀, hx, .refl⟩
  exact h.trans (hjoin y U hU T hy)

variable {G : Type*} [Group G] [MulAction G ι] [DecidableEq ι] (ρ : S.Action G)

/-- **An action by congruences lifts to `SL(2, ℂ)`.** -/
theorem exists_lift_of_action (lift : G → SL(2, ℂ)) (hrep : ∀ g, ρ.rep g = congruence (lift g)) :
    ∃ φ : G →* SL(2, ℂ), ∀ g, moebius (φ g) = moebius (lift g) := by
  classical
  obtain ⟨C, hC⟩ := ρ.nonempty_equivariant_centres
  have hor : ∀ g, 0 < LinearMap.det (ρ.rep g) := fun g => by
    rw [hrep]
    exact det_congruence_pos _
  obtain ⟨lab, hlab, hlabG, hsum⟩ := exists_labels ρ hC hor
  obtain ⟨Ψ', hΨ'⟩ := (isFlat_signedTransition hlab hsum).exists_potential
  have hne : ((1, 1, 0) : Space) ∈ future := ⟨one_pos, by simp [quad]⟩
  obtain ⟨T₀, -⟩ := starAt_nonempty C hne
  set Ψ : S.Tetrahedron → Cl := fun T => ((Ψ' T * (Ψ' T₀)⁻¹ : Clˣ) : Cl) with hΨdef
  have hΨ : ∀ T k, Ψ (Tetrahedron.neighbour C T k) =
      sgn (lab T k) • transition C T k * Ψ T := fun T k => by
    rw [hΨdef]
    dsimp only
    rw [hΨ', mul_assoc, Units.val_mul]
    rfl
  have hΨ₀ : Ψ T₀ = 1 := by rw [hΨdef]; simp
  have hnb : ∀ (T : S.Tetrahedron) k,
      (Tetrahedron.neighbour C T k).orientation C = -T.orientation C := fun T k =>
    Tetrahedron.orientation_neighbour C (Tetrahedron.neighbour_ne C T k)
      fun _ hj => Tetrahedron.neighbour_vertex C T hj
  let par : S.Tetrahedron → ZMod 2 := fun T =>
    if T.orientation C = T₀.orientation C then 0 else 1
  have htrans : ∀ T, Transports (par T) (Ψ T) (frame (centres C T₀)) (frame (centres C T)) := by
    intro T
    induction exists_steps C T₀ T with
    | refl =>
      simp only [par, if_true, hΨ₀]
      exact transports_one _
    | @tail a b _ hab ih =>
      obtain ⟨k, rfl⟩ := hab
      have hs : Transports 1 (sgn (lab a k) • transition C a k) (frame (centres C a))
          (frame (centres C (Tetrahedron.neighbour C a k))) := by
        have h := transports_transition C a k
        rcases (show sgn (lab a k) = 1 ∨ sgn (lab a k) = -1 from ite_eq_or_eq _ _ _) with e | e <;>
          rw [e]
        · rwa [one_smul]
        · rw [neg_one_smul]
          exact ⟨h.isPin.neg, fun i => by rw [neg_mul, h.mul_vec, ← smul_neg, ← mul_neg]⟩
      have hpar : 1 + par a = par (Tetrahedron.neighbour C a k) := by
        simp only [par, hnb]
        rcases orientation_eq_or C a with e | e <;> rcases orientation_eq_or C T₀ with e₀ | e₀ <;>
          simp [e, e₀, CharTwo.add_self_eq_zero]
      rw [hΨ, ← hpar]
      exact ih.trans hs
  have hcentres : ∀ g T, centres C (ρ.smulFlag g T) = congruence (lift g) ∘ centres C T :=
    fun g T => funext fun i => by
      show C.centre (g • T.vertex i.rev) = congruence (lift g) (C.centre (T.vertex i.rev))
      rw [hC g _ (T.isCell_vertex _), hrep]
  have hgood : ∀ T : S.Tetrahedron, IsGood (centres C T) := fun T =>
    ⟨(isBase_centres C T).1, (isBase_centres C T).2 0 (by decide)⟩
  -- the values at the translates of the first tetrahedron
  have hdiag : ∀ g, ∃ M, diag M = Ψ (ρ.smulFlag g T₀) ∧ moebius M = moebius (lift g) := by
    intro g
    have hp : par (ρ.smulFlag g T₀) = 0 := if_pos (ρ.orientation_smulFlag hC (hor g) T₀)
    have h1 := htrans (ρ.smulFlag g T₀)
    rw [hp] at h1
    have hL : Intertwines 0 (diag (lift g)) (congruence (lift g)) :=
      ⟨⟨_, rfl⟩, polar_congruence _, fun x hx => congruence_mem_future _ hx, fun x => by
        simp [sgn, diag_mul_vec]⟩
    have h2 : Transports 0 (diag (lift g)) (frame (centres C T₀))
        (frame (centres C (ρ.smulFlag g T₀))) := by
      rw [hcentres, hL.frame_comp (hgood T₀)]
      exact ⟨⟨_, rfl⟩, fun i => by simp [sgn, diag_mul_vec]⟩
    rcases h2.eq_or_eq_neg
      (isAdapted_frame (hgood T₀).linearIndependent (hgood T₀).future).isFrame.span_eq_top h1
      with e | e
    · exact ⟨lift g, e.symm, rfl⟩
    · exact ⟨-lift g, by rw [diag_neg, e], moebius_neg _⟩
  choose M hM hMm using hdiag
  have hconj : ∀ g T, Ψ (ρ.smulFlag g T) = diag (M g) * Ψ T := by
    intro g T
    induction exists_steps C T₀ T with
    | refl => rw [hΨ₀, mul_one, hM]
    | @tail a b _ hab ih =>
      obtain ⟨k, rfl⟩ := hab
      have hMg : congruence (M g) = congruence (lift g) := congruence_eq_of_moebius_eq (hMm g)
      rw [← ρ.neighbour_smulFlag, hΨ, hΨ, hlabG, ih, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
        ← mul_assoc, ← mul_assoc, diag_mul_transition C (M g) (by rw [hMg]; exact hcentres g a)
          (by rw [hMg, ρ.neighbour_smulFlag]; exact hcentres g _)
          (ρ.orientation_smulFlag hC (hor g) a)]
  refine ⟨⟨⟨M, diag_injective ?_⟩, fun g h => diag_injective ?_⟩, hMm⟩
  · rw [hM, ρ.one_smulFlag, hΨ₀, map_one]
  · show diag (M (g * h)) = diag (M g * M h)
    rw [hM, ρ.mul_smulFlag, hconj, ← hM, map_mul]

/-- **The group of an oriented cusped hyperbolic manifold lifts to `SL(2, ℂ)`.** -/
theorem exists_lift_SL2 {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
    (hΓ : S.IsOriented) {n : ℕ} {m l : Fin n → S.Γ} {g : Fin n → SL(2, ℂ)} {a b : Fin n → ℂ}
    (h : S.IsCuspCoordinates m l g a b) :
    ∃ φ : S.Γ →* SL(2, ℂ), ∀ γ, moebius (φ γ) = (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) := by
  classical
  let lift : S.Γ → SL(2, ℂ) := fun γ => (MonoidHom.mem_range.1 (hΓ γ.2)).choose
  have hlift : ∀ γ, moebius (lift γ) = (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) := fun γ =>
    (MonoidHom.mem_range.1 (hΓ γ.2)).choose_spec
  suffices H : ∃ φ : S.Γ →* SL(2, ℂ), ∀ γ, moebius (φ γ) = moebius (lift γ) by
    obtain ⟨φ, hφ⟩ := H
    exact ⟨φ, fun γ => (hφ γ).trans (hlift γ)⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨K, hK, hcov⟩ := h.exists_cover
    have hcov' : ∀ p, ∃ γ ∈ S.Γ, γ p ∈ K := fun p => (hcov p).imp fun γ hγ =>
      ⟨hγ.1, hγ.2.resolve_right fun hi => (mem_iUnion.1 hi).choose.elim0⟩
    exact exists_lift_of_action
      (pointSiteAction (hΓ := hΓ) (UpperHalfSpace.mk 0 1 one_pos) hK hcov') lift fun _ => rfl
  · exact exists_lift_of_action (cuspSiteAction (hΓ := hΓ) hn h) lift fun _ => rfl

end FiniteTypeFoundations.SpinLift

end
