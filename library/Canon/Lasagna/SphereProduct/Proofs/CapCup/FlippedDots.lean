/-
Isomorphisms that reverse components of a drawn link keep the dots.
-/
import Canon.Bridge.Proofs.Lasagna.Flips.Tube
import Canon.Bridge.Proofs.Lasagna.Flips.TubularDot
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.HandleValue
import Canon.Lasagna.SphereProduct.Proofs.CapCup.VerticalTube
import Canon.Lemmas.Diagram.PlaneNatural
import Canon.Lemmas.FurtherNotions.Models.Discs.DottedCylinders

/-!
# Flips keep dots

Let an isomorphism between the homologies of the vertical mirror of a drawn link and of that of the
link with some components reversed commute, up to one sign for each cobordism, with the shells of
cobordisms that have the same points.  A component with a small handle has the same points for both
directions, and its shell acts as twice the dot, so the isomorphism carries the dot on a component
to the dot on the same component, up to a sign.

## Main result

* `StatementNotions.flip_dotMap`: flips keep dots.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function
open Lasagna

noncomputable section

namespace StatementNotions

attribute [local instance] optionOrder

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {K : SphereLink} {r : ℝ} {C : Diagram (fun _ : Unit => K) K}

/-- Parallels at rest sweep the cylinder over their link. -/
theorem carrier_eq_cone_of_rest {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m}
    {T : Knot.Tube L} {σ : Type} {cmp : σ → Fin m} {place : σ → ℂ} {dir : σ → ℝ}
    (hK : Shape.IsPlaced T K cmp place dir) (hr : r < 1)
    (hC : C.surface.HasShape T (Shape.motionShape cmp dir (fun b _ => place b) r fun _ => 0)) :
    C.surface.carrier = K.cone r := by
  have hmot : Shape.IsMotion cmp dir fun b (_ : ℝ) => place b :=
    ⟨fun _ => contDiff_const, hK.dir_sq, fun b b' _ _ e e' => hK.place_injective b b' e e'⟩
  ext y
  rw [hC.carrier_eq, Shape.mem_carrier_motionShape hmot hr contDiff_const]
  constructor
  · rintro ⟨b, ρ, hρ, t, rfl⟩
    exact ⟨_, hK.carrier_eq ▸ ⟨b, t, rfl⟩, ρ, hρ, rfl⟩
  · rintro ⟨q, hq, ρ, hρ, rfl⟩
    rw [hK.carrier_eq] at hq
    obtain ⟨b, t, rfl⟩ := hq
    exact ⟨b, ρ, hρ, t, rfl⟩

/-- **Collared diagrams in the cone over a tube of space are shells of cobordisms.** -/
theorem exists_isShellOf {m n n' : ℕ} {M : Knot.Link (𝓡 3) E3 m} {T : Knot.Tube M}
    {K' : SphereLink} {E : Diagram (fun _ : Unit => K) K'} (hE : E.IsTubularShell T.toSphere)
    {X : Knot.Link (𝓡 3) E3 n} {Y : Knot.Link (𝓡 3) E3 n'} (hK : IsVerticalMirror K X)
    (hK' : IsVerticalMirror K' Y) : ∃ S : Knot.LinkCobordism X Y, E.IsShellOf S := by
  obtain ⟨δ, hδ, hin⟩ := hE.collar_in
  obtain ⟨δ', hδ', hout⟩ := hE.collar_out
  refine Diagram.IsShellOf.exists_of_collars hK hK' E hE.ball_eq (fun y hy h => ?_)
    (lt_min hδ hδ') (fun p ρ hρ => hin p ρ ⟨hρ.1, hρ.2.trans (by gcongr; exact min_le_left _ _)⟩)
    fun p ρ hρ => hout p ρ ⟨le_trans (by gcongr; exact min_le_right _ _) hρ.1, hρ.2⟩
  have hn : ‖y‖ ≠ 0 := fun h0 => by
    linarith [(Diagram.norm_mem_of_mem_carrier hE.ball_eq hy).1.1]
  obtain ⟨i, t, z, -, e⟩ := hE.mem_tube y hy
  exact Knot.stereoInv_apply_three_ne_one (T i (t, z)) (mul_left_cancel₀ hn
    ((congrArg (fun v : E4 => v 3) e).symm.trans (h.trans (mul_one _).symm)))

/-- Shells with the same points, between links with the same points, are shells of cobordisms with
the same points. -/
theorem carrier_eq_of_isShellOf {n n' l l' : ℕ} {X : Knot.Link (𝓡 3) E3 n}
    {Y : Knot.Link (𝓡 3) E3 n'} {X' : Knot.Link (𝓡 3) E3 l} {Y' : Knot.Link (𝓡 3) E3 l'}
    {S : Knot.LinkCobordism X Y} {S' : Knot.LinkCobordism X' Y'} {L M L' M' : SphereLink}
    {E : Diagram (fun _ : Unit => L) M} {E' : Diagram (fun _ : Unit => L') M'}
    (hE : E.IsShellOf S) (hE' : E'.IsShellOf S') (h : E'.surface.carrier = E.surface.carrier)
    (hX : X'.carrier = X.carrier) (hY : Y'.carrier = Y.carrier) : S'.carrier = S.carrier := by
  have key : ∀ {A B : Set (E3 × ℝ)}, (∀ q ∈ A, 0 ≤ q.2) → (∀ q ∈ B, 0 ≤ q.2) →
      shellPoint '' A ⊆ shellPoint '' B → A ⊆ B := fun hA hB hsub q hq => by
    obtain ⟨q', hq', e⟩ := hsub (mem_image_of_mem _ hq)
    rwa [← shellSource_shellPoint (q := q) (by linarith [hA q hq]), ← e,
      shellSource_shellPoint (by linarith [hB q' hq'])]
  have hs := hE'.2.symm.trans (h.trans hE.2)
  exact carrier_eq_of_surface_eq S S' hX hY (Subset.antisymm
    (key (fun q hq => hq.2.1) (fun q hq => hq.2.1) hs.subset)
    (key (fun q hq => hq.2.1) (fun q hq => hq.2.1) hs.symm.subset))

/-- **Flips keep dots.**  Let `Θ` map the homology of the vertical mirror of a drawn link to that of
the link with some components reversed, and commute up to signs with the shells of cobordisms from
the link to itself that have the same points.  Then it carries the dot on a component to the dot on
the same component, up to a sign. -/
theorem flip_dotMap {k : Type} [Field k] [CharZero k] {A : Theory.{0} k 2} (hA : A.IsKhRTwo)
    {x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)} (hx : A.IsDot x) {X : DrawnRecord}
    {a : Fin X.frame.n → Bool} {K' : SphereLink} (hK : IsVerticalMirror K X.link)
    (hK' : IsVerticalMirror K' (X.flipRecord a).link)
    (Θ : (⨁ p, A.space K p) →ₗ[k] ⨁ p, A.space K' p)
    (hΘ : ∀ (S : Knot.LinkCobordism X.link X.link)
      (S' : Knot.LinkCobordism (X.flipRecord a).link (X.flipRecord a).link)
      (E : Diagram (fun _ : Unit => K) K) (E' : Diagram (fun _ : Unit => K') K'),
      S'.carrier = S.carrier → E.IsShellOf S → E'.IsShellOf S' →
        ∃ s : k, (s = 1 ∨ s = -1) ∧ ∀ v, A.totalMap E' (Θ v) = s • Θ (A.totalMap E v))
    {r' : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hr' : r' ∈ Ioo (0 : ℝ) 1)
    {C' : Diagram (fun _ : Unit => K') K'}
    (hb : ∀ p ∈ closedBall (0 : E4) 1, (C.ball ()).toFun p = r • p)
    (hb' : ∀ p ∈ closedBall (0 : E4) 1, (C'.ball ()).toFun p = r' • p)
    (hc : C.surface.carrier = K.cone r) (hc' : C'.surface.carrier = K'.cone r')
    {F : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K) K}
    {F' : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K') K'}
    (hF : C.IsDottedOn F) (hF' : C'.IsDottedOn F') (i : Fin X.frame.n)
    (h0 : ∃ t : ℝ, 0 < t ∧ ∃ s, (F.ball none).toFun 0 = t • (X.link.mirror.toSphere i s : E4))
    (h0' : ∃ t : ℝ, 0 < t ∧ ∃ s, (F'.ball none).toFun 0 = t • (X.link.mirror.toSphere i s : E4)) :
    ∃ s : k, (s = 1 ∨ s = -1) ∧ ∀ v, Θ (A.dotMap F x v) = s • A.dotMap F' x (Θ v) := by
  obtain ⟨T, hT⟩ := exists_verticalTube X.link.mirror X.frame.isProjectionOf.mirror.deriv_horizontal
  have hP := isPlaced_of_isVerticalMirror hT (a := fun _ => false) (fun _ _ => rfl) hK
  have hP' := isPlaced_of_isVerticalMirror hT (a := a) (fun _ _ => rfl) hK'
  obtain ⟨Z, hZ⟩ := Theory.exists_tubularDot hA.ignoresFraming T.toSphere id (fun _ => 0)
    (by simp) (by simp) (fun _ _ h _ => h) i x 2 fun U hU =>
      Theory.of_evaluate_standardHandle hA.hasUnlinkValues hx U
        (hU.trans FoamCat.KirbyColour.flatHandle_eq_carrier)
  obtain ⟨I, G, E, ρ, t, hIb, hI, hG, hρ, hGc, hE, hEZ, hm⟩ := hZ _ K hP
  obtain ⟨I', G', E', ρ', t', hIb', hI', hG', hρ', hGc', hE', hEZ', hm'⟩ := hZ _ K' hP'
  obtain ⟨S, hS⟩ := exists_isShellOf hE hK hK
  obtain ⟨S', hS'⟩ := exists_isShellOf hE' hK' hK'
  have hcar : K'.carrier = K.carrier := hP'.carrier_eq.trans hP.carrier_eq.symm
  have hlink := hK.link_carrier_eq hK' hcar
  obtain ⟨s, hs, hsq⟩ := hΘ S S' E E'
    (carrier_eq_of_isShellOf hS hS' (hEZ'.trans hEZ.symm) hlink hlink) hS hS'
  -- the dots of the handled component
  have h2 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hdot : ∀ {dir : Fin X.frame.n → ℝ} {J : SphereLink}
      (_ : Shape.IsPlaced T.toSphere J id (fun _ => 0) dir) {r : ℝ} (_ : r ∈ Ioo (0 : ℝ) 1)
      {C D : Diagram (fun _ : Unit => J) J}
      {F G : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => J) J} {ρ t : ℝ}
      (_ : ∀ p ∈ closedBall (0 : E4) 1, (C.ball ()).toFun p = r • p)
      (_ : C.surface.carrier = J.cone r) (_ : C.IsDottedOn F)
      (_ : ∃ t : ℝ, 0 < t ∧ ∃ s, (F.ball none).toFun 0 = t • (X.link.mirror.toSphere i s : E4))
      (_ : ∀ q, (D.ball ()).toFun q = (1 / 2 : ℝ) • q)
      (_ : D.surface.HasShape T.toSphere
        (Shape.motionShape id dir (fun _ _ => 0) (1 / 2) fun _ => 0)) (_ : D.IsDottedOn G)
      (_ : ρ ∈ Ioo (1 / 2) 1) (_ : (G.ball none).toFun 0 = shellMap T.toSphere i (ρ, t, 0)),
      A.dotMap F x = A.dotMap G x := by
    intro dir J hJ r hr C D F G ρ t hb hc hF h0 hD hDs hG hρ hGc
    have hDc := carrier_eq_cone_of_rest hJ h2.2 hDs
    have hcore : ∀ s, T.toSphere i (s, 0) = X.link.mirror.toSphere i s := T.toSphere.core i
    obtain ⟨u, hu, w, hw⟩ := h0
    refine dotMap_eq_of_cylinders A (hA.ignoresFraming J) hr h2 hb (fun q _ => hD q) hc hDc hF hG
      (W := range (X.link.mirror.toSphere i))
      (isPreconnected_range (X.link.mirror.toSphere.contMDiff i).continuous) ?_
      ⟨u, hu, _, ⟨w, rfl⟩, hw⟩ ⟨ρ, h2.1.trans hρ.1, _, ⟨t, rfl⟩, ?_⟩ x
    · rintro _ ⟨s, rfl⟩
      exact hJ.carrier_eq ▸ ⟨i, s, (hcore s).symm⟩
    · rw [hGc, ← hcore]
      rfl
  have h2k : (2 : k) ≠ 0 := two_ne_zero
  refine ⟨s, hs, fun v => ?_⟩
  have hv := hsq v
  rw [hm, hm', LinearMap.smul_apply, LinearMap.smul_apply, map_smul, smul_comm s] at hv
  rw [hdot hP hr hb hc hF h0 hIb hI hG hρ hGc, hdot hP' hr' hb' hc' hF' h0' hIb' hI' hG' hρ' hGc',
    smul_right_injective _ h2k hv, smul_smul]
  rcases hs with rfl | rfl <;> simp

end StatementNotions

end
