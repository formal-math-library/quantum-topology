/-
The fundamental group of a closed manifold presented by a framed link with dots.
-/
import Canon.Bridge.Proofs.Kirby.Dotted.TraceGroup
import Canon.Lemmas.Kirby.SurgeryFilling

/-!
# The fundamental group of a presented closed manifold

A 4-manifold without boundary that is presented by a framed link with dots has the fundamental
group of the hollow ball of the dotted components with the parallels of the other components
killed.

## Main results

* `Kirby.Trace.nonempty_hollowBoundary`: a hollowed trace has a boundary point, so a presented
  manifold without boundary is closed up.
* `Kirby.IsDottedPresentation.exists_natCard_hom`: the homomorphisms from the fundamental group
  of a presented manifold without boundary, counted.
-/

open Set Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace Kirby

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- A hollowed trace has a boundary point. -/
theorem Trace.nonempty_hollowBoundary {m : ℕ}
    (t : Fin m → Circle × closedBall (0 : ℂ) 1 → sphere (0 : E4) 1) {S : Set ℂ} {ε : ℝ}
    (hS : IsDotConfiguration S ε)
    (ht : ∀ i p, ((t i p : sphere (0 : E4) 1) : E4) ∈ hollowBall S ε) :
    (Trace.hollowBoundary t S ε).Nonempty := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · let p : E4 := !₂[0, 0, 1, 0]
    have hp : ‖p‖ = 1 := by simp [p, EuclideanSpace.norm_eq, Fin.sum_univ_four]
    have hw : secondCoord p = 1 := by simp [secondCoord, p, Complex.ext_iff]
    refine ⟨ball t ⟨p, mem_closedBall_zero_iff.2 hp.le⟩, fun q hq => ?_,
      Or.inl (Or.inl ⟨⟨p, mem_sphere_zero_iff_norm.2 hp⟩, fun i => i.elim0, rfl⟩)⟩
    rw [ball_injective t hq]
    exact ⟨hp.le, fun a ha => by simpa [hw] using (hS.lt_norm_one_sub ha).le⟩
  · let q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 := (⟨0, by simp⟩, ⟨1, by simp⟩)
    exact ⟨handle t ⟨0, hm⟩ q, handle_mem_hollow ht _ q,
      Or.inl (Or.inr (mem_iUnion.2 ⟨⟨0, hm⟩, q, by simp [q], rfl⟩))⟩

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
  [ChartedSpace H W] [IsManifold I 1 W] {o : Manifold.Orientation I W}
  {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : E4) 1) n} {d : Set (Fin n)}

/-- **The fundamental group of a presented manifold without boundary**: a homomorphism from it is
a homomorphism from the group of the hollow ball that kills the parallels of the components
without a dot. -/
theorem IsDottedPresentation.exists_natCard_hom (h : IsDottedPresentation L d W o)
    (hb : I.boundary W = ∅) (hE : Module.finrank ℝ E = 4) :
    ∃ (T : Knot.Tube L.toLink) (c : Fin n → ℂ) (ε : ℝ),
      IsDotConfiguration (c '' d) ε ∧
      (∀ i ∈ d, L.framing i = 0 ∧ T i '' (univ ×ˢ closedBall (0 : ℂ) 1) =
        {x : sphere (0 : E4) 1 | ‖secondCoord x - c i‖ ≤ ε}) ∧
      (∀ i ∉ d, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i) ∧
      ∀ γ : Fin n → C(Circle, hollowBall (c '' d) ε),
        (∀ i ∉ d, ∀ θ : ℝ, (γ i (Circle.exp θ) : E4) = T i (θ, 1)) →
        ∀ (G : Type*) [Group G] (b : hollowBall (c '' d) ε) (x : W),
          Nat.card (FundamentalGroup W x →* G) =
            Nat.card {f : FundamentalGroup (hollowBall (c '' d) ε) b →* G //
              ∀ i ∉ d, FundamentalGroup.KillsLoop f (γ i)} := by
  obtain ⟨-, T, c, ε, m, f, hS, hf, hd, hlk, φ, g, η, hφ, -, -, -, -, -, -, hcase⟩ := h
  refine ⟨T, c, ε, hS, hd, hlk, fun γ hγ G _ b x => ?_⟩
  let t := fun j => attachingMap T (f j)
  have hfd : ∀ j, f j ∉ d := fun j => hf.subset (mem_range_self j)
  have ht : ∀ j p, ((t j p : sphere (0 : E4) 1) : E4) ∈ hollowBall (c '' d) ε := fun j p =>
    attachingMap_mem_hollowBall T (fun i hi => (hd i hi).2) (hfd j) p
  rcases hcase with ⟨-, hbd, -⟩ | ⟨-, S', ε', ψ, hS', hψ, hun, -, hin, hcopy⟩
  · obtain ⟨y, hy⟩ := Trace.nonempty_hollowBoundary t hS ht
    exact absurd (hb ▸ hbd.symm.subset ⟨⟨y, hy.1⟩, hy, rfl⟩) (notMem_empty (φ ⟨y, hy.1⟩))
  have := hS.pathConnectedSpace_hollowBall
  have := hS'.pathConnectedSpace_hollowBall
  have := Trace.pathConnectedSpace_hollow t (c '' d) ε ht
  have hmeet : (range φ ∩ range ψ).Nonempty := by
    have := hS'.pathConnectedSpace_hollowSphere
    obtain ⟨p⟩ := PathConnectedSpace.nonempty (X := hollowSphere S' ε')
    exact ⟨_, hin.symm.subset ⟨⟨p.1, p.2.1⟩, p.2, rfl⟩⟩
  have : PathConnectedSpace W := pathConnectedSpace_iff_univ.2 (hun ▸
    (isPathConnected_range hφ.continuous).union (isPathConnected_range hψ.continuous) hmeet)
  -- the attaching circles, and their slide to the parallels
  let att : Fin m → C(Circle, hollowBall (c '' d) ε) := fun j =>
    ⟨fun a => ⟨_, ht j (a, ⟨0, by simp⟩)⟩, (continuous_subtype_val.comp
      ((continuous_attachingMap T (f j)).comp (continuous_id.prodMk
        (continuous_const (y := (⟨0, by simp⟩ : closedBall (0 : ℂ) 1)))))).subtype_mk
          fun a => ht j (a, _)⟩
  have hhom : ∀ j, (att j).Homotopic (γ (f j)) := fun j => ⟨{
    toFun := fun z => ⟨_, ht j (z.2, ⟨((z.1 : ℝ) : ℂ), mem_closedBall_zero_iff.2 (by
      rw [Complex.norm_real, Real.norm_of_nonneg z.1.2.1]; exact z.1.2.2)⟩)⟩
    continuous_toFun := (continuous_subtype_val.comp ((continuous_attachingMap T (f j)).comp
      (continuous_snd.prodMk ((Complex.continuous_ofReal.comp
        (continuous_subtype_val.comp continuous_fst)).subtype_mk _)))).subtype_mk _
    map_zero_left := fun a => Subtype.ext (congrArg
      (fun q => ((t j (a, q) : sphere (0 : E4) 1) : E4))
      (Subtype.ext (by simp)))
    map_one_left := fun a => Subtype.ext (by
      obtain ⟨θ, rfl⟩ : ∃ θ, Circle.exp θ = a := ⟨_, Circle.exp_arg a⟩
      rw [hγ (f j) (hfd j) θ]
      exact congrArg Subtype.val ((attachingMap_exp T (f j) θ _).trans (by simp))) }⟩
  have hkill : ∀ φ' : FundamentalGroup (hollowBall (c '' d) ε) b →* G,
      (∀ i ∉ d, FundamentalGroup.KillsLoop φ' (γ i)) ↔
        ∀ j, FundamentalGroup.KillsLoop φ' (att j) := fun φ' =>
    ⟨fun hk j => (hk _ (hfd j)).of_homotopic (hhom j).symm, fun hk i hi => by
      obtain ⟨j, rfl⟩ : i ∈ range f := hf.symm ▸ hi
      exact (hk j).of_homotopic (hhom j)⟩
  rw [Nat.card_congr (Equiv.subtypeEquivRight hkill), ← Trace.natCard_hom_hollow ht
    (fun j => continuous_attachingMap T (f j))
    (fun i j p q hpq => ⟨f.injective (attachingMap_injective T _ _ p q hpq).1,
      (attachingMap_injective T _ _ p q hpq).2⟩) (att := att) (fun j a => rfl) G b]
  let e := MulEquiv.ofBijective _ (bijective_map_of_closing hφ hS' hψ hun hin hb hE hcopy
    (Trace.hollowIncl t (c '' d) ε b))
  let e' := FundamentalGroup.fundamentalGroupMulEquivOfPath
    (PathConnectedSpace.somePath (φ (Trace.hollowIncl t (c '' d) ε b)) x)
  exact Nat.card_congr (e.trans e').monoidHomCongrLeftEquiv.symm

end Kirby

end
