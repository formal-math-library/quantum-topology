/-
A dot on a parallel as a multiple of a shell which does not see the directions.
-/
import Canon.Bridge.Proofs.Lasagna.Flips.BallDot
import Canon.Bridge.Proofs.Lasagna.Flips.TubularBall

/-!
# Dots as tubular shells

Parallels of a tube at real places, one of them with a small handle, carry for all directions of
the parallels a diagram with the same points, and this diagram acts as a nonzero multiple of the
dot on the handled parallel.

## Main results

* `Lasagna.Theory.exists_tubularDot`: the shells.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {σ : Type} [Fintype σ]
  {k : Type} [CommRing k] {N : ℕ} {p : ℤ × ℤ}

/-- **A dot is a tubular shell that does not see the directions.**  If the algebra ignores
framings and gives every diagram of the standard handle the value `c • x`, then for parallels at
given real places of the open disc and one of them, `a`, there is one set `C` which carries, for
all directions of the parallels, a tubular shell acting as `c` times the dot `x` on `a`. -/
theorem Theory.exists_tubularDot {A : Theory.{0} k N} (hI : ∀ K, A.IgnoresFraming K)
    (T : Knot.Tube L) (cmp : σ → Fin m) (place : σ → ℂ) (him : ∀ b, (place b).im = 0)
    (hball : ∀ b, ‖place b‖ < 1)
    (hinj : ∀ b b', cmp b = cmp b' → place b = place b' → b = b') (a : σ)
    (x : A.space roundUnknot p) (c : k)
    (hcap : ∀ U : Diagram (fun e : Empty => (e.elim : SphereLink)) roundUnknot,
      U.surface.carrier = FoamCat.KirbyColour.flatHandle →
      DirectSum.of (fun q => A.space roundUnknot q) (U.surface.degree N fun e : Empty => e.elim)
          (A.evaluate U (fun e : Empty => e.elim) fun e => e.elim) =
        c • DirectSum.of (fun q => A.space roundUnknot q) p x) :
    ∃ C : Set E4, ∀ (dir : σ → ℝ) (K : SphereLink), Shape.IsPlaced T K cmp place dir →
      ∃ (I : Diagram (fun _ : Unit => K) K)
        (F : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K) K)
        (E : Diagram (fun _ : Unit => K) K) (ρ t : ℝ),
        (∀ q, (I.ball ()).toFun q = (1 / 2 : ℝ) • q) ∧
        I.surface.HasShape T (Shape.motionShape cmp dir (fun b _ => place b) (1 / 2) fun _ => 0) ∧
        I.IsDottedOn F ∧ ρ ∈ Ioo (1 / 2) 1 ∧
        (F.ball none).toFun 0 = shellMap T (cmp a) (ρ, t, place a) ∧
        E.IsTubularShell T ∧ E.surface.carrier = C ∧ A.totalMap E = c • A.dotMap F x := by
  obtain ⟨ε, h⟩ := exists_isRoomy cmp place a hball hinj
  refine ⟨handledSheets T cmp place a ε, fun dir K hK => ?_⟩
  have h2 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hmot : Shape.IsMotion cmp dir fun b (_ : ℝ) => place b :=
    ⟨fun _ => contDiff_const, hK.dir_sq, fun b b' _ _ e e' => hinj b b' e e'⟩
  obtain ⟨I, hIb, hIS⟩ := Shape.exists_motionDiagram (x := 0) (y := 0) hmot h2
    (Shape.isSchedule_const ⟨le_rfl, zero_le_one⟩) hK hK
  have hIc : I.surface.carrier = K.cone (1 / 2) := by
    ext y
    rw [hIS.carrier_eq, Shape.mem_carrier_motionShape hmot h2.2 contDiff_const]
    constructor
    · rintro ⟨b, ρ, hρ, t, rfl⟩
      exact ⟨_, hK.carrier_eq ▸ ⟨b, t, rfl⟩, ρ, hρ, rfl⟩
    · rintro ⟨q, hq, ρ, hρ, rfl⟩
      rw [hK.carrier_eq] at hq
      obtain ⟨b, t, rfl⟩ := hq
      exact ⟨b, ρ, hρ, t, rfl⟩
  -- the sheet of the handled parallel
  set Z : Set E4 := (fun q : ℝ × ℝ => shellMap T (cmp a) (q.1, q.2, place a)) ''
    (Ioo (1 / 2) 1 ×ˢ univ) with hZ
  have hZc : IsPreconnected Z := (isPreconnected_Ioo.prod isPreconnected_univ).image _
    ((contDiff_shellMap T (cmp a)).continuous.comp (by fun_prop)).continuousOn
  have hZS : Z ⊆ I.surface.carrier \ I.surface.boundary := by
    rintro _ ⟨⟨ρ, t⟩, ⟨hρ, -⟩, rfl⟩
    refine ⟨hIc ▸ ⟨_, hK.carrier_eq ▸ ⟨a, t, rfl⟩, ρ, Ioo_subset_Icc_self hρ, rfl⟩, fun hb => ?_⟩
    have hn : ‖shellMap T (cmp a) (ρ, t, place a)‖ = ρ := by
      rw [shellMap, norm_smul, BraidShell.norm_chart, mul_one,
        Real.norm_of_nonneg (by linarith [hρ.1])]
    rw [I.boundary_eq'] at hb
    rcases hb with ⟨q, -, e⟩ | hb
    · have e' := congrArg norm e
      simp only [hn, Ball.sphereMap, Ball.standard] at e'
      linarith [hρ.2, (norm_eq_of_mem_sphere q).symm.trans e']
    · obtain ⟨⟨⟩, q, -, e⟩ := mem_iUnion.1 hb
      have e' := congrArg norm e
      simp only [hn, Ball.sphereMap, hIb, norm_smul, norm_eq_of_mem_sphere,
        Real.norm_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num)] at e'
      linarith [hρ.1]
  have hpZ : shellMap T (cmp a) (3 / 4, 0, place a) ∈ Z :=
    ⟨(3 / 4, 0), ⟨⟨by norm_num, by norm_num⟩, mem_univ _⟩, rfl⟩
  have hZn : Z.Nontrivial := by
    refine nontrivial_of_mem_mem_ne hpZ
      (⟨(5 / 8, 0), ⟨⟨by norm_num, by norm_num⟩, mem_univ _⟩, rfl⟩ :
        shellMap T (cmp a) (5 / 8, 0, place a) ∈ Z) fun e => ?_
    have e' := congrArg norm e
    simp only [shellMap, norm_smul, BraidShell.norm_chart, mul_one, Real.norm_eq_abs] at e'
    norm_num [abs_of_pos] at e'
  obtain ⟨F, hF, -, hFc, -⟩ :=
    I.exists_isDottedOn (hZS hpZ).1 (hZS hpZ).2 isOpen_univ (mem_univ _)
  obtain ⟨E, hEb, hEc, hE⟩ := h.exists_tubularShell T hinj hK
  obtain ⟨b₁, hb₁, hfar, hin, hdisc, hout, h0⟩ := h.exists_handleBall T him hK
  obtain ⟨b, E', hE'b, hE'c, -, hX, hbi, hbH, hbD, hbO, hb0⟩ :=
    E.exists_crosses_turned_ball (fun q _ => hEb q) b₁ hb₁ hfar (hEc ▸ hin)
  have hb' : ∀ q ∈ closedBall (0 : E4) 1, (E'.ball ()).toFun q = (1 / 2 : ℝ) • q := fun q _ => by
    rw [hE'b, hEb]
  refine ⟨I, F, E', 3 / 4, 0, hIb, hIS, hF, ⟨by norm_num, by norm_num⟩, hFc,
    hE.of_carrier_eq rfl rfl E' hb' hE'c, hE'c.trans hEc, ?_⟩
  refine A.totalMap_eq_smul_dotMap_of_ball (hI K) x c hcap hb' b (hbi ▸ hb₁) (hbi ▸ hfar) hX
    ?_ ?_ ?_ (fun q _ => hIb q) hIc hF hZc hZS hZn ?_ ?_
  · rw [hE'c, hEc, hbi, hbH, hin]
  · rw [hbi, hbD, hdisc]
  · rw [hE'c, hEc, hbO, hout]
  · rw [hb0, h0]; exact hpZ
  · rw [hFc]; exact hpZ

end Lasagna

end
