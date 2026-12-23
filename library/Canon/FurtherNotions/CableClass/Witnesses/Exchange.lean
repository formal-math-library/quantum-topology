/-
The exchange of parallels of opposite directions in the colimit of the cables.
-/
import Canon.Lemmas.FurtherNotions.Models.CabledUnknot.BornFactor
import Canon.Lemmas.StatementNotions.StrandPermutation.ExactlyOne
import Canon.Lemmas.StatementNotions.StrandPermutation.Generation
import Canon.Models.FurtherNotions.ParallelBraids
import Canon.Models.StatementNotions.Shapes.DottedAnnuli
import Canon.Models.StatementNotions.Torus.Doubling
import Canon.StatementNotions.StrandPermutation

/-!
# All permutations of the parallels in the colimit of the cables

The relations of the colimit of the cables name braids of equally directed parallels and annuli.  For
`N = 2` the exchange of two parallels of opposite directions is `id - ⌣ ∘ ⌢`, and `⌣` is an annulus
without dots.  So all permutations of the parallels keep the classes in the colimit, and maps that
all permutations keep vanish on the annuli without dots.

## Main results

* `Supplements.CableClass.exists_cap`: the two halves of `⌣ ∘ ⌢`.
* `Supplements.CableClass.exists_permutation_sub_mem`: the permutations keep the classes.
* `Supplements.CableClass.exists_map_of_permutations`: the maps of the colimit.
-/

open scoped Manifold ContDiff DirectSum
open Lasagna Lasagna.Shape StatementNotions FurtherNotions Set

noncomputable section

namespace Supplements.CableClass

attribute [local instance] optionOrder

variable {m : ℕ} {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {J : Finset (Fin m)} {α : Fin m → ℤ} {k : (Fin m → ℕ) × (Fin m → ℕ)}

/-- A cable with a further pair of parallels is one at the class `α` exactly when the cable without
it is one and the pair belongs to a component with a handle. -/
theorem hasClass_addPair_iff {i : Fin m} : cableColimit.HasClass J α (addPair k i) ↔
    i ∉ J ∧ cableColimit.HasClass J α k := by
  refine ⟨fun h => ?_, fun h => ⟨fun j hj => ?_, fun j hj => ?_⟩⟩
  · have hi : i ∉ J := fun hi => by
      have := (h.1 i hi).2
      simp [addPair] at this
    refine ⟨hi, fun j hj => ?_, fun j hj => ?_⟩
    · have hji : j ≠ i := fun e => hi (e ▸ hj)
      simpa [addPair, Pi.single_eq_of_ne hji] using h.1 j hj
    · have := h.2 j hj
      simp only [addPair, Pi.add_apply, Nat.cast_add] at this
      omega
  · have hji : j ≠ i := fun e => h.1 (e ▸ hj)
    simpa [addPair, Pi.single_eq_of_ne hji] using h.2.1 j hj
  · have := h.2.2 j hj
    simp only [addPair, Pi.add_apply, Nat.cast_add]
    omega

section Ring

variable {R : Type} [CommRing R] {A : Theory.{0} R 2}

/-- The homology of one cable in the sum of all. -/
def inclusion (A : Theory.{0} R 2) (T : Knot.Tube L) (hk : cableColimit.HasClass J α k) :
    (⨁ d, A.space (cable T k) d) →ₗ[R] cableColimit.Sum A T J α :=
  DirectSum.toModule R (ℤ × ℤ) _ fun d => DirectSum.lof R (cableColimit.Index J α × (ℤ × ℤ))
    (fun q => A.space (cable T q.1.1) q.2) (⟨k, hk⟩, d)

theorem inclusion_of (hk : cableColimit.HasClass J α k) (d : ℤ × ℤ) (v : A.space (cable T k) d) :
    inclusion A T hk (DirectSum.of (fun d => A.space (cable T k) d) d v) =
      cableColimit.of A T ⟨k, hk⟩ d v := by
  rw [inclusion, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
  rfl

/-- The classes of an annulus. -/
theorem annulus_eq_inclusion (hk : cableColimit.HasClass J α k) {i : Fin m} (hi : i ∉ J)
    (hk' : cableColimit.HasClass J α (addPair k i))
    (E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k)
      (cable T (addPair k i))) {j : ℤ} (x : A.space roundUnknot (0, j)) {d : ℤ × ℤ}
    (v : A.space (cable T k) d) : cableColimit.annulus A ⟨k, hk⟩ hi E x v =
      inclusion A T hk' (A.dotMap E x (DirectSum.of (fun d => A.space (cable T k) d) d v)) := by
  rw [A.dotMap_of, inclusion_of]
  rfl

/-- **Bare annuli are killed**: they are annuli without dots. -/
theorem inclusion_bareMap_mem {i : Fin m} (hk : cableColimit.HasClass J α (addPair k i))
    (w : ⨁ d, A.space (cable T k) d) : inclusion A T hk (A.bareMap T k i w) ∈
      Submodule.span R (cableColimit.relators A T J α) := by
  obtain ⟨hi, hk₀⟩ := hasClass_addPair_iff.1 hk
  obtain ⟨D, hb, hS⟩ := exists_roundLayer T k i
  obtain ⟨E, hE⟩ := Diagram.exists_isDottedAnnulus T k i
  obtain ⟨U, hUc, hUf, hUn⟩ := exists_flatDiscDiagram
  have hU : (U.surface.degree 2 fun e : Empty => e.elim) = (0, -1) := by
    rw [Surface.degree, hUc, DotSlide.eulerCharacteristic_flatDisc]
    simp
  have key : ∀ (P : ℤ × ℤ) (y : A.space roundUnknot P), P = (0, -1) →
      A.dotMap E y = A.bareMap T k i →
      ∃ y : A.space roundUnknot (0, -1), A.dotMap E y = A.bareMap T k i := by
    rintro P y rfl hy
    exact ⟨y, hy⟩
  obtain ⟨y, hy⟩ := key _ _ hU
    ((A.dotMap_disc_eq_totalMap (hE.isDottedOn hb hS).1 hUc hUf hUn).trans
      (A.totalMap_eq_bareMap_of_roundShape D hb hS))
  rw [← hy]
  induction w using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]; exact zero_mem _
  | add v w hv hw => rw [map_add, map_add]; exact add_mem hv hw
  | of d v =>
    exact Submodule.subset_span (.inr ⟨⟨k, hk₀⟩, i, hi, E, d, v, hE, .inr ⟨-1, y, by norm_num,
      (annulus_eq_inclusion hk₀ hi hk E y v).symm⟩⟩)

/-- **Full symmetrisation.**  Every permutation of the parallels, whatever their directions, acts by
maps that keep the classes in the colimit. -/
theorem exists_permutation_sub_mem (hk : cableColimit.HasClass J α k)
    (σ : ∀ i, Equiv.Perm (Fin (k.1 i) ⊕ Fin (k.2 i))) :
    ∃ f, IsStrandPermutation.InTheory A T σ f ∧ ∀ d v,
      cableColimit.of A T ⟨k, hk⟩ d v - cableColimit.of A T ⟨k, hk⟩ d (f d v) ∈
        Submodule.span R (cableColimit.relators A T J α) := by
  have hact : ∀ {k} (hk : cableColimit.HasClass J α k)
      {E : Diagram (fun _ : Unit => cable T k) (cable T k)} {f}, ActsBy A E f → ∀ d v,
        cableColimit.of A T ⟨k, hk⟩ (E.surface.degree 2 fun _ => d)
          (A.evaluate E (fun _ => d) fun _ => v) = cableColimit.of A T ⟨k, hk⟩ d (f d v) :=
    fun hk _ _ hf d v => (inclusion_of hk _ _).symm.trans
      ((congrArg (inclusion A T hk) (hf d v)).trans (inclusion_of hk _ _))
  refine permutation_induction (P := fun k σ => ∀ hk : cableColimit.HasClass J α k,
    ∃ f, IsStrandPermutation.InTheory A T σ f ∧ ∀ d v,
      cableColimit.of A T ⟨k, hk⟩ d v - cableColimit.of A T ⟨k, hk⟩ d (f d v) ∈
        Submodule.span R (cableColimit.relators A T J α)) ?_ ?_ ?_ k σ hk
  · intro k τ hk
    obtain ⟨b, hb⟩ := exists_keepsSides_perm τ
    obtain ⟨E, hE⟩ := exists_diagram_isBraid T b
    obtain ⟨f, hf⟩ := exists_actsBy A E fun d => hE.isBraidDiagram.degree_eq b.isBraidPath 2 d
    refine ⟨f, ?_, fun d v => Submodule.subset_span
      (.inl ⟨⟨k, hk⟩, b, E, d, v, hb.1, hE, ?_⟩)⟩
    · obtain ⟨-, rfl⟩ := hb
      exact .braid hE hf
    · rw [hact hk hf]
  · intro k i hk
    obtain ⟨E, hE⟩ := exists_capCupDiagram T k i
    obtain ⟨f, hf⟩ := exists_actsBy A E fun d => hE.degree_eq 2 d
    obtain ⟨g, hg⟩ := hE.exists_eq_bareMap_comp A
    refine ⟨_, .exchange hE hf, fun d v => ?_⟩
    have h : cableColimit.of A T ⟨addPair k i, hk⟩ d (f d v) = inclusion A T hk (A.bareMap T k i
        (g (DirectSum.of (fun d => A.space (cable T (addPair k i)) d) d v))) := by
      refine (hact hk hf d v).symm.trans (Eq.trans ?_ (congrArg (inclusion A T hk)
        (LinearMap.congr_fun hg (DirectSum.of (fun d => A.space (cable T (addPair k i)) d) d v))))
      rw [A.totalMap_of, inclusion_of]
    have e : v - (1 - f) d v = f d v := sub_sub_cancel v (f d v)
    have hs : cableColimit.of A T ⟨addPair k i, hk⟩ d v -
        cableColimit.of A T ⟨addPair k i, hk⟩ d ((1 - f) d v) =
          cableColimit.of A T ⟨addPair k i, hk⟩ d (v - (1 - f) d v) :=
      (map_sub (DirectSum.of (fun q : cableColimit.Index J α × (ℤ × ℤ) =>
        A.space (cable T q.1.1) q.2) (⟨addPair k i, hk⟩, d)) _ _).symm
    rw [hs, e, h]
    exact inclusion_bareMap_mem hk _
  · intro k σ τ h h' hk
    obtain ⟨f, hf, hf'⟩ := h hk
    obtain ⟨g, hg, hg'⟩ := h' hk
    refine ⟨f * g, .mul hf hg, fun d v => ?_⟩
    have := add_mem (hg' d v) (hf' d (g d v))
    rwa [sub_add_sub_cancel] at this

end Ring

variable {F : Type} [Field F] {A : Theory.{0} F 2}

/-- **The two halves of `⌣ ∘ ⌢`.**  The cobordism bears the pair by a bare annulus.  To bear the pair
and then to cap it off doubles a class. -/
theorem exists_cap (hA : A.HasUnlinkValues) (T : Knot.Tube L) (k : (Fin m → ℕ) × (Fin m → ℕ))
    (i : Fin m) : ∃ c : (⨁ d, A.space (cable T (addPair k i)) d) →ₗ[F] ⨁ d, A.space (cable T k) d,
      (∀ E, IsCapCup T i E → A.totalMap E = A.bareMap T k i ∘ₗ c) ∧
        c ∘ₗ A.bareMap T k i = (2 : F) • LinearMap.id := by
  obtain ⟨C, hCb, hC⟩ := exists_cappedDiagram k i T
  obtain ⟨B, hBb, hB⟩ := exists_bornDiagram k i T
  obtain ⟨E₀, -, -, -, ⟨hE₀, hE₀b, sE₀⟩, -⟩ := exists_capCupLayers T k i
  have hd := differentiable_curves k i
  have h₀ : A.totalMap E₀ = A.totalMap B ∘ₗ A.totalMap C := by
    refine A.totalMap_comp C B E₀ hCb hBb (fun x => by rw [hE₀b]; norm_num) hC hB sE₀ ?_
    have e : (fun u => (11 / 16 * (cappedCurve k i u).1, (cappedCurve k i u).2)) =
        capCupCurve k i (.inr false) := funext fun u => Prod.ext (by
      simp only [cappedCurve, capCupCurve]; ring) rfl
    rw [ofCurves_capCup, scale_union, scale_strands_const k (by norm_num), scale_arc _ _ _ _ hd.1,
      e, ← strands_Icc_union k (w := constPath k) (show (1 / 2 : ℝ) ≤ 11 / 16 by norm_num)
        (show (11 / 16 : ℝ) ≤ 1 by norm_num)]
    norm_num
    ac_rfl
  refine ⟨A.totalMap C, fun E hE => (hE.totalMap_eq A hE₀).trans
    (by rw [h₀, totalMap_born A hBb hB]), ?_⟩
  -- the torus is that over the loop of the pair
  have hr : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨E, hEb, -, hES⟩ := exists_radial_hasShape T k hr
  have hfree : IsFree T i (1 / 2) (freePairs k i) (strands k (constPath k) (Icc (1 / 2) 1)) E := by
    refine ⟨hr, hEb, hES, ?_, ?_, isOpen_freePairs k i, fun p hp => hp.1, ?_⟩
    · rintro _ _ _ ⟨a, ρ, hρ, s, hs, e⟩
      cases e
      exact lt_of_lt_of_le (by norm_num) hρ.1
    · rintro _ _ _ ⟨a, ρ, hρ, s, hs, e⟩ h
      cases e
      simp [hs.ne', a.direction_ne_zero] at h
    · rintro _ _ ⟨a, ρ, hρ, s, hs, e⟩ hp
      obtain ⟨rfl, rfl, -⟩ : i = a.1 ∧ _ = (ρ, constPath k a ρ) ∧ _ := by
        simpa only [Prod.mk.injEq] using e
      exact hp.2 a rfl rfl
  have hloop := isLoopFamily_pairLoop k i
  obtain ⟨D₀, h₀b, hD₀⟩ :=
    hfree.exists_loopDiagram (hloop.isLoop 0 (by simp)) (hloop.mem 0 (by simp))
  obtain ⟨D₁, h₁b, hD₁⟩ :=
    hfree.exists_loopDiagram (hloop.isLoop 1 (by simp)) (hloop.mem 1 (by simp))
  have hcb : A.totalMap D₀ = A.totalMap C ∘ₗ A.totalMap B := by
    refine A.totalMap_comp B C D₀ hBb hCb (fun x => by rw [h₀b]; norm_num) hB hC hD₀ ?_
    rw [arc_pairLoop, scale_union, scale_strands_const k (by norm_num), scale_arc _ _ _ _ hd.2,
      ← strands_Icc_union k (w := constPath k) (show (1 / 2 : ℝ) ≤ 8 / 11 by norm_num)
      (show (8 / 11 : ℝ) ≤ 1 by norm_num)]
    norm_num
    ac_rfl
  rw [← totalMap_born A hBb hB, ← hcb,
    ← hfree.totalMap_eq_of_loopFamily A hloop D₀ D₁ h₀b h₁b hD₀ hD₁,
    totalMap_round hA hEb hES h₁b hD₁, A.totalMap_eq_id hr E hEb hES]

/-- **Maps of the colimit.**  Maps on the homologies of the cables that are invariant under all
permutations of the parallels and under annuli with one dot are those of a map on the colimit: they
vanish on the annuli without dots. -/
theorem exists_map_of_permutations [NeZero (2 : F)] (hA : A.HasUnlinkValues) {M : Type*}
    [AddCommGroup M] [Module F M]
    (g : ∀ k, cableColimit.HasClass J α k → (⨁ d, A.space (cable T k) d) →ₗ[F] M)
    (hσ : ∀ k hk σ f, IsStrandPermutation.InTheory A T (c := k) σ f → ∀ x,
      g k hk (DirectSum.lmap f x) = g k hk x)
    (hψ : ∀ k hk i hk' E (x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)), A.IsDot x →
      Diagram.IsDottedAnnulus T (k := k) i E → ∀ y, g (addPair k i) hk' (A.dotMap E x y) = g k hk y) :
    ∃ φ : (cableColimit.Sum A T J α ⧸ Submodule.span F (cableColimit.relators A T J α)) →ₗ[F] M,
      ∀ k hk x, φ (Submodule.Quotient.mk (inclusion A T hk x)) = g k hk x := by
  let G : cableColimit.Sum A T J α →ₗ[F] M := DirectSum.toModule F _ _ fun q =>
    g q.1.1 q.1.2 ∘ₗ DirectSum.lof F _ (fun d => A.space (cable T q.1.1) d) q.2
  have hG : ∀ {k} (hk : cableColimit.HasClass J α k) x, G (inclusion A T hk x) = g k hk x :=
    fun {k} hk x => by
      refine LinearMap.congr_fun (f := G ∘ₗ inclusion A T hk)
        (DirectSum.linearMap_ext F fun d => LinearMap.ext fun v => ?_) x
      refine (congrArg G (inclusion_of hk d v)).trans ?_
      exact DirectSum.toModule_lof F (M := fun q : cableColimit.Index J α × (ℤ × ℤ) =>
        A.space (cable T q.1.1) q.2) (⟨k, hk⟩, d) v
  have hact : ∀ {k} {E : Diagram (fun _ : Unit => cable T k) (cable T k)} {f}, ActsBy A E f →
      ∀ x, DirectSum.lmap f x = A.totalMap E x := fun {k E f} h x =>
    LinearMap.congr_fun (DirectSum.linearMap_ext F fun d => LinearMap.ext fun v =>
      (DirectSum.lmap_lof f d v).trans ((A.totalMap_of E d v).trans (h d v)).symm) x
  -- the exchange of the pair of a bare annulus changes the sign
  have hbare : ∀ {k i} (hk : cableColimit.HasClass J α (addPair k i)) x,
      g _ hk (A.bareMap T k i x) = 0 := fun {k i} hk x => by
    obtain ⟨c, hc, h2⟩ := exists_cap hA T k i
    obtain ⟨E, hE⟩ := exists_capCupDiagram T k i
    obtain ⟨f, hf⟩ := exists_actsBy A E fun d => hE.degree_eq 2 d
    have h := hσ _ hk _ _ (.exchange hE hf) (A.bareMap T k i x)
    have e : DirectSum.lmap (1 - f) (A.bareMap T k i x) =
        A.bareMap T k i x - (2 : F) • A.bareMap T k i x := by
      have h1 : DirectSum.lmap (1 - f) = LinearMap.id - DirectSum.lmap f :=
        DirectSum.linearMap_ext F fun d => LinearMap.ext fun v => by simp
      rw [h1, LinearMap.sub_apply, hact hf, hc E hE, LinearMap.id_apply, LinearMap.comp_apply,
        ← LinearMap.comp_apply c, h2, LinearMap.smul_apply, LinearMap.id_apply, map_smul]
    rw [e, map_sub, sub_eq_self, map_smul] at h
    exact (smul_eq_zero_iff_right two_ne_zero).1 h
  refine ⟨Submodule.liftQ _ G (Submodule.span_le.2 ?_), fun k hk x => hG hk x⟩
  rintro r (⟨⟨k, hk⟩, b, E, d, v, _, hE, rfl⟩ |
    ⟨⟨k, hk⟩, i, hi, E, d, v, hE, ⟨x, hx, rfl⟩ | ⟨j, x, hj, rfl⟩⟩)
  · obtain ⟨f, hf⟩ := exists_actsBy A E fun d => hE.isBraidDiagram.degree_eq b.isBraidPath 2 d
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, ← inclusion_of hk, ← inclusion_of hk,
      ← A.totalMap_of, hG, hG, ← hact hf, hσ _ _ _ _ (.braid hE hf), sub_self]
  · have hk' := hasClass_addPair_iff.2 ⟨hi, hk⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, ← inclusion_of hk,
      annulus_eq_inclusion hk hi hk', hG, hG, hψ _ hk _ hk' E x hx hE, sub_self]
  · have hk' := hasClass_addPair_iff.2 ⟨hi, hk⟩
    obtain ⟨a, ha⟩ := Theory.exists_dotMap_eq_smul_bareMap hA hE (by simpa using hj) x
    rw [SetLike.mem_coe, LinearMap.mem_ker, annulus_eq_inclusion hk hi hk', hG, ha,
      LinearMap.smul_apply, map_smul, hbare hk', smul_zero]

end Supplements.CableClass

end
