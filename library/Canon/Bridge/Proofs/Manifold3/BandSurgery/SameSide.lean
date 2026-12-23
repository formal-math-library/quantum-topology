/-
An arc that can be pushed into a surface leaves and meets it on one side.
-/
import Canon.Manifold3.Hierarchy.Proofs.Bounded.SlabLift
import Mathlib.Topology.Homotopy.Lifting

/-!
# The sides of a returning arc

Let a map to the circle have a lift off a connected two-sided set but none everywhere, so that
its lift jumps by a non-zero constant across the set. A path that is off the set except at its
ends and leaves it on one side and returns from the other gains that jump, so it is not homotopic
relative to its ends to a path in the set.

## Main results

* `Canon.false_of_opposite_sides`
-/

noncomputable section

open Set Filter Topology Function unitInterval
open NormalSurfaces.Haken.Hierarchy (exists_lift_band sub_eq_sub_of_circleExp_eqOn)

namespace Canon

/-- **A path homotopic into a surface with non-zero jump does not join its two sides.** -/
theorem false_of_opposite_sides {X : Type*} [TopologicalSpace X] {S : Set X} [PreconnectedSpace S]
    (hS : IsClosed S) {e : S × Ioo (-1 : ℝ) 1 → X} (he : IsOpenEmbedding e)
    (he0 : ∀ s, e (s, ⟨0, by norm_num⟩) = s) (f : C(X, Circle)) {θ : X → ℝ}
    (hθ : ContinuousOn θ Sᶜ) (hθf : ∀ x ∉ S, Circle.exp (θ x) = f x)
    (hno : ¬ ∃ L : X → ℝ, Continuous L ∧ ∀ x, Circle.exp (L x) = f x) {a b : X} (δ : Path a b)
    (hfree : ∀ t, δ t ∈ S → t = 0 ∨ t = 1) (ha : a ∈ S) (hb : b ∈ S) (γ : Path a b)
    (hγ : range γ ⊆ S) (hhom : δ.Homotopic γ)
    (h0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), δ.extend t ∈ e '' {p | 0 < (p.2 : ℝ)})
    (h1 : ∀ᶠ t in 𝓝[<] (1 : ℝ), δ.extend t ∈ e '' {p | (p.2 : ℝ) < 0}) : False := by
  classical
  let z : Ioo (-1 : ℝ) 1 := ⟨0, by norm_num⟩
  have h0S : ∀ p, e p ∈ S ↔ (p.2 : ℝ) = 0 := fun p => by
    constructor
    · intro hp
      have h : e p = e (⟨e p, hp⟩, z) := (he0 ⟨e p, hp⟩).symm
      rw [he.injective h]
    · intro hp
      rw [show p = (p.1, z) from Prod.ext rfl (Subtype.ext hp), he0]
      exact p.1.2
  obtain ⟨η, c, hc, hη, hminus, hplus⟩ := exists_lift_band f hθ hθf he.continuous h0S
  have hz : |((z : Ioo (-1 : ℝ) 1) : ℝ)| < 1 / 2 := by simp [z]
  -- the jump is not zero
  have hc0 : c ≠ 0 := by
    rintro rfl
    refine hno ⟨fun x => if hx : x ∈ S then η (⟨x, hx⟩, z) else θ x, ?_, fun x => ?_⟩
    · refine continuous_iff_continuousAt.2 fun x => ?_
      by_cases hx : x ∈ S
      · have hxe : e (⟨x, hx⟩, z) = x := he0 ⟨x, hx⟩
        rw [← hxe, ← he.continuousAt_iff]
        refine (hη (⟨x, hx⟩, z) hz).1.congr ?_
        filter_upwards [(isOpen_lt (f := fun q : S × Ioo (-1 : ℝ) 1 => |(q.2 : ℝ)|)
          (g := fun _ => (1 : ℝ) / 2) (by fun_prop) continuous_const).mem_nhds hz] with q hq
        replace hq : |(q.2 : ℝ)| < 1 / 2 := hq
        rw [abs_lt] at hq
        simp only [comp_apply]
        rcases lt_trichotomy (q.2 : ℝ) 0 with h | h | h
        · rw [dif_neg fun hqS => h.ne ((h0S q).1 hqS), hminus q hq.1 h]
        · rw [dif_pos ((h0S q).2 h)]
          refine congrArg η (Prod.ext (Subtype.ext ?_) (Subtype.ext h))
          exact (he0 q.1).symm.trans (congrArg e (Prod.ext rfl (Subtype.ext h.symm)))
        · rw [dif_neg fun hqS => h.ne' ((h0S q).1 hqS), hplus q h hq.2, add_zero]
      · refine (hθ.continuousAt (hS.isOpen_compl.mem_nhds hx)).congr ?_
        filter_upwards [hS.isOpen_compl.mem_nhds hx] with y hy
        rw [dif_neg hy]
    · simp only
      by_cases hx : x ∈ S
      · rw [dif_pos hx, (hη (⟨x, hx⟩, z) hz).2, he0]
      · rw [dif_neg hx, hθf x hx]
  -- the lifts along the two paths
  let p₀ : S × Ioo (-1 : ℝ) 1 := (⟨a, ha⟩, z)
  have hp₀ : Circle.exp (η p₀) = f a := by rw [(hη p₀ hz).2, show e p₀ = a from he0 _]
  let fδ : C(I, Circle) := ⟨fun t => f (δ t), by fun_prop⟩
  let fγ : C(I, Circle) := ⟨fun t => f (γ t), by fun_prop⟩
  have hδ0 : fδ 0 = Circle.exp (η p₀) := (congrArg f δ.source).trans hp₀.symm
  have hγ0 : fγ 0 = Circle.exp (η p₀) := (congrArg f γ.source).trans hp₀.symm
  set L := Circle.isCoveringMap_exp.liftPath fδ (η p₀) hδ0
  set Lγ := Circle.isCoveringMap_exp.liftPath fγ (η p₀) hγ0
  have hL : ∀ t, Circle.exp (L t) = f (δ t) :=
    congrFun (Circle.isCoveringMap_exp.liftPath_lifts fδ (η p₀) hδ0)
  have hend : L 1 = Lγ 1 := Circle.isCoveringMap_exp.liftPath_apply_one_eq_of_homotopicRel
    ⟨hhom.some.compContinuousMap f⟩ _ hδ0 hγ0
  let G : C(I, ℝ) := ⟨fun t => η (⟨γ t, hγ (mem_range_self t)⟩, z),
    continuous_iff_continuousAt.2 fun t => ContinuousAt.comp (g := η) (hη _ hz).1
      ((γ.continuous.subtype_mk fun t => hγ (mem_range_self t)).prodMk
        continuous_const).continuousAt⟩
  have hG : G = Lγ := (Circle.isCoveringMap_exp.eq_liftPath_iff' hγ0).2 ⟨funext fun t => by
      show Circle.exp (η _) = f (γ t)
      rw [(hη _ hz).2, he0],
    congrArg (fun x : S => η (x, z)) (Subtype.ext γ.source)⟩
  -- the increment along the arc
  have : Nonempty (S × Ioo (-1 : ℝ) 1) := ⟨p₀⟩
  set q := (he.toOpenPartialHomeomorph e).symm
  have hq : ∀ p, q (e p) = p := fun p => (he.toOpenPartialHomeomorph e).left_inv (mem_univ p)
  let ℓ : ℝ → ℝ := fun t => L (projIcc 0 1 zero_le_one t) - θ (δ.extend t)
  have hoff : ∀ t ∈ Ioo (0 : ℝ) 1, δ.extend t ∈ Sᶜ := fun t ht h => by
    rw [δ.extend_apply (Ioo_subset_Icc_self ht)] at h
    rcases hfree _ h with h | h
    · exact ht.1.ne' (congrArg Subtype.val h :)
    · exact ht.2.ne (congrArg Subtype.val h :)
  have hLf : ∀ t ∈ Icc (0 : ℝ) 1, Circle.exp (L (projIcc 0 1 zero_le_one t)) = f (δ.extend t) :=
    fun t ht => by rw [hL, δ.extend_apply ht, projIcc_of_mem zero_le_one ht]
  have hconst : ∀ t ∈ Ioo (0 : ℝ) 1, ℓ t = ℓ (1 / 2) := fun t ht =>
    sub_eq_sub_of_circleExp_eqOn isPreconnected_Ioo
      (L.continuous.comp continuous_projIcc).continuousOn
      (hθ.comp δ.continuous_extend.continuousOn hoff)
      (fun u hu => (hLf u (Ioo_subset_Icc_self hu)).trans (hθf _ (hoff u hu)).symm)
      (by norm_num) ht
  have hside : ∀ {P : S × Ioo (-1 : ℝ) 1}, (P.2 : ℝ) = 0 → ∀ {t₀ : ℝ}, δ.extend t₀ = e P →
      ∀ {l : Filter ℝ}, l ≤ 𝓝 t₀ → Tendsto (fun t => η (q (δ.extend t))) l (𝓝 (η P)) ∧
        ∀ᶠ t in l, |((q (δ.extend t)).2 : ℝ)| < 1 / 2 := by
    intro P hP t₀ ht₀ l hl
    have hqc : ContinuousAt q (e P) := q.continuousAt
      ((he.toOpenPartialHomeomorph e).map_source (mem_univ P))
    have hlim : Tendsto (fun t => q (δ.extend t)) l (𝓝 P) := by
      refine Tendsto.mono_left ?_ hl
      have h := hqc.tendsto
      rw [hq] at h
      exact h.comp (ht₀ ▸ δ.continuous_extend.tendsto t₀)
    refine ⟨(hη P (by simp [hP])).1.tendsto.comp hlim,
      hlim.eventually (p := fun p => |(p.2 : ℝ)| < 1 / 2) ?_⟩
    exact (isOpen_lt (f := fun q : S × Ioo (-1 : ℝ) 1 => |(q.2 : ℝ)|)
      (g := fun _ => (1 : ℝ) / 2) (by fun_prop) continuous_const).mem_nhds (by simp [hP])
  have hLc : Continuous fun t : ℝ => L (projIcc 0 1 zero_le_one t) :=
    L.continuous.comp continuous_projIcc
  have hlow : ℓ (1 / 2) = c := by
    obtain ⟨hl, hsmall⟩ := hside (P := p₀) rfl (t₀ := 0) (δ.extend_zero.trans (he0 ⟨a, ha⟩).symm)
      (l := 𝓝[>] (0 : ℝ)) nhdsWithin_le_nhds
    have hdiff := ((hLc.tendsto 0).mono_left nhdsWithin_le_nhds).sub hl
    have hval : L (projIcc 0 1 zero_le_one (0 : ℝ)) - η p₀ = 0 := by
      rw [projIcc_left]
      exact sub_eq_zero.2 (Circle.isCoveringMap_exp.liftPath_zero fδ (η p₀) hδ0)
    rw [hval] at hdiff
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        L (projIcc 0 1 zero_le_one t) - η (q (δ.extend t)) = ℓ (1 / 2) - c := by
      filter_upwards [h0, hsmall, Ioo_mem_nhdsGT one_pos] with t ⟨p, hp, hpt⟩ ht htI
      rw [← hconst t htI]
      rw [← hpt, hq] at ht ⊢
      rw [hplus p hp (abs_lt.1 ht).2]
      simp only [ℓ, ← hpt]
      ring
    exact sub_eq_zero.1 (tendsto_nhds_unique (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
      hdiff)
  let p₁ : S × Ioo (-1 : ℝ) 1 := (⟨b, hb⟩, z)
  have hhigh : L 1 = η p₁ + ℓ (1 / 2) := by
    obtain ⟨hl, hsmall⟩ := hside (P := p₁) rfl (t₀ := 1) (δ.extend_one.trans (he0 ⟨b, hb⟩).symm)
      (l := 𝓝[<] (1 : ℝ)) nhdsWithin_le_nhds
    have hdiff := ((hLc.tendsto 1).mono_left nhdsWithin_le_nhds).sub hl
    have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ),
        L (projIcc 0 1 zero_le_one t) - η (q (δ.extend t)) = ℓ (1 / 2) := by
      filter_upwards [h1, hsmall, Ioo_mem_nhdsLT one_pos] with t ⟨p, hp, hpt⟩ ht htI
      rw [← hconst t htI]
      rw [← hpt, hq] at ht ⊢
      rw [hminus p (abs_lt.1 ht).1 hp]
      simp only [ℓ, ← hpt]
    have h := tendsto_nhds_unique (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)) hdiff
    rw [projIcc_right] at h
    replace h : ℓ (1 / 2) = L 1 - η p₁ := h
    linarith
  have hGend : Lγ 1 = η p₁ := by
    rw [← hG]
    exact congrArg (fun x : S => η (x, z)) (Subtype.ext γ.target)
  exact hc0 (by linarith)

end Canon

end
