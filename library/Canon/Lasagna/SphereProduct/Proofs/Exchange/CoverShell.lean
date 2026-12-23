/-
The saddle that joins two parallels of a cable to a closed braid, as a set in a shell.
-/
import Canon.Lasagna.SphereProduct.Proofs.Exchange.BraidCover
import Canon.Lasagna.SphereProduct.Proofs.Exchange.DoubleCover
import Canon.Lasagna.SphereProduct.Proofs.Exchange.UnionAngles
import Canon.Lasagna.Cable

/-!
# The saddle of two parallels in a shell

The parallels over the other components stand still, and over one component the points of the sphere
at the height `t` form the double cover `(z - 7/12)² = G (t, θ)`.

## Main definitions and results

* `Lasagna.coverLevel T c i G t`, `Lasagna.coverShell T c i G`: the points at one height, and all.
* `Lasagna.smul_mem_coverShell`: the points at a given height.
* `Lasagna.hasAngles_coverShell`: the saddle has angles relative to its boundary.
-/

open Metric Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Lasagna

/-- The image of a closed set with a period under a map with this period is compact, if the other
coordinate keeps in a compact set. -/
theorem isCompact_image_of_periodic {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : ℝ × Y → X} (hf : Continuous f) {τ : ℝ} (hτ : 0 < τ) (hper : ∀ t y, f (t + τ, y) = f (t, y))
    {S : Set (ℝ × Y)} (hS : IsClosed S) (hSper : ∀ t y, (t + τ, y) ∈ S ↔ (t, y) ∈ S) {K : Set Y}
    (hK : IsCompact K) (hSK : ∀ p ∈ S, p.2 ∈ K) : IsCompact (f '' S) := by
  have e : f '' S = f '' (Icc 0 τ ×ˢ K ∩ S) := by
    refine Subset.antisymm ?_ (image_mono inter_subset_right)
    rintro _ ⟨⟨t, y⟩, h, rfl⟩
    obtain ⟨s, hs, he⟩ := (show Function.Periodic (fun t => (f (t, y), (t, y) ∈ S)) τ from
      fun t => Prod.ext (hper t y) (propext (hSper t y))).exists_mem_Ico₀ hτ t
    have he' := congrArg Prod.snd he
    exact ⟨(s, y), ⟨⟨Ico_subset_Icc_self hs, hSK (t, y) h⟩, he'.mp h⟩, (congrArg Prod.fst he).symm⟩
  rw [e]
  exact ((isCompact_Icc.prod hK).inter_right hS).image hf

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The sphere `S³`. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {m : ℕ} {L : Knot.Link (𝓡 3) S3 m} {c : (Fin m → ℕ) × (Fin m → ℕ)} {i : Fin m}
  {G : ℝ × ℝ → ℂ} {s : ℝ → ℂ} {δ : ℝ} {T : Knot.Tube L}

/-- The points of the sphere at one height of the saddle: the parallels over the other components
and the points of the double cover. -/
def coverLevel (T : Knot.Tube L) (c : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) (G : ℝ × ℝ → ℂ)
    (t : ℝ) : Set S3 :=
  {p | (∃ a : Strand c, a.1 ≠ i ∧ ∃ θ, p = T a.1 (θ, a.point)) ∨
    ∃ θ z, (z - 7 / 12) ^ 2 = G (t, θ) ∧ p = T i (θ, z)}

/-- The points of the saddle between the spheres of radius `1/2` and `1`. -/
def coverShell (T : Knot.Tube L) (c : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) (G : ℝ × ℝ → ℂ) :
    Set E4 :=
  {x | ∃ t ∈ Icc (0 : ℝ) 1, ∃ p ∈ coverLevel T c i G t, x = ((1 + t) / 2) • (p : E4)}

/-- A point of the shell lies at one height, over one point of the sphere. -/
theorem eq_of_shell_eq {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t') {p p' : S3}
    (h : ((1 + t) / 2) • (p : E4) = ((1 + t') / 2) • (p' : E4)) : t = t' ∧ p = p' := by
  have hn := congrArg norm h
  rw [norm_smul, norm_smul, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one, mul_one,
    Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)] at hn
  obtain rfl : t = t' := by linarith
  exact ⟨rfl, Subtype.ext (smul_right_injective E4 (by linarith : ((1 + t) / 2 : ℝ) ≠ 0) h)⟩

/-- The points of the saddle at a given height. -/
theorem smul_mem_coverShell {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {p : S3} :
    ((1 + t) / 2) • (p : E4) ∈ coverShell T c i G ↔ p ∈ coverLevel T c i G t := by
  constructor
  · rintro ⟨t', ht', p', hp', e⟩
    obtain ⟨rfl, rfl⟩ := eq_of_shell_eq ht.1 ht'.1 e
    exact hp'
  · exact fun hp => ⟨t, ht, p, hp, rfl⟩


/-- Heights with one function have the same points. -/
theorem coverLevel_congr {t t' : ℝ} (h : ∀ θ, G (t, θ) = G (t', θ)) :
    coverLevel T c i G t = coverLevel T c i G t' := by
  simp only [coverLevel, h]

/-- The points of the double cover at a given height. -/
theorem mem_coverLevel_self (hG : Knot.IsBraidCover G s δ) {t : ℝ} {x : ℝ × ℂ} :
    T i x ∈ coverLevel T c i G t ↔ (x.2 - 7 / 12) ^ 2 = G (t, x.1) := by
  constructor
  · rintro (⟨a, ha, θ, h⟩ | ⟨θ, z, hz, h⟩)
    · exact absurd (T.injective (s := x.1) (w := x.2) h).1.symm ha
    · obtain ⟨-, h2, k, h3⟩ := T.injective (s := x.1) (w := x.2) h
      have e : G (t, x.1) = G (t, θ) := by
        rw [show x.1 = θ + k * (2 * Real.pi) by linarith]
        exact (show Function.Periodic (fun θ => G (t, θ)) (2 * Real.pi) from
          fun θ => hG.periodic t θ).int_mul k θ
      rw [e, h2, hz]
  · exact fun h => .inr ⟨x.1, x.2, h, rfl⟩

/-- **The saddle has angles** relative to its boundary. -/
theorem hasAngles_coverShell (hG : Knot.IsBraidCover G s δ) {C : Set E4}
    (hC : ∀ p ∈ coverLevel T c i G 0, (1 / 2 : ℝ) • (p : E4) ∈ C) :
    HasAngles (coverShell T c i G) C := by
  have hcont : ∀ l, Continuous fun q : ℝ × ℝ × ℂ => ((1 + q.1) / 2) • (T l q.2 : E4) := fun l =>
    (by fun_prop : Continuous fun q : ℝ × ℝ × ℂ => (1 + q.1) / 2).smul (continuous_subtype_val.comp
      ((T.contMDiff l).continuous.comp continuous_snd))
  have heq : coverShell T c i G =
      {x | ∃ t ∈ Icc (0 : ℝ) 1, ∃ θ z, z ^ 2 = G (t, θ) ∧
        x = ((1 + t) / 2) • (T i (θ, z + 7 / 12) : E4)} ∪
      ⋃ a : {a : Strand c // a.1 ≠ i}, (fun q : ℝ × ℝ =>
        ((1 + q.2) / 2) • (T a.1.1 (q.1, a.1.point) : E4)) '' (univ ×ˢ Icc 0 1) := by
    ext x
    constructor
    · rintro ⟨t, ht, p, ⟨a, ha, θ, rfl⟩ | ⟨θ, z, hz, rfl⟩, rfl⟩
      · exact .inr (mem_iUnion.2 ⟨⟨a, ha⟩, (θ, t), ⟨mem_univ _, ht⟩, rfl⟩)
      · exact .inl ⟨t, ht, θ, z - 7 / 12, hz, by rw [sub_add_cancel]⟩
    · rintro (⟨t, ht, θ, z, hz, rfl⟩ | hx)
      · exact ⟨t, ht, _, .inr ⟨θ, z + 7 / 12, by rwa [add_sub_cancel_right], rfl⟩, rfl⟩
      · obtain ⟨a, ⟨θ, t⟩, ⟨-, ht⟩, rfl⟩ := mem_iUnion.1 hx
        exact ⟨t, ht, _, .inl ⟨a.1, a.2, θ, rfl⟩, rfl⟩
  have hinj : ∀ {l l' : Fin m} {t t' : ℝ} {θ θ' : ℝ} {z z' : ℂ}, t ∈ Icc (0 : ℝ) 1 →
      t' ∈ Icc (0 : ℝ) 1 →
      ((1 + t) / 2) • (T l (θ, z) : E4) = ((1 + t') / 2) • (T l' (θ', z') : E4) →
      l = l' ∧ t = t' ∧ z = z' ∧ ∃ k : ℤ, θ = θ' + k * (2 * Real.pi) := by
    intro l l' t t' θ θ' z z' ht ht' h
    obtain ⟨rfl, hp⟩ := eq_of_shell_eq ht.1 ht'.1 h
    obtain ⟨hl, hz, k, hk⟩ := T.injective hp
    exact ⟨hl, rfl, hz, k, by linarith⟩
  rw [heq]
  obtain ⟨t₀, ht₀, θ₀, hzero⟩ := hG.exists_zero
  obtain ⟨B, hB⟩ := hG.exists_bound
  have hp : Continuous fun q : ℝ × ℝ × ℂ =>
      ((1 + q.1) / 2) • (T i (q.2.1, q.2.2 + 7 / 12) : E4) :=
    (hcont i).comp (by fun_prop : Continuous fun q : ℝ × ℝ × ℂ => (q.1, q.2.1, q.2.2 + 7 / 12))
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hP : ∀ a : {a : Strand c // a.1 ≠ i}, Continuous fun q : ℝ × ℝ =>
      ((1 + q.2) / 2) • (T a.1.1 (q.1, a.1.point) : E4) := fun a =>
    (hcont a.1.1).comp (by fun_prop : Continuous fun q : ℝ × ℝ => (q.2, q.1, a.1.point))
  refine HasAngles.union (hasAngles_doubleCover
    (p := fun q => ((1 + q.1) / 2) • (T i (q.2.1, q.2.2 + 7 / 12) : E4)) hp
      (fun t θ z => congrArg (fun p : S3 => ((1 + t) / 2) • (p : E4)) (T.periodic i θ _)) ?_
    hG.continuous hG.periodic (fun θ => ?_) ht₀ hzero) (hasAngles_of_periodic (B := C) zero_le_one
      Real.two_pi_pos (fun a => (hP a).continuousOn) ?_ rfl ?_ ?_)
    ?_ ?_ ?_ ?_ subset_rfl
  · intro t ht t' ht' θ θ' z z' h
    obtain ⟨-, ht, hz, hk⟩ := hinj ht ht' h
    exact ⟨ht, add_right_cancel hz, hk⟩
  · rw [hG.eq_of_le 0 ⟨le_rfl, hG.margin_pos.le⟩, hG.eq_of_le 0 ⟨le_rfl, hG.margin_pos.le⟩]
  · intro a θ t _
    exact congrArg (fun p : S3 => ((1 + t) / 2) • (p : E4)) (T.periodic a.1.1 θ _)
  · intro a b θ θ' t ht t' ht' h
    obtain ⟨hl, ht, hz, hk⟩ := hinj ht ht' h
    exact ⟨Subtype.ext (Strand.point_injective hl hz), ht, hk⟩
  · intro a
    refine ⟨0, h0, fun θ => ?_⟩
    have := hC _ (.inl ⟨a.1, a.2, θ, rfl⟩)
    simpa using this
  · have hcl : IsClosed {q : ℝ × ℝ × ℂ | q.2.1 ∈ Icc (0 : ℝ) 1 ∧ q.2.2 ^ 2 = G (q.2.1, q.1)} :=
      (isClosed_Icc.preimage (by fun_prop)).inter (isClosed_eq (by fun_prop)
        (hG.continuous.comp (by fun_prop)))
    have hcpt := isCompact_image_of_periodic (f := fun q : ℝ × ℝ × ℂ =>
      ((1 + q.2.1) / 2) • (T i (q.1, q.2.2 + 7 / 12) : E4)) (hp.comp (by fun_prop :
        Continuous fun q : ℝ × ℝ × ℂ => (q.2.1, q.1, q.2.2))) Real.two_pi_pos
      (fun θ q => congrArg (fun p : S3 => ((1 + q.1) / 2) • (p : E4)) (T.periodic i θ _)) hcl
      (fun θ q => by simp only [mem_ofPred_eq, hG.periodic]) (isCompact_Icc.prod
        (isCompact_closedBall (0 : ℂ) (B + 1))) fun q hq => ⟨hq.1, ?_⟩
    · convert hcpt.isClosed using 1
      ext x
      exact ⟨fun ⟨t, ht, θ, z, hz, e⟩ => ⟨(θ, t, z), ⟨ht, hz⟩, e.symm⟩,
        fun ⟨q, hq, e⟩ => ⟨q.2.1, hq.1, q.1, q.2.2, hq.2, e.symm⟩⟩
    · have h1 : ‖q.2.2‖ ^ 2 ≤ B := by
        rw [← norm_pow, hq.2]
        exact hB _ hq.1 _
      rw [mem_closedBall_zero_iff]
      nlinarith [norm_nonneg q.2.2, sq_nonneg (‖q.2.2‖ - 1)]
  · refine isClosed_iUnion_of_finite fun a => (isCompact_image_of_periodic (hP a) Real.two_pi_pos
      (fun θ t => congrArg (fun p : S3 => ((1 + t) / 2) • (p : E4)) (T.periodic a.1.1 θ _))
      (isClosed_univ.prod isClosed_Icc) (fun θ t => by simp) isCompact_Icc fun q hq =>
        hq.2).isClosed
  · rw [disjoint_left]
    rintro x ⟨t, ht, θ, z, hz, rfl⟩ hx
    obtain ⟨a, ⟨θ', t'⟩, ⟨-, ht'⟩, e⟩ := mem_iUnion.1 hx
    exact a.2 (hinj ht' ht e).1
  · rintro x ⟨θ, z, hz, rfl⟩
    have := hC _ (.inr ⟨θ, z + 7 / 12, by rwa [add_sub_cancel_right], rfl⟩)
    simpa using this

end Lasagna

end
