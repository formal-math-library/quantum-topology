/-
The Hodge filtration of the forms on a closed Kähler manifold over a space.
-/
import Canon.Lemmas.DeligneWeight.KaehlerForms.Sign
import Canon.Lemmas.DeligneWeight.Pair.Hodge
import Canon.Lemmas.DeligneWeight.Purity.ClosedConjugation

/-!
# Purity of the forms on a closed Kähler manifold over a space

The forms that change by signs under a finite group of holomorphic maps of a closed Kähler manifold,
in the degrees and weights of the residues along `m` branches of a divisor, satisfy the conditions
on a Hodge filtration in the weight `m`.

## Main results

* `FurtherNotions.DeligneWeight.formsOver.hodgeAt`
-/

open Manifold Set TopologicalSpace
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.DeligneWeight.formsOver

open FurtherNotions.WeightFiltration

section Sign

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (m : ℕ) (v w : V)

/-- Multiplication by a sign is an involution. -/
theorem neg_one_pow_smul_smul : (-1 : ℂ) ^ m • (-1 : ℂ) ^ m • v = v := by
  rw [smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]

theorem neg_one_pow_smul_sub :
    (-1 : ℂ) ^ m • (v - (-1 : ℂ) ^ m • w) = (-1 : ℂ) ^ m • v - w := by
  rw [smul_sub, neg_one_pow_smul_smul]

theorem neg_one_pow_smul_sub' :
    (-1 : ℂ) ^ m • ((-1 : ℂ) ^ m • v - w) = v - (-1 : ℂ) ^ m • w := by
  rw [smul_sub, neg_one_pow_smul_smul]

end Sign

universe u v w

variable {d : ℕ} {N : Type v} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * d))) N] [IsManifold (𝓡 (2 * d)) ∞ N]
  {G : Type w} [Group G] [MulAction G N] [IsHolomorphicAction d G N] {X : Type u} {π : N → X}
  {χ : G →* ℤˣ} {m : ℕ} {n : ℤ} {α : (formsOver d π χ m).globalComplex}

/-- The forms of weight `m`. -/
theorem mem_weight : α ∈ (formsOver d π χ m).globalComplex.weight n m ↔
    α.1 ∈ openForms.ofDegree (𝓡 (2 * d)) ⊤ (n - m) :=
  ⟨fun h => h.1, fun h => ⟨h, fun hm => (lt_irrefl _ hm).elim⟩⟩

/-- There are no forms of smaller weight. -/
theorem mem_weight_sub_one :
    α ∈ (formsOver d π χ m).globalComplex.weight n (m - 1) ↔ α = 0 := by
  refine ⟨fun h => Subtype.ext <| Subtype.ext <| funext fun k => funext fun x => ?_, fun h => ?_⟩
  · exact (h.2 (sub_one_lt _) k x trivial).self_of_nhds
  · exact h ▸ zero_mem _

/-- The cocycles of weight `m` are the closed forms. -/
theorem mem_cocycles : α ∈ (formsOver d π χ m).globalComplex.cocycles n m (m - 1) ↔
    α.1 ∈ openForms.ofDegree (𝓡 (2 * d)) ⊤ (n - m) ∧ openForms.deriv ⊤ α.1 = 0 :=
  FilteredComplex.mem_cocycles.trans <| and_congr mem_weight <|
    mem_weight_sub_one.trans Subtype.ext_iff

/-- The coboundaries of weight `m` are the exact forms. -/
theorem mem_coboundaries : α ∈ (formsOver d π χ m).globalComplex.coboundaries n m (m - 1) ↔
    ∃ β ∈ signForms d χ, β ∈ openForms.ofDegree (𝓡 (2 * d)) ⊤ (n - m - 1) ∧
      openForms.deriv ⊤ β = α.1 := by
  rw [FilteredComplex.mem_coboundaries]
  refine ⟨fun ⟨β, hβ, h⟩ => ⟨β.1, β.2, ?_, ?_⟩, fun ⟨β, hβ, hβ', h⟩ => ⟨⟨β, hβ⟩, ?_, ?_⟩⟩
  · have := mem_weight.1 hβ
    rwa [sub_right_comm] at this
  · exact (congrArg Subtype.val (sub_eq_zero.1 (mem_weight_sub_one.1 h))).symm
  · exact mem_weight.2 (by rwa [sub_right_comm])
  · exact mem_weight_sub_one.2 (sub_eq_zero.2 (Subtype.ext h.symm))

theorem deriv_smul_eq {c : ℂ} {β δ : openForms (𝓡 (2 * d)) (⊤ : Opens N)}
    (h : openForms.deriv ⊤ δ = β) : openForms.deriv ⊤ (c • δ) = c • β := h ▸ map_smul _ c δ

theorem sub_globalHom_apply {β : (formsOver d π χ m).globalComplex} :
    (β - (conjHom d π χ m).globalHom α).1 = β.1 - (-1 : ℂ) ^ m • openForms.conj ⊤ α.1 := rfl

/-- The pairs of conjugate classes. -/
theorem mem_graph_conjHom {β : (formsOver d π χ m).globalComplex}
    (hα : α ∈ (formsOver d π χ m).globalComplex.cocycles n m (m - 1)) :
    (α, β) ∈ FilteredComplex.SpectralEquiv.graph (conjHom d π χ m).globalHom n m ↔
      ∃ δ ∈ signForms d χ, δ ∈ openForms.ofDegree (𝓡 (2 * d)) ⊤ (n - m - 1) ∧
        openForms.deriv ⊤ δ = (-1 : ℂ) ^ m • β.1 - openForms.conj ⊤ α.1 := by
  rw [FilteredComplex.SpectralEquiv.mem_graph, and_iff_right hα, mem_coboundaries]
  constructor <;> rintro ⟨δ, hδ, hδ', h⟩
  · have h1 := deriv_smul_eq (c := (-1 : ℂ) ^ m) (h.trans sub_globalHom_apply)
    exact ⟨_, Submodule.smul_mem _ _ hδ, Submodule.smul_mem _ _ hδ',
      h1.trans (neg_one_pow_smul_sub m _ _)⟩
  · have h1 := deriv_smul_eq (c := (-1 : ℂ) ^ m) h
    exact ⟨_, Submodule.smul_mem _ _ hδ, Submodule.smul_mem _ _ hδ',
      (h1.trans (neg_one_pow_smul_sub' m _ _)).trans sub_globalHom_apply.symm⟩

/-- The Hodge filtration over the whole space. -/
theorem mem_hodgeOver_univ {hN : CommutesWithCharts (complexStructure d) N} {a : ℤ} :
    α ∈ (hodgeOver π χ m hN).Q a univ ↔ α.1 ∈ hodgeNear univ fun _ => a - m := Iff.rfl

variable [Fintype G] [T2Space N] [CompactSpace N]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 (2 * d)) ∞
    (EuclideanSpace ℝ (Fin (2 * d))) (fun x : N => TangentSpace (𝓡 (2 * d)) x)}

/-- **Purity** of the forms that change by signs on a closed Kähler manifold: on their cohomology
the Hodge filtration and its conjugate are opposed. -/
theorem hodgeAt (h : IsKahler (complexStructure d) g)
    (hN : CommutesWithCharts (complexStructure d) N) :
    (formsOver d π χ m).globalComplex.HodgeAt (fun a => (hodgeOver π χ m hN).Q a univ)
      (fun n => FilteredComplex.SpectralEquiv.graph (conjHom d π χ m).globalHom n m) m where
  exists_d_eq {a n α} hα hα' := by
    obtain ⟨β, hβ, hβ', hαβ⟩ := mem_coboundaries.1 hα'
    obtain ⟨γ, hγ, hγ', hγa, h1⟩ := exists_deriv_eq_of_mem_signForms h hβ hβ'
      (hαβ ▸ mem_hodgeOver_univ.1 hα)
    refine ⟨⟨γ, hγ⟩, ⟨mem_hodgeOver_univ.2 hγa, mem_weight.2 ?_⟩, mem_weight_sub_one.2 ?_⟩
    · rwa [add_sub_right_comm, add_sub_cancel_right] at hγ'
    · exact sub_eq_zero.2 (Subtype.ext (hαβ.symm.trans h1.symm))
  exists_rel {a b n α} hab hα := by
    obtain ⟨hαn, hα'⟩ := mem_cocycles.1 hα
    obtain ⟨β, hβ, γ, hγ, hβn, hγn, hβa, hγb, hβ', hγ', δ, hδ, hδn, h1⟩ :=
      exists_sub_conj_of_mem_signForms h (a := a - m) (b := b - m) (by omega) α.2 hαn hα'
    have hβ : (⟨β, hβ⟩ : (formsOver d π χ m).globalComplex) ∈
        (formsOver d π χ m).globalComplex.cocycles n m (m - 1) := mem_cocycles.2 ⟨hβn, hβ'⟩
    refine ⟨_, ⟨mem_hodgeOver_univ.2 hβa, hβ⟩, ⟨_, Submodule.smul_mem _ ((-1 : ℂ) ^ m) hγ⟩,
      ⟨mem_hodgeOver_univ.2 (Submodule.smul_mem _ _ hγb), mem_cocycles.2
        ⟨Submodule.smul_mem _ _ hγn, (deriv_smul_eq hγ').trans (smul_zero _)⟩⟩,
      (mem_graph_conjHom (sub_mem hα hβ)).2 ⟨δ, hδ, hδn, h1.trans ?_⟩⟩
    exact congrArg (· - openForms.conj ⊤ (α.1 - β)) (neg_one_pow_smul_smul m γ).symm
  mem_coboundaries_of_rel {a b n α β} hab hα hβ hαβ := by
    obtain ⟨hαn, hα'⟩ := mem_cocycles.1 hα.2
    obtain ⟨hβn, hβ'⟩ := mem_cocycles.1 hβ.2
    obtain ⟨δ, hδ, hδn, h1⟩ := (mem_graph_conjHom hα.2).1 hαβ
    exact mem_coboundaries.2 <| exists_deriv_eq_of_conj_of_mem_signForms h (a := a - m) (b := b - m)
      (by omega) α.2 hαn hα' (Submodule.smul_mem _ _ hβn) (mem_hodgeOver_univ.1 hα.1)
      (Submodule.smul_mem _ _ (mem_hodgeOver_univ.1 hβ.1)) ⟨δ, hδn, h1⟩

end FurtherNotions.DeligneWeight.formsOver
