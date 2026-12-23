/-
The positive small triangle beside a subdivided trace.
-/
import Canon.Lemmas.Combinatorics.FinePattern.Drawing.Subdivide
import Canon.Lemmas.Combinatorics.FinePattern.Orientation
import Canon.Lemmas.Combinatorics.FinePattern.RegionPattern

/-!
# Small triangles beside a trace

A positive small triangle whose first edge is part of a trace lies in a positive triangle with
that trace as first edge, runs along it in the same direction and reaches off it.  This goes
through the subdivisions of a region, so it holds for its finest triangles.

## Main results

* `FinePattern.exists_traced_triangle`: one subdivision.
* `FinePattern.Region.exists_traced_triangle`: the finest triangles of a region.
-/

noncomputable section

namespace FinePattern

variable {V : Type*} [DecidableEq V] {K : Set (Finset V)} {P : V → V → V → Prop}

/-- **A positive small triangle beside a trace** lies in a positive triangle with its first edge
on the trace, in that direction, and off that edge if it is off its own. -/
theorem exists_traced_triangle (hP : IsOrientation K P) {Γ : Set (Finset V)}
    {x y z : FineVertex K} (h : finePositive P x y z) (hx : x ∈ traceVertices Γ)
    (hy : y ∈ traceVertices Γ) :
    ∃ a b c, P a b c ∧ ({a, b} : Finset V) ∈ Γ ∧
      (∀ f ∈ weights {x, y}, fineWeights f ∈ weights {a, b} ∧
        ∀ f' ∈ weights {x, y}, f y < f' y → fineWeights f b < fineWeights f' b) ∧
      ∀ f ∈ weights {x, y, z},
        fineWeights f ∈ weights {a, b, c} ∧ (0 < f z → 0 < fineWeights f c) := by
  obtain ⟨hxy, hxz, hyz, -⟩ := (isOrientation_finePositive hP).mem h
  -- weights at the three corners
  suffices ∃ a b c, P a b c ∧ ({a, b} : Finset V) ∈ Γ ∧
      (∀ n, n = x ∨ n = y → ∀ v, nodeWeight n.1 v ≠ 0 → v ∈ ({a, b} : Finset V)) ∧
      (∀ v, nodeWeight z.1 v ≠ 0 → v ∈ ({a, b, c} : Finset V)) ∧
      nodeWeight x.1 b < nodeWeight y.1 b ∧ 0 < nodeWeight z.1 c by
    obtain ⟨a, b, c, hp, hab, hsub, hsubz, hb, hc⟩ := this
    refine ⟨a, b, c, hp, hab, fun f hf => ⟨fineWeights_mem hf fun n hn => hsub n (by
      simpa using hn), fun f' hf' hlt => ?_⟩, fun f hf => ⟨fineWeights_mem hf ?_, fun hz => ?_⟩⟩
    · have hs := hf.2.2
      have hs' := hf'.2.2
      rw [Finset.sum_pair hxy] at hs hs'
      rw [fineWeights_eq_sum hf, fineWeights_eq_sum hf']
      simp only [Finset.sum_pair hxy]
      have e₁ : f x = 1 - f y := by linarith
      have e₂ : f' x = 1 - f' y := by linarith
      rw [e₁, e₂]
      nlinarith [mul_pos (sub_pos.2 hlt) (sub_pos.2 hb)]
    · intro n hn v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hn
      rcases hn with e | e | e
      · exact Finset.insert_subset_insert a (by simp) (hsub n (.inl e) v hv)
      · exact Finset.insert_subset_insert a (by simp) (hsub n (.inr e) v hv)
      · exact hsubz v (e ▸ hv)
    · have hn : ∀ n : FineVertex K, 0 ≤ nodeWeight n.1 c := fun n => by
        obtain ⟨n, -⟩ := n
        cases n <;> simp only [nodeWeight] <;> split_ifs <;> norm_num
      rw [fineWeights_eq_sum hf]
      exact lt_of_lt_of_le (mul_pos hz hc) (Finset.single_le_sum
        (fun n _ => mul_nonneg (hf.1 n) (hn n)) (by simp) (f := fun n => f n * nodeWeight n.1 c))
  have noInner : ∀ {n : FineVertex K}, n ∈ traceVertices Γ → ∀ t a, n.1 ≠ .inner t a := by
    rintro n (⟨_, e, -⟩ | ⟨_, -, e⟩) t a h <;> rw [e] at h <;> cases h
  have hmid : ∀ {n : FineVertex K} {e}, n ∈ traceVertices Γ → n.1 = .mid e → e ∈ Γ := by
    rintro n e (⟨_, h, -⟩ | ⟨_, hmem, h⟩) h' <;> rw [h] at h' <;> cases h'
    exact hmem
  have hnx := noInner hx
  have hny := noInner hy
  rcases h with ⟨a, b, c, hp, h⟩ | ⟨a, b, c, hp, h⟩ | ⟨a, b, c, hp, h⟩ <;>
    obtain ⟨hab, hac, hbc, -⟩ := hP.mem hp <;>
    rcases h with ⟨e₁, e₂, e₃⟩ | ⟨e₁, e₂, e₃⟩ | ⟨e₁, e₂, e₃⟩ | ⟨e₁, e₂, e₃⟩ <;>
    first
      | exact absurd e₁ (hnx _ _) | exact absurd e₂ (hnx _ _) | exact absurd e₃ (hnx _ _)
      | exact absurd e₁ (hny _ _) | exact absurd e₂ (hny _ _) | exact absurd e₃ (hny _ _)
      | skip
  · refine ⟨a, b, c, hp, hmid hy e₂, ?_, ?_, ?_, ?_⟩
    · rintro n (rfl | rfl) v hv <;>
        simp [e₁, e₂, nodeWeight] at hv ⊢ <;> tauto
    · intro v hv
      simp [e₃, nodeWeight] at hv ⊢
      split_ifs at hv <;> tauto
    · simp [e₁, e₂, nodeWeight, hab.symm]
    · simp [e₃, nodeWeight, hac.symm]
  · refine ⟨c, a, b, hP.rotate (hP.rotate hp), Finset.pair_comm a c ▸ hmid hx e₃, ?_, ?_, ?_, ?_⟩
    · rintro n (rfl | rfl) v hv <;>
        simp [e₁, e₃, nodeWeight] at hv ⊢ <;> tauto
    · intro v hv
      simp [e₂, nodeWeight] at hv ⊢
      split_ifs at hv <;> tauto
    · norm_num [e₁, e₃, nodeWeight]
    · simp [e₂, nodeWeight, hab.symm]

namespace Region

attribute [local instance] Region.decEq Region.decEqColour Region.finite

/-- **A positive finest triangle beside a trace of a region** lies in a positive triangle with its
first edge on the trace, in that direction. -/
theorem exists_traced_triangle {π : Type*} [Group π] {ι : Type} (R : Region π ι)
    {P : R.Vert → R.Vert → R.Vert → Prop} (hP : IsOrientation R.faces P) {i : ι}
    {q q' r : R.Face} (h : finePositive (finePositive (finePositive P)) q q' r)
    (hq : q ∈ R.fineRegion.traceSet i) (hq' : q' ∈ R.fineRegion.traceSet i) :
    ∃ a b c, P a b c ∧ ({a, b} : Finset R.Vert) ∈ R.traceEdges i ∧
      (∀ f ∈ weights {q, q'}, fineWeights (fineWeights (fineWeights f)) ∈ weights {a, b} ∧
        ∀ f' ∈ weights {q, q'}, f q' < f' q' →
          fineWeights (fineWeights (fineWeights f)) b <
            fineWeights (fineWeights (fineWeights f')) b) ∧
      ∀ f ∈ weights {q, q', r}, fineWeights (fineWeights (fineWeights f)) ∈ weights {a, b, c} ∧
        (0 < f r → 0 < fineWeights (fineWeights (fineWeights f)) c) := by
  have hP₁ := isOrientation_finePositive (K := R.faces) hP
  have hP₂ := isOrientation_finePositive (K := R.subdivide.faces) hP₁
  obtain ⟨x, y, z, h₁, hxy, he₁, ht₁⟩ := FinePattern.exists_traced_triangle hP₂ h hq hq'
  have hmem : ∀ {R' : Region π ι} {u v : R'.subdivide.Vert},
      ({u, v} : Finset R'.subdivide.Vert) ∈ R'.subdivide.traceEdges i →
      u ∈ R'.traceSet i ∧ v ∈ R'.traceSet i := by
    rintro R' u v ⟨a, ha, c, hc, -, e⟩
    have hu : u ∈ ({a, c} : Finset R'.subdivide.Vert) :=
      e ▸ Finset.mem_insert_self u _
    have hv : v ∈ ({a, c} : Finset R'.subdivide.Vert) :=
      e ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
    constructor
    · rcases Finset.mem_insert.1 hu with h | h
      exacts [h ▸ ha, Finset.mem_singleton.1 h ▸ hc]
    · rcases Finset.mem_insert.1 hv with h | h
      exacts [h ▸ ha, Finset.mem_singleton.1 h ▸ hc]
  obtain ⟨hx, hy⟩ := hmem hxy
  obtain ⟨u, v, w, h₂, huv, he₂, ht₂⟩ := FinePattern.exists_traced_triangle hP₁ h₁ hx hy
  obtain ⟨hu, hv⟩ := hmem huv
  obtain ⟨a, b, c, h₃, hab, he₃, ht₃⟩ := FinePattern.exists_traced_triangle hP h₂ hu hv
  refine ⟨a, b, c, h₃, hab, fun f hf => ⟨(he₃ _ (he₂ _ (he₁ f hf).1).1).1,
    fun f' hf' hlt => ?_⟩, fun f hf => ⟨(ht₃ _ (ht₂ _ (ht₁ f hf).1).1).1, fun hr =>
      (ht₃ _ (ht₂ _ (ht₁ f hf).1).1).2 ((ht₂ _ (ht₁ f hf).1).2 ((ht₁ f hf).2 hr))⟩⟩
  exact (he₃ _ (he₂ _ (he₁ f hf).1).1).2 _ (he₂ _ (he₁ f' hf').1).1
    ((he₂ _ (he₁ f hf).1).2 _ (he₁ f' hf').1 ((he₁ f hf).2 f' hf' hlt))

end Region

end FinePattern

end
