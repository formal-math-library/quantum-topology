import Canon.CobordismLow.Structured.Proofs.Stage.Piece
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.InclChart
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# The forms of the parts around a critical point

A part of a family of surfaces has a patch when one map from an open set of planes, smooth along
fibres, parametrises it.  It has the fold form of sign `ε` when the first time is the first
coordinate and the last time is `m X + ε Y ^ 2`, with `m` given on all of the line and in a given
class; concave critical values give the saddles and the sign of the third derivative the births.
It has the extremum form of sign `ε` when the last time is a function on all of the plane whose
second derivative has that sign.  The forms ask nothing of frames, and a piece of a part with one
of them has it again, so they may be used as properties of parts of bordisms.

## Main definitions

* `CobordismLow.Sites.IsPatchOf`: a parametrised part.
* `CobordismLow.Sites.IsFoldForm ε R`, with `IsConcave` and `HasPositiveThird` as classes `R`.
* `CobordismLow.Sites.IsExtremumForm ε`.

## Main results

* `CobordismLow.Sites.IsFoldForm.piece`, `IsExtremumForm.piece`: the forms are hereditary.
* `CobordismLow.Sites.IsFoldForm.restrict`, `IsExtremumForm.restrict`: forms restrict to open
  parts.
-/

open CategoryTheory Set Filter Canon Canon.Bordism
open scoped Topology

namespace CobordismLow.Sites

variable {m m' N : ℕ} {k k' : Fin 2 → ℕ} {a b : SimplexCategory} {D : FieldType 2}

/-- A map from an open set of planes, smooth along fibres, which parametrises the points of a set
inside another one by jointly injective immersions. -/
structure IsPatchOf {l : ℕ} (M W : Set (Point 2 l))
    (dom : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex l))
    (φ : (Fin 2 → ℝ) × Canon.TopologicalSimplex l → (Fin N → ℝ) × (Fin 2 → ℝ)) : Prop where
  /-- The domain is open. -/
  isOpen : IsOpen dom
  /-- The map is smooth along fibres. -/
  smooth : IsSmoothAlongFibres φ dom
  /-- It is injective on each member. -/
  injOn : InjOn (fun q ↦ (φ q, q.2)) dom
  /-- It is an immersion. -/
  injective_fibreDeriv : ∀ q ∈ dom, Function.Injective (fibreDeriv φ q)
  /-- Its points are the points of the part. -/
  image_eq : (fun q ↦ inclPoint N (φ q, q.2)) '' dom = W ∩ M

/-- The critical values along a fold are strictly concave. -/
def IsConcave (m : ℝ → ℝ) : Prop := ∀ x, iteratedDeriv 2 m x < 0

/-- The critical values along a fold have positive third derivative, as at births. -/
def HasPositiveThird (m : ℝ → ℝ) : Prop := ∀ x, 0 < iteratedDeriv 3 m x

/-- The fold form: on the part the times are `(X, m X + ε Y ^ 2)`, with `m` in the class `R`. -/
def IsFoldForm {l : ℕ} (ε : ℝ) (R : (ℝ → ℝ) → Prop) (M W : Set (Point 2 l)) : Prop :=
  ∃ (N : ℕ) (dom : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex l))
    (φ : (Fin 2 → ℝ) × Canon.TopologicalSimplex l → (Fin N → ℝ) × (Fin 2 → ℝ))
    (μ : ℝ × Canon.TopologicalSimplex l → ℝ),
    IsPatchOf M W dom φ ∧ IsSmoothAlongFibres μ univ ∧ (∀ s, R fun x ↦ μ (x, s)) ∧
      ∀ q ∈ dom, (φ q).2 0 = q.1 0 ∧ (φ q).2 1 = μ (q.1 0, q.2) + ε * q.1 1 ^ 2

/-- The extremum form: on the part the last time is a function of the plane whose second
derivative has the sign `ε`. -/
def IsExtremumForm {l : ℕ} (ε : ℝ) (M W : Set (Point 2 l)) : Prop :=
  ∃ (N : ℕ) (dom : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex l))
    (φ : (Fin 2 → ℝ) × Canon.TopologicalSimplex l → (Fin N → ℝ) × (Fin 2 → ℝ))
    (F : (Fin 2 → ℝ) × Canon.TopologicalSimplex l → ℝ),
    IsPatchOf M W dom φ ∧ IsSmoothAlongFibres F univ ∧
      (∀ q v, v ≠ 0 → 0 < ε * fibreDeriv (fibreDeriv F) q v v) ∧ ∀ q ∈ dom, (φ q).2 1 = F q

/-- A patch restricts to an open part of its part. -/
theorem IsPatchOf.restrict {l : ℕ} {M W W' : Set (Point 2 l)}
    {dom : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex l)}
    {φ : (Fin 2 → ℝ) × Canon.TopologicalSimplex l → (Fin N → ℝ) × (Fin 2 → ℝ)}
    (h : IsPatchOf M W dom φ) (hW : IsOpen W') (hle : W' ∩ M ⊆ W) :
    IsPatchOf M W' (dom ∩ (fun q ↦ inclPoint N (φ q, q.2)) ⁻¹' W') φ := by
  refine ⟨?_, h.smooth.mono inter_subset_left, h.injOn.mono inter_subset_left,
    fun q hq ↦ h.injective_fibreDeriv q hq.1, ?_⟩
  · refine ContinuousOn.isOpen_inter_preimage ?_ h.isOpen hW
    exact (continuous_inclPoint N).comp_continuousOn (h.smooth.continuousOn.prodMk continuousOn_snd)
  · rw [image_inter_preimage, h.image_eq]
    ext p
    exact ⟨fun hp ↦ ⟨hp.2, hp.1.2⟩, fun hp ↦ ⟨⟨hle hp, hp.2⟩, hp.1⟩⟩

/-- A fold form restricts to an open part of its part. -/
theorem IsFoldForm.restrict {l : ℕ} {ε : ℝ} {R : (ℝ → ℝ) → Prop} {M W W' : Set (Point 2 l)}
    (h : IsFoldForm ε R M W) (hW : IsOpen W') (hle : W' ∩ M ⊆ W) : IsFoldForm ε R M W' := by
  obtain ⟨N, dom, φ, μ, hφ, hμ, hR, ht⟩ := h
  exact ⟨N, _, φ, μ, hφ.restrict hW hle, hμ, hR, fun q hq ↦ ht q hq.1⟩

/-- An extremum form restricts to an open part of its part. -/
theorem IsExtremumForm.restrict {l : ℕ} {ε : ℝ} {M W W' : Set (Point 2 l)}
    (h : IsExtremumForm ε M W) (hW : IsOpen W') (hle : W' ∩ M ⊆ W) : IsExtremumForm ε M W' := by
  obtain ⟨N, dom, φ, F, hφ, hF, hsign, ht⟩ := h
  exact ⟨N, _, φ, F, hφ.restrict hW hle, hF, hsign, fun q hq ↦ ht q hq.1⟩

variable {i : ℕ} {σ : StructuredFamily (fieldStructure D) m k a}
  {τ : StructuredFamily (fieldStructure D) m' k' b}
  {u : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)}
  {W : Set (Point 2 a.len)}

/-- The points of a patch which lie in a piece form a patch of the piece. -/
theorem IsPatchOf.piece {dom : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex a.len)}
    {φ : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × (Fin 2 → ℝ)}
    (h : IsPatchOf σ.family.total W dom φ) (hτ : Stage.IsPiece i σ τ u) :
    IsPatchOf τ.family.total ((fun q : Point 2 b.len ↦ ((q.1, u q.2) : Point 2 a.len)) ⁻¹' W)
      {q | (q.1, u q.2) ∈ dom ∧ inclPoint N (φ (q.1, u q.2), q.2) ∈ τ.family.total}
      (fun q ↦ φ (q.1, u q.2)) := by
  have hu : Continuous fun q : (Fin 2 → ℝ) × Canon.TopologicalSimplex b.len ↦ (q.1, u q.2) :=
    continuous_fst.prodMk (u.continuous.comp continuous_snd)
  have key : ∀ q : (Fin 2 → ℝ) × Canon.TopologicalSimplex b.len, (q.1, u q.2) ∈ dom →
      ((inclPoint N (φ (q.1, u q.2), q.2)).1, u (inclPoint N (φ (q.1, u q.2), q.2)).2) ∈
        W ∩ σ.family.total := fun q hq ↦ by
    rw [← h.image_eq]
    exact ⟨_, hq, by simp [inclPoint_eq]⟩
  have hU : IsOpen ((fun q : (Fin 2 → ℝ) × Canon.TopologicalSimplex b.len ↦ (q.1, u q.2)) ⁻¹'
      dom) := h.isOpen.preimage hu
  refine ⟨isOpen_iff_mem_nhds.2 fun q hq ↦ ?_, (h.smooth.pullback u.continuous).mono fun q hq ↦
    hq.1, fun q₁ hq₁ q₂ hq₂ he ↦ ?_, fun q hq ↦ h.injective_fibreDeriv _ hq.1, ?_⟩
  · obtain ⟨hqd, hqτ⟩ := hq
    have hq' : ContinuousAt φ (q.1, u q.2) :=
      h.smooth.continuousOn.continuousAt (h.isOpen.mem_nhds hqd)
    have hcont : ContinuousAt (fun q : (Fin 2 → ℝ) × Canon.TopologicalSimplex b.len ↦
        inclPoint N (φ (q.1, u q.2), q.2)) q :=
      (continuous_inclPoint N).continuousAt.comp
        ((ContinuousAt.comp (x := q) hq' hu.continuousAt).prodMk continuousAt_snd)
    filter_upwards [hU.mem_nhds hqd, hcont.eventually (hτ.eventually _ hqτ)] with q' h₁ h₂
    exact ⟨h₁, h₂ (key q' h₁).2⟩
  · obtain ⟨h₁, hs⟩ := Prod.ext_iff.1 he
    obtain ⟨h₂, -⟩ := Prod.ext_iff.1 (h.injOn hq₁.1 hq₂.1 (Prod.ext h₁ (congrArg u hs)))
    exact Prod.ext h₂ hs
  · ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(key q hq.1).1, hq.2⟩
    · rintro ⟨hpW, hpτ⟩
      obtain ⟨q, hq, hqp⟩ : (p.1, u p.2) ∈ (fun q ↦ inclPoint N (φ q, q.2)) '' dom := by
        rw [h.image_eq]
        exact ⟨hpW, hτ.mem_total p hpτ⟩
      simp only [inclPoint_eq, Prod.mk.injEq] at hqp
      obtain ⟨h₁, h₂⟩ := hqp
      have hq' : (q.1, u p.2) ∈ dom := by rwa [← h₂]
      have hp : inclPoint N (φ (q.1, u p.2), p.2) = p := by
        rw [← h₂, inclPoint_eq, h₁]
      refine ⟨(q.1, p.2), ⟨hq', ?_⟩, hp⟩
      rw [hp]
      exact hpτ

/-- A piece of a part with a fold form has that form. -/
theorem IsFoldForm.piece {ε : ℝ} {R : (ℝ → ℝ) → Prop}
    (h : IsFoldForm ε R σ.family.total W) (hτ : Stage.IsPiece i σ τ u) :
    IsFoldForm ε R τ.family.total
      ((fun q : Point 2 b.len ↦ ((q.1, u q.2) : Point 2 a.len)) ⁻¹' W) := by
  obtain ⟨N, dom, φ, μ, hφ, hμ, hR, ht⟩ := h
  exact ⟨N, _, _, fun q ↦ μ (q.1, u q.2), hφ.piece hτ,
    (hμ.pullback u.continuous).mono fun _ _ ↦ trivial, fun s ↦ hR (u s), fun q hq ↦ ht _ hq.1⟩

/-- A piece of a part with an extremum form has that form. -/
theorem IsExtremumForm.piece {ε : ℝ} (h : IsExtremumForm ε σ.family.total W)
    (hτ : Stage.IsPiece i σ τ u) :
    IsExtremumForm ε τ.family.total
      ((fun q : Point 2 b.len ↦ ((q.1, u q.2) : Point 2 a.len)) ⁻¹' W) := by
  obtain ⟨N, dom, φ, F, hφ, hF, hsign, ht⟩ := h
  exact ⟨N, _, _, fun q ↦ F (q.1, u q.2), hφ.piece hτ,
    (hF.pullback u.continuous).mono fun _ _ ↦ trivial, fun q ↦ hsign (q.1, u q.2),
    fun q hq ↦ ht _ hq.1⟩

end CobordismLow.Sites
