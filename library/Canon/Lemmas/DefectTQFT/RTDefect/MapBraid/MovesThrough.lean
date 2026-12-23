/-
The tracks of points during a homotopy of maps to the sphere with marked points.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.Paths

/-!
# Tracks on the sphere with marked points

During a homotopy of maps to the sphere with marked points on the real line, a point may move
through one interval between marked points.  If it comes back to its place, its track is then
contractible.

## Main definitions

* `DefectTQFT.RTDefect.KeepsPlaces N K`: during the homotopy `K` no point comes to a marked point or
  leaves one.
* `DefectTQFT.RTDefect.MovesThrough N i K x`: during the homotopy `K` the point `x` moves through
  the interval `i`.

## Main results

* `DefectTQFT.RTDefect.MovesThrough.exists_contraction`.
-/

open ContinuousMap
open scoped OnePoint unitInterval

noncomputable section

namespace DefectTQFT.RTDefect

variable {N i : ℕ}

theorem IsThrough.symm {a b : Unmarked N} {γ : Path.Homotopic.Quotient a b} (h : IsThrough i γ) :
    IsThrough i γ.symm := by
  obtain ⟨p, rfl, hp⟩ := h
  exact ⟨p.symm, rfl, fun t => hp _⟩

variable {X : Type*} [TopologicalSpace X] {f g h : C(X, OnePoint ℂ)} {K : f.Homotopy g}
  {K' : g.Homotopy h} {x : X}

variable (N) in
/-- During the homotopy `K` no point comes to one of the marked points or leaves one. -/
def KeepsPlaces (K : f.Homotopy g) : Prop :=
  ∀ s x (j : Fin N), K (s, x) = ((j : ℂ) : OnePoint ℂ) ↔ f x = ((j : ℂ) : OnePoint ℂ)

theorem KeepsPlaces.symm (hK : KeepsPlaces N K) : KeepsPlaces N K.symm := fun s x j =>
  (hK _ x j).trans (by rw [← hK 1 x j, K.apply_one])

theorem KeepsPlaces.trans (hK : KeepsPlaces N K) (hK' : KeepsPlaces N K') :
    KeepsPlaces N (K.trans K') := fun s x j => by
  rw [Homotopy.trans_apply]
  split_ifs
  · exact hK _ x j
  · exact (hK' _ x j).trans (by rw [← hK 1 x j, K.apply_one])

variable (N i) in
/-- During the homotopy `K` the point `x` moves through the interval `i`, between the marked points
`i - 1` and `i`, up to a homotopy of its track. -/
def MovesThrough (K : f.Homotopy g) (x : X) : Prop :=
  ∃ (a b : Unmarked N) (γ : Path a b), (∀ s, (γ s : OnePoint ℂ) = K (s, x)) ∧ IsThrough i (.mk γ)

theorem MovesThrough.symm (hK : MovesThrough N i K x) : MovesThrough N i K.symm x := by
  obtain ⟨a, b, γ, hγ, h⟩ := hK
  exact ⟨b, a, γ.symm, fun s => hγ _, h.symm⟩

theorem MovesThrough.trans (hK : MovesThrough N i K x) (hK' : MovesThrough N i K' x) :
    MovesThrough N i (K.trans K') x := by
  obtain ⟨a, b, γ, hγ, h⟩ := hK
  obtain ⟨b', e, γ', hγ', h'⟩ := hK'
  obtain rfl : b = b' := Subtype.ext (by
    rw [← γ.target, hγ, K.apply_one, ← γ'.source, hγ', K'.apply_zero])
  refine ⟨a, e, γ.trans γ', fun s => ?_, h.trans h'⟩
  rw [Path.trans_apply, Homotopy.trans_apply]
  split_ifs
  exacts [hγ _, hγ' _]

theorem MovesThrough.mem_slit (hK : MovesThrough N i K x) : f x ∈ slit i := by
  obtain ⟨a, b, γ, hγ, p, -, hp⟩ := hK
  rw [← K.apply_zero, ← hγ, γ.source, ← p.source]
  exact hp 0

theorem movesThrough_of_slit (h : ∀ s, K (s, x) ∈ slit i) : MovesThrough N i K x :=
  ⟨⟨K (0, x), ne_of_mem_slit N (h 0)⟩, ⟨K (1, x), ne_of_mem_slit N (h 1)⟩,
    { toFun := fun s => ⟨K (s, x), ne_of_mem_slit N (h s)⟩
      continuous_toFun := by fun_prop
      source' := rfl
      target' := rfl }, fun _ => rfl, ⟨_, rfl, h⟩⟩

/-- A point that moves through an interval and back to its place has a contractible track. -/
theorem MovesThrough.exists_contraction (hK : MovesThrough N i K x) (hx : g x = f x) :
    ∃ Γ : C(I × I, OnePoint ℂ), (∀ t, Γ (0, t) = K (t, x)) ∧ (∀ t, Γ (1, t) = f x) ∧
      (∀ s, Γ (s, 0) = f x ∧ Γ (s, 1) = f x) ∧ ∀ w (j : Fin N), Γ w ≠ ((j : ℂ) : OnePoint ℂ) := by
  obtain ⟨a, b, γ, hγ, h⟩ := hK
  have ha : (a : OnePoint ℂ) = f x := by rw [← γ.source, hγ, K.apply_zero]
  obtain rfl : a = b := Subtype.ext (by rw [ha, ← hx, ← γ.target, hγ, K.apply_one])
  have h' : IsThrough i (.mk (Path.refl a)) := by
    obtain ⟨p, -, hp⟩ := h
    exact ⟨_, rfl, fun _ => p.source ▸ hp 0⟩
  obtain ⟨Γ⟩ := Path.Homotopic.Quotient.eq.1 (h.eq h')
  exact ⟨⟨fun w => Γ w, continuous_subtype_val.comp Γ.continuous⟩,
    fun t => (congrArg Subtype.val (Γ.apply_zero t)).trans (hγ t),
    fun t => (congrArg Subtype.val (Γ.apply_one t)).trans ha,
    fun s => ⟨(congrArg Subtype.val (Γ.source s)).trans ha,
      (congrArg Subtype.val (Γ.target s)).trans ha⟩, fun w => (Γ w).2⟩

end DefectTQFT.RTDefect

end
