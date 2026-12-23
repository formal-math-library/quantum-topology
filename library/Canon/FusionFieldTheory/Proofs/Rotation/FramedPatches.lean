/-
Framed families of bordisms given by placed patches.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.Patches

/-!
# Framed families of patches

Placed patches give framed families of bordisms over every simplex of parameters, naturally in
the simplex.

## Main definitions

* `CobordismLow.Patches.IsPlaced.framed`: the framed family of placed patches.

## Main results

* `CobordismLow.Patches.IsPlaced.eq_framed`, `framed_comp_map`.
-/

open CategoryTheory Set Canon.Bordism

noncomputable section

namespace CobordismLow.Patches

variable {P : Type*} [TopologicalSpace P] [T2Space P] {n m : ℕ} {k : Fin n → ℕ}
  {A : Patches P n m} {D : MovingGrid P k} (hA : A.IsPlaced D) {a b : SimplexCategory}
  (g : C(Canon.TopologicalSimplex a.len, P))

/-- The framed family of placed patches over a simplex of parameters. -/
def IsPlaced.framed : StructuredFamily (framingStructure n) m k a :=
  ⟨hA.family g, hA.framing g⟩

/-- The vectors at a point of a patch are the pushed frames. -/
theorem IsPlaced.vec_framed (p : (hA.family g).total) {i : Fin A.num} {u : Fin n → ℝ}
    (hu : (u, g p.1.2) ∈ A.dom i) (he : A.point i (u, g p.1.2) = p.1.1) :
    ((hA.framed g).str : Framing (hA.family g).total).vec p =
      fun j ↦ inclLinear n A.coords (A.deriv i (u, g p.1.2) (A.frame i (u, g p.1.2) j)) :=
  funext (hA.vec_framing g p hu he)

/-- A framed family with the intervals, parts and vectors of the patches is that of the
patches. -/
theorem IsPlaced.eq_framed {σ : StructuredFamily (framingStructure n) m k a}
    (hI : σ.family.intervals = D.grid g)
    (hpart : ∀ β, σ.family.part β = A.piece g fun i ↦ A.label i = β)
    (hvec : ∀ (i : Fin A.num) (u : Fin n → ℝ) (p : σ.family.total), (u, g p.1.2) ∈ A.dom i →
      A.point i (u, g p.1.2) = p.1.1 → (σ.str : Framing σ.family.total).vec p =
        fun j ↦ inclLinear n A.coords (A.deriv i (u, g p.1.2) (A.frame i (u, g p.1.2) j))) :
    σ = hA.framed g := by
  refine StructuredFamily.eq_of_vec_eq (BordismFamily.ext hI (funext hpart)) fun p hp hp' ↦ ?_
  obtain ⟨i, u, hu, he⟩ := (hA.mem_total_family_iff g p).1 hp'
  exact (hvec i u ⟨p, hp⟩ hu he).trans (hA.vec_framed g ⟨p, hp'⟩ hu he).symm

/-- The framed family is natural in the simplex of parameters. -/
theorem IsPlaced.framed_comp_map (f : b ⟶ a) :
    hA.framed (g.comp (Canon.TopologicalSimplex.map f)) =
      (hA.framed g).reindex some (fun _ ↦ OrderHom.id) f := by
  refine (hA.eq_framed _ rfl (fun β ↦ Set.ext fun p ↦ ?_) fun i u p hu he ↦ ?_).symm
  · refine Iff.trans ?_ (A.mem_piece_iff _ _ p).symm
    constructor
    · rintro ⟨-, β', hβ, hp⟩
      obtain ⟨i, u, hi, hu, he⟩ := (A.mem_piece_iff g (fun i ↦ A.label i = β') _).1 hp
      exact ⟨i, u, hi.trans (Option.some_injective _ hβ), hu, he⟩
    · rintro ⟨i, u, hi, hu, he⟩
      refine ⟨?_, β, rfl,
        (A.mem_piece_iff g (fun i ↦ A.label i = β) _).2 ⟨i, u, hi, hu, he⟩⟩
      show timeParam p ∈ (D.grid (g.comp (Canon.TopologicalSimplex.map f))).box
      have ht : timeParam p =
          (A.time i (u, g (Canon.TopologicalSimplex.map f p.2)), p.2) := by
        rw [timeParam, ← he]; rfl
      rw [ht]
      exact (D.mem_box_grid _).2 (hA.mem_span hu)
  · exact hA.vec_framed g
      ((hA.family g).isOpenPullback_reindex some (fun _ ↦ OrderHom.id) f |>.toBase p) hu he

end CobordismLow.Patches
