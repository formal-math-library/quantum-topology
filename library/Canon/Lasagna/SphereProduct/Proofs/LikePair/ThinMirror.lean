/-
The boundary of the thin disc as the mirror image of a record.
-/
import Canon.Lasagna.SphereProduct.Proofs.CapCup.ThinCurve
import Canon.Lasagna.SphereProduct.Proofs.LikePair.PlacedMirror
import Canon.Lasagna.SphereProduct.Proofs.LikePair.Turned

/-!
# Thin circles as mirror images

## Main results

* `StatementNotions.LikePair.IsThinCircle.isFramedMirror`: a thin circle with the other parallels is
  the mirror image of a link with these curves.
-/

open Metric Set Function
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.LikePair

open Lasagna

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {m n : ℕ} {L : Knot.Link (𝓡 3) E3 m} {T : Knot.Tube L} {Z : SphereLink} {j : Fin m}
  {s b : ℝ} {q : Fin m → ℕ}

/-- Parallels along the components run forwards. -/
theorem direction_eq_one (a : Strand ((q, 0) : (Fin m → ℕ) × (Fin m → ℕ))) : a.direction = 1 := by
  obtain ⟨i, x | x⟩ := a
  exacts [rfl, x.elim0]

/-- The directions of the parallels of the other components. -/
theorem mem_tangents_cable_update {L : Knot.Link (𝓡 3) S3 m} {T : Knot.Tube L}
    {v : TangentBundle (𝓡 3) S3} :
    v ∈ (cable T (Function.update q j 0, 0)).tangents ↔ ∃ a : OtherStrand q j, ∃ t c : ℝ, 0 < c ∧
      v = ⟨T a.1.1 (t, a.1.point),
        c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => T a.1.1 (s, a.1.point)) t (1 : ℝ)⟩ := by
  have key : ∀ i z (t c : ℝ), (⟨T i (1 * t, z), c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3)
      (fun s => T i (1 * s, z)) t (1 : ℝ)⟩ : TangentBundle (𝓡 3) S3) =
        ⟨T i (t, z), c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => T i (s, z)) t (1 : ℝ)⟩ := fun i z t c => by
    have h : (fun s => T i (1 * s, z)) = fun s => T i (s, z) := funext fun s => by rw [one_mul]
    exact congrArg (fun f : ℝ → S3 => (⟨f t, c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) f t (1 : ℝ)⟩ :
      TangentBundle (𝓡 3) S3)) h
  rw [(Shape.isPlaced_cable T (Function.update q j 0, 0)).tangents_eq]
  constructor
  · rintro ⟨⟨i, x | x⟩, t, c, hc, rfl⟩
    · have hi : i ≠ j := by
        rintro rfl
        exact (Fin.cast (Function.update_self i 0 q) x).elim0
      exact ⟨⟨⟨i, .inl (Fin.cast (Function.update_of_ne hi 0 q) x)⟩, hi⟩, t, c, hc, key _ _ _ _⟩
    · exact x.elim0
  · rintro ⟨⟨⟨i, x | x⟩, hi⟩, t, c, hc, rfl⟩
    · exact ⟨⟨i, .inl (Fin.cast (Function.update_of_ne hi 0 q).symm x)⟩, t, c, hc,
        (key _ _ _ _).symm⟩
    · exact x.elim0

/-- **A thin circle** with the parallels of the other components is the mirror image of every link
whose mirror has these curves. -/
theorem IsThinCircle.isFramedMirror
    (h : IsThinCircle T.toSphere j s b (7 / 12) (1 / 12)
      (cable T.toSphere (Function.update q j 0, 0)) Z) (hs : 0 < s) (hs1 : s < 1)
    (hR : ∀ p, T.toSphere j p ∉ (cable T.toSphere (Function.update q j 0, 0)).carrier)
    {Y : Knot.Link (𝓡 3) E3 n} (e : Fin n ≃ OtherStrand q j ⊕ Unit)
    (hY : ∀ i t, Y.mirror i t = Sum.elim (fun a => T a.1.1 (t, a.1.point))
      (fun _ => T j (bend s b t, 7 / 12 + (reach s t / 12 : ℝ))) (e i)) : IsFramedMirror Z Y := by
  have hc : ∀ i, (Y.mirror.toSphere i : ℝ → S3) = Sum.elim
      (fun a t => T.toSphere a.1.1 (t, a.1.point))
      (fun _ t => T.toSphere j (bend s b t, (7 / 12 + 1 / 12 * reach s t : ℝ))) (e i) :=
    fun i => funext fun t => by
      refine (congrArg Knot.stereoInv (hY i t)).trans ?_
      rcases e i with a | a
      · rfl
      · refine congrArg (fun z : ℂ => Knot.stereoInv (T j (bend s b t, z))) ?_
        push_cast
        ring
  rw [IsFramedMirror]
  ext v
  rw [h.mem_tangents_iff hs hs1 hR, mem_tangents_cable_update]
  constructor
  · rintro (⟨a, t, c, hc0, rfl⟩ | ⟨t, c, hc0, rfl⟩)
    · refine ⟨e.symm (.inl a), t, c, hc0, ?_⟩
      rw [hc, e.apply_symm_apply]
      rfl
    · refine ⟨e.symm (.inr ()), t, c, hc0, ?_⟩
      rw [hc, e.apply_symm_apply]
      rfl
  · rintro ⟨i, t, c, hc0, rfl⟩
    rw [hc]
    rcases e i with a | a
    · exact .inl ⟨a, t, c, hc0, rfl⟩
    · exact .inr ⟨t, c, hc0, rfl⟩

end StatementNotions.LikePair

end
