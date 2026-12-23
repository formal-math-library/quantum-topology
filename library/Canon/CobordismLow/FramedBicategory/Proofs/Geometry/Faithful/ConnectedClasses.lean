import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.Invariance
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.MapTurns
import Canon.Lemmas.CobordismLow.ClassCounting

/-!
# The classes of one connected framed surface

A framed 2-bordism into the empty bordism with a handle system gives coordinates to all its
reframings, and equivalent reframings have coordinates related by moves. An evaluation of
parameters whose values are classes of reframings therefore separates the classes of parameters,
as soon as every class of a reframing is a value.

## Main results

* `CobordismLow.HandleSystem.equiv_of_cell_eq`: evaluation separates the classes of parameters.
-/

noncomputable section

open Set Function Bundle
open scoped Manifold ContDiff

namespace CobordismLow.HandleSystem

open Canon CategoryTheory

variable {M N : FramedBordism FramedPoints.empty FramedPoints.empty} {S : FramedTwoBordism M N}
  {ι : Type} [Fintype ι] [DecidableEq ι] {g n : ℕ}
  {C : EndCapping S.toSurface.orientation.Space ι}

/-- An evaluation of parameters of genus `g` by cells which is constant on classes separates the
classes, if the classes of the reframings of `S` are values of it and the coordinates reach every
class; if moreover, in genus zero, rotating a leg multiplies the map of a reframing by a power of
one map, and, for a handle without legs of nonzero degree, so does turning the handle. -/
theorem equiv_of_cell_eq (H : HandleSystem C g n S.toSurface.coframe) {q : ι → ℤ}
    (hq : ∀ l, H.chart.HasDegree S.toSurface.coframe (.inr l) (q l))
    (E : HandleMoves.Params ι → (M ⟶ N))
    (hE : ∀ x y, HandleMoves.Equiv q x y → E x = E y)
    (hreach : ∀ x : HandleMoves.Params ι, x.handles.length = g →
      ∃ (h : S.toSurface.orientation.Space → ℂ) (_ : IsCircleMap h),
        HandleMoves.Equiv q (H.params fun w ↦ h w.proj * S.toSurface.coframe w) x)
    (hsurj : ∀ (h : S.toSurface.orientation.Space → ℂ) (hh : IsCircleMap h),
      ∃ x : HandleMoves.Params ι, x.handles.length = g ∧
        E x = FramedTwoCell.mk (S.reframe h hh))
    (hleg : g = 0 → ∀ i, ∃ (h₁ : S.toSurface.orientation.Space → ℂ) (hh₁ : IsCircleMap h₁),
      ∀ (x : HandleMoves.Params ι) (h : S.toSurface.orientation.Space → ℂ) (hh : IsCircleMap h)
        (m : ℤ), x.handles.length = 0 → E x = FramedTwoCell.mk (S.reframe h hh) →
          E ⟨x.handles, x.shift + Pi.single i m⟩ =
            FramedTwoCell.mk (S.reframe (h * h₁ ^ m) (hh.mul (hh₁.zpow m))))
    (hmid : g = 1 → (∀ i, q i = 0) → ∃ (h₂ h₀ : S.toSurface.orientation.Space → ℂ)
      (hh₂ : IsCircleMap h₂) (hh₀ : IsCircleMap h₀), ∀ d : ℤ,
        E ⟨[(0, d)], 0⟩ = FramedTwoCell.mk (S.reframe (h₂ * h₀ ^ d) (hh₂.mul (hh₀.zpow d))))
    {x y : HandleMoves.Params ι} (hx : x.handles.length = g) (hy : y.handles.length = g)
    (h : E x = E y) : HandleMoves.Equiv q x y := by
  have hΘ := S.toSurface.isCoframing_coframe
  refine HandleMoves.equiv_of_eval_eq
      (R := {f : S.toSurface.orientation.Space → ℂ // IsCircleMap f})
    g (H.sum_add_two_mul_eq_two hΘ hq) E (fun T ↦ FramedTwoCell.mk (S.reframe T.1 T.2))
    (fun T ↦ H.params fun w ↦ T.1 w.proj * S.toSurface.coframe w) hE (fun T ↦ H.length_params _)
    (fun T T' e ↦ S.equiv_params_of_isEquivalent_reframe H hq T.2 T'.2
      (FramedTwoCell.mk_eq_mk_iff.1 e))
    (fun z hz ↦ let ⟨f, hf, e⟩ := hreach z hz; ⟨⟨f, hf⟩, e⟩)
    (fun T ↦ hsurj T.1 T.2) ?_ ?_ hx hy h
  · intro hg i
    obtain ⟨h₁, hh₁, hrot⟩ := hleg hg i
    refine ⟨H.legTurns fun w ↦ h₁ w.proj * S.toSurface.coframe w, fun z T m hz e ↦
      ⟨⟨T.1 * h₁ ^ m, T.2.mul (hh₁.zpow m)⟩, hrot z T.1 T.2 m hz e, ?_⟩⟩
    subst hg
    have e₁ : (H.params fun w ↦ (T.1 * h₁ ^ m) w.proj * S.toSurface.coframe w) =
        ⟨(H.params fun w ↦ T.1 w.proj * S.toSurface.coframe w).handles,
          (H.params fun w ↦ T.1 w.proj * S.toSurface.coframe w).shift +
            m • H.legTurns fun w ↦ h₁ w.proj * S.toSurface.coframe w⟩ :=
      HandleMoves.Params.ext (by simp [params])
        ((H.legTurns_mul hΘ T.2 (hh₁.zpow m)).trans (by rw [H.legTurns_zpow hΘ hh₁]; rfl))
    exact e₁ ▸ Relation.EqvGen.refl _
  · intro hg h0
    obtain ⟨h₂, h₀, hh₂, hh₀, hfam⟩ := hmid hg h0
    subst hg
    set v := H.handleTurns (fun w ↦ h₂ w.proj * S.toSurface.coframe w) 0
    set d₀ := H.handleTurns (fun w ↦ h₀ w.proj * S.toSurface.coframe w) 0 -
      H.handleTurns S.toSurface.coframe 0
    refine ⟨v.1, v.2, d₀.1, d₀.2, H.legTurns fun w ↦ h₂ w.proj * S.toSurface.coframe w,
      H.legTurns fun w ↦ h₀ w.proj * S.toSurface.coframe w, fun d ↦
      ⟨⟨h₂ * h₀ ^ d, hh₂.mul (hh₀.zpow d)⟩, hfam d, ?_⟩⟩
    have e₂ : (H.params fun w ↦ (h₂ * h₀ ^ d) w.proj * S.toSurface.coframe w) =
        ⟨[(v.1 + d * d₀.1, v.2 + d * d₀.2)],
          (H.legTurns fun w ↦ h₂ w.proj * S.toSurface.coframe w) +
            d • H.legTurns fun w ↦ h₀ w.proj * S.toSurface.coframe w⟩ := by
      refine HandleMoves.Params.ext ?_ ((H.legTurns_mul hΘ hh₂ (hh₀.zpow d)).trans
        (by rw [H.legTurns_zpow hΘ hh₀]))
      simp only [params, List.ofFn_succ, List.ofFn_zero, List.cons.injEq, and_true,
        H.handleTurns_mul hΘ hh₂ (hh₀.zpow d), H.handleTurns_zpow hΘ hh₀]
      ext <;> simp [v, d₀] <;> ring
    exact e₂ ▸ Relation.EqvGen.refl _

end CobordismLow.HandleSystem
