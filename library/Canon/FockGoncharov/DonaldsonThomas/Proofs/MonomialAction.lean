import Canon.FockGoncharov.DonaldsonThomas.Proofs.GroupAction
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.MonomialMap

/-!
# Relations of framed local systems that are monomial maps

On the sphere with three punctures, for `m = 2`, the exchange matrix is zero: runs are monomial
maps, and so are the elements of the Weyl groups.  Invertible monomial maps compose, so every
element of `Γ_S × W ^ n × Out(PGL_m)` is one.

## Main definitions

* `GarsideBaxter.DonaldsonThomas.IsMonomialRel`: a relation that is an invertible monomial map.

## Main statements

* `GarsideBaxter.DonaldsonThomas.IsMonomialRel.comp`: composition.
* `GarsideBaxter.DonaldsonThomas.IsSystemRun.isMonomialRel`: runs at the zero matrix.
* `GarsideBaxter.DonaldsonThomas.isMonomialRel_groupImage`: the elements of the group.
-/

open Cluster FockGoncharov Surface

noncomputable section

namespace GarsideBaxter.DonaldsonThomas

universe u

variable {M : Type u} [TopologicalSpace M] {P : Finset M} {m : ℕ} {F E : Type*} [Fintype F]
  {T : IdealTriangulation ↥((P : Set M)ᶜ) F E}

variable (T) in
/-- Generically the systems with the coordinates `x` in `T` have images, all with the coordinates
`∏ j, x j ^ A i j`, for an invertible integral matrix `A`. -/
def IsMonomialRel (Φ : SystemRel m P) : Prop :=
  ∃ A B : Matrix (InnerVertex T.side m) (InnerVertex T.side m) ℤ, A * B = 1 ∧
    HoldsGenerically fun K _ _ x => ImageAt T T Φ K x fun i => ∏ j, x j ^ A i j

/-- Monomial maps compose. -/
theorem IsMonomialRel.comp {Φ Ψ : SystemRel m P} (h : IsMonomialRel T Φ)
    (h' : IsMonomialRel T Ψ) : IsMonomialRel T (Φ.comp Ψ) := by
  classical
  obtain ⟨A, B, hAB, h⟩ := h
  obtain ⟨A', B', hAB', h'⟩ := h'
  refine ⟨A' * A, B * B', ?_, (h.and (h'.comp_monomial hAB)).mono fun K _ _ x hx hh L hL => ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, hAB, Matrix.one_mul, hAB']
  · obtain ⟨⟨L', hL'⟩, hall⟩ := hh.1 L hL
    obtain ⟨⟨L'', hL''⟩, -⟩ := hh.2.2 L' (hall L' hL')
    refine ⟨⟨L'', L', hL', hL''⟩, fun N ⟨N', hN', hN⟩ => ?_⟩
    have := (hh.2.2 N' (hall N' hN')).2 N hN
    simpa only [prod_zpow_prod_zpow hx] using this

/-- A relation equivalent to a monomial map is the monomial map. -/
theorem IsMonomialRel.congr {Φ Ψ : SystemRel m P} (h : IsMonomialRel T Φ)
    (he : ∀ (K : Type) [Field K] (L L' : FramedLocalSystem K m P), Φ K L L' ↔ Ψ K L L') :
    IsMonomialRel T Ψ := by
  obtain ⟨A, B, hAB, h⟩ := h
  exact ⟨A, B, hAB, h.mono fun K _ _ x _ hh L hL => by simpa only [he K] using hh L hL⟩

/-- At the zero exchange matrix a run is a monomial map. -/
theorem IsSystemRun.isMonomialRel {Φ : SystemRel m P} (h : IsSystemRun T T Φ)
    (h0 : mTriangulationExchange T m = 0) : IsMonomialRel T Φ := by
  classical
  obtain ⟨ks, e, -, h⟩ := h
  obtain ⟨s, hs, hrun⟩ := exists_xMutationRun_zero (I := InnerVertex T.side m) ks
  refine ⟨Matrix.of fun i => Pi.single (e i) (s (e i)),
    Matrix.of fun i j => if e j = i then s i else 0, ?_, h.mono fun K _ _ x _ hh => ?_⟩
  · ext i l
    rw [Matrix.mul_apply, Finset.sum_eq_single (e i) (fun j _ hj => by simp [hj]) (by simp)]
    by_cases hl : i = l
    · subst hl
      simp [hs]
    · simp [Ne.symm hl, Matrix.one_apply_ne hl]
  · convert hh using 2 with i
    rw [h0, hrun, Finset.prod_eq_single (e i) (fun j _ hj => by simp [hj]) (by simp)]
    simp

/-- **An element of the group is a monomial map** at the zero exchange matrix, when transport by
the homeomorphism and the involution are runs and the Weyl image is a monomial map. -/
theorem isMonomialRel_groupImage {h : M ≃ₜ M} {hh : ∀ p, h p ∈ P ↔ p ∈ P}
    {w : P → Equiv.Perm (Fin m)} {dual : Bool} (h0 : mTriangulationExchange T m = 0)
    (hpush : IsSystemRun T T (SystemRel.pushforward m h hh))
    (hweyl : IsMonomialRel T fun _ _ (L L' : FramedLocalSystem _ m P) => IsWeylImage w L L')
    (hdual : IsSystemRun T T fun _ _ (L L' : FramedLocalSystem _ m P) => IsDualSystem L L') :
    IsMonomialRel T (groupImage h hh w dual) := by
  cases dual with
  | false =>
    exact ((hpush.isMonomialRel h0).comp hweyl).congr fun K _ L L' => by
      simp [SystemRel.comp, SystemRel.pushforward, groupImage, IsGroupImage]
  | true =>
    exact (((hpush.isMonomialRel h0).comp hweyl).comp (hdual.isMonomialRel h0)).congr
      fun K _ L L' => by simp [SystemRel.comp, SystemRel.pushforward, groupImage, IsGroupImage]

end GarsideBaxter.DonaldsonThomas
