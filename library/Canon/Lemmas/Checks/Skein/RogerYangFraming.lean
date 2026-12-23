/-
The framing of a knot is part of its class among the generalized framed links.
-/
import Canon.Skein.RogerYang.Link
import Canon.Lemmas.Checks.Skein.TwistedRing

/-!
# The framing is part of the class of a generalized framed link

A generalized framed link that misses the lines over the punctures consists of closed bands, and so
do the links isotopic to it.  In the plane it has a framing, and this depends only on the class.  So
the rings around the origin with different numbers of full twists have different classes, though one
circle is an edge of all of them.

## Main results

* `Checks.RogerYangFraming.hasFraming_iff_of_mk_eq_mk`: the framing depends only on the class.
* `Checks.RogerYangFraming.mk_eq_mk_twistedRing_iff`: the classes of the twisted rings.
-/

noncomputable section

namespace Checks.RogerYangFraming

open Set Skein Skein.RogerYang TwistedRing
open scoped Manifold ContDiff

/-- A parametrised link misses the lines over the punctures exactly when it has no arc. -/
theorem forall_notMem_iff {Sbar : Type*} [TopologicalSpace Sbar]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] {V : Set Sbar} {n m : ℕ}
    {c : Fin n → ℝ × ℝ → Sbar × ℝ} {a : Fin m → ℝ × ℝ → Sbar × ℝ} (h : IsLinkParam V c a) :
    (∀ p ∈ bandSystemSet c a, p.1 ∉ V) ↔ m = 0 := by
  constructor
  · intro h0
    refine Nat.eq_zero_of_not_pos fun hm => ?_
    have hp : ((0, 0) : ℝ × ℝ) ∈ bandRect := by simp [bandRect]
    exact h0 (a ⟨0, hm⟩ (0, 0)) (.inr (mem_iUnion.2 ⟨⟨0, hm⟩, (0, 0), hp, rfl⟩))
      ((h.2.2.2.2.2.1 ⟨0, hm⟩ _ hp).2 (.inl rfl))
  · rintro rfl p (hp | hp)
    · exact h.2.1 p hp
    · obtain ⟨j, -⟩ := mem_iUnion.1 hp
      exact j.elim0

variable {V : Set (EuclideanSpace ℝ (Fin 2))} {L L' : Link V}

/-- The link misses the lines over the punctures, and `z` is its framing integral in space. -/
def HasFraming (L : Link V) (z : ℝ) : Prop :=
  (∀ p ∈ L.1, p.1 ∉ V) ∧ ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ),
    IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) b ∧ L.1 = bandSet b ∧
      (framingIntegral fun i p => toSpace (b i p)) = z

/-- The framing integral does not depend on the presentation. -/
theorem framingIntegral_eq {n n' : ℕ} {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
    {b' : Fin n' → ℝ × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
    (hb : IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) b) (hb' : IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) b')
    (h : bandSet b = bandSet b') :
    (framingIntegral fun i p => toSpace (b i p)) = framingIntegral fun i p => toSpace (b' i p) :=
  (isBandFamily_toSpace hb').framingIntegral_eq_of_bandSet_eq (isBandFamily_toSpace hb)
    ((bandSet_comp toSpace b).trans ((congrArg _ h).trans (bandSet_comp toSpace b').symm))

/-- Isotopic links have one framing. -/
theorem hasFraming_iff_of_isotopicB (h : L.IsotopicB L') (z : ℝ) :
    HasFraming L z ↔ HasFraming L' z := by
  obtain ⟨n, m, c, a, hs, hP, h0, h1⟩ := h
  unfold HasFraming
  rw [h0, h1, forall_notMem_iff (hP 0 (by simp)), forall_notMem_iff (hP 1 (by simp))]
  refine and_congr_right fun hm => ?_
  subst hm
  have key (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      (∃ (k : ℕ) (b : Fin k → ℝ × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ),
        IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) b ∧ bandSystemSet (c u) (a u) = bandSet b ∧
          (framingIntegral fun i p => toSpace (b i p)) = z) ↔
        (framingIntegral fun i p => toSpace (c u i p)) = z := by
    have hset : bandSystemSet (c u) (a u) = bandSet (c u) := by simp [bandSystemSet, arcBandSet]
    rw [hset]
    constructor
    · rintro ⟨k, b, hb, he, rfl⟩
      exact framingIntegral_eq (hP u hu).1 hb he
    · exact fun h => ⟨n, c u, (hP u hu).1, rfl, h⟩
  rw [key 0 (by simp), key 1 (by simp), framingIntegral_eq_of_family
    (F := fun u i p => toSpace (c u i p)) (fun i => contMDiff_toSpace.comp (hs.1 i))
    fun u hu => isBandFamily_toSpace (hP u hu).1]

/-- The framing depends only on the class. -/
theorem hasFraming_iff_of_mk_eq_mk (h : LinkClass.mk L = LinkClass.mk L') (z : ℝ) :
    HasFraming L z ↔ HasFraming L' z := by
  replace h := Quot.eqvGen_exact h
  induction h with
  | rel L L' h => exact hasFraming_iff_of_isotopicB h z
  | refl L => rfl
  | symm L L' _ ih => exact ih.symm
  | trans L L' L'' _ _ ih ih' => exact ih.trans ih'

/-- The twisted rings are framed knots of the plane punctured at the origin. -/
theorem isLinkParam_twistedRing (k : ℤ) :
    IsLinkParam ({!₂[0, 0]} : Set (EuclideanSpace ℝ (Fin 2))) (fun _ : Fin 1 => twistedRing k)
      (fun j : Fin 0 => (j.elim0 : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ)) :=
  ⟨isBandFamily_twistedRing k, by rintro _ ⟨-, s, t, ht, rfl⟩; exact fst_twistedRing_ne k ht,
    fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
    fun j => j.elim0, by simp [arcBandSet]⟩

/-- **The framing is part of the class**: the twisted rings, framed knots along one circle, have
different classes for different numbers of twists. -/
theorem mk_eq_mk_twistedRing_iff {k k' : ℤ}
    {L L' : Link ({!₂[0, 0]} : Set (EuclideanSpace ℝ (Fin 2)))}
    (hL : L.1 = bandSet fun _ : Fin 1 => twistedRing k)
    (hL' : L'.1 = bandSet fun _ : Fin 1 => twistedRing k') :
    LinkClass.mk L = LinkClass.mk L' ↔ k = k' := by
  constructor
  · intro h
    obtain ⟨-, n, b, hb, he, h1⟩ := (hasFraming_iff_of_mk_eq_mk h _).1
      ⟨hL ▸ (isLinkParam_twistedRing k).2.1, 1, _, isBandFamily_twistedRing k, hL, rfl⟩
    rw [framingIntegral_eq hb (isBandFamily_twistedRing k') (he.symm.trans hL'),
      framingIntegral_twistedRing, framingIntegral_twistedRing] at h1
    exact_mod_cast (mul_left_cancel₀ (by positivity : (4 * Real.pi) ≠ 0) h1).symm
  · rintro rfl
    rw [Subtype.ext (hL.trans hL'.symm)]

end Checks.RogerYangFraming
