/-
Classes of discs with a constant point appended.
-/
import Canon.FloerAnalysis.Domain
import Canon.Lemmas.FloerAnalysis.Stab.Splitting
import Canon.Lemmas.SymmetricProduct.Basic

/-!
# Classes with a constant point appended

If appending the point `e` carries the tori of two families into those of two larger families, it
carries classes of Whitney discs to classes of Whitney discs.  At every point other than `e` the
multiplicities stay, so the domain stays.

## Main definitions

* `FloerAnalysis.BP.appendDisc`, `FloerAnalysis.BP.appendClass`: a disc and a class with the
  constant point appended.

## Main results

* `FloerAnalysis.BP.hasMultiplicity_appendDisc`: multiplicities away from the point stay.
* `FloerAnalysis.BP.isClassMultiplicity_appendClass`: the same for classes.
-/

noncomputable section

open Set Metric SymmetricProductSpace HeegaardFloer
open scoped Topology

namespace FloerAnalysis.BP

variable {S : Type*} [TopologicalSpace S] {d : ℕ}

/-- The disc with the constant point `e` appended. -/
def appendDisc (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) (e : S) :
    C(closedBall (0 : ℂ) 1, SymmetricProductSpace S (d + 1)) where
  toFun z := appendPoint (u z, e)
  continuous_toFun := continuous_appendPoint.comp (u.continuous.prodMk continuous_const)

/-- The points of the appended disc. -/
theorem diskExtension_appendDisc (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) (e : S)
    (z : ℂ) : diskExtension (appendDisc u e) z = appendPoint (diskExtension u z, e) := by
  unfold diskExtension
  split_ifs <;> rfl

/-- The points of the appended disc are `e` and the points of the disc. -/
theorem points_diskExtension_appendDisc (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))
    (e : S) (z : ℂ) :
    points (diskExtension (appendDisc u e) z) = e ::ₘ points (diskExtension u z) := by
  rw [diskExtension_appendDisc, points_appendPoint]

variable {a b : Fin d → Set S} {a' b' : Fin (d + 1) → Set S} {e : S}
  {x y : SymmetricProductSpace S d}

/-- A Whitney disc with a constant point appended is a Whitney disc. -/
theorem isWhitneyDisk_appendDisc (ha : ∀ t ∈ torus a, appendPoint (t, e) ∈ torus a')
    (hb : ∀ t ∈ torus b, appendPoint (t, e) ∈ torus b')
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyDisk (torus a) (torus b) x y u) :
    IsWhitneyDisk (torus a') (torus b') (appendPoint (x, e)) (appendPoint (y, e))
      (appendDisc u e) :=
  ⟨fun z hz => congrArg (fun t => appendPoint (t, e)) (hu.1 z hz),
    fun z hz => congrArg (fun t => appendPoint (t, e)) (hu.2.1 z hz),
    fun z h₁ h₂ => ha _ (hu.2.2.1 z h₁ h₂), fun z h₁ h₂ => hb _ (hu.2.2.2 z h₁ h₂)⟩

/-- The class of the discs with the constant point `e` appended. -/
def appendClass (ha : ∀ t ∈ torus a, appendPoint (t, e) ∈ torus a')
    (hb : ∀ t ∈ torus b, appendPoint (t, e) ∈ torus b') :
    WhitneyClass (torus a) (torus b) x y →
      WhitneyClass (torus a') (torus b') (appendPoint (x, e)) (appendPoint (y, e)) :=
  Quot.lift (fun u => Quot.mk _ ⟨appendDisc u.1 e, isWhitneyDisk_appendDisc ha hb u.2⟩)
    fun u v h => by
      obtain ⟨F⟩ := h
      refine Quot.sound ⟨?_⟩
      exact
        { toFun := fun p => appendPoint (F p, e)
          continuous_toFun := continuous_appendPoint.comp (F.continuous.prodMk continuous_const)
          map_zero_left := fun z => congrArg (fun t => appendPoint (t, e)) (F.apply_zero z)
          map_one_left := fun z => congrArg (fun t => appendPoint (t, e)) (F.apply_one z)
          prop' := fun t => isWhitneyDisk_appendDisc ha hb (F.prop' t) }

section Multiplicity

variable [ChartedSpace ℂ S]

/-- A transverse crossing of a divisor stays one when another point is appended. -/
theorem isTransverseCrossing_appendDisc {p : S} (hpe : p ≠ e)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {z₀ : ℂ} {ε : ℤ}
    (h : IsTransverseCrossing SymmetricProductSpace.mk p u z₀ ε) :
    IsTransverseCrossing SymmetricProductSpace.mk p (appendDisc u e) z₀ ε := by
  obtain ⟨huniq, r, L, hr, hrc, hrm, hrest⟩ := h
  refine ⟨fun q hq => ?_, r, L, hr, hrc, ?_, hrest⟩
  · obtain ⟨q', hq'⟩ := mk_surjective (diskExtension u z₀)
    have he : mk q = mk (Fin.cons e q' : Fin (d + 1) → S) := by
      rw [← appendPoint_mk, hq', hq, diskExtension_appendDisc]
    obtain ⟨σ, hσ⟩ := (mk_eq_mk_iff _ _).1 he
    obtain ⟨k, hk, hk'⟩ := huniq q' hq'
    refine ⟨σ k.succ, ?_, fun l hl => ?_⟩
    · have := congrFun hσ k.succ
      simp only [Fin.cons_succ, Function.comp_apply] at this
      exact this.symm.trans hk
    · obtain ⟨m, rfl⟩ := σ.surjective l
      have := congrFun hσ m
      simp only [Function.comp_apply] at this
      rw [← this] at hl
      refine congrArg σ ?_
      induction m using Fin.cases with
      | zero => exact absurd hl.symm hpe
      | succ m => exact congrArg Fin.succ (hk' m hl)
  · filter_upwards [hrm] with z ⟨q, hq, k, hk⟩
    refine ⟨Fin.cons e q, ?_, k.succ, by simpa using hk⟩
    rw [diskExtension_appendDisc, ← hq, appendPoint_mk]

/-- The multiplicity at a point other than the appended one stays. -/
theorem hasMultiplicity_appendDisc {p : S} (hpe : p ≠ e)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {n : ℤ}
    (h : HasMultiplicity SymmetricProductSpace.mk p u n) :
    HasMultiplicity SymmetricProductSpace.mk p (appendDisc u e) n := by
  obtain ⟨Z, ε, hZ, htr, hn⟩ := h
  refine ⟨Z, ε, fun z hz => ?_, fun z₀ hz₀ =>
    ⟨(htr z₀ hz₀).1, isTransverseCrossing_appendDisc hpe (htr z₀ hz₀).2⟩, hn⟩
  rw [← hZ z hz]
  constructor
  · rintro ⟨q, hq, k, hk⟩
    obtain ⟨q', hq'⟩ := mk_surjective (diskExtension u z)
    have hmem : p ∈ points (diskExtension (appendDisc u e) z) := by
      rw [← hq]
      exact mem_points_mk.2 ⟨k, hk⟩
    rw [points_diskExtension_appendDisc, Multiset.mem_cons, ← hq', mem_points_mk] at hmem
    obtain ⟨m, hm⟩ := hmem.resolve_left hpe
    exact ⟨q', hq', m, hm⟩
  · rintro ⟨q, hq, k, hk⟩
    refine ⟨Fin.cons e q, ?_, k.succ, by simpa using hk⟩
    rw [diskExtension_appendDisc, ← hq, appendPoint_mk]

/-- The multiplicity of the class with the point appended, away from that point. -/
theorem isClassMultiplicity_appendClass (ha : ∀ t ∈ torus a, appendPoint (t, e) ∈ torus a')
    (hb : ∀ t ∈ torus b, appendPoint (t, e) ∈ torus b') {p : S} (hpe : p ≠ e)
    {φ : WhitneyClass (torus a) (torus b) x y} {n : ℤ} (h : IsClassMultiplicity a b p φ n) :
    IsClassMultiplicity a' b' p (appendClass ha hb φ) n := by
  obtain ⟨u, hu, rfl, hn⟩ := h
  exact ⟨appendDisc u e, isWhitneyDisk_appendDisc ha hb hu, rfl, hasMultiplicity_appendDisc hpe hn⟩

end Multiplicity

end FloerAnalysis.BP
