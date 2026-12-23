import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Exact.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

/-!
# The group algebra of a quotient group

Let `K → M → N` be an exact sequence of commutative groups with `M → N` surjective. A homomorphism
from the group algebra of `N` is one from that of `M` that is trivial on `K`.

## Main results

* `ComplementaryLemmas.GroupAlgebra.isPushout_of_mulExact`
-/

universe u

open CategoryTheory Limits MonoidAlgebra

noncomputable section

namespace ComplementaryLemmas.GroupAlgebra

variable {R K M N : Type u} [CommRing R] [CommGroup K] [CommGroup M] [CommGroup N] {ψ : K →* M}
  {φ : M →* N}

/-- A homomorphism from the group algebra of `M` that is trivial on `K` factors through that of the
quotient. -/
theorem exists_comp_eq {T : Type*} [CommRing T] (hφ : Function.Surjective φ)
    (h : ∀ m, φ m = 1 → m ∈ ψ.range) (a : R[M] →+* T) (b : R →+* T)
    (hab : ∀ k r, a (single (ψ k) r) = b r) :
    ∃ c : R[N] →+* T, (∀ x, c (mapDomain φ x) = a x) ∧ ∀ r, c (single 1 r) = b r := by
  let g : M →* Tˣ := ((a : R[M] →* T).comp (of R M)).toHomUnits
  have hg : φ.ker ≤ g.ker := fun m hm ↦ by
    obtain ⟨k, rfl⟩ := h m hm
    exact Units.ext ((hab k 1).trans b.map_one)
  let χ := φ.liftOfSurjective hφ ⟨g, hg⟩
  have hχ (m : M) : (χ (φ m) : T) = a (single m 1) :=
    congrArg Units.val (φ.liftOfRightInverse_comp_apply _ _ ⟨g, hg⟩ m)
  let c := liftNCRingHom b ((Units.coeHom T).comp χ) fun _ _ ↦ .all _ _
  have hc (n : N) (r : R) : c (single n r) = b r * χ n := liftNC_single _ _ _ _
  refine ⟨c, fun x ↦ ?_, fun r ↦ (hc 1 r).trans (by simp)⟩
  induction x using MonoidAlgebra.induction_linear with
  | zero => rw [mapDomain_zero, map_zero, map_zero]
  | add x y hx hy => rw [mapDomain_add, map_add, map_add, hx, hy]
  | single m r =>
    rw [mapDomain_single, hc, hχ, ← hab 1, ← map_mul, single_mul_single, map_one, one_mul, mul_one]

/-- The group algebra of `N` is a quotient of that of `M`. -/
theorem surjective_mapDomain (hφ : Function.Surjective φ) :
    Function.Surjective (mapDomain φ : R[M] → R[N]) := fun y ↦ by
  induction y using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, mapDomain_zero φ⟩
  | add y y' hy hy' =>
    obtain ⟨x, rfl⟩ := hy
    obtain ⟨x', rfl⟩ := hy'
    exact ⟨x + x', mapDomain_add φ x x'⟩
  | single n r =>
    obtain ⟨m, rfl⟩ := hφ n
    exact ⟨single m r, mapDomain_single⟩

/-- **The group algebra of a quotient group** is the pushout of the group algebras. -/
theorem isPushout_of_mulExact (hφ : Function.Surjective φ) (h : Function.MulExact ψ φ) :
    IsPushout (CommRingCat.ofHom (mapDomainBialgHom R ψ : R[K] →+* R[M]))
      (CommRingCat.ofHom (Bialgebra.counitAlgHom R R[K] : R[K] →+* R))
        (CommRingCat.ofHom (mapDomainBialgHom R φ : R[M] →+* R[N]))
          (CommRingCat.ofHom (algebraMap R R[N])) := by
  have w (x : R[K]) : mapDomain φ (mapDomain ψ x) =
      algebraMap R R[N] (Bialgebra.counitAlgHom R R[K] x) := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [mapDomain_add, mapDomain_add, hx, hy, map_add, map_add]
    | single k r => simp [(h _).2 ⟨k, rfl⟩]
  have key {T : CommRingCat.{u}} (a : CommRingCat.of R[M] ⟶ T) (b : CommRingCat.of R ⟶ T)
      (hab : CommRingCat.ofHom (mapDomainBialgHom R ψ : R[K] →+* R[M]) ≫ a =
        CommRingCat.ofHom (Bialgebra.counitAlgHom R R[K] : R[K] →+* R) ≫ b) :=
    exists_comp_eq hφ (fun m hm ↦ (h m).1 hm) a.hom b.hom fun k r ↦ by
      have h := congrArg (fun q ↦ q.hom (single k r)) hab
      simpa using h
  choose c hc hc' using @key
  exact ⟨⟨CommRingCat.hom_ext (RingHom.ext w)⟩, ⟨PushoutCocone.IsColimit.mk _
    (fun s ↦ CommRingCat.ofHom (c s.inl s.inr s.condition))
    (fun s ↦ CommRingCat.hom_ext (RingHom.ext (hc _ _ s.condition)))
    (fun s ↦ CommRingCat.hom_ext (RingHom.ext (hc' _ _ s.condition)))
    fun s m hm _ ↦ CommRingCat.hom_ext (RingHom.ext fun y ↦ by
      obtain ⟨x, rfl⟩ := surjective_mapDomain hφ y
      exact (congrArg (fun q ↦ q.hom x) hm).trans (hc _ _ s.condition x).symm)⟩⟩

end ComplementaryLemmas.GroupAlgebra
