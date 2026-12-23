/-
The mapping class group of a pointed surface acting on the fundamental group, and the null sets
of the Lebesgue class of a space of representations.
-/
import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup.Core
import Canon.Goldman.RepresentationSpace
import Canon.Surface.Homeotopy
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Pointed mapping classes and the Lebesgue class of representations

Let `S` be an oriented surface with a base point `x`.  Its mapping classes act on the fundamental
group at `x` by automorphisms, and so on the representations of this group in a Lie group.  The
representations form a manifold near each nonsingular one, so the nonsingular ones carry a measure
class, that of Lebesgue measure in smooth coordinates.

## Main definitions

* `FurtherTheorems.PickrellXia.fundamentalGroupAction o x`: the action of `Mod(S, x)` on `π₁(S, x)`.
* `FurtherTheorems.PickrellXia.IsLebesgueNull I A`: the set `A` of representations is null for the
  Lebesgue class of the nonsingular ones.
-/

open MeasureTheory TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.PickrellXia

section Loops

variable {S : Type*} [TopologicalSpace S] {x : S}

/-- A map that fixes `x` acts on the class of a loop at `x` by composition. -/
theorem map_mk (f : C(S, S)) (h : f x = x) (a : Path x x) :
    FundamentalGroup.Concat.map f h (.mk a) = .mk ((a.map f.continuous).cast h.symm h.symm) :=
  MulOpposite.unop_injective (FundamentalGroup.mapOfEq_apply f h _)

/-- Every element of the fundamental group is the class of a loop. -/
theorem mk_surjective : Function.Surjective (FundamentalGroup.Concat.mk (x := x)) := fun y => by
  obtain ⟨a, ha⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath y.unop)
  exact ⟨a, by rw [FundamentalGroup.Concat.mk, ha]; rfl⟩

/-- The automorphism of the fundamental group at `x` induced by a homeomorphism `f` that fixes `x`:
the class of a loop `a` goes to the class of `f ∘ a`. -/
def loopAut (f : S ≃ₜ S) (h : f x = x) : MulAut (FundamentalGroup.Concat S x) where
  __ := FundamentalGroup.Concat.map (f : C(S, S)) h
  invFun := FundamentalGroup.Concat.map (f.symm : C(S, S)) (f.symm_apply_eq.2 h.symm)
  left_inv y := by
    obtain ⟨a, rfl⟩ := mk_surjective y
    refine (congrArg _ (map_mk _ h a)).trans ((map_mk _ _ _).trans (congrArg _ ?_))
    ext t
    exact f.symm_apply_apply (a t)
  right_inv y := by
    obtain ⟨a, rfl⟩ := mk_surjective y
    refine (congrArg _ (map_mk _ _ a)).trans ((map_mk _ h _).trans (congrArg _ ?_))
    ext t
    exact f.apply_symm_apply (a t)

/-- The value of the automorphism at the class of a loop. -/
theorem loopAut_mk (f : S ≃ₜ S) (h : f x = x) (a : Path x x) :
    loopAut f h (.mk a) = .mk ((a.map f.continuous).cast h.symm h.symm) :=
  map_mk (f : C(S, S)) h a

/-- A composite acts as the composite of the automorphisms. -/
theorem loopAut_mul (f g : S ≃ₜ S) (hf : f x = x) (hg : g x = x) (h : (f * g) x = x) :
    loopAut (f * g) h = loopAut f hf * loopAut g hg := MulEquiv.ext fun y => by
  obtain ⟨a, rfl⟩ := mk_surjective y
  exact (loopAut_mk _ _ a).trans
    ((congrArg (loopAut f hf) (loopAut_mk g hg a)).trans (loopAut_mk f hf _)).symm

/-- A homeomorphism that a homotopy fixing `x` joins to the identity acts trivially. -/
theorem loopAut_eq_one (f : S ≃ₜ S) (h : f x = x) (F : C(unitInterval × S, S))
    (h0 : ∀ y, F (0, y) = f y) (h1 : ∀ y, F (1, y) = y) (hx : ∀ t, F (t, x) = x) :
    loopAut f h = 1 := MulEquiv.ext fun y => by
  obtain ⟨a, rfl⟩ := mk_surjective y
  refine (loopAut_mk f h a).trans (congrArg (fun q => MulOpposite.op (FundamentalGroup.fromPath q))
    (Path.Homotopic.Quotient.eq.2 ⟨?_⟩))
  exact
    { toFun := fun p => F (p.1, a p.2)
      map_zero_left := fun s => h0 (a s)
      map_one_left := fun s => h1 (a s)
      prop' := by
        rintro t s (rfl | rfl)
        · simp [hx]
        · simp [hx] }

end Loops

section Action

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S]

/-- A homeomorphism that keeps the marked point `x` fixes it. -/
theorem apply_eq_self {o : Manifold.Orientation I S} {x : S} {f : S ≃ₜ S}
    (hf : f ∈ Surface.homeoGroup o {x}) : f x = x := by
  have h : f '' {x} = {x} := hf.2.2
  simpa using h

variable (o : Manifold.Orientation I S) (x : S)

/-- The **action of pointed mapping classes on the fundamental group**: the class of an
orientation-preserving homeomorphism `f` that fixes the base point `x` acts on `π₁(S, x)` as the
automorphism that takes the class of a loop `a` to the class of `f ∘ a`.

See more: pickrell-xia-ergodicity-mapping-class p.1
See more: alekseev-schomerus-representation-theory-chern p.16
Convention: mapping classes act from the left, `f ∘ g` by `g` first; loops multiply in the order in which they are run through; stated in any dimension, with the boundary fixed pointwise. -/
def fundamentalGroupAction : Surface.HomeoMod o {x} →* MulAut (FundamentalGroup.Concat S x) :=
  QuotientGroup.lift _
    (MonoidHom.mk' (fun f => loopAut (f : S ≃ₜ S) (apply_eq_self f.2)) fun _ _ =>
      loopAut_mul _ _ _ _ _)
    fun f hf => by
      obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 (Homeomorph.mem_isotopicToOne.1 hf)
      refine loopAut_eq_one _ _ F h0 h1 fun t => ?_
      obtain ⟨k, hk, hkF⟩ := hF t
      exact (hkF x).symm.trans (apply_eq_self hk)

end Action

section Null

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] {π : Type*} [Group π]

/-- The set `A` of representations of `π` in the Lie group `G` is **null for the Lebesgue class** of
the nonsingular representations: in every smooth local parametrisation of `Hom(π, G)` by nonsingular
representations, the parameters of the members of `A` have Lebesgue measure zero.

See more: pickrell-xia-ergodicity-mapping-class p.1
Convention: a measure class is given by its null sets; singular representations form a null set, and the dimension may vary from one nonsingular representation to another, in dimension zero with the measure that counts. -/
def IsLebesgueNull (A : Set (π →* G)) : Prop :=
  ∀ (n : ℕ) (V : Opens (EuclideanSpace ℝ (Fin n))) (ψ : V → (π →* G)),
    Goldman.IsLocalParametrization I ψ → (∀ y, Goldman.IsSmoothPoint I (ψ y)) →
      volume (Subtype.val '' (ψ ⁻¹' A)) = 0

end Null

end FurtherTheorems.PickrellXia
