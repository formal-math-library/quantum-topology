import Canon.AlgebraicGeometry.Group.Torsor.Connection.Degree.Sanity
import Canon.AlgebraicGeometry.Stack.BunG.Higgs.DegreeStratum

/-!
# Tests for the degree strata

The strata are disjoint and stable under base change. Over a connected base, each pair on a curve
lies in one stratum; it is the stratum of degree zero if the bundle has a section.
-/

namespace AlgebraicGeometry.StackYCStratum

universe u

open CategoryTheory Limits

attribute [local instance] ComplementaryLemmas.ConstantGroup.grpObjSpec Over.grpObjMkPullbackSnd

variable {X : Scheme.{u}} {k H : Type u} [Field k] {q : X ⟶ Spec (CommRingCat.of k)} [CommRing H]
  [HopfAlgebra k H] {𝒱 : Over X}
  [ModObj (Over.mk (pullback.snd (Spec (CommRingCat.of H) ↘ Spec (CommRingCat.of k)) q)) 𝒱]
  {gen : Set 𝒱.left} {u v : Additive (GroupLike k H) →+ ℤ}

/-- The strata are disjoint: a pair over a base that is not empty lies in one of them at most.
Catalogue: rt-def-stack-y-c-degree-strata-y-c-u. -/
theorem eq_of_obj_eq (a : StackYCStratum q 𝒱 gen u) (b : StackYCStratum q 𝒱 gen v)
    (h : a.obj = b.obj) (t : a.obj.obj.toBun.base.left) : u = v :=
  Bun.HasDegree.unique t a.property (h ▸ b.property)

/-- A pair that maps to a pair in a stratum, such as a base change of it, lies in the stratum.
Catalogue: rt-def-stack-y-c-degree-strata-y-c-u. -/
theorem exists_obj_eq_of_hom {a : StackYC q _ 𝒱 gen} (b : StackYCStratum q 𝒱 gen u)
    (f : a ⟶ b.obj) : ∃ c : StackYCStratum q 𝒱 gen u, c.obj = a :=
  ⟨⟨a, Bun.HasDegree.of_hom f.hom.1 b.property⟩, rfl⟩

/-- A pair on a curve whose bundle has a section lies in the stratum of degree `0`.
Catalogue: rt-def-stack-y-c-degree-strata-y-c-u. -/
theorem exists_obj_eq_of_section [IsAlgClosed k] [IsSmoothProjectiveCurve q]
    [Algebra.FiniteType k H] (a : StackYC q _ 𝒱 gen)
    {s : (Over.pullback q).obj a.obj.toBun.base ⟶ a.obj.toBun.torsor.tot}
    (hs : s ≫ a.obj.toBun.torsor.proj = 𝟙 _) :
    ∃ c : StackYCStratum (H := H) q 𝒱 gen 0, c.obj = a :=
  ⟨⟨a, Bun.hasDegree_zero_of_section hs⟩, rfl⟩

/-- Over a connected base, each pair on a curve lies in exactly one stratum.
Catalogue: rt-def-stack-y-c-degree-strata-y-c-u. -/
theorem existsUnique_exists_obj_eq [IsAlgClosed k] [IsSmoothProjectiveCurve q]
    (a : StackYC q _ 𝒱 gen) [ConnectedSpace a.obj.toBun.base.left] :
    ∃! u, ∃ c : StackYCStratum (H := H) q 𝒱 gen u, c.obj = a := by
  obtain ⟨u, hu, huniq⟩ := Bun.existsUnique_hasDegree (H := H) a.obj.toBun
  exact ⟨u, ⟨⟨a, hu⟩, rfl⟩, fun v ⟨c, hc⟩ => huniq v (hc ▸ c.property)⟩

end AlgebraicGeometry.StackYCStratum
