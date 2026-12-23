import Canon.AlgebraicGeometry.Adic.AdicSpace.Affinoid

/-!
# Perfectoid spaces over a finite field

For a finite field `F` of characteristic `p`, a perfectoid Tate `F`-algebra is a perfect
topological `F`-algebra with a topologically nilpotent unit `ϖ` that makes it a Banach algebra
over `F((ϖ))`, and a perfectoid space over `F` is an adic space over `F` covered by opens
isomorphic to adic spectra `Spa(R, R⁺)` of perfectoid Tate `F`-algebras `R`.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace Topology

universe u

/-- A perfectoid Tate `F`-algebra, for a finite field `F` of characteristic `p`: a topological
`F`-algebra `R` that is perfect (the Frobenius `x ↦ x ^ p` is bijective on `R`) and is a complete
Hausdorff Tate ring (a Huber ring with a topologically nilpotent unit).
See more: fargues-scholze-geometrization p.12
Convention: the requirement that `R` be a Banach `F((ϖ))`-algebra via some
topologically nilpotent unit `ϖ` of `R` is stated in the equivalent form that `R` is a complete
Hausdorff Tate ring. -/
structure IsPerfectoidTateAlgebra (F : Type*) [Field F] [Finite F] (R : Type*) [CommRing R]
    [TopologicalSpace R] [Algebra F R] : Prop where
  /-- `R` is a Tate ring: a Huber ring with a topologically nilpotent unit. -/
  isTateRing : IsTateRing R
  /-- `R` is Hausdorff. -/
  t2Space : T2Space R
  /-- `R` is complete: every Cauchy filter of the additive group `R` converges. -/
  exists_le_nhds_of_cauchy (G : Filter R) : G.NeBot →
    (∀ V ∈ 𝓝 (0 : R), ∃ S ∈ G, ∀ x ∈ S, ∀ y ∈ S, x - y ∈ V) → ∃ a, G ≤ 𝓝 a
  /-- `R` is perfect: the Frobenius `x ↦ x ^ p` is bijective. -/
  bijective_frobenius : Function.Bijective fun x : R => x ^ ringChar F

namespace AlgebraicGeometry

/-- A perfectoid space over a finite field `F`: an adic space `S` over `F` in which every point
has an open neighbourhood `U` isomorphic, as an adic space over `F`, to the affinoid adic space
`Spa(R, R⁺)` of a perfectoid Tate `F`-algebra `R` and a subring `R⁺ ⊆ R` that is open,
integrally closed and contained in the power-bounded elements `R°`.
See more: fargues-scholze-geometrization p.12
Convention: "over `F`" is a ring map `F → 𝒪_S(S)`, which the charts respect; the pairs `(R, R⁺)`
are taken sheafy, as `Spa.valuedSpace` asks (automatic for perfectoid `R`, by a theorem of
Scholze not proved here). -/
structure PerfectoidSpaceOver (F : Type*) [Field F] [Finite F] where
  /-- The underlying space with its sheaf of topological rings and the valuations on its
  stalks. -/
  toValuedRingedSpace : ValuedRingedSpace.{u}
  /-- The structure of a space over `F`: the ring map `F → 𝒪_S(S)`. -/
  structureMap : F →+* toValuedRingedSpace.presheaf.obj (op ⊤)
  /-- Every point has an open neighbourhood `U ≅ Spa(R, R⁺)` with `R` a perfectoid Tate
  `F`-algebra, the isomorphism carrying the image of `F` in `R` to the restriction of the image
  of `F` in `𝒪_S(S)`. -/
  exists_chart : ∀ x : toValuedRingedSpace.carrier,
    ∃ U : Opens toValuedRingedSpace.carrier, x ∈ U ∧
      ∃ (R : Type u) (_ : CommRing R) (_ : TopologicalSpace R) (_ : Algebra F R)
        (P : HuberPair R) (hP : P.IsSheafy)
        (e : toValuedRingedSpace.restrict U ≅ Spa.valuedSpace P hP),
        IsPerfectoidTateAlgebra F R ∧ ∀ a : F,
          e.hom.hom.c.app (op ⊤) (Spa.toStructureSections P _ (algebraMap F R a)) =
            (toValuedRingedSpace.ofRestrict U).hom.c.app (op ⊤) (structureMap a)

end AlgebraicGeometry
