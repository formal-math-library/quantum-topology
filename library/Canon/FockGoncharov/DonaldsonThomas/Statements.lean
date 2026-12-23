import Canon.Cluster.DonaldsonThomas
import Canon.Cluster.MTriangulationQuiver
import Canon.Cluster.TropicalARun
import Canon.Cluster.UpperAlgebras
import Canon.Cluster.XMutationRun
import Canon.FockGoncharov.HigherTeichmuller.FramingActions
import Canon.FockGoncharov.HigherTeichmuller.InnerCoordinates
import Canon.GarsideBaxter.BirationalAgreement
import Canon.GarsideBaxter.DecoratedSurface
import Canon.GarsideBaxter.FrozenUpperAlgebras
import Canon.GarsideBaxter.GroupImage
import Canon.GarsideBaxter.SeedQuiver
import Canon.GarsideBaxter.ThetaFunctions
import Canon.Surface.IdealTriangulation
import Canon.Surface.IdealTriangulation.FaceMapFamily
import Canon.TopManifold.OrientationPreserving
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# The cluster Donaldson–Thomas transformation of framed `PGL_m` local systems

The theorem of Goncharov and Shen that the moduli space of framed `PGL_m` local systems on an
admissible decorated surface has a cluster Donaldson–Thomas transformation, in the seeds of the
`m`-triangulations of its ideal triangulations, its geometric form, and the bases of theta
functions that it gives.
-/

open scoped MatrixGroups

namespace FockGoncharov

universe u

/-- **Goncharov–Shen.** Let `m ≥ 2`, and let `S` be a decorated surface of genus `g` with `b`
boundary circles and the marked points `M`, as `GarsideBaxter.IsDecoratedSurface` has it, which is
admissible, as `GarsideBaxter.IsAdmissibleDecoratedSurface` has it. Then it has ideal
triangulations with the vertices `M` and without self-folded triangles, and for each of them the
cluster Poisson variety of the quiver of its `m`-triangulation, whose vertices are the inner ones, has a cluster Donaldson–Thomas
transformation, which is unique: any two give the same rational map of the coordinates.  The
condition does not depend on the seed: carried along any mutations `js` to another seed, the
transformation satisfies it there exactly when it does in the first.

Catalogue: qt-thm-w-goncharovshen-the-cluster-dt-transformation-of-f
Convention: the seeds are those of the triangulations without self-folded triangles, for which amalgamation gives the seed; every admissible surface has one; the orientation is that of the triangulation, and reversing it inverts the transformation.
First proved or stated (we believe): Goncharov–Shen (2016), Donaldson–Thomas transformations of moduli spaces of G-local systems [existence]; Muller (2015), The existence of a maximal green sequence is not invariant under quiver mutation [independence of the seed]; Keller (2011), On cluster theory and quantum dilogarithm identities [uniqueness, following an idea of Nagao]. -/
theorem hasClusterDTTransformation_mTriangulation {K : Type*} [TopologicalSpace K] {g b : ℕ}
    {M : Finset K} (hS : GarsideBaxter.IsDecoratedSurface K g b M)
    (hK : GarsideBaxter.IsAdmissibleDecoratedSurface K g b M) {m : ℕ} (hm : 2 ≤ m) :
    (∃ (F E : Type) (T : Surface.IdealTriangulation ↥((M : Set K)ᶜ) F E),
      ∀ f, Function.Injective (T.side f)) ∧
    ∀ (F E : Type) [Fintype F] (T : Surface.IdealTriangulation ↥((M : Set K)ᶜ) F E),
      (∀ f, Function.Injective (T.side f)) →
      Cluster.HasClusterDTTransformation (Cluster.mTriangulationExchange T m) ∧
      (∀ (js : List (Cluster.InnerVertex T.side m)) ks π,
        Cluster.IsClusterDTSequence (Cluster.mTriangulationExchange T m) ks π ↔
        Cluster.IsClusterDTSequence
          (js.foldl (Cluster.matrixMutation id) (Cluster.mTriangulationExchange T m))
          (js.reverse ++ ks ++ js.map π) π) ∧
      ∀ ks π ks' π', Cluster.IsClusterDTSequence (Cluster.mTriangulationExchange T m) ks π →
        Cluster.IsClusterDTSequence (Cluster.mTriangulationExchange T m) ks' π' → ∀ i,
          let X := fun j => algebraMap (MvPolynomial (Cluster.InnerVertex T.side m) ℚ)
            (FractionRing (MvPolynomial (Cluster.InnerVertex T.side m) ℚ)) (MvPolynomial.X j)
          Cluster.xMutationRun (Cluster.mTriangulationExchange T m) ks X (π i) =
            Cluster.xMutationRun (Cluster.mTriangulationExchange T m) ks' X (π' i) := sorry

/-- **The geometric form of the Donaldson–Thomas transformation.** Let `m ≥ 2`, and let `S` be an
admissible decorated surface with the marked points `P`.  In the seed of the `m`-triangulation of
each ideal triangulation `T` without self-folded triangles there is a cluster Donaldson–Thomas
transformation, and every one equals `* ∘ W₀ ∘ R` as a birational map of the moduli space of
framed `PGL_m` local systems, read in the coordinates of that seed: the image of a system is
found by rotating the special points clockwise by one, then applying the longest element at every
puncture, then dualising.

So the transformation is unique.

Catalogue: qt-thm-w-geometric-form-of-the-donaldsonthomas-transforma
Convention: clockwise is against the orientation of the faces of T; the transformation is mutations followed by a relabelling π, the new coordinate named i being that of the vertex π i; uniqueness is as rational maps.
First proved or stated (we believe): Goncharov–Shen (2016), Donaldson–Thomas transformations of moduli spaces of G-local systems. -/
theorem clusterDT_eq_dual_weyl_rotation {M : Type*} [TopologicalSpace M] {g b : ℕ} {P : Finset M}
    (hM : GarsideBaxter.IsAdmissibleDecoratedSurface M g b P) {m : ℕ} (hm : 2 ≤ m) :
    (∃ (F E : Type) (T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E),
      ∀ f, Function.Injective (T.side f)) ∧
    ∀ (F E : Type) [Fintype F] (T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E),
      (∀ f, Function.Injective (T.side f)) →
      Cluster.HasClusterDTTransformation (Cluster.mTriangulationExchange T m) ∧
      ∀ ks π, Cluster.IsClusterDTSequence (Cluster.mTriangulationExchange T m) ks π →
        GarsideBaxter.IsBirationallyEqual (Obj := fun K _ => FramedLocalSystem K m P)
          (fun _ _ L L' => L.IsIsomorphic L') (fun _ _ L x => HasInnerCoordinates T L x)
          (fun _ _ L L' => ∃ L₁ L₂, IsRotationImage T L L₁ ∧
            IsWeylImage (fun _ => Fin.revPerm) L₁ L₂ ∧ IsDualSystem L₂ L')
          fun _ _ x i =>
            Cluster.xMutationRun (Cluster.mTriangulationExchange T m) ks x (π i) :=
  sorry

/-- **Goncharov–Shen: theta bases.** Let `m ≥ 2`, let `S` be an admissible decorated surface with
the marked points `P`, oriented by `o`, and take the seed of the `m`-triangulation of one of its
ideal triangulations without self-folded triangles: all vertices but the marked points, those on
boundary intervals frozen.  It gives the cluster `A`-variety and the cluster Poisson variety of
the pair, as the seeds of all these triangulations form one mutation class: if `T'` is a second
one oriented as the first, their faces preserving one orientation of a model triangle, its seed is
reached by mutations and a bijection of the vertices that keeps the places on the boundary
intervals, and its coordinates of framed local systems are the first ones carried along them.
The seed has a cluster Donaldson–Thomas transformation, and in every seed reached
by mutations at the inner vertices, with any naming that keeps them inner, every theta function is
a Laurent polynomial.

(i) The theta functions `I(l, ·)`, indexed by all integral tropical points `l` of the cluster
`A`-variety, each given by its coordinates in the seed, form a basis of the algebra of regular
functions on the cluster Poisson variety, and it is canonical: it is the same in every seed, `l`
being followed by the tropical exchange relations.  The pairing is invariant: for an element of
`Γ_S × W ^ n × Out(PGL_m)`, that is a homeomorphism preserving `o` and `P`, a permutation at each
puncture and whether to dualise, there are a map `f` of the coordinates and a bijection `τ` of
the tropical points with `I(l, f x) = I(τ l, x)` for every `l`, outside the zeros of a non-zero
rational polynomial.  The inner coordinates of `f x` depend on those of `x` alone and give the
birational map by which the element acts on framed local systems.  The element is moreover a
cluster transformation, `f` its map and `τ` the inverse of its tropical action; on the boundary
its renaming `π` is the geometric one, which takes the vertex `a` steps along a boundary interval,
counterclockwise in its face, to the one `a` steps along the preimage of the interval under the
homeomorphism, or `m - a` steps when dualising.  Only on the sphere with three punctures, for
`m = 2`, is this last clause confined to the permutations that are all `1` or all the
transposition, as the others are not cluster transformations there.

(ii) The theta functions form a basis of the upper cluster algebra with principal coefficients.
It is the same in every seed, up to relabelling, and the automorphism of `A_prin` of the cluster
transformation by which an element of the group acts permutes it.

In addition, the theta function of `l` involves the inner coordinates alone exactly when the
boundary coordinates of `l` are `0`, and these form a basis of the regular functions on the cluster
Poisson variety of the inner vertices alone.

Catalogue: qt-thm-w-goncharovshen-theta-bases-for-functions-on-a-sl
Convention: O_cl(X_{PGL_m,S}) is that of the cluster Poisson variety of the whole seed (GS p.4, footnote); the moduli space has inner coordinates only (pp.23, 94), hence the addition; on S_{0,3}, m = 2, only constant w is cluster (p.3 footnote), so (ii) has those; frozen–frozen entries are ignored.
First proved or stated (we believe): Gross–Hacking–Keel–Kontsevich (2014), Canonical bases for cluster algebras; Goncharov–Shen (2016), Donaldson–Thomas transformations of moduli spaces of G-local systems. -/
theorem thetaBasis_regularFunctions {M : Type u} [TopologicalSpace M] {g b : ℕ} {P : Finset M}
    (o : TopManifold.Orientation 2 M) {m : ℕ}
    (hM : GarsideBaxter.IsAdmissibleDecoratedSurface M g b P) (hm : 2 ≤ m) :
    let S := ↥((P : Set M)ᶜ)
    (∃ (F E : Type) (T : Surface.IdealTriangulation S F E),
      ∀ f, Function.Injective (T.side f)) ∧
    ∀ (F E : Type) [Fintype F] (T : Surface.IdealTriangulation S F E),
      (∀ f, Function.Injective (T.side f)) →
      let J := GarsideBaxter.SeedVertex T.side m
      let I := Cluster.InnerVertex T.side m
      let εJ : Matrix J J ℤ := GarsideBaxter.seedExchange T m
      let ex : Finset J := GarsideBaxter.innerSeedVertices T.side m
      let OnInner : (J → ℤ) → Prop := fun l => ∀ j, j ∉ ex → l j = 0
      let inner : I → J := GarsideBaxter.SeedVertex.ofInner
      let OnEdge : ∀ {F E : Type} (T : Surface.IdealTriangulation S F E),
          GarsideBaxter.SeedVertex T.side m → Set M → ℕ → Prop := fun {F E} T j e a =>
        ∃ (f : F) (k : Fin 3) (p : Cluster.TriangleVertex m),
          T.IsBoundaryEdge (T.side f k) ∧ GarsideBaxter.SeedVertex.ofFace f p = j ∧
          ![p.x, p.z, p.y] (k + 2) = 0 ∧ ![p.x, p.z, p.y] (k + 1) = a ∧
          Subtype.val '' T.edgeSet (T.side f k) = e
      let vs : List ex → List J := List.map Subtype.val
      let Keeps : Equiv.Perm J → Prop := fun π => ∀ j, π j ∈ ex ↔ j ∈ ex
      let var : ∀ V : Type, V → FractionRing (MvPolynomial V ℚ) := fun V i =>
        algebraMap (MvPolynomial V ℚ) _ (MvPolynomial.X i)
      let seed : List ex → Equiv.Perm J → Matrix J J ℤ := fun ks π =>
        ((vs ks).foldl (Cluster.matrixMutation id) εJ).submatrix π π
      let runX : List ex → Equiv.Perm J → J → FractionRing (MvPolynomial J ℚ) := fun ks π =>
        Cluster.xMutationRun εJ (vs ks) (var J) ∘ π
      let runA : List ex → Equiv.Perm J → J ⊕ J → FractionRing (MvPolynomial (J ⊕ J) ℚ) :=
        fun ks π => Cluster.principalARun εJ (vs ks) (var (J ⊕ J)) ∘ Sum.map π π
      let eval : ∀ {V : Type} [Fintype V] {K : Type} [Field K],
          (V → K) → ((V → ℤ) →₀ ℚ) → K := fun x θ =>
        θ.sum fun a c => c * ∏ j, x j ^ a j
      Cluster.HasClusterDTTransformation (Cluster.mTriangulationExchange T m) ∧
      (∀ (F' E' : Type) [Fintype F'] (T' : Surface.IdealTriangulation S F' E')
          (D : Type u) [TopologicalSpace D] (Δ : Surface.IdealTriangulation D Unit (Fin 3))
          (o₀ : TopManifold.Orientation 2 D) (χ : F ⊕ F' → D → S),
        (∀ f, Function.Injective (T'.side f)) ∧
          T.IsFaceMapFamily Δ (χ ∘ Sum.inl) ∧ T'.IsFaceMapFamily Δ (χ ∘ Sum.inr) ∧
          (∀ f, o₀.PreservesOn o (Subtype.val ∘ χ f) Set.univ) →
          let J' := GarsideBaxter.SeedVertex T'.side m
          ∃ (ks : List ex) (π : J' ≃ J),
            let ex' := GarsideBaxter.innerSeedVertices T'.side m
            (∀ j : J', π j ∈ ex ↔ j ∈ ex') ∧
            (∀ (j : J') e a, OnEdge T' j e a → OnEdge T (π j) e a) ∧
            (∀ i j : J', i ∈ ex' ∨ j ∈ ex' →
              (vs ks).foldl (Cluster.matrixMutation id) εJ (π i) (π j) =
                GarsideBaxter.seedExchange T' m i j) ∧
            ∃ q : MvPolynomial I ℚ, q ≠ 0 ∧ ∀ (K : Type) [Field K] [CharZero K] (x : I → K),
              MvPolynomial.aeval x q ≠ 0 → ∀ L : FramedLocalSystem K m P,
                HasInnerCoordinates T L x → HasInnerCoordinates T' L
                  (Cluster.xMutationRun εJ (vs ks) (Function.extend inner x 1) ∘ π ∘
                    GarsideBaxter.SeedVertex.ofInner)) ∧
      ∃ (basisX : Module.Basis (J → ℤ) ℚ ↥(GarsideBaxter.frozenXUpperAlgebra εJ ex ℚ))
        (basisA : Module.Basis (J ⊕ J → ℤ) ℚ ↥(GarsideBaxter.frozenAPrinUpperAlgebra εJ ex ℚ))
        (basisI : Module.Basis (I → ℤ) ℚ
          ↥(Cluster.xUpperAlgebra (Cluster.mTriangulationExchange T m) ℚ)),
        (∀ p θ, GarsideBaxter.IsThetaFunction εJ ex p θ →
          (basisA p : FractionRing (MvPolynomial (J ⊕ J) ℚ)) = eval (var (J ⊕ J)) θ) ∧
        (∀ ks π, Keeps π →
          (∀ l, ∃ θ, GarsideBaxter.IsXThetaFunction (seed ks π) ex l θ) ∧
          (∀ l l₀ θ, GarsideBaxter.IsXThetaFunction (seed ks π) ex l θ →
            (∀ j, Cluster.tropicalARun εJ (vs ks) l₀ (π j) = l j) →
            (basisX l₀ : FractionRing (MvPolynomial J ℚ)) = eval (runX ks π) θ) ∧
          (∀ p, ∃ θ, GarsideBaxter.IsThetaFunction (seed ks π) ex p θ) ∧
          ∃ σ : Equiv.Perm (J ⊕ J → ℤ),
            ∀ p θ, GarsideBaxter.IsThetaFunction (seed ks π) ex p θ →
              (basisA (σ p) : FractionRing (MvPolynomial (J ⊕ J) ℚ)) = eval (runA ks π) θ) ∧
        (∀ l θ, GarsideBaxter.IsXThetaFunction εJ ex l θ →
          ((∀ a ∈ θ.support, OnInner a) ↔ OnInner l) ∧ (OnInner l →
            (basisI (l ∘ inner) : FractionRing (MvPolynomial I ℚ)) =
              eval (var I) (θ.mapDomain (· ∘ inner)))) ∧
        ∀ (h : M ≃ₜ M) (hh : ∀ p, h p ∈ P ↔ p ∈ P), o.PreservesOn o h Set.univ →
          ∀ (w : P → Equiv.Perm (Fin m)) (dual : Bool),
          ∃ (f : ∀ (K : Type) [Field K], (J → K) → J → K) (τ : Equiv.Perm (J → ℤ)),
            (∀ (K : Type) [Field K] (x y : J → K),
              Set.EqOn x y ex → Set.EqOn (f K x) (f K y) ex) ∧
            GarsideBaxter.IsBirationallyEqual (Obj := fun K _ => FramedLocalSystem K m P)
              (fun _ _ => FramedLocalSystem.IsIsomorphic) (fun _ _ => HasInnerCoordinates T)
              (fun _ _ => GarsideBaxter.IsGroupImage h hh w dual)
              (fun K _ (x : I → K) => f K (Function.extend inner x 1) ∘ inner) ∧
            (∀ l, OnInner (τ l) ↔ OnInner l) ∧
            (∃ q : MvPolynomial J ℚ, q ≠ 0 ∧ ∀ (K : Type) [Field K] [CharZero K] (x : J → K),
              MvPolynomial.aeval x q ≠ 0 → ∀ l θ θ',
                GarsideBaxter.IsXThetaFunction εJ ex l θ →
                GarsideBaxter.IsXThetaFunction εJ ex (τ l) θ' →
                  eval (f K x) θ = eval x θ') ∧
            ((g = 0 ∧ b = 0 ∧ P.card = 3 ∧ m = 2 →
                w = 1 ∨ w = fun _ => Fin.revPerm) →
              ∃ ks π, Keeps π ∧
                (∀ (j : J) e a, OnEdge T j e a →
                  OnEdge T (π j) (h ⁻¹' e) (bif dual then m - a else a)) ∧
                (∀ i j, i ∈ ex ∨ j ∈ ex → seed ks π i j = εJ i j) ∧
                (∀ l j, Cluster.tropicalARun εJ (vs ks) (τ l) (π j) = l j) ∧
                (∀ (K : Type) [Field K] x, f K x = Cluster.xMutationRun εJ (vs ks) x ∘ π) ∧
                (∀ l θ, GarsideBaxter.IsXThetaFunction εJ ex l θ →
                  (basisX (τ l) : FractionRing (MvPolynomial J ℚ)) = eval (runX ks π) θ) ∧
                ∃ σ : Equiv.Perm (J ⊕ J → ℤ), ∀ p θ, GarsideBaxter.IsThetaFunction εJ ex p θ →
                  (basisA (σ p) : FractionRing (MvPolynomial (J ⊕ J) ℚ)) =
                    eval (runA ks π) θ) :=
  sorry

end FockGoncharov
