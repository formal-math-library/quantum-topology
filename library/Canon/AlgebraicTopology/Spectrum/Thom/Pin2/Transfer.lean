import Canon.AlgebraicTopology.Spectrum.Thom.Pin2
import Canon.Lemmas.FurtherProofs.ReflectionComparison.CubeSuspension
import Canon.Topology.StableSpace
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Topology.Algebra.Star.Unitary


universe w v u t

open CategoryTheory Limits Pretriangulated

noncomputable section

namespace Unitary

variable {A : Type t} [NormedRing A] [NormedAlgebra ℝ A] [StarRing A] (G : Subgroup (unitary A))

def lieAlgebra : Submodule ℝ A where
  carrier := {X | ∃ γ : ℝ → G, γ 0 = 1 ∧ HasDerivAt (fun t => ((γ t : unitary A) : A)) X 0}
  add_mem' := by
    rintro X Y ⟨γ, h0, hγ⟩ ⟨δ, h1, hδ⟩
    exact ⟨γ * δ, by simp only [Pi.mul_apply, h0, h1, mul_one], by
      simpa only [Pi.mul_apply, Subgroup.coe_mul, Submonoid.coe_mul, h1, OneMemClass.coe_one,
        mul_one, h0, one_mul] using hγ.fun_mul hδ⟩
  zero_mem' := ⟨1, rfl, hasDerivAt_const _ _⟩
  smul_mem' := by
    rintro c X ⟨γ, h0, hγ⟩
    exact ⟨fun t => γ (c * t), by simp only [mul_zero, h0],
      HasDerivAt.scomp_of_eq 0 hγ (hasDerivAt_const_mul c) (by simp only [mul_zero])⟩

def adjointRep : Representation ℝ G (lieAlgebra G) where
  toFun g := (LinearMap.mulLeft ℝ ((g : unitary A) : A) ∘ₗ
      LinearMap.mulRight ℝ (star ((g : unitary A) : A))).restrict (by
    rintro X ⟨γ, h0, hγ⟩
    refine ⟨fun t => g * γ t * g⁻¹, by simp only [h0, mul_one, mul_inv_cancel], ?_⟩
    convert (hγ.const_mul ((g : unitary A) : A)).mul_const (star ((g : unitary A) : A)) using 1
    · funext t
      simp only [Subgroup.coe_mul, InvMemClass.coe_inv, ← Unitary.star_eq_inv, Submonoid.coe_mul,
        Unitary.coe_star]
    · simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulRight_apply,
        LinearMap.mulLeft_apply, mul_assoc])
  map_one' := by
    ext X
    simp only [OneMemClass.coe_one, LinearMap.mulLeft_one, star_one, LinearMap.mulRight_one,
      LinearMap.comp_id, LinearMap.coe_restrict_apply, LinearMap.id_coe, id_eq,
      Module.End.one_apply]
  map_mul' g h := by
    ext X
    simp only [Subgroup.coe_mul, Submonoid.coe_mul, LinearMap.mulLeft_mul, star_mul,
      LinearMap.mulRight_mul, LinearMap.coe_restrict_apply, LinearMap.coe_comp,
      Function.comp_apply, LinearMap.mulRight_apply, mul_assoc, LinearMap.mulLeft_apply,
      Module.End.mul_apply]

def adjointSpace : Action TopCat.{t} G where
  V := TopCat.of (lieAlgebra G)
  ρ :=
    { toFun g := TopCat.ofHom ⟨adjointRep G g, continuous_induced_rng.2
        (continuous_const.mul (continuous_subtype_val.mul continuous_const))⟩
      map_one' := TopCat.ext fun X => by
        change adjointRep G 1 X = X; simp only [map_one, Module.End.one_apply]
      map_mul' g h := TopCat.ext fun X => by
        change adjointRep G (g * h) X = adjointRep G g (adjointRep G h X)
        simp only [map_mul, Module.End.mul_apply] }

/-- The quotient space `P/G` of a space with a group acting by homeomorphisms: two points are
identified exactly when some element of the group carries one to the other. -/
abbrev orbitQuotient {Γ : Type t} [Group Γ] (P : Action TopCat.{t} Γ) : TopCat.{t} :=
  TopCat.of (Quot fun x y : P.V => ∃ g : Γ, (P.ρ g).hom x = y)

/-- The total space `P ×_G 𝔤 = (P × 𝔤)/G` of the bundle associated to `P` by the adjoint action,
the group acting on the two factors at once. -/
def adjointBundle (P : Action TopCat.{t} G) : TopCat.{t} :=
  orbitQuotient (MonoidalCategory.tensorObj P (adjointSpace G))

/-- The bundle map `[p, X] ↦ [p]` from `P ×_G 𝔤` to `P/G`. -/
def adjointBundleProj (P : Action TopCat.{t} G) : adjointBundle G P ⟶ orbitQuotient P :=
  TopCat.ofHom ⟨Quot.map (fun a : P.V × lieAlgebra G => a.1)
      fun a b ⟨g, h⟩ => ⟨g, by rw [← h]; rfl⟩,
    continuous_quot_lift _ (continuous_quot_mk.comp continuous_fst)⟩

/-- The scalar multiplication `c · [p, X] = [p, c X]` on the fibres of `P ×_G 𝔤`.
See more: standard textbooks -/
def adjointBundleSMul (P : Action TopCat.{t} G) (c : ℝ) : adjointBundle G P ⟶ adjointBundle G P :=
  TopCat.ofHom ⟨Quot.map (fun a : P.V × lieAlgebra G => (a.1, c • a.2))
      fun a b ⟨g, h⟩ => ⟨g, by rw [← h]; exact Prod.ext rfl ((adjointRep G g).map_smul c a.2)⟩,
    continuous_quot_lift _ (continuous_quot_mk.comp
      (continuous_fst.prodMk (continuous_snd.const_smul c :
        Continuous fun a : P.V × lieAlgebra G => c • a.2)))⟩

/-- The zero section `[p] ↦ [p, 0]` of `P ×_G 𝔤`.
See more: standard textbooks -/
def adjointBundleZero (P : Action TopCat.{t} G) : orbitQuotient P ⟶ adjointBundle G P :=
  TopCat.ofHom ⟨Quot.map (fun x => (x, (0 : lieAlgebra G))) fun x y ⟨g, h⟩ => ⟨g, by
      rw [← h]; exact Prod.ext rfl (map_zero (adjointRep G g))⟩,
    continuous_quot_lift _ (continuous_quot_mk.comp (continuous_id.prodMk continuous_const))⟩

/-- The sum of two vectors in one fibre of `P ×_G 𝔤`: once the second is rewritten over the same
point of `P`, `[p, X] + [p, Y] = [p, X + Y]`. The action on `P` is free, so the result is independent
of the representatives used.
See more: standard textbooks -/
def adjointBundleAdd (P : Action TopCat.{t} G)
    (_hP : ∀ (g : G) (x : P.V), (P.ρ g).hom x = x → g = 1) (p p' : adjointBundle G P)
    (h : adjointBundleProj G P p = adjointBundleProj G P p') : adjointBundle G P :=
  have e : ∃ g : G, (P.ρ g).hom (Quot.out p').1 = (Quot.out p).1 := by
    have hm (g k : G) (x : P.V) : (P.ρ (g * k)).hom x = (P.ρ g).hom ((P.ρ k).hom x) := by
      rw [map_mul]; rfl
    have h1 (x : P.V) : (P.ρ 1).hom x = x := by
      rw [map_one]; rfl
    have eqv : Equivalence fun x y : P.V => ∃ g : G, (P.ρ g).hom x = y :=
      ⟨fun x => ⟨1, h1 x⟩, fun ⟨g, hg⟩ => ⟨g⁻¹, by rw [← hg, ← hm, inv_mul_cancel, h1]⟩,
        fun ⟨g, hg⟩ ⟨k, hk⟩ => ⟨k * g, by rw [hm, hg, hk]⟩⟩
    rw [← Quot.out_eq p, ← Quot.out_eq p'] at h
    exact eqv.eqvGen_iff.1 (Quot.eqvGen_exact h.symm)
  Quot.mk _ ((Quot.out p).1, (show lieAlgebra G from (Quot.out p).2) +
    (show lieAlgebra G from ((adjointSpace G).ρ e.choose).hom (Quot.out p').2))

variable {G} {K : Subgroup (unitary A)} (hK : K ≤ G) (E : Action TopCat.{t} G)

def orbitRestrictionMap :
    orbitQuotient ((Action.res TopCat.{t} (Subgroup.inclusion hK)).obj E) ⟶
      orbitQuotient E :=
  TopCat.ofHom ⟨Quot.map id fun _ _ ⟨g, h⟩ => ⟨Subgroup.inclusion hK g, h⟩,
    continuous_quot_lift _ (continuous_quot_mk.comp continuous_id)⟩

end Unitary

namespace ComplementaryLemmas

open Unitary OnePoint
open scoped InnerProductSpace

/-- The suspension spectrum of a pointed space `X`: the formal suspension `(X, 0)`, with the stable
maps that pointed maps represent. -/
def suspensionSpectrum : PointedTopCat.{t} ⥤ Topology.FormalSuspension.{t} where
  obj X := ⟨X, 0⟩
  map {X Y} f := Topology.FormalSuspension.StableMap.of (E := ⟨X, 0⟩) (F := ⟨Y, 0⟩) 0 0 rfl f
  map_id _ := rfl
  map_comp {X Y Z} f g := (Topology.FormalSuspension.StableMap.comp_of_of (E := ⟨X, 0⟩)
    (F := ⟨Y, 0⟩) (G := ⟨Z, 0⟩) 0 0 0 rfl rfl f g).symm

/-- The stable map from `X` to `Y` that a pointed map `Σ^N X → Σ^N Y` represents. -/
def desuspend {X Y : PointedTopCat.{t}} {N : ℕ}
    (f : (PointedTopCat.iteratedSuspension N).obj X ⟶ (PointedTopCat.iteratedSuspension N).obj Y) :
    suspensionSpectrum.obj X ⟶ suspensionSpectrum.obj Y :=
  Topology.FormalSuspension.StableMap.of (E := ⟨X, 0⟩) (F := ⟨Y, 0⟩) N N rfl f

/-- The point of `Σ^N X` that is given by a point `x` of `X` and a vector `y` of `ℝ^N`; the line is
identified with the open interval from `0` to `1` by the sigmoid function. -/
def suspPoint {N : ℕ} {X : PointedTopCat.{t}} (x : X.right) (y : EuclideanSpace ℝ (Fin N)) :
    ((PointedTopCat.iteratedSuspension N).obj X).right :=
  FurtherProofs.ReflectionComparison.cubeSuspend X N (fun i => unitInterval.sigmoid (y i), x)

variable {A : Type t} [NormedRing A] [NormedAlgebra ℝ A] [StarRing A] (G : Subgroup (unitary A))

/-- The gluing for the Thom space of `P ×_G 𝔤`: the point `(x, X)` is glued to `(g x, Ad(g) X)`, and
the points at infinity of all fibres are glued to the base point. -/
inductive AdjointThomRel (P : Action TopCat.{t} G) :
    (P.V × OnePoint (lieAlgebra G)) ⊕ PUnit.{t + 1} →
      (P.V × OnePoint (lieAlgebra G)) ⊕ PUnit.{t + 1} → Prop
  | act (g : G) (x : P.V) (X : lieAlgebra G) : AdjointThomRel P (.inl (x, (X : OnePoint _)))
      (.inl ((P.ρ g).hom x, (adjointRep G g X : OnePoint _)))
  | infty (x : P.V) : AdjointThomRel P (.inl (x, ∞)) (.inr ⟨⟩)

/-- The Thom space of the bundle `P ×_G 𝔤` over `P/G` (`Unitary.adjointBundle`): the fibres are
compactified by one point each, and the new points are identified with the base point. -/
def adjointThom (P : Action TopCat.{t} G) : PointedTopCat.{t} :=
  PointedTopCat.of (Quot (AdjointThomRel G P)) (Quot.mk _ (.inr ⟨⟩))

/-- The point `[x, X]` of the Thom space of `P ×_G 𝔤`. -/
def adjointThomMk {P : Action TopCat.{t} G} (x : P.V) (X : lieAlgebra G) :
    (adjointThom G P).right :=
  Quot.mk _ (.inl (x, (X : OnePoint _)))

/-- The map of Thom spaces `[x, X] ↦ [f x, X]` of an equivariant map `f`. -/
def adjointThomMap {P Q : Action TopCat.{t} G} (f : P ⟶ Q) : adjointThom G P ⟶ adjointThom G Q :=
  Under.homMk (TopCat.ofHom ⟨Quot.map (Sum.map (Prod.map f.hom.hom id) id) (by
      rintro _ _ (⟨g, x, X⟩ | x)
      · have h : f.hom.hom ((P.ρ g).hom x) = (Q.ρ g).hom (f.hom.hom x) :=
          ConcreteCategory.congr_hom (f.comm g) x
        change AdjointThomRel G Q (.inl (f.hom.hom x, (X : OnePoint _)))
          (.inl (f.hom.hom ((P.ρ g).hom x), (adjointRep G g X : OnePoint _)))
        rw [h]
        exact .act g _ X
      · exact .infty _), continuous_quot_map _
        ((f.hom.hom.continuous.prodMap continuous_id).sumMap continuous_id)⟩) (by ext ⟨⟩; rfl)

variable {G} {K : Subgroup (unitary A)} (hK : K ≤ G)

/-- A Pontryagin–Thom collapse for the bundle `P/K → P/G` of a `G`-space `P`, after `N` suspensions:
a pointed map `Σ^N Th(P ×_G 𝔤) → Σ^N Th(P ×_K 𝔨)`.

The bundle is embedded in `P/G × ℝ^N` by a `K`-invariant map `emb` from `P` to `ℝ^N`. Its derivative
`a = deriv x` along the orbit of `x` is a linear map on `𝔤`, and the vectors `y ⊥ a(𝔤)` are the
normal vectors at the point `emb x`. The normal vectors form a tube of a fixed radius around the
image. The map sends the point of the tube over `[x, X]` with normal vector `y` to the point of
`Σ^N Th(P ×_K 𝔨)` over `[x, retract X]` with coordinates `a X + y`, where `retract` is a `K`-linear
retraction of `𝔤` onto `𝔨`; here `𝔤` with the normal vectors is identified with `𝔨 ⊕ ℝ^N`, since `a`
identifies the tangent space `𝔤/𝔨` of the fibre with its image. All other points go to the base
point. -/
structure AdjointCollapse (P : Action TopCat.{t} G) (N : ℕ) where
  /-- The map from `P` to `ℝ^N`. -/
  emb : C(P.V, EuclideanSpace ℝ (Fin N))
  /-- It is constant on the `K`-orbits. -/
  emb_smul : ∀ (k : K) (x : P.V), emb ((P.ρ (Subgroup.inclusion hK k)).hom x) = emb x
  /-- The derivative of the map along the orbit of a point. -/
  deriv : P.V → lieAlgebra G →ₗ[ℝ] EuclideanSpace ℝ (Fin N)
  /-- If `γ` is a curve in `G` through `1` with derivative `X` there, then `emb (γ t x)` has the
  derivative `deriv x X`. -/
  hasDerivAt : ∀ (x : P.V) (γ : ℝ → G) (X : lieAlgebra G), γ 0 = 1 →
    HasDerivAt (fun t => ((γ t : unitary A) : A)) X 0 →
      HasDerivAt (fun t => emb ((P.ρ (γ t)).hom x)) (deriv x X) 0
  /-- A linear map from `𝔤` to `𝔨`. -/
  retract : lieAlgebra G →ₗ[ℝ] lieAlgebra K
  /-- It is the identity on `𝔨`. -/
  retract_of_mem : ∀ (X : lieAlgebra G) (h : (X : A) ∈ lieAlgebra K), retract X = ⟨X, h⟩
  /-- It commutes with the adjoint action of `K`. -/
  retract_adjointRep : ∀ (k : K) (X : lieAlgebra G),
    retract (adjointRep G (Subgroup.inclusion hK k) X) = adjointRep K k (retract X)
  /-- The radius of the tube. -/
  radius : ℝ
  radius_pos : 0 < radius
  /-- The collapse map. -/
  map : (PointedTopCat.iteratedSuspension N).obj (adjointThom G P) ⟶
    (PointedTopCat.iteratedSuspension N).obj
      (adjointThom K ((Action.res TopCat.{t} (Subgroup.inclusion hK)).obj P))
  /-- The values on the tube. -/
  map_tube : ∀ (x : P.V) (X : lieAlgebra G) (y : EuclideanSpace ℝ (Fin N)),
    (∀ Y, ⟪deriv x Y, y⟫_ℝ = 0) →
      map.right.hom (suspPoint (adjointThomMk G x X)
        (OpenPartialHomeomorph.univBall (emb x) radius y)) =
          suspPoint (adjointThomMk K (P := (Action.res TopCat.{t} _).obj P) x (retract X))
            (deriv x X + y)
  /-- The points outside the tube go to the base point. -/
  map_outside : ∀ (x : P.V) (X : lieAlgebra G) (z : EuclideanSpace ℝ (Fin N)),
    (∀ (g : G) (y : EuclideanSpace ℝ (Fin N)), (∀ Y, ⟪deriv ((P.ρ g).hom x) Y, y⟫_ℝ = 0) →
      OpenPartialHomeomorph.univBall (emb ((P.ρ g).hom x)) radius y ≠ z) →
        map.right.hom (suspPoint (adjointThomMk G x X) z) = PointedTopCat.pt _

end ComplementaryLemmas

namespace Unitary

open ComplementaryLemmas

variable {A : Type t} [NormedRing A] [NormedAlgebra ℝ A] [StarRing A] {G K : Subgroup (unitary A)}
  (hK : K ≤ G) (E : Action TopCat.{t} G) {D : Type u} [Category.{v} D]

/-- A transfer map for a closed subgroup `K` of a compact group `G` and a free `G`-space `E`: a map
from the Thom spectrum of the adjoint bundle `E ×_G 𝔤` over `E/G` to the Thom spectrum of the
adjoint bundle `E ×_K 𝔨` over `E/K`. For contractible `E` this is the transfer from `Thom(BG, V_G)`
to `Thom(BK, V_K)`.

The Thom spectra are the suspension spectra of the Thom spaces, in a category `D` that receives the
stable maps of pointed spaces by a functor `Φ`. On each compact `G`-space `P` over `E` the transfer
is the stable map of a Pontryagin–Thom collapse of the bundle `P/K → P/G`. This fixes it on the
compact parts of `E` only: two transfers can differ by a map that vanishes on all of them. The
stable map of a collapse does not depend on the collapse; this is known, and proved here for the case
`K = G` only.
See more: hopkins-lin-shi-xu-10-8, p. 35, prose. -/
structure AdjointThomTransfer (Φ : Topology.FormalSuspension.{t} ⥤ D) where
  compact : CompactSpace G
  isClosed : IsClosed (K : Set (unitary A))
  continuous : Continuous fun q : G × E.V => (E.ρ q.1).hom q.2
  free : ∀ (g : G) (x : E.V), (E.ρ g).hom x = x → g = 1
  /-- The transfer map. -/
  tr : Φ.obj (suspensionSpectrum.obj (adjointThom G E)) ⟶
    Φ.obj (suspensionSpectrum.obj
      (adjointThom K ((Action.res TopCat.{t} (Subgroup.inclusion hK)).obj E)))
  /-- On compact spaces over `E` the transfer is a Pontryagin–Thom collapse. -/
  collapse : ∀ (P : Action TopCat.{t} G) (f : P ⟶ E), CompactSpace P.V → T2Space P.V →
    Continuous (fun q : G × P.V => (P.ρ q.1).hom q.2) → ∃ (N : ℕ) (c : AdjointCollapse hK P N),
      Φ.map (suspensionSpectrum.map (adjointThomMap G f)) ≫ tr =
        Φ.map (desuspend c.map ≫ suspensionSpectrum.map
          (adjointThomMap K ((Action.res TopCat.{t} (Subgroup.inclusion hK)).map f)))

end Unitary

namespace Quaternion

local notation "SU₂" => (⊤ : Subgroup (unitary ℍ[ℝ]))

def sp1UnitSphere (n : ℕ) : Action TopCat.{0} SU₂ where
  V := TopCat.of {x : Fin n → ℍ[ℝ] // ∑ i, ‖x i‖ ^ 2 = 1}
  ρ :=
    { toFun q := TopCat.ofHom ⟨fun x => ⟨fun i => (q : ℍ[ℝ]) * x.1 i, by
          simpa only [norm_mul, CStarRing.norm_coe_unitary, one_mul] using x.2⟩,
        Continuous.subtype_mk (continuous_pi fun i => (continuous_const.mul
          ((continuous_apply i).comp continuous_subtype_val) : Continuous fun y :
            {y : Fin n → ℍ[ℝ] // ∑ i, ‖y i‖ ^ 2 = 1} => (q : ℍ[ℝ]) * y.1 i)) _⟩
      map_one' := TopCat.ext fun x => Subtype.ext (funext fun i => one_mul (x.1 i))
      map_mul' q r := TopCat.ext fun x => Subtype.ext (funext fun i => mul_assoc _ _ (x.1 i)) }

def sp1UniversalSpace : Action TopCat.{0} SU₂ := colimit (Functor.ofSequence fun n =>
  (⟨TopCat.ofHom ⟨fun x => (⟨Fin.snoc x.1 0, by
      simpa only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] using x.2⟩ :
      {y : Fin (n + 1) → ℍ[ℝ] // ∑ i, ‖y i‖ ^ 2 = 1}),
    Continuous.subtype_mk (continuous_pi fun i => by
      induction i using Fin.lastCases with
      | last => simp only [Fin.snoc_last]; exact continuous_const
      | cast j =>
        simp only [Fin.snoc_castSucc]; exact (continuous_apply j).comp continuous_subtype_val)
      fun x => by
        simpa only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, norm_zero, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] using x.2⟩, fun q => by
    have key (y : Fin n → ℍ[ℝ]) (i : Fin (n + 1)) : (Fin.snoc (fun j => (q : ℍ[ℝ]) * y j) 0 :
        Fin (n + 1) → ℍ[ℝ]) i = (q : ℍ[ℝ]) * (Fin.snoc y 0 : Fin (n + 1) → ℍ[ℝ]) i := by
      induction i using Fin.lastCases <;> simp only [Fin.snoc_last, Fin.snoc_castSucc, mul_zero]
    ext x
    exact Subtype.ext (funext fun i => key x.1 i)⟩ : sp1UnitSphere n ⟶ sp1UnitSphere (n + 1)))

/-- `BSU(2) = ℍP^∞`, the quotient of the unit sphere of `ℍ^∞` by the unit quaternions.
See more: standard textbooks -/
def sp1ClassifyingSpace : TopCat.{0} := Unitary.orbitQuotient sp1UniversalSpace

/-- The rank three bundle `V = ESU(2) ×_{SU(2)} su(2)` over `BSU(2) = HP^∞`: its total space with
the projection to the base. The operations on its fibres are `Unitary.adjointBundleAdd`,
`Unitary.adjointBundleSMul` and `Unitary.adjointBundleZero`.
See more: standard textbooks -/
def hpAdjointBundle : Over sp1ClassifyingSpace :=
  Over.mk (Unitary.adjointBundleProj SU₂ sp1UniversalSpace)

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  (H : ℤ → D ⥤ AddCommGrpCat.{w}) (S : TopCat.{0} ⥤ D)

structure ThomHPCells (X : D) where
  skel : ℕ → D
  skelι : ∀ n, skel n ⟶ X
  skelMap : ∀ n, skel n ⟶ skel (n + 1)
  skelMap_ι : ∀ n, skelMap n ≫ skelι (n + 1) = skelι n
  bottom : skel 0 ≅ (S.obj (TopCat.of PUnit))⟦(3 : ℤ)⟧
  attach : ∀ n : ℕ, ∃ (g : skel (n + 1) ⟶ (S.obj (TopCat.of PUnit))⟦(4 * n + 7 : ℤ)⟧)
      (δ : (S.obj (TopCat.of PUnit))⟦(4 * n + 7 : ℤ)⟧ ⟶ (skel n)⟦(1 : ℤ)⟧),
    Triangle.mk (skelMap n) g δ ∈ distTriang D
  skelι_bijective : ∀ (n : ℕ) (k : ℤ), k < 4 * n + 7 →
    Function.Bijective ((H k).map (skelι n)).hom
  cellHomology : ∀ n : ℕ, Nonempty ((H (4 * n + 3)).obj X ≃+ ZMod 2)
  cellHomology_zero : ∀ k : ℤ, (∀ n : ℕ, k ≠ 4 * n + 3) → Subsingleton ((H k).obj X)

end Quaternion
