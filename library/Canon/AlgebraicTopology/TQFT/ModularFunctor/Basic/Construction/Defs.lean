import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Core
import Mathlib.Algebra.Order.Star.Real
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Finite gauge theory on extended surfaces: cochains, spaces and the steps of the construction

Let `A` be an abelian group. We describe a flat `A`-connection on a space `X` by its parallel
transport: each path receives an element of `A`, concatenation of paths corresponds to addition,
and homotopic paths receive the same element (`DijkgraafWitten.Coc`). A function `X → A` is a
gauge transformation, and it acts by adding its coboundary (`DijkgraafWitten.cob`).

Now take `A = ℤ/n` and an extended surface `Y` whose boundary circles are labelled by pairs
`(a, b) : ℤ/n × ℤ/n`. The vectors of `DijkgraafWitten.Vsp n Y` are functions of those connections
whose holonomy round each circle is the given `a`; under a gauge transformation `g` they are
multiplied by the character `b` evaluated at the value of `g` at the base point of the circle.

Building the pre-modular functor and checking its axioms is a long argument, so it is divided into
steps. This file states every step as a named proposition. A file proving one of them may then take
the others as hypotheses, and the steps are assembled in
`Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction`.

## Main definitions

* `DijkgraafWitten.Coc`, `DijkgraafWitten.pull`, `DijkgraafWitten.cob`: flat connections, how they
  pull back, and the coboundary of a function.
* `DijkgraafWitten.stdLoop`, `DijkgraafWitten.hol`: the standard circle traversed once, and the
  holonomy round a boundary circle.
* `DijkgraafWitten.Vsp`: the vector space attached to a labelled extended surface.
* `DijkgraafWitten.avg`: averaging over connections modulo gauge, from which the pairing is made.
-/

noncomputable section

open CategoryTheory
open Geometry Geometry.SimplicialComplex
open Set Topology TensorProduct ExtendedSurface ModularFunctor.LabelSet

namespace DijkgraafWitten

/-! ### Flat connections and their gauge transformations -/

section Connections

variable {A : Type} [AddCommGroup A]
variable {X Y Z : Type}
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Flatness of a function from paths to `A`: it turns concatenation into addition and depends
only on the homotopy class of the path. -/
structure IsCoc (c : (a b : X) → Path a b → A) : Prop where
  trans {a b d : X} (p : Path a b) (q : Path b d) : c a d (p.trans q) = c a b p + c b d q
  homotopic {a b : X} {p q : Path a b} : p.Homotopic q → c a b p = c a b q

variable (A X) in
/-- Flat `A`-valued connections on `X`, as a group under pointwise addition. -/
def Coc :
    AddSubgroup ((a b : X) → Path a b → A) where
  carrier := {c | IsCoc c}
  zero_mem' :=
    show IsCoc _ from ⟨by simp, fun _ => rfl⟩
  add_mem' {c d} (hc : IsCoc c) (hd : IsCoc d) :=
    show IsCoc _ from
      ⟨fun p q => by
        simp only [Pi.add_apply, hc.trans p q, hd.trans p q]
        exact add_add_add_comm _ _ _ _,
      fun h => by
        simp only [Pi.add_apply]
        rw [hc.homotopic h, hd.homotopic h]⟩
  neg_mem' {c} (hc : IsCoc c) :=
    show IsCoc _ from
      ⟨fun p q => by
        simp only [Pi.neg_apply]
        rw [hc.trans p q, neg_add],
      fun h => by
        simp only [Pi.neg_apply]
        rw [hc.homotopic h]⟩

/-- The flatness condition holds for the members of `Coc A X`. -/
lemma isCoc (c : Coc A X) : IsCoc c.val :=
  c.property

/-- The element of `A` by which a connection transports along a given path. -/
def ev (c : Coc A X) {a b : X} (γ : Path a b) : A :=
  c.val a b γ

/-- A continuous map pulls connections back: transport along a path is computed on its image. -/
def pull (φ : C(X, Y)) :
    Coc A Y →+ Coc A X where
  toFun c :=
    ⟨fun a b γ => c.val (φ a) (φ b) (γ.map φ.continuous), show IsCoc _ from
      ⟨fun p q => by
        have hmap := congrArg (c.val _ _) (Path.map_trans p q φ.continuous)
        exact hmap.trans ((isCoc c).trans _ _),
      fun hpq => (isCoc c).homotopic (hpq.map φ)⟩⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The connection determined by a function, whose transport along a path is the value at the end
minus the value at the start. -/
def cob : (X → A) →+ Coc A X where
  toFun u :=
    ⟨fun a b _ => u b - u a, show IsCoc _ from
      ⟨fun _ _ => Eq.symm (sub_add_sub_cancel' _ _ _), fun _ => rfl⟩⟩
  map_zero' := Subtype.ext (by
    funext a b γ
    exact sub_self (0 : A))
  map_add' u v := Subtype.ext (by
    funext a b γ
    exact add_sub_add_comm (u b) (v b) (u a) (v a))

variable (A) in
/-- The group of functions equal to zero at every point of `P`. -/
def vanish {X : Type}
    (S : Set X) : AddSubgroup (X → A) where
  carrier := {u | ∀ a ∈ S, u a = 0}
  zero_mem' _ _ := rfl
  add_mem' {g k} hg hk a ha := by simp [hg a ha, hk a ha]
  neg_mem' {g} hg a ha := by simp [hg a ha]

variable (A) in
/-- Coboundaries of the functions that are zero on `P`, that is, the gauge changes which do nothing
at the points of `P`. -/
def gauge (S : Set X) :
    AddSubgroup (Coc A X) :=
  vanish A S |>.map (cob (A := A) (X := X))

/-- The quotient of the connections by the gauge changes that are trivial on `P`. -/
abbrev Bun (G : Type) [AddCommGroup G]
    (T : Type) [TopologicalSpace T] (S : Set T) : Type :=
  Coc G T ⧸ gauge G S

variable (A) in
/-- Functions which are zero on `P` and whose coboundary is zero: the automorphisms of a
connection relative to `P`. -/
def Gam (S : Set X) :
    AddSubgroup (X → A) :=
  vanish A S ⊓ (cob (X := X) (A := A)).ker

/-- A continuous map `X → X'` turns functions of connections on `X` into functions of connections
on `X'`, by precomposition with the pull-back. -/
def res (φ : C(X, Y)) :
    (Coc A X → ℂ) →ₗ[ℂ] (Coc A Y → ℂ) :=
  LinearMap.funLeft ℂ ℂ (pull φ)

/-- Summation of `F` over connections modulo gauge, where a class counts with weight one over the
order of its automorphism group. -/
def avgP (S : Set X)
    (w : Coc A X → ℂ) : ℂ :=
  (Nat.card (Gam A S) : ℂ)⁻¹ * ∑ᶠ k : Bun A X S, w (Quotient.out k)

/-- A connection is determined by its transports. -/
lemma coc_ext {c d : Coc A X} (h : ∀ (a b : X) (p : Path a b), ev c p = ev d p) : c = d := by
  refine Subtype.ext ?_
  funext a b p
  exact h a b p

/-- The transport of a sum of connections is the sum of their transports. -/
lemma ev_add (c d : Coc A X) {a b : X} (γ : Path a b) : ev (c + d) γ = ev c γ + ev d γ :=
  rfl

/-- Transports add up when paths are concatenated. -/
lemma ev_trans (c : Coc A X) {a b d : X} (γ : Path a b) (δ : Path b d) :
    ev c (γ.trans δ) = ev c γ + ev c δ :=
  (isCoc c).trans γ δ

/-- Transport is invariant under homotopy of paths. -/
lemma ev_homotopic (c : Coc A X) {a b : X} {p q : Path a b}
    (hpq : p.Homotopic q) : ev c p = ev c q :=
  (isCoc c).homotopic hpq

/-- Transport along a constant path is zero. -/
lemma ev_refl (c : Coc A X) (a : X) : ev c (Path.refl a) = 0 := by
  have hdouble : ev c (Path.refl a) + ev c (Path.refl a) = ev c (Path.refl a) :=
    calc ev c (Path.refl a) + ev c (Path.refl a)
        = ev c ((Path.refl a).trans (Path.refl a)) :=
          (ev_trans c (Path.refl a) (Path.refl a)).symm
      _ = ev c (Path.refl a) := ev_homotopic c ⟨Path.Homotopy.reflTrans (Path.refl a)⟩
  exact add_left_cancel (hdouble.trans (add_zero _).symm)

/-- Transport along the reversed path is the negative. -/
lemma ev_symm (c : Coc A X) {a b : X} (γ : Path a b) : ev c γ.symm = -ev c γ := by
  refine eq_neg_of_add_eq_zero_right ?_
  calc ev c γ + ev c γ.symm = ev c (γ.trans γ.symm) := (ev_trans c γ γ.symm).symm
    _ = ev c (Path.refl a) := (ev_homotopic c ⟨Path.Homotopy.reflTransSymm γ⟩).symm
    _ = 0 := ev_refl c a

/-- Transport is unaffected by replacing the endpoints of a path with equal ones. -/
lemma ev_cast (c : Coc A X) {a b a' b' : X} (γ : Path a b) (ha : a' = a) (hb : b' = b) :
    ev c (γ.cast ha hb) = ev c γ := by
  cases ha
  cases hb
  rfl

/-- If a path never leaves its starting point, transport along it is zero. -/
lemma ev_const (c : Coc A X) {a b : X} (γ : Path a b) (hγ : ∀ s, γ s = a) : ev c γ = 0 := by
  have hab : a = b := Eq.trans (hγ 1).symm γ.target
  subst hab
  have hrefl : γ = Path.refl a := Path.ext (funext hγ)
  exact (congrArg (ev c) hrefl).trans (ev_refl c a)

variable (φ : C(X, Y)) (ψ : C(Y, Z))

/-- A pulled back connection transports along a path as the original does along its image. -/
lemma ev_pull (c : Coc A Y) {a b : X} (γ : Path a b) :
    ev (pull φ c) γ = ev c (γ.map φ.continuous) :=
  rfl

/-- The coboundary of `g` transports by the difference of the end values of `g`. -/
lemma ev_cob (u : X → A) {a b : X} (γ : Path a b) : ev (cob u) γ = u b - u a :=
  rfl

/-- The identity map pulls every connection back to itself. -/
lemma pull_id (c : Coc A X) :
    pull (ContinuousMap.id X) c = c :=
  rfl

/-- Pulling back along a composite is pulling back twice. -/
lemma pull_comp (c : Coc A Z) : pull (ψ.comp φ) c = pull φ (pull ψ c) :=
  rfl

/-- Pull-back commutes with taking coboundaries. -/
lemma pull_cob (u : Y → A) : pull φ (cob u) = cob (u ∘ φ) :=
  rfl

/-- `res f φ` evaluates `φ` on the pulled back connection. -/
lemma res_apply (w : Coc A X → ℂ) (c : Coc A Y) : res φ w c = w (pull φ c) :=
  rfl

/-- The map `res` of a composite is the composite of the maps `res`. -/
lemma res_comp (w : Coc A X → ℂ) : res (ψ.comp φ) w = res ψ (res φ w) :=
  rfl

/-- The map `res` is multiplicative. -/
lemma res_mul (v w : Coc A X → ℂ) : res φ (v * w) = res φ v * res φ w :=
  rfl

end Connections

/-! ### The standard circle and boundary circles -/

/-- The standard circle, the boundary of a triangle, is topologised by its barycentric
coordinates. -/
instance circTop :
    TopologicalSpace stdPLCircle :=
  TopologicalSpace.induced
    (fun (z : stdPLCircle) (v : Fin (2 + 1)) =>
      (z : Fin (2 + 1) →₀ ℝ) v)
    inferInstance

/-- Points on the line segment joining two distinct vertices belong to the boundary of the
triangle. -/
lemma lineMap_mem (u v : Fin (2 + 1)) (huv : u ≠ v) (s : unitInterval) :
    AffineMap.lineMap (Finsupp.single u (1 : ℝ))
      (Finsupp.single v (1 : ℝ)) (s : ℝ) ∈ (stdSimplexBoundary 2).space := by
  have hne : ({u, v} : Finset (Fin (2 + 1))) ≠ Finset.univ := fun hall => by
    have hcount := (Finset.card_pair huv).symm.trans (congrArg Finset.card hall)
    simp at hcount
  refine mem_space_iff.mpr
    ⟨Finset.image (fun w : Fin (2 + 1) => Finsupp.single w (1 : ℝ))
      ({u, v} : Finset (Fin (2 + 1))), ?_, ?_⟩
  · exact ⟨{u, v}, ⟨⟨u, by simp⟩, hne⟩, rfl⟩
  · rw [Finset.image_insert, Finset.image_singleton,
      Finset.coe_pair, convexHull_pair, segment_eq_image_lineMap]
    exact ⟨s.1, s.2, rfl⟩

/-- The three corners of the triangle, as points of the standard circle. -/
def vtx (v : Fin (2 + 1)) :
    stdPLCircle :=
  ⟨Finsupp.single v 1, by
    have hstart := lineMap_mem v (v + 1) (by revert v; decide) 0
    simpa using hstart⟩

/-- The straight path from one corner of the standard circle to another. -/
def edge (u v : Fin (2 + 1)) (huv : u ≠ v) :
    Path (vtx u) (vtx v) where
  toFun t := ⟨_, lineMap_mem u v huv t⟩
  continuous_toFun := by
    refine continuous_induced_rng.2 (continuous_pi ?_)
    intro w
    simp only [Function.comp_def, Pi.add_apply, Pi.smul_apply, Finsupp.coe_add,
      Finsupp.coe_smul, AffineMap.lineMap_apply_module]
    fun_prop
  source' := by
    refine Subtype.ext ?_
    simp [vtx]
  target' := by
    refine Subtype.ext ?_
    simp [vtx]

/-- The closed path that starts at vertex `0` and runs through `1` and `2` back to `0`. -/
def stdLoop :
    Path (vtx 0) (vtx 0) :=
  (edge 0 1 (by decide)).trans (edge 1 2 (by decide))
    |>.trans (edge 2 0 (by decide))

/-- Reflecting the standard circle is a continuous operation. -/
lemma continuous_reflect : Continuous stdPLCircle.reflect := by
  refine continuous_induced_rng.2 (continuous_pi ?_)
  intro v
  have hread (z : stdPLCircle) : (z : Fin (2 + 1) →₀ ℝ) (Equiv.swap 1 2 v) =
      (stdPLCircle.reflect z : Fin (2 + 1) →₀ ℝ) v := by
    change _ = stdPLCircle.reflectLinear z v
    rw [stdPLCircle.reflectLinear_apply,
      Finsupp.equivMapDomain_apply, Equiv.symm_swap]
  exact ((continuous_apply (Equiv.swap 1 2 v)).comp continuous_induced_dom).congr hread

/-- The reflection, bundled with its continuity. -/
def reflC : C(stdPLCircle, stdPLCircle) :=
  ⟨stdPLCircle.reflect, continuous_reflect⟩

/-- Vertex `0` is a fixed point of the reflection. -/
lemma reflect_vtx0 : stdPLCircle.reflect (vtx 0) = vtx 0 := by
  refine Subtype.ext ?_
  exact (stdPLCircle.reflectLinear_single _).trans rfl

open scoped Classical in
/-- The parametrisation of a boundary circle, bundled as a continuous map. Should it fail to be
continuous, the value is the constant map at the base point. -/
def paramC (M : ExtendedSurface) (k : M.boundaryIndex) :
    C(stdPLCircle, M.carrier) :=
  if hk : Continuous (M.param k) then ⟨M.param k, hk⟩
  else ContinuousMap.const _ (M.param k (vtx 0))

/-- The base point of the `i`-th boundary circle is the image of vertex `0`. -/
def bp (M : ExtendedSurface) (k : M.boundaryIndex) :
    M.carrier :=
  M.param k (vtx 0)

/-- All base points of the boundary circles together. -/
def marks (M : ExtendedSurface) :
    Set M.carrier :=
  Set.range (bp M)

/-- The transport of a connection once round the `i`-th boundary circle. -/
def hol {A : Type} [AddCommGroup A]
    (M : ExtendedSurface) (k : M.boundaryIndex) (c : Coc A M.carrier) : A :=
  ev (pull (paramC M k) c) stdLoop

/-- If `Z` is identified with a gluing of `Y`, this is the resulting quotient map `Y → Z`. -/
def qmap (M : ExtendedSurface) (s : Equiv.Perm M.boundaryIndex)
    (N : ExtendedSurface) (h : N.carrier ≃ₜ M.GluedSpace s) :
    C(M.carrier, N.carrier) :=
  (⟨h.symm, h.symm.continuous⟩ : C(_, _)).comp
    (M.gluingMap s)

/-- The continuous map underlying a homeomorphism. -/
def homC {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : C(X, Y) :=
  ⟨e, e.continuous⟩

section Sum

variable {T L R : Type}
variable [TopologicalSpace T] [TopologicalSpace L] [TopologicalSpace R]

/-- For a space identified with a disjoint union, the inclusion of the left piece. -/
def inlC (h : T ≃ₜ L ⊕ R) : C(L, T) where
  toFun := h.symm ∘ Sum.inl
  continuous_toFun := h.symm.continuous.comp continuous_inl

/-- For a space identified with a disjoint union, the inclusion of the right piece. -/
def inrC (h : T ≃ₜ L ⊕ R) : C(R, T) where
  toFun := h.symm ∘ Sum.inr
  continuous_toFun := h.symm.continuous.comp continuous_inr

end Sum

/-- The condition that a homeomorphism takes every boundary parametrisation of `Y₁` to one of
`Y₂`. -/
def MapsParam (M N : ExtendedSurface)
    (e : M.carrier ≃ₜ N.carrier) : Prop :=
  ∀ k, ∃ l, ∀ z, e (M.param k z) = N.param l z

/-! ### Steps about connections on arbitrary spaces -/

section Potentials

variable (A : Type)
variable [AddCommGroup A]

/-- Step: two connections coincide as soon as, near each point, they have the same transport along
all paths that stay in some neighbourhood. -/
def SubordEq : Prop :=
  ∀ (T : Type) [TopologicalSpace T] (c d : Coc A T),
    (∀ z : T, ∃ V ∈ 𝓝 z, ∀ (a b : T) (γ : Path a b), range γ ⊆ V → ev c γ = ev d γ) → c = d

variable {A} in
/-- A family of functions indexed by an open cover such that, on each overlap, the difference of
the two functions concerned is locally constant. -/
def LocPot {X : Type} [TopologicalSpace X]
    {κ : Type} (U : κ → Set X) (u : κ → X → A) : Prop :=
  (∀ k, IsOpen (U k)) ∧
    (⋃ k, U k) = univ ∧
      ∀ k l, ∀ a ∈ U k ∩ U l, ∃ V ∈ 𝓝 a, ∀ b ∈ V, u k b - u l b = u k a - u l a

variable {A} in
/-- The function `P` on the interval is a primitive of the local potentials `u` along `c`: wherever
`c` lies in `U k`, the difference of `P` and `u k ∘ c` is locally constant. -/
def IsPot {T : Type} [TopologicalSpace T]
    {κ : Type} (U : κ → Set T) (u : κ → T → A)
    (c : C(unitInterval, T)) (P : unitInterval → A) :
    Prop :=
  ∀ r k, c r ∈ U k →
    ∀ᶠ r' in 𝓝 r, P r' - u k (c r') = P r - u k (c r)

/-- Step: along any curve the local potentials have a primitive, and two primitives differ by a
constant. -/
def PotEx : Prop :=
  ∀ (T : Type) [TopologicalSpace T]
    (κ : Type) (U : κ → Set T) (u : κ → T → A),
    LocPot U u → ∀ c : C(unitInterval, T),
      (∃ P, IsPot U u c P) ∧ ∀ P Q,
        IsPot U u c P → IsPot U u c Q → ∀ r, P r - Q r = P 0 - Q 0

/-- Step: curves homotopic relative to their ends give primitives with the same total increment. -/
def PotHtpy : Prop :=
  ∀ (T : Type) [TopologicalSpace T]
    (κ : Type) (U : κ → Set T) (u : κ → T → A),
    LocPot U u → ∀ H : C(unitInterval × unitInterval, T),
      (∀ s, H (s, 0) = H (0, 0)) →
      (∀ s, H (s, 1) = H (0, 1)) → ∀ P Q,
        IsPot U u ⟨fun r => H (0, r), by fun_prop⟩ P →
        IsPot U u ⟨fun r => H (1, r), by fun_prop⟩ Q →
          P 1 - P 0 = Q 1 - Q 0

/-- Step: some connection has the given local potentials. -/
def Integrate : Prop :=
  ∀ (T : Type) [TopologicalSpace T]
    (κ : Type) (U : κ → Set T) (u : κ → T → A),
    LocPot U u → ∃ c : Coc A T,
      ∀ (k : κ) (a b : T) (γ : Path a b), range γ ⊆ U k →
        ev c γ = u k b - u k a

/-- Step: the pull-backs of a connection along two homotopic maps differ by the coboundary of the
transport along the tracks of the homotopy. -/
def HomotopyInv : Prop :=
  ∀ (S T : Type) [TopologicalSpace S]
    [TopologicalSpace T] (φ₀ φ₁ : C(S, T)) (H : φ₀.Homotopy φ₁)
    (c : Coc A T),
      pull φ₀ c + cob (fun s => ev c (H.evalAt s)) = pull φ₁ c

/-- Step: restricting to the two summands identifies connections on a disjoint union with pairs
of connections. -/
def SumSplit : Prop :=
  ∀ (L R : Type) [TopologicalSpace L]
    [TopologicalSpace R], Function.Bijective fun c : Coc A (L ⊕ R) =>
      ((pull ⟨Sum.inl, continuous_inl⟩ c : Coc A L),
        (pull ⟨Sum.inr, continuous_inr⟩ c : Coc A R))

/-- Step: on the circle, a connection without holonomy is the coboundary of a function which
vanishes at the vertex `0`. -/
def CircleGen : Prop :=
  ∀ c : Coc A stdPLCircle, ev c stdLoop = 0 →
    ∃ w : stdPLCircle → A, w (vtx 0) = 0 ∧ c = cob w

/-- Step: connections on the circle realise all holonomies. -/
def CircleEx : Prop :=
  ∀ a : A, ∃ c : Coc A stdPLCircle,
    ev c stdLoop = a

/-- Step: pulling back along the reflection of the circle changes the sign of the holonomy. -/
def LoopReflect : Prop :=
  ∀ c : Coc A stdPLCircle,
    ev (pull reflC c) stdLoop = -ev c stdLoop

end Potentials

/-! ### Steps on the topology of extended surfaces -/

/-- Step: the topology of the standard circle is compact, Hausdorff, path connected and locally
path connected. -/
def CircTop : Prop :=
  CompactSpace stdPLCircle ∧
    T2Space stdPLCircle ∧ PathConnectedSpace stdPLCircle ∧
      LocallyPathConnectedSpace stdPLCircle

/-- Step: an extended surface is compact, Hausdorff and locally path connected, and it has finitely
many boundary circles, all with continuous parametrisations. -/
def SurfTop : Prop :=
  ∀ M : ExtendedSurface,
    CompactSpace M.carrier ∧
      T2Space M.carrier ∧ LocallyPathConnectedSpace M.carrier ∧
        Finite M.boundaryIndex ∧
          ∀ l, Continuous (M.param l)

/-- Step: finitely many open stars cover an extended surface. Each is path connected to its centre,
paths inside one star with common ends are homotopic in the surface, and for two stars that meet
a single path between the centres accounts for all passages through the overlap. -/
def Stars : Prop :=
  ∀ M : ExtendedSurface,
    ∃ (I : Type) (_ : Finite I)
      (z : I → M.carrier) (O : I → Set M.carrier),
      (∀ i, IsOpen (O i)) ∧
      (⋃ i, O i) = univ ∧
      (∀ i, ∀ a ∈ O i, ∃ p : Path (z i) a, range p ⊆ O i) ∧
      (∀ i (a b : M.carrier) (p q : Path a b),
        range p ⊆ O i → range q ⊆ O i → p.Homotopic q) ∧
      ∀ i j, (O i ∩ O j).Nonempty →
        ∃ m : Path (z i) (z j), ∀ a ∈ O i ∩ O j,
          ∀ (p : Path (z i) a) (q : Path (z j) a),
            range p ⊆ O i → range q ⊆ O j → p.Homotopic (m.trans q)

/-- Step: each point of an extended surface has an open neighbourhood in which paths with common
ends are homotopic in the surface. -/
def LocSimple : Prop :=
  ∀ (M : ExtendedSurface) (z : M.carrier),
    ∃ V, IsOpen V ∧ z ∈ V ∧ ∀ (a b : M.carrier) (p q : Path a b),
      range p ⊆ V → range q ⊆ V → p.Homotopic q

/-- Step: for a finite group, an extended surface has finitely many gauge classes of connections,
each with finitely many automorphisms. -/
def BunFinite (G : Type)
    [AddCommGroup G] [Finite G] : Prop :=
  ∀ M : ExtendedSurface,
    Finite (Bun G M.carrier (marks M)) ∧
      Finite (Gam G (marks M))

/-- Sufficiently small loops in the complement of `z` can be contracted near `z` while avoiding `z`.
Among the points of a surface this distinguishes those on the boundary. -/
def Bd {T : Type}
    [TopologicalSpace T] (z : T) : Prop :=
  ∀ V ∈ 𝓝 z, ∃ W ∈ 𝓝 z,
    ∀ (a : T) (p : Path a a), range p ⊆ W \ {z} →
      ∃ H : C(unitInterval × unitInterval, T),
        (∀ r, H (0, r) = p r) ∧
        (∀ s, H (s, 0) = H (s, 1)) ∧
        (∀ r, H (1, r) = H (1, 0)) ∧
        range H ⊆ V \ {z}

/-- Step: open embeddings preserve and reflect `Bd`. -/
def BdLocal : Prop :=
  ∀ (S T : Type) [TopologicalSpace S]
    [TopologicalSpace T] (j : S → T), IsOpenEmbedding j →
      ∀ a, Bd (j a) ↔ Bd a

/-- The map of the standard circle to the plane which is affine on edges and sends the vertices to
the cube roots of unity. -/
def triEmb (z : stdPLCircle) :
    ℂ :=
  ∑ v : Fin (2 + 1),
    ((z : Fin (2 + 1) →₀ ℝ) v : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((v : ℕ) : ℂ) / 3)

/-- Step: `Bd` fails at a point `z` if a function near `z`, with `z` as its only zero, takes
arbitrarily small loops to triangles round the origin. -/
def NotBdCrit : Prop :=
  ∀ (T : Type) [TopologicalSpace T]
    (z : T) (V : Set T) (w : T → ℂ), IsOpen V → z ∈ V →
    ContinuousOn w V →
    (∀ a ∈ V, w a = 0 ↔ a = z) →
    (∀ W ∈ 𝓝 z, ∃ (a : T) (p : Path a a) (m : ℝ),
      0 < m ∧ range p ⊆ W ∩ V ∧
        ∀ s, w (p s) = m * triEmb (stdLoop s)) →
    ¬ Bd z

/-- Step: in a convex subset of the plane with non-empty interior, `Bd` holds at the points outside
the interior. -/
def BdConvex : Prop :=
  ∀ K : Set ℂ, Convex ℝ K →
    (interior K).Nonempty →
      ∀ a : K, (a : ℂ) ∉ interior K → Bd a

/-- The relative interior of the simplex on `F`: the points of its convex hull that lie in the hull
of no smaller subset. -/
def relInt {V : Type} [AddCommGroup V]
    [Module ℝ V] (F : Finset V) : Set V :=
  {a | a ∈ convexHull ℝ (F : Set V) ∧
    ∀ G : Finset V, G ⊂ F →
      a ∉ convexHull ℝ (G : Set V)}

/-- Step: no face of an extended surface has more than three vertices. -/
def FaceCard : Prop :=
  ∀ M : ExtendedSurface,
    ∀ s ∈ M.pl.complex.faces, s.card ≤ 3

/-- Step: at the relative interior points of faces with `m` vertices, `Bd` means lying on the
boundary of the complex. -/
def BdFace (m : ℕ) : Prop :=
  ∀ M : ExtendedSurface,
    ∀ s ∈ M.pl.complex.faces, s.card = m →
      ∀ a : M.pl.complex.space,
        (a : EuclideanSpace ℝ (Fin M.pl.N)) ∈ relInt s →
          (Bd a ↔
            (a : EuclideanSpace ℝ (Fin M.pl.N)) ∈ (M.pl.complex.boundary 2).space)

open scoped Classical in
/-- Step: the open star of a vertex is the open cone on its link, and a continuous complex function
on the link extends to it radially. -/
def ConeMap : Prop :=
  ∀ (M : ExtendedSurface),
    ∀ o ∈ M.pl.complex.vertices,
    ∀ w : (M.pl.complex.link {o}).space → ℂ, Continuous w →
      ∃ (O : Set M.pl.complex.space) (W : M.pl.complex.space → ℂ),
        IsOpen O ∧
        ContinuousOn W O ∧
        (∀ a ∈ O, ∃ (l : (M.pl.complex.link {o}).space) (s : ℝ),
          0 ≤ s ∧ s < 1 ∧
            (a : EuclideanSpace ℝ (Fin M.pl.N)) =
              (1 - s) • o + s • (l : EuclideanSpace ℝ (Fin M.pl.N))) ∧
        ∀ (l : (M.pl.complex.link {o}).space) (s : ℝ),
          0 ≤ s → s < 1 →
            ∃ a ∈ O,
              (a : EuclideanSpace ℝ (Fin M.pl.N)) =
                (1 - s) • o + s • (l : EuclideanSpace ℝ (Fin M.pl.N)) ∧
              W a = s * w l

/-- Step: a point of an extended surface is on a parametrised circle exactly when it satisfies
`Bd`. -/
def BdryTop : Prop :=
  ∀ (M : ExtendedSurface) (a : M.carrier),
    (∃ l, a ∈ range (M.param l)) ↔ Bd a

/-- Step: the inverse of a homeomorphism compatible with the parametrised circles is compatible
with them too. -/
def HomeoBdry : Prop :=
  ∀ (M N : ExtendedSurface)
    (e : M.carrier ≃ₜ N.carrier), MapsParam M N e →
      MapsParam N M e.symm

/-- Step: each circle not used in a gluing survives as a parametrised circle of the result. -/
def GlueBdry : Prop :=
  ∀ (M : ExtendedSurface)
    (s : Equiv.Perm M.boundaryIndex) (N : ExtendedSurface)
    (h : N.carrier ≃ₜ M.GluedSpace s),
    M.IsGluingVia s N h → ∀ i, s i = i →
      ∃ j, ∀ z, h (N.param j z) = M.gluingMap s (M.param i z)

/-- Step: two points have the same image under the gluing map only if they are equal or related by
the gluing. -/
def Fibre : Prop :=
  ∀ (M : ExtendedSurface)
    (s : Equiv.Perm M.boundaryIndex), Function.Involutive s →
      ∀ a b, M.gluingMap s a = M.gluingMap s b ↔
        a = b ∨ M.GluingRel s a b

/-- Step: the circles fixed by the gluing permutation correspond one to one to the circles of the
glued surface, with their parametrisations. -/
def GlueIdx : Prop :=
  ∀ (M : ExtendedSurface)
    (s : Equiv.Perm M.boundaryIndex) (N : ExtendedSurface)
    (h : N.carrier ≃ₜ M.GluedSpace s),
    M.IsGluingVia s N h →
      ∃ j : {i // s i = i} ≃ N.boundaryIndex,
        ∀ i z, h (N.param (j i) z) = M.gluingMap s (M.param i.1 z)

/-! ### Steps on connections of glued surfaces -/

section Gluing

variable (A : Type)
variable [AddCommGroup A]

/-- Step: pull-back from a glued surface to the cut surface is injective on connections. -/
def GlueInj : Prop :=
  ∀ (M : ExtendedSurface)
    (s : Equiv.Perm M.boundaryIndex) (N : ExtendedSurface)
    (h : N.carrier ≃ₜ M.GluedSpace s),
    M.IsGluingVia s N h →
      ∀ c : Coc A N.carrier,
        pull (qmap M s N h) c = 0 → c = 0

variable {A} in
/-- The restrictions of the connection to any two circles that are glued together correspond under
the reflection. -/
def Matched (M : ExtendedSurface)
    (s : Equiv.Perm M.boundaryIndex)
    (c : Coc A M.carrier) : Prop :=
  ∀ i, s i ≠ i →
    pull (paramC M i) c = pull reflC (pull (paramC M (s i)) c)

/-- Step: a matched connection has, on a saturated open neighbourhood of each fibre of the gluing,
a potential that is constant on fibres. -/
def SeamPot : Prop :=
  ∀ (M : ExtendedSurface)
    (s : Equiv.Perm M.boundaryIndex) (N : ExtendedSurface)
    (h : N.carrier ≃ₜ M.GluedSpace s),
    M.IsGluingVia s N h →
      ∀ c : Coc A M.carrier, Matched M s c →
        ∀ z : N.carrier, ∃ (V : Set M.carrier) (u : M.carrier → A),
          IsOpen V ∧
          qmap M s N h ⁻¹' {z} ⊆ V ∧
          (∀ a b, a ∈ V → qmap M s N h a = qmap M s N h b →
            b ∈ V ∧ u a = u b) ∧
          ∀ (a b : M.carrier) (p : Path a b),
            range p ⊆ V → ev c p = u b - u a

/-- Step: every matched connection is pulled back from the glued surface. -/
def GlueEx : Prop :=
  ∀ (M : ExtendedSurface)
    (s : Equiv.Perm M.boundaryIndex) (N : ExtendedSurface)
    (h : N.carrier ≃ₜ M.GluedSpace s),
    M.IsGluingVia s N h →
      ∀ c : Coc A M.carrier, Matched M s c →
        ∃ d : Coc A N.carrier, pull (qmap M s N h) d = c

/-- Step: pulled-back connections have opposite holonomies on glued circles; conversely, a
connection with this property is pulled back up to a gauge change fixed at the base points; and
a trivialisation of a pull-back which agrees at glued base points descends. -/
def GlueExact : Prop :=
  ∀ (M : ExtendedSurface)
    (s : Equiv.Perm M.boundaryIndex) (N : ExtendedSurface)
    (h : N.carrier ≃ₜ M.GluedSpace s),
    M.IsGluingVia s N h →
      (∀ d : Coc A N.carrier, ∀ i, s i ≠ i →
        hol M (s i) (pull (qmap M s N h) d) =
          -hol M i (pull (qmap M s N h) d)) ∧
      (∀ c : Coc A M.carrier,
        (∀ i, s i ≠ i → hol M (s i) c = -hol M i c) →
          ∃ (d : Coc A N.carrier) (v : M.carrier → A),
            (∀ i, v (bp M i) = 0) ∧ c = pull (qmap M s N h) d + cob v) ∧
      ∀ (d : Coc A N.carrier) (v : M.carrier → A),
        pull (qmap M s N h) d = cob v →
        (∀ i, s i ≠ i → v (bp M (s i)) = v (bp M i)) →
          ∃ u : N.carrier → A,
            d = cob u ∧ ∀ a, u (qmap M s N h a) = v a

end Gluing

/-! ### The spaces of the theory with gauge group `ℤ/n` -/

/-- A label is a pair of elements of `ℤ/m`, the holonomy followed by the charge. -/
abbrev Lab (m : ℕ) : Type :=
  ZMod m × ZMod m

/-- The label set structure: the dual of a label is its negative, and the trivial label is `0`. -/
instance (m : ℕ) :
    ModularFunctor.LabelSet (Lab m) where
  dual := Neg.neg
  dual_dual := fun a => neg_neg a
  one := 0
  dual_one := neg_zero

/-- Extended surfaces whose circles are labelled by `Lab m`. -/
abbrev LES (m : ℕ) : Type 1 :=
  LabeledExtendedSurface (Lab m)

variable (n : ℕ)
variable [NeZero n]

/-- The additive character of `ℤ/n` with charge `q`, evaluated at `h`. -/
def chi (q h : ZMod n) : ℂ :=
  ZMod.stdAddChar (h * q)

/-- The factor by which a change of gauge `u` acts: the product over the circles of the character
of the charge, taken at the value of `u` at the base point. -/
def wt (S : LES n)
    (u : S.toExtendedSurface.carrier → ZMod n) : ℂ :=
  ∏ᶠ i, chi n (S.label i).2
    (u (bp S.toExtendedSurface i))

/-- The conditions the labels impose on a function of connections: it transforms under gauge changes
by `wt`, and it vanishes unless all holonomies are the labelled ones. -/
structure IsV (S : LES n)
    (w : Coc (ZMod n) S.toExtendedSurface.carrier → ℂ) :
    Prop where
  equiv : ∀ c u, w (c + cob u) = wt n S u * w c
  supp : ∀ c k,
    hol S.toExtendedSurface k c ≠ (S.label k).1 → w c = 0

/-- The vector space which the theory attaches to a labelled extended surface. -/
def Vsp (S : LES n) :
    Submodule ℂ (Coc (ZMod n) S.toExtendedSurface.carrier → ℂ) where
  carrier := {w | IsV n S w}
  zero_mem' :=
    show IsV n S _ from
      ⟨fun _ _ => Eq.symm (mul_zero _), fun _ _ _ => rfl⟩
  add_mem' {v w} (hv : IsV n S v) (hw : IsV n S w) :=
    show IsV n S _ from
      ⟨fun c u => by
        simp only [Pi.add_apply, hv.equiv c u, hw.equiv c u, mul_add],
      fun c i hi => by
        simp only [Pi.add_apply, hv.supp c i hi, hw.supp c i hi, add_zero]⟩
  smul_mem' z v (hv : IsV n S v) :=
    show IsV n S _ from
      ⟨fun c u => by
        simp only [Pi.smul_apply, smul_eq_mul, hv.equiv c u]
        exact mul_left_comm _ _ _,
      fun c i hi => by
        simp only [Pi.smul_apply, hv.supp c i hi, smul_zero]⟩

/-- The weighted sum `avgP` on an extended surface, with gauge changes fixed at the base points. -/
def avg (M : ExtendedSurface)
    (w : Coc (ZMod n) M.carrier → ℂ) : ℂ :=
  avgP (marks M) w

/-- `w` does not change under gauge transformations which vanish at every base point. -/
def GInv (M : ExtendedSurface)
    (w : Coc (ZMod n) M.carrier → ℂ) : Prop :=
  ∀ c u, (∀ i, u (bp M i) = 0) →
    w (c + cob u) = w c

/-- The homeomorphism `e` takes every parametrised circle to a parametrised circle bearing the same
label. -/
def MapsLabels (S T : LES n)
    (e : S.toExtendedSurface.carrier ≃ₜ T.toExtendedSurface.carrier) :
    Prop :=
  ∀ i, ∃ j,
    (∀ z, e (S.toExtendedSurface.param i z) = T.toExtendedSurface.param j z) ∧
      T.label j = S.label i

/-- A function belongs to `Vsp n S` exactly when it satisfies `IsV`. -/
lemma mem_Vsp {S : LES n}
    {w : Coc (ZMod n) S.toExtendedSurface.carrier → ℂ} :
    w ∈ Vsp n S ↔ IsV n S w :=
  Iff.rfl

/-- Given that parametrisations are continuous, `paramC` has the values of the parametrisation. -/
lemma paramC_apply (hsurf : SurfTop)
    (M : ExtendedSurface) (k : M.boundaryIndex)
    (z : stdPLCircle) : paramC M k z = M.param k z := by
  have hk : Continuous (M.param k) := (hsurf M).2.2.2.2 k
  have heq : paramC M k = ⟨M.param k, hk⟩ := by
    rw [paramC, dif_pos hk]
  exact DFunLike.congr_fun heq z

/-- The character of charge `q` turns sums into products. -/
lemma chi_add (q h h' : ZMod n) :
    chi n q (h + h') = chi n q h * chi n q h' := by
  have hsplit := AddChar.map_add_eq_mul
    (ZMod.stdAddChar : AddChar (ZMod n) ℂ) (h * q) (h' * q)
  rw [← add_mul] at hsplit
  exact hsplit

/-- Every character sends zero to one. -/
lemma chi_zero (q : ZMod n) : chi n q 0 = 1 := by
  rw [chi, zero_mul, AddChar.map_zero_eq_one]

/-- The characters of charges `q` and `-q` are inverse to each other. -/
lemma chi_neg_mul (q h : ZMod n) :
    chi n (-q) h * chi n q h = 1 := by
  have hsum : h * -q + h * q = 0 := by ring
  simp only [chi]
  rw [← AddChar.map_add_eq_mul, hsum, AddChar.map_zero_eq_one]

/-- If the charge is not zero, its character takes a value other than one. -/
lemma chi_ne_one {q : ZMod n} (hq : q ≠ 0) : ∃ h, chi n q h ≠ 1 := by
  refine ⟨1, fun hone => hq (ZMod.injective_stdAddChar ?_)⟩
  rw [chi, one_mul] at hone
  exact hone.trans (AddChar.map_zero_eq_one _).symm

/-! ### Steps about the spaces of labelled surfaces -/

/-- Step: a label-preserving homeomorphism transports the spaces in both directions. -/
def MapMem : Prop :=
  ∀ (S₁ S₂ : LES n) (f : S₁.toExtendedSurface.carrier ≃ₜ S₂.toExtendedSurface.carrier),
    MapsLabels n S₁ S₂ f →
    (∀ u ∈ Vsp n S₁, res (homC f) u ∈ Vsp n S₂) ∧ ∀ v ∈ Vsp n S₂, res (homC f.symm) v ∈ Vsp n S₁

/-- Step: the action of a homeomorphism depends only on its isotopy class. -/
def IsoInv : Prop :=
  ∀ (S₁ S₂ : ExtendedSurface) (p q : Homeo S₁ S₂), Isotopic p q →
    (∀ i t, p.toHomeomorph (S₁.param i t) = q.toHomeomorph (S₁.param i t)) ∧
    ∀ (lab : S₁.boundaryIndex → Lab n), ∀ u ∈ Vsp n ⟨S₁, lab⟩,
      res (homC p.toHomeomorph) u = res (homC q.toHomeomorph) u

/-- Step: each of the spaces has finite dimension. -/
def VspFinite : Prop :=
  ∀ S : LES n, FiniteDimensional ℂ (Vsp n S)

/-- Step: a surface without points has a one-dimensional space. -/
def EmptyDim : Prop :=
  ∀ S : LES n, IsEmpty S.toExtendedSurface.carrier → Module.finrank ℂ (Vsp n S) = 1

/-- Step: the space of a disk has dimension one if the label is trivial, and is zero if not. -/
def DiskDim : Prop :=
  ∀ S : LES n, S.toExtendedSurface.IsDisk → ∀ k,
    (S.label k = one → Module.finrank ℂ (Vsp n S) = 1) ∧
      (S.label k ≠ one → Module.finrank ℂ (Vsp n S) = 0)

/-- Step: the space of an annulus has dimension one if its two labels are dual, and is zero
if not. -/
def AnnulusDim : Prop :=
  ∀ S : LES n, S.toExtendedSurface.IsAnnulus → ∀ k l, k ≠ l →
    (S.label k = dual (S.label l) → Module.finrank ℂ (Vsp n S) = 1) ∧
      (S.label k ≠ dual (S.label l) → Module.finrank ℂ (Vsp n S) = 0)

/-- Step: multiplying elements of the spaces of two surfaces gives an element of the space of
their disjoint union. -/
def DuMem : Prop :=
  ∀ (S₁ S₂ W : LES n) (d : W.toExtendedSurface.carrier ≃ₜ
    S₁.toExtendedSurface.carrier ⊕ S₂.toExtendedSurface.carrier), S₁.IsDisjointUnionVia S₂ W d →
  ∀ u ∈ Vsp n S₁, ∀ v ∈ Vsp n S₂, res (inlC d) u * res (inrC d) v ∈ Vsp n W

variable {n} in
/-- Multiplication of functions, as a linear map from the tensor product of the spaces of two
surfaces to the space of their disjoint union. -/
def duBack (hmul : DuMem n) {Y₁ Y₂ Z : LES n}
    (d : Z.toExtendedSurface.carrier ≃ₜ
      Y₁.toExtendedSurface.carrier ⊕ Y₂.toExtendedSurface.carrier)
    (hd : Y₁.IsDisjointUnionVia Y₂ Z d) :
    Vsp n Y₁ ⊗[ℂ] Vsp n Y₂ →ₗ[ℂ] Vsp n Z :=
  TensorProduct.lift
    (LinearMap.mk₂ ℂ
      (fun u v => ⟨res (inlC d) u.1 * res (inrC d) v.1, hmul Y₁ Y₂ Z d hd _ u.2 _ v.2⟩)
      (fun _ _ _ => Subtype.ext <| by simp [add_mul])
      (fun _ _ _ => Subtype.ext <| by simp)
      (fun _ _ _ => Subtype.ext <| by simp [mul_add])
      (fun _ _ _ => Subtype.ext <| by simp))

/-- Step: `duBack` is a bijection. -/
def DuBij (hmul : DuMem n) : Prop :=
  ∀ (S₁ S₂ W : LES n) (d : W.toExtendedSurface.carrier ≃ₜ
    S₁.toExtendedSurface.carrier ⊕ S₂.toExtendedSurface.carrier)
    (hd : S₁.IsDisjointUnionVia S₂ W d), Function.Bijective (duBack hmul d hd)

/-- Step: an element of the space of the cut surface restricts to one of the space of the glued
surface. -/
def GlueMem : Prop :=
  ∀ (S : ExtendedSurface) (σ : Equiv.Perm S.boundaryIndex) (W : LES n)
    (d : W.toExtendedSurface.carrier ≃ₜ S.GluedSpace σ), S.IsGluingVia σ W.toExtendedSurface d →
  ∀ (k : S.GluingLabelings σ W d), ∀ u ∈ Vsp n ⟨S, k.1⟩,
    res (qmap S σ W.toExtendedSurface d) u ∈ Vsp n W

variable {n} in
open scoped Classical in
/-- Restriction along the gluing, assembled over all labellings of the seams into one linear map
to the space of the glued surface. -/
def glueBack (hres : GlueMem n) {Y : ExtendedSurface}
    {τ : Equiv.Perm Y.boundaryIndex} {Z : LES n}
    (d : Z.toExtendedSurface.carrier ≃ₜ Y.GluedSpace τ)
    (hd : Y.IsGluingVia τ Z.toExtendedSurface d) :
    (DirectSum (Y.GluingLabelings τ Z d) fun k => Vsp n ⟨Y, k.1⟩) →ₗ[ℂ] Vsp n Z :=
  DirectSum.toModule ℂ _ _ fun k =>
    (res (qmap Y τ Z.toExtendedSurface d)).restrict (hres Y τ Z d hd k)

/-- Step: `glueBack` is a bijection. -/
def GlueBij (hres : GlueMem n) : Prop :=
  ∀ (S : ExtendedSurface) (σ : Equiv.Perm S.boundaryIndex) (W : LES n)
    (d : W.toExtendedSurface.carrier ≃ₜ S.GluedSpace σ)
    (hd : S.IsGluingVia σ W.toExtendedSurface d), Function.Bijective (glueBack hres d hd)

/-- Step: the gluing map is natural for homeomorphisms. -/
def GlueNat (hres : GlueMem n) : Prop :=
  ∀ (S S' : ExtendedSurface) (σ : Equiv.Perm S.boundaryIndex)
    (σ' : Equiv.Perm S'.boundaryIndex) (W W' : LES n)
  (d : W.toExtendedSurface.carrier ≃ₜ S.GluedSpace σ) (hd : S.IsGluingVia σ W.toExtendedSurface d)
  (d' : W'.toExtendedSurface.carrier ≃ₜ S'.GluedSpace σ')
  (hd' : S'.IsGluingVia σ' W'.toExtendedSurface d') (f : S.carrier ≃ₜ S'.carrier)
  (fg : W.toExtendedSurface.carrier ≃ₜ W'.toExtendedSurface.carrier),
  MapsParam S S' f → MapsLabels n W W' fg →
  (∀ x, d' (fg (d.symm (S.gluingMap σ x))) = S'.gluingMap σ' (f x)) →
  ∀ u u', (glueBack hres d' hd' u').1 = res (homC fg) (glueBack hres d hd u).1 →
  ∀ (k : S.GluingLabelings σ W d) (k' : S'.GluingLabelings σ' W' d'),
    MapsLabels n ⟨S, k.1⟩ ⟨S', k'.1⟩ f → (u' k').1 = res (homC f) (u k).1

/-- Step: performing a gluing in two stages gives the same components as performing it in one. -/
def GlueAssoc (hres : GlueMem n) : Prop :=
  ∀ (S W₁ : ExtendedSurface) (σ σ₁ : Equiv.Perm S.boundaryIndex)
    (σ₂ : Equiv.Perm W₁.boundaryIndex) (W : LES n)
  (d₁ : W₁.carrier ≃ₜ S.GluedSpace σ₁) (hd₁ : S.IsGluingVia σ₁ W₁ d₁)
  (d₂ : W.toExtendedSurface.carrier ≃ₜ W₁.GluedSpace σ₂)
  (hd₂ : W₁.IsGluingVia σ₂ W.toExtendedSurface d₂)
  (d : W.toExtendedSurface.carrier ≃ₜ S.GluedSpace σ) (hd : S.IsGluingVia σ W.toExtendedSurface d),
  (∀ x, d₂ (d.symm (S.gluingMap σ x)) = W₁.gluingMap σ₂ (d₁.symm (S.gluingMap σ₁ x))) →
  ∀ u v, glueBack hres d hd u = glueBack hres d₂ hd₂ v →
  ∀ (k₂ : W₁.GluingLabelings σ₂ W d₂) u₁,
    glueBack hres (Z := (⟨W₁, k₂.1⟩ : LES n)) d₁ hd₁ u₁ = v k₂ →
  ∀ (k₁ : S.GluingLabelings σ₁ (⟨W₁, k₂.1⟩ : LES n) d₁) (k : S.GluingLabelings σ W d),
    k₁.1 = k.1 → (u₁ k₁).1 = (u k).1

/-! ### Steps about the pairing -/

/-- Step: a function lies in the space of a surface exactly when its complex conjugate lies in
that of the reversed surface. -/
def ConjMem : Prop :=
  ∀ (S : LES n) (u : Coc (ZMod n) S.toExtendedSurface.carrier → ℂ),
    u ∈ Vsp n S ↔ (fun c => (starRingEnd ℂ) (u c)) ∈ Vsp n S.reverse

/-- Step: an element whose square modulus has average zero vanishes. -/
def AvgPos : Prop :=
  ∀ (S : LES n), ∀ u ∈ Vsp n S,
    avg n S.toExtendedSurface (fun c => (starRingEnd ℂ) (u c) * u c) = 0 → u = 0

/-- Step: reversing the surface does not change the average. -/
def AvgRev : Prop :=
  ∀ (S : ExtendedSurface) (G : Coc (ZMod n) S.carrier → ℂ), avg n S.reverse G = avg n S G

/-- Step: homeomorphisms which respect the parametrised circles preserve the average. -/
def AvgMap : Prop :=
  ∀ (S₁ S₂ : ExtendedSurface) (f : S₁.carrier ≃ₜ S₂.carrier),
    MapsParam S₁ S₂ f → ∀ G, GInv n S₁ G → avg n S₂ (res (homC f) G) = avg n S₁ G

/-- Step: on a disjoint union the average of a product is the product of the averages. -/
def AvgDu : Prop :=
  ∀ (S₁ S₂ W : LES n) (d : W.toExtendedSurface.carrier ≃ₜ
    S₁.toExtendedSurface.carrier ⊕ S₂.toExtendedSurface.carrier), S₁.IsDisjointUnionVia S₂ W d →
  ∀ G₁ G₂, GInv n S₁.toExtendedSurface G₁ → GInv n S₂.toExtendedSurface G₂ →
    avg n W.toExtendedSurface (res (inlC d) G₁ * res (inrC d) G₂) =
      avg n S₁.toExtendedSurface G₁ * avg n S₂.toExtendedSurface G₂

/-- Step: enlarging the set of fixed points from `P` to `P'` costs a factor `n⁻¹` for every
added point. -/
def AvgAddMarks : Prop :=
  ∀ (T : Type) [TopologicalSpace T] (P P' : Set T), P ⊆ P' →
    (P' \ P).Finite → Finite (Bun (ZMod n) T P') → Finite (Gam (ZMod n) P) →
    ∀ F : Coc (ZMod n) T → ℂ, (∀ c, ∀ g ∈ vanish (ZMod n) P, F (c + cob g) = F c) →
      avgP P F = ((n : ℂ)⁻¹) ^ (P' \ P).ncard * avgP P' F

/-- Step: the average over the cut surface can be computed on the glued surface, provided the
images of the marked points are kept fixed. -/
def AvgPull : Prop :=
  ∀ (S : ExtendedSurface) (σ : Equiv.Perm S.boundaryIndex)
    (W : ExtendedSurface) (d : W.carrier ≃ₜ S.GluedSpace σ), S.IsGluingVia σ W d →
  Finite (Bun (ZMod n) W.carrier (qmap S σ W d '' marks S)) ∧
  ∀ G : Coc (ZMod n) S.carrier → ℂ, GInv n S G →
  (∀ c k, σ k ≠ k → hol S (σ k) c ≠ -hol S k c → G c = 0) →
  avgP (qmap S σ W d '' marks S) (res (qmap S σ W d) G) = avg n S G

/-- Step: if `C` contains one circle from each glued pair, gluing multiplies the average by
`n⁻¹` once for every element of `C`. -/
def AvgGlue : Prop :=
  ∀ (S : ExtendedSurface) (σ : Equiv.Perm S.boundaryIndex)
    (W : ExtendedSurface) (d : W.carrier ≃ₜ S.GluedSpace σ), S.IsGluingVia σ W d →
  ∀ C : Set S.boundaryIndex, (∀ k, σ k ≠ k → (k ∈ C ↔ σ k ∉ C)) → (∀ k ∈ C, σ k ≠ k) →
  ∀ G : Coc (ZMod n) S.carrier → ℂ, GInv n S G →
  (∀ c (g : W.carrier → ZMod n), (∀ l, g (bp W l) = 0) →
    G (c + cob (g ∘ qmap S σ W d)) = G c) →
  (∀ c k, σ k ≠ k → hol S (σ k) c ≠ -hol S k c → G c = 0) →
  avg n W (res (qmap S σ W d) G) = ((n : ℂ)⁻¹) ^ Nat.card C * avg n S G

/-- Step: the pairing vanishes between the spaces of two distinct labellings. -/
def CrossZero : Prop :=
  ∀ (S : ExtendedSurface) (lab lab' : S.boundaryIndex → Lab n), lab ≠ lab' →
    ∀ u ∈ Vsp n ⟨S, lab⟩, ∀ v ∈ Vsp n (⟨S, lab'⟩ : LES n).reverse,
      avg n S (fun c => u c * v c) = 0

open scoped Classical in
/-- Step: the pairing of two functions obtained by gluing, in terms of the pairing on the cut
surface. -/
def PairGlue : Prop :=
  ∀ (S : ExtendedSurface) (σ : Equiv.Perm S.boundaryIndex) (W : LES n)
    (d : W.toExtendedSurface.carrier ≃ₜ S.GluedSpace σ), S.IsGluingVia σ W.toExtendedSurface d →
  ∀ C : Set S.boundaryIndex, (∀ i, σ i ≠ i → (i ∈ C ↔ σ i ∉ C)) → (∀ i ∈ C, σ i ≠ i) →
  ∀ (k k' : S.GluingLabelings σ W d), ∀ u ∈ Vsp n ⟨S, k.1⟩,
  ∀ v ∈ Vsp n (⟨S, k'.1⟩ : LES n).reverse,
    avg n W.toExtendedSurface (fun c => u (pull (qmap S σ W.toExtendedSurface d) c) *
        v (pull (qmap S σ W.toExtendedSurface d) c)) =
      if k = k' then ((n : ℂ)⁻¹) ^ Nat.card C * avg n S (fun c => u c * v c) else 0

/-! ### Steps about triangulations -/

/-- Step: an extended surface has continuous barycentric coordinates. -/
def BaryCoord : Prop :=
  ∀ S : ExtendedSurface,
  ∃ w : EuclideanSpace ℝ (Fin S.pl.N) → S.pl.complex.space → ℝ, (∀ p, Continuous (w p)) ∧
    ∀ s ∈ S.pl.complex.faces, ∀ x : S.pl.complex.space,
      (x : EuclideanSpace ℝ (Fin S.pl.N)) ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin S.pl.N))) →
      (∀ p, p ∉ s → w p x = 0) ∧ (∀ p, 0 ≤ w p x) ∧ ∑ p ∈ s, w p x = 1 ∧
        ∑ p ∈ s, w p x • p = (x : EuclideanSpace ℝ (Fin S.pl.N))

/-- Step: the coordinates of a piecewise linear map are continuous. -/
def PLCont : Prop :=
  ∀ (M r : ℕ) (L : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin M)))
    (g : L.space → (Fin r →₀ ℝ)), L.IsPLMap g → ∀ i, Continuous fun p => g p i

/-- Step: `Bd` holds at each point of the boundary complex interior to a face with `k`
vertices. -/
def BdIn (k : ℕ) : Prop :=
  ∀ S : ExtendedSurface, ∀ f ∈ S.pl.complex.faces, f.card = k →
    ∀ p : S.pl.complex.space, (p : EuclideanSpace ℝ (Fin S.pl.N)) ∈ relInt f →
      (p : EuclideanSpace ℝ (Fin S.pl.N)) ∈ (S.pl.complex.boundary 2).space → Bd p

/-- Step: `Bd` fails at each point interior to a face with `k` vertices which is not in the
boundary complex. -/
def BdOut (k : ℕ) : Prop :=
  ∀ S : ExtendedSurface, ∀ f ∈ S.pl.complex.faces, f.card = k →
    ∀ p : S.pl.complex.space, (p : EuclideanSpace ℝ (Fin S.pl.N)) ∈ relInt f →
      (p : EuclideanSpace ℝ (Fin S.pl.N)) ∉ (S.pl.complex.boundary 2).space → ¬ Bd p

/-- Step: each edge is a side of some triangle. -/
def EdgeInTri : Prop :=
  ∀ S : ExtendedSurface, ∀ a ∈ S.pl.complex.faces, a.card = 2 →
    ∃ b ∈ S.pl.complex.faces, a ⊆ b ∧ b.card = 3

open scoped Classical in
/-- Step: vertices whose link is a circle do not lie on the boundary, in either sense. -/
def BdVtxS : Prop :=
  ∀ S : ExtendedSurface, ∀ p ∈ S.pl.complex.vertices,
    (S.pl.complex.link {p}).IsCombinatorialSphere 1 → ∀ q : S.pl.complex.space,
    (q : EuclideanSpace ℝ (Fin S.pl.N)) = p → ¬ Bd q ∧ p ∉ (S.pl.complex.boundary 2).space

open scoped Classical in
/-- Step: vertices whose link is an arc lie on the boundary, in both senses. -/
def BdVtxB : Prop :=
  ∀ S : ExtendedSurface, ∀ p ∈ S.pl.complex.vertices,
    (S.pl.complex.link {p}).IsCombinatorialBall 1 → ∀ q : S.pl.complex.space,
    (q : EuclideanSpace ℝ (Fin S.pl.N)) = p → Bd q ∧ p ∈ (S.pl.complex.boundary 2).space

/-- Step: the part of `SurfTop` which does not say that the circles are finite in number. -/
def SurfTop0 : Prop :=
  ∀ S : ExtendedSurface, CompactSpace S.carrier ∧ T2Space S.carrier ∧
    LocallyPathConnectedSpace S.carrier ∧ ∀ k, Continuous (S.param k)

/-- Step: the circles of an extended surface are finite in number. -/
def FinIdx : Prop :=
  ∀ S : ExtendedSurface, Finite S.boundaryIndex

/-- The interval `[0, 1]` is a contractible space, being convex and non-empty. -/
theorem contractibleSpace_unitInterval : ContractibleSpace unitInterval := by
  have hne : (Set.Icc (0 : ℝ) 1).Nonempty := Set.nonempty_Icc.mpr zero_le_one
  exact (convex_Icc (0 : ℝ) 1).contractibleSpace hne

end DijkgraafWitten
