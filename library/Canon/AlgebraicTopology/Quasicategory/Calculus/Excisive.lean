import Canon.AlgebraicTopology.Quasicategory.Stable.Stabilization
import Mathlib.Data.PNat.Defs

/-!
# Excisive functors

The calculus of functors between simplicial sets that stand for ∞-categories. A cube in `X` is a map
from the nerve of the subsets of a finite set. A functor is `n`-excisive if it takes strongly
cocartesian `(n + 1)`-cubes to cartesian ones.

On this rest `n`-excisive approximations, `n`-reduced and `n`-homogeneous functors of several
variables, the fibres and layers of the tower of approximations, the join functors that build it,
spectrum objects, and the derivative of a functor.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  SimplicialCategory Opposite

namespace SSet

variable {P : Type u} [Preorder P] {X : SSet.{u}}

/-- A monotone map `f : Fin 2 × A → P` gives the map `Δ[1] × N(A) → N(P)` taking a pair of simplices
to their image under `f`: the edges from the apex to the vertices of a diagram indexed by `A`.

Convention: the part defined is auxiliary to `n`-excisive: the poset map inducing the cone in a cartesian or cocartesian cube, on nerves. It is the functor `N` on that monotone map, with `N({0 < 1} × A) = Δ[1] × N(A)`, so it makes no choice. -/
def prodNerveMap {A : Type u} [Preorder A] (f : Fin 2 × A →o P) : Δ[1] ⊗ nerve A ⟶ nerve P where
  app _ := ↾fun x ↦ Monotone.functor (f := fun i ↦ f ((stdSimplex.objEquiv x.1).toOrderHom i,
    x.2.obj i)) fun _ _ h ↦ f.monotone (Prod.mk_le_mk.2
      ⟨(stdSimplex.objEquiv x.1).toOrderHom.monotone h, x.2.monotone h⟩)
  naturality _ _ _ := rfl

/-- The legs of a cone or cocone, a vertex of `[K, [Δ[1], X]]`, as the map `Δ[1] × K → X`.

Convention: the part defined is auxiliary to `n`-excisive: the cone on a cube read as a map out of `Δ[1] × K`. It is the exponential law, the interval coordinate first, so it makes no choice. -/
noncomputable def legsMap {K : SSet.{u}} (v : ((ihom K).obj (sHom Δ[1] X)) _⦋0⦌) :
    Δ[1] ⊗ K ⟶ X :=
  (Δ[1] ◁ (lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫ uncurry (yonedaEquiv.symm v) :
    K ⟶ (ihom Δ[1]).obj X)) ≫ (ihom.ev Δ[1]).app X

/-- The nerve of the inclusion of a subset `A` of a preorder `P`, with the induced preorder.

Convention: the part defined is auxiliary to `n`-excisive: restriction of a cube to a part of it, such as the nonempty subsets. A subset of a preorder is the full subcategory on it, so its nerve is the full simplicial subset on those vertices. -/
def nerveIncl (A : Set P) : nerve A ⟶ nerve P :=
  nerveMap (Monotone.functor (f := Subtype.val) fun _ _ h ↦ h)

/-- The monotone map `Fin 2 × A → P` that is `b` at `0` and the inclusion at `1`, for `b` below `A`.

Convention: the part defined is auxiliary to `n`-excisive: the cone that a cube gives on its nonempty subsets, with apex `b` at the source `0` of every leg. A monotone map of preorders is the functor, so it makes no choice. -/
def coneShape (A : Set P) (b : P) (hb : ∀ a ∈ A, b ≤ a) : Fin 2 × A →o P :=
  ⟨fun z ↦ if z.1 = 0 then b else z.2, by
    rintro ⟨i, a⟩ ⟨j, a'⟩ h
    have key : ∀ i j : Fin 2, i ≤ j → j = 0 → i = 0 := by decide
    obtain ⟨hij, haa⟩ := Prod.mk_le_mk.1 h
    dsimp only
    split_ifs with hi hj hj
    exacts [le_rfl, hb _ a'.2, absurd (key i j hij hj) hi, haa]⟩

/-- The monotone map `Fin 2 × A → P` that is the inclusion at `0` and `t` at `1`, for `t` above `A`.

Convention: the part defined is a piece of `n_i`-excisive in `n⃗`-homogeneous, on which `n_i`-reduced also rests: in a strongly cocartesian cube each vertex `t` is the colimit of the cocone that the cube gives on a subset below it, this monotone map, apex at the target `1` of every leg. -/
def coconeShape (A : Set P) (t : P) (ht : ∀ a ∈ A, a ≤ t) : Fin 2 × A →o P :=
  ⟨fun z ↦ if z.1 = 1 then t else z.2, by
    rintro ⟨i, a⟩ ⟨j, a'⟩ h
    have key : ∀ i j : Fin 2, i ≤ j → i = 1 → j = 1 := by decide
    obtain ⟨hij, haa⟩ := Prod.mk_le_mk.1 h
    dsimp only
    split_ifs with hi hj hj
    exacts [le_rfl, absurd (key i j hij hi) hj, ht _ a.2, haa]⟩

/-- `q : N(P) → X` makes `q b` a limit of its restriction to `A`, for `b` below `A`: the cone that
`q` itself gives, with legs the images of the relations `b ≤ a`, is a limit cone. In the nerve of a
preorder this says that `q b` is a greatest lower bound of the image of `A`.

Convention: the part defined is the clause "is a limit diagram" in the cartesian cubes of `n`-excisive functors, for a diagram on any preorder and a subset `A` of it; a cube is the case of the subsets of a finite set, `A` the nonempty ones and `b` the empty one. -/
def IsLimitOver (q : nerve P ⟶ X) (A : Set P) (b : P) (hb : ∀ a ∈ A, b ≤ a) : Prop :=
  ∃ c : (coneSpace (nerveIncl A ≫ q)) _⦋0⦌, coneApex c = q.app (op ⦋0⦌) (nerveEquiv.symm b) ∧
    legsMap (coneLegs c) = prodNerveMap (coneShape A b hb) ≫ q ∧ IsLimitCone c

/-- `q : N(P) → X` makes `q t` a colimit of its restriction to `A`, for `t` above `A`: the cocone
that `q` itself gives, with legs the images of the relations `a ≤ t`, is a colimit cocone. In the
nerve of a preorder this says that `q t` is a least upper bound of the image of `A`.

Convention: the part defined is the clause "is a colimit diagram" in the strongly cocartesian cubes of `n`-excisive functors, for a diagram on any preorder and a subset `A` of it; a cube is the case of the subsets of a finite set, `A` those of at most one element below `t`. -/
def IsColimitOver (q : nerve P ⟶ X) (A : Set P) (t : P) (ht : ∀ a ∈ A, a ≤ t) : Prop :=
  ∃ c : (coconeSpace (nerveIncl A ≫ q)) _⦋0⦌, coconeApex c = q.app (op ⦋0⦌) (nerveEquiv.symm t) ∧
    legsMap (coconeLegs c) = prodNerveMap (coconeShape A t ht) ≫ q ∧ IsColimitCocone c

/-- The `k`-cube: the nerve of the subsets of `Fin k`, ordered by inclusion.

Convention: the part defined is the shape of the cubes in `n`-excisive functors, which are maps from the `(n + 1)`-cube: the subsets of `{1, ..., k}` under inclusion, for the standard `k`-element set `Fin k`; another `k`-element set gives an isomorphic poset. -/
abbrev cube (k : ℕ) : SSet.{u} := nerve (ULift.{u} (Finset (Fin k)))

/-- A cartesian cube: the value of `q` at the empty set is a limit of its values at the nonempty
subsets. -/
def IsCartesianCube {k : ℕ} (q : cube k ⟶ X) : Prop :=
  IsLimitOver q {U | U.down.Nonempty} ⟨∅⟩ fun U _ ↦ Finset.empty_subset U.down

/-- A strongly cocartesian cube: for every subset `T`, the value of `q` at `T` is a colimit of its
values at the subsets of `T` with at most one element. -/
def IsStronglyCocartesianCube {k : ℕ} (q : cube k ⟶ X) : Prop :=
  ∀ T, IsColimitOver q {U | U ≤ T ∧ U.down.card ≤ 1} T fun _ h ↦ h.1

/-- `F : C → D` is `n`-excisive: it takes the strongly cocartesian `(n + 1)`-cubes of `C` to
cartesian cubes of `D`. -/
def IsNExcisive (n : ℕ) {C D : SSet.{u}} (F : C ⟶ D) : Prop :=
  ∀ q : cube (n + 1) ⟶ C, IsStronglyCocartesianCube q → IsCartesianCube (q ≫ F)

/-- The cocone `c` under the vertex `x` is a reflection of `x` into the vertices with the property
`S`: its apex has the property, and `c` is initial among the cocones under `x` whose apex has it. -/
def IsReflection (S : X _⦋0⦌ → Prop) {x : X _⦋0⦌} (c : (coconeSpace (yonedaEquiv.symm x)) _⦋0⦌) :
    Prop :=
  ∃ h : c ∈ (fullSubcomplex (coconeSpace (yonedaEquiv.symm x)) fun d ↦ S (coconeApex d)).obj _,
    IsHomInitial (fullSubcomplex (coconeSpace (yonedaEquiv.symm x)) fun d ↦ S (coconeApex d))
      ⟨c, h⟩

/-- The cocone `c` under `F` is an `n`-excisive approximation `F → P_n F`: a reflection of `F` into
the `n`-excisive functors. -/
def IsExcisiveApproximation (n : ℕ) {C D : SSet.{u}} {F : ((ihom C).obj D) _⦋0⦌}
    (c : (coconeSpace (yonedaEquiv.symm F)) _⦋0⦌) : Prop :=
  IsReflection (fun G ↦ IsNExcisive n (homOfVertex G)) c

/-- `F : C → D` is `n`-reduced, for `n ≥ 1`: it has an `(n - 1)`-excisive approximation that ends at
a terminal object of the functors from `C` to `D`. -/
def IsNReduced (n : ℕ+) {C D : SSet.{u}} (F : C ⟶ D) : Prop :=
  ∃ c : (coconeSpace (yonedaEquiv.symm (diagramVertex F))) _⦋0⦌,
    IsExcisiveApproximation (n - 1 : ℕ) c ∧ IsHomTerminal _ (coconeApex c)

variable {ι : Type u} (C : ι → SSet.{u}) {D : SSet.{u}}

/-- The inclusion of the factor `C i` in the product, with all other coordinates frozen at those of
the vertex `x`. -/
noncomputable def sliceIncl (x : (∏ᶜ C) _⦋0⦌) (i : ι) : C i ⟶ ∏ᶜ C := by
  classical
  exact Pi.lift fun j ↦ if h : i = j then eqToHom (congrArg C h) else const ((Pi.π C j).app _ x)

/-- `F : ∏ C_i → D` is `n_i`-excisive in the `i`-th variable, for every `i`, when the other
variables are frozen at vertices. -/
def IsExcisiveInEachVariable (n : ι → ℕ) (F : ∏ᶜ C ⟶ D) : Prop :=
  ∀ i x, IsNExcisive (n i) (sliceIncl C x i ≫ F)

/-- `F : ∏ C_i → D` is `n⃗`-reduced: each functor of one variable that it gives when the other
variables are frozen at vertices is `n_i`-reduced. The variables may be any simplicial sets, indexed
by any type. The source takes finitely many quasi-categories with finite colimits and final objects
and a differentiable `D`; these hypotheses are left to the users.

See more: lurie-ha p.1037
See more: lurie-ha p.1037 -/
def IsNReducedInEachVariable (n : ι → ℕ+) (F : ∏ᶜ C ⟶ D) : Prop :=
  ∀ i x, IsNReduced (n i) (sliceIncl C x i ≫ F)

/-- `F : ∏ C_i → D` is `n⃗`-homogeneous: it is `n⃗`-reduced and is `n_i`-excisive in the `i`-th
variable when the others are frozen.

See more: lurie-ha p.1037
See more: lurie-ha p.1037 -/
def IsNHomogeneous (n : ι → ℕ+) (F : ∏ᶜ C ⟶ D) : Prop :=
  IsNReducedInEachVariable C n F ∧ IsExcisiveInEachVariable C (fun i ↦ n i) F

/-- The cocone `c` under a functor `F` of several variables is a reflection of `F` into the functors
that are reduced and `1`-excisive in each variable. -/
def IsDifferentiation {F : ((ihom (∏ᶜ C)).obj D) _⦋0⦌}
    (c : (coconeSpace (yonedaEquiv.symm F)) _⦋0⦌) : Prop :=
  IsReflection (fun G ↦ IsReducedInEachVariable C (homOfVertex G) ∧
    IsExcisiveInEachVariable C (fun _ ↦ 1) (homOfVertex G)) c

/-- The `1`-excisive functors from `C` to `D` that take initial objects to terminal ones, as a full
simplicial subset of all functors. -/
noncomputable def excZero (C D : SSet.{u}) : ((ihom C).obj D).Subcomplex :=
  fullSubcomplex _ fun F ↦ IsNExcisive 1 (homOfVertex F) ∧ MapsInitialToTerminal (homOfVertex F)

/-- A cocone under a vertex `x` as an edge of `X`, from `x` to the apex. -/
noncomputable def coconeEdge {x : X _⦋0⦌} (c : (coconeSpace (yonedaEquiv.symm x)) _⦋0⦌) :
    X _⦋1⦌ :=
  yonedaEquiv (lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫ legsMap (coconeLegs c))

/-- The edge of a square from its value at `{0}` to its value at `{0, 1}`. -/
def squareEdge (q : cube 2 ⟶ X) : X _⦋1⦌ :=
  q.app (op ⦋1⦌) (ComposableArrows.mk₁ (homOfLE
    (show (⟨{0}⟩ : ULift.{u} (Finset (Fin 2))) ≤ ⟨Finset.univ⟩ from Finset.subset_univ _)))

/-- A fibre square: it is cartesian and its value at `{1}` is terminal. Its value at the empty set
is then the fibre of `squareEdge q` over the point that the edge from `{1}` to `{0, 1}` gives. -/
def IsFiberSquare (q : cube 2 ⟶ X) : Prop :=
  IsCartesianCube q ∧ IsHomTerminal X (q.app (op ⦋0⦌) (nerveEquiv.symm ⟨{1}⟩))

/-- The fibre of an `(n - 1)`-excisive approximation of the functor `F`: the approximation and a
fibre square of functors on it. -/
structure ExcisiveFiber (n : ℕ+) {C D : SSet.{u}} (F : ((ihom C).obj D) _⦋0⦌) where
  /-- The approximation, a cocone under `F`. -/
  approx : (coconeSpace (yonedaEquiv.symm F)) _⦋0⦌
  isApprox : IsExcisiveApproximation (n - 1 : ℕ) approx
  /-- The square of functors whose corner at the empty set is the fibre. -/
  square : cube 2 ⟶ (ihom C).obj D
  isFiber : IsFiberSquare square
  /-- The square is built on the edge from `F` to its approximation. -/
  edge_eq : squareEdge square = coconeEdge approx

/-- The fibre itself: the corner of the square at the empty set. -/
def ExcisiveFiber.obj {n : ℕ+} {C D : SSet.{u}} {F : ((ihom C).obj D) _⦋0⦌}
    (U : ExcisiveFiber n F) : ((ihom C).obj D) _⦋0⦌ :=
  U.square.app (op ⦋0⦌) (nerveEquiv.symm ⟨∅⟩)

/-- The `n`-th layer `D_n F` of the tower of a functor `F`: the fibre of `P_n F → P_{n-1} F`, with
the two approximations, the edge between them and the fibre square. -/
structure HomogeneousLayer (n : ℕ+) {C D : SSet.{u}} (F : ((ihom C).obj D) _⦋0⦌) where
  /-- The `n`-excisive approximation, a cocone under `F`. -/
  top : (coconeSpace (yonedaEquiv.symm F)) _⦋0⦌
  isTop : IsExcisiveApproximation n top
  /-- The `(n - 1)`-excisive approximation, a cocone under `F`. -/
  bot : (coconeSpace (yonedaEquiv.symm F)) _⦋0⦌
  isBot : IsExcisiveApproximation (n - 1 : ℕ) bot
  /-- The square of functors whose corner at the empty set is the layer. -/
  square : cube 2 ⟶ (ihom C).obj D
  isFiber : IsFiberSquare square
  /-- The triangle of functors `F → P_n F → P_{n-1} F`; its last edge is the one of the fibre
  square. -/
  tri : ((ihom C).obj D) _⦋2⦌
  tri_δ₂ : ((ihom C).obj D).δ 2 tri = coconeEdge top
  tri_δ₁ : ((ihom C).obj D).δ 1 tri = coconeEdge bot
  tri_δ₀ : ((ihom C).obj D).δ 0 tri = squareEdge square

/-- The layer itself: the corner of the square at the empty set. -/
def HomogeneousLayer.obj {n : ℕ+} {C D : SSet.{u}} {F : ((ihom C).obj D) _⦋0⦌}
    (L : HomogeneousLayer n F) : ((ihom C).obj D) _⦋0⦌ :=
  L.square.app (op ⦋0⦌) (nerveEquiv.symm ⟨∅⟩)

/-- A join functor `(S, x) ↦ C_S x` on `C`, for the subsets `S` of a set with `n + 1` elements. At
the empty set it is the identity; for every vertex `x` the cube `S ↦ C_S x` is strongly cocartesian,
with terminal values at the sets of one element. -/
structure JoinFunctor (n : ℕ) (C : SSet.{u}) where
  /-- The functor of two variables. -/
  obj : cube (n + 1) ⊗ C ⟶ C
  obj_empty : lift (const (nerveEquiv.symm ⟨∅⟩) : C ⟶ cube (n + 1)) (𝟙 C) ≫ obj = 𝟙 C
  isStronglyCocartesian (x : C _⦋0⦌) : IsStronglyCocartesianCube (lift (𝟙 _) (const x) ≫ obj)
  isFinal (x : C _⦋0⦌) (s : Fin (n + 1)) :
    IsHomTerminal C ((lift (𝟙 _) (const x) ≫ obj).app (op ⦋0⦌) (nerveEquiv.symm ⟨{s}⟩))

variable {n : ℕ} {C' : SSet.{u}} (J : JoinFunctor n C') (E : SSet.{u})

/-- Precomposition with the join functor: `(F, S) ↦ F ∘ C_S`, for functors `F` from `C'` to `E` and
nonempty subsets `S`. -/
noncomputable def JoinFunctor.precomp :
    (ihom C').obj E ⊗ nerve {U : ULift.{u} (Finset (Fin (n + 1))) | U.down.Nonempty} ⟶
      (ihom C').obj E :=
  curry (lift (lift (snd _ _ ≫ snd _ _ ≫ nerveIncl _) (fst _ _) ≫ J.obj) (snd _ _ ≫ fst _ _) ≫
    (ihom.ev C').app E)

/-- The domain of `JoinFunctor.iteratedPrecomp`: the functors `C ⟶ E` together with `m` nonempty
subsets of `{0, …, n}`. It is `Fun(C, E)` times `m` copies of the nerve of these subsets, the last
copy outermost. -/
noncomputable def iteratedPrecompDomain (n : ℕ) (C E : SSet.{u}) : ℕ → SSet.{u}
  | 0 => (ihom C).obj E
  | m + 1 =>
    iteratedPrecompDomain n C E m ⊗ nerve {U : ULift.{u} (Finset (Fin (n + 1))) | U.down.Nonempty}

/-- Iterated precomposition with a join functor, `(F, S₁, …, S_m) ↦ F ∘ C_{S₁} ∘ ⋯ ∘ C_{S_m}`,
where `C_S : C ⟶ C` is the value of the join functor `J` at the subset `S`. The limits of this map
over sets of tuples are the functors that the construction of the `n`-excisive approximation
compares. Lurie's *Higher Algebra* calls it `χ_m`, just before Remark 6.1.2.12, and takes `F` from
the reduced functors alone; here `F` is any functor. It is not a cross-effect: for that notion see
`SSet.CrossEffect`. -/
noncomputable def JoinFunctor.iteratedPrecomp :
    (m : ℕ) → iteratedPrecompDomain n C' E m ⟶ (ihom C').obj E
  | 0 => 𝟙 _
  | m + 1 => JoinFunctor.iteratedPrecomp m ▷ _ ≫ J.precomp E

/-- The former name of `iteratedPrecompDomain`. -/
noncomputable abbrev crossEffectDomain (n : ℕ) (C E : SSet.{u}) (m : ℕ) : SSet.{u} :=
  iteratedPrecompDomain n C E m

/-- The former name of `JoinFunctor.iteratedPrecomp`, which is no cross-effect. -/
noncomputable abbrev JoinFunctor.crossEffect (m : ℕ) :
    iteratedPrecompDomain n C' E m ⟶ (ihom C').obj E :=
  J.iteratedPrecomp E m

/-- The square in `ℤ × ℤ` with the corners `(i, i)`, `(i + 1, i)`, `(i, i + 1)` and
`(i + 1, i + 1)`. -/
def diagSquare (i : ℤ) : ULift.{u} (Finset (Fin 2)) →o ULift.{u} (ℤ × ℤ) where
  toFun U := ⟨(i + if 0 ∈ U.down then 1 else 0, i + if 1 ∈ U.down then 1 else 0)⟩
  monotone' U V h := ULift.up_le.2 (Prod.mk_le_mk.2 ⟨by
      split_ifs with h₁ h₂ h₂ <;>
        first | exact absurd ((show U.down ⊆ V.down from h) h₁) h₂ | omega,
    by split_ifs with h₁ h₂ h₂ <;>
        first | exact absurd ((show U.down ⊆ V.down from h) h₁) h₂ | omega⟩)

/-- The spectrum objects of `C`: the diagrams on `ℤ × ℤ` in `C` that are terminal off the diagonal
and whose squares along the diagonal are cartesian, as a full simplicial subset of all diagrams. -/
noncomputable def spectrumObjects (C : SSet.{u}) :
    ((ihom (nerve (ULift.{u} (ℤ × ℤ)))).obj C).Subcomplex :=
  fullSubcomplex _ fun E ↦ (∀ i j : ℤ, i ≠ j →
      IsHomTerminal C ((homOfVertex E).app (op ⦋0⦌) (nerveEquiv.symm ⟨(i, j)⟩))) ∧
    ∀ i : ℤ, IsCartesianCube (nerveMap (diagSquare i).monotone.functor ≫ homOfVertex E)

/-- `Ω^∞ : Sp(C) ⟶ C`, the value of a spectrum object at `(0, 0)`, the place of the `0`-sphere:
off the diagonal the values are terminal, and the cartesian square at `(n, n)` makes the value
there the loop object of the value at `(n + 1, n + 1)`.

Convention: a spectrum object is a diagram on `ℤ × ℤ`, terminal off the diagonal, with cartesian diagonal squares, in place of a reduced excisive functor on pointed finite spaces: the standard equivalent model, `(n, n)` standing for the `n`-sphere; the equivalence is not proved here. -/
noncomputable def omegaInfty (C : SSet.{u}) : (spectrumObjects C : SSet.{u}) ⟶ C :=
  (spectrumObjects C).ι ≫ evalAt (K := nerve (ULift.{u} (ℤ × ℤ))) C (nerveEquiv.symm ⟨(0, 0)⟩)

/-- A map of simplicial sets preserves cartesian squares: it takes each pullback square to a
pullback square.

Convention: the part defined is the condition on `F` that makes `F ∘ X` again a spectrum object in the derivative `∂F`, together with preserving terminal vertices; both hold for every left exact map, which is the source's hypothesis. -/
def PreservesCartesianSquares {C D : SSet.{u}} (F : C ⟶ D) : Prop :=
  ∀ q : cube 2 ⟶ C, IsCartesianCube q → IsCartesianCube (q ≫ F)

/-- The derivative `∂F : Sp(C) ⟶ Sp(D)` of a map `F` that preserves terminal vertices and
cartesian squares, as left exact maps do: postcomposition with `F` on spectrum objects.  It
commutes with `Ω^∞` and `F`.

See more: lurie-ha p.1070
See more: lurie-ha p.1073
Convention: spectrum objects are diagrams on `ℤ × ℤ`, terminal off the diagonal with cartesian diagonal squares, the standard equivalent model of reduced excisive functors on pointed finite spaces; `C`, `D` are any simplicial sets and left exactness is weakened to what is used. -/
noncomputable def leftExactDerivative {C D : SSet.{u}} (F : C ⟶ D)
    (hF : PreservesTerminalVertices F) (hF' : PreservesCartesianSquares F) :
    (spectrumObjects C : SSet.{u}) ⟶ spectrumObjects D :=
  Subcomplex.lift ((spectrumObjects C).ι ≫ (ihom _).map F) (by
    rintro m _ ⟨σ, rfl⟩ g
    obtain ⟨h₁, h₂⟩ := σ.2 g
    have e : ∀ E : ((ihom (nerve (ULift.{u} (ℤ × ℤ)))).obj C) _⦋0⦌,
        homOfVertex (((ihom _).map F).app _ E) = homOfVertex E ≫ F := fun E ↦ by
      simp only [homOfVertex, Category.assoc, ← uncurry_natural_right, yonedaEquiv_symm_comp]
    rw [← NatTrans.naturality_apply, NatTrans.comp_app_apply, e]
    exact ⟨fun i j h ↦ hF _ (h₁ i j h), fun i ↦ by rw [← Category.assoc]; exact hF' _ (h₂ i)⟩)

/-- The derivative of a functor `F : C → D` that has a right adjoint: a left adjoint of the
derivative of that right adjoint, which preserves terminal objects and cartesian squares. -/
structure ColimitPreservingDerivative {C D : SSet.{u}} [Quasicategory C] [Quasicategory D]
    [Quasicategory (spectrumObjects C : SSet.{u})] [Quasicategory (spectrumObjects D : SSet.{u})]
    (F : C ⟶ D) where
  /-- The right adjoint of `F`. -/
  right : D ⟶ C
  /-- The adjunction between `F` and its right adjoint. -/
  adj : Bicategory.Adjunction (ObjectProperty.homMk F : (⟨C, ‹_›⟩ : QCat.{u}) ⟶ ⟨D, ‹_›⟩)
    (ObjectProperty.homMk right)
  right_preservesTerminalVertices : PreservesTerminalVertices right
  right_preservesCartesianSquares : PreservesCartesianSquares right
  /-- The derivative of `F`, a functor on spectrum objects. -/
  derivative : (spectrumObjects C : SSet.{u}) ⟶ spectrumObjects D
  /-- The derivative is left adjoint to the functor that the right adjoint of `F` induces on
  spectrum objects. -/
  derivativeAdj : Bicategory.Adjunction
    (ObjectProperty.homMk derivative : (⟨_, ‹_›⟩ : QCat.{u}) ⟶ ⟨_, ‹_›⟩)
    (ObjectProperty.homMk (leftExactDerivative right right_preservesTerminalVertices
      right_preservesCartesianSquares))

end SSet
