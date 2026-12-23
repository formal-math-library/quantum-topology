import Canon.AlgebraicTopology.Operad.Free
import Canon.AlgebraicTopology.Operad.Basic
import Canon.AlgebraicTopology.Operad.SymmetricSequence
import Canon.AlgebraicTopology.SimplicialObject.ExtraDegeneracy
import Canon.AlgebraicTopology.AlternatingFaceMapComplex.Total
import Canon.Topology.Category.CompactlyGenerated
import Mathlib.Topology.Convenient.HomSpace
import Mathlib.Algebra.Category.Grp.Abelian

universe u

open CategoryTheory Opposite HomotopicalAlgebra Topology
open scoped BigOperators

namespace SigmaObject

/-- The associativity pattern `β ∘ (α ∘ R) = δ ∘ (P ∘ γ)` on `P ∘ Q ∘ R`, on generators
`[[c; d]; e] ↦ [c; [dᵢ; e]]` with the block reindexing of `CompMonoid.mul_assoc`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §23.2, unnumbered.
Catalogue: ht-def-bimodule-over-an-operad. -/
def AssocLaw {P Q R S T U : SigmaObject.{u}} (α : P.composition Q ⟶ S) (β : S.composition R ⟶ T)
    (γ : Q.composition R ⟶ U) (δ : P.composition U ⟶ T) : Prop :=
  ∀ {k : ℕ} (js : Fin k → ℕ) (ls : Fin (∑ i, js i) → ℕ) (c : P.obj k) (d : ∀ i, Q.obj (js i))
    (e : ∀ m, R.obj (ls m)),
    β.app _ (compositionMk ls (α.app _ (compositionMk js c d (.refl _))) e (.refl _)) =
      T.relabel ((finSigmaFinEquiv (n := fun i ↦
        ∑ l, ls (finSigmaFinEquiv ⟨i, l⟩))).symm.trans ((Equiv.sigmaCongrRight fun i ↦
        (finSigmaFinEquiv (n := fun l ↦ ls (finSigmaFinEquiv ⟨i, l⟩))).symm).trans
        ((Equiv.sigmaAssoc fun i l ↦ Fin (ls (finSigmaFinEquiv ⟨i, l⟩))).symm.trans
        ((Equiv.sigmaCongrLeft (β := fun m ↦ Fin (ls m)) finSigmaFinEquiv).trans
        finSigmaFinEquiv))))
      (δ.app _ (compositionMk (fun i ↦ ∑ l, ls (finSigmaFinEquiv ⟨i, l⟩)) c (fun i ↦
        γ.app _ (compositionMk (fun l ↦ ls (finSigmaFinEquiv ⟨i, l⟩)) (d i)
          (fun l ↦ e (finSigmaFinEquiv ⟨i, l⟩)) (.refl _))) (.refl _)))

namespace CompMonoid

variable {A : SigmaObject.{u}} (hA : A.CompMonoid)

/-- An *`A`-bimodule*: a Σ-object `M` with `ℓ : A ∘ M → M` and `r : M ∘ A → M`, associative with
`μ` on each side (`ℓ(A∘ℓ) = ℓ(μ∘M)`, `r(r∘A) = r(M∘μ)`), the two actions commuting
(`ℓ(A∘r) = r(ℓ∘A)` on `A∘M∘A`), and `η` acting as the identity through `ℓ` and `r`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §23.2, unnumbered.
Catalogue: ht-def-bimodule-over-an-operad. -/
structure Bimodule (M : SigmaObject.{u}) where
  left : A.composition M ⟶ M
  right : M.composition A ⟶ M
  left_one : ∀ {j : ℕ} (m : M.obj j),
    left.app _ (compositionMk (fun _ : Fin 1 ↦ j) (hA.one.app 1 ⟨⟨⟩, rfl⟩) (fun _ ↦ m) (.refl _)) =
      M.relabel ((Equiv.uniqueSigma fun _ : Fin 1 ↦ Fin j).symm.trans finSigmaFinEquiv) m
  right_one : ∀ {k : ℕ} (m : M.obj k),
    right.app _ (compositionMk (fun _ ↦ 1) m (fun _ ↦ hA.one.app 1 ⟨⟨⟩, rfl⟩) (.refl _)) =
      M.relabel ((Equiv.sigmaUnique (Fin k) fun _ ↦ Fin 1).symm.trans finSigmaFinEquiv) m
  left_assoc : AssocLaw hA.mul left left left
  right_assoc : AssocLaw right right hA.mul right
  left_right : AssocLaw left right right left

/-- The *free `A`-bimodule on `K`*: a bimodule `F` with `ι : K → F` such that the comparison
`A ∘ K ∘ A → F`, `[a; [k₁; a₁], …] ↦ ℓ[a; r[ι k₁; a₁], …]`, is a homeomorphism in each arity; its
actions are then multiplication on the outer `A` factors.
See more: Rezk, Notes on the Hopkins–Miller theorem, §23.2, unnumbered (example 2 of a bimodule).
Catalogue: ht-con-free-bimodule-over-an-operad. -/
structure FreeBimodule (K : SigmaObject.{u}) where
  M : SigmaObject.{u}
  bimod : Bimodule hA M
  ι : K ⟶ M
  isHomeomorph : ∀ n, IsHomeomorph
    ((compositionMap (𝟙 A) (compositionMap ι (𝟙 A) ≫ bimod.right) ≫ bimod.left).app n)

/-- An *`A`-algebra*: a space `X` with `θ : A[n] × Xⁿ → X`, continuous for the compactly generated
topology of the product, equivariant (`θ(cσ; y) = θ(c; σy)`), unital and associative: an algebra for
the monad `F_A`. (The source works with compactly generated weak Hausdorff spaces and their product;
here `A[n]` and `X` may be any spaces.)
See more: Rezk, Notes on the Hopkins–Miller theorem, §23.2, unnumbered.
Catalogue: ht-con-functor-on-a-algebras-induced-by-an-a-bimodule. -/
structure Algebra (X : TopCat.{u}) where
  act : ∀ {n : ℕ}, A.obj n → (Fin n → X) → X
  continuous_act : ∀ n, KContinuous.{u} fun z : A.obj n × (Fin n → X) ↦ act z.1 z.2
  act_relabel : ∀ {m n : ℕ} (e : Fin m ≃ Fin n) (a : A.obj m) (y : Fin n → X),
    act (A.relabel e a) y = act a (y ∘ e)
  act_one : ∀ y : Fin 1 → X, act (hA.one.app 1 ⟨⟨⟩, rfl⟩) y = y 0
  act_mul : ∀ {k : ℕ} (js : Fin k → ℕ) (a : A.obj k) (b : ∀ i, A.obj (js i))
      (y : Fin (∑ i, js i) → X),
    act (hA.mul.app _ (compositionMk js a b (.refl _))) y =
      act a fun i ↦ act (b i) fun l ↦ y (finSigmaFinEquiv ⟨i, l⟩)

variable {hA} {M : SigmaObject.{u}}

/-- A *map of `A`-bimodules* `(M, ℓ, r) → (M', ℓ', r')`: a map of Σ-objects `f : M → M'` commuting
with both actions, `ℓ ≫ f = (A ∘ f) ≫ ℓ'` and `r ≫ f = (f ∘ A) ≫ r'`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §23.2, unnumbered.
Catalogue: ht-def-bimodule-over-an-operad. -/
@[ext]
structure Bimodule.Hom {M' : SigmaObject.{u}} (B : Bimodule hA M) (B' : Bimodule hA M') where
  hom : M ⟶ M'
  left_hom : B.left ≫ hom = compositionMap (𝟙 A) hom ≫ B'.left
  right_hom : B.right ≫ hom = compositionMap hom (𝟙 A) ≫ B'.right

/-- A *map of `A`-algebras* `(X, θ) → (Y, θ')`: a continuous map `f : X → Y` commuting with the
actions, `f(θ(a; y₁, …, yₙ)) = θ'(a; f y₁, …, f yₙ)`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §23.2, unnumbered.
Catalogue: ht-con-functor-on-a-algebras-induced-by-an-a-bimodule. -/
@[ext]
structure Algebra.Hom {X Y : TopCat.{u}} (θX : hA.Algebra X) (θY : hA.Algebra Y) where
  hom : C(X, Y)
  hom_act : ∀ {n : ℕ} (a : A.obj n) (y : Fin n → X), hom (θX.act a y) = θY.act a (hom ∘ y)

/-- The pairs identified in `M ∘_A (X)`: `[r(m; a₁, …, aₖ); y]` and `[m; θ(a₁; y₁), …, θ(aₖ; yₖ)]`,
the images of `[[m; a]; y] ∈ F_{M∘A}(X)` under the right action and the algebra structure.
See more: Rezk, Notes on the Hopkins–Miller theorem, §23.2, unnumbered.
Catalogue: ht-con-functor-on-a-algebras-induced-by-an-a-bimodule. -/
def Bimodule.inducedRel (B : Bimodule hA M) {X : TopCat.{u}} (θ : hA.Algebra X) :
    (analytic.obj M).obj X → (analytic.obj M).obj X → Prop := fun x x' ↦
  ∃ (k : ℕ) (js : Fin k → ℕ) (m : M.obj k) (a : ∀ i, A.obj (js i)) (y : Fin (∑ i, js i) → X),
    x = analyticMk M (B.right.app _ (compositionMk js m a (.refl _))) y ∧
    x' = analyticMk M m fun i ↦ θ.act (a i) fun l ↦ y (finSigmaFinEquiv ⟨i, l⟩)

/-- *`M ∘_A (X)`*: the coequalizer in spaces of `F_{M∘A}(X) ⇉ F_M(X)` (right action of `A` on `M`,
`A`-algebra structure of `X`), the quotient of `F_M(X)` by `inducedRel`. Its topology is that of a
quotient of the compactly generated products `M[n] × Xⁿ`; the quotient is not made weak Hausdorff.
See more: Rezk, Notes on the Hopkins–Miller theorem, §23.2, unnumbered.
Catalogue: ht-con-functor-on-a-algebras-induced-by-an-a-bimodule. -/
def Bimodule.induced (B : Bimodule hA M) {X : TopCat.{u}} (θ : hA.Algebra X) : TopCat.{u} :=
  @TopCat.of (Quot (B.inducedRel θ)) <| .coinduced
    (fun z : Σ n, WithGeneratedByTopology (fun K : CompHaus.{u} ↦ K) (M.obj n × (Fin n → X)) ↦
      Quot.mk _ (analyticMk M (WithGeneratedByTopology.equiv z.2).1
        (WithGeneratedByTopology.equiv z.2).2)) inferInstance

/-- The *`A`-algebra structure on `M ∘_A (X)`* induced by the left action: an `A`-algebra on
`B.induced θ` whose action is `ℓ` on generators,
`θ(a; [m₁; y₁], …, [mₖ; yₖ]) = [ℓ(a; m₁, …, mₖ); y₁, …, yₖ]`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §23.2, unnumbered.
Catalogue: ht-con-functor-on-a-algebras-induced-by-an-a-bimodule. -/
structure Bimodule.InducedAlgebra (B : Bimodule hA M) {X : TopCat.{u}} (θ : hA.Algebra X)
    extends hA.Algebra (B.induced θ) where
  act_mk : ∀ {k : ℕ} (js : Fin k → ℕ) (a : A.obj k) (m : ∀ i, M.obj (js i))
      (y : Fin (∑ i, js i) → X),
    act a (fun i ↦ Quot.mk (B.inducedRel θ)
        (analyticMk M (m i) fun l ↦ y (finSigmaFinEquiv ⟨i, l⟩))) =
      Quot.mk (B.inducedRel θ) (analyticMk M (B.left.app _ (compositionMk js a m (.refl _))) y)

/-- The map *`M ∘_A (f) : M ∘_A (X) → M ∘_A (Y)`* of a map of `A`-algebras `f : X → Y`: `F_M(f)`,
`[m; y₁, …, yₙ] ↦ [m; f y₁, …, f yₙ]`, descends to the coequalizers since `f` commutes with the
actions.
See more: Rezk, Notes on the Hopkins–Miller theorem, §23.2, unnumbered.
Catalogue: ht-con-functor-on-a-algebras-induced-by-an-a-bimodule. -/
def Bimodule.inducedMap (B : Bimodule hA M) {X Y : TopCat.{u}} {θX : hA.Algebra X}
    {θY : hA.Algebra Y} (f : θX.Hom θY) : C(B.induced θX, B.induced θY) :=
  ⟨Quot.lift (fun x ↦ Quot.mk _ ((analytic.obj M).map (TopCat.ofHom f.hom) x)) (by
      rintro _ _ ⟨k, js, m, a, y, rfl, rfl⟩
      exact Quot.sound ⟨k, js, m, a, f.hom ∘ y, rfl,
        congrArg (analyticMk M m) (funext fun i ↦ f.hom_act (a i) _)⟩),
    continuous_coinduced_dom.2 <| continuous_sigma fun n ↦ by
      have h : Continuous fun z : M.obj n × (Fin n → X) ↦ (z.1, fun i ↦ f.hom (z.2 i)) := by
        fun_prop
      have q : @Continuous _ (B.induced θY) _ _ fun z : Σ n, WithGeneratedByTopology
          (fun K : CompHaus.{u} ↦ K) (M.obj n × (Fin n → Y)) ↦ Quot.mk _ (analyticMk M
            (WithGeneratedByTopology.equiv z.2).1 (WithGeneratedByTopology.equiv z.2).2) :=
        continuous_coinduced_rng
      exact q.comp (continuous_sigmaMk.comp h.continuousGeneratedBy.continuousMap.continuous)⟩

end CompMonoid

/-- The Σ-object *`hom(X, Y)`*, `hom(X, Y)[n] = map(Xⁿ, Y)`, `(fσ)(y) = f(σy)`: the maps `Xⁿ → Y`
continuous for the compactly generated topology of `Xⁿ`, with the coarsest topology that makes
composition with each map `K → Xⁿ` of a compact Hausdorff space `K` continuous (the maps from `K`
have the compact-open topology). The mapping space of the source is this one made compactly
generated; maps that are tested on compact Hausdorff spaces do not see the difference. For `X`
locally compact Hausdorff, `hom(X, X)` underlies the endomorphism operad `UnreducedOperad.End`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §23.2, unnumbered (example 3 of a bimodule).
Catalogue: ht-def-endomorphism-operad-5. -/
abbrev hom (X Y : TopCat.{u}) : SigmaObject.{u} where
  obj n := ContinuousMapGeneratedBy (fun K : CompHaus.{u} ↦ K) (Fin n → X) Y
  relabel e f := f.comp ⟨fun y ↦ y ∘ e, Continuous.continuousGeneratedBy (by fun_prop)⟩
  continuous_relabel {m n} e := ContinuousMapGeneratedBy.continuous_iff.2 fun K f ↦ by
    exact ContinuousMapGeneratedBy.continuous_precomp (X := fun K : CompHaus.{u} ↦ K) (i := K)
      ⟨fun k ↦ f k ∘ e, by fun_prop⟩
  relabel_refl _ := rfl
  relabel_trans _ _ _ := rfl

end SigmaObject

namespace ComplementaryLemmas.OperadBimodule

open SigmaObject

/-- The Σ-object `C` with the discrete topology on each `C[n]`. -/
def discrete (C : SigmaObject.{u}) : SigmaObject.{u} where
  obj := C.obj
  top _ := ⊥
  relabel := C.relabel
  continuous_relabel _ := continuous_bot
  relabel_refl := C.relabel_refl
  relabel_trans := C.relabel_trans

instance (C : SigmaObject.{u}) (n : ℕ) : DiscreteTopology ((discrete C).obj n) := ⟨rfl⟩

/-- A map of Σ-objects `C ∘ D → E`, for the discrete topologies. -/
def discreteMap {C D E : SigmaObject.{u}} (φ : C.composition D ⟶ E) :
    (discrete C).composition (discrete D) ⟶ discrete E where
  app n := ⟨φ.app n, continuous_coinduced_dom.2 continuous_of_discreteTopology⟩
  map_relabel := φ.map_relabel

/-- A `∘`-monoid, for the discrete topologies. -/
def discreteMonoid {A : SigmaObject.{u}} (hA : A.CompMonoid) : (discrete A).CompMonoid where
  one := ⟨fun n ↦ ⟨hA.one.app n, continuous_of_const fun _ _ ↦
    congrArg (hA.one.app n) (Subtype.ext rfl)⟩, hA.one.map_relabel⟩
  mul := discreteMap hA.mul
  one_mul := hA.one_mul
  mul_one := hA.mul_one
  mul_assoc := hA.mul_assoc

/-- An *`A`-bimodule in compactly generated spaces*: a Σ-object `M` with maps `ℓ : A ∘ M → M` and
`r : M ∘ A → M` that satisfy the laws of a bimodule and are continuous on the compactly generated
products `A[k] × M[j₁] × ⋯ × M[jₖ]` and `M[k] × A[j₁] × ⋯ × A[jₖ]` of generators. (`Bimodule` asks
for continuity on the ordinary products, which is more when these are not compactly generated.)
See more: Rezk, Notes on the Hopkins–Miller theorem, §23.2, unnumbered.
See more: rezk-hopkins-miller-notes p.51
Convention: the two actions commute, a law of every bimodule that the diagrams of the source leave out; by it `M ∘_A X` is an `A`-algebra.
Catalogue: ht-def-bimodule-over-an-operad. -/
structure KBimodule {A : SigmaObject.{u}} (hA : A.CompMonoid) (M : SigmaObject.{u}) extends
    CompMonoid.Bimodule (discreteMonoid hA) (discrete M) where
  kContinuous_left : ∀ {k : ℕ} (js : Fin k → ℕ),
    KContinuous.{u} (Y := M.obj (∑ i, js i)) fun z : A.obj k × (∀ i, M.obj (js i)) ↦
      left.app _ (compositionMk (C := discrete A) js z.1 z.2 (.refl _))
  kContinuous_right : ∀ {k : ℕ} (js : Fin k → ℕ),
    KContinuous.{u} (Y := M.obj (∑ i, js i)) fun z : M.obj k × (∀ i, A.obj (js i)) ↦
      right.app _ (compositionMk (C := discrete M) js z.1 z.2 (.refl _))

end ComplementaryLemmas.OperadBimodule

namespace SigmaObject

open ComplementaryLemmas.OperadBimodule

/-- The *`A`-bimodule `hom(X, Y)`* of `A`-algebras `X`, `Y`: `ℓ[a; f₁, …, fₖ] = θ_Y(a; f₁, …, fₖ)`
and `r[f; a₁, …, aₖ] = f(θ_X(a₁; –), …, θ_X(aₖ; –))` on generators. The actions are continuous for
compactly generated products (`KBimodule`).
See more: Rezk, Notes on the Hopkins–Miller theorem, §23.2, unnumbered (example 3 of a bimodule).
Catalogue: ht-def-endomorphism-operad-5. -/
structure CompMonoid.HomBimodule {A : SigmaObject.{u}} {hA : A.CompMonoid} {X Y : TopCat.{u}}
    (θX : hA.Algebra X) (θY : hA.Algebra Y)
    extends KBimodule hA (hom X Y) where
  left_apply : ∀ {k : ℕ} (js : Fin k → ℕ) (a : A.obj k) (f : ∀ i, (hom X Y).obj (js i))
      (x : Fin (∑ i, js i) → X),
    (left.app _ (compositionMk (C := discrete A) js a f (.refl _))).toFun x =
      θY.act a fun i ↦ f i fun l ↦ x (finSigmaFinEquiv ⟨i, l⟩)
  right_apply : ∀ {k : ℕ} (js : Fin k → ℕ) (f : (hom X Y).obj k) (a : ∀ i, A.obj (js i))
      (x : Fin (∑ i, js i) → X),
    (right.app _ (compositionMk (D := discrete A) js f a (.refl _))).toFun x =
      f fun i ↦ θX.act (a i) fun l ↦ x (finSigmaFinEquiv ⟨i, l⟩)

end SigmaObject

namespace UnreducedOperad

/-- The composite `g ∘ f` of maps of operads.
See more: Rezk, Notes on the Hopkins–Miller theorem, §23.1, unnumbered.
Catalogue: ht-def-quillen-cohomology. -/
def Hom.comp {C D E : UnreducedOperad.{u}} (f : C.Hom D) (g : D.Hom E) : C.Hom E where
  app n := (g.app n).comp (f.app n)
  map_one := by simp only [ContinuousMap.comp_apply, f.map_one, g.map_one]
  map_relabel e c := by simp only [ContinuousMap.comp_apply, f.map_relabel, g.map_relabel]
  map_comp js c d := by simp only [ContinuousMap.comp_apply, f.map_comp, g.map_comp]

/-- A *coefficient system* (abelian group operad) `p : N → B`: an abelian group object in operads
over `B`: a zero section `B → N` and inverse `N → N` over `B`, an addition `N ×_B N → N` (given on
same-fibre pairs) continuous, commuting with `Σ`-actions and compositions, each fibre an abelian
group.
See more: Rezk, Notes on the Hopkins–Miller theorem, §23.4, unnumbered.
Catalogue: ht-def-abelian-group-object. -/
structure CoefficientSystem (B : UnreducedOperad.{u}) where
  N : UnreducedOperad.{u}
  p : N.Hom B
  zero : B.Hom N
  neg : N.Hom N
  add : ∀ {n : ℕ}, N.ops n → N.ops n → N.ops n
  p_zero : ∀ n b, p.app n (zero.app n b) = b
  p_neg : ∀ n x, p.app n (neg.app n x) = p.app n x
  p_add : ∀ {n} (x y : N.ops n), p.app n x = p.app n y → p.app n (add x y) = p.app n x
  continuousOn_add : ∀ n, ContinuousOn (fun z : N.ops n × N.ops n ↦ add z.1 z.2)
    {z | p.app n z.1 = p.app n z.2}
  relabel_add : ∀ {m n : ℕ} (e : Fin m ≃ Fin n) (x y : N.ops m), p.app m x = p.app m y →
    N.relabel e (add x y) = add (N.relabel e x) (N.relabel e y)
  comp_add : ∀ {k : ℕ} (js : Fin k → ℕ) (c c' : N.ops k) (d d' : ∀ i, N.ops (js i)),
    p.app k c = p.app k c' → (∀ i, p.app _ (d i) = p.app _ (d' i)) →
    N.comp js (add c c') (fun i ↦ add (d i) (d' i)) = add (N.comp js c d) (N.comp js c' d')
  add_assoc : ∀ {n} (x y z : N.ops n), p.app n x = p.app n y → p.app n y = p.app n z →
    add (add x y) z = add x (add y z)
  add_comm : ∀ {n} (x y : N.ops n), p.app n x = p.app n y → add x y = add y x
  zero_add : ∀ {n} (x : N.ops n), add (zero.app n (p.app n x)) x = x
  neg_add_cancel : ∀ {n} (x : N.ops n), add (neg.app n x) x = zero.app n (p.app n x)

/-- A *Quillen cochain*: a map of operads `X → N` over `B` (`p ∘ g = q`).
See more: Rezk, Notes on the Hopkins–Miller theorem, §23.1, unnumbered.
Catalogue: ht-def-quillen-cohomology. -/
@[ext]
structure QuillenCochain {B : UnreducedOperad.{u}} (X : UnreducedOperad.{u})
    (N : B.CoefficientSystem) (q : X.Hom B) extends X.Hom N.N where
  over : ∀ n x, N.p.app n (app n x) = q.app n x

namespace QuillenCochain

variable {B X : UnreducedOperad.{u}} {N : B.CoefficientSystem} {q : X.Hom B}

/-- The fibrewise sum `x ↦ g(x) + h(x)` of cochains.
See more: Rezk, Notes on the Hopkins–Miller theorem, §23.1, unnumbered.
Catalogue: ht-def-quillen-cohomology. -/
instance : Add (QuillenCochain X N q) where
  add g h := ⟨⟨fun n ↦ ⟨fun x ↦ N.add (g.app n x) (h.app n x),
      (N.continuousOn_add n).comp_continuous ((g.app n).continuous.prodMk (h.app n).continuous)
        fun x ↦ (g.over n x).trans (h.over n x).symm⟩,
    by
      change N.add (g.app 1 X.one) (h.app 1 X.one) = _
      rw [g.map_one, h.map_one, ← N.zero.map_one]
      simpa only [N.p_zero] using N.zero_add (N.zero.app 1 B.one),
    fun e c ↦ by
      change N.add _ _ = N.N.relabel e (N.add _ _)
      rw [g.map_relabel, h.map_relabel, N.relabel_add _ _ _ ((g.over _ c).trans (h.over _ c).symm)],
    fun js c d ↦ by
      change N.add _ _ = N.N.comp js (N.add _ _) fun i ↦ N.add _ _
      rw [g.map_comp, h.map_comp, N.comp_add _ _ _ _ _ ((g.over _ c).trans (h.over _ c).symm)
        fun i ↦ (g.over _ (d i)).trans (h.over _ (d i)).symm]⟩,
    fun n x ↦ (N.p_add _ _ ((g.over n x).trans (h.over n x).symm)).trans (g.over n x)⟩

/-- The zero cochain `N.zero ∘ q`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §23.1, unnumbered.
Catalogue: ht-def-quillen-cohomology. -/
instance : Zero (QuillenCochain X N q) := ⟨⟨q.comp N.zero, fun n _ ↦ N.p_zero n _⟩⟩

/-- The fibrewise negative `N.neg ∘ g` of a cochain.
See more: Rezk, Notes on the Hopkins–Miller theorem, §23.1, unnumbered.
Catalogue: ht-def-quillen-cohomology. -/
instance : Neg (QuillenCochain X N q) :=
  ⟨fun g ↦ ⟨g.toHom.comp N.neg, fun n x ↦ (N.p_neg n _).trans (g.over n x)⟩⟩

/-- Cochains form an abelian group under fibrewise addition, zero `N.zero ∘ q`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §23.1, unnumbered.
Catalogue: ht-def-quillen-cohomology. -/
instance : AddCommGroup (QuillenCochain X N q) where
  add_assoc g h k := QuillenCochain.ext <| funext fun n ↦ ContinuousMap.ext fun x ↦
    N.add_assoc _ _ _ ((g.over n x).trans (h.over n x).symm) ((h.over n x).trans (k.over n x).symm)
  zero_add g := QuillenCochain.ext <| funext fun n ↦ ContinuousMap.ext fun x ↦ by
    change N.add (N.zero.app n (q.app n x)) _ = _; rw [← g.over]; exact N.zero_add _
  add_zero g := QuillenCochain.ext <| funext fun n ↦ ContinuousMap.ext fun x ↦ by
    change N.add _ (N.zero.app n (q.app n x)) = _
    rw [N.add_comm _ _ ((g.over n x).trans (N.p_zero n _).symm), ← g.over]; exact N.zero_add _
  add_comm g h := QuillenCochain.ext <| funext fun n ↦ ContinuousMap.ext fun x ↦
    N.add_comm _ _ ((g.over n x).trans (h.over n x).symm)
  neg_add_cancel g := QuillenCochain.ext <| funext fun n ↦ ContinuousMap.ext fun x ↦ by
    change N.add (N.neg.app n _) _ = N.zero.app n (q.app n x); rw [N.neg_add_cancel, g.over]
  nsmul := nsmulRec
  zsmul := zsmulRec

end QuillenCochain

/-- The *cosimplicial abelian group* `[m] ↦ Hom_{oper/B}(C_m, N)` of a simplicial operad `C` over
`B`, cofaces precomposition with the faces of `C`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §23.1, unnumbered.
Catalogue: ht-def-quillen-cohomology. -/
noncomputable def quillenCochains {B : UnreducedOperad.{u}} (C : SimplicialOperad.{u})
    (q : ∀ m, (C.level m).Hom B)
    (hq : ∀ {m m'} (θ : m ⟶ m') n x, (q m').app n ((C.map θ).app n x) = (q m).app n x)
    (N : B.CoefficientSystem) : CosimplicialObject AddCommGrpCat.{u} where
  obj m := AddCommGrpCat.of (QuillenCochain (C.level (op m)) N (q (op m)))
  map θ := AddCommGrpCat.ofHom
    { toFun g := ⟨(C.map θ.op).comp g.toHom, fun n x ↦ (g.over n _).trans (hq θ.op n x)⟩
      map_zero' := QuillenCochain.ext <| funext fun n ↦ ContinuousMap.ext fun x ↦
        congrArg (N.zero.app n) (hq θ.op n x)
      map_add' _ _ := rfl }
  map_id m := by
    ext g n x
    exact congrArg (g.app n) (C.map_id _ n x)
  map_comp θ θ' := by
    ext g n x
    exact congrArg (g.app n) (C.map_comp θ'.op θ.op n x)

/-- A *cofibrant resolution* of a discrete operad `A`: a simplicial operad levelwise free on
`Σ`-free generators closed under degeneracies (free from the initial operad) with a weak
equivalence `π : C_• → A` to the constant simplicial operad.
See more: Rezk, Notes on the Hopkins–Miller theorem, §23.1, unnumbered.
Catalogue: ht-def-quillen-cohomology. -/
structure CofibrantResolution (A : UnreducedOperad.{u}) [∀ n, DiscreteTopology (A.ops n)] where
  res : SimplicialOperad.{u}
  π : res ⟶ ⟨fun _ ↦ A, fun _ _ ↦ inferInstance, fun _ ↦ ⟨fun _ ↦ .id _, rfl, fun _ _ ↦ rfl,
    fun _ _ _ ↦ rfl⟩, fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
  weakEquivalence_π : weakEquivalences SimplicialOperad.{u} π
  gens : ∀ m k, Set ((res.level m).ops k)
  isFreeGenerators : res.IsFreeGenerators gens
  isFree : ∀ m (D : UnreducedOperad.{u}) (h : ∀ k, gens m k → D.ops k),
    (∀ k (σ : Equiv.Perm (Fin k)) (x y : gens m k),
      y.1 = (res.level m).relabel σ x → h k y = D.relabel σ (h k x)) →
    ∃! φ : (res.level m).Hom D, ∀ k (x : gens m k), φ.app k x = h k x

/-- *Quillen cohomology* `Hˢ(A, N) = Hˢ(Hom_{oper/B}(C_•, N))` of a discrete operad `A → B` with
coefficients in `N → B`, via the alternating coface complex of the cosimplicial group of cochains.
See more: Rezk, Notes on the Hopkins–Miller theorem, §23.1, unnumbered.
Catalogue: ht-def-quillen-cohomology. -/
noncomputable def quillenCohomology {A B : UnreducedOperad.{u}} [∀ n, DiscreteTopology (A.ops n)]
    (f : A.Hom B) (r : A.CofibrantResolution) (N : B.CoefficientSystem) (s : ℕ) :
    AddCommGrpCat.{u} :=
  ((AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{u}).obj
    (quillenCochains r.res (fun m ↦ (r.π.app m).comp f)
      (fun θ n x ↦ congrArg (f.app n) (r.π.naturality θ n x)) N)).homology s

end UnreducedOperad
