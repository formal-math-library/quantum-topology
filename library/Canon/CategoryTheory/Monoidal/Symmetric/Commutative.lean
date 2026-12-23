import Canon.AlgebraicTopology.KTheory.Twisted
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Analysis.Complex.Circle
import Mathlib.CategoryTheory.Monoidal.CommMon_
import Mathlib.CategoryTheory.Triangulated.Generators
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Topology.ContinuousMap.Star

universe u

open CategoryTheory
open scoped TensorProduct

namespace CochainComplex

/-- The total group `⨁ₖ Cᵏ` of a cochain complex of abelian groups.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §2, unnumbered, p. 22.
Catalogue: qt-def-e-algebra. -/
abbrev Total (C : CochainComplex (ModuleCat.{u} ℤ) ℤ) : Type u := DirectSum ℤ fun k => C.X k

/-- The total differential `⨁ₖ dᵏ` of `⨁ₖ Cᵏ`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §2, unnumbered, p. 22.
Catalogue: qt-def-e-algebra. -/
noncomputable def Total.d (C : CochainComplex (ModuleCat.{u} ℤ) ℤ) : C.Total →+ C.Total :=
  DirectSum.toAddMonoid fun k =>
    (DirectSum.of (fun k => C.X k) (k + 1)).comp (C.d k (k + 1)).hom.toAddMonoidHom

/-- The map of total groups induced by a chain map.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §2, unnumbered, p. 22.
Catalogue: qt-def-e-algebra. -/
noncomputable def Total.map {C D : CochainComplex (ModuleCat.{u} ℤ) ℤ} (f : C ⟶ D) :
    C.Total →+ D.Total :=
  DirectSum.map fun k => (f.f k).hom.toAddMonoidHom

end CochainComplex

open CochainComplex (Total)

/-- The Koszul sign of reordering `c₀ ⊗ ⋯ ⊗ cₙ₋₁` (degrees `k`) as `c_{σ 0} ⊗ ⋯ ⊗ c_{σ(n-1)}`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §2, unnumbered, p. 22.
Catalogue: qt-def-e-algebra. -/
def Equiv.Perm.koszulSign {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n → ℤ) : ℤˣ :=
  Int.negOnePow (∑ p, ∑ q, if p < q ∧ σ q < σ p then k (σ p) * k (σ q) else 0)

/-- Inputs of `x ∘ᵢ y` (`x` of arity `m`, `y` of arity `k`): input `j ≠ i` of `x` sits at `j`
(`j < i`) or `j + k - 1`, input `l` of `y` at `i + l`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §2, unnumbered, p. 22.
Catalogue: qt-def-e-algebra. -/
def Fin.insertPos {m : ℕ} (k : ℕ) (i : Fin m) : {j : Fin m // j ≠ i} ⊕ Fin k → Fin (m + k - 1)
  | .inl j => if h : (j : ℕ) < i then ⟨j, by have : (i : ℕ) < m := i.2; omega⟩ else
      ⟨j + k - 1, by
        have h1 : (j : ℕ) < m := j.1.2
        have h2 : (j : ℕ) ≠ i := fun e => j.2 (Fin.ext e)
        omega⟩
  | .inr l => ⟨i + l, by have := i.2; have := l.2; omega⟩

/-- A dg operad over `ℤ`: cochain complexes `O(n)`, functorial in bijections `Fin m ≃ Fin n`
(the `Σₙ`-actions), with a unit `1 ∈ O(1)⁰` and biadditive insertions `∘ᵢ` of degree `0`
satisfying Leibniz, unit, sequential and (Koszul-signed) parallel associativity, equivariance.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §2, unnumbered, p. 22.
Catalogue: qt-def-e-algebra. -/
structure DGOperad where
  /-- The complex `O(n)` of `n`-ary operations. -/
  ops : ℕ → CochainComplex (ModuleCat.{u} ℤ) ℤ
  /-- Relabelling the inputs along a bijection. -/
  relabel {m n : ℕ} (e : Fin m ≃ Fin n) : ops m ⟶ ops n
  relabel_refl (n : ℕ) : relabel (Equiv.refl (Fin n)) = 𝟙 _
  relabel_trans {l m n : ℕ} (e : Fin l ≃ Fin m) (e' : Fin m ≃ Fin n) :
    relabel (e.trans e') = relabel e ≫ relabel e'
  /-- The insertion `x ∘ᵢ y` of `y` into the `i`-th input of `x`. -/
  comp {m k : ℕ} (i : Fin m) : (ops m).Total →+ (ops k).Total →+ (ops (m + k - 1)).Total
  comp_of {m k : ℕ} (i : Fin m) (a b : ℤ) (x : (ops m).X a) (y : (ops k).X b) :
    ∃ z, comp i (.of _ a x) (.of _ b y) = .of _ (a + b) z
  d_comp {m k : ℕ} (i : Fin m) (a : ℤ) (x : (ops m).X a) (y : (ops k).Total) :
    Total.d _ (comp i (.of _ a x) y) =
      comp i (Total.d _ (.of _ a x)) y + (a.negOnePow : ℤ) • comp i (.of _ a x) (Total.d _ y)
  /-- The unit `1 ∈ O(1)⁰`. -/
  unit : (ops 1).X 0
  d_unit : ((ops 1).d 0 1).hom unit = 0
  unit_comp {k : ℕ} (x : (ops k).Total) :
    comp (0 : Fin 1) (.of _ 0 unit) x = Total.map (relabel (finCongr (by omega))) x
  comp_unit {m : ℕ} (i : Fin m) (x : (ops m).Total) :
    comp (k := 1) i x (.of _ 0 unit) = Total.map (relabel (finCongr (by omega))) x
  comp_assoc {m k l : ℕ} (i : Fin m) (j : Fin k) (x : (ops m).Total) (y : (ops k).Total)
    (z : (ops l).Total) :
    comp ⟨i + j, by have := i.2; have := j.2; omega⟩ (comp i x y) z =
      Total.map (relabel (finCongr (by have := i.2; have := j.2; omega))) (comp i x (comp j y z))
  comp_comm {m k l : ℕ} (i i' : Fin m) (hii' : (i : ℕ) < i') (x : (ops m).Total) (b c : ℤ)
    (y : (ops k).X b) (z : (ops l).X c) :
    comp ⟨i' + k - 1, by have := i'.2; omega⟩ (comp i x (.of _ b y)) (.of _ c z) =
      ((b * c).negOnePow : ℤ) • Total.map (relabel (finCongr (by have := i'.2; omega)))
        (comp ⟨i, by have := i'.2; omega⟩ (comp i' x (.of _ c z)) (.of _ b y))
  relabel_comp {m k : ℕ} (i : Fin m) (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin k))
    (e : Equiv.Perm (Fin (m + k - 1))) (he : ∀ s, e (Fin.insertPos k i s) = Fin.insertPos k (σ i)
      (Sum.map (fun j : {j : Fin m // j ≠ i} =>
        (⟨σ j, fun h => j.2 (σ.injective h)⟩ : {j : Fin m // j ≠ σ i})) τ s))
    (x : (ops m).Total) (y : (ops k).Total) :
    comp (σ i) (Total.map (relabel σ) x) (Total.map (relabel τ) y) =
      Total.map (relabel e) (comp i x y)

namespace DGOperad

variable (O : DGOperad.{u})

/-- `O` is Σ-free: each `O(n)ᵃ` has a `ℤ`-basis permuted freely by the relabellings `σ ∈ Σₙ`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §2, unnumbered, p. 22.
Catalogue: qt-def-e-algebra. -/
def IsSigmaFree : Prop :=
  ∀ (n : ℕ) (a : ℤ), ∃ (ι : Type u) (act : Equiv.Perm (Fin n) → ι → ι)
    (b : Module.Basis ι ℤ ((O.ops n).X a)), (∀ σ i, act σ i = i → σ = 1) ∧
      ∀ σ i, ((O.relabel σ).f a).hom (b i) = b (act σ i)

/-- An augmentation `O → Com` which is a quasi-isomorphism: an invariant operad map
`O(n) → ℤ` (concentrated in degree `0`), onto `H⁰`, with `Hᵃ(O(n)) = 0` for `a ≠ 0` and
`H⁰(O(n)) ≅ ℤ`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §2, unnumbered, p. 22.
Catalogue: qt-def-e-algebra. -/
structure Augmentation where
  /-- The augmentation `O(n) → ℤ`. -/
  aug (n : ℕ) : (O.ops n).Total →+ ℤ
  aug_of_ne {n : ℕ} (a : ℤ) (ha : a ≠ 0) (x : (O.ops n).X a) : aug n (.of _ a x) = 0
  aug_d {n : ℕ} (x : (O.ops n).Total) : aug n (Total.d _ x) = 0
  aug_relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : (O.ops n).Total) :
    aug n (Total.map (O.relabel σ) x) = aug n x
  aug_unit : aug 1 (.of _ 0 O.unit) = 1
  aug_comp {m k : ℕ} (i : Fin m) (x : (O.ops m).Total) (y : (O.ops k).Total) :
    aug (m + k - 1) (O.comp i x y) = aug m x * aug k y
  aug_surj (n : ℕ) : ∃ x : (O.ops n).X 0, ((O.ops n).d 0 1).hom x = 0 ∧ aug n (.of _ 0 x) = 1
  exact {n : ℕ} (a : ℤ) (x : (O.ops n).X a) (hx : ((O.ops n).d a (a + 1)).hom x = 0)
    (hε : aug n (.of _ a x) = 0) : ∃ y : (O.ops n).X (a - 1), ((O.ops n).d (a - 1) a).hom y = x

/-- An E∞ operad: Σ-free, zero in positive degrees and augmented quasi-isomorphically over `Com`,
so that each `O(n)` is a free resolution of the trivial `ℤ[Σₙ]`-module `ℤ`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §2, unnumbered, p. 22.
Catalogue: qt-def-e-algebra. -/
def IsEInfinity : Prop :=
  O.IsSigmaFree ∧ (∀ (n : ℕ) (a : ℤ), 0 < a → Subsingleton ((O.ops n).X a)) ∧
    Nonempty O.Augmentation

/-- An algebra over `O`: a cochain complex `C` and multilinear operations `θ(x)` on `⨁ₖ Cᵏ`,
of degree `|x|`, chain maps, unital, equivariant and compatible with `∘ᵢ` up to Koszul signs.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §2, unnumbered, p. 22.
Catalogue: qt-def-e-algebra. -/
structure Algebra where
  /-- The underlying cochain complex. -/
  C : CochainComplex (ModuleCat.{u} ℤ) ℤ
  /-- The action `θ`. -/
  act {n : ℕ} : (O.ops n).Total →+ MultilinearMap ℤ (fun _ : Fin n => C.Total) C.Total
  act_of {n : ℕ} (a : ℤ) (x : (O.ops n).X a) (k : Fin n → ℤ) (c : ∀ p, C.X (k p)) :
    ∃ z, act (.of _ a x) (fun p => .of _ (k p) (c p)) = .of _ (a + ∑ p, k p) z
  d_act {n : ℕ} (a : ℤ) (x : (O.ops n).X a) (k : Fin n → ℤ) (c : ∀ p, C.X (k p)) :
    Total.d C (act (.of _ a x) (fun p => .of _ (k p) (c p))) =
      act (Total.d _ (.of _ a x)) (fun p => .of _ (k p) (c p)) + (a.negOnePow : ℤ) •
        ∑ p, ((∑ q ∈ Finset.univ.filter (· < p), k q).negOnePow : ℤ) • act (.of _ a x)
          (Function.update (fun p => .of _ (k p) (c p)) p (Total.d C (.of _ (k p) (c p))))
  act_unit (c : Fin 1 → C.Total) : act (.of _ 0 O.unit) c = c 0
  act_relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : (O.ops n).Total) (k : Fin n → ℤ)
    (c : ∀ p, C.X (k p)) : act (Total.map (O.relabel σ) x) (fun p => .of _ (k p) (c p)) =
      (σ.koszulSign k : ℤ) • act x (fun p => .of _ (k (σ p)) (c (σ p)))
  act_comp {m l : ℕ} (i : Fin m) (x : (O.ops m).Total) (b : ℤ) (y : (O.ops l).X b)
    (k : Fin (m + l - 1) → ℤ) (c : ∀ p, C.X (k p)) :
    act (O.comp i x (.of _ b y)) (fun p => .of _ (k p) (c p)) =
      ((b * ∑ p ∈ Finset.univ.filter (fun p : Fin _ => (p : ℕ) < i), k p).negOnePow : ℤ) •
        act x (fun j => if h : j = i then
          act (.of _ b y) (fun r => .of _ _ (c (Fin.insertPos l i (.inr r))))
          else .of _ _ (c (Fin.insertPos l i (.inl ⟨j, h⟩))))

namespace Algebra

variable {O}

/-- A morphism of algebras over `O`: a chain map `f : C → C'` with `f ∘ θ(x) = θ'(x) ∘ f^{⊗n}` for
every operation `x ∈ O(n)`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §2, unnumbered, p. 22.
Catalogue: qt-def-e-algebra. -/
@[ext]
structure Hom (A B : O.Algebra) where
  /-- The underlying chain map. -/
  f : A.C ⟶ B.C
  map_act {n : ℕ} (x : (O.ops n).Total) (c : Fin n → A.C.Total) :
    Total.map f (A.act x c) = B.act x fun p => Total.map f (c p)

/-- The composite of morphisms of algebras over `O`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §2, unnumbered, p. 22.
Catalogue: qt-def-e-algebra. -/
def Hom.comp {A B D : O.Algebra} (φ : Hom A B) (ψ : Hom B D) : Hom A D where
  f := φ.f ≫ ψ.f
  map_act x c := by
    have h (C₁ C₂ C₃ : CochainComplex (ModuleCat.{u} ℤ) ℤ) (g₁ : C₁ ⟶ C₂) (g₂ : C₂ ⟶ C₃)
        (t : C₁.Total) : Total.map (g₁ ≫ g₂) t = Total.map g₂ (Total.map g₁ t) := by
      induction t using DirectSum.induction_on with
      | zero => simp only [map_zero]
      | of k v =>
        simp only [Total.map, HomologicalComplex.comp_f, ModuleCat.hom_comp, DirectSum.map_of,
          LinearMap.toAddMonoidHom_coe, LinearMap.coe_comp, Function.comp_apply]
      | add s t hs ht => rw [map_add, hs, ht, map_add, map_add]
    simp only [h, φ.map_act, ψ.map_act]

/-- The category of algebras over `O` (for an E∞ operad `O`, of E∞-algebras over `O`).
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §2, unnumbered, p. 22.
Catalogue: qt-def-e-algebra. -/
instance : Category O.Algebra where
  Hom := Hom
  id A :=
    { f := 𝟙 A.C
      map_act := fun x c => by
        have h (t : A.C.Total) : Total.map (𝟙 A.C) t = t := by
          induction t using DirectSum.induction_on with
          | zero => exact map_zero _
          | of k v =>
            simp only [Total.map, HomologicalComplex.id_f, ModuleCat.hom_id, DirectSum.map_of,
              LinearMap.toAddMonoidHom_coe, LinearMap.id_coe, id_eq]
          | add s t hs ht => rw [map_add, hs, ht]
        simp only [h] }
  comp := Hom.comp
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

end Algebra

end DGOperad

/-- An E∞-algebra over `ℤ`: a cochain complex with an action of an E∞ operad (a multiplication
associative and commutative up to coherent higher homotopies).
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §2, unnumbered, p. 22.
Catalogue: qt-def-e-algebra. -/
structure EInfinityAlgebra where
  /-- The E∞ operad acting. -/
  operad : DGOperad.{u}
  isEInfinity : operad.IsEInfinity
  /-- The cochain complex with its action. -/
  toAlgebra : operad.Algebra

namespace CategoryTheory

variable {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]

/-- The free commutative monoid object on `V` in a symmetric monoidal 1-category: a commutative
monoid object `Sym(V)` with `ι : V → Sym(V)` through which every `V → B` into a commutative
monoid `B` factors uniquely by a monoid map. This is only the discrete (1-categorical) case of
the source's `Sym(V)`, which is defined for a symmetric monoidal ∞-category.
Not claimed: that this is the source's `Sym(V)` for a symmetric monoidal ∞-category, nor that it
is the free E∞-algebra on `V`.
See more: Ayala–Francis, Factorization homology of topological manifolds, §1, Notation (unnumbered)
(auxiliary; the printed notion is `SSet.SymmetricMonoidalInfinityCategory.FreeComAlg`).
Catalogue: qt-not-free-commutative-algebra-free-e-algebra. -/
structure FreeCommMon (V : C) where
  /-- The commutative monoid `Sym(V)`. -/
  obj : CommMon C
  /-- The generating map `V → Sym(V)`. -/
  ι : V ⟶ obj.X
  /-- The monoid map extending `f`. -/
  lift {B : CommMon C} (f : V ⟶ B.X) : obj ⟶ B
  ι_lift {B : CommMon C} (f : V ⟶ B.X) : ι ≫ (lift f).hom.hom = f
  lift_unique {B : CommMon C} (f : V ⟶ B.X) (g : obj ⟶ B) (hg : ι ≫ g.hom.hom = f) : g = lift f

end CategoryTheory

namespace KTheory

variable {R S : Type u} [CommRing R] [CommRing S]

/-- Base change `M ↦ S ⊗_R M` of finitely generated projective modules along `f : R → S`.
See more: Teleman, Five lectures on topological field theory, §2.13, unnumbered (Remark 2.13).
Catalogue: qt-def-odd-k-theory. -/
noncomputable abbrev FGProj.baseChange (f : R →+* S) (M : FGProj R) : FGProj S :=
  letI := f.toAlgebra
  haveI := M.2.1
  haveI := M.2.2
  ⟨ModuleCat.of S (S ⊗[R] M.1), inferInstance, inferInstance⟩

/-- The map `K₀ R → K₀ S` induced by base change (pull-back of bundles for `C(-, ℂ)`).
See more: Teleman, Five lectures on topological field theory, §2.13, unnumbered (Remark 2.13).
Catalogue: qt-def-odd-k-theory. -/
noncomputable def K0.map (f : R →+* S) : K0 R →+ K0 S :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift fun M => K0.cls (FGProj.baseChange f M)) <| by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨L, M, N, ⟨e⟩, rfl⟩
    let _ : Algebra R S := f.toAlgebra
    simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, FreeAbelianGroup.lift_apply_of,
      K0.cls]
    rw [← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff]
    exact AddSubgroup.subset_closure ⟨_, _, _,
      ⟨(LinearEquiv.baseChange R S _ _ e).trans (TensorProduct.prodRight R S S _ _)⟩, rfl⟩

/-- Odd K-theory `K¹(X) := K⁰(S¹ × X, X)`: the kernel of restriction `K⁰(S¹ × X) → K⁰(X)` along
`x ↦ (1, x)` (relative K-theory of a retract pair).
See more: Teleman, Five lectures on topological field theory, §2.13, unnumbered (Remark 2.13).
Catalogue: qt-def-odd-k-theory. -/
noncomputable def TopologicalK1 (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    AddSubgroup (TopologicalK0 (Circle × X)) :=
  (K0.map (ContinuousMap.compStarAlgHom' ℂ ℂ (ContinuousMap.prodMk
    (ContinuousMap.const X (1 : Circle)) (ContinuousMap.id X))).toAlgHom.toRingHom).ker

end KTheory

namespace CategoryTheory.Pretriangulated

variable (C : Type*) [Category C] [Limits.HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- A semi-orthogonal decomposition `C = ⟨C₀, …, Cₙ₋₁⟩`: thick triangulated subcategories with
`Hom(Cⱼ, Cᵢ) = 0` for `i < j`, generating `C`.
See more: Webster, Knot invariants and higher representation theory, p. 69, prose before Prop. 6.20.
Catalogue: qt-def-mutation-of-a-semi-orthogonal-decomposition-by-a-permutation. -/
structure SemiOrthogonalDecomposition (n : ℕ) where
  /-- The pieces. -/
  piece : Fin n → ObjectProperty C
  isTriangulated (i : Fin n) : (piece i).IsTriangulated
  isStableUnderRetracts (i : Fin n) : (piece i).IsStableUnderRetracts
  hom_eq_zero {i j : Fin n} (hij : i < j) {X Y : C} (hX : piece j X) (hY : piece i Y)
    (f : X ⟶ Y) : f = 0
  generates : (⨆ i, piece i).triangEnvelope = ⊤

variable {C}

/-- `𝒜'` is the mutation of `𝒜` by `σ`: for every `j`, `⟨𝒜ᵢ : i ≥ j⟩ = ⟨𝒜'_{σ i} : i ≥ j⟩`.
See more: Webster, Knot invariants and higher representation theory, p. 69, prose before Prop. 6.20.
Catalogue: qt-def-mutation-of-a-semi-orthogonal-decomposition-by-a-permutation. -/
def SemiOrthogonalDecomposition.IsMutationOf {n : ℕ} (𝒜' 𝒜 : SemiOrthogonalDecomposition C n)
    (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ j : Fin n, (⨆ (i : Fin n) (_ : j ≤ i), 𝒜.piece i).triangEnvelope =
    (⨆ (i : Fin n) (_ : j ≤ i), 𝒜'.piece (σ i)).triangEnvelope

end CategoryTheory.Pretriangulated
