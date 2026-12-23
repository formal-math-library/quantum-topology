import Canon.Algebra.BigOperators.Fin
import Canon.Algebra.BigOperators.Fin.Lemmas
import Canon.AlgebraicTopology.Operad.Monad
import Canon.Combinatorics.Associahedron
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Homotopy.HSpaces
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Operads over discrete operads, `E∞` operads, and operads without symmetric groups

The source is May, *The Geometry of Iterated Loop Spaces*, §3.

* `Operad.OverDiscrete` is an operad equipped with a morphism to a discrete operad that induces
  bijections on path components. Products of operads are `Operad.prod`, and products relative to a
  fixed discrete operad are `Operad.fibredProd`.
* `Operad.IsEInfinity` says that all spaces of an operad are contractible and Hausdorff and that the
  symmetric groups act freely on them.
* `NonSigmaOperad` is what remains of an operad once permutations are dropped
  (`Operad.toNonSigma`). Its algebras are treated too, and with them `A∞` operads.
* `AInfinitySpace` is a path connected H-space whose product is associative up to all higher
  homotopies, these being parametrised by the associahedra `ComplementaryLemmas.StasheffAssociahedron`.

Composition in an operad numbers the letters one block after another, by `finSigmaFinEquiv`. Every
re-indexing occurring in the unit and associativity laws respects that numbering and is therefore a
cast (`Operad.comp_assoc_equiv`), which is why the laws survive without permutations.
-/

universe u v w

open scoped BigOperators Topology

namespace Operad.Data

/-- A morphism of the data of operads: continuous maps in every arity compatible with unit,
re-indexing and composition. -/
structure Hom
    (C : Operad.Data.{u})
    (D : Operad.Data.{v}) where
  /-- The map in each arity. -/
  app (n : ℕ) : C(C.ops n, D.ops n)
  /-- The unit goes to the unit. -/
  map_one :
    app 1 C.one = D.one
  /-- The maps are equivariant. -/
  map_relabel : ∀ {r s : ℕ} (σ : Fin r ≃ Fin s) (x : C.ops r),
    app s (C.relabel σ x) = D.relabel σ (app r x)
  /-- The maps commute with composition. -/
  map_comp : ∀ {k : ℕ} (ns : Fin k → ℕ) (a : C.ops k) (y : ∀ s, C.ops (ns s)),
    app _ (C.comp ns a y) = D.comp ns (app k a) fun s => app (ns s) (y s)

variable {C : Operad.Data.{u}} {Q : Operad.Data.{v}} (φ : Hom C Q)

/-- The map on path components in arity `n`. -/
def Hom.pi0 (r : ℕ) :
    ZerothHomotopy (C.ops r) → ZerothHomotopy (Q.ops r) :=
  Quotient.map' (φ.app r) fun _ _ γ => γ.map (φ.app r).continuous

/-- The morphism to the commutative operad. -/
def toComm (R : Operad.Data.{u}) : Hom R Operad.comm.toData where
  app _ := .const _ PUnit.unit
  map_one := rfl
  map_relabel _ _ := rfl
  map_comp _ _ _ := rfl

/-- In each arity the map is a homotopy equivalence. -/
def Hom.IsLocalEquiv : Prop :=
  ∀ r, (φ.app r).IsHomotopyEquiv

/-- In each arity the map has a homotopy inverse such that the inverse and both homotopies are
equivariant for the symmetric group. -/
def Hom.IsLocalSigmaEquiv : Prop :=
  ∀ r, ∃ ψ : C(Q.ops r, C.ops r),
    (∀ (σ : Equiv.Perm (Fin r)) y, ψ (Q.relabel σ y) = C.relabel σ (ψ y)) ∧
    (ψ.comp (φ.app r)).HomotopicWith (.id _) (fun h => ∀ (σ : Equiv.Perm (Fin r)) x,
      h (C.relabel σ x) = C.relabel σ (h x)) ∧
    ((φ.app r).comp ψ).HomotopicWith (.id _) (fun h => ∀ (σ : Equiv.Perm (Fin r)) y,
      h (Q.relabel σ y) = Q.relabel σ (h y))

/-- Every space of the operad is path connected with vanishing homotopy groups up to degree
`n`. -/
def IsLocallyNConnected (R : Operad.Data.{u}) (bound : ℕ) :
    Prop :=
  ∀ r, PathConnectedSpace (R.ops r) ∧ ∀ d, 1 ≤ d → d ≤ bound →
    ∀ x : R.ops r, Subsingleton (π_ d (R.ops r) x)

end Operad.Data

namespace Operad

open Operad.Data

/-! ### Algebras with the base point bundled -/

/-- An algebra over an operad together with its base point. -/
structure UnbasedAlgebra
    (C : Operad.{u}) (X : Type w)
    [TopologicalSpace X] where
  /-- The base point. -/
  base :
    X
  /-- The action on the space pointed at `base`. -/
  toAlgebra :
    C.Algebra X base

namespace UnbasedAlgebra

variable {P : Operad.{u}} {X : Type w}
variable [TopologicalSpace X] (θ : P.UnbasedAlgebra X)

/-- The action of an operation. -/
abbrev act {n : ℕ} :
    P.ops n → (Fin n → X) → X :=
  θ.toAlgebra.act

/-- The action is jointly continuous. -/
theorem continuous_act (r : ℕ) : Continuous fun x : P.ops r × (Fin r → X) => θ.act x.1 x.2 := by
  exact θ.toAlgebra.continuous_act r

/-- The nullary operation gives the base point. -/
theorem act_zero : θ.act (default : P.ops 0) Fin.elim0 = θ.base := by
  refine θ.toAlgebra.act_zero

/-- The unit operation returns its argument. -/
theorem act_one (z : Fin 1 → X) : θ.act P.one z = z 0 := by
  exact θ.toAlgebra.act_one z

/-- A composite operation acts by the composite action. -/
theorem act_comp {r : ℕ} (ns : Fin r → ℕ)
    (a : P.ops r) (b : ∀ s, P.ops (ns s)) (z : Fin (∑ s, ns s) → X) :
    θ.act (P.comp ns a b) z =
      θ.act a fun s => θ.act (b s) fun t => z (finSigmaFinEquiv ⟨s, t⟩) := by
  exact θ.toAlgebra.act_comp ns a b z

/-- A re-indexed operation acts on the re-indexed arguments. -/
theorem act_relabel {r s : ℕ} (σ : Fin r ≃ Fin s)
    (a : P.ops r) (z : Fin s → X) :
    θ.act (P.relabel σ a) z = θ.act a (z ∘ σ) := by
  exact θ.toAlgebra.act_relabel σ a z

end UnbasedAlgebra

/-! ### Operads over a discrete operad, and products -/

/-- An operad over the discrete operad `D`: a morphism to `D` bijective on path components. -/
structure OverDiscrete
    (M : Operad.Data.{v})
    [∀ r, DiscreteTopology (M.ops r)] where
  /-- The operad. -/
  op : Operad.{u}
  /-- The augmentation. -/
  aug : Operad.Data.Hom op.toData M
  /-- The augmentation identifies the components with the points of `D`. -/
  pi0_bijective (r : ℕ) : Function.Bijective (aug.pi0 r)

/-- A morphism of operads over `D` commutes with the augmentations. -/
structure OverDiscrete.Hom {D : Operad.Data.{v}}
    [∀ r, DiscreteTopology (D.ops r)] (A B : OverDiscrete.{u} D) where
  /-- The underlying morphism. -/
  hom :
    Operad.Data.Hom A.op.toData B.op.toData
  /-- The triangle over `D` commutes. -/
  aug_comp : ∀ r x, B.aug.app r (hom.app r x) = A.aug.app r x

/-- The product of two operads, formed arity by arity. -/
def prod (C : Operad.{u}) (Q : Operad.{u}) :
    Operad.{u} where
  ops r := C.ops r × Q.ops r
  uniqueZero := { default := (default, default), uniq := fun _ => Subsingleton.elim _ _ }
  one := (C.one, Q.one)
  relabel σ :=
    Prod.map (C.relabel σ) (Q.relabel σ)
  comp ns x y := (C.comp ns x.1 fun s => (y s).1, Q.comp ns x.2 fun s => (y s).2)
  continuous_relabel σ := (C.continuous_relabel σ).prodMap (Q.continuous_relabel σ)
  continuous_comp ns :=
    ((C.continuous_comp ns).comp <|
        continuous_fst.prodMap <| .piMap fun _ => continuous_fst).prodMk <|
      (Q.continuous_comp ns).comp <|
        continuous_snd.prodMap <| .piMap fun _ => continuous_snd
  relabel_refl x := Prod.ext (C.relabel_refl x.1) (Q.relabel_refl x.2)
  relabel_trans σ ρ x := Prod.ext (C.relabel_trans σ ρ x.1) (Q.relabel_trans σ ρ x.2)
  one_comp x := Prod.ext (C.one_comp x.1) (Q.one_comp x.2)
  comp_one x := Prod.ext (C.comp_one x.1) (Q.comp_one x.2)
  comp_assoc ns ms x y z := Prod.ext
    (C.comp_assoc ns ms x.1 (fun s => (y s).1) fun t => (z t).1)
    (Q.comp_assoc ns ms x.2 (fun s => (y s).2) fun t => (z t).2)
  comp_relabel_left σ ns x y := Prod.ext
    (C.comp_relabel_left σ ns x.1 fun s => (y s).1)
    (Q.comp_relabel_left σ ns x.2 fun s => (y s).2)
  comp_relabel_right ns ns' ρ x y := Prod.ext
    (C.comp_relabel_right ns ns' ρ x.1 fun s => (y s).1)
    (Q.comp_relabel_right ns ns' ρ x.2 fun s => (y s).2)

/-- The first projection of a product. -/
def prodFst (P Q : Operad.{u}) :
    Operad.Data.Hom (P.prod Q).toData P.toData where
  app r := (ContinuousMap.fst : C(P.ops r × Q.ops r, P.ops r))
  map_one := rfl
  map_relabel _ _ := rfl
  map_comp _ _ _ := rfl

/-- The second projection of a product. -/
def prodSnd (P Q : Operad.{u}) :
    Operad.Data.Hom (P.prod Q).toData Q.toData where
  app r := (ContinuousMap.snd : C(P.ops r × Q.ops r, Q.ops r))
  map_one := rfl
  map_relabel _ _ := rfl
  map_comp _ _ _ := rfl

/-- The operations in a family of subspaces that contains the nullary operation and the unit and is
closed under re-indexing and composition form an operad. -/
def restrict (C : Operad.{u})
    (T : ∀ r, Set (C.ops r))
    (zero_mem : (default : C.ops 0) ∈ T 0) (one_mem : C.one ∈ T 1)
    (relabel_mem : ∀ {r s : ℕ} (σ : Fin r ≃ Fin s),
      Set.MapsTo (C.relabel σ) (T r) (T s))
    (comp_mem : ∀ {r : ℕ} (ns : Fin r → ℕ)
      (a : C.ops r) (b : ∀ s, C.ops (ns s)), a ∈ T r →
        (∀ s, b s ∈ T (ns s)) → C.comp ns a b ∈ T _) :
    Operad.{u} where
  ops r := T r
  uniqueZero :=
    { default := ⟨default, zero_mem⟩
      uniq := fun _ => Subsingleton.elim _ _ }
  one := ⟨C.one, one_mem⟩
  relabel σ :=
    Set.MapsTo.restrict _ _ _ <| relabel_mem σ
  comp ns x y := ⟨C.comp ns x fun s => y s, comp_mem ns _ _ x.2 fun s => (y s).2⟩
  continuous_relabel σ :=
    (C.continuous_relabel σ).restrict (relabel_mem σ)
  continuous_comp ns :=
    ((C.continuous_comp ns).comp <| continuous_subtype_val.prodMap <|
      .piMap fun _ => continuous_subtype_val).subtype_mk _
  relabel_refl x := Subtype.ext (C.relabel_refl x.1)
  relabel_trans σ ρ x := Subtype.ext (C.relabel_trans σ ρ x.1)
  one_comp x := Subtype.ext (C.one_comp x.1)
  comp_one x := Subtype.ext (C.comp_one x.1)
  comp_assoc ns ms x y z :=
    Subtype.ext (C.comp_assoc ns ms x.1 (fun s => (y s).1) fun t => (z t).1)
  comp_relabel_left σ ns x y := Subtype.ext (C.comp_relabel_left σ ns x.1 fun s => (y s).1)
  comp_relabel_right ns ns' ρ x y :=
    Subtype.ext (C.comp_relabel_right ns ns' ρ x.1 fun s => (y s).1)

variable {M : Operad.Data.{v}}
variable [∀ r, DiscreteTopology (M.ops r)] (U V : OverDiscrete.{u} M)

/-- The product over `D`: the pairs of operations with the same image in `D`. -/
def fibredProd : Operad.{u} :=
  (U.op.prod V.op).restrict (fun r => {x | U.aug.app r x.1 = V.aug.app r x.2})
    (Subsingleton.elim _ _)
    (U.aug.map_one.trans V.aug.map_one.symm)
    (fun σ x hx => (U.aug.map_relabel σ x.1).trans
      ((congrArg (M.relabel σ) hx).trans (V.aug.map_relabel σ x.2).symm))
    fun ns x _ hx hy => (U.aug.map_comp ns x.1 _).trans
      ((congrArg₂ (M.comp ns) hx (funext hy)).trans (V.aug.map_comp ns x.2 _).symm)

/-- The augmentation of the product over `D`, computed on the first factor. -/
def fibredProdAug :
    Operad.Data.Hom (fibredProd U V).toData M where
  app r := (U.aug.app r).comp <|
    (ContinuousMap.fst : C(U.op.ops r × V.op.ops r, U.op.ops r)).comp
      (ContinuousMap.mk Subtype.val continuous_subtype_val)
  map_one := U.aug.map_one
  map_relabel σ x := U.aug.map_relabel σ (Subtype.val x).1
  map_comp ns x _ := U.aug.map_comp ns (Subtype.val x).1 _

/-- An `E∞` operad: the symmetric groups act freely and every space of operations is contractible
and Hausdorff. May works with compactly generated Hausdorff spaces throughout; of these two standing
assumptions the second is a clause here, since without it a free action of `Σₙ` need not make
`C(n) → C(n)/Σₙ` a covering map, and the first is not asked. -/
structure IsEInfinity (C : Operad.{u}) : Prop where
  /-- The symmetric groups act freely. -/
  isSigmaFree : C.IsSigmaFree
  /-- Every space of operations is contractible. -/
  isLocalEquiv : (Operad.Data.toComm C.toData).IsLocalEquiv
  /-- Every space of operations is Hausdorff. -/
  t2Space : ∀ n, T2Space (C.ops n)

end Operad

/-- A space with an action of an `E∞` operad. -/
structure EInfinitySpace
    (X : Type u) [TopologicalSpace X] where
  /-- The operad. -/
  op : Operad.{u}
  /-- It is an `E∞` operad. -/
  isEInfinity : op.IsEInfinity
  /-- Its action. -/
  alg :
    op.UnbasedAlgebra X

/-! ### Operads without permutations -/

/-- Spaces of operations with a unit and a composition that is associative and unital, the equal
arities being identified by casts. -/
structure NonSigmaOperad :
    Type (u + 1) where
  /-- The space of `n`-ary operations. -/
  ops : ℕ → Type u
  [top : ∀ n : ℕ, TopologicalSpace (ops n)]
  /-- The unit operation. -/
  one : ops 1
  /-- The composition. -/
  comp {k : ℕ} (ns : Fin k → ℕ) :
    ops k → (∀ s, ops (ns s)) → ops (∑ s, ns s)
  /-- Composition is continuous. -/
  continuous_comp {r : ℕ} (ns : Fin r → ℕ) :
    Continuous fun x : ops r × (∀ s, ops (ns s)) =>
      comp ns x.1 x.2
  /-- The unit is a left unit. -/
  one_comp : ∀ {r : ℕ} (x : ops r), comp (fun _ : Fin 1 => r) one (fun _ => x) =
    cast (congrArg ops (Fin.sum_univ_one fun _ => r).symm) x
  /-- The unit is a right unit. -/
  comp_one : ∀ {r : ℕ} (x : ops r), comp (fun _ => 1) x (fun _ => one) =
    cast (congrArg ops ((Fin.sum_const r 1).trans ((smul_eq_mul r 1).trans (mul_one r))).symm) x
  /-- Composition is associative. -/
  comp_assoc : ∀ {r : ℕ} (ns : Fin r → ℕ) (ms : Fin (∑ s, ns s) → ℕ) (x : ops r)
    (y : ∀ s, ops (ns s)) (z : ∀ t, ops (ms t)),
    comp ms (comp ns x y) z =
      cast
        (congrArg ops <|
          (Fintype.sum_sigma fun q => ms (finSigmaFinEquiv q)).symm.trans <|
            Fintype.sum_equiv finSigmaFinEquiv _ ms fun _ => rfl)
        (comp (fun s => ∑ t, ms (finSigmaFinEquiv ⟨s, t⟩)) x fun s =>
          comp (fun t => ms (finSigmaFinEquiv ⟨s, t⟩)) (y s) fun t => z (finSigmaFinEquiv ⟨s, t⟩))

attribute [instance]
  NonSigmaOperad.top

namespace Operad

/-- `finSigmaFinEquiv` is increasing for the lexicographic order of the blocks. -/
theorem finSigmaFinEquiv_lt_of_lex {r : ℕ} {ns : Fin r → ℕ}
    {s t : Fin r} {x : Fin (ns s)} {y : Fin (ns t)}
    (hlex : s < t ∨ s = t ∧ (x : ℕ) < y) :
    finSigmaFinEquiv (⟨s, x⟩ : (q : Fin r) × Fin (ns q)) <
      finSigmaFinEquiv ⟨t, y⟩ := by
  rw [Fin.lt_def]
  rw [finSigmaFinEquiv_val, finSigmaFinEquiv_val]
  obtain hlt | ⟨rfl, hpos⟩ := hlex
  · -- the whole block of `s` is counted before the block of `t` starts
    have hblock : ∑ q ∈ Finset.range ((s : ℕ) + 1), Fin.extendByZero ns q
        ≤ ∑ q ∈ Finset.range (t : ℕ), Fin.extendByZero ns q :=
      Finset.sum_le_sum_of_subset (Finset.range_mono hlt)
    rw [Finset.sum_range_succ, Fin.extendByZero_val] at hblock
    have hx := x.isLt
    omega
  · omega

/-- An increasing bijection between standard finite sets is a cast. -/
theorem eq_finCongr_of_strictMono {p q : ℕ}
    (F : Fin p ≃ Fin q) (hpq : p = q)
    (hF : StrictMono F) :
    F = finCongr hpq := by
  subst hpq
  have hid : ⇑F = id :=
    (hF.range_inj strictMono_id).1 (F.range_eq_univ.trans Set.range_id.symm)
  exact Equiv.ext fun x => congrFun hid x

/-- The re-indexing in the left unit law is a cast. -/
theorem one_comp_equiv
    (r : ℕ) (hr : _) :
    (Equiv.uniqueSigma fun _ : Fin 1 => Fin r).symm.trans finSigmaFinEquiv = finCongr hr := by
  refine Fin.equiv_eq_finCongr _ hr fun x => ?_
  simp

/-- The re-indexing in the right unit law is a cast. -/
theorem comp_one_equiv
    (r : ℕ) (hr : _) :
    (Equiv.sigmaUnique (Fin r) fun _ => Fin 1).symm.trans finSigmaFinEquiv = finCongr hr := by
  refine Fin.equiv_eq_finCongr _ hr fun x => ?_
  simp [finSigmaFinEquiv_apply]

/-- The re-indexing in the associativity law is a cast: it preserves the lexicographic order of
block, place in the block and letter. -/
theorem comp_assoc_equiv
    {r : ℕ} (ns : Fin r → ℕ)
    (ms : Fin (∑ s, ns s) → ℕ) (hr : _) :
    (finSigmaFinEquiv
        (n := fun s => ∑ t, ms (finSigmaFinEquiv ⟨s, t⟩))).symm.trans
      ((Equiv.sigmaCongrRight fun s =>
          (finSigmaFinEquiv
            (n := fun t => ms (finSigmaFinEquiv ⟨s, t⟩))).symm).trans
        ((Equiv.sigmaAssoc fun s t =>
            Fin (ms (finSigmaFinEquiv ⟨s, t⟩))).symm.trans
          ((Equiv.sigmaCongrLeft
              (β := fun q => Fin (ms q)) finSigmaFinEquiv).trans
            finSigmaFinEquiv))) =
      finCongr hr := by
  -- the numbering also reflects the lexicographic order
  have lex : ∀ {q : ℕ} {f : Fin q → ℕ} {s t : Fin q} {x : Fin (f s)} {y : Fin (f t)},
      finSigmaFinEquiv (⟨s, x⟩ : (c : Fin q) × Fin (f c)) < finSigmaFinEquiv ⟨t, y⟩ →
        s < t ∨ s = t ∧ (x : ℕ) < y := by
    intro q f s t x y hlt
    obtain hst | rfl | hts := lt_trichotomy s t
    · exact Or.inl hst
    · obtain hxy | rfl | hyx := lt_trichotomy x y
      · exact Or.inr ⟨rfl, hxy⟩
      · exact (lt_irrefl _ hlt).elim
      · exact (lt_asymm hlt (finSigmaFinEquiv_lt_of_lex (.inr ⟨rfl, hyx⟩))).elim
    · exact (lt_asymm hlt (finSigmaFinEquiv_lt_of_lex (.inl hts))).elim
  refine eq_finCongr_of_strictMono _ hr ?_
  intro u v huv
  rcases finSigmaFinEquiv.surjective u with ⟨⟨s, u₁⟩, rfl⟩
  rcases finSigmaFinEquiv.surjective v with ⟨⟨s', v₁⟩, rfl⟩
  rcases finSigmaFinEquiv.surjective u₁ with ⟨⟨t, x⟩, rfl⟩
  rcases finSigmaFinEquiv.surjective v₁ with ⟨⟨t', x'⟩, rfl⟩
  simp only [Function.comp_apply, Equiv.coe_trans, Equiv.sigmaCongrRight_apply,
    Equiv.symm_apply_apply]
  change finSigmaFinEquiv ⟨finSigmaFinEquiv ⟨s, t⟩, x⟩
    < finSigmaFinEquiv ⟨finSigmaFinEquiv ⟨s', t'⟩, x'⟩
  refine finSigmaFinEquiv_lt_of_lex ?_
  obtain hs | ⟨rfl, hpos⟩ := lex huv
  · exact .inl (finSigmaFinEquiv_lt_of_lex (.inl hs))
  · have hplace := Fin.lt_def.2 hpos
    obtain ht | ⟨rfl, hx⟩ := lex hplace
    · exact .inl (finSigmaFinEquiv_lt_of_lex (.inr ⟨rfl, ht⟩))
    · exact .inr ⟨rfl, hx⟩

end Operad

/-- Forget the permutations of an operad. -/
def Operad.toNonSigma (P : Operad.{u}) :
    NonSigmaOperad.{u} :=
  have transport : ∀ {p q : ℕ} (e : p = q) (x : P.ops p),
      P.relabel (finCongr e) x =
        cast (congrArg P.ops e) x := by
    rintro p _ rfl x
    exact P.relabel_refl x
  { ops := P.ops
    one := P.one
    comp := P.comp
    continuous_comp := P.continuous_comp
    one_comp := fun {r} x => by
      refine (P.one_comp x).trans ?_
      rw [Operad.one_comp_equiv r (Fin.sum_univ_one fun _ => r).symm]
      exact transport _ x
    comp_one := fun {r} x => by
      refine (P.comp_one x).trans ?_
      rw [Operad.comp_one_equiv r
        ((Fin.sum_const r 1).trans <| (smul_eq_mul r 1).trans <| mul_one r).symm]
      exact transport _ x
    comp_assoc := fun ns ms x y z => by
      refine (P.comp_assoc ns ms x y z).trans ?_
      rw [Operad.comp_assoc_equiv ns ms
        ((Fintype.sum_sigma fun q => ms (finSigmaFinEquiv q)).symm.trans <|
          Fintype.sum_equiv finSigmaFinEquiv _ ms fun _ => rfl)]
      exact transport _ _ }

namespace NonSigmaOperad

/-- One operation in every arity. -/
def terminal :
    NonSigmaOperad.{u} where
  ops _ := PUnit.{u + 1}
  one := PUnit.unit
  comp _ _ _ := PUnit.unit
  continuous_comp := fun _ => continuous_const
  one_comp := fun _ => Subsingleton.elim _ _
  comp_one := fun _ => Subsingleton.elim _ _
  comp_assoc := fun _ _ _ _ _ => Subsingleton.elim _ _

/-- The identity permutations inside the associative operad. -/
def terminalToAssoc (r : ℕ) :
    terminal.{u}.ops r → Operad.associative.ops r :=
  fun _ => (1 : Equiv.Perm (Fin r))

/-- A morphism of operads without permutations. -/
structure Hom
    (P : NonSigmaOperad.{u})
    (Q : NonSigmaOperad.{v}) where
  /-- The map in each arity. -/
  app : ∀ r, C(P.ops r, Q.ops r)
  /-- The unit goes to the unit. -/
  map_one : app 1 P.one = Q.one
  /-- The maps commute with composition. -/
  map_comp : ∀ {r : ℕ} (ns : Fin r → ℕ) (x : P.ops r) (y : ∀ s, P.ops (ns s)),
    app _ (P.comp ns x y) = Q.comp ns (app r x) fun s => app (ns s) (y s)

/-- In the associative operad a composite of identities is the identity. -/
theorem associative_comp_one
    {r : ℕ} (ns : Fin r → ℕ) :
    Operad.associative.comp ns
      (1 : Operad.associative.ops r)
      (fun s => (1 : Operad.associative.ops (ns s))) = 1 := by
  let τ : Equiv.Perm (Fin (∑ s, ns s)) :=
    Operad.associative.comp ns (1 : Operad.associative.ops r) fun s =>
      (1 : Operad.associative.ops (ns s))
  let word :=
    List.wordComp ns (List.ofFn (id : Fin r → Fin r)) fun s =>
      List.ofFn (id : Fin (ns s) → Fin (ns s))
  -- `τ` is spelled by the composite of the identity words
  have hword : List.ofFn τ = word :=
    Equiv.Perm.ofFn_ofWord _ <|
      (List.isWord_ofFn (1 : Equiv.Perm (Fin r))).wordComp ns fun s =>
        List.isWord_ofFn (1 : Equiv.Perm (Fin (ns s)))
  -- and that composite is sorted, within blocks as well as between them
  have hsorted : word.Pairwise (· < ·) := by
    refine List.pairwise_flatMap.2 (And.intro (fun s _ => ?_) ?_)
    · refine List.pairwise_map.2 (List.pairwise_ofFn.2 fun x y hxy => ?_)
      exact Operad.finSigmaFinEquiv_lt_of_lex (.inr ⟨rfl, hxy⟩)
    · refine List.pairwise_ofFn.2 fun s t hst a ha b hb => ?_
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hb
      exact Operad.finSigmaFinEquiv_lt_of_lex (.inl hst)
  have hpair : (List.ofFn τ).Pairwise (· < ·) := by
    rwa [hword]
  have hmono : StrictMono τ :=
    fun _ _ hxy => List.pairwise_ofFn.1 hpair hxy
  have hτ : τ = 1 :=
    (Operad.eq_finCongr_of_strictMono τ rfl hmono).trans <|
      Equiv.ext fun _ => rfl
  exact hτ

/-- The morphism from the terminal operad to the associative one. -/
def terminalToAssocHom :
    Hom terminal.{u} Operad.associative.toNonSigma where
  app r := ⟨terminalToAssoc r, continuous_of_const fun _ _ => rfl⟩
  map_one := rfl
  map_comp ns _ _ := (associative_comp_one ns).symm

/-- An action of an operad without permutations on a space. -/
structure Algebra
    (P : NonSigmaOperad.{u}) (Y : Type w)
    [TopologicalSpace Y] where
  /-- The action. -/
  act : ∀ {r : ℕ},
    P.ops r → (Fin r → Y) → Y
  /-- The action is jointly continuous. -/
  continuous_act : ∀ r,
    Continuous fun x : P.ops r × (Fin r → Y) => act x.1 x.2
  /-- The unit returns its argument. -/
  act_one : ∀ p : Fin 1 → Y, act P.one p = p 0
  /-- Composite operations act by composites. -/
  act_comp : ∀ {r : ℕ} (ns : Fin r → ℕ)
    (x : P.ops r) (y : ∀ s, P.ops (ns s)) (p : Fin (∑ s, ns s) → Y),
    act (P.comp ns x y) p =
      act x fun s => act (y s) fun t => p (finSigmaFinEquiv ⟨s, t⟩)

end NonSigmaOperad

/-- An operad without permutations on which a group `G` acts, with one nullary operation, whose
spaces are `G`-equivariantly contractible. -/
structure AInfinityOperad
    (H : Type v) [Group H] [TopologicalSpace H]
    extends NonSigmaOperad.{u} where
  [uniqueZero : Unique (ops 0)]
  [act : ∀ r, MulAction H (ops r)]
  /-- The action is continuous. -/
  continuous_smul : ∀ r,
    Continuous fun x : H × ops r => x.1 • x.2
  /-- The unit is fixed. -/
  smul_one : ∀ h : H, h • one = one
  /-- Composition is equivariant. -/
  smul_comp : ∀ (h : H) {r : ℕ} (ns : Fin r → ℕ)
    (x : ops r) (y : ∀ s, ops (ns s)),
    h • comp ns x y =
      comp ns (h • x) fun s => h • y s
  /-- Each space contracts through equivariant maps. -/
  gContractible : ∀ r, ∃ a : ops r,
    (ContinuousMap.id (ops r)).HomotopicWith (.const _ a) fun f =>
      ∀ (h : H) x, f (h • x) = h • f x

attribute [instance]
  AInfinityOperad.uniqueZero
  AInfinityOperad.act

namespace ComplementaryLemmas

open Associahedron

/-- The Stasheff associahedron `K_n` in the form of Boardman and Vogt. Its points are the planar
trees with the leaves `1, …, n` and a length between `0` and `1` on each inner edge. The diagonal
`(i, j)` of the polygon with the vertices `0, …, n` stands for the edge below the leaves
`i + 1, …, j`. An edge of length `0` is contracted, so of two diagonals that cross one has length
`0`. The boundary of `K_n` consists of the trees with an edge of length `1`. That this space is
homeomorphic to the polytope `Associahedron.polytope n` is not proved here. -/
def StasheffAssociahedron (n : ℕ) : Type :=
  {ℓ : Diagonal n → unitInterval // ∀ d e, d.Crosses e → ℓ d = 0 ∨ ℓ e = 0}

namespace StasheffAssociahedron

variable {m n a s c : ℕ}

instance : TopologicalSpace (StasheffAssociahedron n) := instTopologicalSpaceSubtype

/-- An increasing map of vertices carries diagonals to diagonals. -/
def diagonal (φ : Fin (m + 1) ↪o Fin (n + 1)) (d : Diagonal m) : Diagonal n :=
  ⟨(φ d.1.1, φ d.1.2), by
    obtain ⟨⟨i, j⟩, hij, h⟩ := d
    dsimp only at hij h ⊢
    have lt (i j : Fin (m + 1)) (h : i.1 < j.1) : (φ i).1 < (φ j).1 := φ.strictMono h
    have h₀ := lt 0 i
    have h₁ := lt i ⟨i + 1, by omega⟩ i.1.lt_succ_self
    have h₂ := lt ⟨i + 1, by omega⟩ j (by dsimp only; omega)
    have h₃ := lt j (Fin.last m)
    have h₄ := (φ (Fin.last m)).2
    simp only [Fin.val_zero, Fin.val_last] at h₀ h₃
    omega⟩

/-- The part of a tree with the edges between some of the vertices. -/
def restrict (φ : Fin (m + 1) ↪o Fin (n + 1)) (k : StasheffAssociahedron n) :
    StasheffAssociahedron m :=
  ⟨fun d => k.1 (diagonal φ d), fun d e h => k.2 _ _ (by
    simpa only [Diagonal.Crosses, diagonal, φ.lt_iff_lt] using h)⟩

/-- The edge below the leaves `a + 1, …, a + s`. -/
def edge (hs : 2 ≤ s) (hr : 1 ≤ a + c) : Diagonal (a + s + c) :=
  ⟨(⟨a, by omega⟩, ⟨a + s, by omega⟩), by dsimp only; omega⟩

/-- The part of a tree above that edge, with `s` leaves. -/
def above (k : StasheffAssociahedron (a + s + c)) : StasheffAssociahedron s :=
  k.restrict (.ofStrictMono (fun i => ⟨a + i, by omega⟩) fun _ _ h => Nat.add_lt_add_left h a)

/-- The part of a tree below that edge, which becomes a leaf. -/
def below (hs : 2 ≤ s) (k : StasheffAssociahedron (a + s + c)) : StasheffAssociahedron (a + 1 + c) :=
  k.restrict (.ofStrictMono (fun i => ⟨if i ≤ a then i else i + s - 1, by split <;> omega⟩)
    fun i j (h : i.1 < j.1) => by simp only [Fin.lt_def]; split_ifs <;> omega)

end StasheffAssociahedron

end ComplementaryLemmas

open ComplementaryLemmas in
/-- An `A∞`-space: a path connected H-space `X` with maps `m_n : K_n × X^n → X` for `n ≥ 2`, where
`m_2` is the product, such that on the boundary of `K_n` the map `m_n` is composed of earlier
ones. -/
structure AInfinitySpace (X : Type u) [TopologicalSpace X] [PathConnectedSpace X] [HSpace X] where
  /-- The map `m_n`. -/
  m {n : ℕ} (hn : 2 ≤ n) : C(StasheffAssociahedron n × (Fin n → X), X)
  /-- The map `m_2` is the product: `K_2` is a point. -/
  m_two (k : StasheffAssociahedron 2) (x y : X) : m le_rfl (k, ![x, y]) = HSpace.hmul (x, y)
  /-- Where the edge below some of the leaves has length `1`, their factors are multiplied first. -/
  m_boundary {a s c : ℕ} (hs : 2 ≤ s) (hr : 1 ≤ a + c) (k : StasheffAssociahedron (a + s + c))
    (hk : k.1 (StasheffAssociahedron.edge hs hr) = 1) (u : Fin a → X) (v : Fin s → X)
    (w : Fin c → X) :
    m (by omega) (k, Fin.append (Fin.append u v) w) =
      m (by omega) (k.below hs, Fin.append (Fin.append u ![m hs (k.above, v)]) w)
