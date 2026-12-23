import Canon.BarNatan.Bracket
import Canon.Lemmas.BarNatan.BracketCube
import Canon.Lemmas.BarNatan.Union.Entry
import Canon.BarNatan.KhovanovHomology
import Canon.BarNatan.Movie
import Canon.GradedModule.Basic
import Canon.Khovanov.Homology.Sanity
import Canon.Lemmas.GradedModule.Concentrated
import Canon.Lemmas.GradedModule.Internal
import Canon.Published3.Frobenius.TwoCob.Sanity
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Homology.Double
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Tests for Khovanov's topological field theory and the homology of formal complexes

The groups and the degrees that the field theory assigns to collections of loops; its values
`ε`, `η`, `Δ` and `m` on the two disks and the two pairs of pants; the computation
`η ∘ m ∘ Δ ∘ ε = 2` of the torus; closed components of genus `0`, `1` and at least `2`; the field
theory shifts the degrees by the degree of the cobordism; disjoint unions go to tensor products:
the group of a disjoint union of two smoothings is the tensor product of their groups, degrees
adding up, and the disjoint union of two cobordisms acts as the tensor product of their maps.  So on
the symmetric monoidal category `2Cob` of surfaces the field theory is a symmetric monoidal functor
(`nonempty_braided_onTwoCob`).

Graded modules over a commutative ring `R`: the parts of different degrees meet in zero and
together span the module; they are the decompositions of Mathlib; a module concentrated in one
degree; the Laurent polynomials over `R`, graded by the exponent, in which `T ^ j` has the degree
`j` only and `1 + T` has no degree; two families of submodules that are no gradings; they are the
graded modules `GradedModuleCatB` of `Canon.GradedModule.Basic` over the ring `R` with the
trivial grading, whose morphisms are the homomorphisms of graded modules of the source.

For every additive functor `F` to an abelian category, the homology of a formal complex
concentrated in one degree on a single smoothing is the value of `F` on that smoothing, naturally;
homotopic morphisms induce the same map; the homology of a link diagram without crossings, in
particular of the empty diagram and of a round circle, where it agrees with the Khovanov homology
`KhovanovB.homology` of the planar codes of these diagrams.
-/

namespace BarNatan

namespace KhovanovHomologySanity

open CategoryTheory

/-- Khovanov's topological field theory with the degrees forgotten, a functor to abelian
groups. -/
noncomputable abbrev tqft : Cob3l 0 ⥤ ModuleCat.{0} ℤ :=
  khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier

/-- The smoothing without boundary points made of `n` loops. -/
def loops (n : ℕ) : Smoothing 0 :=
  ⟨fun i => i, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, Fin n⟩

/-- The cobordism between two collections of loops whose components are the fibres of the label
`f`, the component with label `c` having genus `g c`, without closed component. -/
def ofLoops {O O' : Smoothing 0} (f : Port O O' → ℕ) (g : ℕ → ℕ) : Cobordism O O' where
  rel := Setoid.ker f
  decRel := fun x y => inferInstanceAs (Decidable (f x = f y))
  rel_pair := fun i => i.elim0
  rel_pair' := fun i => i.elim0
  genus := fun x => g (f x)
  genus_congr := fun _ _ h => congrArg g h
  closed := 0

/-- The disk bounded by a top loop, as a cobordism from the empty smoothing. -/
def birth : Cobordism (loops 0) (loops 1) := ofLoops (fun _ => 0) fun _ => 0

/-- The disk bounded by a bottom loop, as a cobordism to the empty smoothing. -/
def death : Cobordism (loops 1) (loops 0) := ofLoops (fun _ => 0) fun _ => 0

/-- The pair of pants from two loops to one loop. -/
def merge : Cobordism (loops 2) (loops 1) := ofLoops (fun _ => 0) fun _ => 0

/-- The pair of pants from one loop to two loops. -/
def split : Cobordism (loops 1) (loops 2) := ofLoops (fun _ => 0) fun _ => 0

/-- The surface of genus one bounded by a bottom loop and a top loop. -/
def handle : Cobordism (loops 1) (loops 1) := ofLoops (fun _ => 0) fun _ => 1

/-- The closed connected surface of genus `g`, as a cobordism from the empty smoothing to
itself. -/
def closedSurface (g : ℕ) : Cobordism (loops 0) (loops 0) := (Cobordism.id (loops 0)).addClosed g

/-- The homomorphism that Khovanov's topological field theory assigns to a cobordism between
two smoothings without boundary points. -/
noncomputable def tqftMap {O O' : Smoothing 0} (C : Cobordism O O') :
    (Finset O.Loop → ℤ) →ₗ[ℤ] (Finset O'.Loop → ℤ) :=
  ((inducedFunctor GradedModuleCatB.carrier).map (khovanovTQFT.map (Cob3l.homMk C))).hom

/-- The generator `1` of the group of the empty smoothing. -/
def one : Finset (loops 0).Loop → ℤ := Pi.single ∅ 1

/-- The vector `v₊` of a loop. -/
def vPlus : Finset (loops 1).Loop → ℤ := Pi.single ∅ 1

/-- The vector `v₋` of a loop. -/
def vMinus : Finset (loops 1).Loop → ℤ := Pi.single {(0 : Fin 1)} 1

/-- The tensor product of two of the vectors `v₊` and `v₋` on two loops; `true` stands for
`v₋`. -/
def tensor (a b : Bool) : Finset (loops 2).Loop → ℤ :=
  Pi.single ((if a then {(0 : Fin 2)} else ∅) ∪ (if b then {(1 : Fin 2)} else ∅)) 1

/-! ### Graded modules -/

section Graded

variable {R : Type} [CommRing R]

/-- The parts of different degrees of a graded module meet only in zero. -/
theorem disjoint_part (G : GradedModuleCatB R) {i j : ℤ} (h : i ≠ j) :
    Disjoint (G.part i) (G.part j) :=
  ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top G.part).1
    G.isInternal).1.pairwiseDisjoint h

/-- The parts of a graded module span it. -/
theorem iSup_part (G : GradedModuleCatB R) : ⨆ j, G.part j = ⊤ :=
  ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top G.part).1 G.isInternal).2

/-- The parts of a graded module form a decomposition of it in Mathlib's sense
(`DirectSum.Decomposition`): every element is the sum of its components, in a unique way. -/
theorem nonempty_decomposition (G : GradedModuleCatB R) :
    Nonempty (DirectSum.Decomposition G.part) :=
  ⟨G.isInternal.chooseDecomposition⟩

/-- A module with a decomposition, in Mathlib's sense, into submodules indexed by the integers
is a graded module. -/
def ofDecomposition (M : Type) [AddCommGroup M] [Module R M] (ℳ : ℤ → Submodule R M)
    [DirectSum.Decomposition ℳ] : GradedModuleCatB R :=
  ⟨ModuleCat.of R M, ℳ, DirectSum.Decomposition.isInternal ℳ⟩

variable (R) in
/-- The module `M` concentrated in the degree `n`. -/
def concentrated (M : Type) [AddCommGroup M] [Module R M] (n : ℤ) : GradedModuleCatB R where
  carrier := ModuleCat.of R M
  part j := if j = n then ⊤ else ⊥
  isInternal := by
    refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2 ⟨fun i => ?_, ?_⟩
    · by_cases hi : i = n
      · have : ⨆ j, ⨆ (_ : j ≠ i), (if j = n then (⊤ : Submodule R M) else ⊥) = ⊥ := by
          refine iSup_eq_bot.2 fun j => iSup_eq_bot.2 fun hj => ?_
          rw [if_neg (hi ▸ hj)]
        rw [this]
        exact disjoint_bot_right
      · simp only [if_neg hi]
        exact disjoint_bot_left
    · exact top_le_iff.1 ((le_of_eq (if_pos rfl).symm).trans
        (le_iSup (fun j => if j = n then (⊤ : Submodule R M) else ⊥) n))

/-- The ring in the degree `n`, as a module over itself, is everything in that degree and
nothing in the others, unless the ring is zero. -/
theorem part_concentrated [Nontrivial R] (n j : ℤ) :
    ((1 : R) ∈ (concentrated R R n).part j ↔ j = n) := by
  change (1 : R) ∈ (if j = n then (⊤ : Submodule R R) else ⊥) ↔ j = n
  by_cases h : j = n
  · simp [h]
  · simp [h]

variable (R) in
/-- The Laurent polynomials over `R`, graded by the exponent: the part of degree `j` is spanned
by `T ^ j`. -/
noncomputable def laurent : GradedModuleCatB R :=
  ⟨ModuleCat.of R (AddMonoidAlgebra R ℤ), AddMonoidAlgebra.grade R,
    AddMonoidAlgebra.grade.isInternal⟩

/-- The monomial `r T ^ j` has degree `j`. -/
theorem single_mem_part_laurent (j : ℤ) (r : R) :
    (AddMonoidAlgebra.single j r : AddMonoidAlgebra R ℤ) ∈ (laurent R).part j :=
  AddMonoidAlgebra.single_mem_grade j r

/-- The monomial `T ^ j` has no other degree than `j`, unless the ring is zero. -/
theorem single_mem_part_laurent_iff [Nontrivial R] (j k : ℤ) :
    (AddMonoidAlgebra.single j (1 : R) : AddMonoidAlgebra R ℤ) ∈ (laurent R).part k ↔ j = k := by
  refine ⟨fun h => ?_, fun h => h ▸ single_mem_part_laurent j 1⟩
  have h1 := (AddMonoidAlgebra.mem_grade_iff R k _).1 h
  have h2 : j ∈ (AddMonoidAlgebra.single j (1 : R) : AddMonoidAlgebra R ℤ).coeff.support := by
    rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    exact one_ne_zero
  exact Finset.mem_singleton.1 (h1 h2)

/-- The sum `1 + T` of two monomials of different degrees is not homogeneous: it lies in no
part of the Laurent polynomials, unless the ring is zero. -/
theorem one_add_single_notMem_part_laurent [Nontrivial R] (k : ℤ) :
    (AddMonoidAlgebra.single 0 (1 : R) + AddMonoidAlgebra.single 1 1 : AddMonoidAlgebra R ℤ) ∉
      (laurent R).part k := by
  intro h
  have h1 := (AddMonoidAlgebra.mem_grade_iff R k _).1 h
  have hc : ∀ m : ℤ, (AddMonoidAlgebra.single 0 (1 : R) + AddMonoidAlgebra.single 1 1 :
      AddMonoidAlgebra R ℤ).coeff m = Finsupp.single 0 (1 : R) m + Finsupp.single 1 (1 : R) m :=
    fun m => by
      rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single,
        AddMonoidAlgebra.coeff_single, Finsupp.add_apply]
  have h0 : (0 : ℤ) ∈ (AddMonoidAlgebra.single 0 (1 : R) + AddMonoidAlgebra.single 1 1 :
      AddMonoidAlgebra R ℤ).coeff.support := by
    rw [Finsupp.mem_support_iff, hc, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide), add_zero]
    exact one_ne_zero
  have h1' : (1 : ℤ) ∈ (AddMonoidAlgebra.single 0 (1 : R) + AddMonoidAlgebra.single 1 1 :
      AddMonoidAlgebra R ℤ).coeff.support := by
    rw [Finsupp.mem_support_iff, hc, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide), zero_add]
    exact one_ne_zero
  have e0 : (0 : ℤ) = k := Finset.mem_singleton.1 (h1 h0)
  have e1 : (1 : ℤ) = k := Finset.mem_singleton.1 (h1 h1')
  omega

/-- The family of submodules of a nonzero ring that is the whole ring in every degree is no
grading: its members are not independent. -/
theorem not_isInternal_top [Nontrivial R] :
    ¬ DirectSum.IsInternal fun _ : ℤ => (⊤ : Submodule R R) := fun h =>
  absurd (((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1
    h).1.pairwiseDisjoint (show (0 : ℤ) ≠ 1 by decide)) (by simp [Function.onFun])

/-- The family of submodules of a nonzero ring that is zero in every degree is no grading: its
members do not span. -/
theorem not_isInternal_bot [Nontrivial R] :
    ¬ DirectSum.IsInternal fun _ : ℤ => (⊥ : Submodule R R) := fun h =>
  absurd ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1 h).2 (by simp)

/-- A graded `R`-module as a graded module, in the sense of the structure `GradedModuleCatB` of
`Canon.GradedModule.Basic`, over the ring `R` with the trivial grading: the same module with the
same parts. -/
noncomputable def toGradedModule (G : BarNatan.GradedModuleCatB R) :
    _root_.GradedModuleCatB (GradedModule.trivialGrading R) where
  carrier := G.carrier
  isAddCommGroup := G.carrier.isAddCommGroup
  isModule := G.carrier.isModule
  deg j := (G.part j).toAddSubgroup
  isInternal := GradedModule.isInternal_of_coe_eq (fun _ => rfl) G.isInternal
  smul_mem {i j a m} ha hm := by
    by_cases hi : i = 0
    · subst hi
      rw [zero_add]
      exact (G.part j).smul_mem a hm
    · have ha0 : a = 0 := (GradedModule.mem_trivialGrading_of_ne hi).1 ha
      subst ha0
      rw [G.carrier.isModule.zero_smul m]
      exact zero_mem _

/-- The parts of a graded `R`-module are the homogeneous components of its graded module over
the ring `R` with the trivial grading. -/
theorem mem_deg_toGradedModule (G : BarNatan.GradedModuleCatB R) (j : ℤ) (x : G.carrier) :
    x ∈ (toGradedModule G).deg j ↔ x ∈ G.part j :=
  Iff.rfl

/-- A graded module over the ring `R` with the trivial grading as a graded `R`-module: the same
module, its homogeneous components being submodules because every scalar has degree `0`. -/
noncomputable def ofGradedModule (M : _root_.GradedModuleCatB (GradedModule.trivialGrading R)) :
    BarNatan.GradedModuleCatB R where
  carrier := @ModuleCat.of R _ M.carrier M.isAddCommGroup M.isModule
  part j :=
    { M.deg j with
      smul_mem' := fun a {m} hm => by
        have h := M.smul_mem (GradedModule.mem_trivialGrading_zero a) hm
        rwa [zero_add] at h }
  isInternal := GradedModule.isInternal_of_coe_eq (fun _ => rfl) M.isInternal

/-- The parts of the graded `R`-module of a graded module over the ring `R` with the trivial
grading are its homogeneous components. -/
theorem mem_part_ofGradedModule (M : _root_.GradedModuleCatB (GradedModule.trivialGrading R))
    (j : ℤ) (x : M) : x ∈ (ofGradedModule M).part j ↔ x ∈ M.deg j :=
  Iff.rfl

/-- The morphisms of the library's category of graded modules between two graded `R`-modules
are the homomorphisms that carry the part of each degree into the part of the same degree, the
homomorphisms of graded modules of the source. -/
theorem exists_hom_toGradedModule_iff {G H : BarNatan.GradedModuleCatB R}
    (φ : G.carrier →ₗ[R] H.carrier) :
    (∃ g : toGradedModule G ⟶ toGradedModule H, g.1 = φ) ↔
      ∀ (j : ℤ) (x : G.carrier), x ∈ G.part j → φ x ∈ H.part j :=
  ⟨fun ⟨g, hg⟩ j x hx => hg ▸ g.2 j x hx, fun h => ⟨⟨φ, h⟩, rfl⟩⟩

end Graded

/-! ### The groups of the field theory -/

/-- The group of a smoothing is the free abelian group on its states. -/
theorem carrier_obj (O : Smoothing 0) :
    (khovanovTQFT.obj (Cob3l.of O)).carrier = ModuleCat.of ℤ (Finset O.Loop → ℤ) :=
  rfl

/-- The part of degree `j` is spanned by the states in which the number of loops carrying `v₊`
minus the number of loops carrying `v₋` is `j`. -/
theorem mem_part_iff (O : Smoothing 0) (j : ℤ) (v : Finset O.Loop → ℤ) :
    v ∈ (khovanovTQFT.obj (Cob3l.of O)).part j ↔
      ∀ S, v S ≠ 0 → (Fintype.card O.Loop : ℤ) - 2 * S.card = j :=
  Iff.rfl

/-- The group of `n` loops is free of rank `2 ^ n`, as the `n`-th tensor power of `V`. -/
theorem nonempty_carrier_linearEquiv (n : ℕ) :
    Nonempty ((khovanovTQFT.obj (Cob3l.of (loops n))).carrier ≃ₗ[ℤ] (Fin (2 ^ n) → ℤ)) :=
  ⟨LinearEquiv.funCongrLeft ℤ ℤ (Fintype.equivFinOfCardEq
    (show Fintype.card (Finset (Fin n)) = 2 ^ n by
      rw [Fintype.card_finset, Fintype.card_fin])).symm⟩

/-- The group of the empty smoothing is the integers, in degree `0`. -/
theorem one_mem_part : one ∈ (khovanovTQFT.obj (Cob3l.of (loops 0))).part 0 :=
  (mem_part_iff (loops 0) 0 one).2 (by decide)

/-- The vector `v₊` has degree `1` and the vector `v₋` has degree `-1`. -/
theorem vPlus_mem_part : vPlus ∈ (khovanovTQFT.obj (Cob3l.of (loops 1))).part 1 ∧
    vMinus ∈ (khovanovTQFT.obj (Cob3l.of (loops 1))).part (-1) :=
  ⟨(mem_part_iff (loops 1) 1 vPlus).2 (by decide),
    (mem_part_iff (loops 1) (-1) vMinus).2 (by decide)⟩

/-- The vector `v₊` is not of degree `-1`. -/
theorem vPlus_notMem_part : vPlus ∉ (khovanovTQFT.obj (Cob3l.of (loops 1))).part (-1) :=
  fun h => absurd ((mem_part_iff (loops 1) (-1) vPlus).1 h) (by decide)

/-- The group of one loop has nothing outside the degrees `1` and `-1`. -/
theorem part_eq_bot (j : ℤ) (h1 : j ≠ 1) (h2 : j ≠ -1) :
    (khovanovTQFT.obj (Cob3l.of (loops 1))).part j = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun (v : Finset (loops 1).Loop → ℤ) hv => ?_
  have key : ∀ S : Finset (loops 1).Loop, v S = 0 := fun S => by
    by_contra hS
    have := (mem_part_iff (loops 1) j v).1 hv S hS
    have hc : S.card ≤ Fintype.card (loops 1).Loop := Finset.card_le_univ S
    have h1' : Fintype.card (loops 1).Loop = 1 := Fintype.card_fin 1
    rw [h1'] at hc this
    omega
  exact funext key

/-! ### The maps of the field theory -/

/-- A cobordism acts by its matrix, whose entries are the products of the factors of its
components. -/
theorem tqftMap_apply {O O' : Smoothing 0} (C : Cobordism O O') (v : Finset O.Loop → ℤ)
    (S' : Finset O'.Loop) : tqftMap C v S' = ∑ S, v S * C.khovanovEntry S S' :=
  khovanovFunctor_map_homMk C v S'

/-- The disk bounded by a top loop acts as `ε : 1 ↦ v₊`. -/
theorem tqftMap_birth : tqftMap birth one = vPlus := by
  funext S'
  rw [tqftMap_apply]
  revert S'
  decide

/-- The disk bounded by a bottom loop acts as `η : v₊ ↦ 0, v₋ ↦ 1`. -/
theorem tqftMap_death : tqftMap death vPlus = 0 ∧ tqftMap death vMinus = one := by
  constructor <;>
  · funext S'
    rw [tqftMap_apply]
    revert S'
    decide

/-- The pair of pants from one loop to two acts as
`Δ : v₊ ↦ v₊ ⊗ v₋ + v₋ ⊗ v₊, v₋ ↦ v₋ ⊗ v₋`. -/
theorem tqftMap_split : tqftMap split vPlus = tensor false true + tensor true false ∧
    tqftMap split vMinus = tensor true true := by
  constructor <;>
  · funext S'
    rw [tqftMap_apply]
    revert S'
    decide

/-- The pair of pants from two loops to one acts as
`m : v₊ ⊗ v₊ ↦ v₊, v₊ ⊗ v₋ ↦ v₋, v₋ ⊗ v₊ ↦ v₋, v₋ ⊗ v₋ ↦ 0`. -/
theorem tqftMap_merge : tqftMap merge (tensor false false) = vPlus ∧
    tqftMap merge (tensor false true) = vMinus ∧ tqftMap merge (tensor true false) = vMinus ∧
    tqftMap merge (tensor true true) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · funext S'
    rw [tqftMap_apply]
    revert S'
    decide

/-- The torus, cut into a disk, two pairs of pants and a disk:
`1 ↦ v₊ ↦ v₊ ⊗ v₋ + v₋ ⊗ v₊ ↦ v₋ + v₋ ↦ 1 + 1`. -/
theorem tqftMap_death_merge_split_birth :
    tqftMap death (tqftMap merge (tqftMap split (tqftMap birth one))) = one + one := by
  rw [tqftMap_birth, tqftMap_split.1, map_add, tqftMap_merge.2.1, tqftMap_merge.2.2.1, map_add,
    tqftMap_death.2]

/-- The surface of genus one bounded by two loops does not act as the cylinder: it sends `v₊`
to twice `v₋` and `v₋` to zero. -/
theorem tqftMap_handle : tqftMap handle vPlus = vMinus + vMinus ∧ tqftMap handle vMinus = 0 := by
  constructor <;>
  · funext S'
    rw [tqftMap_apply]
    revert S'
    decide

/-- The product cobordism acts as the identity. -/
theorem tqftMap_id (O : Smoothing 0) : tqftMap (Cobordism.id O) = LinearMap.id :=
  congrArg ModuleCat.Hom.hom
    ((congrArg (fun f => (inducedFunctor GradedModuleCatB.carrier).map (khovanovTQFT.map f))
      (Cob3l.homMk_id O)).trans
      (tqft.map_id (Cob3l.of O)))

/-- A cobordism atop another acts as the composite. -/
theorem tqftMap_comp {O O' O'' : Smoothing 0} (C : Cobordism O O') (C' : Cobordism O' O'') :
    tqftMap (C.comp C') = tqftMap C' ∘ₗ tqftMap C :=
  congrArg ModuleCat.Hom.hom
    ((congrArg (fun f => (inducedFunctor GradedModuleCatB.carrier).map (khovanovTQFT.map f))
      (Cob3l.homMk_comp C C').symm).trans
      (tqft.map_comp (Cob3l.homMk C) (Cob3l.homMk C')))

/-- A closed component of genus `g` multiplies the map of a cobordism by `0` if `g = 0`, by `2`
if `g = 1` and by `0` if `g` is at least `2`. -/
theorem tqftMap_addClosed {O O' : Smoothing 0} (C : Cobordism O O') :
    tqftMap (C.addClosed 0) = 0 ∧ tqftMap (C.addClosed 1) = (2 : ℤ) • tqftMap C ∧
      ∀ g, tqftMap (C.addClosed (g + 2)) = 0 := by
  have key : ∀ g, tqftMap (C.addClosed g) = Cobordism.markFactor g 0 • tqftMap C := by
    intro g
    refine LinearMap.ext fun v => funext fun S' => ?_
    rw [LinearMap.smul_apply, Pi.smul_apply, tqftMap_apply, tqftMap_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [show (C.addClosed g).khovanovEntry S S' =
      Cobordism.markFactor g 0 * C.khovanovEntry S S' from
      Cobordism.khovanovEntry_cons_closed C g S S']
    ring
  refine ⟨?_, ?_, fun g => ?_⟩
  · rw [key, show Cobordism.markFactor 0 0 = 0 from rfl, zero_smul]
  · rw [key, show Cobordism.markFactor 1 0 = 2 from rfl]
  · rw [key, show Cobordism.markFactor (g + 2) 0 = 0 from if_neg (by omega), zero_smul]

/-- The field theory respects the degrees: a cobordism carries the part of degree `j` into the
part of degree `j` plus the degree of the cobordism, its Euler characteristic. -/
theorem tqftMap_mem_part {O O' : Smoothing 0} (C : Cobordism O O') (j : ℤ)
    (v : Finset O.Loop → ℤ) (hv : v ∈ (khovanovTQFT.obj (Cob3l.of O)).part j) :
    tqftMap C v ∈ (khovanovTQFT.obj (Cob3l.of O')).part (j + C.degree) := by
  refine (mem_part_iff O' _ _).2 fun S' hS' => ?_
  rw [tqftMap_apply] at hS'
  obtain ⟨S, -, hS⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS'
  have h1 := (mem_part_iff O j v).1 hv S (left_ne_zero_of_mul hS)
  have h2 := C.stateDegree_eq_of_khovanovEntry_ne_zero (right_ne_zero_of_mul hS)
  exact h2.trans (congrArg (· + C.degree) h1)

/-- The disks have degree `1` and the pairs of pants have degree `-1`. -/
theorem degree_birth : birth.degree = 1 ∧ death.degree = 1 ∧ merge.degree = -1 ∧
    split.degree = -1 := by
  decide

/-- The field theory is additive. -/
theorem map_add {X Y : Cob3l 0} (f g : X ⟶ Y) :
    tqft.map (f + g) =
      tqft.map f +
        tqft.map g :=
  Functor.map_add _

/-! ### Disjoint unions go to tensor products -/

section Union

open Finset

/-- The disjoint union of two smoothings without boundary points: the loops of both. -/
abbrev union (O₁ O₂ : Smoothing 0) : Smoothing 0 :=
  ⟨fun i => i, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, O₁.Loop ⊕ O₂.Loop⟩

variable {O₁ O₁' O₂ O₂' : Smoothing 0}

/-- A port of a cobordism between two disjoint unions, as a port of a cobordism between the first
parts or between the second parts. -/
def side : Port (union O₁ O₂) (union O₁' O₂') → Port O₁ O₁' ⊕ Port O₂ O₂'
  | Sum.inl i => i.elim0
  | Sum.inr (Sum.inl (Sum.inl l)) => Sum.inl (Sum.inr (Sum.inl l))
  | Sum.inr (Sum.inl (Sum.inr l)) => Sum.inr (Sum.inr (Sum.inl l))
  | Sum.inr (Sum.inr (Sum.inl l)) => Sum.inl (Sum.inr (Sum.inr l))
  | Sum.inr (Sum.inr (Sum.inr l)) => Sum.inr (Sum.inr (Sum.inr l))

/-- The component of a port of the disjoint union of two cobordisms: a component of the first
or a component of the second. -/
def unionLabel (C : Cobordism O₁ O₁') (D : Cobordism O₂ O₂')
    (x : Port (union O₁ O₂) (union O₁' O₂')) : Finset (Port O₁ O₁') ⊕ Finset (Port O₂ O₂') :=
  Sum.map C.cls D.cls (side x)

/-- The disjoint union of two cobordisms between smoothings without boundary points: its
components with boundary are those of the two cobordisms, with their genera, and its closed
components are the closed components of both. -/
def unionCob (C : Cobordism O₁ O₁') (D : Cobordism O₂ O₂') :
    Cobordism (union O₁ O₂) (union O₁' O₂') where
  rel := Setoid.ker (unionLabel C D)
  decRel := fun x y => inferInstanceAs (Decidable (unionLabel C D x = unionLabel C D y))
  rel_pair := fun i => i.elim0
  rel_pair' := fun i => i.elim0
  genus := fun x => Sum.elim (fun r => r.sup C.genus) (fun r => r.sup D.genus) (unionLabel C D x)
  genus_congr := fun _ _ h => congrArg _ h
  closed := C.closed + D.closed

/-- The pure tensor `v ⊗ w` of a vector of the group of `O₁` and a vector of the group of `O₂`,
in the group of the disjoint union: its coordinate at a state is the product of the coordinates
of `v` and of `w` at the two parts of the state. -/
def tensorVec (v : Finset O₁.Loop → ℤ) (w : Finset O₂.Loop → ℤ) :
    Finset (union O₁ O₂).Loop → ℤ :=
  fun S => v S.toLeft * w S.toRight

/-- The pure tensors, as a bilinear map. -/
def tensorBilin (O₁ O₂ : Smoothing 0) :
    (Finset O₁.Loop → ℤ) →ₗ[ℤ] (Finset O₂.Loop → ℤ) →ₗ[ℤ] (Finset (union O₁ O₂).Loop → ℤ) :=
  LinearMap.mk₂ ℤ tensorVec
    (fun _ _ _ => funext fun _ => add_mul _ _ _)
    (fun c v w => funext fun S => mul_assoc c (v S.toLeft) (w S.toRight))
    (fun _ _ _ => funext fun _ => mul_add _ _ _)
    (fun c v w => funext fun S => mul_left_comm (v S.toLeft) c (w S.toRight))

/-- Two ports lie on the same component of a cobordism exactly when their components are
equal. -/
theorem rel_iff_cls_eq {O O' : Smoothing 0} (C : Cobordism O O') (x y : Port O O') :
    C.rel.r x y ↔ C.cls x = C.cls y :=
  ⟨fun h => Cobordism.cls_eq_of_rel C h, fun h =>
    (Cobordism.mem_cls C).1 (h ▸ (Cobordism.mem_cls C).2 (C.rel.refl y))⟩

/-- The components with boundary of a disjoint union of two cobordisms are the components with
boundary of the two. -/
theorem image_unionLabel (C : Cobordism O₁ O₁') (D : Cobordism O₂ O₂') :
    univ.image (unionLabel C D) = (univ.image C.cls).disjSum (univ.image D.cls) := by
  ext c
  rcases c with r | r
  · simp only [mem_image, mem_univ, true_and, inl_mem_disjSum]
    constructor
    · rintro ⟨x, hx⟩
      rcases x with i | (l | l) | (l | l)
      · exact i.elim0
      · exact ⟨_, Sum.inl.inj hx⟩
      · exact absurd hx (by simp [unionLabel, side])
      · exact ⟨_, Sum.inl.inj hx⟩
      · exact absurd hx (by simp [unionLabel, side])
    · rintro ⟨x, rfl⟩
      rcases x with i | l | l
      · exact i.elim0
      · exact ⟨Sum.inr (Sum.inl (Sum.inl l)), rfl⟩
      · exact ⟨Sum.inr (Sum.inr (Sum.inl l)), rfl⟩
  · simp only [mem_image, mem_univ, true_and, inr_mem_disjSum]
    constructor
    · rintro ⟨x, hx⟩
      rcases x with i | (l | l) | (l | l)
      · exact i.elim0
      · exact absurd hx (by simp [unionLabel, side])
      · exact ⟨_, Sum.inr.inj hx⟩
      · exact absurd hx (by simp [unionLabel, side])
      · exact ⟨_, Sum.inr.inj hx⟩
    · rintro ⟨x, rfl⟩
      rcases x with i | l | l
      · exact i.elim0
      · exact ⟨Sum.inr (Sum.inl (Sum.inr l)), rfl⟩
      · exact ⟨Sum.inr (Sum.inr (Sum.inr l)), rfl⟩

/-- The disjoint union of two product cobordisms is the product cobordism of the disjoint
union. -/
theorem unionCob_id (O₁ O₂ : Smoothing 0) :
    unionCob (Cobordism.id O₁) (Cobordism.id O₂) = Cobordism.id (union O₁ O₂) := by
  have hid : ∀ (O : Smoothing 0) (x y : Port O O),
      (Cobordism.id O).rel x y ↔ Cobordism.idLabel O x = Cobordism.idLabel O y :=
    fun _ _ _ => Iff.rfl
  refine Cobordism.ext' (fun x y => ?_) (fun x => ?_) rfl
  · change unionLabel (Cobordism.id O₁) (Cobordism.id O₂) x =
      unionLabel (Cobordism.id O₁) (Cobordism.id O₂) y ↔
        Cobordism.idLabel (union O₁ O₂) x = Cobordism.idLabel (union O₁ O₂) y
    rcases x with i | (l | l) | (l | l)
    · exact i.elim0
    all_goals
      rcases y with j | (m | m) | (m | m)
      · exact j.elim0
      all_goals
        simp [unionLabel, side, Cobordism.idLabel, ← rel_iff_cls_eq, hid]
  · change Sum.elim (fun r => r.sup (Cobordism.id O₁).genus)
      (fun r => r.sup (Cobordism.id O₂).genus) (unionLabel _ _ x) = 0
    rcases unionLabel (Cobordism.id O₁) (Cobordism.id O₂) x with r | r
    · exact (Finset.sup_eq_bot_iff _ _).2 fun _ _ => rfl
    · exact (Finset.sup_eq_bot_iff _ _).2 fun _ _ => rfl

/-- **Disjoint unions go to tensor products**, on matrix entries: the entry of a disjoint union
of two cobordisms, between the unions of two pairs of states, is the product of the entries of
the two cobordisms. -/
theorem khovanovEntry_unionCob (C : Cobordism O₁ O₁') (D : Cobordism O₂ O₂')
    (S₁ : Finset O₁.Loop) (S₂ : Finset O₂.Loop) (S₁' : Finset O₁'.Loop) (S₂' : Finset O₂'.Loop) :
    (unionCob C D).khovanovEntry (S₁.disjSum S₂ : Finset (union O₁ O₂).Loop)
        (S₁'.disjSum S₂' : Finset (union O₁' O₂').Loop) =
      C.khovanovEntry S₁ S₁' * D.khovanovEntry S₂ S₂' := by
  have hcard : ∀ {α β : Type} (s : Finset α) (t : Finset β) (p : α ⊕ β → Prop)
      [DecidablePred p], #{x ∈ s.disjSum t | p x} =
        #{a ∈ s | p (Sum.inl a)} + #{b ∈ t | p (Sum.inr b)} := fun s t p _ => by
    rw [card_filter, sum_disjSum, ← card_filter, ← card_filter]
  have hcompl : ((S₁'.disjSum S₂' : Finset (union O₁' O₂').Loop)ᶜ) = S₁'ᶜ.disjSum S₂'ᶜ := by
    ext x
    rcases x with a | b
    · rw [mem_compl, inl_mem_disjSum, inl_mem_disjSum, mem_compl]
    · rw [mem_compl, inr_mem_disjSum, inr_mem_disjSum, mem_compl]
  rw [Cobordism.khovanovEntry_eq_prod_label (unionCob C D) (unionLabel C D)
      (Sum.elim (fun r => r.sup C.genus) (fun r => r.sup D.genus)) (fun _ _ => Iff.rfl)
      (fun _ => rfl),
    Cobordism.khovanovEntry_eq_prod_label C C.cls (fun r => r.sup C.genus) (rel_iff_cls_eq C)
      (fun x => (Cobordism.sup_genus_cls C x).symm),
    Cobordism.khovanovEntry_eq_prod_label D D.cls (fun r => r.sup D.genus) (rel_iff_cls_eq D)
      (fun x => (Cobordism.sup_genus_cls D x).symm),
    image_unionLabel, prod_disjSum]
  have hc : (((unionCob C D).closed).map fun g => Cobordism.markFactor g 0).prod =
      (C.closed.map fun g => Cobordism.markFactor g 0).prod *
        (D.closed.map fun g => Cobordism.markFactor g 0).prod := by
    change ((C.closed + D.closed).map fun g => Cobordism.markFactor g 0).prod = _
    rw [Multiset.map_add, Multiset.prod_add]
  rw [hc]
  have h1 : ∀ r : Finset (Port O₁ O₁'),
      #{l ∈ (S₁.disjSum S₂ : Finset (union O₁ O₂).Loop) |
          unionLabel C D (Sum.inr (Sum.inl l)) = Sum.inl r} +
        #{l ∈ (S₁'.disjSum S₂' : Finset (union O₁' O₂').Loop)ᶜ |
          unionLabel C D (Sum.inr (Sum.inr l)) = Sum.inl r} =
      #{l ∈ S₁ | C.cls (Sum.inr (Sum.inl l)) = r} +
        #{l ∈ S₁'ᶜ | C.cls (Sum.inr (Sum.inr l)) = r} := by
    intro r
    rw [hcompl]
    erw [hcard, hcard]
    simp only [unionLabel, side, Sum.map_inl, Sum.map_inr, Sum.inl.injEq, reduceCtorEq,
      filter_false, card_empty, add_zero]
  have h2 : ∀ r : Finset (Port O₂ O₂'),
      #{l ∈ (S₁.disjSum S₂ : Finset (union O₁ O₂).Loop) |
          unionLabel C D (Sum.inr (Sum.inl l)) = Sum.inr r} +
        #{l ∈ (S₁'.disjSum S₂' : Finset (union O₁' O₂').Loop)ᶜ |
          unionLabel C D (Sum.inr (Sum.inr l)) = Sum.inr r} =
      #{l ∈ S₂ | D.cls (Sum.inr (Sum.inl l)) = r} +
        #{l ∈ S₂'ᶜ | D.cls (Sum.inr (Sum.inr l)) = r} := by
    intro r
    rw [hcompl]
    erw [hcard, hcard]
    simp only [unionLabel, side, Sum.map_inl, Sum.map_inr, Sum.inr.injEq, reduceCtorEq,
      filter_false, card_empty, zero_add]
  simp only [h1, h2, Sum.elim_inl, Sum.elim_inr]
  ring

/-- **Disjoint unions go to tensor products**, on maps: the disjoint union of two cobordisms
sends a pure tensor `v ⊗ w` to the pure tensor of the images of `v` and of `w`. -/
theorem tqftMap_unionCob (C : Cobordism O₁ O₁') (D : Cobordism O₂ O₂')
    (v : Finset O₁.Loop → ℤ) (w : Finset O₂.Loop → ℤ) :
    tqftMap (unionCob C D) (tensorVec v w) = tensorVec (tqftMap C v) (tqftMap D w) := by
  funext S'
  rw [tqftMap_apply]
  change _ = tqftMap C v S'.toLeft * tqftMap D w S'.toRight
  rw [tqftMap_apply, tqftMap_apply, sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Finset.sumEquiv (α := O₁.Loop) (β := O₂.Loop)).toEquiv _ _ fun S => ?_
  have h := khovanovEntry_unionCob C D S.toLeft S.toRight S'.toLeft S'.toRight
  rw [toLeft_disjSum_toRight, toLeft_disjSum_toRight] at h
  change v S.toLeft * w S.toRight * (unionCob C D).khovanovEntry S S' =
    v S.toLeft * C.khovanovEntry S.toLeft S'.toLeft *
      (w S.toRight * D.khovanovEntry S.toRight S'.toRight)
  rw [h]
  ring

/-- Two disks side by side send `1 ⊗ 1` to `v₊ ⊗ v₊`. -/
theorem tqftMap_unionCob_birth_birth :
    tqftMap (unionCob birth birth) (tensorVec one one) = tensorVec vPlus vPlus := by
  rw [tqftMap_unionCob, tqftMap_birth]

/-- The pure tensor of the basis vectors of two states is the basis vector of their union. -/
theorem tensorVec_single (S₁ : Finset O₁.Loop) (S₂ : Finset O₂.Loop) :
    tensorVec (Pi.single S₁ 1) (Pi.single S₂ 1) =
      Pi.single (S₁.disjSum S₂ : Finset (union O₁ O₂).Loop) 1 := by
  funext S
  by_cases h : S = S₁.disjSum S₂
  · subst h
    simp [tensorVec]
  · rw [Pi.single_eq_of_ne h]
    have h' : ¬ (S.toLeft = S₁ ∧ S.toRight = S₂) := fun h' => h (eq_disjSum_iff.2 h')
    unfold tensorVec
    by_cases h1 : S.toLeft = S₁
    · rw [Pi.single_eq_of_ne fun h2 => h' ⟨h1, h2⟩, mul_zero]
    · rw [Pi.single_eq_of_ne h1, zero_mul]

open TensorProduct in
/-- **Disjoint unions go to tensor products**, on objects: the group of the disjoint union of
two smoothings is the tensor product of their groups, by an isomorphism that sends the pure
tensor `v ⊗ w` to `tensorVec v w`. -/
theorem exists_tensor_linearEquiv (O₁ O₂ : Smoothing 0) :
    ∃ e : (Finset O₁.Loop → ℤ) ⊗[ℤ] (Finset O₂.Loop → ℤ) ≃ₗ[ℤ]
        (Finset (union O₁ O₂).Loop → ℤ),
      ∀ v w, e (v ⊗ₜ[ℤ] w) = tensorVec v w := by
  let B := (Pi.basisFun ℤ (Finset O₁.Loop)).tensorProduct (Pi.basisFun ℤ (Finset O₂.Loop))
  let B' := (Pi.basisFun ℤ (Finset (union O₁ O₂).Loop)).reindex
    (Finset.sumEquiv (α := O₁.Loop) (β := O₂.Loop)).toEquiv
  refine ⟨B.equiv B' (Equiv.refl _), fun v w => ?_⟩
  have h : (B.equiv B' (Equiv.refl _)).toLinearMap = TensorProduct.lift (tensorBilin O₁ O₂) := by
    refine B.ext fun p => ?_
    rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, Module.Basis.tensorProduct_apply,
      TensorProduct.lift.tmul]
    rw [Pi.basisFun_apply, Pi.basisFun_apply, Equiv.refl_apply]
    change B' p = tensorVec (Pi.single p.1 1) (Pi.single p.2 1)
    rw [tensorVec_single, Module.Basis.reindex_apply, Pi.basisFun_apply]
    rfl
  exact (LinearMap.congr_fun h (v ⊗ₜ w)).trans (TensorProduct.lift.tmul _ _)

open TensorProduct in
/-- **Disjoint unions go to tensor products**: under isomorphisms of the groups of the disjoint
unions with the tensor products that send pure tensors to pure tensors, the disjoint union of
two cobordisms acts as the tensor product of their maps. -/
theorem tqftMap_unionCob_comp (C : Cobordism O₁ O₁') (D : Cobordism O₂ O₂')
    (e : (Finset O₁.Loop → ℤ) ⊗[ℤ] (Finset O₂.Loop → ℤ) ≃ₗ[ℤ] (Finset (union O₁ O₂).Loop → ℤ))
    (e' : (Finset O₁'.Loop → ℤ) ⊗[ℤ] (Finset O₂'.Loop → ℤ) ≃ₗ[ℤ]
      (Finset (union O₁' O₂').Loop → ℤ))
    (he : ∀ v w, e (v ⊗ₜ[ℤ] w) = tensorVec v w) (he' : ∀ v w, e' (v ⊗ₜ[ℤ] w) = tensorVec v w) :
    tqftMap (unionCob C D) ∘ₗ e.toLinearMap =
      e'.toLinearMap ∘ₗ TensorProduct.map (tqftMap C) (tqftMap D) :=
  TensorProduct.ext' fun v w => by
    change tqftMap (unionCob C D) (e (v ⊗ₜ[ℤ] w)) =
      e' (TensorProduct.map (tqftMap C) (tqftMap D) (v ⊗ₜ[ℤ] w))
    rw [TensorProduct.map_tmul, he, he', tqftMap_unionCob]

/-- The degrees of a tensor product: the pure tensor of a vector of degree `p` and a vector of
degree `q` has degree `p + q`. -/
theorem tensorVec_mem_part (p q : ℤ) (v : Finset O₁.Loop → ℤ) (w : Finset O₂.Loop → ℤ)
    (hv : v ∈ (khovanovTQFT.obj (Cob3l.of O₁)).part p)
    (hw : w ∈ (khovanovTQFT.obj (Cob3l.of O₂)).part q) :
    tensorVec v w ∈ (khovanovTQFT.obj (Cob3l.of (union O₁ O₂))).part (p + q) := by
  refine (mem_part_iff _ _ _).2 fun S hS => ?_
  have h1 := (mem_part_iff O₁ p v).1 hv S.toLeft (left_ne_zero_of_mul hS)
  have h2 := (mem_part_iff O₂ q w).1 hw S.toRight (right_ne_zero_of_mul hS)
  have h3 : (S.card : ℤ) = S.toLeft.card + S.toRight.card := by
    rw [← Nat.cast_add, card_toLeft_add_card_toRight]
  have h4 : (Fintype.card (union O₁ O₂).Loop : ℤ) =
      Fintype.card O₁.Loop + Fintype.card O₂.Loop := by
    rw [← Nat.cast_add]
    exact congrArg Nat.cast Fintype.card_sum
  rw [h3, h4, ← h1, ← h2]
  ring

end Union

/-! ### A symmetric monoidal functor -/

section Monoidal

open Finset MonoidalCategory TensorProduct Published3.Frobenius

/-- The loops of a disjoint union, in the form used above and in that of the library. -/
def unionIso (A B : Smoothing 0) : (A.union B).Iso (union A B) :=
  ⟨fun i => i.elim0, Equiv.refl _⟩

/-- The disjoint union of two cobordisms used above is that of the library. -/
theorem unionCob_eq {A A' B B' : Smoothing 0} (C : Cobordism A A') (D : Cobordism B B') :
    unionCob C D = (C.disjointUnion D).transport (unionIso A B) (unionIso A' B') := by
  have hside (x : Port (union A B) (union A' B')) :
      unionSide A A' B B' ((portEquiv (unionIso A B) (unionIso A' B')).symm x) =
        side x := by
    rcases x with i | (l | l) | (l | l)
    · exact i.elim0
    all_goals rfl
  refine (Cobordism.eq_transport_iff _ _ _ _).2 ⟨fun x y => ?_, fun x => ?_, rfl⟩
  · rw [Cobordism.disjointUnion_rel, hside, hside]
    change Sum.map C.cls D.cls (side x) = Sum.map C.cls D.cls (side y) ↔ _
    rcases side x with p | p <;> rcases side y with q | q <;> simp [rel_iff_cls_eq]
  · rw [Cobordism.disjointUnion_genus, hside]
    change Sum.elim _ _ (Sum.map C.cls D.cls (side x)) = _
    rcases side x with p | p
    · exact Cobordism.sup_genus_cls C p
    · exact Cobordism.sup_genus_cls D p

/-- The group of a disjoint union of two collections of circles is the tensor product of their
groups. -/
noncomputable def tensorEquiv (A B : Smoothing 0) :
    (Finset A.Loop → ℤ) ⊗[ℤ] (Finset B.Loop → ℤ) ≃ₗ[ℤ] (Finset (A.union B).Loop → ℤ) :=
  (exists_tensor_linearEquiv A B).choose

theorem tensorEquiv_tmul {A B : Smoothing 0} (v : Finset A.Loop → ℤ) (w : Finset B.Loop → ℤ)
    (S : Finset (A.union B).Loop) :
    tensorEquiv A B (v ⊗ₜ w) S = v S.toLeft * w S.toRight :=
  congrFun ((exists_tensor_linearEquiv A B).choose_spec v w) S

/-- A disjoint union of two surfaces acts as the tensor product of their maps. -/
theorem tqftMap_disjointUnion {A A' B B' : Smoothing 0} (C : Cobordism A A') (D : Cobordism B B')
    (v : Finset A.Loop → ℤ) (w : Finset B.Loop → ℤ) :
    tqftMap (C.disjointUnion D) (tensorEquiv A B (v ⊗ₜ w)) =
      tensorEquiv A' B' (tqftMap C v ⊗ₜ tqftMap D w) := by
  funext S'
  rw [tqftMap_apply, tensorEquiv_tmul, tqftMap_apply, tqftMap_apply, sum_mul_sum,
    ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Finset.sumEquiv (α := A.Loop) (β := B.Loop)).toEquiv _ _ fun S => ?_
  have h := (congrArg₂ (C.disjointUnion D).khovanovEntry
    (toLeft_disjSum_toRight (u := S)).symm (toLeft_disjSum_toRight (u := S')).symm).trans
      (C.khovanovEntry_disjointUnion D S.toLeft S.toRight S'.toLeft S'.toRight)
  refine (congrArg₂ (· * ·) (tensorEquiv_tmul v w S) h).trans ?_
  exact mul_mul_mul_comm _ _ _ _

/-- Cylinders that rename the circles rename the states. -/
theorem tqftMap_ofIso {O P : Smoothing 0} (a : O.Iso P) (v : Finset O.Loop → ℤ)
    (S : Finset P.Loop) :
    tqftMap (Cobordism.ofIso a) v S = v (S.map a.loop.symm.toEmbedding) := by
  have hS : (S.map a.loop.symm.toEmbedding).map a.loop.toEmbedding = S := by
    ext l
    simp
  have h (T : Finset O.Loop) : (Cobordism.ofIso a).khovanovEntry T S =
      if T = S.map a.loop.symm.toEmbedding then 1 else 0 := by
    rw [← Cobordism.khovanovEntry_id, ← Cobordism.khovanovEntry_transport
      (Smoothing.Iso.refl O) a, hS]
    exact congrArg (fun T => (Cobordism.ofIso a).khovanovEntry T S) (Finset.map_refl).symm
  simp [tqftMap_apply, h]

/-- Regrouping a disjoint union regroups the tensors. -/
theorem tqftMap_unionAssoc {A B C : Smoothing 0} (u : Finset A.Loop → ℤ) (v : Finset B.Loop → ℤ)
    (w : Finset C.Loop → ℤ) :
    tqftMap (Cobordism.ofIso (Smoothing.unionAssoc A B C))
        (tensorEquiv _ _ (tensorEquiv _ _ (u ⊗ₜ v) ⊗ₜ w)) =
      tensorEquiv _ _ (u ⊗ₜ tensorEquiv _ _ (v ⊗ₜ w)) := by
  funext S
  rw [tqftMap_ofIso, tensorEquiv_tmul, tensorEquiv_tmul, tensorEquiv_tmul, tensorEquiv_tmul,
    mul_assoc]
  refine congrArg₂ (· * ·) (congrArg u ?_) (congrArg₂ (· * ·) (congrArg v ?_) (congrArg w ?_))
  · ext l
    exact mem_toLeft.trans (mem_toLeft.trans (mem_map_equiv.trans mem_toLeft.symm))
  · ext l
    exact mem_toRight.trans (mem_toLeft.trans (mem_map_equiv.trans
      (mem_toRight.symm.trans mem_toLeft.symm)))
  · ext l
    exact mem_toRight.trans (mem_map_equiv.trans (mem_toRight.symm.trans mem_toRight.symm))

/-- The group of the empty collection of circles is `ℤ`. -/
noncomputable def unitEquiv : ℤ ≃ₗ[ℤ] (Finset (Smoothing.circles 0).Loop → ℤ) :=
  haveI : Unique (Finset (Smoothing.circles 0).Loop) :=
    ⟨⟨∅⟩, fun _ => Finset.eq_empty_of_forall_notMem fun i => (i : Fin 0).elim0⟩
  (LinearEquiv.funUnique (Finset (Smoothing.circles 0).Loop) ℤ ℤ).symm

/-- An empty first collection of circles can be left out. -/
theorem tqftMap_emptyUnion {A : Smoothing 0} (n : ℤ) (v : Finset A.Loop → ℤ) :
    tqftMap (Cobordism.ofIso (Smoothing.emptyUnion A)) (tensorEquiv _ _ (unitEquiv n ⊗ₜ v)) =
      n • v := by
  funext S
  rw [tqftMap_ofIso, tensorEquiv_tmul]
  change n * _ = n * _
  congr 2
  ext l
  exact mem_toRight.trans mem_map_equiv

/-- An empty second collection of circles can be left out. -/
theorem tqftMap_unionEmpty {A : Smoothing 0} (v : Finset A.Loop → ℤ) (n : ℤ) :
    tqftMap (Cobordism.ofIso (Smoothing.unionEmpty A)) (tensorEquiv _ _ (v ⊗ₜ unitEquiv n)) =
      n • v := by
  funext S
  rw [tqftMap_ofIso, tensorEquiv_tmul]
  change _ * n = n * _
  rw [mul_comm]
  congr 2
  ext l
  exact mem_toLeft.trans mem_map_equiv

/-- The field theory on single surfaces: a functor from the category of closed one-manifolds and
surfaces between them to the abelian groups. -/
noncomputable def onSurfaces : Cob3 0 ⥤ ModuleCat.{0} ℤ :=
  Free.embedding ℤ (Cob3 0) ⋙ CategoryTheory.Quotient.functor (localRel 0) ⋙ tqft

/-- On surfaces the field theory is a monoidal functor: it takes disjoint unions to tensor
products. -/
noncomputable instance : onSurfaces.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := unitEquiv.toModuleIso
      μIso X Y := (tensorEquiv (Cob3.smoothing X) (Cob3.smoothing Y)).toModuleIso
      μIso_hom_natural_left {X Y} f Z := by
        refine ModuleCat.MonoidalCategory.tensor_ext fun v w => ?_
        refine Eq.trans ?_ (tqftMap_disjointUnion (Cob3.cob f)
          (Cobordism.id (Cob3.smoothing Z)) v w).symm
        rw [tqftMap_id]
        rfl
      μIso_hom_natural_right {X Y} Z f := by
        refine ModuleCat.MonoidalCategory.tensor_ext fun v w => ?_
        refine Eq.trans ?_ (tqftMap_disjointUnion (Cobordism.id (Cob3.smoothing Z))
          (Cob3.cob f) v w).symm
        rw [tqftMap_id]
        rfl
      associativity X Y Z :=
        ModuleCat.MonoidalCategory.tensor_ext₃' fun u v w => tqftMap_unionAssoc u v w
      left_unitality X :=
        ModuleCat.MonoidalCategory.tensor_ext fun n w => (tqftMap_emptyUnion n w).symm
      right_unitality X :=
        ModuleCat.MonoidalCategory.tensor_ext fun v n => (tqftMap_unionEmpty v n).symm }

/-- Exchanging two collections of numbered circles exchanges the factors of a tensor. -/
theorem tqftMap_swapBlocks (a b : ℕ) (v : Finset (Smoothing.circles a).Loop → ℤ)
    (w : Finset (Smoothing.circles b).Loop → ℤ) :
    tqftMap (Cobordism.ofIso (renumber (swapBlocks a b)))
        (tqftMap (Cobordism.ofIso (numberUnion a b)) (tensorEquiv _ _ (v ⊗ₜ w))) =
      tqftMap (Cobordism.ofIso (numberUnion b a)) (tensorEquiv _ _ (w ⊗ₜ v)) := by
  have h (x : Fin a ⊕ Fin b) : swapBlocks a b (blocks a b x) = blocks b a x.swap :=
    congrArg (fun z => blocks b a (Sum.swap z)) ((blocks a b).symm_apply_apply x)
  funext S
  rw [tqftMap_ofIso, tqftMap_ofIso, tqftMap_ofIso, tensorEquiv_tmul, tensorEquiv_tmul, mul_comm]
  refine congrArg₂ (· * ·) (congrArg w ?_) (congrArg v ?_)
  · ext l
    refine mem_toRight.trans (mem_map_equiv.trans (mem_map_equiv.trans
      (Iff.trans ?_ (mem_toLeft.trans mem_map_equiv).symm)))
    exact iff_of_eq (congrArg (· ∈ S) (h (Sum.inr l)))
  · ext l
    refine mem_toLeft.trans (mem_map_equiv.trans (mem_map_equiv.trans
      (Iff.trans ?_ (mem_toRight.trans mem_map_equiv).symm)))
    exact iff_of_eq (congrArg (· ∈ S) (h (Sum.inl l)))

/-- The field theory on the surfaces between numbered circles, the category `2Cob`. -/
noncomputable def onTwoCob : TwoCob ⥤ ModuleCat.{0} ℤ :=
  TwoCobTests.toCob3 ⋙ onSurfaces

noncomputable instance : onTwoCob.Monoidal :=
  inferInstanceAs (TwoCobTests.toCob3 ⋙ onSurfaces).Monoidal

/-- **A topological field theory.**  On `2Cob`, the symmetric monoidal category of surfaces with
the disjoint union, the functor is symmetric monoidal: disjoint unions go to tensor products and
the exchange of two collections of circles to the exchange of the factors. -/
theorem nonempty_braided_onTwoCob : Nonempty onTwoCob.Braided :=
  ⟨{ braided := fun X Y => ModuleCat.MonoidalCategory.tensor_ext fun v w =>
      tqftMap_swapBlocks X.card Y.card v w }⟩

end Monoidal

/-! ### The homology of a formal complex -/

section Homology

attribute [local instance] Abelian.hasFiniteBiproducts

variable {k : ℕ} {A : Type 1} [Category.{0} A] [Abelian A] (F : Cob3l k ⥤ A) [F.Additive]

/-- The complex in `A` that an additive functor `F : Cob3l k ⥤ A` makes of a formal complex. -/
noncomputable def chain (Ω : CochainComplex (Mat_ (Cob3l k)) ℤ) : CochainComplex A ℤ :=
  ((Mat_.lift F).mapHomologicalComplex (ComplexShape.up ℤ)).obj Ω

/-- The extension of `F` to formal direct sums is Mathlib's, where that one is defined. -/
theorem matLift_eq_lift : matLift F = Mat_.lift F := rfl

/-- The abelian category may live in any universes: an additive functor to the abelian groups of a
higher universe has homology there. -/
noncomputable example (G : Cob3l k ⥤ ModuleCat.{1} ℤ) [G.Additive] (i : ℤ) :
    KomH (Mat_ (Cob3l k)) ⥤ ModuleCat.{1} ℤ := homology G i

/-- The value of `homology F i` on a formal complex is the homology in degree `i` of the complex
that `F` makes of it. -/
theorem homology_obj (Ω : Kom (Mat_ (Cob3l k))) (i : ℤ) :
    (homology F i).obj ((KomH.quotient (Mat_ (Cob3l k))).obj Ω) = (chain F Ω.obj).homology i :=
  rfl

/-- The value of `homology F i` on the class of a morphism of formal complexes is the map
induced on homology by the chain map that `F` makes of it. -/
theorem homology_map {Ω Ω' : Kom (Mat_ (Cob3l k))} (f : Ω ⟶ Ω') (i : ℤ) :
    (homology F i).map ((KomH.quotient (Mat_ (Cob3l k))).map f) =
      HomologicalComplex.homologyMap
        (((Mat_.lift F).mapHomologicalComplex (ComplexShape.up ℤ)).map f.hom) i :=
  rfl

/-- Homotopic morphisms of formal complexes induce the same map on homology. -/
theorem map_eq_of_homotopic {Ω Ω' : Kom (Mat_ (Cob3l k))} (f g : Ω ⟶ Ω')
    (h : Kom.homotopic (Mat_ (Cob3l k)) f g) (i : ℤ) :
    (homology F i).map ((KomH.quotient (Mat_ (Cob3l k))).map f) =
      (homology F i).map ((KomH.quotient (Mat_ (Cob3l k))).map g) :=
  congrArg (homology F i).map (CategoryTheory.Quotient.sound _ h)

/-- Formal complexes that are isomorphic up to homotopy have isomorphic homology. -/
theorem nonempty_homology_iso {Ω Ω' : Kom (Mat_ (Cob3l k))}
    (e : (KomH.quotient (Mat_ (Cob3l k))).obj Ω ≅ (KomH.quotient (Mat_ (Cob3l k))).obj Ω')
    (i : ℤ) :
    Nonempty ((homology F i).obj ((KomH.quotient (Mat_ (Cob3l k))).obj Ω) ≅
      (homology F i).obj ((KomH.quotient (Mat_ (Cob3l k))).obj Ω')) :=
  ⟨(homology F i).mapIso e⟩

/-- The negative of a morphism induces the negative of its map on homology, so that a morphism
known up to sign induces a map known up to sign. -/
theorem map_neg {Ω Ω' : Kom (Mat_ (Cob3l k))} (f : Ω ⟶ Ω') (i : ℤ) :
    (homology F i).map ((KomH.quotient (Mat_ (Cob3l k))).map (-f)) =
      -(homology F i).map ((KomH.quotient (Mat_ (Cob3l k))).map f) :=
  ((finiteLength (Mat_ (Cob3l k))).ι ⋙
    (Mat_.lift F).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
    HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) i).map_neg

/-- The homology vanishes in the degrees in which the formal complex vanishes. -/
theorem isZero_homology_of_isZero (Ω : Kom (Mat_ (Cob3l k))) (i : ℤ)
    (h : Limits.IsZero (Ω.obj.X i)) :
    Limits.IsZero ((homology F i).obj ((KomH.quotient (Mat_ (Cob3l k))).obj Ω)) :=
  ShortComplex.isZero_homology_of_isZero_X₂ _ ((Mat_.lift F).map_isZero h)

/-- In a degree whose two neighbours carry the zero object, the homology is the value of `F` on
the chain object. -/
theorem nonempty_homology_iso_of_isZero (Ω : Kom (Mat_ (Cob3l k))) (i : ℤ)
    (h : Limits.IsZero (Ω.obj.X (i - 1))) (h' : Limits.IsZero (Ω.obj.X (i + 1))) :
    Nonempty ((homology F i).obj ((KomH.quotient (Mat_ (Cob3l k))).obj Ω) ≅
      (Mat_.lift F).obj (Ω.obj.X i)) := by
  have hf : ((chain F Ω.obj).sc i).f = 0 := by
    refine Limits.IsZero.eq_of_src ?_ _ _
    change Limits.IsZero ((Mat_.lift F).obj (Ω.obj.X ((ComplexShape.up ℤ).prev i)))
    rw [CochainComplex.prev]
    exact (Mat_.lift F).map_isZero h
  have hg : ((chain F Ω.obj).sc i).g = 0 := by
    refine Limits.IsZero.eq_of_tgt ?_ _ _
    change Limits.IsZero ((Mat_.lift F).obj (Ω.obj.X ((ComplexShape.up ℤ).next i)))
    rw [CochainComplex.next]
    exact (Mat_.lift F).map_isZero h'
  exact ⟨(ShortComplex.HomologyData.ofZeros _ hf hg).left.homologyIso⟩

/-- The formal complex concentrated in degree `j` on a single smoothing, as a functor from
`Cob3l k` to the formal complexes. -/
noncomputable def single (k : ℕ) (j : ℤ) : Cob3l k ⥤ Kom (Mat_ (Cob3l k)) :=
  (finiteLength (Mat_ (Cob3l k))).lift
    (Mat_.embedding (Cob3l k) ⋙ HomologicalComplex.single (Mat_ (Cob3l k)) (ComplexShape.up ℤ) j)
    fun X => ⟨j, j, fun i hi =>
      HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) j _ i (by omega)⟩

/-- The homology in degree `j` of the formal complex concentrated in degree `j` on a single
smoothing is the value of `F` on the smoothing, and a cobordism induces on it the map that `F`
assigns to the cobordism. -/
theorem nonempty_single_homology_iso (j : ℤ) :
    Nonempty (single k j ⋙ KomH.quotient (Mat_ (Cob3l k)) ⋙ homology F j ≅ F) := by
  have e1 : KomH.quotient (Mat_ (Cob3l k)) ⋙ homology F j ≅
      (finiteLength (Mat_ (Cob3l k))).ι ⋙
        (Mat_.lift F).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) j :=
    CategoryTheory.Quotient.lift.isLift _ _ _
  have e2 : single k j ⋙ (finiteLength (Mat_ (Cob3l k))).ι ≅
      Mat_.embedding (Cob3l k) ⋙
        HomologicalComplex.single (Mat_ (Cob3l k)) (ComplexShape.up ℤ) j :=
    ObjectProperty.liftCompιIso _ _ _
  exact ⟨Functor.isoWhiskerLeft (single k j) e1 ≪≫
    Functor.isoWhiskerRight e2
      ((Mat_.lift F).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) j) ≪≫
    Functor.isoWhiskerLeft (Mat_.embedding (Cob3l k)) (Functor.isoWhiskerRight
      (HomologicalComplex.singleMapHomologicalComplex (Mat_.lift F) (ComplexShape.up ℤ) j)
      (HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) j)) ≪≫
    Functor.isoWhiskerLeft (Mat_.embedding (Cob3l k) ⋙ Mat_.lift F)
      (HomologicalComplex.homologyFunctorSingleIso A (ComplexShape.up ℤ) j) ≪≫
    (Mat_.embedding (Cob3l k) ⋙ Mat_.lift F).rightUnitor ≪≫
    Mat_.embeddingLiftIso F⟩

/-- The homology of the formal complex concentrated in degree `j` on a single smoothing vanishes
in the other degrees. -/
theorem isZero_single_homology (j : ℤ) (X : Cob3l k) (i : ℤ) (hi : i ≠ j) :
    Limits.IsZero ((homology F i).obj
      ((KomH.quotient (Mat_ (Cob3l k))).obj ((single k j).obj X))) :=
  isZero_homology_of_isZero F _ i
    (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) j _ i hi)

/-- The formal complex with the smoothing `X` in degree `0`, the smoothing `Y` in degree `1` and
the morphism `f` as its only differential. -/
noncomputable def twoTerm {X Y : Cob3l k} (f : X ⟶ Y) : Kom (Mat_ (Cob3l k)) :=
  ⟨HomologicalComplex.double ((Mat_.embedding (Cob3l k)).map f)
      (show (ComplexShape.up ℤ).Rel 0 1 from rfl),
    ⟨0, 1, fun i hi => HomologicalComplex.isZero_double_X _ _ i (by omega) (by omega)⟩⟩

/-- The homology of the two-term formal complex `X ⟶ Y` with the differential `f` is the kernel
of `F f` in degree `0` and the cokernel of `F f` in degree `1`. -/
theorem nonempty_twoTerm_homology_iso {X Y : Cob3l k} (f : X ⟶ Y) :
    Nonempty ((homology F 0).obj ((KomH.quotient (Mat_ (Cob3l k))).obj (twoTerm f)) ≅
        Limits.kernel (F.map f)) ∧
      Nonempty ((homology F 1).obj ((KomH.quotient (Mat_ (Cob3l k))).obj (twoTerm f)) ≅
        Limits.cokernel (F.map f)) := by
  have h01 : (ComplexShape.up ℤ).Rel 0 1 := rfl
  let D := HomologicalComplex.double ((Mat_.embedding (Cob3l k)).map f) h01
  let a₀ : (Mat_.lift F).obj (D.X 0) ≅ F.obj X :=
    (Mat_.lift F).mapIso (HomologicalComplex.doubleXIso₀ _ h01) ≪≫
      (Mat_.embeddingLiftIso F).app X
  let a₁ : (Mat_.lift F).obj (D.X 1) ≅ F.obj Y :=
    (Mat_.lift F).mapIso (HomologicalComplex.doubleXIso₁ _ h01 (by decide)) ≪≫
      (Mat_.embeddingLiftIso F).app Y
  have w : (Mat_.lift F).map (D.d 0 1) ≫ a₁.hom = a₀.hom ≫ F.map f := by
    have hn : (Mat_.lift F).map ((Mat_.embedding (Cob3l k)).map f) ≫
        (Mat_.embeddingLiftIso F).hom.app Y = (Mat_.embeddingLiftIso F).hom.app X ≫ F.map f :=
      (Mat_.embeddingLiftIso F).hom.naturality f
    have hd : D.d 0 1 = (HomologicalComplex.doubleXIso₀ _ h01).hom ≫
        (Mat_.embedding (Cob3l k)).map f ≫
        (HomologicalComplex.doubleXIso₁ _ h01 (by decide)).inv :=
      HomologicalComplex.double_d _ h01 (by decide)
    rw [hd]
    simp only [a₀, a₁, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Functor.map_comp,
      Category.assoc, Iso.map_inv_hom_id_assoc, hn]
  constructor
  · have hf : ((chain F D).sc' (-1) 0 1).f = 0 :=
      Limits.IsZero.eq_of_src ((Mat_.lift F).map_isZero
        (HomologicalComplex.isZero_double_X _ h01 (-1) (by decide) (by decide))) _ _
    exact ⟨(chain F D).homologyIsoSc' (-1) 0 1 (by simp) (by simp) ≪≫
      (ShortComplex.HomologyData.ofIsLimitKernelFork _ hf _
        (Limits.kernelIsKernel ((chain F D).sc' (-1) 0 1).g)).left.homologyIso ≪≫
      Limits.kernel.mapIso ((Mat_.lift F).map (D.d 0 1)) (F.map f) a₀ a₁ w⟩
  · have hg : ((chain F D).sc' 0 1 2).g = 0 :=
      Limits.IsZero.eq_of_tgt ((Mat_.lift F).map_isZero
        (HomologicalComplex.isZero_double_X _ h01 2 (by decide) (by decide))) _ _
    exact ⟨(chain F D).homologyIsoSc' 0 1 2 (by simp) (by simp) ≪≫
      (ShortComplex.HomologyData.ofIsColimitCokernelCofork _ hg _
        (Limits.cokernelIsCokernel ((chain F D).sc' 0 1 2).f)).left.homologyIso ≪≫
      Limits.cokernel.mapIso ((Mat_.lift F).map (D.d 0 1)) (F.map f) a₀ a₁ w⟩

end Homology

/-- Under Khovanov's field theory a closed torus, as an endomorphism of the formal complex of
the empty smoothing, induces multiplication by `2` on homology, and a closed sphere induces
zero. -/
theorem map_single_closedSurface :
    (homology tqft 0).map ((KomH.quotient (Mat_ (Cob3l 0))).map
      ((single 0 0).map (Cob3l.homMk (closedSurface 1)))) = (2 : ℤ) • 𝟙 _ ∧
    (homology tqft 0).map ((KomH.quotient (Mat_ (Cob3l 0))).map
      ((single 0 0).map (Cob3l.homMk (closedSurface 0)))) = 0 := by
  obtain ⟨e⟩ := nonempty_single_homology_iso tqft 0
  have h1 : tqft.map (Cob3l.homMk (closedSurface 1)) =
      (2 : ℤ) • 𝟙 _ :=
    ModuleCat.hom_ext (((tqftMap_addClosed (Cobordism.id (loops 0))).2.1).trans
      (congrArg ((2 : ℤ) • ·) (tqftMap_id (loops 0))))
  have h0 : tqft.map (Cob3l.homMk (closedSurface 0)) = 0 :=
    ModuleCat.hom_ext (tqftMap_addClosed (Cobordism.id (loops 0))).1
  constructor
  · have hn := e.hom.naturality (Cob3l.homMk (closedSurface 1))
    rw [h1, Preadditive.comp_zsmul, Category.comp_id] at hn
    refine (cancel_mono (e.hom.app (Cob3l.of (loops 0)))).1 ?_
    rw [Preadditive.zsmul_comp, Category.id_comp]
    exact hn
  · have hn := e.hom.naturality (Cob3l.homMk (closedSurface 0))
    rw [h0, Limits.comp_zero] at hn
    refine (cancel_mono (e.hom.app (Cob3l.of (loops 0)))).1 ?_
    rw [Limits.zero_comp]
    exact hn

/-- A vector of the group of the empty smoothing is a multiple of the generator. -/
theorem eq_smul_one (v : Finset (loops 0).Loop → ℤ) : v = v ∅ • one := by
  funext S
  have hS : ∀ S : Finset (loops 0).Loop, S = ∅ := by decide
  rw [hS S]
  exact (mul_one (v ∅)).symm

/-- A vector of the group of a loop is a combination of `v₊` and `v₋`. -/
theorem eq_smul_vPlus_add_smul_vMinus (x : Finset (loops 1).Loop → ℤ) :
    x = x ∅ • vPlus + x {(0 : Fin 1)} • vMinus := by
  funext S
  have hS : ∀ S : Finset (loops 1).Loop, S = ∅ ∨ S = {(0 : Fin 1)} := by decide
  have h1 : vPlus ∅ = 1 ∧ vMinus ∅ = 0 ∧ vPlus {(0 : Fin 1)} = 0 ∧
      vMinus {(0 : Fin 1)} = 1 := by decide
  rcases hS S with rfl | rfl
  · change x ∅ = x ∅ * vPlus ∅ + x {(0 : Fin 1)} * vMinus ∅
    rw [h1.1, h1.2.1, mul_one, mul_zero, add_zero]
  · change x {(0 : Fin 1)} = x ∅ * vPlus {(0 : Fin 1)} + x {(0 : Fin 1)} * vMinus {(0 : Fin 1)}
    rw [h1.2.2.1, h1.2.2.2, mul_one, mul_zero, zero_add]

/-- The disk bounded by a top loop acts as `ε : n ↦ n v₊`, and the disk bounded by a bottom loop
as `η`, which takes a vector to its coefficient of `v₋`. -/
theorem tqftMap_birth_apply (v : Finset (loops 0).Loop → ℤ)
    (x : Finset (loops 1).Loop → ℤ) :
    tqftMap birth v = v ∅ • vPlus ∧ tqftMap death x = x {(0 : Fin 1)} • one := by
  constructor
  · conv_lhs => rw [eq_smul_one v]
    rw [LinearMap.map_smul, tqftMap_birth]
  · conv_lhs => rw [eq_smul_vPlus_add_smul_vMinus x]
    rw [LinearMap.map_add, LinearMap.map_smul, LinearMap.map_smul, tqftMap_death.1,
      tqftMap_death.2, smul_zero, zero_add]

/-- **The birth of a circle.**  Khovanov's field theory makes of the formal complex `∅ ⟶ ○`,
whose differential is the disk bounded by the circle, the complex `ℤ ⟶ V`, `1 ↦ v₊`.  Its
homology vanishes in degree `0`, and in degree `1` it is the integers: the quotient of `V` by
`v₊`, on which `η` induces an isomorphism. -/
theorem twoTerm_birth_homology :
    Limits.IsZero ((homology tqft 0).obj
        ((KomH.quotient (Mat_ (Cob3l 0))).obj (twoTerm (Cob3l.homMk birth)))) ∧
      Nonempty ((homology tqft 1).obj
        ((KomH.quotient (Mat_ (Cob3l 0))).obj (twoTerm (Cob3l.homMk birth))) ≅
          ModuleCat.of ℤ ℤ) := by
  obtain ⟨⟨e0⟩, ⟨e1⟩⟩ := nonempty_twoTerm_homology_iso tqft (Cob3l.homMk birth)
  have hone : one ∅ = 1 ∧ vPlus ∅ = 1 := by decide
  have hinj : Function.Injective (tqft.map (Cob3l.homMk birth)) := by
    refine (injective_iff_map_eq_zero (tqftMap birth)).2
      fun (v : Finset (loops 0).Loop → ℤ) hv => ?_
    rw [(tqftMap_birth_apply v 0).1] at hv
    have h : v ∅ * vPlus ∅ = 0 := congrFun hv ∅
    rw [hone.2, mul_one] at h
    rw [eq_smul_one v, h]
    exact zero_smul ℤ one
  have hsurj : Function.Surjective (tqft.map (Cob3l.homMk death)) :=
    fun (w : Finset (loops 0).Loop → ℤ) =>
      ⟨w ∅ • vMinus, ((LinearMap.map_smul (tqftMap death) (w ∅) vMinus).trans
        (congrArg (w ∅ • ·) tqftMap_death.2)).trans (eq_smul_one w).symm⟩
  have hzero : tqft.map (Cob3l.homMk birth) ≫ tqft.map (Cob3l.homMk death) = 0 :=
    ModuleCat.hom_ext (LinearMap.ext fun (v : Finset (loops 0).Loop → ℤ) =>
      (congrArg (tqftMap death) (tqftMap_birth_apply v 0).1).trans
        ((LinearMap.map_smul (tqftMap death) (v ∅) vPlus).trans
          ((congrArg (v ∅ • ·) tqftMap_death.1).trans (smul_zero (v ∅)))))
  have hex : (ShortComplex.mk _ _ hzero).Exact := by
    refine (ShortComplex.moduleCat_exact_iff _).2
      fun (x : Finset (loops 1).Loop → ℤ) (hx : tqftMap death x = 0) => ?_
    rw [(tqftMap_birth_apply 0 x).2] at hx
    have h : x {(0 : Fin 1)} * one ∅ = 0 := congrFun hx ∅
    rw [hone.1, mul_one] at h
    refine ⟨x ∅ • one, ?_⟩
    change tqftMap birth (x ∅ • one) = x
    conv_rhs => rw [eq_smul_vPlus_add_smul_vMinus x, h, zero_smul, add_zero]
    rw [LinearMap.map_smul, tqftMap_birth]
  have : Mono (tqft.map (Cob3l.homMk birth)) := (ModuleCat.mono_iff_injective _).2 hinj
  have : Epi (ShortComplex.mk _ _ hzero).g := (ModuleCat.epi_iff_surjective _).2 hsurj
  exact ⟨(Limits.isZero_kernel_of_mono _).of_iso e0,
    ⟨e1 ≪≫ (Limits.cokernelIsCokernel _).coconePointUniqueUpToIso hex.gIsCokernel ≪≫
      (LinearEquiv.funUnique (Finset (Fin 0)) ℤ ℤ).toModuleIso⟩⟩

/-! ### Link diagrams -/

/-- The diagram of `n` disjoint round circles, without crossings, none of them inside another,
all run through counterclockwise. -/
def unlink (n : ℕ) : OrientedTangleDiagram [] :=
  OrientedTangleDiagram.circles n fun _ => true

/-- The group `Hⁱ(F [[T]])` of a link diagram `T`. -/
noncomputable def diagramHomology (T : OrientedTangleDiagram []) (lo : LinearOrder T.Crossing)
    (so : LinearOrder T.State) (i : ℤ) : ModuleCat.{0} ℤ :=
  (homology tqft i).obj ((KomH.quotient (Mat_ (Cob3l 0))).obj (bracket T lo so))

/-- Without crossings the cube of a diagram is a point, and its formal complex is concentrated
in degree `0`. -/
theorem exists_bracket_eq_of_crossingless (T : OrientedTangleDiagram []) (hT : T.numCrossings = 0)
    (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) :
    ∃ h : IsCommCube T.cubeEdgeMap, bracket T lo so =
      ⟨cubeComplex T.cubeEdgeMap h lo so 0, finiteLength_cubeComplex _ h lo so _⟩ := by
  have : IsEmpty T.Crossing := by
    unfold TangleDiagram.Crossing
    rw [hT]
    infer_instance
  have hheight : ∀ s : T.State, cubeHeight s = 0 := fun s =>
    Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun c => isEmptyElim c)
  have hcomm : IsCommCube T.cubeEdgeMap := by
    intro s s₁ s₂ t h
    have := h.2
    rw [hheight, hheight] at this
    omega
  have hneg : T.numNegative = 0 :=
    Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun c => isEmptyElim c)
  refine ⟨hcomm, ?_⟩
  unfold bracket
  rw [dif_pos hcomm]
  congr 1
  rw [hneg]
  rfl

/-- The homology of a link diagram without crossings, made of `n` closed curves, is
concentrated in degree `0`, where it is the `n`-th tensor power of `V`: the free abelian group
on the sets of closed curves. -/
theorem diagramHomology_of_crossingless (T : OrientedTangleDiagram []) (hT : T.numCrossings = 0)
    (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) :
    (∀ i : ℤ, i ≠ 0 → Limits.IsZero (diagramHomology T lo so i)) ∧
      Nonempty (diagramHomology T lo so 0 ≅ ModuleCat.of ℤ (Finset (Fin T.arcs.loops) → ℤ)) := by
  obtain ⟨h, hb⟩ := exists_bracket_eq_of_crossingless T hT lo so
  have hE : IsEmpty T.Crossing := by
    unfold TangleDiagram.Crossing
    rw [hT]
    infer_instance
  have hcard : (Fintype.card T.Crossing : ℤ) = 0 := by
    rw [Fintype.card_eq_zero]
    rfl
  unfold diagramHomology
  rw [hb]
  refine ⟨fun i hi => isZero_homology_of_isZero tqft _ i
    (isZero_cubeComplex_X _ h lo so 0 i (by omega)), ?_⟩
  obtain ⟨e⟩ := nonempty_homology_iso_of_isZero tqft
    ⟨cubeComplex T.cubeEdgeMap h lo so 0, finiteLength_cubeComplex _ h lo so _⟩ 0
    (isZero_cubeComplex_X _ h lo so 0 _ (by omega))
    (isZero_cubeComplex_X _ h lo so 0 _ (by omega))
  have hc : (cubeLayer T.Crossing 0 0).card = 1 := by
    have : cubeLayer T.Crossing 0 0 = Finset.univ := by
      refine Finset.filter_true_of_mem fun s _ => ?_
      have : cubeHeight s = 0 :=
        Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun c => isEmptyElim c)
      rw [this]
      rfl
    rw [this, Finset.card_univ]
    exact Fintype.card_unique
  have hU : Unique (Fin (cubeLayer T.Crossing 0 0).card) :=
    ⟨⟨⟨0, by omega⟩⟩, fun a => Fin.ext (by have := a.isLt; omega)⟩
  let s₀ : T.State := cubeVertex so 0 0 default
  have e2 : (Mat_.lift tqft).obj
      ((cubeComplex T.cubeEdgeMap h lo so 0).X 0) ≅
      ModuleCat.of ℤ (Finset (T.smoothing s₀).Loop → ℤ) :=
    Limits.biproductUniqueIso fun a : Fin (cubeLayer T.Crossing 0 0).card =>
      tqft.obj (Cob3l.of (T.smoothing (cubeVertex so 0 0 a)))
  have hS : IsEmpty (T.arcs.SubstLoop fun c =>
      (crossingSmoothing (T.oddOver c) (s₀ c)).toArcDiagram) := by
    refine ⟨fun γ => ?_⟩
    obtain ⟨c, -⟩ := γ
    induction c using Quotient.inductionOn with
    | _ z =>
      rcases z with (q | ⟨c, -⟩) | ⟨c, -⟩
      · exact q.elim0
      · exact isEmptyElim c
      · exact isEmptyElim c
  have hSig : IsEmpty (Σ c : T.Crossing, (crossingSmoothing (T.oddOver c) (s₀ c)).Loop) :=
    ⟨fun x => isEmptyElim x.1⟩
  let eL : (T.smoothing s₀).Loop ≃ Fin T.arcs.loops := Equiv.sumEmpty _ _
  exact ⟨e ≪≫ e2 ≪≫
    (LinearEquiv.funCongrLeft ℤ ℤ (Equiv.finsetCongr eL.symm)).toModuleIso⟩

/-- The homology of the empty link diagram is the integers, in degree `0`. -/
theorem diagramHomology_empty (lo : LinearOrder (unlink 0).Crossing)
    (so : LinearOrder (unlink 0).State) :
    Nonempty (diagramHomology (unlink 0) lo so 0 ≅ ModuleCat.of ℤ ℤ) ∧
      ∀ i : ℤ, i ≠ 0 → Limits.IsZero (diagramHomology (unlink 0) lo so i) := by
  obtain ⟨h0, ⟨e⟩⟩ := diagramHomology_of_crossingless (unlink 0) rfl lo so
  exact ⟨⟨e ≪≫ (LinearEquiv.funUnique (Finset (Fin 0)) ℤ ℤ).toModuleIso⟩, h0⟩

/-- The homology of a round circle is free of rank two, in degree `0`. -/
theorem diagramHomology_circle (lo : LinearOrder (unlink 1).Crossing)
    (so : LinearOrder (unlink 1).State) :
    Nonempty (diagramHomology (unlink 1) lo so 0 ≅ ModuleCat.of ℤ (Fin 2 → ℤ)) ∧
      ∀ i : ℤ, i ≠ 0 → Limits.IsZero (diagramHomology (unlink 1) lo so i) := by
  obtain ⟨h0, ⟨e⟩⟩ := diagramHomology_of_crossingless (unlink 1) rfl lo so
  exact ⟨⟨e ≪≫ (LinearEquiv.funCongrLeft ℤ ℤ (Fintype.equivFinOfCardEq
    (show Fintype.card (Finset (Fin 1)) = 2 from rfl)).symm).toModuleIso⟩, h0⟩

/-! ### The homology of planar codes -/

/-- On the empty diagram the homology of the formal complex in height `0` is the Khovanov
homology `KhovanovB.homology` of the empty planar code over the integers in the bidegree `(0, 0)`;
both are the integers. -/
theorem nonempty_diagramHomology_empty_linearEquiv_khovanov
    (lo : LinearOrder (unlink 0).Crossing) (so : LinearOrder (unlink 0).State)
    (o : (Diagram.Example.unlink 0).Orientation) :
    Nonempty (diagramHomology (unlink 0) lo so 0 ≃ₗ[ℤ]
      KhovanovB.homology ℤ (Diagram.Example.unlink 0) o 0 0) := by
  obtain ⟨⟨e⟩, -⟩ := diagramHomology_empty lo so
  obtain ⟨⟨e'⟩, -⟩ := KhovanovB.HomologySanity.homology_empty ℤ o
  exact ⟨e.toLinearEquiv.trans e'.symm⟩

/-- On the round circle the homology of the formal complex in height `0` is the sum over the
degrees of the Khovanov homology `KhovanovB.homology` of the planar code of the circle over the
integers in height `0`: the two groups of the bidegrees `(0, 1)` and `(0, -1)`. -/
theorem nonempty_diagramHomology_circle_linearEquiv_khovanov
    (lo : LinearOrder (unlink 1).Crossing) (so : LinearOrder (unlink 1).State)
    (o : Diagram.Example.unknot.Orientation) :
    Nonempty (diagramHomology (unlink 1) lo so 0 ≃ₗ[ℤ]
      (KhovanovB.homology ℤ Diagram.Example.unknot o 0 1 ×
        KhovanovB.homology ℤ Diagram.Example.unknot o 0 (-1))) := by
  obtain ⟨⟨e⟩, -⟩ := diagramHomology_circle lo so
  obtain ⟨⟨e₁⟩, ⟨e₂⟩⟩ := KhovanovB.HomologySanity.homology_unknot ℤ o
  exact ⟨e.toLinearEquiv.trans
    ((LinearEquiv.piFinTwo ℤ fun _ : Fin 2 => ℤ).trans (e₁.symm.prodCongr e₂.symm))⟩

end KhovanovHomologySanity

end BarNatan
