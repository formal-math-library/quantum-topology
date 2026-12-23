import Canon.AlgebraicTopology.Operad.AssociatedMonad
import Canon.AlgebraicTopology.Operad.Degeneracy.Sanity
import Canon.AlgebraicTopology.Operad.Monad.Sanity
import Canon.Lemmas.AlgebraicTopology.OperadMonadWeakHausdorff
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Connected.Clopen

/-!
# The monad associated to an operad: tests

Tests of `Operad.monad C` and of its parts: the space `CX = Operad.monad.Space C x₀` of a space
`X` with the base point `x₀`, its classes `[c, y] = Operad.monad.mk x₀ c y` and the maps `Cf`,
`η` and `μ`.

* The two relations in the source's form, with the source's actions of the permutations
  (`rel_iff`, `mk_smul`), and their consequences: a base point among the labels is deleted
  (`mk_cons_base`, `mk_snoc_base`, `mk_middle_base`, `mk_const_base`).
* The labels other than the base point of a class, as a multiset, do not depend on the
  representative (`letters`); hence `η` is injective, and `[c, y]` is the base point only when
  all the entries of `y` are the base point (`unit_injective`, `mk_eq_base_iff`).
* An algebra over the operad is an algebra over the monad (`exists_eval`).
* The source's formulas for `μ`, `η` and `Cf` (`mul_mk_mk`, `mul_mk_unit`, `letters_mul`,
  `letters_map`, and `monad_eta`, `monad_mu_mk`, `monad_map_mk` for the monad itself).
* The products `C(j) × Xʲ` have the compactly generated topology of the product
  (`summand_topology_eq`, `continuous_summand_iff`), and the topology of `CX` is the quotient
  topology of the whole disjoint union (`isOpen_iff`); `CX` is discrete over discrete data and
  is not discrete over the real line.
* The source's spaces are weak Hausdorff: the image of every continuous map from a compact
  Hausdorff space is closed.  When `X` and the spaces `C(j)` are weak Hausdorff, so are the
  products `C(j) × Xʲ` and the quotient `CX` (`isClosed_range_summand_of_weakHausdorff`,
  `isClosed_range_of_weakHausdorff`), for instance over the real line and the operad of points
  (`isClosed_range_comm_real`).
* The filtration: `F₀CX` is the base point, the stages are closed when the base point of `X` is
  closed, and `FₖCX` is the set of the classes with at most `k` labels other than the base point
  (`stage_zero`, `isClosed_stage`, `mem_stage_iff`); a class has one representative without the
  base point among its labels, up to the permutations (`exists_mk_ne`, `mk_eq_mk_iff_of_ne`).
* Examples: over the operad of permutations, `CX` is the set of words and `μ` is not
  commutative; over the operad of points, `CX` is the set of finite multisets, and it is the set
  of the natural numbers when `X` is the two-point space.
-/

namespace OperadMonadSanity

universe u

open CategoryTheory Topology Operad Operad.monad

variable {C : Operad.{u}} {X : Type u}

/-! ### The classes and the two relations -/

/-- Two pairs have the same class in `CX` exactly when they are related by the smallest
equivalence relation that contains the generating relation. -/
theorem mk_eq_mk_iff (x₀ : X) {j j' : ℕ} (c : C.ops j) (y : Fin j → X) (c' : C.ops j')
    (y' : Fin j' → X) :
    mk x₀ c y = mk x₀ c' y' ↔ Relation.EqvGen (Rel C x₀) ⟨j, c, y⟩ ⟨j', c', y'⟩ :=
  Quot.eq

/-- The generating relation in the source's form: `(σᵢ c, y) ≈ (c, sᵢ y)` and
`(c σ, y) ≈ (c, σ y)`, where `c σ = relabel σ⁻¹ c` is the right action of a permutation on the
operations and `σ y = y ∘ σ⁻¹` is the left action on the tuples. -/
theorem rel_iff (x₀ : X) (p q : Σ j, C.ops j × (Fin j → X)) :
    Rel C x₀ p q ↔
      (∃ (j : ℕ) (i : Fin (j + 1)) (c : C.ops (j + 1)) (y : Fin j → X),
        p = ⟨j, C.degeneracy i c, y⟩ ∧ q = ⟨j + 1, c, Fin.insertNth i x₀ y⟩) ∨
      ∃ (j : ℕ) (σ : Equiv.Perm (Fin j)) (c : C.ops j) (y : Fin j → X),
        p = ⟨j, C.relabel σ⁻¹ c, y⟩ ∧ q = ⟨j, c, y ∘ ⇑σ⁻¹⟩ := by
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨j, σ, c, y, rfl, rfl⟩
    exact ⟨j, σ⁻¹, c, y, by rw [inv_inv], by rw [inv_inv]⟩
  · rintro ⟨j, σ, c, y, rfl, rfl⟩
    exact ⟨j, σ⁻¹, c, y, rfl, rfl⟩

/-- The source's conventions: `c ↦ c σ = relabel σ⁻¹ c` is a right action of the permutations
on the operations, `y ↦ σ y = y ∘ σ⁻¹` is a left action on the tuples, and
`[c σ, y] = [c, σ y]`. -/
theorem mk_smul (x₀ : X) {j : ℕ} (σ τ : Equiv.Perm (Fin j)) (c : C.ops j) (y : Fin j → X) :
    C.relabel (σ * τ)⁻¹ c = C.relabel τ⁻¹ (C.relabel σ⁻¹ c) ∧
      y ∘ ⇑(σ * τ)⁻¹ = (y ∘ ⇑τ⁻¹) ∘ ⇑σ⁻¹ ∧
      mk x₀ (C.relabel σ⁻¹ c) y = mk x₀ c (y ∘ ⇑σ⁻¹) := by
  refine ⟨?_, ?_, mk_relabel_perm x₀ σ⁻¹ c y⟩
  · rw [mul_inv_rev]
    exact C.relabel_trans σ⁻¹ τ⁻¹ c
  · rw [mul_inv_rev]
    rfl

/-- `[relabel e c, y] = [c, y ∘ e]` for every bijection `e` between two arities. -/
theorem mk_relabel (x₀ : X) {m n : ℕ} (e : Fin m ≃ Fin n) (c : C.ops m) (y : Fin n → X) :
    mk x₀ (C.relabel e c) y = mk x₀ c (y ∘ e) := by
  obtain rfl : m = n := Fin.equiv_iff_eq.1 ⟨e⟩
  exact mk_relabel_perm x₀ e c y

/-- Exchanging two inputs: `[relabel (0 1) c, (a, b)] = [c, (b, a)]`. -/
theorem mk_swap (x₀ a b : X) (c : C.ops 2) :
    mk x₀ (C.relabel (Equiv.swap 0 1) c) ![a, b] = mk x₀ c ![b, a] := by
  have h : (![b, a] : Fin 2 → X) = ![a, b] ∘ Equiv.swap 0 1 := by
    funext i
    fin_cases i <;> rfl
  rw [h]
  exact mk_relabel_perm x₀ _ c _

/-- A base point in the first place is deleted: `[c, (x₀, y₁, …, yⱼ)] = [σ₀ c, (y₁, …, yⱼ)]`. -/
theorem mk_cons_base (x₀ : X) {j : ℕ} (c : C.ops (j + 1)) (y : Fin j → X) :
    mk x₀ c (Fin.cons x₀ y : Fin (j + 1) → X) = mk x₀ (C.degeneracy 0 c) y := by
  rw [mk_degeneracy, Fin.insertNth_zero']

/-- A base point in the last place is deleted: `[c, (y₁, …, yⱼ, x₀)] = [σⱼ c, (y₁, …, yⱼ)]`. -/
theorem mk_snoc_base (x₀ : X) {j : ℕ} (c : C.ops (j + 1)) (y : Fin j → X) :
    mk x₀ c (Fin.snoc y x₀ : Fin (j + 1) → X) = mk x₀ (C.degeneracy (Fin.last j) c) y := by
  rw [mk_degeneracy, Fin.insertNth_last']

/-- A base point in the middle is deleted: `[c, (a, x₀, b)] = [σ₁ c, (a, b)]`. -/
theorem mk_middle_base (x₀ a b : X) (c : C.ops 3) :
    mk x₀ c ![a, x₀, b] = mk x₀ (C.degeneracy 1 c) ![a, b] := by
  have h : (![a, x₀, b] : Fin 3 → X) = Fin.insertNth 1 x₀ ![a, b] := by
    funext i
    fin_cases i <;> rfl
  rw [h, mk_degeneracy]

/-- A pair of base points is the base point of `CX`: `[c, (x₀, …, x₀)] = [∗, ∅]`. -/
theorem mk_const_base (x₀ : X) : ∀ {j : ℕ} (c : C.ops j), mk x₀ c (fun _ => x₀) = base C x₀
  | 0, c => by
    rw [Subsingleton.elim c default]
    exact congrArg (mk x₀ default) (funext fun i => i.elim0)
  | j + 1, c => by
    have h : (fun _ : Fin (j + 1) => x₀) = Fin.insertNth 0 x₀ fun _ => x₀ := by
      funext i
      refine Fin.cases ?_ (fun l => ?_) i
      · rw [Fin.insertNth_apply_same]
      · rw [← Fin.succAbove_zero, Fin.insertNth_apply_succAbove]
    rw [h, ← mk_degeneracy]
    exact mk_const_base x₀ _

open scoped Classical in
/-- The multiset of the labels other than the base point of a class `[c, y]`; it does not depend
on the representative (a device of the tests). -/
noncomputable def letters (C : Operad.{u}) (x₀ : X) : Space C x₀ → Multiset X :=
  Quot.lift (fun p => ∑ r, if p.2.2 r = x₀ then 0 else {p.2.2 r}) (by
    rintro _ _ (⟨j, i, c, y, rfl, rfl⟩ | ⟨j, σ, c, y, rfl, rfl⟩)
    · simp only [Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same,
        Fin.insertNth_apply_succAbove, ↓reduceIte, zero_add]
    · exact (Equiv.sum_comp σ fun r => if y r = x₀ then 0 else {y r}).symm)

open scoped Classical in
/-- The labels of `[c, y]` other than the base point. -/
theorem letters_mk (x₀ : X) {j : ℕ} (c : C.ops j) (y : Fin j → X) :
    letters C x₀ (mk x₀ c y) = ∑ r, if y r = x₀ then 0 else {y r} :=
  rfl

/-- The base point of `CX` has no labels. -/
theorem letters_base (x₀ : X) : letters C x₀ (base C x₀) = 0 := by
  rw [base, letters_mk, Finset.univ_eq_empty, Finset.sum_empty]

/-- `η(x)` has the one label `x`, for `x` other than the base point. -/
theorem letters_unit {x₀ x : X} (hx : x ≠ x₀) : letters C x₀ (unit C x₀ x) = {x} := by
  rw [unit, letters_mk]
  simp only [hx, ↓reduceIte, Finset.univ_unique, Finset.sum_const, Finset.card_singleton,
    one_smul]

/-- `η(x)` is the base point of `CX` only for the base point `x = x₀` of `X`. -/
theorem unit_eq_base_iff (x₀ x : X) : unit C x₀ x = base C x₀ ↔ x = x₀ := by
  refine ⟨fun h => ?_, fun h => by rw [h]; exact unit_base x₀⟩
  by_contra hx
  have h1 := congrArg (letters C x₀) h
  rw [letters_unit hx, letters_base] at h1
  exact Multiset.singleton_ne_zero x h1

/-- `η` is injective. -/
theorem unit_injective (x₀ : X) : Function.Injective (unit C x₀) := by
  intro x x' h
  by_cases hx : x = x₀
  · subst hx
    exact ((unit_eq_base_iff x x').1 (h.symm.trans (unit_base x))).symm
  · by_cases hx' : x' = x₀
    · subst hx'
      exact (unit_eq_base_iff x' x).1 (h.trans (unit_base x'))
    · have h1 := congrArg (letters C x₀) h
      rw [letters_unit hx, letters_unit hx'] at h1
      exact Multiset.singleton_inj.1 h1

/-- The class `[c, y]` is the base point of `CX` exactly when all the entries of `y` are the
base point of `X`. -/
theorem mk_eq_base_iff (x₀ : X) {j : ℕ} (c : C.ops j) (y : Fin j → X) :
    mk x₀ c y = base C x₀ ↔ ∀ i, y i = x₀ := by
  classical
  refine ⟨fun h i => ?_, fun h => ?_⟩
  · have h1 := congrArg (letters C x₀) h
    rw [letters_mk, letters_base, Finset.sum_eq_zero_iff] at h1
    by_contra hi
    have h2 := h1 i (Finset.mem_univ i)
    rw [if_neg hi] at h2
    exact Multiset.singleton_ne_zero _ h2
  · rw [show y = fun _ => x₀ from funext h]
    exact mk_const_base x₀ c

/-- Over a one-point space, `CX` is a point. -/
theorem subsingleton_punit : Subsingleton (Space C PUnit.unit.{u + 1}) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨j, c, y, rfl⟩ := exists_mk _ a
  obtain ⟨j', c', y', rfl⟩ := exists_mk _ b
  exact ((mk_eq_base_iff _ c y).2 fun _ => rfl).trans ((mk_eq_base_iff _ c' y').2 fun _ => rfl).symm

/-! ### The maps `Cf`, `η` and `μ` -/

/-- The action of an operation on classes does not depend on the representatives of the
classes: `(c, [d₁, y₁], …, [dₖ, yₖ]) ↦ [γ(c; d₁, …, dₖ), (y₁, …, yₖ)]` for all `dᵢ` and `yᵢ`. -/
theorem act_mk_mk (x₀ : X) {k : ℕ} (js : Fin k → ℕ) (c : C.ops k) (d : ∀ i, C.ops (js i))
    (y : ∀ i, Fin (js i) → X) :
    act x₀ c (fun i => mk x₀ (d i) (y i)) =
      mk x₀ (C.comp js c d) fun m => y (finSigmaFinEquiv.symm m).1 (finSigmaFinEquiv.symm m).2 :=
  act_mk x₀ c fun i => ⟨js i, d i, y i⟩

/-- The source's formula for `μ`, on any representatives of the inner classes:
`μ [c, [d₁, y₁], …, [dₖ, yₖ]] = [γ(c; d₁, …, dₖ), (y₁, …, yₖ)]`, where the tuples `yᵢ` are
concatenated in the order of the inputs of `c`. -/
theorem mul_mk_mk (x₀ : X) {k : ℕ} (js : Fin k → ℕ) (c : C.ops k) (d : ∀ i, C.ops (js i))
    (y : ∀ i, Fin (js i) → X) :
    mul C x₀ (mk (base C x₀) c fun i => mk x₀ (d i) (y i)) =
      mk x₀ (C.comp js c d) fun m => y (finSigmaFinEquiv.symm m).1 (finSigmaFinEquiv.symm m).2 :=
  act_mk x₀ c fun i => ⟨js i, d i, y i⟩

/-- `μ [c, η(y₁), …, η(yₖ)] = [c, (y₁, …, yₖ)]`: the classes of one label are put in the
order of the inputs of `c`. -/
theorem mul_mk_unit (x₀ : X) {k : ℕ} (c : C.ops k) (y : Fin k → X) :
    mul C x₀ (mk (base C x₀) c fun i => unit C x₀ (y i)) = mk x₀ c y :=
  mul_map_unit x₀ (mk x₀ c y)

/-- `μ [1, z] = z`: the unit of the operad acts as the identity on `CX`. -/
theorem mul_mk_one (x₀ : X) (z : Space C x₀) : mul C x₀ (mk (base C x₀) C.one fun _ => z) = z :=
  mul_unit x₀ z

/-- In an algebra over the operad, with action `θ`, the map `ε [c, y] = θ(c; y)` is well defined
on `CX`, since the two relations hold in every algebra, and it is an action of the monad on `X`:
`ε η = id` and `ε μ = ε Cε`. -/
theorem exists_eval [TopologicalSpace X] {x₀ : X} (A : C.Algebra X x₀) :
    ∃ (ε : Space C x₀ → X) (hε : ε (base C x₀) = x₀),
      (∀ (j : ℕ) (c : C.ops j) (y : Fin j → X), ε (mk x₀ c y) = A.act c y) ∧
      (∀ x, ε (unit C x₀ x) = x) ∧
      ∀ z : Space C (base C x₀), ε (mul C x₀ z) = ε (map C ε hε z) := by
  refine ⟨Quot.lift (fun p => A.act p.2.1 p.2.2) ?_, A.act_zero, fun j c y => rfl,
    fun x => A.act_one _, fun z => ?_⟩
  · rintro _ _ (⟨j, i, c, y, rfl, rfl⟩ | ⟨j, σ, c, y, rfl, rfl⟩)
    · exact OperadDegeneracySanity.act_degeneracy C A i c y
    · exact A.act_relabel σ c y
  · obtain ⟨k, c, w, rfl⟩ := exists_mk _ z
    obtain ⟨p, rfl⟩ : ∃ p : Fin k → Σ j, C.ops j × (Fin j → X),
        w = fun i => mk x₀ (p i).2.1 (p i).2.2 :=
      ⟨fun i => (w i).out, funext fun i => (Quot.out_eq _).symm⟩
    rw [mul_mk_mk]
    refine (A.act_comp (fun i => (p i).1) c (fun i => (p i).2.1) _).trans ?_
    refine congrArg (A.act c) (funext fun i => congrArg (A.act (p i).2.1) (funext fun l => ?_))
    show (p (finSigmaFinEquiv.symm (finSigmaFinEquiv (n := fun i => (p i).1) ⟨i, l⟩)).1).2.2
      (finSigmaFinEquiv.symm (finSigmaFinEquiv (n := fun i => (p i).1) ⟨i, l⟩)).2 = (p i).2.2 l
    rw [Equiv.symm_apply_apply]

/-- The labels of `μ [c, z₁, …, zₖ]` are those of `z₁, …, zₖ` together. -/
theorem letters_mul (x₀ : X) {k : ℕ} (c : C.ops k) (w : Fin k → Space C x₀) :
    letters C x₀ (mul C x₀ (mk (base C x₀) c w)) = ∑ i, letters C x₀ (w i) := by
  classical
  obtain ⟨p, rfl⟩ : ∃ p : Fin k → Σ j, C.ops j × (Fin j → X),
      w = fun i => mk x₀ (p i).2.1 (p i).2.2 :=
    ⟨fun i => (w i).out, funext fun i => (Quot.out_eq _).symm⟩
  rw [mul_mk_mk]
  simp only [letters_mk]
  exact (Equiv.sum_comp finSigmaFinEquiv.symm fun s : Σ i, Fin (p i).1 =>
    if (p s.1).2.2 s.2 = x₀ then 0 else {(p s.1).2.2 s.2}).trans (Fintype.sum_sigma _)

/-- `Cf` is surjective for a surjective based map `f`. -/
theorem map_surjective {X' : Type u} {x₀ : X} {x₀' : X'} {f : X → X'} (hf : f x₀ = x₀')
    (h : Function.Surjective f) : Function.Surjective (map C f hf) := by
  intro z
  obtain ⟨j, c, y, rfl⟩ := exists_mk _ z
  choose g hg using h
  exact ⟨mk x₀ c (g ∘ y), congrArg (mk x₀' c) (funext fun i => hg (y i))⟩

/-- `Cf` of the constant map to the base point is constant, with value the base point. -/
theorem map_const {X' : Type u} (x₀ : X) (x₀' : X') (z : Space C x₀) :
    map C (fun _ => x₀') rfl z = base C x₀' := by
  obtain ⟨j, c, y, rfl⟩ := exists_mk _ z
  exact mk_const_base x₀' c

/-- `Cf` applies `f` to the labels: the labels of `Cf (z)` other than the base point are the
images of the labels of `z`, for an injective based map `f`. -/
theorem letters_map {X' : Type u} {x₀ : X} {x₀' : X'} {f : X → X'} (hf : f x₀ = x₀')
    (h : Function.Injective f) (z : Space C x₀) :
    letters C x₀' (map C f hf z) = (letters C x₀ z).map f := by
  classical
  obtain ⟨j, c, y, rfl⟩ := exists_mk _ z
  show letters C x₀' (mk x₀' c (f ∘ y)) = _
  rw [letters_mk, letters_mk, ← Multiset.coe_mapAddMonoidHom, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : y r = x₀
  · simp only [Function.comp_apply, hr, hf, ↓reduceIte, map_zero]
  · have hr' : f (y r) ≠ x₀' := fun h' => hr (h (h'.trans hf.symm))
    simp only [Function.comp_apply, hr, hr', ↓reduceIte, Multiset.coe_mapAddMonoidHom,
      Multiset.map_singleton]

/-! ### The topology of `CX` -/

section Topology

variable [TopologicalSpace X]

/-- The topology of `C(j) × Xʲ` is the product topology when the product is compactly
generated. -/
theorem summand_topology_eq (j : ℕ) [UCompactlyGeneratedSpace.{u} (C.ops j × (Fin j → X))] :
    Summand.instTopologicalSpace C j =
      (instTopologicalSpaceProd : TopologicalSpace (C.ops j × (Fin j → X))) :=
  le_antisymm
    (fun _ h => h.preimage ((Summand.continuous_fst j).prodMk (Summand.continuous_snd j)))
    UCompactlyGeneratedSpace.le_compactlyGenerated.{u}

/-- In general the topology of `C(j) × Xʲ` is finer than the product topology, with the same
continuous maps from compact Hausdorff spaces: such a map is continuous when its two components
are. -/
theorem continuous_summand_iff (j : ℕ) (K : CompHaus.{u}) (f : K → Summand C X j) :
    Continuous f ↔ (Continuous fun t => (f t).1) ∧ Continuous fun t => (f t).2 :=
  ⟨fun h => ⟨(Summand.continuous_fst j).comp h, (Summand.continuous_snd j).comp h⟩,
    fun h => continuous_compactlyGenerated_of_compHaus K
      (⟨fun t => ((f t).1, (f t).2), h.1.prodMk h.2⟩ : C(K, C.ops j × (Fin j → X)))⟩

/-- The topology of `CX` is the quotient topology of the disjoint union of all the products
`C(j) × Xʲ`: a set of classes is open exactly when, for every `j`, the pairs in `C(j) × Xʲ`
whose class lies in the set form an open set. -/
theorem isOpen_iff (x₀ : X) (U : Set (Space C x₀)) :
    IsOpen U ↔ ∀ j, IsOpen {p : Summand C X j | mk x₀ p.1 p.2 ∈ U} := by
  rw [← (isQuotientMap_mk x₀).isOpen_preimage, isOpen_sigma_iff]
  rfl

/-- The closed sets of `CX`, likewise. -/
theorem isClosed_iff (x₀ : X) (F : Set (Space C x₀)) :
    IsClosed F ↔ ∀ j, IsClosed {p : Summand C X j | mk x₀ p.1 p.2 ∈ F} := by
  rw [← (isQuotientMap_mk x₀).isClosed_preimage, isClosed_sigma_iff]
  rfl

/-- A class `[c(a), y(a)]` depends continuously on a point `a` of a compactly generated space
when `c(a)` and `y(a)` do. -/
theorem continuous_mk (x₀ : X) {A : Type u} [TopologicalSpace A] [UCompactlyGeneratedSpace.{u} A]
    {j : ℕ} {f : A → C.ops j} {g : A → Fin j → X} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun a => mk x₀ (f a) (g a) :=
  (isQuotientMap_mk x₀).continuous.comp
    ((continuous_sigmaMk (σ := fun j => Summand C X j) (i := j)).comp
      (Summand.continuous_mk hf hg))

/-- The base point of `CX` is closed when the base point of `X` is. -/
theorem isClosed_singleton_base {x₀ : X} (h : IsClosed ({x₀} : Set X)) :
    IsClosed ({base C x₀} : Set (Space C x₀)) := by
  refine (isClosed_iff x₀ _).2 fun j => ?_
  have h1 : {p : Summand C X j | mk x₀ p.1 p.2 ∈ ({base C x₀} : Set (Space C x₀))} =
      ⋂ i : Fin j, (fun p : Summand C X j => p.2 i) ⁻¹' {x₀} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_preimage]
    exact mk_eq_base_iff x₀ p.1 p.2
  rw [h1]
  exact isClosed_iInter fun i =>
    h.preimage ((continuous_apply i).comp (Summand.continuous_snd j))

/-- `CX` is discrete when `X` and the spaces `C(j)` are. -/
theorem discreteTopology [DiscreteTopology X] [∀ j, DiscreteTopology (C.ops j)] (x₀ : X) :
    DiscreteTopology (Space C x₀) := by
  refine discreteTopology_iff_forall_isOpen.2 fun U => (isOpen_iff x₀ U).2 fun j => ?_
  exact continuous_def.1 (continuous_id_of_compactlyGenerated.{u} (C.ops j × (Fin j → X)))
    {p : C.ops j × (Fin j → X) | mk x₀ p.1 p.2 ∈ U} (isOpen_discrete _)

/-- The products of the source's category.  A space is weak Hausdorff when the image of every
continuous map from a compact Hausdorff space is closed; when `C(j)` and `X` are weak Hausdorff,
so is the product `C(j) × Xʲ` with its compactly generated topology. -/
theorem isClosed_range_summand_of_weakHausdorff (j : ℕ)
    (hX : ∀ (K : CompHaus.{u}) (f : K → X), Continuous f → IsClosed (Set.range f))
    (hC : ∀ (K : CompHaus.{u}) (f : K → C.ops j), Continuous f → IsClosed (Set.range f))
    (K : CompHaus.{u}) (f : K → Summand C X j) (hf : Continuous f) : IsClosed (Set.range f) := by
  refine UCompactlyGeneratedSpace.isClosed.{u} fun L v => ?_
  have h1 : IsClosed {p : L × K | (v p.1).1 = (f p.2).1} :=
    isClosed_eq_of_isClosed_range hC (CompHaus.of (L × K))
      ((Summand.continuous_fst j).comp (v.continuous.comp continuous_fst))
      ((Summand.continuous_fst j).comp (hf.comp continuous_snd))
  have h2 : ∀ i, IsClosed {p : L × K | (v p.1).2 i = (f p.2).2 i} := fun i =>
    isClosed_eq_of_isClosed_range hX (CompHaus.of (L × K))
      ((continuous_apply i).comp
        ((Summand.continuous_snd j).comp (v.continuous.comp continuous_fst)))
      ((continuous_apply i).comp ((Summand.continuous_snd j).comp (hf.comp continuous_snd)))
  have h := isClosedMap_fst_of_compactSpace _ (h1.inter (isClosed_iInter h2))
  convert h using 1
  ext l
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨(l, k), ⟨congrArg Prod.fst hk.symm,
      Set.mem_iInter.2 fun i => congrFun (congrArg Prod.snd hk.symm) i⟩, rfl⟩
  · rintro ⟨⟨l', k⟩, ⟨h1, h2⟩, rfl⟩
    exact ⟨k, (Prod.ext h1 (funext fun i => Set.mem_iInter.1 h2 i)).symm⟩

/-- The quotients of the source's category.  When `X` and all the spaces `C(j)` are weak
Hausdorff, the space `CX` is weak Hausdorff: the image of every continuous map from a compact
Hausdorff space to `CX` is closed.  So over weak Hausdorff spaces the quotient `CX` needs no
further identification to be weak Hausdorff. -/
theorem isClosed_range_of_weakHausdorff (x₀ : X)
    (hX : ∀ (K : CompHaus.{u}) (f : K → X), Continuous f → IsClosed (Set.range f))
    (hC : ∀ (j : ℕ) (K : CompHaus.{u}) (f : K → C.ops j), Continuous f →
      IsClosed (Set.range f))
    (K : CompHaus.{u}) (f : K → Space C x₀) (hf : Continuous f) : IsClosed (Set.range f) :=
  isClosed_range_compHaus x₀ hX hC K f hf

end Topology

/-- Over the real line with the base point `0` and the operad of points, `CX`, the set of the
finite multisets of non-zero real numbers, is weak Hausdorff. -/
theorem isClosed_range_comm_real (K : CompHaus.{0}) (f : K → Space Operad.comm (0 : ℝ))
    (hf : Continuous f) : IsClosed (Set.range f) := by
  have : ∀ j, T2Space (Operad.comm.ops j) := fun j => inferInstanceAs (T2Space PUnit)
  exact isClosed_range_of_weakHausdorff (0 : ℝ) (fun _ _ h => (isCompact_range h).isClosed)
    (fun _ _ _ h => (isCompact_range h).isClosed) K f hf

/-- Over the real line with the base point `0`, `CX` is not discrete: `η` is a continuous
injective map of the line to `CX`. -/
theorem not_discreteTopology_real (C : Operad.{0}) : ¬ DiscreteTopology (Space C (0 : ℝ)) := by
  intro h
  have h1 : unit C (0 : ℝ) 1 = unit C (0 : ℝ) 0 :=
    PreconnectedSpace.constant inferInstance (continuous_unit (C := C) (0 : ℝ))
  exact one_ne_zero (unit_injective (0 : ℝ) h1)

/-! ### The filtration -/

/-- The stage `FₖCX` of the filtration of `CX`: the classes of the pairs `(c, y)` with
`c ∈ C(j)` and `j ≤ k` (a device of the tests). -/
def stage (C : Operad.{u}) (x₀ : X) (k : ℕ) : Set (Space C x₀) :=
  {z | ∃ (j : ℕ) (c : C.ops j) (y : Fin j → X), j ≤ k ∧ mk x₀ c y = z}

/-- `F₀CX` is the base point of `CX`. -/
theorem stage_zero (x₀ : X) : stage C x₀ 0 = {base C x₀} := by
  ext z
  constructor
  · rintro ⟨j, c, y, hj, rfl⟩
    obtain rfl : j = 0 := Nat.le_zero.1 hj
    exact (mk_eq_base_iff x₀ c y).2 fun i => i.elim0
  · rintro rfl
    exact ⟨0, default, Fin.elim0, le_rfl, rfl⟩

/-- The stages increase. -/
theorem stage_mono (x₀ : X) : Monotone (stage C x₀) :=
  fun _ _ h _ ⟨j, c, y, hj, hz⟩ => ⟨j, c, y, hj.trans h, hz⟩

/-- The stages exhaust `CX`. -/
theorem iUnion_stage (x₀ : X) : ⋃ k, stage C x₀ k = Set.univ := by
  refine Set.eq_univ_of_forall fun z => ?_
  obtain ⟨j, c, y, rfl⟩ := exists_mk _ z
  exact Set.mem_iUnion.2 ⟨j, j, c, y, le_rfl, rfl⟩

/-- The labels of a class other than the base point are not the base point. -/
theorem ne_of_mem_letters {x₀ b : X} {z : Space C x₀} (h : b ∈ letters C x₀ z) : b ≠ x₀ := by
  classical
  obtain ⟨j, c, y, rfl⟩ := exists_mk _ z
  rw [letters_mk, Multiset.mem_sum] at h
  obtain ⟨r, -, hr⟩ := h
  by_cases hy : y r = x₀
  · rw [if_pos hy] at hr
    exact absurd hr (Multiset.notMem_zero b)
  · rw [if_neg hy, Multiset.mem_singleton] at hr
    exact hr ▸ hy

/-- Every class has a representative without the base point among its labels. -/
theorem exists_mk_ne (x₀ : X) (z : Space C x₀) :
    ∃ (j : ℕ) (c : C.ops j) (y : Fin j → X), mk x₀ c y = z ∧ ∀ i, y i ≠ x₀ := by
  obtain ⟨j, c, y, rfl⟩ := exists_mk _ z
  induction j with
  | zero => exact ⟨0, c, y, rfl, fun i => i.elim0⟩
  | succ j ih =>
    by_cases h : ∃ i, y i = x₀
    · obtain ⟨i, hi⟩ := h
      obtain ⟨j', c', y', h', hy'⟩ := ih (C.degeneracy i c) (Fin.removeNth i y)
      refine ⟨j', c', y', h'.trans ?_, hy'⟩
      rw [mk_degeneracy, ← hi, Fin.insertNth_self_removeNth]
    · exact ⟨j + 1, c, y, rfl, fun i hi => h ⟨i, hi⟩⟩

/-- A class has only one representative without the base point among its labels, up to the
permutations: two pairs whose labels are not the base point have the same class exactly when
they differ by a relabelling `τ`, that is, `c' = relabel τ c` and `y = y' ∘ τ`. -/
theorem mk_eq_mk_iff_of_ne (x₀ : X) {j j' : ℕ} (c : C.ops j) (y : Fin j → X) (c' : C.ops j')
    (y' : Fin j' → X) (hy : ∀ l, y l ≠ x₀) (hy' : ∀ l, y' l ≠ x₀) :
    mk x₀ c y = mk x₀ c' y' ↔ ∃ τ : Fin j ≃ Fin j', c' = C.relabel τ c ∧ y = y' ∘ τ := by
  constructor
  · intro h
    obtain ⟨b, b', hb, hb', hr⟩ := (mk_eq_mk_iff_exists_red x₀ c y c' y').1 h
    obtain rfl : b = fun _ => false :=
      funext fun l => Bool.eq_false_iff.2 fun hl => hy l (hb l hl)
    obtain rfl : b' = fun _ => false :=
      funext fun l => Bool.eq_false_iff.2 fun hl => hy' l (hb' l hl)
    exact ((ClassMap.degen_false_relStep c y).symm.trans hr).trans
      (ClassMap.degen_false_relStep c' y')
  · rintro ⟨τ, rfl, rfl⟩
    exact (mk_relabel x₀ τ c y').symm

/-- `FₖCX` consists of the classes with at most `k` labels other than the base point. -/
theorem mem_stage_iff (x₀ : X) (k : ℕ) (z : Space C x₀) :
    z ∈ stage C x₀ k ↔ (letters C x₀ z).card ≤ k := by
  classical
  constructor
  · rintro ⟨j, c, y, hj, rfl⟩
    rw [letters_mk, Multiset.card_sum]
    refine le_trans (Finset.sum_le_card_nsmul _ _ 1 fun r _ => ?_) (by simpa using hj)
    split_ifs
    · simp only [Multiset.card_zero, zero_le]
    · simp only [Multiset.card_singleton, le_refl]
  · intro h
    obtain ⟨j, c, y, rfl, hy⟩ := exists_mk_ne x₀ z
    refine ⟨j, c, y, ?_, rfl⟩
    rw [letters_mk, Multiset.card_sum] at h
    simpa [hy] using h

/-- The stages `FₖCX` are closed in `CX`, hence `Fₖ₋₁CX` is closed in `FₖCX`, when the base
point of `X` is closed. -/
theorem isClosed_stage [TopologicalSpace X] {x₀ : X} (h : IsClosed ({x₀} : Set X)) (k : ℕ) :
    IsClosed (stage C x₀ k) := by
  classical
  refine (isClosed_iff x₀ _).2 fun j => ?_
  have h1 : {p : Summand C X j | mk x₀ p.1 p.2 ∈ stage C x₀ k}ᶜ =
      ⋃ S : {S : Finset (Fin j) // k < S.card},
        ⋂ r ∈ S.1, (fun p : Summand C X j => p.2 r) ⁻¹' {x₀}ᶜ := by
    ext p
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, mem_stage_iff, letters_mk, not_le,
      Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff, Subtype.exists,
      exists_prop]
    have hc : (∑ r, if p.2 r = x₀ then (0 : Multiset X) else {p.2 r}).card =
        (Finset.univ.filter fun r => p.2 r ≠ x₀).card := by
      rw [Multiset.card_sum, Finset.card_filter]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs <;> simp_all
    rw [hc]
    constructor
    · intro hk
      exact ⟨_, hk, fun r hr => (Finset.mem_filter.1 hr).2⟩
    · rintro ⟨S, hS, hr⟩
      exact lt_of_lt_of_le hS (Finset.card_le_card fun r hr' =>
        Finset.mem_filter.2 ⟨Finset.mem_univ r, hr r hr'⟩)
  rw [← isOpen_compl_iff, h1]
  exact isOpen_iUnion fun S => isOpen_biInter_finset fun r _ =>
    h.isOpen_compl.preimage ((continuous_apply r).comp (Summand.continuous_snd j))

/-! ### Plumbing: the components of the monad, unfolded -/

/-- The base point of `C B` is the base point of `CX`, for the space `X` of `B`. -/
theorem monad_obj_pt (C : Operad.{u}) (B : Under (CompactlyGenerated.of.{u} PUnit.{u + 1})) :
    (C.monad.obj B).hom PUnit.unit = base C (B.hom PUnit.unit) :=
  rfl

/-- The map `C f` of the monad is the map `Cf` of classes. -/
theorem monad_map_apply (C : Operad.{u}) {B B' : Under (CompactlyGenerated.of.{u} PUnit.{u + 1})}
    (f : B ⟶ B') (z : Space C (B.hom PUnit.unit)) :
    (C.monad.map f).right z = map C f.right (hom_base f) z :=
  rfl

/-- The unit of the monad is `η`. -/
theorem monad_eta_apply (C : Operad.{u}) (B : Under (CompactlyGenerated.of.{u} PUnit.{u + 1}))
    (x : B.right) : (C.monad.η.app B).right x = unit C (B.hom PUnit.unit) x :=
  rfl

/-- The multiplication of the monad is `μ`. -/
theorem monad_mu_apply (C : Operad.{u}) (B : Under (CompactlyGenerated.of.{u} PUnit.{u + 1}))
    (z : Space C (base C (B.hom PUnit.unit))) :
    (C.monad.μ.app B).right z = mul C (B.hom PUnit.unit) z :=
  rfl

/-! ### The monad on based compactly generated spaces -/

/-- The unit of the monad: `η(x) = [1, x]`, and it is injective. -/
theorem monad_eta (C : Operad.{u}) (B : Under (CompactlyGenerated.of.{u} PUnit.{u + 1})) :
    (∀ x : B.right, (C.monad.η.app B).right x = mk (B.hom PUnit.unit) C.one fun _ => x) ∧
      Function.Injective (C.monad.η.app B).right :=
  ⟨fun _ => rfl, fun _ _ h => unit_injective (C := C) (B.hom PUnit.unit) h⟩

/-- The multiplication of the monad:
`μ [c, [d₁, y₁], …, [dₖ, yₖ]] = [γ(c; d₁, …, dₖ), (y₁, …, yₖ)]`. -/
theorem monad_mu_mk (C : Operad.{u}) (B : Under (CompactlyGenerated.of.{u} PUnit.{u + 1}))
    {k : ℕ} (js : Fin k → ℕ) (c : C.ops k) (d : ∀ i, C.ops (js i))
    (y : ∀ i, Fin (js i) → B.right) :
    (C.monad.μ.app B).right
        (mk (base C (B.hom PUnit.unit)) c fun i => mk (B.hom PUnit.unit) (d i) (y i)) =
      mk (B.hom PUnit.unit) (C.comp js c d)
        fun m => y (finSigmaFinEquiv.symm m).1 (finSigmaFinEquiv.symm m).2 :=
  mul_mk_mk (B.hom PUnit.unit) js c d y

/-- The map `C f` of the monad: `Cf [c, y] = [c, f ∘ y]`, and it preserves the base points. -/
theorem monad_map_mk (C : Operad.{u}) {B B' : Under (CompactlyGenerated.of.{u} PUnit.{u + 1})}
    (f : B ⟶ B') {j : ℕ} (c : C.ops j) (y : Fin j → B.right) :
    (C.monad.map f).right (mk (B.hom PUnit.unit) c y) = mk (B'.hom PUnit.unit) c (f.right ∘ y) ∧
      (C.monad.map f).right (base C (B.hom PUnit.unit)) = base C (B'.hom PUnit.unit) :=
  ⟨rfl, map_base (C := C) (x₀ := B.hom PUnit.unit) (⇑(ConcreteCategory.hom f.right))
    (hom_base f)⟩

/-! ### Examples: the operads of permutations and of points -/

/-- Over `Operad.associative`, an operation `o` applied to `y` is the word `y ∘ o`:
`[o, y] = [1, y ∘ o]`. -/
theorem associative_mk {X : Type} (x₀ : X) {j : ℕ} (o : Operad.associative.ops j)
    (y : Fin j → X) : mk x₀ o y = mk x₀ (1 : Operad.associative.ops j) (y ∘ o) := by
  have h : Operad.associative.relabel o (1 : Operad.associative.ops j) = o :=
    (Operad.associative_relabel_eq_mul o 1).trans (mul_one o)
  exact (congrArg (fun c : Operad.associative.ops j => mk x₀ c y) h).symm.trans
    (mk_relabel_perm x₀ o 1 y)

/-- Over the operad `Operad.associative` of permutations the order of the labels matters:
`[c, (a, b)] ≠ [c, (b, a)]` for every operation `c` of arity 2 and distinct `a`, `b` other than
the base point. -/
theorem associative_mk_ne {X : Type} {x₀ a b : X} (ha : a ≠ x₀) (hb : b ≠ x₀) (hab : a ≠ b)
    (c : Operad.associative.ops 2) : mk x₀ c ![a, b] ≠ mk x₀ c ![b, a] := by
  have h1 : ∀ u v : X, u ≠ x₀ → v ≠ x₀ → u ≠ v →
      mk x₀ (1 : Operad.associative.ops 2) ![u, v] ≠
        mk x₀ (1 : Operad.associative.ops 2) ![v, u] := fun u v hu hv huv h => by
    obtain ⟨τ, hτ, hy⟩ := (mk_eq_mk_iff_of_ne x₀ (1 : Operad.associative.ops 2) ![u, v]
      (1 : Operad.associative.ops 2) ![v, u] (fun l => by fin_cases l <;> assumption)
      (fun l => by fin_cases l <;> assumption)).1 h
    have hτ1 : τ = 1 :=
      (hτ.trans ((Operad.associative_relabel_eq_mul τ 1).trans (mul_one τ))).symm
    rw [hτ1] at hy
    exact huv (congrFun hy 0)
  have hc : ∀ c : Equiv.Perm (Fin 2), c = 1 ∨ c = Equiv.swap 0 1 := by decide
  have h2 : ∀ u v : X, (![u, v] : Fin 2 → X) ∘ ⇑(Equiv.swap (0 : Fin 2) 1) = ![v, u] := by
    intro u v
    funext i
    fin_cases i <;> rfl
  have key : ∀ c : Equiv.Perm (Fin 2),
      mk x₀ (1 : Operad.associative.ops 2) (![a, b] ∘ c) ≠
        mk x₀ (1 : Operad.associative.ops 2) (![b, a] ∘ c) := by
    intro c
    obtain rfl | rfl := hc c
    · exact h1 a b ha hb hab
    · rw [h2, h2]
      exact h1 b a hb ha hab.symm
  rw [associative_mk x₀ c, associative_mk x₀ c]
  exact key c

/-- Over `Operad.associative`, `μ` concatenates words and is not commutative:
`μ [1, η(1), η(2)] ≠ μ [1, η(2), η(1)]` over the three-point set with the base point `0`. -/
theorem associative_mul_ne :
    mul Operad.associative (0 : Fin 3) (mk _ (1 : Operad.associative.ops 2)
        fun i => unit Operad.associative (0 : Fin 3) (![1, 2] i)) ≠
      mul Operad.associative (0 : Fin 3) (mk _ (1 : Operad.associative.ops 2)
        fun i => unit Operad.associative (0 : Fin 3) (![2, 1] i)) := by
  rw [mul_mk_unit, mul_mk_unit]
  exact associative_mk_ne (by decide) (by decide) (by decide) 1

/-- Over the operad `Operad.comm` with one operation in each arity the order of the labels does
not matter: `[c, (a, b)] = [c, (b, a)]`. -/
theorem comm_mk_swap {X : Type} (x₀ a b : X) (c : Operad.comm.ops 2) :
    mk x₀ c ![a, b] = mk x₀ c ![b, a] :=
  (mk_swap (C := Operad.comm) x₀ b a c).symm

/-- Over `Operad.comm`, a class is determined by its labels other than the base point: `CX` is
the set of the finite multisets of points of `X` other than the base point. -/
theorem comm_letters_injective {X : Type} (x₀ : X) :
    Function.Injective (letters Operad.comm x₀) := by
  classical
  intro z z' hz
  obtain ⟨j, c, y, rfl, hy⟩ := exists_mk_ne x₀ z
  obtain ⟨j', c', y', rfl, hy'⟩ := exists_mk_ne x₀ z'
  have e : ∀ {n : ℕ} (w : Fin n → X), (∀ i, w i ≠ x₀) →
      (∑ r, if w r = x₀ then (0 : Multiset X) else {w r}) = (List.ofFn w : Multiset X) :=
    fun w hw => (Finset.sum_congr rfl fun r _ => if_neg (hw r)).trans
      (HT.Witnesses.AlgebraicTopology.Operad.Monad.coe_ofFn_eq_sum w).symm
  rw [letters_mk, letters_mk, e y hy, e y' hy'] at hz
  obtain ⟨σ, hσ⟩ := HT.Witnesses.AlgebraicTopology.Operad.Monad.exists_equiv_of_perm
    (Multiset.coe_eq_coe.1 hz)
  refine (mk_eq_mk_iff_of_ne x₀ c y c' y' hy hy').2
    ⟨(finCongr (List.length_ofFn (f := y)).symm).trans
      (σ.symm.trans (finCongr (List.length_ofFn (f := y')))), rfl, funext fun k => ?_⟩
  have h := hσ (σ.symm (finCongr (List.length_ofFn (f := y)).symm k))
  rw [Equiv.apply_symm_apply, List.get_ofFn, List.get_ofFn] at h
  exact h.symm

/-- Over `Operad.comm` and the two-point space with the base point `false`, the number of the
labels `true` is a bijection of `CX` with the natural numbers. -/
theorem comm_bool_bijective :
    Function.Bijective fun z : Space Operad.comm false => (letters Operad.comm false z).card := by
  have key : ∀ z : Space Operad.comm false, letters Operad.comm false z =
      Multiset.replicate (letters Operad.comm false z).card true := fun z =>
    Multiset.eq_replicate_card.2 fun b hb => by
      have := ne_of_mem_letters hb
      revert this
      cases b <;> simp
  constructor
  · intro z z' h
    refine comm_letters_injective false ?_
    rw [key z, key z']
    exact congrArg (fun n => Multiset.replicate n true) h
  · intro n
    refine ⟨mk (C := Operad.comm) false (j := n) PUnit.unit fun _ => true, ?_⟩
    exact (congrArg Multiset.card
      (letters_mk (C := Operad.comm) false (j := n) PUnit.unit fun _ => true)).trans (by
        rw [Multiset.card_sum]
        simp)

/-- The two-point space with the base point `false`, as a based compactly generated space (a
device of the tests). -/
def boolPt : Under (CompactlyGenerated.of.{0} PUnit.{1}) :=
  Under.mk (Y := CompactlyGenerated.of.{0} Bool)
    (CompactlyGenerated.ofHom (ContinuousMap.const _ false))

/-- The monad of `Operad.comm` sends the two-point space to a discrete space, in bijection with
the natural numbers by the number of the labels `true`, whose base point has no label. -/
theorem monad_comm_bool :
    DiscreteTopology (Operad.comm.monad.obj boolPt).right ∧
      (Function.Bijective fun z : (Operad.comm.monad.obj boolPt).right =>
        (letters Operad.comm false z).card) ∧
      (letters Operad.comm false ((Operad.comm.monad.obj boolPt).hom PUnit.unit)).card = 0 := by
  refine ⟨?_, comm_bool_bijective, ?_⟩
  · have : ∀ j, DiscreteTopology (Operad.comm.ops j) := fun j =>
      inferInstanceAs (DiscreteTopology PUnit)
    exact discreteTopology (C := Operad.comm) false
  · exact (congrArg Multiset.card (letters_base (C := Operad.comm) false)).trans
      Multiset.card_zero

/-- Over `Operad.comm` and the two-point space, `η(true)` is not the base point of `CX`. -/
theorem unit_true_ne_base : unit Operad.comm false true ≠ base Operad.comm false :=
  fun h => Bool.noConfusion ((unit_eq_base_iff false true).1 h)

/-- Over `Operad.comm` and the two-point space, a pair of base points is the base point of `CX`:
`[∗, (x₀, x₀)] = [∗, ∅]`. -/
theorem mk_base_base_bool :
    mk (C := Operad.comm) false (j := 2) PUnit.unit ![false, false] = base Operad.comm false :=
  (mk_eq_base_iff (C := Operad.comm) false (j := 2) PUnit.unit ![false, false]).2 fun i => by
    fin_cases i <;> rfl

/-- Over `Operad.comm` and the two-point space, the base point of `CX` is closed. -/
theorem isClosed_base_bool :
    IsClosed ({base Operad.comm false} : Set (Space Operad.comm false)) :=
  isClosed_singleton_base isClosed_singleton

end OperadMonadSanity
