import Canon.HigherCat.Hybrid
import Canon.HigherCat.Hybrid.Witnesses.Strict
import Canon.Lemmas.HigherCat.BarSpace
import Canon.Lemmas.HigherCat.Contractible
import Canon.Lemmas.HigherCat.ContractibleDiagonal
import Canon.Lemmas.HigherCat.Cylinder
import Canon.Lemmas.HigherCat.HomSpaceKan
import Canon.Lemmas.HigherCat.HomSpaceSegal
import Canon.Lemmas.HigherCat.HybridDiscrete
import Canon.Lemmas.HigherCat.HybridHom
import Canon.Lemmas.HigherCat.KMonoidalLevel
import Canon.Lemmas.HigherCat.MonoidNerve
import Canon.Lemmas.HigherCat.NerveEquivalence
import Canon.Lemmas.HigherCat.NerveNotDiscrete
import Canon.Lemmas.HigherCat.OrderedBar
import Canon.Lemmas.HigherCat.PathSpaceRetract

/-!
# Tests for the discreteness condition and for hybrid Segal spaces

The discreteness condition is read up to weak equivalence. A diagram that is isomorphic, behind
a `0`, to a constant diagram at a set satisfies it: the strict form of the condition is a
special case, and the k-fold bar construction of a commutative monoid, with a single cell
behind every `0`, is an example. The condition says that the level behind the `0` with all
later indices `0` is weakly equivalent to a set and that the degeneracy maps from it are weak
equivalences; it is invariant under levelwise weak equivalences of diagrams. A constant diagram
satisfies it exactly when its value is weakly equivalent to a set: the interval, which is not
discrete, is an example, and the nerve of a non-trivial group is not. A diagram whose levels
are discrete but vary behind a `0` does not satisfy it. For diagrams whose levels behind the
`0` are discrete the condition is the strict one again: behind the `0` the diagram is isomorphic
to a constant diagram at a set; for an n-uple simplicial set this says that the degeneracy maps
behind the `0` are bijections. In general the condition holds exactly when there is a levelwise weak
equivalence to a diagram that satisfies the strict one, and the same is true of the conditions at
the first `m` places of an m-hybrid Segal space taken together.

The k-fold bar construction of a commutative monoid is m-hybrid for every `m ≥ k`. For a
non-trivial commutative group these are the only `m`: the k-fold delooping of a group is
m-hybrid exactly when `m ≥ k`.

The nerve of a monoid, with discrete levels, separates the two kinds of hybrid conditions: it
has a set of objects, so it is m-hybrid for every `m ≥ 1`, but for a non-trivial group it is not
complete, hence not 0-hybrid. In the other direction, the constant diagram at the nerve of a
non-trivial group, a Kan complex that is not weakly equivalent to a set, is not m-hybrid for
any `m ≥ 1`, while the constant diagram at the nerve of a codiscrete category, a contractible
Kan complex with many vertices, is m-hybrid for every `m`.

An (m+1)-hybrid (n+1)-fold Segal space is, level by level in its first direction, an m-hybrid
n-fold Segal space. The ordered bar construction of a partially ordered commutative monoid is an
example in which both kinds of conditions are in force: discrete places first, a complete
direction last.

The arrows between two objects of an (n+1)-uple simplicial space with Kan levels inherit the
discreteness condition, one place earlier. Hence, for `m ≥ n + 1`, the arrows of an m-hybrid
(n+1)-fold Segal space form an (m-1)-hybrid n-fold Segal space: Remark 2.18 of Calaque and
Scheimbauer, in the case where every place is discrete.
-/

namespace HigherCat

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

variable {n : ℕ}

/-! ### The discreteness condition -/

/-- The strict form of the discreteness condition is a special case: if, for every choice of
the earlier indices, the diagram behind the `0` at place `j` is isomorphic to a constant diagram
at a discrete simplicial set, then the discreteness condition holds at place `j`. -/
theorem satisfiesSC_of_iso_const_discrete {X : NUpleSimplicialSpace.{u} n} {j : Fin n}
    (h : ∀ k : Fin n → SimplexCategory, ∃ S : Type u,
      Nonempty ((freezeFunctor j k).op ⋙ X ≅
        NUpleSimplicialSpace.const n (discrete.obj S))) : SatisfiesSC X j :=
  SatisfiesSC.of_iso h

/-- The k-fold bar construction of a commutative monoid satisfies the discreteness condition at
every place: behind a `0` all its levels are the one-point set. -/
theorem satisfiesSC_bar {k : ℕ} (A : Type u) [AddCommMonoid A] (j : Fin k) :
    SatisfiesSC (bar k A) j :=
  SatisfiesSC.of_iso fun x => ⟨PUnit, ⟨bar_freeze_iso A j x⟩⟩

/-- A constant diagram at a discrete space satisfies the discreteness condition at every
place. -/
theorem satisfiesSC_const_discrete (S : Type u) (j : Fin n) :
    SatisfiesSC (NUpleSimplicialSpace.const n (discrete.obj S)) j :=
  SatisfiesSC.of_iso fun _ => ⟨S, ⟨NatIso.ofComponents fun _ => Iso.refl _⟩⟩

/-- Under the discreteness condition at place `j`, every map of the diagram behind the `0` at
place `j` is a weak homotopy equivalence. -/
theorem isWeakEquivalence_map_of_satisfiesSC {X : NUpleSimplicialSpace.{u} n} {j : Fin n}
    (h : SatisfiesSC X j) (k : Fin n → SimplexCategory) {x y : Fin n → SimplexCategory}
    (f : x ⟶ y) : IsWeakEquivalence (X.map ((freezeFunctor j k).map f).op) :=
  h.isWeakEquivalence_map k f

/-- Under the discreteness condition at place `j`, the diagram behind the `0` at place `j` is
essentially constant: the globularity condition of an n-fold Segal space holds at that
place. -/
theorem isEssentiallyConstant_of_satisfiesSC {X : NUpleSimplicialSpace.{u} n} {j : Fin n}
    (h : SatisfiesSC X j) (k : Fin n → SimplexCategory) :
    IsEssentiallyConstant ((freezeFunctor j k).op ⋙ X) :=
  fun x => h.isWeakEquivalence_map k (toZero x)

/-- Under the discreteness condition at place `j`, every level behind the `0` at place `j` maps
to a discrete simplicial set by a weak homotopy equivalence. -/
theorem exists_isWeakEquivalence_discrete_of_satisfiesSC {X : NUpleSimplicialSpace.{u} n}
    {j : Fin n} (h : SatisfiesSC X j) (k x : Fin n → SimplexCategory) :
    ∃ (S : Type u) (a : X.obj (op ((freezeFunctor j k).obj x)) ⟶ discrete.obj S),
      IsWeakEquivalence a := by
  obtain ⟨S, α, hα⟩ := h k
  exact ⟨S, α.app (op x), hα (op x)⟩

/-- The discreteness condition at place `j` in elementary terms: for every choice of the
earlier indices, the level behind the `0` with all later indices `0` is weakly equivalent to a
discrete simplicial set, and every degeneracy map from it to a level behind the `0` is a weak
homotopy equivalence. -/
theorem satisfiesSC_iff (X : NUpleSimplicialSpace.{u} n) (j : Fin n) :
    SatisfiesSC X j ↔ ∀ k : Fin n → SimplexCategory,
      (∃ (S : Type u) (a : X.obj (op ((freezeFunctor j k).obj (zeroIndex n))) ⟶ discrete.obj S),
        IsWeakEquivalence a) ∧
      ∀ x : Fin n → SimplexCategory,
        IsWeakEquivalence (X.map ((freezeFunctor j k).map (toZero x)).op) :=
  satisfiesSC_iff_isWeakEquivalence X j

/-- The discreteness condition is invariant under levelwise weak homotopy equivalences of
n-uple simplicial spaces. -/
theorem satisfiesSC_iff_of_levelwise {X Y : NUpleSimplicialSpace.{u} n} (j : Fin n) (φ : X ⟶ Y)
    (hφ : ∀ x, IsWeakEquivalence (φ.app x)) : SatisfiesSC X j ↔ SatisfiesSC Y j :=
  satisfiesSC_iff_of_isWeakEquivalence j φ hφ

/-- When the levels behind the `0` are discrete, the discreteness condition is the strict one.
If every level `X_{k_0, …, k_{j-1}, 0, x_{j+1}, …}` of `X` behind the `0` at place `j` is
isomorphic to a discrete simplicial set, the other levels being arbitrary, then `X` satisfies
the discreteness condition at place `j` exactly when, for every choice of the earlier indices,
the diagram behind the `0` at place `j` is isomorphic to a constant diagram at a discrete
simplicial set. -/
theorem satisfiesSC_iff_iso_const_discrete {X : NUpleSimplicialSpace.{u} n} {j : Fin n}
    (hX : ∀ k x : Fin n → SimplexCategory, ∃ T : Type u,
      Nonempty (X.obj (op ((freezeFunctor j k).obj x)) ≅ discrete.obj T)) :
    SatisfiesSC X j ↔ ∀ k : Fin n → SimplexCategory, ∃ S : Type u,
      Nonempty ((freezeFunctor j k).op ⋙ X ≅
        NUpleSimplicialSpace.const n (discrete.obj S)) :=
  satisfiesSC_iff_iso_of_iso_discrete hX

/-- In general the discreteness condition is the strict one up to levelwise weak homotopy
equivalence: `X` satisfies it at the place `j` exactly when `X` has a levelwise weak homotopy
equivalence to an n-uple simplicial space for which, for every choice of the earlier indices, the
diagram behind the `0` at place `j` is a constant diagram at a set. -/
theorem satisfiesSC_iff_exists_strict (X : NUpleSimplicialSpace.{u} n) (j : Fin n) :
    SatisfiesSC X j ↔ ∃ (Y : NUpleSimplicialSpace.{u} n) (φ : X ⟶ Y),
      (∀ K, IsWeakEquivalence (φ.app K)) ∧ ∀ k : Fin n → SimplexCategory, ∃ S : Type u,
        Nonempty ((freezeFunctor j k).op ⋙ Y ≅ NUpleSimplicialSpace.const n (discrete.obj S)) := by
  constructor
  · intro h
    obtain ⟨Y, φ, hφ, hY⟩ := exists_strict_of_satisfiesSC (s := {j}) (by simpa using h)
    exact ⟨Y, φ, hφ, hY j (by simp)⟩
  · rintro ⟨Y, φ, hφ, hY⟩
    exact (satisfiesSC_iff_of_levelwise j φ hφ).2 (satisfiesSC_of_iso_const_discrete hY)

/-- For an n-uple simplicial set `V`, viewed as an n-uple simplicial space with discrete levels,
the discreteness condition at place `j` says that the sets behind the `0` at place `j` do not
vary: every degeneracy map `V_{k_0, …, k_{j-1}, 0, 0, …, 0} → V_{k_0, …, k_{j-1}, 0, x_{j+1}, …}`
is a bijection. -/
theorem satisfiesSC_comp_discrete_iff (V : (Fin n → SimplexCategory)ᵒᵖ ⥤ Type u) (j : Fin n) :
    SatisfiesSC (V ⋙ discrete) j ↔ ∀ k x : Fin n → SimplexCategory,
      Function.Bijective (V.map ((freezeFunctor j k).map (toZero x)).op) := by
  rw [satisfiesSC_iff_isWeakEquivalence]
  refine forall_congr' fun k => ⟨fun h x => ?_, fun h => ⟨⟨_, 𝟙 _, isWeakEquivalence_id _⟩,
    fun x => ?_⟩⟩
  · exact (isWeakEquivalence_discrete_map_iff _).1 (h.2 x)
  · exact (isWeakEquivalence_discrete_map_iff _).2 (h x)

/-- A constant diagram satisfies the discreteness condition at a place exactly when its value
is weakly equivalent to a discrete simplicial set. -/
theorem satisfiesSC_const_iff (K : SSet.{u}) (j : Fin n) :
    SatisfiesSC (NUpleSimplicialSpace.const n K) j ↔
      ∃ (S : Type u) (a : K ⟶ discrete.obj S), IsWeakEquivalence a := by
  constructor
  · intro h
    obtain ⟨S, α, hα⟩ := h (zeroIndex n)
    exact ⟨S, α.app (op (zeroIndex n)), hα _⟩
  · rintro ⟨S, a, ha⟩ k
    exact ⟨S, (Functor.const _).map a, fun _ => ha⟩

/-- The simplicial interval is weakly contractible. -/
theorem isWeakEquivalence_toUnit_stdSimplex_one :
    IsWeakEquivalence (toUnit (Δ[1] : SSet.{u})) := by
  have h0 : IsWeakEquivalence (toUnit (𝟙_ SSet.{u})) := by
    rw [toUnit_unique (toUnit (𝟙_ SSet.{u})) (𝟙 _)]
    exact isWeakEquivalence_id _
  have h1 : IsWeakEquivalence (toUnit (𝟙_ SSet.{u} ⊗ Δ[1])) :=
    (isWeakEquivalence_toUnit_iff (isWeakEquivalence_ι₁ (𝟙_ SSet.{u}))).1 h0
  exact (isWeakEquivalence_toUnit_iff (isWeakEquivalence_of_isIso (λ_ (Δ[1] : SSet.{u})).hom)).1 h1

/-- A constant diagram at the interval `Δ[1]` satisfies the discreteness condition at every
place: the interval is weakly equivalent to a point. -/
theorem satisfiesSC_const_stdSimplex (j : Fin n) :
    SatisfiesSC (NUpleSimplicialSpace.const n (Δ[1] : SSet.{u})) j :=
  (satisfiesSC_const_iff _ j).2 ⟨PUnit, toUnit _, isWeakEquivalence_toUnit_stdSimplex_one⟩

/-- In a simplicial set isomorphic to a discrete one, the two end points of every edge agree. -/
theorem map_δ_eq_of_iso_discrete {K : SSet.{u}} {S : Type u} (φ : K ≅ discrete.obj S)
    (e : K _⦋1⦌) (i i' : Fin 2) :
    K.map (SimplexCategory.δ i).op e = K.map (SimplexCategory.δ i').op e := by
  have key : ∀ i : Fin 2, φ.hom.app (op ⦋0⦌) (K.map (SimplexCategory.δ i).op e) =
      φ.hom.app (op ⦋1⦌) e := fun i =>
    NatTrans.naturality_apply φ.hom (SimplexCategory.δ i).op e
  have hinj : Function.Injective (φ.hom.app (op ⦋0⦌)) := by
    intro a b hab
    have := congrArg (φ.inv.app (op ⦋0⦌)) hab
    simpa using this
  exact hinj ((key i).trans (key i').symm)

/-- The interval is not discrete: it has an edge with two different end points. So the constant
diagram at the interval satisfies the discreteness condition without being isomorphic to a
constant diagram at a discrete simplicial set. -/
theorem isEmpty_iso_discrete_stdSimplex_one (S : Type u) :
    IsEmpty ((Δ[1] : SSet.{u}) ≅ discrete.obj S) := by
  refine ⟨fun e => ?_⟩
  have key := map_δ_eq_of_iso_discrete e (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) 0 1
  rw [SSet.stdSimplex.map_apply, SSet.stdSimplex.map_apply] at key
  have key2 := SSet.stdSimplex.objEquiv.symm.injective key
  simp only [Equiv.apply_symm_apply, Quiver.Hom.unop_op, Category.comp_id] at key2
  have := congrArg (fun f => f.toOrderHom 0) key2
  simp [SimplexCategory.δ] at this

/-- The nerve of a non-trivial group is not weakly equivalent to a discrete simplicial set: it
is connected, and the homomorphism to the trivial group is not bijective. -/
theorem not_isWeakEquivalence_nerve_singleObj_discrete (G : Type u) [Group G] [Nontrivial G]
    {S : Type u} (a : nerve (SingleObj G) ⟶ discrete.obj S) : ¬ IsWeakEquivalence a :=
  not_isWeakEquivalence_nerve_singleObj_to_discrete G a

/-- A constant diagram at the nerve of a non-trivial group does not satisfy the discreteness
condition at any place: the nerve is a space with a non-trivial fundamental group, so it is not
weakly equivalent to a set. -/
theorem not_satisfiesSC_const_nerve_singleObj (G : Type u) [Group G] [Nontrivial G] (j : Fin n) :
    ¬ SatisfiesSC (NUpleSimplicialSpace.const n (nerve (SingleObj G))) j := fun h => by
  obtain ⟨S, a, ha⟩ := (satisfiesSC_const_iff _ j).1 h
  exact not_isWeakEquivalence_nerve_singleObj_discrete G a ha

/-- Discrete levels are not enough. Place the nerve of a non-trivial monoid, with discrete
levels, in the second of two directions, constant in the first: all levels are discrete, but
behind a `0` in the first direction the diagram still varies, from the point to the monoid, and
the discreteness condition fails there. -/
theorem not_satisfiesSC_eval_nerve_singleObj (M : Type u) [Monoid M] [Nontrivial M] :
    ¬ SatisfiesSC ((Pi.eval (fun _ : Fin 2 => SimplexCategory) 1).op ⋙
      nerve (SingleObj M) ⋙ discrete) 0 := by
  intro h
  have hw := h.isWeakEquivalence_map (zeroIndex 2) (toZero fun _ : Fin 2 => ⦋1⦌)
  have key : ∀ (a b : SimplexCategory) (f : a ⟶ b),
      IsWeakEquivalence (discrete.map ((nerve (SingleObj M)).map f.op)) →
        Function.Bijective ((nerve (SingleObj M)).map f.op) := fun a b f hf =>
    (isWeakEquivalence_discrete_map_iff _).1 hf
  have hb : Function.Bijective ((nerve (SingleObj M)).map
      ((freezeFunctor 0 (zeroIndex 2)).map (toZero fun _ : Fin 2 => ⦋1⦌) 1).op) :=
    key _ _ _ hw
  have hcard : ∀ (a b : SimplexCategory) (f : a ⟶ b), a = ⦋1⦌ → b = ⦋0⦌ →
      Function.Bijective ((nerve (SingleObj M)).map f.op) → False := by
    rintro _ _ f rfl rfl hf
    obtain ⟨g, hg⟩ := exists_ne (1 : M)
    have h0 : Subsingleton ((nerve (SingleObj M)) _⦋0⦌) := nerveEquiv.subsingleton
    have h1 : Subsingleton ((nerve (SingleObj M)) _⦋1⦌) :=
      (Equiv.ofBijective _ hf).symm.subsingleton
    exact hg (eq_one_of_σ_eq_mk₁ M g (nerveEquiv.symm (SingleObj.star M))
      (Subsingleton.elim _ _))
  exact hcard _ _ _ (by rw [freezeFunctor_obj_apply]; rfl) (by rw [freezeFunctor_obj_apply]; rfl)
    hb

/-- The set behind a `0` may depend on the earlier indices. Place the nerve of a monoid `M`,
with discrete levels, in the first of two directions, constant in the second: it satisfies the
discreteness condition at the second place, where behind the `0` the diagram is constant at the
set of the chosen level of the first direction, a power of `M`. -/
theorem satisfiesSC_eval_zero_nerve_singleObj (M : Type u) [Monoid M] :
    SatisfiesSC ((Pi.eval (fun _ : Fin 2 => SimplexCategory) 0).op ⋙
      nerve (SingleObj M) ⋙ discrete) 1 :=
  SatisfiesSC.of_iso fun k => by
    have e : freezeFunctor (1 : Fin 2) k ⋙ Pi.eval (fun _ : Fin 2 => SimplexCategory) 0 =
        (Functor.const _).obj (k 0) := by
      rw [freezeFunctor, Functor.pi'_eval]
      exact if_pos (by decide)
    exact ⟨(nerve (SingleObj M)).obj (op (k 0)),
      ⟨eqToIso (congrArg (fun F : (Fin 2 → SimplexCategory) ⥤ SimplexCategory =>
        F.op ⋙ nerve (SingleObj M) ⋙ discrete) e) ≪≫ NatIso.ofComponents fun _ => Iso.refl _⟩⟩

/-! ### Hybrid Segal spaces -/

/-- The k-fold bar construction of a commutative monoid is m-hybrid for every `m ≥ k`: it is a
Segal k-category, with a set of cells at every place. -/
theorem isHybrid_bar {k : ℕ} (A : Type u) [AddCommMonoid A] {m : ℕ} (h : k ≤ m) :
    IsHybrid m (bar k A) :=
  ⟨bar_isNFoldSegal A, bar_kanComplex A, fun i hi => absurd i.2 (by omega),
    fun j _ => satisfiesSC_bar A j⟩

/-- For a non-trivial commutative group `A`, the k-fold bar construction is m-hybrid exactly
when `m ≥ k`. Its slices in the bar directions are nerves of the group, which are not complete,
so every bar direction has to be one of the discrete places: deloopings of groups are the
reason to allow sets of objects. -/
theorem isHybrid_bar_iff {k : ℕ} (A : Type u) [AddCommGroup A] [Nontrivial A] (m : ℕ) :
    IsHybrid m (bar k A) ↔ k ≤ m := by
  refine ⟨fun h => ?_, fun h => isHybrid_bar A h⟩
  by_contra hlt
  have hk : m < k := not_le.1 hlt
  let i : Fin k := ⟨k - 1, by omega⟩
  refine not_isCompleteSegalSpace_bar_slice A i _ (fun j hj => ?_)
    (h.2.2.1 i (by show m ≤ k - 1; omega) fun _ => ⦋1⦌)
  have hij : ¬ i < j := fun hij => by
    have h1 : (i : ℕ) < j := hij
    have h2 := j.2
    have h3 : (i : ℕ) = k - 1 := rfl
    omega
  show (if i < j then ⦋0⦌ else ⦋1⦌ : SimplexCategory).len = 1
  rw [if_neg hij]

/-- The 0-hybrid n-fold Segal spaces are the complete n-fold Segal spaces. -/
theorem isHybrid_zero_iff (X : NUpleSimplicialSpace.{u} n) :
    IsHybrid 0 X ↔ IsCompleteNFoldSegal X :=
  ⟨fun h => ⟨h.1, h.2.1, fun i => h.2.2.1 i (Nat.zero_le _)⟩,
    fun h => ⟨h.1, h.2.1, fun i _ => h.2.2 i, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩⟩

/-- For `m` at least the number of directions, the m-hybrid n-fold Segal spaces are the Segal
n-categories: n-fold Segal spaces with Kan levels satisfying the discreteness condition at every
place. -/
theorem isHybrid_iff_of_le {m : ℕ} (h : n ≤ m) (X : NUpleSimplicialSpace.{u} n) :
    IsHybrid m X ↔ IsNFoldSegal X ∧
      (∀ k : Fin n → SimplexCategory, SSet.KanComplex (X.obj (op k))) ∧
        ∀ j : Fin n, SatisfiesSC X j :=
  ⟨fun hX => ⟨hX.1, hX.2.1, fun j => hX.2.2.2 j (lt_of_lt_of_le j.2 h)⟩,
    fun hX => ⟨hX.1, hX.2.1, fun i hi => absurd i.2 (by omega), fun j _ => hX.2.2 j⟩⟩

/-- A constant diagram that is m-hybrid for some `m ≥ 1` has a value that is weakly equivalent
to a discrete space: hybrid Segal spaces have a set of objects, up to weak equivalence. -/
theorem exists_isWeakEquivalence_discrete_of_isHybrid_const {K : SSet.{u}} {m : ℕ}
    (h : IsHybrid (m + 1) (NUpleSimplicialSpace.const (n + 1) K)) :
    ∃ (S : Type u) (a : K ⟶ discrete.obj S), IsWeakEquivalence a :=
  (satisfiesSC_const_iff K 0).1 (h.2.2.2 0 (Nat.succ_pos m))

/-- The constant diagrams that are m-hybrid for some `m ≥ 1` are those at the Kan complexes
that are weakly equivalent to a discrete space. -/
theorem isHybrid_succ_const_iff (K : SSet.{u}) (m : ℕ) :
    IsHybrid (m + 1) (NUpleSimplicialSpace.const (n + 1) K) ↔
      SSet.KanComplex K ∧ ∃ (S : Type u) (a : K ⟶ discrete.obj S), IsWeakEquivalence a :=
  ⟨fun h => ⟨h.2.1 (zeroIndex _), exists_isWeakEquivalence_discrete_of_isHybrid_const h⟩,
    fun ⟨hK, hS⟩ => ⟨isNFoldSegal_const _ K, fun _ => hK,
      fun _ _ _ => (isCompleteSegalSpace_const_iff K).2 hK,
      fun j _ => (satisfiesSC_const_iff K j).2 hS⟩⟩

/-- The nerve of a monoid, with discrete levels, is m-hybrid for every `m ≥ 1`: a one-object
category is a Segal category. -/
theorem isHybrid_nerve_singleObj (M : Type u) [Monoid M] {m : ℕ} (hm : 1 ≤ m) :
    IsHybrid m (NUpleSimplicialSpace.ofSimplicial.obj (nerve (SingleObj M) ⋙ discrete)) :=
  ⟨isNFoldSegal_ofSimplicial_nerve _, fun _ => discrete_kanComplex _,
    fun i hi => absurd i.2 (by omega), fun j _ => SatisfiesSC.of_iso fun k => by
      obtain rfl : j = 0 := Subsingleton.elim _ _
      exact ⟨_, ⟨ofSimplicialFreezeIso _ k⟩⟩⟩

/-- The nerve of a non-trivial group, with discrete levels, is not 0-hybrid: its objects form a
set, but it is not complete, since every group element is an invertible arrow. -/
theorem not_isHybrid_zero_nerve_singleObj (G : Type u) [Group G] [Nontrivial G] :
    ¬ IsHybrid 0 (NUpleSimplicialSpace.ofSimplicial.obj (nerve (SingleObj G) ⋙ discrete)) :=
  fun h => not_isCompleteSegalSpace_nerve_singleObj G (by
    have := h.2.2.1 0 (Nat.zero_le _) (zeroIndex 1)
    rwa [NUpleSimplicialSpace.ofSimplicial_slice] at this)

/-- The constant diagram at the nerve of a non-trivial group is not m-hybrid for any `m ≥ 1`:
it is an n-fold Segal space with Kan levels, but its space of objects is not weakly equivalent
to a discrete space. -/
theorem not_isHybrid_succ_const_nerve_singleObj (G : Type u) [Group G] [Nontrivial G] (m : ℕ) :
    ¬ IsHybrid (m + 1) (NUpleSimplicialSpace.const (n + 1) (nerve (SingleObj G))) := fun h => by
  obtain ⟨S, a, ha⟩ := exists_isWeakEquivalence_discrete_of_isHybrid_const h
  exact not_isWeakEquivalence_nerve_singleObj_discrete G a ha

/-- The constant diagram at the nerve of the codiscrete category on a type `T` with a point is
m-hybrid for every `m`, in any number of directions: the nerve is a Kan complex and it is
weakly contractible, although its vertices are the elements of `T`. The discreteness condition
does not ask for a set of objects on the nose. -/
theorem isHybrid_const_nerve_codiscrete (T : Type u) (t : T) (m n : ℕ) :
    IsHybrid m (NUpleSimplicialSpace.const n (nerve (Codiscrete T))) := by
  have hK := kanComplex_nerve_codiscrete T
  have h0 : IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from (nerve (Codiscrete T))) :=
    isWeakEquivalence_of_contraction _ _ (nerveCodiscreteContraction T t _)
  have : IsIso (toUnit (Δ[0] : SSet.{u})) :=
    Limits.isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀ isTerminalTensorUnit _
  have h1 : IsWeakEquivalence (toUnit (nerve (Codiscrete T))) := by
    rw [toUnit_unique (toUnit (nerve (Codiscrete T)))
      (SSet.stdSimplex.isTerminalObj₀.from (nerve (Codiscrete T)) ≫ toUnit Δ[0])]
    exact h0.comp (isWeakEquivalence_of_isIso _)
  exact ⟨isNFoldSegal_const n _, fun _ => hK,
    fun _ _ _ => (isCompleteSegalSpace_const_iff _).2 hK,
    fun j _ => (satisfiesSC_const_iff _ j).2 ⟨PUnit, toUnit _, h1⟩⟩

/-! ### Spaces, and the condition on levels -/

/-- The constant n-uple simplicial space at a simplicial set `K` is 0-hybrid exactly when `K` is
a Kan complex: a space is a complete n-fold Segal space all of whose morphisms are invertible. -/
theorem isHybrid_zero_const_iff (n : ℕ) (K : SSet.{u}) :
    IsHybrid 0 (NUpleSimplicialSpace.const n K) ↔ SSet.KanComplex K :=
  ⟨fun h => h.2.1 (zeroIndex n), fun h => ⟨isNFoldSegal_const n K, fun _ => h,
    fun _ _ _ => (isCompleteSegalSpace_const_iff K).2 h,
    fun _ hj => absurd hj (Nat.not_lt_zero _)⟩⟩

/-- Without any direction, an m-hybrid 0-fold Segal space is a Kan complex, for every `m`. -/
theorem isHybrid_dim_zero_iff (m : ℕ) (X : NUpleSimplicialSpace.{u} 0) :
    IsHybrid m X ↔ SSet.KanComplex (X.obj (op (zeroIndex 0))) :=
  ⟨fun h => h.2.1 _, fun h => ⟨⟨fun i => i.elim0, fun i => i.elim0⟩, fun k => by
    obtain rfl : k = zeroIndex 0 := funext fun i => i.elim0
    exact h, fun i => i.elim0, fun j => j.elim0⟩⟩

/-- The constant diagram at the simplicial interval is not m-hybrid for any `m`, in any number
of directions: the interval is not a Kan complex. -/
theorem not_isHybrid_const_stdSimplex (m n : ℕ) :
    ¬ IsHybrid m (NUpleSimplicialSpace.const n (Δ[1] : SSet.{u})) :=
  fun h => not_kanComplex_stdSimplex_one (h.2.1 (zeroIndex n))

/-! ### Hybrid Segal spaces with sets of cells -/

/-- When the levels behind a `0` at the first `m` places are sets, being m-hybrid is the strict
notion: an n-fold Segal space with Kan levels for which the diagrams behind a `0` at the first `m`
places are constant diagrams at sets, and with completeness at the later places. -/
theorem isHybrid_iff_iso_const_discrete (m : ℕ) {X : NUpleSimplicialSpace.{u} n}
    (hX : ∀ j : Fin n, (j : ℕ) < m → ∀ k x : Fin n → SimplexCategory, ∃ T : Type u,
      Nonempty (X.obj (op ((freezeFunctor j k).obj x)) ≅ discrete.obj T)) :
    IsHybrid m X ↔ IsNFoldSegal X ∧ (∀ K, SSet.KanComplex (X.obj K)) ∧
      (∀ i : Fin n, m ≤ (i : ℕ) → SatisfiesCSS X i) ∧
      ∀ j : Fin n, (j : ℕ) < m → ∀ k : Fin n → SimplexCategory, ∃ S : Type u,
        Nonempty ((freezeFunctor j k).op ⋙ X ≅
          NUpleSimplicialSpace.const n (discrete.obj S)) :=
  and_congr_right' (and_congr ⟨fun h K => h K.unop, fun h k => h (op k)⟩
    (and_congr_right' (forall₂_congr fun j hj => satisfiesSC_iff_iso_const_discrete (hX j hj))))

/-- In general being m-hybrid is the strict notion up to levelwise weak homotopy equivalence: an
n-fold Segal space with Kan levels that is complete at the places after the first `m` is m-hybrid
exactly when it has a levelwise weak homotopy equivalence to an n-uple simplicial space for which
the diagrams behind a `0` at the first `m` places are constant diagrams at sets. -/
theorem isHybrid_iff_exists_strict (m : ℕ) (X : NUpleSimplicialSpace.{u} n) :
    IsHybrid m X ↔ IsNFoldSegal X ∧ (∀ K, SSet.KanComplex (X.obj K)) ∧
      (∀ i : Fin n, m ≤ (i : ℕ) → SatisfiesCSS X i) ∧
      ∃ (Y : NUpleSimplicialSpace.{u} n) (φ : X ⟶ Y), (∀ K, IsWeakEquivalence (φ.app K)) ∧
        ∀ j : Fin n, (j : ℕ) < m → ∀ k : Fin n → SimplexCategory, ∃ S : Type u,
          Nonempty ((freezeFunctor j k).op ⋙ Y ≅
            NUpleSimplicialSpace.const n (discrete.obj S)) := by
  refine and_congr_right' (and_congr ⟨fun h K => h K.unop, fun h k => h (op k)⟩
    (and_congr_right' ⟨fun h => ?_, ?_⟩))
  · simpa using exists_strict_of_satisfiesSC (s := Finset.univ.filter fun j => (j : ℕ) < m)
      (by simpa using h)
  · rintro ⟨Y, φ, hφ, hY⟩ j hj
    exact (satisfiesSC_iff_exists_strict X j).2 ⟨Y, φ, hφ, hY j hj⟩

/-! ### A mixed example -/

/-- The ordered bar construction of a partially ordered commutative monoid `P`, such as the
natural numbers with addition, is a k-hybrid (k+1)-fold Segal space, with both kinds of
conditions in force: behind a `0` at one of its first `k` places it is a point, and its last
direction, the nerve of the order of `P`, is complete. -/
theorem isHybrid_orderedBar {k : ℕ} (P : Type u) [AddCommMonoid P] [PartialOrder P]
    [IsOrderedAddMonoid P] : IsHybrid k (orderedBar k P) := by
  refine ⟨orderedBar_isNFoldSegal P, orderedBar_kanComplex P, fun i hi => ?_,
    fun j hj => SatisfiesSC.of_iso fun x => ?_⟩
  · obtain rfl : i = Fin.last k := Fin.ext (by have := i.2; simp only [Fin.val_last]; omega)
    exact orderedBar_satisfiesCSS_last P
  · obtain ⟨i, rfl⟩ : ∃ i : Fin k, i.castSucc = j := ⟨⟨j, hj⟩, rfl⟩
    exact ⟨PUnit, ⟨orderedBar_freeze_castSucc_iso P i x⟩⟩

/-- Every partially ordered commutative monoid `P` is the category of 1-morphisms of a k-hybrid
(k+1)-fold Segal space, for every `k`: there is one whose levels `(1, …, 1, •)` form the nerve
of `P`, with discrete levels. -/
theorem exists_isHybrid_slice_iso_nerve (k : ℕ) (P : Type u) [AddCommMonoid P] [PartialOrder P]
    [IsOrderedAddMonoid P] :
    ∃ X : NUpleSimplicialSpace.{u} (k + 1), IsHybrid k X ∧
      Nonempty (X.slice (Fin.last k) (fun _ => ⦋1⦌) ≅ nerve P ⋙ discrete) :=
  ⟨orderedBar k P, isHybrid_orderedBar P, ⟨orderedBarSliceCubeIso P⟩⟩

/-! ### The arrows of a hybrid Segal space -/

/-- The discreteness condition at place `j + 1` of an (n+1)-uple simplicial space with Kan
levels gives the discreteness condition at place `j` of its spaces of arrows. -/
theorem SatisfiesSC.homSpace {X : NUpleSimplicialSpace.{u} (n + 1)} {j : Fin n}
    (hX : ∀ M, SSet.KanComplex (X.obj M)) (h : SatisfiesSC X j.succ) (x y : X.Obj) :
    SatisfiesSC (X.homSpace x y) j :=
  SatisfiesSC.hoPullbackFunctor _ _ (fun _ => hX _) (fun K => by
      have : SSet.KanComplex ((X.curry _⦋0⦌).obj K) := hX _
      exact kanComplex_tensor ((X.curry _⦋0⦌).obj K) ((X.curry _⦋0⦌).obj K))
    (h.curry_obj ⦋1⦌)
    (SatisfiesSC.tensor (fun _ => hX _) (fun _ => hX _) (h.curry_obj ⦋0⦌) (h.curry_obj ⦋0⦌))

/-- The arrows of a hybrid Segal space all of whose places are discrete: for `m ≥ n + 1` and
two objects `x`, `y` of an m-hybrid (n+1)-fold Segal space `X`, the arrows from `x` to `y` form
an (m-1)-hybrid n-fold Segal space. -/
theorem isHybrid_homSpace_of_le {X : NUpleSimplicialSpace.{u} (n + 1)} {m : ℕ}
    (hm : n + 1 ≤ m) (h : IsHybrid m X) (x y : X.Obj) : IsHybrid (m - 1) (X.homSpace x y) :=
  ⟨h.1.homSpace x y, fun k => kanComplex_homSpace_obj (fun M => h.2.1 M.unop) x y (op k),
    fun i hi => absurd hi (by have := i.2; omega),
    fun j _ => (h.2.2.2 j.succ (by have := j.2; simp only [Fin.val_succ]; omega)).homSpace
      (fun M => h.2.1 M.unop) x y⟩

end HigherCat
