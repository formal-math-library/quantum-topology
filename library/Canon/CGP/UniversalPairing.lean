/-
The universal pairing, the functor and the disjoint union of the non-semisimple TQFT.
-/
import Canon.AlgebraicTopology.TQFT.NonSemisimple.UniversalConstruction
import Canon.CGP.CobordismFunctor
import Canon.CGP.GradedStateSpace
import Canon.CGP.TqftMap
import Canon.Lemmas.CGP.StateMapComp
import Canon.Lemmas.CGP.UnionVectors
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# The TQFT vector space functor and its lax monoidal structure

For every decorated surface `S` the invariant `Z` of closed decorated cobordisms pairs the formal
combinations of decorated cobordisms out of `S`, to surfaces without points, with those of the
decorated cobordisms into `S`.  Dividing by the two kernels leaves a nondegenerate pairing of
`V′(S)` and `V(S)`; gluing makes `V` a functor on decorated cobordisms, and disjoint union makes
that functor lax monoidal.

The library gives `Z` as a relation between closed decorated cobordisms and numbers, and the pairing
reads its value where it has exactly one.  Two vectors of `V(S)` with the same pairings with all of
`V′(S)` are equal when `Z` is a function, and `CGP.isSingleValued` in
`Canon.CGP.UniversalPairing.Proofs` proves that it is one at every level.  So the associativity and
unit laws of the disjoint union are written as equalities of pairings.

## Main definitions

* `tqftPairing S`: the pairing of `𝒱′(S)` and `𝒱(S)`.
* `CGP.statePairing S`: the induced pairing of `V′(S)` and `V(S)`.
* `tqftSpace S`, `tqftFunctor r`: the functor `V`, by the maps `tqftMap M` of `Canon.CGP.TqftMap`.
* `CGP.LaxUnionStructure r`, `SymmetricCob.tqftDisjointUnion r`: its lax monoidal structure.
-/

open scoped Manifold ContDiff TensorProduct
open BordismB CategoryTheory

noncomputable section

namespace CGP

variable {r : ℕ} [NeZero r]

/-- The generators of `𝒱′(S)`: the decorated cobordisms from `S` to surfaces without points. -/
def Cofilling (S : DecoratedSurface r) : Type 1 :=
  Σ E' : {E' : DecoratedSurface r // IsEmpty E'.surface.carrier}, DecoratedCobordism S E'.1

open Classical in
/-- The number of a set of values: its one element, and `0` if it does not have exactly one. -/
def soleValue (s : Set ℂ) : ℂ :=
  if h : ∃ v, s = {v} then h.choose else 0

/-- A set with one element has that element as its number. -/
theorem soleValue_singleton (v : ℂ) : soleValue {v} = v := by
  have h : ∃ w, ({v} : Set ℂ) = {w} := ⟨v, rfl⟩
  rw [soleValue, dif_pos h]
  exact (Set.singleton_eq_singleton_iff.1 h.choose_spec).symm

/-- The number `Z (N ∘ M)`: the value of `Z` on the gluings of `M` and `N`. -/
def pairingNumber {S : DecoratedSurface r} (N : Cofilling S) (M : Filling S) : ℂ :=
  soleValue (pairingValues N.2 M)

/-- On the combinations killed by every pairing with `N` the numbers `Z (N ∘ M)` sum to zero: a
set of two values or more carries the coefficient sum zero, as the pairings may take either. -/
theorem linearCombination_pairingNumber_eq_zero {S : DecoratedSurface r} (N : Cofilling S)
    {x : Filling S →₀ ℂ} (hx : x ∈ stateKernel S) :
    Finsupp.linearCombination ℂ (pairingNumber N) x = 0 := by
  classical
  simp only [stateKernel, Submodule.mem_iInf, LinearMap.mem_ker] at hx
  let y : Set ℂ →₀ ℂ := x.mapDomain (pairingValues N.2)
  have hy : ∀ g : Set ℂ → ℂ, (∀ s, g s ∈ s ∨ s = ∅ ∧ g s = 0) →
      Finsupp.linearCombination ℂ g y = 0 := fun g hg => by
    refine (Finsupp.linearCombination_mapDomain ℂ (v' := g) (pairingValues N.2) x).trans
      (hx N.1 N.2 ⟨g ∘ pairingValues N.2, fun M => ⟨hg _, fun M' h => congrArg g ?_⟩⟩)
    ext v
    exact ⟨fun ⟨M'', X, h', hX, hv⟩ => ⟨M'', X, h.trans h', hX, hv⟩,
      fun ⟨M'', X, h', hX, hv⟩ => ⟨M'', X, h.symm.trans h', hX, hv⟩⟩
  have hg : ∀ s : Set ℂ, ∃ c, c ∈ s ∨ s = ∅ ∧ c = 0 := fun s => by
    rcases s.eq_empty_or_nonempty with hs | ⟨c, hc⟩
    exacts [⟨0, Or.inr ⟨hs, rfl⟩⟩, ⟨c, Or.inl hc⟩]
  choose g hg using hg
  refine Eq.trans ((Finsupp.linearCombination_mapDomain ℂ (v' := soleValue)
    (pairingValues N.2) x).symm) (Eq.trans ?_ (hy g hg))
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
  refine Finsupp.sum_congr fun s _ => ?_
  by_cases h : ∀ v ∈ s, v = g s
  · congr 1
    rcases hg s with hs | ⟨hs, hs0⟩
    · exact (congrArg soleValue (Set.Subset.antisymm h (Set.singleton_subset_iff.2 hs))).trans
        (soleValue_singleton _)
    · rw [hs0, soleValue, dif_neg]
      rintro ⟨v, hv⟩
      exact Set.singleton_ne_empty v (hv ▸ hs)
  · push Not at h
    obtain ⟨b, hb, hne⟩ := h
    have h' := hy (Function.update g s b) fun t => by
      rcases eq_or_ne t s with rfl | ht
      · exact Or.inl (by rwa [Function.update_self])
      · rw [Function.update_of_ne ht]
        exact hg t
    have e : Finsupp.linearCombination ℂ (Function.update g s b) y =
        Finsupp.linearCombination ℂ g y + y s * (b - g s) := by
      rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
        ← sub_eq_iff_eq_add', Finsupp.sum, Finsupp.sum, ← Finset.sum_sub_distrib,
        Finset.sum_eq_single s (fun t _ ht => by simp [Function.update_of_ne ht]) (fun hs => by
          simp [Finsupp.notMem_support_iff.1 hs])]
      simp [mul_sub]
    rw [h', hy g hg, zero_add, eq_comm, mul_eq_zero, or_iff_left (sub_ne_zero.2 hne)] at e
    rw [e]
    simp

end CGP

open CGP

variable {r : ℕ} [NeZero r]

/-- The pairing `⟨·, ·⟩ : 𝒱′(S) × 𝒱(S) → ℂ` of the universal construction, for a decorated
surface `S`: on a decorated cobordism `N` from `S` to the empty surface and a decorated cobordism
`M` from the empty surface to `S` it is `Z (N ∘ M)`, and it is bilinear.

See more: bcgp-non-semisimple-tqft p.14
See more: bcgp-non-semisimple-tqft p.14
Convention: the empty surface is any surface without points; `Z` is given as a relation, and `Z(N ∘ M)` is its value on the gluings where it has exactly one, as the source's `Z` has at `r ≥ 2`, `4 ∤ r`, and `0` elsewhere. -/
def tqftPairing (S : DecoratedSurface r) :
    (Cofilling S →₀ ℂ) →ₗ[ℂ] (Filling S →₀ ℂ) →ₗ[ℂ] ℂ :=
  UniversalConstruction.pairing pairingNumber

/-- The combinations by which `V(S)` is divided lie in the right kernel of the pairing. -/
theorem stateKernel_le_ker_flip_tqftPairing (S : DecoratedSurface r) :
    stateKernel S ≤ LinearMap.ker (tqftPairing S).flip := fun x hx =>
  LinearMap.mem_ker.2 <| Finsupp.lhom_ext fun N c => by
    simp [tqftPairing, UniversalConstruction.pairing,
      linearCombination_pairingNumber_eq_zero N hx]

/-- The pairing `⟨·, ·⟩_S : V′(S) × V(S) → ℂ` induced by that of `𝒱′(S)` and `𝒱(S)`: here `V′(S)`
is `𝒱′(S)` divided by the left kernel and `V(S)` is `CGP.StateSpace r S`, the quotient of `𝒱(S)`
by the right kernel.

See more: bcgp-non-semisimple-tqft p.14
See more: bcgp-non-semisimple-tqft p.14 -/
def CGP.statePairing (S : DecoratedSurface r) :
    UniversalConstruction.coSpace (pairingNumber (S := S)) →ₗ[ℂ] StateSpace r S →ₗ[ℂ] ℂ :=
  (tqftPairing S).liftQ₂ _ _ le_rfl (stateKernel_le_ker_flip_tqftPairing S)

/-- Fillings with the same values of all pairings have the same pairing with `V′(S)`. -/
theorem CGP.statePairing_of_eq {S E E' : DecoratedSurface r} [hE : IsEmpty E.surface.carrier]
    [hE' : IsEmpty E'.surface.carrier] {M : DecoratedCobordism E S} {M' : DecoratedCobordism E' S}
    (h : ∀ (F : DecoratedSurface r) (_ : IsEmpty F.surface.carrier) (N : DecoratedCobordism S F),
      pairingValues N ⟨⟨E, hE⟩, M⟩ = pairingValues N ⟨⟨E', hE'⟩, M'⟩)
    (a : UniversalConstruction.coSpace (pairingNumber (S := S))) :
    statePairing S a (StateSpace.of M) = statePairing S a (StateSpace.of M') := by
  have e : ∀ W W' : Filling S, (∀ N, pairingNumber N W = pairingNumber N W') →
      (tqftPairing S).flip (Finsupp.single W 1) = (tqftPairing S).flip (Finsupp.single W' 1) :=
    fun W W' hW => Finsupp.lhom_ext fun N c => by
      simp [tqftPairing, UniversalConstruction.pairing, hW N]
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  exact LinearMap.congr_fun (e _ _ fun N => congrArg soleValue (h _ N.1.2 _)) y

/-- The complex vector space `V(S)` as an object of `Vect_ℂ`: the value of the functor `V` at the
decorated surface `S`.

See more: bcgp-non-semisimple-tqft p.14
See more: bcgp-non-semisimple-tqft p.14 -/
def tqftSpace (S : DecoratedSurface r) : ModuleCat.{1} ℂ :=
  ModuleCat.of ℂ (StateSpace r S)

/-- The TQFT functor `V` from decorated surfaces and decorated cobordisms to complex vector
spaces and linear maps: it takes `S` to `V(S)` and `M` to `V(M)`, `[W] ↦ [M ∘ W]`.  It takes
diffeomorphic decorated cobordisms to one map, identity cylinders to identities and gluings to
composites.

See more: bcgp-non-semisimple-tqft p.14
See more: bcgp-non-semisimple-tqft p.14 -/
def tqftFunctor (r : ℕ) [NeZero r] :
    {map : ∀ S T : DecoratedSurface r, DecoratedCobordism S T → (tqftSpace S ⟶ tqftSpace T) //
      IsCobordismFunctor tqftSpace fun {S T} => map S T} :=
  ⟨fun _ _ M => ModuleCat.ofHom (tqftMap M),
    { map_congr := fun M _ h =>
        congrArg ModuleCat.ofHom ((isStateMap_tqftMap M).of_isDiffeomorphic h).eq_tqftMap
      map_id := fun S I hI => by
        obtain ⟨J, hJ, hglue⟩ :=
          DecoratedCobordism.exists_isMappingCylinder_refl_isGluing_right S
        have hid : IsStateMap I (LinearMap.id : StateSpace r S →ₗ[ℂ] StateSpace r S) :=
          IsStateMap.of_isDiffeomorphic
            (fun E _ W X hX => ((hglue E W).isDiffeomorphic hX).mk_eq_mk) (hJ.isDiffeomorphic hI)
        exact (congrArg ModuleCat.ofHom hid.eq_tqftMap).symm
      map_comp := fun M₁ M₂ X hX =>
        congrArg ModuleCat.ofHom (IsStateMap.comp_of_isGluing hX (isStateMap_tqftMap M₁)
          (isStateMap_tqftMap M₂) (isStateMap_tqftMap X)) }⟩

/-- `Z` is a function: it has at most one value on every closed decorated cobordism. -/
def CGP.IsSingleValued (r : ℕ) [NeZero r] : Prop :=
  ∀ (F G : DecoratedSurface r) (_ : IsEmpty F.surface.carrier) (_ : IsEmpty G.surface.carrier)
    (X : DecoratedCobordism F G), {v | X.IsValue v}.Subsingleton

/-- A lax monoidal structure on `V : Cob → Vect_ℂ` given by disjoint union: the maps `⊔_{S,T}`,
which send `[M₁] ⊗ [M₂]` to `[M₁ ⊔ M₂]` and are natural in `(S, T)`, and the unit map `ℂ → V(∅)`,
`1 ↦ [∅]`, with the associativity and unit axioms through the maps `V` of the associators and
unitors of `Cob`.  The vectors on the two sides of these axioms have the same pairing with every
element of `V′`.

See more: bcgp-non-semisimple-tqft p.14
See more: bcgp-non-semisimple-tqft p.15
See more: bcgp-non-semisimple-tqft p.14
See more: bcgp-non-semisimple-tqft p.15
Convention: `Cob` is given by representatives; the disjoint union, strict in the source, has mapping cylinders as associators and unitors, axioms holding through their maps; `Z` is a relation, so the associativity and unit axioms are equalities of pairings with `V′`, which are equalities in `V` as `Z` has one value. -/
structure CGP.LaxUnionStructure (r : ℕ) [NeZero r] where
  /-- The map `⊔_{S,T} : V(S) ⊗ V(T) → V(S ⊔ T)`. -/
  union : ∀ S T : DecoratedSurface r,
    StateSpace r S ⊗[ℂ] StateSpace r T →ₗ[ℂ] StateSpace r (S.sum T)
  /-- The unit map `ℂ → V(∅)`. -/
  unit : ℂ →ₗ[ℂ] StateSpace r (DecoratedSurface.empty r)
  /-- On generators the maps are the disjoint union: `[M₁] ⊗ [M₂] ↦ [M₁ ⊔ M₂]`. -/
  isUnionMap : ∀ S T, IsUnionMap (TensorProduct.curry (union S T))
  /-- The unit map sends `1` to the class of the empty decorated cobordism. -/
  unit_one : unit 1 = StateSpace.of (DecoratedCobordism.empty (r := r) 0)
  /-- Naturality in the pair of surfaces. -/
  union_natural : ∀ {S T S' T' : DecoratedSurface r} (M : DecoratedCobordism S T)
    (M' : DecoratedCobordism S' T') (X : DecoratedCobordism (S.sum S') (T.sum T')),
    M.IsDisjointUnion M' X →
      union T T' ∘ₗ TensorProduct.map (tqftMap M) (tqftMap M') = tqftMap X ∘ₗ union S S'
  /-- The associativity axiom, under every pairing. -/
  associativity : ∀ (S T U : DecoratedSurface r)
    (A : DecoratedCobordism ((S.sum T).sum U) (S.sum (T.sum U))), A.IsAssociator → ∀ a,
      statePairing _ a ∘ₗ tqftMap A ∘ₗ union (S.sum T) U ∘ₗ (union S T).rTensor (StateSpace r U) =
        statePairing _ a ∘ₗ union S (T.sum U) ∘ₗ (union T U).lTensor (StateSpace r S) ∘ₗ
          (TensorProduct.assoc ℂ (StateSpace r S) (StateSpace r T) (StateSpace r U)).toLinearMap
  /-- The left unit axiom, under every pairing. -/
  left_unitality : ∀ (S : DecoratedSurface r)
    (L : DecoratedCobordism ((DecoratedSurface.empty r).sum S) S), L.IsLeftUnitor → ∀ a,
      statePairing S a ∘ₗ tqftMap L ∘ₗ union (DecoratedSurface.empty r) S ∘ₗ
          unit.rTensor (StateSpace r S) =
        statePairing S a ∘ₗ (TensorProduct.lid ℂ (StateSpace r S)).toLinearMap
  /-- The right unit axiom, under every pairing. -/
  right_unitality : ∀ (S : DecoratedSurface r)
    (R : DecoratedCobordism (S.sum (DecoratedSurface.empty r)) S), R.IsRightUnitor → ∀ a,
      statePairing S a ∘ₗ tqftMap R ∘ₗ union S (DecoratedSurface.empty r) ∘ₗ
          unit.lTensor (StateSpace r S) =
        statePairing S a ∘ₗ (TensorProduct.rid ℂ (StateSpace r S)).toLinearMap

/-- The bilinear map `[M₁], [M₂] ↦ [M₁ ⊔ M₂]` of the disjoint union. -/
def CGP.stateUnion (S T : DecoratedSurface r) :
    StateSpace r S →ₗ[ℂ] StateSpace r T →ₗ[ℂ] StateSpace r (S.sum T) :=
  (exists_linearMap_mk_disjointUnion S T).choose

/-- It is the disjoint union map. -/
theorem CGP.isUnionMap_stateUnion (S T : DecoratedSurface r) : IsUnionMap (stateUnion S T) :=
  (exists_linearMap_mk_disjointUnion S T).choose_spec

/-- Two linear maps out of `V(S)` which agree on the vectors `[M]` are equal. -/
theorem CGP.StateSpace.linearMap_ext {S : DecoratedSurface r} {V : Type*} [AddCommGroup V]
    [Module ℂ V] {f g : StateSpace r S →ₗ[ℂ] V}
    (h : ∀ M : Filling S, f (@StateSpace.of r _ S M.1.1 M.1.2 M.2) =
      g (@StateSpace.of r _ S M.1.1 M.1.2 M.2)) : f = g :=
  Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun M => LinearMap.ext_ring (h M))

/-- The lax monoidal structure of `V : Cob → Vect_ℂ` by disjoint union: the maps
`V(S₁) ⊗ V(S₂) → V(S₁ ⊔ S₂)`, `[M₁] ⊗ [M₂] ↦ [M₁ ⊔ M₂]`, natural in `(S₁, S₂)`, and the unit map
`ℂ → V(∅)`, `1 ↦ [∅]`, which satisfy the associativity and unit axioms with respect to the maps
`V` of the associators and unitors of `Cob`.

See more: bcgp-non-semisimple-tqft p.14
See more: bcgp-non-semisimple-tqft p.15
See more: bcgp-non-semisimple-tqft p.14
See more: bcgp-non-semisimple-tqft p.15
Convention: `Cob` is given by representatives; the disjoint union, strict in the source, has mapping cylinders as associators and unitors, axioms holding through their maps; `Z` is a relation, so the associativity and unit axioms are equalities of pairings with `V′`, which are equalities in `V` as `Z` has one value. -/
def SymmetricCob.tqftDisjointUnion (r : ℕ) [NeZero r] : CGP.LaxUnionStructure r where
  union S T := TensorProduct.lift (stateUnion S T)
  unit := LinearMap.toSpanSingleton ℂ _ (StateSpace.of (DecoratedCobordism.empty (r := r) 0))
  isUnionMap S T E E' _ _ M M' X hX :=
    isUnionMap_stateUnion S T E E' M M' X hX
  unit_one := LinearMap.toSpanSingleton_apply_one ℂ _ _
  union_natural {S T S' T'} M M' X hX := by
    refine TensorProduct.ext (StateSpace.linearMap_ext fun W =>
      StateSpace.linearMap_ext fun W' => ?_)
    have := W.1.2
    have := W'.1.2
    obtain ⟨P, hP⟩ := W.2.exists_isGluing M
    obtain ⟨P', hP'⟩ := W'.2.exists_isGluing M'
    obtain ⟨U, hU⟩ := W.2.exists_isDisjointUnion W'.2
    obtain ⟨Q, hQ⟩ := P.exists_isDisjointUnion P'
    refine (congrArg₂ (fun a b => (stateUnion T T') a b)
      (isStateMap_tqftMap M _ W.2 P hP) (isStateMap_tqftMap M' _ W'.2 P' hP')).trans ?_
    refine (isUnionMap_stateUnion T T' _ _ P P' Q hQ).trans ?_
    exact (isStateMap_tqftMap X _ U Q (hP.disjointUnion hP' hU hX hQ)).symm.trans
      (congrArg (tqftMap X)
        (isUnionMap_stateUnion S S' _ _ W.2 W'.2 U hU).symm)
  associativity S T U A hA a := by
    refine TensorProduct.ext_threefold fun x y z => ?_
    revert x y z
    suffices h : ∀ (W₁ : Filling S) (W₂ : Filling T) (W₃ : Filling U),
        statePairing _ a (tqftMap A ((stateUnion (S.sum T) U)
          ((stateUnion S T) (@StateSpace.of r _ S W₁.1.1 W₁.1.2 W₁.2)
            (@StateSpace.of r _ T W₂.1.1 W₂.1.2 W₂.2))
          (@StateSpace.of r _ U W₃.1.1 W₃.1.2 W₃.2))) =
        statePairing _ a ((stateUnion S (T.sum U))
          (@StateSpace.of r _ S W₁.1.1 W₁.1.2 W₁.2)
          ((stateUnion T U) (@StateSpace.of r _ T W₂.1.1 W₂.1.2 W₂.2)
            (@StateSpace.of r _ U W₃.1.1 W₃.1.2 W₃.2))) by
      intro x y z
      simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
        LinearEquiv.coe_coe, TensorProduct.assoc_tmul, TensorProduct.lift.tmul]
      have e : ((stateUnion S T).compr₂
          (stateUnion (S.sum T) U)).compr₂
            (LinearMap.llcomp ℂ _ _ _ (statePairing _ a ∘ₗ tqftMap A)) =
          (LinearMap.llcomp ℂ _ _ _).flip (stateUnion T U) ∘ₗ
            LinearMap.llcomp ℂ _ _ _ ∘ₗ
              (stateUnion S (T.sum U)).compr₂ (statePairing (S.sum (T.sum U)) a) :=
        StateSpace.linearMap_ext fun W₁ => StateSpace.linearMap_ext fun W₂ =>
          StateSpace.linearMap_ext fun W₃ => h W₁ W₂ W₃
      exact LinearMap.congr_fun (LinearMap.congr_fun₂ e x y) z
    intro W₁ W₂ W₃
    have := W₁.1.2
    have := W₂.1.2
    have := W₃.1.2
    obtain ⟨P, hP⟩ := W₁.2.exists_isDisjointUnion W₂.2
    obtain ⟨X, hX⟩ := P.exists_isDisjointUnion W₃.2
    obtain ⟨Q, hQ⟩ := W₂.2.exists_isDisjointUnion W₃.2
    obtain ⟨Y, hY⟩ := W₁.2.exists_isDisjointUnion Q
    rw [isUnionMap_stateUnion S T _ _ W₁.2 W₂.2 P hP,
      isUnionMap_stateUnion (S.sum T) U _ _ P W₃.2 X hX,
      isUnionMap_stateUnion T U _ _ W₂.2 W₃.2 Q hQ,
      isUnionMap_stateUnion S (T.sum U) _ _ W₁.2 Q Y hY]
    obtain ⟨_, _, M, h, hM⟩ :=
      (isStateMap_tqftMap A).exists_of_isAssociator hP hX hQ hY hA
    exact (congrArg (statePairing _ a) h).trans (statePairing_of_eq hM a)
  left_unitality S L hL a := by
    refine TensorProduct.ext (LinearMap.ext_ring (StateSpace.linearMap_ext fun W => ?_))
    have := W.1.2
    obtain ⟨X, hX⟩ := (DecoratedCobordism.empty (r := r) 0).exists_isDisjointUnion W.2
    obtain ⟨_, _, M, h, hM⟩ := (isStateMap_tqftMap L).exists_of_isLeftUnitor hX hL
    refine (congrArg (statePairing S a) (Eq.trans (congrArg (tqftMap L) ?_) h)).trans
      ((statePairing_of_eq hM a).trans (congrArg (statePairing S a)
        ((TensorProduct.lid_tmul (@StateSpace.of r _ S W.1.1 W.1.2 W.2) (1 : ℂ)).trans
          (one_smul ℂ _)).symm))
    exact (congrArg (fun b => (stateUnion (DecoratedSurface.empty r) S)
      b _) (one_smul ℂ _)).trans
      (isUnionMap_stateUnion _ S _ _ _ W.2 X hX)
  right_unitality S R hR a := by
    refine TensorProduct.ext (StateSpace.linearMap_ext fun W => LinearMap.ext_ring ?_)
    have := W.1.2
    obtain ⟨X, hX⟩ := W.2.exists_isDisjointUnion (DecoratedCobordism.empty (r := r) 0)
    obtain ⟨_, _, M, h, hM⟩ := (isStateMap_tqftMap R).exists_of_isRightUnitor hX hR
    refine (congrArg (statePairing S a) (Eq.trans (congrArg (tqftMap R) ?_) h)).trans
      ((statePairing_of_eq hM a).trans (congrArg (statePairing S a)
        ((TensorProduct.rid_tmul (@StateSpace.of r _ S W.1.1 W.1.2 W.2) (1 : ℂ)).trans
          (one_smul ℂ _)).symm))
    exact (congrArg (fun b => (stateUnion S (DecoratedSurface.empty r))
      _ b) (one_smul ℂ _)).trans
      (isUnionMap_stateUnion S _ _ _ W.2 _ X hX)

end
