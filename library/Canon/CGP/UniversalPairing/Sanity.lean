/-
Tests for the universal pairing, the functor `V` and its lax monoidal structure.
-/
import Canon.CGP.GradedStateSpace.Sanity
import Canon.CGP.StateSpace.Sanity
import Canon.CGP.UniversalPairing

/-!
# Tests for the TQFT vector space functor

* The pairing of two generators is the value of `Z` on every gluing of them, computed on empty
  cobordisms and on two balls along a sphere; it vanishes outside the levels of the source; its
  kernels give `V′(S)` and, for one-valued `Z`, `V(S)`, on which the induced pairing is
  nondegenerate.
* `V(S)` is a line on `∅` and not zero on a sphere; the functor is by the maps `V(M)`, and the
  zero assignment is not a functor.
* Disjoint union of vectors: values on empty cobordisms, injectivity, the unit map is a bijection,
  and the structure is the only one of its kind.
-/

noncomputable section

namespace CGP.UniversalPairingSanity

open scoped Manifold ContDiff TensorProduct
open CategoryTheory

variable {r : ℕ} [NeZero r]

/-- The generator of `𝒱(S)` of a decorated cobordism from a surface without points. -/
abbrev gen {S E : DecoratedSurface r} [hE : IsEmpty E.surface.carrier]
    (M : DecoratedCobordism E S) : Filling S →₀ ℂ :=
  Finsupp.single (⟨⟨E, hE⟩, M⟩ : Filling S) 1

/-- The generator of `𝒱′(S)` of a decorated cobordism to a surface without points. -/
abbrev coGen {S E : DecoratedSurface r} [hE : IsEmpty E.surface.carrier]
    (N : DecoratedCobordism S E) : Cofilling S →₀ ℂ :=
  Finsupp.single (⟨⟨E, hE⟩, N⟩ : Cofilling S) 1

/-- Outside the levels of the source `Z` has no value and so at most one. -/
theorem isSingleValued_of_four_dvd (h4 : 4 ∣ r) : IsSingleValued r :=
  fun _ _ _ _ X v hv _ _ => absurd hv (DecoratedCobordism.not_isValue_of_four_dvd h4 X v)

/-- A closed invariant with one value on every closed decorated cobordism is single valued. -/
theorem isSingleValued_of_eq_singleton
    (Z : ∀ E E' : DecoratedSurface r, DecoratedCobordism E E' → ℂ)
    (hZ : ∀ (E E' : DecoratedSurface r) (_ : IsEmpty E.surface.carrier)
      (_ : IsEmpty E'.surface.carrier) (X : DecoratedCobordism E E'),
      {v | X.IsValue v} = {Z E E' X}) : IsSingleValued r :=
  fun F G hF hG X => (hZ F G hF hG X).symm ▸ Set.subsingleton_singleton

/-! ### The pairing -/

/-- `⟨N, M⟩ = Z (N ∘ M)`: where `Z` has the one value `v` on a gluing of two generators, their
pairing is `v`. -/
theorem tqftPairing_eq_of_isValue {S E F : DecoratedSurface r} [IsEmpty E.surface.carrier]
    [IsEmpty F.surface.carrier] {M : DecoratedCobordism E S} {N : DecoratedCobordism S F}
    {X : DecoratedCobordism E F} (hX : M.IsGluing N X) {v : ℂ}
    (hv : {w | X.IsValue w} = {v}) : tqftPairing S (coGen N) (gen M) = v := by
  have e : tqftPairing S (coGen N) (gen M) =
      pairingNumber (⟨⟨F, inferInstance⟩, N⟩ : Cofilling S) ⟨⟨E, inferInstance⟩, M⟩ :=
    (congrArg (fun φ : (Filling S →₀ ℂ) →ₗ[ℂ] ℂ => φ (gen M))
      ((Finsupp.linearCombination_single ℂ (1 : ℂ) _).trans (one_smul ℂ _))).trans
      ((Finsupp.linearCombination_single ℂ (1 : ℂ) _).trans (one_smul ℂ _))
  exact e.trans ((congrArg soleValue
    ((pairingValues_eq N (⟨⟨E, inferInstance⟩, M⟩ : Filling S) hX).trans hv)).trans
      (soleValue_singleton v))

/-- The source's definition given back: if `Z` has the one value `Z X` on every closed `X`, the
pairing of two generators is `Z` of every gluing of them. -/
theorem tqftPairing_eq_Z (Z : ∀ E E' : DecoratedSurface r, DecoratedCobordism E E' → ℂ)
    (hZ : ∀ (E E' : DecoratedSurface r) (_ : IsEmpty E.surface.carrier)
      (_ : IsEmpty E'.surface.carrier) (X : DecoratedCobordism E E'),
      {v | X.IsValue v} = {Z E E' X})
    {S E F : DecoratedSurface r} [hE : IsEmpty E.surface.carrier] [hF : IsEmpty F.surface.carrier]
    (M : DecoratedCobordism E S) (N : DecoratedCobordism S F) (X : DecoratedCobordism E F)
    (hX : M.IsGluing N X) : tqftPairing S (coGen N) (gen M) = Z E F X :=
  tqftPairing_eq_of_isValue hX (hZ E F hE hF X)

/-- The pairing is bilinear in the coefficients, with no conjugation. -/
theorem tqftPairing_smul_smul {S E F : DecoratedSurface r} [IsEmpty E.surface.carrier]
    [IsEmpty F.surface.carrier] (M : DecoratedCobordism E S) (N : DecoratedCobordism S F)
    (a b : ℂ) :
    tqftPairing S (a • coGen N) (b • gen M) = a * b * tqftPairing S (coGen N) (gen M) := by
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- Values: `⟨∅_{n'}, ∅_n⟩ = δ ^ (n + n')` for the empty cobordisms of weights `n` and `n'`. -/
theorem tqftPairing_empty (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r) (n n' : ℤ) :
    tqftPairing (DecoratedSurface.empty r) (coGen (DecoratedCobordism.empty (r := r) n'))
        (gen (DecoratedCobordism.empty (r := r) n)) = (lambda r * deltaPlus r) ^ (n + n') :=
  tqftPairing_eq_of_isValue (DecoratedCobordism.isGluing_empty n n')
    (Set.ext fun w => DecoratedCobordism.isValue_empty_iff hr h4 _ w)

/-- A value over a surface with points, `Z` being one valued: along the sphere two balls, one with
the unknot coloured by `V_0`, pair to `δ ^ n η`. -/
theorem exists_tqftPairing_sphereEmpty (hr2 : 2 ≤ r) (hr : Odd r) (n : ℤ)
    (hZ : IsSingleValued r) :
    ∃ (W : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.Sanity.sphereEmpty r))
      (N : DecoratedCobordism (DecoratedSurface.Sanity.sphereEmpty r) (DecoratedSurface.empty r)),
      tqftPairing (DecoratedSurface.Sanity.sphereEmpty r) (coGen N) (gen W) =
        (lambda r * deltaPlus r) ^ n * eta r := by
  obtain ⟨W, N, X, hX, -, hv⟩ := StateSpace.exists_gluing_sphereEmpty hr2 hr n
  exact ⟨W, N, tqftPairing_eq_of_isValue hX (Set.eq_singleton_iff_unique_mem.2
    ⟨hv, fun w hw => hZ _ _ inferInstance inferInstance X hw hv⟩)⟩

/-- Outside the levels of the source the pairing is zero. -/
theorem tqftPairing_eq_zero (h : r < 2 ∨ 4 ∣ r) (S : DecoratedSurface r) : tqftPairing S = 0 := by
  have hno : ∀ (E E' : DecoratedSurface r) (X : DecoratedCobordism E E') (v : ℂ), ¬ X.IsValue v :=
    fun _ _ X v hv => h.elim (fun hr => DecoratedCobordism.not_isValue_of_lt_two hr X v hv)
      fun h4 => DecoratedCobordism.not_isValue_of_four_dvd h4 X v hv
  refine Finsupp.lhom_ext fun N a => Finsupp.lhom_ext fun M b => ?_
  have h0 : ¬ ∃ v, pairingValues N.2 M = {v} := fun ⟨v, hv⟩ =>
    have ⟨M', X, _, _, hX⟩ : v ∈ pairingValues N.2 M := hv.symm ▸ rfl
    hno _ _ X v hX
  simp [tqftPairing, UniversalConstruction.pairing, pairingNumber, soleValue, h0]

/-- `V(S)` is `𝒱(S)` divided by the right kernel when `Z` is one valued: then `[x] = 0` exactly
when all `⟨y, x⟩` are `0`. -/
theorem mk_eq_zero_iff (hZ : IsSingleValued r) {S : DecoratedSurface r} (x : Filling S →₀ ℂ) :
    StateSpace.mk x = 0 ↔ ∀ y, tqftPairing S y x = 0 := by
  rw [← LinearMap.mem_ker, (StateSpace.mk_surjective_and_ker S).2.1]
  refine ⟨fun h y => LinearMap.congr_fun (stateKernel_le_ker_flip_tqftPairing S h) y,
    fun h => (StateSpace.mem_stateKernel_iff x).2 fun E' hE' N z hz => ?_⟩
  have he : z = pairingNumber (⟨⟨E', hE'⟩, N⟩ : Cofilling S) := funext fun M => by
    rcases (hz M).1 with h1 | ⟨h1, h2⟩
    · have hs : pairingValues N M = {z M} :=
        (subsingleton_pairingValues hZ N M).eq_singleton_of_mem h1
      exact ((congrArg soleValue hs).trans (soleValue_singleton _)).symm
    · show z M = soleValue (pairingValues N M)
      rw [h2, soleValue, dif_neg]
      rintro ⟨v, hv⟩
      exact Set.singleton_ne_empty v (hv ▸ h1)
  have h1 := h (Finsupp.single (⟨⟨E', hE'⟩, N⟩ : Cofilling S) 1)
  have e : tqftPairing S (Finsupp.single (⟨⟨E', hE'⟩, N⟩ : Cofilling S) 1) =
      Finsupp.linearCombination ℂ (pairingNumber (⟨⟨E', hE'⟩, N⟩ : Cofilling S)) :=
    (Finsupp.linearCombination_single ℂ _ _).trans (one_smul ℂ _)
  rw [e] at h1
  rw [he]
  exact h1

/-- The induced pairing takes the classes to the pairing of their representatives. -/
theorem statePairing_mk_mk {S : DecoratedSurface r} (y : Cofilling S →₀ ℂ)
    (x : Filling S →₀ ℂ) :
    statePairing S (Submodule.Quotient.mk y) (StateSpace.mk x) = tqftPairing S y x := by
  have e : StateSpace.mk x = (Submodule.Quotient.mk x : StateSpace r S) :=
    LinearMap.congr_fun (show (StateSpace.mk : (Filling S →₀ ℂ) →ₗ[ℂ] StateSpace r S) =
      (stateKernel S).mkQ from Finsupp.lhom_ext' fun a => LinearMap.ext_ring
        ((Finsupp.linearCombination_single ℂ (1 : ℂ) a).trans (one_smul ℂ _))) x
  rw [e]
  rfl

/-- The induced pairing of two empty cobordisms is `δ ^ (n + n')`, so it is not zero. -/
theorem statePairing_empty (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r) (n n' : ℤ) :
    statePairing (DecoratedSurface.empty r)
        (Submodule.Quotient.mk (coGen (DecoratedCobordism.empty (r := r) n')))
        (StateSpace.of (DecoratedCobordism.empty (r := r) n)) =
      (lambda r * deltaPlus r) ^ (n + n') :=
  (congrArg (statePairing (DecoratedSurface.empty r) _)
    ((StateSpace.mk_surjective_and_ker _).2.2 _ _).symm).trans
      ((statePairing_mk_mk _ _).trans (tqftPairing_empty hr h4 n n'))

/-- The induced pairing is nondegenerate on both sides: on the left always, on the right when `Z`
is one valued. -/
theorem statePairing_nondegenerate (S : DecoratedSurface r) :
    (∀ a, (∀ v, statePairing S a v = 0) → a = 0) ∧
      (IsSingleValued r → ∀ v, (∀ a, statePairing S a v = 0) → v = 0) := by
  constructor
  · intro a h
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    refine (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_ker.2 (LinearMap.ext fun x => ?_))
    exact (statePairing_mk_mk y x).symm.trans (h _)
  · intro hZ v h
    obtain ⟨x, rfl⟩ := (StateSpace.mk_surjective_and_ker S).1 v
    exact (mk_eq_zero_iff hZ x).2 fun y => (statePairing_mk_mk y x).symm.trans (h _)

/-- A combination in the left kernel has the class zero in `V′(S)`, and one outside it has not. -/
theorem coSpace_mk_eq_zero_iff {S : DecoratedSurface r} (y : Cofilling S →₀ ℂ) :
    (Submodule.Quotient.mk y : UniversalConstruction.coSpace (pairingNumber (S := S))) = 0 ↔
      ∀ x, tqftPairing S y x = 0 :=
  (Submodule.Quotient.mk_eq_zero _).trans
    ⟨fun h x => LinearMap.congr_fun h x, fun h => LinearMap.ext h⟩

/-! ### The functor -/

/-- The object of `S` is `V(S)`, the quotient of the span of the decorated cobordisms to `S`. -/
theorem tqftSpace_iso (S : DecoratedSurface r) :
    Nonempty (tqftSpace S ≅ ModuleCat.of ℂ ((Filling S →₀ ℂ) ⧸ stateKernel S)) :=
  ⟨Iso.refl _⟩

/-- At the levels of the source `V(∅)` is a line. -/
theorem finrank_tqftSpace_empty (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r)
    (Z : ∀ E E' : DecoratedSurface r, DecoratedCobordism E E' → ℂ)
    (hZ : ∀ (E E' : DecoratedSurface r) (_ : IsEmpty E.surface.carrier)
      (_ : IsEmpty E'.surface.carrier) (X : DecoratedCobordism E E'),
      {v | X.IsValue v} = {Z E E' X}) :
    Module.finrank ℂ (tqftSpace (DecoratedSurface.empty r)) = 1 := by
  exact StateSpace.finrank_empty hr h4 Z hZ

/-- A surface with points has a space which is not zero, for odd `r ≥ 3`. -/
theorem nontrivial_tqftSpace_sphereEmpty (hr2 : 2 ≤ r) (hr : Odd r) :
    Nontrivial (tqftSpace (DecoratedSurface.Sanity.sphereEmpty r)) :=
  StateSpace.nontrivial_sphereEmpty hr2 hr

/-- Outside the levels of the source every `V(S)` is zero. -/
theorem subsingleton_tqftSpace (h4 : 4 ∣ r) (S : DecoratedSurface r) :
    Subsingleton (tqftSpace S) :=
  StateSpace.subsingleton_of_four_dvd h4 S

/-- The functor acts by gluing: `V(M) [W] = [M ∘ W]`. -/
theorem tqftFunctor_of {S T E : DecoratedSurface r} [IsEmpty E.surface.carrier]
    {M : DecoratedCobordism S T} {W : DecoratedCobordism E S} {X : DecoratedCobordism E T}
    (hX : W.IsGluing M X) :
    ((tqftFunctor r).1 S T M).hom (StateSpace.of W) = StateSpace.of X :=
  isStateMap_tqftMap M E W X hX

/-- The functor takes a decorated cobordism to its map `V(M)`, a gluing to the composite and an
identity cylinder to the identity. -/
theorem tqftFunctor_map_comp {S T U : DecoratedSurface r} {M : DecoratedCobordism S T}
    {N : DecoratedCobordism T U} {X : DecoratedCobordism S U} (hX : M.IsGluing N X)
    (I : DecoratedCobordism S S)
    (hI : I.IsMappingCylinder (Diffeomorph.refl _ S.surface.carrier _)) :
    (tqftFunctor r).1 S T M = ModuleCat.ofHom (tqftMap M) ∧ tqftMap X = tqftMap N ∘ₗ tqftMap M ∧
      tqftMap I = LinearMap.id :=
  ⟨rfl, congrArg ModuleCat.Hom.hom ((tqftFunctor r).2.map_comp M N X hX),
    congrArg ModuleCat.Hom.hom ((tqftFunctor r).2.map_id S I hI)⟩

/-- Something that fails: the zero maps on the spaces `V(S)` are no functor. -/
theorem not_isCobordismFunctor_zero (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r) :
    ¬ IsCobordismFunctor (C := ModuleCat.{1} ℂ) (tqftSpace (r := r)) (fun {_ _} _ => 0) := by
  intro h
  obtain ⟨I, hI⟩ := DecoratedCobordism.exists_isMappingCylinder_refl (DecoratedSurface.empty r)
  have h0 := congrArg ModuleCat.Hom.hom (h.map_id _ I hI)
  exact StateSpace.of_empty_ne_zero hr h4 0
    (LinearMap.congr_fun h0 (StateSpace.of (DecoratedCobordism.empty (r := r) 0))).symm

/-! ### The lax monoidal structure -/

/-- `⊔` sends `[M] ⊗ [M']` to `[M ⊔ M']`. -/
theorem union_of {S T E E' : DecoratedSurface r} [IsEmpty E.surface.carrier]
    [IsEmpty E'.surface.carrier] {M : DecoratedCobordism E S} {M' : DecoratedCobordism E' T}
    {X : DecoratedCobordism (E.sum E') (S.sum T)} (hX : M.IsDisjointUnion M' X) :
    (SymmetricCob.tqftDisjointUnion r).union S T (StateSpace.of M ⊗ₜ[ℂ] StateSpace.of M') =
      StateSpace.of X :=
  (SymmetricCob.tqftDisjointUnion r).isUnionMap S T E E' M M' X hX

/-- Empty cobordisms: the weights add, and the vector is not zero. -/
theorem union_empty (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r) (n n' : ℤ) :
    (SymmetricCob.tqftDisjointUnion r).union (DecoratedSurface.empty r) (DecoratedSurface.empty r)
        (StateSpace.of (DecoratedCobordism.ofIsEmpty (DecoratedSurface.empty r)
            (DecoratedSurface.empty r) n) ⊗ₜ[ℂ]
          StateSpace.of (DecoratedCobordism.ofIsEmpty (DecoratedSurface.empty r)
            (DecoratedSurface.empty r) n')) =
      StateSpace.of (DecoratedCobordism.ofIsEmpty
        ((DecoratedSurface.empty r).sum (DecoratedSurface.empty r))
        ((DecoratedSurface.empty r).sum (DecoratedSurface.empty r)) (n + n')) ∧
    StateSpace.of (DecoratedCobordism.ofIsEmpty
        ((DecoratedSurface.empty r).sum (DecoratedSurface.empty r))
        ((DecoratedSurface.empty r).sum (DecoratedSurface.empty r)) (n + n')) ≠ 0 :=
  ⟨union_of (DecoratedCobordism.isDisjointUnion_ofIsEmpty _ _ _ _ n n'),
    StateSpace.of_ofIsEmpty_ne_zero hr h4 _ _ _⟩

/-- The maps `⊔` are injective, as the source proves. -/
theorem union_injective
    (Z : ∀ E E' : DecoratedSurface r, DecoratedCobordism E E' → ℂ)
    (hZ : ∀ (E E' : DecoratedSurface r) (_ : IsEmpty E.surface.carrier)
      (_ : IsEmpty E'.surface.carrier) (X : DecoratedCobordism E E'),
      {v | X.IsValue v} = {Z E E' X})
    (S T : DecoratedSurface r) :
    Function.Injective ((SymmetricCob.tqftDisjointUnion r).union S T) := by
  have h := StateSpace.unionMap_injective Z hZ
    (TensorProduct.curry ((SymmetricCob.tqftDisjointUnion r).union S T))
    ((SymmetricCob.tqftDisjointUnion r).isUnionMap S T)
  have e : TensorProduct.lift
      (TensorProduct.curry ((SymmetricCob.tqftDisjointUnion r).union S T)) =
        (SymmetricCob.tqftDisjointUnion r).union S T :=
    TensorProduct.ext' fun _ _ => rfl
  rwa [e] at h

/-- The unit map `ℂ → V(∅)` is `c ↦ c [∅]`, and a bijection at the levels of the source. -/
theorem unit_bijective (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r)
    (Z : ∀ E E' : DecoratedSurface r, DecoratedCobordism E E' → ℂ)
    (hZ : ∀ (E E' : DecoratedSurface r) (_ : IsEmpty E.surface.carrier)
      (_ : IsEmpty E'.surface.carrier) (X : DecoratedCobordism E E'),
      {v | X.IsValue v} = {Z E E' X}) :
    (∀ c : ℂ, (SymmetricCob.tqftDisjointUnion r).unit c =
        c • StateSpace.of (DecoratedCobordism.empty (r := r) 0)) ∧
      Function.Bijective (SymmetricCob.tqftDisjointUnion r).unit := by
  set u := (SymmetricCob.tqftDisjointUnion r).unit
  have hu : ∀ c : ℂ, u c = c • StateSpace.of (DecoratedCobordism.empty (r := r) 0) := fun c => by
    rw [← (SymmetricCob.tqftDisjointUnion r).unit_one, ← map_smul, smul_eq_mul, mul_one]
  refine ⟨hu, fun a b h => ?_, fun v => ?_⟩
  · rw [hu, hu] at h
    exact smul_left_injective ℂ (StateSpace.of_empty_ne_zero hr h4 0) h
  · obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one (StateSpace.finrank_empty hr h4 Z hZ)
      (StateSpace.of_empty_ne_zero hr h4 0) v
    exact ⟨c, (hu c).trans hc⟩

/-- Uniqueness: every lax monoidal structure by disjoint union has these maps. -/
theorem union_unique (L : LaxUnionStructure r) :
    (∀ S T, L.union S T = (SymmetricCob.tqftDisjointUnion r).union S T) ∧
      L.unit = (SymmetricCob.tqftDisjointUnion r).unit :=
  ⟨fun S T => TensorProduct.ext' fun x y => LinearMap.congr_fun₂
      ((L.isUnionMap S T).unique ((SymmetricCob.tqftDisjointUnion r).isUnionMap S T)) x y,
    LinearMap.ext_ring (L.unit_one.trans (SymmetricCob.tqftDisjointUnion r).unit_one.symm)⟩

/-- The source's axioms given back: if `Z` has one value, the associativity and unit laws of every
such structure are equalities in `V`. -/
theorem laws_of_isSingleValued (hZ : IsSingleValued r) (L : LaxUnionStructure r) :
    (∀ (S T U : DecoratedSurface r) (A : DecoratedCobordism ((S.sum T).sum U) (S.sum (T.sum U))),
      A.IsAssociator → ∀ x y z, tqftMap A (L.union (S.sum T) U (L.union S T (x ⊗ₜ y) ⊗ₜ z)) =
        L.union S (T.sum U) (x ⊗ₜ L.union T U (y ⊗ₜ z))) ∧
    ∀ S : DecoratedSurface r,
      (∀ C : DecoratedCobordism ((DecoratedSurface.empty r).sum S) S, C.IsLeftUnitor →
        ∀ x, tqftMap C (L.union (DecoratedSurface.empty r) S (L.unit 1 ⊗ₜ x)) = x) ∧
      ∀ C : DecoratedCobordism (S.sum (DecoratedSurface.empty r)) S, C.IsRightUnitor →
        ∀ x, tqftMap C (L.union S (DecoratedSurface.empty r) (x ⊗ₜ L.unit 1)) = x := by
  have key : ∀ {S : DecoratedSurface r} {v w : StateSpace r S},
      (∀ a, statePairing S a v = statePairing S a w) → v = w := fun {S v w} h =>
    sub_eq_zero.1 ((statePairing_nondegenerate S).2 hZ _ fun a => by rw [map_sub, h a, sub_self])
  refine ⟨fun S T U A hA x y z => key fun a => ?_, fun S => ⟨fun C hC x => key fun a => ?_,
    fun C hC x => key fun a => ?_⟩⟩
  · exact LinearMap.congr_fun (L.associativity S T U A hA a) ((x ⊗ₜ y) ⊗ₜ z)
  · exact (LinearMap.congr_fun (L.left_unitality S C hC a) (1 ⊗ₜ x)).trans
      (congrArg (statePairing S a) (one_smul ℂ x))
  · exact (LinearMap.congr_fun (L.right_unitality S C hC a) (x ⊗ₜ 1)).trans
      (congrArg (statePairing S a) (one_smul ℂ x))

/-- So no such structure has zero maps `⊔`, at the levels of the source. -/
theorem union_ne_zero (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r) (L : LaxUnionStructure r) :
    L.union (DecoratedSurface.empty r) (DecoratedSurface.empty r) ≠ 0 := fun h => by
  obtain ⟨h1, h2⟩ := union_empty hr h4 0 0
  rw [← (union_unique L).1, h] at h1
  exact h2 h1.symm

end CGP.UniversalPairingSanity

end
