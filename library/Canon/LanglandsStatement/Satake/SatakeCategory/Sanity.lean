import Canon.LanglandsStatement.Satake.Category.Sanity
import Canon.LanglandsStatement.Satake.IntersectionCohomology.Sanity
import Canon.LanglandsStatement.Satake.SatakeCategory
import Canon.Lemmas.CategoryTheory.StableSystem.ExtendHom
import Canon.Lemmas.ClassicalLanglands.DModule.OpenImmersion.PushforwardStructure
import Canon.Lemmas.ClassicalLanglands.DModule.OpenImmersion.Surjective
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.ModuleEquivalence
import Canon.Lemmas.LanglandsSatake.Level.Spreading
import Canon.Lemmas.LanglandsStatement.Satake.Abelian
import Canon.Lemmas.LanglandsStatement.Satake.IntersectionCohomologySystemExistence
import Canon.Lemmas.LanglandsStatement.Satake.IntersectionCohomologySystemSimple
import Canon.Lemmas.LanglandsStatement.Satake.RotationPoints
import Canon.Lemmas.LanglandsStatement.TrivialGroupPoint
import Canon.Lemmas.SatakeTheory.Realisations.Independence
import Canon.Lemmas.SatakeTheory.Realisations.SimpleObjects
import Canon.Lemmas.SatakeTheory.SatakeObjects.DiscObjects
import Canon.Lemmas.SatakeTheory.SchubertNotions.EquivariantSupport

/-!
# Tests of the Satake category

Only the members from some level on matter: systems that vanish from some level on are objects, in
particular for the trivial group whatever they are at level one, and membership is invariant under
isomorphisms of systems.  For the trivial group realised by the empty family, whose ambients are
points, the functions on all levels form an object, the unit.  The members of an object are
coherent from some level on, and the category is linear over the field.  The countable powers of
the functions on the same points form a stable system outside it, and for a connected reductive
group an `IC_m` of any level of `t^m` spreads to an object, as the colimit requires, and so does
every object of the piece at a level; the category is then abelian, its irreducible objects are
the `IC_m`, one for each dominant `m`, and rotation of the loop parameter fixes them.  The pieces
are fully faithful in it, and for the trivial group realised by the trivial line its objects live
on the base point.  For `GL₂` a stable system of holonomic modules on a Schubert variety that is
not equivariant is no object.

Nothing chosen matters for a connected reductive group: another Borel subgroup and another maximal
torus give the same objects, and another matrix realisation gives an equivalent category, by an
equivalence that takes each `IC_m` to `IC_m` and is unique with this property.  All objects are
equivariant for the automorphisms of the disc.  That the category is semisimple and closed under
convolution is the theorem `LanglandsStatement.satakeCategory_semisimple_convolution`; the two tests
that use the first half of it, the uniqueness and this equivariance, take it as an instance.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry

namespace LanglandsStatement.Satake.SatakeCategoryTests

attribute [local instance] MatrixRealisation.smooth_latticeAmbient

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X)

/-- A system that vanishes from some level on is an object. -/
theorem mem_of_eventually_isZero
    (A : StableSystemCat k fun n => pushforwardDModule (ρ.ambientInclusion n k)) (m : ℕ)
    (h : ∀ n, m ≤ n → IsZero (StableSystem.obj A n)) : ρ.IsSatakeSystem P A :=
  ⟨m, fun n hn => CategoryTests.isSatakeModule_of_isZero ρ P n (h n hn)⟩

/-- For the trivial group, the members at the levels zero and one do not matter. -/
theorem mem_of_isZero_from_two (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    (A : StableSystemCat k fun n =>
      pushforwardDModule ((TrivialGroup.realisation k).ambientInclusion n k))
    (h : ∀ n, 2 ≤ n → IsZero (StableSystem.obj A n)) :
    (TrivialGroup.realisation k).IsSatakeSystem (TrivialGroup.borelTorus k) A :=
  mem_of_eventually_isZero _ _ A 2 h

/-- Being an object does not depend on the isomorphism class of a system. -/
theorem mem_of_iso
    {A B : StableSystemCat k fun n => pushforwardDModule (ρ.ambientInclusion n k)} (e : A ≅ B)
    (h : ρ.IsSatakeSystem P A) : ρ.IsSatakeSystem P B := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨f, hf⟩ := StableSystem.Hom.mk_surjective e.hom
  obtain ⟨g, hg⟩ := StableSystem.Hom.mk_surjective e.inv
  have h1 : StableSystem.Hom.mk (StableSystem.compFamily f g) = StableSystem.Hom.id k A :=
    (StableSystem.Hom.comp_mk f g).symm.trans
      ((congrArg₂ StableSystem.Hom.comp hf hg).trans e.hom_inv_id)
  have h2 : StableSystem.Hom.mk (StableSystem.compFamily g f) = StableSystem.Hom.id k B :=
    (StableSystem.Hom.comp_mk g f).symm.trans
      ((congrArg₂ StableSystem.Hom.comp hg hf).trans e.inv_hom_id)
  obtain ⟨m1, hm1⟩ := StableSystem.Hom.mk_eq_mk.1 h1
  obtain ⟨m2, hm2⟩ := StableSystem.Hom.mk_eq_mk.1 h2
  exact ⟨max m (max m1 m2), fun n hn => CategoryTests.isSatakeModule_of_iso ρ P n
    ⟨f.1 n, g.1 n, hm1 n (((le_max_left _ _).trans (le_max_right _ _)).trans hn),
      hm2 n (((le_max_right _ _).trans (le_max_right _ _)).trans hn)⟩
    (hm n ((le_max_left _ _).trans hn))⟩

/-- The members of an object are coherent from some level on. -/
theorem eventually_isCoherent (A : ρ.SatakeCategory P) :
    ∃ m, ∀ n, m ≤ n → IsCoherentDModule (StableSystem.obj A.system n) :=
  A.property.imp fun _ hm n hn => (hm n hn).1.1

section TrivialGroup

open TrivialGroup TopologicalSpace

variable (k : Type u) [Field k]

/-- The ambients of the empty realisation are points. -/
theorem isIso_emptyAmbient_hom (n : ℕ) : IsIso ((emptyRealisation k).latticeAmbient n k).hom := by
  let ht : IsTerminal ((emptyRealisation k).latticeAmbient n k) :=
    IsTerminal.ofUniqueHom (fun Y => Pi.lift fun j => j.elim0)
      fun Y m => Pi.hom_ext _ _ fun j => j.elim0
  let e := ht.uniqueUpToIso (Over.mkIdTerminal (X := Spec (CommRingCat.of k)))
  rw [← Over.w e.hom]
  have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
  exact inferInstanceAs (IsIso (e.hom.left ≫ 𝟙 _))

/-- The jets of the trivial group form a point. -/
theorem bijective_algebraMap_jetAlgebra (m : ℕ) :
    Function.Bijective (algebraMap k (JetAlgebra k k m)) := by
  let φ : MvPolynomial (k × Fin m) k →ₐ[k] k :=
    MvPolynomial.aeval fun p : k × Fin m => if p.2.1 = 0 then p.1 else 0
  have hs : ∀ a n, n < m → φ (jetSymbol k k m a n) = if n = 0 then a else 0 := fun a n hn => by
    simp [φ, jetSymbol, hn]
  have hφ : ∀ p ∈ Ideal.span (jetRelations k k m), φ p = 0 := by
    intro p hp
    refine (Ideal.span_le (I := RingHom.ker φ.toRingHom)).2 ?_ hp
    rintro _ ⟨n, hn, (⟨a, b, rfl⟩ | ⟨c, a, rfl⟩ | rfl | ⟨a, b, rfl⟩)⟩
    · simp [hs _ _ hn, ← sub_eq_zero]
      split_ifs <;> ring
    · simp [hs _ _ hn]
    · simp [hs _ _ hn]
    · simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        map_sub, map_sum, map_mul, hs _ _ hn, sub_eq_zero]
      rcases n with _ | n
      · simp [hs _ _ hn]
      · refine (Finset.sum_eq_zero fun q hq => ?_).symm
        have hq' := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
        rw [hs _ _ (by omega), hs _ _ (by omega)]
        split_ifs <;> first | omega | simp
  refine ⟨fun a b h => ?_, ?_⟩
  · have := hφ _ (Ideal.Quotient.eq.1 (show Ideal.Quotient.mk (Ideal.span (jetRelations k k m))
      (MvPolynomial.C a) = Ideal.Quotient.mk _ (MvPolynomial.C b) from h))
    simpa [φ, sub_eq_zero] using this
  · intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction p using MvPolynomial.induction_on with
    | C c => exact ⟨c, rfl⟩
    | add p q hp hq =>
      obtain ⟨⟨a, ha⟩, b, hb⟩ := hp, hq
      exact ⟨a + b, by rw [map_add, map_add, ha, hb]⟩
    | mul_X p i hp =>
      obtain ⟨a, ha⟩ := hp
      obtain ⟨c, n, hn⟩ := i
      refine ⟨a * if n = 0 then c else 0, ?_⟩
      rw [map_mul, map_mul, ha]
      congr 1
      have h1 := Ideal.Quotient.eq.2 (Ideal.subset_span (s := jetRelations k k m)
        ⟨n, hn, Or.inr (Or.inl ⟨c, 1, rfl⟩)⟩)
      have h2 := Ideal.Quotient.eq.2 (Ideal.subset_span (s := jetRelations k k m)
        ⟨n, hn, Or.inr (Or.inr (Or.inl rfl))⟩)
      simp only [smul_eq_mul, mul_one, map_mul, h2] at h1
      simp only [jetSymbol, hn, dif_pos] at h1
      rw [h1]
      by_cases h0 : n = 0
      · simp [h0]; rfl
      · simp [h0]

variable [IsAlgClosed k] [CharZero k]

/-- The functions on the ambients of the empty realisation, a stable system. -/
def structureSystem :
    StableSystemCat k fun n => pushforwardDModule ((emptyRealisation k).ambientInclusion n k) :=
  ⟨fun n => structureModule ((emptyRealisation k).latticeAmbient n k), 0, fun n _ =>
    have := isIso_emptyAmbient_hom k n
    have := isIso_emptyAmbient_hom k (n + 1)
    have : IsIso ((emptyRealisation k).ambientInclusion n k).left :=
      IsIso.of_isIso_fac_right (Over.w ((emptyRealisation k).ambientInclusion n k))
    (nonempty_iso_pushforwardDModule_structureModule _
      (Opens.ext (Set.range_eq_univ.2 ((emptyRealisation k).ambientInclusion n k).left.homeomorph.surjective))).some⟩

/-- The functions on all levels of the empty realisation of the trivial group are an object. -/
theorem structureSystem_mem :
    (emptyRealisation k).IsSatakeSystem (TrivialGroup.borelTorus k) (structureSystem k) := by
  refine ⟨0, fun n _ => ?_⟩
  have := isIso_emptyAmbient_hom k n
  have := subsingleton_emptyAmbient k n
  refine ⟨CategoryTests.isHolonomic_of_isIso _, ⟨{0}, fun V hV => ?_⟩, ?_⟩
  · refine (HolonomicTests.isZeroOn_structureModule_iff _ V).2 ?_
    by_contra hne
    obtain ⟨x, hx⟩ := (Opens.ne_bot_iff_nonempty V).1 hne
    refine Set.disjoint_left.1 hV hx (Set.mem_iUnion₂.2 ⟨0, Finset.mem_singleton_self _, ?_⟩)
    exact IntersectionCohomologyTests.schubertCell_subset _ _ n 0
      ((IntersectionCohomologyTests.trivial_schubertCell k n).ge trivial)
  · have ht : IsTerminal ((emptyRealisation k).latticeAmbient n k) :=
      IsTerminal.ofUniqueHom (fun Y => Pi.lift fun j => j.elim0)
        fun Y m => Pi.hom_ext _ _ fun j => j.elim0
    have e : (emptyRealisation k).ambientAction n =
        (emptyRealisation k).ambientProjection n (JetAlgebra k k (2 * n)) := ht.hom_ext _ _
    rw [e]
    have hb := bijective_algebraMap_jetAlgebra k (2 * n)
    let : Field (JetAlgebra k k (2 * n)) :=
      IsField.toField ((RingEquiv.ofBijective _ hb).toMulEquiv.symm.isField (Field.toIsField k))
    have : IsIso (Spec.map (CommRingCat.ofHom (algebraMap k (JetAlgebra k k (2 * n))))) := by
      have : IsIso (CommRingCat.ofHom (algebraMap k (JetAlgebra k k (2 * n)))) :=
        (ConcreteCategory.isIso_iff_bijective _).2 hb
      infer_instance
    have := (emptyRealisation k).smooth_latticeAmbient n (JetAlgebra k k (2 * n))
    have : Smooth ((Over.map (Spec.map (CommRingCat.ofHom (algebraMap k (JetAlgebra k k
        (2 * n)))))).obj ((emptyRealisation k).latticeAmbient n (JetAlgebra k k (2 * n)))).hom := by
      simp only [Over.map_obj_hom]
      infer_instance
    exact InvariantAlongTests.isInvariantAlong_of_constants _ _
      (CategoryTests.algebraMap_surjective_of_isIso ((emptyRealisation k).latticeAmbient n k))

end TrivialGroup

/-- The category is linear over the field, with the maps of systems as maps. -/
theorem forget_linear : ((ρ.IsSatakeSystem P).ι).Linear k ∧ ((ρ.IsSatakeSystem P).ι).Full :=
  ⟨inferInstance, inferInstance⟩

section TrivialGroup

open TrivialGroup

variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]

/-- The countable powers of the functions on the ambients of the empty realisation, equivariant
on points but not coherent, form a stable system that is no object. -/
theorem exists_system_notMem :
    ∃ A : StableSystemCat k fun n =>
        pushforwardDModule ((emptyRealisation k).ambientInclusion n k),
      ¬ (emptyRealisation k).IsSatakeSystem (TrivialGroup.borelTorus k) A := by
  refine ⟨⟨fun n => ∏ᶜ fun _ : ULift.{u} ℕ =>
    structureModule ((emptyRealisation k).latticeAmbient n k), 0, fun n _ => ?_⟩, ?_⟩
  · have := isIso_emptyAmbient_hom k n
    have := isIso_emptyAmbient_hom k (n + 1)
    have : IsIso ((emptyRealisation k).ambientInclusion n k).left :=
      IsIso.of_isIso_fac_right (Over.w ((emptyRealisation k).ambientInclusion n k))
    have hr : ((emptyRealisation k).ambientInclusion n k).left.opensRange = ⊤ :=
      TopologicalSpace.Opens.ext (Set.range_eq_univ.2
        ((emptyRealisation k).ambientInclusion n k).left.homeomorph.surjective)
    have := isEquivalence_pushforwardDModule _ hr
    exact PreservesProduct.iso (pushforwardDModule ((emptyRealisation k).ambientInclusion n k)) _ ≪≫
      Pi.mapIso fun _ => (nonempty_iso_pushforwardDModule_structureModule _ hr).some
  · rintro ⟨m, hm⟩
    have := isIso_emptyAmbient_hom k m
    exact not_isCoherentDModule_pi_structureModule _ (hm m le_rfl).1.1

end TrivialGroup

/-- The pieces are fully faithful in the category: the maps of two objects are the maps of their
members at any level from which both are stable. -/
theorem bijective_extend_from_level {A B : ρ.SatakeCategory P} {n : ℕ}
    (hA : StableSystem.start A.obj ≤ n) (hB : StableSystem.start B.obj ≤ n) :
    Function.Bijective fun g : StableSystem.obj A.obj n ⟶ StableSystem.obj B.obj n =>
      (ObjectProperty.homMk (StableSystemCat.extendHom hA hB g) : A ⟶ B) := by
  have hbij : ∀ i (M N : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient i k))),
      Function.Bijective ((pushforwardDModule (ρ.ambientInclusion i k)).map (X := M) (Y := N)) :=
    fun i M N => by
      have := ρ.isClosedImmersion_ambientInclusion i k
      exact bijective_map_pushforwardDModule _ M N
  have : ∀ i, (pushforwardDModule (ρ.ambientInclusion i k)).Faithful :=
    fun i => ⟨fun h => (hbij i _ _).1 h⟩
  refine ⟨fun g g' h => StableSystemCat.extendHom_injective (R := k) hA hB
    (congrArg (fun f => f.hom) h), fun f => ?_⟩
  obtain ⟨m, hm⟩ := StableSystemCat.exists_eq_extendHom f.hom
  have key : ∀ i (hi : n ≤ i) (g : StableSystem.obj A.obj i ⟶ StableSystem.obj B.obj i),
      ∃ g₀, StableSystemCat.extendHom (R := k) hA hB g₀ =
        StableSystemCat.extendHom (R := k) (hA.trans hi) (hB.trans hi) g := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact fun g => ⟨g, rfl⟩
    | succ i hi ih =>
      intro g
      obtain ⟨g', hg'⟩ := (hbij i _ _).2 ((StableSystem.iso A.obj i (hA.trans hi)).hom ≫ g ≫
        (StableSystem.iso B.obj i (hB.trans hi)).inv)
      obtain ⟨φ, hφ, hc⟩ := StableSystemCat.exists_germ_extend (R := k) (hA.trans hi)
        (hB.trans hi) g'
      obtain ⟨g₀, hg₀⟩ := ih g'
      have h := hc i le_rfl (hA.trans hi) (hB.trans hi)
      rw [hφ, hg', Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
      refine ⟨g₀, hg₀.trans ?_⟩
      rw [← hφ, ← StableSystemCat.germ_eq_extendHom _ _ hc, (cancel_epi _).1 h]
      exact StableSystemCat.germ_eq_extendHom _ _ fun j hj => hc j (by omega)
  obtain ⟨g, hg⟩ := hm (max m n) (le_max_left _ _) (hA.trans (le_max_right _ _))
    (hB.trans (le_max_right _ _))
  obtain ⟨g₀, hg₀⟩ := key _ (le_max_right _ _) g
  exact ⟨g₀, ObjectProperty.hom_ext _ (hg₀.trans hg.symm)⟩

/-- The objects of the trivial group, realised by the trivial line, live on the base point
although its ambients are larger. -/
theorem trivialGroup_supported_on_base (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    (A : (TrivialGroup.realisation k).SatakeCategory (TrivialGroup.borelTorus k)) :
    ∃ m, ∀ n, m ≤ n → ∀ V : ((TrivialGroup.realisation k).latticeAmbient n k).left.Opens,
      (TrivialGroup.realisation k).loopClosedPoint n 1 ∉ V →
        IsZeroOn (StableSystem.obj A.obj n) V := by
  obtain ⟨m, hm⟩ := A.property
  refine ⟨m, fun n hn V hV => ?_⟩
  obtain ⟨-, ⟨S, hS⟩, -⟩ := hm n hn
  refine hS V (Set.disjoint_iUnion₂_right.2 fun l _ => Disjoint.closure_right ?_ V.isOpen)
  refine Set.disjoint_left.2 fun x hx ⟨g, _, hg⟩ => hV ?_
  rw [show g = 1 from Units.ext (WithConv.ofConv_injective (Subsingleton.elim _ _))] at hg
  exact hg ▸ hx

/-- For a connected reductive group an `IC_m` at any level of `t^m` is the member at that level of
an object, which is `IC_m` at all higher levels. -/
theorem exists_object_through_level [ConnectedSpace (PrimeSpectrum H)]
    (hG : HopfAlgebra.IsReductive k H) {m : X →+ ℤ} (hm : P.IsDominant m) {N : ℕ}
    (hb : ρ.IsBounded N (P.loopPoint m)) :
    ∃ A : ρ.SatakeCategory P, StableSystem.start A.obj ≤ N ∧
      ∀ n, N ≤ n → ρ.IsIntersectionCohomology P n m (StableSystem.obj A.obj n) :=
  ρ.exists_isIntersectionCohomology_stableFrom hG P hm hb

/-- For a connected reductive group every object of the piece at a level is the member at that
level of an object, so the category receives all the pieces. -/
theorem exists_object_of_piece [ConnectedSpace (PrimeSpectrum H)]
    (hG : HopfAlgebra.IsReductive k H) {N : ℕ} (M : ρ.SatakeModule P N) :
    ∃ A : ρ.SatakeCategory P, StableSystem.start A.obj ≤ N ∧
      Nonempty (StableSystem.obj A.obj N ≅ M.obj) := by
  obtain ⟨A, h1, h2, -⟩ := LanglandsSatake.exists_satakeCategory_of_module ρ hG M.property
  exact ⟨A, h2, h1⟩

/-- For a connected reductive group the category is abelian. -/
theorem nonempty_abelian [ConnectedSpace (PrimeSpectrum H)]
    (hG : HopfAlgebra.IsReductive k H) : Nonempty (Abelian (ρ.SatakeCategory P)) := by
  have : Algebra.Smooth k H := hG.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  exact ⟨MatrixRealisation.abelianSatakeCategory ρ P⟩

/-- For a connected reductive group a system is an object exactly when one member from its start
on lies in the piece of its level, so the pieces are compatible along the levels. -/
theorem mem_iff_exists_member [ConnectedSpace (PrimeSpectrum H)]
    (hG : HopfAlgebra.IsReductive k H)
    (A : StableSystemCat k fun n => pushforwardDModule (ρ.ambientInclusion n k)) :
    ρ.IsSatakeSystem P A ↔
      ∃ n, StableSystem.start A ≤ n ∧ ρ.IsSatakeModule P n (StableSystem.obj A n) := by
  refine ⟨fun ⟨m, hm⟩ => ⟨max m (StableSystem.start A), le_max_right _ _, hm _ (le_max_left _ _)⟩,
    fun ⟨n, hn, h⟩ => ⟨n, fun i hi => ?_⟩⟩
  induction i, hi using Nat.le_induction with
  | base => exact h
  | succ i hi ih =>
    exact CategoryTests.isSatakeModule_of_iso ρ P (i + 1) (StableSystem.iso A i (hn.trans hi))
      (LanglandsSatake.isSatakeModule_pushforward ρ hG ih)

section Irreducible

variable [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)

include hG

/-- For a connected reductive group the irreducible objects are the `IC_m` for dominant `m`. -/
theorem simple_iff (A : ρ.SatakeCategory P) :
    Simple A ↔ ∃ m, P.IsDominant m ∧
      ∃ N, ∀ n, N ≤ n → ρ.IsIntersectionCohomology P n m (StableSystem.obj A.obj n) :=
  ⟨fun _ => MatrixRealisation.exists_isIntersectionCohomologySystem_of_simple hG P ρ A,
    fun ⟨_, hm, h⟩ => MatrixRealisation.simple_intersectionCohomologySystem hG P ρ hm h⟩

/-- The objects `IC_l` and `IC_m` are isomorphic only for `l = m`. -/
theorem nonempty_iso_iff {A B : ρ.SatakeCategory P} {l m : X →+ ℤ} (hl : P.IsDominant l)
    (hm : P.IsDominant m)
    (hA : ∃ N, ∀ n, N ≤ n → ρ.IsIntersectionCohomology P n l (StableSystem.obj A.obj n))
    (hB : ∃ N, ∀ n, N ≤ n → ρ.IsIntersectionCohomology P n m (StableSystem.obj B.obj n)) :
    Nonempty (A ≅ B) ↔ l = m :=
  MatrixRealisation.nonempty_iso_intersectionCohomologySystem_iff hG P ρ hl hm hA hB

/-- The members of an irreducible object are invariant under rotation of the loop parameter. -/
theorem isInvariantAlong_rotation (A : ρ.SatakeCategory P) [Simple A] :
    ∃ N, ∀ n, N ≤ n → IsInvariantAlong (ρ.rotationAction n)
      (ρ.ambientProjection n (LaurentPolynomial k)) (StableSystem.obj A.obj n) := by
  obtain ⟨m, hm, N, hN⟩ := (simple_iff ρ P hG A).1 inferInstance
  exact ⟨N, fun n hn => MatrixRealisation.IsIntersectionCohomology.isInvariantAlong_rotationAction
    hG P ρ hm (hN n hn)⟩

end Irreducible

omit [CharZero k] [IsAlgClosed k] in
/-- An automorphism `t ↦ t u(t)` of the disc acts on the point of a loop by substitution in the
loop. -/
theorem discTranslation_loopClosedPoint (n : ℕ) (u : ArcGroup k (LaurentPolynomial k) k)
    {g : LoopGroup k H k} (hg : ρ.IsBounded n g) :
    (SatakeTheory.AutDisc.discTranslation ρ n u).left (ρ.loopClosedPoint n g) =
      ρ.loopClosedPoint n (SatakeTheory.AutDisc.discLoop (SatakeTheory.AutDisc.arcUnit u) g) :=
  SatakeTheory.AutDisc.discTranslation_loopClosedPoint ρ n u hg

section Choices

variable [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)

include hG

/-- For a connected reductive group the objects do not depend on the Borel subgroup and the maximal
torus whose cocharacters number the orbits. -/
theorem isSatakeSystem_iff_of_borelTorus {X' : Type u} [AddCommGroup X'] [Module.Free ℤ X']
    [Module.Finite ℤ X'] (P' : HopfAlgebra.BorelTorus k H X')
    (A : StableSystemCat k fun n => pushforwardDModule (ρ.ambientInclusion n k)) :
    ρ.IsSatakeSystem P A ↔ ρ.IsSatakeSystem P' A := by
  rw [SatakeTheory.isSatakeSystem_eq P P' ρ hG]

/-- For a connected reductive group the category does not depend on the matrix realisation: those of
two realisations are equivalent, by a linear equivalence that takes `IC_m` to `IC_m`. -/
theorem exists_equivalence (σ : MatrixRealisation k H) :
    ∃ (F : ρ.SatakeCategory P ≌ σ.SatakeCategory P) (_ : F.functor.Additive)
      (_ : F.functor.Linear k), ∀ m A, P.IsDominant m → ρ.IsIntersectionCohomologySystem P m A →
        σ.IsIntersectionCohomologySystem P m (F.functor.obj A) :=
  SatakeTheory.exists_equivalence_satakeCategory P hG ρ σ

variable [IsSemisimpleCategory (ρ.SatakeCategory P)]

variable {ρ} in
/-- The category is semisimple by the theorem `satakeCategory_semisimple_convolution`, and then that
equivalence is unique: linear functors that take `IC_m` to `IC_m` are isomorphic. -/
theorem nonempty_iso_of_isIntersectionCohomologySystem {σ : MatrixRealisation k H}
    (F F' : ρ.SatakeCategory P ⥤ σ.SatakeCategory P) [F.Additive] [F.Linear k] [F'.Additive]
    [F'.Linear k]
    (h : ∀ m A, P.IsDominant m → ρ.IsIntersectionCohomologySystem P m A →
      σ.IsIntersectionCohomologySystem P m (F.obj A) ∧
        σ.IsIntersectionCohomologySystem P m (F'.obj A)) : Nonempty (F ≅ F') :=
  SatakeTheory.nonempty_iso_of_isIntersectionCohomologySystem P hG F F' h

/-- All objects are then equivariant for the automorphisms `t ↦ a₁ t + a₂ t² + ⋯` of the disc, whose
jets act on the members. -/
theorem isInvariantAlong_disc (A : ρ.SatakeCategory P) :
    ∃ N, ∀ n, N ≤ n → IsInvariantAlong (SatakeTheory.AutDisc.discAction ρ n)
      (ρ.ambientProjection n (SatakeTheory.AutDisc.DiscJets k (2 * n))) (StableSystem.obj A.obj n) :=
  SatakeTheory.AutDisc.isInvariantAlong_discAction hG P ρ A

end Choices

/-- From some level on the members of an object vanish near all points of an orbit or near none. -/
theorem isZeroOn_iff_of_mem_orbit [Algebra.Smooth k H] (A : ρ.SatakeCategory P) :
    ∃ m, ∀ n, m ≤ n → ∀ l, ∀ x ∈ ρ.schubertPoints P n l, ∀ y ∈ ρ.schubertPoints P n l,
      (∃ V, x ∈ V ∧ IsZeroOn (StableSystem.obj A.system n) V) ↔
        ∃ V, y ∈ V ∧ IsZeroOn (StableSystem.obj A.system n) V :=
  A.property.imp fun _ hm n hn _ _ hx _ hy =>
    SatakeTheory.exists_isZeroOn_iff_of_mem_schubertPoints ρ (hm n hn).1.1.1 (hm n hn).2.2 P hx hy

section GLTwo

open HopfAlgebra.GLTwoBorelTorus GLTwoSchubert

/-- Equivariance cannot be left out: for `GL₂` the delta modules at the point of `diag(t, t⁻¹)`
are holonomic, live on a Schubert variety and form a stable system, which is no object. -/
theorem exists_holonomic_system_notMem (k : Type) [Field k] [CharZero k] [IsAlgClosed k] :
    ∃ A : StableSystemCat k fun n => pushforwardDModule ((standard k).ambientInclusion n k),
      (∀ n, 1 ≤ n → IsHolonomicDModule (StableSystem.obj A n) ∧
        ∀ V : ((standard k).latticeAmbient n k).left.Opens,
          Disjoint (V : Set ((standard k).latticeAmbient n k).left)
            ((standard k).schubertVariety (glTwo k) n cochar) →
              IsZeroOn (StableSystem.obj A n) V) ∧
      ¬ (standard k).IsSatakeSystem (glTwo k) A := by
  obtain ⟨A, hA⟩ := SatakeTheory.exists_holonomicSystem_glTwo k
  refine ⟨A, fun n hn => ⟨(hA n hn).1, (hA n hn).2.1⟩, fun h => ?_⟩
  have := (LanglandsSatake.isReductive_glTwo k).1
  obtain ⟨m, hm⟩ := isZeroOn_iff_of_mem_orbit (standard k) (glTwo k) ⟨A, h⟩
  obtain ⟨-, -, x, hx, y, hy, h0, h1⟩ := hA (m + 1) (by omega)
  exact h0 ((hm (m + 1) m.le_succ _ x hx y hy).2 h1)

/-- So no object of the category has these delta modules as its members. -/
theorem exists_holonomic_system_ne (k : Type) [Field k] [CharZero k] [IsAlgClosed k] :
    ∃ A : StableSystemCat k fun n => pushforwardDModule ((standard k).ambientInclusion n k),
      (∀ n, 1 ≤ n → IsHolonomicDModule (StableSystem.obj A n) ∧
        ∀ V : ((standard k).latticeAmbient n k).left.Opens,
          Disjoint (V : Set ((standard k).latticeAmbient n k).left)
            ((standard k).schubertVariety (glTwo k) n cochar) →
              IsZeroOn (StableSystem.obj A n) V) ∧
      ∀ B : (standard k).SatakeCategory (glTwo k), B.system ≠ A :=
  (exists_holonomic_system_notMem k).imp fun _ h => ⟨h.1, fun B e => h.2 (e ▸ B.property)⟩

end GLTwo

end LanglandsStatement.Satake.SatakeCategoryTests

end
