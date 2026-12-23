import Canon.DerivedGeometry.Representation.CohomologyConditions
import Canon.DerivedGeometry.Representation.DerivedCategory.Sanity
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# Tests for cohomological conditions on representations

The homotopy category of the derived category of representations is the derived category of the
abelian category of comodules.  There a complex presents the objects isomorphic to it, each object
is presented by a complex, and the two halves are those of the t-structure of Mathlib: maps from a
connective object to one whose shift is coconnective vanish, each complex is an extension of the two
kinds, and the heart consists of the representations.

A nonzero representation in cohomological degree `n` is connective for `n ≤ 0` and coconnective for
`0 ≤ n`, and of finite total cohomology if its dimension is finite.  It presents no other
representation and none in another degree.  A complex with cohomology in infinitely many degrees
does not have finite total cohomology, while one without cohomology has, whatever its size.

Nothing is presented through the identity of the complexes, which inverts no quasi-isomorphism.
-/

namespace DerivedGeometry.CohomologyConditionsSanity

universe w u

open CategoryTheory Simplicial Opposite InfinityCat Limits

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]
  {L : SSet.{u + 1}} {p : L ⟶ NFin.{u + 1}} {l : nerve (ComoduleTuple k H) ⟶ L}
  {y : (underlying p : SSet.{u + 1}) _⦋0⦌} {M N : ComoduleComplex k H}

section Presentation

/-- Each complex presents an object, its image. -/
theorem exists_object (h : IsDerivedRepresentationCategory k H p l) (M : ComoduleComplex k H) :
    ∃ y, y.1 = l.app (op ⦋0⦌) (ComoduleTuple.objectVertex M).1 ∧ IsPresentedBy p l y M := by
  obtain ⟨l₀, hl, -⟩ := id h
  have hz := congrArg (fun f => f.app (op ⦋0⦌) (ComoduleTuple.objectVertex M)) hl
  exact ⟨_, hz, h, _, hz, ⟨Iso.refl _⟩⟩

/-- The homotopy category is the derived category of the abelian category of comodules, and a
complex presents the objects that are isomorphic to it there. -/
theorem exists_equivalence [HasDerivedCategory.{w} (Comod.{u, u, u} k H)]
    (h : IsDerivedRepresentationCategory k H p l) :
    ∃ e : ((SSet.truncation 2).obj (underlying p : SSet.{u + 1})).HomotopyCategory ≌
        DerivedCategory (Comod.{u, u, u} k H), ∀ y M, IsPresentedBy p l y M ↔
      Nonempty (e.functor.obj (SSet.hoObj y) ≅ DerivedCategory.Q.obj M.toCochain) := by
  obtain ⟨e, he⟩ := FurtherNotions.DerivedRepresentation.exists_equivalence h
  refine ⟨e, fun y M => ⟨he, fun ⟨i⟩ => ?_⟩⟩
  obtain ⟨z, hz, hM⟩ := exists_object h M
  exact ⟨h, z, hz, ⟨e.functor.preimageIso (i ≪≫ (he hM).some.symm)⟩⟩

/-- Each object is presented by a complex. -/
theorem exists_complex (h : IsDerivedRepresentationCategory k H p l)
    (y : (underlying p : SSet.{u + 1}) _⦋0⦌) : ∃ M, IsPresentedBy p l y M := by
  let := HasDerivedCategory.standard (Comod.{u, u, u} k H)
  obtain ⟨e, he⟩ := exists_equivalence h
  let X := e.functor.obj (SSet.hoObj y)
  exact ⟨.ofCochain (DerivedCategory.Q.objPreimage X), (he _ _).2
    ⟨(DerivedCategory.Q.objObjPreimageIso X).symm ≪≫
      DerivedCategory.Q.mapIso (ComoduleComplex.toCochainIso _)⟩⟩

/-- The complexes that present the same objects as `M` are those isomorphic to it in the derived
category. -/
theorem isPresentedBy_iff [HasDerivedCategory.{w} (Comod.{u, u, u} k H)]
    (hM : IsPresentedBy p l y M) : IsPresentedBy p l y N ↔
      Nonempty (DerivedCategory.Q.obj M.toCochain ≅ DerivedCategory.Q.obj N.toCochain) := by
  obtain ⟨e, he⟩ := exists_equivalence.{w} hM.1
  obtain ⟨i⟩ := (he _ _).1 hM
  exact (he _ _).trans ⟨fun ⟨j⟩ => ⟨i.symm ≪≫ j⟩, fun ⟨j⟩ => ⟨i ≪≫ j⟩⟩

/-- Quasi-isomorphic complexes present the same objects. -/
theorem isPresentedBy_of_quasiIso (f : M.toCochain ⟶ N.toCochain) [QuasiIso f]
    (hM : IsPresentedBy p l y M) : IsPresentedBy p l y N := by
  let := HasDerivedCategory.standard (Comod.{u, u, u} k H)
  exact (isPresentedBy_iff hM).2 ⟨asIso (DerivedCategory.Q.map f)⟩

/-- Complexes that present the same object have the same cohomology. -/
theorem nonempty_homology_iso (hM : IsPresentedBy p l y M) (hN : IsPresentedBy p l y N) (i : ℤ) :
    Nonempty (M.toCochain.homology i ≅ N.toCochain.homology i) := by
  let := HasDerivedCategory.standard (Comod.{u, u, u} k H)
  obtain ⟨e⟩ := (isPresentedBy_iff hM).1 hN
  exact ⟨((DerivedCategory.homologyFunctorFactors _ i).app _).symm ≪≫
    (DerivedCategory.homologyFunctor _ i).mapIso e ≪≫
    (DerivedCategory.homologyFunctorFactors _ i).app _⟩

/-- The identity of the complexes presents no object: it is not the localisation. -/
theorem not_isPresentedBy_id
    (y : (underlying (ComoduleTuple.proj k H) : SSet.{u + 1}) _⦋0⦌) (M : ComoduleComplex k H) :
    ¬ IsPresentedBy (ComoduleTuple.proj k H) (𝟙 (nerve (ComoduleTuple k H))) y M := fun hM =>
  DerivedRepresentationSanity.not_isDerived_id hM.1

end Presentation

section Conditions

/-- Complexes that present the same object have homology in the same degrees. -/
theorem homologyVanishes_iff (hM : IsPresentedBy p l y M) (hN : IsPresentedBy p l y N) (n : ℤ) :
    M.toDGModule.HomologyVanishes n ↔ N.toDGModule.HomologyVanishes n := by
  rw [M.homologyVanishes_iff, N.homologyVanishes_iff]
  exact (nonempty_homology_iso hM hN (-n)).some.isZero_iff

/-- An object is connective if and only if the homology of a complex that presents it vanishes in
negative degrees. -/
theorem mem_connective_iff (hM : IsPresentedBy p l y M) :
    y ∈ connectiveRepresentations p l ↔ ∀ n : ℤ, n < 0 → M.toDGModule.HomologyVanishes n :=
  ⟨fun ⟨_, hN, hv⟩ n hn => (homologyVanishes_iff hN hM n).1 (hv n hn), fun hv => ⟨M, hM, hv⟩⟩

/-- An object is coconnective if and only if the homology of a complex that presents it vanishes in
positive degrees. -/
theorem mem_coconnective_iff (hM : IsPresentedBy p l y M) :
    y ∈ coconnectiveRepresentations p l ↔ ∀ n : ℤ, 0 < n → M.toDGModule.HomologyVanishes n :=
  ⟨fun ⟨_, hN, hv⟩ n hn => (homologyVanishes_iff hN hM n).1 (hv n hn), fun hv => ⟨M, hM, hv⟩⟩

/-- An object has finite total cohomology if and only if a complex that presents it has. -/
theorem mem_finite_iff (hM : IsPresentedBy p l y M) :
    y ∈ finiteCohomologyRepresentations p l ↔ M.HasFiniteTotalCohomology := by
  refine ⟨fun ⟨N, hN, hv⟩ => ?_, fun hv => ⟨M, hM, hv⟩⟩
  obtain ⟨h₁, h₂⟩ := N.hasFiniteTotalCohomology_iff.1 hv
  have e := fun i => (nonempty_homology_iso hN hM i).some
  exact M.hasFiniteTotalCohomology_iff.2
    ⟨h₁.subset fun i hi hz => hi (hz.of_iso (e i).symm), fun i =>
      have := h₂ i
      Module.Finite.equiv ((Comod.forget k H).mapIso (e i)).toLinearEquiv⟩

variable [HasDerivedCategory.{w} (Comod.{u, u, u} k H)]

/-- The connective objects are those of cohomological degree at most zero for the t-structure of
the derived category. -/
theorem mem_connective_iff_isLE (hM : IsPresentedBy p l y M) :
    y ∈ connectiveRepresentations p l ↔ (DerivedCategory.Q.obj M.toCochain).IsLE 0 := by
  rw [mem_connective_iff hM, DerivedCategory.isLE_Q_obj_iff, CochainComplex.isLE_iff]
  simp only [M.homologyVanishes_iff, HomologicalComplex.exactAt_iff_isZero_homology]
  exact ⟨fun hv i hi => neg_neg i ▸ hv (-i) (by omega), fun hv n hn => hv (-n) (by omega)⟩

/-- The coconnective objects are those of cohomological degree at least zero for the t-structure of
the derived category. -/
theorem mem_coconnective_iff_isGE (hM : IsPresentedBy p l y M) :
    y ∈ coconnectiveRepresentations p l ↔ (DerivedCategory.Q.obj M.toCochain).IsGE 0 := by
  rw [mem_coconnective_iff hM, DerivedCategory.isGE_Q_obj_iff, CochainComplex.isGE_iff]
  simp only [M.homologyVanishes_iff, HomologicalComplex.exactAt_iff_isZero_homology]
  exact ⟨fun hv i hi => neg_neg i ▸ hv (-i) (by omega), fun hv n hn => hv (-n) (by omega)⟩

end Conditions

section Truncation

open DerivedCategory

variable {x z : (underlying p : SSet.{u + 1}) _⦋0⦌} {K : CochainComplex (Comod.{u, u, u} k H) ℤ}

/-- The shift of a complex presents coconnective objects if and only if the complex has no
cohomology in degrees below one. -/
theorem shift_mem_coconnective_iff (hz : IsPresentedBy p l z (.ofCochain (K⟦(1 : ℤ)⟧))) :
    z ∈ coconnectiveRepresentations p l ↔ K.IsGE 1 := by
  let := HasDerivedCategory.standard (Comod.{u, u, u} k H)
  have e : Q.obj (ComoduleComplex.ofCochain (K⟦(1 : ℤ)⟧)).toCochain ≅ (Q.obj K)⟦(1 : ℤ)⟧ :=
    Q.mapIso (ComoduleComplex.toCochainIso _).symm ≪≫ (Q.commShiftIso (1 : ℤ)).app K
  rw [mem_coconnective_iff_isGE hz, ← isGE_Q_obj_iff]
  exact Iff.trans ⟨fun _ => TStructure.t.isGE_of_iso e 0, fun _ =>
    TStructure.t.isGE_of_iso e.symm 0⟩ (TStructure.t.isGE_shift_iff _ 1 1 0)

/-- There is no nonzero map from a connective object to one whose shift is coconnective. -/
theorem subsingleton_hom (hx : x ∈ connectiveRepresentations p l)
    (hy : IsPresentedBy p l y (.ofCochain K)) (hz : IsPresentedBy p l z (.ofCochain (K⟦(1 : ℤ)⟧)))
    (hK : z ∈ coconnectiveRepresentations p l) : Subsingleton (SSet.hoObj x ⟶ SSet.hoObj y) := by
  let := HasDerivedCategory.standard (Comod.{u, u, u} k H)
  obtain ⟨e, he⟩ := exists_equivalence hy.1
  obtain ⟨N, hN, -⟩ := id hx
  obtain ⟨i⟩ := (he x N).1 hN
  obtain ⟨j⟩ := (he y _).1 hy
  have := (mem_connective_iff_isLE hN).1 hx
  have := (shift_mem_coconnective_iff hz).1 hK
  have := TStructure.t.isLE_of_iso i.symm 0
  have := TStructure.t.isGE_of_iso (Q.mapIso (ComoduleComplex.toCochainIso _) ≪≫ j.symm) 1
  exact ⟨fun f g => e.functor.map_injective
    ((TStructure.t.zero _ 0 1).trans (TStructure.t.zero _ 0 1).symm)⟩

/-- Each complex is an extension of a complex whose shift presents coconnective objects by one that
presents connective objects. -/
theorem exists_shortExact (p : L ⟶ NFin.{u + 1}) (l : nerve (ComoduleTuple k H) ⟶ L)
    (K : CochainComplex (Comod.{u, u, u} k H) ℤ) :
    ∃ S : ShortComplex (CochainComplex (Comod.{u, u, u} k H) ℤ), S.ShortExact ∧ S.X₂ = K ∧
      (∀ y, IsPresentedBy p l y (.ofCochain S.X₁) → y ∈ connectiveRepresentations p l) ∧
        ∀ y, IsPresentedBy p l y (.ofCochain (S.X₃⟦(1 : ℤ)⟧)) →
          y ∈ coconnectiveRepresentations p l := by
  let := HasDerivedCategory.standard (Comod.{u, u, u} k H)
  refine ⟨K.shortComplexTruncLE 0, K.shortComplexTruncLE_shortExact 0, rfl, fun y hy => ?_,
    fun y hy => ?_⟩
  · rw [mem_connective_iff_isLE hy]
    exact TStructure.t.isLE_of_iso (Q.mapIso (ComoduleComplex.toCochainIso (K.truncLE 0))) 0
  · rw [shift_mem_coconnective_iff hy, ← isGE_Q_obj_iff]
    exact TStructure.t.isGE_of_iso (asIso (Q.map (K.shortComplexTruncLEX₃ToTruncGE 0 1))).symm 1

end Truncation

section Examples

/-- The representation `V` in cohomological degree `n`, as a complex. -/
noncomputable abbrev inDegree (V : Comod.{u, u, u} k H) (n : ℤ) : ComoduleComplex k H :=
  .ofCochain ((HomologicalComplex.single _ (ComplexShape.up ℤ) n).obj V)

/-- The cohomology of `V` in degree `n` is `V` in this degree. -/
noncomputable def homologyIso (V : Comod.{u, u, u} k H) (n : ℤ) :
    (inDegree V n).toCochain.homology n ≅ V :=
  (HomologicalComplex.homologyFunctor _ _ n).mapIso (ComoduleComplex.toCochainIso _).symm ≪≫
    HomologicalComplex.singleObjHomologySelfIso _ _ _

/-- There is no cohomology in another degree. -/
theorem isZero_homology (V : Comod.{u, u, u} k H) {n m : ℤ} (hm : m ≠ n) :
    IsZero ((inDegree V n).toCochain.homology m) :=
  (HomologicalComplex.isZero_single_obj_homology _ _ V m hm).of_iso
    ((HomologicalComplex.homologyFunctor _ _ m).mapIso (ComoduleComplex.toCochainIso _).symm)

variable {V W : Comod.{u, u, u} k H} {n m : ℤ}

theorem homologyVanishes_inDegree_iff (hV : ¬ IsZero V) :
    (inDegree V n).toDGModule.HomologyVanishes m ↔ m ≠ -n := by
  rw [ComoduleComplex.homologyVanishes_iff]
  refine ⟨fun hz hm => hV ?_, fun hm => isZero_homology V (by omega)⟩
  subst hm
  exact (neg_neg n ▸ hz).of_iso (homologyIso V n).symm

/-- A nonzero representation in cohomological degree `n` is connective exactly for `n ≤ 0`. -/
theorem inDegree_connective_iff (hV : ¬ IsZero V) (hy : IsPresentedBy p l y (inDegree V n)) :
    y ∈ connectiveRepresentations p l ↔ n ≤ 0 := by
  simp only [mem_connective_iff hy, homologyVanishes_inDegree_iff hV]
  exact ⟨fun hv => not_lt.1 fun hn => hv (-n) (by omega) rfl, fun hn m hm => by omega⟩

/-- A nonzero representation in cohomological degree `n` is coconnective exactly for `0 ≤ n`. -/
theorem inDegree_coconnective_iff (hV : ¬ IsZero V) (hy : IsPresentedBy p l y (inDegree V n)) :
    y ∈ coconnectiveRepresentations p l ↔ 0 ≤ n := by
  simp only [mem_coconnective_iff hy, homologyVanishes_inDegree_iff hV]
  exact ⟨fun hv => not_lt.1 fun hn => hv (-n) (by omega) rfl, fun hn m hm => by omega⟩

/-- The heart of the t-structure consists of the objects that the representations present. -/
theorem mem_heart_iff (h : IsDerivedRepresentationCategory k H p l) :
    y ∈ connectiveRepresentations p l ∩ coconnectiveRepresentations p l ↔
      ∃ V, IsPresentedBy p l y (inDegree V 0) := by
  let := HasDerivedCategory.standard (Comod.{u, u, u} k H)
  refine ⟨fun ⟨hc, hd⟩ => ?_, fun ⟨V, hV⟩ => ?_⟩
  · obtain ⟨M, hM⟩ := exists_complex h y
    have := (mem_connective_iff_isLE hM).1 hc
    have := (mem_coconnective_iff_isGE hM).1 hd
    obtain ⟨V, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE
      (DerivedCategory.Q.obj M.toCochain) 0
    let i : _ ≅ DerivedCategory.Q.obj ((CochainComplex.singleFunctor _ 0).obj V) :=
      e ≪≫ (DerivedCategory.singleFunctorIsoCompQ _ 0).app V
    exact ⟨V, (isPresentedBy_iff hM).2 ⟨i ≪≫
      DerivedCategory.Q.mapIso (ComoduleComplex.toCochainIso _)⟩⟩
  · have hv : ∀ n : ℤ, n ≠ 0 → (inDegree V 0).toDGModule.HomologyVanishes n := fun n hn =>
      (ComoduleComplex.homologyVanishes_iff _ _).2 (isZero_homology V (by omega))
    exact ⟨⟨_, hV, fun n hn => hv n hn.ne⟩, _, hV, fun n hn => hv n hn.ne'⟩

/-- A nonzero representation in one degree presents no other representation, and none in another
degree. -/
theorem isPresentedBy_inDegree_iff (hV : ¬ IsZero V) (hy : IsPresentedBy p l y (inDegree V n)) :
    IsPresentedBy p l y (inDegree W m) ↔ n = m ∧ Nonempty (V ≅ W) := by
  refine ⟨fun hW => ?_, ?_⟩
  · obtain ⟨e⟩ := nonempty_homology_iso hy hW n
    obtain rfl : n = m := by
      by_contra hn
      exact hV ((isZero_homology W hn).of_iso ((homologyIso V n).symm ≪≫ e))
    exact ⟨rfl, ⟨(homologyIso V n).symm ≪≫ e ≪≫ homologyIso W n⟩⟩
  · rintro ⟨rfl, ⟨e⟩⟩
    exact isPresentedBy_of_quasiIso ((ComoduleComplex.toCochainIso _).inv ≫
      (HomologicalComplex.single _ _ n).map e.hom ≫ (ComoduleComplex.toCochainIso _).hom) hy

/-- A representation in one degree is of finite total cohomology exactly when its dimension is
finite. -/
theorem inDegree_finite_iff (hy : IsPresentedBy p l y (inDegree V n)) :
    y ∈ finiteCohomologyRepresentations p l ↔ Module.Finite k V := by
  rw [mem_finite_iff hy, ComoduleComplex.hasFiniteTotalCohomology_iff]
  have e := ((Comod.forget k H).mapIso (homologyIso V n)).toLinearEquiv
  refine ⟨fun ⟨_, hf⟩ => have := hf n; Module.Finite.equiv e, fun hV =>
    ⟨(Set.finite_singleton n).subset fun m hm => by_contra fun hn => hm (isZero_homology V hn),
      fun m => ?_⟩⟩
  by_cases hm : m = n
  · subst hm
    have : Module.Finite k ((Comod.forget k H).obj V) := hV
    exact Module.Finite.equiv e.symm
  · have := ModuleCat.subsingleton_of_isZero ((Comod.forget k H).map_isZero (isZero_homology V hm))
    exact Module.Finite.of_finite

/-- A complex with cohomology in infinitely many degrees is not of finite total cohomology, whatever
the dimensions. -/
theorem not_finite_of_infinite {K : CochainComplex (Comod.{u, u, u} k H) ℤ}
    (hK : {n | ¬ K.ExactAt n}.Infinite) (hy : IsPresentedBy p l y (.ofCochain K)) :
    y ∉ finiteCohomologyRepresentations p l := by
  rw [mem_finite_iff hy, ComoduleComplex.hasFiniteTotalCohomology_iff]
  refine fun ⟨hf, _⟩ => hK (hf.subset fun n hn hz => hn ?_)
  exact (K.exactAt_iff_isZero_homology n).2 (hz.of_iso
    ((HomologicalComplex.homologyFunctor _ _ n).mapIso (ComoduleComplex.toCochainIso K)))

/-- Zero objects satisfy all three conditions, whatever the dimension of a complex that presents
them. -/
theorem mem_of_isZero (hM : IsPresentedBy p l y M) (hy : IsZero (SSet.hoObj y)) :
    y ∈ connectiveRepresentations p l ∩ coconnectiveRepresentations p l ∩
      finiteCohomologyRepresentations p l := by
  have hv := (FurtherNotions.DerivedRepresentation.isZero_iff hM.1 hM).1 hy
  have hz : ∀ i, IsZero (M.toCochain.homology i) := fun i =>
    neg_neg i ▸ (M.homologyVanishes_iff (-i)).1 (hv (-i))
  refine ⟨⟨⟨M, hM, fun n _ => hv n⟩, ⟨M, hM, fun n _ => hv n⟩⟩, M, hM,
    M.hasFiniteTotalCohomology_iff.2 ⟨Set.finite_empty.subset fun i hi => hi (hz i), fun i => ?_⟩⟩
  have := ModuleCat.subsingleton_of_isZero ((Comod.forget k H).map_isZero (hz i))
  exact Module.Finite.of_finite

open MonoidalCategory

theorem not_isZero_unit : ¬ IsZero (𝟙_ (Comod.{u, u, u} k H)) := fun hz =>
  not_subsingleton k (ModuleCat.subsingleton_of_isZero ((Comod.forget k H).map_isZero hz))

/-- The trivial representation satisfies all three conditions. -/
theorem unit_mem (hy : IsPresentedBy p l y (inDegree (𝟙_ _) 0)) :
    y ∈ connectiveRepresentations p l ∩ coconnectiveRepresentations p l ∩
      finiteCohomologyRepresentations p l :=
  ⟨⟨(inDegree_connective_iff not_isZero_unit hy).2 le_rfl,
    (inDegree_coconnective_iff not_isZero_unit hy).2 le_rfl⟩,
    (inDegree_finite_iff hy).2 (inferInstanceAs (Module.Finite k k))⟩

/-- There is a derived category of representations, with objects that are not connective, not
coconnective and not of finite total cohomology. -/
theorem exists_nonexamples (k : Type u) [Field k] (H : Type u) [CommRing H] [Bialgebra k H] :
    ∃ (L : SSet.{u + 1}) (p : L ⟶ NFin.{u + 1}) (l : nerve (ComoduleTuple k H) ⟶ L),
      IsDerivedRepresentationCategory k H p l ∧ (∃ y, y ∉ connectiveRepresentations p l) ∧
        (∃ y, y ∉ coconnectiveRepresentations p l) ∧
          ∃ y, y ∉ finiteCohomologyRepresentations p l := by
  obtain ⟨L, p, l, -, h⟩ := DerivedRepresentationSanity.exists_isDerived k H
  let K : CochainComplex (Comod.{u, u, u} k H) ℤ := { X := fun _ => 𝟙_ _, d := fun _ _ => 0 }
  have hK : {n | ¬ K.ExactAt n} = Set.univ := Set.eq_univ_of_forall fun n hn =>
    not_isZero_unit ((ShortComplex.LeftHomologyData.ofZeros (K.sc n) rfl rfl).exact_iff.1 hn)
  obtain ⟨x, -, hx⟩ := exists_object h (inDegree (𝟙_ _) 1)
  obtain ⟨y, -, hy⟩ := exists_object h (inDegree (𝟙_ _) (-1))
  obtain ⟨z, -, hz⟩ := exists_object h (.ofCochain K)
  exact ⟨L, p, l, h,
    ⟨x, fun hm => absurd ((inDegree_connective_iff not_isZero_unit hx).1 hm) (by omega)⟩,
    ⟨y, fun hm => absurd ((inDegree_coconnective_iff not_isZero_unit hy).1 hm) (by omega)⟩,
    z, not_finite_of_infinite (hK ▸ Set.infinite_univ) hz⟩

end Examples

end DerivedGeometry.CohomologyConditionsSanity
