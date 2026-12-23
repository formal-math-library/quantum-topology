import Canon.DerivedGeometry.DG.AtiyahClass.Sanity
import Canon.DerivedGeometry.DG.Coherent
import Canon.DerivedGeometry.DG.SingularSupport
import Canon.DerivedGeometry.DG.SingularityRing.Sanity
import Canon.Lemmas.DerivedGeometry.DGExamples.OddResidueCoherent
import Canon.Lemmas.DerivedGeometry.DGModule.MappingHomotopy
import Canon.Lemmas.DerivedGeometry.SingularSupport.ActionLinear
import Canon.Lemmas.DerivedGeometry.SingularSupport.CoherentObjects
import Canon.Lemmas.DerivedGeometry.SingularSupport.ZeroSection
import Canon.Lemmas.FurtherNotions.SingularSupport.ConicClosed

/-!
# Tests of the action on graded maps and of singular support

* Composition with the identity acts as the identity, and a module without generators has empty
  singular support; that of every other coherent free module is the zero section.
* Over `ℚ[ε]` with `|ε| = 1` the class of `∂/∂ε` acts on the residue field by a shift of
  generators, which is not nilpotent, so the singular support leaves the zero section: it is the
  whole line of singularities.
* A class of degree two acts by composition with the Atiyah class on either side, and composition
  with maps of degree zero is functorial and linear; composition before and after a map differ.
* It is the zero set of the functions that kill the identity.
* Over a derived zero locus a coherent module is perfect exactly when its singular support lies in
  the zero section.
* For a coherent module it is the support of the graded endomorphisms, and it contains the supports
  of the graded maps from and to all modules.
* It is conic and closed, and all semifree resolutions of one module have the same one.
* A free module on any number of generators, coherent or not, has the singular support of the free
  module on one of them.
-/

namespace DerivedGeometry.DG.SingularSupportSanity

universe u

open CategoryTheory DirectSum DerivedGeometry.DGModule CommDGAlgCat TrivSqZeroExt

open DGExamples (closedOddDual)

open AtiyahClassSanity OddResidueField

/-- Every power of the class of the derivation `∂/∂ε` acts on the identity of the residue field by
a class that takes a generator to `e_0`. -/
theorem exists_pow_smul (q : ℕ) :
    ∃ (n : ℤ) (h : homCycles residueField.toDGModule residueField.toDGModule n),
      (SymmetricAlgebra.ι (CommDGAlgCat.zeroHomology closedOddDual) (DegreeTwoClass closedOddDual)
          (homClass derivationCycle))
          ^ q • DirectSum.of (fun m => homHomology residueField.toDGModule
            residueField.toDGModule m)
            0 (homId residueField.toDGModule) = DirectSum.of _ n (homClass h) ∧
      value (h.1 (gen q)) 0 = 1 := by
  induction q with
  | zero =>
    refine ⟨0, _, by rw [pow_zero, one_smul]; rfl, ?_⟩
    exact (congrArg (fun c : closedOddDual.obj.carrier => (dual c).fst)
        Finsupp.single_eq_same).trans fst_one
  | succ q ih =>
    obtain ⟨n, h, he, hv⟩ := ih
    obtain ⟨f, hf, hfi⟩ := AtiyahClassSanity.contractAtiyah_gen residueField derivationCycle
    have hn : (-2 : ℤ) + n = n - 2 := by omega
    refine ⟨n - 2, ⟨h.1.comp f.1, comp_mem_homCycles hn h.2 f.2⟩, ?_, ?_⟩
    · rw [pow_succ', mul_smul, he, ι_smul_of, hf, homComp_homClass]
    · let y : ℕ →₀ closedOddDual.obj.carrier := f.1 (gen (q + 1))
      have hy : y = Finsupp.single q 1 := Finsupp.ext fun j => by
        refine (hfi (q + 1) j).trans ?_
        change derivationCycle.1 (universalDerivation closedOddDual
          ((Finsupp.single q oddVariable) j)) =
            (Finsupp.single q (1 : closedOddDual.obj.carrier)) j
        by_cases e : q = j
        · subst e
          rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
          exact derivationCycle_universalDerivation _ rfl
        · rw [Finsupp.single_eq_of_ne (Ne.symm e), Finsupp.single_eq_of_ne (Ne.symm e), map_zero]
          exact map_zero derivationCycle.1
      exact (congrArg (fun z => value (h.1 z) 0) hy).trans hv

/-- The singular support of the residue field of `ℚ[ε]` is not inside the zero section. -/
theorem not_singularSupport_residueField_subset :
    ¬ singularSupport residueField ⊆ zeroSectionLocus closedOddDual := by
  rw [singularSupport_eq_support isCoherent_residueField]
  intro hsub
  obtain ⟨q, hq⟩ := Module.support_subset_zeroLocus_iff.1 hsub _
    (Set.mem_range_self (homClass derivationCycle))
    (DirectSum.of (fun m => homHomology residueField.toDGModule residueField.toDGModule m) 0
      (homId residueField.toDGModule))
  obtain ⟨n, h, he, hv⟩ := exists_pow_smul q
  rw [he] at hq
  exact homClass_ne_zero h q (ne_of_eq_of_ne hv one_ne_zero) (DirectSum.of_injective n (hq.trans
      (map_zero _).symm))

/-- The class of the derivation `∂/∂ε` acts on the endomorphisms of the residue field of `ℚ[ε]` by
an operator which is not nilpotent. -/
theorem singularityAction_residueField_not_isNilpotent :
    ¬ IsNilpotent (singularityAction residueField residueField
      (SymmetricAlgebra.ι (CommDGAlgCat.zeroHomology closedOddDual) (DegreeTwoClass closedOddDual)
        (homClass derivationCycle))) := by
  rintro ⟨q, hq⟩
  rw [← map_pow] at hq
  obtain ⟨n, h, he, hv⟩ := exists_pow_smul q
  refine homClass_ne_zero h q (ne_of_eq_of_ne hv one_ne_zero) (DirectSum.of_injective n
      (he.symm.trans ?_))
  exact (LinearMap.congr_fun hq _).trans (map_zero _).symm

/-- Some classes of degree two act non-trivially on graded maps. -/
theorem exists_smul_ne_zero : ∃ (R : CommDGAlgCat.{0} ℚ) (_ : Fact (IsSemifree R))
    (F : SemifreeModule R.obj)
    (ξ : DegreeTwoClass R) (x : TotalHom F F),
    SymmetricAlgebra.ι (CommDGAlgCat.zeroHomology R) (DegreeTwoClass R) ξ • x ≠ 0 := by
  refine ⟨closedOddDual, inferInstance, residueField, homClass derivationCycle,
    DirectSum.of _ 0 (homId _), fun hz => ?_⟩
  obtain ⟨n, h, he, hv⟩ := exists_pow_smul 1
  rw [pow_one, hz] at he
  exact homClass_ne_zero h 1 (ne_of_eq_of_ne hv one_ne_zero) (DirectSum.of_injective n
      (he.symm.trans (map_zero _).symm))

/-- The singular support of some coherent module is not inside the zero section. -/
theorem exists_singularSupport_not_subset : ∃ (R : CommDGAlgCat.{0} ℚ) (_ : Fact (IsSemifree R))
    (F : SemifreeModule R.obj),
    F.toDGModule.IsCoherent ∧ ¬ singularSupport F ⊆ zeroSectionLocus R :=
  ⟨closedOddDual, inferInstance, residueField, isCoherent_residueField,
    not_singularSupport_residueField_subset⟩

/-- Composition on either side is not always zero. -/
theorem exists_postcomp_precomp_ne_zero : ∃ (R : CommDGAlgCat.{0} ℚ) (F : SemifreeModule R.obj)
    (g : homHomology F.toDGModule F.toDGModule 0) (x : TotalHom F F),
    TotalHom.postcomp g x ≠ 0 ∧ TotalHom.precomp g x ≠ 0 := by
  refine ⟨closedOddDual, residueField, homId _, DirectSum.of _ 0 (homId _), ?_⟩
  obtain ⟨n, h, he, hv⟩ := exists_pow_smul 0
  rw [pow_zero, one_smul] at he
  have hx : DirectSum.of (fun m => homHomology residueField.toDGModule residueField.toDGModule m)
      0 (homId residueField.toDGModule) ≠ 0 := fun hz =>
    homClass_ne_zero h 0 (ne_of_eq_of_ne hv one_ne_zero) (DirectSum.of_injective n ((he.symm.trans
        hz).trans (map_zero _).symm))
  constructor <;> intro hz <;> refine hx ?_
  · exact ((DirectSum.toAddMonoid_of _ _ _).trans rfl).symm.trans hz
  · exact ((DirectSum.toAddMonoid_of _ _ _).trans rfl).symm.trans hz

/-- The plane over `ℚ`. -/
noncomputable def plane : SemifreeModule (groundAlgebra.{0} ℚ).obj :=
  SemifreeModule.free _ fun _ : Bool => 0

/-- The basis of the plane. -/
noncomputable def planeGen (i : Bool) : plane.toDGModule.carrier :=
  (plane.gen i).val

/-- The values of an elementary matrix. -/
noncomputable def elementaryValue (i j l : Bool) : plane.toDGModule.carrier :=
  if l = i then planeGen j else 0

theorem elementaryValue_mem (i j l : Bool) :
    elementaryValue i j l ∈ plane.toDGModule.deg (plane.degree l) := by
  unfold elementaryValue
  split_ifs
  exacts [plane.gen_mem j, zero_mem _]

theorem d_elementaryValue (i j l : Bool) : plane.toDGModule.d (elementaryValue i j l) =
    plane.extend plane.toDGModule (elementaryValue i j) (plane.differential l) := by
  refine Eq.trans ?_ (map_zero (plane.extend plane.toDGModule (elementaryValue i j))).symm
  unfold elementaryValue
  split_ifs
  exacts [plane.d_gen j, map_zero _]

/-- The elementary matrices, as endomorphisms of the plane. -/
noncomputable def elementary (i j : Bool) : plane.toDGModule ⟶ plane.toDGModule :=
  plane.lift (elementaryValue i j) (elementaryValue_mem i j) (d_elementaryValue i j)

theorem elementary_planeGen (i j l : Bool) :
    (elementary i j).toLinearMap (planeGen l) = if l = i then planeGen j else 0 :=
  plane.lift_gen _ _ _ l

/-- A class of endomorphisms of the plane is zero only if the endomorphism is. -/
theorem apply_planeGen_eq_zero {f : homCycles plane.toDGModule plane.toDGModule 0}
    (hf : homClass f = 0) (i : Bool) : f.1 (planeGen i) = 0 := by
  obtain ⟨h, hh, e⟩ := (homClass_eq_zero_iff f).1 hf
  have hd : plane.toDGModule.d (planeGen i) = 0 := plane.d_gen i
  have h0 : h (planeGen i) = 0 := Finsupp.ext fun j =>
    eq_zero_of_mem_groundDeg ℚ one_ne_zero (hh.1 (plane.gen_mem i) j)
  rw [← e, homD_apply, h0, map_zero, hd, map_zero, smul_zero, sub_zero]

/-- Composition after a map and before it differ: for the endomorphism `g` of the plane with
`g e₀ = e₁` and `g e₁ = 0` and the projection `p` to `e₀`, `g p` is not zero and `p g` is. -/
theorem exists_postcomp_ne_zero_and_precomp_eq_zero :
    ∃ (g : homHomology plane.toDGModule plane.toDGModule 0) (p : TotalHom plane plane),
      TotalHom.postcomp g p ≠ 0 ∧ TotalHom.precomp g p = 0 := by
  refine ⟨homClass (homCycleOfHom (elementary false true)),
    DirectSum.of _ 0 (homClass (homCycleOfHom (elementary false false))), fun h => ?_, ?_⟩
  · rw [TotalHom.postcomp_of] at h
    have h1 : (elementary false true).toLinearMap
        ((elementary false false).toLinearMap (planeGen false)) = 0 :=
      apply_planeGen_eq_zero (DirectSum.of_injective 0 (h.trans (map_zero _).symm)) false
    rw [elementary_planeGen, if_pos rfl, elementary_planeGen, if_pos rfl] at h1
    exact one_ne_zero (α := ℚ) (Finsupp.single_eq_same.symm.trans
      (congrArg (fun x : Bool →₀ ℚ => x true) h1))
  · rw [TotalHom.precomp_of]
    have h0 : elementary false true ≫ elementary false false = 0 :=
      plane.hom_ext fun l => by
        refine (congrArg (elementary false false).toLinearMap
          (elementary_planeGen false true l)).trans ?_
        split_ifs
        · exact (elementary_planeGen false false true).trans (if_neg (by decide))
        · exact map_zero _
    refine (congrArg (DirectSum.of _ 0) ?_).trans (map_zero _)
    refine (congrArg homClass (Subtype.ext (AddMonoidHom.ext fun x => ?_))).trans
      (QuotientAddGroup.mk_zero _)
    exact congrArg (fun f : plane.toDGModule ⟶ plane.toDGModule => f.toLinearMap x) h0

/-- Over a derived zero locus in affine space a coherent module is perfect exactly when its singular
support lies in the zero section. -/
theorem isPerfect_iff_zeroLocus {k : Type u} [Field k] [Algebra ℚ k] {n m : ℕ}
    (f : Fin m → MvPolynomial (Fin n) k) {F : SemifreeModule (Koszul.algebra f).obj}
    (hF : F.toDGModule.IsCoherent) :
    F.toDGModule.IsPerfect ↔ singularSupport F ⊆ zeroSectionLocus (Koszul.algebra f) := by
  have : Algebra.FiniteType k (Koszul.algebra f).zeroHomology :=
    Algebra.FiniteType.of_surjective (Presentation.classMap (Koszul.coordinate f))
      (Koszul.classMap_surjective f)
  rw [singularSupport_eq_mapSupport hF]
  exact isPerfect_iff_mapSupport_subset (isSemifree_koszul f) (isPerfectOfTorAmplitude_koszul f) hF

section General

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}

/-- The singular support lies in the support of the graded endomorphisms. -/
theorem singularSupport_subset_support [Fact (IsSemifree R)] {F : SemifreeModule R.obj} :
    singularSupport F ⊆ Module.support (SingularityRing R) (TotalHom F F) :=
  mapSupport_subset_support

/-- A module with no generators has empty singular support. -/
theorem singularSupport_eq_empty [Fact (IsSemifree R)]
    (F : SemifreeModule R.obj) [IsEmpty F.basis] :
    singularSupport F = ∅ := by
  have : Subsingleton F.toDGModule.carrier :=
    inferInstanceAs (Subsingleton (F.basis →₀ R.obj.carrier))
  have : ∀ n, Subsingleton (homHomology F.toDGModule F.toDGModule n) := fun n =>
    ⟨fun a b => by
      induction a using QuotientAddGroup.induction_on with
      | H a => induction b using QuotientAddGroup.induction_on with
        | H b => exact congrArg _ (Subtype.ext (AddMonoidHom.ext fun x => Subsingleton.elim _ _))⟩
  have : Subsingleton (TotalHom F F) := ⟨fun a b => DFinsupp.ext fun n => Subsingleton.elim _ _⟩
  exact Set.subset_empty_iff.1 (singularSupport_subset_support.trans Module.support_eq_empty.subset)

/-- The singular support of a free module with zero differential lies in the zero section. -/
theorem singularSupport_free_subset [Fact (IsSemifree R)] {ι : Type u} (degree : ι → ℤ) :
    singularSupport (SemifreeModule.free R.obj degree) ⊆ zeroSectionLocus R := by
  refine singularSupport_subset_support.trans (Module.support_subset_zeroLocus_iff.2 ?_)
  rintro _ ⟨ξ, rfl⟩ m
  refine ⟨1, ?_⟩
  rw [pow_one]
  induction m using DirectSum.induction_on with
  | zero => exact smul_zero _
  | add x y hx hy => rw [smul_add, hx, hy, add_zero]
  | of n y =>
    rw [ι_smul_of, contractAtiyah, AddMonoidHom.comp_apply, AddMonoidHom.flip_apply,
      AtiyahClassSanity.atiyahClass_free, map_zero, map_zero, map_zero]

variable {F G H : SemifreeModule R.obj}

/-- A scalar of the singularity ring acts as itself, and a class of degree two by composition
with its contraction of the Atiyah class, which lowers the degree by two. -/
theorem singularityAction_values [Fact (IsSemifree R)]
    (a : CommDGAlgCat.zeroHomology R) (ξ : DegreeTwoClass R) (n : ℤ)
    (y : homHomology F.toDGModule G.toDGModule n) :
    (∀ x, singularityAction F G (algebraMap _ _ a) x = a • x) ∧
      singularityAction F G (SymmetricAlgebra.ι _ _ ξ) (DirectSum.of _ n y) =
        DirectSum.of _ (n - 2)
          (homComp (show -2 + n = n - 2 by omega) y (contractAtiyah F ξ)) :=
  ⟨fun x => by rw [AlgHom.commutes]; rfl, ι_smul_of F G ξ n y⟩

/-- Every prime of `H₀` gives a point of the zero section. -/
theorem comap_mem_zeroSectionLocus [Fact (IsSemifree R)]
    (p : PrimeSpectrum (CommDGAlgCat.zeroHomology R)) :
    PrimeSpectrum.comap (SymmetricAlgebra.lift
        (0 : DegreeTwoClass R →ₗ[CommDGAlgCat.zeroHomology R] CommDGAlgCat.zeroHomology R)
      ).toRingHom p ∈ zeroSectionLocus R := by
  rw [zeroSectionLocus, PrimeSpectrum.mem_zeroLocus]
  rintro _ ⟨ξ, rfl⟩
  change SymmetricAlgebra.lift _ (SymmetricAlgebra.ι _ _ ξ) ∈ p.asIdeal
  rw [SymmetricAlgebra.lift_ι_apply, LinearMap.zero_apply]
  exact zero_mem _

theorem postcomp_of (g : homHomology G.toDGModule H.toDGModule 0) (n : ℤ)
    (y : homHomology F.toDGModule G.toDGModule n) :
    TotalHom.postcomp g (DirectSum.of _ n y) = DirectSum.of _ n (homComp (add_zero n) g y) :=
  DirectSum.toAddMonoid_of _ n y

theorem precomp_of (f : homHomology F.toDGModule G.toDGModule 0) (n : ℤ)
    (y : homHomology G.toDGModule H.toDGModule n) :
    TotalHom.precomp f (DirectSum.of _ n y) = DirectSum.of _ n (homComp (zero_add n) y f) :=
  DirectSum.toAddMonoid_of _ n y

/-- Composition with the identity on either side changes nothing. -/
theorem postcomp_id_and_precomp_id (x : TotalHom F G) :
    TotalHom.postcomp (homId G.toDGModule) x = x ∧
      TotalHom.precomp (homId F.toDGModule) x = x := by
  induction x using DirectSum.induction_on with
  | zero => exact ⟨map_zero _, map_zero _⟩
  | add x y hx hy => exact ⟨by rw [map_add, hx.1, hy.1], by rw [map_add, hx.2, hy.2]⟩
  | of n y =>
    induction y using QuotientAddGroup.induction_on with
    | H y => exact ⟨(postcomp_of _ n _).trans rfl, (precomp_of _ n _).trans rfl⟩

/-- The Atiyah class of the target gives the same action: a class of degree two acts by composition
on either side. -/
theorem ι_smul_of_target [Fact (IsSemifree R)] (ξ : DegreeTwoClass R) (n : ℤ)
    (y : homHomology F.toDGModule G.toDGModule n) :
    SymmetricAlgebra.ι R.zeroHomology (DegreeTwoClass R) ξ •
        DirectSum.of (homHomology F.toDGModule G.toDGModule) n y =
      DirectSum.of _ (n - 2) (homComp (show n + -2 = n - 2 by omega) (contractAtiyah G ξ) y) :=
  (ι_smul_of F G ξ n y).trans (congrArg _ (contractAtiyah_natural _ _ ξ y).symm)

/-- Composition after a composite is composition after one map and then after the other. -/
theorem postcomp_homComp {K : SemifreeModule R.obj} (h : homHomology H.toDGModule K.toDGModule 0)
    (g : homHomology G.toDGModule H.toDGModule 0) (x : TotalHom F G) :
    TotalHom.postcomp (homComp (add_zero 0) h g) x =
      TotalHom.postcomp h (TotalHom.postcomp g x) := by
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | of n y =>
    rw [postcomp_of, postcomp_of, postcomp_of]
    exact congrArg _ (homComp_assoc (add_zero n) (add_zero 0) (add_zero n) (add_zero n) h g y).symm

/-- Composition before a composite is composition before one map and then before the other. -/
theorem precomp_homComp {E : SemifreeModule R.obj} (g : homHomology F.toDGModule G.toDGModule 0)
    (f : homHomology E.toDGModule F.toDGModule 0) (x : TotalHom G H) :
    TotalHom.precomp (homComp (add_zero 0) g f) x =
      TotalHom.precomp f (TotalHom.precomp g x) := by
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | of n y =>
    rw [precomp_of, precomp_of, precomp_of]
    exact congrArg _ (homComp_assoc (add_zero 0) (zero_add n) (zero_add n) (zero_add n) y g f)

/-- Composition with a map of degree zero on either side is linear over the functions on the
singularities. -/
theorem postcomp_smul_and_precomp_smul [Fact (IsSemifree R)]
    {E K : SemifreeModule R.obj} (s : SingularityRing R)
    (g : homHomology G.toDGModule K.toDGModule 0) (f : homHomology E.toDGModule F.toDGModule 0)
    (x : TotalHom F G) : TotalHom.postcomp g (s • x) = s • TotalHom.postcomp g x ∧
      TotalHom.precomp f (s • x) = s • TotalHom.precomp f x :=
  ⟨TotalHom.postcomp_smul g s x, TotalHom.precomp_smul f s x⟩

/-- The zero section is the image of the spectrum of `H₀(R)`. -/
theorem zeroSectionLocus_eq_range [Fact (IsSemifree R)] :
    zeroSectionLocus R = Set.range (PrimeSpectrum.comap
      (SymmetricAlgebra.algebraMapInv : SingularityRing R →ₐ[_] _).toRingHom) := by
  refine Set.Subset.antisymm (fun p hp => ?_) ?_
  · let q : PrimeSpectrum (CommDGAlgCat.zeroHomology R) :=
      PrimeSpectrum.comap (algebraMap _ (SingularityRing R)) p
    have key : ∀ x : SingularityRing R,
        x - algebraMap _ (SingularityRing R) (SymmetricAlgebra.algebraMapInv x) ∈ p.asIdeal := by
      intro x
      induction x using SymmetricAlgebra.induction with
      | algebraMap a => simp
      | ι ξ => simpa [SymmetricAlgebra.algebraMapInv_ι] using hp ⟨ξ, rfl⟩
      | mul a b ha hb =>
        have := add_mem (p.asIdeal.mul_mem_right b ha) (p.asIdeal.mul_mem_left
          (algebraMap _ (SingularityRing R) (SymmetricAlgebra.algebraMapInv a)) hb)
        simpa [map_mul, sub_mul, mul_sub] using this
      | add a b ha hb => simpa [map_add, add_sub_add_comm] using add_mem ha hb
    refine ⟨q, PrimeSpectrum.ext (Ideal.ext fun x => ?_)⟩
    change algebraMap _ (SingularityRing R) (SymmetricAlgebra.algebraMapInv x) ∈ p.asIdeal ↔ _
    exact ⟨fun h => by simpa using add_mem (key x) h, fun h => by simpa using sub_mem h (key x)⟩
  · rintro _ ⟨q, rfl⟩ _ ⟨ξ, rfl⟩
    change SymmetricAlgebra.algebraMapInv (SymmetricAlgebra.ι _ _ ξ) ∈ q.asIdeal
    simp [SymmetricAlgebra.algebraMapInv_ι]

/-- Over `H₀` only zero kills the identity of a non-zero free module with zero differential. -/
theorem eq_zero_of_smul_homId_free {ι : Type u} [Nonempty ι] (degree : ι → ℤ)
    {a : CommDGAlgCat.zeroHomology R}
    (ha : a • homId (SemifreeModule.free R.obj degree).toDGModule = 0) : a = 0 := by
  let F := SemifreeModule.free R.obj degree
  let i : ι := Classical.arbitrary ι
  obtain ⟨a, rfl⟩ := toZeroHomology_surjective a
  obtain ⟨g, hg, hga⟩ := (homClass_eq_zero_iff (scalarCycle F.toDGModule a)).1 ha
  let D : (ι →₀ R.obj.carrier) →+ (ι →₀ R.obj.carrier) := SemifreeModule.extendD R.obj fun _ => 0
  have hD (x : ι →₀ R.obj.carrier) (j : ι) : D x j = R.obj.d (x j) := by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x x' hx hx' => simp [hx, hx']
    | single l c =>
      classical
      rw [SemifreeModule.extendD_single, smul_zero, add_zero, Finsupp.single_apply,
        Finsupp.single_apply, apply_ite R.obj.d, map_zero]
  let G : (ι →₀ R.obj.carrier) →+ (ι →₀ R.obj.carrier) := g
  let x : ι →₀ R.obj.carrier := Finsupp.single i 1
  have hx : D x = 0 := by
    rw [SemifreeModule.extendD_single, smul_zero, add_zero, DGAlgCat.d_unit, Finsupp.single_zero]
  have hG : D (G x) - ((0 + 1 : ℤ).negOnePow : ℤ) • G (D x) = a.1 • x := DFunLike.congr_fun hga x
  rw [hx, map_zero, smul_zero, sub_zero] at hG
  refine Ideal.Quotient.eq_zero_iff_mem.2 ⟨G x i, ?_, ?_⟩
  · have h : G x i ∈ R.obj.deg (degree i + (0 + 1) - degree i) :=
      hg.1 (SemifreeModule.single_mem F (SetLike.one_mem_graded _) (zero_add _)) i
    rwa [add_sub_cancel_left] at h
  · rw [← hD, hG]
    exact (congrArg (a.1 * ·) Finsupp.single_eq_same).trans (mul_one _)

/-- The singularity ring acts on the maps out of a free module with zero differential through its
restriction to the zero section. -/
theorem smul_totalHom_free [Fact (IsSemifree R)]
    {ι : Type u} (degree : ι → ℤ) {G : SemifreeModule R.obj}
    (s : SingularityRing R) (x : TotalHom (SemifreeModule.free R.obj degree) G) :
    s • x = (SymmetricAlgebra.algebraMapInv s : CommDGAlgCat.zeroHomology R) • x := by
  induction s using SymmetricAlgebra.induction generalizing x with
  | algebraMap a =>
    rw [SymmetricAlgebra.algebraMap_leftInverse]
    exact (singularityAction_values a 0 0 0).1 x
  | ι ξ =>
    rw [SymmetricAlgebra.algebraMapInv_ι, zero_smul]
    induction x using DirectSum.induction_on with
    | zero => exact smul_zero _
    | add x y hx hy => rw [smul_add, hx, hy, add_zero]
    | of n y =>
      rw [ι_smul_of, contractAtiyah, AddMonoidHom.comp_apply, AddMonoidHom.flip_apply,
        AtiyahClassSanity.atiyahClass_free, map_zero, map_zero, map_zero]
  | mul a b ha hb => rw [mul_smul, hb, ha, map_mul, mul_smul]
  | add a b ha hb => rw [add_smul, ha, hb, map_add, add_smul]

/-- The singular support of a non-zero coherent free module with zero differential is the zero
section. -/
theorem singularSupport_free [Fact (IsSemifree R)] {ι : Type u} [Nonempty ι] (degree : ι → ℤ)
    (hF : (SemifreeModule.free R.obj degree).toDGModule.IsCoherent) :
    singularSupport (SemifreeModule.free R.obj degree) = zeroSectionLocus R := by
  refine (singularSupport_free_subset degree).antisymm fun p hp => ?_
  rw [zeroSectionLocus_eq_range] at hp
  obtain ⟨q, rfl⟩ := hp
  rw [singularSupport_eq_support hF]
  refine Module.mem_support_iff'.2 ⟨DirectSum.of _ 0 (homId _), fun s hs h => hs ?_⟩
  rw [smul_totalHom_free, ← DirectSum.of_smul] at h
  have h0 :=
    eq_zero_of_smul_homId_free degree (DirectSum.of_injective 0 (h.trans (map_zero _).symm))
  exact Ideal.mem_comap.2 ((congrArg (· ∈ q.asIdeal) h0).mpr (zero_mem _))

/-- Composition before a graded map of any degree is linear over the singularity ring. -/
theorem exists_linear_precomp [Fact (IsSemifree R)]
    {n : ℤ} (y : homHomology F.toDGModule G.toDGModule n) :
    ∃ Ψ : TotalHom G H →ₗ[SingularityRing R] TotalHom F H,
      ∀ (m l : ℤ) (h : n + m = l) (z : homHomology G.toDGModule H.toDGModule m),
        Ψ (DirectSum.of _ m z) = DirectSum.of _ l (homComp h z y) := by
  let Ψ : TotalHom G H →+ TotalHom F H :=
    DirectSum.toAddMonoid fun m => (DirectSum.of _ (n + m)).comp ((homComp rfl).flip y)
  have hof : ∀ (m l : ℤ) (h : n + m = l) (z : homHomology G.toDGModule H.toDGModule m),
      Ψ (DirectSum.of _ m z) = DirectSum.of _ l (homComp h z y) := by
    rintro m _ rfl z
    exact DirectSum.toAddMonoid_of _ m z
  refine ⟨{ Ψ with map_smul' := fun s x => ?_ }, hof⟩
  change Ψ (s • x) = s • Ψ x
  induction s using SymmetricAlgebra.induction generalizing x with
  | algebraMap r =>
    obtain ⟨a, rfl⟩ := toZeroHomology_surjective r
    induction x using DirectSum.induction_on with
    | zero => simp
    | add x x' hx hx' => simp only [smul_add, map_add, hx, hx']
    | of m z =>
      have h (F' G' : SemifreeModule R.obj) (l : ℤ)
          (x : homHomology F'.toDGModule G'.toDGModule l) :
          algebraMap _ (SingularityRing R) (CommDGAlgCat.toZeroHomology R a) •
              DirectSum.of (fun m => homHomology F'.toDGModule G'.toDGModule m) l x =
            DirectSum.of _ l (homComp (zero_add l) x (homClass (scalarCycle F'.toDGModule a))) := by
        change singularityAction F' G' _ _ = _
        rw [AlgHom.commutes, Module.algebraMap_end_apply, ← DirectSum.of_smul, smul_homHomology,
          scalarCycle_comm]
      rw [h, hof m (n + m) rfl, hof m (n + m) rfl, h,
        ← homComp_assoc (hab := add_zero n) (h := rfl), ← scalarCycle_comm a y,
        homComp_assoc (hbc := rfl) (h' := zero_add (n + m))]
  | ι ξ =>
    induction x using DirectSum.induction_on with
    | zero => simp
    | add x x' hx hx' => simp only [smul_add, map_add, hx, hx']
    | of m z =>
      rw [ι_smul_of, hof (m - 2) (n + m - 2) (by ring), hof m (n + m) rfl, ι_smul_of,
        ← homComp_assoc (hab := show n + -2 = n - 2 by ring)
          (h := show n - 2 + m = n + m - 2 by ring),
        contractAtiyah_natural (show n + -2 = n - 2 by ring) (show -2 + n = n - 2 by ring) ξ y,
        homComp_assoc (hbc := rfl) (h' := show -2 + (n + m) = n + m - 2 by ring)]
  | mul a b ha hb => rw [mul_smul, mul_smul, ha, hb]
  | add a b ha hb => rw [add_smul, add_smul, map_add, ha, hb]

/-- The singular support of a coherent module contains the support of the graded maps from and to
every other module. -/
theorem support_subset_singularSupport [Fact (IsSemifree R)] (hF : F.toDGModule.IsCoherent)
    (P : SemifreeModule R.obj) :
    Module.support (SingularityRing R) (TotalHom P F) ⊆ singularSupport F ∧
      Module.support (SingularityRing R) (TotalHom F P) ⊆ singularSupport F := by
  rw [singularSupport_eq_mapSupport hF]
  refine ⟨fun p hp => by_contra fun h => ?_, fun p hp => by_contra fun h => ?_⟩ <;>
    obtain ⟨s, hs, h0⟩ := (notMem_mapSupport_iff hF).1 h <;>
    obtain ⟨x, hx⟩ := Module.mem_support_iff'.1 hp
  exacts [hx s hs (smul_eq_zero_of_smul_id_eq_zero' h0 x),
    hx s hs (smul_eq_zero_of_smul_id_eq_zero h0 x)]

/-- The singular support of a coherent module is the support of its graded endomorphisms. -/
theorem singularSupport_eq_support_endomorphisms [Fact (IsSemifree R)]
    (hF : F.toDGModule.IsCoherent) :
    singularSupport F = Module.support (SingularityRing R) (TotalHom F F) :=
  singularSupport_eq_support hF

/-- The functions on the singularities map to the graded endomorphisms of a coherent module by their
action on the identity, and its singular support is the zero set of the kernel of this map. -/
theorem singularSupport_eq_zeroLocus [Fact (IsSemifree R)] (hF : F.toDGModule.IsCoherent) :
    singularSupport F = PrimeSpectrum.zeroLocus {s : SingularityRing R |
      s • (DirectSum.of _ 0 (homId F.toDGModule) : TotalHom F F) = 0} := by
  rw [singularSupport_eq_mapSupport hF]
  refine mapSupport_subset_zeroLocus.antisymm fun p hp => by_contra fun h => ?_
  obtain ⟨s, hs, h0⟩ := (notMem_mapSupport_iff hF).1 h
  exact hs (hp h0)

/-- The singular support of a coherent module is a closed set that the scaling of the classes of
degree two preserves. -/
theorem singularSupport_conic [Fact (IsSemifree R)] (hF : F.toDGModule.IsCoherent) :
    IsConicClosed (singularSupport F) :=
  singularSupport_eq_mapSupport hF ▸ FurtherNotions.isConicClosed_mapSupport F hF

/-- The singular support of a free module with zero differential on any set of generators, coherent
or not, is the zero section, if the free module on one of them is coherent. -/
theorem singularSupport_free_of_isCoherent [Fact (IsSemifree R)] {ι : Type u} (degree : ι → ℤ)
    {i : ι}
    (hL : (SemifreeModule.free R.obj fun _ : PUnit.{u + 1} => degree i).toDGModule.IsCoherent) :
    singularSupport (SemifreeModule.free R.obj degree) = zeroSectionLocus R := by
  classical
  refine (singularSupport_free_subset degree).antisymm
    ((singularSupport_free _ hL).symm.subset.trans ?_)
  let L := SemifreeModule.free R.obj fun _ : PUnit.{u + 1} => degree i
  let F := SemifreeModule.free R.obj degree
  let v (j : ι) : L.toDGModule.carrier := if j = i then (L.gen PUnit.unit).val else 0
  let a : L.toDGModule ⟶ F.toDGModule := L.lift (fun _ => (F.gen i).val) (fun _ => F.gen_mem i)
    fun _ => (F.d_gen i).trans (map_zero (L.extend F.toDGModule _)).symm
  let b : F.toDGModule ⟶ L.toDGModule := F.lift v
    (fun j => by
      change (if j = i then (L.gen PUnit.unit).val else 0) ∈ _
      split_ifs with h
      exacts [h ▸ L.gen_mem PUnit.unit, zero_mem _])
    fun j => by
      refine Eq.trans ?_ (map_zero (F.extend L.toDGModule v)).symm
      change L.toDGModule.d (if j = i then (L.gen PUnit.unit).val else 0) = 0
      split_ifs
      exacts [L.d_gen PUnit.unit, map_zero _]
  have h : a ≫ b = 𝟙 L.toDGModule := L.hom_ext fun _ =>
    (congrArg b.toLinearMap (L.lift_gen _ _ _ PUnit.unit)).trans
      ((F.lift_gen _ _ _ i).trans (if_pos rfl))
  exact mapSupport_subset_of_retract (add_zero 0) (homClass (homCycleOfHom a))
    (homClass (homCycleOfHom b)) (congrArg homClass (Subtype.ext (AddMonoidHom.ext fun x =>
      congrArg (fun f : L.toDGModule ⟶ L.toDGModule => f.toLinearMap x) h)))

/-- Two semifree resolutions of one module have the same singular support. -/
theorem singularSupport_eq_of_isSemifreeResolution [Fact (IsSemifree R)] {M : DGModule R.obj}
    (hF : IsSemifreeResolution F M) (hG : IsSemifreeResolution G M) :
    singularSupport F = singularSupport G := by
  obtain ⟨f, g, hfg, hgf⟩ := SemifreeModule.exists_homComp_eq_homId hF hG
  exact mapSupport_eq_of_equiv f g hfg hgf

end General

/-- The singular support of the residue field of `ℚ[ε]` is the whole line of singularities. -/
theorem singularSupport_residueField : singularSupport residueField = Set.univ := by
  rw [singularSupport_eq_support isCoherent_residueField]
  refine Set.eq_univ_iff_forall.2 fun p => Module.mem_support_iff'.2
    ⟨DirectSum.of (fun m => homHomology residueField.toDGModule residueField.toDGModule m) 0
      (homId residueField.toDGModule), fun s hs h => hs ?_⟩
  obtain ⟨-, e, he⟩ := SingularityRingSanity.exists_singularityRing_equiv_polynomial
  let ξ : SingularityRing closedOddDual := SymmetricAlgebra.ι _ _ (homClass derivationCycle)
  have hpow (i : ℕ) : ∀ l : ℤ, l = -2 * i →
      ∃ y : homHomology residueField.toDGModule residueField.toDGModule l,
        ξ ^ i • DirectSum.of (fun m =>
          homHomology residueField.toDGModule residueField.toDGModule m)
          0 (homId residueField.toDGModule) = DirectSum.of _ l y := by
    induction i with
    | zero =>
      intro l hl
      obtain rfl : l = 0 := by simpa using hl
      exact ⟨_, by rw [pow_zero, one_smul]⟩
    | succ i ih =>
      intro l hl
      obtain ⟨y, hy⟩ := ih _ rfl
      obtain rfl : -2 * (i : ℤ) - 2 = l := by push_cast at hl; omega
      exact ⟨_, by rw [pow_succ', mul_smul, hy, ι_smul_of]⟩
  choose y hy using fun i => hpow i _ rfl
  have hsum : s = ∑ i ∈ Finset.range ((e s).natDegree + 1),
      algebraMap _ (SingularityRing closedOddDual) ((e s).coeff i) * ξ ^ i := by
    have h1 : e.symm.toAlgHom = Polynomial.aeval ξ := Polynomial.algHom_ext
      ((e.symm_apply_eq.2 he.symm).trans (Polynomial.aeval_X ξ).symm)
    refine (e.symm_apply_apply s).symm.trans ((DFunLike.congr_fun h1 (e s)).trans ?_)
    rw [Polynomial.aeval_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => Algebra.smul_def _ _
  suffices h0 : e s = 0 by rw [(map_eq_zero_iff e e.injective).1 h0]; exact zero_mem _
  refine Polynomial.ext fun n => ?_
  by_contra hn
  rw [Polynomial.coeff_zero] at hn
  have hn' : n ∈ Finset.range ((e s).natDegree + 1) :=
    Finset.mem_range_succ_iff.2 (Polynomial.le_natDegree_of_ne_zero hn)
  have hterm (i : ℕ) : (algebraMap _ (SingularityRing closedOddDual) ((e s).coeff i) * ξ ^ i) •
      DirectSum.of (fun m => homHomology residueField.toDGModule residueField.toDGModule m) 0
        (homId residueField.toDGModule) = DirectSum.of _ (-2 * (i : ℤ)) ((e s).coeff i • y i) := by
    rw [mul_smul, hy, DirectSum.of_smul]
    exact (singularityAction_values ((e s).coeff i) 0 0 0).1 _
  have h0 : (e s).coeff n • y n = 0 := by
    rw [hsum, Finset.sum_smul, Finset.sum_congr rfl fun i _ => hterm i] at h
    have h1 := DFunLike.congr_fun h (-2 * (n : ℤ))
    rw [DFinsupp.finsetSum_apply, Finset.sum_eq_single_of_mem n hn' fun i _ hi =>
      DirectSum.of_eq_of_ne _ _ _ (by omega), DirectSum.of_eq_same] at h1
    exact h1
  obtain ⟨r, hr⟩ : ∃ r : ℚ, algebraMap ℚ _ r = (e s).coeff n := by
    obtain ⟨a, ha⟩ := toZeroHomology_surjective ((e s).coeff n)
    refine ⟨(dual a.1).fst, Eq.trans ?_ ha⟩
    refine Eq.trans ?_ (congrArg (CommDGAlgCat.toZeroHomology closedOddDual) (show
      algebraMap ℚ (zeroCycles closedOddDual) (dual a.1).fst = a from Subtype.ext
        (TrivSqZeroExt.ext (fst_inl ..) ((snd_inl ..).trans
          (DGExamples.mem_oddGrading_zero.1 a.2.1).symm))))
    exact ((CommDGAlgCat.toZeroHomology closedOddDual).commutes _).symm
  have hr0 : r ≠ 0 := fun h => hn (by rw [← hr, h, map_zero])
  have hyn : y n = 0 := by
    rw [← one_smul (CommDGAlgCat.zeroHomology closedOddDual) (y n), ← map_one (algebraMap ℚ _),
      ← inv_mul_cancel₀ hr0, map_mul, hr, mul_smul, h0, smul_zero]
  obtain ⟨m, g, hg, hv⟩ := exists_pow_smul n
  refine homClass_ne_zero g n (ne_of_eq_of_ne hv one_ne_zero) (DirectSum.of_injective m
    (hg.symm.trans (((hy n).trans ?_).trans (map_zero _).symm)))
  rw [hyn, map_zero]

end DerivedGeometry.DG.SingularSupportSanity
