import Canon.DerivedGeometry.DG.GroundAlgebra
import Canon.DerivedGeometry.DG.PrescribedSupport
import Canon.DerivedGeometry.DG.SingularSupport.Sanity
import Canon.DerivedGeometry.DG.SingularityRing.Sanity
import Canon.Lemmas.DerivedGeometry.DGExamples.GroundValue
import Canon.Lemmas.DerivedGeometry.DGExamples.OddQuasiSmooth
import Canon.Lemmas.DerivedGeometry.DGExamples.OddResidueCoherent
import Canon.Lemmas.DerivedGeometry.DGExamples.PartialSums
import Canon.Lemmas.DerivedGeometry.DGModule.HomologyNerve
import Canon.Lemmas.DerivedGeometry.GroundModules
import Canon.Lemmas.DerivedGeometry.IndCoherent.RepresentedSheaf
import Canon.Lemmas.DerivedGeometry.SingularSupport.CoherentObjects
import Canon.Lemmas.DerivedGeometry.SingularSupport.ConeSupport
import Canon.Lemmas.DerivedGeometry.SingularSupport.HomogeneousLocus
import Canon.Lemmas.DerivedGeometry.SingularSupport.PairTensorSupport
import Canon.Lemmas.DerivedGeometry.SingularSupport.PerfectSupport
import Canon.Lemmas.DerivedGeometry.SingularSupport.PrescribedSupport.KilledClasses
import Canon.Lemmas.InfinityCat.CoherentNerveYoneda
import Canon.Lemmas.FurtherNotions.SingularSupport.ConicClosed
import Mathlib.RingTheory.Int.Basic

/-!
# Checks of conic closed sets and of sheaves with prescribed singular support

* The classes of degree two have weight one; the empty set and the zero section are conic closed,
  so are the whole spectrum and quadric cones.  The conic closed sets are those that homogeneous
  functions cut out, finitely many over a noetherian ring, and a closed set is conic exactly when it
  is stable under scaling; a section on which some class of degree two is one is closed but not
  conic.  On the line of singularities of `ℚ[ε]` the conic closed sets are the empty set, the origin
  and the line.
* The operator of a function of weight zero is multiplication by it, that of a class of degree two
  the contraction of the Atiyah class.
* The coherent modules have a Yoneda embedding in the ind-coherent ones, and the sheaves supported
  in a set do not depend on it.  Each coherent module represents an ind-coherent sheaf, whose
  singular support is the support of the graded endomorphisms of the module.
* Every ind-coherent sheaf is supported in its singular support, and retracts and filtered colimits
  of sheaves supported in a set are supported there, as are shifts and cones of coherent ones.  A
  sheaf is supported in `N` exactly when the maps to it from coherent sheaves factor through
  coherent sheaves supported in `N`.
* Over quasi-smooth algebras the coherent sheaves supported in the zero section are the perfect
  ones, and over any algebra filtered colimits of perfect modules are supported there.  Over `ℚ[ε]`
  with `|ε| = 1` the structure sheaf is supported there and not in the empty set, the residue field
  not in the zero section.  A torsion sheaf on the line is supported over the origin, though no
  power of the coordinate kills all maps to it.
-/

namespace DerivedGeometry.PrescribedSupportSanity

universe u

open CategoryTheory Opposite Simplicial InfinityCat SSet DerivedGeometry.DGModule DerivedGeometry.DG

variable {k : Type u} [CommRing k]

section Conic

variable {R : CommDGAlgCat.{u} k} [Fact (IsSemifree R)]

/-- One has weight zero. -/
theorem one_mem_degreePart : (1 : SingularityRing R) ∈ degreePart R 0 := by
  rw [degreePart, pow_zero]
  exact Submodule.one_le.1 le_rfl

/-- A class of degree two has weight one. -/
theorem ι_mem_degreePart (ξ : DegreeTwoClass R) :
    SymmetricAlgebra.ι (CommDGAlgCat.zeroHomology R) (DegreeTwoClass R) ξ ∈ degreePart R 1 := by
  rw [degreePart, pow_one]
  exact LinearMap.mem_range_self _ ξ

/-- Weights add under multiplication. -/
theorem mul_mem_degreePart {p q : ℕ} {f g : SingularityRing R} (hf : f ∈ degreePart R p)
    (hg : g ∈ degreePart R q) : f * g ∈ degreePart R (p + q) := by
  rw [degreePart, pow_add]
  exact Submodule.mul_mem_mul hf hg

/-- Powers multiply weights. -/
theorem pow_mem_degreePart {p : ℕ} {f : SingularityRing R} (hf : f ∈ degreePart R p) (e : ℕ) :
    f ^ e ∈ degreePart R (p * e) := by
  rw [degreePart, pow_mul]
  exact Submodule.pow_mem_pow _ hf e

/-- In positive weight the section with zero classes vanishes. -/
theorem lift_zero_eq_zero {p : ℕ} (hp : p ≠ 0) {f : SingularityRing R}
    (hf : f ∈ degreePart R p) :
    SymmetricAlgebra.lift (0 : DegreeTwoClass R →ₗ[CommDGAlgCat.zeroHomology R]
      CommDGAlgCat.zeroHomology R) f = 0 := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
  rw [degreePart, pow_succ'] at hf
  induction hf using Submodule.mul_induction_on' with
  | mem_mul_mem a ha b _ =>
    obtain ⟨ξ, rfl⟩ := ha
    rw [map_mul, SymmetricAlgebra.lift_ι_apply, LinearMap.zero_apply, zero_mul]
  | add x _ y _ hx hy => rw [map_add, hx, hy, add_zero]

/-- A conic closed set is closed. -/
theorem isClosed_of_isConicClosed {N : Set (PrimeSpectrum (SingularityRing R))}
    (h : IsConicClosed N) : IsClosed N :=
  h.1

/-- The empty set is conic closed. -/
theorem isConicClosed_empty : IsConicClosed (∅ : Set (PrimeSpectrum (SingularityRing R))) := by
  refine ⟨isClosed_empty, fun f _ => ?_⟩
  rw [← mul_one f]
  exact Ideal.mul_mem_left _ f (Ideal.subset_span
    ⟨by rw [PrimeSpectrum.vanishingIdeal_empty]; exact Submodule.mem_top, 0, one_mem_degreePart⟩)

/-- A function differs from its restriction to the zero section by a combination of classes of
degree two. -/
theorem sub_lift_zero_mem (f : SingularityRing R) :
    f - algebraMap (CommDGAlgCat.zeroHomology R) (SingularityRing R) (SymmetricAlgebra.lift
      (0 : DegreeTwoClass R →ₗ[CommDGAlgCat.zeroHomology R] CommDGAlgCat.zeroHomology R) f) ∈
        Ideal.span (Set.range
          (SymmetricAlgebra.ι (CommDGAlgCat.zeroHomology R) (DegreeTwoClass R))) := by
  induction f using SymmetricAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes]; simp
  | ι ξ =>
    rw [SymmetricAlgebra.lift_ι_apply, LinearMap.zero_apply, map_zero, sub_zero]
    exact Ideal.subset_span ⟨ξ, rfl⟩
  | mul a b ha hb =>
    have e (a b c d : SingularityRing R) : a * b - c * d = (a - c) * b + c * (b - d) := by ring
    rw [map_mul, map_mul, e]
    exact add_mem (Ideal.mul_mem_right _ _ ha) (Ideal.mul_mem_left _ _ hb)
  | add a b ha hb =>
    rw [map_add, map_add, add_sub_add_comm]
    exact add_mem ha hb

/-- The zero section is conic closed. -/
theorem isConicClosed_zeroSectionLocus : IsConicClosed (zeroSectionLocus R) := by
  refine ⟨PrimeSpectrum.isClosed_zeroLocus _, fun f hf => ?_⟩
  have hι : ∀ x ∈ Set.range (SymmetricAlgebra.ι (CommDGAlgCat.zeroHomology R) (DegreeTwoClass R)),
      x ∈ PrimeSpectrum.vanishingIdeal (zeroSectionLocus R) := fun x hx =>
    (PrimeSpectrum.mem_vanishingIdeal _ _).2 fun q hq => hq hx
  have hs := sub_lift_zero_mem f
  rw [← sub_add_cancel f (algebraMap (CommDGAlgCat.zeroHomology R) (SingularityRing R)
    (SymmetricAlgebra.lift (0 : DegreeTwoClass R →ₗ[CommDGAlgCat.zeroHomology R]
      CommDGAlgCat.zeroHomology R) f))]
  refine add_mem (Ideal.span_le.2 ?_ hs) (Ideal.subset_span ⟨?_, 0, ?_⟩)
  · rintro _ ⟨ξ, rfl⟩
    exact Ideal.subset_span ⟨hι _ ⟨ξ, rfl⟩, 1, ι_mem_degreePart ξ⟩
  · have h := sub_mem hf (Ideal.span_le.2 hι hs)
    rwa [sub_sub_cancel] at h
  · rw [degreePart, pow_zero, Submodule.one_eq_range]
    exact LinearMap.mem_range_self _ _

/-- The whole spectrum is conic closed. -/
theorem isConicClosed_univ :
    IsConicClosed (Set.univ : Set (PrimeSpectrum (SingularityRing R))) := by
  rw [← PrimeSpectrum.zeroLocus_empty]
  exact isConicClosed_zeroLocus R fun f hf => absurd hf (Set.notMem_empty f)

/-- The quadric cone on which the product of two classes of degree two vanishes is conic closed. -/
theorem isConicClosed_quadricCone (ξ η : DegreeTwoClass R) :
    IsConicClosed (PrimeSpectrum.zeroLocus
      {SymmetricAlgebra.ι (CommDGAlgCat.zeroHomology R) (DegreeTwoClass R) ξ *
        SymmetricAlgebra.ι (CommDGAlgCat.zeroHomology R) (DegreeTwoClass R) η}) :=
  isConicClosed_zeroLocus R fun _ hf => ⟨1 + 1,
    (Set.mem_singleton_iff.1 hf) ▸ mul_mem_degreePart (ι_mem_degreePart ξ) (ι_mem_degreePart η)⟩

/-- **The conic closed sets** are those that homogeneous functions cut out. -/
theorem isConicClosed_iff_exists_zeroLocus {N : Set (PrimeSpectrum (SingularityRing R))} :
    IsConicClosed N ↔ ∃ S : Set (SingularityRing R), (∀ f ∈ S, ∃ p, f ∈ degreePart R p) ∧
      N = PrimeSpectrum.zeroLocus S := by
  refine ⟨fun h => ⟨{f | f ∈ PrimeSpectrum.vanishingIdeal N ∧ ∃ p, f ∈ degreePart R p},
    fun f hf => hf.2, ?_⟩, fun ⟨S, hS, hN⟩ => hN ▸ isConicClosed_zeroLocus R hS⟩
  rw [← PrimeSpectrum.zeroLocus_span, le_antisymm (Ideal.span_le.2 fun f hf => hf.1) h.2,
    PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, h.1.closure_eq]

/-- Over a noetherian ring a conic closed set is the intersection of finitely many sets, each cut
out by one homogeneous function. -/
theorem exists_finset_eq_iInter [IsNoetherianRing (SingularityRing R)]
    {N : Set (PrimeSpectrum (SingularityRing R))} (hN : IsConicClosed N) :
    ∃ s : Finset (SingularityRing R), (∀ f ∈ s, ∃ p, f ∈ degreePart R p) ∧
      N = ⋂ f ∈ s, PrimeSpectrum.zeroLocus {f} := by
  classical
  obtain ⟨T, hT, hle⟩ := hN.exists_finite_generators
  refine ⟨T.image Prod.snd, fun f hf => ?_, Set.Subset.antisymm (fun q hq => ?_) fun q hq => ?_⟩
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hf
    exact ⟨t.1, (hT t ht).1⟩
  · refine Set.mem_iInter₂.2 fun f hf => Set.singleton_subset_iff.2 ?_
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hf
    exact (PrimeSpectrum.mem_vanishingIdeal N _).1 (hT t ht).2 q hq
  · rw [← hN.1.closure_eq, ← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure]
    refine hle.trans (Ideal.span_le.2 ?_)
    rintro _ ⟨t, ht, rfl⟩
    exact Set.singleton_subset_iff.1 (Set.mem_iInter₂.1 hq _ (Finset.mem_image_of_mem _ ht))

/-- A closed set is conic exactly when it is stable under scaling: with each point it contains
the generic point of its orbit, where the parts of every weight of a function must vanish. -/
theorem isConicClosed_iff_stable_genericScaling {N : Set (PrimeSpectrum (SingularityRing R))} :
    IsConicClosed N ↔ IsClosed N ∧ ∀ q ∈ N, genericScaling R q ∈ N := by
  refine ⟨fun h => ⟨h.1, fun q hq => ?_⟩, fun h =>
    ⟨h.1, vanishingIdeal_le_span_degreePart R h.2⟩⟩
  rw [← h.1.closure_eq, ← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure,
    PrimeSpectrum.mem_zeroLocus]
  refine h.2.trans (Ideal.span_le.2 ?_)
  rintro f ⟨hf, p, hp⟩
  refine (mem_genericScaling_iff R q f).2 fun n => ?_
  rw [weightHom_of_mem_degreePart R hp, Polynomial.coeff_C_mul]
  exact Ideal.mul_mem_right _ _ ((PrimeSpectrum.mem_vanishingIdeal _ _).1 hf q hq)

/-- The image of a section on which a class of degree two is one is closed and not conic. -/
theorem not_isConicClosed_range [Nontrivial (CommDGAlgCat.zeroHomology R)]
    (χ : DegreeTwoClass R →ₗ[CommDGAlgCat.zeroHomology R] CommDGAlgCat.zeroHomology R)
    (ξ : DegreeTwoClass R) (hξ : χ ξ = 1) :
    IsClosed (Set.range (PrimeSpectrum.comap (SymmetricAlgebra.lift χ).toRingHom)) ∧
      ¬ IsConicClosed (Set.range (PrimeSpectrum.comap (SymmetricAlgebra.lift χ).toRingHom)) := by
  have hsurj : Function.Surjective (SymmetricAlgebra.lift χ).toRingHom :=
    fun r => ⟨algebraMap _ _ r, AlgHom.commutes _ r⟩
  refine ⟨(PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ _ hsurj).isClosed_range,
    fun h => ?_⟩
  have hN : ∀ f, f ∈ PrimeSpectrum.vanishingIdeal
      (Set.range (PrimeSpectrum.comap (SymmetricAlgebra.lift χ).toRingHom)) ↔
        IsNilpotent (SymmetricAlgebra.lift χ f) := fun f => by
    rw [PrimeSpectrum.mem_vanishingIdeal, nilpotent_iff_mem_prime]
    exact ⟨fun H J hJ => H _ ⟨⟨J, hJ⟩, rfl⟩, fun H q ⟨p, hp⟩ => hp ▸ H p.asIdeal p.isPrime⟩
  have h0 : Ideal.span {f | f ∈ PrimeSpectrum.vanishingIdeal
      (Set.range (PrimeSpectrum.comap (SymmetricAlgebra.lift χ).toRingHom)) ∧
        ∃ p, f ∈ degreePart R p} ≤
      (nilradical (CommDGAlgCat.zeroHomology R)).comap (SymmetricAlgebra.lift
        (0 : DegreeTwoClass R →ₗ[CommDGAlgCat.zeroHomology R] CommDGAlgCat.zeroHomology R)
          ).toRingHom := by
    refine Ideal.span_le.2 ?_
    rintro f ⟨hf, p, hp⟩
    show SymmetricAlgebra.lift (0 : DegreeTwoClass R →ₗ[CommDGAlgCat.zeroHomology R]
      CommDGAlgCat.zeroHomology R) f ∈ nilradical _
    rcases eq_or_ne p 0 with rfl | hp0
    · rw [degreePart, pow_zero, Submodule.mem_one] at hp
      obtain ⟨r, rfl⟩ := hp
      have := (hN _).1 hf
      rw [AlgHom.commutes] at this ⊢
      exact mem_nilradical.2 this
    · rw [lift_zero_eq_zero hp0 hp]
      exact zero_mem _
  have h1 := h0 (h.2 ((hN (SymmetricAlgebra.ι _ _ ξ - 1)).2 (by
    rw [map_sub, map_one, SymmetricAlgebra.lift_ι_apply, hξ, sub_self]
    exact IsNilpotent.zero)))
  have h2 : IsNilpotent (-1 : CommDGAlgCat.zeroHomology R) := by
    have := mem_nilradical.1 h1
    simpa [map_sub, SymmetricAlgebra.lift_ι_apply] using this
  exact h2.not_isUnit (IsUnit.neg isUnit_one)

end Conic

variable {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} (P : SemifreeModule R.1.obj)

/-- The cycle from the even shift is the identity on elements. -/
theorem evenShiftCycle_apply (q : ℤ) (x : P.basis →₀ R.1.obj.carrier) :
    (evenShiftCycle P q).1 x = x :=
  rfl

/-- The operator of zero is zero. -/
theorem supportOperator_zero (q : ℤ) : supportOperator P q 0 = 0 := by
  simp [supportOperator]

/-- The operator of one in weight zero is the class of the identity. -/
theorem supportOperator_one :
    supportOperator P 0 1 = homClass (evenShiftCycle P 0) := by
  rw [supportOperator, one_smul]
  show homComp _ ((DirectSum.of (fun m => homHomology P.toDGModule P.toDGModule m) 0
    (homId P.toDGModule)) 0) _ = _
  rw [DirectSum.of_eq_same]
  exact congrArg homClass (Subtype.ext (AddMonoidHom.ext fun x => rfl))

/-- The operator of a function of weight zero is multiplication by it. -/
theorem supportOperator_algebraMap (a : CommDGAlgCat.zeroCycles R.1) :
    supportOperator P 0 (algebraMap _ _ (CommDGAlgCat.toZeroHomology R.1 a)) =
      homComp (add_zero 0) (homClass (scalarCycle P.toDGModule a))
        (homClass (evenShiftCycle P 0)) := by
  have h : algebraMap _ (SingularityRing R.1) (CommDGAlgCat.toZeroHomology R.1 a) •
      (DirectSum.of (fun m => homHomology P.toDGModule P.toDGModule m) 0 (homId P.toDGModule) :
        TotalHom P P) = DirectSum.of (fun m => homHomology P.toDGModule P.toDGModule m) 0
          (homClass (scalarCycle P.toDGModule a)) := by
    rw [algebraMap_smul, ← DirectSum.of_smul, smul_homHomology, homComp_homId_right]
  rw [supportOperator]
  refine (congrArg (fun x : TotalHom P P => homComp _ (x (-(2 * 0))) _) h).trans ?_
  show homComp _ ((DirectSum.of (fun m => homHomology P.toDGModule P.toDGModule m) 0 _) 0) _ = _
  rw [DirectSum.of_eq_same]
  rfl

/-- The operator of a class of degree two is the contraction of the Atiyah class. -/
theorem supportOperator_ι (ξ : DegreeTwoClass R.1) :
    supportOperator P 1
        (SymmetricAlgebra.ι (CommDGAlgCat.zeroHomology R.1) (DegreeTwoClass R.1) ξ) =
      homComp (show (2 * 1 + -2 : ℤ) = 0 by norm_num) (contractAtiyah P ξ)
        (homClass (evenShiftCycle P 1)) := by
  rw [supportOperator, ι_smul_of]
  show homComp _ ((DirectSum.of (fun m => homHomology P.toDGModule P.toDGModule m) (-2)
    _) (-2)) _ = _
  rw [DirectSum.of_eq_same]
  refine congrArg (fun y => homComp _ y (homClass (evenShiftCycle P 1))) ?_
  induction contractAtiyah P ξ using QuotientAddGroup.induction_on with
  | H f => exact congrArg homClass (Subtype.ext (AddMonoidHom.ext fun x => rfl))

/-- A coherent module is supported in the zeros of each function on the algebra that kills it. -/
theorem singularSupport_subset_zeroLocus_algebraMap (hP : P.toDGModule.IsCoherent)
    {a : CommDGAlgCat.zeroHomology R.1} (ha : a • homId P.toDGModule = 0) :
    singularSupport P ⊆ PrimeSpectrum.zeroLocus {algebraMap _ (SingularityRing R.1) a} := by
  have h : algebraMap _ (SingularityRing R.1) a •
      (DirectSum.of (fun m => homHomology P.toDGModule P.toDGModule m) 0 (homId P.toDGModule) :
        TotalHom P P) = 0 := by
    rw [algebraMap_smul, ← DirectSum.of_smul, ha, map_zero]
  rw [singularSupport_eq_mapSupport hP]
  exact fun x hx => Set.singleton_subset_iff.2 (mapSupport_subset_zeroLocus hx h)

variable {N N' : Set (PrimeSpectrum (SingularityRing R.1))}
  {j : coherentModules R ⟶ (indCoherentModules R : SSet.{u + 1})}
  {hy : InfinityFoundations.IsYonedaEmbedding (j ≫ (indCoherentModules R).ι)}

variable (R) in
/-- The coherent modules have a Yoneda embedding in the ind-coherent ones, and the sheaves supported
in a set are the same for any two. -/
theorem exists_isYonedaEmbedding_and_supportedObjects_eq :
    (∃ j : coherentModules R ⟶ (indCoherentModules R : SSet.{u + 1}),
      InfinityFoundations.IsYonedaEmbedding (j ≫ (indCoherentModules R).ι)) ∧
      ∀ (j j' : coherentModules R ⟶ (indCoherentModules R : SSet.{u + 1}))
        (hy : InfinityFoundations.IsYonedaEmbedding (j ≫ (indCoherentModules R).ι))
        (hy' : InfinityFoundations.IsYonedaEmbedding (j' ≫ (indCoherentModules R).ι)) N,
        supportedObjects j hy N = supportedObjects j' hy' N ∧
          supportedCoherentObjects j hy N = supportedCoherentObjects j' hy' N := by
  refine ⟨?_, fun _ _ _ _ _ => ⟨rfl, rfl⟩⟩
  have := quasicategory_part R (coherentModuleObjects R)
  obtain ⟨y, hy⟩ := CoherentNerve.exists_isYonedaEmbedding_of_mono
    (partInclusion R (coherentModuleObjects R))
  have hI : IsFullInclusion (indCoherentModules R).ι := isFullInclusion_fullSubcomplex _
  obtain ⟨j, rfl⟩ := hI.exists_lift y fun x => ⟨⟨y.app _ x,
    (vertex_mem_fullSubcomplex_iff_pred _ _).2 fun _ h _ => h _ (hy.isRepresentable x)⟩, rfl⟩
  exact ⟨j, hy⟩

/-- The ind-coherent sheaves supported in a set are supported in every larger one. -/
theorem supportedObjects_mono (h : N ⊆ N') : supportedObjects j hy N ⊆ supportedObjects j hy N' :=
  fun _ hF => hF.trans h

/-- The coherent sheaves supported in a set are supported in every larger one. -/
theorem supportedCoherentObjects_mono (h : N ⊆ N') :
    supportedCoherentObjects j hy N ⊆ supportedCoherentObjects j hy N' :=
  fun _ ⟨F, hF, hη⟩ => ⟨F, supportedObjects_mono h hF, hη⟩

variable {P}

/-- All ind-coherent sheaves have singular support in the whole spectrum. -/
theorem supportedObjects_univ : supportedObjects j hy Set.univ = Set.univ :=
  Set.eq_univ_of_forall fun _ => Set.subset_univ _

/-- Every function of weight `q` gives multiplication edges to a coherent module, all from the shift
of the module. -/
theorem exists_isMultiplication (hP : P.toDGModule.IsCoherent) (q : ℕ) (f : SingularityRing R.1) :
    ∃ φ : SSet.Edge (coherentVertex _ (SemifreeModule.isCoherent_shift hP (-(2 * (q : ℤ)))))
      (coherentVertex P hP), IsMultiplication P q f φ := by
  obtain ⟨g, hg⟩ := QuotientAddGroup.mk_surjective (supportOperator P (q : ℤ) f)
  exact ⟨coherentEdge (chainMapEdge g), g, hg, rfl⟩

/-- Every coherent sheaf is given by a coherent semifree module. -/
theorem exists_eq_coherentVertex (x : (coherentModules R) _⦋0⦌) :
    ∃ (P : SemifreeModule R.1.obj) (hP : P.toDGModule.IsCoherent), x = coherentVertex P hP := by
  obtain ⟨P, hx⟩ := exists_eq_moduleObject x.1
  exact ⟨P, (hx ▸ coherentModules_vertex_mem x : moduleObject R P ∈ coherentModuleObjects R)
    (0 : Fin 1), Subtype.ext hx⟩

/-- The whole spectrum is a conic closed set in which every ind-coherent sheaf is supported: the
functions that vanish there are nilpotent. -/
theorem isConicClosed_univ_and_hasSingularSupportIn
    (F : (indCoherentModules R : SSet.{u + 1}) _⦋0⦌) :
    IsConicClosed (Set.univ : Set (PrimeSpectrum (SingularityRing R.1))) ∧
      HasSingularSupportIn F Set.univ := by
  refine ⟨isConicClosed_univ, fun p f _ hf P x hx y => ?_⟩
  obtain ⟨e, he⟩ : IsNilpotent f := nilpotent_iff_mem_prime.2 fun J hJ =>
    (PrimeSpectrum.mem_vanishingIdeal _ _).1 hf ⟨J, hJ⟩ trivial
  have hP : P.toDGModule.IsCoherent :=
    (hx ▸ coherentModules_vertex_mem x : moduleObject R P ∈ coherentModuleObjects R) (0 : Fin 1)
  obtain rfl : x = coherentVertex P hP := Subtype.ext hx
  obtain ⟨φ, hφ⟩ := exists_isMultiplication hP (p * e) 0
  exact ⟨e, _, φ, φ, he ▸ hφ, hφ, rfl⟩

/-- An ind-coherent sheaf supported in a set is supported in every larger one. -/
theorem hasSingularSupportIn_mono {F : (indCoherentModules R : SSet.{u + 1}) _⦋0⦌}
    (hF : HasSingularSupportIn F N) (h : N ⊆ N') : HasSingularSupportIn F N' :=
  fun p f hf hfN => hF p f hf (PrimeSpectrum.vanishingIdeal_anti_mono h hfN)

/-- The singular support of an ind-coherent sheaf is conic closed. -/
theorem isConicClosed_indSingularSupport (F : (indCoherentModules R : SSet.{u + 1}) _⦋0⦌) :
    IsConicClosed (indSingularSupport F) :=
  FurtherNotions.isConicClosed_sInter fun _ hN => hN.1

/-- A retract of an ind-coherent sheaf supported in `N` is supported in `N`. -/
theorem hasSingularSupportIn_of_retract {F F' : (indCoherentModules R : SSet.{u + 1}) _⦋0⦌}
    (r : Retract (hoObj F'.1) (hoObj F.1)) (hF : HasSingularSupportIn F N) :
    HasSingularSupportIn F' N := by
  have : Quasicategory kanComplexNerve.{u} := quasicategory_infinityCategoryOfSpaces
  intro p f hf hfN P x hx y
  obtain ⟨y₀, hy₀⟩ := exists_point_of_retract r y
  obtain ⟨e, x', φ, φ₀, hφ, hφ₀, h⟩ := hF p f hf hfN P x hx y₀
  exact ⟨e, x', φ, φ₀, hφ, hφ₀, hy₀ _ _ h⟩

/-- A retract of an ind-coherent sheaf with singular support in `N` has its own there. -/
theorem mem_supportedObjects_of_retract {F F' : (indCoherentModules R : SSet.{u + 1}) _⦋0⦌}
    (r : Retract (hoObj F'.1) (hoObj F.1)) (hF : F ∈ supportedObjects j hy N) :
    F' ∈ supportedObjects j hy N :=
  Set.Subset.trans (Set.sInter_subset_sInter fun _ hN =>
    ⟨hN.1, hasSingularSupportIn_of_retract r hN.2⟩) hF

/-- A small filtered colimit of ind-coherent sheaves supported in `N` is supported in `N`. -/
theorem hasSingularSupportIn_of_isColimitCocone {K : SSet.{u + 1}}
    (hK : ∀ n, Small.{u} (K.obj n)) (hf : SSet.IsCardinalFiltered Cardinal.aleph0.{u} K)
    {p : K ⟶ SSet.presheaves.{u} (coherentModules R)} {c : (SSet.coconeSpace p) _⦋0⦌}
    (hc : SSet.IsColimitCocone c)
    (hp : ∀ a : K _⦋0⦌, ∃ G : (indCoherentModules R : SSet.{u + 1}) _⦋0⦌,
      G.1 = p.app _ a ∧ HasSingularSupportIn G N)
    {F : (indCoherentModules R : SSet.{u + 1}) _⦋0⦌} (hF : F.1 = SSet.coconeApex c) :
    HasSingularSupportIn F N := by
  obtain ⟨F, hF'⟩ := F
  obtain rfl : F = _ := hF
  intro q f hfq hfN P x hx y
  obtain ⟨a, y₀, hy₀⟩ := exists_point_of_isColimitCocone hK hf hc y
  obtain ⟨⟨G, hG'⟩, hG, hGN⟩ := hp a
  obtain rfl : G = _ := hG
  obtain ⟨e, x', φ, φ₀, hφ, hφ₀, h⟩ := hGN q f hfq hfN P x hx y₀
  exact ⟨e, x', φ, φ₀, hφ, hφ₀, hy₀ _ _ h⟩

variable [Algebra ℚ k] {F : (indCoherentModules R : SSet.{u + 1}) _⦋0⦌}

/-- Multiplication by a homogeneous function and by zero have the same composite with a map of
coherent modules exactly when the function kills the map. -/
theorem homMk_comp_eq_iff {Q : SemifreeModule R.1.obj} (hP : P.toDGModule.IsCoherent)
    (hQ : Q.toDGModule.IsCoherent) {q : ℕ} {f : SingularityRing R.1} (hf : f ∈ degreePart R.1 q)
    {x' : (coherentModules R) _⦋0⦌} {φ φ₀ : SSet.Edge x' (coherentVertex P hP)}
    (h : IsMultiplication P q f φ) (h₀ : IsMultiplication P q 0 φ₀)
    {a : SSet.Edge (coherentVertex P hP) (coherentVertex Q hQ)}
    {c : homCycles P.toDGModule Q.toDGModule 0}
    (hc : Truncated.HomotopyCategory.homMk (coherentEdge (x := coherentVertex P hP)
      (y := coherentVertex Q hQ) (chainMapEdge c)).toTruncated =
        Truncated.HomotopyCategory.homMk a.toTruncated) :
    Truncated.HomotopyCategory.homMk φ.toTruncated ≫
        Truncated.HomotopyCategory.homMk a.toTruncated =
      Truncated.HomotopyCategory.homMk φ₀.toTruncated ≫
        Truncated.HomotopyCategory.homMk a.toTruncated ↔
      f • DirectSum.of (fun m => homHomology P.toDGModule Q.toDGModule m) 0 (homClass c) = 0 := by
  obtain ⟨g, hg, hφ⟩ := h
  obtain ⟨g₀, hg₀, hφ₀⟩ := h₀
  rw [← hc, homMk_comp_coherentEdge_eq_iff hP hQ hφ hφ₀ c, hg, hg₀, supportOperator_zero,
    map_zero, homComp_supportOperator_eq_zero_iff hf]

/-- Let `Q` represent `F`.  The map to `F` that a chain map to `Q` gives is killed by a function
exactly when the chain map is. -/
theorem isKilledBy_iff {Q : SemifreeModule R.1.obj} (hP : P.toDGModule.IsCoherent)
    (hQ : Q.toDGModule.IsCoherent) {η : SSet.Edge kanComplexNerve.point.{u}
      ((presheaves.toHom F.1).app _ (opObjEquiv.symm (coherentVertex Q hQ)))}
    (hη : IsUniversalArrow (presheaves.toHom F.1) η) {q : ℕ} {f : SingularityRing R.1}
    (hf : f ∈ degreePart R.1 q) (a : SSet.Edge (coherentVertex P hP) (coherentVertex Q hQ))
    (c : homCycles P.toDGModule Q.toDGModule 0)
    (hc : Truncated.HomotopyCategory.homMk (coherentEdge (x := coherentVertex P hP)
      (y := coherentVertex Q hQ) (chainMapEdge c)).toTruncated =
        Truncated.HomotopyCategory.homMk a.toTruncated) :
    IsKilledBy F P q f (Truncated.HomotopyCategory.homMk η.toTruncated ≫
        Truncated.HomotopyCategory.homMk
          ((InfinityCat.opEdge a).map (presheaves.toHom F.1)).toTruncated) ↔
      f • DirectSum.of (fun m => homHomology P.toDGModule Q.toDGModule m) 0 (homClass c) = 0 := by
  have := quasicategory_moduleCategory R
  refine ⟨fun ⟨x', φ, φ₀, h, h₀, hy⟩ => (homMk_comp_eq_iff hP hQ hf h h₀ hc).1
    ((hη.comp_opEdge_eq_iff φ φ₀ a).1 hy), fun hu => ?_⟩
  obtain ⟨φ, hφ⟩ := exists_isMultiplication hP q f
  obtain ⟨φ₀, hφ₀⟩ := exists_isMultiplication hP q 0
  exact ⟨_, φ, φ₀, hφ, hφ₀, comp_opEdge_congr _ ((homMk_comp_eq_iff hP hQ hf hφ hφ₀ hc).2 hu)⟩

/-- An ind-coherent sheaf that a coherent module represents is supported in a conic closed set
exactly when the support of the graded endomorphisms of the module lies there. -/
theorem hasSingularSupportIn_iff (hN : IsConicClosed N) (hP : P.toDGModule.IsCoherent)
    (hF : IsYonedaImage F (coherentVertex P hP)) :
    HasSingularSupportIn F N ↔ singularSupport P ⊆ N := by
  obtain ⟨η, hη⟩ := hF
  rw [singularSupport_eq_mapSupport hP, mapSupport_subset_iff hN hP]
  refine ⟨fun h p f hf hfN => ?_, fun h p f hf hfN Q x hx y => ?_⟩
  · obtain ⟨e, he⟩ := h p f hf hfN P _ rfl (Truncated.HomotopyCategory.homMk η.toTruncated ≫
      Truncated.HomotopyCategory.homMk ((InfinityCat.opEdge (coherentEdge (x := coherentVertex P hP)
        (y := coherentVertex P hP) (chainMapEdge (homCycleOfHom (𝟙 P.toDGModule))))).map
          (presheaves.toHom F.1)).toTruncated)
    exact ⟨e, (isKilledBy_iff hP hP hη (pow_mem_degreePart hf e) _ _ rfl).1 he⟩
  · have hQ : Q.toDGModule.IsCoherent :=
      (hx ▸ coherentModules_vertex_mem x : moduleObject R Q ∈ coherentModuleObjects R) (0 : Fin 1)
    obtain rfl : x = coherentVertex Q hQ := Subtype.ext hx
    have := quasicategory_moduleCategory R
    obtain ⟨a, rfl⟩ := hη.exists_eq_comp_opEdge y
    obtain ⟨c, hc⟩ := exists_homMk_coherentEdge_eq hQ hP a
    obtain ⟨e, he⟩ := h p f hf hfN
    exact ⟨e, (isKilledBy_iff hQ hP hη (pow_mem_degreePart hf e) a c hc).2
      (smul_eq_zero_of_smul_id_eq_zero_right he _)⟩

/-- An ind-coherent sheaf is supported in its singular support. -/
theorem hasSingularSupportIn_indSingularSupport
    (F : (indCoherentModules R : SSet.{u + 1}) _⦋0⦌) :
    HasSingularSupportIn F (indSingularSupport F) := by
  have := quasicategory_moduleCategory R
  intro p f hf hfN P x hx y
  have hP : P.toDGModule.IsCoherent :=
    (hx ▸ coherentModules_vertex_mem x : moduleObject R P ∈ coherentModuleObjects R) (0 : Fin 1)
  obtain rfl : x = coherentVertex P hP := Subtype.ext hx
  let H : Set (SingularityRing R.1) := {h | ∃ N, (IsConicClosed N ∧ HasSingularSupportIn F N) ∧
    h ∈ PrimeSpectrum.vanishingIdeal N ∧ ∃ q, h ∈ degreePart R.1 q}
  have hH : PrimeSpectrum.zeroLocus H ⊆ indSingularSupport F := fun q hq N hN => by
    rw [← hN.1.1.closure_eq, ← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure,
      PrimeSpectrum.mem_zeroLocus]
    exact hN.1.2.trans (Ideal.span_le.2 fun h hh => hq ⟨N, hN, hh⟩)
  obtain ⟨m, hm⟩ : f ∈ (Ideal.span H).radical := by
    rw [← PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical, PrimeSpectrum.zeroLocus_span]
    exact PrimeSpectrum.vanishingIdeal_anti_mono hH hfN
  obtain ⟨s, hs, hms⟩ := Submodule.mem_span_finite_of_mem_span hm
  choose N hN hhN q hq using fun h : s => hs h.2
  choose e x' φ φ₀ hφ hφ₀ hy using fun h : s => (hN h).2 (q h) h (hq h) (hhN h) P _ rfl y
  obtain ⟨z, a, y', rfl, ha⟩ := exists_edge_of_forall_comp_eq F.2 Finset.univ
    (fun h => InfinityCat.opEdge (φ h)) (fun h => InfinityCat.opEdge (φ₀ h)) y fun h _ => hy h
  obtain ⟨z, rfl⟩ := opObjEquiv.symm.surjective z
  obtain ⟨a, rfl⟩ : ∃ a' : SSet.Edge (coherentVertex P hP) z, InfinityCat.opEdge a' = a :=
    exists_opEdge_eq a
  obtain ⟨Q, hQ, rfl⟩ := exists_eq_coherentVertex z
  obtain ⟨c, hc⟩ := exists_homMk_coherentEdge_eq hP hQ a
  let u : TotalHom P Q := DirectSum.of (fun m => homHomology P.toDGModule Q.toDGModule m) 0
    (homClass c)
  have hu : Ideal.span (s : Set (SingularityRing R.1)) ≤
      (Ideal.torsionOf (SingularityRing R.1) (TotalHom P Q) u).radical :=
    Ideal.span_le.2 fun h hh => ⟨e ⟨h, hh⟩, (homMk_comp_eq_iff hP hQ
      (pow_mem_degreePart (hq ⟨h, hh⟩) _) (hφ ⟨h, hh⟩) (hφ₀ ⟨h, hh⟩) hc).1
        ((homMk_opEdge_comp_eq_iff _ _ a).1 (ha ⟨h, hh⟩ (Finset.mem_univ _)))⟩
  obtain ⟨n, hn⟩ := hu hms
  rw [← pow_mul] at hn
  obtain ⟨ψ, hψ⟩ := exists_isMultiplication hP (p * (m * n)) (f ^ (m * n))
  obtain ⟨ψ₀, hψ₀⟩ := exists_isMultiplication hP (p * (m * n)) 0
  exact ⟨m * n, _, ψ, ψ₀, hψ, hψ₀, comp_opEdge_congr y'
    ((homMk_comp_eq_iff hP hQ (pow_mem_degreePart hf _) hψ hψ₀ hc).2 hn)⟩

/-- **The singular support of an ind-coherent sheaf is the least conic closed set in which the sheaf
is supported.** -/
theorem isLeast_indSingularSupport (F : (indCoherentModules R : SSet.{u + 1}) _⦋0⦌) :
    IsLeast {N | IsConicClosed N ∧ HasSingularSupportIn F N} (indSingularSupport F) :=
  ⟨⟨isConicClosed_indSingularSupport F, hasSingularSupportIn_indSingularSupport F⟩,
    fun _ hN => Set.sInter_subset_of_mem hN⟩

/-- The ind-coherent sheaves with singular support in a conic closed set are those supported
there. -/
theorem mem_supportedObjects_iff_hasSingularSupportIn (hN : IsConicClosed N) :
    F ∈ supportedObjects j hy N ↔ HasSingularSupportIn F N :=
  ⟨hasSingularSupportIn_mono (hasSingularSupportIn_indSingularSupport F),
    fun h => Set.sInter_subset_of_mem ⟨hN, h⟩⟩

/-- The ind-coherent sheaves with singular support in a conic closed set are closed under small
filtered colimits. -/
theorem mem_supportedObjects_of_isColimitCocone (hN : IsConicClosed N) {K : SSet.{u + 1}}
    (hK : ∀ n, Small.{u} (K.obj n)) (hf : SSet.IsCardinalFiltered Cardinal.aleph0.{u} K)
    {p : K ⟶ SSet.presheaves.{u} (coherentModules R)} {c : (SSet.coconeSpace p) _⦋0⦌}
    (hc : SSet.IsColimitCocone c)
    (hp : ∀ a : K _⦋0⦌, ∃ G ∈ supportedObjects j hy N, G.1 = p.app _ a)
    (hF : F.1 = SSet.coconeApex c) : F ∈ supportedObjects j hy N :=
  (mem_supportedObjects_iff_hasSingularSupportIn hN).2 (hasSingularSupportIn_of_isColimitCocone hK
    hf hc (fun a => (hp a).imp fun _ h =>
      ⟨h.2, (mem_supportedObjects_iff_hasSingularSupportIn hN).1 h.1⟩) hF)

/-- **The two singular supports agree.**  An ind-coherent sheaf that a coherent module represents
has the support of the graded endomorphisms of the module as singular support. -/
theorem indSingularSupport_eq (hP : P.toDGModule.IsCoherent)
    (hF : IsYonedaImage F (coherentVertex P hP)) : indSingularSupport F = singularSupport P :=
  have hN : IsConicClosed (singularSupport P) :=
    singularSupport_eq_mapSupport hP ▸ FurtherNotions.isConicClosed_mapSupport P hP
  Set.Subset.antisymm
    (Set.sInter_subset_of_mem ⟨hN, (hasSingularSupportIn_iff hN hP hF).2 subset_rfl⟩)
    (Set.subset_sInter fun _ hN => (hasSingularSupportIn_iff hN.1 hP hF).1 hN.2)

/-- An ind-coherent sheaf that a coherent module represents is supported in `N` exactly when the
support of the graded endomorphisms of the module lies there. -/
theorem mem_supportedObjects_iff (hP : P.toDGModule.IsCoherent)
    (hF : IsYonedaImage F (coherentVertex P hP)) :
    F ∈ supportedObjects j hy N ↔ singularSupport P ⊆ N := by
  rw [← indSingularSupport_eq hP hF]
  rfl

/-- A coherent sheaf is supported in `N` exactly when the support of its graded endomorphisms lies
there. -/
theorem mem_supportedCoherentObjects_iff (hP : P.toDGModule.IsCoherent) :
    coherentVertex P hP ∈ supportedCoherentObjects j hy N ↔ singularSupport P ⊆ N := by
  refine ⟨fun ⟨F, hF, h⟩ => (mem_supportedObjects_iff hP h).1 hF, fun h => ?_⟩
  have hF := exists_isUniversalArrow_representedSheaf hP
  exact ⟨_, (mem_supportedObjects_iff hP hF).2 h, hF⟩

/-- The coherent sheaves supported in `N` are those among the ind-coherent ones, whichever
ind-coherent sheaf is taken that the coherent one represents. -/
theorem mem_supportedObjects_iff_mem_supportedCoherentObjects (hP : P.toDGModule.IsCoherent)
    (hF : IsYonedaImage F (coherentVertex P hP)) :
    F ∈ supportedObjects j hy N ↔ coherentVertex P hP ∈ supportedCoherentObjects j hy N :=
  (mem_supportedObjects_iff hP hF).trans (mem_supportedCoherentObjects_iff hP).symm

/-- Small filtered colimits of coherent sheaves with singular support in a conic closed set have
theirs there. -/
theorem mem_supportedObjects_of_forall_mem_supportedCoherentObjects (hN : IsConicClosed N)
    {K : SSet.{u + 1}} (hK : ∀ n, Small.{u} (K.obj n))
    (hf : SSet.IsCardinalFiltered Cardinal.aleph0.{u} K)
    {p : K ⟶ SSet.presheaves.{u} (coherentModules R)} {c : (SSet.coconeSpace p) _⦋0⦌}
    (hc : SSet.IsColimitCocone c)
    (hp : ∀ a : K _⦋0⦌, ∃ G : (indCoherentModules R : SSet.{u + 1}) _⦋0⦌, G.1 = p.app _ a ∧
      ∃ x ∈ supportedCoherentObjects j hy N, IsYonedaImage G x)
    (hF : F.1 = SSet.coconeApex c) : F ∈ supportedObjects j hy N := by
  refine mem_supportedObjects_of_isColimitCocone hN hK hf hc (fun a => ?_) hF
  obtain ⟨G, hG, x, hx, hGx⟩ := hp a
  obtain ⟨P, hP, rfl⟩ := exists_eq_coherentVertex x
  exact ⟨G, (mem_supportedObjects_iff_mem_supportedCoherentObjects hP hGx).2 hx, hG⟩

/-- A map from a coherent module to an ind-coherent sheaf that a homogeneous function kills factors
through a coherent module killed by the square of the function, and by the square of each function
that kills the first module. -/
theorem exists_edge_of_isKilledBy [IsNoetherianRing (CommDGAlgCat.zeroHomology R.1)]
    (hP : P.toDGModule.IsCoherent) {q : ℕ} {f : SingularityRing R.1} (hf : f ∈ degreePart R.1 q)
    {y : hoObj kanComplexNerve.point.{u} ⟶
      hoObj ((presheaves.toHom F.1).app _ (opObjEquiv.symm (coherentVertex P hP)))}
    (h : IsKilledBy F P q f y) :
    ∃ (K : SemifreeModule R.1.obj) (hK : K.toDGModule.IsCoherent)
      (i : SSet.Edge (coherentVertex P hP) (coherentVertex K hK))
      (y' : hoObj kanComplexNerve.point.{u} ⟶
        hoObj ((presheaves.toHom F.1).app _ (opObjEquiv.symm (coherentVertex K hK)))),
      y' ≫ Truncated.HomotopyCategory.homMk
        ((InfinityCat.opEdge i).map (presheaves.toHom F.1)).toTruncated = y ∧
      f ^ 2 • DirectSum.of (fun m => homHomology K.toDGModule K.toDGModule m) 0
        (homId K.toDGModule) = 0 ∧
      ∀ s : SingularityRing R.1,
        s • DirectSum.of (fun m => homHomology P.toDGModule P.toDGModule m) 0
          (homId P.toDGModule) = 0 →
        s ^ 2 • DirectSum.of (fun m => homHomology K.toDGModule K.toDGModule m) 0
          (homId K.toDGModule) = 0 := by
  have := quasicategory_moduleCategory R
  have := faithful_mapHomotopyCategory_ι (coherentModuleObjects R)
  let I := Truncated.mapHomotopyCategory ((truncation 2).map (coherentModulesIncl R))
  obtain ⟨x', φ, φ₀, hφ, hφ₀, h⟩ := h
  obtain ⟨z, b, y, rfl, hb⟩ :=
    exists_edge_of_comp_eq F.2 (InfinityCat.opEdge φ) (InfinityCat.opEdge φ₀) y h
  obtain ⟨z, rfl⟩ := opObjEquiv.symm.surjective z
  obtain ⟨b, rfl⟩ : ∃ b' : SSet.Edge (coherentVertex P hP) z, InfinityCat.opEdge b' = b :=
    exists_opEdge_eq b
  obtain ⟨Q, hQ, rfl⟩ := exists_eq_coherentVertex z
  obtain ⟨c, hc⟩ := exists_homMk_coherentEdge_eq hP hQ b
  obtain ⟨K, i, -, hext, hsq, hs, hK⟩ := exists_killedCone hf P
  obtain ⟨u, hu⟩ := hext Q (homClass c) ((homMk_comp_eq_iff hP hQ hf hφ hφ₀ hc).1
    ((homMk_opEdge_comp_eq_iff _ _ b).1 hb))
  obtain ⟨i, rfl⟩ := QuotientAddGroup.mk_surjective i
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective u
  refine ⟨K, hK hP, coherentEdge (chainMapEdge i), y ≫ Truncated.HomotopyCategory.homMk
    ((InfinityCat.opEdge (coherentEdge (x := coherentVertex K (hK hP)) (y := coherentVertex Q hQ)
      (chainMapEdge u))).map (presheaves.toHom F.1)).toTruncated,
    comp_opEdge_comp_opEdge (Eq.trans (I.map_injective ((I.map_comp _ _).trans ?_)) hc) y, hsq, hs⟩
  exact (homMk_chainMapEdge_comp i u).trans (homMk_chainMapEdge_eq_iff.2
    ((homComp_homClass (add_zero 0) u i).symm.trans hu))

/-- The maps from a coherent module `x` to an ind-coherent sheaf `F`: by the Yoneda lemma, the
classes of points of the presheaf `F` at `x`. -/
abbrev MapsTo (F : (indCoherentModules R : SSet.{u + 1}) _⦋0⦌) (x : (coherentModules R) _⦋0⦌) :=
  hoObj kanComplexNerve.point.{u} ⟶ hoObj ((presheaves.toHom F.1).app _ (opObjEquiv.symm x))

/-- The composite of an edge `a` of coherent modules with a map `y` to `F`. -/
noncomputable abbrev MapsTo.comp {F : (indCoherentModules R : SSet.{u + 1}) _⦋0⦌}
    {x z : (coherentModules R) _⦋0⦌} (y : MapsTo F z) (a : SSet.Edge x z) : MapsTo F x :=
  y ≫ Truncated.HomotopyCategory.homMk
    ((InfinityCat.opEdge a).map (presheaves.toHom F.1)).toTruncated

/-- Let `Q` represent `F`.  The map `P ⟶ Q ⟶ F` of a chain map `c` is killed by `f` exactly when `f`
kills the class of `c`. -/
theorem isKilledBy_comp_iff {Q : SemifreeModule R.1.obj} (hP : P.toDGModule.IsCoherent)
    (hQ : Q.toDGModule.IsCoherent) {η : SSet.Edge kanComplexNerve.point.{u}
      ((presheaves.toHom F.1).app _ (opObjEquiv.symm (coherentVertex Q hQ)))}
    (hη : IsUniversalArrow (presheaves.toHom F.1) η) {q : ℕ} {f : SingularityRing R.1}
    (hf : f ∈ degreePart R.1 q) (c : homCycles P.toDGModule Q.toDGModule 0) :
    IsKilledBy F P q f (MapsTo.comp (Truncated.HomotopyCategory.homMk η.toTruncated)
        (coherentEdge (x := coherentVertex P hP) (y := coherentVertex Q hQ) (chainMapEdge c))) ↔
      f • DirectSum.of (fun m => homHomology P.toDGModule Q.toDGModule m) 0 (homClass c) = 0 :=
  isKilledBy_iff hP hQ hη hf _ c rfl

/-- In other words: a map to `F` that `f` kills factors through a coherent module that `f ^ 2`
kills. -/
theorem exists_comp_eq_of_isKilledBy [IsNoetherianRing (CommDGAlgCat.zeroHomology R.1)]
    (hP : P.toDGModule.IsCoherent) {q : ℕ} {f : SingularityRing R.1} (hf : f ∈ degreePart R.1 q)
    {y : MapsTo F (coherentVertex P hP)} (h : IsKilledBy F P q f y) :
    ∃ (K : SemifreeModule R.1.obj) (hK : K.toDGModule.IsCoherent)
      (i : SSet.Edge (coherentVertex P hP) (coherentVertex K hK))
      (y' : MapsTo F (coherentVertex K hK)), y'.comp i = y ∧
      f ^ 2 • DirectSum.of (fun m => homHomology K.toDGModule K.toDGModule m) 0
        (homId K.toDGModule) = 0 := by
  obtain ⟨K, hK, i, y', h, h', -⟩ := exists_edge_of_isKilledBy hP hf h
  exact ⟨K, hK, i, y', h, h'⟩

/-- **The coherent sheaves supported in `N` generate the ind-coherent ones.**  Over a Noetherian
algebra an ind-coherent sheaf has singular support in a conic closed set `N` exactly when each map
to it from a coherent sheaf factors through a coherent sheaf with singular support in `N`. -/
theorem mem_supportedObjects_iff_forall_factors (hN : IsConicClosed N)
    [IsNoetherianRing (SingularityRing R.1)] [IsNoetherianRing (CommDGAlgCat.zeroHomology R.1)] :
    F ∈ supportedObjects j hy N ↔ ∀ (x : (coherentModules R) _⦋0⦌)
      (y : hoObj kanComplexNerve.point.{u} ⟶
        hoObj ((presheaves.toHom F.1).app _ (opObjEquiv.symm x))),
      ∃ z ∈ supportedCoherentObjects j hy N, ∃ (a : SSet.Edge x z)
        (y' : hoObj kanComplexNerve.point.{u} ⟶
          hoObj ((presheaves.toHom F.1).app _ (opObjEquiv.symm z))),
        y' ≫ Truncated.HomotopyCategory.homMk
          ((InfinityCat.opEdge a).map (presheaves.toHom F.1)).toTruncated = y := by
  classical
  have := quasicategory_moduleCategory R
  rw [mem_supportedObjects_iff_hasSingularSupportIn hN]
  refine ⟨fun hF x y => ?_, fun hF p f hf hfN P x hx y => ?_⟩
  · obtain ⟨T, hT, hsupp⟩ := hN.exists_finite_equations
    suffices ∀ T' ⊆ T, ∃ (K : SemifreeModule R.1.obj) (hK : K.toDGModule.IsCoherent)
        (a : SSet.Edge x (coherentVertex K hK)) (y' : hoObj kanComplexNerve.point.{u} ⟶
          hoObj ((presheaves.toHom F.1).app _ (opObjEquiv.symm (coherentVertex K hK)))),
        y' ≫ Truncated.HomotopyCategory.homMk
          ((InfinityCat.opEdge a).map (presheaves.toHom F.1)).toTruncated = y ∧
        ∀ t ∈ T', ∃ e : ℕ, t.2 ^ e • DirectSum.of
          (fun m => homHomology K.toDGModule K.toDGModule m) 0 (homId K.toDGModule) = 0 by
      obtain ⟨K, hK, a, y', hy', hkill⟩ := this T subset_rfl
      exact ⟨_, (mem_supportedCoherentObjects_iff hK).2
        ((singularSupport_eq_mapSupport hK).trans_subset (hsupp K hkill)), a, y', hy'⟩
    intro T'
    induction T' using Finset.induction_on with
    | empty =>
      obtain ⟨z, a, y', hy', -⟩ :=
        exists_edge_of_comp_eq F.2 (SSet.Edge.id _) (SSet.Edge.id _) y rfl
      obtain ⟨z, rfl⟩ := opObjEquiv.symm.surjective z
      obtain ⟨a, rfl⟩ : ∃ a' : SSet.Edge x z, InfinityCat.opEdge a' = a := exists_opEdge_eq a
      obtain ⟨P, hP, rfl⟩ := exists_eq_coherentVertex z
      exact fun _ => ⟨P, hP, a, y', hy', by simp⟩
    | insert t T' _ ih =>
      intro hsub
      obtain ⟨K, hK, a, y', rfl, hkill⟩ := ih fun s hs => hsub (Finset.mem_insert_of_mem hs)
      obtain ⟨ht, htN⟩ := hT t (hsub (Finset.mem_insert_self t T'))
      obtain ⟨e, he⟩ := hF t.1 t.2 ht htN K _ rfl y'
      obtain ⟨K', hK', i, y', rfl, hsq, hs'⟩ :=
        exists_edge_of_isKilledBy hK (pow_mem_degreePart ht e) he
      obtain ⟨d, hd⟩ := TwoCells.exists_homMk_eq (E := coherentModules R)
        (Truncated.HomotopyCategory.homMk a.toTruncated ≫
          Truncated.HomotopyCategory.homMk i.toTruncated)
      refine ⟨K', hK', d, y', (comp_opEdge_comp_opEdge hd.symm y').symm, fun s hs => ?_⟩
      obtain rfl | hs := Finset.mem_insert.1 hs
      · exact ⟨e * 2, by rw [pow_mul]; exact hsq⟩
      · obtain ⟨e', he'⟩ := hkill s hs
        exact ⟨e' * 2, by rw [pow_mul]; exact hs' _ he'⟩
  · have hP : P.toDGModule.IsCoherent :=
      (hx ▸ coherentModules_vertex_mem x : moduleObject R P ∈ coherentModuleObjects R) (0 : Fin 1)
    obtain rfl : x = coherentVertex P hP := Subtype.ext hx
    obtain ⟨z, hz, a, y', rfl⟩ := hF _ y
    obtain ⟨Q, hQ, rfl⟩ := exists_eq_coherentVertex z
    obtain ⟨c, hc⟩ := exists_homMk_coherentEdge_eq hP hQ a
    obtain ⟨e, he⟩ := (mapSupport_subset_iff hN hQ).1 (singularSupport_eq_mapSupport hQ ▸
      (mem_supportedCoherentObjects_iff hQ).1 hz) p f hf hfN
    obtain ⟨φ, hφ⟩ := exists_isMultiplication hP (p * e) (f ^ e)
    obtain ⟨φ₀, hφ₀⟩ := exists_isMultiplication hP (p * e) 0
    exact ⟨e, _, φ, φ₀, hφ, hφ₀, comp_opEdge_congr y' ((homMk_comp_eq_iff hP hQ
      (pow_mem_degreePart hf e) hφ hφ₀ hc).2 (smul_eq_zero_of_smul_id_eq_zero_right he _))⟩

/-- A coherent sheaf is supported in a conic closed set exactly when each homogeneous function that
vanishes there has a power that kills the identity. -/
theorem mem_supportedCoherentObjects_iff_forall_pow (hN : IsConicClosed N)
    (hP : P.toDGModule.IsCoherent) :
    coherentVertex P hP ∈ supportedCoherentObjects j hy N ↔
      ∀ (p : ℕ) (f : SingularityRing R.1), f ∈ degreePart R.1 p →
        f ∈ PrimeSpectrum.vanishingIdeal N → ∃ e : ℕ, f ^ e •
          DirectSum.of (fun m => homHomology P.toDGModule P.toDGModule m) 0
            (homId P.toDGModule) = 0 := by
  rw [mem_supportedCoherentObjects_iff, singularSupport_eq_mapSupport hP]
  exact mapSupport_subset_iff hN hP

/-- **Perfect modules** are supported in every set that contains the zero section. -/
theorem mem_supportedCoherentObjects_of_isPerfect
    [IsNoetherianRing (CommDGAlgCat.zeroHomology R.1)] (hR : (DGModule.self R.1.obj).IsCoherent)
    (hP : P.toDGModule.IsPerfect) (hN : zeroSectionLocus R.1 ⊆ N) :
    ∃ h, coherentVertex P h ∈ supportedCoherentObjects j hy N := by
  obtain ⟨h, hs⟩ := SemifreeModule.isCoherent_and_mapSupport_subset_of_isPerfect hR hP
  exact ⟨h, (mem_supportedCoherentObjects_iff h).2
    (((singularSupport_eq_mapSupport h).trans_subset hs).trans hN)⟩

/-- **The criterion for perfect modules.**  Let the homology of degree zero be of finite type over a
field of characteristic zero and the differentials perfect of Tor amplitude `0` to `1`, so that the
derived scheme is quasi-smooth.  Then the coherent sheaves supported in the zero section are the
perfect ones. -/
theorem mem_supportedCoherentObjects_zeroSectionLocus_iff {k : Type u} [Field k] [Algebra ℚ k]
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} [Algebra.FiniteType k R.1.zeroHomology]
    (hR : (differentials R.1).IsPerfectOfTorAmplitude 0 1)
    {j : coherentModules R ⟶ (indCoherentModules R : SSet.{u + 1})}
    {hy : InfinityFoundations.IsYonedaEmbedding (j ≫ (indCoherentModules R).ι)}
    {P : SemifreeModule R.1.obj} (hP : P.toDGModule.IsCoherent) :
    coherentVertex P hP ∈ supportedCoherentObjects j hy (zeroSectionLocus R.1) ↔
      P.toDGModule.IsPerfect := by
  rw [mem_supportedCoherentObjects_iff, singularSupport_eq_mapSupport hP]
  exact (isPerfect_iff_mapSupport_subset R.2 hR hP).symm

/-- The coherent sheaves supported in a set are stable under shifts and cones. -/
theorem shift_and_cone_mem_supportedCoherentObjects
    [IsNoetherianRing (CommDGAlgCat.zeroHomology R.1)] {Q : SemifreeModule R.1.obj}
    (hP : P.toDGModule.IsCoherent) (hQ : Q.toDGModule.IsCoherent)
    (hPN : coherentVertex P hP ∈ supportedCoherentObjects j hy N)
    (hQN : coherentVertex Q hQ ∈ supportedCoherentObjects j hy N) (n : ℤ)
    (f : P.toDGModule ⟶ Q.toDGModule) :
    coherentVertex _ (SemifreeModule.isCoherent_shift hP n) ∈ supportedCoherentObjects j hy N ∧
      coherentVertex _ (SemifreeModule.isCoherent_cone f hP hQ) ∈
        supportedCoherentObjects j hy N := by
  have h {M : SemifreeModule R.1.obj} (hM : M.toDGModule.IsCoherent) :
      coherentVertex M hM ∈ supportedCoherentObjects j hy N ↔ mapSupport M ⊆ N := by
    rw [mem_supportedCoherentObjects_iff, singularSupport_eq_mapSupport hM]
  rw [h] at hPN hQN ⊢
  exact ⟨(mapSupport_shift_subset n).trans hPN,
    (h _).2 ((mapSupport_cone_subset f).trans (Set.union_subset hQN hPN))⟩

/-- Tensor products with semifree modules on finitely many generators, of which the perfect modules
are retracts, keep the coherent sheaves supported in a set. -/
theorem pairTensor_mem_supportedCoherentObjects [IsNoetherianRing (CommDGAlgCat.zeroHomology R.1)]
    (hP : P.toDGModule.IsCoherent) (hPN : coherentVertex P hP ∈ supportedCoherentObjects j hy N)
    (E : SemifreeModule R.1.obj) [Finite E.basis] :
    ∃ h, coherentVertex (pairTensor E P) h ∈ supportedCoherentObjects j hy N := by
  rw [mem_supportedCoherentObjects_iff, singularSupport_eq_mapSupport hP] at hPN
  obtain ⟨h, hs⟩ := isCoherent_and_mapSupport_pairTensor_subset P hP hPN E
  exact ⟨h, (mem_supportedCoherentObjects_iff h).2
    ((singularSupport_eq_mapSupport h).trans_subset hs)⟩

/-- **Quasi-coherent sheaves are supported in the zero section**: small filtered colimits of sheaves
that perfect modules represent have singular support there. -/
theorem mem_supportedObjects_of_forall_isPerfect
    [IsNoetherianRing (CommDGAlgCat.zeroHomology R.1)] (hR : (DGModule.self R.1.obj).IsCoherent)
    {K : SSet.{u + 1}} (hK : ∀ n, Small.{u} (K.obj n))
    (hf : SSet.IsCardinalFiltered Cardinal.aleph0.{u} K)
    {p : K ⟶ SSet.presheaves.{u} (coherentModules R)} {c : (SSet.coconeSpace p) _⦋0⦌}
    (hc : SSet.IsColimitCocone c)
    (hp : ∀ a : K _⦋0⦌, ∃ G : (indCoherentModules R : SSet.{u + 1}) _⦋0⦌, G.1 = p.app _ a ∧
      ∃ (P : SemifreeModule R.1.obj) (hP : P.toDGModule.IsCoherent), P.toDGModule.IsPerfect ∧
        IsYonedaImage G (coherentVertex P hP))
    (hF : F.1 = SSet.coconeApex c) : F ∈ supportedObjects j hy (zeroSectionLocus R.1) :=
  mem_supportedObjects_of_forall_mem_supportedCoherentObjects isConicClosed_zeroSectionLocus hK hf
    hc (fun a => (hp a).imp fun _ ⟨hG, _, hP, h, hGP⟩ => ⟨hG, _,
      (mem_supportedCoherentObjects_iff hP).2 ((singularSupport_eq_mapSupport hP).trans_subset
        (SemifreeModule.isCoherent_and_mapSupport_subset_of_isPerfect hR h).2), hGP⟩) hF

/-- A coherent sheaf is supported in two sets exactly when it is in their intersection. -/
theorem supportedCoherentObjects_inter :
    supportedCoherentObjects j hy (N ∩ N') =
      supportedCoherentObjects j hy N ∩ supportedCoherentObjects j hy N' := by
  ext x
  obtain ⟨P, hP, rfl⟩ := exists_eq_coherentVertex x
  rw [Set.mem_inter_iff, mem_supportedCoherentObjects_iff, mem_supportedCoherentObjects_iff,
    mem_supportedCoherentObjects_iff, Set.subset_inter_iff]

/-- An ind-coherent sheaf that a coherent module with non-zero `H₀` represents has a non-empty conic
closed set as singular support. -/
theorem isConicClosed_and_nonempty_indSingularSupport (hP : P.toDGModule.IsCoherent)
    [Nontrivial (P.toDGModule.homology 0)] (hF : IsYonedaImage F (coherentVertex P hP)) :
    IsConicClosed (indSingularSupport F) ∧ (indSingularSupport F).Nonempty := by
  refine ⟨isConicClosed_indSingularSupport F, Set.nonempty_iff_ne_empty.2 fun h => ?_⟩
  obtain ⟨e, he⟩ := (mapSupport_subset_iff isConicClosed_empty hP).1
    ((singularSupport_eq_mapSupport hP).symm.trans
      ((indSingularSupport_eq hP hF).symm.trans h)).subset 0 1 one_mem_degreePart
      (by rw [PrimeSpectrum.vanishingIdeal_empty]; exact Submodule.mem_top)
  rw [one_pow, one_smul] at he
  have h0 := congrFun (congrArg DFunLike.coe he) 0
  rw [DirectSum.of_eq_same, DirectSum.zero_apply] at h0
  obtain ⟨c, hc⟩ := exists_ne (0 : P.toDGModule.homology 0)
  refine hc ?_
  have h1 := congrArg (homologyZeroMap (M := P.toDGModule) (N := P.toDGModule)) h0
  rw [map_zero] at h1
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective c
  refine Eq.trans ?_ (DFunLike.congr_fun h1 (QuotientAddGroup.mk c))
  exact congrArg QuotientAddGroup.mk (Subtype.ext rfl)

/-- A coherent sheaf with non-zero `H₀` is not supported in the empty set. -/
theorem notMem_supportedCoherentObjects_empty (hP : P.toDGModule.IsCoherent)
    [Nontrivial (P.toDGModule.homology 0)] :
    coherentVertex P hP ∉ supportedCoherentObjects j hy ∅ := fun ⟨_, h, hF⟩ =>
  Set.not_nonempty_empty ((isConicClosed_and_nonempty_indSingularSupport hP hF).2.mono h)

/-- The zero module is supported in every set. -/
theorem mem_supportedCoherentObjects_of_isEmpty [IsEmpty P.basis] (hP : P.toDGModule.IsCoherent) :
    coherentVertex P hP ∈ supportedCoherentObjects j hy N :=
  (mem_supportedCoherentObjects_iff hP).2
    ((SingularSupportSanity.singularSupport_eq_empty P).subset.trans (Set.empty_subset N))

/-- Not all ind-coherent sheaves are supported in a set once the support of some coherent module
does not lie there. -/
theorem supportedObjects_ne_univ (hP : P.toDGModule.IsCoherent) (h : ¬ singularSupport P ⊆ N) :
    supportedObjects j hy N ≠ Set.univ := fun hN => by
  have hF := exists_isUniversalArrow_representedSheaf hP
  exact h ((mem_supportedObjects_iff (j := j) (hy := hy) hP hF).1 (hN ▸ Set.mem_univ _))

section OddLine

open OddResidueField SingularSupportSanity SingularityRingSanity DGExamples

/-- The semifree algebra `ℚ[ε]` with `|ε| = 1`. -/
noncomputable abbrev oddLine : {R : CommDGAlgCat.{0} ℚ // IsSemifree R} :=
  ⟨closedOddDual, isSemifree_closedOddDual⟩

/-- On the line of singularities of `ℚ[ε]` some closed set is not conic, for example the point
one. -/
theorem exists_isClosed_not_isConicClosed :
    ∃ (R : {R : CommDGAlgCat.{0} ℚ // IsSemifree R})
      (N : Set (PrimeSpectrum (SingularityRing R.1))), IsClosed N ∧ ¬ IsConicClosed N :=
  have := nontrivial_zeroHomology
  ⟨oddLine, _, not_isConicClosed_range valueAtEps _ valueAtEps_derivationClass⟩

/-- `H₀(ℚ[ε])` is a field. -/
theorem isField_zeroHomology : IsField (CommDGAlgCat.zeroHomology closedOddDual) := by
  have := nontrivial_zeroHomology
  refine MulEquiv.isField (Field.toIsField ℚ) (RingEquiv.ofBijective (algebraMap ℚ _)
    ⟨RingHom.injective _, fun z => ?_⟩).symm.toMulEquiv
  obtain ⟨a, rfl⟩ := toZeroHomology_surjective z
  rcases OddResidueField.mem_deg a.2.1 with ⟨-, r, hr⟩ | ⟨h, -⟩ | hr
  · exact ⟨r, congrArg (CommDGAlgCat.toZeroHomology closedOddDual) (Subtype.ext hr.symm)⟩
  · exact absurd h (by norm_num)
  · exact ⟨0, congrArg (CommDGAlgCat.toZeroHomology closedOddDual)
      (Subtype.ext ((map_zero (algebraMap ℚ (DualNumber ℚ))).trans
        ((TrivSqZeroExt.inl_zero ℚ).symm.trans hr.symm)))⟩

/-- On the line of singularities of `ℚ[ε]` the conic closed sets are the empty set, the origin and
the line. -/
theorem isConicClosed_oddLine_iff {N : Set (PrimeSpectrum (SingularityRing closedOddDual))} :
    IsConicClosed N ↔ N = ∅ ∨ N = zeroSectionLocus closedOddDual ∨ N = Set.univ := by
  let H := CommDGAlgCat.zeroHomology closedOddDual
  let ξ : SingularityRing closedOddDual := SymmetricAlgebra.ι H _ (homClass derivationCycle)
  have hι (η : DegreeTwoClass closedOddDual) : SymmetricAlgebra.ι H _ η = valueAtEps η • ξ := by
    rw [← map_smul]
    exact congrArg _ (valueAtEps_bijective.1 (by
      rw [map_smul, valueAtEps_derivationClass, smul_eq_mul, mul_one]))
  have hunit {c : H} (hc : c ≠ 0) {I : Ideal (SingularityRing closedOddDual)} {f}
      (h : c • f ∈ I) : f ∈ I := by
    obtain ⟨b, hb⟩ := isField_zeroHomology.mul_inv_cancel hc
    rw [← one_smul H f, ← hb, mul_comm, mul_smul]
    exact Submodule.smul_of_tower_mem I b h
  refine ⟨fun h => ?_, ?_⟩
  · by_cases hN : ξ ∈ PrimeSpectrum.vanishingIdeal N
    · have hsub : N ⊆ zeroSectionLocus closedOddDual := by
        rintro q hq _ ⟨η, rfl⟩
        rw [SetLike.mem_coe, hι]
        exact Submodule.smul_of_tower_mem _ _ ((PrimeSpectrum.mem_vanishingIdeal _ _).1 hN q hq)
      have hle {q q' : PrimeSpectrum (SingularityRing closedOddDual)}
          (hq : q ∈ zeroSectionLocus closedOddDual) (hq' : q' ∈ zeroSectionLocus closedOddDual) :
          q.asIdeal ≤ q'.asIdeal := fun f hf => by
        have hs := sub_lift_zero_mem f
        have h0 : SymmetricAlgebra.lift (0 : DegreeTwoClass closedOddDual →ₗ[H] H) f = 0 := by
          by_contra hc
          refine q.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (hunit hc ?_))
          rw [← Algebra.algebraMap_eq_smul_one]
          simpa using sub_mem hf (Ideal.span_le.2 hq hs)
        rw [h0, map_zero, sub_zero] at hs
        exact Ideal.span_le.2 hq' hs
      obtain rfl | ⟨q, hq⟩ := N.eq_empty_or_nonempty
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (hsub.antisymm fun q' hq' => PrimeSpectrum.ext
          (le_antisymm (hle (hsub hq) hq') (hle hq' (hsub hq))) ▸ hq))
    · have hr : LinearMap.range (SymmetricAlgebra.ι H (DegreeTwoClass closedOddDual)) =
          Submodule.span H {ξ} := by
        refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).2 ⟨_, rfl⟩)
        rintro _ ⟨η, rfl⟩
        exact hι η ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self ξ)
      have hb : PrimeSpectrum.vanishingIdeal N ≤ ⊥ := by
        refine h.2.trans (Ideal.span_le.2 ?_)
        rintro f ⟨hf, p, hp⟩
        rw [degreePart, hr, Submodule.span_pow, Set.singleton_pow] at hp
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hp
        by_contra hc
        exact hN (PrimeSpectrum.isRadical_vanishingIdeal N
          ⟨p, hunit (fun h0 => hc (by rw [h0, zero_smul]; exact zero_mem _)) hf⟩)
      refine Or.inr (Or.inr ?_)
      rw [← h.1.closure_eq, ← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, le_bot_iff.1 hb]
      exact PrimeSpectrum.zeroLocus_bot
  · rintro (rfl | rfl | rfl)
    exacts [isConicClosed_empty, isConicClosed_zeroSectionLocus, isConicClosed_univ]

/-- Over `ℚ[ε]` the zero section is a conic closed set smaller than the line of singularities; some
ind-coherent sheaf has it as singular support, another one the whole line. -/
theorem exists_indSingularSupport_eq :
    IsConicClosed (zeroSectionLocus closedOddDual) ∧ zeroSectionLocus closedOddDual ≠ Set.univ ∧
      (∃ F : (indCoherentModules oddLine : SSet.{1}) _⦋0⦌,
        indSingularSupport F = zeroSectionLocus closedOddDual) ∧
      ∃ F : (indCoherentModules oddLine : SSet.{1}) _⦋0⦌, indSingularSupport F = Set.univ := by
  have hA := SemifreeModule.isCoherent_unit isCoherent_self
  exact ⟨isConicClosed_zeroSectionLocus,
    fun h => not_singularSupport_residueField_subset (h ▸ Set.subset_univ _),
    ⟨_, (indSingularSupport_eq _ (exists_isUniversalArrow_representedSheaf (R := oddLine)
      hA)).trans (singularSupport_free _ hA)⟩,
    ⟨_, (indSingularSupport_eq _ (exists_isUniversalArrow_representedSheaf (R := oddLine)
      isCoherent_residueField)).trans singularSupport_residueField⟩⟩

/-- Over `ℚ[ε]` every conic closed set is the singular support of an ind-coherent sheaf. -/
theorem exists_indSingularSupport_eq_of_isConicClosed
    {N : Set (PrimeSpectrum (SingularityRing closedOddDual))} (hN : IsConicClosed N) :
    ∃ F : (indCoherentModules oddLine : SSet.{1}) _⦋0⦌, indSingularSupport F = N := by
  obtain rfl | rfl | rfl := isConicClosed_oddLine_iff.1 hN
  · let Z : SemifreeModule closedOddDual.obj := SemifreeModule.free _ (PEmpty.elim : PEmpty.{1} → ℤ)
    have h0 (x : Z.toDGModule.carrier) : x = 0 := Finsupp.ext fun i : PEmpty => i.elim
    have hZ : Z.toDGModule.IsCoherent :=
      ⟨⟨0, 0, fun n _ x _ => by rw [h0 x]; exact zero_mem _⟩,
        fun n => ⟨∅, by simp, fun x _ => by rw [h0 x]; exact zero_mem _⟩⟩
    have : IsEmpty Z.basis := inferInstanceAs (IsEmpty PEmpty)
    exact ⟨_, (indSingularSupport_eq hZ (exists_isUniversalArrow_representedSheaf (R := oddLine)
      hZ)).trans (singularSupport_eq_empty Z)⟩
  · exact exists_indSingularSupport_eq.2.2.1
  · exact exists_indSingularSupport_eq.2.2.2

/-- Over `ℚ[ε]` the coherent modules have a Yoneda embedding in the ind-coherent ones, for which the
coherent sheaves supported in the zero section are the perfect ones.  The residue field is not
supported there, so that not all ind-coherent sheaves are. -/
theorem exists_supportedObjects_oddLine :
    ∃ (j : coherentModules oddLine ⟶ (indCoherentModules oddLine : SSet.{1}))
      (hy : InfinityFoundations.IsYonedaEmbedding (j ≫ (indCoherentModules oddLine).ι)),
      (∀ (P : SemifreeModule closedOddDual.obj) (hP : P.toDGModule.IsCoherent),
        coherentVertex (R := oddLine) P hP ∈
          supportedCoherentObjects j hy (zeroSectionLocus closedOddDual) ↔
            P.toDGModule.IsPerfect) ∧
        coherentVertex (R := oddLine) residueField isCoherent_residueField ∉
          supportedCoherentObjects j hy (zeroSectionLocus closedOddDual) ∧
        supportedObjects j hy (zeroSectionLocus closedOddDual) ≠ Set.univ := by
  obtain ⟨j, hy⟩ := (exists_isYonedaEmbedding_and_supportedObjects_eq oddLine).1
  obtain ⟨_, hR⟩ := isQuasiSmooth_closedOdd
  refine ⟨j, hy, fun P hP => mem_supportedCoherentObjects_zeroSectionLocus_iff hR hP, ?_,
    supportedObjects_ne_univ isCoherent_residueField not_singularSupport_residueField_subset⟩
  rw [mem_supportedCoherentObjects_iff]
  exact not_singularSupport_residueField_subset

end OddLine

section Torsion

open DGExamples MvPolynomial

instance : Fact (IsSemifree (CommDGAlgCat.ofAlgebra ℚ (MvPolynomial (Fin 1) ℚ))) :=
  ⟨isSemifree_ofAlgebra_mvPolynomial ℚ 1⟩

/-- The coordinate of the line, as a function on its singularities. -/
noncomputable abbrev coordinate : SingularityRing (polynomialDGAlgebra ℚ 1).1 :=
  algebraMap _ _ (CommDGAlgCat.toZeroHomology (polynomialDGAlgebra ℚ 1).1
    ⟨(X 0 : MvPolynomial (Fin 1) ℚ), CommDGAlgCat.mem_degreeZeroDeg_zero _, rfl⟩)

/-- The sums of quotients of `ℚ[t]` by powers of `t` have their support in the zeros of `t`. -/
theorem singularSupport_partialSum_subset (n : ℕ) :
    singularSupport (R := (polynomialDGAlgebra ℚ 1).1)
      (partialSum ℚ (fun i => (X 0 : MvPolynomial (Fin 1) ℚ) ^ i) n) ⊆
        PrimeSpectrum.zeroLocus {coordinate} := by
  intro x hx
  obtain ⟨s, hs⟩ := exists_prod_smul_eq_zero (k := ℚ)
    (fun i : Fin n => (X 0 : MvPolynomial (Fin 1) ℚ) ^ (i : ℕ)) (fun _ => Set.toFinite _)
    (DGModule.homId (partialSum ℚ (fun i => (X 0 : MvPolynomial (Fin 1) ℚ) ^ i) n).toDGModule)
  have h := Set.singleton_subset_iff.1 (singularSupport_subset_zeroLocus_algebraMap
    (R := polynomialDGAlgebra ℚ 1) _ (isCoherent_partialSum ℚ _ n) hs hx)
  refine Set.singleton_subset_iff.2 (x.isPrime.mem_of_pow_mem (∑ i ∈ s, (i : ℕ)) ?_)
  rw [← map_pow, ← map_pow]
  refine Eq.mpr (congrArg (fun a => algebraMap _ _ (CommDGAlgCat.toZeroHomology _ a) ∈ x.asIdeal)
    (Subtype.ext ?_)) h
  exact (Finset.prod_pow_eq_pow_sum s (fun i : Fin n => (i : ℕ)) (X 0)).symm

/-- **A torsion sheaf without a common exponent.**  The zeros of the coordinate `t` of the line are
conic closed.  Some ind-coherent sheaf has its singular support there, and for each `n` the sum of
the `ℚ[t] / t ^ i` with `i < n` is a retract of it. -/
theorem exists_indSingularSupport_subset_zeroLocus :
    IsConicClosed (PrimeSpectrum.zeroLocus {coordinate}) ∧
    ∃ F : (indCoherentModules (polynomialDGAlgebra ℚ 1) : SSet.{1}) _⦋0⦌,
      indSingularSupport F ⊆ PrimeSpectrum.zeroLocus {coordinate} ∧
        ∀ n, Nonempty (Retract (hoObj (representedSheaf (R := polynomialDGAlgebra ℚ 1)
          (isCoherent_partialSum ℚ (fun i => (X 0 : MvPolynomial (Fin 1) ℚ) ^ i) n)).1)
            (hoObj F.1)) := by
  obtain ⟨K, hK, p, c, hf, hc, hp, hr⟩ := exists_isColimitCocone_sequence
    (R := polynomialDGAlgebra ℚ 1) (coherentModuleObjects (polynomialDGAlgebra ℚ 1))
    (partialSums ℚ fun i => (X 0 : MvPolynomial (Fin 1) ℚ) ^ i)
  let F : (indCoherentModules (polynomialDGAlgebra ℚ 1) : SSet.{1}) _⦋0⦌ :=
    ⟨coconeApex c, (vertex_mem_fullSubcomplex_iff_pred _ _).2 fun S h₀ h =>
      h K hK p c hf hc fun a => h₀ _ (by
        obtain ⟨n, hn⟩ := hp a
        rw [hn]
        exact isRepresentable_partPresheaves fun _ => isCoherent_partialSum ℚ _ n)⟩
  have hN : IsConicClosed (PrimeSpectrum.zeroLocus {coordinate}) :=
    isConicClosed_zeroLocus _ fun f hf => ⟨0, by
      rw [Set.mem_singleton_iff.1 hf, degreePart, pow_zero, Submodule.one_eq_range]
      exact LinearMap.mem_range_self _ _⟩
  refine ⟨hN, F, Set.sInter_subset_of_mem ⟨hN, hasSingularSupportIn_of_isColimitCocone hK hf hc
    (fun a => ?_) rfl⟩, fun n => hr _ (partialSumCocone ℚ _ n) n (𝟙 _)
      ((Category.id_comp _).trans (InducedCategory.Hom.ext (partialSumMap_self ℚ _ n)))⟩
  obtain ⟨n, hn⟩ := hp a
  exact ⟨representedSheaf (isCoherent_partialSum ℚ _ n), hn.symm, (hasSingularSupportIn_iff hN _
    (exists_isUniversalArrow_representedSheaf _)).2 (singularSupport_partialSum_subset n)⟩

end Torsion

section Examples

/-- Over `ℤ` the generic point of the zero section is not conic closed: its ideal is homogeneous,
but it is not closed, having the closed point over `2` in its closure. -/
theorem not_isConicClosed_genericPoint :
    ¬ IsConicClosed {PrimeSpectrum.comap ((DGExamples.groundValue ℤ).comp
      (SymmetricAlgebra.lift (0 : DegreeTwoClass (groundAlgebra ℤ)
        →ₗ[CommDGAlgCat.zeroHomology (groundAlgebra ℤ)]
          CommDGAlgCat.zeroHomology (groundAlgebra ℤ))).toRingHom)
        ⟨⊥, Ideal.isPrime_bot⟩} := by
  intro h
  let φ := (DGExamples.groundValue ℤ).comp
    (SymmetricAlgebra.lift (0 : DegreeTwoClass (groundAlgebra ℤ)
      →ₗ[CommDGAlgCat.zeroHomology (groundAlgebra ℤ)]
        CommDGAlgCat.zeroHomology (groundAlgebra ℤ))).toRingHom
  let q : PrimeSpectrum ℤ := ⟨Ideal.span {2}, (Ideal.span_singleton_prime two_ne_zero).2
    (Int.prime_iff_natAbs_prime.2 (by simpa using Nat.prime_two))⟩
  have hq : PrimeSpectrum.comap φ q ∈ ({PrimeSpectrum.comap φ ⟨⊥, Ideal.isPrime_bot⟩} : Set _) := by
    rw [← h.1.closure_eq, ← specializes_iff_mem_closure,
      ← PrimeSpectrum.le_iff_specializes]
    exact Ideal.comap_mono bot_le
  have h2 : (2 : DG.SingularityRing (groundAlgebra ℤ)) ∈ (PrimeSpectrum.comap φ q).asIdeal := by
    show φ 2 ∈ Ideal.span {(2 : ℤ)}
    rw [map_ofNat]
    exact Ideal.mem_span_singleton_self _
  rw [Set.mem_singleton_iff.1 hq] at h2
  have h3 : φ 2 ∈ (⊥ : Ideal ℤ) := h2
  rw [map_ofNat, Ideal.mem_bot] at h3
  norm_num at h3

/-- Over `ℚ` the line is supported in the whole spectrum and not in the empty set. -/
theorem supportedCoherentObjects_ground
    {j : coherentModules groundModel ⟶ (indCoherentModules groundModel : SSet.{1})}
    {hy : InfinityFoundations.IsYonedaEmbedding (j ≫ (indCoherentModules groundModel).ι)} :
    coherentVertex groundLine isCoherent_groundLine ∉ supportedCoherentObjects j hy ∅ ∧
      coherentVertex groundLine isCoherent_groundLine ∈ supportedCoherentObjects j hy Set.univ :=
  ⟨notMem_supportedCoherentObjects_empty isCoherent_groundLine,
    (mem_supportedCoherentObjects_iff isCoherent_groundLine).2 (Set.subset_univ _)⟩

end Examples

end DerivedGeometry.PrescribedSupportSanity
