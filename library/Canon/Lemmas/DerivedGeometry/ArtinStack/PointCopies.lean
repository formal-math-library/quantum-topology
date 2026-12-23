import Canon.DerivedGeometry.Atlas
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.SchemePointsSheaf
import Canon.Lemmas.FurtherNotions.DerivedSchemes.DoubledLine
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight

/-!
# Disjoint unions of copies of the point

A map from an affine scheme to the disjoint union of copies of the point, one for each element of a
set `I`, decomposes the affine scheme into open and closed parts with indices in `I`, of which
finitely many are not empty.  It is given by a finite family of orthogonal idempotents with sum one.

## Main definitions and results

* `DerivedGeometry.pointCopies k I`: the disjoint union.
* `DerivedGeometry.isDerivedStack_pointCopies`, `DerivedGeometry.hasAffineDiagonal_pointCopies`: it
  is a derived stack with affine diagonal.
* `DerivedGeometry.isZariskiOpen_oneCopy`, `DerivedGeometry.exists_mem_oneCopy`: the copies are
  Zariski opens that cover it.
* `DerivedGeometry.exists_finset_of_isJointlySurjective`: an affine over it reaches finitely many
  copies.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat
open scoped TensorProduct

noncomputable section

namespace DerivedGeometry

/-- Maps of rings commute with the sums of finite families. -/
theorem sum_mapRange {I R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (f : I →₀ R) :
    (f.mapRange φ (map_zero φ)).sum (fun _ r ↦ r) = φ (f.sum fun _ r ↦ r) := by
  rw [Finsupp.sum_mapRange_index fun _ ↦ rfl, Finsupp.sum, Finsupp.sum, map_sum]

/-- A finite family of elements is a *decomposition* of the ring if its members are orthogonal
idempotents with sum one. -/
def IsDecomposition {I R : Type*} [CommRing R] (f : I →₀ R) : Prop :=
  OrthogonalIdempotents f ∧ f.sum (fun _ r ↦ r) = 1

namespace IsDecomposition

variable {I R S : Type*} [CommRing R] [CommRing S] {f g : I →₀ R}

theorem map (hf : IsDecomposition f) (φ : R →+* S) :
    IsDecomposition (f.mapRange φ (map_zero φ)) :=
  ⟨hf.1.map φ, (sum_mapRange φ f).trans ((congrArg φ hf.2).trans (map_one φ))⟩

/-- Two decompositions agree when the sum of the products of their members is a unit. -/
theorem eq_iff (hf : IsDecomposition f) (hg : IsDecomposition g) :
    f = g ↔ IsUnit (f.sum fun i r ↦ r * g i) := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ Finsupp.ext fun i ↦ h.mul_right_cancel ?_⟩
  · subst h
    rw [show (f.sum fun i r ↦ r * f i) = f.sum fun _ r ↦ r from
      Finset.sum_congr rfl fun i _ ↦ hf.1.idem i, hf.2]
    exact isUnit_one
  · simp only [Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_assoc, hf.1.mul_eq, mul_left_comm, hg.1.mul_eq]
    split_ifs with h
    · rw [h]
    · rw [zero_mul, mul_zero]

/-- The decomposition with one part. -/
theorem single (i : I) : IsDecomposition (Finsupp.single i (1 : R)) := by
  classical
  refine ⟨⟨fun j ↦ ?_, fun j l h ↦ ?_⟩, Finsupp.sum_single_index rfl⟩
  · rw [Finsupp.single_apply]
    split_ifs
    exacts [.one, .zero]
  · rcases eq_or_ne i j with rfl | hj
    · rw [Finsupp.single_eq_of_ne h.symm, mul_zero]
    · rw [Finsupp.single_eq_of_ne hj.symm, zero_mul]

/-- A decomposition has one part exactly when this is a unit. -/
theorem eq_single_iff (hf : IsDecomposition f) (i : I) :
    f = Finsupp.single i 1 ↔ IsUnit (f i) := by
  rw [eq_comm, (single i).eq_iff hf, Finsupp.sum_single_index (zero_mul _), one_mul]

end IsDecomposition

variable (k : Type u) [CommRing k] (I : Type (u + 1))

/-- The decompositions of an algebra with indices in `I`, that is, the maps from its spectrum to the
disjoint union of copies of the point. -/
def decompositions : CommAlgCat.{u} k ⥤ Type (u + 1) where
  obj R := {f : I →₀ R // IsDecomposition f}
  map φ := ↾fun f ↦ ⟨f.1.mapRange φ.hom (map_zero φ.hom), f.2.map φ.hom.toRingHom⟩
  map_id _ := by
    ext
    rfl
  map_comp _ _ := by
    ext
    rfl

variable {k I}

theorem decompositions_map_apply {R S : CommAlgCat.{u} k} (φ : R ⟶ S)
    (f : (decompositions k I).obj R) (i : I) :
    ((decompositions k I).map φ f).1 i = φ.hom (f.1 i) :=
  rfl

/-- Decompositions of a product of algebras are pairs of decompositions. -/
theorem preservesFiniteAlgebraProducts_decompositions :
    PreservesFiniteAlgebraProducts (decompositions k I) := by
  refine preservesFiniteAlgebraProducts_of_pairs _ (fun A hA ↦ ?_) fun A B ↦ ⟨fun f g h ↦ ?_, ?_⟩
  · have : Subsingleton (I →₀ A) := ⟨fun _ _ ↦ Finsupp.ext fun _ ↦ Subsingleton.elim _ _⟩
    exact ⟨{ default := ⟨0, ⟨fun _ ↦ Subsingleton.elim _ _, fun _ _ _ ↦ Subsingleton.elim _ _⟩,
               Subsingleton.elim _ _⟩
             uniq := fun _ ↦ Subtype.ext (Subsingleton.elim _ _) }⟩
  · exact Subtype.ext (Finsupp.ext fun i ↦ Prod.ext
      (DFunLike.congr_fun (congrArg (fun p ↦ p.1.1) h) i)
      (DFunLike.congr_fun (congrArg (fun p ↦ p.2.1) h) i))
  · rintro ⟨f, g⟩
    let h : I →₀ A × B := Finsupp.zipWith Prod.mk rfl f.1 g.1
    have h₁ : h.mapRange (RingHom.fst A B) (map_zero _) = f.1 := Finsupp.ext fun _ ↦ rfl
    have h₂ : h.mapRange (RingHom.snd A B) (map_zero _) = g.1 := Finsupp.ext fun _ ↦ rfl
    exact ⟨⟨h, ⟨fun i ↦ Prod.ext (f.2.1.idem i) (g.2.1.idem i), fun _ _ hij ↦
        Prod.ext (f.2.1.ortho hij) (g.2.1.ortho hij)⟩, Prod.ext
          ((sum_mapRange (RingHom.fst A B) h).symm.trans (h₁ ▸ f.2.2))
          ((sum_mapRange (RingHom.snd A B) h).symm.trans (h₂ ▸ g.2.2))⟩,
      Prod.ext (Subtype.ext h₁) (Subtype.ext h₂)⟩

/-- An element of an étale covering comes from the covered algebra if its images agree. -/
theorem exists_conerveAugmentation_eq {G : AugmentedSimplexCategory ⥤ CommAlgCat.{u} k}
    (hG : IsEtaleConerve G) (a : G.obj (WithInitial.of ⦋0⦌))
    (ha : (G.map (WithInitial.incl.map (SimplexCategory.δ 0))).hom a =
      (G.map (WithInitial.incl.map (SimplexCategory.δ 1))).hom a) :
    ∃ r, (conerveAugmentation G).hom r = a := by
  let A := G.obj WithInitial.star
  let B := G.obj (WithInitial.of ⦋0⦌)
  let φ : A →ₐ[k] B := (conerveAugmentation G).hom
  let _ := φ.toRingHom.toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq fun r ↦ (φ.commutes r).symm
  have : Module.FaithfullyFlat A B := hG.faithfullyFlat
  let g : Fin 2 → (B ⟶ CommAlgCat.of k (B ⊗[A] B)) := ![
    CommAlgCat.ofHom Algebra.TensorProduct.includeLeft,
    CommAlgCat.ofHom (Algebra.TensorProduct.includeRight.restrictScalars k)]
  have hg : ∀ i, conerveAugmentation G ≫ g i =
      CommAlgCat.ofHom (IsScalarTower.toAlgHom k A (B ⊗[A] B)) := fun i ↦ by
    ext x
    fin_cases i
    · exact (Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] B).commutes x
    · exact (Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B).commutes x
  obtain ⟨h, hh, -⟩ := hG.existsUnique_desc 1 _ g fun i j ↦ (hg i).trans (hg j).symm
  have h₀ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 :=
    SimplexCategory.Hom.ext_zero_left _ _
  have h₁ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0 :=
    SimplexCategory.Hom.ext_zero_left _ _
  have key : (g 0).hom a = (g 1).hom a := by
    rw [← hh 0, ← hh 1, h₀, h₁]
    exact congrArg h.hom ha.symm
  exact (Algebra.IsEffective.of_faithfullyFlat A B a).1 (sub_eq_zero.2 key)

/-- Decompositions satisfy descent along étale coverings. -/
theorem existsUnique_decompositions {G : AugmentedSimplexCategory ⥤ CommAlgCat.{u} k}
    (hG : IsEtaleConerve G) (a : (decompositions k I).obj (G.obj (WithInitial.of ⦋0⦌)))
    (ha : (decompositions k I).map (G.map (WithInitial.incl.map (SimplexCategory.δ 0))) a =
      (decompositions k I).map (G.map (WithInitial.incl.map (SimplexCategory.δ 1))) a) :
    ∃! x, (decompositions k I).map (conerveAugmentation G) x = a := by
  let φ := (conerveAugmentation G).hom.toRingHom
  have hi : Function.Injective φ := RingHom.FaithfullyFlat.injective hG.faithfullyFlat
  choose r hr using fun i ↦ exists_conerveAugmentation_eq hG (a.1 i)
    (DFunLike.congr_fun (congrArg Subtype.val ha) i)
  let f : I →₀ G.obj WithInitial.star := ⟨a.1.support, r, fun i ↦ by
    rw [Finsupp.mem_support_iff, ← hr]
    exact map_ne_zero_iff φ hi⟩
  have hf : f.mapRange φ (map_zero φ) = a.1 := Finsupp.ext hr
  refine ⟨⟨f, (OrthogonalIdempotents.map_injective_iff φ hi).1 ?_, hi ?_⟩, Subtype.ext hf,
    fun g hg ↦ Subtype.ext (Finsupp.ext fun i ↦
      hi ((DFunLike.congr_fun (congrArg Subtype.val hg) i).trans (hr i).symm))⟩
  · exact (show φ ∘ f = a.1 from funext hr) ▸ a.2.1
  · exact (sum_mapRange φ f).symm.trans ((hf ▸ a.2.2).trans (map_one φ).symm)

variable (k I)

/-- The disjoint union of copies of the point, one for each element of `I`. -/
abbrev pointCopies : Prestack k :=
  FurtherNotions.elementsPrestack (decompositions k I)

theorem isDerivedStack_pointCopies : IsDerivedStack (pointCopies k I).obj :=
  isDerivedStack_nerveElements (areNaturallyEquivalent_refl _)
    preservesFiniteAlgebraProducts_decompositions fun _ hG ↦ existsUnique_decompositions hG

/-- An element becomes a unit exactly when the map of spectra goes into its basic open. -/
theorem isUnit_apply_iff {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (r : R) :
    IsUnit (φ r) ↔ ∀ q, PrimeSpectrum.comap φ q ∈ PrimeSpectrum.basicOpen r := by
  refine ⟨fun h q hq ↦ q.2.ne_top (Ideal.eq_top_of_isUnit_mem _ hq h), fun h ↦ ?_⟩
  by_contra hn
  obtain ⟨m, hm, hr⟩ := exists_max_ideal_of_mem_nonunits hn
  exact h ⟨m, hm.isPrime⟩ hr

/-- Two maps to copies of the point agree on an open and closed part, so the diagonal is affine. -/
theorem hasAffineDiagonal_pointCopies [Algebra ℚ k] : HasAffineDiagonal (pointCopies k I).proj := by
  refine FurtherNotions.hasAffineDiagonal_of_etale fun R a b ↦ ?_
  obtain ⟨R', φ, hφ, he, h⟩ := FurtherNotions.exists_etale_of_isAffineOpen R
    (AlgebraicGeometry.IsAffineOpen.Spec_basicOpen (a.1.sum fun i r ↦ r * b.1 i))
  refine ⟨R', φ, hφ, he, fun S ψ ↦ Iff.trans ?_ (h S ψ)⟩
  refine Subtype.ext_iff.trans ((IsDecomposition.eq_iff (a.2.map ψ.hom.toRingHom)
    (b.2.map ψ.hom.toRingHom)).trans (Iff.trans (iff_of_eq (congrArg IsUnit ?_))
      (isUnit_apply_iff ψ.hom.toRingHom _)))
  rw [Finsupp.sum_mapRange_index fun _ ↦ zero_mul _, Finsupp.sum, Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (map_mul ψ.hom.toRingHom _ _).symm

variable {I}

/-- The decomposition with one part, which is the map to one of the copies. -/
def oneCopy (i : I) (R : CommAlgCat.{u} k) : (decompositions k I).obj R :=
  ⟨Finsupp.single i 1, .single i⟩

theorem map_oneCopy (i : I) ⦃R S : CommAlgCat.{u} k⦄ (φ : R ⟶ S) :
    (decompositions k I).map φ (oneCopy k i R) = oneCopy k i S :=
  Subtype.ext ((Finsupp.mapRange_single (hf := map_zero φ.hom)).trans
    (congrArg _ (map_one φ.hom)))

/-- Each of the copies is a Zariski open. -/
theorem isZariskiOpen_oneCopy (i : I) : IsZariskiOpen (animatedAlgebras.piZero k)
    (pointCopies k I).proj (FurtherNotions.elementsIn fun R ↦ {oneCopy k i R}) :=
  FurtherNotions.isZariskiOpen_elementsIn fun _ a ↦ ⟨PrimeSpectrum.basicOpen (a.1 i), fun _ φ ↦
    Subtype.ext_iff.trans (((a.2.map φ.hom.toRingHom).eq_single_iff i).trans
      ((isUnit_apply_iff φ.hom.toRingHom _).trans Set.range_subset_iff.symm))⟩

/-- Every point over a field lies in one of the copies. -/
theorem exists_mem_oneCopy {x : (pointCopies k I).points _⦋0⦌}
    (hx : IsField (pointRing (animatedAlgebras.piZero k) (pointCopies k I).proj x)) :
    ∃ i, x ∈ FurtherNotions.elementsIn fun R ↦ {oneCopy k i R} := by
  let f := FurtherNotions.elementAt x
  obtain ⟨i, hi⟩ : ∃ i, f.1 i ≠ 0 := by
    by_contra! h
    obtain ⟨a, b, hab⟩ := hx.exists_pair_ne
    refine hab (eq_of_zero_eq_one (Eq.trans ?_ f.2.2) a b)
    rw [show f.1 = 0 from Finsupp.ext h, Finsupp.sum_zero_index]
  obtain ⟨b, hb⟩ := hx.mul_inv_cancel hi
  exact ⟨i, Subtype.ext ((f.2.eq_single_iff i).2 (.of_mul_eq_one b hb))⟩

/-- **A family of affines that covers the copies of the point reaches each of them**, each affine
only finitely many. -/
theorem exists_finset_of_isJointlySurjective [Nontrivial k] {ι : Type (u + 1)}
    {v : ι → (pointCopies k I).points _⦋0⦌}
    (hv : IsJointlySurjective (animatedAlgebras.piZero k) (pointCopies k I).proj v) :
    ∃ s : ι → Finset I, ∀ i, ∃ m, i ∈ s m := by
  refine ⟨fun m ↦ (FurtherNotions.elementAt (v m)).1.support, fun i ↦ ?_⟩
  let y := FurtherNotions.classicalPoint (oneCopy k i (CommAlgCat.of k k))
  have hy : FurtherNotions.elementAt y.pt = oneCopy k i _ :=
    (FurtherNotions.classicalPoint_mem_elementsIn (P := fun R ↦ {oneCopy k i R})
      (fun _ _ φ _ h ↦ h ▸ map_oneCopy k i φ) _).2 rfl
  have : Nontrivial (pointRing (animatedAlgebras.piZero k) (pointCopies k I).proj y.pt) :=
    (CommAlgCat.algEquivOfIso (B := CommAlgCat.of k k) y.ringIso).toEquiv.nontrivial
  obtain ⟨m, z, e, d, q, -⟩ := hv y.pt Classical.ofNonempty
  refine ⟨m, Finsupp.mem_support_iff.2 fun h ↦ q.2.one_notMem ?_⟩
  have h₀ : (FurtherNotions.elementAt z).1 i = 0 := by
    rw [← FurtherNotions.map_elementAt d, decompositions_map_apply, h, map_zero]
  have h₁ : (FurtherNotions.elementAt z).1 i = 1 := by
    rw [← FurtherNotions.map_elementAt e, hy, map_oneCopy]
    exact Finsupp.single_eq_same
  exact h₁ ▸ h₀ ▸ q.1.zero_mem

end DerivedGeometry
