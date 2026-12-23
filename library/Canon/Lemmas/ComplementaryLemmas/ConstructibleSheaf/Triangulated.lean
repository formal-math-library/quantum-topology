import Canon.Lemmas.ComplementaryLemmas.ConstructibleSheaf.ClosedImmersion
import Canon.Lemmas.ComplementaryLemmas.ConstructibleSheaf.LocalSystems
import Canon.Lemmas.ClassicalLanglands.SixOperations.HomologyIn

/-!
# Constructible sheaves form a weak Serre subcategory

The constructible sheaves of vector spaces on the complex points of a scheme are closed under
kernels, cokernels and extensions. So the complexes with constructible cohomology sheaves form a
triangulated subcategory: they are closed under shifts, and with two vertices of a distinguished
triangle they contain the third.

## Main results

* `ComplementaryLemmas.isTriangulated_constructibleComplexes`
-/

universe w

open CategoryTheory Limits TopologicalSpace TopCat.Sheaf.Microlocal MicrolocalSheaf
  AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

namespace ComplementaryLemmas

variable {X : Scheme.{0}} {s : X ⟶ Spec (.of ℂ)} {k : Type} [Field k]
  {F G : (TopCat.of (ComplexPoints X s)).Sheaf (ModuleCat.{0} k)}

/-- Two constructible sheaves are local systems along the pieces of one partition. -/
theorem exists_common_partition (hF : IsConstructibleSheaf s F) (hG : IsConstructibleSheaf s G) :
    ∃ (ι : Type) (_ : Finite ι) (S : ι → Set X), (∀ i, IsLocallyClosed (S i)) ∧
      (Pairwise fun i j => Disjoint (S i) (S j)) ∧ ⋃ i, S i = Set.univ ∧
        ∀ i, F.IsLocalSystemOn (analyticPreimage s (S i)) ∧
          G.IsLocalSystemOn (analyticPreimage s (S i)) := by
  obtain ⟨ι, hι, S, hS, hd, hu, hF⟩ := hF
  obtain ⟨κ, hκ, T, hT, hd', hu', hG⟩ := hG
  refine ⟨ι × κ, inferInstance, fun i ↦ S i.1 ∩ T i.2, fun i ↦ (hS i.1).inter (hT i.2),
    fun i j hij ↦ ?_, ?_, fun i ↦ ⟨isLocalSystemOn_mono (fun p hp x ↦ (hp x).1) (hF i.1),
      isLocalSystemOn_mono (fun p hp x ↦ (hp x).2) (hG i.2)⟩⟩
  · by_cases h : i.1 = j.1
    · exact (hd' fun h' ↦ hij (Prod.ext h h')).mono Set.inter_subset_right Set.inter_subset_right
    · exact (hd h).mono Set.inter_subset_left Set.inter_subset_left
  · refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hu.symm.subset (Set.mem_univ x))
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hu'.symm.subset (Set.mem_univ x))
    exact Set.mem_iUnion.2 ⟨(i, j), hi, hj⟩

/-- The kernel of a map of constructible sheaves is constructible. -/
theorem isConstructibleSheaf_kernel (f : F ⟶ G) (hF : IsConstructibleSheaf s F)
    (hG : IsConstructibleSheaf s G) : IsConstructibleSheaf s (kernel f) := by
  obtain ⟨ι, hι, S, hS, hd, hu, h⟩ := exists_common_partition hF hG
  exact ⟨ι, hι, S, hS, hd, hu, fun i ↦ (localSystems k _).prop_of_iso
    (PreservesKernel.iso (TopCat.Sheaf.pullback (ModuleCat.{0} k) (subspaceInclusion _)) f).symm
      (localSystems_kernel _ (h i).1 (h i).2)⟩

/-- The cokernel of a map of constructible sheaves is constructible. -/
theorem isConstructibleSheaf_cokernel (f : F ⟶ G) (hF : IsConstructibleSheaf s F)
    (hG : IsConstructibleSheaf s G) : IsConstructibleSheaf s (cokernel f) := by
  obtain ⟨ι, hι, S, hS, hd, hu, h⟩ := exists_common_partition hF hG
  exact ⟨ι, hι, S, hS, hd, hu, fun i ↦ (localSystems k _).prop_of_iso
    (PreservesCokernel.iso (TopCat.Sheaf.pullback (ModuleCat.{0} k) (subspaceInclusion _)) f).symm
      (localSystems_cokernel _ (h i).1 (h i).2)⟩

/-- An extension of constructible sheaves is constructible. -/
theorem isConstructibleSheaf_of_shortExact
    {S : ShortComplex ((TopCat.of (ComplexPoints X s)).Sheaf (ModuleCat.{0} k))}
    (hS : S.ShortExact) (h₁ : IsConstructibleSheaf s S.X₁) (h₃ : IsConstructibleSheaf s S.X₃) :
    IsConstructibleSheaf s S.X₂ := by
  obtain ⟨ι, hι, T, hT, hd, hu, h⟩ := exists_common_partition h₁ h₃
  exact ⟨ι, hι, T, hT, hd, hu, fun i ↦ localSystems_of_shortExact
    (hS.map_of_exact (TopCat.Sheaf.pullback (ModuleCat.{0} k) (subspaceInclusion _)))
      (h i).1 (h i).2⟩

/-- The zero sheaf is constructible. -/
theorem isConstructibleSheaf_of_isZero (h : IsZero F) : IsConstructibleSheaf s F :=
  ⟨Unit, inferInstance, fun _ ↦ Set.univ, fun _ ↦ isClosed_univ.isLocallyClosed,
    fun _ _ hij ↦ (hij rfl).elim, Set.iUnion_const _, fun _ ↦
      isLocalSystemOn_of_isZero_stalk fun x _ ↦ (moduleStalk k x).map_isZero h⟩

variable (s k) in
/-- The constructible sheaves. -/
def constructibleSheaves :
    ObjectProperty ((TopCat.of (ComplexPoints X s)).Sheaf (ModuleCat.{0} k)) :=
  IsConstructibleSheaf s

instance : (constructibleSheaves s k).IsClosedUnderIsomorphisms where
  of_iso e h := isConstructibleSheaf_of_iso e h

instance : (constructibleSheaves s k).ContainsZero where
  exists_zero := ⟨_, isZero_zero _, isConstructibleSheaf_of_isZero (isZero_zero _)⟩

instance : (constructibleSheaves s k).IsClosedUnderKernels where
  kernels_le := by
    rintro _ ⟨f, c, hc, hF, hG⟩
    exact isConstructibleSheaf_of_iso ((kernelIsKernel f).conePointUniqueUpToIso hc)
      (isConstructibleSheaf_kernel f hF hG)

instance : (constructibleSheaves s k).IsClosedUnderCokernels where
  cokernels_le := by
    rintro _ ⟨f, c, hc, hF, hG⟩
    exact isConstructibleSheaf_of_iso ((cokernelIsCokernel f).coconePointUniqueUpToIso hc)
      (isConstructibleSheaf_cokernel f hF hG)

instance : (constructibleSheaves s k).IsClosedUnderExtensions where
  prop_X₂_of_shortExact hS h₁ h₃ := isConstructibleSheaf_of_shortExact hS h₁ h₃

variable [HasDerivedCategory.{w} ((TopCat.of (ComplexPoints X s)).Sheaf (ModuleCat.{0} k))]

instance isClosedUnderIsomorphisms_constructibleComplexes :
    (constructibleComplexes s k).IsClosedUnderIsomorphisms :=
  inferInstanceAs (DerivedCategory.homologyIn (constructibleSheaves s k)).IsClosedUnderIsomorphisms

/-- The complexes with constructible cohomology sheaves form a triangulated subcategory. -/
instance isTriangulated_constructibleComplexes : (constructibleComplexes s k).IsTriangulated :=
  inferInstanceAs (DerivedCategory.homologyIn (constructibleSheaves s k)).IsTriangulated

end ComplementaryLemmas
