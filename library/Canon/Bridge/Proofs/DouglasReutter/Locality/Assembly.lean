/-
The labelled sums of bistellar equivalent triangulations agree.
-/
import Canon.Bridge.Proofs.DouglasReutter.Locality.Triangulated
import Canon.Bridge.Proofs.DouglasReutter.Representatives.ChoiceIndependence

/-!
# Labelled sums of bistellar equivalent triangulations

Given the three local identities and the invariance under exchanges of consecutive numbers, the
labelled sum of a singular combinatorial 4-manifold does not depend on the complete choice of
representatives, as starrings keep it, and so bistellar equivalent oriented triangulations have
the same sum for any two skeletons.

* `DouglasReutter.Locality.hasValue_complexSum`: all complete choices give one value.
* `DouglasReutter.Locality.complexSum_eq_of_isOrientedBistellarEquivalent`: the sums of the two
  triangulations.
-/

open Canon Canon.Pachner DouglasReutter.SingularPachner Function

namespace DouglasReutter.Locality

open CategoryTheory Bicategory SemistrictMonoidal
open PreAbstractSimplicialComplex (IsSingularCombinatorialManifold)

universe w' w v u u₁ u₂

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B}
  {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k]
  {h : M.IsPrefusion k} {P : M.PlanarPivotal} {S' : Pivotal P}

/-- **All complete choices give the same sum.** -/
theorem hasValue_complexSum (hI : HasLocalIdentities h S')
    (hT : IsTranspositionInvariant h S') {x : OrientedComplex} {g : Fin x.1 → ℕ}
    {F : Finset (Finset ℕ)} {S : Finset ℕ} {σ : Finset ℕ → ℤˣ} (hr : IsReading x g F S σ)
    {ω : Palette M} {R : Choice ω ℕ} (hR : R.IsComplete) (f₀ : Finset ℕ → Label ω k) :
    HasValue h S' x g (complexSum h S' R σ (facesOf F S) f₀) := by
  intro F' S₁ σ' hr' ρ R' hR' f₁
  obtain ⟨rfl, rfl⟩ := withPoints_inj hr'.good.card_eq hr.good.card_eq hr'.apart hr.apart
    (hr'.faces.trans hr.faces.symm)
  have hsame : ∀ f ∈ F', σ' f = σ f := fun f hf => by
    set t := f.orderEmbOfFin (hr.good.card_eq f hf)
    have ht : Finset.univ.image t = f := Finset.image_orderEmbOfFin_univ _ _
    have e := (hr'.chain t).1 ⟨t.injective, ht.symm ▸ hf⟩
    rw [(hr.chain t).1 ⟨t.injective, ht.symm ▸ hf⟩, ht, Units.val_inj] at e
    exact (mul_left_cancel e).symm
  refine (complexSum_congr_sign h S' R' (fun s hs h5 => hsame s ?_) f₁).trans ?_
  · obtain ⟨f, hf, hsf⟩ := exists_subset_of_mem_facesOf hs (by omega)
    rwa [Finset.eq_of_subset_of_card_le hsf (by rw [hr.good.card_eq f hf, h5])]
  exact complexSum_eq_of_starFacets_invariant h S' S₁
    (fun ρ' Q hQ G τ u v w hG hτ hS huv hw hwS hedge =>
      complexSum_starFacets h S' hI hT hQ hG hτ hS huv hw hwS hedge)
    hr'.good hr.coherent hr'.apart hR' hR f₁ f₀

variable (h) in
omit [IsAlgClosed k] in
/-- A skeleton has labels. -/
theorem nonempty_label_ofSkeleton (Ω : Skeleton M) :
    Nonempty (Label (ofSkeleton h Ω) k) :=
  let ⟨X, ⟨hX, _⟩, _⟩ := Ω.existsUnique_obj _ h.isSimple_tensorUnit
  ⟨.inl ⟨X, hX⟩⟩

/-- **Bistellar equivalent oriented triangulations of singular combinatorial 4-manifolds have
the same labelled sums**, for any two skeletons. -/
theorem complexSum_eq_of_isOrientedBistellarEquivalent (hI : HasLocalIdentities h S')
    (hT : IsTranspositionInvariant h S') {X : Type u₁} [TopologicalSpace X] {Y : Type u₂}
    [TopologicalSpace Y] {T : TriangulationB X} {T' : TriangulationB Y}
    (hm : IsSingularCombinatorialManifold T.complex.toPreAbstractSimplicialComplex 4)
    (hm' : IsSingularCombinatorialManifold T'.complex.toPreAbstractSimplicialComplex 4)
    {o : T.Orientation 4} {o' : T'.Orientation 4}
    (he : TriangulationB.IsOrientedBistellarEquivalent o o') (Ω Ω' : Skeleton M)
    {σ : Finset (Fin T.numVertices) → ℤˣ} (hσ : ∀ s : T.Simplex 4, σ s.1 = o.sign s)
    {σ' : Finset (Fin T'.numVertices) → ℤˣ} (hσ' : ∀ s : T'.Simplex 4, σ' s.1 = o'.sign s)
    {D : Finset (Finset (Fin T.numVertices))} (hD : ∀ s, s ∈ D ↔ s ∈ T.complex.faces)
    {D' : Finset (Finset (Fin T'.numVertices))} (hD' : ∀ s, s ∈ D' ↔ s ∈ T'.complex.faces)
    (f₀ : Finset (Fin T.numVertices) → Label (ofSkeleton h Ω) k)
    (f₁ : Finset (Fin T'.numVertices) → Label (ofSkeleton h Ω') k) :
    complexSum h S' (full (ofSkeleton h Ω) _) σ D f₀ =
      complexSum h S' (full (ofSkeleton h Ω') _) σ' D' f₁ := by
  obtain ⟨F, S, τ, hr⟩ := exists_isReading_of_triangulation hm o
  obtain ⟨F', S₁, τ', hr'⟩ := exists_isReading_of_triangulation hm' o'
  obtain ⟨l⟩ := nonempty_label_ofSkeleton h Ω
  obtain ⟨l'⟩ := nonempty_label_ofSkeleton h Ω'
  have lower : ∀ {n : ℕ} {K : AbstractSimplicialComplex (Fin n)} {D : Finset (Finset (Fin n))},
      (∀ s, s ∈ D ↔ s ∈ K.faces) → ∀ s ∈ D, ∀ t ⊆ s, 2 ≤ t.card → t.card ≤ 4 → t ∈ D :=
    fun {_ K _} hD s hs t ht h2 _ =>
      (hD t).2 ((K.isRelLowerSet_faces ((hD s).1 hs)).2 ht (Finset.card_pos.1 (by omega)))
  have hv := hasValue_complexSum hI hT hr
    (isComplete_full_ofSkeleton (V := ℕ) h Ω) fun _ => l
  have hv' := hv.of_reflTransGen hI hT
    (hasSphereVertexLinks_of_isSingularCombinatorialManifold hm) he
    F' S₁ τ' hr' _ _ (isComplete_full_ofSkeleton h Ω') fun _ => l'
  rw [hr.complexSum_eq h S' _ hσ hD, hr'.complexSum_eq h S' _ hσ' hD'] at hv'
  rw [complexSum_eq_of_lower h S' _ (lower hD) f₀ fun _ => l,
    complexSum_eq_of_lower h S' _ (lower hD') f₁ fun _ => l']
  exact hv'.symm

end DouglasReutter.Locality
