import Canon.Lemmas.ClassicalLanglands.DiscInclusion.Algebraisation
import Canon.Lemmas.ClassicalLanglands.DiscInclusion.BaseChange
import Canon.Lemmas.ClassicalLanglands.PuncturedDiscBaseChange

/-!
# The inclusion of the affine disc

Over an affine test scheme the inclusions of the neighbourhoods of the graphs in `X ×_B S` extend
to one map from the affine disc when `X ×_B S` has projective chart data, and to at most one when
`X` is separated. The inclusion commutes with change of test scheme, and the inverse image of the
complement of the graphs is the punctured disc.

## Main results

* `ClassicalLanglands.exists_isDiscInclusion`
* `ClassicalLanglands.IsDiscInclusion.unique`
* `ClassicalLanglands.IsDiscInclusion.affineDiscMap_comp`
* `ClassicalLanglands.IsDiscInclusion.preimage_compl_support`
-/

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace ClassicalLanglands

variable {B : Scheme.{u}} {X S S' : Over B} {ι : Type v} [Fintype ι] {x : ι → (S ⟶ X)}

/-- A family of functions on the neighbourhoods compatible with the successor inclusions comes
from the disc. -/
theorem exists_discRestrict_eq (x : ι → (S ⟶ X))
    (σ : ∀ n, Γ((graphsNeighbourhood x).obj n, ⊤))
    (hσ : ∀ n, ((graphsNeighbourhood x).map (homOfLE n.le_succ)).appTop (σ (n + 1)) = σ n) :
    ∃ r, ∀ n, discRestrict x n r = σ n := by
  have key : ∀ m n (h : m ≤ n), ((graphsNeighbourhood x).map (homOfLE h)).appTop (σ n) = σ m := by
    intro m n h
    induction n, h using Nat.le_induction with
    | base =>
      rw [show homOfLE (le_refl m) = 𝟙 m from Subsingleton.elim _ _, CategoryTheory.Functor.map_id]
      rfl
    | succ n h ih =>
      rw [show homOfLE (Nat.le_succ_of_le h) = homOfLE h ≫ homOfLE n.le_succ from
        Subsingleton.elim _ _, Functor.map_comp, Scheme.Hom.comp_appTop,
        ConcreteCategory.comp_apply, hσ, ih]
  obtain ⟨r, hr⟩ := exists_π_discRing_eq x
    ⟨fun j => σ j.unop, fun {i j} f => key j.unop i.unop (leOfHom f.unop)⟩
  exact ⟨r, fun n => hr (op n)⟩

variable [IsAffine S.left]

omit [IsAffine S.left] in
/-- A neighbourhood maps to the disc by restriction of functions. -/
theorem appTop_neighbourhoodToDisc (x : ι → (S ⟶ X)) (n : ℕ) :
    (neighbourhoodToDisc x n).appTop = (Scheme.ΓSpecIso (discRing x)).hom ≫
      limit.π ((graphsNeighbourhood x).op ⋙ Scheme.Γ) (op n) := by
  exact (Scheme.Hom.comp_appTop _ _).trans
    ((congrArg (_ ≫ ·) (Scheme.toSpecΓ_appTop ((graphsNeighbourhood x).obj n))).trans
      (Scheme.ΓSpecIso_naturality (limit.π ((graphsNeighbourhood x).op ⋙ Scheme.Γ) (op n))))

omit [IsAffine S.left] in
/-- The restrictions to the neighbourhoods commute with change of test scheme. -/
theorem neighbourhoodToDisc_affineDiscMap (a : S' ⟶ S) [IsAffineHom a.left] (x : ι → (S ⟶ X))
    (n : ℕ) : neighbourhoodToDisc (fun i ↦ a ≫ x i) n ≫ affineDiscMap a x =
      (graphsNeighbourhoodMap a x).app n ≫ neighbourhoodToDisc x n := by
  have w : discRingMap a x ≫
      limit.π ((graphsNeighbourhood fun i ↦ a ≫ x i).op ⋙ Scheme.Γ) (op n) =
      limit.π ((graphsNeighbourhood x).op ⋙ Scheme.Γ) (op n) ≫
        ((graphsNeighbourhoodMap a x).app n).appTop :=
    limMap_whiskerRight_Γ_π (graphsNeighbourhoodMap a x) n
  change (_ ≫ Spec.map _) ≫ Spec.map _ = _ ≫ _ ≫ Spec.map _
  rw [Category.assoc]
  refine (congrArg (_ ≫ ·) (Spec.map_comp (discRingMap a x) _).symm).trans ?_
  refine (congrArg (fun h => _ ≫ Spec.map h) w).trans ?_
  refine (congrArg (_ ≫ ·) (Spec.map_comp _ _)).trans ?_
  exact (Scheme.toSpecΓ_naturality_assoc ((graphsNeighbourhoodMap a x).app n) _).symm

/-- The fibre product with an affine test scheme is separated. -/
theorem isSeparated_pullback [IsSeparated X.hom] : (pullback X.hom S.hom).IsSeparated := by
  have : IsSeparated (pullback.snd X.hom S.hom ≫ terminal.from S.left) := inferInstance
  rw [terminal.comp_from] at this
  exact ⟨this⟩

/-- There is at most one inclusion of the disc. -/
theorem IsDiscInclusion.unique [IsSeparated X.hom] {i j : affineDisc x ⟶ pullback X.hom S.hom}
    (hi : IsDiscInclusion x i) (hj : IsDiscInclusion x j) : i = j := by
  have := isSeparated_pullback (X := X) (S := S)
  refine hom_ext_of_tower (Z := fun n => (graphsNeighbourhood x).obj n)
    (fun n => limit.π ((graphsNeighbourhood x).op ⋙ Scheme.Γ) (op n))
    (fun r hr => eq_zero_of_forall_mem_discKer x r fun n => (mem_discKer x).2 (hr n)) fun n => ?_
  refine (Category.assoc _ _ _).symm.trans (((hi n).trans (hj n).symm).trans (Category.assoc _ _ _))

variable [IsProper X.hom]

/-- The inclusion of the disc exists when `X ×_B S` has projective chart data. -/
theorem exists_isDiscInclusion {A : Type u} [CommRing A]
    {t : pullback X.hom S.hom ⟶ Spec (.of A)} (D : ProjectiveChartData t) (x : ι → (S ⟶ X)) :
    ∃ i, IsDiscInclusion x i := by
  have := fun n => isClosedImmersion_graphsNeighbourhood_map x (homOfLE (Nat.le_succ n))
  have : ∀ n, IsAffineHom (show (graphsNeighbourhood x).obj n ⟶ pullback X.hom S.hom from
      (graphsIdeal x ^ (n + 1)).subschemeι) := fun n =>
    inferInstanceAs (IsAffineHom (graphsIdeal x ^ (n + 1)).subschemeι)
  have hnil : ∀ n (r : Γ((graphsNeighbourhood x).obj (n + 1), ⊤)),
      ((graphsNeighbourhood x).map (homOfLE n.le_succ)).appTop r = 0 → IsNilpotent r := by
    intro n r hr
    have h1 : r ∈ nbhdIdeal x (n + 1) ^ (n + 1) :=
      ker_appTop_eq_nbhdIdeal_pow x (homOfLE n.le_succ) ▸ RingHom.mem_ker.2 hr
    have h2 : r ^ (n + 2) ∈ nbhdIdeal x (n + 1) ^ (n + 1 + 1) :=
      Ideal.pow_mem_pow (Ideal.pow_le_self n.succ_ne_zero h1) (n + 2)
    rw [← ker_appTop_eq_nbhdIdeal_pow x (𝟙 (n + 1)), RingHom.mem_ker] at h2
    refine ⟨n + 2, Eq.trans ?_ h2⟩
    rw [CategoryTheory.Functor.map_id]
    rfl
  obtain ⟨i, hi⟩ := exists_hom_of_tower (Z := fun n => (graphsNeighbourhood x).obj n)
    (fun n => (graphsNeighbourhood x).map (homOfLE n.le_succ))
    (fun n => (graphsIdeal x ^ (n + 1)).subschemeι)
    (fun n => limit.π ((graphsNeighbourhood x).op ⋙ Scheme.Γ) (op n)) hnil
    (fun n => Scheme.IdealSheafData.inclusion_subschemeι _)
    (fun r hr => eq_zero_of_forall_mem_discKer x r fun n => (mem_discKer x).2 (hr n))
    (exists_discRestrict_eq x) D
  exact ⟨i, fun n => (Category.assoc _ _ _).trans (hi n)⟩

omit [IsProper X.hom] in
/-- The inclusion of the disc commutes with change of test scheme. -/
theorem IsDiscInclusion.affineDiscMap_comp [IsSeparated X.hom] (a : S' ⟶ S) [IsAffine S'.left]
    {i : affineDisc x ⟶ pullback X.hom S.hom} (hi : IsDiscInclusion x i)
    {i' : affineDisc (fun k ↦ a ≫ x k) ⟶ pullback X.hom S'.hom}
    (hi' : IsDiscInclusion (fun k ↦ a ≫ x k) i') :
    affineDiscMap a x ≫ i = i' ≫ testMap a := by
  have := isSeparated_pullback (X := X) (S := S)
  let x' := fun k ↦ a ≫ x k
  refine hom_ext_of_tower (Z := fun n => (graphsNeighbourhood x').obj n)
    (fun n => limit.π ((graphsNeighbourhood x').op ⋙ Scheme.Γ) (op n))
    (fun r hr => eq_zero_of_forall_mem_discKer x' r fun n => (mem_discKer x').2 (hr n)) fun n => ?_
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  show neighbourhoodToDisc x' n ≫ _ = neighbourhoodToDisc x' n ≫ _
  rw [← Category.assoc, neighbourhoodToDisc_affineDiscMap, Category.assoc, hi n,
    ← Category.assoc, hi' n]
  exact Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ (graphsIdeal_pow_le_map a x (n + 1))

/-- The functions on the disc vanishing on the graphs are generated by the inverse image of the
ideal of the graphs. -/
theorem IsDiscInclusion.map_ideal_comap {i : Spec (discRing x) ⟶ pullback X.hom S.hom}
    (hi : IsDiscInclusion x i) :
    (((graphsIdeal x).comap i).ideal ⟨⊤, isAffineOpen_top (Spec (discRing x))⟩).map
      (Scheme.ΓSpecIso (discRing x)).hom.hom = discKer x 0 := by
  set 𝔞 := (((graphsIdeal x).comap i).ideal ⟨⊤, isAffineOpen_top (Spec (discRing x))⟩).map
    (Scheme.ΓSpecIso (discRing x)).hom.hom with h𝔞
  have hmap : ∀ n, 𝔞.map (discRestrict x n) = nbhdIdeal x n := fun n => by
    rw [h𝔞]
    refine (Ideal.map_map _ _).trans ?_
    have h := Scheme.IdealSheafData.ideal_comap_top_of_isAffine
      (X := (graphsNeighbourhood x).obj n) (Y := Spec (discRing x))
      ((graphsIdeal x).comap i) (neighbourhoodToDisc x n)
    refine (congrArg (fun g => Ideal.map (CommRingCat.Hom.hom g) _)
      (appTop_neighbourhoodToDisc x n)).symm.trans (h.symm.trans ?_)
    refine congrArg (fun I : ((graphsNeighbourhood x).obj n).IdealSheafData =>
      I.ideal ⟨⊤, isAffineOpen_top _⟩) ?_
    exact (Scheme.IdealSheafData.comap_comp _ _ _).symm.trans
      (congrArg (Scheme.IdealSheafData.comap (graphsIdeal x)) (hi n))
  have hfg : 𝔞.FG := (Scheme.IdealSheafData.fg_ideal_comap (X := Spec (discRing x)) _
    (fg_graphsIdeal x) i).map _
  obtain ⟨N, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hfg
  have hg' : Ideal.span (Set.range g) = 𝔞 := hg
  have hzero : 𝔞 ≤ discKer x 0 := fun r hr => by
    have h := Ideal.mem_map_of_mem (discRestrict x 0) hr
    rw [hmap, ← pow_one (nbhdIdeal x 0), ← ker_appTop_eq_nbhdIdeal_pow x (𝟙 0),
      RingHom.mem_ker] at h
    exact (mem_discKer x).2 ((map_discRestrict x (𝟙 0) r).symm.trans h)
  have hq1 : discKer x 0 ≤ Ideal.span (Set.range g) ⊔ discKer x 1 := fun r hr => by
    have h := Ideal.mem_map_of_mem (discRestrict x 1) hr
    rw [map_discKer_zero, ← hmap] at h
    have key := Ideal.comap_map_of_surjective _ (surjective_discRestrict x 1) 𝔞
    rw [← RingHom.ker_eq_comap_bot] at key
    rw [hg']
    exact key.le h
  rw [Ideal.eq_span_range_of_tower (discKer x) (antitone_discKer x)
    (eq_zero_of_forall_mem_discKer x) (exists_sub_mem_discKer x)
    (fun _ _ h => discKer_le_pow_sup x h) (discKer_zero_pow_le x) g
    (fun k => hzero (hg' ▸ Ideal.subset_span ⟨k, rfl⟩)) hq1, hg']

/-- The inverse image of the complement of the graphs is the punctured disc. -/
theorem IsDiscInclusion.preimage_compl_support {i : Spec (discRing x) ⟶ pullback X.hom S.hom}
    (hi : IsDiscInclusion x i) :
    i ⁻¹ᵁ (graphsIdeal x).support.compl = puncturedDisc x := by
  apply TopologicalSpace.Opens.ext
  change i ⁻¹' ((graphsIdeal x).support : Set ↑(pullback X.hom S.hom))ᶜ =
    (PrimeSpectrum.zeroLocus (discKer x 0 : Set (discRing x)))ᶜ
  rw [Set.preimage_compl]
  refine congrArg (fun s => sᶜ) ?_
  rw [← hi.map_ideal_comap, Ideal.map, PrimeSpectrum.zeroLocus_span]
  ext p
  have h1 : p ∈ ((graphsIdeal x).comap i).support ↔ p ∈ i ⁻¹' (graphsIdeal x).support := by
    rw [Scheme.IdealSheafData.support_comap]
    rfl
  refine h1.symm.trans ?_
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (X := Spec (discRing x))
    (U := ⟨⊤, isAffineOpen_top (Spec (discRing x))⟩) trivial]
  simp only [Scheme.mem_zeroLocus_iff, basicOpen_eq_of_affine', SetLike.mem_coe]
  exact ⟨fun h => Set.image_subset_iff.2 fun f hf => not_not.1 (h f hf),
    fun h f hf => not_not.2 (Set.image_subset_iff.1 h hf)⟩

end ClassicalLanglands
