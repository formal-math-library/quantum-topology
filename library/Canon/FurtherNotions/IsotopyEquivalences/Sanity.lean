import Canon.FurtherNotions.IsotopyEquivalences
import Canon.FactorizationHomology.IntervalAlgebra.Sanity
import Canon.FactorizationHomology.IntervalLocallyConstant
import Canon.InfinityCat.Equivalence.Sanity
import Canon.Lemmas.ComparisonTheorems.IsotopyEquivalences.Deformation
import Canon.Lemmas.InfinityCat.LocalizationBridgeConverse
import Canon.Lemmas.InfinityCat.LocalizationExistence
import Canon.Lemmas.InfinityCat.Monadicity.Transfer

/-!
# Tests for the isotopy equivalences among the disks in an interval

* In `[-1, 1]` the isotopy equivalences are exactly the inclusions that are isotopic to a
  homeomorphism, through open embeddings.  In every interval they are the inclusions that are
  bijective on connected components and keep the end points.
* They contain the identities, and with two of two inclusions and their composite also the third.
* A localization of the ordinary category of disks at the isotopy equivalences inverts no other
  inclusions.  The locally constant maps are those that invert them.
* On the line every inclusion of open intervals is one.  In `[-1, 1]` the inclusion of `[-1, a)` in
  `[-1, b)` is one; that of `(0, 1/2)` in `[-1, 1/2)`, that of two disjoint intervals in an interval
  and that of the empty set in an interval are not.
-/

namespace ComparisonTheorems.IntervalModules.IsotopySanity

universe u

open CategoryTheory SSet Simplicial Set Opposite FactorizationHomology
  FactorizationHomology.IntervalOp CobordismGeneral.Localisation

variable {J : Set ℝ} {U V : Disc.{u} J}

/-- An inclusion of disks is an isotopy equivalence exactly when it is a bijection on connected
components and the smaller disk contains the same end points of the interval as the larger one. -/
theorem mem_isotopyEquivalences_iff (a : U ⟶ V) :
    ComposableArrows.mk₁ a ∈ isotopyEquivalences J ↔
      Function.Bijective (continuous_inclusion a.down.down).connectedComponentsMap ∧
        ∀ x ∈ V.down.1, IsLeast J x ∨ IsGreatest J x → x ∈ U.down.1 := by
  refine ⟨fun h => ⟨IntervalSanity.bijective_connectedComponentsMap_of_isIsotopyEquivalence h, ?_⟩,
    fun ⟨⟨hinj, hsurj⟩, hends⟩ => ?_⟩
  · obtain ⟨k, I, I', hI, -, hU, hV⟩ := h
    intro x hx hx'
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hV.subset hx)
    exact hU.superset (mem_iUnion.2 ⟨i, (hI i).2.2.2 x hi hx'⟩)
  · obtain ⟨k, I, hI, hd, hU⟩ := U.down.2
    obtain ⟨l, I', hI', hd', hV⟩ := V.down.2
    have hsub : ∀ i, ∃ j, I i ⊆ I' j := fun i => by
      obtain ⟨x, hx⟩ := (hI i).2.1
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hV.subset (a.down.down (hU.superset (mem_iUnion.2 ⟨i, hx⟩))))
      exact ⟨j, subset_of_isPreconnected_of_subset_iUnion (fun l => (hI' l).2.2.2.1) hd'
        (hI i).2.2.1.isPreconnected (((subset_iUnion I i).trans hU.superset).trans
          (a.down.down.trans hV.subset)) hx hj⟩
    choose σ hσ using hsub
    have hσ' : ∀ {i x y}, x ∈ I i → uIcc x y ⊆ V.down.1 → y ∈ I' (σ i) := fun {i x y} hx h =>
      subset_of_isPreconnected_of_subset_iUnion (fun l => (hI' l).2.2.2.1) hd' isPreconnected_uIcc
        (h.trans hV.subset) left_mem_uIcc (hσ i hx) right_mem_uIcc
    have inj : Function.Injective σ := fun i j hij => by
      by_contra hne
      obtain ⟨x, hx⟩ := (hI i).2.1
      obtain ⟨y, hy⟩ := (hI j).2.1
      have hxU := hU.superset (mem_iUnion.2 ⟨i, hx⟩)
      have hyU := hU.superset (mem_iUnion.2 ⟨j, hy⟩)
      have h := (connectedComponents_mk_eq_mk_iff ⟨x, hxU⟩ ⟨y, hyU⟩).1
        (hinj ((connectedComponents_mk_eq_mk_iff (Set.inclusion a.down.down ⟨x, hxU⟩)
          (Set.inclusion a.down.down ⟨y, hyU⟩)).2 (((hI' (σ i)).2.2.1.uIcc_subset (hσ i hx)
            (hij ▸ hσ j hy)).trans ((subset_iUnion I' _).trans hV.superset))))
      exact Set.disjoint_left.1 (hd hne) (subset_of_isPreconnected_of_subset_iUnion
        (fun l => (hI l).2.2.2.1) hd isPreconnected_uIcc (h.trans hU.subset) left_mem_uIcc hx
          right_mem_uIcc) hy
    have surj : Function.Surjective σ := fun j => by
      obtain ⟨y, hy⟩ := (hI' j).2.1
      obtain ⟨c, hc⟩ := hsurj (ConnectedComponents.mk ⟨y, hV.superset (mem_iUnion.2 ⟨j, hy⟩)⟩)
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hU.subset x.2)
      by_contra! hne
      exact Set.disjoint_left.1 (hd' (hne i))
        (hσ' hi ((connectedComponents_mk_eq_mk_iff (Set.inclusion a.down.down x) _).1 hc)) hy
    refine ⟨k, I, I' ∘ σ, fun i => ⟨hI i, hI' _, hσ i, fun x hx hx' => ?_⟩,
      fun i j hij => hd' (inj.ne hij), hU, hV.trans (surj.iUnion_comp I').symm⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1
      (hU.subset (hends x (hV.superset (mem_iUnion.2 ⟨σ i, hx⟩)) hx'))
    by_cases hij : i = j
    · exact hij ▸ hj
    · exact absurd (hσ j hj) (Set.disjoint_left.1 (hd' (inj.ne hij)) hx)

/-- The functor that sends a disk to the set of its connected components and of its end points of
the interval. -/
def componentsAndEnds (J : Set ℝ) : Disc.{u} J ⥤ Type u where
  obj U := ULift (_root_.ConnectedComponents U.down.1 ⊕
    {x : ℝ // x ∈ U.down.1 ∧ (IsLeast J x ∨ IsGreatest J x)})
  map a := ↾fun c => ⟨Sum.map (continuous_inclusion a.down.down).connectedComponentsMap
    (fun x => ⟨x.1, a.down.down x.2.1, x.2.2⟩) c.down⟩
  map_id U := by
    ext ⟨c | x⟩
    · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      rfl
    · rfl
  map_comp a b := by
    ext ⟨c | x⟩
    · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      rfl
    · rfl

/-- The functor of components and end points inverts exactly the isotopy equivalences. -/
theorem isIso_componentsAndEnds_map_iff (a : U ⟶ V) :
    IsIso ((componentsAndEnds J).map a) ↔ ComposableArrows.mk₁ a ∈ isotopyEquivalences J := by
  rw [mem_isotopyEquivalences_iff, isIso_iff_bijective]
  have h : Function.Bijective ((componentsAndEnds J).map a) ↔
      Function.Bijective (Sum.map (continuous_inclusion a.down.down).connectedComponentsMap
        fun x : {x : ℝ // x ∈ U.down.1 ∧ (IsLeast J x ∨ IsGreatest J x)} =>
          (⟨x.1, a.down.down x.2.1, x.2.2⟩ :
            {x : ℝ // x ∈ V.down.1 ∧ (IsLeast J x ∨ IsGreatest J x)})) :=
    (Equiv.comp_bijective _ Equiv.ulift.symm).trans (Equiv.bijective_comp Equiv.ulift _)
  rw [h, Sum.map_bijective]
  refine and_congr_right fun _ => ⟨fun ⟨_, hs⟩ x hx hx' => ?_, fun h => ⟨fun x y hxy => ?_,
    fun x => ⟨⟨x.1, h x.1 x.2.1 x.2.2, x.2.2⟩, rfl⟩⟩⟩
  · obtain ⟨y, hy⟩ := hs ⟨x, hx, hx'⟩
    obtain rfl : y.1 = x := congrArg Subtype.val hy
    exact y.2.1
  · exact Subtype.ext (Subtype.ext_iff.1 hxy :)

/-- The identities are isotopy equivalences, and of two inclusions and their composite either none,
one or all three are. -/
theorem hasTwoOutOfThreeProperty (J : Set ℝ) :
    let W : MorphismProperty (Disc.{u} J) := fun _ _ a =>
      ComposableArrows.mk₁ a ∈ isotopyEquivalences J
    W.ContainsIdentities ∧ W.HasTwoOutOfThreeProperty := by
  intro W
  have h : W = (MorphismProperty.isomorphisms (Type u)).inverseImage (componentsAndEnds J) :=
    MorphismProperty.ext _ _ fun U V a => (isIso_componentsAndEnds_map_iff a).symm
  rw [h]
  exact ⟨inferInstance, inferInstance⟩

/-- **A localization at the isotopy equivalences inverts no other inclusions.**  So these are the
inclusions that become equivalences in the ∞-category of disks. -/
theorem mem_isotopyEquivalences_iff_isInvertibleEdge {D : SSet.{u + 1}}
    {L : nerve (Disc.{u} J) ⟶ D} (hL : InfinityCat.IsLocalization L (isotopyEquivalences J))
    (a : U ⟶ V) : ComposableArrows.mk₁ a ∈ isotopyEquivalences J ↔
      InfinityCat.IsInvertibleEdge (Edge.mk' (L.app (op ⦋1⦌) (ComposableArrows.mk₁ a))) := by
  have := hL.1
  have hL' := InfinityCat.isLocalizationAt_mem_of_isLocalization hL
  refine ⟨fun h => (InfinityCat.isInvertibleEdge_iff_edge _).2 (hL'.1 _ h), fun h => ?_⟩
  have hF : ∀ {U V : Disc.{u} J} (a : U ⟶ V), (nerve (Type u)).IsInvertibleEdge
      ((nerveMap (componentsAndEnds J)).app (op ⦋1⦌) (ComposableArrows.mk₁ a)) ↔
        ComposableArrows.mk₁ a ∈ isotopyEquivalences J := fun a => by
    rw [nerveMap_app_mk₁]
    exact (InfinityCat.isInvertibleEdge_iff_edge (nerve.edgeMk _)).symm.trans
      ((InfinityCat.EquivalenceSanity.isInvertibleEdge_nerve_iff _).trans
        (isIso_componentsAndEnds_map_iff a))
  obtain ⟨G, hG⟩ := exists_extension hL' (E := nerve (Type u)) inferInstance
    (nerveMap (componentsAndEnds J)) fun e he => by
      obtain ⟨U, V, a, rfl⟩ := ComposableArrows.mk₁_surjective e
      exact (hF a).2 he
  have key := (InfinityCat.isInvertibleEdge_map_iff_of_areNaturallyEquivalent
    (areNaturallyEquivalent_of_natEquiv hG) (nerve.edgeMk a)).1
      ((InfinityCat.isInvertibleEdge_iff_edge _).2
        (InfinityCat.LocalizationExistence.isInvertibleEdge_app G
          ((InfinityCat.isInvertibleEdge_iff_edge _).1 h)))
  exact (hF a).1 ((InfinityCat.isInvertibleEdge_iff_edge _).1 key)

/-- A map on the finite families of disks is locally constant exactly when its values invert the
isotopy equivalences. -/
theorem isLocallyConstant_iff {W : SSet.{u + 1}} (T : (IntervalOp.{u} J).1 ⟶ W) :
    IsLocallyConstant J T ↔ ∀ e ∈ isotopyEquivalences.{u} J, InfinityCat.IsInvertibleEdge
      (Edge.mk' ((nerveMap (Disc.single J) ≫ T).app (op ⦋1⦌) e)) := by
  have key : ∀ {U V : Disc.{u} J} (a : U ⟶ V),
      ((inclEdge U.down.2 V.down.2 a.down.down).map T).edge =
        (nerveMap (Disc.single J) ≫ T).app (op ⦋1⦌) (ComposableArrows.mk₁ a) := fun a =>
    (congrArg (T.app (op ⦋1⦌)) (nerveMap_app_mk₁ (Disc.single J) a)).symm
  refine ⟨fun hT e he => ?_, fun hT U V h => ?_⟩
  · obtain ⟨U, V, a, rfl⟩ := ComposableArrows.mk₁_surjective e
    exact InfinityCat.isInvertibleEdge_of_edge_eq (key a) (hT _ _ he)
  · let X : Disc.{u} J := ⟨U, h.isDiscLike_left⟩
    let Y : Disc.{u} J := ⟨V, h.isDiscLike_right⟩
    let a : X ⟶ Y := ⟨⟨h.subset⟩⟩
    exact InfinityCat.isInvertibleEdge_of_edge_eq (f := Edge.mk' _) (key a).symm
      (hT (ComposableArrows.mk₁ a) h)

/-- **The isotopy equivalences are the inclusions that are isotopic to a homeomorphism**: there is a
deformation, through open embeddings, of the inclusion of `U` in `V` to a surjective one. -/
theorem mem_isotopyEquivalences_iff_exists_isotopy {U V : Disc.{u} (Icc (-1 : ℝ) 1)} (a : U ⟶ V) :
    ComposableArrows.mk₁ a ∈ isotopyEquivalences (Icc (-1 : ℝ) 1) ↔
      ∃ H : C(unitInterval × U.down.1, V.down.1), (∀ x, H (0, x) = Set.inclusion a.down.down x) ∧
        (∀ t, Topology.IsOpenEmbedding fun x => H (t, x)) ∧
          Function.Surjective fun x => H (1, x) :=
  ⟨fun h => exists_isotopy h, fun ⟨H, h₀, hH, hs⟩ => (mem_isotopyEquivalences_iff a).2
    (bijective_of_isotopy U.down.2 V.down.2 a.down.down H h₀ hH hs)⟩

/-! ### Examples -/

/-- On the line every inclusion of open intervals is an isotopy equivalence. -/
theorem mem_isotopyEquivalences_univ {U V : Disc.{u} univ} (a : U ⟶ V) (hU : IsBasic univ U.down.1)
    (hV : IsBasic univ V.down.1) : ComposableArrows.mk₁ a ∈ isotopyEquivalences univ :=
  IntervalSanity.isIsotopyEquivalence_univ_of_isBasic hU hV a.down.down

/-- The inclusion of `[-1, 0)` in `[-1, 1)` is an isotopy equivalence. -/
theorem exists_Ico_mem : ∃ (U V : Disc.{u} (Icc (-1 : ℝ) 1)) (a : U ⟶ V), U.down.1 = Ico (-1) 0 ∧
    V.down.1 = Ico (-1) 1 ∧ ComposableArrows.mk₁ a ∈ isotopyEquivalences (Icc (-1 : ℝ) 1) :=
  have h := IntervalSanity.isIsotopyEquivalence_Ico (a := 0) (b := 1) (by norm_num) (by norm_num)
    le_rfl
  ⟨⟨_, h.isDiscLike_left⟩, ⟨_, h.isDiscLike_right⟩, ⟨⟨h.subset⟩⟩, rfl, rfl, h⟩

/-- The inclusion of `(0, 1/2)` in `[-1, 1/2)` is not an isotopy equivalence: only the larger
interval contains an end point of `[-1, 1]`. -/
theorem exists_Ioo_notMem : ∃ (U V : Disc.{u} (Icc (-1 : ℝ) 1)) (a : U ⟶ V),
    U.down.1 = Ioo 0 (1 / 2) ∧ V.down.1 = Ico (-1) (1 / 2) ∧
      ComposableArrows.mk₁ a ∉ isotopyEquivalences (Icc (-1 : ℝ) 1) :=
  ⟨⟨Ioo 0 (1 / 2), (isBasic_Icc_iff.2 (Or.inr (Or.inl
      ⟨_, _, by norm_num, by norm_num, by norm_num, rfl⟩))).isDiscLike⟩,
    ⟨Ico (-1) (1 / 2), (isBasic_Icc_iff.2 (Or.inl ⟨_, by norm_num, by norm_num, rfl⟩)).isDiscLike⟩,
    ⟨⟨fun _ hx => ⟨by linarith [hx.1], hx.2⟩⟩⟩, rfl, rfl,
    IntervalSanity.not_isIsotopyEquivalence_Ioo_Ico⟩

/-- The inclusion of the two intervals `(0, 1)` and `(2, 3)` in `(0, 3)` is not an isotopy
equivalence. -/
theorem exists_union_notMem : ∃ (U V : Disc.{u} univ) (a : U ⟶ V),
    U.down.1 = Ioo 0 1 ∪ Ioo 2 3 ∧ V.down.1 = Ioo 0 3 ∧
      ComposableArrows.mk₁ a ∉ isotopyEquivalences univ := by
  have hI : ∀ {x y : ℝ}, x < y → IsBasic univ (Ioo x y) := fun h =>
    isBasic_univ_iff.2 ⟨nonempty_Ioo.2 h, ordConnected_Ioo, isOpen_Ioo⟩
  have hd : Disjoint (Ioo (0 : ℝ) 1) (Ioo 2 3) :=
    Set.disjoint_left.2 fun x hx hx' => by linarith [hx.2, hx'.1]
  refine ⟨⟨Ioo 0 1 ∪ Ioo 2 3, 2, ![Ioo 0 1, Ioo 2 3], ?_, fun i j hij => ?_, ?_⟩,
    ⟨Ioo 0 3, (hI (by norm_num)).isDiscLike⟩, ⟨⟨?_⟩⟩, rfl, rfl,
    IntervalSanity.not_isIsotopyEquivalence_union_Ioo⟩
  · exact Fin.forall_fin_two.2 ⟨hI (by norm_num), hI (by norm_num)⟩
  · fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, hd, hd.symm, absurd rfl hij]
  · ext x
    simp [Fin.exists_fin_two]
  · exact union_subset (Ioo_subset_Ioo le_rfl (by norm_num)) (Ioo_subset_Ioo (by norm_num) le_rfl)

/-- The inclusion of the empty set in a disk that is not empty is not an isotopy equivalence. -/
theorem notMem_of_eq_empty {U V : Disc.{u} J} (a : U ⟶ V) (hU : U.down.1 = ∅)
    (hV : V.down.1.Nonempty) : ComposableArrows.mk₁ a ∉ isotopyEquivalences J := fun h => by
  replace h : IsIsotopyEquivalence J U.down.1 V.down.1 := h
  rw [hU] at h
  exact IntervalSanity.not_isIsotopyEquivalence_empty hV h

end ComparisonTheorems.IntervalModules.IsotopySanity
