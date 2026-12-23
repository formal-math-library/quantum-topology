import Canon.Geometry.Manifold.Bordism.Structured.Basic
import Canon.Geometry.Manifold.Bordism.Structured.Cut.Sanity

/-!
# Tests for the multiple bordism category

Every morphism of bordisms is invertible and carries core to core, so a bordism with empty core is
isomorphic to one with empty core only, and then in exactly one way. The plane over the point cut
along lines parallel to both axes is a bordism with all points labelled; cut along the strip it is
one with every point in the trash bin and none with every point labelled. The dilation of the
plane fixes the one point core of the crossing of the axes but its germ there is not that of the
identity, while it has one germ with its restriction to a half plane around that point. The vertices of the nerve are the bordisms, and the structure maps pull cuts and labels
back, compose labels with the pointed map and delete or repeat cuts.
-/

namespace Manifold

namespace StructuredSite

namespace BordismTest

open CategoryTheory Limits Opposite Set Topology Simplicial TopologicalSpace
open scoped Manifold ContDiff
open StructuredManifoldSite.Sanity SmallSmoothManifoldCat.Sanity FEmb CutTest

noncomputable section

variable {S : StructuredSite} {d : ℕ} {U U' : S.StCart} {l l' : ℕ} {m m' : Multisimplex d}

/-! ### The groupoid of germs -/

/-- Every morphism of bordisms is invertible. -/
theorem isIso_hom {A B : Bordism S U l m} (f : A ⟶ B) : IsIso f :=
  inferInstance

/-- The core is the meshed region outside the trash bin. -/
theorem mem_core (A : Bordism S U l m) (x : A.family.Tot) :
    x ∈ A.core ↔ (∀ i, x ∈ (A.grid.tuple i 0).geSet ∧ x ∈ (A.grid.tuple i (Fin.last _)).leSet) ∧
      A.partition x ≠ none := by
  change (x ∈ ⋂ i, _) ∧ ¬ A.partition x = none ↔ _
  simp only [mem_iInter, mem_inter_iff]

/-- A morphism of bordisms carries core to core: their cores are empty together. -/
theorem core_eq_empty_iff {A B : Bordism S U l m} (f : A ⟶ B) : A.core = ∅ ↔ B.core = ∅ := by
  induction f using Quotient.ind with | _ s => ?_
  constructor <;> intro h <;> refine eq_empty_of_forall_notMem fun x hx => ?_
  · obtain ⟨g, rfl⟩ := s.core_right hx
    exact (Set.ext_iff.1 h _).1 ((s.mem_core_iff g).2 hx)
  · obtain ⟨g, rfl⟩ := s.core_left hx
    exact (Set.ext_iff.1 h _).1 ((s.mem_core_iff g).1 hx)

/-- Every morphism is the germ of a span, an open part of the source reaching its core embedded
over the base. -/
theorem exists_span {A B : Bordism S U l m} (f : A ⟶ B) :
    ∃ s : Bordism.Span A B, Bordism.Germ.mk s = f ∧ A.core ⊆ range (S.reduction.map s.left) ∧
      s.left ≫ prod.snd = s.right ≫ prod.snd := by
  induction f using Quotient.ind with | _ s => ?_
  exact ⟨s, rfl, s.core_left, s.over_base⟩

/-- An object with empty reduction has exactly one morphism to each object. -/
theorem existsUnique_hom_of_isEmpty {P : S.Obj} [IsEmpty (S.reduction.obj P)] (Z : S.Obj) :
    ∃! f : P ⟶ Z, True := by
  have hcov : Sieve.generate (⊥ : Presieve P) ∈ S.topology P := by
    rw [S.generate_mem_topology_iff]
    refine openCoverTopology.superset_covering ?_ (Precoverage.generate_mem_toGrothendieck
      (R := (⊥ : Presieve (S.reduction.obj P))) ⟨fun N f hf => hf.elim, fun x => isEmptyElim x⟩)
    rintro N f ⟨W, h, g, hg, rfl⟩
    exact hg.elim
  have hsheaf : Presieve.IsSheaf S.topology (yoneda.obj Z) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj Z)
  let x : Presieve.FamilyOfElements (yoneda.obj Z) (Sieve.generate (⊥ : Presieve P)).arrows :=
    fun W g hg => False.elim (by obtain ⟨V, h, k, hk, -⟩ := hg; exact hk)
  have hx : x.Compatible := fun Y₁ Y₂ W g₁ g₂ f₁ f₂ h₁ _ _ =>
    False.elim (by obtain ⟨V, h, k, hk, -⟩ := h₁; exact hk)
  obtain ⟨f, -, huniq⟩ := hsheaf _ hcov x hx
  exact ⟨f, trivial, fun f' _ => huniq f' fun W g hg =>
    False.elim (by obtain ⟨V, h, k, hk, -⟩ := hg; exact hk)⟩

/-- Between two bordisms with empty cores there is exactly one morphism. -/
theorem existsUnique_hom_of_core_eq_empty {A B : Bordism S U l m} (hA : A.core = ∅)
    (hB : B.core = ∅) : ∃! f : A ⟶ B, True := by
  obtain ⟨P, a, ha, hrange⟩ := exists_openEmbedding_range A.total ⊥
  have hP : IsEmpty (S.reduction.obj P) := ⟨fun x => by
    have := hrange ▸ mem_range_self (f := S.reduction.map a) x
    exact this⟩
  obtain ⟨Q, b, hb, hrangeB⟩ := exists_openEmbedding_range B.total ⊥
  have hQ : IsEmpty (S.reduction.obj Q) := ⟨fun x => by
    have := hrangeB ▸ mem_range_self (f := S.reduction.map b) x
    exact this⟩
  obtain ⟨i, -, -⟩ := existsUnique_hom_of_isEmpty (P := P) Q
  obtain ⟨j, -, -⟩ := existsUnique_hom_of_isEmpty (P := Q) P
  obtain ⟨k, -, hk⟩ := existsUnique_hom_of_isEmpty (P := P) P
  obtain ⟨k', -, hk'⟩ := existsUnique_hom_of_isEmpty (P := Q) Q
  have : IsIso i := ⟨j, (hk _ trivial).trans (hk _ trivial).symm,
    (hk' _ trivial).trans (hk' _ trivial).symm⟩
  let s : Bordism.Span A B :=
    { obj := P
      left := a
      right := i ≫ b
      openEmbedding_left := ha
      openEmbedding_right := openEmbedding_comp (isStructuredOpenEmbedding_of_iso _ i) hb
      over_base := (existsUnique_hom_of_isEmpty (P := P) U.obj).unique trivial trivial
      lt_eq := fun _ _ => Set.ext fun x => isEmptyElim x
      eq_eq := fun _ _ => Set.ext fun x => isEmptyElim x
      gt_eq := fun _ _ => Set.ext fun x => isEmptyElim x
      partition_eq := fun x => isEmptyElim x
      core_left := hA ▸ empty_subset _
      core_right := hB ▸ empty_subset _ }
  refine ⟨Bordism.Germ.mk s, trivial, fun f _ => ?_⟩
  induction f using Quotient.ind with | _ t => ?_
  obtain ⟨R, r, hr, hrangeR⟩ := exists_openEmbedding_range t.obj ⊥
  have hR : IsEmpty (S.reduction.obj R) := ⟨fun x => by
    have := hrangeR ▸ mem_range_self (f := S.reduction.map r) x
    exact this⟩
  obtain ⟨r', -, -⟩ := existsUnique_hom_of_isEmpty (P := R) P
  exact Bordism.Germ.sound R r r' hr
    ((existsUnique_hom_of_isEmpty (P := R) A.total).unique trivial trivial)
    ((existsUnique_hom_of_isEmpty (P := R) B.total).unique trivial trivial)
    (hA ▸ empty_subset _)

/-! ### Bordisms in the plane -/

/-- The trivial family of the plane over the point. -/
abbrev planeTrivial : manifolds.FEmb 2 :=
  FEmb.trivial manifolds (d := 2) planeMan rfl pointCart

/-- The first projection identifies the trivial family of the plane with the plane. -/
def toPlane : planeTrivial ⟶ planePointFamily where
  total := prod.fst
  base := 𝟙 pointCart.obj
  isFiberwiseOpenEmbedding := isFiberwiseOpenEmbedding_of_openEmbedding
    (isTerminalPoint.hom_ext _ _) (by
      let g : manifolds.embedding.obj planeMan ⟶ pointCart.obj := planeToPoint
      have : IsIso (prod.fst : manifolds.embedding.obj planeMan ⨯ pointCart.obj ⟶
          manifolds.embedding.obj planeMan) :=
        ⟨prod.lift (𝟙 _) g, prod.hom_ext
          (by rw [Category.assoc, prod.lift_fst, Category.comp_id, Category.id_comp])
          (isTerminalPoint.hom_ext _ _), prod.lift_fst _ _⟩
      exact @isStructuredOpenEmbedding_of_iso manifolds.Obj _ manifolds.reduction _ _ _ this)

/-- The point of the plane under a point of the trivial family. -/
def planeOf (x : planeTrivial.Tot) : planeMan :=
  manifolds.reduction.map toPlane.total x

/-- Every point of the plane is under a point of the trivial family. -/
theorem planeOf_surjective : Function.Surjective planeOf := fun z => by
  let g : manifolds.embedding.obj planeMan ⟶ pointCart.obj := planeToPoint
  refine ⟨manifolds.reduction.map (prod.lift (𝟙 _) g) z, ?_⟩
  exact congrArg (fun k : manifolds.embedding.obj planeMan ⟶ manifolds.embedding.obj planeMan =>
    manifolds.reduction.map k z) (prod.lift_fst (𝟙 _) g)

/-- The first projection is injective. -/
theorem planeOf_injective : Function.Injective planeOf :=
  toPlane.isFiberwiseOpenEmbedding.openEmbedding_of_id.2.1.injective

/-- Over the site of manifolds the family of a bordism is the projection `M × U → U` of the
product of manifolds. -/
theorem manifolds_family
    {d : ℕ} {U : manifolds.StCart} {l : ℕ} {m : Multisimplex d} (A : Bordism manifolds U l m) :
    ∃ e : A.family.Tot ≃ₜ ↥A.manifold × ↥(manifolds.reduction.obj U.obj), ∀ x, (e x).2 = A.family.redProj x := by
  let M : SmallSmoothManifoldCat := A.manifold
  let V : SmallSmoothManifoldCat := U.obj
  let i := limit.isoLimitCone ⟨prodFan M V, prodFanIsLimit M V⟩
  let h : (M ⨯ V : SmallSmoothManifoldCat) ≃ₜ (prodObj M V) :=
    ⟨⟨i.hom, i.inv, fun x => congrArg (fun f : (M ⨯ V : SmallSmoothManifoldCat) ⟶ _ => f x) i.hom_inv_id,
      fun y => congrArg (fun f : prodObj M V ⟶ _ => f y) i.inv_hom_id⟩,
      (ContMDiffMap.contMDiff i.hom).continuous, (ContMDiffMap.contMDiff i.inv).continuous⟩
  refine ⟨h.trans (prodDiffeo M V).toHomeomorph, fun x => ?_⟩
  exact congrArg (fun f : (M ⨯ V : SmallSmoothManifoldCat) ⟶ V => f x)
    (limit.isoLimitCone_hom_π ⟨prodFan M V, prodFanIsLimit M V⟩ ⟨WalkingPair.right⟩)

/-- Example: the plane cut along lines parallel to both axes, every point labelled `1`. -/
def boxBordism (m : Multisimplex 2) (c : ∀ i, Fin ((m i).len + 1) →o ℝ) :
    Bordism manifolds pointCart 1 m where
  manifold := planeMan
  dim_eq := rfl
  grid := (boxGrid m c).comap toPlane
  partition _ := some 0
  isLocallyConstant := IsLocallyConstant.const _
  isProperMap_core j j' hj := by
    have hK : IsCompact (((boxGrid m c).comap toPlane).region j j' \
        (fun _ : planeTrivial.Tot => some (0 : Fin 1)) ⁻¹' {none}) := by
      rw [show (fun _ : planeTrivial.Tot => some (0 : Fin 1)) ⁻¹' {none} = ∅ from
        eq_empty_of_forall_notMem fun _ h => Option.some_ne_none _ h, sdiff_empty]
      have hK' : IsCompact ((boxGrid m c).region j j') := by
        have := (isCompact_boxGrid m c j j' hj).isCompact_preimage (K := univ)
          (isCompact_univ_iff.2 (inferInstanceAs (CompactSpace point)))
        rw [preimage_univ] at this
        exact isCompact_iff_isCompact_univ.2 this
      have e : ((boxGrid m c).comap toPlane).region j j' = planeOf ⁻¹' (boxGrid m c).region j j' := by
        ext x
        exact ⟨fun h => mem_iInter.2 fun i => mem_iInter.1 h i,
          fun h => mem_iInter.2 fun i => mem_iInter.1 h i⟩
      rw [e]
      have hemb : IsClosedEmbedding planeOf :=
        ⟨toPlane.isFiberwiseOpenEmbedding.openEmbedding_of_id.2.1.isEmbedding,
          planeOf_surjective.range_eq ▸ isClosed_univ⟩
      exact hemb.isCompact_preimage hK'
    have := isCompact_iff_compactSpace.1 hK
    exact Continuous.isProperMap (ContMDiff.continuous (ContMDiffMap.contMDiff
      (manifolds.reduction.map planeTrivial.proj)) |>.comp continuous_subtype_val)

/-- The crossing of the axes is in the core of the plane cut along both axes. -/
theorem origin_mem_core {x : planeTrivial.Tot} (hx : planeOf x = planePoint 0 0) :
    x ∈ (boxBordism (fun _ => ⦋0⦌) fun _ => ⟨fun _ => 0, fun _ _ _ => le_rfl⟩).core := by
  refine ⟨mem_iInter.2 fun i => ?_, fun h => Option.some_ne_none _ h⟩
  have h0 : planeCoord i (planeOf x) = 0 := by
    rw [hx]
    fin_cases i
    · exact planeCoord_planePoint_zero 0 0
    · exact planeCoord_planePoint_one 0 0
  exact ⟨Or.inr h0, Or.inr h0⟩

/-- A bordism with no point in the trash bin has a compact grid. -/
theorem isCompact_of_all_labelled (A : Bordism S U l m) (h : ∀ x, A.partition x ≠ none) :
    A.grid.IsCompact := fun j j' hj => by
  refine (A.isProperMap_core j j' hj).comp (g := fun x => A.family.redProj x.1)
    (f := ⇑(Homeomorph.setCongr ?_)) (Homeomorph.isProperMap _)
  exact (sdiff_eq_left.2 (Set.disjoint_left.2 fun x _ hx => h x hx)).symm

/-- A grid of the plane that is not compact stays so on the trivial family of the plane. -/
theorem not_isCompact_comap_toPlane {m : Multisimplex 2} {D : planePointFamily.CutGrid m}
    (hD : ¬ D.IsCompact) : ¬ (D.comap toPlane).IsCompact := fun hc => hD fun j j' hj => by
  have h : IsProperMap fun x : ↥((D.comap toPlane).region j j') => planeTrivial.redProj x :=
    hc j j' hj
  let φ : ↥((D.comap toPlane).region j j') → ↥(D.region j j') := fun x =>
    ⟨planeOf x, mem_iInter.2 fun i => mem_iInter.1 x.2 i⟩
  have hcont : Continuous φ :=
    ((manifolds.reduction.map toPlane.total).contMDiff.continuous.comp
      continuous_subtype_val).subtype_mk _
  have hsurj : Function.Surjective φ := fun y => by
    obtain ⟨x, hx⟩ := planeOf_surjective y.1
    refine ⟨⟨x, ?_⟩, Subtype.ext hx⟩
    have hy := y.2
    rw [← hx] at hy
    exact mem_iInter.2 fun i => mem_iInter.1 hy i
  have h' := (h.isCompact_preimage (K := univ)
    (isCompact_univ_iff.2 (inferInstanceAs (CompactSpace point)))).image hcont
  rw [preimage_univ, image_univ, hsurj.range_eq] at h'
  have : CompactSpace ↥(D.region j j') := isCompact_univ_iff.1 h'
  exact Continuous.isProperMap (f := fun x : ↥(D.region j j') => planePointFamily.redProj x.1)
    ((ContMDiff.continuous (ContMDiffMap.contMDiff planeToPoint)).comp continuous_subtype_val)

/-- The strip, all of it in the trash bin, is a bordism, though its grid is not compact: only the
part outside the trash bin has to be proper over the base. -/
theorem exists_trash_not_isCompact :
    ∃ A : Bordism manifolds (d := 2) pointCart 1 (fun _ => ⦋1⦌),
      (∀ x, A.partition x = none) ∧ ¬ A.grid.IsCompact := by
  obtain ⟨D, hD, -⟩ := exists_not_isCompact
  refine ⟨⟨planeMan, rfl, D.comap toPlane, fun _ => none, IsLocallyConstant.const _,
    fun j j' _ => ?_⟩, fun _ => rfl, not_isCompact_comap_toPlane hD⟩
  have : IsEmpty ↥((D.comap toPlane).region j j' \
      (fun _ : planeTrivial.Tot => (none : Option (Fin 1))) ⁻¹' {none}) := ⟨fun x => x.2.2 rfl⟩
  exact Continuous.isProperMap (f := fun x : ↥((D.comap toPlane).region j j' \
      (fun _ : planeTrivial.Tot => (none : Option (Fin 1))) ⁻¹' {none}) => planeTrivial.redProj x)
      continuous_of_discreteTopology

/-- Grids with non-compact cores are those of no bordism: when the outer cuts leave the whole
plane between them, some of it has to be in the trash bin. -/
theorem hull_ne_univ_of_all_labelled {m : Multisimplex 2} (A : Bordism manifolds pointCart 1 m)
    (hM : A.manifold = planeMan) (hP : ∀ x, A.partition x ≠ none) : A.grid.hull ≠ univ := by
  obtain ⟨M, hM', G, P, hloc, hA⟩ := A
  obtain rfl : M = planeMan := hM
  intro hu
  have hc := isCompact_of_all_labelled
    (⟨planeMan, hM', G, P, hloc, hA⟩ : Bordism manifolds pointCart 1 m) hP
    (fun _ => 0) (fun _ => Fin.last _) fun _ => Fin.zero_le _
  have hcont : Continuous fun x : ↥(G.region (fun _ => 0) fun _ => Fin.last _) =>
      planeCoord 0 (planeOf x.1) := by
    have h₁ : Continuous planeOf :=
      (manifolds.reduction.map toPlane.total).contMDiff.continuous
    exact ((continuous_planeCoord 0).comp h₁).comp continuous_subtype_val
  have hK := (hc.isCompact_preimage (K := univ)
    (isCompact_univ_iff.2 (inferInstanceAs (CompactSpace point)))).image hcont
  refine noncompact_univ ℝ (hK.of_isClosed_subset isClosed_univ fun t _ => ?_)
  obtain ⟨x, hx⟩ := planeOf_surjective (planePoint t 0)
  have hx' : x ∈ G.region (fun _ => 0) fun _ => Fin.last _ := Set.eq_univ_iff_forall.1 hu x
  exact ⟨⟨x, hx'⟩, mem_univ _,
    (congrArg (planeCoord 0) hx).trans (planeCoord_planePoint_zero t 0)⟩

/-- The core of that strip is empty: the trash bin is no part of the core. -/
theorem exists_trash_core_empty :
    ∃ A : Bordism manifolds (d := 2) pointCart 1 (fun _ => ⦋1⦌),
      A.core = ∅ ∧ ¬ A.grid.IsCompact := by
  obtain ⟨A, h, hc⟩ := exists_trash_not_isCompact
  exact ⟨A, eq_empty_of_forall_notMem fun x hx => hx.2 (h x), hc⟩

/-- The dilation of the plane by two. -/
def planeDouble : planeMan ⟶ planeMan :=
  ⟨fun z => planeDiffeo.symm ((2 : ℝ) • planeDiffeo z),
    planeDiffeo.symm.contMDiff.comp
      ((contDiff_id.const_smul (2 : ℝ)).contMDiff.comp planeDiffeo.contMDiff)⟩

/-- The dilation doubles the coordinates. -/
theorem planeCoord_planeDouble (i : Fin 2) (z : planeMan) :
    planeCoord i (planeDouble z) = 2 * planeCoord i z := by
  change planeDiffeo (planeDiffeo.symm ((2 : ℝ) • planeDiffeo z)) i = _
  rw [planeDiffeo.apply_symm_apply]
  rfl

/-- The dilation is an automorphism of the plane. -/
theorem isIso_planeDouble : IsIso planeDouble :=
  ⟨⟨fun z => planeDiffeo.symm ((1 / 2 : ℝ) • planeDiffeo z), planeDiffeo.symm.contMDiff.comp
      ((contDiff_id.const_smul (1 / 2 : ℝ)).contMDiff.comp planeDiffeo.contMDiff)⟩,
    ContMDiffMap.ext fun z => by
      change planeDiffeo.symm ((1 / 2 : ℝ) • planeDiffeo (planeDiffeo.symm ((2 : ℝ) •
        planeDiffeo z))) = z
      rw [planeDiffeo.apply_symm_apply, smul_smul]
      norm_num,
    ContMDiffMap.ext fun z => by
      change planeDiffeo.symm ((2 : ℝ) • planeDiffeo (planeDiffeo.symm ((1 / 2 : ℝ) •
        planeDiffeo z))) = z
      rw [planeDiffeo.apply_symm_apply, smul_smul]
      norm_num⟩

/-- At the crossing of the axes the germ of the dilation is not that of the identity, although
both fix the core: morphisms are germs along cores and not maps of cores. -/
theorem exists_hom_ne_id :
    let A := boxBordism (fun _ => ⦋0⦌) fun _ => ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
    ∃ f : A ⟶ A, f ≠ 𝟙 A := by
  intro A
  have := isIso_planeDouble
  let D : manifolds.embedding.obj planeMan ⨯ pointCart.obj ⟶
      manifolds.embedding.obj planeMan ⨯ pointCart.obj :=
    prod.map (manifolds.embedding.map planeDouble) (𝟙 _)
  have hE : IsIso (manifolds.embedding.map planeDouble) := Functor.map_isIso _ _
  have hD : IsIso D :=
    inferInstanceAs (IsIso (prod.map (manifolds.embedding.map planeDouble) (𝟙 pointCart.obj)))
  have hof : ∀ x, planeOf (manifolds.reduction.map D x) = planeDouble (planeOf x) := fun x =>
    congrArg (fun k : planeTrivial.total ⟶ manifolds.embedding.obj planeMan =>
        manifolds.reduction.map k x)
      (prod.map_fst (manifolds.embedding.map planeDouble) (𝟙 pointCart.obj))
  have hsign : ∀ (i : Fin 2) x, planeCoord i (planeOf (manifolds.reduction.map D x)) =
      2 * planeCoord i (planeOf x) := fun i x => by rw [hof, planeCoord_planeDouble]
  let s : Bordism.Span A A :=
    { obj := A.total
      left := 𝟙 _
      right := D
      openEmbedding_left := openEmbedding_id _
      openEmbedding_right := @isStructuredOpenEmbedding_of_iso _ _ manifolds.reduction _ _ D hD
      over_base := isTerminalPoint.hom_ext _ _
      lt_eq := fun i j => Set.ext fun x => by
        rw [mem_preimage, map_id_apply]
        change planeCoord i (planeOf x) < 0 ↔ planeCoord i (planeOf (manifolds.reduction.map D x)) < 0
        have e := hsign i x
        constructor <;> intro h <;> linarith [e]
      eq_eq := fun i j => Set.ext fun x => by
        rw [mem_preimage, map_id_apply]
        change planeCoord i (planeOf x) = 0 ↔ planeCoord i (planeOf (manifolds.reduction.map D x)) = 0
        have e := hsign i x
        constructor <;> intro h <;> linarith [e]
      gt_eq := fun i j => Set.ext fun x => by
        rw [mem_preimage, map_id_apply]
        change 0 < planeCoord i (planeOf x) ↔ 0 < planeCoord i (planeOf (manifolds.reduction.map D x))
        have e := hsign i x
        constructor <;> intro h <;> linarith [e]
      partition_eq := fun _ => rfl
      core_left := fun x _ => ⟨x, map_id_apply x⟩
      core_right := fun x _ => by
        obtain ⟨y, hy⟩ := planeOf_surjective
          (planeDiffeo.symm ((1 / 2 : ℝ) • planeDiffeo (planeOf x)))
        refine ⟨y, planeOf_injective ((hof y).trans ?_)⟩
        rw [hy]
        change planeDiffeo.symm ((2 : ℝ) • planeDiffeo (planeDiffeo.symm ((1 / 2 : ℝ) •
          planeDiffeo (planeOf x)))) = planeOf x
        rw [planeDiffeo.apply_symm_apply, smul_smul]
        norm_num }
  refine ⟨Bordism.Germ.mk s, fun h => ?_⟩
  obtain ⟨K, k, k', hk, hl, hr, hc⟩ := Quotient.exact (s := Bordism.spanSetoid A A)
    (a := s) (b := Bordism.Span.refl A) h
  obtain ⟨x₀, hx₀⟩ := planeOf_surjective (planePoint 0 0)
  have hD' : k ≫ D = k := by
    have hl' : k = k' := (Category.comp_id k).symm.trans (hl.trans (Category.comp_id k'))
    exact hr.trans ((Category.comp_id k').trans hl'.symm)
  have hopen : IsOpen (planeOf '' range (manifolds.reduction.map k)) :=
    toPlane.isFiberwiseOpenEmbedding.openEmbedding_of_id.2.1.isOpenMap _ hk.2.1.isOpen_range
  have hmem : planePoint 0 0 ∈ planeOf '' range (manifolds.reduction.map k) := by
    obtain ⟨q, hq⟩ := hc (origin_mem_core hx₀)
    refine ⟨x₀, ⟨q, ?_⟩, hx₀⟩
    rw [← hq]
    exact congrArg (fun f : K ⟶ A.total => manifolds.reduction.map f q) (Category.comp_id k).symm
  have hcont : Continuous fun t : ℝ => planePoint t 0 :=
    (contMDiff_planePoint_comp (M := line) contMDiff_lineCoord contMDiff_const).continuous.comp
      contMDiff_linePoint.continuous |>.congr fun t => by rw [Function.comp_apply, lineCoord_linePoint]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hopen.preimage hcont) 0 hmem
  obtain ⟨y, ⟨q, hq⟩, hy⟩ : planePoint (ε / 2) 0 ∈ planeOf '' range (manifolds.reduction.map k) :=
    hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith)
  have e := hsign 0 y
  have e' : manifolds.reduction.map D y = y := by
    rw [← hq]
    exact (map_comp_apply k D q).symm.trans
      (congrArg (fun f : K ⟶ A.total => manifolds.reduction.map f q) hD')
  rw [congrArg planeOf e', hy, planeCoord_planePoint_zero] at e
  linarith

/-- The open half plane left of `x = 1`. -/
def leftHalf : Opens planeMan :=
  ⟨{z | planeCoord 0 z < 1}, isOpen_Iio.preimage (continuous_planeCoord 0)⟩

/-- The inclusion of the trivial family of the half plane into that of the plane. -/
def halfIncl : FEmb.trivial manifolds (d := 2) (subObj planeMan leftHalf) rfl pointCart ⟶
    planeTrivial :=
  FEmb.trivialHom (prod.map (manifolds.embedding.map (subIncl planeMan leftHalf)) (𝟙 _))
    ((prod.map_snd _ _).trans (Category.comp_id _))
    (openEmbedding_prod_map_id
      (openEmbedding_embedding_map (subIncl_isOpenEmbedding planeMan leftHalf)) _)

/-- A point of the trivial family of the plane is reached from the half plane exactly when it lies
left of `x = 1`. -/
theorem mem_range_halfIncl (x : planeTrivial.Tot) :
    x ∈ range (manifolds.reduction.map halfIncl.total) ↔ planeCoord 0 (planeOf x) < 1 := by
  have hA : IsStructuredOpenEmbedding manifolds.reduction
      (manifolds.embedding.map (subIncl planeMan leftHalf)) :=
    openEmbedding_embedding_map (subIncl_isOpenEmbedding planeMan leftHalf)
  change x ∈ range (manifolds.reduction.map
    (prod.map (manifolds.embedding.map (subIncl planeMan leftHalf)) (𝟙 pointCart.obj))) ↔ _
  rw [range_of_isPullback (isPullback_prod_map_id _ _) hA]
  constructor
  · rintro ⟨p, hp⟩
    have e : subIncl planeMan leftHalf p = planeOf x := hp
    rw [← e]
    exact (subDiffeo planeMan leftHalf p).2
  · intro h
    exact mem_range_subIncl planeMan leftHalf (x := planeOf x) h

/-- A span has the same germ as its restriction to any open part reaching the core of its
source, and the restriction is again a span. -/
theorem germ_restrict {A B : Bordism S U l m} (s : Bordism.Span A B) {K : S.Obj} (k : K ⟶ s.obj)
    (hk : IsStructuredOpenEmbedding S.reduction k)
    (hc : A.core ⊆ range (S.reduction.map (k ≫ s.left))) :
    ∃ t : Bordism.Span A B, range (S.reduction.map t.left) = range (S.reduction.map (k ≫ s.left)) ∧
      Bordism.Germ.mk t = Bordism.Germ.mk s :=
  ⟨{ obj := K
     left := k ≫ s.left
     right := k ≫ s.right
     openEmbedding_left := openEmbedding_comp hk s.openEmbedding_left
     openEmbedding_right := openEmbedding_comp hk s.openEmbedding_right
     over_base := by rw [Category.assoc, s.over_base, Category.assoc]
     lt_eq := fun i j => Set.ext fun x => by
       rw [mem_preimage, mem_preimage, map_comp_apply, map_comp_apply]
       exact Set.ext_iff.1 (s.lt_eq i j) _
     eq_eq := fun i j => Set.ext fun x => by
       rw [mem_preimage, mem_preimage, map_comp_apply, map_comp_apply]
       exact Set.ext_iff.1 (s.eq_eq i j) _
     gt_eq := fun i j => Set.ext fun x => by
       rw [mem_preimage, mem_preimage, map_comp_apply, map_comp_apply]
       exact Set.ext_iff.1 (s.gt_eq i j) _
     partition_eq := fun x => by rw [map_comp_apply, map_comp_apply, s.partition_eq]
     core_left := hc
     core_right := fun y hy => by
       obtain ⟨g, rfl⟩ := s.core_right hy
       obtain ⟨z, hz⟩ := hc ((s.mem_core_iff g).2 hy)
       rw [map_comp_apply] at hz
       exact ⟨z, by rw [map_comp_apply, s.openEmbedding_left.2.1.injective hz]⟩ }, rfl,
    Bordism.Germ.sound K (𝟙 _) k (openEmbedding_id _) (Category.id_comp _) (Category.id_comp _)
      (by rw [Category.id_comp]; exact hc)⟩

/-- Two spans have the same germ exactly when they agree on an open part reaching the core. -/
theorem germ_eq_iff {A B : Bordism S U l m} (s t : Bordism.Span A B) :
    Bordism.Germ.mk s = Bordism.Germ.mk t ↔
      ∃ (K : S.Obj) (h : K ⟶ s.obj) (h' : K ⟶ t.obj), IsStructuredOpenEmbedding S.reduction h ∧
        h ≫ s.left = h' ≫ t.left ∧ h ≫ s.right = h' ≫ t.right ∧
        A.core ⊆ range (S.reduction.map (h ≫ s.left)) :=
  ⟨fun h => Quotient.exact (s := Bordism.spanSetoid A B) (a := s) (b := t) h,
    fun ⟨K, h, h', ho, hl, hr, hc⟩ => Bordism.Germ.sound K h h' ho hl hr hc⟩

/-- At the crossing of the axes the identity of the plane and its restriction to a half plane
are different spans with one germ: spans are identified up to shrinking around the core, not
only up to isomorphism. -/
theorem exists_spans_same_germ :
    let A := boxBordism (fun _ => ⦋0⦌) fun _ => ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
    ∃ s t : Bordism.Span A A,
      range (manifolds.reduction.map s.left) ≠ range (manifolds.reduction.map t.left) ∧
        Bordism.Germ.mk s = Bordism.Germ.mk t := by
  intro A
  let k : (FEmb.trivial manifolds (d := 2) (subObj planeMan leftHalf) rfl pointCart).total ⟶
      A.total := halfIncl.total
  have hc : A.core ⊆ range (manifolds.reduction.map (k ≫ (Bordism.Span.refl A).left)) := by
    rw [show k ≫ (Bordism.Span.refl A).left = k from Category.comp_id k]
    intro x hx
    refine (mem_range_halfIncl x).2 ?_
    rcases (mem_iInter.1 hx.1 0).2 with h | h
    · exact lt_trans (show planeCoord 0 (planeOf x) < 0 from h) one_pos
    · exact (show planeCoord 0 (planeOf x) = 0 from h).trans_lt one_pos
  obtain ⟨t, ht, he⟩ := germ_restrict (Bordism.Span.refl A) k
    halfIncl.isFiberwiseOpenEmbedding.openEmbedding_of_id hc
  refine ⟨_, t, fun hr => ?_, he.symm⟩
  rw [ht, show k ≫ (Bordism.Span.refl A).left = k from Category.comp_id k] at hr
  obtain ⟨x, hx⟩ := planeOf_surjective (planePoint 2 0)
  have hx' : x ∈ range (manifolds.reduction.map halfIncl.total) :=
    (Set.ext_iff.1 hr x).1 ⟨x, map_id_apply x⟩
  rw [mem_range_halfIncl, hx, planeCoord_planePoint_zero] at hx'
  linarith

/-- Some bordisms have two different germs between them. -/
theorem exists_parallel_germs_ne :
    ∃ (A B : Bordism manifolds (d := 2) pointCart 1 (fun _ => ⦋0⦌)) (f g : A ⟶ B), f ≠ g := by
  obtain ⟨f, hf⟩ := exists_hom_ne_id
  exact ⟨_, _, f, _, hf⟩

/-- Property: the labelling is constant on connected components, so it partitions them. -/
theorem partition_eq_of_connected (A : Bordism S U l m) {s : Set A.family.Tot}
    (hs : IsPreconnected s) {x y : A.family.Tot} (hx : x ∈ s) (hy : y ∈ s) :
    A.partition x = A.partition y :=
  A.isLocallyConstant.apply_eq_of_isPreconnected hs hx hy

/-- A span need not reach every point: only the cores have to be reached. -/
theorem exists_span_not_surjective :
    ∃ (A B : Bordism manifolds (d := 2) pointCart 1 (fun _ => ⦋0⦌)) (s : Bordism.Span A B),
      ¬ Function.Surjective (manifolds.reduction.map s.left) := by
  let A := boxBordism (fun _ => ⦋0⦌) fun _ => ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
  obtain ⟨s, t, hne, -⟩ := exists_spans_same_germ
  by_cases hs : Function.Surjective (manifolds.reduction.map s.left)
  · refine ⟨A, A, t, fun ht => hne ?_⟩
    rw [hs.range_eq, ht.range_eq]
  · exact ⟨A, A, s, hs⟩

/-! ### The presheaf -/

/-- The vertices of the value at `(U, ⟨l⟩, m)` are the bordisms. -/
theorem nonempty_equiv_vertices (x : BordismIndex S d) :
    Nonempty (((upleBordism S d).obj x).obj (op ⦋0⦌) ≃
      Bordism S x.1.1.unop x.1.2 x.2.unop) :=
  ⟨nerveEquiv⟩

/-- A functor on two objects through the category with one morphism takes equalities as
values. -/
theorem exists_eqToHom_of_degenerate {C : Type} [Category C] {y : Fin 1 ⥤ C} {F : Fin 2 ⥤ Fin 1}
    {G : Fin 2 ⥤ C} (h : F ⋙ y = G) {a b : Fin 2} (u : a ⟶ b) :
    ∃ e : G.obj a = G.obj b, G.map u = eqToHom e := by
  subst h
  have e : F.obj a = F.obj b := Subsingleton.elim _ _
  refine ⟨congrArg y.obj e, ?_⟩
  change y.map (F.map u) = _
  rw [Subsingleton.elim (F.map u) (eqToHom e), eqToHom_map]

/-- The germ of the dilation is an edge which is not degenerate: the value is the nerve of the
groupoid and not its set of objects. -/
theorem exists_edge_not_degenerate :
    ∃ x : ((upleBordism manifolds 2).obj ((op pointCart, FinPointed.of 1),
        op fun _ => ⦋0⦌)).obj (op ⦋1⦌),
      x ∉ range (((upleBordism manifolds 2).obj ((op pointCart, FinPointed.of 1),
        op fun _ => ⦋0⦌)).map (SimplexCategory.σ 0).op) := by
  obtain ⟨f, hf⟩ := exists_hom_ne_id
  refine ⟨ComposableArrows.mk₁ f, ?_⟩
  rintro ⟨y, hy⟩
  refine hf ?_
  obtain ⟨e, he⟩ := exists_eqToHom_of_degenerate
    (F := (SimplexCategory.toCat.map (SimplexCategory.σ (n := 0) 0)).toFunctor) hy
    (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
  exact he.trans (eqToHom_refl _ e)

/-- On vertices the structure maps pull back along the base change, compose labels with the
pointed map and reindex the grid. -/
theorem transform_apply (g : U' ⟶ U) (F : FinPointed.of l ⟶ FinPointed.of l') (f : m' ⟶ m)
    (A : Bordism S U l m) (i : Fin d) (j : Fin ((m' i).len + 1))
    (x : (A.transform g F f).family.Tot) :
    ((A.transform g F f).grid.tuple i j).eq =
        S.reduction.map (prod.map (𝟙 _) g.hom) ⁻¹' (A.grid.tuple i ((f i).toOrderHom j)).eq ∧
      (A.transform g F f).partition x =
        F.hom.toFun (A.partition (S.reduction.map (prod.map (𝟙 _) g.hom) x)) ∧
      (upleBordism S d).map (X := ((op U, FinPointed.of l), op m))
          (Y := ((op U', FinPointed.of l'), op m')) ((g.op, F), f.op) =
        nerveMap (Bordism.transformFunctor g F f) :=
  ⟨rfl, rfl, rfl⟩

end

end BordismTest

end StructuredSite

end Manifold
