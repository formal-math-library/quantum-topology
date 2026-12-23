import Canon.AlgebraicTopology.FactorizationHomology.ConicalExcision
import Canon.FactorizationHomology.GluedManifold.Sanity
import Canon.FactorizationHomology.Models.FinsuppTensor
import Canon.InfinityCat.Models.TensorObject
import Canon.InfinityCat.SymmetricMonoidal.Sanity
import Canon.Lemmas.FactorizationHomology.ComponentsGluing
import Canon.Lemmas.FurtherTheory.GluedHomology.DiskInclusion
import Canon.Lemmas.FurtherTheory.GluedHomology.UnitTheory
import Canon.Lemmas.FurtherTheory.GluedHomology.Witnesses.Comparison
import Canon.Lemmas.FurtherTheory.GluedHomology.Witnesses.Components
import Canon.Lemmas.FurtherTheory.GluedHomology.Witnesses.TruthValueTheories
import Canon.Lemmas.FurtherTheory.LeftKanExtension.Pointwise
import Canon.Lemmas.InfinityCat.ColimitUnique
import Canon.Lemmas.InfinityCat.FunTensorRestriction
import Canon.Lemmas.InfinityCat.LocalizationExistence
import Canon.Lemmas.InfinityCat.OperadicNerveMemberEdge
import Canon.Lemmas.InfinityCat.UnitVertexMap
import Canon.Lemmas.FurtherNotions.GluedExcision.LittleIntervals
import Canon.Lemmas.FurtherNotions.GluedExcision.Models.Excision

/-!
# Tests for homology theories of manifolds glued from disks

* For all values: homology theories and disk algebras are symmetric monoidal functors, which send
  disjoint unions to tensor products, and so does factorization homology, which is unique; there is
  exactly one functor that restricts symmetric monoidal functors to disks.
* For all values: ⊗-excision says that for every collar-gluing the canonical morphism from the
  relative tensor product of the values on the pieces over the value on the collar to the value on
  the manifold is an equivalence; its colimit may be taken over the ∞-category of little intervals.
* Truth values: there are two homology theories, the void property and that of being non-empty, and
  restriction to disks is a bijection onto the disk algebras, with factorization homology as its
  inverse; having a compact component is a symmetric monoidal functor that is neither a homology
  theory nor the factorization homology of its restriction to disks.
* Sets with the cartesian product: a commutative monoid `A` is a disk algebra, whose factorization
  homology is the homology theory `M ↦ (π₀ M →₀ A)`.
* Rational vector spaces with the tensor product: the unit theory `M ↦ ℚ` is a homology theory and
  the factorization homology of its restriction to disks.
* The disk algebras are those formed with manifolds that have a finite good cover, and in the
  dimensions zero and one so are the homology theories.
* Restriction to disks agrees with that of the homology theories of `B`-manifolds, along every
  functor that sends `B`-manifolds to finitary manifolds and disks to disks.
-/

namespace FurtherTheory

universe u

open CategoryTheory FactorizationHomology InfinityCat Opposite SSet Simplicial
open InfinityCat.SymmetricMonoidalSanity (vertex_mem_funTensor_iff)

section General

variable {n : ℕ} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} [IsSymmetricMonoidal q]

/-- The homology theories are the symmetric monoidal functors on finitary manifolds that satisfy
⊗-excision. -/
theorem GluedHomologyTheory.exists_toHom_eq_iff {F : (GluedMfldOp.{u} n).1 ⟶ V} :
    (∃ H, toHom n q H = F) ↔ IsGluedExcisive n q F := by
  refine ⟨?_, fun h => ⟨⟨⟨homVertexEquiv _ _ F, (vertex_mem_funTensor_iff _ _ _).2 h.1⟩,
    (vertex_mem_fullSubcomplex_iff _).2 ?_⟩, Equiv.symm_apply_apply _ _⟩⟩
  · rintro ⟨H, rfl⟩
    exact (vertex_mem_fullSubcomplex_iff _).1 H.2
  · change IsGluedExcisive n q ((homVertexEquiv _ _).symm (homVertexEquiv _ _ F))
    rwa [Equiv.symm_apply_apply]

/-- A homology theory is determined by its functor. -/
theorem GluedHomologyTheory.toHom_injective : Function.Injective (toHom.{u} n q) :=
  fun _ _ h => Subtype.ext (Subtype.ext ((homVertexEquiv _ V).symm.injective h))

omit [IsSymmetricMonoidal q] in
/-- A symmetric monoidal functor on finitary manifolds sends the empty manifold to the unit. -/
theorem isUnitVertex_app_pt {F : (GluedMfldOp.{u} n).1 ⟶ V}
    (h : IsSymMonFunctor (GluedMfldOp n).2 q F) (E : GluedMfld.{u} n) [IsEmpty E] :
    IsUnitVertex q (F.app _ (GluedMfldOp.pt E).1) :=
  .map h ⟨_, (GluedMfldOp.isCoCartesianEdge_edge_ofEmpty E).1,
    (GluedMfldOp.isCoCartesianEdge_edge_ofEmpty E).2, OperadicNerve.δ_zero_edge _⟩

omit [IsSymmetricMonoidal q] in
/-- A symmetric monoidal functor on finitary manifolds sends a disjoint union to the tensor
product. -/
theorem isTensorProductOf_app_pt_sum {F : (GluedMfldOp.{u} n).1 ⟶ V}
    (h : IsSymMonFunctor (GluedMfldOp n).2 q F) (M N : GluedMfld.{u} n) :
    IsTensorProductOf q (F.app _ (GluedMfldOp.pt M).1) (F.app _ (GluedMfldOp.pt N).1)
      (F.app _ (GluedMfldOp.pt ⟨TopCat.of (M ⊕ N), isGluedManifold_sum M.2 N.2⟩).1) := by
  obtain ⟨_, _, e, -, -, -, -, he, he'⟩ := GluedMfldOp.exists_isCoCartesianEdge_edge_sum M N
  let X := OperadicNerve.Fam.pair (GluedMfld.forget.{u} n) GluedMfld.continuous_comp M N
  have h₀ {Y Z : OperadicNerve.Fam (GluedMfld.forget.{u} n) GluedMfld.continuous_comp}
      (f : Y ⟶ Z) : V.δ 0 (F.app _ (OperadicNerve.edge f)) = F.app _ (OperadicNerve.vertex Z) :=
    (δ_naturality_apply F 0 _).symm.trans (congrArg (F.app _) (OperadicNerve.δ_zero_edge f))
  have h₁ {Y Z : OperadicNerve.Fam (GluedMfld.forget.{u} n) GluedMfld.continuous_comp}
      (f : Y ⟶ Z) : V.δ 1 (F.app _ (OperadicNerve.edge f)) = F.app _ (OperadicNerve.vertex Y) :=
    (δ_naturality_apply F 1 _).symm.trans (congrArg (F.app _) (OperadicNerve.δ_one_edge f))
  have hq (a) : q.app (op ⦋1⦌) (F.app _ a) = (GluedMfldOp.{u} n).2.app _ a :=
    congrArg (fun φ => φ.app (op ⦋1⦌) a) h.1
  have hi (i : Fin 2) : IsCoCartesianEdge (GluedMfldOp.{u} n).2
      (OperadicNerve.edge (OperadicNerve.Fam.memberHom X i)) :=
    CoherentNerve.isCoCartesianEdge_ofNerve_app_mk₁ _
      (OperadicNerve.Fam.isConstantOnEdges_indexFunctor _ _) _ (fun _ _ => rfl) _
        (OperadicNerve.Fam.isStrictlyCoCartesian_memberHom _ _)
  exact ⟨_, _, _, h.2 _ he', h.2 _ (hi 0), h.2 _ (hi 1), (h₁ _).trans (h₁ _).symm,
    (h₁ _).trans (h₁ _).symm, (hq _).trans he,
    (hq _).trans (OperadicNerve.proj_app_memberHom X rfl 0),
    (hq _).trans (OperadicNerve.proj_app_memberHom X rfl 1), h₀ _, h₀ _, h₀ _⟩

/-- A homology theory sends the empty manifold to the unit. -/
theorem IsGluedExcisive.isUnitVertex_app_pt {F : (GluedMfldOp.{u} n).1 ⟶ V}
    (h : IsGluedExcisive n q F) (E : GluedMfld.{u} n) [IsEmpty E] :
    IsUnitVertex q (F.app _ (GluedMfldOp.pt E).1) :=
  FurtherTheory.isUnitVertex_app_pt h.1 E

/-- A homology theory sends a disjoint union to the tensor product. -/
theorem IsGluedExcisive.isTensorProductOf_app_pt_sum {F : (GluedMfldOp.{u} n).1 ⟶ V}
    (h : IsGluedExcisive n q F) (M N : GluedMfld.{u} n) :
    IsTensorProductOf q (F.app _ (GluedMfldOp.pt M).1) (F.app _ (GluedMfldOp.pt N).1)
      (F.app _ (GluedMfldOp.pt ⟨TopCat.of (M ⊕ N), isGluedManifold_sum M.2 N.2⟩).1) :=
  FurtherTheory.isTensorProductOf_app_pt_sum h.1 M N

/-- The disk algebras are the symmetric monoidal functors on disks. -/
theorem GluedAlgDisk.exists_toHom_eq_iff {G : (GluedDiskOp.{u} n : SSet.{u + 1}) ⟶ V} :
    (∃ A, toHom n q A = G) ↔ IsSymMonFunctor ((GluedDiskOp n).ι ≫ (GluedMfldOp n).2) q G := by
  refine ⟨?_, fun h => ⟨⟨homVertexEquiv _ _ G, (vertex_mem_funTensor_iff _ _ _).2 h⟩,
    Equiv.symm_apply_apply _ _⟩⟩
  rintro ⟨A, rfl⟩
  exact (vertex_mem_fullSubcomplex_iff _).1 A.2.2

/-- A disk algebra is determined by its functor. -/
theorem GluedAlgDisk.toHom_injective : Function.Injective (toHom.{u} n q) :=
  fun _ _ h => Subtype.ext ((homVertexEquiv _ V).symm.injective h)

/-- There is exactly one functor that restricts the symmetric monoidal functors on finitary
manifolds to disks. -/
theorem existsUnique_restriction :
    ∃! res : (FunTensor (GluedMfldOp.{u} n).2 q : SSet) ⟶ (GluedAlgDisk n q).obj,
      res ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫ (MonoidalClosed.pre (GluedDiskOp n).ι).app V :=
  have h := range_pre_le_funTensor (GluedHomology.isSymMonFunctor_diskOp_ι (gluedClass n)) q
  ⟨Subcomplex.lift _ h, Subcomplex.lift_ι _ h, fun _ hres =>
    (cancel_mono (Subcomplex.ι _)).1 (hres.trans (Subcomplex.lift_ι _ h).symm)⟩

/-- The functor that restricts the symmetric monoidal functors on finitary manifolds to disks sends
such a functor to the disk algebra formed by its values on disks. -/
theorem toHom_restriction_app
    {res : (FunTensor (GluedMfldOp.{u} n).2 q : SSet) ⟶ (GluedAlgDisk n q).obj}
    (hres : res ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫ (MonoidalClosed.pre (GluedDiskOp n).ι).app V)
    (F : (FunTensor (GluedMfldOp.{u} n).2 q : SSet) _⦋0⦌) :
    GluedAlgDisk.toHom n q (res.app _ F) = (GluedDiskOp n).ι ≫ (homVertexEquiv _ V).symm F.1 :=
  congrArg (homVertexEquiv _ V).symm (congrArg (fun φ => φ.app (op ⦋0⦌) F) hres)

/-- There is exactly one restriction functor from homology theories to disk algebras. -/
theorem existsUnique_isGluedDiskRestriction :
    ∃! ev : GluedHomologyTheory.{u} n q ⟶ GluedAlgDisk n q, IsGluedDiskRestriction n q ev := by
  obtain ⟨res, hres, h⟩ := existsUnique_restriction (n := n) (q := q)
  refine ⟨ObjectProperty.homMk ((InfinityCat.fullSubcomplex _ _).ι ≫ res), ⟨res, hres, rfl⟩, ?_⟩
  rintro ev ⟨res', hres', hev⟩
  exact InducedCategory.hom_ext (hev.trans (congrArg _ (h res' hres')))

/-- A functor from homology theories to disk algebras is the restriction functor when its
composition with the inclusion of disk algebras in all functors on disks is precomposition with the
inclusion of disks in manifolds. -/
theorem isGluedDiskRestriction_iff {ev : GluedHomologyTheory.{u} n q ⟶ GluedAlgDisk n q} :
    IsGluedDiskRestriction n q ev ↔ ev.hom ≫ Subcomplex.ι _ =
      (InfinityCat.fullSubcomplex _ _).ι ≫ Subcomplex.ι _ ≫
        (MonoidalClosed.pre (GluedDiskOp.{u} n).ι).app V := by
  obtain ⟨res, hres, -⟩ := existsUnique_restriction (n := n) (q := q)
  exact ⟨fun ⟨_, hres', hev⟩ => (congrArg (· ≫ Subcomplex.ι _) hev).trans
      ((Category.assoc _ _ _).trans (congrArg _ hres')),
    fun h => ⟨res, hres, (cancel_mono (Subcomplex.ι _)).1
      (h.trans ((congrArg _ hres.symm).trans (Category.assoc _ _ _).symm))⟩⟩

/-- The restriction functor sends a homology theory to the disk algebra formed by its values on
disks. -/
theorem IsGluedDiskRestriction.toHom_app {ev : GluedHomologyTheory.{u} n q ⟶ GluedAlgDisk n q}
    (h : IsGluedDiskRestriction n q ev) (F : (GluedHomologyTheory.{u} n q).obj _⦋0⦌) :
    GluedAlgDisk.toHom n q (ev.hom.app _ F) =
      (GluedDiskOp n).ι ≫ GluedHomologyTheory.toHom n q F :=
  let ⟨_, hres, hev⟩ := h
  (congrArg (fun φ => GluedAlgDisk.toHom n q (φ.app (op ⦋0⦌) F)) hev).trans
    (toHom_restriction_app hres F.1)

/-- Restriction to disks agrees with that of the homology theories of `B`-manifolds, which are
conically smooth and may be stratified.  Let `Φ` send `B`-manifolds to finitary manifolds, and disks
to disks by `φ`.  If the theory `H` of `B`-manifolds is the homology theory `F` along `Φ`, then the
algebra to which `H` restricts is the algebra to which `F` restricts, along `φ`. -/
theorem IsGluedDiskRestriction.toHom_app_of_isDiskRestriction {V : SSet.{1}} {q : V ⟶ NFin.{1}}
    [IsSymmetricMonoidal q] {B : CategoryOfBasics} {P : ∀ (X : Type) [TopologicalSpace X], Prop}
    {ev : GluedHomologyTheory.{0} n q ⟶ GluedAlgDisk n q} (hev : IsGluedDiskRestriction n q ev)
    {res : BManifold.HomologyTheory B q P ⟶ BManifold.AlgDisk B q P}
    (hres : BManifold.IsDiskRestriction q res)
    {Φ : BManifold.mfldTensor B P ⟶ (GluedMfldOp.{0} n).1}
    {φ : (BManifold.Disk B P : SSet.{1}) ⟶ (GluedDiskOp.{0} n : SSet.{1})}
    (hφ : φ ≫ (GluedDiskOp n).ι = (BManifold.Disk B P).ι ≫ Φ)
    {H : (BManifold.HomologyTheory B q P).obj _⦋0⦌} {F : (GluedHomologyTheory.{0} n q).obj _⦋0⦌}
    (hHF : BManifold.HomologyTheory.toHom q H = Φ ≫ GluedHomologyTheory.toHom n q F) :
    BManifold.AlgDisk.toHom q (res.hom.app _ H) =
      φ ≫ GluedAlgDisk.toHom n q (ev.hom.app _ F) := by
  obtain ⟨R, hR, h⟩ := hres
  have hH : BManifold.AlgDisk.toHom q (res.hom.app _ H) =
      (BManifold.Disk B P).ι ≫ BManifold.HomologyTheory.toHom q H :=
    (congrArg (fun ψ => BManifold.AlgDisk.toHom q (ψ.app (op ⦋0⦌) H)) h).trans
      (congrArg (homVertexEquiv _ V).symm (congrArg (fun ψ => ψ.app (op ⦋0⦌) H.1) hR))
  rw [hH, hHF, hev.toHom_app, ← Category.assoc, ← hφ, Category.assoc]

/-- On a disjoint union of disks the factorization homology with coefficients in a disk algebra is
the value of the algebra. -/
theorem IsGluedFactorizationHomology.app_eq {A : (GluedAlgDisk.{u} n q).obj _⦋0⦌}
    {F : (GluedMfldOp.{u} n).1 ⟶ V} (hF : IsGluedFactorizationHomology n q A F)
    (D : (GluedDiskOp.{u} n : SSet.{u + 1}) _⦋0⦌) :
    F.app _ D.1 = (GluedAlgDisk.toHom n q A).app _ D :=
  congrArg (fun φ => φ.app (op ⦋0⦌) D) hF.1.2

/-- Factorization homology sends the empty manifold to the unit. -/
theorem IsGluedFactorizationHomology.isUnitVertex_app_pt {A : (GluedAlgDisk.{u} n q).obj _⦋0⦌}
    {F : (GluedMfldOp.{u} n).1 ⟶ V} (hF : IsGluedFactorizationHomology n q A F)
    (E : GluedMfld.{u} n) [IsEmpty E] : IsUnitVertex q (F.app _ (GluedMfldOp.pt E).1) :=
  FurtherTheory.isUnitVertex_app_pt hF.1.1 E

/-- Factorization homology sends a disjoint union to the tensor product. -/
theorem IsGluedFactorizationHomology.isTensorProductOf_app_pt_sum
    {A : (GluedAlgDisk.{u} n q).obj _⦋0⦌} {F : (GluedMfldOp.{u} n).1 ⟶ V}
    (hF : IsGluedFactorizationHomology n q A F) (M N : GluedMfld.{u} n) :
    IsTensorProductOf q (F.app _ (GluedMfldOp.pt M).1) (F.app _ (GluedMfldOp.pt N).1)
      (F.app _ (GluedMfldOp.pt ⟨TopCat.of (M ⊕ N), isGluedManifold_sum M.2 N.2⟩).1) :=
  FurtherTheory.isTensorProductOf_app_pt_sum hF.1.1 M N

/-- Every functor is at the disjoint unions of disks a left Kan extension of its restriction to
them, so that factorization homology is a condition at the other manifolds only. -/
theorem isLeftKanExtendedAt_of_mem_gluedDiskOp {F : (GluedMfldOp.{u} n).1 ⟶ V}
    (hF : F ≫ q = (GluedMfldOp n).2) {D : GluedMfld.{u} n}
    (hD : (GluedMfldOp.pt D).1 ∈ (GluedDiskOp n).obj (op ⦋0⦌)) :
    IsLeftKanExtendedAt q (GluedMfldOp n).2 (GluedDiskOp n) F (GluedMfldOp.pt D) :=
  LeftKanExtension.isLeftKanExtendedAt_of_mem
    (fun _ _ h => (GluedDiskOp.mem_iff_forall_vertex _).2 h) hF hD

/-- Factorization homology is unique: two functors that are the factorization homology with
coefficients in the same disk algebra have equivalent values at every manifold. -/
theorem IsGluedFactorizationHomology.exists_isInvertibleEdge {A : (GluedAlgDisk.{u} n q).obj _⦋0⦌}
    {F G : (GluedMfldOp.{u} n).1 ⟶ V} (hF : IsGluedFactorizationHomology n q A F)
    (hG : IsGluedFactorizationHomology n q A G) (M : GluedMfld.{u} n) :
    ∃ e : Edge (F.app _ (GluedMfldOp.pt M).1) (G.app _ (GluedMfldOp.pt M).1),
      IsInvertibleEdge e := by
  obtain ⟨h, x, hd, hx, hcol⟩ := hF.2 M
  obtain ⟨h', y, hd', hy, hcol'⟩ := hG.2 M
  have hp : ι₀ ≫ h = ι₀ ≫ h' := by
    rw [← cancel_mono (underlying q).ι, Category.assoc, Category.assoc, hd, hd']
    refine (ι₀_cocone_preimage_comp _ _ _ F).trans
      (.trans ?_ (ι₀_cocone_preimage_comp _ _ _ G).symm)
    rw [Category.assoc, Category.assoc, hF.1.2, hG.1.2]
  obtain ⟨e, he⟩ := hcol.exists_isInvertibleEdge hcol' hp
  have he' := he.map (underlying q).ι
  exact ⟨.mk (e.map (underlying q).ι).edge ((e.map _).src_eq.trans hx) ((e.map _).tgt_eq.trans hy),
    isInvertibleEdge_of_edge_eq (f := e.map (underlying q).ι) rfl he'⟩

end General

section RelativeTensorProduct

open MonoidalCategory
open FurtherNotions.GluedExcision (IsIsotopyEdge IsMemberGluing isColimitCocone_iff_of_isLocalizationAt
  isRelativeTensorProduct_iff)

variable {n : ℕ} {V : SSet.{u + 1}}

/-- The algebra of a collar-gluing `f` of a finitary manifold, with finitary pieces and collar:
its value on an open interval `U`, or on a finite disjoint union of such intervals, is the value of
the functor on the product of the level set over `0` with `U`. -/
theorem algebra_app_pt {M : GluedMfld.{u} n} {f : C(M, ℝ)}
    (h : IsMemberGluing (P := gluedClass n) (M := M) f) (F : (GluedMfldOp.{u} n).1 ⟶ V) {U : Set ℝ}
    (hU : IntervalOp.IsDiscLike Set.univ U) :
    (h.algebra F).app _ (IntervalOp.pt hU) = F.app _ (GluedMfldOp.pt ⟨TopCat.of
      ((Prod.snd : (f ⁻¹' {(0 : ℝ)}) × ℝ → ℝ) ⁻¹' U), h.mem_preimage_height hU⟩).1 :=
  rfl

/-- The pair of modules of a collar-gluing `f`: its value on `[-1, 1)` is the value of the functor
on the piece `f ⁻¹' [-1, 1)`, and its value on `(-1, 1]` is that on the other piece. -/
theorem pair_app_pt {M : GluedMfld.{u} n} {f : C(M, ℝ)}
    (h : IsMemberGluing (P := gluedClass n) (M := M) f) (F : (GluedMfldOp.{u} n).1 ⟶ V) {U : Set ℝ}
    (hU : IntervalOp.IsDiscLike (Set.Icc (-1 : ℝ) 1) U) :
    (h.pair F).app _ (IntervalOp.pt hU) =
      F.app _ (GluedMfldOp.pt ⟨TopCat.of (f ⁻¹' U), h.mem_preimage hU⟩).1 :=
  rfl

variable {q : V ⟶ NFin.{u + 1}} [IsSymmetricMonoidal q]

/-- A symmetric monoidal functor `F` satisfies ⊗-excision exactly when for every collar-gluing of a
finitary manifold `M`, with finitary pieces and collar, the inclusions exhibit `F(M)` as the
relative tensor product of the values on the two pieces over the value on the collar. -/
theorem isGluedExcisive_iff_isRelativeTensorProduct {F : (GluedMfldOp.{u} n).1 ⟶ V} :
    IsGluedExcisive n q F ↔ IsSymMonFunctor (GluedMfldOp n).2 q F ∧
      ∀ (M : GluedMfld.{u} n) (f : C(M, ℝ)) (h : IsMemberGluing (P := gluedClass n) (M := M) f),
        IsRelativeTensorProduct q (h.algebra F) (h.pair F) (h.cocone F) :=
  FurtherNotions.GluedExcision.isExcisive_iff (P := gluedClass n)

/-- A symmetric monoidal functor `F` satisfies ⊗-excision exactly when for every collar-gluing of a
finitary manifold `M`, with finitary pieces and collar, the relative tensor product of the values on
the two pieces over the value on the collar exists, and the canonical morphism from it to `F(M)` is
an equivalence. -/
theorem isGluedExcisive_iff_isInvertibleEdge {F : (GluedMfldOp.{u} n).1 ⟶ V} :
    IsGluedExcisive n q F ↔ IsSymMonFunctor (GluedMfldOp n).2 q F ∧
      ∀ (M : GluedMfld.{u} n) (f : C(M, ℝ)) (h : IsMemberGluing (P := gluedClass n) (M := M) f),
        (∃ t, IsRelativeTensorProduct q (h.algebra F) (h.pair F) t) ∧
          ∀ {y z : (underlying q : SSet.{u + 1}) _⦋0⦌} (c : Edge y z),
            h.IsCanonicalMorphism F q c → IsInvertibleEdge c :=
  FurtherNotions.GluedExcision.isExcisive_iff_isInvertibleEdge (P := gluedClass n)

/-- There is an ∞-category of little intervals: the localization of the ordered set of disc-like
open subsets of `[-1, 1]` at the isotopy equivalences. -/
theorem exists_isLocalizationAt_isIsotopyEdge :
    ∃ (D : SSet.{u + 1}) (L : nerve (IntervalOp.Disc.{u} (Set.Icc (-1 : ℝ) 1)) ⟶ D),
      Quasicategory D ∧ IsLocalizationAt IsIsotopyEdge L :=
  exists_isLocalizationAt _

/-- **Excision over the ∞-category of little intervals.**  Let `L` be the localization of the
ordered set of disc-like open subsets of `[-1, 1]` at the isotopy equivalences.  A symmetric
monoidal functor `F` satisfies ⊗-excision exactly when for every collar-gluing `f` of a finitary
manifold, with finitary pieces and collar, the cocone of the values of `F` on the preimages
`f ⁻¹' U`, with the value on the manifold as vertex, extends along `L` to a colimit cocone. -/
theorem isGluedExcisive_iff_of_isLocalizationAt {D : SSet.{u + 1}} [Quasicategory D]
    {L : nerve (IntervalOp.Disc.{u} (Set.Icc (-1 : ℝ) 1)) ⟶ D}
    (hL : IsLocalizationAt IsIsotopyEdge L) {F : (GluedMfldOp.{u} n).1 ⟶ V} :
    IsGluedExcisive n q F ↔ IsSymMonFunctor (GluedMfldOp n).2 q F ∧
      ∀ (M : GluedMfld.{u} n) (f : C(M, ℝ)) (h : IsMemberGluing (P := gluedClass n) (M := M) f),
        ∃ (c : nerve (IntervalOp.Disc.{u} (Set.Icc (-1 : ℝ) 1)) ⊗ Δ[1] ⟶
            (underlying q : SSet.{u + 1})) (b : D ⊗ Δ[1] ⟶ (underlying q : SSet.{u + 1}))
          (y : (underlying q : SSet.{u + 1}) _⦋0⦌),
          c ≫ (underlying q).ι = h.cocone F ∧ IsColimitCocone b y ∧
            AreNaturallyEquivalent c (L ▷ Δ[1] ≫ b) := by
  refine isGluedExcisive_iff_isRelativeTensorProduct.trans (and_congr_right fun hF =>
    forall₃_congr fun M f h => ?_)
  have key {c : nerve (IntervalOp.Disc.{u} (Set.Icc (-1 : ℝ) 1)) ⊗ Δ[1] ⟶
      (underlying q : SSet.{u + 1})} {x} (hc : c ≫ (underlying q).ι = h.cocone F)
      (h₁ : ι₁ ≫ c = SSet.const x) :=
    have h₀ := (congrArg (ι₀ ≫ ·) hc).trans (h.ι₀_cocone F)
    (isRelativeTensorProduct_iff (h.isModulePair hF) h₀ h₁).trans
      (isColimitCocone_iff_of_isLocalizationAt hL (h.isModulePair hF).2.1 h₀ h₁)
  obtain ⟨c, x, hc, h₁⟩ := h.exists_comp_eq_cocone hF.1
  constructor
  · intro H
    obtain ⟨b, y, hb⟩ := (key hc h₁).1 (hc ▸ H)
    exact ⟨c, b, y, hc, hb⟩
  · rintro ⟨c', b, y, hc', hb⟩
    obtain rfl : c' = c := (cancel_mono (underlying q).ι).1 (hc'.trans hc.symm)
    exact hc ▸ (key hc h₁).2 ⟨b, y, hb⟩

end RelativeTensorProduct

section TruthValues

open OperadicNerve (ofInvariant)

variable {n : ℕ}

/-- Being non-empty is a homology theory with values in truth values. -/
theorem isGluedExcisive_nonempty (n : ℕ) :
    IsGluedExcisive n PropFam.proj.{u + 1} (ofInvariant (U := GluedMfld.forget n)
      (hC := GluedMfld.continuous_comp) (fun M => Nonempty M) fun _ _ g h => h.map g.1) :=
  GluedHomology.isExcisive_ofInvariant_nonempty (gluedClass n)

/-- The void property is a homology theory with values in truth values, the one that sends every
manifold to the unit. -/
theorem isGluedExcisive_false (n : ℕ) :
    IsGluedExcisive n PropFam.proj.{u + 1} (ofInvariant (U := GluedMfld.forget.{u} n)
      (hC := GluedMfld.continuous_comp) (fun _ => False) fun _ _ _ h => h) :=
  (GluedHomology.isExcisive_ofInvariant_iff (P := gluedClass n) _ _).2
    ⟨⟨fun _ _ h => h, fun _ _ h => h.elim⟩, fun _ _ _ _ _ _ h => h.elim⟩

/-- The homology theories with values in truth values are the void property and that of being
non-empty. -/
theorem IsGluedExcisive.eq_or_eq {F : (GluedMfldOp.{u} n).1 ⟶ nerve PropFam}
    (h : IsGluedExcisive n PropFam.proj F) :
    F = ofInvariant (fun _ => False) (fun _ _ _ h => h) ∨
      F = ofInvariant (U := GluedMfld.forget n) (hC := GluedMfld.continuous_comp)
        (fun M => Nonempty M) fun _ _ g h => h.map g.1 :=
  GluedHomology.eq_or_eq_of_isExcisive (P := gluedClass n) (isGluedClass_isGluedManifold n) h

/-- A property that is a homology theory is void or that of being non-empty. -/
theorem IsGluedExcisive.forall_not_or_forall_iff_nonempty (Q : GluedMfld.{u} n → Prop)
    (hQ : ∀ ⦃M N⦄, (M ⟶ N) → Q M → Q N)
    (h : IsGluedExcisive n PropFam.proj.{u + 1} (ofInvariant (U := GluedMfld.forget n)
      (hC := GluedMfld.continuous_comp) Q hQ)) :
    (∀ M, ¬ Q M) ∨ ∀ M : GluedMfld.{u} n, Q M ↔ Nonempty M :=
  GluedHomology.forall_not_or_forall_iff_nonempty (P := gluedClass n) Q hQ
    (isGluedClass_isGluedManifold n) h

/-- Non-example. The property that every manifold has is no homology theory: the empty manifold does
not go to the unit, which is the truth value "false". -/
theorem not_isGluedExcisive_true (n : ℕ) :
    ¬ IsGluedExcisive n PropFam.proj.{u + 1} (ofInvariant (U := GluedMfld.forget.{u} n)
      (hC := GluedMfld.continuous_comp) (fun _ => True) fun _ _ _ h => h) := fun h =>
  let E : GluedMfld.{u} n := ⟨TopCat.of PEmpty, isGluedManifold_of_isEmpty n⟩
  (h.forall_not_or_forall_iff_nonempty _ _).elim (fun h => h E trivial)
    fun h => (not_nonempty_iff.2 (inferInstanceAs (IsEmpty PEmpty))) ((h E).1 trivial)

/-- Non-example. In positive dimension some symmetric monoidal functor with values in truth values
satisfies no ⊗-excision: the property of having a compact component. -/
theorem exists_isSymMonFunctor_not_isGluedExcisive (hn : n ≠ 0) :
    ∃ F : (GluedMfldOp.{u} n).1 ⟶ nerve PropFam,
      IsSymMonFunctor (GluedMfldOp n).2 PropFam.proj F ∧ ¬ IsGluedExcisive n PropFam.proj F :=
  let ⟨_, _, h, h', _⟩ := GluedHomology.exists_isSymMonFunctor_not_isExcisive (P := gluedClass n) hn
    (isGluedClass_isGluedManifold n)
  ⟨_, h, h'⟩

/-- Non-example. In positive dimension some symmetric monoidal functor with values in truth values
is the functor of no homology theory. -/
theorem GluedHomologyTheory.exists_isSymMonFunctor_forall_toHom_ne (hn : n ≠ 0) :
    ∃ F : (GluedMfldOp.{u} n).1 ⟶ nerve PropFam,
      IsSymMonFunctor (GluedMfldOp n).2 PropFam.proj F ∧ ∀ H, toHom n PropFam.proj H ≠ F :=
  let ⟨F, h, h'⟩ := exists_isSymMonFunctor_not_isGluedExcisive hn
  ⟨F, h, fun H hH => h' (exists_toHom_eq_iff.1 ⟨H, hH⟩)⟩

/-- Non-example. Some map from disks to truth values over the pointed finite sets is the functor of
no disk algebra: the restriction of the property that every manifold has, which the unit has not. -/
theorem GluedAlgDisk.exists_forall_toHom_ne (n : ℕ) :
    ∃ G : (GluedDiskOp.{u} n : SSet) ⟶ nerve PropFam,
      G ≫ PropFam.proj = (GluedDiskOp n).ι ≫ (GluedMfldOp n).2 ∧
        ∀ A, toHom n PropFam.proj A ≠ G := by
  refine ⟨(GluedDiskOp n).ι ≫ ofInvariant (fun _ => True) fun _ _ _ h => h,
    (Category.assoc _ _ _).trans (congrArg _ (OperadicNerve.ofInvariant_comp_proj _ _)),
    fun A hA => ?_⟩
  let E : GluedMfld.{u} n := ⟨TopCat.of PEmpty, isGluedManifold_of_isEmpty n⟩
  have : IsEmpty E := inferInstanceAs (IsEmpty PEmpty)
  let F := OperadicNerve.Fam.Hom.ofEmpty (OperadicNerve.Fam.singleObj (GluedMfld.forget.{u} n)
    GluedMfld.continuous_comp E)
  have hF : OperadicNerve.edge F ∈ (GluedDiskOp n).obj (op ⦋1⦌) := mem_fullSubcomplex_of_edge
    (.mk _ (OperadicNerve.δ_one_edge F) (OperadicNerve.δ_zero_edge F)) (fun i => i.elim0)
    ((vertex_mem_fullSubcomplex_iff _).1 (GluedDiskOp.pt_mem_of_isEmpty E))
  have h := (exists_toHom_eq_iff.1 ⟨A, hA⟩).2 ⟨_, hF⟩ (isCoCartesianEdge_fullSubcomplex_ι_comp _ _ _
    (GluedMfldOp.isCoCartesianEdge_edge_ofEmpty E).2)
  have h' : IsCoCartesianEdge PropFam.proj.{u + 1} ((ofInvariant (U := GluedMfld.forget.{u} n)
    (hC := GluedMfld.continuous_comp) (fun _ => True) fun _ _ _ h => h).app _
      (OperadicNerve.edge F)) := h
  rw [OperadicNerve.ofInvariant_app_edge, PropFam.isCoCartesianEdge_iff] at h'
  obtain ⟨i, -⟩ := (h' (0 : Fin 1)).1 trivial
  exact i.elim0

/-- There are two disk algebras with values in truth values, the void one and that of being
non-empty. -/
theorem GluedAlgDisk.toHom_eq_or_eq (A : (GluedAlgDisk.{u} n PropFam.proj).obj _⦋0⦌) :
    toHom n PropFam.proj A = (GluedDiskOp n).ι ≫ ofInvariant (fun _ => False) (fun _ _ _ h => h) ∨
      toHom n PropFam.proj A = (GluedDiskOp n).ι ≫ ofInvariant (U := GluedMfld.forget n)
        (hC := GluedMfld.continuous_comp) (fun M => Nonempty M) fun _ _ g h => h.map g.1 :=
  GluedHomology.eq_or_eq_of_isSymMonFunctor (P := gluedClass n) (exists_toHom_eq_iff.1 ⟨A, rfl⟩)

/-- With values in truth values the restriction of homology theories to disks is bijective on
objects, as it has to be by the theorem of Ayala and Francis. -/
theorem IsGluedDiskRestriction.bijective_app
    {ev : GluedHomologyTheory.{u} n PropFam.proj.{u + 1} ⟶ GluedAlgDisk n PropFam.proj}
    (h : IsGluedDiskRestriction n PropFam.proj ev) : Function.Bijective (ev.hom.app (op ⦋0⦌)) := by
  refine ⟨fun F G hFG => GluedHomologyTheory.toHom_injective ?_, fun A => ?_⟩
  · have h' : (GluedDiskOp n).ι ≫ GluedHomologyTheory.toHom n PropFam.proj F =
        (GluedDiskOp n).ι ≫ GluedHomologyTheory.toHom n PropFam.proj G := by
      rw [← h.toHom_app, ← h.toHom_app, hFG]
    have key := fun H => (GluedHomologyTheory.exists_toHom_eq_iff.1 ⟨H, rfl⟩).eq_or_eq (n := n)
    have hne := GluedHomology.ι_comp_ofInvariant_false_ne (gluedClass.{u} n)
    rcases key F with hF | hF <;> rcases key G with hG | hG <;> rw [hF, hG] at h' ⊢
    exacts [(hne h').elim, (hne h'.symm).elim]
  · rcases GluedAlgDisk.toHom_eq_or_eq A with hA | hA
    · obtain ⟨H, hH⟩ := GluedHomologyTheory.exists_toHom_eq_iff.2 (isGluedExcisive_false.{u} n)
      exact ⟨H, GluedAlgDisk.toHom_injective ((h.toHom_app H).trans (hH ▸ hA.symm))⟩
    · obtain ⟨H, hH⟩ := GluedHomologyTheory.exists_toHom_eq_iff.2 (isGluedExcisive_nonempty.{u} n)
      exact ⟨H, GluedAlgDisk.toHom_injective ((h.toHom_app H).trans (hH ▸ hA.symm))⟩

/-- Non-example. With values in truth values no constant functor from homology theories to disk
algebras is the restriction functor. -/
theorem not_isGluedDiskRestriction_const (A : (GluedAlgDisk.{u} n PropFam.proj).obj _⦋0⦌) :
    ¬ IsGluedDiskRestriction n PropFam.proj (ObjectProperty.homMk (SSet.const A)) := fun h => by
  obtain ⟨F, hF⟩ := GluedHomologyTheory.exists_toHom_eq_iff.2 (isGluedExcisive_false.{u} n)
  obtain ⟨G, hG⟩ := GluedHomologyTheory.exists_toHom_eq_iff.2 (isGluedExcisive_nonempty.{u} n)
  exact GluedHomology.ι_comp_ofInvariant_false_ne (gluedClass n) ((congrArg _ hF.symm).trans
    ((h.toHom_app F).symm.trans ((h.toHom_app G).trans (congrArg _ hG))))

/-- Restriction to disks is an equivalence on the homology theories only: in positive dimension two
symmetric monoidal functors with values in truth values have the same restriction to disks, the void
property and that of having a compact component. -/
theorem not_injective_restriction (hn : n ≠ 0)
    {res : (FunTensor (GluedMfldOp.{u} n).2 PropFam.proj : SSet) ⟶
      (GluedAlgDisk n PropFam.proj).obj}
    (hres : res ≫ Subcomplex.ι _ =
      Subcomplex.ι _ ≫ (MonoidalClosed.pre (GluedDiskOp n).ι).app _) :
    ¬ Function.Injective (res.app (op ⦋0⦌)) := fun h => by
  obtain ⟨Q, hQ, hF, hF', -, hD⟩ := GluedHomology.exists_isSymMonFunctor_not_isExcisive.{u}
    (P := gluedClass n) hn (isGluedClass_isGluedManifold n)
  have hG := isGluedExcisive_false.{u} n
  have key (F : (GluedMfldOp.{u} n).1 ⟶ nerve PropFam.{u + 1})
      (hF : IsSymMonFunctor (GluedMfldOp n).2 PropFam.proj F) :
      GluedAlgDisk.toHom n PropFam.proj
        (res.app _ ⟨homVertexEquiv _ _ F, (vertex_mem_funTensor_iff _ _ _).2 hF⟩) =
          (GluedDiskOp n).ι ≫ F :=
    (toHom_restriction_app hres _).trans (congrArg _ (Equiv.symm_apply_apply _ _))
  have h' := h (GluedAlgDisk.toHom_injective ((key _ hF).trans
    (((GluedHomology.ι_comp_ofInvariant_eq_iff hQ fun _ _ _ h => h).2 fun D hD' =>
      iff_false_intro (hD D hD')).trans (key _ hG.1).symm)))
  exact hF' ((homVertexEquiv _ _).injective (congrArg Subtype.val h') ▸ hG)

/-- Being non-empty is the factorization homology of its restriction to disks. -/
theorem exists_isGluedFactorizationHomology_nonempty (n : ℕ) :
    ∃ A, IsGluedFactorizationHomology n PropFam.proj.{u + 1} A
      (ofInvariant (U := GluedMfld.forget n) (hC := GluedMfld.continuous_comp)
        (fun M => Nonempty M) fun _ _ g h => h.map g.1) := by
  obtain ⟨ev, hev, -⟩ := existsUnique_isGluedDiskRestriction (n := n) (q := PropFam.proj.{u + 1})
  obtain ⟨H, hH⟩ := GluedHomologyTheory.exists_toHom_eq_iff.2 (isGluedExcisive_nonempty.{u} n)
  exact ⟨ev.hom.app _ H, ⟨(isGluedExcisive_nonempty n).1,
    ((hev.toHom_app H).trans (congrArg _ hH)).symm⟩,
      fun M => GluedHomology.isLeftKanExtendedAt_ofInvariant_nonempty (P := gluedClass n) M⟩

/-- With values in truth values two functors that are the factorization homology with coefficients
in the same disk algebra are equal. -/
theorem IsGluedFactorizationHomology.eq {A : (GluedAlgDisk.{u} n PropFam.proj).obj _⦋0⦌}
    {F G : (GluedMfldOp.{u} n).1 ⟶ nerve PropFam}
    (hF : IsGluedFactorizationHomology n PropFam.proj A F)
    (hG : IsGluedFactorizationHomology n PropFam.proj A G) : F = G := by
  obtain ⟨Q, hQ, rfl⟩ := GluedHomology.exists_eq_ofInvariant GluedMfld.injective_forget_map hF.1.1
  obtain ⟨R, hR, rfl⟩ := GluedHomology.exists_eq_ofInvariant GluedMfld.injective_forget_map hG.1.1
  have h := (GluedHomology.ι_comp_ofInvariant_eq_iff (P := gluedClass n) hQ hR).1
    (hF.1.2.trans hG.1.2.symm)
  have key (M : GluedMfld.{u} n) : Q M ↔ R M := by
    refine ⟨fun hM => ?_, fun hM => ?_⟩
    · obtain ⟨D, hD, ⟨g⟩, hD'⟩ := (GluedHomology.isLeftKanExtendedAt_ofInvariant_iff
        (P := gluedClass n) Q hQ M).1 (hF.2 M) hM
      exact hR g ((h D hD).1 hD')
    · obtain ⟨D, hD, ⟨g⟩, hD'⟩ := (GluedHomology.isLeftKanExtendedAt_ofInvariant_iff
        (P := gluedClass n) R hR M).1 (hG.2 M) hM
      exact hQ g ((h D hD).2 hD')
  obtain rfl : Q = R := funext fun M => propext (key M)
  rfl

/-- With values in truth values every disk algebra extends to a homology theory. -/
theorem GluedAlgDisk.exists_isGluedExcisive (A : (GluedAlgDisk.{u} n PropFam.proj).obj _⦋0⦌) :
    ∃ F, IsGluedExcisive n PropFam.proj F ∧ (GluedDiskOp n).ι ≫ F = toHom n PropFam.proj A :=
  (toHom_eq_or_eq A).elim (fun h => ⟨_, isGluedExcisive_false n, h.symm⟩)
    fun h => ⟨_, isGluedExcisive_nonempty n, h.symm⟩

/-- With values in truth values the factorization homology with coefficients in a disk algebra `A`
is the homology theory that extends `A`, as it has to be by the theorem of Ayala and Francis. -/
theorem isGluedFactorizationHomology_iff {A : (GluedAlgDisk.{u} n PropFam.proj).obj _⦋0⦌}
    {F : (GluedMfldOp.{u} n).1 ⟶ nerve PropFam} :
    IsGluedFactorizationHomology n PropFam.proj A F ↔ IsGluedExcisive n PropFam.proj F ∧
      (GluedDiskOp n).ι ≫ F = GluedAlgDisk.toHom n PropFam.proj A := by
  have key {F} (h : IsGluedExcisive n PropFam.proj F ∧
      (GluedDiskOp n).ι ≫ F = GluedAlgDisk.toHom n PropFam.proj A) :
      IsGluedFactorizationHomology n PropFam.proj A F := by
    refine ⟨⟨h.1.1, h.2⟩, fun M => ?_⟩
    rcases h.1.eq_or_eq with rfl | rfl
    exacts [(GluedHomology.isLeftKanExtendedAt_ofInvariant_iff (P := gluedClass n) _ _ M).2
      False.elim, GluedHomology.isLeftKanExtendedAt_ofInvariant_nonempty (P := gluedClass n) M]
  obtain ⟨G, hG⟩ := GluedAlgDisk.exists_isGluedExcisive A
  exact ⟨fun hF => hF.eq (key hG) ▸ hG, key⟩

/-- With values in truth values there is exactly one factorization homology with coefficients in a
disk algebra. -/
theorem existsUnique_isGluedFactorizationHomology
    (A : (GluedAlgDisk.{u} n PropFam.proj).obj _⦋0⦌) :
    ∃! F, IsGluedFactorizationHomology n PropFam.proj A F :=
  let ⟨F, hF⟩ := GluedAlgDisk.exists_isGluedExcisive A
  have h := isGluedFactorizationHomology_iff.2 hF
  ⟨F, h, fun _ h' => h'.eq h⟩

/-- Non-example. In positive dimension some symmetric monoidal functor with values in truth values
is not the factorization homology of its restriction to disks: the property of having a compact
component, which no disjoint union of disks has. -/
theorem exists_isSymMonFunctor_not_isGluedFactorizationHomology (hn : n ≠ 0) :
    ∃ (F : (GluedMfldOp.{u} n).1 ⟶ nerve PropFam) (A : (GluedAlgDisk n PropFam.proj).obj _⦋0⦌),
      IsSymMonFunctor (GluedMfldOp n).2 PropFam.proj F ∧
        (GluedDiskOp n).ι ≫ F = GluedAlgDisk.toHom n PropFam.proj A ∧
          ¬ IsGluedFactorizationHomology n PropFam.proj A F := by
  obtain ⟨Q, hQ, h, -, ⟨M, hM⟩, hD⟩ := GluedHomology.exists_isSymMonFunctor_not_isExcisive
    (P := gluedClass n) hn (isGluedClass_isGluedManifold n)
  have hι := GluedHomology.isSymMonFunctor_diskOp_ι (gluedClass.{u} n)
  obtain ⟨A, hA⟩ := GluedAlgDisk.exists_toHom_eq_iff.2 (show IsSymMonFunctor
      ((GluedDiskOp.{u} n).ι ≫ (GluedMfldOp n).2) PropFam.proj ((GluedDiskOp n).ι ≫ _) from
    ⟨(Category.assoc _ _ _).trans (congrArg _ h.1), fun e he => h.2 _ (hι.2 e he)⟩)
  refine ⟨_, A, h, hA.symm, fun hF => ?_⟩
  obtain ⟨D, hD', -, hQD⟩ :=
    (GluedHomology.isLeftKanExtendedAt_ofInvariant_iff Q hQ M).1 (hF.2 M) hM
  exact hD D hD' hQD

end TruthValues

section CommutativeMonoid

open GluedHomology (ofMonoid)

variable {n : ℕ} (A : Type) [AddCommMonoid A]

/-- The value at a finitary manifold `M` of the functor of a commutative monoid `A`: the set of
finitely supported functions from the components of `M` to `A`. -/
theorem ofMonoid_app_pt (M : GluedMfld.{0} n) :
    (ofMonoid (gluedClass n) A).app _ (GluedMfldOp.pt M).1 =
      nerveEquiv.symm (TypeProd.single.obj (ConnectedComponents M →₀ A)) :=
  GluedHomology.ofMonoid_app_pt (P := gluedClass n) A M

/-- Example. The functor `M ↦ (π₀ M →₀ A)` of a commutative monoid `A` is a homology theory, with
values in sets with the cartesian product. -/
theorem isGluedExcisive_ofMonoid (n : ℕ) :
    IsGluedExcisive n TypeProd.proj (ofMonoid (gluedClass n) A) :=
  GluedHomology.isExcisive_ofMonoid (gluedClass n) A

/-- Example. A commutative monoid `A` is a disk algebra with values in sets with the cartesian
product, and `M ↦ (π₀ M →₀ A)` is its factorization homology. -/
theorem exists_isGluedFactorizationHomology_ofMonoid (n : ℕ) :
    ∃ B, IsGluedFactorizationHomology n TypeProd.proj B (ofMonoid (gluedClass n) A) :=
  let ⟨B, hB⟩ := GluedAlgDisk.exists_toHom_eq_iff.2
    (GluedHomology.isSymMonFunctor_ι_comp_ofMonoid (P := gluedClass n) A)
  ⟨B, ⟨(isGluedExcisive_ofMonoid A n).1, hB.symm⟩,
    fun M => GluedHomology.isLeftKanExtendedAt_ofMonoid (P := gluedClass n) A M⟩

/-- The relative tensor product of ⊗-excision, in sets with the cartesian product. For a
collar-gluing of a finitary manifold `M` with finitary pieces `M'` and `M''`, the value `π₀ M →₀ A`
is the quotient of the product of `π₀ M' →₀ A` and `π₀ M'' →₀ A` by the relation that moves
functions on the components of the collar `M' ∩ M''` from one factor to the other. -/
theorem isFinsuppRelTensor_of_isCollarGluing {M : GluedMfld.{0} n} {f : C(M, ℝ)}
    (hf : IsCollarGluing n f) (h₁ : IsGluedManifold n (f ⁻¹' Set.Ico (-1 : ℝ) 1))
    (h₂ : IsGluedManifold n (f ⁻¹' Set.Ioc (-1 : ℝ) 1)) :
    IsFinsuppRelTensor
      (continuous_inclusion (Set.inter_subset_left :
        f ⁻¹' Set.Ico (-1 : ℝ) 1 ∩ f ⁻¹' Set.Ioc (-1 : ℝ) 1 ⊆ _)).connectedComponentsMap
      (continuous_inclusion (Set.inter_subset_right :
        f ⁻¹' Set.Ico (-1 : ℝ) 1 ∩ f ⁻¹' Set.Ioc (-1 : ℝ) 1 ⊆ _)).connectedComponentsMap
      (continuous_subtype_val (X := M)).connectedComponentsMap
      (continuous_subtype_val (X := M)).connectedComponentsMap A := by
  have hc : ∀ {U : Set M}, IsGluedManifold n U →
      ∀ x : U, ∃ N : Set U, IsOpen N ∧ x ∈ N ∧ IsPreconnected N := fun {U} h x =>
    let ⟨_⟩ := (isManifold_of_isGluedManifold h).2.2
    have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin n)) U
    ⟨connectedComponent x, isOpen_connectedComponent, mem_connectedComponent,
      isPreconnected_connectedComponent⟩
  refine isFinsuppRelTensor_of_isPushout
    (isPushout_connectedComponentsMap ?_ ?_ ?_ (hc h₁) (hc h₂)) A
  · exact IsExcisive.isOpen_preimage_of_isCollarInterval hf.2.1 (.inl ⟨1, by norm_num, le_rfl, rfl⟩)
  · exact IsExcisive.isOpen_preimage_of_isCollarInterval hf.2.1
      (.inr (.inr ⟨-1, le_rfl, by norm_num, rfl⟩))
  · refine Set.eq_univ_of_forall fun x => (lt_or_ge (f x) 1).imp (fun h => ⟨(hf.2.1 x).1, h⟩)
      fun h => ⟨lt_of_lt_of_le (by norm_num) h, (hf.2.1 x).2⟩

/-- The multiplication of the disk algebra of a commutative monoid `A` is the addition: an embedding
of `k` copies of `ℝ^n` in one copy goes to the `k`-fold sum. -/
theorem ofMonoid_app_edge {D : GluedMfld.{0} n} (e : D ≃ₜ EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (f : OperadicNerve.Fam.ofFn (GluedMfld.forget n) GluedMfld.continuous_comp
      (fun _ : Fin k => D) ⟶ OperadicNerve.Fam.singleObj _ _ D)
    (hf : OperadicNerve.Fam.Hom.index f = fun _ => some 0) :
    (ofMonoid (gluedClass n) A).app (op ⦋1⦌) (OperadicNerve.edge f) =
      ComposableArrows.mk₁ (TypeProd.ofTotal (X := fun _ : Fin k => ConnectedComponents D →₀ A)
        (Y := fun _ : Fin 1 => ConnectedComponents D →₀ A) (fun _ => some 0)
        fun x _ => ∑ i, x i) :=
  have : ConnectedSpace D := e.symm.surjective.connectedSpace e.symm.continuous
  GluedHomology.ofMonoid_app_edge_fold (P := gluedClass n) A D k f hf

variable {A} in
/-- Every factorization homology with coefficients in a commutative monoid `A` has at a connected
manifold, such as a sphere of positive dimension, a value in bijection with `A`. -/
theorem IsGluedFactorizationHomology.exists_equiv {B : (GluedAlgDisk n TypeProd.proj).obj _⦋0⦌}
    (hB : GluedAlgDisk.toHom n TypeProd.proj B = (GluedDiskOp n).ι ≫ ofMonoid (gluedClass n) A)
    {F : (GluedMfldOp.{0} n).1 ⟶ nerve TypeProd}
    (hF : IsGluedFactorizationHomology n TypeProd.proj B F) (M : GluedMfld.{0} n)
    [ConnectedSpace M] : ∃ T : Type, F.app _ (GluedMfldOp.pt M).1 =
      nerveEquiv.symm (TypeProd.single.obj T) ∧ Nonempty (T ≃ A) := by
  obtain ⟨e, he⟩ := hF.exists_isInvertibleEdge (G := ofMonoid (gluedClass n) A)
    ⟨⟨(isGluedExcisive_ofMonoid A n).1, hB.symm⟩,
      fun M => GluedHomology.isLeftKanExtendedAt_ofMonoid (P := gluedClass n) A M⟩ M
  obtain ⟨T, hT, ⟨ε⟩⟩ := TypeProd.exists_eq_single_of_isInvertibleEdge
    (.mk e.edge e.src_eq (e.tgt_eq.trans (ofMonoid_app_pt A M)))
    (isInvertibleEdge_of_edge_eq (f := e) rfl he)
  exact ⟨T, hT, ⟨ε.trans (Finsupp.uniqueAddEquiv
    (ConnectedComponents.mk (Classical.arbitrary _))).toEquiv⟩⟩

end CommutativeMonoid

section UnitTheory

open FoundationalLemmas.TensorPresentable
open GluedHomology (unitTheory)

/-- The unit theory sends every finitary manifold to the line `ℚ`. -/
theorem unitTheory_app_pt {n : ℕ} (M : GluedMfld.{0} n) :
    (unitTheory (GluedMfldOp.{0} n).2).app _ (GluedMfldOp.pt M).1 =
      nerveEquiv.symm (RatVect.single.obj (ModuleCat.of ℚ ℚ)) :=
  (congrArg (fun φ => φ.app (op ⦋0⦌) (GluedMfldOp.pt M))
    (GluedHomology.underlying_ι_comp_unitTheory _)).trans (SSet.const_app_vertex _ _)

/-- Example. The unit theory `M ↦ ℚ` is a homology theory, with values in the rational vector spaces
with the tensor product. -/
theorem isGluedExcisive_unitTheory (n : ℕ) :
    IsGluedExcisive n RatVect.proj (unitTheory (GluedMfldOp.{0} n).2) := by
  refine ⟨GluedHomology.isSymMonFunctor_unitTheory _, fun M f _ _ _ _ => ?_⟩
  have : IsEmpty (f ⁻¹' (∅ : Set ℝ)) := ⟨fun x => x.2⟩
  let E : IsGluedExcisive.DiscLikeIndex n f :=
    ⟨⟨∅, ⟨0, Fin.elim0, by simp, fun i => i.elim0, by simp⟩, isGluedManifold_of_isEmpty n⟩⟩
  obtain ⟨h, x, he, -, hcol⟩ := GluedHomology.exists_isColimitCocone_comp_unitTheory
    (GluedMfldOp n).2 (nerveCocone (IsGluedExcisive.preimageCocone n f) ≫ GluedMfldOp.ofNerve n)
      (nerveEquiv.symm E) fun k => by
        obtain ⟨U, rfl⟩ := nerveEquiv.symm.surjective k
        exact ⟨nerve.edgeMk (show E ⟶ U from ⟨⟨Set.empty_subset _⟩⟩)⟩
  exact ⟨h, x, he.trans (Category.assoc _ _ _), hcol⟩

/-- Example. The unit theory is the factorization homology with coefficients in its restriction to
disks. -/
theorem exists_isGluedFactorizationHomology_unitTheory (n : ℕ) :
    ∃ A, IsGluedFactorizationHomology n RatVect.proj A (unitTheory (GluedMfldOp.{0} n).2) := by
  let E : GluedMfld.{0} n := ⟨TopCat.of PEmpty, isGluedManifold_of_isEmpty n⟩
  have : IsEmpty E := inferInstanceAs (IsEmpty PEmpty)
  have hE : Limits.IsInitial E := .ofUniqueHom
    (fun _ => ⟨⟨isEmptyElim, continuous_iff_continuousAt.2 isEmptyElim⟩, .of_subsingleton _⟩)
      fun _ _ => Subtype.ext (ContinuousMap.ext isEmptyElim)
  obtain ⟨A, hA⟩ := GluedAlgDisk.exists_toHom_eq_iff.2 (show IsSymMonFunctor
    ((GluedDiskOp.{0} n).ι ≫ (GluedMfldOp n).2) RatVect.proj
      ((GluedDiskOp n).ι ≫ unitTheory (GluedMfldOp n).2) from
        GluedHomology.isSymMonFunctor_unitTheory _)
  exact ⟨A, ⟨GluedHomology.isSymMonFunctor_unitTheory _, hA.symm⟩, fun M =>
    GluedHomology.isLeftKanExtendedAt_unitTheory GluedMfld.injective_forget_map
      (fun _ h₁ h₀ => mem_fullSubcomplex_of_edge (.mk _ rfl rfl)
        ((vertex_mem_fullSubcomplex_iff _).1 h₁) ((vertex_mem_fullSubcomplex_iff _).1 h₀)) hE
          (GluedDiskOp.pt_mem_of_isEmpty E) (GluedMfldOp.pt M) rfl⟩

end UnitTheory

section GoodCover

variable {n : ℕ} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} [IsSymmetricMonoidal q]

/-- The disk algebras are those formed with the manifolds that have a finite good cover: there is an
isomorphism of the two ∞-categories of disks that restricts the functors of the disk algebras. -/
theorem exists_iso_gluedAlgDisk_algDisk (n : ℕ) (q : V ⟶ NFin.{u + 1}) [IsSymmetricMonoidal q] :
    ∃ (φ : (DiskOp.{u} n : SSet.{u + 1}) ≅ (GluedDiskOp.{u} n : SSet.{u + 1}))
      (ψ : (GluedAlgDisk n q).obj ≅ (AlgDisk n q).obj),
      φ.hom ≫ (GluedDiskOp n).ι ≫ (GluedMfldOp n).2 = (DiskOp n).ι ≫ MfldOp.proj n ∧
        ∀ A, AlgDisk.toHom n q (ψ.hom.app _ A) = φ.hom ≫ GluedAlgDisk.toHom n q A :=
  ⟨gluedDiskIso n, gluedAlgDiskIso n q, gluedDiskIso_hom_comp, toHom_gluedAlgDiskIso⟩

/-- In the dimensions zero and one the homology theories are those for the manifolds that have a
finite good cover, along an isomorphism of the two ∞-categories of manifolds. -/
theorem exists_iso_gluedHomologyTheory_homologyTheory (hn : n ≤ 1) :
    ∃ (φ : MfldOp.{u} n ≅ (GluedMfldOp.{u} n).1)
      (ψ : (GluedHomologyTheory n q).obj ≅ (HomologyTheory n q).obj),
      φ.hom ≫ (GluedMfldOp n).2 = MfldOp.proj n ∧
        (∀ F, IsExcisive n q (φ.hom ≫ F) ↔ IsGluedExcisive n q F) ∧
        ∀ H, HomologyTheory.toHom n q (ψ.hom.app _ H) = φ.hom ≫ GluedHomologyTheory.toHom n q H :=
  ⟨gluedMfldIso hn, gluedHomologyTheoryIso q hn, gluedMfldIso_hom_comp hn,
    fun _ => isExcisive_comp_iff_isGluedExcisive hn, toHom_gluedHomologyTheoryIso hn⟩

/-- In the dimensions zero and one the factorization homology is that for the manifolds that have a
finite good cover. -/
theorem exists_iso_isFactorizationHomology (hn : n ≤ 1) :
    ∃ φ : MfldOp.{u} n ≅ (GluedMfldOp.{u} n).1, φ.hom ≫ (GluedMfldOp n).2 = MfldOp.proj n ∧
      ∀ A B F, IsGluedFactorizationHomology n q A F →
        (DiskOp n).ι ≫ φ.hom ≫ F = AlgDisk.toHom n q B →
          ∀ M, IsFactorizationHomology n q B M (φ.hom ≫ F) := by
  refine ⟨gluedMfldIso hn, gluedMfldIso_hom_comp hn, fun A B F h hB => ?_⟩
  have hB' : AlgDisk.toHom n q ((gluedAlgDiskIso n q).hom.app _ A) = AlgDisk.toHom n q B := by
    rw [toHom_gluedAlgDiskIso, ← h.1.2, ← hB, ← Category.assoc, ← ι_comp_gluedMfldIso_hom hn,
      Category.assoc]
  obtain rfl : (gluedAlgDiskIso n q).hom.app _ A = B :=
    Subtype.ext ((homVertexEquiv _ V).symm.injective hB')
  exact h.isFactorizationHomology hn

end GoodCover

end FurtherTheory
