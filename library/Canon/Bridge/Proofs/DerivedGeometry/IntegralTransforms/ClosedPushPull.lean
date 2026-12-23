import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.GlobalSections
import Canon.InfinityCat.PrLModules
import Canon.Lemmas.InfinityCat.CatElements.FibreEquivalence
import Canon.Lemmas.InfinityCat.CatElements.TransportLifts
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.RightAdjointValueRetract
import Canon.Lemmas.InfinityCat.UnitVertexMap
import Canon.Lemmas.InfinityCat.UnitVertexObject
import Canon.Lemmas.InfinityCat.UnitVertexUnique

/-!
# Push-pull on the unit

Pulling back along a map of perfect stacks and pushing forward sends a unit to the pushforward of
the structure sheaf.  An endomorphism of a module over the algebra classifying the sheaves on the
base whose functor corresponds to this push-pull therefore acts, read in the algebra, as tensoring
with the pushforward of the structure sheaf: it carries a unit to it (Ben-Zvi, Francis and Nadler,
Proposition 3.10 and Section 6.2).

## Main results

* `InfinityCat.SymmetricMonoidalInfinityCategory.nonempty_iso_of_isUnitAdjointValue`
* `InfinityCat.PrLTensor.exists_isEquivalence_regularComparison`
* `InfinityCat.PrLTensor.exists_actsAs_of_conjugate`
* `DerivedGeometry.Prestack.exists_actsAs_pushPull`
-/

universe w u

open CategoryTheory Opposite Simplicial SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace InfinityCat

/-- Values of a right adjoint at isomorphic objects are isomorphic. -/
theorem IsRightAdjointValueAt.nonempty_iso {C D : SSet.{u}} [Quasicategory C] [Quasicategory D]
    {F : C ⟶ D} {d d' : D _⦋0⦌} {c c' : C _⦋0⦌} (h : IsRightAdjointValueAt F d c)
    (h' : IsRightAdjointValueAt F d' c') (i : hoObj d ≅ hoObj d') :
    Nonempty (hoObj c ≅ hoObj c') := by
  obtain ⟨a⟩ := h.nonempty_representableBy
  obtain ⟨b⟩ := h'.nonempty_representableBy
  exact ⟨(a.ofIso (Functor.isoWhiskerLeft _ (yoneda.mapIso i))).uniqueUpToIso b⟩

/-- A symmetric monoidal functor with a right adjoint, followed by the right adjoint, sends a unit
to every pushforward of the unit. -/
theorem SymmetricMonoidalInfinityCategory.nonempty_iso_of_isUnitAdjointValue
    {C D : SymmetricMonoidalInfinityCategory.{u}} {f : C.total ⟶ D.total}
    (hf : IsSymmetricMonoidalFunctor C D f) (h : f ≫ D.proj = C.proj)
    {G : underlyingQCat D ⟶ underlyingQCat C}
    (adj : InfinityCat.Adjunction (underlyingFunctor hf) G)
    {s : (underlying C.proj : SSet.{u}) _⦋0⦌} (hs : IsUnitAdjointValue f h s)
    {x : (underlying C.proj : SSet.{u}) _⦋0⦌} (hx : IsUnitVertex C.proj x.1) :
    Nonempty (hoObj (G.hom.app _ ((underlyingFunctor hf).hom.app _ x)) ≅ hoObj s) := by
  have : Quasicategory (underlying C.proj : SSet.{u}) := (underlyingQCat C).property
  have : Quasicategory (underlying D.proj : SSet.{u}) := (underlyingQCat D).property
  obtain ⟨O, hO, hval⟩ := hs
  have hFx : IsUnitVertex D.proj ((underlyingFunctor hf).hom.app _ x).1 := hx.map ⟨h, hf.2⟩
  obtain ⟨i⟩ := IsUnitVertex.nonempty_iso D.isSymmetricMonoidal hFx hO
  exact (adj.isRightAdjointValueAt _).nonempty_iso hval i

namespace PrLTensor

variable {A : (operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u} : SSet.{u + 1}) _⦋0⦌} {Y : SSet.{u}}
  {q : Y ⟶ NFin.{u}} {c : catElements (algebraDiagram A) ⟶ Y}

/-- For a classifying equivalence the category of the algebra is equivalent to the fibre over
`⟨1⟩`. -/
theorem exists_isEquivalence_regularComparison
    (hc : IsClassifyingEquivalence (algebraDiagram A) q c) :
    ∃ φ : moduleCategory A (regularModule proj.{w, u} A) ⟶ (underlying q : SSet.{u}),
      IsEquivalence φ ∧ φ ≫ (underlying q).ι = regularComparison A c := by
  have : InnerFibration q := hc.1.1
  have := (isCoCartesianFibration_catElementsProj (algebraDiagram A)).1
  refine ⟨elements.fibreInclusion CatObj.forget (algebraDiagram A) (NFin.pt 1) ≫
    InfinityCat.fibreMap c hc.2.1 (NFin.pt 1),
    (isEquivalence_fibreInclusion (algebraDiagram A) (NFin.pt 1)).comp
      (hc.2.isEquivalence_fibreMap _), ?_⟩
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Subcomplex.lift_ι _ _)).trans
    (Category.assoc _ _ _).symm)

/-- **An endomorphism conjugate to `T` acts on a unit as `T` does.** -/
theorem exists_actsAs_of_conjugate (hq : IsSymmetricMonoidal q)
    {φ : moduleCategory A (regularModule proj.{w, u} A) ⟶ (underlying q : SSet.{u})}
    (hφ : IsEquivalence φ) (hφι : φ ≫ (underlying q).ι = regularComparison A c)
    {m : (underlying (commutativeModulesOver.proj proj.{w, u} A) : SSet.{u + 1}) _⦋0⦌}
    (e : Edge m m) (i : Edge (regularModule proj.{w, u} A) m) (hi : IsInvertibleEdge i)
    {T : (underlying q : SSet.{u}) ⟶ underlying q}
    {Φ : moduleCategory A (regularModule proj.{w, u} A) ⟶
      moduleCategory A (regularModule proj.{w, u} A)}
    (hΦ : AreNaturallyEquivalent (moduleFunctor i ≫ moduleFunctor e) (Φ ≫ moduleFunctor i))
    (hT : AreNaturallyEquivalent (Φ ≫ φ) (φ ≫ T))
    {v : (underlying q : SSet.{u}) _⦋0⦌} (hv : IsUnitVertex q v.1) :
    ∃ x y, IsUnitVertex q ((regularComparison A c).app _ x) ∧ ActsAs A e x y ∧
      SSet.VertexIso Y ((regularComparison A c).app _ y) (T.app _ v).1 := by
  have := hq.isCoCartesianFibration.1
  have := hφ.1
  have := hφ.2.1
  have : Quasicategory (moduleCategory A m) := (CatInfty.obj ((forgetModule A).app _ m)).property
  obtain ⟨-, -, ψ, -, hψ⟩ := id hφ
  let x := ψ.app (op ⦋0⦌) v
  obtain ⟨j⟩ := vertexIso_app_of_areNaturallyEquivalent hψ v
  obtain ⟨f, hf⟩ := TwoCells.exists_homMk_eq j.hom
  have hfi : IsInvertibleEdge f := (isInvertibleEdge_iff_edge f).2
    ((isInvertibleEdge_iff_isIso_homMk f).2 (by rw [hf]; exact ⟨j.inv, j.hom_inv_id, j.inv_hom_id⟩))
  have hfac : ∀ z, (regularComparison A c).app _ z = (φ.app (op ⦋0⦌) z).1 := fun z =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app hφι (op ⦋0⦌)) z).symm
  refine ⟨x, Φ.app _ x, ?_, ⟨i, hi, vertexIso_app_of_areNaturallyEquivalent hΦ x⟩, ?_⟩
  · rw [hfac]
    exact hv.of_isInvertibleEdge hq.isCoCartesianFibration.1 hfi
  · rw [hfac]
    obtain ⟨k⟩ := vertexIso_app_of_areNaturallyEquivalent hT x
    exact ⟨(hoFunctor.map (underlying q).ι).toFunctor.mapIso
      (k ≪≫ (hoFunctor.map T).toFunctor.mapIso j)⟩

end PrLTensor

end InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {X S : Prestack k} (π : X ⟶ S)

/-- Push-pull along a map of perfect stacks preserves small colimits and sends a unit to every
pushforward of the structure sheaf. -/
theorem pushPull_unit (hX : IsPerfectQC X) (hS : IsPerfectQC S)
    (hq : IsCoCartesianFamily (simplicialModuleFamilyProj k))
    {G : underlyingQCat (qcMonoidal hq X) ⟶ underlyingQCat (qcMonoidal hq S)}
    (adj : InfinityCat.Adjunction
      (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq π)) G) :
    SSet.PreservesSmallColimits.{u} G.hom ∧
      ∀ {x s : (QC S : SSet.{u + 1}) _⦋0⦌}, IsUnitVertex (qcProj S) x.1 →
        IsUnitAdjointValue (qcPullback π) (qcPullback_proj π) s →
          Nonempty (hoObj (G.hom.app _
            ((underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq π)).hom.app _ x)) ≅
              hoObj s) :=
  ⟨preservesSmallColimits_of_qcAdjunction hq π adj hX hS, fun hx hs =>
    nonempty_iso_of_isUnitAdjointValue (C := qcMonoidal hq S) (D := qcMonoidal hq X)
      (isSymmetricMonoidalFunctor_qcPullback hq π) (qcPullback_proj π) adj hs hx⟩

/-- **An endomorphism corresponding to push-pull acts as tensoring with the pushforward of the
structure sheaf.** -/
theorem exists_actsAs_pushPull (hX : IsPerfectQC X) (hS : IsPerfectQC S)
    (hq : IsCoCartesianFamily (simplicialModuleFamilyProj k))
    {A : (InfinityCat.operadAlgebras (𝟙 NFin.{u + 2}) PrLTensor.proj.{u, u + 1} :
      SSet.{u + 2}) _⦋0⦌}
    {c : catElements (PrLTensor.algebraDiagram A) ⟶ (QCTensor S : SSet.{u + 1})}
    {φ : PrLTensor.moduleCategory A (regularModule PrLTensor.proj.{u, u + 1} A) ⟶
      (QC S : SSet.{u + 1})}
    (hφ : InfinityCat.IsEquivalence φ)
    (hφι : φ ≫ (InfinityCat.underlying (qcProj S)).ι = PrLTensor.regularComparison A c)
    {m : (InfinityCat.underlying (commutativeModulesOver.proj PrLTensor.proj.{u, u + 1} A) :
      SSet.{u + 2}) _⦋0⦌}
    (e : SSet.Edge m m) (i : SSet.Edge (regularModule PrLTensor.proj.{u, u + 1} A) m)
    (hi : InfinityCat.IsInvertibleEdge i)
    {G : underlyingQCat (qcMonoidal hq X) ⟶ underlyingQCat (qcMonoidal hq S)}
    (adj : InfinityCat.Adjunction
      (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq π)) G)
    {Φ : PrLTensor.moduleCategory A (regularModule PrLTensor.proj.{u, u + 1} A) ⟶
      PrLTensor.moduleCategory A (regularModule PrLTensor.proj.{u, u + 1} A)}
    (hΦ : AreNaturallyEquivalent (PrLTensor.moduleFunctor i ≫ PrLTensor.moduleFunctor e)
      (Φ ≫ PrLTensor.moduleFunctor i))
    (hT : AreNaturallyEquivalent (Φ ≫ φ)
      (φ ≫ (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq π)).hom ≫ G.hom))
    {s : (QC S : SSet.{u + 1}) _⦋0⦌}
    (hs : IsUnitAdjointValue (qcPullback π) (qcPullback_proj π) s) :
    ∃ x y : (PrLTensor.moduleCategory A
        (regularModule PrLTensor.proj.{u, u + 1} A)) _⦋0⦌,
      IsUnitVertex (qcProj S) ((PrLTensor.regularComparison A c).app _ x) ∧
        PrLTensor.ActsAs A e x y ∧
        SSet.VertexIso (QCTensor S : SSet.{u + 1})
          ((PrLTensor.regularComparison A c).app _ y) s.1 := by
  obtain ⟨v, hv⟩ := InfinityCat.Operators.exists_unitObject (qcMonoidal hq S)
  obtain ⟨x, y, hx, hact, ⟨j⟩⟩ := PrLTensor.exists_actsAs_of_conjugate
    (isSymmetricMonoidal_qcProj hq S) hφ hφι e i hi hΦ hT hv.isUnitVertex
  obtain ⟨k⟩ := (pushPull_unit π hX hS hq adj).2 hv.isUnitVertex hs
  exact ⟨x, y, hx, hact,
    ⟨j ≪≫ (hoFunctor.map (InfinityCat.underlying (qcProj S)).ι).toFunctor.mapIso k⟩⟩

end DerivedGeometry.Prestack
