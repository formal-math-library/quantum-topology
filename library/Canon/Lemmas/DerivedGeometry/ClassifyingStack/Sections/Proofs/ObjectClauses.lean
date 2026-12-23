import Canon.DerivedGeometry.ClassifyingStack
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingKan
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.GroundValue
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Proofs.CompactObjects
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Proofs.Dualisable
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Proofs.PresentedValue
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.DGModule.DualisablePerfect
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.DerivedGeometry.VectRigid.HomologyBasis
import Canon.Lemmas.InfinityCat.Operators.DualisableEquivalence
import Canon.Lemmas.InfinityCat.UnderlyingEquivalence

/-!
# The objects of sheaves on a classifying stack

An equivalence of sheaves on a classifying stack with complexes of representations that lifts
pullback to the point is t-exact, and matches the compact sheaves, and the dualisable ones, with
the complexes of finite total cohomology.

## Main results

* `DerivedGeometry.exists_underlying_objectClauses`: the clauses on objects.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat InfinityCat.Operators

noncomputable section

namespace DerivedGeometry

/-- A complex of vector spaces that is a retract of a finite semifree one has finite total
cohomology. -/
theorem hasFiniteTotalCohomology_ofDGModule {k : Type u} [Field k]
    {Q : SemifreeModule (groundAlgebra k).obj} (hQ : Q.IsRetractOfFinite) :
    (ComoduleComplex.ofDGModule Q.toDGModule).HasFiniteTotalCohomology := by
  let M := ComoduleComplex.ofDGModule Q.toDGModule
  obtain ⟨ι, d, f, g, hfg, hgf⟩ := exists_free_homotopyEquiv Q
  have := finite_of_isRetractOfFinite hQ d f g hfg
  let N := (SemifreeModule.free (groundAlgebra k).obj d).toDGModule
  let f₀ : (ι →₀ k) →ₗ[k] M.toComod.carrier := f.toLinearMap
  have hf : ∀ y, M.diff (f₀ y) = 0 := fun y => by
    refine (f.map_d y).symm.trans ?_
    exact (congrArg f.toLinearMap (d_free_ground d y)).trans (map_zero _)
  let ρ : (ι →₀ k) →ₗ[k] M.totalCohomology :=
    Submodule.mkQ _ ∘ₗ f₀.codRestrict (LinearMap.ker M.diff) fun y => LinearMap.mem_ker.2 (hf y)
  refine Module.Finite.of_surjective ρ fun c => ?_
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ c
  refine ⟨g.toLinearMap z.1, (Submodule.Quotient.eq _).2 ?_⟩
  obtain ⟨h, -, hh⟩ := hgf
  let w : Q.toDGModule.carrier := z.1
  have hz : Q.toDGModule.d w = 0 := LinearMap.mem_ker.1 z.2
  have e := DFunLike.congr_fun hh w
  rw [DGModule.homD_apply, hz, map_zero, smul_zero, sub_zero] at e
  exact ⟨h w, e⟩

/-- A sheaf that is dualisable has at the ground ring a module that is a retract of a finite
semifree one. -/
theorem isRetractOfFinite_of_isDualisable_sheaf {k : Type u} [Field k] [CharZero k]
    {Z : Prestack k} (π : Prestack.point k ⟶ Z) {x : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
    (hx : IsDualisable (Prestack.qcohProj Z) x) {Q : SemifreeModule (groundAlgebra k).obj}
    (hQ : (Prestack.underlyingPullback π ≫
      Prestack.underlyingEvaluation (Prestack.point k) (Prestack.groundPoint k)).app _ x =
        moduleObject (groundSemifree k) Q) : Q.IsRetractOfFinite := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have hM := isCoCartesianFamily_moduleFamilyProj k
  let C : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨_, Prestack.qcohProj Z, Prestack.isSymmetricMonoidal_qcohProj hM Z⟩
  let G : (Prestack.QCohTensor Z : SSet.{u + 1}) ⟶ Mod (algebraVertex (groundSemifree k)) :=
    Prestack.pullback π ≫ Prestack.evaluation (Prestack.point k) (Prestack.groundPoint k)
  have hG : IsSymMonFunctor C.proj (modTensorCategory (groundSemifree k)).proj G := by
    have h₁ := Prestack.isSymMonFunctor_pullback hM π
    have h₂ := Prestack.isSymMonFunctor_evaluation hM (Prestack.point k) (Prestack.groundPoint k)
    exact ⟨(Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂.1).trans h₁.1),
      fun e he => h₂.2 _ (h₁.2 e he)⟩
  have hd := isDualisable_map (C := C) (D := modTensorCategory (groundSemifree k)) hG hx
  have he : (InfinityCat.underlyingMap G hG.1).app (op ⦋0⦌) x =
      moduleObject (groundSemifree k) Q := (Subtype.ext rfl).trans hQ
  exact isRetractOfFinite_of_isDualisable (R := groundSemifree k) Q (he ▸ hd)

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]
  {L : SSet.{u + 1}} {p : L ⟶ NFin.{u + 1}} {l : nerve (ComoduleTuple k H) ⟶ L}
  {L₀ : SSet.{u + 1}} {p₀ : L₀ ⟶ NFin.{u + 1}} {l₀ : nerve (ComoduleTuple k k) ⟶ L₀}

/-- **The clauses on objects**: an equivalence of sheaves on a classifying stack with complexes
of representations lifting pullback to the point is t-exact, and matches compact and dualisable
sheaves with complexes of finite total cohomology. -/
theorem exists_underlying_objectClauses (hT : InfinityCat.IsEquivalence (toAnimated k))
    {Z : Prestack k} {η : classifyingPoints k H ⟶ Z.obj} {π : Prestack.point k ⟶ Z}
    (hη : IsClassifyingStack k H η) (hπ : IsTrivialTorsorPoint k H η π)
    (hp : IsSymmetricMonoidal p) (hl : IsSymMonFunctor (ComoduleTuple.proj k H) p l)
    (h : IsDerivedRepresentationCategory k H p l)
    (h₀ : IsDerivedRepresentationCategory k k p₀ l₀)
    {Φ : L ⟶ L₀} (hΦ : Φ ≫ p₀ = p)
    (hlΦ : AreNaturallyEquivalentOver p₀ (l ≫ Φ)
      (nerveMap (ComoduleTuple.restrict (Bialgebra.counitBialgHom k H)) ≫ l₀))
    {J : (Vect k : SSet.{u + 1}) ⟶ L₀}
    (hlJ : AreNaturallyEquivalentOver p₀ (constantForms (groundSemifree k) ≫ J)
      (nerveMap (SemifreeOperators.toComoduleTuple k) ≫ l₀))
    {F : (Prestack.QCohTensor Z : SSet.{u + 1}) ⟶ L}
    (hF : IsSymMonFunctor (Prestack.qcohProj Z) p F) (hFe : InfinityCat.IsEquivalence F)
    (hFΦ : AreNaturallyEquivalentOver p₀ (F ≫ Φ)
      (Prestack.pullback π ≫
        Prestack.evaluation (Prestack.point k) (Prestack.groundPoint k) ≫ J)) :
    ∃ F₁ : (Prestack.QCoh Z : SSet.{u + 1}) ⟶ (underlying p : SSet.{u + 1}),
      F₁ ≫ (underlying p).ι = (Prestack.QCoh Z).ι ≫ F ∧ InfinityCat.IsEquivalence F₁ ∧
      IsTExact F₁ (Prestack.connectiveSheaves Z)
        (InfinityCat.rightOrthogonal (Prestack.QCoh Z : SSet.{u + 1})
          (Prestack.connectiveSheaves Z))
        (connectiveRepresentations p l) (coconnectiveRepresentations p l) ∧
      ∀ x : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌,
        (SSet.IsCardinalCompact.{u} Cardinal.aleph0 x ↔
          F₁.app (op ⦋0⦌) x ∈ finiteCohomologyRepresentations p l) ∧
        (IsDualisable (Prestack.qcohProj Z) x ↔
          F₁.app (op ⦋0⦌) x ∈ finiteCohomologyRepresentations p l) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have hM := isCoCartesianFamily_moduleFamilyProj k
  let C : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨_, Prestack.qcohProj Z, Prestack.isSymmetricMonoidal_qcohProj hM Z⟩
  let D : SymmetricMonoidalInfinityCategory.{u + 1} := ⟨L, p, hp⟩
  have hC := C.isSymmetricMonoidal.isCoCartesianFibration
  have hD := hp.isCoCartesianFibration
  have := hC.1
  have := hD.1
  have := quasicategory_fibre (Prestack.qcohProj Z) (NFin.pt 1)
  have := quasicategory_fibre p (NFin.pt 1)
  have hov := hFe.isEquivalenceOver hC hD hF.1
  let F₁ := InfinityCat.underlyingMap F hF.1
  have hF₁ : InfinityCat.IsEquivalence F₁ := hov.isEquivalence_underlyingMap
  -- the value at the ground ring
  choose Q hQw hQo hQM using fun x => exists_module_of_presented π h₀ hΦ hlΦ hlJ hF.1 hFΦ x
  have hconn : ∀ x, F₁.app (op ⦋0⦌) x ∈ connectiveRepresentations p l ↔
      x ∈ Prestack.connectiveSheaves Z := fun x => by
    rw [mem_connectiveSheaves_iff_groundPoint hT hη hπ x, hQw x]
    constructor
    · rintro ⟨M, hMx, hv⟩ a n hn
      exact ((hQM x M hMx).1 n).1 (hv n hn)
    · intro hv
      obtain ⟨M, hMx⟩ := h.exists_isPresentedBy (F₁.app (op ⦋0⦌) x)
      exact ⟨M, hMx, fun n hn => ((hQM x M hMx).1 n).2 (hv (0 : Fin 1) n hn)⟩
  refine ⟨F₁, InfinityCat.underlyingMap_ι _ _, hF₁, ⟨fun x hx => (hconn x).2 hx, fun x hx => ?_⟩,
    fun x => ⟨?_, ?_, ?_⟩⟩
  · rw [← h.rightOrthogonal_connective_eq_coconnective]
    exact (hF₁.mem_rightOrthogonal_iff hconn
      (fun {q q'} ⟨i⟩ ⟨M, ⟨_, z, hz, ⟨a⟩⟩, hv⟩ => ⟨M, ⟨h, z, hz, ⟨i.symm ≪≫ a⟩⟩, hv⟩) x).2 hx
  · exact (hF₁.isCardinalCompact_iff Cardinal.aleph0.{u} x).symm.trans
      (h.isCardinalCompact_iff_finiteCohomology _)
  · intro hx
    obtain ⟨M, hMx⟩ := h.exists_isPresentedBy (F₁.app (op ⦋0⦌) x)
    exact ⟨M, hMx, (hQM x M hMx).2.2 (hasFiniteTotalCohomology_ofDGModule
      (isRetractOfFinite_of_isDualisable_sheaf π hx (hQo x)))⟩
  · intro hy
    exact InfinityCat.IsEquivalence.isDualisable_of_app (C := C) (D := D) hF hFe
      (isDualisable_of_mem_finiteCohomologyRepresentations hp hl h hy)

end DerivedGeometry

end
