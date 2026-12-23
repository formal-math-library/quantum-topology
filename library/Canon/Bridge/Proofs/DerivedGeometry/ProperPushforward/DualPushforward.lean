import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransform.Mates
import Canon.Bridge.Proofs.DerivedGeometry.PerfectSheafDualisable
import Canon.Lemmas.DerivedGeometry.AffineOpenPoints
import Canon.Lemmas.DerivedGeometry.DeRhamPoint
import Canon.Lemmas.DerivedGeometry.IndCoherent.ClassicalSmooth
import Canon.Lemmas.DerivedGeometry.IndCoherent.GroundSpectrum
import Canon.Lemmas.DerivedGeometry.IndCoherent.Proofs.BoundedBelowFinite
import Canon.Lemmas.DerivedGeometry.IndCoherent.Proofs.CoherentOfCover
import Canon.Lemmas.DerivedGeometry.IndCoherent.Proofs.CoverPoints
import Canon.Lemmas.DerivedGeometry.ProperPushforward.DiagonalAffine
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.BasicOpen
import Canon.Lemmas.DerivedGeometry.SingularSupport.PerfectSupport
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.Operators.DualisableTrivialFibration
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.InitialBaseChange
import Canon.Lemmas.FurtherNotions.LocallyFiniteScheme.Proofs.AffineOpens

/-!
# Pushforward of dualisable sheaves to a point

On a classical scheme almost of finite type dualisable sheaves are perfect, so coherent.  On a
point coherent sheaves have bounded finite dimensional homology, so are dualisable.  Hence a
pushforward to a point that preserves coherence carries dualisable sheaves to objects with a
dual (Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.4, 5.1).

## Main results

* `DerivedGeometry.SemifreeModule.isRetractOfFinite_of_isCoherent_ground`: over the field.
* `DerivedGeometry.Prestack.mem_coherentObjects_of_isPerfectObject`: perfect sheaves are coherent.
* `DerivedGeometry.Prestack.isDualisable_of_mem_coherentObjects_of_isEquivalence`: on a point.
* `DerivedGeometry.Prestack.exists_exactPairing_pushforward_of_coherent`: the pushforward.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

/-- A semifree module over a field with bounded finite dimensional homology is a retract of a
finite one. -/
theorem SemifreeModule.isRetractOfFinite_of_isCoherent_ground
    {F : SemifreeModule (groundSemifree k).1.obj} (hF : F.toDGModule.IsCoherent) :
    F.IsRetractOfFinite := by
  let A := (groundSemifree k).1
  have hdisc : ∀ n : ℤ, n ≠ 0 → (DGModule.self A.obj).HomologyVanishes n := fun n hn x hx => by
    obtain rfl : x = 0 := eq_zero_of_mem_groundDeg k hn hx.1
    exact zero_mem _
  let e := zeroHomologyEquiv (algebraVertex (groundSemifree k)) (0 : Fin 1)
  have hb : Function.Bijective (algebraMap k A.zeroHomology) := by
    refine (Function.Bijective.of_comp_iff' e.bijective _).1 ?_
    convert GroundSpectrum.bijective_algebraMap_piZero k using 1
    exact funext e.commutes
  let eA : k ≃ₐ[k] A.zeroHomology := AlgEquiv.ofBijective (Algebra.ofId k _) hb
  have : Algebra.FiniteType k A.zeroHomology :=
    Algebra.FiniteType.equiv inferInstance eA
  refine isRetractOfFinite_of_isCoherent_of_smooth
    (fun e he a ha => eq_zero_of_mem_groundDeg k he.ne ha) (fun n => ?_) hdisc
    (Algebra.Smooth.of_equiv eA) hF
  by_cases hn : n = 0
  · subst hn
    classical
    refine ⟨{(1 : A.obj.carrier)}, fun x hx => ?_, fun x hx => ?_⟩
    · obtain rfl : x = (1 : A.obj.carrier) := Finset.mem_singleton.1 hx
      exact ⟨SetLike.one_mem_graded A.obj.deg, DGAlgCat.d_unit A.obj⟩
    · exact AddSubgroup.mem_sup_left (AddSubgroup.subset_closure
        ⟨x, hx.1, hx.2, (1 : A.obj.carrier), Finset.mem_singleton_self _,
          show HMul.hMul (α := A.obj.carrier) x 1 = x from mul_one _⟩)
  · exact DGModule.HomologyVanishes.hasFiniteHomology (hdisc n hn)

namespace Prestack

/-- **On a classical scheme almost of finite type perfect sheaves are coherent.** -/
theorem mem_coherentObjects_of_isPerfectObject {X : Prestack k}
    (hX : IsSchemeAlmostFiniteType X) (hcl : IsClassical X)
    {x : (QCoh X : SSet.{u + 1}) _⦋0⦌} (hx : IsPerfectObject X x) : x ∈ coherentObjects X := by
  have hT := isEquivalence_toAnimated k
  obtain ⟨m, c, hc, hcov⟩ := exists_dgPoints_cover hT hX.1.2
  let y : Fin m → AffineChart X := fun i => ⟨c i, hc i⟩
  refine mem_coherentObjects_of_charts hT (c := y) hcov (exists_basicOpen hT) fun i => ?_
  have := (y i).finiteType_zeroHomology hX.isAlmostFiniteType
  have : IsNoetherianRing (CommDGAlgCat.zeroHomology (y i).algebra.1) :=
    Algebra.FiniteType.isNoetherianRing k _
  have hdisc := (y i).isTruncated_zero_iff.1 (hcl.isTruncated _ (hc i))
  have hself : (DGModule.self (y i).algebra.1.obj).IsCoherent :=
    ⟨⟨0, 0, fun n hn => hdisc n (by omega)⟩, (y i).hasFiniteHomology_self hX.isAlmostFiniteType⟩
  obtain ⟨M, hM⟩ := exists_valueTuple_eq x (y := c i) (R := (y i).algebra)
    (algebraVertex_algebraOf _).symm
  have hp : ∀ a, ((valueTuple X x (c i)).obj a).toDGModule.IsPerfect := hx (c i)
  rw [hM] at hp
  show ∀ a, ((valueTuple X x (c i)).obj a).toDGModule.IsCoherent
  rw [hM]
  exact fun _ => (SemifreeModule.isCoherent_and_mapSupport_subset_of_isPerfect hself
    (hp (0 : Fin 1))).1

/-- **On a point coherent sheaves are dualisable.** -/
theorem isDualisable_of_mem_coherentObjects_of_isEquivalence {Y : Prestack k}
    (hY : InfinityCat.IsEquivalence Y.proj) {x : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hx : x ∈ coherentObjects Y) : InfinityCat.IsDualisable (qcohProj Y) x := by
  have hqf := isCoCartesianFamily_moduleFamilyProj k
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hp := trivialFibrations_proj hY
  obtain ⟨σ, hσ⟩ := exists_section_of_trivialFibrations hp
  let a := algebraVertex (groundSemifree k)
  let y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌ := ⟨(σ.app _ ((toAnimated k).app _ a), a),
    ConcreteCategory.congr_hom (NatTrans.congr_app hσ _) _⟩
  have hy : IsStronglyInitial y :=
    (isStronglyInitial_dgPoint_iff Y hp y).1 (isStronglyInitial_groundSemifree k)
  have hopen : IsAffineOpenPoint Y y.1.1 := by
    refine AffineOpenPoints.isAffineOpenPoint_of_isStronglyInitial (IsStronglyInitial.of_trivialFibrations hp ?_)
    rw [show Y.proj.app _ y.1.1 = (toAnimated k).app _ a from y.2]
    exact InfinityCat.IsEquivalence.isStronglyInitial_app (isEquivalence_toAnimated k) (isStronglyInitial_groundSemifree k)
  have hv : IsSymmetricMonoidal (modProj a) := isSymmetricMonoidal_modProj (groundSemifree k)
  refine Operators.isDualisable_of_rlp (C := qcohMonoidal hqf Y)
    (D := ⟨_, modProj ((dgPoints.algebra Y).app _ y), hv⟩)
    (F := evaluation Y y) (isSymMonFunctor_evaluation hqf Y y)
    (rlp_evaluation_of_isStronglyInitial hqf.1 Y hy) ?_
  obtain ⟨M, hM⟩ := exists_valueTuple_eq x (y := y) (R := groundSemifree k) rfl
  have hcoh : ∀ b, ((valueTuple Y x y).obj b).toDGModule.IsCoherent := fun b =>
    ⟨hx.1.imp fun _ => Exists.imp fun _ h n hn => h y hopen b n hn, hx.2 y hopen b⟩
  refine isDualisable_of_forall_isPerfect
    (fun _ _ => SemifreeModule.IsRetractOfFinite.isDualisable) _ ?_
  show ∀ b, ((valueTuple Y x y).obj b).toDGModule.IsPerfect
  rw [hM] at hcoh ⊢
  exact fun b => (SemifreeModule.isRetractOfFinite_of_isCoherent_ground (hcoh b)).isPerfect

variable [SSet.Quasicategory (DGAlgebra k)] [InnerFibration (moduleFamilyProj k)]
  [SSet.Quasicategory (moduleFamily k)] (hq : IsCoCartesianFamily (moduleFamilyProj k))

omit [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)] in
/-- **Pushforward to a point carries dualisable sheaves to objects with a dual**, when it carries
coherent sheaves to coherent ones. -/
theorem exists_exactPairing_pushforward_of_coherent {X Y : Prestack k} (f : X ⟶ Y)
    (hX : IsSchemeAlmostFiniteType X) (hcl : IsClassical X)
    (hY : InfinityCat.IsEquivalence Y.proj)
    {G : underlyingQCat (qcohMonoidal hq X) ⟶ underlyingQCat (qcohMonoidal hq Y)}
    (adj : InfinityCat.Adjunction (qcatPullback hq f) G)
    (hcoh : ∀ x ∈ coherentObjects X, G.hom.app _ x ∈ coherentObjects Y)
    {Γ} (adjπ : colourPullback hq f ⊣ Γ) (b b')
    (h : Nonempty (ExactPairing b b')) : ∃ V, Nonempty (ExactPairing V (Γ.obj b')) := by
  obtain ⟨_⟩ := h
  let D := qcohMonoidal hq X
  let C := qcohMonoidal hq Y
  have : (underlyingToColours D).IsEquivalence := isEquivalence_underlyingToColours D
  have : (underlyingToColours C).IsEquivalence := isEquivalence_underlyingToColours C
  let LD := (underlyingToColours D).asEquivalence
  let LC := (underlyingToColours C).asEquivalence
  -- the sheaf
  obtain ⟨x, ⟨i⟩⟩ : ∃ x : (QCoh X : SSet.{u + 1}) _⦋0⦌,
      Nonempty ((underlyingToColours D).obj (Truncated.HomotopyCategory.mk x) ≅ b') := by
    obtain ⟨x, hx⟩ := Truncated.HomotopyCategory.mk_surjective ((underlyingToColours D).objPreimage b')
    exact ⟨x, ⟨eqToIso (congrArg _ hx) ≪≫ (underlyingToColours D).objObjPreimageIso b'⟩⟩
  have hd : InfinityCat.IsDualisable (qcohProj X) x := by
    refine (isDualisable_iff_exactPairing (C := D)).2 ⟨b, ?_⟩
    let _ : ExactPairing b' b := BraidedCategory.exactPairing_swap b b'
    exact ⟨exactPairingCongrLeft i⟩
  have hc : G.hom.app _ x ∈ coherentObjects Y := hcoh x
    (mem_coherentObjects_of_isPerfectObject hX hcl (isPerfectObject_of_isDualisable X hd))
  obtain ⟨v, ⟨pv⟩⟩ := (isDualisable_iff_exactPairing (C := C)).1
    (isDualisable_of_mem_coherentObjects_of_isEquivalence hY hc)
  -- comparison of the right adjoints
  let e := underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback hq f)
  let a := ((LC.symm.toAdjunction.comp (Adjunction.homotopyCategoryAdjunction adj)).comp
    LD.toAdjunction).ofNatIsoLeft ((Functor.associator _ _ _) ≪≫
      ((Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight LC.counitIso.symm _ ≪≫
        Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ e).symm)
  let κ := (a.rightAdjointUniq adjπ).app b'
  let j : (underlyingToColours C).obj (Truncated.HomotopyCategory.mk (G.hom.app _ x)) ≅ Γ.obj b' :=
    LC.functor.mapIso ((HoCat.functor G).mapIso (LD.unitIso.app _ ≪≫ LD.inverse.mapIso i)) ≪≫ κ
  refine ⟨v, ⟨?_⟩⟩
  let _ := @BraidedCategory.exactPairing_swap _ _ _ _
    ((underlyingToColours C).obj (Truncated.HomotopyCategory.mk (G.hom.app _ x))) v pv
  exact exactPairingCongrRight j.symm

end Prestack

end DerivedGeometry

end
