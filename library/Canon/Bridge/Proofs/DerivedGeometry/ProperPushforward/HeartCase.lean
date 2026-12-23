import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.CechResolution
import Canon.Lemmas.DerivedGeometry.ProperPushforward.AugmentedComparison
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Pushforward of a sheaf in the heart, by the Čech complex

Let `f` be a map of prestacks with affine diagonal, with finitely many affine opens covering the
source.  For a sheaf with homology only in degree zero at the charts in these opens, homology in
degree `-q` of its pushforward at the initial point of an open of the target embeds, linearly over
`H₀` there, into cohomology in degree `q` of the Čech complex of the system.  So it vanishes
outside finitely many degrees and is finite where the complex has finite cohomology and the ring
is Noetherian (Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.4, 5.1).

## Main results

* `DerivedGeometry.Prestack.exists_mono_pushforward`: the embedding;
* `DerivedGeometry.Prestack.finite_pushforward_shift`: finiteness;
* `DerivedGeometry.Prestack.subsingleton_pushforward_of_card_le`: vanishing in low degrees.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial Opposite SSet
  MonoidalCategory CartesianMonoidalCategory InfinityCat InfinityFoundations
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {X Y : Prestack k} {f : X ⟶ Y} {κ : Type}
  {P : κ → Set (X.points _⦋0⦌)}

namespace CoverPoints

variable (D : CoverPoints f P)
  (G : ((SSet.truncation 2).obj (QCoh X : SSet.{u + 1})).HomotopyCategory ⥤
    ((SSet.truncation 2).obj (QCoh Y : SSet.{u + 1})).HomotopyCategory)
  (ε : G ⋙ mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback f)) ⟶ 𝟭 _)
  {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  (hR : (dgPoints.algebra Y).app _ D.base.1 = algebraVertex R)

/-- The component at the empty set, as modules: homology at the base of the pushforward. -/
def systemEmptyIso (M : ((SSet.truncation 2).obj (QCoh X : SSet.{u + 1})).HomotopyCategory) :
    ((D.system G ε hR).obj M).obj ∅ ≅ (valueHomology hR).obj (G.obj M) :=
  (RingModule.restrictModule _).mapIso (StructuredArrow.isoMk
    (eqToIso (show ((D.ringSystem G ε 0).obj M).obj ∅ =
      ((homologyUnder hR).obj (G.obj M)).right from D.ringSystem_obj_empty G ε M 0)) (by
      show D.structureMap G ε hR M ∅ ≫ RingModule.ringFunctor.map
        (eqToHom (D.ringSystem_obj_empty G ε M 0)) = _
      rw [structureMap, show homOfLE (Finset.empty_subset (∅ : Finset κ)) = 𝟙 ∅ from rfl,
        CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id,
        eqToHom_map, eqToHom_trans]
      rfl))

end CoverPoints

variable (hP : ∀ i, IsZariskiOpen (animatedAlgebras.piZero k) X.proj (P i) ∧ IsAffineSubprestack (P i))
  (hcov : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) X.proj x) → ∃ i, x ∈ P i)
  (hX : HasAffineDiagonal X.proj) (hY : HasAffineDiagonal Y.proj)
  {G : ((SSet.truncation 2).obj (QCoh X : SSet.{u + 1})).HomotopyCategory ⥤
    ((SSet.truncation 2).obj (QCoh Y : SSet.{u + 1})).HomotopyCategory}
  (adj : mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback f)) ⊣ G)
  (D : CoverPoints f P) {Q : Set (Y.points _⦋0⦌)}
  (hQ : IsZariskiOpen (animatedAlgebras.piZero k) Y.proj Q) (hD : D.target = {v | v.1.1 ∈ Q})
  {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  (hR : (dgPoints.algebra Y).app _ D.base.1 = algebraVertex R)
  [HasShift (hoFunctor.obj (QCoh Y : SSet.{u + 1})) ℤ]
  [HasZeroObject (hoFunctor.obj (QCoh Y : SSet.{u + 1}))]
  [Preadditive (hoFunctor.obj (QCoh Y : SSet.{u + 1}))]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj (QCoh Y : SSet.{u + 1})) n).Additive]
  [Pretriangulated (hoFunctor.obj (QCoh Y : SSet.{u + 1}))]
  (φ' : SuspensionIso (QCoh Y : SSet.{u + 1})
    (shiftFunctor (hoFunctor.obj (QCoh Y : SSet.{u + 1})) (1 : ℤ)))
  (hdist' : ∀ T : Triangle (hoFunctor.obj (QCoh Y : SSet.{u + 1})),
    T ∈ distTriang _ ↔ IsCofiberTriangle φ' T)
  [LinearOrder κ] [Fintype κ]
  {F : hoFunctor.obj (QCoh X : SSet.{u + 1})} (hF : heartOn P F)

include hP hcov hX hY hQ hD φ' hdist' hF in
/-- **Homology of the pushforward embeds into cohomology of the Čech complex.** -/
theorem exists_mono_pushforward (q : ℕ) :
    ∃ m : (valueHomology hR).obj
        ((shiftFunctor (hoFunctor.obj (QCoh Y : SSet.{u + 1})) (q : ℤ)).obj (G.obj F)) ⟶
      (FinsetComplex.complex ((D.system G adj.counit hR).obj F)).homology q, Mono m := by
  classical
  have hT := isEquivalence_toAnimated k
  have hSX := isStableCategory_qcoh X
  have hSY := isStableCategory_qcoh Y
  obtain ⟨_, _, _, _, _, φ, _, hdist⟩ := exists_isTriangulated_hoFunctor _ hSX
  have := hSX.quasicategory
  have := hSY.quasicategory
  obtain ⟨_, _⟩ := exists_isTriangulated_of_preservesSmallColimits.{u, u + 1}
    (C := (QCoh Y : SSet.{u + 1})) (D := (QCoh X : SSet.{u + 1})) (F := underlyingPullback f)
    (preservesSmallColimits_underlyingPullback_field f) hSX.exists_zero φ' φ hSY.exists_zero
    (hasColimitsOfShape_of_isCocomplete (isCocomplete_qcoh Y) fun _ => inferInstance) hdist' hdist
  let push : hoFunctor.obj (QCoh X : SSet.{u + 1}) ⥤ hoFunctor.obj (QCoh Y : SSet.{u + 1}) := G
  let adjP : (hoFunctor.map (underlyingPullback f)).toFunctor ⊣ push := adj
  let _ := adjP.rightAdjointCommShift ℤ
  have := adjP.commShift_of_leftAdjoint ℤ
  have : push.IsTriangulated := adjP.isTriangulated_rightAdjoint
  let e : push ≅ G := Iso.refl _
  let T := D.systemHo G adj.counit hR
  have : T.Additive := D.additive_system G adj.counit hR φ hdist φ' hdist' e
  have : (FinsetComplex.atEmpty T).IsHomological :=
    D.isHomological_system_empty G adj.counit hR φ' hdist' e
  let _ : (FinsetComplex.atEmpty T).ShiftSequence ℤ := Functor.ShiftSequence.tautological _ ℤ
  have hempty : ∀ (M : hoFunctor.obj (QCoh X : SSet.{u + 1})) (n m : ℤ), m = -n →
      Subsingleton ((sheafHomologyIn n Y).obj (HomotopyCategory.mk D.base.1, G.obj M)).module →
        IsZero (((FinsetComplex.atEmpty T).shift m).obj M) := by
    intro M n m hm h
    have hz := (subsingleton_sheafHomologyIn_iff_isZero φ' hSY hR hm (push.obj M)).1 h
    let M' : hoFunctor.obj (QCoh X : SSet.{u + 1}) := (shiftFunctor _ m).obj M
    have hz' : IsZero ((valueHomologyGroup hR).obj (push.obj M')) :=
      hz.of_iso ((valueHomologyGroup hR).mapIso ((push.commShiftIso m).app M))
    have : Subsingleton ((valueHomology hR).obj (push.obj M')) :=
      AddCommGrpCat.subsingleton_of_isZero hz'
    exact (ModuleCat.isZero_of_subsingleton _).of_iso (D.systemEmptyIso G adj.counit hR M')
  refine Exists.elim (FinsetComplex.exists_mono_shift_homology T (heartOn P)
    (fun T' hT' h₁ _ h₃ s hs => ?_) (fun M hM => ?_) (fun M hM => ?_) q hF) fun m hm => ?_
  · -- short exactness at a point
    obtain ⟨S, hS⟩ : ∃ S, (dgPoints.algebra X).app _ (D.point ⟨s, hs⟩).1 = algebraVertex S :=
      ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
    have hmem := (vertex_mem_fullSubcomplex_iff _).1 (D.point ⟨s, hs⟩).2
    obtain ⟨i, hi⟩ := id hs
    have hd := D.isInitial_point ⟨s, hs⟩
    have hchart : IsAffineOpenPoint X (D.point ⟨s, hs⟩).1.1.1 := by
      revert hd
      generalize D.point ⟨s, hs⟩ = d
      revert d
      rw [hD]
      exact fun d hd => isAffineOpenPoint_of_isStronglyInitial_coverSet hT f (fun l => (hP l).1)
        hQ hd
    have hv : ∀ (M : hoFunctor.obj (QCoh X : SSet.{u + 1})), heartOn P M → ∀ n m : ℤ, m = -n →
        n ≠ 0 → IsZero ((sheafHomologyGroup X (D.point ⟨s, hs⟩).1).obj (M⟦m⟧)) :=
      fun M hM n m hm hn => ((subsingleton_sheafHomologyIn_iff_isZero φ hSX hS hm M).1
        (hM i ⟨_, hchart⟩ (hmem.1 i hi) n hn)).of_iso ((valueHomologyGroupSheafIso hS).app _).symm
    exact D.shortExact_system G adj.counit hR φ hdist T' hT' ⟨s, hs⟩
      (hv _ h₁ (-1) 1 (by simp) (by simp)) (hv _ h₃ 1 (-1) (by simp) (by simp))
  · exact hempty M 1 (-1) (by simp) (subsingleton_sheafHomologyIn_pushforward hP hcov hX hY adj D
      hQ hD M 0 (fun i c hc n hn => hM i c hc n hn.ne') 1 Int.one_pos)
  · obtain ⟨L, C, η, g, δ, hd, hL, hC, haug, hLz⟩ :=
      exists_cechResolution hP adj φ hdist φ' hdist' hX hY D hQ hD hR e hM
    exact ⟨L, C, η, g, δ, hd, hL, hC, haug, fun n =>
      hempty L (-((n + 1 : ℕ) : ℤ)) _ (neg_neg _).symm (hLz _ (by omega))⟩
  · let i : (valueHomology hR).obj
        ((shiftFunctor (hoFunctor.obj (QCoh Y : SSet.{u + 1})) (q : ℤ)).obj (G.obj F)) ≅
        (valueHomology hR).obj (push.obj (F⟦(q : ℤ)⟧)) :=
      (valueHomology hR).mapIso ((push.commShiftIso (q : ℤ)).app F).symm
    let j := i ≪≫ (D.systemEmptyIso G adj.counit hR
      ((shiftFunctor (hoFunctor.obj (QCoh X : SSet.{u + 1})) (q : ℤ)).obj F)).symm
    exact ⟨j.hom ≫ m, @mono_comp _ _ _ _ _ _ inferInstance _ hm⟩

include hP hcov hX hY hQ hD φ' hdist' hF in
/-- **Finiteness**: where the complex has finite cohomology the pushforward has finite homology. -/
theorem finite_pushforward_shift [IsNoetherianRing R.1.zeroHomology] (q : ℕ)
    (hfin : Module.Finite R.1.zeroHomology
      ((FinsetComplex.complex ((D.system G adj.counit hR).obj F)).homology q)) :
    Module.Finite R.1.zeroHomology ((valueHomology hR).obj
      ((shiftFunctor (hoFunctor.obj (QCoh Y : SSet.{u + 1})) (q : ℤ)).obj (G.obj F))) := by
  obtain ⟨m, hm⟩ := exists_mono_pushforward hP hcov hX hY adj D hQ hD hR φ' hdist' hF q
  exact Module.Finite.of_injective m.hom ((ModuleCat.mono_iff_injective m).1 hm)

include hP hcov hX hY adj hQ hD φ' hdist' hF in
/-- **Vanishing**: below minus the number of opens the pushforward has no homology. -/
theorem subsingleton_pushforward_of_card_le (q : ℕ) (hq : Fintype.card κ ≤ q) :
    Subsingleton ((sheafHomologyIn (-(q : ℤ)) Y).obj
      (HomotopyCategory.mk D.base.1, G.obj F)).module := by
  obtain ⟨R, hR⟩ : ∃ R, (dgPoints.algebra Y).app _ D.base.1 = algebraVertex R :=
    ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  obtain ⟨m, hm⟩ := exists_mono_pushforward hP hcov hX hY adj D hQ hD hR φ' hdist' hF q
  have : IsEmpty (FinsetComplex.Simplex κ q) := ⟨fun s => by
    have := s.2
    have := Finset.card_le_univ s.1
    omega⟩
  have hzero : IsZero ((FinsetComplex.complex ((D.system G adj.counit hR).obj F)).X q) :=
    (IsZero.iff_id_eq_zero _).2 (Pi.hom_ext _ _ fun s => isEmptyElim s)
  have hh := ShortComplex.isZero_homology_of_isZero_X₂
    ((FinsetComplex.complex ((D.system G adj.counit hR).obj F)).sc q) hzero
  refine (subsingleton_sheafHomologyIn_iff_isZero φ' (isStableCategory_qcoh Y) hR
    (m := (q : ℤ)) (neg_neg _).symm _).2 ?_
  exact (forget₂ (ModuleCat.{u} R.1.zeroHomology) AddCommGrpCat.{u}).map_isZero
    (IsZero.of_mono m hh)

end DerivedGeometry.Prestack

end
