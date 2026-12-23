import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohHomotopy
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.CechSystem
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.OpenVanishing
import Canon.Bridge.Proofs.InfinityCat.StableTriangulated
import Canon.Lemmas.DerivedGeometry.IndCoherent.Proofs.CoverPoints
import Canon.Lemmas.DerivedGeometry.IndProper.Proofs.SurjectionConservative
import Mathlib.CategoryTheory.Triangulated.Adjunction

/-!
# Pushforward keeps sheaves bounded above

Let `f` be a map to a prestack with affine diagonal from one with affine diagonal and finitely
many affine opens covering its points with values in fields.  If a sheaf has no homology above
degree `a` at the charts in these opens then its pushforward has none at the initial point of an open of the target:
sheaves pushed forward from a member are read at a chart, and the others are built from those by
triangles (Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.3, 2.1).

## Main results

* `DerivedGeometry.Prestack.isZero_of_acyclic_opens`: sheaves acyclic at the charts in the opens
  vanish;
* `DerivedGeometry.Prestack.subsingleton_sheafHomologyIn_pushforward`: the bound.
-/

universe w u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial Opposite SSet
  MonoidalCategory CartesianMonoidalCategory InfinityCat InfinityFoundations
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {X Y : Prestack k} {κ : Type w}
  {P : κ → Set (X.points _⦋0⦌)}
  (hP : ∀ i, IsZariskiOpen (animatedAlgebras.piZero k) X.proj (P i) ∧ IsAffineSubprestack (P i))
  (hcov : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) X.proj x) → ∃ i, x ∈ P i)

include hP in
/-- An affine open contains a chart with a map to each of its points. -/
theorem exists_chart_mem (i : κ) :
    ∃ c : AffineChart X, c.1.1.1 ∈ P i ∧
      ∀ x ∈ P i, Nonempty (Edge c.1.1.1 x) := by
  have hT := isEquivalence_toAnimated k
  have := quasicategory_dgAlgebra k
  have hPi : ∀ a b, Edge a b → a ∈ P i → b ∈ P i := fun _ _ e h => (hP i).1.mem_of_edge e h
  obtain ⟨o, ho⟩ := (exists_isStronglyInitial_iff_of_isEquivalence
    (isEquivalence_dgPoints_fst hT (subprestack X hPi))).2 (hP i).2
  let v := (dgPointsMap (subprestackMap X hPi)).app _ o
  have hv : v.1.1 ∈ P i := dgPointsMap_subprestackMap_mem hPi o
  have hU := (isEquivalence_dgPoints_fst hT (subprestack X hPi)).isStronglyInitial_app ho
  exact ⟨⟨v, P i, (hP i).1, (vertex_mem_fullSubcomplex_iff _).2 hv, hU⟩, hv, fun x hx =>
    ⟨(hU.nonempty_edge ⟨x, (vertex_mem_fullSubcomplex_iff _).2 hx⟩).some.map
      (InfinityCat.fullSubcomplex X.points (P i)).ι⟩⟩

include hP hcov in
/-- **A sheaf acyclic at the charts in the members of a cover is zero.** -/
theorem isZero_of_acyclic_opens (M : hoFunctor.obj (QCoh X : SSet.{u + 1}))
    (h : ∀ i, ∀ c : AffineChart X, c.1.1.1 ∈ P i → ∀ n,
      Subsingleton ((sheafHomologyIn n X).obj (HomotopyCategory.mk c.1, M)).module) :
    IsZero M := by
  have hT := isEquivalence_toAnimated k
  have := quasicategory_dgAlgebra k
  choose y hy hyi using fun i => exists_chart_mem hP i
  obtain ⟨(F : (QCoh X : SSet.{u + 1}) _⦋0⦌), rfl⟩ := HomotopyCategory.mk_surjective M
  obtain ⟨-, -, hdet⟩ := qcoh_stable_cocomplete (isCoCartesianFibration_moduleFamilyProj k)
    exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
    exists_adjunction_baseChange X
  refine (isZero_hoObj_iff_forall_homologyVanishes (isStableCategory_qcoh X) hdet F).2 fun v n =>
    homologyVanishes_of_acyclic_cover hT (fun i => (y i).2) (fun x hx => ?_) F
      (fun i a m => (subsingleton_sheafHomologyIn_iff _ m F).1 (h i (y i) (hy i) m) a) n v
  obtain ⟨i, hi⟩ := hcov x hx
  exact ⟨i, hyi i x hi⟩

include hP in
/-- Homology at the base of the pushforward of a sheaf pushed forward from a member vanishes with
that of the sheaf at a chart in the member. -/
theorem subsingleton_pushforward_openPushforward {f : X ⟶ Y} (hY : HasAffineDiagonal Y.proj)
    {G : ((SSet.truncation 2).obj (QCoh X : SSet.{u + 1})).HomotopyCategory ⥤
      ((SSet.truncation 2).obj (QCoh Y : SSet.{u + 1})).HomotopyCategory}
    (adj : mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback f)) ⊣ G)
    (D : CoverPoints f P) {Q : Set (Y.points _⦋0⦌)}
    (hQ : IsZariskiOpen (animatedAlgebras.piZero k) Y.proj Q) (hD : D.target = {v | v.1.1 ∈ Q})
    (i : κ)
    {Gj : ((SSet.truncation 2).obj
        (QCoh (subprestack X (D.mem_of_edge i)) : SSet.{u + 1})).HomotopyCategory ⥤
      ((SSet.truncation 2).obj (QCoh X : SSet.{u + 1})).HomotopyCategory}
    (adjj : mapHomotopyCategory ((SSet.truncation 2).map
      (underlyingPullback (subprestackMap X (D.mem_of_edge i)))) ⊣ Gj) [Gj.Full] [Gj.Faithful]
    (M : ((SSet.truncation 2).obj (QCoh X : SSet.{u + 1})).HomotopyCategory) (n : ℤ)
    (hM : ∀ c : AffineChart X, c.1.1.1 ∈ P i →
      Subsingleton ((sheafHomologyIn n X).obj (HomotopyCategory.mk c.1, M)).module) :
    Subsingleton ((sheafHomologyIn n Y).obj (HomotopyCategory.mk D.base.1, G.obj (Gj.obj
      ((mapHomotopyCategory ((SSet.truncation 2).map
        (underlyingPullback (subprestackMap X (D.mem_of_edge i))))).obj M)))).module := by
  classical
  have hT := isEquivalence_toAnimated k
  obtain ⟨T, hDR, hDP, z, hz, d, hd⟩ := D
  obtain rfl : T = {v | v.1.1 ∈ Q} := hD
  let D : CoverPoints f P := ⟨_, hDR, hDP, z, hz, d, hd⟩
  let t : {s : Finset κ // s.Nonempty} := ⟨{i}, Finset.singleton_nonempty i⟩
  have hchart := isAffineOpenPoint_of_isStronglyInitial_coverSet hT f (fun l => (hP l).1) hQ
    (hd t)
  have hmem := (vertex_mem_fullSubcomplex_iff _).1 (d t).2
  have hmi := hmem.1 i (Finset.mem_singleton_self i)
  exact @Equiv.subsingleton _ _ (Equiv.ofBijective _
    (bijective_counitHomologyIn_openPushforward hT (hDP i) (hP i).2 adjj hY f hDR
      (z := z) hz (S := coverSet f P {v | v.1.1 ∈ Q} t.1)
      (fun v => ⟨fun hv => ⟨hv.1 i (Finset.mem_singleton_self i), hv.2⟩,
        fun hv => ⟨fun l hl => Finset.mem_singleton.1 hl ▸ hv.1, hv.2⟩⟩)
      (hd t) adj (D.structureArrow t) n _))
    (subsingleton_sheafHomologyIn_openPushforward adjj n hmi M (hM ⟨(d t).1, hchart⟩ hmi))

include hP hcov in
/-- **Pushforward keeps sheaves bounded above**, at the initial point of an open of the target. -/
theorem subsingleton_sheafHomologyIn_pushforward [Finite κ] {f : X ⟶ Y}
    (hX : HasAffineDiagonal X.proj) (hY : HasAffineDiagonal Y.proj)
    {G : ((SSet.truncation 2).obj (QCoh X : SSet.{u + 1})).HomotopyCategory ⥤
      ((SSet.truncation 2).obj (QCoh Y : SSet.{u + 1})).HomotopyCategory}
    (adj : mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback f)) ⊣ G)
    (D : CoverPoints f P) {Q : Set (Y.points _⦋0⦌)}
    (hQ : IsZariskiOpen (animatedAlgebras.piZero k) Y.proj Q) (hD : D.target = {v | v.1.1 ∈ Q})
    (F : ((SSet.truncation 2).obj (QCoh X : SSet.{u + 1})).HomotopyCategory) (a : ℤ)
    (hF : ∀ i, ∀ c : AffineChart X, c.1.1.1 ∈ P i → ∀ n, a < n →
      Subsingleton ((sheafHomologyIn n X).obj (HomotopyCategory.mk c.1, F)).module)
    (n : ℤ) (hn : a < n) :
    Subsingleton ((sheafHomologyIn n Y).obj (HomotopyCategory.mk D.base.1, G.obj F)).module := by
  classical
  have := Fintype.ofFinite κ
  have hT := isEquivalence_toAnimated k
  obtain ⟨T, hDR, hDP, z, hz, d, hd⟩ := D
  obtain rfl : T = {v | v.1.1 ∈ Q} := hD
  have hSX := isStableCategory_qcoh X
  have hSY := isStableCategory_qcoh Y
  obtain ⟨_, _, _, _, _, φ, _, hdist⟩ := exists_isTriangulated_hoFunctor _ hSX
  obtain ⟨_, _, _, _, _, φ', _, hdist'⟩ := exists_isTriangulated_hoFunctor _ hSY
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
  -- homology at the base, of the zero sheaf
  have hbase : ∀ M : hoFunctor.obj (QCoh X : SSet.{u + 1}), IsZero M → ∀ m,
      Subsingleton ((sheafHomologyIn m Y).obj (HomotopyCategory.mk z.1, G.obj M)).module := by
    intro M hM m
    obtain ⟨R, hR⟩ : ∃ R, (dgPoints.algebra Y).app _ z.1 = algebraVertex R :=
      ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
    have := isHomological_valueHomology hR φ' hSY hdist'
    exact (subsingleton_sheafHomologyIn_iff_isZero φ' hSY hR (m := -m) rfl (push.obj M)).2
      ((valueHomologyGroup hR).map_isZero
        (Functor.map_isZero (shiftFunctor _ (-m)) (push.map_isZero hM)))
  suffices key : ∀ (s : Finset κ) (a : ℤ) (M : hoFunctor.obj (QCoh X : SSet.{u + 1})),
      (∀ i, ∀ c : AffineChart X, c.1.1.1 ∈ P i → ∀ n, a < n →
        Subsingleton ((sheafHomologyIn n X).obj (HomotopyCategory.mk c.1, M)).module) →
      (∀ i ∉ s, ∀ c : AffineChart X, c.1.1.1 ∈ P i → ∀ n,
        Subsingleton ((sheafHomologyIn n X).obj (HomotopyCategory.mk c.1, M)).module) →
      ∀ n, a < n →
        Subsingleton ((sheafHomologyIn n Y).obj (HomotopyCategory.mk z.1, G.obj M)).module from
    key Finset.univ a F hF (fun i hi => absurd (Finset.mem_univ i) hi) n hn
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact fun a M _ hM n _ => hbase M
      (isZero_of_acyclic_opens hP hcov M fun i => hM i (Finset.notMem_empty i)) n
  | insert i s _ ih =>
    intro a M hM hs n hn
    obtain ⟨Gj, adjj, hfull, hfaith⟩ := exists_openPushforward hT hX (hDP i) (hP i).2
    let j := subprestackMap X (hDP i)
    have := hfull
    have := hfaith
    let L : hoFunctor.obj (QCoh X : SSet.{u + 1}) ⥤
        hoFunctor.obj (QCoh (subprestack X (hDP i)) : SSet.{u + 1}) :=
      (hoFunctor.map (underlyingPullback j)).toFunctor
    have hSU := isStableCategory_qcoh (subprestack X (hDP i))
    obtain ⟨_, _, _, _, _, φU, _, hdistU⟩ := exists_isTriangulated_hoFunctor _ hSU
    have := hSU.quasicategory
    obtain ⟨_, hLt⟩ := exists_isTriangulated_of_preservesSmallColimits.{u, u + 1}
      (C := (QCoh X : SSet.{u + 1})) (D := (QCoh (subprestack X (hDP i)) : SSet.{u + 1}))
      (F := underlyingPullback j) (preservesSmallColimits_underlyingPullback_field j)
      hSU.exists_zero φ φU hSX.exists_zero
      (hasColimitsOfShape_of_isCocomplete (isCocomplete_qcoh X) fun _ => inferInstance) hdist
      hdistU
    obtain ⟨Z, g, h, hT'⟩ := Pretriangulated.distinguished_cocone_triangle
      (C := hoFunctor.obj (QCoh X : SSet.{u + 1})) (adjj.unit.app M)
    -- the sheaf pushed forward from the open
    have hB : ∀ (c : AffineChart X) (m : ℤ),
        (a < m ∨ ∃ l, l ∉ insert i s ∧ c.1.1.1 ∈ P l) →
          Subsingleton ((sheafHomologyIn m X).obj
            (HomotopyCategory.mk c.1, Gj.obj (L.obj M))).module := by
      intro c m hcm
      obtain ⟨e, heP, ⟨ce⟩, he⟩ := exists_chart_openPushforward hT adjj hX (hP i).1 (hP i).2 c
      refine he m _ (subsingleton_sheafHomologyIn_openPushforward adjj m heP M ?_)
      rcases hcm with hm | ⟨l, hl, hcl⟩
      · exact hM i e heP m hm
      · exact hs l hl e ((hP l).1.mem_of_edge ce hcl) m
    have hpush : Subsingleton ((sheafHomologyIn n Y).obj
        (HomotopyCategory.mk z.1, G.obj (Gj.obj (L.obj M)))).module :=
      subsingleton_pushforward_openPushforward hP hY adj
        ⟨_, hDR, hDP, z, hz, d, hd⟩ hQ rfl i adjj M n fun c hc => hM i c hc n hn
    -- the cone
    have hLZ : IsZero (L.obj Z) :=
      (Triangle.isZero₃_iff_isIso₁ _ (L.map_distinguished _ hT')).2
        (show IsIso ((mapHomotopyCategory ((SSet.truncation 2).map
          (underlyingPullback j))).map (adjj.unit.app M)) from
            have : IsIso (((mapHomotopyCategory ((SSet.truncation 2).map
              (underlyingPullback j))).map (adjj.unit.app M)) ≫ adjj.counit.app _) :=
              (adjj.left_triangle_components M).symm ▸ IsIso.id _
            IsIso.of_isIso_comp_right _ (adjj.counit.app _))
    have hZi : ∀ c : AffineChart X, c.1.1.1 ∈ P i → ∀ m,
        Subsingleton ((sheafHomologyIn m X).obj (HomotopyCategory.mk c.1, Z)).module := by
      intro c hc m
      obtain ⟨x, hx⟩ := exists_point_pullback (hP := hDP i) m hc
      refine (congrArg (fun o : RingModule k => Subsingleton o.module) (hx Z)).mpr ?_
      obtain ⟨R, hR⟩ : ∃ R, (dgPoints.algebra (subprestack X (hDP i))).app _ x = algebraVertex R :=
        ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
      have := isHomological_valueHomology hR φU hSU hdistU
      exact (subsingleton_sheafHomologyIn_iff_isZero φU hSU hR (m := -m) rfl (L.obj Z)).2
        ((valueHomologyGroup hR).map_isZero (Functor.map_isZero (shiftFunctor _ (-m)) hLZ))
    have hGT := push.map_distinguished _ hT'
    refine subsingleton_sheafHomologyIn_obj₁ φ' hSY hdist' hGT rfl hpush ?_
    refine ih (a + 1) Z (fun l c hc m hm => ?_) (fun l hl c hc m => ?_) (n + 1) (by omega)
    · exact subsingleton_sheafHomologyIn_obj₃ φ hSX hdist hT' (m := m - 1) (by omega)
        (hM l c hc (m - 1) (by omega)) (hB c m (.inl (by omega)))
    · by_cases hli : l = i
      · exact hZi c (hli ▸ hc) m
      · exact subsingleton_sheafHomologyIn_obj₃ φ hSX hdist hT' (m := m - 1) (by omega)
          (hs l (by simp [hli, hl]) c hc (m - 1)) (hB c m (.inr ⟨l, by simp [hli, hl], hc⟩))

end DerivedGeometry.Prestack

end
