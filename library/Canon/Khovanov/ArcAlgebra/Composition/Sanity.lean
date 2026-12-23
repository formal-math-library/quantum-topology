/-
Tests of the contraction between complexes of stacked diagrams.
-/
import Canon.Khovanov.ArcAlgebra.Composition
import Canon.Lemmas.Khovanov.ArcAlgebra.ComposeBijective
import Canon.Lemmas.Khovanov.ArcAlgebra.StackComplexIso
import Canon.Lemmas.Khovanov.ArcAlgebra.StackCrossings

/-!
# Tests of the contraction map of complexes

For the empty diagram stacked on itself the zero map is not the contraction, and a contraction
sends the tensor of the units to the unit.
-/

namespace KhovanovArc.CompositionSanity

open CategoryTheory Limits TangleB RightGradedModuleCat

/-- The empty diagram with its only orientation. -/
def emptyOrientation : (vertical 0).Orientation where
  out := Sum.elim (fun x => x.1.elim0) (Sum.elim Fin.elim0 Fin.elim0)
  out_edge := by
    rintro (x | i | i)
    · exact x.1.elim0
    · exact i.elim0
    · exact i.elim0
  out_opp x := x.1.elim0
  loopDir l := l.elim0

theorem vertexInclusion_injective {m n : ℕ} (D : PD (2 * n) (2 * m)) (o : D.Orientation)
    (L : Finset D.Crossing) {i : ℤ} (h : (L.card : ℤ) = i + D.xCount o) :
    Function.Injective (vertexInclusion D o L h) := by
  intro v w e
  let f := fun K : {K : Finset D.Crossing // (K.card : ℤ) = i + D.xCount o} =>
    (tangleCube D (2 * (D.xCount o : ℤ) - D.yCount o)).obj K.1
  have hv : ∀ u : (f ⟨L, h⟩).carrier,
      (biproduct.π f ⟨L, h⟩).1 ((biproduct.ι f ⟨L, h⟩).1 u) = u :=
    fun u => congrArg (fun g : f ⟨L, h⟩ ⟶ f ⟨L, h⟩ => g.1 u) (biproduct.ι_π_self f ⟨L, h⟩)
  exact (hv v).symm.trans ((congrArg (biproduct.π f ⟨L, h⟩).1 e).trans (hv w))

theorem xCount_empty (o : ((vertical 0).stack (vertical 0)).Orientation) :
    ((vertical 0).stack (vertical 0)).xCount o = 0 :=
  Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun c => c.elim0)

theorem resolutionAt_empty_stack : resolutionAt ((vertical 0).stack (vertical 0)) ∅ =
    Fin.append (resolutionAt (vertical 0) ∅) (resolutionAt (vertical 0) ∅) :=
  funext fun k => k.elim0

theorem composeMap_one_one :
    composeMap resolutionAt_empty_stack (fun _ => 1) (fun _ => 1) ≠ 0 := by
  have key : ∃ u, ∑ p, ∑ q, ((1 : ℤ) * 1) * composeCoeff resolutionAt_empty_stack p q u ≠ 0 := by
    decide +kernel
  obtain ⟨u, hu⟩ := key
  exact fun e => hu (congrFun e u)

theorem not_isContraction_zero
    (h : ∀ j, emptyOrientation.out (Sum.inr (Sum.inl j)) =
      !emptyOrientation.out (Sum.inr (Sum.inr j))) :
    ¬IsContraction h 0 := by
  intro hc
  have hs := resolutionAt_empty_stack
  have hx : (vertical 0).xCount emptyOrientation = 0 :=
    Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun c => c.elim0)
  have e := hc ∅ ∅ ∅ hs (i₂ := 0) (i₁ := 0) (i := 0) (add_zero 0) (by simp [hx]) (by simp [hx])
    (by simp [xCount_empty]) (fun _ => 1) (fun _ => 1)
  simp only [HomologicalComplex.zero_f, comp_zero, Finset.card_empty, mul_zero, pow_zero,
    one_smul] at e
  refine composeMap_one_one (vertexInclusion_injective _ _ _ _ (e.symm.trans ?_))
  exact (map_zero _).symm

theorem eq_sum_vertexInclusion {m n : ℕ} (D : PD (2 * n) (2 * m)) (o : D.Orientation) (i : ℤ)
    (u : ((tangleComplex D o).X i).carrier) :
    ∃ v : ∀ K : {K : Finset D.Crossing // (K.card : ℤ) = i + D.xCount o},
      Generator D (resolutionAt D K.1) → ℤ,
      u = ∑ K, vertexInclusion D o K.1 K.2 (v K) := by
  let f := fun K : {K : Finset D.Crossing // (K.card : ℤ) = i + D.xCount o} =>
    (tangleCube D (2 * (D.xCount o : ℤ) - D.yCount o)).obj K.1
  refine ⟨fun K => (biproduct.π f K).1 u, ?_⟩
  let ev : (biproduct f ⟶ biproduct f) →+ (biproduct f).carrier :=
    AddMonoidHom.mk' (fun φ => φ.1 u) fun _ _ => rfl
  exact ((congrArg ev (biproduct.total (f := f))).symm.trans
    (map_sum ev (fun K => biproduct.π f K ≫ biproduct.ι f K) Finset.univ))

theorem isContraction_unique {k m n : ℕ} {D₂ : PD (2 * m) (2 * k)} {D₁ : PD (2 * n) (2 * m)}
    {o₂ : D₂.Orientation} {o₁ : D₁.Orientation}
    {h : ∀ j, o₂.out (Sum.inr (Sum.inl j)) = !o₁.out (Sum.inr (Sum.inr j))}
    {Φ Ψ : GradedBimodule.tensorComplex (tangleComplex D₂ o₂) (tangleComplex D₁ o₁) ⟶
      tangleComplex (D₂.stack D₁) (o₂.stack o₁ h)}
    (hΦ : IsContraction h Φ) (hΨ : IsContraction h Ψ) : Φ = Ψ := by
  refine HomologicalComplex.Hom.ext (funext fun i => ?_)
  refine HomologicalComplex.mapBifunctor.hom_ext fun i₂ i₁ hi => ?_
  refine GradedBimodule.tensorOverObj_hom_ext fun u w => ?_
  obtain ⟨v₂, hv₂⟩ := eq_sum_vertexInclusion D₂ o₂ i₂ u
  obtain ⟨v₁, hv₁⟩ := eq_sum_vertexInclusion D₁ o₁ i₁ w
  subst hv₂ hv₁
  simp only [map_sum, AddMonoidHom.finsetSum_apply]
  refine Finset.sum_congr rfl fun K₁ _ => Finset.sum_congr rfl fun K₂ _ => ?_
  have hcard : ((stackSet K₂.1 K₁.1).card : ℤ) =
      i + (D₂.stack D₁).xCount (o₂.stack o₁ h) := by
    have h₂ := K₂.2
    have h₁ := K₁.2
    have hi' : i₂ + i₁ = i := hi
    rw [card_stackSet, xCount_stack]
    push_cast
    omega
  exact (hΦ K₂.1 K₁.1 _ (resolutionAt_stackSet _ _) hi K₂.2 K₁.2 hcard _ _).trans
    (hΨ K₂.1 K₁.1 _ (resolutionAt_stackSet _ _) hi K₂.2 K₁.2 hcard _ _).symm

/-- A diagram of the unknot with one crossing, in front along `1` and `3` when `t` is true. -/
def kinkCode (t : Bool) : PD (2 * 0) (2 * 0) where
  numCrossings := 1
  edge := Sum.map (fun x => (x.1, if x.2 = 0 ∨ x.2 = 2 then x.2 + 1 else x.2 - 1)) id
  edge_edge := by decide
  edge_ne := by decide
  oddOver := fun _ => t
  loops := 0

/-- Its direction, for which it is positive when `t` is true. -/
def kinkCodeOrientation (t : Bool) : (kinkCode t).Orientation where
  out := Sum.elim (fun x => x.2 == 1 || x.2 == 2) (Sum.elim Fin.elim0 Fin.elim0)
  out_edge := by revert t; decide
  out_opp := by revert t; decide
  loopDir l := l.elim0

theorem kinkCode_counts : (kinkCode true).xCount (kinkCodeOrientation true) = 0 ∧
    (kinkCode false).xCount (kinkCodeOrientation false) = 1 := by
  decide +kernel

theorem kinkCode_compatible : ∀ j, (kinkCodeOrientation true).out (Sum.inr (Sum.inl j)) =
    !(kinkCodeOrientation false).out (Sum.inr (Sum.inr j)) :=
  fun j => j.elim0

/-- The first crossing of the stack of the two kinks. -/
def upperCrossing : Finset ((kinkCode true).stack (kinkCode false)).Crossing :=
  {(⟨0, Nat.two_pos⟩ : Fin 2)}

theorem resolutionAt_upperCrossing :
    resolutionAt ((kinkCode true).stack (kinkCode false)) upperCrossing =
      Fin.append (resolutionAt (kinkCode true) Finset.univ)
        (resolutionAt (kinkCode false) ∅) :=
  funext fun c => by
    induction c using Fin.addCases with
    | left l =>
      refine Eq.trans ?_ (Fin.append_left _ _ l).symm
      obtain rfl : l = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 l.2)
      exact (decide_eq_true (Finset.mem_singleton.2 (Fin.ext rfl))).trans
        (decide_eq_true (Finset.mem_univ _)).symm
    | right r =>
      refine Eq.trans ?_ (Fin.append_right _ _ r).symm
      obtain rfl : r = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 r.2)
      have hm : ¬(Fin.natAdd (kinkCode true).numCrossings ⟨0, Nat.one_pos⟩ :
          ((kinkCode true).stack (kinkCode false)).Crossing) ∈ upperCrossing := fun hm =>
        absurd (congrArg Fin.val (Finset.mem_singleton.1 hm)) Nat.one_ne_zero
      exact (@decide_eq_false _ (_) hm).trans (decide_eq_false (Finset.notMem_empty _)).symm

theorem card_upperCrossing : (upperCrossing.card : ℤ) = 0 +
    ((kinkCode true).stack (kinkCode false)).xCount
      ((kinkCodeOrientation true).stack (kinkCodeOrientation false) kinkCode_compatible) := by
  decide +kernel

theorem composeMap_kinks_ne_zero : ∃ u, ∑ p, ∑ q,
    ((1 : ℤ) * 1) * composeCoeff resolutionAt_upperCrossing p q u ≠ 0 := by
  decide +kernel

theorem exists_contraction {k m n : ℕ} {D₂ : PD (2 * m) (2 * k)} {D₁ : PD (2 * n) (2 * m)}
    {o₂ : D₂.Orientation} {o₁ : D₁.Orientation}
    (h : ∀ j, o₂.out (Sum.inr (Sum.inl j)) = !o₁.out (Sum.inr (Sum.inr j))) :
    ∃ Φ, IsContraction h Φ := by
  obtain ⟨e, he⟩ := exists_isContraction_iso h fun L₂ L₁ =>
    composeMap_lift_bijective (resolutionAt_stackSet L₂ L₁) _ (fun _ _ => rfl)
      (composeAddHom_balanced _)
  exact ⟨e.hom, he⟩

theorem contraction_neg {k m n : ℕ} {D₂ : PD (2 * m) (2 * k)} {D₁ : PD (2 * n) (2 * m)}
    {o₂ : D₂.Orientation} {o₁ : D₁.Orientation}
    {h : ∀ j, o₂.out (Sum.inr (Sum.inl j)) = !o₁.out (Sum.inr (Sum.inr j))}
    {Φ : GradedBimodule.tensorComplex (tangleComplex D₂ o₂) (tangleComplex D₁ o₁) ⟶
      tangleComplex (D₂.stack D₁) (o₂.stack o₁ h)}
    (hΦ : IsContraction h Φ)
    {L₂ : Finset D₂.Crossing} {L₁ : Finset D₁.Crossing} {L : Finset (D₂.stack D₁).Crossing}
    (hL : resolutionAt (D₂.stack D₁) L = Fin.append (resolutionAt D₂ L₂) (resolutionAt D₁ L₁))
    {i₂ i₁ i : ℤ} (hi : i₂ + i₁ = i) (h₂ : (L₂.card : ℤ) = i₂ + D₂.xCount o₂)
    (h₁ : (L₁.card : ℤ) = i₁ + D₁.xCount o₁)
    (h' : (L.card : ℤ) = i + (D₂.stack D₁).xCount (o₂.stack o₁ h))
    (hodd : Odd (D₁.xCount o₁ * L₂.card)) (v₂ : Generator D₂ (resolutionAt D₂ L₂) → ℤ)
    (v₁ : Generator D₁ (resolutionAt D₁ L₁) → ℤ) :
    (HomologicalComplex.ιMapBifunctor (tangleComplex D₂ o₂) (tangleComplex D₁ o₁)
        (GradedBimodule.tensorOver (ArcAlgebra.grading k) (ArcAlgebra.grading m)
          (ArcAlgebra.grading n) ℤ) (ComplexShape.up ℤ) i₂ i₁ i hi ≫ Φ.f i).1
        (GradedBimodule.tmulHom (vertexInclusion D₂ o₂ L₂ h₂ v₂)
          (vertexInclusion D₁ o₁ L₁ h₁ v₁)) =
      -vertexInclusion (D₂.stack D₁) (o₂.stack o₁ h) L h' (composeMap hL v₂ v₁) := by
  rw [hΦ L₂ L₁ L hL hi h₂ h₁ h' v₂ v₁, hodd.neg_one_pow, neg_one_smul, map_neg]

theorem odd_kinks : Odd ((kinkCode false).xCount (kinkCodeOrientation false) *
    (Finset.univ : Finset (kinkCode true).Crossing).card) := by
  decide +kernel

theorem card_kinks : ((Finset.univ : Finset (kinkCode true).Crossing).card : ℤ) =
      1 + (kinkCode true).xCount (kinkCodeOrientation true) ∧
    (((∅ : Finset (kinkCode false).Crossing).card : ℤ) =
      -1 + (kinkCode false).xCount (kinkCodeOrientation false)) := by
  decide +kernel

theorem composeMap_kinks :
    composeMap resolutionAt_upperCrossing (fun _ => 1) (fun _ => 1) = fun _ => 1 := by
  have key : ∀ u, ∑ p, ∑ q,
      ((1 : ℤ) * 1) * composeCoeff resolutionAt_upperCrossing p q u = 1 := by
    decide +kernel
  exact funext key

/-- For a positive kink over a negative one the contraction sends the tensor of the sums of all
labellings to minus the sum of all labellings. -/
theorem exists_contraction_kinks :
    ∃ Φ, IsContraction kinkCode_compatible Φ ∧
      (HomologicalComplex.ιMapBifunctor (tangleComplex (kinkCode true) (kinkCodeOrientation true))
          (tangleComplex (kinkCode false) (kinkCodeOrientation false))
          (GradedBimodule.tensorOver (ArcAlgebra.grading 0) (ArcAlgebra.grading 0)
            (ArcAlgebra.grading 0) ℤ) (ComplexShape.up ℤ) 1 (-1) 0 (add_neg_cancel 1) ≫ Φ.f 0).1
          (GradedBimodule.tmulHom
            (vertexInclusion (kinkCode true) (kinkCodeOrientation true) Finset.univ card_kinks.1
              fun _ => 1)
            (vertexInclusion (kinkCode false) (kinkCodeOrientation false) ∅ card_kinks.2
              fun _ => 1)) =
        -vertexInclusion ((kinkCode true).stack (kinkCode false))
          ((kinkCodeOrientation true).stack (kinkCodeOrientation false) kinkCode_compatible)
          upperCrossing card_upperCrossing
          (fun _ => 1) :=
  (exists_contraction kinkCode_compatible).elim fun Φ hΦ =>
    ⟨Φ, hΦ, (contraction_neg hΦ resolutionAt_upperCrossing (add_neg_cancel 1) card_kinks.1
      card_kinks.2 card_upperCrossing odd_kinks _ _).trans (by rw [composeMap_kinks])⟩

/-- A contraction is an isomorphism of complexes. -/
theorem isIso_of_isContraction {k m n : ℕ} {D₂ : PD (2 * m) (2 * k)} {D₁ : PD (2 * n) (2 * m)}
    {o₂ : D₂.Orientation} {o₁ : D₁.Orientation}
    {h : ∀ j, o₂.out (Sum.inr (Sum.inl j)) = !o₁.out (Sum.inr (Sum.inr j))}
    {Φ : GradedBimodule.tensorComplex (tangleComplex D₂ o₂) (tangleComplex D₁ o₁) ⟶
      tangleComplex (D₂.stack D₁) (o₂.stack o₁ h)}
    (hΦ : IsContraction h Φ) : IsIso Φ := by
  obtain ⟨e, he⟩ := exists_isContraction_iso h fun L₂ L₁ =>
    composeMap_lift_bijective (resolutionAt_stackSet L₂ L₁) _ (fun _ _ => rfl)
      (composeAddHom_balanced _)
  rw [isContraction_unique hΦ he]
  infer_instance

/-- Twice a contraction is not one. -/
theorem not_isContraction_twice : ∃ Φ, IsContraction kinkCode_compatible Φ ∧
    ¬IsContraction kinkCode_compatible (Φ + Φ) := by
  obtain ⟨Φ, hΦ⟩ := exists_contraction kinkCode_compatible
  refine ⟨Φ, hΦ, fun h2 => ?_⟩
  have e : Φ + Φ = Φ := isContraction_unique h2 hΦ
  rw [add_eq_right] at e
  subst e
  have e1 := contraction_neg hΦ resolutionAt_upperCrossing (add_neg_cancel 1) card_kinks.1
    card_kinks.2 card_upperCrossing odd_kinks (fun _ => 1) fun _ => 1
  rw [composeMap_kinks] at e1
  simp only [HomologicalComplex.zero_f, comp_zero] at e1
  have e2 : (0 : Generator ((kinkCode true).stack (kinkCode false))
      (resolutionAt _ upperCrossing) → ℤ) = -fun _ => 1 :=
    vertexInclusion_injective _ _ _ card_upperCrossing
      ((map_zero _).trans (e1.trans (map_neg _ _).symm))
  obtain ⟨u, -⟩ : ∃ _u : Generator ((kinkCode true).stack (kinkCode false))
      (resolutionAt _ upperCrossing), True := by
    decide +kernel
  exact absurd (congrFun e2 u) (by norm_num)

end KhovanovArc.CompositionSanity
