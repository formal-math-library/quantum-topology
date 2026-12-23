/-
A surface weight slides along the ribbon of a triangle from one tetrahedron to the next.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.OwnerWeights.SystemGauge

/-!
# Sliding a weight across a triangle

Two tetrahedra with a common triangle share the three edges of the triangle.  Powers of `ψ` at
one of these edges pass from one tetrahedron to the other along the ribbon of the triangle.

## Main results

* `FieldTheoryResults.Orbifold.Gauge.isGraphMap_constData_slide`: an automorphism slides along a ribbon.
* `FieldTheoryResults.Orbifold.isGraphMap_datumData_slide`: exponents slide across a triangle.
-/

open Set Function CategoryTheory MonoidalCategory
open scoped Manifold ContDiff
open DGGPR RibbonGraphB DefectTQFT DefectTQFT.TetraSystem DefectTQFT.RT TensorCat
open AlgebraicTopology

noncomputable section

universe v u

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace Gauge

/-- A morphism on the line `p` of two. -/
def onLine {X : C} (p : Fin 2) (g : X ⟶ X) : X ⊗ X ⟶ X ⊗ X :=
  (if p = 0 then g else 𝟙 X) ⊗ₘ (if p = 1 then g else 𝟙 X)

variable [Preadditive C] [BraidedCategory C] [RigidCategory C] {k : Type v} [Field k]
  [Linear k C] [IsAlgClosed k] {θ : 𝟭 C ≅ 𝟭 C} {D : k}
  {S S' : DecoratedSurface C} {V : BordismB S.surface S'.surface}
  {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}

/-- **An automorphism slides along a ribbon**: it may be put at the upper line of the coupon
where the ribbon starts or at the lower line of the one where it ends. -/
theorem isGraphMap_constData_slide (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ D) {X : C}
    {f f' : Fin T.card → (X ⊗ X ⟶ X ⊗ X)} (g : X ≅ X) {A B : Fin T.card × Fin 4}
    (hm : T.mate A = some B) (hne : A.1 ≠ B.1) (hA : T.outgoing A = true) {p q : Fin 2}
    (hp : T.port A.1 true p = A.2) (hq : T.port B.1 false q = B.2)
    (h₁ : f' A.1 = f A.1 ≫ onLine p g.hom) (h₂ : f B.1 = onLine q g.hom ≫ f' B.1)
    (h₀ : ∀ t, t ≠ A.1 → t ≠ B.1 → f' t = f t) {n : ℤ} {m : Z.obj S ⟶ Z.obj S'} :
    (constData (T := T) X f).IsGraphMap Z.map n m ↔
      (constData (T := T) X f').IsGraphMap Z.map n m := by
  classical
  have hB : T.outgoing B = false := by
    have := T.outgoing_mate hm
    cases h : T.outgoing B <;> simp_all
  have hBa : ¬ T.IsArc B := by
    simp [TetraSystem.IsArc, hB, T.mate_symm _ _ hm]
  have hAB : T.arcOf B = T.arcOf A :=
    Subtype.ext ((T.arcOf_val_of_not hBa (T.mate_symm _ _ hm)).trans
      (congrArg Subtype.val (T.arcOf_of_isArc (Or.inl hA))).symm)
  have hfree : ∀ a : T.Arc, T.mate a.1 = none → a ≠ T.arcOf A := by
    rintro a ha rfl
    rw [T.arcOf_of_isArc (Or.inl hA)] at ha
    rw [hm] at ha
    exact Option.some_ne_none _ ha
  have top : ∀ t i, T.arcOf (t, T.port t true i) = T.arcOf A ↔ t = A.1 ∧ i = p := fun t i =>
    ⟨fun h => by
      have e := T.arcOf_injective h ((T.outgoing_port t true i).trans hA.symm)
      obtain rfl : t = A.1 := congrArg Prod.fst e
      exact ⟨rfl, (T.port_injective ((congrArg Prod.snd e).trans hp.symm)).2⟩,
      fun ⟨h, h'⟩ => by rw [h, h', hp]⟩
  have low : ∀ t i, T.arcOf (t, T.port t false i) = T.arcOf A ↔ t = B.1 ∧ i = q := fun t i =>
    ⟨fun h => by
      have e := T.arcOf_injective (h.trans hAB.symm) ((T.outgoing_port t false i).trans hB.symm)
      obtain rfl : t = B.1 := congrArg Prod.fst e
      exact ⟨rfl, (T.port_injective ((congrArg Prod.snd e).trans hq.symm)).2⟩,
      fun ⟨h, h'⟩ => by rw [h, h', hq, Prod.mk.eta, hAB]⟩
  have hpow : ∀ r : Fin 2, r = 0 ∨ r = 1 := fun r => by omega
  have fwd : ∀ (φ : X ≅ X) {x y : Fin T.card → (X ⊗ X ⟶ X ⊗ X)},
      y A.1 = x A.1 ≫ onLine p φ.hom → y B.1 = onLine q φ.inv ≫ x B.1 →
      (∀ t, t ≠ A.1 → t ≠ B.1 → y t = x t) →
      (constData (T := T) X x).IsGraphMap Z.map n m →
      (constData (T := T) X y).IsGraphMap Z.map n m := by
    intro φ x y e₁ e₂ e₀
    refine isGraphMap_constData hθ hD Z (fun a => if a = T.arcOf A then φ else Iso.refl X)
      (fun a ha => if_neg (hfree a ha)) fun t => ?_
    simp only [top, low]
    by_cases htA : t = A.1
    · subst htA
      rcases hpow p with rfl | rfl <;> simp [onLine, hne, e₁]
    by_cases htB : t = B.1
    · subst htB
      rcases hpow q with rfl | rfl <;> simp [onLine, htA, e₂]
    simp [htA, htB, e₀ t htA htB]
  have hinv : ∀ (r : Fin 2), onLine r g.inv ≫ onLine r g.hom = 𝟙 (X ⊗ X) ∧
      onLine r g.hom ≫ onLine r g.inv = 𝟙 (X ⊗ X) := fun r => by
    rcases hpow r with rfl | rfl <;> simp [onLine]
  constructor
  · exact fwd g h₁ (by rw [h₂, ← Category.assoc, (hinv q).1, Category.id_comp]) h₀
  · refine fwd g.symm ?_ (h₂) fun t ha hb => (h₀ t ha hb).symm
    rw [h₁, Category.assoc]
    simp [(hinv p).2]

end Gauge

/-! ### The exponents -/

variable [BraidedCategory C] [RightRigidCategory C] {k : Type*} [Field k] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  (D : SpecialOrbifoldDatum k θ)

/-- The exponent `q` at the edge of the region `a` of the face `i` of a tetrahedron. -/
def faceEdgeExponent (i : Fin 4) (a : Fin 3) (q : ℕ) : Fin 4 → Fin 4 → ℕ :=
  edgeExponent (edgeEnd i.rev a).rev (edgeStart i.rev a).rev q

/-- The powers of the weight of a region are invertible. -/
instance isIso_regionWeight_pow (a : Fin 3) (q : ℕ) :
    IsIso (regionWeight D a ^ q : End D.T) := by
  have h : IsUnit (regionWeight D a) := by
    rw [isUnit_iff_isIso]
    fin_cases a
    exacts [inferInstanceAs (IsIso D.leftWeight.hom), inferInstanceAs (IsIso (D.sheetWeight 0).hom),
      inferInstanceAs (IsIso (D.sheetWeight 1).hom)]
  exact (isUnit_iff_isIso _).1 (h.pow q)

/-- **The exponent at an edge of a face is a weight on its leg.** -/
theorem datumCoupon_add_faceEdge (p : Bool) (i : Fin 4) (a : Fin 3) (m : Fin 4 → Fin 4 → ℕ)
    (q : ℕ) :
    datumCoupon D p (m + faceEdgeExponent i a q) =
      insertOnLeg D (if p then -1 else 1) i.rev (regionWeight D a ^ q : End D.T)
        (datumCoupon D p m) := by
  rw [datumCoupon, datumCoupon, ← couponLabel_add_edge]
  refine congrArg _ (funext fun x => funext fun y => ?_)
  simp only [Pi.add_apply, reversedExponent, faceEdgeExponent, edgeExponent, and_comm,
    Fin.rev_inj]

/-- A weight on a leg is a morphism on a line, above the coupon at an outgoing face. -/
theorem insertOnLeg_eq_onLine (ε : ℤˣ) (f : Fin 4) (g : D.T ⟶ D.T)
    (x : D.T ⊗ D.T ⟶ D.T ⊗ D.T) :
    insertOnLeg D ε f g x = if legTop ε f then x ≫ Gauge.onLine (legPos f) g
      else Gauge.onLine (legPos f) g ≫ x := by
  rcases (show legPos f = 0 ∨ legPos f = 1 by omega) with h | h <;>
    simp [insertOnLeg, Gauge.onLine, h]

variable {W : Type} [TopologicalSpace W] {B : Set W}

/-- The line of a face on its coupon is that of the leg in the reversed order. -/
theorem port_legPos (T : TetraSystem W B) (t : Fin T.card) (i : Fin 4) :
    T.port t (T.outgoing (t, i)) (legPos i.rev) = i ∧
      legTop (if T.positive t then -1 else 1) i.rev = T.outgoing (t, i) := by
  cases hp : T.positive t <;> fin_cases i <;>
    simp [TetraSystem.port, TetraSystem.outgoing, hp, DualModel.isUpper, legPos, legTop,
      Fin.rev, Fin.ext_iff]

section Slide

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [BraidedCategory C]
  [RigidCategory C] [MonoidalPreadditive C] {k : Type v} [Field k] [Linear k C]
  [MonoidalLinear k C] [IsAlgClosed k] {θ : 𝟭 C ≅ 𝟭 C} {D : k}
  {S S' : DecoratedSurface C} {V : BordismB S.surface S'.surface}

/-- **Exponents slide across a triangle**: `q` more units at an edge of a triangle may be put in
either of the two tetrahedra at the triangle. -/
theorem isGraphMap_datumData_slide (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ D)
    (A : SpecialOrbifoldDatum k θ) (T : TriangulationB V.carrier) (ε : T.Simplex 3 → ℤˣ)
    (hε : singularChainBoundary V.carrier 3 (T.signedChain ε) ∈
      singularChainsIn V.carrier ((𝓡∂ 3).boundary V.carrier) 2)
    {P Q : TetFace T} (hPQ : partner T P = some Q) (a : Fin 3) (q : ℕ)
    {w w₁ w₂ : T.Simplex 3 → Fin 4 → Fin 4 → ℕ}
    (h₁ : w₁ = update w P.1 (w P.1 + faceEdgeExponent P.2 a q))
    (h₂ : w₂ = update w Q.1 (w Q.1 + faceEdgeExponent Q.2 a q))
    {n : ℤ} {m : Z.obj S ⟶ Z.obj S'} :
    (datumData A (ofTriangulation T ε hε) (w₁ ∘ (Fintype.equivFin _).symm)).IsGraphMap Z.map n m ↔
      (datumData A (ofTriangulation T ε hε)
        (w₂ ∘ (Fintype.equivFin _).symm)).IsGraphMap Z.map n m := by
  classical
  let TS := ofTriangulation T ε hε
  let e := Fintype.equivFin (T.Simplex 3)
  have mate : ∀ {R R' : TetFace T}, partner T R = some R' →
      TS.mate (e R.1, R.2) = some (e R'.1, R'.2) := fun {R R'} h => by
    show (partner T (e.symm (e R.1), R.2)).map _ = _
    rw [e.symm_apply_apply, h]
    rfl
  suffices key : ∀ {R R' : TetFace T}, partner T R = some R' →
      TS.outgoing (e R.1, R.2) = true →
      ((datumData A TS (update w R.1 (w R.1 + faceEdgeExponent R.2 a q) ∘ e.symm)).IsGraphMap
          Z.map n m ↔
        (datumData A TS (update w R'.1 (w R'.1 + faceEdgeExponent R'.2 a q) ∘ e.symm)).IsGraphMap
          Z.map n m) by
    subst h₁ h₂
    have hout := TS.outgoing_mate (mate hPQ)
    cases hP : TS.outgoing (e P.1, P.2)
    · have hne := ((partner_eq_some_iff T _ _).1 hPQ)
      refine (key ((partner_eq_some_iff T _ _).2 ⟨hne.1.symm, hne.2.symm⟩) ?_).symm
      cases hQ : TS.outgoing (e Q.1, Q.2)
      · exact absurd (hP.symm.trans (hout.trans (congrArg (fun b => !b) hQ))) (by decide)
      · rfl
    · exact key hPQ hP
  clear h₁ h₂ hPQ P Q w₁ w₂
  intro P Q hPQ hP
  have hm := mate hPQ
  have hne : Q.1 ≠ P.1 := ((partner_eq_some_iff T _ _).1 hPQ).1
  have hout := TS.outgoing_mate hm
  have hQ : TS.outgoing (e Q.1, Q.2) = false := by
    cases hQ : TS.outgoing (e Q.1, Q.2)
    · rfl
    · exact absurd (hP.symm.trans (hout.trans (congrArg (fun b => !b) hQ))) (by decide)
  obtain ⟨hp, hpt⟩ := port_legPos TS (e P.1) P.2
  obtain ⟨hq, hqt⟩ := port_legPos TS (e Q.1) Q.2
  rw [hP] at hp hpt
  rw [hQ] at hq hqt
  refine (Gauge.isGraphMap_constData_slide hθ hD Z
    (asIso (regionWeight A a ^ q : End A.T)) (A := (e P.1, P.2)) (B := (e Q.1, Q.2)) hm
    (fun h => hne (e.injective h).symm) hP hp hq ?_ ?_ fun t htP htQ => ?_).symm
  · show datumCoupon A (TS.positive (e P.1)) (update w P.1 _ (e.symm (e P.1))) =
      datumCoupon A (TS.positive (e P.1)) (update w Q.1 _ (e.symm (e P.1))) ≫ _
    rw [e.symm_apply_apply, update_self, update_of_ne hne.symm, datumCoupon_add_faceEdge,
      insertOnLeg_eq_onLine, hpt, if_pos rfl]
    rfl
  · show datumCoupon A (TS.positive (e Q.1)) (update w Q.1 _ (e.symm (e Q.1))) =
      _ ≫ datumCoupon A (TS.positive (e Q.1)) (update w P.1 _ (e.symm (e Q.1)))
    rw [e.symm_apply_apply, update_self, update_of_ne hne, datumCoupon_add_faceEdge,
      insertOnLeg_eq_onLine, hqt, if_neg Bool.false_ne_true]
    rfl
  · show datumCoupon A (TS.positive t) (update w P.1 _ (e.symm t)) =
      datumCoupon A (TS.positive t) (update w Q.1 _ (e.symm t))
    rw [update_of_ne fun h => htP (e.symm_apply_eq.1 h),
      update_of_ne fun h => htQ (e.symm_apply_eq.1 h)]

end Slide

end FieldTheoryResults.Orbifold

end
