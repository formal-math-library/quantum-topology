/-
Exponents and vertices of glued systems of tetrahedra.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Subdivision.ClassProduct
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.OwnerWeights
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.Value

/-!
# Weights of glued systems

In a system of tetrahedra the edges with one middle form a class; exponents are a weighting when
they add up on every class to its weight.  In a glued system a unit slides to any edge of its
class across the glued faces, so all weightings give one map.

## Main definitions

* `FieldTheoryResults.Orbifold.centreShare T w x`: the exponents at the edges with middle `x`, added.
* `FieldTheoryResults.Orbifold.IsCentreWeighting T w`: weightings of a system.
* `FieldTheoryResults.Orbifold.vertexPoints T`, `FieldTheoryResults.Orbifold.systemFactor D T`: the weights of the
  vertices of a system.

## Main results

* `FieldTheoryResults.Orbifold.isGraphMap_datumData_mate_slide`: exponents slide across a glued face.
* `FieldTheoryResults.Orbifold.isGraphMap_datumData_of_centreShare_eq`: only the sums over the classes
  matter to the map.
-/

open Function Set Finset
open CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.TetraSystem TensorCat DGGPR
open Relation (EqvGen)
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace FieldTheoryResults.Orbifold

/-! ### Classes of edges and vertices -/

section Classes

variable {W : Type} [TopologicalSpace W] {B : Set W}

open Classical in
/-- The weight of a point: `1` on the part for free faces and `2` off it. -/
def pointWeight (B : Set W) (x : W) : ℕ :=
  if x ∈ B then 1 else 2

open Classical in
/-- The share of the class with middle `x` at the tetrahedron `t`. -/
def centreShareAt (T : TetraSystem W B) (e : Fin 4 → Fin 4 → ℕ) (t : Fin T.card) (x : W) : ℕ :=
  ∑ c : Fin 4 × Fin 4, if c.1 < c.2 ∧ T.edgeCentre t c.1 c.2 = x then e c.1 c.2 else 0

/-- The exponents at the edges with middle `x`, added. -/
def centreShare (T : TetraSystem W B) (w : Fin T.card → Fin 4 → Fin 4 → ℕ) (x : W) : ℕ :=
  ∑ t, centreShareAt T (w t) t x

/-- The exponents add up on every class of edges to its weight. -/
def IsCentreWeighting (T : TetraSystem W B) (w : Fin T.card → Fin 4 → Fin 4 → ℕ) : Prop :=
  ∀ x ∈ T.edgeCentres, centreShare T w x = pointWeight B x

open Classical in
/-- The points of the vertices of a system. -/
def vertexPoints (T : TetraSystem W B) : Finset W :=
  Finset.univ.image fun a : Fin T.card × Fin 4 => T.cell a.1 (stdSimplex.vertex a.2)

theorem mem_vertexPoints {T : TetraSystem W B} {x : W} :
    x ∈ vertexPoints T ↔ ∃ t a, T.cell t (stdSimplex.vertex a) = x := by
  classical
  simp [vertexPoints]

/-- An edge of a face in the numbers of the vertices of the face. -/
theorem exists_edgeMiddle_of_face {j a b : Fin 4} (hab : a < b) {z : stdSimplex ℝ (Fin 3)}
    (h : edgeMiddle a b = stdSimplex.map j.succAbove z) :
    ∃ la lb : Fin 3, la < lb ∧ j.succAbove la = a ∧ j.succAbove lb = b ∧
      z = edgeMiddle la lb := by
  have hne : ∀ c, c = a ∨ c = b → c ≠ j := by
    rintro c hc rfl
    have := (DFunLike.congr_fun h c).trans (stdSimplex.map_succAbove_apply_self c z)
    rw [edgeMiddle_apply hab.ne, if_pos hc] at this
    norm_num at this
  obtain ⟨la, rfl⟩ := Fin.exists_succAbove_eq (hne a (Or.inl rfl))
  obtain ⟨lb, rfl⟩ := Fin.exists_succAbove_eq (hne b (Or.inr rfl))
  refine ⟨la, lb, (Fin.strictMono_succAbove j).lt_iff_lt.1 hab, rfl, rfl,
    stdSimplex.ext (funext fun l => ?_)⟩
  rw [← map_edgeMiddle] at h
  exact ((stdSimplex.map_succAbove_apply _ _ l).symm.trans
    (congrArg (fun x : stdSimplex ℝ (Fin 4) => (x : Fin 4 → ℝ) (j.succAbove l)) h.symm)).trans
    (stdSimplex.map_succAbove_apply _ _ l)

/-- An edge of a tetrahedron of a system, as a pair of places in increasing order. -/
abbrev CentreSlot (T : TetraSystem W B) : Type :=
  Fin T.card × {c : Fin 4 × Fin 4 // c.1 < c.2}

/-- The exponents of the numbers at the edges of the tetrahedra of a system. -/
def slotExponents {T : TetraSystem W B} (U : CentreSlot T → ℕ) (t : Fin T.card) (x y : Fin 4) :
    ℕ :=
  if h : x < y then U (t, ⟨(x, y), h⟩) else 0

/-- One more unit at an edge of a tetrahedron of a system. -/
theorem slotExponents_add_single {T : TetraSystem W B} (U : CentreSlot T → ℕ) (t : Fin T.card)
    (c : {c : Fin 4 × Fin 4 // c.1 < c.2}) :
    slotExponents (U + Pi.single (t, c) 1) = update (slotExponents U) t
      (slotExponents U t + edgeExponent c.1.1 c.1.2 1) := by
  classical
  funext t' i j
  by_cases ht : t' = t
  · subst ht
    by_cases h : i < j
    · simp [slotExponents, edgeExponent, h, Pi.single_apply, Subtype.ext_iff, Prod.ext_iff]
    · have : ¬(i = c.1.1 ∧ j = c.1.2) := fun e => h (e.1 ▸ e.2 ▸ c.2)
      simp [slotExponents, edgeExponent, h, this]
  · rw [update_of_ne ht]
    by_cases h : i < j
    · simp [slotExponents, h, ht]
    · simp [slotExponents, h]

end Classes

/-! ### Sliding -/

section Slide

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [BraidedCategory C]
  [RigidCategory C] {k : Type v} [Field k] [Linear k C] [IsAlgClosed k] {θ : 𝟭 C ≅ 𝟭 C} {D₀ : k}
  {S S' : DecoratedSurface C} {V : BordismB S.surface S'.surface}
  {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}

open Classical in
/-- **An automorphism moves along one ribbon**, from below the coupon where it ends to above the
coupon where it starts; the two coupons may be one. -/
theorem Gauge.isGraphMap_constData_shift (hθ : TensorCat.IsModular k θ)
    (hD : D₀ ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ D₀) {X : C}
    {f f' : Fin T.card → (X ⊗ X ⟶ X ⊗ X)} (g : X ≅ X) {P Q : Fin T.card × Fin 4}
    (hm : T.mate P = some Q) (hP : T.outgoing P = true) {p q : Fin 2}
    (hp : T.port P.1 true p = P.2) (hq : T.port Q.1 false q = Q.2)
    (hf : ∀ t, f' t = (if t = Q.1 then Gauge.onLine q g.inv else 𝟙 _) ≫ f t ≫
      if t = P.1 then Gauge.onLine p g.hom else 𝟙 _)
    {n : ℤ} {m : Z.obj S ⟶ Z.obj S'} (h : (constData (T := T) X f).IsGraphMap Z.map n m) :
    (constData (T := T) X f').IsGraphMap Z.map n m := by
  have hQ : T.outgoing Q = false := by
    have := T.outgoing_mate hm
    cases h : T.outgoing Q <;> simp_all
  have hQa : ¬ T.IsArc Q := by
    simp [TetraSystem.IsArc, hQ, T.mate_symm _ _ hm]
  have hPQ : T.arcOf Q = T.arcOf P :=
    Subtype.ext ((T.arcOf_val_of_not hQa (T.mate_symm _ _ hm)).trans
      (congrArg Subtype.val (T.arcOf_of_isArc (Or.inl hP))).symm)
  have hfree : ∀ a : T.Arc, T.mate a.1 = none → a ≠ T.arcOf P := by
    rintro a ha rfl
    rw [T.arcOf_of_isArc (Or.inl hP), hm] at ha
    exact Option.some_ne_none _ ha
  have top : ∀ t i, T.arcOf (t, T.port t true i) = T.arcOf P ↔ t = P.1 ∧ i = p := fun t i =>
    ⟨fun h => by
      have e := T.arcOf_injective h ((T.outgoing_port t true i).trans hP.symm)
      obtain rfl : t = P.1 := congrArg Prod.fst e
      exact ⟨rfl, (T.port_injective ((congrArg Prod.snd e).trans hp.symm)).2⟩,
      fun ⟨h, h'⟩ => by rw [h, h', hp]⟩
  have low : ∀ t i, T.arcOf (t, T.port t false i) = T.arcOf P ↔ t = Q.1 ∧ i = q := fun t i =>
    ⟨fun h => by
      have e := T.arcOf_injective (h.trans hPQ.symm) ((T.outgoing_port t false i).trans hQ.symm)
      obtain rfl : t = Q.1 := congrArg Prod.fst e
      exact ⟨rfl, (T.port_injective ((congrArg Prod.snd e).trans hq.symm)).2⟩,
      fun ⟨h, h'⟩ => by rw [h, h', hq, Prod.mk.eta, hPQ]⟩
  refine Gauge.isGraphMap_constData hθ hD Z (fun a => if a = T.arcOf P then g else Iso.refl X)
    (fun a ha => if_neg (hfree a ha)) (fun t => ?_) h
  simp only [top, low, hf t]
  rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;>
    rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl <;>
    by_cases htP : t = P.1 <;> by_cases htQ : t = Q.1 <;> (try subst htP) <;>
    (try subst htQ) <;>
    simp [Gauge.onLine, *]

variable [MonoidalPreadditive C] [MonoidalLinear k C] (A : SpecialOrbifoldDatum k θ)

/-- **Exponents slide across a glued face**: `q` more units at an edge of the face may be put on
either side. -/
theorem isGraphMap_datumData_mate_slide (hθ : TensorCat.IsModular k θ)
    (hD : D₀ ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ D₀) {P Q : Fin T.card × Fin 4}
    (hm : T.mate P = some Q) (a : Fin 3) (q : ℕ) (w : Fin T.card → Fin 4 → Fin 4 → ℕ)
    {n : ℤ} {m : Z.obj S ⟶ Z.obj S'} :
    (datumData A T (update w P.1 (w P.1 + faceEdgeExponent P.2 a q))).IsGraphMap Z.map n m ↔
      (datumData A T (update w Q.1 (w Q.1 + faceEdgeExponent Q.2 a q))).IsGraphMap Z.map n m := by
  classical
  suffices key : ∀ {P Q : Fin T.card × Fin 4}, T.mate P = some Q → T.outgoing P = true →
      ((datumData A T (update w P.1 (w P.1 + faceEdgeExponent P.2 a q))).IsGraphMap Z.map n m ↔
        (datumData A T (update w Q.1 (w Q.1 + faceEdgeExponent Q.2 a q))).IsGraphMap Z.map n m) by
    have hout := T.outgoing_mate hm
    cases hP : T.outgoing P
    · refine (key (T.mate_symm _ _ hm) ?_).symm
      cases hQ : T.outgoing Q <;> simp_all
    · exact key hm hP
  clear hm P Q
  intro P Q hm hP
  have hQ : T.outgoing Q = false := by
    have := T.outgoing_mate hm
    cases h : T.outgoing Q <;> simp_all
  obtain ⟨hp, hpt⟩ := port_legPos T P.1 P.2
  obtain ⟨hq, hqt⟩ := port_legPos T Q.1 Q.2
  rw [Prod.mk.eta, hP] at hp hpt
  rw [Prod.mk.eta, hQ] at hq hqt
  set g : A.T ≅ A.T := asIso (regionWeight A a ^ q : End A.T) with hg
  have coupon : ∀ (R : Fin T.card × Fin 4) t,
      datumCoupon A (T.positive t) (update w R.1 (w R.1 + faceEdgeExponent R.2 a q) t) =
        if t = R.1 then insertOnLeg A (if T.positive t then -1 else 1) R.2.rev g.hom
          (datumCoupon A (T.positive t) (w t)) else datumCoupon A (T.positive t) (w t) := by
    intro R t
    by_cases ht : t = R.1
    · subst ht
      rw [update_self, if_pos rfl, datumCoupon_add_faceEdge]
      rfl
    · rw [update_of_ne ht, if_neg ht]
  have topLeg : ∀ x, insertOnLeg A (if T.positive P.1 then -1 else 1) P.2.rev g.hom x =
      x ≫ Gauge.onLine (legPos P.2.rev) g.hom := fun x => by
    rw [insertOnLeg_eq_onLine, hpt, if_pos rfl]
  have lowLeg : ∀ x, insertOnLeg A (if T.positive Q.1 then -1 else 1) Q.2.rev g.hom x =
      Gauge.onLine (legPos Q.2.rev) g.hom ≫ x := fun x => by
    rw [insertOnLeg_eq_onLine, hqt, if_neg Bool.false_ne_true]
  have hline : ∀ (r : Fin 2), Gauge.onLine r g.hom ≫ Gauge.onLine r g.inv = 𝟙 (A.T ⊗ A.T) ∧
      Gauge.onLine r g.inv ≫ Gauge.onLine r g.hom = 𝟙 (A.T ⊗ A.T) := fun r => by
    rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl <;> simp [Gauge.onLine]
  constructor
  · refine Gauge.isGraphMap_constData_shift hθ hD Z g.symm hm hP hp hq fun t => ?_
    rw [coupon Q t, coupon P t]
    by_cases htP : t = P.1
    · subst htP
      by_cases htQ : P.1 = Q.1
      · simp only [if_pos htQ, if_true]
        rw [topLeg, congrArg T.positive htQ, lowLeg]
        simp [Category.assoc, (hline _).1]
      · simp only [if_neg htQ, if_true]
        rw [topLeg]
        simp [Category.assoc, (hline _).1]
    · by_cases htQ : t = Q.1
      · subst htQ
        simp only [if_neg htP, if_true]
        rw [lowLeg]
        simp
      · simp [htP, htQ]
  · refine Gauge.isGraphMap_constData_shift hθ hD Z g hm hP hp hq fun t => ?_
    rw [coupon Q t, coupon P t]
    by_cases htP : t = P.1
    · subst htP
      by_cases htQ : P.1 = Q.1
      · simp only [if_pos htQ, if_true]
        rw [topLeg, congrArg T.positive htQ, lowLeg]
        simp [← Category.assoc, (hline _).2]
      · simp only [if_neg htQ, if_true]
        rw [topLeg]
        simp
    · by_cases htQ : t = Q.1
      · subst htQ
        simp only [if_neg htP, if_true]
        rw [lowLeg]
        simp [← Category.assoc, (hline _).2]
      · simp [htP, htQ]

/-- **Only the sums over the classes of edges matter** to the map of a glued system. -/
theorem isGraphMap_datumData_of_centreShare_eq (hθ : TensorCat.IsModular k θ)
    (hD : D₀ ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ D₀) (hglue : T.IsGlued)
    {w w' : Fin T.card → Fin 4 → Fin 4 → ℕ} (hw : ∀ x, centreShare T w x = centreShare T w' x)
    {n : ℤ} {m : Z.obj S ⟶ Z.obj S'} (h : (datumData A T w).IsGraphMap Z.map n m) :
    (datumData A T w').IsGraphMap Z.map n m := by
  classical
  let ι := CentreSlot T
  let mid : ι → Fin T.card × stdSimplex ℝ (Fin 4) := fun s => (s.1, edgeMiddle s.2.1.1 s.2.1.2)
  let centre : ι → V.carrier := fun s => T.edgeCentre s.1 s.2.1.1 s.2.1.2
  let num : (Fin T.card → Fin 4 → Fin 4 → ℕ) → ι → ℕ := fun u s => u s.1 s.2.1.1 s.2.1.2
  let P : (ι → ℕ) → Prop := fun U => (datumData A T (slotExponents U)).IsGraphMap Z.map n m
  have read : ∀ u, datumData A T (slotExponents (num u)) = datumData A T u := fun u =>
    congrArg (constData A.T) <| funext fun t =>
      datumCoupon_congr A _ fun x y hxy => by simp [num, slotExponents, hxy]
  have sum : ∀ u x, centreShare T u x = ∑ s : ι, if centre s = x then num u s else 0 := by
    intro u x
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [centreShareAt, ite_and]
    rw [← Finset.sum_filter, Finset.sum_subtype (p := fun c : Fin 4 × Fin 4 => c.1 < c.2)
      (Finset.univ.filter fun c : Fin 4 × Fin 4 => c.1 < c.2) (by simp)]
  suffices hmove : ∀ (U : ι → ℕ) (s s' : ι), centre s = centre s' →
      (P (U + Pi.single s 1) ↔ P (U + Pi.single s' 1)) by
    have hiff := iff_of_fibre_sum_eq centre P hmove (num w) (num w') fun x => by
      rw [← sum, ← sum, hw]
    have h' : P (num w') := hiff.1 (by show DualData.IsGraphMap _ _ n m; rwa [read])
    simp only [P] at h'
    rwa [read] at h'
  intro U s s' hss'
  let good : Fin T.card × stdSimplex ℝ (Fin 4) → Prop := fun y =>
    ∃ r : ι, mid r = y ∧ (P (U + Pi.single s 1) ↔ P (U + Pi.single r 1))
  have step : ∀ {y y'}, T.Glue y y' → good y → good y' := by
    rintro ⟨t, z⟩ ⟨t', z'⟩ ⟨j, j', z₀, hm, hz, hz'⟩ ⟨⟨u, ⟨x, y⟩, hxy⟩, hr, hiff⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr
    dsimp only at hz hz' hm
    obtain ⟨la, lb, hl, rfl, rfl, rfl⟩ := exists_edgeMiddle_of_face hxy hz
    obtain ⟨a, ha₁, ha₂⟩ : ∃ a : Fin 3, ![0, 1, 0] a = la ∧ ![2, 2, 1] a = lb := by
      clear * - hl
      revert hl la lb
      decide
    refine ⟨(t', ⟨(j'.succAbove la, j'.succAbove lb), Fin.strictMono_succAbove j' hl⟩),
      Prod.ext rfl ?_, hiff.trans ?_⟩
    · show edgeMiddle (j'.succAbove la) (j'.succAbove lb) = z'
      rw [hz', map_edgeMiddle]
    · simp only [P]
      rw [slotExponents_add_single, slotExponents_add_single]
      have := isGraphMap_datumData_mate_slide (m := m) (n := n) A hθ hD Z hm a 1 (slotExponents U)
      rwa [faceEdgeExponent_eq, faceEdgeExponent_eq, ha₁, ha₂] at this
  have hgen : ∀ {y y'}, EqvGen T.Glue y y' → (good y ↔ good y') := by
    intro y y' hy
    induction hy with
    | rel y y' h => exact ⟨step h, step (T.glue_symm h)⟩
    | refl y => rfl
    | symm y y' _ ih => exact ih.symm
    | trans y y' y'' _ _ ih ih' => exact ih.trans ih'
  obtain ⟨r, hr, hiff⟩ := (hgen (hglue (mid s) (mid s') hss')).1 ⟨s, rfl, Iff.rfl⟩
  obtain rfl : r = s' := by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj hr
    obtain ⟨e₁, e₂⟩ := edgeMiddle_injective r.2.2 s'.2.2 h₂
    exact Prod.ext h₁ (Subtype.ext (Prod.ext e₁ e₂))
  exact hiff

/-- **All weightings of a glued system give one map.** -/
theorem isGraphMap_datumData_of_isCentreWeighting (hθ : TensorCat.IsModular k θ)
    (hD : D₀ ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ D₀) (hglue : T.IsGlued)
    {w w' : Fin T.card → Fin 4 → Fin 4 → ℕ} (hw : IsCentreWeighting T w)
    (hw' : IsCentreWeighting T w') {n : ℤ} {m : Z.obj S ⟶ Z.obj S'}
    (h : (datumData A T w).IsGraphMap Z.map n m) : (datumData A T w').IsGraphMap Z.map n m := by
  refine isGraphMap_datumData_of_centreShare_eq A hθ hD Z hglue (fun x => ?_) h
  by_cases hx : x ∈ T.edgeCentres
  · rw [hw x hx, hw' x hx]
  · classical
    have : ∀ u, centreShare T u x = 0 := fun u => Finset.sum_eq_zero fun t _ =>
      Finset.sum_eq_zero fun c _ => if_neg fun hc =>
        hx (T.mem_edgeCentres.2 ⟨t, c.1, c.2, hc.1, hc.2⟩)
    rw [this, this]

end Slide

section Factor

variable {W : Type} [TopologicalSpace W] {B : Set W} {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {k : Type w} [Field k]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  (D : SpecialOrbifoldDatum k θ)

/-- The weights `φ` of the vertices of a system. -/
def systemFactor (T : TetraSystem W B) : k :=
  ((D.phi ^ ∑ x ∈ vertexPoints T, pointWeight B x : kˣ) : k)

end Factor

end FieldTheoryResults.Orbifold

end
