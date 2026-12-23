import Canon.Bridge.Proofs.CGP.State.Johnson.Eigen

/-!
# Network colours with eigen-coupons at the points

The colours and coupons of the network can be chosen so that the lower coupon is an eigenvector
of the twist at each of the points, with eigenvalues that do not depend on the colours of the
edges or on the shift.

## Main results

* `Canon.UnrolledWeightModule.exists_eigenBottomPair`
* `Canon.UnrolledWeightModule.exists_eigenNetworkColours`
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits
open scoped TensorProduct

namespace Canon.SlicedTangle

universe v u w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {κ : Type w}
  {F : κ → C}

/-- An end of a line with one more end on the left. -/
lemma padLeft_singleton_lineInsert (f : ∀ c, F c ⟶ F c) (x : TangleEnd κ) {s t : List (TangleEnd κ)}
    (g : endsObject F s ⟶ endsObject F t) (i : ℕ) :
    padLeft F [x] g ≫ lineInsert f ([x] ++ t) (i + 1) = padLeft F [x] (g ≫ lineInsert f t i) := by
  simp [padLeft, lineInsert]

end Canon.SlicedTangle

namespace Canon.UnrolledWeightModule

open SlicedTangle

variable {r : ℕ} [r.AtLeastTwo]

/-- An eigen-morphism on the left factor of a tensor product is one of the product. -/
lemma whiskerRight_comp_eigen {X Y Z : UnrolledWeightModule r} {ι : X ⟶ Y} {θ : Y ⟶ Y} {c : ℂ}
    (h : ι ≫ θ = c • ι) : ι ▷ Z ≫ θ ▷ Z = c • ι ▷ Z := by
  rw [← comp_whiskerRight, h, MonoidalLinear.smul_whiskerRight]

/-- A bottom pair whose coupon factors through a morphism into its line, so is an eigenvector of
whatever acts on that morphism by a scalar. -/
theorem exists_eigenBottomPair {x : TangleEnd (UnrolledWeightModule r)} {b : ℂ}
    (hb : ∀ n : ℤ, b ≠ n) {w : List (TangleEnd (UnrolledWeightModule r))}
    {W A A' : UnrolledWeightModule r} (j : W ⟶ endsObject id w) {E : W ⟶ A'} [Epi E]
    {ιA : A' ⟶ A} [Mono ιA] {E' : endsObject id w ⟶ A} (hE : j ≫ E' = E ≫ ιA)
    {m : A ⟶ endsObject id w} [Mono m]
    {g₀ : highestWeightModule r b ⟶ A'} (hg₀ : g₀ ≠ 0)
    (κ : highestWeightModule r b ≅ endsObject id [x.flip])
    (M : SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) w w)
    (hM : M.eval id (fun _ _ f => f) = E' ≫ m) :
    ∃ (B : CouponColour (UnrolledWeightModule r) [] (x :: w))
      (B' : CouponColour (UnrolledWeightModule r) [] (dualEnds w ++ [x.flip])),
      (∀ (i : ℕ) (c : ℂ), j ≫ lineInsert (colourTwist r) w i = c • j →
        (show endsObject id [] ⟶ endsObject id (x :: w) from B) ≫
          lineInsert (colourTwist r) (x :: w) (i + 1) = c • B) ∧
      (bottomPair (ofGenerator (.coupon B)) (ofGenerator (.coupon B')) M).eval id (fun _ _ f => f) =
        (ofGenerator (.cup x) : SlicedTangle (UnrolledWeightModule r)
          (CouponColour (UnrolledWeightModule r)) [] [x, x.flip]).eval id (fun _ _ f => f) := by
  obtain ⟨Ψ, Ψ', -, hΨ⟩ := exists_contraction hb hg₀ E (ιA ≫ m)
  let g : CouponColour (UnrolledWeightModule r) [x.flip] w := κ.inv ≫ Ψ ≫ j
  let Φ : CouponColour (UnrolledWeightModule r) w [x.flip] := Ψ' ≫ κ.hom
  refine ⟨(aboveMinimum (ofGenerator (.coupon g))).eval id (fun _ _ f => f),
    (besideMinima (ofGenerator (.coupon Φ))).eval id (fun _ _ f => f), fun i c hc => ?_,
    (eval_bottomPair_congr (eval_ofGenerator _ _ _) (eval_ofGenerator _ _ _) rfl).trans
      (eval_bottomPair_bent _ _ _ ?_)⟩
  · have hB : (aboveMinimum (ofGenerator (.coupon g))).eval id (fun _ _ f => f) =
        (ofGenerator (.cup x) : SlicedTangle (UnrolledWeightModule r)
          (CouponColour (UnrolledWeightModule r)) [] [x, x.flip]).eval id (fun _ _ f => f) ≫
          padLeft id [x] (show endsObject id [x.flip] ⟶ endsObject id w from g) :=
      (eval_comp _ _ _ _).trans (congrArg (_ ≫ ·) ((eval_whiskerLeft _ _ [x] _).trans
        (congrArg (padLeft id [x]) (eval_ofGenerator _ _ _))))
    have hg : g ≫ lineInsert (colourTwist r) w i = c • g := by
      show (κ.inv ≫ Ψ ≫ j) ≫ _ = c • (κ.inv ≫ Ψ ≫ j)
      simp only [Category.assoc, hc, Linear.comp_smul]
    have hp : padLeft id [x] (show endsObject id [x.flip] ⟶ endsObject id w from g) ≫
        lineInsert (colourTwist r) ([x] ++ w) (i + 1) = c • padLeft id [x] g := by
      rw [padLeft_singleton_lineInsert, ← padLeft_smul]
      exact congrArg (padLeft id [x]) hg
    exact (congrArg (· ≫ _) hB).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) hp).trans ((Linear.comp_smul _ _ _ _ _ _).trans
        (congrArg (c • ·) hB.symm))))
  · refine (congrArg₂ (· ≫ ·) (eval_ofGenerator _ _ _) (congrArg₂ (· ≫ ·) hM
      (eval_ofGenerator _ _ _))).trans ?_
    show (κ.inv ≫ Ψ ≫ j) ≫ (E' ≫ m) ≫ Ψ' ≫ κ.hom = _
    simp only [Category.assoc] at hΨ ⊢
    rw [reassoc_of% hE, reassoc_of% hΨ]
    exact κ.inv_hom_id

/-- **Colours and coupons of the network, with eigen-coupons.**  As `exists_networkColours`; in
addition the lower coupon is an eigenvector of the twist at each point, with eigenvalues that do
not depend on the parameters. -/
theorem exists_eigenNetworkColours (hr : 3 ≤ r) {P : List (TangleEnd (UnrolledWeightModule r))}
    (hP : ∀ p ∈ P, ¬ IsZero p.1)
    (hP0 : weightDegree (r := r) 0 (endsObject id P)) :
    ∃ (k : ℤ) (Q : CouponColour (UnrolledWeightModule r) (gradingEnds r k) (gradingEnds r k))
      (ev : Fin P.length → ℂ), (∀ i, ev i ≠ 0) ∧
      (∀ α : ℂ, (∀ n : ℤ, α ≠ n) → ∃ c : ℂ, c ≠ 0 ∧
        ((kirbyColour r α).sum fun U z => z • (encircling true (gradingEnds r k) U :
          SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) _ _).eval id
            (fun _ _ f => f)) = c • Q) ∧
      ∀ {a : ℂ}, (∀ t : ℚ, a ≠ t) → ∀ {j₀ j₁ : ℂ} {J J' : List ℂ},
        (∀ j ∈ j₀ :: J, ∀ n : ℤ, j ≠ n) → (∀ j ∈ j₁ :: J', ∀ n : ℤ, j ≠ n) → ∀ s : ℤ, |s| ≤ 1 →
        let x : TangleEnd (UnrolledWeightModule r) :=
          (highestWeightModule r (-(a + 2 * s)), true)
        let y : TangleEnd (UnrolledWeightModule r) := (highestWeightModule r a, true)
        ∃ (B : CouponColour (UnrolledWeightModule r) [] (x :: sideEnds r a (j₀ :: J) P k))
          (B' : CouponColour (UnrolledWeightModule r) []
            (dualEnds (sideEnds r a (j₀ :: J) P k) ++ [x.flip]))
          (A : CouponColour (UnrolledWeightModule r) [x, y] (loopEnds r (j₁ :: J')))
          (A' : CouponColour (UnrolledWeightModule r) [y.flip, x.flip]
            (dualEnds (loopEnds r (j₁ :: J')))),
          (∀ i : Fin P.length,
            (show endsObject id [] ⟶ endsObject id (x :: sideEnds r a (j₀ :: J) P k) from B) ≫
              lineInsert (colourTwist r) (x :: sideEnds r a (j₀ :: J) P k)
                ((loopEnds r (j₀ :: J)).length + 1 + i + 1) = ev i • B) ∧
          (bottomPair (ofGenerator (.coupon B)) (ofGenerator (.coupon B'))
              (((ofGenerator (.coupon Q)).whiskerLeft P).whiskerLeft
                ((highestWeightModule r a, true) :: loopEnds r (j₀ :: J)))).eval id
              (fun _ _ f => f) =
            (ofGenerator (.cup x) : SlicedTangle (UnrolledWeightModule r)
              (CouponColour (UnrolledWeightModule r)) [] [x, x.flip]).eval id (fun _ _ f => f) ∧
          (topPair (ofGenerator (.coupon A)) (ofGenerator (.coupon A'))).eval id (fun _ _ f => f) =
            (ofGenerator (.cap x) : SlicedTangle (UnrolledWeightModule r)
              (CouponColour (UnrolledWeightModule r)) [x, x.flip] []).eval id (fun _ _ f => f) := by
  obtain ⟨X, ι, ev, hX, hX0, hι, hev0, hev⟩ := exists_eigenModule_line hP hP0
  obtain ⟨k', hk'⟩ := exists_periodicity_shift (r := r) hr hX hX0
  obtain ⟨k, rfl⟩ : ∃ k, k' = -k := ⟨-k', (neg_neg k').symm⟩
  obtain ⟨e, m, he, hm, hQ⟩ := exists_factor_gradingEnds (r := r) k
  refine ⟨k, e ≫ m, ev, hev0, hQ, fun {a} ha {j₀ j₁ J J'} hJ hJ' s hs => ?_⟩
  intro x y
  set b : ℂ := a + 2 * s
  have hb : ∀ t : ℚ, b ≠ t := by simpa [b] using irrational_add ha (2 * s : ℚ)
  have hnb : ∀ t : ℚ, -b ≠ t := fun t h => hb (-t) (by push_cast; linear_combination -h)
  have hna : ∀ t : ℚ, -a ≠ t := fun t h => ha (-t) (by push_cast; linear_combination -h)
  set pre : List (TangleEnd (UnrolledWeightModule r)) :=
    (highestWeightModule r a, true) :: loopEnds r (j₀ :: J) with hpre
  -- the side with the points
  obtain ⟨g₀, hg₀⟩ := hk' ha (hJ j₀ List.mem_cons_self) s hs
  obtain ⟨g₁, hg₁⟩ := exists_hom_loopEnds ha
    (fun i hi => hJ i (List.mem_cons_of_mem _ hi)) hg₀
  let S : UnrolledWeightModule r := (periodicity r).obj ⟨-k⟩
  obtain ⟨i⟩ : Nonempty (highestWeightModule r a ⊗ (endsObject id (loopEnds r J) ⊗
      ((X ⊗ S) ⊗ (highestWeightModule r j₀ ⊗
        ((highestWeightModule r j₀)ᘁ : UnrolledWeightModule r)))) ≅ endsObject id pre ⊗
          (X ⊗ S)) := by
    obtain ⟨i₂⟩ := nonempty_endsObject_loopEnds_cons (r := r) j₀ J
    exact ⟨whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ β_ _ _ ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso i₂.symm _) ≪≫ (α_ _ _ _).symm⟩
  have hg₂ : g₁ ≫ i.hom ≠ 0 := fun h => hg₁ (by rwa [← cancel_mono i.hom, zero_comp])
  obtain ⟨κ⟩ := nonempty_iso_rightDual (r := r) (j := -b) (ne_intCast_of_irrational hnb)
  set v := P ++ gradingEnds r k with hv
  let u := tensorListAppendIso (endObject id) P (gradingEnds r k)
  let p := tensorListAppendIso (endObject id) pre v
  let jW : endsObject id pre ⊗ (X ⊗ endsObject id (gradingEnds r k)) ⟶ endsObject id (pre ++ v) :=
    endsObject id pre ◁ (ι ▷ endsObject id (gradingEnds r k) ≫ u.inv) ≫ p.inv
  let E' : endsObject id (pre ++ v) ⟶ endsObject id pre ⊗ (endsObject id P ⊗ S) :=
    p.hom ≫ endsObject id pre ◁ (u.hom ≫ endsObject id P ◁ e)
  let M' : endsObject id pre ⊗ (endsObject id P ⊗ S) ⟶ endsObject id (pre ++ v) :=
    endsObject id pre ◁ (endsObject id P ◁ m ≫ u.inv) ≫ p.inv
  have : Epi (endsObject id pre ◁ (X ◁ e)) := epi_whiskerLeft _ (LinearMap.lTensor_surjective _ he)
  have : Mono (endsObject id pre ◁ (ι ▷ S)) :=
    mono_whiskerLeft _ (Module.Flat.rTensor_preserves_injective_linearMap _ hι)
  have : Mono M' := mono_comp' (mono_whiskerLeft _ ((injective_of_mono u.inv).comp
    (Module.Flat.lTensor_preserves_injective_linearMap _ hm))) (IsIso.mono_of_iso _)
  have hj : ∀ q : Fin P.length,
      jW ≫ lineInsert (colourTwist r) (pre ++ v) (pre.length + q) = ev q • jW := fun q => by
    have h₁ : lineInsert (colourTwist r) (pre ++ v) (pre.length + q) =
        p.hom ≫ endsObject id pre ◁ lineInsert (colourTwist r) v q ≫ p.inv := by
      rw [← id_tensorHom, ← Category.assoc, Iso.eq_comp_inv]
      exact lineInsert_append_right (colourTwist r) pre v q
    have h₂ : lineInsert (colourTwist r) v q =
        u.hom ≫ lineInsert (colourTwist r) P q ▷ endsObject id (gradingEnds r k) ≫ u.inv := by
      rw [← tensorHom_id, ← Category.assoc, Iso.eq_comp_inv]
      exact lineInsert_append_left (colourTwist r) P (gradingEnds r k) q.2
    simp only [jW, h₁, h₂, Category.assoc, Iso.inv_hom_id_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc]
    rw [reassoc_of% (whiskerRight_comp_eigen (Z := endsObject id (gradingEnds r k)) (hev q)),
      Linear.smul_comp, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp]
  obtain ⟨B, B', hBe, hB⟩ := exists_eigenBottomPair (x := x) (w := pre ++ v)
    (ne_intCast_of_irrational hb) jW (E := endsObject id pre ◁ (X ◁ e))
    (ιA := endsObject id pre ◁ (ι ▷ S)) (E' := E') (by
      simp only [jW, E', Category.assoc, Iso.inv_hom_id_assoc,
        ← MonoidalCategory.whiskerLeft_comp, ← whisker_exchange]) (m := M') hg₂
    (eqToIso (by rw [neg_neg]) ≪≫ κ ≪≫ (ρ_ _).symm)
    ((((ofGenerator (.coupon (Coupon := CouponColour (UnrolledWeightModule r))
      (s := gradingEnds r k) (t := gradingEnds r k) (e ≫ m))).whiskerLeft P)).whiskerLeft pre) (by
      refine (eval_whiskerLeft _ _ pre _).trans ?_
      rw [eval_whiskerLeft]
      erw [eval_ofGenerator]
      simp only [padLeft, Generator.eval, E', M', p, u, Category.assoc,
        MonoidalCategory.whiskerLeft_comp]
      erw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp]
      simp only [Category.assoc]
      rfl)
  -- the other side
  obtain ⟨f₀, hf₀⟩ := exists_hom_loop (r := r) hna (hJ' j₁ List.mem_cons_self) (s := -s)
    (by rw [abs_neg]; omega)
  obtain ⟨f₁, hf₁⟩ := exists_hom_loopEnds hna (fun i hi => hJ' i (List.mem_cons_of_mem _ hi)) hf₀
  obtain ⟨l⟩ : Nonempty (highestWeightModule r (-a) ⊗ (endsObject id (loopEnds r J') ⊗
      (highestWeightModule r j₁ ⊗ ((highestWeightModule r j₁)ᘁ : UnrolledWeightModule r))) ≅
        endsObject id (loopEnds r (j₁ :: J') ++ [y.flip])) := by
    obtain ⟨i₁⟩ := nonempty_endsObject_append_iso (loopEnds r (j₁ :: J')) [y.flip]
    obtain ⟨i₂⟩ := nonempty_endsObject_loopEnds_cons (r := r) j₁ J'
    obtain ⟨i₃⟩ := nonempty_iso_rightDual (r := r) (j := a) (ne_intCast_of_irrational ha)
    exact ⟨β_ _ _ ≪≫ tensorIso (β_ _ _ ≪≫ i₂.symm) (i₃ ≪≫ (ρ_ _).symm) ≪≫ i₁.symm⟩
  have hf₂ : f₁ ≫ l.hom ≠ 0 := fun h => hf₁ (by rwa [← cancel_mono l.hom, zero_comp])
  obtain ⟨A, A', hA⟩ := exists_topPair (x := x) (y := y) (fun n => by
    simpa using ne_intCast_of_irrational (irrational_add hna (-2 * s : ℚ)) n) hf₂
    (eqToIso (congrArg (highestWeightModule r) (by push_cast; ring)) ≪≫ (ρ_ _).symm)
  exact ⟨B, B', A, A', fun q => hBe _ _ (hj q), hB, hA⟩

end Canon.UnrolledWeightModule
