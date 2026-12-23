/-
The representation of the boundary algebra on the standard space of the inner arc.
-/
import Canon.Lemmas.ConformalNet.Dual.AnnulusGluing
import Canon.Lemmas.ConformalNet.Dual.CircleCentre
import Canon.Lemmas.VonNeumann.AdjunctionCounitRep

/-!
# The boundary algebra on the inner arc

On the gluing of the annulus the boundary arc of the first vacuum sector acts as the inner arc
from the left, that of the second as the inner arc from the right. So the algebra they generate
has a normal representation on the standard space of the inner arc, through which the adjoint of
the counit intertwines it; for a finite net its image is what commutes with the blocks.

## Main results

* `ConformalNet.Net.IsEvaluation.exists_boundaryRep`: the representation and its values.
* `ConformalNet.Net.IsConformal.mem_range_boundaryRep_iff`: its image.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

namespace Net

variable {A T : Net} {τ : TensorProduct A A.reverse T}

/-- The doubled right half of the standard interval reflected onto the inner arc. -/
def reflectToInnerArc :
    Interval.Emb BiInterval.standard.rightPart.mirrorWhite.oriented innerArc :=
  Interval.Emb.reflect 0 (by
      rw [BiInterval.mirrorWhite_oriented_hi]
      show (-1 / 3 : ℝ) ≤ 0 - -(-(1 / 3 : ℝ))
      norm_num)
    (by
      rw [BiInterval.mirrorWhite_oriented_lo]
      show (0 : ℝ) - -(1 / 3) ≤ 1 / 3
      norm_num)

/-- Every element of the inner arc comes from the left half of the coevaluation. -/
theorem IsCoevaluation.exists_toInnerArc {s : BicolouredNet trivial T}
    (hs : IsCoevaluation τ.swap s)
    (u : (A.alg innerArc).Elements) :
    ∃ x, A.map toInnerArc (hs.fold BiInterval.standard.leftPart x) = u := by
  let back : Interval.Emb innerArc BiInterval.standard.leftPart.mirrorBlack.oriented :=
    Interval.Emb.incl (by
        rw [BiInterval.mirrorBlack_oriented_lo]
        show -(1 / 3 : ℝ) ≤ -1 / 3
        norm_num)
      (by
        rw [BiInterval.mirrorBlack_oriented_hi]
        exact le_rfl)
  obtain ⟨x, hx⟩ := (hs.fold_bijective BiInterval.standard.leftPart).2 (A.map back u)
  refine ⟨x, ?_⟩
  refine (congrArg (A.map toInnerArc) hx).trans ((A.map_comp _ _ u).symm.trans ?_)
  exact (A.map_congr (g := Interval.Emb.id innerArc) (fun _ => rfl) u).trans (A.map_id _ u)

variable {C : CircleRep A} {S₁ : StandardForm (A.alg innerArc).alg}
  (W₁ : S₁.space ≃ₗᵢ[ℂ] C.space)
  (hW₁ : ∀ u v, W₁ (S₁.rep u v) =
    C.act innerArc separated_innerArc_outerArc.left_length u (W₁ v))
  (hW₁' : ∀ b, b ∈ C.algebra (⟨1 / 3, 11 / 3, by norm_num⟩ : Interval) (by norm_num) ↔
    ∃ u, ∀ v, W₁ ((S₁.right u).unop v) = b (W₁ v))

/-- An operator read from the action of an arc commutes with what commutes with every arc. -/
theorem CircleRep.read_mem_commutant {p : C.space →L[ℂ] C.space}
    (hp : ∀ J (hJ : J.hi - J.lo < 4) x, Commute p (C.act J hJ x))
    {J : Interval} (hJ : J.hi - J.lo < 4) (x : (A.alg J).Elements) {T : S₁.space →L[ℂ] S₁.space}
    (h : ∀ v, W₁ (T v) = C.act J hJ x (W₁ v)) :
    T ∈ (generated {W₁.symm.conjStarAlgEquiv p}).commutant := by
  have e₀ : W₁.symm.conjStarAlgEquiv (C.act J hJ x) = T := ContinuousLinearMap.ext fun v => by
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, W₁.symm_symm, ← h, W₁.symm_apply_apply]
  have e : star (C.act J hJ (star x)) = C.act J hJ x :=
    (StarHomClass.map_star (C.act J hJ) (star x)).symm.trans (congrArg (C.act J hJ) (star_star x))
  have h' : Commute (star p) (C.act J hJ x) := e ▸ (hp J hJ (star x)).star_star
  have h₂ : Commute (star (W₁.symm.conjStarAlgEquiv p)) T := by
    rw [← e₀, show star (W₁.symm.conjStarAlgEquiv p) = W₁.symm.conjStarAlgEquiv (star p) from
      (StarHomClass.map_star W₁.symm.conjStarAlgEquiv p).symm]
    exact h'.map W₁.symm.conjStarAlgEquiv
  refine mem_commutant_generated_iff.2 ?_
  rintro g rfl
  exact ⟨(e₀ ▸ (hp J hJ x).map W₁.symm.conjStarAlgEquiv : Commute _ T).eq, h₂.eq⟩

include hW₁ hW₁' in
/-- An operator that commutes with both actions of the inner arc commutes, read on the circle,
with both halves. -/
theorem IsConformal.commute_halves_of_commute_rep (hA : A.IsConformal)
    {T : S₁.space →L[ℂ] S₁.space} (hl : ∀ u, Commute T (S₁.rep u))
    (hr : ∀ u, Commute T (S₁.right u).unop) :
    (∀ x, Commute (W₁.conjStarAlgEquiv T) (C.act upperHalf upperHalf_length x)) ∧
      ∀ x, Commute (W₁.conjStarAlgEquiv T) (C.act lowerHalf lowerHalf_length x) := by
  have hc : ∀ (T₁ : S₁.space →L[ℂ] S₁.space) (b : C.space →L[ℂ] C.space),
      (∀ v, W₁ (T₁ v) = b (W₁ v)) → Commute T T₁ → Commute (W₁.conjStarAlgEquiv T) b := by
    intro T₁ b h hT
    rw [← show W₁.conjStarAlgEquiv T₁ = b from ContinuousLinearMap.ext fun v => by
      rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, h, W₁.apply_symm_apply]]
    exact hT.map W₁.conjStarAlgEquiv
  refine CircleRep.commute_of_commute_split hA (a := 1 / 3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun x => ?_) fun x => ?_
  · let f : Interval.Emb ⟨-(1 / 3), 1 / 3, by norm_num⟩ innerArc :=
      Interval.Emb.incl (show (-1 / 3 : ℝ) ≤ -(1 / 3) by norm_num) le_rfl
    rw [← C.act_incl _ separated_innerArc_outerArc.left_length f (fun _ => rfl) x]
    exact hc _ _ (hW₁ _) (hl _)
  · obtain ⟨u, hu⟩ := (hW₁' _).1 (CircleRep.algebra_mono (J := ⟨1 / 3, 4 - 1 / 3, by norm_num⟩)
      (K := ⟨1 / 3, 11 / 3, by norm_num⟩) (by norm_num) (by norm_num) le_rfl
      (show (4 : ℝ) - 1 / 3 ≤ 11 / 3 by norm_num) (C.act_mem_algebra _ _ x))
    exact hc _ _ hu (hr u)

include hW₁ hW₁' in
/-- **The image of the representation.** It is what commutes with the blocks of a vacuum circle,
once the blocks commute with every arc and only the scalars on them commute with both halves. -/
theorem IsConformal.mem_range_boundaryRep_iff (hA : A.IsConformal) {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H}
    {G : Set (H →L[ℂ] H)} (hM : M ≤ generated G)
    (π : M.toStarSubalgebra →⋆ₐ[ℂ] (S₁.space →L[ℂ] S₁.space)) (hπ : IsNormalMap fun m => π m)
    (hl : ∀ u, ∃ m, π m = S₁.rep u) (hr : ∀ u, ∃ m, π m = (S₁.right u).unop)
    (hG : ∀ g ∈ G, ∃ m : M.toStarSubalgebra, (m : H →L[ℂ] H) = g ∧
      (π m ∈ Set.range S₁.rep ∨ π m ∈ Set.range fun u => (S₁.right u).unop))
    {n : ℕ} (q : Fin n → C.space →L[ℂ] C.space)
    (hqc : ∀ i J (hJ : J.hi - J.lo < 4) x, Commute (q i) (C.act J hJ x))
    (hqT : ∀ T, (∀ x, Commute T (C.act upperHalf upperHalf_length x)) →
      (∀ x, Commute T (C.act lowerHalf lowerHalf_length x)) →
        ∀ b, (∀ i, Commute (q i) b) → Commute T b)
    (b : S₁.space →L[ℂ] S₁.space) :
    (∃ m, π m = b) ↔ ∀ i, Commute (W₁.symm.conjStarAlgEquiv (q i)) b := by
  constructor
  · rintro ⟨m, rfl⟩ i
    refine mem_commutant_iff.1 (IsNormalMap.apply_mem_of_generators hM π hπ
      (generated {W₁.symm.conjStarAlgEquiv (q i)}).commutant (fun g hg => ?_) m) _
        (subset_generated _ rfl)
    obtain ⟨m, hm, ⟨u, hu⟩ | ⟨u, hu⟩⟩ := hG g hg
    · exact ⟨m, hm, hu ▸ CircleRep.read_mem_commutant W₁ (hqc i)
        separated_innerArc_outerArc.left_length u (hW₁ u)⟩
    · obtain ⟨x, hx⟩ := IsNormalMap.mem_range.1 ((hW₁'
        (W₁.conjStarAlgEquiv (S₁.right u).unop)).2 ⟨u, fun v => by
          rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, W₁.symm_apply_apply]⟩)
      refine ⟨m, hm, hu ▸ CircleRep.read_mem_commutant W₁ (hqc i)
        (J := ⟨1 / 3, 11 / 3, by norm_num⟩) (by norm_num) x fun v => ?_⟩
      rw [hx, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, W₁.symm_apply_apply]
  · intro hb
    show b ∈ IsNormalMap.range π hπ
    rw [← commutant_commutant (IsNormalMap.range π hπ)]
    refine mem_commutant_iff.2 fun T hT => ?_
    have hT' : ∀ T₁ m, π m = T₁ → Commute T T₁ := fun T₁ m hm =>
      (mem_commutant_iff.1 hT T₁ (IsNormalMap.mem_range.2 ⟨m, hm⟩)).symm
    have hsplit := hA.commute_halves_of_commute_rep W₁ hW₁ hW₁'
      (fun u => (hl u).elim (hT' _)) (fun u => (hr u).elim (hT' _))
    have h := (hqT _ hsplit.1 hsplit.2 (W₁.conjStarAlgEquiv b) fun i => by
      have := (hb i).map W₁.conjStarAlgEquiv
      rwa [show W₁.conjStarAlgEquiv (W₁.symm.conjStarAlgEquiv (q i)) = q i from
        ContinuousLinearMap.ext fun v => by simp] at this).map W₁.symm.conjStarAlgEquiv
    rw [show W₁.symm.conjStarAlgEquiv (W₁.conjStarAlgEquiv T) = T from
        ContinuousLinearMap.ext fun v => by simp,
      show W₁.symm.conjStarAlgEquiv (W₁.conjStarAlgEquiv b) = b from
        ContinuousLinearMap.ext fun v => by simp] at h
    exact h.eq

namespace IsEvaluation

variable {r : BicolouredNet T trivial} {s : BicolouredNet trivial T} (hr : IsEvaluation τ r)
  (hs : IsCoevaluation τ.swap s) (hA : A.IsConformal)

/-- Every element of the inner arc is the reflection of one from the right half of the
evaluation. -/
theorem exists_reflectToInnerArc (u : (A.alg innerArc).Elements) :
    ∃ y, A.map reflectToInnerArc (hr.fold BiInterval.standard.rightPart y) = u := by
  let back : Interval.Emb innerArc BiInterval.standard.rightPart.mirrorWhite.oriented :=
    Interval.Emb.reflect 0 (by
        rw [BiInterval.mirrorWhite_oriented_lo]
        show -(1 / 3 : ℝ) ≤ 0 - 1 / 3
        norm_num)
      (by
        rw [BiInterval.mirrorWhite_oriented_hi]
        show (0 : ℝ) - -1 / 3 ≤ -(-(1 / 3 : ℝ))
        norm_num)
  obtain ⟨y, hy⟩ := (hr.fold_bijective BiInterval.standard.rightPart).2 (A.map back u)
  refine ⟨y, ?_⟩
  refine (congrArg (A.map reflectToInnerArc) hy).trans ((A.map_comp _ _ u).symm.trans ?_)
  exact (A.map_congr (g := Interval.Emb.id innerArc)
    (fun t => show (0 : ℝ) - (0 - (t : ℝ)) = t by ring) u).trans (A.map_id _ u)

variable {SL : StandardForm (spatialTensor (A.alg innerArc).alg (A.alg outerArc).alg)}
  {Tn : StandardForm (T.alg gluingInterval).alg}
  {Y : Bimodule (T.alg gluingInterval).alg
    (spatialTensor (A.alg innerArc).alg (A.alg outerArc).alg)}
  (a : Bimodule.Adjunction SL Tn (IsCoevaluation.annulusBimodule hs hA C) Y)
  (W : Y.space ≃ₗᵢ[ℂ] C.space)
  (hW : ∀ n v, W (Y.left n v) = (hr.vacuumSector hA C).secondBimodule.left n (W v))
  (hW' : ∀ x v, W ((Y.right (rightFactor _ x)).unop v) =
    C.act outerArc separated_innerArc_outerArc.right_length
      (A.map outerArcReflect x) (W v))
  (hW'' : ∀ x v, W ((Y.right (leftFactor _ x)).unop v) =
    C.act innerArc separated_innerArc_outerArc.left_length
      (A.map innerArcReflect x) (W v))

/-- The boundary arc of the first sector is the inner arc from the left. -/
theorem eq_left_of_actsOnFirst (x : (s.alg BiInterval.standard.leftPart).Elements)
    {g : a.fusion.toBimodule.space →L[ℂ] a.fusion.toBimodule.space}
    (hg : (annulusGluing hr hs hA a W hW hW').ActsOnFirst
      ((hs.vacuumSector hA C).upper _ BiInterval.isUpper_leftPart x) g) :
    g = a.fusion.toBimodule.left
      (leftFactor _ (A.map toInnerArc (hs.fold BiInterval.standard.leftPart x))) :=
  (annulusGluing hr hs hA a W hW hW').product.ext_tmul fun ξ η =>
    (hg ξ (Tn.boundedVectorsComp _
        (ConnesFusion.left_comp_right (hs.vacuumSector hA C).firstBimodule x) ξ) η rfl).trans
      ((annulusGluing hr hs hA a W hW hW').product.left_tmul x ξ _ η rfl).symm

include hW'' in
/-- The boundary arc of the second sector is the inner arc from the right. -/
theorem eq_right_of_actsOnSecond (y : (r.alg BiInterval.standard.rightPart).Elements)
    {g : a.fusion.toBimodule.space →L[ℂ] a.fusion.toBimodule.space}
    (hg : (annulusGluing hr hs hA a W hW hW').ActsOnSecond
      ((hr.vacuumSector hA C).upper _ BiInterval.isUpper_rightPart y) g) :
    g = (a.fusion.toBimodule.right
      (leftFactor _ (A.map reflectToInnerArc (hr.fold BiInterval.standard.rightPart y)))).unop :=
  (annulusGluing hr hs hA a W hW hW').product.ext_tmul fun ξ η => (hg ξ η).trans
    (annulusGluing_actsOnSecond hr hs hA a W hW hW' _ (fun v => (hW'' _ v).trans (congrArg
      (fun b : C.space →L[ℂ] C.space => b (W v)) (by
        show C.act innerArc _ (A.map innerArcReflect
          (A.map reflectToInnerArc (hr.fold BiInterval.standard.rightPart y))) =
            C.act _ _ (hr.fold BiInterval.standard.rightPart y)
        rw [← A.map_comp]
        exact C.act_incl _ _ _ (fun t => show (0 : ℝ) - (0 - (t : ℝ)) = t by ring) _))) ξ η).symm

variable {S₂ : StandardForm (A.alg outerArc).alg}
  (k : SL.space ≃ₗᵢ[ℂ] HilbertTensor S₁.space S₂.space)
  (hkl : ∀ u v, k (SL.rep (leftFactor _ u) v) = leftAmp (S₁.rep u) (k v))
  (hkr : ∀ u v, k ((SL.right (leftFactor _ u)).unop v) = leftAmp (S₁.right u).unop (k v))

include hW'' hkl hkr hW₁ in
/-- **The representation of the boundary algebra.** An algebra generated by the boundary arcs of
the two sectors has a normal representation on the standard space of the inner arc that the adjoint
of the counit intertwines; the left and right actions of the arc go to those on that space. -/
theorem exists_boundaryRep {M : VonNeumannAlgebra a.fusion.toBimodule.space}
    (Φl : (s.alg BiInterval.standard.leftPart).Elements → M.toStarSubalgebra)
    (Φr : (r.alg BiInterval.standard.rightPart).Elements → M.toStarSubalgebra)
    (hΦl : ∀ x, (annulusGluing hr hs hA a W hW hW').ActsOnFirst
      ((hs.vacuumSector hA C).upper _ BiInterval.isUpper_leftPart x) (Φl x).1)
    (hΦr : ∀ y, (annulusGluing hr hs hA a W hW hW').ActsOnSecond
      ((hr.vacuumSector hA C).upper _ BiInterval.isUpper_rightPart y) (Φr y).1)
    (hM : M ≤ generated (Set.range (fun x => (Φl x).1) ∪ Set.range fun y => (Φr y).1)) :
    ∃ π : M.toStarSubalgebra →⋆ₐ[ℂ] (S₁.space →L[ℂ] S₁.space), IsNormalMap (fun m => π m) ∧
      (∀ (m : M.toStarSubalgebra) t, m.1 (ContinuousLinearMap.adjoint a.counit.toCLM (k.symm t)) =
        ContinuousLinearMap.adjoint a.counit.toCLM (k.symm (leftAmp (π m) t))) ∧
      (∀ u, ∃ x, π (Φl x) = S₁.rep u ∧
        (Φl x).1 = a.fusion.toBimodule.left (leftFactor _ u)) ∧
      (∀ u, ∃ y, π (Φr y) = (S₁.right u).unop ∧
        (Φr y).1 = (a.fusion.toBimodule.right (leftFactor _ u)).unop) ∧
      (∀ x, π (Φl x) ∈ Set.range S₁.rep) ∧
      ∀ y, π (Φr y) ∈ Set.range fun u => (S₁.right u).unop := by
  have hl := fun x => eq_left_of_actsOnFirst hr hs hA a W hW hW' x (hΦl x)
  have hr' := fun y => eq_right_of_actsOnSecond hr hs hA a W hW hW' hW'' y (hΦr y)
  have hX : ∀ u, (IsCoevaluation.annulusBimodule hs hA C).left (leftFactor _ u) = 0 → u = 0 :=
    fun u hu => S₁.rep_injective (ContinuousLinearMap.ext fun v => W₁.injective (by
      rw [map_zero, zero_apply, map_zero, hW₁, show
        C.act innerArc separated_innerArc_outerArc.left_length u = 0 from
          (C.pairRep_left hA separated_innerArc_outerArc _ _ u).symm.trans hu, zero_apply]))
  have E := Bimodule.Adjunction.exists_counitRep a k hkl hkr hX (Q := M)
    (G := Set.range (fun x => (Φl x).1) ∪ Set.range fun y => (Φr y).1) hM
    (by
      rintro g (⟨x, rfl⟩ | ⟨y, rfl⟩)
      exacts [(Φl x).2, (Φr y).2])
    (by
      rintro g (⟨x, rfl⟩ | ⟨y, rfl⟩)
      · exact ⟨A.map toInnerArc (hs.fold BiInterval.standard.leftPart x), .inl (hl x)⟩
      · exact ⟨A.map reflectToInnerArc (hr.fold BiInterval.standard.rightPart y), .inr (hr' y)⟩)
  refine E.elim fun π h => ⟨π, h.1, h.2.1,
    fun u => (hs.exists_toInnerArc u).elim fun x hx => ?_,
    fun u => (exists_reflectToInnerArc hr u).elim fun y hy => ?_,
    fun x => ⟨A.map toInnerArc (hs.fold BiInterval.standard.leftPart x),
      (h.2.2.1 (Φl x) _ (hl x)).symm⟩,
    fun y => ⟨A.map reflectToInnerArc (hr.fold BiInterval.standard.rightPart y),
      (h.2.2.2 (Φr y) _ (hr' y)).symm⟩⟩
  · have e := hl x
    rw [hx] at e
    exact ⟨x, h.2.2.1 (Φl x) u e, e⟩
  · have e := hr' y
    rw [hy] at e
    exact ⟨y, h.2.2.2 (Φr y) u e, e⟩

end IsEvaluation

end Net

end ConformalNet
