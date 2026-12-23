/-
The incoming side of a folded product read through a Dehn twist.
-/
import Canon.Bordism.TwoDim
import Canon.Lemmas.Bordism.CylinderCollar
import Canon.Lemmas.BordismPresentation.Model.FaceMaps
import Canon.Lemmas.BordismPresentation.Model.FoldExists.Exists
import Canon.Lemmas.Surface.AnnulusTwist

/-!
# A folded product with a twisted side

If the incoming side of a bordism is read through a twist of the cylinder, the other three faces
stay what they were.  For the fold of the cylinder over the circle the result is another
bordism: a product of a segment and an interval meets the four faces in a loop, which winds once
more after the twist.  So a folded product is not fixed by its source, its target and one side.

## Main definitions

* `BordismPresentation.GeneratorsWitnesses.sideTwist`: one turn of the cylinder over the circle.
* `BordismPresentation.GeneratorsWitnesses.twistSide W`: `W` with the incoming side read through
  the twist.

## Main results

* `BordismPresentation.GeneratorsWitnesses.not_homeomorph_twistSide`: for the fold of the
  cylinder no homeomorphism which matches the four faces goes to the twisted bordism.
-/

open BordismB Set Function
open Manifold (halfLineMk halfLineCoord)
open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.GeneratorsWitnesses

/-- One turn of the cylinder over the circle, which fixes its top and bottom thirds. -/
def sideTwist : (cylinder circle).carrier ≃ₘ^∞⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯
    (cylinder circle).carrier :=
  (cylinderDiffeomorph circle).trans <| (Diffeomorph.prodComm _ _ _ _ _).trans <|
    ({ toEquiv := (Surface.AnnulusTwist.twist 1).toEquiv
       contMDiff_toFun := Surface.AnnulusTwist.contMDiff_twist 1
       contMDiff_invFun := Surface.AnnulusTwist.contMDiff_twist_symm 1 } :
      (Circle × Icc (0 : ℝ) 1) ≃ₘ^∞⟮(𝓡 1).prod (𝓡∂ 1), (𝓡 1).prod (𝓡∂ 1)⟯
        (Circle × Icc (0 : ℝ) 1)).trans <|
      (Diffeomorph.prodComm _ _ _ _ _).trans (cylinderDiffeomorph circle).symm

/-- The value of the twist in the coordinates of the cylinder. -/
theorem sideTwist_apply (v : Icc (0 : ℝ) 1) (x : Circle) :
    sideTwist ((cylinderDiffeomorph circle).symm (v, x)) =
      (cylinderDiffeomorph circle).symm
        (v, x * Circle.exp (2 * Real.pi * 1 * Surface.AnnulusTwist.profile v)) :=
  rfl

/-- The twist fixes the points of the top and of the bottom third. -/
theorem sideTwist_eq_self {p : (cylinder circle).carrier}
    (h : ((cylinderDiffeomorph circle p).1 : ℝ) ≤ 1 / 3 ∨
      2 / 3 ≤ ((cylinderDiffeomorph circle p).1 : ℝ)) : sideTwist p = p := by
  obtain ⟨v, x, rfl⟩ : ∃ v x, (cylinderDiffeomorph circle).symm (v, x) = p :=
    ⟨_, _, (cylinderDiffeomorph circle).symm_apply_apply p⟩
  rw [Diffeomorph.apply_symm_apply] at h
  refine (sideTwist_apply v x).trans ?_
  congr 2
  rcases h with h | h
  · rw [Surface.AnnulusTwist.profile_of_le h, mul_zero, Circle.exp_zero]
    exact @mul_one Circle _ x
  · rw [Surface.AnnulusTwist.profile_of_ge h, mul_one, mul_one, Circle.exp_two_pi]
    exact @mul_one Circle _ x

/-- The twist fixes both collars of the cylinder near the ends. -/
theorem sideTwist_collars {s : EuclideanHalfSpace 1} (hs : s.1 0 < 1) (x : circle.carrier) :
    sideTwist ((cylinder circle).inCollar (s, x)) = (cylinder circle).inCollar (s, x) ∧
      sideTwist ((cylinder circle).outCollar (s, x)) = (cylinder circle).outCollar (s, x) := by
  have h0 := Manifold.halfLineCoord_nonneg s
  have h : collarProfile (halfLineCoord s) ≤ 1 / 3 := by
    unfold collarProfile
    rw [div_le_iff₀ (by linarith)]
    have : halfLineCoord s < 1 := hs
    linarith
  exact ⟨sideTwist_eq_self (Or.inl ((cylinderInCollar_fst (s, x)).trans_le h)),
    sideTwist_eq_self (Or.inr (le_trans (by linarith) (cylinderOutCollar_fst (s, x)).ge))⟩

variable {N : ClosedOrientedManifold 1} {S T : BordismB circle N}

/-- The bordism `W` with its incoming side read through the twist. -/
def twistSide (W : TwoBordism S T) : TwoBordism S T :=
  { W with
    inCollar := fun p => W.inCollar (p.1, sideTwist p.2)
    isLocalDiffeomorph_inCollar :=
      fun p => (((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).prodCongr
        sideTwist).isLocalDiffeomorph p).comp _ _ (W.isLocalDiffeomorph_inCollar _)
    injective_inCollar := W.injective_inCollar.comp (injective_id.prodMap sideTwist.injective)
    disjoint_range_inCollar_outCollar := Set.disjoint_of_subset_left
      (by rintro _ ⟨p, rfl⟩; exact ⟨_, rfl⟩) W.disjoint_range_inCollar_outCollar
    exists_sourceCollar_inCollar := by
      obtain ⟨ε, hε, h⟩ := W.exists_sourceCollar_inCollar
      refine ⟨min ε 1, lt_min hε one_pos, fun s t x hs ht => ?_⟩
      rw [(sideTwist_collars (hs.trans_le (min_le_right _ _)) x).1]
      exact h s t x (hs.trans_le (min_le_left _ _)) (ht.trans_le (min_le_left _ _))
    exists_targetCollar_inCollar := by
      obtain ⟨ε, hε, h⟩ := W.exists_targetCollar_inCollar
      refine ⟨min ε 1, lt_min hε one_pos, fun s t x hs ht => ?_⟩
      rw [(sideTwist_collars (hs.trans_le (min_le_right _ _)) x).2]
      exact h s t x (hs.trans_le (min_le_left _ _)) (ht.trans_le (min_le_left _ _))
    boundary_eq := by
      have e : W.inCollar '' {p | p.1.1 0 = 0} =
          (fun p : EuclideanHalfSpace 1 × (cylinder circle).carrier =>
            W.inCollar (p.1, sideTwist p.2)) '' {p | p.1.1 0 = 0} := by
        refine Subset.antisymm ?_ ?_
        · rintro _ ⟨⟨t, c⟩, ht, rfl⟩
          obtain ⟨c, rfl⟩ := sideTwist.surjective c
          exact ⟨(t, c), ht, rfl⟩
        · rintro _ ⟨⟨t, c⟩, ht, rfl⟩
          exact ⟨(t, sideTwist c), ht, rfl⟩
      exact e ▸ W.boundary_eq }

/-- Equivalent bordisms are homeomorphic with their four faces matched. -/
theorem exists_homeomorph_faces {M : ClosedOrientedManifold 1} {S T : BordismB M N}
    {V V' : TwoBordism S T} (h : TwoBordism.Class.mk V = TwoBordism.Class.mk V') :
    ∃ α : V.carrier ≃ₜ V'.carrier, (∀ p, α (V.sourceCollar (0, p)) = V'.sourceCollar (0, p)) ∧
      (∀ p, α (V.targetCollar (0, p)) = V'.targetCollar (0, p)) ∧
      (∀ c, α (V.inCollar (0, c)) = V'.inCollar (0, c)) ∧
      ∀ c, α (V.outCollar (0, c)) = V'.outCollar (0, c) := by
  obtain ⟨ψ, -, ε, hε, hs, ht, hi, ho⟩ := TwoBordism.Class.mk_eq_mk_iff.1 h
  exact ⟨ψ.toHomeomorph, fun p => hs (0, p) hε, fun p => ht (0, p) hε, fun p => hi (0, p) hε,
    fun p => ho (0, p) hε⟩

/-- In the fold of the cylinder over the circle no homeomorphism fixes the source, the target and
the outgoing side and turns the incoming side once. -/
theorem not_homeomorph_turnSide
    {W : TwoBordism (cylinder circle) (glue (cylinder circle) (cylinder circle).reverse)}
    {q : Icc (0 : ℝ) 1 × (cylinder circle).carrier → W.carrier}
    (hq : Fold.IsFoldMap (S := cylinder circle) (S' := (cylinder circle).reverse) (fun p => p) W q) (φ : W.carrier ≃ₜ W.carrier)
    (hs : ∀ p, φ (W.sourceCollar (0, p)) = W.sourceCollar (0, p))
    (ht : ∀ p, φ (W.targetCollar (0, p)) = W.targetCollar (0, p))
    (ho : ∀ c, φ (W.outCollar (0, c)) = W.outCollar (0, c))
    (hi : ∀ c, φ (W.inCollar (0, c)) = W.inCollar (0, sideTwist c)) : False := by
  have hz : halfLineMk 0 = (0 : EuclideanHalfSpace 1) :=
    Manifold.halfLine_ext (Manifold.halfLineCoord_mk_of_nonneg le_rfl)
  -- the circle coordinate of the folded product
  have hqm : Topology.IsQuotientMap q :=
    hq.continuous.isClosedMap.isQuotientMap hq.continuous hq.surjective
  let θ : (cylinder circle).carrier → Circle := fun p => (cylinderDiffeomorph circle p).2
  have hθ : Continuous θ := continuous_snd.comp (cylinderDiffeomorph circle).continuous
  let r : W.carrier → Circle := fun w => θ (surjInv hq.surjective w).2
  have hr : ∀ a, r (q a) = θ a.2 := fun a => by
    rcases (hq.eq_iff _ _).1 (surjInv_eq hq.surjective (q a)) with h | ⟨y, h₁, h₂⟩
    · exact congrArg (fun z => θ z.2) h
    · exact congrArg θ (h₁.trans h₂.symm)
  have hrc : Continuous r := hqm.continuous_iff.2 <| by
    rw [show r ∘ q = fun a => θ a.2 from funext hr]
    exact hθ.comp continuous_snd
  -- the rectangle over the segment through `1` and its image
  let o : circle.carrier := (1 : Circle)
  let pt : Icc (0 : ℝ) 1 → (cylinder circle).carrier :=
    fun v => (cylinderDiffeomorph circle).symm (v, o)
  have hpt : Continuous pt :=
    (cylinderDiffeomorph circle).symm.continuous.comp (continuous_id.prodMk continuous_const)
  have hθpt : ∀ v, θ (pt v) = 1 := fun v =>
    congrArg Prod.snd ((cylinderDiffeomorph circle).apply_symm_apply (v, o))
  let P : ℝ → Icc (0 : ℝ) 1 := projIcc 0 1 zero_le_one
  let H : C(ℝ × ℝ, Circle) := ⟨fun z => r (φ (q (P z.1, pt (P z.2)))),
    hrc.comp (φ.continuous.comp (hq.continuous.comp
      ((continuous_projIcc.comp continuous_fst).prodMk
        (hpt.comp (continuous_projIcc.comp continuous_snd)))))⟩
  have hP0 : P 0 = Fold.left := by
    refine Subtype.ext ?_
    simp [P, Fold.left]
  have hP1 : P 1 = Fold.right := by
    refine Subtype.ext ?_
    simp [P, Fold.right]
  have hin : pt (P 0) = (cylinder circle).inCollar (halfLineMk 0, o) := by
    refine (cylinderDiffeomorph circle).injective ?_
    refine ((cylinderDiffeomorph circle).apply_symm_apply _).trans ?_
    refine Prod.ext (Subtype.ext ?_) rfl
    show (P 0 : ℝ) = ((cylinderInCollar circle.carrier (halfLineMk 0, o)).1 : ℝ)
    rw [cylinderInCollar_fst, Manifold.halfLineCoord_mk_of_nonneg le_rfl, collarProfile_zero]
    simp [P]
  have hout : pt (P 1) = (cylinder circle).outCollar (halfLineMk 0, o) := by
    refine (cylinderDiffeomorph circle).injective ?_
    refine ((cylinderDiffeomorph circle).apply_symm_apply _).trans ?_
    refine Prod.ext (Subtype.ext ?_) rfl
    show (P 1 : ℝ) = ((cylinderOutCollar circle.carrier (halfLineMk 0, o)).1 : ℝ)
    rw [cylinderOutCollar_fst, Manifold.halfLineCoord_mk_of_nonneg le_rfl, collarProfile_zero]
    simp [P]
  have hleft : ∀ t, H (0, t) = 1 := fun t => by
    show r (φ (q (P 0, pt (P t)))) = 1
    rw [hP0, hq.target_left, hz, ht, ← hz, ← hq.target_left, hr, hθpt]
  have hright : ∀ t, H (1, t) = 1 := fun t => by
    show r (φ (q (P 1, pt (P t)))) = 1
    rw [hP1, hq.target_right, hz, ht, ← hz, ← hq.target_right, hr, hθpt]
  have htop : ∀ s, H (s, 1) = 1 := fun s => by
    show r (φ (q (P s, pt (P 1)))) = 1
    rw [(hq.eq_iff (P s, pt (P 1)) (Fold.left, pt (P 1))).2 (Or.inr ⟨_, hout, hout⟩),
      hq.target_left, hz, ht, ← hz, ← hq.target_left, hr, hθpt]
  have hbot : ∀ s, H (s, 0) =
      Circle.exp (2 * Real.pi * Surface.AnnulusTwist.profile (1 - 4 * P s)) := fun s => by
    show r (φ (q (P s, pt (P 0)))) = _
    rw [hin]
    obtain ⟨h0, h1⟩ := (P s).2
    rcases le_total (P s : ℝ) (1 / 4) with h | h
    · let u : Icc (0 : ℝ) 1 := ⟨1 - 4 * P s, by linarith, by linarith⟩
      have hu : P s = Fold.downArm u := Subtype.ext (by simp [Fold.downArm, u])
      have hrin : ∀ x : circle.carrier,
          r (W.inCollar (0, (cylinderDiffeomorph circle).symm (u, x))) = x := fun x => by
        rw [← hz, ← hq.inSide, hr]
        rfl
      rw [hu, hq.inSide, hz, hi]
      refine (congrArg (fun c => r (W.inCollar (0, c))) (sideTwist_apply u o)).trans
        ((hrin _).trans ?_)
      show (1 : Circle) * _ = _
      rw [one_mul, mul_one]
      congr 2
      simp [Fold.downArm, u]
    · rw [Surface.AnnulusTwist.profile_of_le (by linarith : (1 : ℝ) - 4 * P s ≤ 1 / 3), mul_zero,
        Circle.exp_zero]
      rcases le_total (P s : ℝ) (3 / 4) with h' | h'
      · let u : Icc (0 : ℝ) 1 := ⟨2 * P s - 1 / 2, by linarith, by linarith⟩
        have hu : P s = Fold.bottomArm u :=
          Subtype.ext (by simp [Fold.bottomArm, u]; ring)
        rw [hu, hq.source, hz, hs, ← hz, ← hq.source, hr]
        rfl
      · let u : Icc (0 : ℝ) 1 := ⟨4 * P s - 3, by linarith, by linarith⟩
        have hu : P s = Fold.upArm u := Subtype.ext (by simp [Fold.upArm, u])
        rw [hu, hq.outSide, hz, ho, ← hz, ← hq.outSide, hr]
        rfl
  -- the lift through the exponential
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (H (0, 0))
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    H (0 : ℝ × ℝ) e₀ he₀
  have hL' : ∀ z, Circle.exp (L z) = H z := fun z => congrFun hL z
  have hLc : Continuous L := L.continuous
  have el : (fun t : ℝ => L (0, t)) = fun _ => L (0, 1) :=
    Circle.eq_of_exp_eq (by fun_prop) continuous_const
      (fun t => by rw [hL', hL', hleft, hleft]) 1 rfl
  have er : (fun t : ℝ => L (1, t)) = fun _ => L (1, 1) :=
    Circle.eq_of_exp_eq (by fun_prop) continuous_const
      (fun t => by rw [hL', hL', hright, hright]) 1 rfl
  have et : (fun s : ℝ => L (s, 1)) = fun _ => L (1, 1) :=
    Circle.eq_of_exp_eq (by fun_prop) continuous_const
      (fun s => by rw [hL', hL', htop, htop]) 1 rfl
  have eb : (fun s : ℝ => L (s, 0)) = fun s =>
      L (1, 0) + 2 * Real.pi * Surface.AnnulusTwist.profile (1 - 4 * P s) := by
    have hPc : Continuous fun s : ℝ => Surface.AnnulusTwist.profile (1 - 4 * P s) :=
      Surface.AnnulusTwist.contDiff_profile.continuous.comp
        (continuous_const.sub (continuous_const.mul
          (continuous_subtype_val.comp continuous_projIcc)))
    refine Circle.eq_of_exp_eq (by fun_prop) (by fun_prop) (fun s => ?_) 1 ?_
    · rw [hL', hbot, Circle.exp_add, hL', hright, one_mul]
    · rw [hP1, Surface.AnnulusTwist.profile_of_le (by norm_num [Fold.right])]
      simp
  have e := congrFun eb 0
  have h₁ := congrFun el 0
  have h₂ := congrFun er 0
  have h₃ := congrFun et 0
  have hp : Surface.AnnulusTwist.profile (1 - 4 * (P 0 : ℝ)) = 1 :=
    Surface.AnnulusTwist.profile_of_ge (by rw [hP0]; norm_num [Fold.left])
  simp only [hp, mul_one] at e h₁ h₂ h₃
  linarith [Real.pi_pos]

/-- For the fold of the cylinder no homeomorphism which matches the four faces goes from a
representative of its class to one of the class with the twisted side. -/
theorem not_homeomorph_twistSide
    {W V U U' : TwoBordism (cylinder circle) (glue (cylinder circle) (cylinder circle).reverse)}
    {q : Icc (0 : ℝ) 1 × (cylinder circle).carrier → W.carrier}
    (hq : Fold.IsFoldMap (S := cylinder circle) (S' := (cylinder circle).reverse) (fun p => p) W q)
    (hV : TwoBordism.Class.mk V = TwoBordism.Class.mk W)
    (hU : TwoBordism.Class.mk U = TwoBordism.Class.mk V)
    (hU' : TwoBordism.Class.mk U' = TwoBordism.Class.mk (twistSide V)) :
    ¬ ∃ ψ : U.carrier ≃ₜ U'.carrier, ∀ z, ψ (Model.faceMap U z) = Model.faceMap U' z := by
  rintro ⟨ψ, hψ⟩
  have hz : halfLineMk 0 = (0 : EuclideanHalfSpace 1) :=
    Manifold.halfLine_ext (Manifold.halfLineCoord_mk_of_nonneg le_rfl)
  obtain ⟨α, αs, αt, αi, αo⟩ := exists_homeomorph_faces hV
  obtain ⟨β, βs, βt, βi, βo⟩ := exists_homeomorph_faces (hV.symm.trans hU.symm)
  obtain ⟨γ, γs, γt, γi, γo⟩ := exists_homeomorph_faces hU'
  have ps : ∀ p, ψ (U.sourceCollar (0, p)) = U'.sourceCollar (0, p) := fun p => by
    simpa [Model.faceMap, hz] using hψ (.inl (.inl p))
  have pt : ∀ p, ψ (U.targetCollar (0, p)) = U'.targetCollar (0, p) := fun p => by
    simpa [Model.faceMap, hz] using hψ (.inl (.inr p))
  have pi : ∀ c, ψ (U.inCollar (0, c)) = U'.inCollar (0, c) := fun c => by
    simpa [Model.faceMap, hz] using hψ (.inr (.inl (cylinderDiffeomorph circle c)))
  have po : ∀ c, ψ (U.outCollar (0, c)) = U'.outCollar (0, c) := fun c => by
    simpa [Model.faceMap, hz] using hψ (.inr (.inr (cylinderDiffeomorph circle c)))
  refine not_homeomorph_turnSide hq ((β.trans ψ).trans (γ.trans α)) (fun p => ?_) (fun p => ?_)
    (fun c => ?_) fun c => ?_
  · show α (γ (ψ (β (W.sourceCollar (0, p))))) = _
    rw [βs, ps, γs]
    exact αs p
  · show α (γ (ψ (β (W.targetCollar (0, p))))) = _
    rw [βt, pt, γt]
    exact αt p
  · show α (γ (ψ (β (W.outCollar (0, c))))) = _
    rw [βo, po, γo]
    exact αo c
  · show α (γ (ψ (β (W.inCollar (0, c))))) = _
    rw [βi, pi, γi]
    exact αi (sideTwist c)

end BordismPresentation.GeneratorsWitnesses
