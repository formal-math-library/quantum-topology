/-
Which nets have duals by defects that are isotonic for all embeddings.
-/
import Canon.Lemmas.ConformalNet.Dual.Adjunctions
import Canon.Lemmas.ConformalNet.Dual.Zigzag
import Canon.Lemmas.ConformalNet.Duality.Factors
import Canon.Lemmas.ConformalNet.Reverse
import Canon.Lemmas.FurtherNotions.ConformalNets.DualityWitnesses
import Canon.Lemmas.FurtherNotions.ConformalNets.WhiteKernel
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Isotony.Basic
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Isotony.OrthogonalFamilies
import Canon.Lemmas.FieldTheoryResults.ConformalNets.TensorFinite.Irreducible

/-!
# Duals by fully isotonic defects

Every finite conformal net has a dual. If the maps of white and of black intervals had to be
injective too, this would hold for the irreducible ones alone. Two orthogonal central projections of
the net give a central projection of the threefold tensor product in a zigzag, which vanishes on the
composite. The maps of the threefold product in a fusion of fully isotonic defects are injective, so
one of the two is zero.

## Main results

* `ConformalNet.Net.SatisfiesZigzag.isIrreducible`: a finite net with a dual by fully isotonic
  defects is irreducible.
* `ConformalNet.Net.IsIrreducible.exists_isFullyIsotonic_duality`: an irreducible one is fully
  dualisable by fully isotonic defects.
-/

open VonNeumannAlgebra

noncomputable section

namespace VonNeumannAlgebra

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {M : VonNeumannAlgebra H}
  {N : VonNeumannAlgebra K}

/-- A tensor product `x ⊗ y` vanishes only with one of its factors. -/
theorem eq_zero_or_eq_zero_of_leftFactor_mul_rightFactor {x : M.toStarSubalgebra}
    {y : N.toStarSubalgebra} (h : leftFactor N x * rightFactor M y = 0) : x = 0 ∨ y = 0 := by
  by_contra! h'
  obtain ⟨u, hu⟩ : ∃ u, x.1 u ≠ 0 := by
    by_contra! hx
    exact h'.1 (Subtype.ext (ContinuousLinearMap.ext hx))
  obtain ⟨v, hv⟩ : ∃ v, y.1 v ≠ 0 := by
    by_contra! hy
    exact h'.2 (Subtype.ext (ContinuousLinearMap.ext hy))
  have h₀ : tensorVector (x.1 u) (y.1 v) = 0 := by
    have := congrArg (fun z : (spatialTensor M N).toStarSubalgebra =>
      z.1 (tensorVector u v)) h
    simpa [leftFactor, rightFactor] using this
  have h₁ := congrArg norm h₀
  rw [HilbertTensor.norm_tensorVector, norm_zero] at h₁
  exact (mul_eq_zero.1 h₁).elim (fun h => hu (norm_eq_zero.1 h)) fun h => hv (norm_eq_zero.1 h)

end VonNeumannAlgebra

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

open BiInterval

namespace Net

variable {A B T T' P : Net}

/-- The central elements of the second factor of a tensor product are central. -/
theorem TensorProduct.commute_second (τ : TensorProduct A B T) {K : Interval}
    {b : (B.alg K).Elements} (hb : ∀ y, Commute b y) (z : (T.alg K).Elements) :
    Commute (τ.second K b) z := by
  have h : rightAmp b.1 ∈ (spatialTensor (A.alg K).alg (B.alg K).alg).commutant := by
    rw [HilbertTensor.rightAmp_eq_map]
    exact map_mem_commutant_spatialTensor (one_mem _)
      (mem_commutant_iff.2 fun y hy => congrArg Subtype.val (hb ⟨y, hy⟩).eq.symm)
  refine (τ.bijective K).1 ((_root_.map_mul _ _ _).trans
    (Eq.trans ?_ (_root_.map_mul (τ.iso K).toStarAlgHom _ _).symm))
  show τ.iso K (τ.second K b) * τ.iso K z = τ.iso K z * τ.iso K (τ.second K b)
  rw [τ.iso_second]
  exact Subtype.ext (mem_commutant_iff.1 h _ (τ.iso K z).2).symm

variable {τ : TensorProduct A B T} {τ' : TensorProduct B A T'} {r : BicolouredNet T trivial}
  {s : BicolouredNet trivial T'}

/-- **Of two orthogonal central families of a net one is zero** if a zigzag of fully isotonic
defects, over a conformal threefold tensor product, is equivalent to the identity. -/
theorem proj_eq_zero_or_proj_eq_zero {ρ : TensorProduct A trivial A} {κ : TensorProduct trivial A A}
    {π : TensorProduct T A P} {π' : TensorProduct A T' P} {X : BicolouredNet A P}
    {Y : BicolouredNet P A} {F : BicolouredNet A A} {H : Sector F (BicolouredNet.identity A)}
    (tX : BicolouredNet.TensorProduct ρ π' (BicolouredNet.identity A) s X)
    (tY : BicolouredNet.TensorProduct π κ r (BicolouredNet.identity A) Y)
    (φ : BicolouredNet.Fusion X Y F) (hH : H.IsInvertible) (hρ : ∀ I x, ρ.iso I x = leftFactor _ x)
    (hκ : ∀ I x, κ.iso I x = rightFactor _ x) (hass : τ.IsAssociated τ' π π')
    (hP : P.SatisfiesAxioms) (hr : r.IsFullyIsotonic) (hs : s.IsFullyIsotonic)
    (p q : CentralFamily A) (hpq : ∀ I, p.proj I * q.proj I = 0) :
    (∀ I, p.proj I = 0) ∨ ∀ I, q.proj I = 0 := by
  -- the second projection on the last factor
  let c : ∀ I, (P.alg I).Elements := fun I => π.second I (q.proj I)
  have hc : ∀ I z, Commute (c I) z := fun I => π.commute_second (q.commute I)
  have hcm : ∀ {I J : Interval} (f : Interval.Emb I J), P.map f (c I) = c J := fun f =>
    (π.map_second f _).trans (congrArg _ (q.map_proj f))
  let J : Interval := ⟨-1, -1 / 2, by norm_num⟩
  let J' : Interval := ⟨-3 / 2, -1, by norm_num⟩
  let L : Interval := ⟨1 / 6, 1 / 3, by norm_num⟩
  let M : Interval := ⟨-(1 / 3), -(1 / 6), by norm_num⟩
  let N : Interval := ⟨1 / 2, 1, by norm_num⟩
  let N' : Interval := ⟨1, 3 / 2, by norm_num⟩
  have hJ : J.IsWhite := ⟨by norm_num [J], by norm_num [J]⟩
  have hJ' : J'.IsWhite := ⟨by norm_num [J'], by norm_num [J']⟩
  have hN : N.IsBlack := ⟨by norm_num [N], by norm_num [N]⟩
  have hN' : N'.IsBlack := ⟨by norm_num [N'], by norm_num [N']⟩
  have hL : 0 < L.lo := by norm_num [L]
  have hM : M.hi < 0 := by norm_num [M]
  let gJ : WhiteEmb J standard := WhiteEmb.incl le_rfl hJ.2
  let gJ' : WhiteEmb J standard.leftPart := WhiteEmb.incl le_rfl hJ.2
  let gL : BlackEmb L standard.leftPart := BlackEmb.incl hL le_rfl
  let gM : WhiteEmb M standard.rightPart := WhiteEmb.incl le_rfl hM
  let gN : BlackEmb N standard := BlackEmb.incl hN.1 le_rfl
  let gN' : BlackEmb N standard.rightPart := BlackEmb.incl hN.1 le_rfl
  have h₁ : X.white gJ' (p.proj J) = X.black gL (π'.first L (p.proj L)) :=
    (tX.bijective _).1 ((tX.white_left gJ' _ _ (hρ J _)).trans
      ((congrArg (leftFactor _) ((p.map_proj _).trans (p.map_proj _).symm)).trans
        (tX.black_left gL _ _ (π'.iso_first L (p.proj L))).symm))
  have h₂ : Y.white gM (c M) = Y.black gN' (q.proj N) :=
    (tY.bijective _).1 ((tY.white_right gM _ _ (π.iso_second M (q.proj M))).trans
      ((congrArg (rightFactor _) ((q.map_proj _).trans (q.map_proj _).symm)).trans
        (tY.black_right gN' _ _ (hκ N _)).symm))
  have h₃ : F.white gJ (p.proj J) = φ.left standard (X.black gL (π'.first L (p.proj L))) :=
    (φ.left_white gJ gJ' (fun _ => rfl) _).symm.trans (congrArg (φ.left standard) h₁)
  have h₄ : F.black gN (q.proj N) = φ.right standard (Y.white gM (c M)) :=
    (φ.right_black gN gN' (fun _ => rfl) _).symm.trans (congrArg (φ.right standard) h₂.symm)
  have h₅ : φ.left standard (X.black gL (c L)) = φ.right standard (Y.white gM (c M)) :=
    φ.left_black_eq_right_white hc hcm (I := L) (J := M) hL le_rfl le_rfl hM
  -- the lower half acts by the identity defect
  let K : Interval := standard.reverse.oriented
  have hp : H.white J hJ (p.proj J) = H.lower _ isLower_standard_reverse (p.proj K) :=
    (H.white_eq_white p.map_proj hJ hJ').trans ((H.lower_white hJ' isLower_standard_reverse
      (show (-1 : ℝ) ≤ -2 - -1 by norm_num) _).symm.trans (congrArg _ (p.map_proj _)))
  have hq : H.black N hN (q.proj N) = H.lower _ isLower_standard_reverse (q.proj K) :=
    (H.black_eq_black q.map_proj hN hN').trans ((H.lower_black hN' isLower_standard_reverse
      (show (2 : ℝ) - 1 ≤ 1 by norm_num) _).symm.trans (congrArg _ (q.map_proj _)))
  have h₆ : F.white gJ (p.proj J) * F.black gN (q.proj N) = 0 := by
    refine hH.injective_halves.1 (((_root_.map_mul (H.upper _ isUpper_standard) _ _).trans
      ((congrArg₂ (· * ·) ((H.upper_white hJ isUpper_standard le_rfl _).trans hp)
        ((H.upper_black hN isUpper_standard le_rfl _).trans hq)).trans ?_)).trans
          (_root_.map_zero _).symm)
    exact (_root_.map_mul _ _ _).symm.trans ((congrArg _ (hpq K)).trans (_root_.map_zero _))
  have h₇ : X.black gL (π'.first L (p.proj L)) * X.black gL (c L) = 0 :=
    φ.left_injective hP (fun g => tY.white_injective (hr.white g) (A.map_injective _)) standard
      ((_root_.map_mul (φ.left standard).toStarAlgHom _ _).trans
      ((congrArg₂ (· * ·) h₃.symm (h₅.trans h₄.symm)).trans (h₆.trans
        (_root_.map_zero (φ.left standard).toStarAlgHom).symm)))
  have hb : π'.iso L (c L) = rightFactor _ (τ'.second L (q.proj L)) :=
    (hass L).2.2 _ _ _ (π.iso_second L _) (τ'.iso_second L _)
  have h₈ := eq_zero_or_eq_zero_of_leftFactor_mul_rightFactor
    ((congrArg₂ (· * ·) (tX.black_left gL _ _ (π'.iso_first L (p.proj L))).symm
      (tX.black_right gL _ _ hb).symm).trans
        ((_root_.map_mul (tX.iso _).toStarAlgHom _ _).symm.trans
          ((congrArg _ h₇).trans (_root_.map_zero (tX.iso _).toStarAlgHom))))
  refine h₈.imp (fun h I => ?_) fun h I => ?_
  · rw [← p.map_proj (Interval.affine standard.leftPart.oriented I),
      ← p.map_proj (standard.leftPart.toOriented.comp gL.toEmb)]
    exact (congrArg _ h).trans (_root_.map_zero _)
  · have hc₀ : c L = 0 := (π'.bijective L).1 (hb.trans ((congrArg (rightFactor _)
      (hs.black gL (h.trans (_root_.map_zero _).symm))).trans
        ((_root_.map_zero (rightFactorHom _ _).toStarAlgHom).trans
          (_root_.map_zero (π'.iso L).toStarAlgHom).symm)))
    have hF : F.black gN (q.proj N) = 0 := h₄.trans (h₅.symm.trans
      ((congrArg (fun z => φ.left standard (X.black gL z)) hc₀).trans
        ((congrArg (φ.left standard) (_root_.map_zero _)).trans
          (_root_.map_zero (φ.left standard).toStarAlgHom))))
    have hq₀ : q.proj K = 0 := hH.injective_halves.2 (hq.symm.trans
      ((H.upper_black hN isUpper_standard le_rfl _).symm.trans
        ((congrArg _ hF).trans ((_root_.map_zero _).trans (_root_.map_zero _).symm))))
    rw [← q.map_proj (Interval.affine K I), hq₀, _root_.map_zero]

/-- **A finite net with a dual by fully isotonic defects is irreducible.** -/
theorem SatisfiesZigzag.isIrreducible (h : SatisfiesZigzag τ τ' r s) (hA : A.IsConformal)
    (hf : A.IsFinite) (hT : T.IsConformal) (hr : r.IsFullyIsotonic) (hs : s.IsFullyIsotonic) :
    A.IsIrreducible := by
  obtain ⟨P, ρ, κ, π, π', X, Y, tX, tY, F, φ, H, hρ, hκ, hass, -, hH⟩ := h
  obtain ⟨P₀, hP₀, ⟨π₀⟩⟩ := FurtherNotions.DualityWitnesses.exists_conformal_tensorProduct hT hA
  obtain ⟨θ, hθ, hθe⟩ := FurtherNotions.DualityWitnesses.exists_netHom π π₀
  have key := proj_eq_zero_or_proj_eq_zero (tX.blackAlong θ (σ' := π'.along θ hθ) fun _ _ => rfl)
    (tY.whiteAlong θ (τ' := π₀) fun K z => (hθe K z).symm) (φ.middleAlong θ (hθ _)) hH hρ hκ
    (FurtherNotions.DualityWitnesses.isAssociated_along hass θ hθ hθe) hP₀.toSatisfiesAxioms hr hs
  exact hf.isIrreducible_of_orthogonal key

/-- An algebra with a homomorphism to the algebra of a nonzero space acts on a nonzero space. -/
theorem nontrivial_of_hom {M N : VonNeumannAlgCat.{0}} [Nontrivial N.space]
    (e : NormalStarAlgHom M.alg N.alg) : Nontrivial M.space := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  have h₁ : (1 : M.Elements) = 0 :=
    Subtype.ext (ContinuousLinearMap.ext fun v => Subsingleton.elim _ _)
  have h₂ := congrArg e.toStarAlgHom h₁
  rw [_root_.map_one, _root_.map_zero] at h₂
  exact one_ne_zero (α := N.space →L[ℂ] N.space) (congrArg Subtype.val h₂)

/-- **An irreducible finite conformal net is fully dualisable by fully isotonic defects**: the
evaluation and the coevaluation of the duality with the opposite net are adjoint to one another on
both sides, with dualisable units and counits. -/
theorem IsIrreducible.exists_isFullyIsotonic_duality (h : A.IsIrreducible) (hA : A.IsConformal)
    (hf : A.IsFinite) (hn : ∀ I, Nontrivial (A.alg I).space) :
    ∃ (T : Net) (τ : TensorProduct A A.reverse T) (r : BicolouredNet T trivial)
      (s : BicolouredNet trivial T) (a : BicolouredNet.Adjunction r s)
      (b : BicolouredNet.Adjunction s r), T.IsConformal ∧ IsDuality τ τ.swap r s ∧
        (r.IsFullyIsotonic ∧ s.IsFullyIsotonic) ∧ (a.unit.IsDualizable ∧ a.counit.IsDualizable) ∧
          b.unit.IsDualizable ∧ b.counit.IsDualizable := by
  obtain ⟨T, τ, r, s, a, b, hT, hr, hs, -, -, h₁, h₂⟩ := hA.exists_adjunctions hf
  have hirr := FieldTheoryResults.ConformalNets.isIrreducible_of_tensorProduct τ h h.reverse
  have htriv := FieldTheoryResults.ConformalNets.SmallExamples.trivial_summand.2.1
  refine ⟨T, τ, r, s, a, b, hT, hA.isDuality hr hs, ⟨?_, ?_⟩, h₁, h₂⟩
  · obtain ⟨e, -⟩ := hr
    have (I : BiInterval) : Nontrivial (r.alg I).space :=
      have : Nontrivial ((BicolouredNet.identity A).alg I.mirrorWhite).space := hn _
      nontrivial_of_hom (e I)
    exact ⟨FurtherNotions.ConformalNets.injective_white r hirr,
      FurtherNotions.ConformalNets.injective_black r htriv⟩
  · obtain ⟨e, -⟩ := hs
    have (I : BiInterval) : Nontrivial (s.alg I).space :=
      have : Nontrivial ((BicolouredNet.identity A).alg I.mirrorBlack).space := hn _
      nontrivial_of_hom (e I)
    exact ⟨FurtherNotions.ConformalNets.injective_white s htriv,
      FurtherNotions.ConformalNets.injective_black s hirr⟩

end Net

end ConformalNet
