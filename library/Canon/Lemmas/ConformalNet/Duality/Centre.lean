import Canon.ConformalNet.Duality
import Canon.Lemmas.ConformalNet.CentralElement
import Canon.Lemmas.ConformalNet.FusedHalves
import Canon.Lemmas.VonNeumann.CentralDecomposition
import Canon.Lemmas.VonNeumann.DualizableIndex
import Canon.Lemmas.VonNeumann.ScalarCommutant

/-!
# The centre of a net with an adjoint evaluation defect

Let `F` be a defect to the trivial net with a right adjoint. By the first triangle identity a
central element of `F` that the counit sector kills from above, or the unit sector from below, is
zero: it can be pushed through the two horizontal and the two vertical fusions to the right
identity sector, which is a vacuum sector and hence faithful. So the centre of `F` embeds in the
commutant of the right action of the unit, which for a dualizable unit is finite-dimensional.

## Main results

* `ConformalNet.BicolouredNet.Adjunction.counit_left_ne_zero`: nonvanishing on the counit.
* `ConformalNet.BicolouredNet.Adjunction.unit_right_ne_zero`: nonvanishing on the unit.
* `ConformalNet.Net.IsEvaluation.finiteDimensional_centreAlgebra`: the centre of one algebra of
  the net is finite-dimensional.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

open BiInterval (standard isUpper_standard isLower_standard_reverse isUpper_leftPart
  isLower_leftPart isUpper_rightPart isLower_rightPart)

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

/-- An operator with zero conjugate by a unitary is zero. -/
theorem eq_zero_of_conj_eq_zero {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] (U : V ≃ₗᵢ[ℂ] W) {T : W →L[ℂ] W}
    (h : (U.symm.toContinuousLinearEquiv : W →L[ℂ] V) ∘L T ∘L
      (U.toContinuousLinearEquiv : V →L[ℂ] W) = 0) : T = 0 := by
  refine ContinuousLinearMap.ext fun v => U.symm.injective ?_
  rw [← U.apply_symm_apply v]
  exact (congrArg (fun S : V →L[ℂ] V => S (U.symm v)) h).trans (map_zero U.symm).symm

/-- Operators with equal conjugates by a unitary are equal. -/
theorem eq_of_conj_eq {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] (U : V ≃ₗᵢ[ℂ] W) {T T' : W →L[ℂ] W}
    (h : (U.symm.toContinuousLinearEquiv : W →L[ℂ] V) ∘L T ∘L
        (U.toContinuousLinearEquiv : V →L[ℂ] W) =
      (U.symm.toContinuousLinearEquiv : W →L[ℂ] V) ∘L T' ∘L
        (U.toContinuousLinearEquiv : V →L[ℂ] W)) : T = T' := by
  refine ContinuousLinearMap.ext fun v => U.symm.injective ?_
  rw [← U.apply_symm_apply v]
  exact congrArg (fun S : V →L[ℂ] V => S (U.symm v)) h

/-- The inclusion of the centre into the elements. -/
def centreInclusion (M : VonNeumannAlgCat.{0}) :
    (centreAlgebra M.alg).toStarSubalgebra →ₗ[ℂ] M.Elements where
  toFun z := ⟨z.1, ((mem_centreAlgebra M.alg).1 z.2).1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The inclusion of the centre is injective. -/
theorem centreInclusion_injective (M : VonNeumannAlgCat.{0}) :
    Function.Injective (centreInclusion M) := fun _ _ h => Subtype.ext (congrArg Subtype.val h : _)

/-- The elements of the centre commute with all elements. -/
theorem commute_centreInclusion {M : VonNeumannAlgCat.{0}}
    (z : (centreAlgebra M.alg).toStarSubalgebra) (y : M.Elements) :
    Commute (centreInclusion M z) y :=
  Subtype.ext (mem_commutant_iff.1 ((mem_centreAlgebra M.alg).1 z.2).2 _ y.2).symm

namespace Sector

variable {A B : Net}

/-- On a vacuum sector a part of the upper half and its mirror image act alike on elements that
are central in the algebra of the half. -/
theorem IsVacuum.lower_flip_eq_upper {D : BicolouredNet A B} {H : Sector D D} (hH : H.IsVacuum)
    {I : BiInterval} (hI : I.IsUpper) (hI' : I.reverse.IsLower)
    (h₁ : standard.lo ≤ I.lo) (h₂ : I.hi ≤ standard.hi)
    {x : (D.alg I).Elements} (hx : ∀ y, Commute (D.map (BiInterval.Emb.incl h₁ h₂) x) y) :
    H.lower I.reverse hI' (D.map I.flip x) = H.upper I hI x := by
  rw [← H.upper_incl hI isUpper_standard h₁ h₂ x,
    ← H.lower_incl hI' isLower_standard_reverse h₁ h₂ (D.map I.flip x),
    ← D.map_comp, show (BiInterval.Emb.incl (I := I.reverse) (J := standard.reverse)
      h₁ h₂).comp I.flip = standard.flip.comp (BiInterval.Emb.incl h₁ h₂) from rfl,
    D.map_comp]
  exact hH.right_eq_left hx

end Sector

namespace BicolouredNet

variable {T : Net} {F : BicolouredNet T Net.trivial} {G : BicolouredNet Net.trivial T}
  (a : BicolouredNet.Adjunction F G) (hF : F.IsDefect)

include hF in
/-- **The counit does not kill the centre**: a central element of the defect on the white half
continued that kills the counit sector from above is zero. -/
theorem Adjunction.counit_left_ne_zero {x : (F.alg standard.leftPart).Elements}
    (hx : ∀ y, Commute x y)
    (h : a.counit.toBimodule.left (a.fusionFG.left standard x) = 0) : x = 0 := by
  obtain ⟨X, P, Q, Y, a', b, c, d, α, H, U₁, U₂, V, l, r, hassoc, hH, hU₁, hU₂, hV, -, hr, hrV⟩ :=
    a.triangle
  have hincl₁ : standard.lo ≤ standard.leftPart.lo := le_refl _
  have hincl₂ : standard.leftPart.hi ≤ standard.hi := by norm_num [standard, BiInterval.leftPart]
  -- the counit kills the element on the smaller interval
  have h₁ : a.counit.upper standard.leftPart isUpper_leftPart
      (a.fusionFG.left standard.leftPart x) = 0 := by
    have e := a.fusionFG.left_natural (BiInterval.Emb.incl hincl₁ hincl₂)
      (BiInterval.Emb.id standard.leftPart)
      (fun x' => ⟨fun _ => rfl, fun _ e _ => e.symm⟩) x
    exact (a.counit.upper_incl isUpper_leftPart isUpper_standard hincl₁
      hincl₂ _).symm.trans ((congrArg (a.counit.upper _ isUpper_standard)
        (e.symm.trans (congrArg (a.fusionFG.left standard)
          (F.map_id standard.leftPart x)))).trans h)
  -- hence the first horizontal fusion kills it
  obtain ⟨G₂, W₂, h2a, -, -, -⟩ := hU₂.hasFusedHalves
  have h₂ : U₂.upper standard isUpper_standard
      (b.left standard (a.fusionFG.left standard.leftPart x)) = 0 := by
    refine eq_zero_of_conj_eq_zero W₂ (G₂.actsOnFirst_zero ?_)
    rw [← h₁]
    exact h2a (a.fusionFG.left standard.leftPart x)
  -- the centre of the middle algebra
  set n := b.left standard (a.fusionFG.left standard.leftPart x)
  have hassoc₁ : α.hom standard n = c.left standard x := (hassoc standard).1 x
  have hn : ∀ y, Commute n y := fun y => (α.bijective standard).1 <| by
    rw [map_mul, map_mul, show (α.hom standard).toStarAlgHom n = c.left standard x from hassoc₁]
    exact (c.commute_left c.commute_left_right_standard hx _).eq
  -- it acts on the second horizontal fusion as `x` does
  obtain ⟨G₁, W₁, h1a, -, h1c, -⟩ := hU₁.hasFusedHalves
  have hx₁ : ∀ y, Commute (F.map (BiInterval.Emb.incl hincl₁ hincl₂) x) y :=
    hF.commute_map_of_lo (BiInterval.Emb.incl hincl₁ hincl₂) rfl hx
  have h₃ : U₁.upper standard isUpper_standard (a'.left standard x) =
      U₁.lower standard.reverse isLower_standard_reverse
        (α.hom standard.reverse (P.map standard.flip n)) := by
    rw [α.natural, hassoc₁,
      ← c.left_natural standard.flip standard.leftPart.flip (isLeftContinuation_flip standard)]
    refine eq_of_conj_eq W₁ (G₁.actsOnFirst_unique (Sector.upper_comp_mem_boundedVectors G₁ x)
      (h1a x) ?_)
    rw [← hH.lower_flip_eq_upper isUpper_leftPart isLower_leftPart hincl₁
      hincl₂ hx₁]
    exact h1c (F.map standard.leftPart.flip x)
  -- so the vertical fusions kill it
  have h₄ : V.toBimodule.left (a'.left standard x) = 0 :=
    hV.left_eq_zero hn h₃ h₂
  have h₅ : r.toBimodule.left (a'.left standard x) = 0 := hrV.left_eq_zero_of_left h₄
  obtain ⟨Φ, -, H', W, lc, rc, hH', -, -, hWl, -, -⟩ := hr
  have h₆ : H'.upper standard isUpper_standard (F.map lc x) = 0 :=
    ContinuousLinearMap.ext fun v => W.injective <| (hWl x v).trans <|
      (congrArg (fun S : r.space →L[ℂ] r.space => S (W v)) h₅).trans (map_zero W).symm
  exact F.map_injective lc ((hH'.left_injective (h₆.trans (map_zero _).symm)).trans
    (map_zero _).symm)

include hF in
/-- **The unit does not kill the centre**: a central element of the defect on the black half
continued that kills the unit sector from below is zero. -/
theorem Adjunction.unit_right_ne_zero {x : (F.alg standard.rightPart).Elements}
    (hx : ∀ y, Commute x y)
    (h : (a.unit.toBimodule.right (a.fusionGF.right standard x)).unop = 0) : x = 0 := by
  obtain ⟨X, P, Q, Y, a', b, c, d, α, H, U₁, U₂, V, l, r, hassoc, hH, hU₁, hU₂, hV, hl, hr, hrV⟩ :=
    a.triangle
  have hincl₁ : standard.lo ≤ standard.rightPart.lo := by norm_num [standard, BiInterval.rightPart]
  have hincl₂ : standard.rightPart.hi ≤ standard.hi := le_refl _
  -- the unit kills the element on the smaller interval
  have h₁ : a.unit.lower standard.reverse.rightPart isLower_rightPart
      (a.compGF.map standard.rightPart.flip
        (a.fusionGF.right standard.rightPart x)) = 0 := by
    have e := a.fusionGF.right_natural (BiInterval.Emb.incl hincl₁ hincl₂)
      (BiInterval.Emb.id standard.rightPart)
      (fun x' => ⟨fun _ => rfl, fun _ e _ => e.symm⟩) x
    refine (a.unit.lower_incl isLower_rightPart isLower_standard_reverse
        hincl₁ hincl₂ _).symm.trans ((congrArg (a.unit.lower _ isLower_standard_reverse)
          ((a.compGF.map_comp (BiInterval.Emb.incl (I := standard.rightPart.reverse)
              (J := standard.reverse) hincl₁ hincl₂)
            standard.rightPart.flip _).symm.trans
            ((a.compGF.map_comp standard.flip (BiInterval.Emb.incl hincl₁ hincl₂) _).trans
              (congrArg (a.compGF.map standard.flip)
                (e.symm.trans (congrArg (a.fusionGF.right standard)
                  (F.map_id standard.rightPart x))))))).trans h)
  -- hence the first horizontal fusion kills it
  set n := b.right standard x
  have hassoc₃ : α.hom standard n = c.right standard (a.fusionGF.right standard.rightPart x) :=
    (hassoc standard).2.2 x
  obtain ⟨G₁, W₁, -, -, -, h1d⟩ := hU₁.hasFusedHalves
  have h₂ : ((U₁.congrLower α).toBimodule.right n).unop = 0 := by
    show U₁.lower standard.reverse isLower_standard_reverse
      (α.hom standard.reverse (P.map standard.flip n)) = 0
    rw [α.natural, hassoc₃,
      ← c.right_natural standard.flip standard.rightPart.flip (isRightContinuation_flip standard)]
    refine eq_zero_of_conj_eq_zero W₁ (G₁.actsOnSecond_zero ?_)
    rw [← h₁]
    exact h1d (a.compGF.map standard.rightPart.flip (a.fusionGF.right standard.rightPart x))
  -- it acts on the second horizontal fusion as the right part does
  have hn : ∀ y, Commute n y := b.commute_right b.commute_left_right_standard hx
  have hx₁ : ∀ y, Commute (F.map (BiInterval.Emb.incl hincl₁ hincl₂) x) y :=
    hF.commute_map_of_hi (BiInterval.Emb.incl hincl₁ hincl₂) rfl hx
  obtain ⟨G₂, W₂, -, h2b, -, h2d⟩ := hU₂.hasFusedHalves
  have h₃ : (U₂.toBimodule.right (d.right standard x)).unop = U₂.toBimodule.left n := by
    show U₂.lower standard.reverse isLower_standard_reverse
        (Y.map standard.flip (d.right standard x)) =
      U₂.upper standard isUpper_standard n
    rw [← d.right_natural standard.flip standard.rightPart.flip (isRightContinuation_flip standard)]
    refine eq_of_conj_eq W₂ (G₂.actsOnSecond_unique (h2d (F.map standard.rightPart.flip x))
      fun ξ v => (h2b x ξ v).trans (congrArg (fun S : H.space →L[ℂ] H.space =>
        G₂.product.tmul ξ (S v)) ?_))
    exact (hH.lower_flip_eq_upper isUpper_rightPart isLower_rightPart hincl₁
      hincl₂ hx₁).symm
  have h₄ : (V.toBimodule.right (d.right standard x)).unop = 0 := hV.right_eq_zero hn h₂ h₃
  -- the left identity sector
  obtain ⟨Φ, ⟨-, -, ε, hε, -, hΦ⟩, H', W, lc, rc, hH', -, hrc, -, hWr, hWd⟩ := hl
  have hrc1 : (rc.toFun ⟨standard.rightPart.hi, standard.rightPart.toInterval.hi_mem⟩ : ℝ) =
      standard.hi := by
    rw [hrc]
    have h := hΦ (standard.rightPart.hi + 1 / 3) (by
      show (1 : ℝ) / 3 - ε < 1 + 1 / 3
      linarith)
    rw [h]
    show (1 : ℝ) + 1 / 3 - 1 / 3 = 1
    norm_num
  set w := F.map rc x
  have hw : ∀ y, Commute w y := hF.commute_map_of_hi rc hrc1 hx
  have hd : ∀ y, Commute (d.right standard x) y := d.commute_right d.commute_left_right_standard hx
  have h₅ : (l.toBimodule.right w).unop = l.toBimodule.left (d.right standard x) := by
    show l.lower standard.reverse isLower_standard_reverse
      (F.map standard.flip w) =
        l.upper standard isUpper_standard (d.right standard x)
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨v, rfl⟩ := W.surjective v
    exact (hWd _ v).symm.trans ((congrArg (fun S : H'.space →L[ℂ] H'.space => W (S v))
      (hH'.right_eq_left hw)).trans (hWr x v))
  have h₆ : (r.toBimodule.right w).unop = 0 := hrV.right_eq_zero hd h₄ h₅
  -- the right identity sector is faithful
  obtain ⟨Φ', -, H'', W', -, -, hH'', -, -, -, -, hW'⟩ := hr
  have h₇ : H''.lower standard.reverse isLower_standard_reverse
      (F.map standard.flip w) = 0 :=
    ContinuousLinearMap.ext fun v => W'.injective <| (hW' _ v).trans <|
      (congrArg (fun S : r.space →L[ℂ] r.space => S (W' v)) h₆).trans (map_zero W').symm
  exact F.map_injective rc ((hH''.left_injective
    (((hH''.right_eq_left hw).symm.trans h₇).trans (map_zero _).symm)).trans
    (map_zero _).symm)

include hF in
/-- **The centre of a defect to the trivial net with a finite adjunction is finite-dimensional**:
it embeds into the commutant of the right action of the unit. -/
theorem Adjunction.finiteDimensional_centreAlgebra
    [FiniteDimensional ℂ a.unit.toBimodule.rightCommutant.toStarSubalgebra] :
    FiniteDimensional ℂ
      (centreAlgebra (F.alg standard.rightPart).alg).toStarSubalgebra := by
  let ℓ : (centreAlgebra (F.alg standard.rightPart).alg).toStarSubalgebra →ₗ[ℂ]
      (a.unit.space →L[ℂ] a.unit.space) :=
    ((MulOpposite.opLinearEquiv ℂ).symm.toLinearMap ∘ₗ a.unit.toBimodule.right.toAlgHom.toLinearMap)
      ∘ₗ ((a.fusionGF.right standard).toLinear ∘ₗ
        centreInclusion (F.alg standard.rightPart))
  let W := a.unit.toBimodule.rightCommutant.toStarSubalgebra.toSubalgebra.toSubmodule
  have : FiniteDimensional ℂ W :=
    ‹FiniteDimensional ℂ a.unit.toBimodule.rightCommutant.toStarSubalgebra›
  have hℓ : ∀ z, ℓ z ∈ W := fun z => Bimodule.mem_rightCommutant.2 fun y =>
    (((a.fusionGF.commute_right a.fusionGF.commute_left_right_standard
      (commute_centreInclusion z) y).map a.unit.toBimodule.right).unop).eq
  refine FiniteDimensional.of_injective (ℓ.codRestrict W hℓ) fun z z' h => sub_eq_zero.1 ?_
  have h0 : ℓ (z - z') = 0 := by
    rw [map_sub, sub_eq_zero]
    exact congrArg Subtype.val h
  exact centreInclusion_injective _
    ((a.unit_right_ne_zero hF (commute_centreInclusion (z - z')) h0).trans (map_zero _).symm)

end BicolouredNet

namespace Net.IsEvaluation

/-- **An evaluation defect with a finite adjunction bounds the centre of the net.** -/
theorem finiteDimensional_centreAlgebra {A T : Net} {τ : TensorProduct A A.reverse T}
    {r : BicolouredNet T Net.trivial} (he : A.IsEvaluation τ r) (hr : r.IsDefect)
    {r' : BicolouredNet Net.trivial T} (a : BicolouredNet.Adjunction r r')
    [FiniteDimensional ℂ a.unit.toBimodule.rightCommutant.toStarSubalgebra] :
    FiniteDimensional ℂ (centreAlgebra
      (A.alg standard.rightPart.mirrorWhite.oriented).alg).toStarSubalgebra := by
  have := a.finiteDimensional_centreAlgebra hr
  obtain ⟨e, hbij, -⟩ := he
  set R := standard.rightPart
  set N := A.alg R.mirrorWhite.oriented
  let f : (r.alg R).Elements →⋆ₐ[ℂ] N.Elements := (e R).toStarAlgHom
  let g := LinearEquiv.ofBijective f.toAlgHom.toLinearMap (hbij R)
  let ℓ : (centreAlgebra N.alg).toStarSubalgebra →ₗ[ℂ] (r.alg R).Elements :=
    g.symm.toLinearMap ∘ₗ centreInclusion N
  have hℓ : ∀ z, (ℓ z).1 ∈ centreAlgebra (r.alg R).alg := fun z =>
    (mem_centreAlgebra _).2 ⟨(ℓ z).2, mem_commutant_iff.2 fun y hy =>
      congrArg Subtype.val ((hbij R).1 (show f ((⟨y, hy⟩ : (r.alg R).Elements) * ℓ z) =
        f (ℓ z * ⟨y, hy⟩) by
        rw [_root_.map_mul, _root_.map_mul,
          show f (ℓ z) = centreInclusion N z from g.apply_symm_apply _]
        exact (commute_centreInclusion z _).eq.symm))⟩
  let j : (centreAlgebra N.alg).toStarSubalgebra →ₗ[ℂ]
      (centreAlgebra (r.alg R).alg).toStarSubalgebra :=
    { toFun := fun z => ⟨(ℓ z).1, hℓ z⟩
      map_add' := fun z z' => Subtype.ext (congrArg Subtype.val (map_add ℓ z z') : _)
      map_smul' := fun k z => Subtype.ext (congrArg Subtype.val (map_smul ℓ k z) : _) }
  refine FiniteDimensional.of_injective j fun z z' h => centreInclusion_injective N
    (g.symm.injective (Subtype.ext (congrArg Subtype.val h : _)))

end Net.IsEvaluation

/-- The commutant of the right action of a dualizable sector with trivial upper defect is
finite-dimensional. -/
theorem Sector.IsDualizable.finiteDimensional_rightCommutant
    {E : BicolouredNet Net.trivial Net.trivial} {H : Sector (BicolouredNet.identity Net.trivial) E}
    (hH : H.IsDualizable) :
    FiniteDimensional ℂ H.toBimodule.rightCommutant.toStarSubalgebra := by
  obtain ⟨K, S, T, ⟨adj⟩⟩ := hH
  exact adj.triangle.finiteDimensional_rightCommutant exists_eq_smul_one_scalarAlgebra

end ConformalNet
