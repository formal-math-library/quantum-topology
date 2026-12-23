/-
A fusion of two defects over a finite conformal net is a defect.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SeparableTriangle
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusionDefectVacuum.FusedEnds
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusionDefectVacuum.StandardEnds

/-!
# A fusion of defects is a defect

At the standard interval a fusion of two defects is realised faithfully on the fusion of two
vacuum sectors, generated there by the operators of the two factors. Along this realisation the
extensions to the doubles at the two ends move to the algebra of the fusion, so the vacuum sector
axiom holds at the standard interval and hence at every interval.

## Main results

* `FieldTheoryResults.ConformalNets.isDefect_fusion`: the fusion is a defect.
-/

open Set VonNeumannAlgebra ConformalNet ConformalNet.BiInterval TopologicalSpace

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

variable {A B C : Net} {D : BicolouredNet A B} {E : BicolouredNet B C} {F : BicolouredNet A C}

/-- An extension to a double moves back along an isomorphism of algebras. -/
theorem extendsToDouble_of_bijective {M N : VonNeumannAlgCat.{0}} {J K : Interval}
    (ψ : NormalStarAlgHom M.alg N.alg) (hψ : Function.Bijective ψ.toStarAlgHom)
    {j : (A.alg J).Elements → M.Elements} {j' : (A.alg J).Elements → N.Elements}
    (hj : ∀ x, ψ (j x) = j' x) {σ τ : Interval.Emb J K}
    (h : A.ExtendsToDouble N j' σ τ) : A.ExtendsToDouble M j σ τ := by
  obtain ⟨S, Φ, hΦ, hσ, hτ⟩ := h
  exact ⟨S.pullback ψ hψ, Φ, hΦ, fun x => (hσ x).trans (congrArg S.rep (hj x).symm),
    fun x => (hτ x).trans (congrArg (fun y => (S.right y).unop) (hj x).symm)⟩

/-- Equal operators of the first factor give equal maps of a fusion. -/
theorem mapFirst_congr {D' : BicolouredNet A B} {E' : BicolouredNet B C} {H : Sector D D'}
    {K : Sector E E'} (G : Sector.Gluing H K) {a a' : H.space →L[ℂ] H.space} (h : a = a') (ha)
    (ha') : G.product.mapFirst G.product a ha = G.product.mapFirst G.product a' ha' := by
  subst h
  rfl

/-- Equal operators of the second factor give equal maps of a fusion. -/
theorem mapSecond_congr {D' : BicolouredNet A B} {E' : BicolouredNet B C} {H : Sector D D'}
    {K : Sector E E'} (G : Sector.Gluing H K) {b b' : K.space →L[ℂ] K.space} (h : b = b') (hb)
    (hb') : G.product.mapSecond G.product b hb = G.product.mapSecond G.product b' hb' := by
  subst h
  rfl

/-- **A fusion of two defects over a finite conformal net is a defect.** -/
theorem isDefect_fusion (hA : A.IsConformal) (hB : B.IsConformal) (hC : C.IsConformal)
    (hf : B.IsFinite) (φ : BicolouredNet.Fusion D E F) (hD : D.IsDefect) (hE : E.IsDefect)
    [SeparableSpace (D.alg standard).space] [SeparableSpace (E.alg standard).space] :
    F.IsDefect := by
  obtain ⟨H, K, hH, hK, G, π, hinj, hn, h₁, h₂⟩ := φ.realised
  have : SeparableSpace H.space := separableSpace_of_isVacuum hH
  have : SeparableSpace K.space := separableSpace_of_isVacuum hK
  let N : VonNeumannAlgebra G.space := IsNormalMap.range π hn
  let ψ : NormalStarAlgHom (F.alg standard).alg N := IsNormalMap.toRange π hn
  have hψ : Function.Bijective ψ.toStarAlgHom :=
    ⟨fun x y h => hinj (congrArg Subtype.val h), IsNormalMap.toRange_surjective π hn⟩
  have hfst : ∀ x ha, π (φ.left standard x) =
      G.product.mapFirst G.product (H.upper _ isUpper_leftPart x) ha := fun x ha =>
    G.product.ext_tmul fun ξ η =>
      (h₁ x ξ _ η rfl).trans (G.product.mapFirst_tmul G.product _ ha ξ η).symm
  have hsnd : ∀ y hb, π (φ.right standard y) =
      G.product.mapSecond G.product (K.upper _ isUpper_rightPart y) hb := fun y hb =>
    G.product.ext_tmul fun ξ η =>
      (h₂ y ξ η).trans (G.product.mapSecond_tmul G.product _ hb ξ η).symm
  have hN : N.IsGeneratedBy ({T | ∃ x ha, T = G.product.mapFirst G.product
        (H.upper _ isUpper_leftPart x) ha} ∪
      {T | ∃ y hb, T = G.product.mapSecond G.product (K.upper _ isUpper_rightPart y) hb}) := by
    refine ⟨?_, fun Q hQ T hT => ?_⟩
    · rintro _ (⟨x, ha, rfl⟩ | ⟨y, hb, rfl⟩)
      · exact IsNormalMap.mem_range.2 ⟨_, hfst x ha⟩
      · exact IsNormalMap.mem_range.2 ⟨_, hsnd y hb⟩
    · obtain ⟨z, rfl⟩ := IsNormalMap.mem_range.1 hT
      refine IsNormalMap.apply_mem_of_generators ((φ.generate standard).2 (subset_generated _)) π hn
        Q ?_ z
      rintro _ (⟨x, rfl⟩ | ⟨y, rfl⟩)
      · exact ⟨φ.left standard x, rfl, hQ (Or.inl ⟨x, fun b => ContinuousLinearMap.ext fun v =>
          DFunLike.congr_fun (H.firstBimodule.left_right_comm x b) v, hfst _ _⟩)⟩
      · exact ⟨φ.right standard y, rfl, hQ (Or.inr ⟨y, fun b => ContinuousLinearMap.ext fun v =>
          (DFunLike.congr_fun (K.white_upper_comm isWhite_gluingWhite isUpper_rightPart
            (show (-1 / 3 : ℝ) ≤ -(1 / 3) by norm_num) _ y) v).symm, hsnd _ _⟩)⟩
  refine isDefect_of_standardEnds φ hD hE (fun {m} h h' => ?_) fun {m} h h' => ?_
  · have hJ : (standard.toInterval.initial h).IsWhite :=
      ⟨show (-2 : ℝ) < -1 by norm_num, h'⟩
    let j := fun a => ψ.toStarAlgHom (F.white (standard.initialWhite h h') a)
    refine extendsToDouble_of_bijective (M := F.alg standard) (N := ⟨G.space, N⟩) ψ hψ (j' := j)
      (fun _ => rfl) (extendsToDouble_fused_lo hA hB hf hD hE hH G N hN h h' hJ j fun a ha => ?_)
    show π (F.white (standard.initialWhite h h') a) = _
    let g : WhiteEmb (standard.toInterval.initial h) standard.leftPart :=
      WhiteEmb.incl (I := standard.leftPart) (le_refl (-1 : ℝ)) h'
    rw [← φ.left_white (standard.initialWhite h h') g (fun _ => rfl) a]
    have e := H.upper_white hJ isUpper_leftPart (le_refl (-1 : ℝ)) a
    exact (hfst _ fun b => by rw [e]; exact ha b).trans (mapFirst_congr G e _ _)
  · have hJ : (standard.toInterval.final h').IsBlack :=
      ⟨h, show (1 : ℝ) < 2 by norm_num⟩
    let j := fun a => ψ.toStarAlgHom (F.black (standard.finalBlack h h') a)
    refine extendsToDouble_of_bijective (M := F.alg standard) (N := ⟨G.space, N⟩) ψ hψ (j' := j)
      (fun _ => rfl) (extendsToDouble_fused_hi hC hB hf hD hE hK G N hN h h' hJ j fun a hb => ?_)
    show π (F.black (standard.finalBlack h h') a) = _
    let g : BlackEmb (standard.toInterval.final h') standard.rightPart :=
      BlackEmb.incl (I := standard.rightPart) h (le_refl (1 : ℝ))
    rw [← φ.right_black (standard.finalBlack h h') g (fun _ => rfl) a]
    have e := K.upper_black hJ isUpper_rightPart (le_refl (1 : ℝ)) a
    exact (hsnd _ fun b => by rw [e]; exact hb b).trans (mapSecond_congr G e _ _)

end FieldTheoryResults.ConformalNets
