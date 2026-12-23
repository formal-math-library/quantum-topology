/-
The actions of all intervals of the circle on a vertical fusion of sectors.
-/
import Canon.Lemmas.ConformalNet.Intertwiners
import Canon.Lemmas.FurtherNotions.ConformalNets.TwistedSectors
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VacuumCommutant
import Canon.Lemmas.VonNeumann.ConnesFusion.Equivariant
import Canon.FieldTheoryResults.ConformalNets.Composition

/-!
# The actions of all intervals on a vertical fusion

A vertical fusion of sectors `H` and `K` is a Connes fusion `R` of the two with a unitary `U` to a
sector `L` that respects the actions of the two outer halves of the circle. Over conformal nets
this determines the actions of all intervals, also of those across the equator: the parts of an
interval in the upper half act through `H`, those in the lower half through `K`, and they generate
its algebra. So two fusions of the same sectors are isomorphic as sectors, by the map that fixes the
elementary vectors.

## Main results

* `Supplements.VerticalFusion.white_mul`, `Supplements.VerticalFusion.black_mul`: the values of
  intervals across the equator.
* `Supplements.VerticalFusion.eq_white`, `Supplements.VerticalFusion.eq_black`: the actions of
  white and of black intervals are determined.
* `Supplements.VerticalFusion.exists_iso`: the isomorphism of two vertical fusions.
* `Supplements.VerticalFusion.centralizer_upper`: on a fusion of vacuum sectors the algebras of
  the two halves are commutants of each other.
-/

open VonNeumannAlgebra VonNeumannAlgebra.StandardForm ConformalNet FieldTheoryResults.ConformalNets Set

noncomputable section

namespace Supplements.VerticalFusion

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

open BiInterval (standard isUpper_standard isLower_standard_reverse)

variable {A B : Net} {D E F : BicolouredNet A B} {S : StandardForm (E.alg standard).alg}
  {H : Sector D E} {K : Sector E F} {L : Sector D F}
  {R : RelativeTensorProduct S H.toBimodule K.toBimodule}
  {U : R.toBimodule.space ≃ₗᵢ[ℂ] L.space}

/-- Operators out of a vertical fusion that agree on elementary vectors are equal. -/
theorem ext_tmul (U : R.toBimodule.space ≃ₗᵢ[ℂ] L.space) {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {T T' : L.space →L[ℂ] X}
    (h : ∀ ξ η, T (U (R.tmul ξ η)) = T' (U (R.tmul ξ η))) : T = T' := by
  have e : T ∘L (U.toContinuousLinearEquiv : R.toBimodule.space →L[ℂ] L.space) =
      T' ∘L (U.toContinuousLinearEquiv : R.toBimodule.space →L[ℂ] L.space) := R.ext_tmul h
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨w, rfl⟩ := U.surjective v
  exact DFunLike.congr_fun e w

/-- An element of the algebra of the upper half carries bounded vectors to bounded vectors. -/
theorem exists_left_boundedVector (n : (D.alg standard).Elements)
    (ξ : S.boundedVectors H.toBimodule) :
    ∃ ξ' : S.boundedVectors H.toBimodule, ∀ v, ξ'.1 v = H.toBimodule.left n (ξ.1 v) :=
  ⟨S.boundedVectorsComp (H.toBimodule.left n)
    (VonNeumannAlgebra.ConnesFusion.left_comp_right H.toBimodule n) ξ, fun _ => rfl⟩

section Intervals

variable (hU : IsBimoduleUnitary R.toBimodule L.toBimodule U) {J : Interval}
include hU

/-- The upper half acts on a vertical fusion through the first sector. -/
theorem left_first (n : (D.alg standard).Elements) {ξ ξ' : S.boundedVectors H.toBimodule}
    (hξ : ∀ v, ξ'.1 v = H.toBimodule.left n (ξ.1 v)) (η : K.space) :
    L.toBimodule.left n (U (R.tmul ξ η)) = U (R.tmul ξ' η) :=
  (hU.1 n _).symm.trans (congrArg U (R.left_tmul n ξ ξ' η (ContinuousLinearMap.ext hξ)))

/-- The lower half acts on a vertical fusion through the second sector. -/
theorem lower_second (y : (F.alg standard.reverse).Elements) (ξ : S.boundedVectors H.toBimodule)
    (η : K.space) : L.lower _ isLower_standard_reverse y (U (R.tmul ξ η)) =
      U (R.tmul ξ (K.lower _ isLower_standard_reverse y η)) := by
  obtain ⟨y, rfl⟩ := F.map_flip_surjective standard y
  exact (hU.2 y _).symm.trans (congrArg U (R.tmul_right y ξ η))

/-- A white interval in the upper half acts on a vertical fusion through the first sector. -/
theorem white_first (hJ : J.IsWhite) (h : -1 ≤ J.lo) (x : (A.alg J).Elements)
    {ξ ξ' : S.boundedVectors H.toBimodule} (hξ : ∀ v, ξ'.1 v = H.white J hJ x (ξ.1 v))
    (η : K.space) : L.white J hJ x (U (R.tmul ξ η)) = U (R.tmul ξ' η) := by
  rw [← L.upper_white hJ isUpper_standard h]
  refine left_first hU _ (fun v => (hξ v).trans ?_) η
  rw [← H.upper_white hJ isUpper_standard h]
  rfl

/-- A white interval in the lower half acts on a vertical fusion through the second sector. -/
theorem white_second (hJ : J.IsWhite) (h : J.hi ≤ -1) (x : (A.alg J).Elements)
    (ξ : S.boundedVectors H.toBimodule) (η : K.space) :
    L.white J hJ x (U (R.tmul ξ η)) = U (R.tmul ξ (K.white J hJ x η)) := by
  have hlo : standard.reverse.lo ≤ -2 - J.hi := by
    show (-1 : ℝ) ≤ _
    linarith
  rw [← L.lower_white hJ isLower_standard_reverse hlo,
    ← K.lower_white hJ isLower_standard_reverse hlo]
  exact lower_second hU _ ξ η

/-- A black interval in the upper half acts on a vertical fusion through the first sector. -/
theorem black_first (hJ : J.IsBlack) (h : J.hi ≤ 1) (x : (B.alg J).Elements)
    {ξ ξ' : S.boundedVectors H.toBimodule} (hξ : ∀ v, ξ'.1 v = H.black J hJ x (ξ.1 v))
    (η : K.space) : L.black J hJ x (U (R.tmul ξ η)) = U (R.tmul ξ' η) := by
  rw [← L.upper_black hJ isUpper_standard h]
  refine left_first hU _ (fun v => (hξ v).trans ?_) η
  rw [← H.upper_black hJ isUpper_standard h]
  rfl

/-- A black interval in the lower half acts on a vertical fusion through the second sector. -/
theorem black_second (hJ : J.IsBlack) (h : 1 ≤ J.lo) (x : (B.alg J).Elements)
    (ξ : S.boundedVectors H.toBimodule) (η : K.space) :
    L.black J hJ x (U (R.tmul ξ η)) = U (R.tmul ξ (K.black J hJ x η)) := by
  have hhi : 2 - J.lo ≤ standard.reverse.hi := by
    show _ ≤ (1 : ℝ)
    linarith
  rw [← L.lower_black hJ isLower_standard_reverse hhi,
    ← K.lower_black hJ isLower_standard_reverse hhi]
  exact lower_second hU _ ξ η

/-- **A white interval across the equator acts by the values of its two parts:** `x y` with `x` from
the upper and `y` from the lower one carries `ξ ⊠ η` to `x ξ ⊠ y η`. -/
theorem white_mul (hJ : J.IsWhite) {P Q : Interval} (hP : P.IsWhite) (hQ : Q.IsWhite)
    (hPJ : J.lo ≤ P.lo) (hPJ' : P.hi ≤ J.hi) (hQJ : J.lo ≤ Q.lo) (hQJ' : Q.hi ≤ J.hi)
    (h : P.hi ≤ -1) (h' : -1 ≤ Q.lo) (x : (A.alg Q).Elements) (y : (A.alg P).Elements)
    {ξ ξ' : S.boundedVectors H.toBimodule} (hξ : ∀ v, ξ'.1 v = H.white Q hQ x (ξ.1 v))
    (η : K.space) :
    L.white J hJ (A.map (Interval.Emb.incl hQJ hQJ') x * A.map (Interval.Emb.incl hPJ hPJ') y)
      (U (R.tmul ξ η)) = U (R.tmul ξ' (K.white P hP y η)) := by
  rw [map_mul, L.white_incl hQ hJ, L.white_incl hP hJ]
  exact (congrArg _ (white_second hU hP h y ξ η)).trans (white_first hU hQ h' x hξ _)

/-- **A black interval across the equator acts by the values of its two parts:** `x y` with `x` from
the upper and `y` from the lower one carries `ξ ⊠ η` to `x ξ ⊠ y η`. -/
theorem black_mul (hJ : J.IsBlack) {P Q : Interval} (hP : P.IsBlack) (hQ : Q.IsBlack)
    (hPJ : J.lo ≤ P.lo) (hPJ' : P.hi ≤ J.hi) (hQJ : J.lo ≤ Q.lo) (hQJ' : Q.hi ≤ J.hi)
    (h : P.hi ≤ 1) (h' : 1 ≤ Q.lo) (x : (B.alg P).Elements) (y : (B.alg Q).Elements)
    {ξ ξ' : S.boundedVectors H.toBimodule} (hξ : ∀ v, ξ'.1 v = H.black P hP x (ξ.1 v))
    (η : K.space) :
    L.black J hJ (B.map (Interval.Emb.incl hPJ hPJ') x * B.map (Interval.Emb.incl hQJ hQJ') y)
      (U (R.tmul ξ η)) = U (R.tmul ξ' (K.black Q hQ y η)) := by
  rw [map_mul, L.black_incl hP hJ, L.black_incl hQ hJ]
  exact (congrArg _ (black_second hU hQ h' y ξ η)).trans (black_first hU hP h x hξ _)

/-- **The action of a white interval on a vertical fusion**, also of one across the equator, is the
only normal one under which the subintervals in the upper half act through the first sector and
those in the lower half through the second. -/
theorem eq_white (hA : A.IsConformal) (hJ : J.IsWhite)
    {ρ : (A.alg J).Elements →⋆ₐ[ℂ] (L.space →L[ℂ] L.space)} (hρ : IsNormalMap fun x => ρ x)
    (hfirst : ∀ (Q : Interval) (hQ : Q.IsWhite) (h₁ : J.lo ≤ Q.lo) (h₂ : Q.hi ≤ J.hi), -1 ≤ Q.lo →
      ∀ x (ξ ξ' : S.boundedVectors H.toBimodule) η, (∀ v, ξ'.1 v = H.white Q hQ x (ξ.1 v)) →
        ρ (A.map (Interval.Emb.incl h₁ h₂) x) (U (R.tmul ξ η)) = U (R.tmul ξ' η))
    (hsecond : ∀ (P : Interval) (hP : P.IsWhite) (h₁ : J.lo ≤ P.lo) (h₂ : P.hi ≤ J.hi),
      P.hi ≤ -1 → ∀ x ξ η, ρ (A.map (Interval.Emb.incl h₁ h₂) x) (U (R.tmul ξ η)) =
        U (R.tmul ξ (K.white P hP x η))) : ρ = L.white J hJ := by
  have first : ∀ (Q : Interval) (hQ : Q.IsWhite) (h₁ : J.lo ≤ Q.lo) (h₂ : Q.hi ≤ J.hi),
      -1 ≤ Q.lo → ∀ y, ρ (A.map (Interval.Emb.incl h₁ h₂) y) =
        L.white J hJ (A.map (Interval.Emb.incl h₁ h₂) y) :=
    fun Q hQ h₁ h₂ h y => ext_tmul U fun ξ η => by
      obtain ⟨ξ', hξ⟩ := exists_left_boundedVector
        (D.white (BiInterval.WhiteEmb.incl (J := Q) (I := standard) h hQ.2) y) ξ
      have hξ' : ∀ v, ξ'.1 v = H.white Q hQ y (ξ.1 v) := fun v => (hξ v).trans
        (DFunLike.congr_fun (H.upper_white hQ isUpper_standard h y) (ξ.1 v))
      rw [L.white_incl hQ hJ]
      exact (hfirst Q hQ h₁ h₂ h y ξ ξ' η hξ').trans (white_first hU hQ h y hξ' η).symm
  have second : ∀ (P : Interval) (hP : P.IsWhite) (h₁ : J.lo ≤ P.lo) (h₂ : P.hi ≤ J.hi),
      P.hi ≤ -1 → ∀ y, ρ (A.map (Interval.Emb.incl h₁ h₂) y) =
        L.white J hJ (A.map (Interval.Emb.incl h₁ h₂) y) :=
    fun P hP h₁ h₂ h y => ext_tmul U fun ξ η => by
      rw [L.white_incl hP hJ]
      exact (hsecond P hP h₁ h₂ h y ξ η).trans (white_second hU hP h y ξ η).symm
  refine DFunLike.ext _ _ fun x => ?_
  by_cases hlo : -1 ≤ J.lo
  · exact (congrArg ρ (A.map_id J x)).symm.trans ((first J hJ le_rfl le_rfl hlo x).trans
      (congrArg (L.white J hJ) (A.map_id J x)))
  by_cases hhi : J.hi ≤ -1
  · exact (congrArg ρ (A.map_id J x)).symm.trans ((second J hJ le_rfl le_rfl hhi x).trans
      (congrArg (L.white J hJ) (A.map_id J x)))
  push Not at hlo hhi
  let P : Interval := ⟨J.lo, -1, hlo⟩
  let Q : Interval := ⟨-1, J.hi, hhi⟩
  have hP : P.IsWhite := ⟨hJ.1, show (-1 : ℝ) < 0 by norm_num⟩
  have hQ : Q.IsWhite := ⟨show (-2 : ℝ) < -1 by norm_num, hJ.2⟩
  refine Sector.comp_eq_of_generated hρ (L.white_normal J hJ) (A.map_star _) (A.map_star _)
    (hA.strongAdditivity
      (Interval.Emb.incl (I := P) (J := J) (le_refl J.lo) hhi.le)
      (Interval.Emb.incl (I := Q) (J := J) hlo.le (le_refl J.hi)) ?_)
    (ContinuousLinearMap.id ℂ L.space) (second P hP (le_refl J.lo) hhi.le le_rfl)
    (first Q hQ hlo.le (le_refl J.hi) le_rfl) x
  rw [Interval.Emb.range_incl, Interval.Emb.range_incl]
  exact Icc_union_Icc_eq_Icc hlo.le hhi.le

/-- **The action of a black interval on a vertical fusion**, also of one across the equator, is the
only normal one under which the subintervals in the upper half act through the first sector and
those in the lower half through the second. -/
theorem eq_black (hB : B.IsConformal) (hJ : J.IsBlack)
    {ρ : (B.alg J).Elements →⋆ₐ[ℂ] (L.space →L[ℂ] L.space)} (hρ : IsNormalMap fun x => ρ x)
    (hfirst : ∀ (P : Interval) (hP : P.IsBlack) (h₁ : J.lo ≤ P.lo) (h₂ : P.hi ≤ J.hi), P.hi ≤ 1 →
      ∀ x (ξ ξ' : S.boundedVectors H.toBimodule) η, (∀ v, ξ'.1 v = H.black P hP x (ξ.1 v)) →
        ρ (B.map (Interval.Emb.incl h₁ h₂) x) (U (R.tmul ξ η)) = U (R.tmul ξ' η))
    (hsecond : ∀ (Q : Interval) (hQ : Q.IsBlack) (h₁ : J.lo ≤ Q.lo) (h₂ : Q.hi ≤ J.hi),
      1 ≤ Q.lo → ∀ x ξ η, ρ (B.map (Interval.Emb.incl h₁ h₂) x) (U (R.tmul ξ η)) =
        U (R.tmul ξ (K.black Q hQ x η))) : ρ = L.black J hJ := by
  have first : ∀ (P : Interval) (hP : P.IsBlack) (h₁ : J.lo ≤ P.lo) (h₂ : P.hi ≤ J.hi),
      P.hi ≤ 1 → ∀ y, ρ (B.map (Interval.Emb.incl h₁ h₂) y) =
        L.black J hJ (B.map (Interval.Emb.incl h₁ h₂) y) :=
    fun P hP h₁ h₂ h y => ext_tmul U fun ξ η => by
      obtain ⟨ξ', hξ⟩ := exists_left_boundedVector
        (D.black (BiInterval.BlackEmb.incl (J := P) (I := standard) hP.1 h) y) ξ
      have hξ' : ∀ v, ξ'.1 v = H.black P hP y (ξ.1 v) := fun v => (hξ v).trans
        (DFunLike.congr_fun (H.upper_black hP isUpper_standard h y) (ξ.1 v))
      rw [L.black_incl hP hJ]
      exact (hfirst P hP h₁ h₂ h y ξ ξ' η hξ').trans (black_first hU hP h y hξ' η).symm
  have second : ∀ (Q : Interval) (hQ : Q.IsBlack) (h₁ : J.lo ≤ Q.lo) (h₂ : Q.hi ≤ J.hi),
      1 ≤ Q.lo → ∀ y, ρ (B.map (Interval.Emb.incl h₁ h₂) y) =
        L.black J hJ (B.map (Interval.Emb.incl h₁ h₂) y) :=
    fun Q hQ h₁ h₂ h y => ext_tmul U fun ξ η => by
      rw [L.black_incl hQ hJ]
      exact (hsecond Q hQ h₁ h₂ h y ξ η).trans (black_second hU hQ h y ξ η).symm
  refine DFunLike.ext _ _ fun x => ?_
  by_cases hhi : J.hi ≤ 1
  · exact (congrArg ρ (B.map_id J x)).symm.trans ((first J hJ le_rfl le_rfl hhi x).trans
      (congrArg (L.black J hJ) (B.map_id J x)))
  by_cases hlo : 1 ≤ J.lo
  · exact (congrArg ρ (B.map_id J x)).symm.trans ((second J hJ le_rfl le_rfl hlo x).trans
      (congrArg (L.black J hJ) (B.map_id J x)))
  push Not at hlo hhi
  let P : Interval := ⟨J.lo, 1, hlo⟩
  let Q : Interval := ⟨1, J.hi, hhi⟩
  have hP : P.IsBlack := ⟨hJ.1, show (1 : ℝ) < 2 by norm_num⟩
  have hQ : Q.IsBlack := ⟨show (0 : ℝ) < 1 by norm_num, hJ.2⟩
  refine Sector.comp_eq_of_generated hρ (L.black_normal J hJ) (B.map_star _) (B.map_star _)
    (hB.strongAdditivity
      (Interval.Emb.incl (I := P) (J := J) (le_refl J.lo) hhi.le)
      (Interval.Emb.incl (I := Q) (J := J) hlo.le (le_refl J.hi)) ?_)
    (ContinuousLinearMap.id ℂ L.space) (first P hP (le_refl J.lo) hhi.le le_rfl)
    (second Q hQ hlo.le (le_refl J.hi) le_rfl) x
  rw [Interval.Emb.range_incl, Interval.Emb.range_incl]
  exact Icc_union_Icc_eq_Icc hlo.le hhi.le

/-- **Two vertical fusions of the same sectors are isomorphic as sectors**: between defects of
conformal nets exactly one operator carries the elementary vectors of one to those of the other, and
it is a unitary that commutes with the actions of all intervals of the circle. -/
theorem exists_iso (hA : A.IsConformal) (hB : B.IsConformal) (hD : D.IsDefect) (hF : F.IsDefect)
    {L' : Sector D F} {R' : RelativeTensorProduct S H.toBimodule K.toBimodule}
    {U' : R'.toBimodule.space ≃ₗᵢ[ℂ] L'.space}
    (hU' : IsBimoduleUnitary R'.toBimodule L'.toBimodule U') :
    ∃ (W : L.space ≃ₗᵢ[ℂ] L'.space) (f : Sector.Hom L L') (g : Sector.Hom L' L),
      (∀ v, f.toCLM v = W v) ∧ (∀ v, g.toCLM v = W.symm v) ∧
        ∀ T : L.space →L[ℂ] L'.space,
          (∀ ξ η, T (U (R.tmul ξ η)) = U' (R'.tmul ξ η)) ↔ T = f.toCLM := by
  obtain ⟨e, he⟩ := R.exists_unitary_of_equivariant R'
    (LinearIsometryEquiv.refl ℂ _) (fun _ => rfl) (LinearIsometryEquiv.refl ℂ _) fun _ _ => rfl
  let W : L.space ≃ₗᵢ[ℂ] L'.space := (U.symm.trans e).trans U'
  have hW : ∀ ξ η, W (U (R.tmul ξ η)) = U' (R'.tmul ξ η) := fun ξ η =>
    (congrArg (fun v => U' (e v)) (U.symm_apply_apply _)).trans (congrArg U' (he ξ η))
  have hl : ∀ n v, W (L.toBimodule.left n v) = L'.toBimodule.left n (W v) := fun n =>
    DFunLike.congr_fun (ext_tmul U (T := (W : L.space →L[ℂ] L'.space) ∘L L.toBimodule.left n)
      (T' := L'.toBimodule.left n ∘L (W : L.space →L[ℂ] L'.space)) fun ξ η => by
        obtain ⟨ξ', hξ⟩ := exists_left_boundedVector n ξ
        exact (congrArg W (left_first hU n hξ η)).trans ((hW ξ' η).trans
          ((left_first hU' n hξ η).symm.trans (congrArg _ (hW ξ η).symm))))
  have hr : ∀ y v, W ((L.toBimodule.right y).unop v) = (L'.toBimodule.right y).unop (W v) :=
    fun y => DFunLike.congr_fun (ext_tmul U
      (T := (W : L.space →L[ℂ] L'.space) ∘L (L.toBimodule.right y).unop)
      (T' := (L'.toBimodule.right y).unop ∘L (W : L.space →L[ℂ] L'.space)) fun ξ η =>
        (congrArg W (lower_second hU _ ξ η)).trans ((hW ξ _).trans
          ((lower_second hU' _ ξ η).symm.trans (congrArg _ (hW ξ η).symm))))
  obtain ⟨f, hf⟩ := Sector.exists_hom hA hB hD hF (Bimodule.isoOfUnitary W hl hr).hom
  obtain ⟨g, hg⟩ := Sector.exists_hom hA hB hD hF (Bimodule.isoOfUnitary W hl hr).inv
  have hf' : ∀ v, f.toCLM v = W v := DFunLike.congr_fun hf
  exact ⟨W, f, g, hf', DFunLike.congr_fun hg, fun T => ⟨fun h => ext_tmul U fun ξ η =>
    (h ξ η).trans ((hW ξ η).symm.trans (hf' _).symm), fun h ξ η => h ▸ (hf' _).trans (hW ξ η)⟩⟩

end Intervals

/-- **On a vertical fusion of vacuum sectors the algebras of the two halves of the circle are the
commutants of each other**, since it is a vacuum sector. -/
theorem centralizer_upper {S : StandardForm (D.alg standard).alg} {V V' L : Sector D D}
    {R : RelativeTensorProduct S V.toBimodule V'.toBimodule}
    {U : R.toBimodule.space ≃ₗᵢ[ℂ] L.space}
    (hU : IsBimoduleUnitary R.toBimodule L.toBimodule U) (hV : V.IsVacuum) (hV' : V'.IsVacuum) :
    L.IsVacuum ∧ Set.centralizer (Set.range (L.upper standard isUpper_standard)) =
      Set.range (L.lower standard.reverse isLower_standard_reverse) ∧
      Set.centralizer (Set.range (L.lower standard.reverse isLower_standard_reverse)) =
        Set.range (L.upper standard isUpper_standard) := by
  have h := FurtherNotions.ConformalNets.isVacuum_of_isVerticalFusion ⟨S, R, U, hU⟩ hV hV'
  exact ⟨h, h.centralizer_upper, h.centralizer_lower⟩

end Supplements.VerticalFusion
