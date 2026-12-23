/-
Tests for sectors between defects.
-/
import Canon.ConformalNet.Sector
import Canon.ConformalNet.Defect.Sanity
import Canon.Models.ConformalNet.ConstantDefect
import Canon.Lemmas.ConformalNet.ExchangeNet
import Canon.Lemmas.ConformalNet.VerticalUnique
import Canon.Lemmas.VonNeumann.ConnesFusion.Invertible
import Canon.Models.FurtherNotions.ConformalNets.ConstantSector
import Canon.Models.FurtherNotions.ConformalNets.PairSector
import Canon.ConformalNet.Sector.Congr

/-!
# Tests for sectors

* A Hilbert space is a sector of the identity defect of the trivial net, `ℂ²` is one of the
  constant defect `ℂ²`, and the plane is one of the oriented diagonal defect, where the nets do not
  act by scalars.
* In every sector the two halves commute, a white interval acts as inside either half, and the
  upper half acts from the left and the lower half from the right.
* Multiples of the identity and diagonal operators are intertwiners of `ℂ²`; every intertwiner of
  it commutes with the diagonal operators, so the exchange of coordinates is none.
* The line and `ℂ²` are vacuum sectors; a plane over scalars and `ℂ²` with exchanged coordinates
  below are not.
* Over scalars vertical fusion is the tensor product; vacuum sectors fuse to vacuum sectors.
* A white or black interval acts the same seen from either defect point; intervals beside `-1` lie
  in one half; intertwiners are maps of bimodules.
* The endomorphisms of a vacuum sector are the central elements of the upper half.
* On a vacuum sector with commutative halves the halves act alike, and a vertical fusion of
  sectors with halves that act alike is one more.
* White and black intervals commute, as do intervals around the two defect points that are not
  centred at them; the halves of a vacuum sector are commutants of each other.
* Between defects of conformal nets vacuum sectors and vertical fusions are unique up to an
  isomorphism of sectors, and a vacuum sector is a left unit of vertical fusion.
* Intervals that are disjoint arcs of the circle commute in every sector, and in the vacuum sector
  of the net of one-sided points no others do.
* The sectors between the constant defects of two commutative algebras are their bimodules.
* The two halves of a sector of the identity defect of the exchange net act by exchanged operators,
  as a white interval links them; so it has no vacuum sector.
-/

noncomputable section

namespace ConformalNet.SectorTests

open VonNeumannAlgebra VonNeumannAlgebra.ScalarBimodule Constant
open scoped InnerProductSpace

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

variable {A B : Net} {D E : BicolouredNet A B}

/-- The lower half, read from the right. -/
theorem toBimodule_right (H : Sector D E) (y : (E.alg BiInterval.standard).Elements) :
    (H.toBimodule.right y).unop =
      H.lower _ BiInterval.isLower_standard_reverse (E.map BiInterval.standard.flip y) := rfl

/-- The upper half, read from the left. -/
theorem toBimodule_left (H : Sector D E) (x : (D.alg BiInterval.standard).Elements) :
    H.toBimodule.left x = H.upper _ BiInterval.isUpper_standard x := rfl

/-- The two halves commute. -/
theorem halves_commute (H : Sector D E) (x : (D.alg BiInterval.standard).Elements)
    (y : (E.alg BiInterval.standard.reverse).Elements) :
    Commute (H.upper _ BiInterval.isUpper_standard x)
      (H.lower _ BiInterval.isLower_standard_reverse y) :=
  H.upper_lower_comm _ _ (by norm_num [BiInterval.standard, BiInterval.reverse])
    (by norm_num [BiInterval.standard, BiInterval.reverse]) x y

/-- The white interval `[-3/4, -1/2]`. -/
theorem isWhite_piece : (⟨-3 / 4, -1 / 2, by norm_num⟩ : Interval).IsWhite := by
  constructor <;> norm_num

/-- A white interval inside the upper half acts as it does inside the upper half. -/
theorem upper_white_piece (H : Sector D E)
    (x : (A.alg ⟨-3 / 4, -1 / 2, by norm_num⟩).Elements) :
    H.upper _ BiInterval.isUpper_standard (D.white (BiInterval.WhiteEmb.incl
        (J := ⟨-3 / 4, -1 / 2, by norm_num⟩) (I := BiInterval.standard)
        (by norm_num [BiInterval.standard]) (by norm_num)) x) =
      H.white _ isWhite_piece x :=
  H.upper_white isWhite_piece BiInterval.isUpper_standard (by norm_num [BiInterval.standard]) x

/-- The plane as a sector of the oriented diagonal defect from the exchange net. -/
def planeSector : Sector DefectTests.oriented DefectTests.oriented where
  space := Plane.Space
  white _ _ := Exchange.alg.alg.toStarSubalgebra.subtype
  black _ _ := act Plane.Space
  upper _ _ := Exchange.alg.alg.toStarSubalgebra.subtype
  lower _ _ := Exchange.alg.alg.toStarSubalgebra.subtype
  white_normal _ _ := (NormalStarAlgHom.id Exchange.alg.alg).isNormal
  black_normal _ _ := isNormalMap_act _
  upper_normal _ _ := (NormalStarAlgHom.id Exchange.alg.alg).isNormal
  lower_normal _ _ := (NormalStarAlgHom.id Exchange.alg.alg).isNormal
  white_incl _ _ h₁ h₂ x := by
    refine congrArg Subtype.val ?_
    show Plane.diagPower (Exchange.bit _) x = x
    refine (congrArg (fun b => Plane.diagPower b x) (Exchange.bit_of ?_)).trans rfl
    exact (fun _ _ h => h)
  black_incl _ _ _ _ _ := rfl
  upper_incl hI hK _ _ x := by
    refine congrArg Subtype.val ?_
    show Plane.diagPower (Exchange.bit _) x = x
    refine (congrArg (fun b => Plane.diagPower b x) (Exchange.bit_of ?_)).trans rfl
    exact (hI.1.trans hK.1.symm)
  lower_incl hI hK _ _ x := by
    refine congrArg Subtype.val ?_
    show Plane.diagPower (Exchange.bit _) x = x
    refine (congrArg (fun b => Plane.diagPower b x) (Exchange.bit_of ?_)).trans rfl
    exact (hI.1.trans hK.1.symm)
  upper_white _ hI _ x := by
    refine congrArg Subtype.val ?_
    show Plane.diagPower (Exchange.bit _) x = x
    refine (congrArg (fun b => Plane.diagPower b x) (Exchange.bit_of ?_)).trans rfl
    exact (iff_of_true (fun _ _ h => h) hI.1)
  upper_black _ _ _ x := rfl
  lower_white {J I} hJ hI h x := by
    refine congrArg Subtype.val ?_
    show Plane.diagPower (Exchange.bit _) x = x
    refine (congrArg (fun b => Plane.diagPower b x) (Exchange.bit_of ?_)).trans rfl
    exact iff_of_false (Interval.Emb.not_isPreserving_reflect (-2 : ℝ) h
      (by linarith [hJ.1, I.hi_pos])) (by rw [hI.1]; decide)
  lower_black _ _ _ x := rfl
  white_white_comm _ _ _ x y := congrArg Subtype.val (Plane.diag_mul_comm x y)
  black_black_comm _ _ _ x _ := act_mul_comm x _
  white_black_comm _ _ _ y := (act_mul_comm y _).symm
  white_upper_comm _ _ _ x y := congrArg Subtype.val (Plane.diag_mul_comm x y)
  black_upper_comm _ _ _ x _ := act_mul_comm x _
  white_lower_comm _ _ _ x y := congrArg Subtype.val (Plane.diag_mul_comm x y)
  black_lower_comm _ _ _ x _ := act_mul_comm x _
  upper_lower_comm _ _ _ _ x y := congrArg Subtype.val (Plane.diag_mul_comm x y)

/-- In the plane sector a white interval acts by non-scalars. -/
theorem planeSector_white_ne :
    ∀ c : ℂ, planeSector.white _ isWhite_piece Exchange.firstElement ≠ c • 1 := fun c h => by
  refine Exchange.diagPower_firstElement_ne ?_
  rw [show Exchange.firstElement = c • (1 : Exchange.alg.Elements) from Subtype.ext h]
  exact (map_smul (Plane.diagPower true) c _).trans
    (congrArg (c • ·) (Plane.diagPower_one true))

/-- The identity is an intertwiner, and so are its multiples. -/
def smulHom (H : Sector D E) (c : ℂ) : Sector.Hom H H where
  toCLM := c • 1
  comm_white J h x := ContinuousLinearMap.ext fun v => (map_smul (H.white J h x) c v).symm
  comm_black J h x := ContinuousLinearMap.ext fun v => (map_smul (H.black J h x) c v).symm
  comm_upper J h x := ContinuousLinearMap.ext fun v => (map_smul (H.upper J h x) c v).symm
  comm_lower J h x := ContinuousLinearMap.ext fun v => (map_smul (H.lower J h x) c v).symm

/-- A diagonal operator is an intertwiner of `ℂ²`. -/
def diagonalHom (d : Fin 2 → ℂ) : Sector.Hom diagSector diagSector where
  toCLM := StandardForm.diagOp d
  comm_white J h x := (act_mul_comm (E := StandardForm.C2) x (StandardForm.diagOp d)).symm
  comm_black J h x := (act_mul_comm (E := StandardForm.C2) x (StandardForm.diagOp d)).symm
  comm_upper J h x := StandardForm.diag_comm ⟨_, StandardForm.diagOp_mem d⟩ x
  comm_lower J h x := StandardForm.diag_comm ⟨_, StandardForm.diagOp_mem d⟩ x

/-- The exchange of the coordinates is no intertwiner of `ℂ²`. -/
theorem hom_ne_swap (f : Sector.Hom diagSector diagSector) :
    (show StandardForm.C2 →L[ℂ] StandardForm.C2 from f.toCLM) ≠
      (swapUnitary : StandardForm.C2 →L[ℂ] StandardForm.C2) := fun h => by
  let e : StandardForm.C2 := EuclideanSpace.single 0 1
  have h1 := congrArg (fun T : StandardForm.C2 →L[ℂ] StandardForm.C2 => T e 0)
    (f.comm_upper _ BiInterval.isUpper_standard firstProjection)
  change (show StandardForm.C2 →L[ℂ] StandardForm.C2 from f.toCLM)
      (StandardForm.diagOp ![1, 0] e) 0 =
    StandardForm.diagOp ![1, 0] ((show StandardForm.C2 →L[ℂ] StandardForm.C2 from f.toCLM) e) 0 at h1
  rw [StandardForm.diagOp_apply, h] at h1
  have h2 := congrArg (fun T : StandardForm.C2 →L[ℂ] StandardForm.C2 => T e 1)
    (f.comm_upper _ BiInterval.isUpper_standard firstProjection)
  change (show StandardForm.C2 →L[ℂ] StandardForm.C2 from f.toCLM)
      (StandardForm.diagOp ![1, 0] e) 1 =
    StandardForm.diagOp ![1, 0] ((show StandardForm.C2 →L[ℂ] StandardForm.C2 from f.toCLM) e) 1 at h2
  rw [StandardForm.diagOp_apply, h] at h2
  have he : StandardForm.diagOp ![1, 0] e = e := by
    ext i
    rw [StandardForm.diagOp_apply]
    fin_cases i <;> simp [e]
  rw [he] at h2
  simp [swapUnitary, e] at h2

/-- The line is a vacuum sector. -/
theorem isVacuum_line : (lineSector ℂ).IsVacuum := isVacuum_lineSector

/-- `ℂ²` is a vacuum sector of the constant defect `ℂ²`. -/
theorem isVacuum_diag : diagSector.IsVacuum := isVacuum_diagSector

/-- A plane over scalars is no vacuum sector. -/
theorem not_isVacuum_linePlane : ¬ (lineSector StandardForm.C2).IsVacuum := by
  rintro ⟨S, U, -, -⟩
  have : Nontrivial (lineDefect.alg BiInterval.standard).space := inferInstanceAs (Nontrivial ℂ)
  obtain ⟨v, hv⟩ := IsScalar.exists_norm_eq_one S
  let T : S.space ≃ₗᵢ[ℂ] StandardForm.C2 := U
  have h : ∀ w : StandardForm.C2, ∃ c : ℂ, c • T v = w := fun w =>
    ⟨⟪v, T.symm w⟫_ℂ, by rw [← T.map_smul, ← isScalar.eq_inner_smul S hv, T.apply_symm_apply]⟩
  have h2 := finrank_le_one (T v) h
  rw [finrank_euclideanSpace_fin] at h2
  norm_num at h2

/-- With the coordinates exchanged below `ℂ²` is no vacuum sector: on a vacuum sector of a
commutative algebra the two halves act alike. -/
theorem not_isVacuum_twisted : ¬ (diagSector.congrLower swapIso.over).IsVacuum := by
  rintro ⟨S, U, hl, hr⟩
  refine swap_firstProjection_ne (Subtype.ext (ContinuousLinearMap.ext fun (w : StandardForm.C2) => ?_))
  obtain ⟨ξ, hξ⟩ := (U : S.space ≃ₗᵢ[ℂ] StandardForm.C2).surjective w
  subst hξ
  have h1 := hl firstProjection ξ
  have h2 := hr firstProjection ξ
  have h3 : (S.toBimodule.right firstProjection).unop ξ = S.toBimodule.left firstProjection ξ :=
    congrArg (fun T : S.space →L[ℂ] S.space => T ξ)
      (StandardForm.right_eq_rep_of_comm S isCommutative_diag firstProjection)
  rw [h3] at h2
  exact h2.symm.trans h1

/-- A space fused vertically with the line is the space. -/
theorem isVerticalFusion_line (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] :
    Sector.IsVerticalFusion (lineSector E) (lineSector ℂ) (lineSector E) :=
  ⟨standard, lineRight (ofSpace E), LinearIsometryEquiv.refl ℂ _, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Vacuum sectors of `ℂ²` fuse vertically to a vacuum sector. -/
theorem isVerticalFusion_diag : Sector.IsVerticalFusion diagSector diagSector diagSector :=
  ⟨StandardForm.diagStd, StandardForm.selfFusion StandardForm.diagStd,
    LinearIsometryEquiv.refl ℂ _, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Over scalars two planes do not fuse to a plane: dimensions multiply. -/
theorem not_isVerticalFusion_plane : ¬ Sector.IsVerticalFusion (lineSector StandardForm.C2)
    (lineSector StandardForm.C2) (lineSector StandardForm.C2) := by
  rintro ⟨S, R, U, -, -⟩
  have : Nontrivial (lineDefect.alg BiInterval.standard).space := inferInstanceAs (Nontrivial ℂ)
  obtain ⟨v, hv⟩ := IsScalar.exists_norm_eq_one S
  let e : Fin 2 → StandardForm.C2 := fun i => EuclideanSpace.single i 1
  let X := (lineSector StandardForm.C2).toBimodule
  let t : Fin 2 × Fin 2 → R.toBimodule.space := fun p =>
    R.tmul (isScalar.vector S X v (e p.1)) (e p.2)
  let T : R.toBimodule.space ≃ₗᵢ[ℂ] StandardForm.C2 := U
  have ht : Orthonormal ℂ fun p => T (t p) := orthonormal_iff_ite.2 fun p q => by
    rw [T.inner_map_map]
    refine (isScalar.inner_tmul R hv _ _ _ _).trans ?_
    show ⟪⟪v, v⟫_ℂ • e p.1, ⟪v, v⟫_ℂ • e q.1⟫_ℂ * ⟪e p.2, e q.2⟫_ℂ = _
    rw [inner_self_eq_norm_sq_to_K, hv]
    by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;>
      simp [e, Prod.ext_iff, h1, h2, EuclideanSpace.inner_single_left, Pi.single_apply]
  have h := ht.linearIndependent.fintype_card_le_finrank
  rw [finrank_euclideanSpace_fin] at h
  simp at h

/-- A white interval acts in the same way seen from the upper and from the lower defect point,
through the reflection for the latter. -/
theorem upper_white_eq_lower_white (H : Sector D E) {J : Interval} {I K : BiInterval}
    (hJ : J.IsWhite) (hI : I.IsUpper) (hK : K.IsLower) (h : I.lo ≤ J.lo)
    (h' : K.lo ≤ -2 - J.hi) (x : (A.alg J).Elements) :
    H.upper I hI (D.white (BiInterval.WhiteEmb.incl h hJ.2) x) =
      H.lower K hK (E.white (BiInterval.WhiteEmb.below hJ.1 h') x) :=
  (H.upper_white hJ hI h x).trans (H.lower_white hJ hK h' x).symm

/-- A black interval acts in one way, seen from the upper or from the lower defect point. -/
theorem upper_black_eq_lower_black (H : Sector D E) {J : Interval} {I K : BiInterval}
    (hJ : J.IsBlack) (hI : I.IsUpper) (hK : K.IsLower) (h : J.hi ≤ I.hi)
    (h' : 2 - J.lo ≤ K.hi) (x : (B.alg J).Elements) :
    H.upper I hI (D.black (BiInterval.BlackEmb.incl hJ.1 h) x) =
      H.lower K hK (E.black (BiInterval.BlackEmb.below hJ.2 h') x) :=
  (H.upper_black hJ hI h x).trans (H.lower_black hJ hK h' x).symm

/-- An interval on one side of `-1` starts within that half of the circle, and the left action of
a sector read as a bimodule contains the white intervals right of `-1`. -/
theorem halves_cover :
    (∀ J : Interval, (-1 ≤ J.lo → BiInterval.standard.lo ≤ J.lo) ∧
      (J.hi ≤ -1 → BiInterval.standard.reverse.lo ≤ -2 - J.hi)) ∧
    ∀ {A B : Net} {D E : BicolouredNet A B} (H : Sector D E) {J : Interval} (hJ : J.IsWhite)
      (h : BiInterval.standard.lo ≤ J.lo) (x : (A.alg J).Elements),
      H.toBimodule.left (D.white (BiInterval.WhiteEmb.incl h hJ.2) x) = H.white J hJ x :=
  ⟨fun J => ⟨fun h => h, fun h => by
    show (-1 : ℝ) ≤ -2 - J.hi
    linarith⟩, fun H _ hJ h x => H.upper_white hJ BiInterval.isUpper_standard h x⟩

/-- The right action of a sector read as a bimodule contains the white intervals left of `-1` and
the black ones right of `1`, reflected. -/
theorem toBimodule_right_below (H : Sector D E) {J : Interval} :
    (∀ (hJ : J.IsWhite) (h : BiInterval.standard.lo ≤ -2 - J.hi) (x : (A.alg J).Elements),
      (H.toBimodule.right (E.white (BiInterval.WhiteEmb.below hJ.1 h) x)).unop = H.white J hJ x) ∧
    ∀ (hJ : J.IsBlack) (h : 2 - J.lo ≤ BiInterval.standard.hi) (x : (B.alg J).Elements),
      (H.toBimodule.right (E.black (BiInterval.BlackEmb.below hJ.2 h) x)).unop = H.black J hJ x :=
  ⟨fun hJ h x => (congrArg (H.lower _ _) (E.map_white BiInterval.standard.flip _ x)).symm.trans
      (H.lower_white hJ BiInterval.isLower_standard_reverse h x),
    fun hJ h x => (congrArg (H.lower _ _) (E.map_black BiInterval.standard.flip _ x)).symm.trans
      (H.lower_black hJ BiInterval.isLower_standard_reverse h x)⟩

/-- The white and the black intervals of the circle commute. -/
theorem white_black_commute (H : Sector D E) {J K : Interval} (hJ : J.IsWhite) (hK : K.IsBlack)
    (x : (A.alg J).Elements) (y : (B.alg K).Elements) :
    Commute (H.white J hJ x) (H.black K hK y) :=
  H.white_black_comm hJ hK x y

/-- `[-3/2, 1/2]` around the upper defect point. -/
def leaningUpper : BiInterval :=
  ⟨⟨-3 / 2, 1 / 2, by norm_num⟩, by norm_num, by norm_num, true⟩

/-- `[-1/2, 3/2]` around the lower defect point, the rest of the circle. -/
def leaningLower : BiInterval :=
  ⟨⟨-1 / 2, 3 / 2, by norm_num⟩, by norm_num, by norm_num, false⟩

theorem isUpper_leaningUpper : leaningUpper.IsUpper :=
  ⟨rfl, by norm_num [leaningUpper], by norm_num [leaningUpper]⟩

theorem isLower_leaningLower : leaningLower.IsLower :=
  ⟨rfl, by norm_num [leaningLower], by norm_num [leaningLower]⟩

/-- Intervals around the two defect points that are not centred at them commute when their
interiors are disjoint. -/
theorem leaning_commute (H : Sector D E) (x : (D.alg leaningUpper).Elements)
    (y : (E.alg leaningLower).Elements) :
    Commute (H.upper _ isUpper_leaningUpper x) (H.lower _ isLower_leaningLower y) :=
  H.upper_lower_comm _ _ (by norm_num [leaningUpper, leaningLower])
    (by norm_num [leaningUpper, leaningLower]) x y

/-- The halves of a vacuum sector are commutants of each other. -/
theorem isVacuum_commutant {H : Sector D D} (h : H.IsVacuum)
    (z : H.toBimodule.space →L[ℂ] H.toBimodule.space)
    (hz : ∀ x, H.toBimodule.left x * z = z * H.toBimodule.left x) :
    ∃ y, (H.toBimodule.right y).unop = z := by
  obtain ⟨S, U, hl, hr⟩ := h
  obtain ⟨y, hy⟩ := (S.mem_commutant
    (U.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L z ∘L
      U.toContinuousLinearEquiv.toContinuousLinearMap)).1 (by
      rintro _ ⟨x, rfl⟩
      refine ContinuousLinearMap.ext fun v => U.injective ?_
      show U (S.rep x (U.symm (z (U v)))) = U (U.symm (z (U (S.rep x v))))
      rw [U.apply_symm_apply]
      exact ((hl x _).trans (congrArg (H.toBimodule.left x) (U.apply_symm_apply _))).trans
        ((DFunLike.congr_fun (hz x) (U v)).trans (congrArg z (hl x v).symm)))
  refine ⟨y, ContinuousLinearMap.ext fun w => ?_⟩
  obtain ⟨v, rfl⟩ := U.surjective w
  exact (hr y v).symm.trans ((congrArg U (DFunLike.congr_fun hy v)).trans (U.apply_symm_apply _))

/-- A defect between conformal nets has one vacuum sector, up to an isomorphism of sectors. -/
theorem isVacuum_unique {H H' : Sector D D} (hA : A.IsConformal) (hB : B.IsConformal)
    (hD : D.IsDefect) (h : H.IsVacuum) (h' : H'.IsVacuum) :
    ∃ (U : H.space ≃ₗᵢ[ℂ] H'.space) (f : Sector.Hom H H') (g : Sector.Hom H' H),
      (∀ v, f.toCLM v = U v) ∧ ∀ v, g.toCLM v = U.symm v :=
  h.exists_iso hA hB hD h'

/-- Sectors between defects of conformal nets have one vertical fusion, up to an isomorphism of
sectors. -/
theorem isVerticalFusion_unique {F : BicolouredNet A B} {H : Sector D E} {K : Sector E F}
    {L L' : Sector D F} (hA : A.IsConformal) (hB : B.IsConformal) (hD : D.IsDefect)
    (hF : F.IsDefect) (h : Sector.IsVerticalFusion H K L) (h' : Sector.IsVerticalFusion H K L') :
    ∃ (U : L.space ≃ₗᵢ[ℂ] L'.space) (f : Sector.Hom L L') (g : Sector.Hom L' L),
      (∀ v, f.toCLM v = U v) ∧ ∀ v, g.toCLM v = U.symm v :=
  h.exists_iso hA hB hD hF h'

/-- A vacuum sector is a left unit of vertical fusion, so vacuum sectors fuse to vacuum
sectors. -/
theorem isVerticalFusion_vacuum {H : Sector D D} (h : H.IsVacuum) (K : Sector D E) :
    Sector.IsVerticalFusion H K K ∧ Sector.IsVerticalFusion H H H :=
  ⟨h.isVerticalFusion_self K, h.isVerticalFusion_self H⟩

/-- An intertwiner is a map of bimodules. -/
theorem hom_comp_right {H K : Sector D E} (f : Sector.Hom H K)
    (y : (E.alg BiInterval.standard).Elements) :
    f.toCLM ∘L (H.toBimodule.right y).unop = (K.toBimodule.right y).unop ∘L f.toCLM :=
  f.comm_lower _ _ _

/-- An intertwiner commutes with the left actions of the bimodules. -/
theorem hom_comp_left {H K : Sector D E} (f : Sector.Hom H K)
    (x : (D.alg BiInterval.standard).Elements) :
    f.toCLM ∘L H.toBimodule.left x = K.toBimodule.left x ∘L f.toCLM :=
  f.comm_upper _ _ _

/-- An endomorphism of a vacuum sector is the action of a central element of the upper half. -/
theorem isVacuum_hom_central {H : Sector D D} (h : H.IsVacuum) (f : Sector.Hom H H) :
    ∃ z : (D.alg BiInterval.standard).Elements, (∀ x, x * z = z * x) ∧
      f.toCLM = H.toBimodule.left z := by
  obtain ⟨S, U, hl, hr⟩ := h
  let g : S.space →L[ℂ] S.space := U.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    f.toCLM ∘L U.toContinuousLinearEquiv.toContinuousLinearMap
  have hg : ∀ v, U (g v) = f.toCLM (U v) := fun v => U.apply_symm_apply _
  obtain ⟨z, hz⟩ := S.exists_rep_eq_of_commute (A := g) fun y =>
    ContinuousLinearMap.ext fun v => U.injective <| by
      show U (g ((S.right y).unop v)) = U ((S.right y).unop (g v))
      exact ((hg _).trans (congrArg f.toCLM (hr y v))).trans
        ((DFunLike.congr_fun (hom_comp_right f y) (U v)).trans
          ((congrArg _ (hg v).symm).trans (hr y (g v)).symm))
  refine ⟨z, fun x => S.rep_injective <| ContinuousLinearMap.ext fun v => U.injective ?_,
    ContinuousLinearMap.ext fun w => ?_⟩
  · rw [map_mul, map_mul, hz]
    show U (S.rep x (g v)) = U (g (S.rep x v))
    exact (hl x (g v)).trans ((congrArg _ (hg v)).trans
      ((DFunLike.congr_fun (hom_comp_left f x) (U v)).symm.trans
        ((congrArg f.toCLM (hl x v).symm).trans (hg _).symm)))
  · obtain ⟨v, rfl⟩ := U.surjective w
    exact (hg v).symm.trans ((congrArg (fun T : S.space →L[ℂ] S.space => U (T v)) hz.symm).trans
      (hl z v))

/-- For a defect between conformal nets the endomorphisms of the vacuum sector are the central
elements of the upper half. -/
theorem isVacuum_hom_iff (hA : A.IsConformal) (hB : B.IsConformal) (hD : D.IsDefect)
    {H : Sector D D} (h : H.IsVacuum) (T : H.space →L[ℂ] H.space) :
    (∃ f : Sector.Hom H H, f.toCLM = T) ↔ ∃ z : (D.alg BiInterval.standard).Elements,
      (∀ x, x * z = z * x) ∧ T = H.toBimodule.left z := by
  constructor
  · rintro ⟨f, rfl⟩
    exact isVacuum_hom_central h f
  · rintro ⟨z, hz, rfl⟩
    refine Sector.exists_hom_of_halves hA hB hD hD _ (fun x => ?_) fun y => ?_
    · exact (map_mul H.toBimodule.left z x).symm.trans
        ((congrArg _ (hz x).symm).trans (map_mul H.toBimodule.left x z))
    · exact halves_commute H z y

/-- On a vacuum sector of a defect with commutative halves, the halves act alike. -/
theorem isVacuum_right_eq_left {H : Sector D D} (h : H.IsVacuum)
    (hD : ∀ x y : (D.alg BiInterval.standard).Elements, x * y = y * x)
    (y : (D.alg BiInterval.standard).Elements) :
    (H.toBimodule.right y).unop = H.toBimodule.left y := by
  obtain ⟨S, U, hl, hr⟩ := h
  refine ContinuousLinearMap.ext fun w => ?_
  obtain ⟨ξ, rfl⟩ := U.surjective w
  refine (hr y ξ).symm.trans (Eq.trans ?_ (hl y ξ))
  exact congrArg (fun T : S.space →L[ℂ] S.space => U (T ξ))
    (StandardForm.right_eq_rep_of_comm S hD y)

open FurtherNotions.CircleArc in
/-- Intervals around the two defect points commute when they are disjoint arcs of the circle. -/
theorem commute_of_disjoint_arc (H : Sector D E) {I K : BiInterval} (hI : I.IsUpper)
    (hK : K.IsLower) (h : Disjoint (arc I.lo I.hi) (arc (2 - K.hi) (2 - K.lo)))
    (x : (D.alg I).Elements) (y : (E.alg K).Elements) :
    Commute (H.upper I hI x) (H.lower K hK y) := by
  have h' := (disjoint_iff I.lt (by linarith [K.lt]) (by linarith [I.lo_neg, K.lo_neg])
    (by linarith [I.hi_pos, K.hi_pos])).1 h
  exact H.upper_lower_comm hI hK (by linarith [h'.1]) (by linarith [h'.2]) x y

open FurtherNotions.CircleArc in
/-- A white interval commutes with one around the lower defect point when they are disjoint arcs
of the circle. -/
theorem white_commute_of_disjoint_arc (H : Sector D E) {J : Interval} {K : BiInterval}
    (hJ : J.IsWhite) (hK : K.IsLower) (h : Disjoint (arc J.lo J.hi) (arc (2 - K.hi) (2 - K.lo)))
    (x : (A.alg J).Elements) (y : (E.alg K).Elements) :
    Commute (H.white J hJ x) (H.lower K hK y) := by
  have h' := (disjoint_iff J.lt (by linarith [K.lt]) (by linarith [J.lt, hJ.2, K.lo_neg])
    (by linarith [J.lt, hJ.1, K.hi_pos])).1 h
  exact H.white_lower_comm hJ hK (by linarith [h'.2]) x y

open FurtherNotions.CircleArc in
/-- On some vacuum sector the intervals around the two defect points that commute are those that
are disjoint arcs, and so for a white interval and one around the lower defect point. -/
theorem exists_isVacuum_disjoint_arc :
    ∃ (A : Net) (H : Sector (BicolouredNet.identity A) (BicolouredNet.identity A)), H.IsVacuum ∧
      (∀ (I K : BiInterval) (hI : I.IsUpper) (hK : K.IsLower),
        (∀ x y, Commute (H.upper I hI x) (H.lower K hK y)) →
          Disjoint (arc I.lo I.hi) (arc (2 - K.hi) (2 - K.lo))) ∧
      ∀ (J : Interval) (K : BiInterval) (hJ : J.IsWhite) (hK : K.IsLower),
        (∀ x y, Commute (H.white J hJ x) (H.lower K hK y)) →
          Disjoint (arc J.lo J.hi) (arc (2 - K.hi) (2 - K.lo)) :=
  ⟨_, FurtherNotions.PairSector.sector, FurtherNotions.PairSector.isVacuum_sector,
    fun _ _ => FurtherNotions.PairSector.disjoint_of_upper_lower,
    fun _ _ => FurtherNotions.PairSector.disjoint_of_white_lower⟩

/-- Elements of the algebras of two intervals around the upper defect point that agree in that of
an interval around both act alike. -/
theorem upper_eq_of_map_eq (H : Sector D E) {I I' K : BiInterval} (hI : I.IsUpper)
    (hI' : I'.IsUpper) (hK : K.IsUpper) (h₁ : K.lo ≤ I.lo) (h₂ : I.hi ≤ K.hi)
    (h₁' : K.lo ≤ I'.lo) (h₂' : I'.hi ≤ K.hi) {x : (D.alg I).Elements} {x' : (D.alg I').Elements}
    (h : D.map (BiInterval.Emb.incl h₁ h₂) x = D.map (BiInterval.Emb.incl h₁' h₂') x') :
    H.upper I hI x = H.upper I' hI' x' :=
  FurtherNotions.ConstantSector.upper_eq_of_map_eq H hI hI' hK h₁ h₂ h₁' h₂' h

/-- The sectors between the constant defects of two commutative algebras are their bimodules: every
bimodule comes from a sector, and every map of bimodules is an intertwiner. -/
theorem constant_sector {M N : VonNeumannAlgCat.{0}} (hM : IsCommutative M)
    (hN : IsCommutative N) :
    (∀ X : Bimodule M.alg N.alg, ∃ H : Sector (defect M hM) (defect N hN), H.toBimodule = X) ∧
      ∀ (H K : Sector (defect M hM) (defect N hN)) (T : H.space →L[ℂ] K.space),
        (∀ x, T ∘L H.toBimodule.left x = K.toBimodule.left x ∘L T) →
          (∀ x, T ∘L (H.toBimodule.right x).unop = (K.toBimodule.right x).unop ∘L T) →
            ∃ f : Sector.Hom H K, f.toCLM = T :=
  ⟨FurtherNotions.ConstantSector.exists_toBimodule_eq hM hN,
    fun _ _ => FurtherNotions.ConstantSector.exists_hom_eq⟩

/-- In a sector of the identity defect of the exchange net the lower half acts like the upper half:
the white interval `[-3/2, -1/2]` meets both. -/
theorem exchange_lower_eq_upper
    (H : Sector (BicolouredNet.identity Exchange.net) (BicolouredNet.identity Exchange.net))
    (x : Exchange.alg.Elements) :
    H.lower _ BiInterval.isLower_standard_reverse x = H.upper _ BiInterval.isUpper_standard x := by
  let J : Interval := ⟨-3 / 4, -1 / 2, by norm_num⟩
  let J' : Interval := ⟨-3 / 2, -5 / 4, by norm_num⟩
  let K : Interval := ⟨-3 / 2, -1 / 2, by norm_num⟩
  have hJ : J.IsWhite := isWhite_piece
  have hJ' : J'.IsWhite := ⟨by norm_num [J'], by norm_num [J']⟩
  have hK : K.IsWhite := ⟨by norm_num [K], by norm_num [K]⟩
  have hp : ∀ {p : Prop}, p → Plane.diagPower (Exchange.bit p) x = x := fun h =>
    (congrArg (fun b => Plane.diagPower b x) (Exchange.bit_of h)).trans rfl
  have hi : ∀ {L : Interval} (h : K.lo ≤ L.lo) (h' : L.hi ≤ K.hi),
      (Interval.Emb.incl h h').IsPreserving := fun _ _ _ _ h => h
  have h₁ : H.white K hK x = H.white J hJ x :=
    (congrArg (H.white K hK) (hp (hi (by norm_num [J, K]) (by norm_num [J, K])))).symm.trans
      (H.white_incl hJ hK _ _ x)
  have h₂ : H.white K hK x = H.white J' hJ' x :=
    (congrArg (H.white K hK) (hp (hi (by norm_num [J', K]) (by norm_num [J', K])))).symm.trans
      (H.white_incl hJ' hK _ _ x)
  have h₃ : H.upper _ BiInterval.isUpper_standard x = H.white J hJ x :=
    (congrArg (H.upper _ _) (hp ((BiInterval.isPreserving_toOriented_comp _).2
      (iff_of_true (fun _ _ h => h) rfl)))).symm.trans
      (H.upper_white hJ BiInterval.isUpper_standard (by norm_num [J, BiInterval.standard]) x)
  have hr : BiInterval.standard.reverse.lo ≤ -2 - J'.hi := by
    norm_num [J', BiInterval.standard, BiInterval.reverse]
  have h₄ : H.lower _ BiInterval.isLower_standard_reverse x = H.white J' hJ' x :=
    (congrArg (H.lower _ _) (hp ((BiInterval.isPreserving_toOriented_comp _).2
      (iff_of_false (Interval.Emb.not_isPreserving_reflect (-2 : ℝ) hr
        (by norm_num [J', BiInterval.standard, BiInterval.reverse])) (by decide))))).symm.trans
      (H.lower_white hJ' BiInterval.isLower_standard_reverse hr x)
  rw [h₃, h₄, ← h₁, ← h₂]

/-- The two halves of such a sector, read as a bimodule, act by exchanged operators. -/
theorem exchange_right_eq
    (H : Sector (BicolouredNet.identity Exchange.net) (BicolouredNet.identity Exchange.net))
    (x : Exchange.alg.Elements) :
    (H.toBimodule.right x).unop = H.toBimodule.left (Plane.diagPower true x) := by
  refine Eq.trans ?_ (exchange_lower_eq_upper H _)
  exact congrArg (H.lower _ _) (congrArg (fun b => Plane.diagPower b x)
    (Exchange.bit_of_not (mt (BiInterval.Emb.isPreserving_oriented _).1
      (BiInterval.not_isPreserving_flip _))))

/-- So the identity defect of the exchange net has no vacuum sector. -/
theorem not_isVacuum_exchange
    (H : Sector (BicolouredNet.identity Exchange.net) (BicolouredNet.identity Exchange.net)) :
    ¬ H.IsVacuum := fun h => by
  have h₁ := (exchange_right_eq H Exchange.firstElement).symm.trans
    (isVacuum_right_eq_left h Plane.diag_mul_comm _)
  obtain ⟨S, U, hl, -⟩ := h
  refine Exchange.diagPower_firstElement_ne (S.rep_injective (ContinuousLinearMap.ext fun ξ =>
    U.injective ?_))
  exact (hl _ ξ).trans ((DFunLike.congr_fun h₁ (U ξ)).trans (hl _ ξ).symm)

/-- A vertical fusion of two sectors whose commutative halves act alike has halves that act
alike. -/
theorem isVerticalFusion_right_eq_left {H K L : Sector D D}
    (hD : ∀ x y : (D.alg BiInterval.standard).Elements, x * y = y * x)
    (hH : ∀ y, (H.toBimodule.right y).unop = H.toBimodule.left y)
    (hK : ∀ y, (K.toBimodule.right y).unop = K.toBimodule.left y)
    (h : Sector.IsVerticalFusion H K L) (y : (D.alg BiInterval.standard).Elements) :
    (L.toBimodule.right y).unop = L.toBimodule.left y := by
  obtain ⟨S, R, U, hl, hr⟩ := h
  have key : (R.toBimodule.right y).unop = R.toBimodule.left y := R.ext_tmul fun ξ η => by
    have e : H.toBimodule.left y ∘L ξ.1 = ξ.1 ∘L S.rep y := by
      rw [← hH y, ← StandardForm.mem_boundedVectors.1 ξ.2 y,
        StandardForm.right_eq_rep_of_comm S hD y]
    have m : ξ.1 ∘L S.rep y ∈ S.boundedVectors H.toBimodule :=
      StandardForm.mem_boundedVectors.2 fun z => by
        rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc (H.toBimodule.right z).unop,
          ← StandardForm.mem_boundedVectors.1 ξ.2 z, ContinuousLinearMap.comp_assoc]
        refine congrArg (ξ.1.comp ·) ?_
        have hz := StandardForm.right_eq_rep_of_comm S hD z
        rw [hz]
        exact (map_mul S.rep y z).symm.trans ((congrArg S.rep (hD y z)).trans (map_mul S.rep z y))
    rw [R.tmul_right, hK, ← R.tmul_balanced ξ ⟨_, m⟩ y η rfl, R.left_tmul y ξ ⟨_, m⟩ η e.symm]
  refine ContinuousLinearMap.ext fun w => ?_
  obtain ⟨ξ, rfl⟩ := U.surjective w
  exact ((hr y ξ).symm.trans (congrArg (fun T : R.toBimodule.space →L[ℂ] R.toBimodule.space =>
    U (T ξ)) key)).trans (hl y ξ)

end ConformalNet.SectorTests

end
