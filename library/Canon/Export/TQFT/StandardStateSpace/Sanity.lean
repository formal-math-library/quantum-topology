/-
Tests for `Canon.Export.TQFT.StandardStateSpace`.
-/
import Canon.Export.TQFT.StandardStateSpace
import Canon.Lemmas.Diagram.ClaspCircles
import Canon.Lemmas.Export.TQFT.LongitudeOperator
import Canon.Lemmas.Export.TQFT.StandardTorusPairing
import Canon.Lemmas.Export.TQFT.TorusLevels
import Canon.Lemmas.LinearAlgebra.ConjPolynomial
import Canon.Lemmas.Skein.Bracket.Clasp
import Canon.Lemmas.Skein.Bracket.Free
import Canon.Lemmas.Skein.ChartBall
import Canon.Lemmas.Skein.Functoriality
import Canon.Lemmas.Skein.ModuleLift
import Canon.Lemmas.Skein.OpensRestrict
import Canon.Lemmas.Skein.PlanarAnnuli

/-!
# Tests for the state space of standard handlebodies

* A combination of vectors vanishes exactly when all its pairings with the framed links outside
  vanish; the vectors span, respect isotopy and the relation for a trivial knot.
* The vector of the empty link is not zero.
* The space of one handlebody of genus zero is the line of this vector.
* For genus one at `A = 2` over `ℚ` the flat longitude is not in this line: a ring through the
  hole tells them apart.
* For genus one a second copy of the handlebody gives a bilinear form that is not degenerate, with
  the values `(v_m, v_n) = (-1)^(m+n) [(m+1)(n+1)]`.
* For genus one where `A²` has an odd order `N`, the space has the dimension `(N - 1) / 2`, and the
  colour `N - 1` of the longitude is zero.  Where `A` is no root of unity the dimension is infinite.
-/

noncomputable section

namespace Export

namespace StandardStateSpaceSanity

open Polynomial Set
open scoped Manifold ContDiff
open Skein Skein.KauffmanSphere

variable {genera : List ℕ} {R : Type*} [CommRing R] {A : Rˣ}

/-- Test helper: the inclusion of the handlebodies preserves orientation. -/
theorem preserves_subtype_val :
    (standardHandlebodiesOrientation genera).Preserves (Manifold.Orientation.euclidean 3)
      Subtype.val :=
  Manifold.Orientation.restrictOpens_preserves _ _

/-- A combination of vectors of links is zero exactly when, for every framed link `V` of space
outside the handlebodies, the same combination of the classes of the unions with `V` vanishes in
the skein module of space. -/
theorem sum_smul_ofLink_eq_zero_iff {m : ℕ} (r : Fin m → R)
    (L : Fin m → FramedLink (𝓡 3) (standardHandlebodies genera)) :
    ∑ i, r i • StandardStateSpace.ofLink R A (L i) = 0 ↔
      ∀ V : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
        Disjoint (standardHandlebodies genera : Set (EuclideanSpace ℝ (Fin 3)))
          (V : Set (EuclideanSpace ℝ (Fin 3))) →
        ∑ i, r i • SkeinModule.mk (Manifold.Orientation.euclidean 3) R A
          (((L i).map Subtype.val).union V) = 0 := by
  have hq : ∑ i, r i • StandardStateSpace.ofLink R A (L i) =
      (StandardStateSpace.radical genera R A).mkQ
        (∑ i, r i • SkeinModule.mk (standardHandlebodiesOrientation genera) R A (L i)) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl
  rw [hq]
  refine (Submodule.Quotient.mk_eq_zero _).trans ?_
  simp only [StandardStateSpace.radical, Submodule.mem_iInf, LinearMap.mem_ker, map_sum, map_smul,
    StandardStateSpace.pairing_eq_unionRight]
  refine forall₂_congr fun V hV => Eq.congr_left (Finset.sum_congr rfl fun i _ => ?_)
  rw [SkeinModule.unionRight_mk contMDiff_subtype_val Subtype.val_injective preserves_subtype_val
    (by rwa [Subtype.range_coe])]

/-- Two vectors with different pairings are different. -/
theorem eq_smul_ofLink_iff (c : R) (L L' : FramedLink (𝓡 3) (standardHandlebodies genera)) :
    StandardStateSpace.ofLink R A L = c • StandardStateSpace.ofLink R A L' ↔
      ∀ V : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
        Disjoint (standardHandlebodies genera : Set (EuclideanSpace ℝ (Fin 3)))
          (V : Set (EuclideanSpace ℝ (Fin 3))) →
        SkeinModule.mk (Manifold.Orientation.euclidean 3) R A ((L.map Subtype.val).union V) =
          c • SkeinModule.mk (Manifold.Orientation.euclidean 3) R A
            ((L'.map Subtype.val).union V) := by
  rw [← sub_eq_zero]
  have h := sum_smul_ofLink_eq_zero_iff (A := A) (m := 2) ![1, -c] ![L, L']
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, neg_smul,
    ← sub_eq_add_neg] at h
  rw [h]
  simp only [sub_eq_zero]

/-- Test helper: the quotient map onto the space. -/
def toSpace : SkeinModule (standardHandlebodiesOrientation genera) R A →ₗ[R]
    StandardStateSpace genera R A :=
  (StandardStateSpace.radical genera R A).mkQ

/-- Test helper: every vector comes from a skein. -/
theorem toSpace_surjective : Function.Surjective (toSpace (genera := genera) (R := R) (A := A)) :=
  Submodule.mkQ_surjective _

/-- Test helper: the quotient map sends the class of a link to its vector. -/
theorem toSpace_mk (L : FramedLink (𝓡 3) (standardHandlebodies genera)) :
    toSpace (SkeinModule.mk (standardHandlebodiesOrientation genera) R A L) =
      StandardStateSpace.ofLink R A L :=
  rfl

/-- The vectors of the links span the space. -/
theorem span_range_ofLink :
    Submodule.span R (range fun L : FramedLink (𝓡 3) (standardHandlebodies genera) =>
      StandardStateSpace.ofLink R A L) = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  obtain ⟨x, rfl⟩ := toSpace_surjective v
  induction x using SkeinModule.induction_on with
  | hmk L => rw [toSpace_mk]; exact Submodule.subset_span ⟨L, rfl⟩
  | hadd a b ha hb => rw [map_add]; exact add_mem (ha trivial) (hb trivial)
  | hsmul r a ha => rw [map_smul]; exact Submodule.smul_mem _ r (ha trivial)

/-- Isotopic links have the same vector. -/
theorem ofLink_eq_of_isotopic {L L' : FramedLink (𝓡 3) (standardHandlebodies genera)}
    (h : L.IsotopicB L') :
    StandardStateSpace.ofLink R A L = StandardStateSpace.ofLink R A L' :=
  congrArg (Submodule.Quotient.mk (p := StandardStateSpace.radical genera R A))
    (SkeinModule.mk_eq_of_isotopic _ R A h)

/-- The vector of a link with a trivial knot added is that of the link times `-A² - A⁻²`. -/
theorem ofLink_trivialUnion {L L' : FramedLink (𝓡 3) (standardHandlebodies genera)}
    (h : IsTrivialUnion (standardHandlebodiesOrientation genera) L L') :
    StandardStateSpace.ofLink R A L' =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
        StandardStateSpace.ofLink R A L) :=
  congrArg (Submodule.Quotient.mk (p := StandardStateSpace.radical genera R A))
    (SkeinModule.mk_trivialUnion _ R A h)

/-- Test helper: the image of the empty link with an outside link is that link. -/
theorem map_empty_union (V : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    ((∅ : FramedLink (𝓡 3) (standardHandlebodies genera)).map Subtype.val).union V = V := by
  rw [FramedLink.map_empty, FramedLink.empty_union]

/-- The vector of the empty link is not zero. -/
theorem ofLink_empty_ne_zero [Nontrivial R] :
    StandardStateSpace.ofLink R A (∅ : FramedLink (𝓡 3) (standardHandlebodies genera)) ≠ 0 := by
  intro h
  have h1 := (sum_smul_ofLink_eq_zero_iff (A := A) (m := 1) (fun _ => 1) (fun _ => ∅)).1
    (by simpa using h) ∅ (by simp)
  rw [Fin.sum_univ_one, one_smul, map_empty_union] at h1
  have h2 := congrArg (SkeinModule.bracketEquiv A) h1
  rw [SkeinModule.bracketEquiv_mk, map_zero, FramedLink.bracket_empty] at h2
  exact one_ne_zero h2

/-! ### Genus zero -/

/-- Test helper: space squeezed onto the open handlebody of genus zero. -/
def squeeze (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[2 * q 0 / √(1 + (q 0 ^ 2 + q 1 ^ 2)), 2 * q 1 / √(1 + (q 0 ^ 2 + q 1 ^ 2)),
    1 / 2 + Real.arctan (q 2) / Real.pi]

/-- Test helper: the inverse of `squeeze`. -/
def unsqueeze (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0 / √(4 - (p 0 ^ 2 + p 1 ^ 2)), p 1 / √(4 - (p 0 ^ 2 + p 1 ^ 2)),
    Real.tan (Real.pi * (p 2 - 1 / 2))]

/-- Test helper: the points of the open handlebody of genus zero. -/
theorem mem_genus_zero_iff (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ standardHandlebodies [0] ↔ p 0 ^ 2 + p 1 ^ 2 < 4 ∧ 0 < p 2 ∧ p 2 < 1 := by
  have hn : ‖spacePlaneCoord p‖ < 2 ↔ p 0 ^ 2 + p 1 ^ 2 < 4 := by
    rw [spacePlaneCoord, Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_lt' two_pos]
    norm_num
  constructor
  · rintro ⟨k, ⟨h1, h2⟩, h3, -⟩
    have hk : k = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 k.2)
    subst hk
    simp at h1 h2 h3
    exact ⟨hn.1 h3, h1, h2⟩
  · rintro ⟨h3, h1, h2⟩
    refine ⟨⟨0, Nat.one_pos⟩, ⟨?_, ?_⟩, ?_, fun j => absurd j.2 (by simp)⟩
    · simpa using h1
    · simpa using h2
    · simpa using hn.2 h3

/-- Test helper: `squeeze` has values in the handlebody. -/
theorem squeeze_mem (q : EuclideanSpace ℝ (Fin 3)) : squeeze q ∈ standardHandlebodies [0] := by
  have h : (0 : ℝ) < 1 + (q 0 ^ 2 + q 1 ^ 2) := by positivity
  have hπ := Real.pi_pos
  have h1 := Real.neg_pi_div_two_lt_arctan (q 2)
  have h2 := Real.arctan_lt_pi_div_two (q 2)
  refine (mem_genus_zero_iff _).2 ⟨?_, ?_, ?_⟩
  · simp only [squeeze, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, div_pow,
      mul_pow, Real.sq_sqrt h.le, ← add_div, div_lt_iff₀ h]
    linarith
  · simp [squeeze]
    have : -(1 / 2) < Real.arctan (q 2) / Real.pi := by rw [lt_div_iff₀ hπ]; linarith
    linarith
  · simp [squeeze]
    have : Real.arctan (q 2) / Real.pi < 1 / 2 := by rw [div_lt_iff₀ hπ]; linarith
    linarith

/-- Test helper: `unsqueeze` undoes `squeeze`. -/
theorem unsqueeze_squeeze (q : EuclideanSpace ℝ (Fin 3)) : unsqueeze (squeeze q) = q := by
  have h : (0 : ℝ) < 1 + (q 0 ^ 2 + q 1 ^ 2) := by positivity
  have e : √(4 - ((squeeze q) 0 ^ 2 + (squeeze q) 1 ^ 2)) = 2 / √(1 + (q 0 ^ 2 + q 1 ^ 2)) := by
    simp only [squeeze, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, div_pow,
      mul_pow, Real.sq_sqrt h.le]
    rw [show 4 - (2 ^ 2 * q 0 ^ 2 / (1 + (q 0 ^ 2 + q 1 ^ 2)) +
      2 ^ 2 * q 1 ^ 2 / (1 + (q 0 ^ 2 + q 1 ^ 2))) = 2 ^ 2 / (1 + (q 0 ^ 2 + q 1 ^ 2)) by
        field_simp; ring, Real.sqrt_div (by norm_num) _, Real.sqrt_sq two_pos.le]
  ext i
  fin_cases i
  · simp only [unsqueeze, e]
    simp [squeeze]
    field_simp
  · simp only [unsqueeze, e]
    simp [squeeze]
    field_simp
  · simp [unsqueeze, squeeze]
    rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.tan_arctan]

/-- Test helper: every point of the handlebody is a value of `squeeze`. -/
theorem squeeze_unsqueeze {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardHandlebodies [0]) :
    squeeze (unsqueeze p) = p := by
  obtain ⟨h, h1, h2⟩ := (mem_genus_zero_iff p).1 hp
  have h4 : 0 < 4 - (p 0 ^ 2 + p 1 ^ 2) := by linarith
  have e : √(1 + ((unsqueeze p) 0 ^ 2 + (unsqueeze p) 1 ^ 2)) =
      2 / √(4 - (p 0 ^ 2 + p 1 ^ 2)) := by
    simp only [unsqueeze, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, div_pow,
      Real.sq_sqrt h4.le]
    rw [show 1 + (p 0 ^ 2 / (4 - (p 0 ^ 2 + p 1 ^ 2)) + p 1 ^ 2 / (4 - (p 0 ^ 2 + p 1 ^ 2))) =
      2 ^ 2 / (4 - (p 0 ^ 2 + p 1 ^ 2)) by field_simp; ring, Real.sqrt_div (by norm_num) _,
      Real.sqrt_sq two_pos.le]
  ext i
  fin_cases i
  · simp only [squeeze, e]
    simp [unsqueeze]
    field_simp
  · simp only [squeeze, e]
    simp [unsqueeze]
    field_simp
  · simp [unsqueeze, squeeze]
    rw [Real.arctan_tan (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])]
    field_simp
    ring

/-- The space of one handlebody of genus zero is spanned by the vector of the empty link: the
space of the sphere is a line. -/
theorem exists_smul_empty_of_genus_zero (v : StandardStateSpace [0] R A) :
    ∃ c : R, v = c • StandardStateSpace.ofLink R A
      (∅ : FramedLink (𝓡 3) (standardHandlebodies [0])) := by
  have hsq : ContDiff ℝ ∞ squeeze := by
    refine contDiff_euclidean.2 fun i => ?_
    have hc : ∀ j : Fin 3, ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q j :=
      fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
    have hr : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => √(1 + (q 0 ^ 2 + q 1 ^ 2)) :=
      (contDiff_const.add (((hc 0).pow 2).add ((hc 1).pow 2))).sqrt fun q => by positivity
    fin_cases i
    · exact (contDiff_const.mul (hc 0)).div hr fun q => by positivity
    · exact (contDiff_const.mul (hc 1)).div hr fun q => by positivity
    · exact contDiff_const.add ((Real.contDiff_arctan.comp (hc 2)).div_const _)
  set κ : EuclideanSpace ℝ (Fin 3) → standardHandlebodies [0] :=
    fun q => ⟨squeeze q, squeeze_mem q⟩
  have hκ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ κ := fun x => by
    have h1 := hsq.contMDiff.contMDiffAt (x := x)
    rw [contMDiffAt_iff_target] at h1 ⊢
    exact ⟨Topology.IsInducing.subtypeVal.continuousAt_iff.2 h1.1, h1.2⟩
  have hg : ∀ q, MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun u : standardHandlebodies [0] => unsqueeze u) (κ q) := by
    intro q
    obtain ⟨hd, h1, h2⟩ := (mem_genus_zero_iff _).1 (squeeze_mem q)
    have hd' : DifferentiableAt ℝ unsqueeze (squeeze q) := by
      refine differentiableAt_euclidean.2 fun i => ?_
      have hc : ∀ j : Fin 3, DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin 3) => p j)
          (squeeze q) := fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt
      have hpos : (4 : ℝ) - (squeeze q 0 ^ 2 + squeeze q 1 ^ 2) ≠ 0 := by linarith
      have hr : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin 3) =>
          √(4 - (p 0 ^ 2 + p 1 ^ 2))) (squeeze q) :=
        DifferentiableAt.sqrt
          ((differentiableAt_const (4 : ℝ)).sub (((hc 0).pow 2).add ((hc 1).pow 2))) hpos
      have hne : √(4 - (squeeze q 0 ^ 2 + squeeze q 1 ^ 2)) ≠ 0 :=
        (Real.sqrt_pos.2 (by linarith)).ne'
      fin_cases i
      · show DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin 3) =>
          p 0 / √(4 - (p 0 ^ 2 + p 1 ^ 2))) (squeeze q)
        simp only [div_eq_mul_inv]
        exact (hc 0).fun_mul (hr.fun_inv hne)
      · show DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin 3) =>
          p 1 / √(4 - (p 0 ^ 2 + p 1 ^ 2))) (squeeze q)
        simp only [div_eq_mul_inv]
        exact (hc 1).fun_mul (hr.fun_inv hne)
      · refine DifferentiableAt.comp (g := Real.tan) _ ?_
          ((differentiableAt_const _).mul ((hc 2).sub (differentiableAt_const _)))
        refine Real.differentiableAt_tan.2 (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne' <;>
          nlinarith [Real.pi_pos]
    exact MDifferentiableAt.comp (g := unsqueeze) (κ q) hd'.mdifferentiableAt
      ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) (κ q))
  have hrange : range κ = univ := eq_univ_of_forall fun u =>
    ⟨unsqueeze u, Subtype.ext (squeeze_unsqueeze u.2)⟩
  obtain ⟨x, rfl⟩ := toSpace_surjective v
  induction x using SkeinModule.induction_on with
  | hadd a b ha hb =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨d, hd⟩ := hb
    exact ⟨c + d, by rw [map_add, hc, hd, add_smul]⟩
  | hsmul r a ha =>
    obtain ⟨c, hc⟩ := ha
    exact ⟨r * c, by rw [map_smul, hc, mul_smul]⟩
  | hmk L =>
    obtain ⟨c, hc⟩ := SkeinModule.exists_smul_mk_of_leftInverse (standardHandlebodies [0]) R A
      hκ hg unsqueeze_squeeze (K := L) (S := ∅)
      (by rw [hrange, inter_univ]; exact L.isCompact_coe.isClosed)
      (by rw [hrange, sdiff_univ, FramedLink.coe_empty])
    exact ⟨c, (congrArg toSpace hc).trans (map_smul _ c _)⟩

/-! ### Genus one -/

/-- Test helper: the longitude band of the flat annulus about the hole, at height `1/4`. -/
def longitudeBand (_ : Fin 1) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  heightBand (fun p => Complex.orthonormalBasisOneI.repr
    (PlanarAnnuli.annulusBand 3 (11 / 8) (13 / 8) p)) (fun _ => 1 / 4) p

/-- Test helper: the upright inclusion of the plane `y = 0`. -/
def uprightPlane : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => !₂[z.re, 0, z.im]
      map_add' := fun z w => by ext i; fin_cases i <;> simp
      map_smul' := fun r z => by ext i; fin_cases i <;> simp }

/-- Test helper: the band of the ring through the hole. -/
def ringBand (_ : Fin 1) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  uprightPlane (PlanarAnnuli.annulusBand (9 / 2) (23 / 20) (5 / 4) p)

/-- Test helper: the plane annulus of the longitude. -/
theorem isBandFamily_plane : IsBandFamily 𝓘(ℝ, E2) fun (_ : Fin 1) p =>
    Complex.orthonormalBasisOneI.repr (PlanarAnnuli.annulusBand 3 (11 / 8) (13 / 8) p) := by
  set e : ℂ ≃L[ℝ] E2 := Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv with he
  exact (PlanarAnnuli.isBandFamily_annuli (n := 1) (c := fun _ => 3) (ρ₁ := fun _ => 11 / 8)
    (ρ₂ := fun _ => 13 / 8) (fun _ => by norm_num) (fun _ => by norm_num)
    fun _ _ _ _ _ _ _ => Subsingleton.elim _ _).comp_of_injOn (f := e) e.contDiff.contMDiff
      e.injective.injOn (fun x _ => by rw [mfderiv_eq_fderiv, e.fderiv]; exact e.injective)
      fun _ _ => BoundarylessManifold.isInteriorPoint

/-- Test helper: the ring is a band family. -/
theorem isBandFamily_ringBand : IsBandFamily (𝓡 3) ringBand := by
  have hinj : Function.Injective uprightPlane := fun z w h => by
    have h' : (!₂[z.re, 0, z.im] : EuclideanSpace ℝ (Fin 3)) = !₂[w.re, 0, w.im] := h
    exact Complex.ext (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h')
      (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h')
  exact (PlanarAnnuli.isBandFamily_annuli (n := 1) (c := fun _ => 9 / 2) (ρ₁ := fun _ => 23 / 20)
    (ρ₂ := fun _ => 5 / 4) (fun _ => by norm_num) (fun _ => by norm_num)
    fun _ _ _ _ _ _ _ => Subsingleton.elim _ _).comp_of_injOn (J := 𝓡 3)
      uprightPlane.contDiff.contMDiff hinj.injOn
      (fun x _ => by rw [mfderiv_eq_fderiv, uprightPlane.fderiv]; exact hinj)
      fun _ _ => BoundarylessManifold.isInteriorPoint

/-- Test helper: the longitude lies in the handlebody of genus one. -/
theorem longitudeBand_mem (i : Fin 1) (s t : ℝ) (ht : |t| ≤ 1) :
    longitudeBand i (s, t) ∈ standardHandlebodies [1] := by
  set w := PlanarAnnuli.annulusBand 3 (11 / 8) (13 / 8) (s, t) with hw
  have hr := PlanarAnnuli.radius_mem ht (show (11 / 8 : ℝ) ≤ 13 / 8 by norm_num)
  have hn : 11 / 8 ≤ ‖w - 3‖ ∧ ‖w - 3‖ ≤ 13 / 8 := by
    rw [hw, PlanarAnnuli.norm_annulusBand_sub, abs_of_pos (lt_of_lt_of_le (by norm_num) hr.1)]
    exact hr
  have he : spacePlaneCoord (longitudeBand i (s, t)) = w := by
    apply Complex.ext <;> simp [spacePlaneCoord, longitudeBand, hw]
  refine ⟨⟨0, Nat.one_pos⟩, ⟨?_, ?_⟩, ?_, fun j => ?_⟩
  · simp [longitudeBand, heightBand]
  · simp [longitudeBand, heightBand]
    norm_num
  · rw [he]
    have h3 := norm_le_norm_add_norm_sub' w (3 : ℂ)
    norm_num at h3 ⊢
    linarith [hn.2]
  · rw [show (j : ℕ) = 0 from Nat.lt_one_iff.1 j.2, he]
    norm_num
    linarith [hn.1]

/-- Test helper: the ring misses the handlebody of genus one. -/
theorem ringBand_notMem (i : Fin 1) (s t : ℝ) (ht : |t| ≤ 1) :
    ringBand i (s, t) ∉ standardHandlebodies [1] := by
  set z := PlanarAnnuli.annulusBand (9 / 2) (23 / 20) (5 / 4) (s, t) with hz
  have hr := PlanarAnnuli.radius_mem ht (show (23 / 20 : ℝ) ≤ 5 / 4 by norm_num)
  have hn : 23 / 20 ≤ ‖z - 9 / 2‖ ∧ ‖z - 9 / 2‖ ≤ 5 / 4 := by
    rw [hz, PlanarAnnuli.norm_annulusBand_sub, abs_of_pos (lt_of_lt_of_le (by norm_num) hr.1)]
    exact hr
  rintro ⟨k, ⟨h0, h1⟩, hd, hj⟩
  have hk : k = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 k.2)
  subst hk
  have hj' := hj ⟨0, Nat.one_pos⟩
  have he : spacePlaneCoord (ringBand i (s, t)) = (z.re : ℂ) := by
    apply Complex.ext <;> simp [spacePlaneCoord, ringBand, uprightPlane, hz]
  rw [he] at hd hj'
  rw [Complex.norm_real, Real.norm_eq_abs] at hd
  rw [show (z.re : ℂ) - 3 * (((0 : ℕ) : ℂ) + 1) = ((z.re - 3 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs] at hj'
  simp [ringBand, uprightPlane, ← hz] at h0 h1 hd
  obtain ⟨hn1, hn2⟩ := hn
  have hsq : (z.re - 9 / 2) ^ 2 + z.im ^ 2 = ‖z - 9 / 2‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  rw [abs_lt] at hd
  rcases le_or_gt z.re (9 / 2) with hle | hle
  · rw [lt_abs] at hj'
    rcases hj' with h | h <;> nlinarith
  · nlinarith

/-- Test helper: the value of the pairing of the longitude with the ring, and of each alone. -/
theorem bracket_values (K L V : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (hK : (K : Set (EuclideanSpace ℝ (Fin 3))) = bandSet longitudeBand ∪ bandSet ringBand)
    (hL : (L : Set (EuclideanSpace ℝ (Fin 3))) = bandSet longitudeBand)
    (hV : (V : Set (EuclideanSpace ℝ (Fin 3))) = bandSet ringBand) :
    K.bracket A = (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) *
        (-(A : R) ^ 4 - ((A⁻¹ : Rˣ) : R) ^ 4) ∧
      L.bracket A = -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2 ∧
      V.bracket A = -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2 := by
  have hplane : ∀ p, ringBand 0 p 1 = 0 := fun p => by simp [ringBand, uprightPlane]
  have hcore : ∀ s, ringBand 0 (s, 0) =
      !₂[9 / 2 + 6 / 5 * Real.cos (2 * Real.pi * s), (0 : ℝ),
        1 * (6 / 5 * Real.sin (2 * Real.pi * s))] := by
    intro s
    ext i
    fin_cases i <;> simp [ringBand, uprightPlane, PlanarAnnuli.annulusBand, PlanarAnnuli.radius,
      CircleBand.curve, Complex.exp_re, Complex.exp_im] <;> ring_nf <;> simp
  have hξ : ∀ X : ℝ, 0 < deriv (fun X : ℝ => 9 / 2 + X) X := fun X => by simp
  refine ⟨?_, ?_, ?_⟩
  · have hb : IsBandFamily (𝓡 3) (Fin.append longitudeBand ringBand) := by
      refine (isBandFamily_heightBand isBandFamily_plane (fun _ => contDiff_const)
        (fun _ _ _ => rfl)).append isBandFamily_ringBand ?_
      refine disjoint_left.2 ?_
      rintro q ⟨i, s, t, ht, rfl⟩ ⟨i', s', t', ht', e⟩
      exact ringBand_notMem i' s' t' ht' (e ▸ longitudeBand_mem i s t ht)
    have h := FramedLink.bracket_eq_of_clasp (n := 1) (k := 1) A (b := Fin.append longitudeBand
      ringBand) hb (by rw [hK, bandSet_append]) isBandFamily_plane
      (fun _ => contDiff_const) (fun _ _ _ => rfl)
      (fun i p => by
        rw [show Fin.castSucc i = Fin.castAdd 1 i from rfl, Fin.append_left]
        rfl)
      (ξ := fun X => 9 / 2 + X) (μ := fun _ => 1) (I := univ) (ρ := 6 / 5) (y₀ := 0)
      (by norm_num) isOpen_univ (subset_univ _) (by fun_prop) contDiffOn_const
      (fun X _ => hξ X) (fun _ _ => one_pos)
      (fun p => by rw [show Fin.last 1 = Fin.natAdd 1 (0 : Fin 1) from rfl, Fin.append_right]
                   exact hplane p)
      (fun s => by rw [show Fin.last 1 = Fin.natAdd 1 (0 : Fin 1) from rfl, Fin.append_right]
                   exact hcore s)
      ?_ (η := 1 / 100) (M := 1) (by norm_num) zero_le_one
      (st := id) (f := fun _ y => 3 + 1 * √((3 / 2 : ℝ) ^ 2 - (y - 0) ^ 2)) (ε := fun _ => 1)
      ?_ (by norm_num)
    · simpa using h
    · intro i s hy X hX hx
      simp [PlanarAnnuli.annulusBand, PlanarAnnuli.radius, CircleBand.curve, Complex.exp_re,
        Complex.exp_im] at hx hy
      have hR : (3 : ℝ) + 3 / 2 * Real.cos (2 * Real.pi * s) = 9 / 2 + X := by
        rw [← hx]; ring
      have hc : Real.cos (2 * Real.pi * s) = 1 ∨ Real.cos (2 * Real.pi * s) = -1 := by
        have := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
        have hs : Real.sin (2 * Real.pi * s) = 0 := by
          rcases hy with h | h
          · norm_num at h
          · exact h
        rw [hs] at this
        have : (Real.cos (2 * Real.pi * s) - 1) * (Real.cos (2 * Real.pi * s) + 1) = 0 := by
          linarith
        rcases mul_eq_zero.1 this with h | h
        · left; linarith
        · right; linarith
      have hX0 : X = 0 := by
        rcases hc with h | h <;> rw [h] at hR
        · linarith
        · linarith [hX.1]
      rw [hX0, one_mul, show ((6 : ℝ) / 5) ^ 2 - 0 ^ 2 = (6 / 5) ^ 2 by ring,
        Real.sqrt_sq (by norm_num)]
      norm_num
    · have hpos := Diagram.ClaspPosition.isStrandPosition_circles (n := 1) (k := 1)
        (a := fun _ => (3 : ℝ)) (R := fun _ => (3 / 2 : ℝ)) (x₁ := 9 / 2 + -(6 / 5))
        (x₂ := 9 / 2 + 6 / 5) (y₀ := 0) (η := 1 / 100) (st := id) (σ := fun _ => 1)
        (by norm_num) (fun _ => by norm_num) Function.injective_id (fun _ => Or.inl rfl)
        (fun _ => by norm_num)
        (fun i σ' hσ h1 h2 => ⟨i, rfl, by
          rcases hσ with rfl | rfl
          · rfl
          · norm_num at h1⟩)
        (fun j j' hjj => absurd hjj (by simp [Subsingleton.elim j j']))
      have hX : (fun (i : Fin 1) (s : ℝ) => (Complex.orthonormalBasisOneI.repr
          (PlanarAnnuli.annulusBand 3 (11 / 8) (13 / 8) (s, 0))) 0) =
          fun _ s => 3 + 3 / 2 * Real.cos (2 * Real.pi * s) := by
        funext i s
        simp [PlanarAnnuli.annulusBand, PlanarAnnuli.radius, CircleBand.curve, Complex.exp_re]
        ring_nf
        simp
      have hY : (fun (i : Fin 1) (s : ℝ) => (Complex.orthonormalBasisOneI.repr
          (PlanarAnnuli.annulusBand 3 (11 / 8) (13 / 8) (s, 0))) 1) =
          fun _ s => 0 + 3 / 2 * Real.sin (2 * Real.pi * s) := by
        funext i s
        simp [PlanarAnnuli.annulusBand, PlanarAnnuli.radius, CircleBand.curve, Complex.exp_im]
        ring_nf
        simp
      rw [hX, hY]
      exact hpos
  · have h := FramedLink.bracket_eq_of_heightBand A isBandFamily_plane
      (h := fun _ _ => (1 / 4 : ℝ)) (fun _ => contDiff_const) (fun _ _ _ => rfl) (K := L)
      (by rw [hL]; rfl)
    simpa using h
  · have h := FramedLink.bracket_eq_of_clasp (n := 0) (k := 0) A (b := ringBand)
      isBandFamily_ringBand hV (β := fun i => i.elim0) (h := fun i => i.elim0)
      ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
      (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
      (ξ := fun X => 9 / 2 + X) (μ := fun _ => 1) (I := univ) (ρ := 6 / 5) (y₀ := 0)
      (by norm_num) isOpen_univ (subset_univ _) (by fun_prop) contDiffOn_const
      (fun X _ => hξ X) (fun _ _ => one_pos) (fun p => hplane p) (fun s => hcore s)
      (fun i => i.elim0) (η := 1 / 100) (M := 1) (by norm_num) zero_le_one
      (st := fun j => j.elim0) (f := fun j => j.elim0) (ε := fun j => j.elim0)
      ⟨fun j => j.elim0, fun i => i.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
        fun y _ j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩ (by norm_num)
    simpa using h

/-- At `A = 2` over `ℚ` the state space of genus one is more than a line: the vector of the
longitude is no multiple of the vector of the empty link. -/
theorem exists_ofLink_notMem_line :
    ∃ L : FramedLink (𝓡 3) (standardHandlebodies [1]),
      ∀ c : ℚ, StandardStateSpace.ofLink ℚ (Units.mk0 2 two_ne_zero) L ≠
        c • StandardStateSpace.ofLink ℚ (Units.mk0 2 two_ne_zero)
          (∅ : FramedLink (𝓡 3) (standardHandlebodies [1])) := by
  obtain ⟨b, hb, hbv⟩ := (isBandFamily_heightBand isBandFamily_plane
    (h := fun _ _ => (1 / 4 : ℝ)) (fun _ => contDiff_const) (fun _ _ _ => rfl)).exists_opens
      (U := standardHandlebodies [1]) longitudeBand_mem
  set L : FramedLink (𝓡 3) (standardHandlebodies [1]) := ⟨bandSet b, 1, b, hb, rfl⟩
  set V : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
    ⟨bandSet ringBand, 1, ringBand, isBandFamily_ringBand, rfl⟩
  have hVd : Disjoint (standardHandlebodies [1] : Set (EuclideanSpace ℝ (Fin 3)))
      (V : Set (EuclideanSpace ℝ (Fin 3))) := by
    refine disjoint_left.2 ?_
    rintro q hq ⟨i, s, t, ht, rfl⟩
    exact ringBand_notMem i s t ht hq
  have hLv : ((L.map Subtype.val : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
      Set (EuclideanSpace ℝ (Fin 3))) = bandSet longitudeBand := by
    rw [FramedLink.coe_map contMDiff_subtype_val Subtype.val_injective preserves_subtype_val]
    exact image_val_bandSet hbv
  have hK : (((L.map Subtype.val).union V : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
      Set (EuclideanSpace ℝ (Fin 3))) = bandSet longitudeBand ∪ bandSet ringBand := by
    rw [FramedLink.coe_map_union contMDiff_subtype_val Subtype.val_injective preserves_subtype_val
      L (by rwa [Subtype.range_coe])]
    exact congrArg (· ∪ bandSet ringBand) (image_val_bandSet hbv)
  obtain ⟨eK, eL, eV⟩ := bracket_values (A := Units.mk0 (2 : ℚ) two_ne_zero) _ _ V hK hLv rfl
  refine ⟨L, fun c hc => ?_⟩
  have h0 := congrArg (SkeinModule.bracketEquiv _) ((eq_smul_ofLink_iff c L ∅).1 hc ∅ (by simp))
  have h1 := congrArg (SkeinModule.bracketEquiv _) ((eq_smul_ofLink_iff c L ∅).1 hc V hVd)
  rw [map_smul, SkeinModule.bracketEquiv_mk, SkeinModule.bracketEquiv_mk, map_empty_union,
    FramedLink.bracket_empty, FramedLink.union_empty, eL] at h0
  rw [map_smul, SkeinModule.bracketEquiv_mk, SkeinModule.bracketEquiv_mk, map_empty_union, eK,
    eV] at h1
  simp only [smul_eq_mul, mul_one] at h0 h1
  rw [← h0] at h1
  norm_num at h1

/-! ### The torus -/

/-- Test helper: some operator puts a longitude on top of every link of the handlebody of genus
one. -/
theorem exists_longitude_operator_torus (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ T : Module.End R (StandardStateSpace [1] R A), ∀ k j L W,
      IsLongitudeAddition (genera := [1]) k j L W →
        T (StandardStateSpace.ofLink R A L) = StandardStateSpace.ofLink R A W := by
  obtain ⟨T, hT⟩ := exists_longitude_operator [1] R A ⟨0, Nat.one_pos⟩ ⟨0, Nat.one_pos⟩
  refine ⟨T, fun k j L W h => ?_⟩
  obtain rfl : k = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 k.2)
  obtain rfl : j = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 j.2)
  exact hT L W h

/-- **The pairing of the torus.**  A second copy `θ` of the handlebody, outside it, gives a bilinear
form `B`, the bracket of the union of a link with one of the second copy.  The form is not
degenerate, and the vectors `v_n = S_n(T) ∅`, where `T` puts a longitude on top of every link, have
the values `(v_m, v_n) = (-1)^(m+n) [(m+1)(n+1)]` of the Hopf link. -/
theorem exists_pairing (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ (θ : standardHandlebodies [1] → EuclideanSpace ℝ (Fin 3))
      (B : StandardStateSpace [1] R A →ₗ[R] StandardStateSpace [1] R A →ₗ[R] R)
      (T : Module.End R (StandardStateSpace [1] R A)),
      (ContMDiff (𝓡 3) (𝓡 3) ∞ θ ∧ Function.Injective θ ∧
        (standardHandlebodiesOrientation [1]).Preserves (Manifold.Orientation.euclidean 3) θ ∧
          Disjoint (standardHandlebodies [1] : Set (EuclideanSpace ℝ (Fin 3))) (range θ)) ∧
      (∀ L L', B (StandardStateSpace.ofLink R A L) (StandardStateSpace.ofLink R A L') •
          SkeinModule.mk (Manifold.Orientation.euclidean 3) R A ∅ =
        SkeinModule.mk (Manifold.Orientation.euclidean 3) R A
          ((L.map Subtype.val).union (L'.map θ))) ∧
      LinearMap.ker B = ⊥ ∧
      (∀ k j L W, IsLongitudeAddition k j L W →
        T (StandardStateSpace.ofLink R A L) = StandardStateSpace.ofLink R A W) ∧
      ∀ m n : ℕ, ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) *
        B (aeval T (Chebyshev.S R m) (StandardStateSpace.ofLink R A ∅))
          (aeval T (Chebyshev.S R n) (StandardStateSpace.ofLink R A ∅)) =
            (-1) ^ (m + n) * ((A : R) ^ (2 * ((m + 1) * (n + 1))) -
              ((A⁻¹ : Rˣ) : R) ^ (2 * ((m + 1) * (n + 1)))) := by
  obtain ⟨θ, B, hθ, hB, hk, h⟩ := StandardTorus.exists_hopfPairing R A
  obtain ⟨T, hT⟩ := exists_longitude_operator_torus R A
  exact ⟨θ, B, T, hθ, hB, hk, hT, h ⟨0, Nat.one_pos⟩ ⟨0, Nat.one_pos⟩ T (hT _ _)⟩

/-- **The space of the torus** where `A²` has the odd order `N ≥ 3`, as for `A` of order `N`.  Some
operator `T` puts a longitude on top of every link.  The vectors `v_n = S_n(T) ∅` with
`n ≤ (N - 3) / 2` form a basis, `v_(N-1) = 0`, `v_(N-2-n) = v_n`, and `T_N(T) = -2`. -/
theorem exists_basis_torus {K : Type*} [Field K] {A : Kˣ} {N : ℕ} (hN : Odd N) (h3 : 3 ≤ N)
    (hA : IsPrimitiveRoot ((A : K) ^ 2) N) :
    ∃ (T : Module.End K (StandardStateSpace [1] K A)) (v : ℤ → StandardStateSpace [1] K A),
      (∀ k j L W, IsLongitudeAddition k j L W →
        T (StandardStateSpace.ofLink K A L) = StandardStateSpace.ofLink K A W) ∧
      (∀ n, v n = aeval T (Chebyshev.S K n) (StandardStateSpace.ofLink K A ∅)) ∧
      (∃ b : Module.Basis (Fin ((N - 1) / 2)) K (StandardStateSpace [1] K A),
        ∀ i, b i = v (i : ℕ)) ∧
      v (N - 1) = 0 ∧ (∀ n, v (N - 2 - n) = v n) ∧ aeval T (Chebyshev.C K N) = -2 := by
  obtain ⟨s, hl, hb⟩ := WRT.Clifford.exists_splitting
  obtain ⟨T, hT⟩ := exists_longitude_operator_torus K A
  obtain ⟨ψ, Θ, -, hΘ, hop⟩ := StandardTorus.exists_linearEquiv K A hl hb
  have h := hop ⟨0, Nat.one_pos⟩ ⟨0, Nat.one_pos⟩ T (hT _ _)
  have h0 : Θ (WRT.BHMVSpace.ofLink s K A ∅) = StandardStateSpace.ofLink K A ∅ := by
    rw [hΘ, FramedLink.map_empty]
  obtain ⟨ρ, hρ⟩ := s.exists_algHom_skeinOperator K A
  have hv (n : ℤ) : Θ (CliffordTorus.colour s A n) =
      aeval T (Chebyshev.S K n) (StandardStateSpace.ofLink K A ∅) := by
    rw [← h0, ← Θ.map_aeval_apply h, CliffordTorus.colour, ← hρ, ← hρ, ← aeval_algHom_apply]
  obtain ⟨b, hb'⟩ := Checks.TorusSpace.exists_basis s hN h3 hA hl hb
  exact ⟨T, fun n => Θ (CliffordTorus.colour s A n), hT, hv,
    ⟨b.map Θ, fun i => (b.map_apply Θ i).trans (congrArg Θ (hb' i))⟩,
    (congrArg Θ (Checks.TorusSpace.colour_sub_one s hN h3 hA hl hb)).trans (map_zero Θ),
    fun n => congrArg Θ (Checks.TorusSpace.colour_sub_two_sub s hN h3 hA hl hb n),
    (Θ.aeval_eq_neg_ofNat_iff h _ 2).1 (Checks.TorusSpace.aeval_C_longitude s hN h3 hA hl hb)⟩

/-- The dimension of the space of the torus where `A²` has the order `p ≥ 3`. -/
theorem finrank_torus {K : Type*} [Field K] {A : Kˣ} {p : ℕ} (hp : 3 ≤ p)
    (hA : IsPrimitiveRoot ((A : K) ^ 2) p) :
    Module.finrank K (StandardStateSpace [1] K A) = (p - 1) / 2 := by
  obtain ⟨s, hl, hb⟩ := WRT.Clifford.exists_splitting
  obtain ⟨-, Θ, -⟩ := StandardTorus.exists_linearEquiv K A hl hb
  exact Θ.finrank_eq.symm.trans (TorusLevels.finrank_eq s hl hb hp hA)

/-- Where `A` is no root of unity, the space of the torus has infinite dimension. -/
theorem not_finite_torus {K : Type*} [Field K] {A : Kˣ} (hA : ∀ m, 0 < m → (A : K) ^ m ≠ 1) :
    ¬ Module.Finite K (StandardStateSpace [1] K A) := fun _ => by
  obtain ⟨s, hl, hb⟩ := WRT.Clifford.exists_splitting
  obtain ⟨-, Θ, -⟩ := StandardTorus.exists_linearEquiv K A hl hb
  exact TorusLevels.not_finite s hl hb hA (Module.Finite.equiv Θ.symm)

end StandardStateSpaceSanity

end Export

end
