/-
The doubles of one and of two flat discs.
-/
import Canon.Lemmas.DefectTQFT.FRS.ArcPairs
import Canon.DefectTQFT.FRS.Double
import Canon.Lemmas.DefectTQFT.FRS.FlatSheets
import Canon.Lemmas.DefectTQFT.FRS.PositiveFrames
import Canon.Lemmas.DefectTQFT.FRS.RoundCut
import Mathlib.Data.Real.Sign

/-!
# The doubles of flat discs

The round sphere lies over the flat disc by `(x, y, z) ↦ (x, z)` at the height `y`; with points at
the poles it is the double of the disc with insertions at its top and bottom. Two spheres are the
double of two discs, and their hemispheres around new poles form a pair of caps.

## Main definitions

* `DefectTQFT.FlatDisc.flatDouble`: the double of one disc.
* `DefectTQFT.FlatDisc.flatsDouble`: the double of two discs.
* `DefectTQFT.FlatDisc.flatPairs colour coupon`: the pair of caps in the latter.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory MonObj BordismB DGGPR Set AlgebraicTopology
open DefectTQFT.FRS DefectTQFT.RoundSphere DefectTQFT.RoundSheets

noncomputable section

universe w v u

namespace DefectTQFT.FlatDisc

/-- The projection of space to the plane `y = 0`. -/
def planeLin : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))

/-- The coordinate `y` of space. -/
def sideLin : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

theorem planeLin_mem (s : S2) : planeLin (spacePoint s) ∈ disc := by
  have h := sqLength_spacePoint s
  show (spacePoint s).1 ^ 2 + (spacePoint s).2.2 ^ 2 ≤ 1
  simp only [sqLength] at h
  nlinarith [sq_nonneg (spacePoint s).2.1]

/-- The point of the disc under a point of the sphere. -/
def flatProj (s : S2) : Carrier :=
  flatPt (planeLin (spacePoint s))

/-- The height of a point of the sphere over the disc. -/
def flatSide (s : S2) : ℝ :=
  sideLin (spacePoint s)

theorem flatCoord_flatProj (s : S2) : flatCoord (flatProj s) = planeLin (spacePoint s) :=
  flatCoord_flatPt (planeLin_mem s)

theorem contMDiff_flatProj : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ flatProj :=
  contMDiffOn_flatPt.comp_contMDiff (planeLin.contMDiff.comp contMDiff_spacePoint) planeLin_mem

theorem contMDiff_flatSide : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ flatSide :=
  sideLin.contMDiff.comp contMDiff_spacePoint

/-- The differential of the inclusion of the sphere in space. -/
def spaceRate (s : S2) (v : TangentSpace (𝓡 2) s) : ℝ × ℝ × ℝ :=
  mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) spacePoint s v

theorem toE3_spaceRate (s : S2) (v : TangentSpace (𝓡 2) s) :
    toE3 (spaceRate s v) = CGP.spaceVector s v := by
  have h := mfderiv_comp_apply s toE3.differentiableAt.mdifferentiableAt
    (contMDiff_spacePoint.mdifferentiable (by simp) s) v
  rw [mfderiv_eq_fderiv, toE3.fderiv] at h
  refine h.symm.trans ?_
  rw [show (toE3 ∘ spacePoint) = fun x : S2 => (x.1 : EuclideanSpace ℝ (Fin 3)) from
    funext toE3_spacePoint]
  rfl

theorem spaceRate_ofSpace {q v : ℝ × ℝ × ℝ} (hq : sqLength q = 1)
    (hv : q.1 * v.1 + q.2.1 * v.2.1 + q.2.2 * v.2.2 = 0) :
    spaceRate (ofSpace q) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ofSpace q v) = v := by
  refine toE3_injective ((toE3_spaceRate _ _).trans ?_)
  rw [spaceVector_mfderiv_ofSpace (hq.symm ▸ one_pos), hv, hq]
  simp

theorem flatDeriv_flatProj (s : S2) (v : TangentSpace (𝓡 2) s) :
    flatDeriv (mfderiv (𝓡 2) (𝓡∂ 2) flatProj s v) = planeLin (spaceRate s v) := by
  have h1 := mfderiv_comp_apply s (contMDiff_flatCoord.mdifferentiable (by simp) _)
    (contMDiff_flatProj.mdifferentiable (by simp) s) v
  have h2 := mfderiv_comp_apply s planeLin.differentiableAt.mdifferentiableAt
    (contMDiff_spacePoint.mdifferentiable (by simp) s) v
  rw [mfderiv_eq_fderiv, planeLin.fderiv] at h2
  rw [show flatCoord ∘ flatProj = planeLin ∘ spacePoint from funext flatCoord_flatProj] at h1
  exact h1.symm.trans h2

theorem rateAlong_flatSide (s : S2) (v : TangentSpace (𝓡 2) s) :
    rateAlong flatSide s v = sideLin (spaceRate s v) := by
  have h2 := mfderiv_comp_apply s sideLin.differentiableAt.mdifferentiableAt
    (contMDiff_spacePoint.mdifferentiable (by simp) s) v
  rw [mfderiv_eq_fderiv, sideLin.fderiv] at h2
  exact h2

/-- The sphere over the disc. -/
def flatIncl : C(S2, Carrier × ℝ) where
  toFun s := (flatProj s, flatSide s)
  continuous_toFun := contMDiff_flatProj.continuous.prodMk contMDiff_flatSide.continuous

theorem contMDiff_flatIncl : ContMDiff (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ flatIncl :=
  contMDiff_flatProj.prodMk contMDiff_flatSide

theorem injective_flatIncl : Function.Injective flatIncl := fun s t h => by
  have h1 : planeLin (spacePoint s) = planeLin (spacePoint t) :=
    (flatCoord_flatProj s).symm.trans
      ((congrArg (fun z : Carrier × ℝ => flatCoord z.1) h).trans (flatCoord_flatProj t))
  have h2 : flatSide s = flatSide t := congrArg Prod.snd h
  rw [← ofSpace_spacePoint s, ← ofSpace_spacePoint t]
  congr 1
  simp only [planeLin, flatSide, sideLin] at h1 h2
  simp at h1 h2
  exact Prod.ext h1.1 (Prod.ext h2 h1.2)

theorem injective_mfderiv_flatIncl (s : S2) :
    Function.Injective (mfderiv (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) flatIncl s) := by
  intro v w h
  have hd := contMDiff_flatIncl.mdifferentiable (by simp) s
  have e1 : mfderiv (𝓡 2) (𝓡∂ 2) flatProj s v = mfderiv (𝓡 2) (𝓡∂ 2) flatProj s w := by
    change mfderiv (𝓡 2) (𝓡∂ 2) (Prod.fst ∘ flatIncl) s v =
      mfderiv (𝓡 2) (𝓡∂ 2) (Prod.fst ∘ flatIncl) s w
    rw [mfderiv_comp s mdifferentiableAt_fst hd, mfderiv_fst]
    exact congrArg Prod.fst h
  have e2 : rateAlong flatSide s v = rateAlong flatSide s w := by
    change mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (Prod.snd ∘ flatIncl) s v =
      mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (Prod.snd ∘ flatIncl) s w
    rw [mfderiv_comp s mdifferentiableAt_snd hd, mfderiv_snd]
    exact congrArg Prod.snd h
  have e3 := congrArg flatDeriv e1
  rw [flatDeriv_flatProj, flatDeriv_flatProj] at e3
  rw [rateAlong_flatSide, rateAlong_flatSide] at e2
  refine CGP.spaceVector_injective s ?_
  rw [← toE3_spaceRate, ← toE3_spaceRate]
  congr 1
  simp only [planeLin, sideLin] at e3 e2
  simp at e3 e2
  exact Prod.ext e3.1 (Prod.ext e2 e3.2)

/-- The equation of the circle. -/
def flatHeight (x : Carrier) : ℝ :=
  1 - (flatCoord x).1 ^ 2 - (flatCoord x).2 ^ 2

theorem isBoundaryDefining_flatHeight : IsBoundaryDefining flatHeight where
  contMDiff := (show ContDiff ℝ ∞ fun p : ℝ × ℝ => 1 - p.1 ^ 2 - p.2 ^ 2 by fun_prop).contMDiff.comp
    contMDiff_flatCoord
  nonneg x := by
    have h : (flatCoord x).1 ^ 2 + (flatCoord x).2 ^ 2 ≤ 1 := flatCoord_mem x
    rw [flatHeight]
    linarith
  eq_zero_iff x := by
    rw [mem_boundary_iff, flatHeight]
    constructor <;> intro h <;> linarith
  mfderiv_ne_zero x hx h := by
    obtain ⟨n, -, hn⟩ := exists_inward hx
    have hq := (mem_boundary_iff x).1 hx
    let g : ℝ × ℝ → ℝ := fun p => 1 - p.1 ^ 2 - p.2 ^ 2
    obtain ⟨L, hL, hLv⟩ : ∃ L : (ℝ × ℝ) →L[ℝ] ℝ, HasFDerivAt g L (flatCoord x) ∧
        L (-flatCoord x) = 2 := by
      have h1 : HasFDerivAt (fun r : ℝ × ℝ => r.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (flatCoord x) :=
        hasFDerivAt_fst
      have h2 : HasFDerivAt (fun r : ℝ × ℝ => r.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (flatCoord x) :=
        hasFDerivAt_snd
      refine ⟨_, ((h1.pow 2).const_sub 1).sub (h2.pow 2), ?_⟩
      simp
      linarith
    have hc := mfderiv_comp_apply x (g := g) hL.differentiableAt.mdifferentiableAt
      (contMDiff_flatCoord.mdifferentiable (by simp) x) n
    rw [mfderiv_eq_fderiv, hL.fderiv] at hc
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) flatHeight x n : ℝ) := ⟨_, rfl⟩
    have h2 : r = 2 := hr.trans (hc.trans ((congrArg L hn).trans hLv))
    rw [h] at hr
    exact absurd (h2.symm.trans hr) (two_ne_zero (α := ℝ))

theorem range_flatIncl : range flatIncl = {z : Carrier × ℝ | z.2 ^ 2 = flatHeight z.1} := by
  ext ⟨x, t⟩
  constructor
  · rintro ⟨s, hs⟩
    rw [← hs]
    have h := sqLength_spacePoint s
    show flatSide s ^ 2 = 1 - (flatCoord (flatProj s)).1 ^ 2 - (flatCoord (flatProj s)).2 ^ 2
    simp [flatCoord_flatProj, planeLin, flatSide, sideLin, sqLength] at h ⊢
    linarith
  · intro h
    have ht : t ^ 2 = 1 - (flatCoord x).1 ^ 2 - (flatCoord x).2 ^ 2 := h
    have hq : sqLength ((flatCoord x).1, t, (flatCoord x).2) = 1 := by
      simp only [sqLength]
      linarith
    have hs : spacePoint (ofSpace ((flatCoord x).1, t, (flatCoord x).2)) =
        ((flatCoord x).1, t, (flatCoord x).2) :=
      toE3_injective ((toE3_spacePoint _).trans (val_ofSpace_of_sqLength hq))
    refine ⟨ofSpace ((flatCoord x).1, t, (flatCoord x).2), Prod.ext ?_ ?_⟩
    · show flatPt (planeLin (spacePoint _)) = x
      rw [hs]
      exact flatPt_flatCoord x
    · show sideLin (spacePoint _) = t
      rw [hs]
      rfl

theorem spacePoint_ofSpace {q : ℝ × ℝ × ℝ} (hq : sqLength q = 1) : spacePoint (ofSpace q) = q :=
  toE3_injective ((toE3_spacePoint _).trans (val_ofSpace_of_sqLength hq))

theorem orientation_flatProj (s : S2) :
    (0 < flatSide s → (ClosedOrientedManifold.sphere 2).orientation.PreservesAt
      planarDisc.orientation flatProj s) ∧
    (flatSide s < 0 → (ClosedOrientedManifold.sphere 2).orientation.PreservesAt
      (-planarDisc.orientation) flatProj s) := by
  obtain ⟨⟨x, y, z⟩, hq, rfl⟩ : ∃ q, sqLength q = 1 ∧ ofSpace q = s :=
    ⟨_, sqLength_spacePoint s, ofSpace_spacePoint s⟩
  have hside : flatSide (ofSpace (x, y, z)) = y := congrArg sideLin (spacePoint_ofSpace hq)
  have hsum : x ^ 2 + y ^ 2 + z ^ 2 = 1 := hq
  rw [hside]
  have hpair : y ≠ 0 → IsPositivePair planarDisc.orientation (flatProj (ofSpace (x, y, z)))
      (mfderiv (𝓡 2) (𝓡∂ 2) flatProj (ofSpace (x, y, z))
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ofSpace (x, y, z) (1, -(x / y), 0)))
      (mfderiv (𝓡 2) (𝓡∂ 2) flatProj (ofSpace (x, y, z))
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ofSpace (x, y, z) (0, z / y, -1))) := fun hy => by
    rw [isPositivePair_iff, flatDeriv_flatProj, flatDeriv_flatProj,
      spaceRate_ofSpace hq (by simp [mul_div_cancel₀ _ hy]),
      spaceRate_ofSpace hq (by simp [mul_div_cancel₀ _ hy])]
    simp [planeLin]
  constructor <;> intro hy
  · have hdet : RibbonGraphB.det3 (x, y, z) (1, -(x / y), 0) (0, z / y, -1) = 1 / y := by
      simp only [RibbonGraphB.det3]
      field_simp
      linarith
    obtain ⟨hn, b, hb, ho⟩ := positive_basis_ofSpace (hq.symm ▸ one_pos : 0 < sqLength (x, y, z))
      (hdet ▸ one_div_pos.2 hy)
    exact (preservesAt_of_pair (f := flatProj) b ho hb).1 (hpair hy.ne')
  · have hdet : RibbonGraphB.det3 (x, y, z) (0, z / y, -1) (1, -(x / y), 0) = -(1 / y) := by
      rw [show RibbonGraphB.det3 (x, y, z) (0, z / y, -1) (1, -(x / y), 0) =
        -((x ^ 2 + y ^ 2 + z ^ 2) / y) by simp only [RibbonGraphB.det3]; field_simp; ring, hsum]
    obtain ⟨hn, b, hb, ho⟩ := positive_basis_ofSpace (hq.symm ▸ one_pos : 0 < sqLength (x, y, z))
      (hdet ▸ neg_pos.2 (one_div_neg.2 hy))
    exact (preservesAt_of_pair (f := flatProj) b ho hb).2 (hpair hy.ne)

/-- The marked point over an end: where it is and how it is framed. -/
theorem mark_over_end (b : Bool) :
    flatIncl (polePt b) = (rimPath (endAngle b), 0) ∧
      mfderiv (𝓡 2) (𝓡∂ 2) flatProj (polePt b) (poleVec b (0, 1, 0)) = 0 ∧
        0 < rateAlong flatSide (polePt b) (poleVec b (0, 1, 0)) := by
  have hq : sqLength ((0, 0, heightSign b) : ℝ × ℝ × ℝ) = 1 := by
    cases b <;> norm_num [sqLength, heightSign]
  have hp : spacePoint (polePt b) = (0, 0, heightSign b) := by
    rw [polePt_eq_ofSpace, spacePoint_ofSpace hq]
  have hr : spaceRate (polePt b) (poleVec b (0, 1, 0)) = (0, 1 / 2, 0) := by
    refine toE3_injective ((toE3_spaceRate _ _).trans ?_)
    refine (spaceVector_mfderiv_ofSpace (sqLength_polePt_pos b)).trans (congrArg toE3 ?_)
    have h4 : Real.sqrt (sqLength (shifted b (0, 0, heightSign b))) = 2 := by
      rw [show sqLength (shifted b (0, 0, heightSign b)) = 2 ^ 2 by
        cases b <;> norm_num [sqLength, shifted, heightSign]]
      exact Real.sqrt_sq two_pos.le
    rw [h4]
    simp [shifted]
  refine ⟨Prod.ext ?_ ?_, eq_zero_of_flatDeriv ?_, ?_⟩
  · show flatPt (planeLin (spacePoint (polePt b))) = _
    rw [hp]
    exact flatPt_pole b
  · show sideLin (spacePoint (polePt b)) = 0
    rw [hp]
    rfl
  · rw [flatDeriv_flatProj, hr]
    simp [planeLin]
  · rw [rateAlong_flatSide, hr]
    simp [sideLin]

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A]

section One

variable (ms : Bool → Mod C A) {c : Bool → C} (ψ : ∀ b, (ms b).X ⊗ c b ⟶ (ms (!b)).X)
  (hψ : ∀ b, ψ b ∈ boundaryFields k (ms b) (ms (!b)) (c b))

/-- The sphere over the disc is its double. -/
def flatDouble : Double (discPair ms ψ hψ) where
  height := flatHeight
  isBoundaryDefining := isBoundaryDefining_flatHeight
  surface := polarSphere false c
  incl := flatIncl
  contMDiff_incl := contMDiff_flatIncl
  injective_incl := injective_flatIncl
  injective_mfderiv_incl := injective_mfderiv_flatIncl
  range_incl := range_flatIncl
  upper_orientation s h := (orientation_flatProj s).1 h
  lower_orientation s h := (orientation_flatProj s).2 h
  lagrangian_eq := by
    have h : Subsingleton (singularCohomologyB ℝ S2 ℝ 1) :=
      subsingleton_singularCohomology_one_sphere ℝ ℝ (le_refl 2)
    exact SetLike.ext fun a => iff_of_true ((h.elim a 0) ▸ zero_mem _) ((h.elim a 0) ▸ zero_mem _)
  marks_bulk b := b.elim
  marks_bulk_opposite b := b.elim
  marks_bdry b := ⟨poleMark false c b, mem_range_self b, (mark_over_end b).1, rfl, rfl,
    (congrArg (mfderiv (𝓡 2) (𝓡∂ 2) flatProj (polePt b)) (poleVec_eq b _)).symm.trans
      (mark_over_end b).2.1,
    fun _ => lt_of_lt_of_eq (mark_over_end b).2.2
      (congrArg (rateAlong flatSide (polePt b)) (poleVec_eq b _)),
    fun h => absurd (isBoundaryPositive_endVec b) h⟩
  marks_over := by
    rintro _ ⟨b, rfl⟩
    exact Or.inr ⟨b, (congrArg Prod.fst (mark_over_end b).1).symm⟩

end One

section Two

/-- The two spheres over the two discs. -/
def flatsIncl : C(S2 ⊕ S2, (Carrier ⊕ Carrier) × ℝ) where
  toFun := Sum.elim (fun s => (Sum.inl (flatProj s), flatSide s))
    fun s => (Sum.inr (flatProj s), flatSide s)
  continuous_toFun :=
    ((continuous_inl.comp contMDiff_flatProj.continuous).prodMk
      contMDiff_flatSide.continuous).sumElim
      ((continuous_inr.comp contMDiff_flatProj.continuous).prodMk contMDiff_flatSide.continuous)

theorem contMDiff_flatsIncl : ContMDiff (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ flatsIncl :=
  ((ContMDiff.inl.comp contMDiff_flatProj).prodMk contMDiff_flatSide).sumElim
    ((ContMDiff.inr.comp contMDiff_flatProj).prodMk contMDiff_flatSide)

/-- The inclusion of the sphere over the disc `a`. -/
def overDisc : Bool → S2 → S2 ⊕ S2
  | true => Sum.inl
  | false => Sum.inr

theorem flatsIncl_overDisc (a : Bool) (s : S2) :
    flatsIncl (overDisc a s) = (discComp a (flatProj s), flatSide s) := by
  cases a <;> rfl

theorem exists_overDisc (y : S2 ⊕ S2) : ∃ a s, overDisc a s = y := by
  rcases y with s | s
  · exact ⟨true, s, rfl⟩
  · exact ⟨false, s, rfl⟩

theorem mfderiv_fst_flatsIncl (a : Bool) (s : S2) (v : EuclideanSpace ℝ (Fin 2)) :
    (mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (flatsIncl y).1) (overDisc a s) v :
        EuclideanSpace ℝ (Fin 2)) =
      mfderiv (𝓡 2) (𝓡∂ 2) flatProj s v := by
  cases a
  · exact ((DFunLike.congr_fun (Manifold.mfderiv_comp_inr (I := 𝓡 2) (I₂ := 𝓡∂ 2)
      (fun y => (flatsIncl y).1) s) v).symm.trans
      (DFunLike.congr_fun (Manifold.mfderiv_inr_comp (M := Carrier) flatProj s) v))
  · exact ((DFunLike.congr_fun (Manifold.mfderiv_comp_inl (I := 𝓡 2) (I₂ := 𝓡∂ 2)
      (fun y => (flatsIncl y).1) s) v).symm.trans
      (DFunLike.congr_fun (Manifold.mfderiv_inl_comp (M' := Carrier) flatProj s) v))

theorem rateAlong_snd_flatsIncl (a : Bool) (s : S2) (v : EuclideanSpace ℝ (Fin 2)) :
    rateAlong (fun y => (flatsIncl y).2) (overDisc a s) v = rateAlong flatSide s v := by
  cases a
  · exact (DFunLike.congr_fun (Manifold.mfderiv_comp_inr (I := 𝓡 2) (I₂ := 𝓘(ℝ, ℝ))
      (fun y => (flatsIncl y).2) s) v).symm
  · exact (DFunLike.congr_fun (Manifold.mfderiv_comp_inl (I := 𝓡 2) (I₂ := 𝓘(ℝ, ℝ))
      (fun y => (flatsIncl y).2) s) v).symm

theorem injective_mfderiv_flatsIncl (y : S2 ⊕ S2) :
    Function.Injective (mfderiv (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) flatsIncl y) := by
  obtain ⟨a, s, rfl⟩ := exists_overDisc y
  intro v w h
  have hd := contMDiff_flatsIncl.mdifferentiable (by simp) (overDisc a s)
  have hd' := contMDiff_flatIncl.mdifferentiable (by simp) s
  refine injective_mfderiv_flatIncl s (a₁ := v) (a₂ := w) (Prod.ext ?_ ?_)
  · have e : ∀ u : EuclideanSpace ℝ (Fin 2),
        (mfderiv (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) flatIncl s u).1 =
          (mfderiv (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) flatsIncl (overDisc a s) u).1 := fun u => by
      refine Eq.trans ?_ ((mfderiv_fst_flatsIncl a s u).symm.trans ?_)
      · refine Eq.trans ?_ (mfderiv_comp_apply s mdifferentiableAt_fst hd' u).symm
        rw [mfderiv_fst]
        rfl
      · refine (mfderiv_comp_apply (overDisc a s) mdifferentiableAt_fst hd u).trans ?_
        rw [mfderiv_fst]
        rfl
    exact (e v).trans ((congrArg Prod.fst h).trans (e w).symm)
  · have e : ∀ u : EuclideanSpace ℝ (Fin 2),
        (mfderiv (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) flatIncl s u).2 =
          (mfderiv (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) flatsIncl (overDisc a s) u).2 := fun u => by
      refine Eq.trans ?_ ((rateAlong_snd_flatsIncl a s u).symm.trans ?_)
      · refine Eq.trans ?_ (mfderiv_comp_apply s mdifferentiableAt_snd hd' u).symm
        rw [mfderiv_snd]
        rfl
      · refine (mfderiv_comp_apply (overDisc a s) mdifferentiableAt_snd hd u).trans ?_
        rw [mfderiv_snd]
        rfl
    exact (e v).trans ((congrArg Prod.snd h).trans (e w).symm)

/-- The equation of the two circles. -/
def flatsHeight : Carrier ⊕ Carrier → ℝ :=
  Sum.elim flatHeight flatHeight

theorem isBoundaryDefining_flatsHeight : IsBoundaryDefining flatsHeight where
  contMDiff := isBoundaryDefining_flatHeight.contMDiff.sumElim
    isBoundaryDefining_flatHeight.contMDiff
  nonneg := by rintro (x | x) <;> exact isBoundaryDefining_flatHeight.nonneg x
  eq_zero_iff := by
    rintro (x | x)
    · exact (isBoundaryDefining_flatHeight.eq_zero_iff x).trans
        (discComp_mem_boundary_iff true x).symm
    · exact (isBoundaryDefining_flatHeight.eq_zero_iff x).trans
        (discComp_mem_boundary_iff false x).symm
  mfderiv_ne_zero := by
    rintro (x | x) hx h
    · refine isBoundaryDefining_flatHeight.mfderiv_ne_zero x
        ((discComp_mem_boundary_iff true x).1 hx) ?_
      exact (Manifold.mfderiv_comp_inl (I := 𝓡∂ 2) (I₂ := 𝓘(ℝ, ℝ)) flatsHeight x).trans h
    · refine isBoundaryDefining_flatHeight.mfderiv_ne_zero x
        ((discComp_mem_boundary_iff false x).1 hx) ?_
      exact (Manifold.mfderiv_comp_inr (I := 𝓡∂ 2) (I₂ := 𝓘(ℝ, ℝ)) flatsHeight x).trans h

/-- The cap `b` of the two spheres: the radial projection to the sphere over the disc `b`. -/
def flatCapMap (b : Bool) (p : ℝ × ℝ × ℝ) : S2 ⊕ S2 :=
  overDisc b (ofSpace p)

theorem contMDiffAt_flatCapMap (b : Bool) {p : ℝ × ℝ × ℝ} (hp : 0 < sqLength p) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ∞ (flatCapMap b) p := by
  have h : ContMDiff (𝓡 2) (𝓡 2) ∞ (overDisc b) := by
    cases b
    · exact ContMDiff.inr
    · exact ContMDiff.inl
  exact (h _).comp p (contMDiffAt_ofSpace hp)

theorem mfderiv_flatCapMap (b : Bool) (p v : ℝ × ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (flatCapMap b) p v : EuclideanSpace ℝ (Fin 2)) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ofSpace p v := by
  cases b
  · exact DFunLike.congr_fun (Manifold.mfderiv_inr_comp (M := S2) ofSpace p) v
  · exact DFunLike.congr_fun (Manifold.mfderiv_inl_comp (M' := S2) ofSpace p) v

theorem flatCapMap_injective {b b' : Bool} {p q : ℝ × ℝ × ℝ} (hp : sqLength p = 1)
    (hq : sqLength q = 1) (h : flatCapMap b p = flatCapMap b' q) : b = b' ∧ p = q := by
  cases b <;> cases b' <;> simp [flatCapMap, overDisc] at h ⊢ <;> exact ofSpace_injOn hp hq h

/-- The point `(x, y, z)` of a cap lies over `(x, z)`, at the height with the sign of `y`. -/
theorem flatsIncl_flatCap {b : Bool} {p : ℝ × ℝ × ℝ} (hp : sqLength p = 1) :
    flatsIncl (flatCapMap b p) = (discComp b (flatPt (p.1, p.2.2)),
      Real.sign p.2.1 * Real.sqrt (flatsHeight (discComp b (flatPt (p.1, p.2.2))))) := by
  have hs : spacePoint (ofSpace p) = p := spacePoint_ofSpace hp
  have hd : (p.1, p.2.2) ∈ disc := by
    have h := planeLin_mem (ofSpace p)
    rw [hs] at h
    exact h
  have hh : flatsHeight (discComp b (flatPt (p.1, p.2.2))) = p.2.1 ^ 2 := by
    have h1 : flatsHeight (discComp b (flatPt (p.1, p.2.2))) = flatHeight (flatPt (p.1, p.2.2)) := by
      cases b <;> rfl
    rw [h1, flatHeight, flatCoord_flatPt hd]
    simp [sqLength] at hp ⊢
    linarith
  refine (flatsIncl_overDisc b (ofSpace p)).trans (Prod.ext ?_ ?_)
  · simp [flatProj, hs, planeLin]
  · show flatSide (ofSpace p) = _
    rw [hh, Real.sqrt_sq_eq_abs]
    rcases lt_trichotomy p.2.1 0 with h | h | h
    · simp [flatSide, sideLin, hs, Real.sign_of_neg h, abs_of_neg h]
    · simp [flatSide, sideLin, hs, h]
    · simp [flatSide, sideLin, hs, Real.sign_of_pos h, abs_of_pos h]

/-- The marked point over an end of one of the two discs. -/
theorem mark_over_ends (a b : Bool) :
    flatsIncl (overDisc a (polePt b)) = (discComp a (rimPath (endAngle b)), 0) ∧
      mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (flatsIncl y).1) (overDisc a (polePt b))
          (poleVec b (0, 1, 0) : EuclideanSpace ℝ (Fin 2)) = 0 ∧
        0 < rateAlong (fun y => (flatsIncl y).2) (overDisc a (polePt b))
          (poleVec b (0, 1, 0) : EuclideanSpace ℝ (Fin 2)) := by
  obtain ⟨h1, h2, h3⟩ := mark_over_end b
  exact ⟨(flatsIncl_overDisc a _).trans
      (Prod.ext (congrArg (discComp a) (congrArg Prod.fst h1 :)) (congrArg Prod.snd h1 :)),
    (mfderiv_fst_flatsIncl a _ _).trans h2, lt_of_lt_of_eq h3 (rateAlong_snd_flatsIncl a _ _).symm⟩

variable (ms : Bool → Mod C A) {c : Bool × Bool → C}
  (ψ : ∀ p : Bool × Bool, (ms p.2).X ⊗ c p ⟶ (ms (!p.2)).X)
  (hψ : ∀ p, ψ p ∈ boundaryFields k (ms p.2) (ms (!p.2)) (c p))

/-- The two spheres over the two discs are their double. -/
def flatsDouble : Double (discPairs ms ψ hψ) where
  height := flatsHeight
  isBoundaryDefining := isBoundaryDefining_flatsHeight
  surface := doubleSurface (fun b => c (true, b)) fun b => c (false, b)
  incl := flatsIncl
  contMDiff_incl := contMDiff_flatsIncl
  injective_incl := by
    intro y y' h
    obtain ⟨a, s, rfl⟩ := exists_overDisc y
    obtain ⟨a', s', rfl⟩ := exists_overDisc y'
    replace h := (flatsIncl_overDisc a s).symm.trans (h.trans (flatsIncl_overDisc a' s'))
    obtain ⟨rfl, h1⟩ := discComp_injective (congrArg Prod.fst h)
    exact congrArg _ (injective_flatIncl (Prod.ext h1 (congrArg Prod.snd h :)))
  injective_mfderiv_incl := injective_mfderiv_flatsIncl
  range_incl := by
    ext ⟨y, t⟩
    obtain ⟨a, x, rfl⟩ := exists_discComp y
    have hh : flatsHeight (discComp a x) = flatHeight x := by cases a <;> rfl
    show _ ↔ t ^ 2 = flatsHeight (discComp a x)
    rw [hh]
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨a', s, rfl⟩ := exists_overDisc z
      replace hz := (flatsIncl_overDisc a' s).symm.trans hz
      have h' := range_flatIncl.subset (mem_range_self s)
      obtain ⟨-, h1⟩ := discComp_injective (congrArg Prod.fst hz)
      rw [← h1]
      exact (congrArg (· ^ 2) (congrArg Prod.snd hz : flatSide s = t).symm).trans h'
    · intro h
      obtain ⟨s, hs⟩ := range_flatIncl.superset (show (x, t) ∈ {z : Carrier × ℝ | _} from h)
      exact ⟨overDisc a s, (flatsIncl_overDisc a s).trans
        (Prod.ext (congrArg (discComp a) (congrArg Prod.fst hs :)) (congrArg Prod.snd hs :))⟩
  upper_orientation := by
    rintro (s | s) h
    · exact (Manifold.Orientation.preservesAt_comp_inl_iff _ _ _ _ s).1
        ((Manifold.Orientation.preservesAt_inl_comp_iff _ _ _ _ s).2
          ((orientation_flatProj s).1 h))
    · exact (Manifold.Orientation.preservesAt_comp_inr_iff _ _ _ _ s).1
        ((Manifold.Orientation.preservesAt_inr_comp_iff _ _ _ _ s).2
          ((orientation_flatProj s).1 h))
  lower_orientation := by
    rintro (s | s) h
    all_goals
      rw [show -(discPairs ms ψ hψ).orientation =
        (-planarDisc.orientation).sum (-planarDisc.orientation) from
        Manifold.Orientation.neg_sum _ _]
    · exact (Manifold.Orientation.preservesAt_comp_inl_iff _ _ _ _ s).1
        ((Manifold.Orientation.preservesAt_inl_comp_iff _ _ _ _ s).2
          ((orientation_flatProj s).2 h))
    · exact (Manifold.Orientation.preservesAt_comp_inr_iff _ _ _ _ s).1
        ((Manifold.Orientation.preservesAt_inr_comp_iff _ _ _ _ s).2
          ((orientation_flatProj s).2 h))
  lagrangian_eq := by
    have h : Subsingleton (singularCohomologyB ℝ (S2 ⊕ S2) ℝ 1) := inferInstance
    exact SetLike.ext fun a => iff_of_true ((h.elim a 0) ▸ zero_mem _) ((h.elim a 0) ▸ zero_mem _)
  marks_bulk b := b.elim
  marks_bulk_opposite b := b.elim
  marks_bdry p := by
    obtain ⟨a, b⟩ := p
    obtain ⟨h1, h2, h3⟩ := mark_over_ends a b
    rw [poleVec_eq b (0, 1, 0)] at h2 h3
    have hpos := (isBoundaryPositive_discComp_iff a).2 (isBoundaryPositive_endVec b)
    cases a
    · exact ⟨MarkedPoint.inr (poleMark false (fun b => c (false, b)) b),
        Or.inr ⟨_, ⟨b, rfl⟩, rfl⟩, h1, rfl, rfl, h2, fun _ => h3,
        fun h => absurd hpos h⟩
    · exact ⟨MarkedPoint.inl (poleMark false (fun b => c (true, b)) b),
        Or.inl ⟨_, ⟨b, rfl⟩, rfl⟩, h1, rfl, rfl, h2, fun _ => h3,
        fun h => absurd hpos h⟩
  marks_over := by
    rintro _ (⟨_, ⟨b, rfl⟩, rfl⟩ | ⟨_, ⟨b, rfl⟩, rfl⟩)
    · exact Or.inr ⟨(true, b), congrArg Sum.inl (congrArg Prod.fst (mark_over_end b).1).symm⟩
    · exact Or.inr ⟨(false, b), congrArg Sum.inr (congrArg Prod.fst (mark_over_end b).1).symm⟩

/-- The hemispheres of the side `b` of the sphere over the disc `b` are a pair of caps. -/
def flatPairs [RightRigidCategory C] {l r : Bool → C} (coupon : (r false)ᘁ ⟶ l true) :
    ArcPairs (doubleSurface l r) where
  num := 1
  cap _ := flatCapMap
  colour _ b := bif b then l true else r false
  coupon _ := coupon
  contMDiffOn_cap _ b := ⟨{p | 0 < sqLength p}, isOpen_sqLength_pos,
    fun p hp => lt_of_lt_of_eq one_pos hp.1.symm,
    fun p hp => (contMDiffAt_flatCapMap b hp).contMDiffWithinAt⟩
  cap_injective i j _ _ _ _ hp hq h :=
    ⟨Subsingleton.elim i j, flatCapMap_injective hp.1 hq.1 h⟩
  cap_positive _ b p hp v w _ _ h := by
    obtain ⟨hn, β, hβ, ho⟩ :=
      positive_basis_ofSpace (lt_of_lt_of_eq one_pos hp.1.symm) h
    refine ⟨hn, β, fun i => (hβ i).trans ?_, ho.trans ?_⟩
    · exact congrArg (fun f => f (Fin.cast hn i)) (congrArg₂ (fun x y => ![x, y])
        (mfderiv_flatCapMap b p v).symm (mfderiv_flatCapMap b p w).symm)
    · cases b <;> rfl
  mark _ b := by
    have hp : 0 < sqLength ((0, 0, heightSign b) : ℝ × ℝ × ℝ) := by
      cases b <;> norm_num [sqLength, heightSign]
    have e : overDisc b (polePt b) = flatCapMap b (pole b) :=
      congrArg (overDisc b) (polePt_eq_ofSpace b)
    have hv : (poleVec b (0, 1, 0) : EuclideanSpace ℝ (Fin 2)) = ((1 / 2 : ℝ) •
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (flatCapMap b) (pole b) (0, 1, 0) :) := by
      have hs : shifted b (0, 0, heightSign b) = (2 : ℝ) • ((0, 0, heightSign b) : ℝ × ℝ × ℝ) := by
        cases b <;> norm_num [shifted, heightSign]
      have h2 := mfderiv_ofSpace_smul two_pos hp (0, 1, 0)
      rw [← hs] at h2
      have half : ∀ x y z : EuclideanSpace ℝ (Fin 2), x = (2 : ℝ) • y → z = y →
          z = (1 / 2 : ℝ) • x := by
        rintro _ y _ rfl rfl
        rw [smul_smul]
        norm_num
      exact half _ _ _ ((mfderiv_flatCapMap b (pole b) (0, 1, 0)).trans h2) rfl
    have key : ∀ m : MarkedPoint C (doubleSurface l r).surface, m ∈ (doubleSurface l r).marks →
        ∀ h : m.pt = flatCapMap b (pole b), m.positive = false →
          m.colour = (bif b then l true else r false) →
          (m.vec : EuclideanSpace ℝ (Fin 2)) = poleVec b (0, 1, 0) →
        ∃ (m : MarkedPoint C (doubleSurface l r).surface)
          (h : m.pt = flatCapMap b (pole b)),
          m ∈ (doubleSurface l r).marks ∧ m.positive = false ∧
            m.colour = (bif b then l true else r false) ∧
            ∃ a > (0 : ℝ), (h ▸ m.vec : TangentSpace (𝓡 2) (flatCapMap b (pole b))) =
              a • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (flatCapMap b) (pole b)
                (0, 1, 0) := by
      intro m hm h h1 h2 h3
      refine ⟨m, h, hm, h1, h2, 1 / 2, by norm_num, ?_⟩
      obtain ⟨x, s, v, hv0, col⟩ := m
      dsimp only at h
      subst h
      exact h3.trans hv
    cases b
    · exact key (MarkedPoint.inr (poleMark false r false)) (Or.inr ⟨_, ⟨false, rfl⟩, rfl⟩) e rfl
        rfl (poleVec_eq false _).symm
    · exact key (MarkedPoint.inl (poleMark false l true)) (Or.inl ⟨_, ⟨true, rfl⟩, rfl⟩) e rfl
        rfl (poleVec_eq true _).symm
  mark_unique _ b p hp m hm h := by
    obtain ⟨b', hb'⟩ : ∃ b', polePt b' = ofSpace p := by
      rcases hm with ⟨_, ⟨b', rfl⟩, rfl⟩ | ⟨_, ⟨b', rfl⟩, rfl⟩ <;> refine ⟨b', ?_⟩ <;>
        cases b <;> first | exact Sum.inl.inj h | exact Sum.inr.inj h | nomatch h
    rw [polePt_eq_ofSpace] at hb'
    have hs : sqLength ((0, 0, heightSign b') : ℝ × ℝ × ℝ) = 1 := by
      cases b' <;> norm_num [sqLength, heightSign]
    obtain rfl := ofSpace_injOn hs hp.1 hb'
    have h2 := hp.2
    cases b <;> cases b' <;> first | rfl | (norm_num [heightSign] at h2)

end Two

end DefectTQFT.FlatDisc

end
