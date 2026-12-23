/-
The saddle handle on surfaces.
-/
import Canon.Lemmas.Bordism.Torus.HandleElbow
import Canon.Lemmas.Bordism.Torus.ProductPieces
import Canon.Lemmas.Bordism.Torus.SlabModel
import Canon.Lemmas.Bordism.Torus.SlabSplit

/-!
# The saddle handle of a surface

In the coordinates `(θ, x)` of a saddle the band `x²/4 - 1 ≤ 0` is the region of a handle.  On the
side where `σ Q ≤ -1/2` the band consists of two pieces, one for each sign of `θ`, and each is an
elbow.  So the handle is invertible when the saddles and the circles are.

## Main definitions

* `HigherBord.TorusHandle.saddleRegion`: the function of the band.

## Main results

* `HigherBord.TorusHandle.invVert_cell_saddleHandle`: the handle is invertible.
-/

open Bundle Set Function Filter CategoryTheory Simplicial Opposite HigherCat HigherCat.TwoFold
open scoped ContDiff Topology

noncomputable section

namespace HigherBord.TorusHandle

variable {σ ε : ℝ}

/-- The band round the saddle. -/
def saddleRegion (y : EuclideanSpace ℝ (Fin 1) × (ℝ × EuclideanSpace ℝ (Fin 0))) : ℝ :=
  y.2.1 ^ 2 / 4 - 1

theorem contDiff_saddleRegion : ContDiff ℝ ∞ saddleRegion :=
  ((contDiff_snd.fst.pow 2).div_const 4).sub contDiff_const

theorem lt_saddleRegion (y : EuclideanSpace ℝ (Fin 1) × (ℝ × EuclideanSpace ℝ (Fin 0))) :
    -3 < saddleRegion y := by
  unfold saddleRegion
  nlinarith [sq_nonneg y.2.1]

theorem saddleRegion_zero : saddleRegion 0 = -1 := by simp [saddleRegion]

/-- The form in the coordinates of a saddle. -/
theorem poleQuadratic_saddle (σ : ℝ)
    (y : EuclideanSpace ℝ (Fin 1) × (ℝ × EuclideanSpace ℝ (Fin 0))) :
    poleQuadratic σ y = σ * (y.2.1 ^ 2 - y.1 0 ^ 2) := by
  rw [poleQuadratic, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one,
    Subsingleton.elim y.2.2 0]
  simp
  left
  ring

/-- The band is compact in the window. -/
theorem isCompact_saddleHandle (hσ : σ = 1 ∨ σ = -1) :
    IsCompact {y : EuclideanSpace ℝ (Fin 1) × (ℝ × EuclideanSpace ℝ (Fin 0)) |
      |poleQuadratic σ y| ≤ 1 ∧ saddleRegion y ≤ 1} := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1) × (ℝ × EuclideanSpace ℝ (Fin 0)))
    4).of_isClosed_subset ((isClosed_le (contDiff_poleQuadratic σ).continuous.abs
      continuous_const).inter (isClosed_le contDiff_saddleRegion.continuous continuous_const)) ?_
  rintro y ⟨hQ, hy⟩
  rw [poleQuadratic_saddle, abs_le] at hQ
  simp only [saddleRegion] at hy
  have hθ : ‖y.1‖ ^ 2 = y.1 0 ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
  rw [mem_closedBall_zero_iff, norm_prod_le_iff, norm_prod_le_iff, Real.norm_eq_abs,
    Subsingleton.elim y.2.2 0, norm_zero]
  refine ⟨?_, abs_le_of_sq_le_sq (by linarith) (by norm_num), by norm_num⟩
  rcases hσ with rfl | rfl <;> nlinarith [norm_nonneg y.1]

/-- Near the ends of the band the two functions are submersive. -/
theorem surjective_saddleHandle (hσ : σ = 1 ∨ σ = -1)
    {y : EuclideanSpace ℝ (Fin 1) × (ℝ × EuclideanSpace ℝ (Fin 0))}
    (hQ : |poleQuadratic σ y| ≤ 1) (h : |saddleRegion y| ≤ 1 / 4) :
    Surjective ((fderiv ℝ saddleRegion y).prod (fderiv ℝ (poleQuadratic σ) y)) := by
  have e : poleQuadratic σ = fun z : EuclideanSpace ℝ (Fin 1) × (ℝ × EuclideanSpace ℝ (Fin 0)) =>
      σ * (z.2.1 ^ 2 - z.1 0 ^ 2) := funext (poleQuadratic_saddle σ)
  rw [poleQuadratic_saddle, abs_le] at hQ
  rw [saddleRegion, abs_le] at h
  have hx : y.2.1 ≠ 0 := fun h0 => by rw [h0] at h; linarith
  have hθ : y.1 0 ≠ 0 := fun h0 => by
    rw [h0] at hQ
    rcases hσ with rfl | rfl <;> linarith
  let X : (EuclideanSpace ℝ (Fin 1) × (ℝ × EuclideanSpace ℝ (Fin 0))) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let Θ : (EuclideanSpace ℝ (Fin 1) × (ℝ × EuclideanSpace ℝ (Fin 0))) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 1)).comp (ContinuousLinearMap.fst ℝ _ _)
  have hG := (((X.hasFDerivAt (x := y)).pow 2).mul_const (4 : ℝ)⁻¹).sub_const 1
  have hP := (((X.hasFDerivAt (x := y)).pow 2).sub ((Θ.hasFDerivAt (x := y)).pow 2)).const_mul σ
  have hG' : HasFDerivAt saddleRegion _ y := hG
  have hP' : HasFDerivAt (poleQuadratic σ) _ y := e ▸ hP
  rw [hG'.fderiv, hP'.fderiv]
  intro z
  refine ⟨(((2 * y.2.1 * (2 * z.1 / y.2.1) - σ * z.2) / (2 * y.1 0)) •
    EuclideanSpace.single (0 : Fin 1) (1 : ℝ), (2 * z.1 / y.2.1, 0)), Prod.ext ?_ ?_⟩
  · simp [X]
    field_simp
    ring
  · simp [X, Θ]
    field_simp
    rcases hσ with rfl | rfl <;> ring

/-- One of the two pieces of the band on the side `σ Q ≤ -1/2`. -/
def saddlePiece (σ ε : ℝ) : Set (EuclideanSpace ℝ (Fin 1) × (ℝ × EuclideanSpace ℝ (Fin 0))) :=
  {y | 0 < ε * y.1 0 ∧ 3 / 10 < -σ * poleQuadratic σ y}

theorem isOpen_saddlePiece (σ ε : ℝ) : IsOpen (saddlePiece σ ε) :=
  (isOpen_lt continuous_const (continuous_const.mul
    ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_fst))).inter
    (isOpen_lt continuous_const (continuous_const.mul (contDiff_poleQuadratic σ).continuous))

variable {κ : Type} [Fintype κ] [IsEmpty κ] {a : κ → ℕ}
  {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E] {n : ℕ}
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}
  {Z : (symmMonoidalFun (PBordStrGamma F E n (1 + 1)) C).Obj}

omit [IsEmpty κ] [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E] in
/-- The elbows on the plane fit. -/
theorem fits_elbow (N : StructuredSubset F E n (Torus.PlaneSpace a))
    (hN : N.carrier = Torus.sphereProd a ×ˢ univ) (r : Fin 2) :
    N.Fits (planeMap elbowFun parabolaFun ∘ Prod.snd) (Cuts.mk handleStrips (sideTimes r)) := by
  let I : Cuts 0 0 := Cuts.mk (IntSimplex.const 0 0 (-10) 10 (by norm_num))
    (IntSimplex.const 0 0 (-10) 10 (by norm_num))
  have hI : ∀ i j, I.left i j = -10 ∧ I.right i j = 10 :=
    Fin.forall_fin_two.2 ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
  have h := Cuts.planeFits_elbow hI r 1
  rw [Cuts.lerp_one] at h
  simp only [Icc.coe_one, sub_self, zero_mul, one_mul, zero_add] at h
  refine (Torus.fits_snd N hN I).comp_planeMap contDiff_snd ?_ (fun _ _ => mem_univ _) h
  exact contDiff_pi.2 (Fin.forall_fin_two.2
    ⟨(((contDiff_apply ℝ ℝ (1 : Fin (1 + 1))).pow 2).div_const 4).sub contDiff_const,
      ((contDiff_apply ℝ ℝ (0 : Fin (1 + 1))).sub
        ((contDiff_apply ℝ ℝ (1 : Fin (1 + 1))).pow 2)).sub contDiff_const⟩)

/-- **A piece of the side of a saddle handle is an elbow**, so it is invertible. -/
theorem invHor_cell_saddlePiece (hC : IsSymmetricMonoidalComplete C) (hσ : σ = 1 ∨ σ = -1)
    (hn : n = ∑ i, a i + 2) (hP : Torus.ClosedInvertible Z (Torus.sphereDims a 1))
    (hS : Torus.SaddleInvertible Z a) (hε : ε = 1 ∨ ε = -1)
    {M : StructuredSubset F E n (EuclideanSpace ℝ (Fin 1) × (ℝ × EuclideanSpace ℝ (Fin 0)))}
    (hM : M.carrier = univ)
    (h : (M.restrict _ (isOpen_saddlePiece σ ε)).Fits (fun y => ![saddleRegion y,
        poleQuadratic σ y])
      (Cuts.mk handleStrips (sideTimes (negSide σ)))) :
    InvHor C Z ((M.restrict _ (isOpen_saddlePiece σ ε)).cell _
      (contDiff_pair contDiff_saddleRegion (contDiff_poleQuadratic σ)) _ h) := by
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hy : ∀ j, ContDiff ℝ ∞ fun v : Torus.PlaneSpace a => v.2 j := fun j =>
    (contDiff_apply ℝ ℝ j).comp contDiff_snd
  let T : Torus.PlaneSpace a → ℝ := fun v => parabolaFun (v.2 0) (v.2 1)
  have hT : ContDiff ℝ ∞ T := ((hy 0).sub ((hy 1).pow 2)).sub contDiff_const
  let k : Torus.PlaneSpace a → EuclideanSpace ℝ (Fin 1) × (ℝ × EuclideanSpace ℝ (Fin 0)) :=
    fun v => ((ε * sqrtExt (1 / 8) (v.2 1 ^ 2 - σ * T v)) • EuclideanSpace.single (0 : Fin 1) 1,
      (v.2 1, 0))
  have hk : ContDiff ℝ ∞ k :=
    ((contDiff_const.mul ((contDiff_sqrtExt (by norm_num)).comp
      (((hy 1).pow 2).sub (contDiff_const.mul hT)))).smul contDiff_const).prodMk
        ((hy 1).prodMk contDiff_const)
  let g : EuclideanSpace ℝ (Fin 1) × (ℝ × EuclideanSpace ℝ (Fin 0)) → Torus.PlaneSpace a :=
    fun y => (isEmptyElim, ![poleQuadratic σ y + y.2.1 ^ 2 + 1 / 2, y.2.1])
  have hg : ContDiff ℝ ∞ g :=
    contDiff_const.prodMk (contDiff_pi.2 (Fin.forall_fin_two.2
      ⟨((contDiff_poleQuadratic σ).add (contDiff_snd.fst.pow 2)).add contDiff_const,
        contDiff_snd.fst⟩))
  let O : Set (Torus.PlaneSpace a) := {v | 1 / 5 < -σ * T v}
  let O₁ : Set (Torus.PlaneSpace a) := {v | 3 / 10 < -σ * T v}
  have hO : IsOpen O := isOpen_lt continuous_const (continuous_const.mul hT.continuous)
  have hO₁ : IsOpen O₁ := isOpen_lt continuous_const (continuous_const.mul hT.continuous)
  let ψ : Torus.PlaneSpace a → Torus.PlaneSpace a := fun v =>
    (v.1, ![-σ * max (-σ * T v) (3 / 10) + v.2 1 ^ 2 + 1 / 2, v.2 1])
  have hψc : Continuous ψ :=
    continuous_fst.prodMk (continuous_pi (Fin.forall_fin_two.2
      ⟨((continuous_const.mul ((continuous_const.mul hT.continuous).max continuous_const)).add
        ((hy 1).continuous.pow 2)).add continuous_const, (hy 1).continuous⟩))
  have huniv : Torus.sphereProd a ×ˢ (univ : Set (Fin (1 + 1) → ℝ)) = univ :=
    eq_univ_of_forall fun v => ⟨fun i => isEmptyElim i, mem_univ _⟩
  have hM' : IsSubmanifold n (Torus.sphereProd a ×ˢ (univ : Set (Fin (1 + 1) → ℝ))) := by
    have h := Torus.isSubmanifold_sphereProd (W := Fin (1 + 1) → ℝ) a
    rwa [Module.finrank_fin_fun, show ∑ i, a i + (1 + 1) = n from hn.symm] at h
  have hψ : ∀ v ∈ Torus.sphereProd a ×ˢ univ, ψ v ∈ Torus.sphereProd a ×ˢ univ ∩ O := fun v hv => by
    refine ⟨⟨hv.1, mem_univ _⟩, ?_⟩
    show 1 / 5 < -σ * (-σ * max (-σ * T v) (3 / 10) + v.2 1 ^ 2 + 1 / 2 - v.2 1 ^ 2 - 1 / 2)
    have := le_max_right (-σ * T v) (3 / 10)
    rw [show -σ * (-σ * max (-σ * T v) (3 / 10) + v.2 1 ^ 2 + 1 / 2 - v.2 1 ^ 2 - 1 / 2) =
      max (-σ * T v) (3 / 10) by linear_combination max (-σ * T v) (3 / 10) * hσσ]
    linarith
  have hsq : ∀ v ∈ O, sqrtExt (1 / 8) (v.2 1 ^ 2 - σ * T v) = √(v.2 1 ^ 2 - σ * T v) ∧
      0 < v.2 1 ^ 2 - σ * T v := fun v hv => by
    have hv' : 1 / 5 < -σ * T v := hv
    have := sq_nonneg (v.2 1)
    exact ⟨sqrtExt_of_le (by norm_num) (by linarith), by linarith⟩
  have hθk : ∀ v, (k v).1 0 = ε * sqrtExt (1 / 8) (v.2 1 ^ 2 - σ * T v) := fun v => by
    simp [k]
  have hQk : ∀ v ∈ O, poleQuadratic σ (k v) = T v := fun v hv => by
    obtain ⟨e, hp⟩ := hsq v hv
    rw [poleQuadratic_saddle, hθk, e, mul_pow, Real.sq_sqrt hp.le]
    show σ * (v.2 1 ^ 2 - ε ^ 2 * (v.2 1 ^ 2 - σ * T v)) = T v
    linear_combination (-σ * (v.2 1 ^ 2 - σ * T v)) * hεε + T v * hσσ
  have hgk : LeftInvOn g k (Torus.sphereProd a ×ˢ univ ∩ O) := fun v hv => by
    refine Prod.ext (Subsingleton.elim _ _) (funext (Fin.forall_fin_two.2 ⟨?_, rfl⟩))
    show poleQuadratic σ (k v) + v.2 1 ^ 2 + 1 / 2 = v.2 0
    rw [hQk v hv.2]
    simp only [T, parabolaFun]
    ring
  have hTg : ∀ y, T (g y) = poleQuadratic σ y := fun y => by
    show poleQuadratic σ y + y.2.1 ^ 2 + 1 / 2 - y.2.1 ^ 2 - 1 / 2 = poleQuadratic σ y
    ring
  have hkM : MapsTo k (Torus.sphereProd a ×ˢ univ ∩ O) M.carrier := fun v _ => hM ▸ mem_univ _
  have hsub : O₁ ⊆ O := fun v hv => show 1 / 5 < -σ * T v from
    (show (1 / 5 : ℝ) < 3 / 10 by norm_num).trans hv
  have hkO : MapsTo k (Torus.sphereProd a ×ˢ univ ∩ O₁) (M.carrier ∩ saddlePiece σ ε) :=
    fun v hv => by
      refine ⟨hM ▸ mem_univ _, ?_, ?_⟩
      · obtain ⟨e, hp⟩ := hsq v (hsub hv.2)
        rw [hθk, ← mul_assoc, hεε, one_mul, e]
        exact Real.sqrt_pos.2 hp
      · rw [hQk v (hsub hv.2)]
        exact hv.2
  have hgO : MapsTo g (M.carrier ∩ saddlePiece σ ε) (Torus.sphereProd a ×ˢ univ ∩ O₁) :=
    fun y hy => ⟨huniv ▸ mem_univ _, show 3 / 10 < -σ * T (g y) from (hTg y).symm ▸ hy.2.2⟩
  have hkg : LeftInvOn k g (M.carrier ∩ saddlePiece σ ε) := fun y hy => by
    obtain ⟨-, hθ, hq⟩ := hy
    have harg : y.2.1 ^ 2 - σ * T (g y) = (ε * y.1 0) ^ 2 := by
      rw [hTg, poleQuadratic_saddle]
      linear_combination -(y.1 0 ^ 2) * hεε - (y.2.1 ^ 2 - y.1 0 ^ 2) * hσσ
    refine Prod.ext (PiLp.ext fun i => ?_) (Prod.ext rfl (Subsingleton.elim _ _))
    obtain rfl := Subsingleton.elim i 0
    rw [hθk]
    show ε * sqrtExt (1 / 8) (y.2.1 ^ 2 - σ * T (g y)) = y.1 0
    rw [sqrtExt_of_le (by norm_num), harg, Real.sqrt_sq hθ.le, ← mul_assoc, hεε, one_mul]
    rw [hTg]
    have := sq_nonneg y.2.1
    linarith
  let P := M.pullChart hM' hk hg hO hkM hgk hψc hψ fun v _ => by
    rw [huniv]
    exact SetLike.ext fun u => iff_of_true (mem_tangentSpace_univ _ u) (mem_tangentSpace_univ v u)
  have hf' : ContDiff ℝ ∞
      (planeMap elbowFun parabolaFun ∘ (Prod.snd : Torus.PlaneSpace a → _)) :=
    contDiff_pi.2 (Fin.forall_fin_two.2
      ⟨(((hy 1).pow 2).div_const 4).sub contDiff_const, hT⟩)
  have hfit := fits_elbow P rfl (negSide σ)
  have hbox : ∀ v ∈ P.carrier, (Cuts.mk handleStrips (sideTimes (negSide σ))).InBox
      ((planeMap elbowFun parabolaFun ∘ Prod.snd) v) → v ∈ {v | 2 / 5 ≤ -σ * T v} :=
          fun v _ hb => by
    obtain ⟨h₁, h₂⟩ := hb 1
    exact (show (2 / 5 : ℝ) ≤ 1 / 2 by norm_num).trans (le_of_mem_negSide hσ ⟨h₁.le, h₂.le⟩)
  have hKO : {v | 2 / 5 ≤ -σ * T v} ⊆ O₁ := fun v hv =>
    (show (3 / 10 : ℝ) < 2 / 5 by norm_num).trans_le hv
  have hP₁ := hfit.restrict hO₁ (isClosed_le continuous_const (continuous_const.mul hT.continuous))
    hKO hbox
  refine (invHor_congr hC (M.piZero_mk_cell_restrict_pullChart hM' hk hg hO hkM hgk hψc hψ _ hO₁
    (fun v hv => ?_) (isOpen_saddlePiece σ ε) hkO hgO hkg _ hf' (fun v hv => ?_) h hP₁)).1 ?_
  · refine Prod.ext rfl (funext (Fin.forall_fin_two.2 ⟨?_, rfl⟩))
    show -σ * max (-σ * T v) (3 / 10) + v.2 1 ^ 2 + 1 / 2 = v.2 0
    rw [max_eq_left (show 3 / 10 ≤ -σ * T v from hv.2.le), ← mul_assoc, neg_mul_neg, hσσ, one_mul]
    simp only [T, parabolaFun]
    ring
  · exact funext (Fin.forall_fin_two.2 ⟨rfl, hQk v (hsub hv.2)⟩)
  rw [StructuredSubset.cell_restrict P hf' hO₁ hfit hP₁ fun v hv hb => hKO (hbox v hv hb)]
  exact Torus.invHor_cell_elbow hC hn hP hS (negSide σ) P rfl hf' hfit

/-- **The saddle handle is invertible** when the saddles and the circles are. -/
theorem invVert_cell_saddleHandle (hC : IsSymmetricMonoidalComplete C) (hσ : σ = 1 ∨ σ = -1)
    (hn : n = ∑ i, a i + 2)
    (hP : ∀ (ι : Type) [Fintype ι] (b : ι → ℕ), ∑ k, b k = 1 → Torus.ClosedInvertible Z b)
    (hS : Torus.SaddleInvertible Z a)
    (M : StructuredSubset F E n (EuclideanSpace ℝ (Fin 1) × (ℝ × EuclideanSpace ℝ (Fin 0))))
    (hM : M.carrier = univ)
    (h : M.Fits (fun y => ![saddleRegion y, poleQuadratic σ y]) handleCuts) :
    InvVert C Z
      (M.cell _ (contDiff_pair contDiff_saddleRegion (contDiff_poleQuadratic σ)) _ h) := by
  have ha : ∑ i, a i = 0 := Fintype.sum_empty _
  refine invVert_cell_poleRegion hC (show n = 1 + 0 + 1 by omega)
    (fun ι _ b hb => hP ι b hb) hσ contDiff_saddleRegion lt_saddleRegion
    (by rw [saddleRegion_zero]; norm_num) (isCompact_saddleHandle hσ)
    (fun y hQ hy => surjective_saddleHandle hσ hQ hy) (negSide σ) (fun N hN hN' => ?_) M hM h
  have hsel := hN'.select (𝟙 _) (SimplexCategory.δ (negSide σ))
  have hmk : N.Fits (fun y => ![saddleRegion y, poleQuadratic σ y])
      (Cuts.mk handleStrips (sideTimes (negSide σ))) := select_handleCuts (negSide σ) ▸ hsel
  rw [Cell.vertFace, N.reindex_cell _ hN', N.cell_congr hsel hmk rfl (select_handleCuts _)]
  let sgn : Fin 2 → ℝ := ![1, -1]
  have hsgn : ∀ β, sgn β = 1 ∨ sgn β = -1 := Fin.forall_fin_two.2 ⟨Or.inl rfl, Or.inr rfl⟩
  have hbox : ∀ y, (Cuts.mk handleStrips (sideTimes (negSide σ))).InBox
      (![saddleRegion y, poleQuadratic σ y] : Fin (1 + 1) → ℝ) →
      1 / 2 ≤ -σ * poleQuadratic σ y := fun y hb => by
    obtain ⟨h₁, h₂⟩ := hb 1
    exact le_of_mem_negSide hσ ⟨h₁.le, h₂.le⟩
  have hθ : ∀ y, 1 / 2 ≤ -σ * poleQuadratic σ y → 1 / 2 ≤ y.1 0 ^ 2 := fun y hy => by
    rw [poleQuadratic_saddle] at hy
    have := sq_nonneg y.2.1
    rcases hσ with e | e <;> rw [e] at hy <;> ring_nf at hy this ⊢ <;> linarith
  refine N.invHor_cell_of_pieces hC _ hmk (fun β => saddlePiece σ (sgn β))
    (fun β => isOpen_saddlePiece _ _) ?_ (fun y _ hb => ?_) (fun β => ?_) fun β => ?_
  · refine disjoint_left.2 fun y h₁ h₂ => ?_
    have h₁' : 0 < (1 : ℝ) * y.1 0 := h₁.1
    have h₂' : 0 < (-1 : ℝ) * y.1 0 := h₂.1
    linarith
  · have hQ := hbox y hb
    have h2 := hθ y hQ
    rcases lt_trichotomy (y.1 0) 0 with hlt | heq | hgt
    · exact Or.inr ⟨show 0 < (-1 : ℝ) * y.1 0 by linarith, by linarith⟩
    · rw [heq] at h2
      norm_num at h2
    · exact Or.inl ⟨show 0 < (1 : ℝ) * y.1 0 by linarith, by linarith⟩
  · refine hmk.restrict_of_subset (isOpen_saddlePiece _ _)
      (K := {y | 1 / 2 ≤ sgn β * y.1 0} ∩ {y | 1 / 2 ≤ -σ * poleQuadratic σ y}) ?_ ?_ ?_
    · exact (isClosed_le continuous_const (continuous_const.mul
        ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_fst))).inter
        (isClosed_le continuous_const (continuous_const.mul (contDiff_poleQuadratic σ).continuous))
    · rintro y ⟨h₁, h₂⟩
      exact ⟨lt_of_lt_of_le (by norm_num) h₁, lt_of_lt_of_le (by norm_num) h₂⟩
    · rintro y ⟨-, hy, -⟩ hb
      refine ⟨?_, hbox y hb⟩
      have h2 := hθ y (hbox y hb)
      have hs : sgn β * sgn β = 1 := by rcases hsgn β with e | e <;> rw [e] <;> norm_num
      have hy' : 0 < sgn β * y.1 0 := hy
      have e : (sgn β * y.1 0) ^ 2 = y.1 0 ^ 2 := by linear_combination y.1 0 ^ 2 * hs
      show 1 / 2 ≤ sgn β * y.1 0
      nlinarith
  · refine invHor_cell_saddlePiece hC hσ hn (hP _ _ ?_) hS (hsgn β) hN _
    rw [Fintype.sum_option]
    show 1 + ∑ i, a i = 1
    omega

end HigherBord.TorusHandle
