import Canon.Lemmas.Bordism.Torus.ProductClosed
import Canon.Lemmas.Bordism.Torus.ProductCuts
import Canon.Lemmas.Bordism.Torus.ProductDisc
import Canon.Lemmas.HigherCat.TwoFold.Invertible

/-!
# The half of a closed product given by a disc

On `Q × ℝ^m × ℝ`, `Q` a product of spheres, the functions `(c + σ |y|², t)` cut near the centre
give the 1-morphism `Q × D^m` between the empty object and `Q × S^(m-1)`.  If that object and the
closed 1-morphisms `Q × T^m` have invertible values, so has this half: the structure extends to
`Q × T^m` and the height cuts the torus into the disc and the rest.

## Main results

* `HigherBord.Torus.fits_discFun`: cuts away from the centre fit.
* `HigherBord.Torus.invHor_sides_of_torus_cut`: both parts of the cut torus are invertible.
* `HigherBord.Torus.invHor_cell_disc_of_torus_cut`: the disc part, as a cell on the disc.
-/

noncomputable section

open Bundle Set Function CategoryTheory Simplicial Opposite HigherCat HigherCat.TwoFold
open scoped ContDiff

namespace HigherBord.Torus

variable {ι : Type} [Fintype ι] {m : ℕ} {a : ι → ℕ} {c σ : ℝ}
  {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {n p q : ℕ}

omit [Fintype ι] in
/-- The height on the torus factor is at most twice its dimension. -/
theorem torusLevel_le {x : TorusSpace a m} (hx : x.1 ∈ sphereProd (withCircles a m)) :
    torusLevel x ≤ 2 * m := by
  refine (show (∑ i, (1 - (circlePart i x).1)) ≤ ∑ _i : Fin m, (2 : ℝ) from
    Finset.sum_le_sum fun i _ => ?_).trans (le_of_eq (by simp [mul_comm]))
  nlinarith [circlePart_mem hx i, sq_nonneg (circlePart i x).2, sq_nonneg ((circlePart i x).1 + 1)]

/-- Cuts away from the centre fit the disc. -/
theorem fits_discFun (N : StructuredSubset F E n (DiscSpace a m))
    (hN : N.carrier = sphereProd a ×ˢ univ) (hσ : σ ≠ 0) {I : Cuts p q} {r : ℝ}
    (hr : ∀ y : Fin (1 + 1) → ℝ, I.InBox y → ∀ h, 0 ≤ h → y 0 = c + σ * h → h ≤ r)
    (hreg : ∀ j h, 0 ≤ h → I.left 0 j ≤ c + σ * h → c + σ * h ≤ I.right 0 j → 0 < h) :
    N.Fits (discFun c σ) I := by
  refine ⟨⟨sphereProd a ×ˢ (Metric.closedBall (0 : Fin m → ℝ) (√r) ×ˢ
      Icc (I.left 1 0) (I.right 1 (Fin.last _))), fun v hv => hN ▸ ⟨hv.1, mem_univ _⟩,
      (isCompact_sphereProd _).prod ((isCompact_closedBall _ _).prod isCompact_Icc),
      fun v hv hv' => ⟨(hN ▸ hv : v ∈ sphereProd a ×ˢ univ).1, ?_, (hv' 1).1.le, (hv' 1).2.le⟩⟩,
    fun i j v hv _ hlo hhi w => ?_⟩
  · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro k
    refine Real.abs_le_sqrt ((Finset.single_le_sum (f := fun k => v.2.1 k ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ k)).trans ?_)
    exact hr _ hv' _ (Finset.sum_nonneg fun _ _ => sq_nonneg _) rfl
  have hd : ∀ u, fderiv ℝ (discFun c σ) v u =
      ![σ * ∑ k, 2 * v.2.1 k * u.2.1 k, u.2.2] := fun u => by
    let Y : DiscSpace a m →L[ℝ] Fin m → ℝ :=
      (ContinuousLinearMap.fst ℝ _ ℝ).comp (ContinuousLinearMap.snd ℝ _ _)
    have h0 : HasFDerivAt (fun z : DiscSpace a m => c + σ * ∑ k, z.2.1 k ^ 2)
        (σ • ∑ k, (2 * v.2.1 k) •
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) k).comp Y) v :=
      ((HasFDerivAt.fun_sum fun k _ =>
        ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) k).comp Y).hasFDerivAt
          (x := v)).pow 2).congr_fderiv (by simp [Y])).const_mul σ).const_add c
    have h := hasFDerivAt_pi.2 (Fin.forall_fin_two.2
      ⟨(show HasFDerivAt (fun z => discFun c σ z 0) _ v from h0),
        (show HasFDerivAt (fun z : DiscSpace a m => discFun c σ z 1)
          ((ContinuousLinearMap.snd ℝ _ ℝ).comp (ContinuousLinearMap.snd ℝ _ _)) v from
            ((ContinuousLinearMap.snd ℝ (Fin m → ℝ) ℝ).comp (ContinuousLinearMap.snd ℝ
              ((i : ι) → Fin (a i + 1) → ℝ) ((Fin m → ℝ) × ℝ))).hasFDerivAt (x := v))⟩ :
        ∀ i : Fin (1 + 1), HasFDerivAt (fun z => discFun c σ z i)
          ((![σ • ∑ k, (2 * v.2.1 k) •
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) k).comp Y,
            (ContinuousLinearMap.snd ℝ _ ℝ).comp (ContinuousLinearMap.snd ℝ _ _)] :
            Fin (1 + 1) → DiscSpace a m →L[ℝ] ℝ) i) v)
    rw [show fderiv ℝ (discFun c σ) v = _ from h.fderiv]
    funext i
    fin_cases i
    · simp [Y, mul_assoc]
    · rfl
  have he : ∀ y : (Fin m → ℝ) × ℝ, ((0, y) : DiscSpace a m) ∈ tangentSpace N.carrier v := by
    intro y
    rw [hN] at hv ⊢
    exact (mem_tangentSpace_sphereProd hv.1).2 fun k => Finset.sum_eq_zero fun _ _ => mul_zero _
  obtain rfl | rfl : i = 0 ∨ i = 1 := by
    rcases i with ⟨_ | _ | i, hi⟩
    exacts [Or.inl rfl, Or.inr rfl, absurd hi (by omega)]
  · have hpos := hreg j _ (Finset.sum_nonneg fun k _ => sq_nonneg (v.2.1 k)) hlo hhi
    let l := w 0 / (2 * σ * ∑ k, v.2.1 k ^ 2)
    refine ⟨(0, l • v.2.1, w 1), he _, fun i' _ => ?_⟩
    rw [hd]
    obtain rfl | rfl : i' = 0 ∨ i' = 1 := by
      rcases i' with ⟨_ | _ | i', hi⟩
      exacts [Or.inl rfl, Or.inr rfl, absurd hi (by omega)]
    · show σ * ∑ k, 2 * v.2.1 k * (l * v.2.1 k) = w 0
      rw [show ∑ k, 2 * v.2.1 k * (l * v.2.1 k) = 2 * l * ∑ k, v.2.1 k ^ 2 by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring]
      simp only [l]
      field_simp
    · rfl
  · refine ⟨(0, 0, w 1), he _, fun i' hi' => ?_⟩
    obtain rfl : i' = 1 := le_antisymm (Fin.le_last i') hi'
    rw [hd]
    rfl

variable [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}
  {Z : (symmMonoidalFun (PBordStrGamma F E n (1 + 1)) C).Obj}

/-- **Both parts of a torus cut at a height are invertible** if the middle object and the whole
product with the torus are. -/
theorem invHor_sides_of_torus_cut (hC : IsSymmetricMonoidalComplete C)
    (N : StructuredSubset F E n (DiscSpace a m)) (hN : N.carrier = sphereProd a ×ˢ univ)
    (hn : n = ∑ i, a i + m + 1) (hσ : σ ≠ 0) (hP : ClosedInvertible Z (withCircles a m))
    (T : Cuts 2 0)
    (hlo : ∀ h ∈ Icc (0 : ℝ) (2 * m), T.right 0 0 < c + σ * h)
    (hhi : ∀ h ∈ Icc (0 : ℝ) (2 * m), c + σ * h < T.left 0 (2 : Fin 3))
    (hmid : ∀ h, T.left 0 (1 : Fin 3) ≤ c + σ * h → c + σ * h ≤ T.right 0 (1 : Fin 3) →
      1 / 4 ≤ h ∧ h ≤ 3 / 4)
    (hobj : ∀ h : N.Fits (discFun c σ)
        ((T.select (SimplexCategory.δ 2) (𝟙 _)).select (SimplexCategory.δ 0) (𝟙 _)),
      InvObj C Z (N.cell (discFun c σ) contDiff_discFun _ h).toObj)
    (h : (torusExtension N hN hn).Fits (torusFun c σ) T) :
    InvHor C Z (((torusExtension N hN hn).cell (torusFun c σ) contDiff_torusFun T h).horFace 2) ∧
      InvHor C Z (((torusExtension N hN hn).cell (torusFun c σ) contDiff_torusFun T h).horFace
          0) := by
  refine invHor_sides_of_invHor hC _ ?_ fun i => ?_
  · rw [Cell.horFace, StructuredSubset.reindex_cell]
    refine hP (torusExtension N hN hn) rfl (fun x => c + σ * torusLevel x)
      (contDiff_const.add (contDiff_const.mul contDiff_torusLevel))
      (T.select (SimplexCategory.δ 1) (𝟙 _)) fun v hv => ?_
    exact ⟨hlo _ ⟨torusLevel_nonneg hv.1, torusLevel_le hv.1⟩,
      hhi _ ⟨torusLevel_nonneg hv.1, torusLevel_le hv.1⟩⟩
  · simp only [Cell.horFace, StructuredSubset.reindex_cell]
    obtain rfl | rfl : i = 0 ∨ i = 1 := Fin.exists_fin_two.1 ⟨i, rfl⟩
    · have hr : ∀ y : Fin (1 + 1) → ℝ,
          ((T.select (SimplexCategory.δ 2) (𝟙 _)).select (SimplexCategory.δ 0) (𝟙 _)).InBox y →
          ∀ h, 0 ≤ h → y 0 = c + σ * h → h ≤ 3 / 4 := by
        intro y hy h h0 hyh
        obtain ⟨hl, hr⟩ : T.left 0 (1 : Fin 3) < y 0 ∧ y 0 < T.right 0 (1 : Fin 3) := hy 0
        exact (hmid h (by linarith) (by linarith)).2
      have hD : N.Fits (discFun c σ)
          ((T.select (SimplexCategory.δ 2) (𝟙 _)).select (SimplexCategory.δ 0) (𝟙 _)) := by
        refine fits_discFun N hN hσ hr fun j h h0 hl hh => ?_
        obtain rfl : j = (0 : Fin 1) := Fin.fin_one_eq_zero j
        exact lt_of_lt_of_le (by norm_num) (hmid h hl hh).1
      exact (invObj_toObj_congr hC (valueClass_congr C Z
        (piZero_mk_cell_disc_eq N hN hn (by norm_num) hr hD _))).2 (hobj hD)
    · refine StructuredSubset.invObj_cell_of_forall_not_inBox hC _ _ _ fun v hv hbox => ?_
      obtain ⟨hl, hr⟩ : T.left 0 (0 : Fin 3) < c + σ * torusLevel v ∧
        c + σ * torusLevel v < T.right 0 (0 : Fin 3) := hbox 0
      exact lt_asymm hr (hlo _ ⟨torusLevel_nonneg hv.1, torusLevel_le hv.1⟩)

/-- **The disc part of a cut torus is an invertible 1-morphism of the disc.** -/
theorem invHor_cell_disc_of_torus_cut (hC : IsSymmetricMonoidalComplete C)
    (N : StructuredSubset F E n (DiscSpace a m)) (hN : N.carrier = sphereProd a ×ˢ univ)
    (hn : n = ∑ i, a i + m + 1) (hσ : σ ≠ 0) (hP : ClosedInvertible Z (withCircles a m))
    (T : Cuts 2 0)
    (hlo : ∀ h ∈ Icc (0 : ℝ) (2 * m), T.right 0 0 < c + σ * h)
    (hhi : ∀ h ∈ Icc (0 : ℝ) (2 * m), c + σ * h < T.left 0 (2 : Fin 3))
    (hmid : ∀ h, T.left 0 (1 : Fin 3) ≤ c + σ * h → c + σ * h ≤ T.right 0 (1 : Fin 3) →
      1 / 4 ≤ h ∧ h ≤ 3 / 4)
    (hobj : ∀ h : N.Fits (discFun c σ)
        ((T.select (SimplexCategory.δ 2) (𝟙 _)).select (SimplexCategory.δ 0) (𝟙 _)),
      InvObj C Z (N.cell (discFun c σ) contDiff_discFun _ h).toObj)
    {i : Fin 3} (hi : i = 2 ∨ i = 0)
    (hside : ∀ y : Fin (1 + 1) → ℝ, (T.select (SimplexCategory.δ i) (𝟙 _)).InBox y →
      ∀ h, 0 ≤ h → y 0 = c + σ * h → h ≤ 3 / 4)
    (h : N.Fits (discFun c σ) (T.select (SimplexCategory.δ i) (𝟙 _))) :
    InvHor C Z (N.cell (discFun c σ) contDiff_discFun _ h) := by
  have hT : (torusExtension N hN hn).Fits (torusFun c σ) T := by
    refine fits_torusExtension N hN hn hσ T fun x hx j hl hh => ?_
    have hI : torusLevel x ∈ Icc (0 : ℝ) (2 * m) := ⟨torusLevel_nonneg hx, torusLevel_le hx⟩
    obtain rfl | rfl | rfl : j = (0 : Fin 3) ∨ j = (1 : Fin 3) ∨ j = (2 : Fin 3) := by
      rcases j with ⟨_ | _ | _ | j, hj⟩
      exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl),
        absurd hj (show ¬ j + 3 < 3 by omega)]
    · exact absurd hh (not_le.2 (hlo _ hI))
    · obtain ⟨h1, h2⟩ := hmid _ hl hh
      constructor <;> linarith
    · exact absurd hl (not_le.2 (hhi _ hI))
  have key := invHor_sides_of_torus_cut hC N hN hn hσ hP T hlo hhi hmid hobj hT
  rcases hi with rfl | rfl
  · refine (invHor_congr hC (piZero_mk_cell_disc_eq N hN hn (by norm_num) hside h
      (hT.select _ _))).1 ?_
    have := key.1
    rwa [Cell.horFace, StructuredSubset.reindex_cell] at this
  · refine (invHor_congr hC (piZero_mk_cell_disc_eq N hN hn (by norm_num) hside h
      (hT.select _ _))).1 ?_
    have := key.2
    rwa [Cell.horFace, StructuredSubset.reindex_cell] at this

end HigherBord.Torus
