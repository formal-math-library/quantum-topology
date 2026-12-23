import Canon.Lemmas.Bordism.Torus.ProductInduction

/-!
# The middle objects of the cuts, and the conclusion on products of spheres

The part of `Q × ℝ^(μ+1) × ℝ` over levels `c + σ |y|²` with `|y|²` away from zero is
`Q × S^μ × ℝ²` with the coordinates of the plane as functions.  So the middle objects have
invertible values as soon as the objects `B × ℝ²`, `B` a product of spheres with a circle factor,
have, and then the induction gives all closed products of spheres and their disc halves.

## Main definitions

* `HigherBord.Torus.ObjectInvertible Z b`: the objects `B × ℝ²` have invertible values.

## Main results

* `HigherBord.Torus.middleInvertible_of_objectInvertible`: the reduction.
* `HigherBord.Torus.closedInvertible_of_tori_of_objects`: all closed products of spheres.
* `HigherBord.Torus.invHor_cell_disc`: the half of a closed product given by a disc.
-/

noncomputable section

open Bundle Set Function CategoryTheory Simplicial Opposite HigherCat HigherCat.TwoFold
open scoped ContDiff

namespace HigherBord.Torus

/-- The ambient space of a product of spheres and a plane. -/
abbrev PlaneSpace {κ : Type} (b : κ → ℕ) : Type :=
  ((i : κ) → Fin (b i + 1) → ℝ) × (Fin (1 + 1) → ℝ)

/-- The product of the spheres and a sphere of dimension `μ`. -/
abbrev sphereDims {κ : Type} (b : κ → ℕ) (μ : ℕ) : Option κ → ℕ := fun o => o.elim μ b

variable {κ : Type} [Fintype κ] {b : κ → ℕ} {μ : ℕ}
  {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {n : ℕ}

/-- The coordinates of the plane fit every intervals. -/
theorem fits_snd (N : StructuredSubset F E n (PlaneSpace b))
    (hN : N.carrier = sphereProd b ×ˢ univ) (J : Cuts 0 0) : N.Fits Prod.snd J := by
  refine ⟨⟨sphereProd b ×ˢ Icc (fun i => J.left i 0) (fun i => J.right i (Fin.last _)),
    fun v hv => hN ▸ ⟨hv.1, mem_univ _⟩, (isCompact_sphereProd _).prod isCompact_Icc,
    fun v hv hv' => ⟨(hN ▸ hv : v ∈ sphereProd b ×ˢ univ).1, fun i => (hv' i).1.le,
      fun i => (hv' i).2.le⟩⟩, fun i j v hv _ _ _ w => ⟨(0, w), ?_, fun i' _ => ?_⟩⟩
  · rw [hN] at hv ⊢
    exact (mem_tangentSpace_sphereProd hv.1).2 fun k => Finset.sum_eq_zero fun _ _ => mul_zero _
  · rw [fderiv_snd]
    rfl

variable [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}
  {Z : (symmMonoidalFun (PBordStrGamma F E n (1 + 1)) C).Obj}

/-- The objects `B × ℝ²`, `B` the product of the spheres of dimensions `b`, cut by the coordinates
of the plane, have invertible values for every structure. -/
def ObjectInvertible (Z : (symmMonoidalFun (PBordStrGamma F E n (1 + 1)) C).Obj) (b : κ → ℕ) :
    Prop :=
  ∀ (N : StructuredSubset F E n (PlaneSpace b)) (hN : N.carrier = sphereProd b ×ˢ univ)
    (J : Cuts 0 0), InvObj C Z (N.cell Prod.snd contDiff_snd J (fits_snd N hN J)).toObj

/-- **The middle objects**: they are products with one more sphere. -/
theorem middleInvertible_of_objectInvertible (hC : IsSymmetricMonoidalComplete C)
    (hn : n = ∑ i, b i + μ + 2) (hO' : ObjectInvertible Z (sphereDims b μ)) :
    MiddleInvertible Z b (μ + 1) := by
  intro N hN c σ hσ J hJ hFit
  let lev : (Fin (1 + 1) → ℝ) → ℝ := fun y => (y 0 - c) / σ
  have hlev : ∀ y, c + σ * lev y = y 0 := fun y => by simp only [lev]; field_simp; ring
  let k : PlaneSpace (sphereDims b μ) → DiscSpace b (μ + 1) := fun z =>
    (fun i => z.1 (some i), √(liftPos (lev z.2)) • z.1 none, z.2 1)
  let g : DiscSpace b (μ + 1) → PlaneSpace (sphereDims b μ) := fun v =>
    (fun o => match o with
      | none => (√(liftPos (sumSq v.2.1)))⁻¹ • v.2.1
      | some i => v.1 i, discFun c σ v)
  have hlevd : ContDiff ℝ ∞ lev := ((contDiff_apply ℝ ℝ 0).sub contDiff_const).div_const σ
  have hlevc : Continuous lev := hlevd.continuous
  have hk : ContDiff ℝ ∞ k := by
    refine ((contDiff_pi (F' := fun i : κ => Fin (b i + 1) → ℝ)).2 fun i => ?_).prodMk
        (ContDiff.prodMk
      ((contDiff_sqrt_liftPos.comp (hlevd.comp contDiff_snd)).smul ?_)
      ((contDiff_apply ℝ ℝ 1).comp contDiff_snd))
    · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun o => Fin (sphereDims b μ o + 1) → ℝ)
        (some i)).comp (ContinuousLinearMap.fst ℝ _ (Fin (1 + 1) → ℝ))).contDiff (𝕜 := ℝ)
    · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun o => Fin (sphereDims b μ o + 1) → ℝ)
        none).comp (ContinuousLinearMap.fst ℝ _ (Fin (1 + 1) → ℝ))).contDiff (𝕜 := ℝ)
  have hg : ContDiff ℝ ∞ g := by
    refine (contDiff_pi.2 fun o => ?_).prodMk contDiff_discFun
    rcases o with _ | i
    · exact ((contDiff_sqrt_liftPos.comp (contDiff_sumSq.comp
        (contDiff_fst.comp contDiff_snd))).inv fun _ =>
          Real.sqrt_ne_zero'.2 (liftPos_pos _)).smul (contDiff_fst.comp contDiff_snd)
    · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun i : κ => Fin (b i + 1) → ℝ) i).comp
        (ContinuousLinearMap.fst ℝ _ ((Fin (μ + 1) → ℝ) × ℝ))).contDiff (𝕜 := ℝ)
  have hM' : IsSubmanifold n (sphereProd (sphereDims b μ) ×ˢ (univ : Set (Fin (1 + 1) → ℝ))) := by
    have h := isSubmanifold_sphereProd (W := Fin (1 + 1) → ℝ) (sphereDims b μ)
    rwa [Fintype.sum_option, Module.finrank_fin_fun, show sphereDims b μ none +
      ∑ i, sphereDims b μ (some i) + (1 + 1) = n from (by omega : μ + ∑ i, b i + (1 + 1) = n)] at h
  have hksq : ∀ z : PlaneSpace (sphereDims b μ), z.1 ∈ sphereProd (sphereDims b μ) →
      1 / 8 ≤ lev z.2 → sumSq (k z).2.1 = lev z.2 := fun z hz h => by
    show sumSq (√(liftPos (lev z.2)) • z.1 none) = lev z.2
    rw [sumSq_smul, liftPos_of_le h, Real.sq_sqrt (by linarith)]
    show lev z.2 * sumSq (z.1 none) = lev z.2
    rw [show sumSq (z.1 none) = 1 from hz none, mul_one]
  have hfk : ∀ z : PlaneSpace (sphereDims b μ), z.1 ∈ sphereProd (sphereDims b μ) →
      1 / 8 ≤ lev z.2 → discFun c σ (k z) = z.2 := fun z hz h => by
    funext i
    obtain rfl | rfl : i = 0 ∨ i = 1 := by
      rcases i with ⟨_ | _ | i, hi⟩
      exacts [Or.inl rfl, Or.inr rfl, absurd hi (by omega)]
    · show c + σ * sumSq (k z).2.1 = z.2 0
      rw [hksq z hz h, hlev]
    · rfl
  let O : Set (PlaneSpace (sphereDims b μ)) := {z | 1 / 8 < lev z.2}
  have hO : IsOpen O := isOpen_lt continuous_const (hlevc.comp continuous_snd)
  have hkM : MapsTo k ((sphereProd (sphereDims b μ) ×ˢ univ) ∩ O) N.carrier := fun z hz =>
    hN ▸ ⟨fun i => hz.1.1 (some i), mem_univ _⟩
  have hgk : LeftInvOn g k ((sphereProd (sphereDims b μ) ×ˢ univ) ∩ O) := fun z hz => by
    have h8 : 1 / 8 < lev z.2 := hz.2
    refine Prod.ext (funext fun o => ?_) (hfk z hz.1.1 h8.le)
    rcases o with _ | i
    · show (√(liftPos (sumSq (k z).2.1)))⁻¹ • √(liftPos (lev z.2)) • z.1 none = z.1 none
      rw [hksq z hz.1.1 h8.le, smul_smul, inv_mul_cancel₀ (Real.sqrt_ne_zero'.2 (liftPos_pos _)),
        one_smul]
    · rfl
  let ψ : PlaneSpace (sphereDims b μ) → PlaneSpace (sphereDims b μ) := fun z =>
    (z.1, ![c + σ * max (lev z.2) (1 / 6), z.2 1])
  have hψc : Continuous ψ := by
    refine continuous_fst.prodMk (continuous_pi fun i => ?_)
    obtain rfl | rfl : i = 0 ∨ i = 1 := by
      rcases i with ⟨_ | _ | i, hi⟩
      exacts [Or.inl rfl, Or.inr rfl, absurd hi (by omega)]
    · show Continuous fun z : PlaneSpace (sphereDims b μ) => c + σ * max (lev z.2) (1 / 6)
      exact continuous_const.add
        (continuous_const.mul ((hlevc.comp continuous_snd).max continuous_const))
    · show Continuous fun z : PlaneSpace (sphereDims b μ) => z.2 1
      exact (continuous_apply (1 : Fin (1 + 1))).comp continuous_snd
  have hψ : ∀ z ∈ sphereProd (sphereDims b μ) ×ˢ (univ : Set (Fin (1 + 1) → ℝ)),
      ψ z ∈ (sphereProd (sphereDims b μ) ×ˢ univ) ∩ O := fun z hz => by
    refine ⟨⟨hz.1, mem_univ _⟩, ?_⟩
    show 1 / 8 < (c + σ * max (lev z.2) (1 / 6) - c) / σ
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hσ]
    linarith [le_max_right (lev z.2) (1 / 6)]
  have hψt : ∀ z ∈ sphereProd (sphereDims b μ) ×ˢ (univ : Set (Fin (1 + 1) → ℝ)),
      tangentSpace (sphereProd (sphereDims b μ) ×ˢ (univ : Set (Fin (1 + 1) → ℝ))) (ψ z) =
        tangentSpace (sphereProd (sphereDims b μ) ×ˢ univ) z := fun z hz => by
    ext u
    exact (mem_tangentSpace_sphereProd (z := ψ z) hz.1).trans
      (mem_tangentSpace_sphereProd (z := z) hz.1).symm
  let N' := N.pullChart hM' hk hg hO hkM hgk hψc hψ hψt
  have hlevf : ∀ v : DiscSpace b (μ + 1), lev (discFun c σ v) = sumSq v.2.1 := fun v => by
    show (c + σ * sumSq v.2.1 - c) / σ = _
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hσ]
  have hbox : ∀ y, J.InBox y → 1 / 4 ≤ lev y := fun y hy => by
    obtain ⟨hl, hr⟩ : J.left 0 0 < y 0 ∧ y 0 < J.right 0 0 := hy 0
    exact (hJ (lev y) (by rw [hlev]; exact hl.le) (by rw [hlev]; exact hr.le)).1
  have hsy : Continuous fun v : DiscSpace b (μ + 1) => sumSq v.2.1 :=
    contDiff_sumSq.continuous.comp (continuous_fst.comp continuous_snd)
  refine (invObj_toObj_congr hC (valueClass_congr C Z
    (StructuredSubset.piZero_mk_cell_pullChart N hM' hk hg hO hkM hgk hψc hψ hψt
    (O₁ := {z : PlaneSpace (sphereDims b μ) | 1 / 6 < lev z.2})
    (isOpen_lt continuous_const (hlevc.comp continuous_snd)) ?_
    (O₂ := {v : DiscSpace b (μ + 1) | 1 / 6 < sumSq v.2.1}) (isOpen_lt continuous_const hsy)
    ?_ ?_ ?_ contDiff_discFun contDiff_snd ?_
    (K₁ := {z : PlaneSpace (sphereDims b μ) | 1 / 4 ≤ lev z.2})
    (isClosed_le continuous_const (hlevc.comp continuous_snd))
    (fun z hz => lt_of_lt_of_le (by norm_num) (show 1 / 4 ≤ lev z.2 from hz))
    (fun z _ hz => hbox _ hz)
    (K₂ := {v : DiscSpace b (μ + 1) | 1 / 4 ≤ sumSq v.2.1}) (isClosed_le continuous_const hsy)
    (fun v hv => lt_of_lt_of_le (by norm_num) (show 1 / 4 ≤ sumSq v.2.1 from hv))
    (fun v _ hv => show 1 / 4 ≤ sumSq v.2.1 from hlevf v ▸ hbox _ hv)
    hFit (fits_snd N' rfl J)))).1 (hO' N' rfl J)
  · intro z hz
    have h6 : 1 / 6 < lev z.2 := hz.2
    show ψ z = z
    refine Prod.ext rfl (funext fun i => ?_)
    obtain rfl | rfl : i = 0 ∨ i = 1 := by
      rcases i with ⟨_ | _ | i, hi⟩
      exacts [Or.inl rfl, Or.inr rfl, absurd hi (by omega)]
    · show c + σ * max (lev z.2) (1 / 6) = z.2 0
      rw [max_eq_left h6.le, hlev]
    · rfl
  · intro z hz
    have h6 : 1 / 6 < lev z.2 := hz.2
    refine ⟨hkM ⟨hz.1, show 1 / 8 < lev z.2 by linarith⟩, ?_⟩
    show 1 / 6 < sumSq (k z).2.1
    rwa [hksq z hz.1.1 (by linarith)]
  · intro v hv
    have h6 : 1 / 6 < sumSq v.2.1 := hv.2
    refine ⟨⟨?_, mem_univ _⟩, show 1 / 6 < lev (discFun c σ v) by rwa [hlevf]⟩
    rintro (_ | i)
    · show sumSq ((√(liftPos (sumSq v.2.1)))⁻¹ • v.2.1) = 1
      rw [sumSq_smul, liftPos_of_le (by linarith), inv_pow, Real.sq_sqrt (by linarith),
        inv_mul_cancel₀ (by linarith)]
    · exact (hN ▸ hv.1 : v ∈ sphereProd b ×ˢ univ).1 i
  · intro v hv
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    show √(liftPos (lev (discFun c σ v))) • (√(liftPos (sumSq v.2.1)))⁻¹ • v.2.1 = v.2.1
    rw [hlevf, smul_smul, mul_inv_cancel₀ (Real.sqrt_ne_zero'.2 (liftPos_pos _)), one_smul]
  · intro z hz
    have h6 : 1 / 6 < lev z.2 := hz.2
    exact hfk z hz.1.1 (by linarith)

omit [Fintype κ] in
/-- **All closed products of spheres have invertible values**, if the tori have and if the objects
`B × ℝ²` have whenever `B` has a circle factor and `B × S¹` an invertible value. -/
theorem closedInvertible_of_tori_of_objects (hC : IsSymmetricMonoidalComplete C)
    (hT : ∀ {ι : Type} [Fintype ι] (a : ι → ℕ), (∀ i, a i = 1) → n = ∑ i, a i + 1 →
      ClosedInvertible Z a)
    (hO : ∀ {ι : Type} [Fintype ι] (a : ι → ℕ), n = ∑ i, a i + 2 → (∃ i, a i = 1) →
      ClosedInvertible Z (fun o : Option ι => o.elim 1 a) → ObjectInvertible Z a)
    [Fintype κ] (a : κ → ℕ) (hn : n = ∑ i, a i + 1) : ClosedInvertible Z a := by
  refine closedInvertible_of_tori_of_middle hC hT (fun b μ hn h hP => ?_) a hn
  refine middleInvertible_of_objectInvertible hC hn (hO _ ?_ ?_ hP)
  · simp [Fintype.sum_option]; omega
  · rcases h with ⟨i, hi⟩ | h
    exacts [⟨some i, hi⟩, ⟨none, h⟩]

variable {m : ℕ} {a : κ → ℕ} {c σ : ℝ}

/-- **The half of a closed product given by a disc is invertible**: the first interval lies below
the centre, the second around levels of squared radius between `1/4` and `7/10`. -/
theorem invHor_cell_disc (hC : IsSymmetricMonoidalComplete C)
    (hP : ClosedInvertible Z (withCircles a m)) (hM : MiddleInvertible Z a m)
    (N : StructuredSubset F E n (DiscSpace a m)) (hN : N.carrier = sphereProd a ×ˢ univ)
    (hn : n = ∑ i, a i + m + 1) (hσ : 0 < σ) (I : Cuts 1 0) (h0 : I.right 0 0 < c)
    (h1 : ∀ h, I.left 0 (1 : Fin 2) ≤ c + σ * h → c + σ * h ≤ I.right 0 (1 : Fin 2) →
      1 / 4 ≤ h ∧ h ≤ 7 / 10)
    (h : N.Fits (discFun c σ) I) : InvHor C Z (N.cell (discFun c σ) contDiff_discFun I h) := by
  let A := max (I.right 0 (1 : Fin 2)) (c + σ * (2 * m)) + 1
  have hA0 := le_max_left (I.right 0 (1 : Fin 2)) (c + σ * (2 * m))
  have hA1 := le_max_right (I.right 0 (1 : Fin 2)) (c + σ * (2 * m))
  have hlt : ∀ j, I.left 0 j < I.right 0 j := fun j => (I 0).lt j _
  let T : Cuts 2 0 := Cuts.mk
    (IntSimplex.ofEnds ![I.left 0 (0 : Fin 2), I.left 0 (1 : Fin 2), A]
      ![I.right 0 (0 : Fin 2), I.right 0 (1 : Fin 2), A + 1]
      (fun j => by fin_cases j; exacts [hlt (0 : Fin 2), hlt (1 : Fin 2), lt_add_one A])
      (Fin.monotone_iff_le_succ.2 (Fin.forall_fin_two.2
        ⟨(I 0).a_mono (0 : Fin 2) (1 : Fin 2) (Fin.zero_le _) _,
          show I.left 0 (1 : Fin 2) ≤ A by linarith [hlt (1 : Fin 2)]⟩))
      (Fin.monotone_iff_le_succ.2 (Fin.forall_fin_two.2
        ⟨(I 0).b_mono (0 : Fin 2) (1 : Fin 2) (Fin.zero_le _) _,
          show I.right 0 (1 : Fin 2) ≤ A + 1 by linarith⟩)))
    (I 1)
  have e : T.select (SimplexCategory.δ 2) (𝟙 _) = I := by
    funext i
    obtain rfl | rfl : i = 0 ∨ i = 1 := by
      rcases i with ⟨_ | _ | i, hi⟩
      exacts [Or.inl rfl, Or.inr rfl, absurd hi (by omega)]
    · refine IntSimplex.ext (funext fun j => funext fun s => ?_)
        (funext fun j => funext fun s => ?_)
      all_goals
        rw [ExtSimplex.eq_vertex_zero s]
        rcases j with ⟨_ | _ | j, hj⟩
        exacts [rfl, rfl, absurd hj (show ¬ j + 2 < 2 by omega)]
    · exact IntSimplex.ext rfl rfl
  suffices key : ∀ h, InvHor C Z (N.cell (discFun c σ) contDiff_discFun
      (T.select (SimplexCategory.δ 2) (𝟙 _)) h) by
    rw [← N.cell_congr (e ▸ h : N.Fits (discFun c σ) _) h rfl e]
    exact key _
  intro hT
  refine invHor_cell_disc_of_torus_cut hC N hN hn hσ.ne' hP T ?_ ?_ ?_ ?_ (Or.inl rfl) ?_ hT
  · intro h hh
    show I.right 0 0 < c + σ * h
    nlinarith [hh.1]
  · intro h hh
    show c + σ * h < A
    nlinarith [hh.2]
  · intro h hl hh
    obtain ⟨h4, h7⟩ := h1 h hl hh
    constructor <;> linarith
  · exact fun hF => hM N hN c σ hσ.ne' _ (fun h hl hh => ⟨(h1 h hl hh).1, by
      linarith [(h1 h hl hh).2]⟩) hF
  · intro y hy h _ he
    obtain ⟨-, hr⟩ := hy 0
    change y 0 < I.right 0 (1 : Fin 2) at hr
    by_contra hh
    have hl := hlt (1 : Fin 2)
    have hh' : 3 / 4 < h := lt_of_not_ge hh
    have h7 := (h1 ((I.right 0 (1 : Fin 2) - c) / σ) (by field_simp; linarith)
      (by field_simp; linarith)).2
    rw [div_le_iff₀ hσ] at h7
    nlinarith

end HigherBord.Torus
