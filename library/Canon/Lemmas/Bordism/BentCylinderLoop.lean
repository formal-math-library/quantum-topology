/-
The two bent cylinders glued to a loop of slices.
-/
import Canon.Bordism.Bend
import Canon.Bordism.Gluing
import Canon.Lemmas.Bordism.Cylinder
import Canon.Lemmas.Bordism.CylinderStacking
import Canon.Bordism.Monoidal
import Canon.Lemmas.Manifold.Orientation.Circle
import Canon.Lemmas.Manifold.Orientation.Line

/-!
# The two bent cylinders glued to a loop of slices

Let `M` be a closed oriented manifold and `X` a closed bordism with a map `E : ℝ × M → X`, a
surjective orientation-preserving local diffeomorphism whose only identifications are those of
the translations of the line by even integers: `X` is the product of a circle of length `2` and
`M`.  The cylinder with both ends outgoing is the half `[0, 1]` of this loop of slices and the
cylinder with both ends incoming is the half `[1, 2]`, both reparametrised near their ends so
that the collars of the two seams are translations.

## Main result

* `BordismB.isGluing_bentCylinder_loop`: the two maps exhibit `X` as the gluing of the two bent
  cylinders.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold

noncomputable section

namespace BordismB

open ClosedOrientedManifold

variable {m : ℕ} {M : ClosedOrientedManifold m}

/-- The relabelling of an incoming end along `f` and then along `f'` is the relabelling along
the composite, also in a gluing. -/
theorem IsGluing.relabelIn_relabelIn_right {P N N' N'' Q : ClosedOrientedManifold m}
    {W₁ : BordismB P N''} {W₂ : BordismB N Q} {X : BordismB P Q}
    (f : N'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier) (hf : N'.orientation.Preserves N.orientation f)
    (f' : N''.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier)
    (hf' : N''.orientation.Preserves N'.orientation f')
    (h : N''.orientation.Preserves N.orientation (f'.trans f)) {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} :
    IsGluing W₁ (W₂.relabelIn (f'.trans f) h) X j₁ j₂ →
      IsGluing W₁ ((W₂.relabelIn f hf).relabelIn f' hf') X j₁ j₂ :=
  id

/-- An increasing smooth function of the line preserves its orientation. -/
theorem preservesAt_lineOrientation_of_deriv_pos {φ : ℝ → ℝ} {t : ℝ} (h : 0 < deriv φ t) :
    lineOrientation.PreservesAt lineOrientation φ t := by
  refine Orientation.preservesAt_real_of_deriv_pos rfl rfl ?_
  exact h

/-- The map of the cylinder to the line times `M` given by an increasing function of the height
is a local diffeomorphism at the points of height strictly between `0` and `1`. -/
theorem isLocalDiffeomorphAt_heightMap {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hd : ∀ t, 0 < deriv φ t) {q : Icc (0 : ℝ) 1 × M.carrier} (h₀ : 0 < (q.1 : ℝ))
    (h₁ : (q.1 : ℝ) < 1) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞
      (fun p : Icc (0 : ℝ) 1 × M.carrier => (φ p.1, p.2)) q := by
  have hV : IsOpen (range φ ∩ Function.invFun φ ⁻¹' Ioo 0 1) :=
    (MonotoneInterpolation.contDiffOn_invFun hφ hd).continuousOn.isOpen_inter_preimage
      (MonotoneInterpolation.isOpen_range_of_deriv_pos hφ hd) isOpen_Ioo
  exact (isRealCoord_Icc (a := 0) (b := 1)).isLocalDiffeomorphAt_prod (I := 𝓡 m)
    (N := M.carrier) isRealCoord_real (U := Ioo 0 1)
    (V := range φ ∩ Function.invFun φ ⁻¹' Ioo 0 1) isOpen_Ioo hV (φ := φ)
    (ψ := Function.invFun φ) hφ.contDiffOn
    ((MonotoneInterpolation.contDiffOn_invFun hφ hd).mono inter_subset_left)
    (fun t ht _ => ⟨⟨mem_range_self t, by
      show Function.invFun φ (φ t) ∈ Ioo 0 1
      rwa [MonotoneInterpolation.invFun_apply hd t]⟩, mem_univ _⟩)
    (fun s hs _ => ⟨hs.2, Ioo_subset_Icc_self hs.2⟩)
    (fun t _ _ => MonotoneInterpolation.invFun_apply hd t)
    (fun s hs _ => MonotoneInterpolation.apply_invFun hs.1) ⟨h₀, h₁⟩

/-- The map of the cylinder to the line times `M` given by an increasing function of the height
preserves orientation below the height `1`. -/
theorem preservesAt_heightMap {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hd : ∀ t, 0 < deriv φ t)
    {q : Icc (0 : ℝ) 1 × M.carrier} (h₁ : (q.1 : ℝ) < 1) :
    ((Manifold.Orientation.icc 0 1).prod M.orientation).PreservesAt
      (lineOrientation.prod M.orientation)
      (fun p : Icc (0 : ℝ) 1 × M.carrier => (φ p.1, p.2)) q := by
  have hv : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) q.1 :=
    (contMDiff_subtypeVal_Icc (n := 1) _).mdifferentiableAt one_ne_zero
  have hφ' : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ (q.1 : ℝ) :=
    (hφ.differentiable (by simp) _).mdifferentiableAt
  exact Orientation.PreservesAt.prodMap
    ((preservesAt_lineOrientation_of_deriv_pos (hd _)).comp
      (Orientation.preservesAt_subtypeVal_icc h₁) hφ' hv)
    (Orientation.preservesAt_id M.orientation q.2) (hφ'.comp q.1 hv) mdifferentiableAt_id

/-- **The two bent cylinders glue to the loop of slices.**  The cylinder with both ends outgoing
goes to the slices of parameters `[0, 1]` and the cylinder with both ends incoming, read from
`M ⊔ M.reverse`, to those of parameters `[1, 2]`. -/
theorem isGluing_bentCylinder_loop
    {X : BordismB (ClosedOrientedManifold.empty m) (ClosedOrientedManifold.empty m)}
    {E : ℝ × M.carrier → X.carrier}
    (hloc : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ E)
    (hor : (lineOrientation.prod M.orientation).Preserves X.orientation E)
    (hiff : ∀ (s s' : ℝ) (x x' : M.carrier),
      E (s, x) = E (s', x') ↔ x = x' ∧ ∃ k : ℤ, s - s' = 2 * k)
    (hsurj : Function.Surjective E) {β : ℝ → ℝ} (hβ : IsCylinderReparam β) :
    IsGluing (cylinder M).bendIn
      ((cylinder M).bendOut.relabelIn (sumComm M M.reverse) (preserves_sumComm M M.reverse)) X
      (fun w => E (β ((cylinderDiffeomorph M w).1 : ℝ), (cylinderDiffeomorph M w).2))
      (fun w => E (1 + β ((cylinderDiffeomorph M w).1 : ℝ), (cylinderDiffeomorph M w).2)) := by
  set e := cylinderDiffeomorph M with he
  have hmem : ∀ q : Icc (0 : ℝ) 1 × M.carrier, β (q.1 : ℝ) ∈ Icc (0 : ℝ) 1 := fun q =>
    ⟨hβ.nonneg q.1.2.1, hβ.le_one q.1.2.2⟩
  -- two points of a half with the same image
  have hinj : ∀ c : ℝ, ∀ q q' : Icc (0 : ℝ) 1 × M.carrier,
      E (c + β (q.1 : ℝ), q.2) = E (c + β (q'.1 : ℝ), q'.2) → q = q' := by
    intro c q q' h
    obtain ⟨hx, k, hk⟩ := (hiff _ _ _ _).1 h
    have h1 := hmem q
    have h2 := hmem q'
    have hk1 : (-1 : ℤ) < k := by
      exact_mod_cast (show (-1 : ℝ) < k by linarith [h1.1, h1.2, h2.1, h2.2])
    have hk2 : k < (1 : ℤ) := by
      exact_mod_cast (show (k : ℝ) < 1 by linarith [h1.1, h1.2, h2.1, h2.2])
    obtain rfl : k = 0 := by omega
    refine Prod.ext (Subtype.ext (hβ.strictMono.injective ?_)) hx
    push_cast at hk
    linarith
  have einj : ∀ a b : (cylinder M).carrier, e a = e b → a = b := fun a b h => e.injective h
  -- the collars of the two halves
  have hzero : halfLineCoord (halfLineMk 0) = 0 := halfLineCoord_mk_of_nonneg le_rfl
  have hβin : ∀ (u : ℝ) (x : M.carrier), 0 ≤ u → u ≤ 1 / 14 →
      β ((e ((cylinder M).inCollar (halfLineMk u, x))).1 : ℝ) = u := by
    intro u x h0 h1
    rw [he, cylinderDiffeomorph_inCollar, cylinderInCollar_fst, halfLineCoord_mk_of_nonneg h0,
      hβ.apply_collarProfile h0 h1]
  have hβout : ∀ (u : ℝ) (x : M.carrier), 0 ≤ u → u ≤ 1 / 14 →
      β ((e ((cylinder M).outCollar (halfLineMk u, x))).1 : ℝ) = 1 - u := by
    intro u x h0 h1
    rw [he, cylinderDiffeomorph_outCollar, cylinderOutCollar_fst, halfLineCoord_mk_of_nonneg h0,
      hβ.apply_one_sub_collarProfile h0 h1]
  have hin2 : ∀ p, (e ((cylinder M).inCollar p)).2 = p.2 := fun p => by
    rw [he, cylinderDiffeomorph_inCollar]; rfl
  have hout2 : ∀ p, (e ((cylinder M).outCollar p)).2 = p.2 := fun p => by
    rw [he, cylinderDiffeomorph_outCollar]; rfl
  have hend : ∀ (w : (cylinder M).carrier), (e w).1 = (0 : ℝ) ∨ (e w).1 = (1 : ℝ) →
      ∃ y : (M.sum M.reverse).carrier,
        w = (cylinder M).bendIn.outCollar (halfLineMk 0, y) := by
    intro w hw
    rcases hw with hw | hw
    · refine ⟨Sum.inr (e w).2, einj _ _ (Prod.ext (Subtype.ext ?_)
        (hin2 (halfLineMk 0, (e w).2)).symm)⟩
      rw [hw]
      refine hβ.strictMono.injective ?_
      rw [hβ.apply_zero]
      exact (hβin 0 _ le_rfl (by norm_num)).symm
    · refine ⟨Sum.inl (e w).2, einj _ _ (Prod.ext (Subtype.ext ?_)
        (hout2 (halfLineMk 0, (e w).2)).symm)⟩
      rw [hw]
      refine hβ.strictMono.injective ?_
      rw [hβ.apply_one]
      exact ((hβout 0 _ le_rfl (by norm_num)).trans (sub_zero 1)).symm
  -- the seam
  have hseam : ∀ y : (M.sum M.reverse).carrier,
      E (β ((e ((cylinder M).bendIn.outCollar (halfLineMk 0, y))).1 : ℝ),
        (e ((cylinder M).bendIn.outCollar (halfLineMk 0, y))).2) =
      E (1 + β ((e (((cylinder M).bendOut.relabelIn (sumComm M M.reverse)
        (preserves_sumComm M M.reverse)).inCollar (halfLineMk 0, y))).1 : ℝ),
        (e (((cylinder M).bendOut.relabelIn (sumComm M M.reverse)
          (preserves_sumComm M M.reverse)).inCollar (halfLineMk 0, y))).2) := by
    rintro (x | x)
    · show E (β ((e ((cylinder M).outCollar (halfLineMk 0, x))).1 : ℝ), _) =
        E (1 + β ((e ((cylinder M).inCollar (halfLineMk 0, x))).1 : ℝ), _)
      rw [hβout 0 x le_rfl (by norm_num), hβin 0 x le_rfl (by norm_num)]
      exact (hiff _ _ _ _).2 ⟨(hout2 _).trans (hin2 _).symm, 0, by push_cast; ring⟩
    · show E (β ((e ((cylinder M).inCollar (halfLineMk 0, x))).1 : ℝ), _) =
        E (1 + β ((e ((cylinder M).outCollar (halfLineMk 0, x))).1 : ℝ), _)
      rw [hβout 0 x le_rfl (by norm_num), hβin 0 x le_rfl (by norm_num)]
      exact (hiff _ _ _ _).2 ⟨(hin2 _).trans (hout2 _).symm, -1, by push_cast; ring⟩
  -- the two local diffeomorphisms
  have hmap : ∀ c : ℝ, ∀ w : (cylinder M).carrier, 0 < ((e w).1 : ℝ) → ((e w).1 : ℝ) < 1 →
      IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞
          (fun w => E (c + β ((e w).1 : ℝ), (e w).2)) w ∧
        (cylinder M).orientation.PreservesAt X.orientation
          (fun w => E (c + β ((e w).1 : ℝ), (e w).2)) w := by
    intro c w h0 h1
    have hd : ∀ t, 0 < deriv (fun t => c + β t) t := fun t => by
      rw [deriv_const_add]; exact hβ.deriv_pos t
    have l1 := e.isLocalDiffeomorph w
    have l2 := isLocalDiffeomorphAt_heightMap (M := M) (contDiff_const.add hβ.contDiff) hd h0 h1
    have l12 := IsLocalDiffeomorphAt.comp _ _ l1 l2
    have o2 := preservesAt_heightMap (M := M) (contDiff_const.add hβ.contDiff) hd h1
    have o12 := o2.comp (preserves_cylinderDiffeomorph M w) (l2.mdifferentiableAt (by simp))
      (l1.mdifferentiableAt (by simp))
    exact ⟨IsLocalDiffeomorphAt.comp _ _ l12 (hloc _),
      (hor _).comp o12 ((hloc _).mdifferentiableAt (by simp))
        (l12.mdifferentiableAt (by simp))⟩
  have hz : ∀ z : EuclideanHalfSpace 1, halfLineCoord z = z.1 0 := fun _ => rfl
  have hmap0 : (fun w => E (β ((e w).1 : ℝ), (e w).2)) =
      fun w => E (0 + β ((e w).1 : ℝ), (e w).2) := by simp
  refine IsGluing.mk ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩ ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩
  · exact hloc.isLocalHomeomorph.continuous.comp
      (((hβ.contDiff.continuous.comp
        (continuous_subtype_val.comp (continuous_fst.comp e.continuous)))).prodMk
        (continuous_snd.comp e.continuous))
  · exact hloc.isLocalHomeomorph.continuous.comp
      ((continuous_const.add (hβ.contDiff.continuous.comp
        (continuous_subtype_val.comp (continuous_fst.comp e.continuous)))).prodMk
        (continuous_snd.comp e.continuous))
  · exact fun w w' h => einj _ _ (hinj 0 _ _ (by simp only [zero_add]; exact h))
  · exact fun w w' h => einj _ _ (hinj 1 _ _ h)
  · refine eq_univ_of_forall fun z => ?_
    obtain ⟨⟨s, x⟩, rfl⟩ := hsurj z
    set k : ℤ := ⌊s / 2⌋ with hk
    have h1 : (k : ℝ) ≤ s / 2 := Int.floor_le _
    have h2 : s / 2 < k + 1 := Int.lt_floor_add_one _
    by_cases h : s - 2 * k ≤ 1
    · obtain ⟨u, hu, hβu⟩ := hβ.exists_eq (s := s - 2 * k) ⟨by linarith, h⟩
      refine Or.inl ⟨e.symm (⟨u, hu⟩, x), ?_⟩
      simp only [Diffeomorph.apply_symm_apply, hβu]
      exact (hiff _ _ _ _).2 ⟨rfl, -k, by push_cast; ring⟩
    · obtain ⟨u, hu, hβu⟩ := hβ.exists_eq (s := s - 2 * k - 1) ⟨by linarith, by linarith⟩
      refine Or.inr ⟨e.symm (⟨u, hu⟩, x), ?_⟩
      simp only [Diffeomorph.apply_symm_apply, hβu]
      exact (hiff _ _ _ _).2 ⟨rfl, -k, by push_cast; ring⟩
  · intro w₁ w₂
    constructor
    · intro h
      obtain ⟨hx, k, hk⟩ := (hiff _ _ _ _).1 h
      have h1 := hmem (e w₁)
      have h2 := hmem (e w₂)
      have hk1 : (-2 : ℤ) < k := by
        exact_mod_cast (show (-2 : ℝ) < k by linarith [h1.1, h1.2, h2.1, h2.2])
      have hk2 : k < (1 : ℤ) := by
        exact_mod_cast (show (k : ℝ) < 1 by linarith [h1.1, h1.2, h2.1, h2.2])
      have hw : (e w₁).1 = (0 : ℝ) ∨ (e w₁).1 = (1 : ℝ) := by
        rcases (show k = 0 ∨ k = -1 by omega) with rfl | rfl <;> push_cast at hk
        · exact Or.inr (hβ.strictMono.injective (by rw [hβ.apply_one]; linarith [h1.2, h2.1]))
        · exact Or.inl (hβ.strictMono.injective (by rw [hβ.apply_zero]; linarith [h1.1, h2.2]))
      obtain ⟨y, hy⟩ := hend w₁ hw
      subst hy
      exact ⟨y, rfl, einj _ _ (hinj 1 _ _ (h.symm.trans (hseam y)))⟩
    · rintro ⟨y, rfl, rfl⟩
      exact hseam y
  · intro w hw
    refine (hmap0 ▸ hmap 0 w (lt_of_le_of_ne (e w).1.2.1 fun h => hw ?_)
      (lt_of_le_of_ne (e w).1.2.2 fun h => hw ?_)).1
    · obtain ⟨y, hy⟩ := hend w (Or.inl h.symm); exact ⟨_, hzero, hy.symm⟩
    · obtain ⟨y, hy⟩ := hend w (Or.inr h); exact ⟨_, hzero, hy.symm⟩
  · intro w hw
    refine (hmap0 ▸ hmap 0 w (lt_of_le_of_ne (e w).1.2.1 fun h => hw ?_)
      (lt_of_le_of_ne (e w).1.2.2 fun h => hw ?_)).2
    · obtain ⟨y, hy⟩ := hend w (Or.inl h.symm); exact ⟨_, hzero, hy.symm⟩
    · obtain ⟨y, hy⟩ := hend w (Or.inr h); exact ⟨_, hzero, hy.symm⟩
  · intro w hw
    refine (hmap 1 w (lt_of_le_of_ne (e w).1.2.1 fun h => hw ?_)
      (lt_of_le_of_ne (e w).1.2.2 fun h => hw ?_)).1
    · obtain ⟨x, hx⟩ : ∃ x, w = (cylinder M).inCollar (halfLineMk 0, x) :=
        ⟨(e w).2, einj _ _ (Prod.ext (Subtype.ext (hβ.strictMono.injective
          (by rw [← h, hβ.apply_zero, hβin 0 _ le_rfl (by norm_num)])))
          (hin2 (halfLineMk 0, (e w).2)).symm)⟩
      exact ⟨(halfLineMk 0, Sum.inl x), hzero, hx.symm⟩
    · obtain ⟨x, hx⟩ : ∃ x, w = (cylinder M).outCollar (halfLineMk 0, x) :=
        ⟨(e w).2, einj _ _ (Prod.ext (Subtype.ext (hβ.strictMono.injective
          (by rw [h, hβ.apply_one, hβout 0 _ le_rfl (by norm_num), sub_zero])))
          (hout2 (halfLineMk 0, (e w).2)).symm)⟩
      exact ⟨(halfLineMk 0, Sum.inr x), hzero, hx.symm⟩
  · intro w hw
    refine (hmap 1 w (lt_of_le_of_ne (e w).1.2.1 fun h => hw ?_)
      (lt_of_le_of_ne (e w).1.2.2 fun h => hw ?_)).2
    · obtain ⟨x, hx⟩ : ∃ x, w = (cylinder M).inCollar (halfLineMk 0, x) :=
        ⟨(e w).2, einj _ _ (Prod.ext (Subtype.ext (hβ.strictMono.injective
          (by rw [← h, hβ.apply_zero, hβin 0 _ le_rfl (by norm_num)])))
          (hin2 (halfLineMk 0, (e w).2)).symm)⟩
      exact ⟨(halfLineMk 0, Sum.inl x), hzero, hx.symm⟩
    · obtain ⟨x, hx⟩ : ∃ x, w = (cylinder M).outCollar (halfLineMk 0, x) :=
        ⟨(e w).2, einj _ _ (Prod.ext (Subtype.ext (hβ.strictMono.injective
          (by rw [h, hβ.apply_one, hβout 0 _ le_rfl (by norm_num), sub_zero])))
          (hout2 (halfLineMk 0, (e w).2)).symm)⟩
      exact ⟨(halfLineMk 0, Sum.inr x), hzero, hx.symm⟩
  · intro y
    have hl : ∀ a b : ℝ, a = 1 ∨ a = -1 →
        IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞
          fun p : ℝ × M.carrier => E (b + a * p.1, p.2) := by
      intro a b ha p
      have h1 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞
          (fun p : ℝ × M.carrier => (b + a * p.1, p.2)) p := by
        have haa : a * a = 1 := by rcases ha with rfl | rfl <;> norm_num
        exact isRealCoord_real.isLocalDiffeomorphAt_prod (I := 𝓡 m) (N := M.carrier)
          isRealCoord_real (U := univ) (V := univ) isOpen_univ isOpen_univ
          (φ := fun t => b + a * t) (ψ := fun s => a * (s - b))
          (by fun_prop) (by fun_prop) (fun _ _ _ => ⟨mem_univ _, mem_univ _⟩)
          (fun _ _ _ => ⟨mem_univ _, mem_univ _⟩)
          (fun t _ _ => by show a * (b + a * t - b) = t; linear_combination t * haa)
          (fun s _ _ => by show b + a * (a * (s - b)) = s; linear_combination (s - b) * haa)
          (mem_univ _)
      exact IsLocalDiffeomorphAt.comp _ _ h1 (hloc _)
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq
      (isLocalDiffeomorph_elimCollar (hl 1 1 (Or.inl rfl)) (hl (-1) 0 (Or.inr rfl)) (0, y)) ?_
    have hopen : IsOpen {p : ℝ × (M.sum M.reverse).carrier | |p.1| < 1 / 14} :=
      isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
    filter_upwards [hopen.mem_nhds (show |(0 : ℝ)| < 1 / 14 by norm_num)] with p hp
    obtain ⟨s, x⟩ := p
    symm
    have hs : |s| < 1 / 14 := hp
    rw [abs_lt] at hs
    rcases x with x | x
    · simp only [bicollar]
      split_ifs with h
      · show E (β ((e ((cylinder M).outCollar (halfLineMk (-s), x))).1 : ℝ), _) = E (1 + 1 * s, x)
        rw [hβout _ x (by linarith) (by linarith)]
        exact (hiff _ _ _ _).2 ⟨hout2 _, 0, by push_cast; ring⟩
      · show E (1 + β ((e ((cylinder M).inCollar (halfLineMk s, x))).1 : ℝ), _) = E (1 + 1 * s, x)
        rw [hβin _ x (by linarith) (by linarith)]
        exact (hiff _ _ _ _).2 ⟨hin2 _, 0, by push_cast; ring⟩
    · simp only [bicollar]
      split_ifs with h
      · show E (β ((e ((cylinder M).inCollar (halfLineMk (-s), x))).1 : ℝ), _) = E (0 + -1 * s, x)
        rw [hβin _ x (by linarith) (by linarith)]
        exact (hiff _ _ _ _).2 ⟨hin2 _, 0, by push_cast; ring⟩
      · show E (1 + β ((e ((cylinder M).outCollar (halfLineMk s, x))).1 : ℝ), _) = E (0 + -1 * s, x)
        rw [hβout _ x (by linarith) (by linarith)]
        exact (hiff _ _ _ _).2 ⟨hout2 _, 1, by push_cast; ring⟩

end BordismB
