/-
A shown straight ball moved to a box with upright squares.
-/
import Canon.Homfly.GraphBasis.Proofs.Spanning.ColumnBox
import Canon.Homfly.GraphBasis.Proofs.Spanning.StraightBall

/-!
# A straight ball moved to a box

A shown figure that is a straight ball in an embedded column becomes, after a supported move that
carries the column onto a box, a diagram that shows a straight ball in the box: the squares outside
the box and those in the middle of the box are set upright apart.

## Main results

* `SkeinStructure.GraphBasis.IsStraightBall.map`, `SkeinStructure.GraphBasis.exists_upright_box`.
-/

open CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning RibbonGraphB Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A set contains the middle of the cube with room. -/
theorem middleBox_subset_column (δ : ℝ) (hδ : 0 < δ) : middleBox δ ⊆ column := fun p hp =>
  ⟨⟨Ioo_subset_Icc_self hp.1.1, Ioo_subset_Icc_self hp.1.2⟩,
    by linarith [hp.2.1], by linarith [hp.2.2]⟩

variable {X Y : FreeMonoidalCategory (C × Bool)} {δ : ℝ} {Γ : Figure C}

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A map that fixes all points outside a compact part of the middle keeps straight balls. -/
theorem IsStraightBall.map (hΓ : IsStraightBall X Y δ Γ) {η : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {K : Set (ℝ × ℝ × ℝ)} (hK : IsClosed K) (hKm : K ⊆ middleBox δ) (hfix : ∀ p ∉ K, η p = p)
    (hmaps : MapsTo η (middleBox δ) (middleBox δ)) : IsStraightBall X Y δ (Γ.map η) := by
  have hid : ∀ z ∈ Γ.1, z.1 ∉ middleBox δ → (η z.1, fderiv ℝ η z.1 z.2.1,
      fderiv ℝ η z.1 z.2.2.1, z.2.2.2) = z := fun z _ hm => by
    have hd : fderiv ℝ η z.1 = ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) := by
      rw [Filter.EventuallyEq.fderiv_eq (eventually_of_mem
        (hK.isOpen_compl.mem_nhds fun h => hm (hKm h)) fun p hp => hfix p hp :
          η =ᶠ[𝓝 z.1] id), fderiv_id]
    rw [hfix _ fun h => hm (hKm h), hd]
    rfl
  refine ⟨hΓ.pos, hΓ.lt, fun z => ⟨?_, fun hz => ?_⟩, fun z => ⟨?_, fun hz => ?_⟩, ?_, ?_⟩
  · rintro ⟨⟨w, hw, rfl⟩, hle⟩
    by_cases hm : w.1 ∈ middleBox δ
    · exact absurd (hmaps hm).2.1 (not_lt.2 hle)
    · simp only at hle ⊢
      rw [show η w.1 = w.1 from congrArg Prod.fst (hid w hw hm)] at hle
      rw [hid w hw hm]
      exact (hΓ.bottom w).1 ⟨hw, hle⟩
  · obtain ⟨hzΓ, hle⟩ := (hΓ.bottom z).2 hz
    exact ⟨⟨z, hzΓ, hid z hzΓ fun hm => not_lt.2 hle hm.2.1⟩, hle⟩
  · rintro ⟨⟨w, hw, rfl⟩, hle⟩
    by_cases hm : w.1 ∈ middleBox δ
    · exact absurd (hmaps hm).2.2 (not_lt.2 hle)
    · simp only at hle ⊢
      rw [show η w.1 = w.1 from congrArg Prod.fst (hid w hw hm)] at hle
      rw [hid w hw hm]
      exact (hΓ.top w).1 ⟨hw, hle⟩
  · obtain ⟨hzΓ, hle⟩ := (hΓ.top z).2 hz
    exact ⟨⟨z, hzΓ, hid z hzΓ fun hm => not_lt.2 hle hm.2.2⟩, hle⟩
  · rintro _ ⟨w, hw, rfl⟩ hz
    by_cases hm : w.1 ∈ middleBox δ
    · exact hmaps hm
    · simp only at hz ⊢
      rw [show η w.1 = w.1 from congrArg Prod.fst (hid w hw hm)] at hz ⊢
      exact hΓ.middle w hw hz
  · rintro _ ⟨w, hw, rfl⟩ q
    exact hmaps (hΓ.coupons w hw q)

variable {A B : Boundary C} {rest : Figure C} {O : Set (ℝ × ℝ × ℝ)}

/-- **A straight ball moved to a box, with upright squares.**  The first move is the identity on
the ball in the box; the second moves only the middle of the box. -/
theorem exists_upright_box (hΓ : IsStraightBall X Y δ Γ) (D : Diagram A B) (hO : IsOpen O)
    (hDO : ∀ c, ∀ q ∈ unitSquare, D.plaque c q ∈ O) {φ : SpaceDiffeo} (hφ : IsSupportedIn φ O)
    {o : ℝ × ℝ × ℝ} {ε : ℝ} (hε : 0 < ε) (hbox : MapsTo (boxMap o ε) column O)
    (hfig : (innerFigure D.figure).map φ = rest ⊔ Γ.map (boxMap o ε))
    (hrest' : ∀ w ∈ rest.2, ∀ q, w.1 q ∉ boxMap o ε '' column) :
    ∃ g₁ g₂ : SpaceDiffeo, IsSupportedIn g₁ O ∧ IsSupportedIn g₂ O ∧
      (∃ V, IsOpen V ∧ boxMap o ε '' column ⊆ V ∧ EqOn g₁ id V) ∧
      (∃ K, IsCompact K ∧ K ⊆ boxMap o ε '' middleBox δ ∧ ∀ x ∉ K, g₂ x = x) ∧
      ∀ c, ∀ q ∈ unitSquare,
        0 < (fderiv ℝ (fun q => (φ.trans (g₁.trans g₂)) (D.plaque c q)) q (0, 1)).2.2 := by
  classical
  have hε0 := hε.ne'
  have hφd : ContDiff ℝ ∞ φ := φ.contMDiff.contDiff
  have hcol : IsClosed (boxMap o ε '' column) := by
    have : boxMap o ε '' column = boxInv o ε ⁻¹' column :=
      image_eq_preimage_of_inverse (boxInv_boxMap hε0) (boxMap_boxInv hε0) ▸ rfl
    rw [this]
    refine IsClosed.preimage (by unfold boxInv; fun_prop) ?_
    exact ((isClosed_Icc.prod isClosed_Icc).preimage
      (f := fun p : ℝ × ℝ × ℝ => (p.1, p.2.1)) (by fun_prop)).inter
        (isClosed_Icc.preimage continuous_snd.snd)
  have hmid : IsOpen (boxMap o ε '' middleBox δ) := by
    have : boxMap o ε '' middleBox δ = boxInv o ε ⁻¹' middleBox δ :=
      image_eq_preimage_of_inverse (boxInv_boxMap hε0) (boxMap_boxInv hε0) ▸ rfl
    rw [this]
    exact (isOpen_middleBox δ).preimage (by unfold boxInv; fun_prop)
  have hmidcol : boxMap o ε '' middleBox δ ⊆ boxMap o ε '' column :=
    image_mono (middleBox_subset_column δ hΓ.pos)
  have hmid' : boxMap o ε '' middleBox δ ⊆ O :=
    hmidcol.trans (image_subset_iff.2 fun p hp => hbox hp)
  -- every square is in the middle of the box or avoids the box
  have hsplit : ∀ c, (∀ q ∈ unitSquare, φ (D.plaque c q) ∈ boxMap o ε '' middleBox δ) ∨
      ∀ q ∈ unitSquare, φ (D.plaque c q) ∉ boxMap o ε '' column := fun c => by
    have hmem : (⇑φ ∘ unitSquare.domRestrict (D.plaque c), Arrow.mk (D.colouring.coupon c)) ∈
        ((innerFigure D.figure).map φ).2 := ⟨_, ⟨c, rfl⟩, rfl⟩
    rw [hfig] at hmem
    rcases hmem with hmem | ⟨w, hw, e⟩
    · exact Or.inr fun q hq => hrest' _ hmem ⟨q, hq⟩
    · exact Or.inl fun q hq => ⟨_, hΓ.coupons w hw ⟨q, hq⟩,
        congrFun (congrArg Prod.fst e) ⟨q, hq⟩⟩
  let I : Set (Fin D.graph.coupons) :=
    {c | ∀ q ∈ unitSquare, φ (D.plaque c q) ∈ boxMap o ε '' middleBox δ}
  have hmove : ∀ (J : Set (Fin D.graph.coupons)) (P : Set (ℝ × ℝ × ℝ)), IsOpen P →
      (∀ c ∈ J, ∀ q ∈ unitSquare, φ (D.plaque c q) ∈ P) →
      ∃ (g : SpaceDiffeo) (K : Set (ℝ × ℝ × ℝ)), IsCompact K ∧ K ⊆ P ∧ (∀ x ∉ K, g x = x) ∧
        (∀ p, 0 < det3 (fderiv ℝ g p (1, 0, 0)) (fderiv ℝ g p (0, 1, 0))
          (fderiv ℝ g p (0, 0, 1))) ∧
        ∀ c ∈ J, ∀ q ∈ unitSquare,
          0 < (fderiv ℝ (fun q => g (φ (D.plaque c q))) q (0, 1)).2.2 := by
    intro J P hP hJ
    let e := (Fintype.equivFin J).symm
    obtain ⟨g, K, hK, hKP, hfix, hdet, hup⟩ := exists_upright_diffeomorph
      (f := fun i q => φ (D.plaque (e i).1 q)) (fun i => hφd.comp (D.plaque_contDiff _))
      (fun i q hq => by
        rw [show (fun q => φ (D.plaque (e i).1 q)) = ⇑φ ∘ D.plaque (e i).1 from rfl,
          fderiv_comp q ((hφd.differentiable (by simp)) _)
            (((D.plaque_contDiff _).differentiable (by simp)) _)]
        exact (injective_of_det3_pos _ (hφ.1 _)).comp (D.plaque_immersion _ q hq))
      (fun i i' q hq q' hq' h => by
        obtain ⟨h1, h2⟩ := D.plaque_injective _ _ q q' hq hq' (φ.injective h)
        exact ⟨e.injective (Subtype.ext h1), h2⟩)
      hP fun i q hq => hJ _ (e i).2 q hq
    refine ⟨g, K, hK, hKP, hfix, hdet, fun c hc q hq => ?_⟩
    have := hup (e.symm ⟨c, hc⟩) q hq
    rwa [show (e (e.symm ⟨c, hc⟩)).1 = c by rw [Equiv.apply_symm_apply]] at this
  obtain ⟨g₁, K₁, hK₁, hK₁P, hfix₁, hdet₁, hup₁⟩ := hmove Iᶜ (O \ boxMap o ε '' column)
    (hO.sdiff hcol) fun c hc q hq => ⟨hφ.apply_mem_iff.2 (hDO c q hq),
      (hsplit c).resolve_left hc q hq⟩
  obtain ⟨g₂, K₂, hK₂, hK₂P, hfix₂, hdet₂, hup₂⟩ := hmove I (boxMap o ε '' middleBox δ) hmid
    fun c hc => hc
  refine ⟨g₁, g₂, ⟨hdet₁, K₁, hK₁, hK₁P.trans sdiff_subset, hfix₁⟩,
    ⟨hdet₂, K₂, hK₂, hK₂P.trans hmid', hfix₂⟩, ⟨K₁ᶜ, hK₁.isClosed.isOpen_compl,
      fun x hx h => (hK₁P h).2 hx, fun x hx => hfix₁ x hx⟩, ⟨K₂, hK₂, hK₂P, hfix₂⟩,
    fun c q hq => ?_⟩
  have hc1 : Continuous fun q => φ (D.plaque c q) :=
    φ.continuous.comp (D.plaque_contDiff c).continuous
  by_cases hc : c ∈ I
  · have hev : (fun q => (φ.trans (g₁.trans g₂)) (D.plaque c q)) =ᶠ[𝓝 q]
        fun q => g₂ (φ (D.plaque c q)) := by
      filter_upwards [hc1.continuousAt.eventually_mem
        (hK₁.isClosed.isOpen_compl.mem_nhds fun h => (hK₁P h).2 (hmidcol (hc q hq)))] with x hx
      show g₂ (g₁ (φ (D.plaque c x))) = _
      rw [hfix₁ _ hx]
    rw [hev.fderiv_eq]
    exact hup₂ c hc q hq
  · have hout : g₁ (φ (D.plaque c q)) ∉ boxMap o ε '' column := fun h => by
      have hne := (hsplit c).resolve_left hc q hq
      have hid : g₁ (φ (D.plaque c q)) = φ (D.plaque c q) :=
        g₁.injective (hfix₁ _ fun hm => (hK₁P hm).2 h)
      exact hne (hid ▸ h)
    have hev : (fun q => (φ.trans (g₁.trans g₂)) (D.plaque c q)) =ᶠ[𝓝 q]
        fun q => g₁ (φ (D.plaque c q)) := by
      filter_upwards [(g₁.continuous.comp hc1).continuousAt.eventually_mem
        (hK₂.isClosed.isOpen_compl.mem_nhds fun h => hout (hmidcol (hK₂P h)))] with x hx
      show g₂ (g₁ _) = _
      exact hfix₂ _ hx
    rw [hev.fderiv_eq]
    exact hup₁ c hc q hq

end SkeinStructure.GraphBasis

end
