/-
The product of a standard surface with the interval, parametrised by the model surface.
-/
import Canon.FiniteTypeFoundations.Cobordism.Surface
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.FiniteTypeFoundations.CobordismEnds
import Canon.Lemmas.FiniteTypeFoundations.StandardHandlebody
import Canon.Lemmas.SingularHomology.ChartBall
import Canon.Lemmas.TopManifold.BoundaryCollar
import Canon.Lemmas.TopManifold.Corner

/-!
# The product `F_g × [-1, 1]`

The model surface from `F_g` to `F_g` parametrises the boundary of `F_g × [-1, 1]`: a point of
the top or of the bottom goes to the same point of `F_g` at the height `1` or `-1`, a point of a
vertical face to the rim point below it at its height.  The product is a compact connected
manifold, orientable because a collar of `∂V_g` embeds its interior in three-space.

## Main results

* `FiniteTypeFoundations.productParam g`: the parametrisation.
* `FiniteTypeFoundations.isEmbedding_productParam`, `range_productParam`.
* `FiniteTypeFoundations.nonempty_orientation_product`: orientability.
-/

open AlgebraicTopology Set Topology TopManifold
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations

variable {g : ℕ}

/-- The height in `[-1, 1]` of a point of the model of `F_g × [-1, 1]`: its own on the vertical
faces, `1` on the rest of the top and `-1` on the rest of the bottom. -/
def productHeight (q : Space) : ℝ :=
  if max |q 0| |q 1| = 1 then q 2 else if 0 ≤ q 2 then 1 else -1

/-- A point of `F_g` on the rim of the square has height zero. -/
theorem apply_two_of_rim {x : Space} (hx : x ∈ standardSurface g) (h : max |x 0| |x 1| = 1) :
    x 2 = 0 :=
  apply_two_of_mem_boundary (x := ⟨x, hx⟩) ((boundary_standardSurface g).symm.subset h)

/-- The height of a point of `F_g` is at most `1/3`. -/
theorem apply_two_le {x : Space} (hx : x ∈ standardSurface g) : x 2 ≤ 1 / 3 := by
  rcases hx.2.2.2 with ⟨h, -⟩ | ⟨i, hi⟩
  · linarith
  · exact (le_abs_self _).trans ((Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))).trans
      (bounds_of_coreDistSq_le hi.le).2.1)

theorem productHeight_top {x : Space} (hx : x ∈ standardSurface g) :
    productHeight (x + vertical) = 1 := by
  have h0 : (x + vertical) 2 = x 2 + 1 := by simp [vertical]
  by_cases h : max |(x + vertical) 0| |(x + vertical) 1| = 1
  · rw [productHeight, if_pos h, h0, apply_two_of_rim hx (by simpa [vertical] using h), zero_add]
  · rw [productHeight, if_neg h, if_pos (by linarith [hx.2.2.1])]

theorem productHeight_bottom {x : Space} (hx : x ∈ standardSurface g) :
    productHeight (x - vertical) = -1 := by
  have h0 : (x - vertical) 2 = x 2 - 1 := by simp [vertical]
  by_cases h : max |(x - vertical) 0| |(x - vertical) 1| = 1
  · rw [productHeight, if_pos h, h0, apply_two_of_rim hx (by simpa [vertical] using h), zero_sub]
  · rw [productHeight, if_neg h, if_neg (not_le.2 (by linarith [apply_two_le hx]))]

theorem productHeight_side {q : Space} (hq : q ∈ sideFaces) : productHeight q = q 2 :=
  if_pos hq.1

/-- The point of `F_g` under a point of a vertical face. -/
theorem sideFaces_sub_mem (g : ℕ) {q : Space} (hq : q ∈ sideFaces) :
    q - q 2 • vertical ∈ standardSurface g := by
  have h0 : ∀ l : Fin 3, l ≠ 2 → (q - q 2 • vertical) l = q l := fun l hl => by
    fin_cases l <;> simp_all [vertical]
  have h2 : (q - q 2 • vertical) 2 = 0 := by simp [vertical]
  refine ⟨?_, ?_, h2.ge, Or.inl ⟨h2, fun i => ?_⟩⟩
  · rw [h0 0 (by decide)]; exact (le_max_left _ _).trans hq.1.le
  · rw [h0 1 (by decide)]; exact (le_max_right _ _).trans hq.1.le
  · by_contra hc
    have := abs_handleCoord_le_of_coreDistSq_le (not_le.1 hc).le
    have h0' := abs_zero_lt_one (i := i) (q := q - q 2 • vertical) (by linarith)
    have h1' := (bounds_of_coreDistSq_le (not_le.1 hc).le).2.2
    rw [h0 0 (by decide)] at h0'
    rw [h0 1 (by decide)] at h1'
    exact absurd hq.1 (max_lt h0' (by linarith)).ne

/-- In the model the height is in `[-1, 1]` and the point of `F_g` is below or above. -/
theorem product_mem {q : Space} (hq : q ∈ modelSurface g g) :
    q - productHeight q • vertical ∈ standardSurface g ∧ productHeight q ∈ Icc (-1 : ℝ) 1 := by
  rcases hq with (⟨x, hx, rfl⟩ | h) | ⟨x, hx, rfl⟩
  · rw [productHeight_top hx]
    simpa using hx
  · rw [productHeight_side h]
    exact ⟨sideFaces_sub_mem g h, abs_le.1 h.2⟩
  · rw [productHeight_bottom hx]
    simpa using hx

theorem isClosed_sideFaces : IsClosed sideFaces :=
  (isClosed_eq ((EuclideanSpace.proj (0 : Fin 3)).continuous.abs.max
    (EuclideanSpace.proj (1 : Fin 3)).continuous.abs) continuous_const).and
    (isClosed_le (EuclideanSpace.proj (2 : Fin 3)).continuous.abs continuous_const)

theorem continuousOn_productHeight (g : ℕ) : ContinuousOn productHeight (modelSurface g g) := by
  have ht : IsClosed ((· + vertical) '' standardSurface g) :=
    ((isCompact_standardSurface g).image (continuous_add_const vertical)).isClosed
  have hb : IsClosed ((· - vertical) '' standardSurface g) :=
    ((isCompact_standardSurface g).image (continuous_sub_right vertical)).isClosed
  refine ContinuousOn.union_of_isClosed (ContinuousOn.union_of_isClosed ?_ ?_ ht
    isClosed_sideFaces) ?_ (ht.union isClosed_sideFaces) hb
  · exact (continuousOn_const (c := (1 : ℝ))).congr fun _ ⟨x, hx, e⟩ => e ▸ productHeight_top hx
  · exact (EuclideanSpace.proj (2 : Fin 3)).continuous.continuousOn.congr
      fun _ h => productHeight_side h
  · exact (continuousOn_const (c := (-1 : ℝ))).congr fun _ ⟨x, hx, e⟩ =>
      e ▸ productHeight_bottom hx

/-- The parametrisation of the boundary of `F_g × [-1, 1]` by the model surface. -/
def productParam (g : ℕ) : C(modelSurface g g, standardSurface g × Icc (-1 : ℝ) 1) :=
  ⟨fun p => (⟨p.1 - productHeight p.1 • vertical, (product_mem p.2).1⟩,
      ⟨productHeight p.1, (product_mem p.2).2⟩),
    ((continuous_subtype_val.sub
      ((continuousOn_productHeight g).domRestrict.smul continuous_const)).subtype_mk _).prodMk
      ((continuousOn_productHeight g).domRestrict.subtype_mk _)⟩

theorem productParam_apply_fst (p : modelSurface g g) :
    ((productParam g p).1 : Space) = p.1 - productHeight p.1 • vertical :=
  rfl

theorem productParam_apply_snd (p : modelSurface g g) :
    ((productParam g p).2 : ℝ) = productHeight p.1 :=
  rfl

/-- The top is the copy at height `1`. -/
theorem productParam_top (x : standardSurface g) :
    productParam g (modelTop g g x) = (x, ⟨1, by norm_num⟩) := by
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext (productHeight_top x.2))
  rw [productParam_apply_fst]
  show x.1 + vertical - productHeight (x.1 + vertical) • vertical = x.1
  rw [productHeight_top x.2, one_smul, add_sub_cancel_right]

/-- The bottom is the copy at height `-1`. -/
theorem productParam_bottom (x : standardSurface g) :
    productParam g (modelBottom g g x) = (x, ⟨-1, by norm_num⟩) := by
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext (productHeight_bottom x.2))
  rw [productParam_apply_fst]
  show x.1 - vertical - productHeight (x.1 - vertical) • vertical = x.1
  rw [productHeight_bottom x.2, neg_one_smul, sub_neg_eq_add, sub_add_cancel]

/-- The model surface is compact. -/
theorem isCompact_modelSurface (g f : ℕ) : IsCompact (modelSurface g f) := by
  refine (((isCompact_standardSurface g).image (continuous_add_const vertical)).union ?_).union
    ((isCompact_standardSurface f).image (continuous_sub_right vertical))
  refine (isCompact_closedBall (0 : Space) 2).of_isClosed_subset isClosed_sideFaces fun q hq => ?_
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left zero_le_two,
    Fin.sum_univ_three]
  simp only [Real.norm_eq_abs]
  nlinarith [abs_nonneg (q 0), abs_nonneg (q 1), abs_nonneg (q 2), hq.2,
    (le_max_left _ _).trans hq.1.le, (le_max_right _ _).trans hq.1.le]

/-- The parametrisation is an embedding. -/
theorem isEmbedding_productParam (g : ℕ) : IsEmbedding (productParam g) := by
  have : CompactSpace (modelSurface g g) :=
    isCompact_iff_compactSpace.1 (isCompact_modelSurface g g)
  refine ((productParam g).continuous.isClosedEmbedding fun p q e => Subtype.ext ?_).isEmbedding
  have e1 : p.1 - productHeight p.1 • vertical = q.1 - productHeight q.1 • vertical :=
    congrArg (fun z : standardSurface g × Icc (-1 : ℝ) 1 => (z.1 : Space)) e
  have e2 : productHeight p.1 = productHeight q.1 :=
    congrArg (fun z : standardSurface g × Icc (-1 : ℝ) 1 => (z.2 : ℝ)) e
  rwa [e2, sub_left_inj] at e1

/-- The product is a 3-manifold. -/
theorem isTopologicalManifold_product (g : ℕ) :
    IsTopologicalManifold 3 (standardSurface g × Icc (-1 : ℝ) 1) :=
  (isTopologicalManifold_standardSurface g).prod_one
    (isTopologicalManifold_unitInterval.of_homeomorph
      (iccHomeoI (-1 : ℝ) 1 (by norm_num)).symm)

/-- The boundary of the product: the side and the two ends. -/
theorem boundary_product (g : ℕ) :
    boundary 3 (standardSurface g × Icc (-1 : ℝ) 1) =
      {z | max |(z.1 : Space) 0| |(z.1 : Space) 1| = 1 ∨ (z.2 : ℝ) = 1 ∨ (z.2 : ℝ) = -1} := by
  ext ⟨x, t⟩
  have hI : IsTopologicalManifold 1 (Icc (-1 : ℝ) 1) :=
    isTopologicalManifold_unitInterval.of_homeomorph (iccHomeoI (-1 : ℝ) 1 (by norm_num)).symm
  have h := mem_boundary_prod_iff_of_halfSpace_charts (k := 2) (y := x) (x := t)
    ((isTopologicalManifold_standardSurface g).exists_halfSpace_chart x)
    (hI.exists_halfSpace_chart t)
  change (x, t) ∈ boundary 3 (standardSurface g × Icc (-1 : ℝ) 1) ↔ _ at h
  rw [h, boundary_standardSurface,
    ← preimage_boundary (iccHomeoI (-1 : ℝ) 1 (by norm_num)), boundary_unitInterval]
  simp only [mem_ofPred_eq, mem_preimage, mem_insert_iff, mem_singleton_iff, Subtype.ext_iff,
    iccHomeoI_apply_coe, Icc.coe_zero, Icc.coe_one]
  refine or_congr Iff.rfl ⟨fun h' => ?_, fun h' => ?_⟩
  · rcases h' with e | e
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  · rcases h' with e | e
    · exact Or.inr (by rw [e]; norm_num)
    · exact Or.inl (by rw [e]; norm_num)

/-- The parametrisation is onto the boundary. -/
theorem range_productParam (g : ℕ) :
    range (productParam g) = manifoldBoundary 3 (standardSurface g × Icc (-1 : ℝ) 1) := by
  show range (productParam g) = boundary 3 (standardSurface g × Icc (-1 : ℝ) 1)
  rw [boundary_product]
  ext ⟨x, t⟩
  constructor
  · rintro ⟨⟨q, (⟨y, hy, rfl⟩ | hq) | ⟨y, hy, rfl⟩⟩, e⟩ <;> rw [← e]
    · exact Or.inr (Or.inl (productHeight_top hy))
    · refine Or.inl ?_
      rw [productParam_apply_fst]
      show max |(q - productHeight q • vertical) 0| |(q - productHeight q • vertical) 1| = 1
      simpa [vertical] using hq.1
    · exact Or.inr (Or.inr (productHeight_bottom hy))
  · rintro (h | h | h)
    · have h' : max |(x : Space) 0| |(x : Space) 1| = 1 := h
      have h2 : (x : Space) 2 = 0 := apply_two_of_rim x.2 h'
      have hq : (x : Space) + (t : ℝ) • vertical ∈ sideFaces := by
        refine ⟨by simpa [vertical] using h', ?_⟩
        simpa [vertical, h2] using abs_le.2 t.2
      have ht : productHeight ((x : Space) + (t : ℝ) • vertical) = t := by
        rw [productHeight_side hq]; simp [vertical, h2]
      refine ⟨⟨_, Or.inl (Or.inr hq)⟩, Prod.ext (Subtype.ext ?_) (Subtype.ext ht)⟩
      rw [productParam_apply_fst]
      show _ - productHeight _ • vertical = (x : Space)
      rw [ht, add_sub_cancel_right]
    · exact ⟨modelTop g g x, (productParam_top x).trans (Prod.ext rfl (Subtype.ext h.symm))⟩
    · exact ⟨modelBottom g g x, (productParam_bottom x).trans (Prod.ext rfl (Subtype.ext h.symm))⟩

/-- **The product is orientable**: a collar of the boundary of `V_g` embeds its interior in
three-space. -/
theorem nonempty_orientation_product (g : ℕ) :
    Nonempty (TopManifold.Orientation 3 (standardSurface g × Icc (-1 : ℝ) 1)) := by
  obtain ⟨k, hk, -, -, -⟩ := exists_boundaryCollar (isTopologicalManifold_standardHandlebody g)
  set P := standardSurface g × Icc (-1 : ℝ) 1
  have hP : IsTopologicalManifold 3 P := isTopologicalManifold_product g
  let lift : P → boundary 3 (standardHandlebody g) × I := fun z =>
    (⟨handlebodyInclusion g z.1, standardSurface_subset_boundary g ⟨z.1, rfl⟩⟩,
      iccHomeoI (-1 : ℝ) 1 (by norm_num) z.2)
  have hlift : Continuous lift :=
    (((handlebodyInclusion g).continuous.comp continuous_fst).subtype_mk _).prodMk
      ((Homeomorph.continuous _).comp continuous_snd)
  have hlifti : Function.Injective lift := fun a b e => by
    obtain ⟨e1, e2⟩ := Prod.mk_inj.1 e
    exact Prod.ext (inclusion_injective (standardSurface_subset_standardHandlebody g)
      (congrArg Subtype.val e1)) ((iccHomeoI (-1 : ℝ) 1 (by norm_num)).injective e2)
  let G : ↥(manifoldInterior 3 P) → Space := fun w => (k (lift w.1) : standardHandlebody g)
  have hG : Continuous G :=
    continuous_subtype_val.comp (k.continuous.comp (hlift.comp continuous_subtype_val))
  have hGi : Function.Injective G := fun a b e =>
    Subtype.ext (hlifti (hk.injective (Subtype.ext e)))
  have hN : ∀ w : ↥(manifoldInterior 3 P),
      ∃ e : OpenPartialHomeomorph ↥(manifoldInterior 3 P) Space, w ∈ e.source := by
    intro w
    obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : OpenPartialHomeomorph P Space, w.1 ∈ Ψ.source := by
      by_contra hc
      exact w.2 ((hP.mem_boundary_iff w.1).2 hc)
    have : Nonempty ↥(manifoldInterior 3 P) := ⟨w⟩
    have hio : IsOpen (manifoldInterior 3 P) := by
      rw [show manifoldInterior 3 P = (boundary 3 P)ᶜ from
        Set.ext fun x => ⟨fun h => h, fun h => h⟩]
      exact (isClosed_boundary_of_forall_exists_chart
        fun x => hP.exists_halfSpace_chart x).isOpen_compl
    exact ⟨(hio.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans Ψ, trivial, hΨ⟩
  have hGo : IsOpenEmbedding G := .of_continuous_injective_isOpenMap hG hGi
    (Brouwer.isOpenMap_of_continuous_of_injective (ι := id) rfl continuous_id
      Function.injective_id hN (fun q => ⟨OpenPartialHomeomorph.refl Space, trivial⟩) hG hGi)
  obtain ⟨μ, hb, hμ⟩ := homologyAlong.exists_isLocallyConsistent_of_isOpenEmbedding ℤ G hGo
  have := hP.t2Space
  have hgen : ∀ w, Submodule.span ℤ {μ w} = ⊤ := fun w =>
    (span_singleton_eq_top_iff_bijective_smul (hb w) (μ w)).2 (hb w)
  refine ⟨⟨fun w => ⟨μ w, hgen w⟩, fun w => ?_⟩⟩
  obtain ⟨e₀, h₀⟩ := hN w
  obtain ⟨e, hx, het⟩ := exists_chart_target_eq_univ e₀ h₀
  obtain ⟨r, hr, μB, hB, hμB⟩ :=
    homologyAlong.exists_ball_of_isLocallyConsistent ℤ hμ hgen e hx
  exact ⟨e, hx, het, r, hr, μB, hB, hμB⟩

/-- The product is connected. -/
instance connectedSpace_product (g : ℕ) :
    ConnectedSpace (standardSurface g × Icc (-1 : ℝ) 1) :=
  have : ConnectedSpace (Icc (-1 : ℝ) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_Icc (by norm_num))
  inferInstance

end FiniteTypeFoundations

end
