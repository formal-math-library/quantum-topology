/-
Two discs of a surface are replaced by a tube.
-/
import Canon.Lemmas.BarNatan.Underlying.Parts
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.NeckPieces
import Canon.Lemmas.Manifold.CircleProdEuler
import Canon.Lemmas.SimplicialComplex.EulerCharacteristicSpace
import Canon.Lemmas.SkeinStructure.PlaneCurve.EulerUnion

/-!
# Tubes

A solid cylinder in space meets a surface in its two discs.  The surface with a tube has the wall of
the solid cylinder instead of the two discs.  So the components of the two discs, which may be the
same, become one component, and the Euler characteristic drops by two.

## Main definitions and results

* `BarNatan.IsTube φ C C'`: the surface `C'` is the surface `C` with a tube along `φ`.
* `BarNatan.IsTube.exists_pieces`: the components of `C'` and their Euler characteristics.
-/

open Set Metric Topology FurtherNotions AlgebraicTopology RealAlgebraic

namespace BarNatan

open CylinderCobordism (solidCylinder)

variable {φ : ℂ × ℝ → ℂ × ℝ} {C C' : Set (ℂ × ℝ)}

/-- The surface `C'` arises from the surface `C` when two discs are replaced by a **tube**: the map
`φ` embeds the solid cylinder in space in such a way that it meets `C` in its top disc and in its
bottom disc, and `C'` in its wall, and elsewhere `C` and `C'` are the same. -/
structure IsTube (φ : ℂ × ℝ → ℂ × ℝ) (C C' : Set (ℂ × ℝ)) : Prop where
  isOpenEmbedding : IsOpenEmbedding φ
  inter : C ∩ φ '' solidCylinder = φ '' (closedBall 0 1 ×ˢ {0, 1})
  inter' : C' ∩ φ '' solidCylinder = φ '' (sphere 0 1 ×ˢ Icc 0 1)
  sdiff : C \ φ '' solidCylinder = C' \ φ '' solidCylinder

/-! ### Neighbourhood retracts -/

/-- An open embedding maps neighbourhood retracts to neighbourhood retracts. -/
theorem isNbhdRetract_image (hφ : IsOpenEmbedding φ) {A : Set (ℂ × ℝ)} (hA : IsNbhdRetract A) :
    IsNbhdRetract (φ '' A) := by
  obtain ⟨U, hU, hAU, r, hr, hrm, hrid⟩ := hA
  set e := hφ.toOpenPartialHomeomorph
  have he : ∀ x, e.symm (φ x) = x := fun x => e.left_inv (mem_univ x)
  refine ⟨φ '' U, hφ.isOpenMap _ hU, image_mono hAU, fun y => φ (r (e.symm y)), ?_, ?_, ?_⟩
  · refine hφ.continuous.comp_continuousOn (hr.comp (e.continuousOn_symm.mono ?_) ?_)
    · exact (image_subset_range φ U).trans (by simp [e])
    · rintro _ ⟨x, hx, rfl⟩
      rwa [he]
  · rintro _ ⟨x, hx, rfl⟩
    simp only [he]
    exact mem_image_of_mem φ (hrm hx)
  · rintro _ ⟨x, hx, rfl⟩
    simp only [he, id]
    rw [hrid hx, id]

/-- Discs are neighbourhood retracts. -/
theorem isNbhdRetract_closedBall : IsNbhdRetract (closedBall (0 : ℂ) 1) := by
  refine isNbhdRetract_of_retraction (fun z => (max 1 ‖z‖)⁻¹ • z) ?_ (fun z => ?_) fun z hz => ?_
  · exact ((continuous_const.max continuous_norm).inv₀
      fun z => (lt_max_of_lt_left one_pos).ne').smul continuous_id
  · have h : 0 < max 1 ‖z‖ := lt_max_of_lt_left one_pos
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg h.le, inv_mul_le_iff₀ h,
      mul_one]
    exact le_max_right _ _
  · rw [mem_closedBall_zero_iff] at hz
    simp [max_eq_left hz]

/-- Circles are neighbourhood retracts. -/
theorem isNbhdRetract_sphere : IsNbhdRetract (sphere (0 : ℂ) 1) := by
  refine ⟨{0}ᶜ, isOpen_compl_singleton, fun z hz h => ?_, fun z => ‖z‖⁻¹ • z, ?_, fun z hz => ?_,
    fun z hz => ?_⟩
  · rw [mem_sphere_zero_iff_norm, mem_singleton_iff.1 h, norm_zero] at hz
    exact zero_ne_one hz
  · exact (continuousOn_id.norm.inv₀ fun z hz => norm_ne_zero_iff.2 hz).smul continuousOn_id
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]
  · rw [mem_sphere_zero_iff_norm] at hz
    simp [hz]

/-- The product of a neighbourhood retract with two heights is a neighbourhood retract. -/
theorem isNbhdRetract_prod_pair {A : Set ℂ} (hA : IsNbhdRetract A) (hc : IsClosed A) :
    IsNbhdRetract (A ×ˢ ({0, 1} : Set ℝ)) := by
  have h := fun t : ℝ => SkeinStructure.PlaneCurve.isNbhdRetract_prod_Icc hA (le_refl t)
  have h0 : A ×ˢ Icc (0 : ℝ) 0 ∩ A ×ˢ Icc (1 : ℝ) 1 = ∅ := by
    rw [prod_inter_prod, Icc_self, Icc_self, singleton_inter_eq_empty.2 (by simp), prod_empty]
  rw [insert_eq, prod_union, ← Icc_self, ← Icc_self]
  exact (h 0).union (hc.prod isClosed_Icc) (hc.prod isClosed_Icc) (h 1) (h0 ▸ isNbhdRetract_empty)

/-! ### The components of a surface with a tube -/

/-- The two discs have Euler characteristic two. -/
theorem eulerCharacteristic_closedBall_prod_pair :
    eulerCharacteristic ↥(closedBall (0 : ℂ) 1 ×ˢ ({0, 1} : Set ℝ)) = 2 := by
  let K : ℝ → Set (ℂ × ℝ) := fun t => closedBall 0 1 ×ˢ {t}
  have h : ∀ t, ContractibleSpace (K t) := fun t =>
    ((convex_closedBall (0 : ℂ) 1).prod (convex_singleton t)).contractibleSpace ⟨(0, t), by simp⟩
  have hK : ∀ t, IsCompact (K t) := fun t => (isCompact_closedBall _ _).prod isCompact_singleton
  have hU : closedBall (0 : ℂ) 1 ×ˢ ({0, 1} : Set ℝ) = ⋃ t ∈ ({0, 1} : Finset ℝ), K t := by
    ext p
    simp [K, and_or_left]
  rw [hU, (Underlying.eulerCharacteristic_biUnion (fun t _ => hK t) (fun s _ t _ hst =>
    disjoint_prod.2 (Or.inr (disjoint_singleton.2 hst)))
    fun t _ => ⟨_, isHomologyFinite_of_contractibleSpace⟩).2, Finset.sum_pair zero_ne_one]
  rw [Geometry.SimplicialComplex.eulerCharacteristic_eq_one_of_contractibleSpace (K 0),
    Geometry.SimplicialComplex.eulerCharacteristic_eq_one_of_contractibleSpace (K 1)]
  rfl

/-- The wall has Euler characteristic zero. -/
theorem eulerCharacteristic_sphere_prod_Icc :
    eulerCharacteristic ↥(sphere (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1) = 0 := by
  have : ContractibleSpace (Icc (0 : ℝ) 1) := (convex_Icc 0 1).contractibleSpace ⟨0, by simp⟩
  exact (eulerCharacteristic_eq_of_homeomorph (Homeomorph.Set.prod _ _)).trans
    (Manifold.eulerCharacteristic_circle_prod_eq_zero isHomologyFinite_of_contractibleSpace).2

/-- **The components of a surface with a tube.** -/
theorem IsTube.exists_pieces [LocallyConnectedSpace C] [LocallyConnectedSpace C']
    (h : IsTube φ C C') (hC : IsCompact C) (hC' : IsCompact C')
    (hr : ∀ P ⊆ C, IsClosed P → IsClosed (C \ P) → IsNbhdRetract P)
    (hr' : ∀ P ⊆ C', IsClosed P → IsClosed (C' \ P) → IsNbhdRetract P) :
    ∃ K ∈ pieces C', ∃ L₀ ∈ pieces C, ∃ L₁ ∈ pieces C, φ '' (closedBall 0 1 ×ˢ {0}) ⊆ L₀ ∧
      φ '' (closedBall 0 1 ×ˢ {1}) ⊆ L₁ ∧ pieces C' \ {K} = pieces C \ {L₀, L₁} ∧
      K \ φ '' solidCylinder = (L₀ ∪ L₁) \ φ '' solidCylinder ∧
      eulerCharacteristic K + 2 = eulerCharacteristic ↥(L₀ ∪ L₁) := by
  have hφ := h.isOpenEmbedding
  have hZ : IsCompact (φ '' solidCylinder) :=
    ((isCompact_closedBall (0 : ℂ) 1).prod isCompact_Icc).image hφ.continuous
  have hcon : ∀ {A : Set (ℂ × ℝ)}, IsConnected A → IsConnected (φ '' A) := fun hA =>
    hA.image φ hφ.continuous.continuousOn
  have hD : ∀ t : ℝ, IsConnected (φ '' (closedBall 0 1 ×ˢ {t})) := fun t =>
    hcon (((convex_closedBall (0 : ℂ) 1).isConnected ⟨0, by simp⟩).prod isConnected_singleton)
  have hL : IsConnected (φ '' (sphere 0 1 ×ˢ Icc 0 1)) :=
    hcon ((isConnected_sphere (by simp) 0 zero_le_one).prod (isConnected_Icc zero_le_one))
  obtain ⟨K, hK, L₀, hL₀, L₁, hL₁, hKW, hD₀, hD₁, hP, hKL⟩ :=
    ComparisonTheorems.WehrliEmbedded.exists_pieces_of_surgery hC'.isClosed hC.isClosed hZ.isClosed
      subset_rfl h.sdiff.symm (h.inter' ▸ hL) (D₀ := φ '' (closedBall 0 1 ×ˢ {0}))
      (D₁ := φ '' (closedBall 0 1 ×ˢ {1})) (by
        rw [h.inter, ← image_union, ← prod_union, ← insert_eq]) (hD 0) (hD 1)
  refine ⟨K, hK, L₀, hL₀, L₁, hL₁, hD₀, hD₁, hP, hKL, ?_⟩
  set D := φ '' (closedBall 0 1 ×ˢ {0, 1}) with hDdef
  set W := φ '' (sphere 0 1 ×ˢ Icc 0 1)
  set M := φ '' (sphere 0 1 ×ˢ {0, 1})
  have hWD : W ∩ D = M := by
    rw [← image_inter hφ.injective, prod_inter_prod,
      inter_eq_self_of_subset_left sphere_subset_closedBall,
      inter_eq_self_of_subset_right (pair_subset (by simp) (by simp))]
  have hK1 : K ∩ φ '' solidCylinder = W := Subset.antisymm
    (fun p hp => h.inter'.subset ⟨subset_of_mem_pieces hK hp.1, hp.2⟩)
    fun p hp => ⟨hKW (h.inter'.symm.subset hp), (h.inter'.symm.subset hp).2⟩
  have hL1 : (L₀ ∪ L₁) ∩ φ '' solidCylinder = D := by
    refine Subset.antisymm (fun p hp => h.inter.subset ⟨hp.1.elim
      (fun h => subset_of_mem_pieces hL₀ h) fun h => subset_of_mem_pieces hL₁ h, hp.2⟩)
      fun p hp => ⟨?_, (h.inter.symm.subset hp).2⟩
    rw [hDdef, insert_eq, prod_union, image_union] at hp
    exact hp.imp (fun h => hD₀ h) fun h => hD₁ h
  have hDZ : D ⊆ φ '' solidCylinder := hL1 ▸ inter_subset_right
  have hWZ : W ⊆ φ '' solidCylinder := hK1 ▸ inter_subset_right
  have hU : K ∪ D = (L₀ ∪ L₁) ∪ W := by
    conv_lhs => rw [← sdiff_union_inter K (φ '' solidCylinder), hKL, hK1, union_assoc,
      union_comm W D, ← union_assoc, ← hL1, sdiff_union_inter]
  have hKD : K ∩ D = M := by
    rw [← inter_eq_self_of_subset_right hDZ, ← inter_assoc, hK1, hWD]
  have hLW : (L₀ ∪ L₁) ∩ W = M := by
    rw [← inter_eq_self_of_subset_right hWZ, ← inter_assoc, hL1, inter_comm, hWD]
  have hKc := isClosed_of_mem_pieces hC'.isClosed hK
  have hLc := (isClosed_of_mem_pieces hC.isClosed hL₀).union
    (isClosed_of_mem_pieces hC.isClosed hL₁)
  have hLC : L₀ ∪ L₁ ⊆ C := union_subset (subset_of_mem_pieces hL₀) (subset_of_mem_pieces hL₁)
  have hLr : IsNbhdRetract (L₀ ∪ L₁) := hr _ hLC hLc (by
    have := (Underlying.isClosed_sUnion_of_subset_pieces (A := {L₀, L₁}) hC
      (pair_subset hL₀ hL₁)).2
    rwa [sUnion_pair] at this)
  have hKr : IsNbhdRetract K := hr' K (subset_of_mem_pieces hK) hKc
    (isClosed_sdiff_of_mem_pieces hC'.isClosed hK)
  have hMr : IsNbhdRetract M := isNbhdRetract_image hφ
    (isNbhdRetract_prod_pair isNbhdRetract_sphere isClosed_sphere)
  have hDr : IsNbhdRetract D := isNbhdRetract_image hφ
    (isNbhdRetract_prod_pair isNbhdRetract_closedBall isClosed_closedBall)
  have hWr : IsNbhdRetract W := isNbhdRetract_image hφ
    (SkeinStructure.PlaneCurve.isNbhdRetract_prod_Icc isNbhdRetract_sphere zero_le_one)
  have hDc : IsCompact D :=
    ((isCompact_closedBall _ _).prod (toFinite _).isCompact).image hφ.continuous
  have hWc : IsCompact W := ((isCompact_sphere _ _).prod isCompact_Icc).image hφ.continuous
  have e1 := (SkeinStructure.PlaneCurve.eulerCharacteristic_union_add_inter
    (hC'.of_isClosed_subset hKc (subset_of_mem_pieces hK)) hDc hKr hDr (hKD ▸ hMr)).2
  have e2 := (SkeinStructure.PlaneCurve.eulerCharacteristic_union_add_inter
    (hC.of_isClosed_subset hLc hLC) hWc hLr hWr (hLW ▸ hMr)).2
  rw [hU, hKD] at e1
  rw [hLW] at e2
  have hD2 : eulerCharacteristic D = 2 :=
    (eulerCharacteristic_eq_of_homeomorph (hφ.isEmbedding.homeomorphImage _)).symm.trans
      eulerCharacteristic_closedBall_prod_pair
  have hW0 : eulerCharacteristic W = 0 :=
    (eulerCharacteristic_eq_of_homeomorph (hφ.isEmbedding.homeomorphImage _)).symm.trans
      eulerCharacteristic_sphere_prod_Icc
  linarith

end BarNatan
