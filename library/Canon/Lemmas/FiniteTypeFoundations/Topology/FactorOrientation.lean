/-
The factors of a composite and of a sum along the side sit in it with their orientations.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.FacePatch
import Canon.Lemmas.FiniteTypeFoundations.Topology.SurgeryGlue
import Canon.Lemmas.FiniteTypeFoundations.Topology.CompositeUnits

/-!
# Orientations of the factors

A copy of a cobordism among two closed pieces of another, meeting the other piece only in the
boundary, is openly embedded on the interior, and one patch of a face decides that the orientation
is kept.  The patches of the tops serve for the upper factor of a composite and for both summands
of a sum along the side, those of the sides for the lower factor.

## Main results

* `FiniteTypeFoundations.Cobordism.exists_sidePatch_positive`
* `FiniteTypeFoundations.Cobordism.preservesOn_upper`, `preservesOn_lower`
* `FiniteTypeFoundations.Cobordism.preservesOn_left`, `preservesOn_right`
-/

open AlgebraicTopology Set Topology TopManifold FiniteTypeFoundations.LocalDegree

noncomputable section

namespace FiniteTypeFoundations

/-- A window inside the face keeps the box. -/
theorem mapsTo_stretch {a₀ b₀ a₁ b₁ : ℝ} (h₀ : 0 < a₀) (h₁ : 0 < a₁) (hl : -1 ≤ b₀ - a₀)
    (hr : a₀ + b₀ ≤ 1) (hl' : 1 / 2 ≤ a₁ / 2 + b₁) (hr' : a₁ + b₁ ≤ 1) :
    MapsTo (stretch a₀ b₀ a₁ b₁) patchBox patchBox := fun q hq => by
  refine ⟨?_, ?_, by simpa [stretch] using hq.2.2⟩
  · simp only [stretch, Matrix.cons_val_zero]
    constructor <;> nlinarith [hq.1.1, hq.1.2]
  · simp only [stretch, Matrix.cons_val_one, Matrix.cons_val_zero]
    constructor <;> nlinarith [hq.2.1.1, hq.2.1.2]

/-- A quarter of a summand is a narrow window. -/
theorem window_width (n : ℕ) : 0 < (4 * ((n : ℝ) + 1))⁻¹ ∧ (4 * ((n : ℝ) + 1))⁻¹ ≤ 1 / 4 := by
  refine ⟨by positivity, ?_⟩
  rw [one_div]
  exact inv_anti₀ (by norm_num) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])

/-- A window of the face of a positive patch is positive. -/
theorem carries_comp_stretch {M : Type} [TopologicalSpace M] [T1Space M] {ν : ClassFamily 3 M}
    {ψ : Space → M} (hc : ∀ q ∈ patchInterior, Carries spaceClass ν ψ q) {a₀ b₀ a₁ b₁ : ℝ}
    (h₀ : 0 < a₀) (h₁ : 0 < a₁) (hm : MapsTo (stretch a₀ b₀ a₁ b₁) patchBox patchBox)
    {q : Space} (hq : q ∈ patchInterior) :
    Carries spaceClass ν (ψ ∘ stretch a₀ b₀ a₁ b₁) q :=
  (carries_stretch h₀ h₁ q).comp (hc _ (stretch_mem_patchInterior hm hq))

/-- A map positive in a window is positive at the point of the window. -/
theorem carries_of_comp_stretch {M : Type} [TopologicalSpace M] [T1Space M] {ν : ClassFamily 3 M}
    {ψ : Space → M} {a₀ b₀ a₁ b₁ : ℝ} (h₀ : 0 < a₀) (h₁ : 0 < a₁) {q : Space}
    (hc : Carries spaceClass ν (ψ ∘ stretch a₀ b₀ a₁ b₁) q) :
    Carries spaceClass ν ψ (stretch a₀ b₀ a₁ b₁ q) := by
  have e : ∀ p, stretch a₀ b₀ a₁ b₁ (stretch a₀⁻¹ (-b₀ / a₀) a₁⁻¹ (-b₁ / a₁) p) = p := fun p => by
    ext i
    fin_cases i <;> simp [stretch] <;> field_simp <;> ring
  have e' : stretch a₀⁻¹ (-b₀ / a₀) a₁⁻¹ (-b₁ / a₁) (stretch a₀ b₀ a₁ b₁ q) = q := by
    ext i
    fin_cases i <;> simp [stretch] <;> field_simp <;> ring
  refine ((carries_stretch (inv_pos.2 h₀) (inv_pos.2 h₁) _).comp (e'.symm ▸ hc)).congr
    (Filter.Eventually.of_forall fun p => ?_)
  exact congrArg ψ (e p)

namespace Cobordism

variable {g g' f f' h k : ℕ}

/-- **A closed piece keeps the orientation** when two patches of corresponding faces are
positive. -/
theorem preservesOn_piece {M : Cobordism g f} {P : Cobordism g' f'} {N : Type}
    [TopologicalSpace N] {i : C(M.carrier, P.carrier)} {j : N → P.carrier} (hi : IsEmbedding i)
    (hj : IsClosed (range j)) (hcov : range i ∪ range j = univ)
    (hseam : ∀ a b, i a = j b → a ∈ range M.param) {v ψ : Space → M.carrier}
    {w φ : Space → P.carrier} (hψ : IsFacePatch v ψ) (hφ : IsFacePatch w φ)
    (hc : ∀ q ∈ patchInterior, Carries spaceClass (localClass M.orientation) ψ q)
    (hc' : ∀ q ∈ patchInterior, Carries spaceClass (localClass P.orientation) φ q)
    (hvw : ∀ q ∈ patchBox, q 2 = 1 → i (v q) = w q)
    (hoff : ∀ q ∈ patchBox, q 2 = 1 → i (v q) ∉ range j) :
    IsOpenEmbedding ((manifoldInterior 3 M.carrier).domRestrict i) ∧
      M.orientation.PreservesOn P.orientation i (manifoldInterior 3 M.carrier) := by
  have := M.compactSpace
  have := M.connectedSpace
  have hM := M.isTopologicalManifold
  have hP := P.isTopologicalManifold
  have := hM.t2Space
  have := hP.t2Space
  have := regularSpace_of_manifold hM
  have := regularSpace_of_manifold hP
  have hI := LocalDegree.isOpen_manifoldInterior hM
  set C : Set M.carrier := (i ⁻¹' range j)ᶜ
  have hC : IsOpen C := (hj.preimage i.continuous).isOpen_compl
  have hIC : manifoldInterior 3 M.carrier ⊆ C := fun x hx ⟨b, hb⟩ => by
    obtain ⟨p, rfl⟩ := hseam x b hb.symm
    exact hx (M.param_mem_boundary p)
  have hemb : ∀ {W : Set M.carrier}, IsOpen W → W ⊆ C → IsOpenEmbedding (W.domRestrict i) := by
    refine fun {W} hW hWC => ⟨hi.comp IsEmbedding.subtypeVal, ?_⟩
    rw [Set.range_domRestrict]
    exact isOpen_image_of_disjoint_range hi hj hcov hW
      (disjoint_left.2 fun p ⟨x, hx, e⟩ hp => hWC hx (e ▸ hp : i x ∈ range j))
  have hψC : MapsTo ψ patchBox C := fun q hq => by
    by_cases h2 : q 2 = 1
    · rw [hψ.eq_face q hq h2]
      exact hoff q hq h2
    · exact hIC (hψ.mapsTo_interior ⟨hq.1, hq.2.1, hq.2.2.1, lt_of_le_of_ne hq.2.2.2 h2⟩)
  have hiψ : IsFacePatch w (i ∘ ψ) := (hψ.comp hC (hemb hC subset_rfl) hψC).congr hvw
  have hq₀ := patchInterior_nonempty
  have hat : Carries (localClass M.orientation) (localClass P.orientation) i _ :=
    Carries.of_comp isOpen_patchInterior hq₀ (isOpenEmbedding_patchInterior hψ.isOpenEmbedding)
      (hc _ hq₀) (hiψ.carries hφ hP (isFamilyOn_localClass _ hP) hc' hq₀)
  refine ⟨hemb hI hIC, (preservesOn_iff hM hP hI (hemb hI hIC)).2 fun x _ hx => ?_⟩
  exact LocalDegree.carries_of_carries (isFamilyOn_localClass _ hM) (isFamilyOn_localClass _ hP)
    (isPreconnected_iff_preconnectedSpace.2
      hM.pathConnectedSpace_manifoldInterior.connectedSpace.toPreconnectedSpace)
    (hemb hI hIC)
    (fun y hy => (mem_manifoldInterior_iff_of_embedding hI (hemb hI hIC) hy).2 hy)
    (hψ.mapsTo_interior hq₀) hat hx

/-- The upper factor of a composite keeps its orientation. -/
theorem preservesOn_upper {M : Cobordism g h} {N : Cobordism h f} {P : Cobordism g f}
    {i : C(M.carrier, P.carrier)} {j : C(N.carrier, P.carrier)} (hi : IsEmbedding i)
    (hcov : range i ∪ range j = univ)
    (hm : ∀ a b, i a = j b ↔ ∃ x, a = M.bottom x ∧ b = N.top x)
    (ht : ∀ x, P.top x = i (M.top x)) :
    IsOpenEmbedding ((manifoldInterior 3 M.carrier).domRestrict i) ∧
      M.orientation.PreservesOn P.orientation i (manifoldInterior 3 M.carrier) := by
  have := N.compactSpace
  have := P.isTopologicalManifold.t2Space
  obtain ⟨ψ, hψ, hc⟩ := M.exists_topPatch
  obtain ⟨φ, hφ, hc'⟩ := P.exists_topPatch
  refine preservesOn_piece hi (isCompact_range j.continuous).isClosed hcov (fun a b e => ?_)
    hψ hφ hc hc' (fun q _ _ => (ht _).symm) fun q hq _ => ?_
  · obtain ⟨x, rfl, -⟩ := (hm a b).1 e
    exact ⟨_, rfl⟩
  · rintro ⟨b, hb⟩
    obtain ⟨x, e, -⟩ := (hm _ b).1 hb.symm
    have e' := congrArg (fun p : modelSurface g h => (p : Space) 2)
      (M.isEmbedding_param.injective e)
    simp [modelTop, modelBottom, vertical,
      flatPoint_apply (Ioo_subset_Icc_self hq.1) (Ioo_subset_Icc_self hq.2.1)] at e'
    linarith [apply_two_le x.2]

/-- **The patch of the side of every cobordism is positive**: it is that of a product on top. -/
theorem exists_sidePatch_positive (X : Cobordism g f) : ∃ ψ, IsFacePatch X.sideFace ψ ∧
    ∀ q ∈ patchInterior, Carries spaceClass (localClass X.orientation) ψ q := by
  have hI := (Cobordism.identity g).isTopologicalManifold
  have hX := X.isTopologicalManifold
  obtain ⟨P, hP⟩ := exists_isComposite (Cobordism.identity g) X
  obtain ⟨F, hF, hFo⟩ := hP.equivalent_of_identity_left
  obtain ⟨i, j, hi, hj, hcov, hm, ht, -, hu, -⟩ := hP
  obtain ⟨hie, hio⟩ := preservesOn_upper hi hcov hm ht
  have := X.compactSpace
  have hP' := P.isTopologicalManifold
  have := hI.t2Space
  have := hX.t2Space
  have := hP'.t2Space
  obtain ⟨χ, hχ, hcχ⟩ := exists_sidePatch_identity g
  obtain ⟨ψ, hψ⟩ := X.exists_sidePatch
  set T := FiniteTypeFoundations.stretch 1 0 (1 / 2) (1 / 4)
  have hT : MapsTo T patchBox patchBox :=
    mapsTo_stretch one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hface : ∀ q ∈ patchBox, q 2 = 1 →
      F (i ((Cobordism.identity g).sideFace q)) = (X.sideFace ∘ T) q := fun q hq _ => by
    have h0 := Ioo_subset_Icc_self hq.1
    have hz := Ioo_subset_Icc_self (sideHeight_mem hq)
    have h0' := Ioo_subset_Icc_self (hT hq).1
    have hz' := Ioo_subset_Icc_self (sideHeight_mem (hT hq))
    refine (congrArg F (hu (sidePoint (T q 0, 3 - 4 * T q 1))
      (sidePoint (q 0, 3 - 4 * q 1)) ?_ ?_ ?_).symm).trans (hF _)
    all_goals simp only [sidePoint_apply h0 hz, sidePoint_apply h0' hz']
    all_goals simp [T, stretch]
    ring
  have hjc : IsClosed (range j) := (isCompact_range j.continuous).isClosed
  have hC : IsOpen (i ⁻¹' range j)ᶜ := (hjc.preimage i.continuous).isOpen_compl
  have hCe : IsOpenEmbedding ((i ⁻¹' range j)ᶜ.domRestrict (F ∘ i)) := by
    refine F.isOpenEmbedding.comp (f := (i ⁻¹' range j)ᶜ.domRestrict i)
      ⟨hi.comp IsEmbedding.subtypeVal, ?_⟩
    rw [Set.range_domRestrict]
    exact isOpen_image_of_disjoint_range hi hjc hcov hC
      (disjoint_left.2 fun p ⟨x, hx, e⟩ hp => hx (e ▸ hp : i x ∈ range j))
  have hχC : MapsTo χ patchBox (i ⁻¹' range j)ᶜ := fun q hq ⟨b, hb⟩ => by
    obtain ⟨x, e, -⟩ := (hm _ b).1 hb.symm
    by_cases h2 : q 2 = 1
    · rw [hχ.eq_face q hq h2] at e
      have e' := congrArg (fun p : modelSurface g g => (p : Space) 2)
        ((Cobordism.identity g).isEmbedding_param.injective e)
      simp [modelSide, modelBottom, vertical, sidePoint_apply (Ioo_subset_Icc_self hq.1)
        (Ioo_subset_Icc_self (sideHeight_mem hq))] at e'
      have e1 := congrArg (fun p : modelSurface g g => (p : Space) 1)
        ((Cobordism.identity g).isEmbedding_param.injective e)
      simp [modelSide, modelBottom, vertical, sidePoint_apply (Ioo_subset_Icc_self hq.1)
        (Ioo_subset_Icc_self (sideHeight_mem hq))] at e1
      linarith [apply_two_eq_zero x.2 (by linarith : (1 : ℝ) / 2 < (x : Space) 1),
        (sideHeight_mem hq).1]
    · exact hχ.mapsTo_interior ⟨hq.1, hq.2.1, hq.2.2.1, lt_of_le_of_ne hq.2.2.2 h2⟩
        (e.symm ▸ (Cobordism.identity g).param_mem_boundary _)
  have hq₀ := patchInterior_nonempty
  have hmi := hχ.mapsTo_interior hq₀
  have h1 : Carries spaceClass (localClass X.orientation) ((F ∘ i) ∘ χ) _ :=
    (hcχ _ hq₀).comp (((preservesOn_iff hI hP' (LocalDegree.isOpen_manifoldInterior hI) hie).1
        hio _ hmi hmi).comp
      ((preservesOn_iff hP' hX isOpen_univ (F.isOpenEmbedding.comp
        isOpen_univ.isOpenEmbedding_subtypeVal)).1 hFo _ (mem_univ _)
        ((mem_manifoldInterior_iff_of_embedding (LocalDegree.isOpen_manifoldInterior hI) hie
          hmi).2 hmi)))
  have hν := isFamilyOn_localClass X.orientation hX
  have hFiχ : IsFacePatch (X.sideFace ∘ T) ((F ∘ i) ∘ χ) := (hχ.comp hC hCe hχC).congr hface
  have hψT : IsFacePatch (X.sideFace ∘ T) (ψ ∘ T) := hψ.stretch one_pos (by norm_num) hT
  refine ⟨ψ, hψ, fun q hq => hψ.carries_all hX hν (stretch_mem_patchInterior hT hq₀)
    (carries_of_comp_stretch one_pos (by norm_num) (hψT.carries hFiχ hX hν
      (fun p hp => hFiχ.carries_all hX hν hq₀ h1 hp) hq₀)) hq⟩

/-- The lower factor of a composite keeps its orientation. -/
theorem preservesOn_lower {M : Cobordism g h} {N : Cobordism h f} {P : Cobordism g f}
    {i : C(M.carrier, P.carrier)} {j : C(N.carrier, P.carrier)} (hj : IsEmbedding j)
    (hcov : range i ∪ range j = univ)
    (hm : ∀ a b, i a = j b ↔ ∃ x, a = M.bottom x ∧ b = N.top x)
    (hd : ∀ p q : sideFaces, (q : Space) 0 = (p : Space) 0 → (q : Space) 1 = (p : Space) 1 →
      (q : Space) 2 = 2 * (p : Space) 2 + 1 → P.side p = j (N.side q)) :
    IsOpenEmbedding ((manifoldInterior 3 N.carrier).domRestrict j) ∧
      N.orientation.PreservesOn P.orientation j (manifoldInterior 3 N.carrier) := by
  have := M.compactSpace
  have := P.isTopologicalManifold.t2Space
  obtain ⟨ψ, hψ, hc⟩ := N.exists_sidePatch_positive
  obtain ⟨φ, hφ, hc'⟩ := P.exists_sidePatch_positive
  set T := FiniteTypeFoundations.stretch 1 0 (1 / 2) (1 / 2)
  have hT : MapsTo T patchBox patchBox :=
    mapsTo_stretch one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine preservesOn_piece hj (isCompact_range i.continuous).isClosed
    (by rw [union_comm, hcov]) (fun a b e => ?_) hψ (hφ.stretch one_pos (by norm_num) hT) hc
    (fun q hq => carries_comp_stretch hc' one_pos (by norm_num) hT hq) (fun q hq _ => ?_)
    fun q hq _ => ?_
  · obtain ⟨x, -, rfl⟩ := (hm b a).1 e.symm
    exact ⟨_, rfl⟩
  · refine (hd (sidePoint (T q 0, 3 - 4 * T q 1)) (sidePoint (q 0, 3 - 4 * q 1)) ?_ ?_ ?_).symm
    all_goals simp only [sidePoint_apply (Ioo_subset_Icc_self hq.1)
      (Ioo_subset_Icc_self (sideHeight_mem hq)), sidePoint_apply (Ioo_subset_Icc_self (hT hq).1)
      (Ioo_subset_Icc_self (sideHeight_mem (hT hq)))]
    all_goals simp [T, stretch]
    ring
  · rintro ⟨a, ha⟩
    obtain ⟨x, -, e⟩ := (hm a _).1 ha
    have e' := congrArg (fun p : modelSurface h f => (p : Space) 2)
      (N.isEmbedding_param.injective e)
    simp [modelSide, modelTop, vertical, sidePoint_apply (Ioo_subset_Icc_self hq.1)
      (Ioo_subset_Icc_self (sideHeight_mem hq))] at e'
    linarith [x.2.2.2.1, hq.2.1.1]

/-- The left summand of a sum along the side keeps its orientation. -/
theorem preservesOn_left {M : Cobordism g f} {N : Cobordism h k}
    {P : Cobordism (g + h) (f + k)} {i : C(M.carrier, P.carrier)} {j : C(N.carrier, P.carrier)}
    (hi : IsEmbedding i) (hcov : range i ∪ range j = univ)
    (hm : ∀ a b, i a = j b ↔ ∃ y z, a = M.side (rightFace y z) ∧ b = N.side (leftFace y z))
    (ht : ∀ x, P.top (sumLeft g h x) = i (M.top x)) :
    IsOpenEmbedding ((manifoldInterior 3 M.carrier).domRestrict i) ∧
      M.orientation.PreservesOn P.orientation i (manifoldInterior 3 M.carrier) := by
  have := N.compactSpace
  have := P.isTopologicalManifold.t2Space
  have := M.isTopologicalManifold.t2Space
  obtain ⟨ψ, hψ, hc⟩ := M.exists_topPatch
  obtain ⟨φ, hφ, hc'⟩ := P.exists_topPatch
  have hwin : ∀ n : ℕ, 0 < (4 * ((n : ℝ) + 1))⁻¹ ∧
      MapsTo (stretch (4 * ((n : ℝ) + 1))⁻¹ ((4 * ((n : ℝ) + 1))⁻¹ - 1) 1 0) patchBox patchBox :=
    fun n => ⟨(window_width n).1, mapsTo_stretch (window_width n).1 one_pos
      (by linarith [window_width n]) (by linarith [window_width n]) (by norm_num) (by norm_num)⟩
  refine preservesOn_piece hi (isCompact_range j.continuous).isClosed hcov (fun a b e => ?_)
    (hψ.stretch (hwin g).1 one_pos (hwin g).2) (hφ.stretch (hwin (g + h)).1 one_pos (hwin _).2)
    (fun q hq => carries_comp_stretch hc (hwin g).1 one_pos (hwin g).2 hq)
    (fun q hq => carries_comp_stretch hc' (hwin _).1 one_pos (hwin _).2 hq)
    (fun q hq _ => ?_) fun q hq _ => ?_
  · obtain ⟨y, z, rfl, -⟩ := (hm a b).1 e
    exact ⟨_, rfl⟩
  · refine (ht _).symm.trans (congrArg P.top (Subtype.ext ?_))
    show leftPoint g h (flatPoint g _ : Space) = (flatPoint (g + h) _ : Space)
    rw [flatPoint_apply (Ioo_subset_Icc_self ((hwin g).2 hq).1)
      (Ioo_subset_Icc_self ((hwin g).2 hq).2.1), flatPoint_apply
      (Ioo_subset_Icc_self ((hwin (g + h)).2 hq).1)
      (Ioo_subset_Icc_self ((hwin (g + h)).2 hq).2.1)]
    have hX : ((g : ℝ) + 1) / 2 * (stretch (4 * ((g : ℝ) + 1))⁻¹ ((4 * ((g : ℝ) + 1))⁻¹ - 1) 1 0 q
        0 + 1) = (q 0 + 1) / 8 := by
      simp [stretch]
      field_simp
      ring
    ext l
    fin_cases l
    · simp only [leftPoint, leftCoord, Fin.zero_eta, Matrix.cons_val_zero]
      rw [hX, leftStretch_of_le (by linarith [hq.1.2, (Nat.cast_nonneg g : (0 : ℝ) ≤ g)])]
      simp [stretch]
      field_simp
      ring
    all_goals simp [leftPoint, stretch]
  · rintro ⟨b, hb⟩
    obtain ⟨y, z, e, -⟩ := (hm _ b).1 hb.symm
    have hq' := (hwin g).2 hq
    simp only [Function.comp_apply] at e
    generalize stretch _ _ _ _ q = r at e hq'
    have e' := congrArg (fun p : modelSurface g f => (p : Space) 0)
      (M.isEmbedding_param.injective e)
    simp [modelTop, modelSide, rightFace, vertical,
      flatPoint_apply (Ioo_subset_Icc_self hq'.1) (Ioo_subset_Icc_self hq'.2.1)] at e'
    linarith [hq'.1.2]

/-- The right summand of a sum along the side keeps its orientation. -/
theorem preservesOn_right {M : Cobordism g f} {N : Cobordism h k}
    {P : Cobordism (g + h) (f + k)} {i : C(M.carrier, P.carrier)} {j : C(N.carrier, P.carrier)}
    (hj : IsEmbedding j) (hcov : range i ∪ range j = univ)
    (hm : ∀ a b, i a = j b ↔ ∃ y z, a = M.side (rightFace y z) ∧ b = N.side (leftFace y z))
    (ht : ∀ x, P.top (sumRight g h x) = j (N.top x)) :
    IsOpenEmbedding ((manifoldInterior 3 N.carrier).domRestrict j) ∧
      N.orientation.PreservesOn P.orientation j (manifoldInterior 3 N.carrier) := by
  have := M.compactSpace
  have := P.isTopologicalManifold.t2Space
  have := N.isTopologicalManifold.t2Space
  obtain ⟨ψ, hψ, hc⟩ := N.exists_topPatch
  obtain ⟨φ, hφ, hc'⟩ := P.exists_topPatch
  have hwin : ∀ n : ℕ, 0 < (4 * ((n : ℝ) + 1))⁻¹ ∧
      MapsTo (stretch (4 * ((n : ℝ) + 1))⁻¹ (1 - (4 * ((n : ℝ) + 1))⁻¹) 1 0) patchBox patchBox :=
    fun n => ⟨(window_width n).1, mapsTo_stretch (window_width n).1 one_pos
      (by linarith [window_width n]) (by linarith [window_width n]) (by norm_num) (by norm_num)⟩
  refine preservesOn_piece hj (isCompact_range i.continuous).isClosed
    (by rw [union_comm, hcov]) (fun a b e => ?_)
    (hψ.stretch (hwin h).1 one_pos (hwin h).2) (hφ.stretch (hwin (g + h)).1 one_pos (hwin _).2)
    (fun q hq => carries_comp_stretch hc (hwin h).1 one_pos (hwin h).2 hq)
    (fun q hq => carries_comp_stretch hc' (hwin _).1 one_pos (hwin _).2 hq)
    (fun q hq _ => ?_) fun q hq _ => ?_
  · obtain ⟨y, z, -, rfl⟩ := (hm b a).1 e.symm
    exact ⟨_, rfl⟩
  · refine (ht _).symm.trans (congrArg P.top (Subtype.ext ?_))
    show rightPoint g h (flatPoint h _ : Space) = (flatPoint (g + h) _ : Space)
    rw [flatPoint_apply (Ioo_subset_Icc_self ((hwin h).2 hq).1)
      (Ioo_subset_Icc_self ((hwin h).2 hq).2.1), flatPoint_apply
      (Ioo_subset_Icc_self ((hwin (g + h)).2 hq).1)
      (Ioo_subset_Icc_self ((hwin (g + h)).2 hq).2.1)]
    have hX : ((h : ℝ) + 1) / 2 * (stretch (4 * ((h : ℝ) + 1))⁻¹ (1 - (4 * ((h : ℝ) + 1))⁻¹) 1 0 q
        0 + 1) = h + 1 + (q 0 - 1) / 8 := by
      simp [stretch]
      field_simp
      ring
    ext l
    fin_cases l
    · simp only [rightPoint, rightCoord, Fin.zero_eta, Matrix.cons_val_zero]
      rw [hX, rightStretch_of_ge g (by linarith [hq.1.1, (Nat.cast_nonneg h : (0 : ℝ) ≤ h)])]
      simp [stretch]
      field_simp
      ring
    all_goals simp [rightPoint, stretch]
  · rintro ⟨a, ha⟩
    obtain ⟨y, z, -, e⟩ := (hm a _).1 ha
    have hq' := (hwin h).2 hq
    simp only [Function.comp_apply] at e
    generalize stretch _ _ _ _ q = r at e hq'
    have e' := congrArg (fun p : modelSurface h k => (p : Space) 0)
      (N.isEmbedding_param.injective e)
    simp [modelTop, modelSide, leftFace, vertical,
      flatPoint_apply (Ioo_subset_Icc_self hq'.1) (Ioo_subset_Icc_self hq'.2.1)] at e'
    linarith [hq'.1.1]

end Cobordism

end FiniteTypeFoundations

end
