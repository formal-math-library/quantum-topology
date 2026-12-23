/-
Patches of the top and of the side of the boundary of a cobordism.
-/
import Canon.FiniteTypeFoundations.Cobordism.Identity
import Canon.Lemmas.FiniteTypeFoundations.Capping.LocalDegree

/-!
# Patches of faces of the boundary

A patch of a face is an open embedding of the half-open box with prescribed values on its face.
Such patches agree on orientations, can be narrowed by affine changes of the two coordinates of
the face, and decide whether an open embedding preserves the orientations.  For the products the
patches of the top and of the side are parts of one chart, which gives the orientation of both.

## Main definitions and results

* `FiniteTypeFoundations.IsFacePatch`: a patch with given values on the face.
* `FiniteTypeFoundations.topFace`, `sideFace`: the values on the top and on the side.
* `FiniteTypeFoundations.Cobordism.exists_topPatch`, `exists_sidePatch`: patches.
* `FiniteTypeFoundations.Cobordism.exists_sidePatch_identity`: the side of a product is positive.
-/

open AlgebraicTopology Set Topology TopManifold FiniteTypeFoundations.LocalDegree

noncomputable section

namespace FiniteTypeFoundations

/-- An affine map of positive determinant carries the classes of three-space to themselves. -/
theorem carries_spaceClass_affine (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : 0 < A.det) (b x : Space) :
    Carries spaceClass spaceClass (fun q => Matrix.toEuclideanCLM (𝕜 := ℝ) A q + b) x := by
  set L := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hd : L.det = A.det := LinearMap.det_toLin _ _
  let e : Space ≃L[ℝ] Space := L.toContinuousLinearEquivOfDetNeZero (hd ▸ hA.ne')
  refine carries_spaceClass_of_isOrientationPreservingAt isOpen_univ
    (L.continuous.add continuous_const).continuousOn
    ((add_left_injective b).comp e.injective).injOn (mem_univ x) ?_
  exact (isOrientationPreservingAt_add_right b _).comp
    (L.isOrientationPreservingAt_of_det_pos (hd ▸ hA) x)

/-- An affine change of the two coordinates of the face of the box. -/
def stretch (a₀ b₀ a₁ b₁ : ℝ) (q : Space) : Space :=
  !₂[a₀ * q 0 + b₀, a₁ * q 1 + b₁, q 2]

/-- An increasing change of the coordinates of the face keeps the classes of three-space. -/
theorem carries_stretch {a₀ b₀ a₁ b₁ : ℝ} (h₀ : 0 < a₀) (h₁ : 0 < a₁) (x : Space) :
    Carries spaceClass spaceClass (stretch a₀ b₀ a₁ b₁) x := by
  refine (carries_spaceClass_affine (Matrix.diagonal ![a₀, a₁, 1]) (by
    simp [Matrix.det_diagonal, Fin.prod_univ_three, h₀, h₁]) !₂[b₀, b₁, 0] x).congr
    (Filter.Eventually.of_forall fun q => ?_)
  ext i
  fin_cases i <;> simp [stretch, Matrix.mulVec_diagonal]

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]

/-- A patch with the values `v` on the face: an open embedding of the box equal to `v` there. -/
structure IsFacePatch (v ψ : Space → M) : Prop where
  /-- It is continuous. -/
  continuousOn : ContinuousOn ψ patchBox
  /-- It is an open embedding. -/
  isOpenEmbedding : IsOpenEmbedding (patchBox.domRestrict ψ)
  /-- It has the values on the face. -/
  eq_face : ∀ q ∈ patchBox, q 2 = 1 → ψ q = v q

namespace IsFacePatch

variable {v w ψ φ : Space → M}

/-- The open box goes to the interior. -/
theorem mapsTo_interior (h : IsFacePatch v ψ) :
    MapsTo ψ patchInterior (manifoldInterior 3 M) :=
  mapsTo_interior_of_isOpenEmbedding h.isOpenEmbedding

/-- Only the values on the face matter. -/
theorem congr (h : IsFacePatch v ψ) (hvw : ∀ q ∈ patchBox, q 2 = 1 → v q = w q) :
    IsFacePatch w ψ :=
  ⟨h.continuousOn, h.isOpenEmbedding, fun q hq h2 => (h.eq_face q hq h2).trans (hvw q hq h2)⟩

/-- **Patches of one face agree** on orientations. -/
theorem carries (h : IsFacePatch v ψ) (h' : IsFacePatch v φ) (hM : IsTopologicalManifold 3 M)
    {ν : ClassFamily 3 M} (hν : IsFamilyOn ν (manifoldInterior 3 M))
    (hc : ∀ q ∈ patchInterior, Carries spaceClass ν φ q) {q : Space} (hq : q ∈ patchInterior) :
    Carries spaceClass ν ψ q :=
  carries_of_eqOn_face h.continuousOn h.isOpenEmbedding h'.isOpenEmbedding
    (fun p hp h2 => (h.eq_face p hp h2).trans (h'.eq_face p hp h2).symm) hM hν hc hq

/-- One point decides. -/
theorem carries_all (h : IsFacePatch v ψ) (hM : IsTopologicalManifold 3 M) {ν : ClassFamily 3 M}
    (hν : IsFamilyOn ν (manifoldInterior 3 M)) {q₀ : Space} (hq₀ : q₀ ∈ patchInterior)
    (hc : Carries spaceClass ν ψ q₀) {q : Space} (hq : q ∈ patchInterior) :
    Carries spaceClass ν ψ q := by
  have := hM.t2Space
  have := regularSpace_of_manifold hM
  exact LocalDegree.carries_of_carries
    (isFamilyOn_spaceClass.mono isOpen_patchInterior (subset_univ _)) hν
    isPreconnected_patchInterior (isOpenEmbedding_patchInterior h.isOpenEmbedding)
    h.mapsTo_interior hq₀ hc hq

/-- A patch in an open part, moved by an open embedding of that part. -/
theorem comp (h : IsFacePatch v ψ) {C : Set M} (hC : IsOpen C) {i : M → N}
    (hi : IsOpenEmbedding (C.domRestrict i)) (hψ : MapsTo ψ patchBox C) :
    IsFacePatch (i ∘ v) (i ∘ ψ) := by
  refine ⟨(continuousOn_iff_continuous_domRestrict.2 hi.continuous).comp h.continuousOn hψ, ?_,
    fun q hq h2 => congrArg i (h.eq_face q hq h2)⟩
  exact hi.comp (IsOpenEmbedding.of_comp (fun q : patchBox => (⟨ψ q, hψ q.2⟩ : C))
    hC.isOpenEmbedding_subtypeVal h.isOpenEmbedding)

/-- A patch narrowed to a window of the face. -/
theorem stretch (h : IsFacePatch v ψ) {a₀ b₀ a₁ b₁ : ℝ} (h₀ : 0 < a₀) (h₁ : 0 < a₁)
    (hm : MapsTo (stretch a₀ b₀ a₁ b₁) patchBox patchBox) :
    IsFacePatch (v ∘ FiniteTypeFoundations.stretch a₀ b₀ a₁ b₁)
      (ψ ∘ FiniteTypeFoundations.stretch a₀ b₀ a₁ b₁) := by
  set T := FiniteTypeFoundations.stretch a₀ b₀ a₁ b₁
  have hT : Continuous T := by unfold T FiniteTypeFoundations.stretch; fun_prop
  let back : Space → Space := fun q => !₂[(q 0 - b₀) / a₀, (q 1 - b₁) / a₁, q 2]
  have hback : ∀ q, back (T q) = q := fun q => by
    ext i
    fin_cases i <;> simp [back, T, FiniteTypeFoundations.stretch, h₀.ne', h₁.ne']
  have hTb : ∀ q, T (back q) = q := fun q => by
    ext i
    fin_cases i <;> simp [back, T, FiniteTypeFoundations.stretch] <;> field_simp <;> ring
  refine ⟨h.continuousOn.comp hT.continuousOn hm, h.isOpenEmbedding.comp
    (g := patchBox.domRestrict ψ) (f := fun q : patchBox => (⟨T q, hm q.2⟩ : patchBox)) ⟨?_, ?_⟩,
    fun q hq h2 => h.eq_face _ (hm hq) (by simpa [T, FiniteTypeFoundations.stretch] using h2)⟩
  · exact IsEmbedding.of_comp (by fun_prop) (g := fun q : patchBox => back q) (by fun_prop)
      (by simpa [Function.comp_def, hback] using IsEmbedding.subtypeVal (p := (· ∈ patchBox)))
  · have e : range (fun q : patchBox => (⟨T q, hm q.2⟩ : patchBox)) = Subtype.val ⁻¹'
        {q : Space | back q 0 ∈ Ioo (-1) 1 ∧ back q 1 ∈ Ioo (1 / 2) 1} := by
      ext q
      constructor
      · rintro ⟨p, rfl⟩
        show back (T p) 0 ∈ _ ∧ back (T p) 1 ∈ _
        rw [hback]
        exact ⟨p.2.1, p.2.2.1⟩
      · rintro ⟨e0, e1⟩
        exact ⟨⟨back q, e0, e1, by simpa [back] using q.2.2.2⟩, Subtype.ext (hTb q)⟩
    rw [e]
    exact ((isOpen_Ioo.preimage (by fun_prop : Continuous fun q : Space => back q 0)).inter
      (isOpen_Ioo.preimage (by fun_prop : Continuous fun q : Space => back q 1))).preimage
      continuous_subtype_val

end IsFacePatch

/-- A change of the face coordinates keeps the open box. -/
theorem stretch_mem_patchInterior {a₀ b₀ a₁ b₁ : ℝ}
    (hm : MapsTo (stretch a₀ b₀ a₁ b₁) patchBox patchBox) {q : Space} (hq : q ∈ patchInterior) :
    stretch a₀ b₀ a₁ b₁ q ∈ patchInterior := by
  have h := hm (patchInterior_subset hq)
  exact ⟨h.1, h.2.1, h.2.2.1, by simpa [stretch] using hq.2.2.2⟩

/-- A point of a standard surface off the handles is flat. -/
theorem apply_two_eq_zero {g : ℕ} {x : Space} (hx : x ∈ standardSurface g) (h1 : 1 / 2 < x 1) :
    x 2 = 0 := by
  rcases hx.2.2.2 with ⟨h, -⟩ | ⟨i, hi⟩
  · exact h
  · have := (le_abs_self _).trans (bounds_of_coreDistSq_le hi.le).2.2
    linarith

/-- The point of a standard surface over given coordinates, pushed into the strip off the
handles. -/
def flatPoint (g : ℕ) : C(ℝ × ℝ, standardSurface g) :=
  ⟨fun p => ⟨!₂[(projIcc (-1) 1 (by norm_num) p.1 : ℝ),
      (projIcc (1 / 2) 1 (by norm_num) p.2 : ℝ), 0],
    by
      have h0 := (projIcc (-1 : ℝ) 1 (by norm_num) p.1).2
      have h1 := (projIcc (1 / 2 : ℝ) 1 (by norm_num) p.2).2
      refine ⟨by simpa using abs_le.2 ⟨h0.1, h0.2⟩,
        by simpa using abs_le.2 ⟨by linarith [h1.1], h1.2⟩, le_rfl, Or.inl ⟨rfl, fun i => ?_⟩⟩
      refine le_trans ?_ (le_add_of_nonneg_left (sq_nonneg _))
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      nlinarith [h1.1]⟩, by fun_prop⟩

/-- The point of the side over given coordinates of the face `y = 1`. -/
def sidePoint : C(ℝ × ℝ, sideFaces) :=
  ⟨fun p => ⟨!₂[(projIcc (-1) 1 (by norm_num) p.1 : ℝ), 1,
      (projIcc (-1) 1 (by norm_num) p.2 : ℝ)],
    by
      have h0 := (projIcc (-1 : ℝ) 1 (by norm_num) p.1).2
      have h1 := (projIcc (-1 : ℝ) 1 (by norm_num) p.2).2
      exact ⟨by simpa using abs_le.2 ⟨h0.1, h0.2⟩, by simpa using abs_le.2 ⟨h1.1, h1.2⟩⟩⟩,
    by fun_prop⟩

/-- The coordinates of a flat point. -/
theorem flatPoint_apply {g : ℕ} {x y : ℝ} (hx : x ∈ Icc (-1) 1) (hy : y ∈ Icc (1 / 2) 1) :
    (flatPoint g (x, y) : Space) = !₂[x, y, 0] := by
  simp [flatPoint, projIcc_of_mem _ hx, projIcc_of_mem _ hy]

/-- The coordinates of a point of the side. -/
theorem sidePoint_apply {x z : ℝ} (hx : x ∈ Icc (-1) 1) (hz : z ∈ Icc (-1) 1) :
    (sidePoint (x, z) : Space) = !₂[x, 1, z] := by
  simp [sidePoint, projIcc_of_mem _ hx, projIcc_of_mem _ hz]

namespace Cobordism

variable {g f : ℕ}

/-- The values of a patch of the top. -/
def topFace (X : Cobordism g f) (q : Space) : X.carrier :=
  X.top (flatPoint g (q 0, q 1))

/-- The values of a patch of the side: the second coordinate of the face runs down the height. -/
def sideFace (X : Cobordism g f) (q : Space) : X.carrier :=
  X.side (sidePoint (q 0, 3 - 4 * q 1))

/-- The height of a point of the side patch. -/
theorem sideHeight_mem {q : Space} (hq : q ∈ patchBox) : 3 - 4 * q 1 ∈ Ioo (-1 : ℝ) 1 :=
  ⟨by linarith [hq.2.1.2], by linarith [hq.2.1.1]⟩

/-- **The patch of the top is positive.** -/
theorem exists_topPatch (X : Cobordism g f) : ∃ ψ, IsFacePatch X.topFace ψ ∧
    ∀ q ∈ patchInterior, Carries spaceClass (localClass X.orientation) ψ q := by
  obtain ⟨ψ, hψ, hc⟩ := preservesBoundaryOrientation_iff.1 X.preservesBoundaryOrientation
  refine ⟨ψ, ⟨hψ.continuousOn, hψ.isOpenEmbedding, fun q hq h2 => ?_⟩, hc⟩
  refine (hψ.eq_param _ ⟨q, hq⟩ h2 ?_).symm
  show (flatPoint g (q 0, q 1) : Space) + vertical = q
  rw [flatPoint_apply (Ioo_subset_Icc_self hq.1) (Ioo_subset_Icc_self hq.2.1)]
  ext i
  fin_cases i <;> simp [vertical, h2]

/-- A patch of the side exists. -/
theorem exists_sidePatch (X : Cobordism g f) : ∃ ψ, IsFacePatch X.sideFace ψ := by
  have := X.compactSpace
  let F : Space → Space := fun q => (sidePoint (q 0, 3 - 4 * q 1) : Space)
  obtain ⟨ψ, hc, he, hp, -⟩ := exists_facePatch_subset X.isTopologicalManifold X.isEmbedding_param
    X.range_param isOpen_univ (subset_univ _) (F := F)
    (G := fun p => !₂[p 0, (3 - p 2) / 4, 0]) (by fun_prop) (by fun_prop)
    (O := {p : Space | p 0 ∈ Ioo (-1) 1 ∧ 1 / 2 < p 1 ∧ p 2 ∈ Ioo (-1) 1})
    ((isOpen_Ioo.preimage (continuous_coord 0)).inter
      ((isOpen_lt continuous_const (continuous_coord 1)).inter
        (isOpen_Ioo.preimage (continuous_coord 2))))
    (fun q _ => Or.inl (Or.inr (sidePoint _).2))
    (fun q hq => by
      simp only [F, sidePoint_apply (Ioo_subset_Icc_self hq.1)
        (Ioo_subset_Icc_self (sideHeight_mem hq))]
      exact ⟨by simpa using hq.1, by simp; norm_num, by simpa using sideHeight_mem hq⟩)
    (fun q hq => by
      simp only [F, sidePoint_apply (Ioo_subset_Icc_self hq.1)
        (Ioo_subset_Icc_self (sideHeight_mem hq))]
      constructor <;> simp)
    fun p hp => by
      obtain ⟨h0, h1, h2⟩ := hp
      have hy : (p : Space) 1 = 1 := by
        rcases p.2 with (⟨x, hx, e⟩ | h) | ⟨x, hx, e⟩
        · rw [← e] at h1 h2
          have := apply_two_eq_zero hx (by simpa [vertical] using h1)
          simp [vertical, this] at h2
        · rcases max_cases |(p : Space) 0| |(p : Space) 1| with ⟨e, -⟩ | ⟨e, -⟩
          · exact absurd (e.symm.trans h.1) (abs_lt.2 ⟨h0.1, h0.2⟩).ne
          · exact (abs_of_pos (show (0 : ℝ) < (p : Space) 1 by linarith)).symm.trans
              (e.symm.trans h.1)
        · rw [← e] at h1 h2
          have := apply_two_eq_zero hx (by simpa [vertical] using h1)
          simp [vertical, this] at h2
      refine ⟨by simpa using h0, ⟨by simp; linarith [h2.2], by simp; linarith [h2.1]⟩,
        fun q e0 e1 => ?_⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
      have e2 : 3 - 4 * q 1 = (p : Space) 2 := by rw [e1]; ring
      simp only [F, e0, e2, sidePoint_apply (Ioo_subset_Icc_self h0) (Ioo_subset_Icc_self h2)]
      ext i
      fin_cases i <;> simp [hy]
  exact ⟨ψ, hc, he, fun q hq h2 => (hp _ q hq h2 rfl).symm⟩

/-- The chart of a product over the strip off the handles. -/
def productChart (g : ℕ) (q : Space) : standardSurface g × Icc (-1 : ℝ) 1 :=
  (flatPoint g (q 0, q 1), projIcc (-1) 1 (by norm_num) (q 2))

/-- An embedding of a part of three-space by the chart of a product. -/
theorem isOpenEmbedding_productChart {E : Set Space}
    {F : Space → Space} {back : standardSurface g × Icc (-1 : ℝ) 1 → Space} (hF : Continuous F)
    (hb : Continuous back) (hback : ∀ q ∈ E, back (productChart g (F q)) = q)
    {W : Set (standardSurface g × Icc (-1 : ℝ) 1)} (hW : IsOpen W)
    (hmaps : ∀ q ∈ E, productChart g (F q) ∈ W)
    (honto : ∀ z ∈ W, back z ∈ E ∧ productChart g (F (back z)) = z) :
    IsOpenEmbedding (E.domRestrict (productChart g ∘ F)) := by
  have hc : Continuous (productChart g ∘ F) := by unfold productChart; fun_prop
  refine ⟨IsEmbedding.of_comp (hc.comp continuous_subtype_val) (g := back) hb ?_, ?_⟩
  · rw [show back ∘ E.domRestrict (productChart g ∘ F) = Subtype.val from
      funext fun q => hback q q.2]
    exact IsEmbedding.subtypeVal
  · convert hW
    ext z
    exact ⟨by rintro ⟨q, rfl⟩; exact hmaps q q.2,
      fun hz => ⟨⟨back z, (honto z hz).1⟩, (honto z hz).2⟩⟩

/-- **The side of a product is positive.** -/
theorem exists_sidePatch_identity (g : ℕ) : ∃ ψ, IsFacePatch (Cobordism.identity g).sideFace ψ ∧
    ∀ q ∈ patchInterior,
      Carries spaceClass (localClass (Cobordism.identity g).orientation) ψ q := by
  set X := Cobordism.identity g
  have hX := X.isTopologicalManifold
  have := hX.t2Space
  have := regularSpace_of_manifold hX
  have hν := isFamilyOn_localClass X.orientation hX
  let back : standardSurface g × Icc (-1 : ℝ) 1 → Space :=
    fun z => !₂[(z.1 : Space) 0, (z.1 : Space) 1, (z.2 : ℝ)]
  have hsurf : ∀ z : standardSurface g × Icc (-1 : ℝ) 1, (z.1 : Space) 0 ∈ Icc (-1) 1 →
      1 / 2 < (z.1 : Space) 1 → productChart g (back z) = z := fun z h0 h1 => by
    refine Prod.ext (Subtype.ext ?_) (by simp [productChart, back])
    show (flatPoint g _ : Space) = _
    rw [flatPoint_apply (by simpa [back] using h0)
      ⟨by simp [back]; linarith, by simpa [back] using (abs_le.1 z.1.2.2.1).2⟩]
    ext i
    fin_cases i <;> simp [back, apply_two_eq_zero z.1.2 h1]
  have hcoord : ∀ q : Space, q 0 ∈ Icc (-1) 1 → q 1 ∈ Icc (1 / 2) 1 → q 2 ∈ Icc (-1) 1 →
      back (productChart g q) = q := fun q h0 h1 h2 => by
    ext i
    fin_cases i <;> simp [back, productChart, flatPoint_apply h0 h1, projIcc_of_mem _ h2]
  let D : Set Space :=
    {q | q 0 ∈ Ioo (-1) 1 ∧ q 1 ∈ Ioo (1 / 2) 1 ∧ q 2 ∈ Ioo (-1) 1}
  have hDo : IsOpen D := (isOpen_Ioo.preimage (continuous_coord 0)).inter
    ((isOpen_Ioo.preimage (continuous_coord 1)).inter (isOpen_Ioo.preimage (continuous_coord 2)))
  have hDc : IsPreconnected D :=
    (((convex_Ioo (-1 : ℝ) 1).linear_preimage (PiLp.projₗ 2 (fun _ : Fin 3 => ℝ) 0)).inter
      (((convex_Ioo (1 / 2 : ℝ) 1).linear_preimage (PiLp.projₗ 2 (fun _ : Fin 3 => ℝ) 1)).inter
        ((convex_Ioo (-1 : ℝ) 1).linear_preimage
          (PiLp.projₗ 2 (fun _ : Fin 3 => ℝ) 2)))).isPreconnected
  have hz0 : Continuous fun z : standardSurface g × Icc (-1 : ℝ) 1 => (z.1 : Space) 0 := by fun_prop
  have hz1 : Continuous fun z : standardSurface g × Icc (-1 : ℝ) 1 => (z.1 : Space) 1 := by fun_prop
  have hz2 : Continuous fun z : standardSurface g × Icc (-1 : ℝ) 1 => (z.2 : ℝ) := by fun_prop
  have hΦD : IsOpenEmbedding (D.domRestrict (productChart g)) :=
    isOpenEmbedding_productChart (F := id) continuous_id (by fun_prop)
      (fun q h => hcoord q (Ioo_subset_Icc_self h.1) (Ioo_subset_Icc_self h.2.1)
        (Ioo_subset_Icc_self h.2.2))
      (W := {z | (z.1 : Space) 0 ∈ Ioo (-1) 1 ∧ (z.1 : Space) 1 ∈ Ioo (1 / 2) 1 ∧
        (z.2 : ℝ) ∈ Ioo (-1) 1})
      ((isOpen_Ioo.preimage hz0).inter ((isOpen_Ioo.preimage hz1).inter
        (isOpen_Ioo.preimage hz2)))
      (fun q h => by
        show _ ∧ _ ∧ _
        simp only [productChart, id, flatPoint_apply (Ioo_subset_Icc_self h.1)
          (Ioo_subset_Icc_self h.2.1), projIcc_of_mem _ (Ioo_subset_Icc_self h.2.2)]
        exact ⟨by simpa using h.1, by simpa using h.2.1, h.2.2⟩)
      fun z h => ⟨⟨by simpa [back] using h.1, by simpa [back] using h.2.1,
        by simpa [back] using h.2.2⟩, hsurf z (Ioo_subset_Icc_self h.1) h.2.1.1⟩
  have hΦI : MapsTo (productChart g) D (manifoldInterior 3 X.carrier) := fun q hq =>
    (mem_manifoldInterior_iff_of_embedding hDo hΦD hq).2
      fun {_} => notMem_boundary_of_mem_source (OpenPartialHomeomorph.refl Space) (mem_univ q)
  have htop : IsFacePatch X.topFace (productChart g) := by
    refine ⟨(by unfold productChart; fun_prop : Continuous (productChart g)).continuousOn,
      isOpenEmbedding_productChart (F := id) continuous_id (by fun_prop)
        (fun q h => hcoord q (Ioo_subset_Icc_self h.1) (Ioo_subset_Icc_self h.2.1)
          ⟨by linarith [h.2.2.1], h.2.2.2⟩)
        (W := {z | (z.1 : Space) 0 ∈ Ioo (-1) 1 ∧ (z.1 : Space) 1 ∈ Ioo (1 / 2) 1 ∧
          0 < (z.2 : ℝ)})
        ((isOpen_Ioo.preimage hz0).inter ((isOpen_Ioo.preimage hz1).inter
          (isOpen_lt continuous_const hz2)))
        (fun q h => by
          show _ ∧ _ ∧ _
          simp only [productChart, id, flatPoint_apply (Ioo_subset_Icc_self h.1)
            (Ioo_subset_Icc_self h.2.1),
            projIcc_of_mem _ (show q 2 ∈ Icc (-1 : ℝ) 1 from ⟨by linarith [h.2.2.1], h.2.2.2⟩)]
          exact ⟨by simpa using h.1, by simpa using h.2.1, h.2.2.1⟩)
        fun z h => ⟨⟨by simpa [back] using h.1, by simpa [back] using h.2.1,
          by simpa [back] using And.intro h.2.2 z.2.2.2⟩,
          hsurf z (Ioo_subset_Icc_self h.1) h.2.1.1⟩, fun q hq h2 => ?_⟩
    refine Eq.trans ?_ (productParam_top _).symm
    exact Prod.ext rfl (Subtype.ext (by simp [productChart, h2]))
  obtain ⟨ψ₀, hψ₀, hc₀⟩ := X.exists_topPatch
  have hsub : patchInterior ⊆ D := fun q h =>
    ⟨h.1, h.2.1, ⟨by linarith [h.2.2.1], h.2.2.2⟩⟩
  have hq₀ := patchInterior_nonempty
  have hD : ∀ q ∈ D, Carries spaceClass (localClass X.orientation) (productChart g) q :=
    fun q hq => LocalDegree.carries_of_carries (isFamilyOn_spaceClass.mono hDo (subset_univ _)) hν
      hDc hΦD hΦI (hsub hq₀) (htop.carries hψ₀ hX hν hc₀ hq₀) hq
  -- the side is the same chart, turned
  let R : Space → Space := fun q => !₂[q 0, (1 + q 2) / 2, 3 - 4 * q 1]
  have hR : ∀ q ∈ patchBox, R q 0 ∈ Icc (-1) 1 ∧ R q 1 ∈ Icc (1 / 2) 1 ∧ R q 2 ∈ Icc (-1) 1 :=
    fun q hq => ⟨by simpa [R] using Ioo_subset_Icc_self hq.1,
      ⟨by simp [R]; linarith [hq.2.2.1], by simp [R]; linarith [hq.2.2.2]⟩,
      by simpa [R] using Ioo_subset_Icc_self (sideHeight_mem hq)⟩
  have hside : IsFacePatch X.sideFace (productChart g ∘ R) := by
    refine ⟨(by unfold productChart R; fun_prop : Continuous (productChart g ∘ R)).continuousOn,
      isOpenEmbedding_productChart (by fun_prop)
        (back := fun z => !₂[(z.1 : Space) 0, (3 - (z.2 : ℝ)) / 4, 2 * (z.1 : Space) 1 - 1])
        (by fun_prop)
        (fun q hq => ?_)
        (W := {z | (z.1 : Space) 0 ∈ Ioo (-1) 1 ∧ 1 / 2 < (z.1 : Space) 1 ∧
          (z.2 : ℝ) ∈ Ioo (-1) 1})
        ((isOpen_Ioo.preimage hz0).inter ((isOpen_lt continuous_const hz1).inter
          (isOpen_Ioo.preimage hz2)))
        (fun q hq => ?_) (fun z h => ?_), fun q hq h2 => ?_⟩
    · obtain ⟨h0, h1, h2⟩ := hR q hq
      simp only [productChart, flatPoint_apply h0 h1, projIcc_of_mem _ h2]
      ext i
      fin_cases i <;> simp [R]
      ring
    · obtain ⟨h0, h1, h2⟩ := hR q hq
      show _ ∧ _ ∧ _
      simp only [productChart, flatPoint_apply h0 h1, projIcc_of_mem _ h2]
      exact ⟨by simpa [R] using hq.1, by simp [R]; linarith [hq.2.2.1],
        by simpa [R] using sideHeight_mem hq⟩
    · refine ⟨⟨by simpa using h.1, ⟨by simp; linarith [h.2.2.2], by simp; linarith [h.2.2.1]⟩,
        ⟨by simp; linarith [h.2.1], by simp; linarith [(abs_le.1 z.1.2.2.1).2]⟩⟩, ?_⟩
      refine (congrArg (productChart g) ?_).trans (hsurf z (Ioo_subset_Icc_self h.1) h.2.1)
      ext i
      fin_cases i <;> simp [R, back]
      ring
    · obtain ⟨h0, h1, h3⟩ := hR q hq
      have hs := sidePoint_apply (Ioo_subset_Icc_self hq.1)
        (Ioo_subset_Icc_self (sideHeight_mem hq))
      have hh := (productHeight_side (sidePoint (q 0, 3 - 4 * q 1)).2).trans
        (congrArg (fun p : Space => p 2) hs)
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · show (flatPoint g _ : Space) = (sidePoint (q 0, 3 - 4 * q 1) : Space) -
          productHeight (sidePoint (q 0, 3 - 4 * q 1) : Space) • vertical
        rw [hh, flatPoint_apply h0 h1]
        show _ = (sidePoint _ : Space) - _
        rw [hs]
        ext i
        fin_cases i <;> simp [R, vertical, h2]
      · show (projIcc (-1 : ℝ) 1 (by norm_num) (R q 2) : ℝ) =
          productHeight (sidePoint (q 0, 3 - 4 * q 1) : Space)
        rw [hh, projIcc_of_mem _ h3]
        simp [R]
  refine ⟨_, hside, fun q hq => ?_⟩
  refine Carries.comp ?_ (hD (R q) ?_)
  · refine (carries_spaceClass_affine !![1, 0, 0; 0, 0, 1 / 2; 0, -4, 0]
      (by simp [Matrix.det_fin_three]) !₂[0, 1 / 2, 3] q).congr
      (Filter.Eventually.of_forall fun p => ?_)
    ext i
    fin_cases i <;> simp [R, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  · exact ⟨by simpa [R] using hq.1, ⟨by simp [R]; linarith [hq.2.2.1],
      by simp [R]; linarith [hq.2.2.2]⟩, by
      simpa [R] using sideHeight_mem (patchInterior_subset hq)⟩

end Cobordism

end FiniteTypeFoundations

end
