/-
An isotopy between admissible diagrams through four witnessed moves of one family each.
-/
import Canon.Lemmas.FloerAnalysis.ISO.CircleWitness
import Canon.Lemmas.FloerAnalysis.MOV.GeneralPosition
import Canon.Lemmas.FloerAnalysis.MOV.IsotopyTrans

/-!
# Witnessed segments

Families of circles that can serve as the lower or upper circles of a diagram with given
basepoints stay such families along isotopies that avoid the basepoints.  A witnessed move keeps
one family fixed and moves the other one off a finite witness.  Any isotopy between two
admissible diagrams can be replaced by four witnessed moves: fingers of the lower family, a move
of the upper one, a move of the lower one, and the fingers of the upper family undone.

## Main results

* `FloerAnalysis.Isotopy.IsDiagramFamily`, `withCircles`: the diagrams on one surface.
* `FloerAnalysis.Isotopy.IsWitnessedMove`.
* `FloerAnalysis.Isotopy.exists_witnessed_segments`: the four moves.
-/

open Set Filter Topology Manifold3 HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Isotopy

section Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {n : ℕ} {A B : Set S}
  {c c' : Fin n → Circle → S}

/-- An isotopy avoiding a set avoids every smaller set. -/
theorem isSmoothCircleIsotopy_mono (h : IsSmoothCircleIsotopy A c c') (hBA : B ⊆ A) :
    IsSmoothCircleIsotopy B c c' := by
  obtain ⟨F, hF, h0, h1, ht⟩ := h
  exact ⟨F, hF, h0, h1, fun t hI =>
    ⟨fun i => ⟨((ht t hI).1 i).1, ((ht t hI).1 i).2.mono_right hBA⟩, (ht t hI).2⟩⟩

/-- The set of the points that an isotopy avoids is open. -/
theorem exists_isOpen_isotopy [T2Space S] (h : IsSmoothCircleIsotopy A c c') :
    ∃ U, IsOpen U ∧ A ⊆ U ∧ IsSmoothCircleIsotopy U c c' := by
  obtain ⟨F, hF, h0, h1, ht⟩ := h
  have hcl : IsClosed (⋃ i, F i '' (Icc (0 : ℝ) 1 ×ˢ univ)) := isClosed_iUnion_of_finite fun i =>
    ((isCompact_Icc.prod isCompact_univ).image (hF i).continuous).isClosed
  refine ⟨_, hcl.isOpen_compl, fun x hx hxT => ?_, F, hF, h0, h1,
    fun t hI => ⟨fun i => ⟨((ht t hI).1 i).1, ?_⟩, (ht t hI).2⟩⟩
  · obtain ⟨i, ⟨t, u⟩, ⟨hI, -⟩, rfl⟩ := mem_iUnion.1 hxT
    exact disjoint_left.1 ((ht t hI).1 i).2 (mem_range_self u) hx
  · refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ hU
    exact hU (mem_iUnion.2 ⟨i, (t, u), ⟨hI, mem_univ u⟩, rfl⟩)

/-- Two families whose crossings are transverse cross in either order. -/
theorem crosses_swap {m : ℕ} {a : Fin m → Circle → S} {b : Fin m → Circle → S}
    (h : CurveFamily.Crosses a b) : CurveFamily.Crosses b a := fun i j s t hst hz =>
  h j i t s hst.symm (by
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at hz ⊢
    linarith)

end Surface

variable {D : PointedDiagram} {z Q A : Set D.Surface} {a c c' : Fin D.d → Circle → D.Surface}

/-- The circles `c` can be the lower or the upper circles of a diagram with the basepoints of
`D`. -/
structure IsDiagramFamily (D : PointedDiagram) (c : Fin D.d → Circle → D.Surface) : Prop where
  isSmoothEmbedding : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i)
  disjoint : Pairwise fun i j => Disjoint (range (c i)) (range (c j))
  w_notMem : ∀ k, D.w k ∉ circleSet c
  component : ∀ p ∉ circleSet c, ∃! k, D.w k ∈ connectedComponentIn (circleSet c)ᶜ p

/-- The lower circles of a diagram. -/
theorem isDiagramFamily_lower (D : PointedDiagram) : IsDiagramFamily D D.lower :=
  ⟨D.lower_isSmoothEmbedding, D.lower_disjoint, fun k h => D.w_notMem k (Or.inl h),
    D.lower_component⟩

/-- The upper circles of a diagram. -/
theorem isDiagramFamily_upper (D : PointedDiagram) : IsDiagramFamily D D.upper :=
  ⟨D.upper_isSmoothEmbedding, D.upper_disjoint, fun k h => D.w_notMem k (Or.inr h),
    D.upper_component⟩

/-- The diagram on the surface of `D` of two crossing families. -/
abbrev withCircles (ha : IsDiagramFamily D a) (hc : IsDiagramFamily D c)
    (hx : CurveFamily.Crosses a c) : PointedDiagram :=
  { D with
    lower := a
    upper := c
    lower_isSmoothEmbedding := ha.isSmoothEmbedding
    upper_isSmoothEmbedding := hc.isSmoothEmbedding
    lower_disjoint := ha.disjoint
    upper_disjoint := hc.disjoint
    transverse := hx
    w_notMem := fun k h => h.elim (ha.w_notMem k) (hc.w_notMem k)
    lower_component := ha.component
    upper_component := hc.component }

/-- A witness proves that the diagram of two families is admissible. -/
theorem isAdmissible_withCircles (ha : IsDiagramFamily D a) (hc : IsDiagramFamily D c)
    (hx : CurveFamily.Crosses a c) (h : IsCircleWitness (range D.w) Q a c) :
    (withCircles ha hc hx).IsAdmissible :=
  IsCircleWitness.isAdmissible (D := withCircles ha hc hx) h

/-- **Diagram families follow isotopies** that avoid the basepoints. -/
theorem IsDiagramFamily.move (h : IsDiagramFamily D c) (hA : IsClosed A) (hwA : range D.w ⊆ A)
    (hiso : IsSmoothCircleIsotopy A c c')
    (hemb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c' i))
    (hdis : Pairwise fun i j => Disjoint (range (c' i)) (range (c' j))) : IsDiagramFamily D c' := by
  obtain ⟨e, -, -, hfix, hrange⟩ := exists_homeomorphs_of_isotopy hA hiso
  set f := e 1
  have hw : ∀ k, f (D.w k) = D.w k := fun k => hfix _ (hwA (mem_range_self k)) 1
  have hu : circleSet c' = f ⁻¹' circleSet c := by
    rw [circleSet, ← sUnion_range, show (fun i => range (c' i)) = range ∘ c' from rfl, ← hrange,
      sUnion_range]
    exact preimage_iUnion.symm
  refine ⟨hemb, hdis, fun k hk => h.w_notMem k ?_, fun p hp => ?_⟩
  · rwa [hu, mem_preimage, hw] at hk
  · rw [hu, mem_preimage] at hp
    have himg : connectedComponentIn (circleSet c')ᶜ p =
        f ⁻¹' connectedComponentIn (circleSet c)ᶜ (f p) := by
      rw [hu, ← f.image_symm, f.symm.image_connectedComponentIn (by simpa using hp),
        f.symm_apply_apply, f.image_symm, preimage_compl]
    simp only [himg, mem_preimage, hw]
    exact h.component _ hp

/-- A diagram family has a base point in the component of every point of its complement. -/
theorem IsDiagramFamily.exists_mem (h : IsDiagramFamily D c) :
    ∀ x ∉ circleSet c, ∃ y ∈ range D.w, y ∈ connectedComponentIn (circleSet c)ᶜ x := fun x hx =>
  let ⟨k, hk⟩ := (h.component x hx).exists
  ⟨D.w k, mem_range_self k, hk⟩

/-- A *witnessed move* of the circles `c` to `c'` with the other family `a` fixed: some finite
witness of `a` and `c` stays untouched, as do the basepoints and `z`. -/
def IsWitnessedMove (D : PointedDiagram) (z : Set D.Surface)
    (a c c' : Fin D.d → Circle → D.Surface) : Prop :=
  ∃ Q : Set D.Surface, Q.Finite ∧ IsCircleWitness (range D.w) Q a c ∧
    IsSmoothCircleIsotopy (range D.w ∪ z ∪ Q) c c'

/-- At the end of a witnessed move the witness is still one. -/
theorem IsWitnessedMove.exists_witness (hz : z.Finite) (h : IsWitnessedMove D z a c c') :
    ∃ Q : Set D.Surface, Q.Finite ∧ IsCircleWitness (range D.w) Q a c' :=
  let ⟨Q, hQ, hw, hiso⟩ := h
  ⟨Q, hQ, hw.move (((finite_range D.w).union hz).union hQ).isClosed
    (union_subset (subset_union_left.trans subset_union_left) subset_union_right) hiso⟩

/-- A witnessed move can be undone. -/
theorem IsWitnessedMove.symm (hz : z.Finite) (h : IsWitnessedMove D z a c c') :
    IsWitnessedMove D z a c' c :=
  let ⟨Q, hQ, hw, hiso⟩ := h
  ⟨Q, hQ, hw.move (((finite_range D.w).union hz).union hQ).isClosed
    (union_subset (subset_union_left.trans subset_union_left) subset_union_right) hiso,
    MOV.isSmoothCircleIsotopy_symm hiso⟩

/-- Fingers followed by a small translation to general position against two families. -/
theorem exists_fingers_transverse (hc : IsDiagramFamily D c) {P U : Set D.Surface}
    (hP : P.Finite) (hwP : range D.w ⊆ P) (hcP : Disjoint P (circleSet c)) (hU : IsOpen U)
    (hwU : range D.w ⊆ U) {x y : Fin D.d → Circle → D.Surface} (hx : IsDiagramFamily D x)
    (hy : IsDiagramFamily D y) (hxU : Disjoint U (circleSet x)) (hyU : Disjoint U (circleSet y)) :
    ∃ (c' : Fin D.d → Circle → D.Surface) (T : Set D.Surface), T.Finite ∧ T ⊆ U ∧
      IsDiagramFamily D c' ∧ IsSmoothCircleIsotopy P c c' ∧ CurveFamily.Crosses c' x ∧
      CurveFamily.Crosses c' y ∧ IsCircleWitness (range D.w) T c' x ∧
      IsCircleWitness (range D.w) T c' y := by
  obtain ⟨c₁, T, hT, hTU, -, hTc, hiso₁, hemb₁, hdis₁, hwit⟩ := exists_fingers_isCircleWitness
    hwP hP hc.isSmoothEmbedding hc.disjoint hcP hc.exists_mem hU hwU
  have hK : IsClosed (P ∪ T) := (hP.union hT).isClosed
  have hc₁K : ∀ i, Disjoint (range (c₁ i)) (P ∪ T) := fun i => by
    refine Disjoint.mono_left (subset_iUnion (fun i => range (c₁ i)) i) (Disjoint.symm ?_)
    exact disjoint_union_left.2 ⟨disjoint_of_isotopy hiso₁, hTc⟩
  obtain ⟨c', -, hemb, hdis, -, hiso₂, hcr, -, -, -, -⟩ := MOV.exists_transverse_translate
    hemb₁ hdis₁ hK hc₁K (b := Sum.elim x y) fun j => by
      rcases j with j | j
      · exact (hx.isSmoothEmbedding j).contMDiff
      · exact (hy.isSmoothEmbedding j).contMDiff
  have hiso : IsSmoothCircleIsotopy P c c' :=
    MOV.isSmoothCircleIsotopy_trans hiso₁ (isSmoothCircleIsotopy_mono hiso₂ subset_union_left)
  have hmove : ∀ {v : Fin D.d → Circle → D.Surface}, IsCircleWitness (range D.w) T c₁ v →
      IsCircleWitness (range D.w) T c' v := fun {v} h =>
    (h.symm.move hK (union_subset_union_left T hwP) hiso₂).symm
  exact ⟨c', T, hT, hTU, hc.move hP.isClosed hwP hiso hemb hdis, hiso,
    fun i j => hcr i (.inl j), fun i j => hcr i (.inr j),
    hmove (hwit x hx.isSmoothEmbedding hx.disjoint hxU hx.exists_mem),
    hmove (hwit y hy.isSmoothEmbedding hy.disjoint hyU hy.exists_mem)⟩

/-- **Witnessed segments.**  Two admissible diagrams on one surface with isotopic circles are
joined by four witnessed moves, each of one family, through diagrams. -/
theorem exists_witnessed_segments (hD : D.IsAdmissible) (hz : z.Finite)
    (hzD : Disjoint z (circleSet D.lower ∪ circleSet D.upper))
    {a₁ c₁ : Fin D.d → Circle → D.Surface} (ha₁ : IsDiagramFamily D a₁)
    (hc₁ : IsDiagramFamily D c₁) (hx₁ : CurveFamily.Crosses a₁ c₁)
    (hD₁ : (withCircles ha₁ hc₁ hx₁).IsAdmissible)
    (Ha : IsSmoothCircleIsotopy (range D.w ∪ z) D.lower a₁)
    (Hc : IsSmoothCircleIsotopy (range D.w ∪ z) D.upper c₁) :
    ∃ a' c' : Fin D.d → Circle → D.Surface, IsDiagramFamily D a' ∧ IsDiagramFamily D c' ∧
      CurveFamily.Crosses a' D.upper ∧ CurveFamily.Crosses a' c' ∧ CurveFamily.Crosses a₁ c' ∧
      IsWitnessedMove D z D.upper D.lower a' ∧ IsWitnessedMove D z a' D.upper c' ∧
      IsWitnessedMove D z c' a' a₁ ∧ IsWitnessedMove D z a₁ c' c₁ := by
  set P := range D.w ∪ z with hP
  have hPf : P.Finite := (finite_range D.w).union hz
  have hwP : range D.w ⊆ P := subset_union_left
  obtain ⟨Q₀, hQ₀, hw₀⟩ := exists_isCircleWitness hD
  obtain ⟨Q₁, hQ₁, hw₁⟩ : ∃ Q : Set D.Surface, Q.Finite ∧
      IsCircleWitness (range D.w) Q a₁ c₁ :=
    exists_isCircleWitness (D := withCircles ha₁ hc₁ hx₁) hD₁
  obtain ⟨Uc, hUc, hPUc, Hc'⟩ := exists_isOpen_isotopy Hc
  obtain ⟨Ua, hUa, hPUa, Ha'⟩ := exists_isOpen_isotopy Ha
  -- fingers of the lower family
  have hPD : Disjoint P (circleSet D.lower) :=
    disjoint_union_left.2 ⟨disjoint_left.2 fun _ ⟨k, hk⟩ h => D.w_notMem k (Or.inl (hk ▸ h)),
      hzD.mono_right subset_union_left⟩
  have hQD : Disjoint Q₀ (circleSet D.lower) :=
    (disjoint_union_left.1 hw₀.1).2.mono_right subset_union_left
  have hU₀ : Disjoint Uc (circleSet D.upper) :=
    disjoint_of_isotopy (MOV.isSmoothCircleIsotopy_symm Hc')
  obtain ⟨a', Ta, hTa, hTaU, ha', hisoA, hxA, -, hwA, -⟩ :=
    exists_fingers_transverse (isDiagramFamily_lower D) (hPf.union hQ₀)
      (hwP.trans subset_union_left) (disjoint_union_left.2 ⟨hPD, hQD⟩) hUc (hwP.trans hPUc)
      (isDiagramFamily_upper D) (isDiagramFamily_upper D) hU₀ hU₀
  -- fingers of the upper family
  obtain ⟨UA, hUA, hPUA, hisoA'⟩ := exists_isOpen_isotopy hisoA
  have hPc₁ : Disjoint (P ∪ Ta ∪ Q₁) (circleSet c₁) := by
    refine disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨disjoint_of_isotopy Hc,
      (disjoint_of_isotopy Hc').mono_left hTaU⟩, ?_⟩
    exact (disjoint_union_left.1 hw₁.1).2.mono_right subset_union_right
  obtain ⟨c', Tc, hTc, hTcU, hc', hisoC, hxC, hxC', hwC, -⟩ :=
    exists_fingers_transverse hc₁ ((hPf.union hTa).union hQ₁)
      (hwP.trans (subset_union_left.trans subset_union_left)) hPc₁ (hUA.inter hUa)
      (subset_inter ((hwP.trans subset_union_left).trans hPUA) (hwP.trans hPUa)) ha' ha₁
      ((disjoint_of_isotopy hisoA').mono_left inter_subset_left)
      ((disjoint_of_isotopy Ha').mono_left inter_subset_right)
  refine ⟨a', c', ha', hc', hxA, crosses_swap hxC, crosses_swap hxC',
    ⟨Q₀, hQ₀, hw₀.symm, hisoA⟩, ⟨Ta, hTa, hwA, ?_⟩, ⟨Tc, hTc, hwC, ?_⟩, ⟨Q₁, hQ₁, ?_, ?_⟩⟩
  · exact MOV.isSmoothCircleIsotopy_trans
      (isSmoothCircleIsotopy_mono Hc' (union_subset hPUc hTaU))
      (isSmoothCircleIsotopy_mono hisoC subset_union_left)
  · exact MOV.isSmoothCircleIsotopy_trans
      (MOV.isSmoothCircleIsotopy_symm (isSmoothCircleIsotopy_mono hisoA'
        (union_subset (subset_union_left.trans hPUA) (hTcU.trans inter_subset_left))))
      (isSmoothCircleIsotopy_mono Ha' (union_subset hPUa (hTcU.trans inter_subset_right)))
  · exact hw₁.move (((hPf.union hTa).union hQ₁).isClosed)
      (union_subset ((hwP.trans subset_union_left).trans subset_union_left) subset_union_right)
      hisoC
  · exact MOV.isSmoothCircleIsotopy_symm
      (isSmoothCircleIsotopy_mono hisoC (union_subset_union_left Q₁ subset_union_left))

end FloerAnalysis.Isotopy
