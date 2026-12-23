/-
Triangulations of disjoint unions of labelled bordisms.
-/
import Canon.DefectTQFT.Bord.Monoidal
import Canon.Lemmas.DefectTQFT.SmoothBord.Gluing

/-!
# Triangulations of disjoint unions

The disjoint union of two objects that triangulate labelled stratified manifolds triangulates their
disjoint union, and so for bordisms.

## Main results

* `DefectTQFT.DefectObj.isLabelledTriangulation_tensor`: objects.
* `DefectTQFT.Prebordism.IsTriangulation.tensor`: bordisms.
-/

open Filter Topology

universe u v

namespace DefectTQFT

open OrientedStratified

namespace StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type v} {P Q : StratifiedComplex L c}

/-- The realisation of a union of disjoint complexes is the disjoint union of theirs. -/
theorem exists_homeomorph_sum (hd : Disjoint P.vertices Q.vertices) {X X' : Type*}
    [TopologicalSpace X] [TopologicalSpace X'] (f : P.Space ≃ₜ X) (g : Q.Space ≃ₜ X') :
    ∃ h : (P.union Q).Space ≃ₜ X ⊕ X', (∀ x, (h.symm (Sum.inl x)).1 = (f.symm x).1) ∧
      ∀ x, (h.symm (Sum.inr x)).1 = (g.symm x).1 := by
  have s₁ := Sub.union_left P Q
  have s₂ := Sub.union_right_of_disjoint hd
  have := f.compactSpace
  have := g.compactSpace
  let φ : X ⊕ X' → (P.union Q).Space :=
    Sum.elim (s₁.point ∘ f.symm) (s₂.point ∘ g.symm)
  have hφ : Continuous φ := (s₁.continuous_point.comp f.symm.continuous).sumElim
    (s₂.continuous_point.comp g.symm.continuous)
  have hinj : Function.Injective φ := by
    refine (s₁.injective_point.comp f.symm.injective).sumElim
      (s₂.injective_point.comp g.symm.injective) fun x y h => ?_
    have hs : P.support (f.symm x).1 = Q.support (g.symm y).1 := by
      rw [← s₁.support_point, ← s₂.support_point]
      exact congrArg (fun z : (P.union Q).Space => (P.union Q).support z.1) h
    exact not_mem_faces_of_disjoint hd (f.symm x).2.2.2.1 (hs ▸ (g.symm y).2.2.2.1)
  have hsurj : Function.Surjective φ := fun x => by
    rcases exists_point_of_cover s₁ s₂ (faces_union _ _).subset x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨Sum.inl (f y), by simp [φ]⟩
    · exact ⟨Sum.inr (g y), by simp [φ]⟩
  exact ⟨(hφ.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ ⟨hinj, hsurj⟩)).symm,
    fun x => rfl, fun x => rfl⟩

end StratifiedComplex

open StratifiedComplex

variable {n m : ℕ} {D : DefectData.{v} n} {M N M' N' : DefectObj D}
  {X Y X' Y' : LabelledClosed.{u} (Σ i, D.Label i) m}

theorem DefectObj.two_mul_mem_vertexFinset_tensor {v : ℕ} (hv : v ∈ M.complex.vertexFinset) :
    2 * v ∈ (M.tensor M').complex.vertexFinset := by
  refine mem_vertexFinset.2 (vertices_union.ge (Or.inl ?_))
  rw [vertices_map (injOn_two_mul _)]
  exact ⟨v, mem_vertexFinset.1 hv, rfl⟩

theorem DefectObj.two_mul_add_one_mem_vertexFinset_tensor {v : ℕ}
    (hv : v ∈ M'.complex.vertexFinset) : 2 * v + 1 ∈ (M.tensor M').complex.vertexFinset := by
  refine mem_vertexFinset.2 (vertices_union.ge (Or.inr ?_))
  rw [vertices_map (injOn_two_mul_add_one _)]
  exact ⟨v, mem_vertexFinset.1 hv, rfl⟩

/-- The realisation of a disjoint union. -/
theorem DefectObj.exists_tensorSpace (M M' : DefectObj D) :
    ∃ h : (M.tensor M').complex.Space ≃ₜ M.complex.Space ⊕ M'.complex.Space,
      (∀ x, (h.symm (Sum.inl x)).1 = markPoint (2 * ·) M.complex.vertexFinset x.1) ∧
        ∀ x, (h.symm (Sum.inr x)).1 = markPoint (2 * · + 1) M'.complex.vertexFinset x.1 := by
  obtain ⟨e, he⟩ := exists_iso_map M.complex (injOn_two_mul _)
  obtain ⟨e', he'⟩ := exists_iso_map M'.complex (injOn_two_mul_add_one _)
  obtain ⟨h, hl, hr⟩ := exists_homeomorph_sum (disjoint_map_two M.complex M'.complex)
    e.toHomeomorph.symm e'.toHomeomorph.symm
  exact ⟨h, fun x => (hl x).trans (he x), fun x => (hr x).trans (he' x)⟩

/-- The coordinates in a disjoint union of bordisms of a point of the first summand of an end. -/
theorem DefectObj.markPoint_tensor_left (p q : ℕ → ℕ) (w : ℕ → ℝ) :
    markPoint (fun v => if v % 2 = 0 then 2 * p (v / 2) else 2 * q (v / 2) + 1)
        (M.tensor M').complex.vertexFinset (markPoint (2 * ·) M.complex.vertexFinset w) =
      markPoint (fun v => 2 * p v) M.complex.vertexFinset w := by
  rw [markPoint_markPoint fun v hv _ => two_mul_mem_vertexFinset_tensor hv]
  refine markPoint_congr (fun v _ => ?_) w
  simp

/-- The coordinates in a disjoint union of bordisms of a point of the second summand of an end. -/
theorem DefectObj.markPoint_tensor_right (p q : ℕ → ℕ) (w : ℕ → ℝ) :
    markPoint (fun v => if v % 2 = 0 then 2 * p (v / 2) else 2 * q (v / 2) + 1)
        (M.tensor M').complex.vertexFinset (markPoint (2 * · + 1) M'.complex.vertexFinset w) =
      markPoint (fun v => 2 * q v + 1) M'.complex.vertexFinset w := by
  rw [markPoint_markPoint fun v hv _ => two_mul_add_one_mem_vertexFinset_tensor hv]
  refine markPoint_congr (fun v _ => ?_) w
  simp [show (2 * v + 1) / 2 = v by omega]

/-- The disjoint union of two objects that triangulate labelled manifolds triangulates their
disjoint union. -/
theorem DefectObj.isLabelledTriangulation_tensor
    {t : (M.tensor M').complex.Space ≃ₜ M.complex.Space ⊕ M'.complex.Space}
    (hl : ∀ x, (t.symm (Sum.inl x)).1 = markPoint (2 * ·) M.complex.vertexFinset x.1)
    (hr : ∀ x, (t.symm (Sum.inr x)).1 = markPoint (2 * · + 1) M'.complex.vertexFinset x.1)
    (hX : ∀ x, ∃ j, j + 1 = ((X.label x).1 : ℕ) ∧ x ∈ X.strat.stratum j)
    (hX' : ∀ x, ∃ j, j + 1 = ((X'.label x).1 : ℕ) ∧ x ∈ X'.strat.stratum j)
    {a : M.complex.Space ≃ₜ X.carrier} {a' : M'.complex.Space ≃ₜ X'.carrier}
    (ha : IsLabelledTriangulation M.complex X.strat X.label a)
    (ha' : IsLabelledTriangulation M'.complex X'.strat X'.label a') :
    IsLabelledTriangulation (M.tensor M').complex (X.sum X').strat (X.sum X').label
      (t.trans (a.sumCongr a')) := by
  have hd := disjoint_map_two M.complex M'.complex
  obtain ⟨e, he⟩ := exists_iso_map M.complex (injOn_two_mul _)
  obtain ⟨e', he'⟩ := exists_iso_map M'.complex (injOn_two_mul_add_one _)
  exact isLabelledTriangulation_of_cover (Sub.union_left _ _) (Sub.union_right_of_disjoint hd)
    (faces_union _ _).subset (ha.trans_iso hX e.symm) (ha'.trans_iso hX' e'.symm)
    (fun x => (hl (a.symm x)).trans (he _).symm) (fun x => (hr (a'.symm x)).trans (he' _).symm)
    (fun _ => rfl) (fun _ => rfl) (fun x _ => (Stratification.isOrientedIsoAt_inl _).2)
    fun x _ => (Stratification.isOrientedIsoAt_inr _).2

/-- The disjoint union of two bordisms that triangulate labelled stratified bordisms triangulates
their disjoint union. -/
theorem Prebordism.IsTriangulation.tensor {W : Prebordism M N} {V : Prebordism M' N'}
    (hW : W.HasEnds) (hV : V.HasEnds) {B : LabelledBord X Y}
    (hB : ∀ x, x ∈ B.strat.stratum (B.label x).1) {B' : LabelledBord X' Y'}
    (hB' : ∀ x, x ∈ B'.strat.stratum (B'.label x).1)
    {s : (M.tensor M').complex.Space ≃ₜ M.complex.Space ⊕ M'.complex.Space}
    (sl : ∀ x, (s.symm (Sum.inl x)).1 = markPoint (2 * ·) M.complex.vertexFinset x.1)
    (sr : ∀ x, (s.symm (Sum.inr x)).1 = markPoint (2 * · + 1) M'.complex.vertexFinset x.1)
    {t : (N.tensor N').complex.Space ≃ₜ N.complex.Space ⊕ N'.complex.Space}
    (tl : ∀ x, (t.symm (Sum.inl x)).1 = markPoint (2 * ·) N.complex.vertexFinset x.1)
    (tr : ∀ x, (t.symm (Sum.inr x)).1 = markPoint (2 * · + 1) N'.complex.vertexFinset x.1)
    {a : M.complex.Space ≃ₜ X.carrier} {b : N.complex.Space ≃ₜ Y.carrier}
    {a' : M'.complex.Space ≃ₜ X'.carrier} {b' : N'.complex.Space ≃ₜ Y'.carrier}
    {f : W.complex.Space ≃ₜ B.carrier} {g : V.complex.Space ≃ₜ B'.carrier}
    (hf : W.IsTriangulation B a b f) (hg : V.IsTriangulation B' a' b' g) :
    ∃ h, (W.tensor V).IsTriangulation (B.sum B') (s.trans (a.sumCongr a'))
      (t.trans (b.sumCongr b')) h := by
  obtain ⟨f', hf', fin, fout⟩ := hf.exists_map hW hB (injOn_two_mul _)
  obtain ⟨g', hg', gin, gout⟩ := hg.exists_map hV hB' (injOn_two_mul_add_one _)
  have hd := disjoint_map_two W.complex V.complex
  obtain ⟨h, hl, hr⟩ : ∃ h : (W.tensor V).complex.Space ≃ₜ (B.sum B').carrier,
      (∀ x, (h.symm (Sum.inl x)).1 = (f'.symm x).1) ∧
        ∀ x, (h.symm (Sum.inr x)).1 = (g'.symm x).1 := exists_homeomorph_sum hd f' g'
  refine ⟨h, isLabelledTriangulation_of_cover (Sub.union_left _ _) (Sub.union_right_of_disjoint hd)
    (faces_union _ _).subset hf' hg' hl hr (fun _ => rfl) (fun _ => rfl)
    (fun x _ => (Stratification.isOrientedIsoAt_inl _).2)
    fun x _ => (Stratification.isOrientedIsoAt_inr _).2, fun x => ?_, fun x => ?_⟩
  · obtain ⟨y | y, rfl⟩ := s.symm.surjective x
    · rw [sl]
      exact (congrArg (fun z => (h.symm ((B.sum B').inCollar.toFun (z, halfLineZero))).1)
        (congrArg (a.sumCongr a') (s.apply_symm_apply (Sum.inl y)))).trans
        ((hl _).trans ((fin y).trans (DefectObj.markPoint_tensor_left _ _ _).symm))
    · rw [sr]
      exact (congrArg (fun z => (h.symm ((B.sum B').inCollar.toFun (z, halfLineZero))).1)
        (congrArg (a.sumCongr a') (s.apply_symm_apply (Sum.inr y)))).trans
        ((hr _).trans ((gin y).trans (DefectObj.markPoint_tensor_right _ _ _).symm))
  · obtain ⟨y | y, rfl⟩ := t.symm.surjective x
    · rw [tl]
      exact (congrArg (fun z => (h.symm ((B.sum B').outCollar.toFun (z, halfLineZero))).1)
        (congrArg (b.sumCongr b') (t.apply_symm_apply (Sum.inl y)))).trans
        ((hl _).trans ((fout y).trans (DefectObj.markPoint_tensor_left _ _ _).symm))
    · rw [tr]
      exact (congrArg (fun z => (h.symm ((B.sum B').outCollar.toFun (z, halfLineZero))).1)
        (congrArg (b.sumCongr b') (t.apply_symm_apply (Sum.inr y)))).trans
        ((hr _).trans ((gout y).trans (DefectObj.markPoint_tensor_right _ _ _).symm))

end DefectTQFT
