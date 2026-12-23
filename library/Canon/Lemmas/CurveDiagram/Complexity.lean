/-
The complexity of a curve diagram is invariant under ambient isotopy.
-/
import Canon.Skein.Bracelet.Basic
import Canon.Lemmas.ComplementaryLemmas.CurveDiagram.OneComponent
import Canon.Lemmas.CurveDiagram.Reparam

/-!
# The complexity of a diagram and ambient isotopy

The complexity `(c(D), r(D))` of a curve diagram `D` on a marked surface counts its crossings
and its reducible components. This file shows that it depends on the ambient isotopy class of
the diagram only, and computes the complexity of a linear combination of classes in the first
cases.

* `CurveDiagram.isReducibleComponent_of_support_eq` : the component of a diagram which is a small
  loop or a monogon in a disc with at most one marked point is reducible.
* `CurveDiagram.IsPictureIn.of_isReparam` : a homeomorphism of the surface which fixes the
  marked points carries the pictures of a diagram to pictures of its image.
* `CurveDiagram.AmbientIsotopic.complexity_eq`, `CurveDiagram.complexity_eq_of_ambientClass_eq`,
  `CurveDiagram.complexity_out_ambientClass` : ambient isotopic diagrams have the same
  complexity.
* `CurveDiagram.complexityList_zero`, `CurveDiagram.complexityList_single`,
  `CurveDiagram.complexityList_single_add_single` : the complexity of `0`, of a multiple of a
  diagram and of a combination of two diagrams.
* `CurveDiagram.complexity_empty` : the empty diagram has complexity `(0, 0)`.
* `CurveDiagram.support_nonempty_of_isPictureIn` : a diagram which shows a non-empty picture in
  some disc is not empty.
-/

open Set Topology

namespace CurveDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] {P : Finset S} {D D' : CurveDiagram I S P}

/-! ### Reducible components -/

/-- The component of a diagram with one component and without crossings is reducible if the diagram
covers, in an embedded disc with at most one marked point, the circle of radius `1 / 2` about a
point `c₀`: for `c₀ = 0` a small loop in the middle of the disc, for `c₀ = 1 / 2` a monogon at the
point `1` of its rim. -/
theorem isReducibleComponent_of_support_eq (hD : D.Connected) (hcross : D.cross = ∅)
    {e : Metric.closedBall (0 : ℂ) 1 → S} (he : IsEmbedding e) (hP : (↑P ∩ range e).Subsingleton)
    {c₀ : ℂ} (hc₀ : ‖c₀‖ ≤ 2⁻¹) (h : D.support = e '' {z | ‖(z : ℂ) - c₀‖ = 2⁻¹})
    (c : Fin D.nA ⊕ Fin D.nL) : D.IsReducibleComponent c := by
  have hmem : ∀ z : Metric.closedBall (0 : ℂ) 1, c₀ + 2⁻¹ * (z : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 :=
    fun z ↦ by
      have hz := mem_closedBall_zero_iff.1 z.2
      rw [mem_closedBall_zero_iff]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_inv, Complex.norm_two]
      linarith
  let k : Metric.closedBall (0 : ℂ) 1 → Metric.closedBall (0 : ℂ) 1 := fun z ↦ ⟨_, hmem z⟩
  have hk : IsEmbedding k := .of_comp (by fun_prop) continuous_subtype_val
    (((Homeomorph.addLeft c₀).isEmbedding.comp
      (Homeomorph.mulLeft₀ (2⁻¹ : ℂ) (by norm_num)).isEmbedding).comp .subtypeVal)
  refine ⟨by rw [hcross]; exact disjoint_empty _, e ∘ k, he.comp hk, ?_,
    hP.anti (inter_subset_inter_right _ (range_comp_subset_range k e))⟩
  rw [ComplementaryLemmas.CurveBranches.image_eq_support hD, h, image_comp]
  congr 1
  ext w
  constructor
  · intro hw
    have hw' : ‖2 * ((w : ℂ) - c₀)‖ = 1 := by
      rw [norm_mul, Complex.norm_two, show ‖(w : ℂ) - c₀‖ = 2⁻¹ from hw]
      norm_num
    refine ⟨⟨2 * ((w : ℂ) - c₀), mem_closedBall_zero_iff.2 hw'.le⟩, hw', Subtype.ext ?_⟩
    change c₀ + 2⁻¹ * (2 * ((w : ℂ) - c₀)) = w
    ring
  · rintro ⟨z, hz, rfl⟩
    change ‖c₀ + 2⁻¹ * (z : ℂ) - c₀‖ = 2⁻¹
    rw [add_sub_cancel_left, norm_mul, norm_inv, Complex.norm_two, show ‖(z : ℂ)‖ = 1 from hz,
      mul_one]

/-- A disc which shows a picture with at most one mark holds at most one marked point of the
surface. -/
theorem IsPictureIn.subsingleton_marks {e : Metric.closedBall (0 : ℂ) 1 → S} {Q A : Set ℂ}
    (h : D.IsPictureIn e Q A) (hQ : Q.Subsingleton) : (↑P ∩ range e).Subsingleton := by
  rw [h.2.1]
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  exact congrArg e (Subtype.ext (hQ ha hb))

/-! ### Invariance under ambient isotopy -/

/-- A homeomorphism `φ` of the surface which fixes the marked points carries a picture of `D` in
a disc `e` to the same picture of a reparametrization of `φ ∘ D` in the disc `φ ∘ e`. -/
theorem IsPictureIn.of_isReparam (φ : S ≃ₜ S) (hφ : ∀ x ∈ P, φ x = x)
    (h : D.IsReparam (fun c s ↦ φ (D.path c s)) D') {e : Metric.closedBall (0 : ℂ) 1 → S}
    {Q A : Set ℂ} (he : D.IsPictureIn e Q A) : D'.IsPictureIn (φ ∘ e) Q A := by
  obtain ⟨h1, h2, h3⟩ := he
  have hP : (φ '' ↑P : Set S) = ↑P := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [hφ y hy]
      exact hy
    · exact fun hx ↦ ⟨x, hx, hφ x hx⟩
  refine ⟨φ.isEmbedding.comp h1, ?_, ?_⟩
  · rw [range_comp, image_comp, ← h2, image_inter φ.injective, hP]
  · rw [h.support_eq, image_comp, image_comp, ← h3, image_inter φ.injective]

/-- A homeomorphism of the surface which fixes the marked points and carries `D` to `D'`, up
to a change of parameters, does not lower the number of reducible components. -/
theorem IsReparam.reducibleCount_le (φ : S ≃ₜ S) (hφ : ∀ x ∈ P, φ x = x)
    (h : D.IsReparam (fun c s ↦ φ (D.path c s)) D') : D.reducibleCount ≤ D'.reducibleCount := by
  obtain ⟨σ, hσ⟩ := h.exists_equiv
  have key : ∀ c, D.IsReducibleComponent c → D'.IsReducibleComponent (σ c) := by
    rintro c ⟨hc, e, he, hce, hP⟩
    refine ⟨?_, φ ∘ e, φ.isEmbedding.comp he, ?_, ?_⟩
    · rw [hσ c, h.cross_eq φ]
      exact (disjoint_image_iff φ.injective).2 hc
    · rw [hσ c, hce, image_comp]
    · rintro _ ⟨hx, a, rfl⟩ _ ⟨hy, b, rfl⟩
      have hfix : ∀ z, φ (e z) ∈ (P : Set S) → e z ∈ (P : Set S) := fun z hz ↦ by
        rwa [← φ.injective (hφ _ hz)]
      exact congrArg φ (hP ⟨hfix a hx, a, rfl⟩ ⟨hfix b hy, b, rfl⟩)
  exact Nat.card_le_card_of_injective
    (fun c : {c // D.IsReducibleComponent c} ↦
      (⟨σ c.1, key c.1 c.2⟩ : {c // D'.IsReducibleComponent c}))
    fun a b hab ↦ Subtype.ext (σ.injective (congrArg Subtype.val hab))

/-- A homeomorphism of the surface which fixes the marked points and carries `D` to `D'`, up
to a change of parameters, keeps the complexity. -/
theorem IsReparam.complexity_eq (φ : S ≃ₜ S) (hφ : ∀ x ∈ P, φ x = x)
    (h : D.IsReparam (fun c s ↦ φ (D.path c s)) D') : D.complexity = D'.complexity := by
  have h' := h.symm_homeomorph φ
  have hφ' : ∀ x ∈ P, φ.symm x = x := fun x hx ↦ by
    rw [Homeomorph.symm_apply_eq, hφ x hx]
  rw [complexity, complexity, h.cross_eq φ, ncard_image_of_injective _ φ.injective,
    le_antisymm (h.reducibleCount_le φ hφ) (h'.reducibleCount_le φ.symm hφ')]

/-- Ambient isotopic diagrams have the same complexity. -/
theorem AmbientIsotopic.complexity_eq (h : D.AmbientIsotopic D') :
    D.complexity = D'.complexity := by
  obtain ⟨h, -, -, hP, hr⟩ := h
  exact hr.complexity_eq (h 1) (hP 1)

/-- Diagrams related by a chain of ambient isotopies, in either direction, have the same
complexity. -/
theorem complexity_eq_of_eqvGen (h : Relation.EqvGen AmbientIsotopic D D') :
    D.complexity = D'.complexity := by
  induction h with
  | rel _ _ h => exact h.complexity_eq
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- Diagrams in the same class up to ambient isotopy have the same complexity. -/
theorem complexity_eq_of_ambientClass_eq (h : D.ambientClass = D'.ambientClass) :
    D.complexity = D'.complexity :=
  complexity_eq_of_eqvGen (Quot.eqvGen_exact h)

/-- The complexity of the representative that `Quot.out` picks in the class of `D` is the
complexity of `D`. -/
theorem complexity_out_ambientClass (D : CurveDiagram I S P) :
    (Quot.out D.ambientClass).complexity = D.complexity :=
  complexity_eq_of_ambientClass_eq (Quot.out_eq _)

/-! ### The complexity of a linear combination -/

/-- The zero combination has the empty list as its complexity. -/
theorem complexityList_zero : complexityList (0 : AmbientClass I S P →₀ ℤ) = [] := by
  rw [complexityList, Finsupp.support_zero, Finset.empty_val, Multiset.map_zero,
    Multiset.sort_zero]

/-- The complexity of a non-zero multiple of a diagram is the one-term list of the complexity
of the diagram. -/
theorem complexityList_single (D : CurveDiagram I S P) {a : ℤ} (ha : a ≠ 0) :
    complexityList (Finsupp.single D.ambientClass a) = [D.complexity] := by
  rw [complexityList, Finsupp.support_single _ ha, Finset.singleton_val,
    Multiset.map_singleton, Multiset.sort_singleton, complexity_out_ambientClass]

/-- The complexity of a combination of two diagrams in different classes, with non-zero
coefficients: the two complexities, the greater first. -/
theorem complexityList_single_add_single {D₁ D₂ : CurveDiagram I S P} {a b : ℤ} (ha : a ≠ 0)
    (hb : b ≠ 0) (hne : D₁.ambientClass ≠ D₂.ambientClass)
    (hle : D₂.complexity ≤ D₁.complexity) :
    complexityList (Finsupp.single D₁.ambientClass a + Finsupp.single D₂.ambientClass b) =
      [D₁.complexity, D₂.complexity] := by
  classical
  have hsupp : (Finsupp.single D₁.ambientClass a + Finsupp.single D₂.ambientClass b).support =
      insert D₁.ambientClass {D₂.ambientClass} := by
    rw [Finsupp.support_add_eq, Finsupp.support_single _ ha,
      Finsupp.support_single _ hb]
    · rfl
    · rw [Finsupp.support_single _ ha, Finsupp.support_single _ hb]
      exact Finset.disjoint_singleton.2 hne
  rw [complexityList, hsupp, Finset.insert_val_of_notMem (by simpa using hne),
    Finset.singleton_val, Multiset.map_cons, Multiset.map_singleton, Multiset.sort_cons,
    Multiset.sort_singleton, complexity_out_ambientClass, complexity_out_ambientClass]
  intro q hq
  rw [Multiset.mem_singleton] at hq
  rw [hq, complexity_out_ambientClass, complexity_out_ambientClass]
  exact hle

/-! ### The empty diagram -/

/-- The empty diagram has no reducible component. -/
theorem reducibleCount_empty : (empty I S P).reducibleCount = 0 := by
  have : IsEmpty {c // (empty I S P).IsReducibleComponent c} :=
    ⟨fun c ↦ c.1.elim Fin.elim0 Fin.elim0⟩
  exact Nat.card_of_isEmpty

/-- The empty diagram has complexity `(0, 0)`. -/
theorem complexity_empty : (empty I S P).complexity = toLex (0, 0) := by
  rw [complexity, cross_empty_eq, ncard_empty, reducibleCount_empty]

/-- A diagram in the class of the empty diagram covers nothing. -/
theorem support_eq_empty_of_ambientClass_eq (h : D.ambientClass = (empty I S P).ambientClass) :
    D.support = ∅ :=
  support_eq_empty_of_eqvGen (Quot.eqvGen_exact h)

/-- A diagram which shows a picture in a disc covers something, if the picture has a point in
the open unit disc. -/
theorem support_nonempty_of_isPictureIn {e : Metric.closedBall (0 : ℂ) 1 → S} {Q A : Set ℂ}
    (h : D.IsPictureIn e Q A) {z : ℂ} (hz : ‖z‖ < 1) (hzA : z ∈ A) : D.support.Nonempty := by
  have hmem : e ⟨z, mem_closedBall_zero_iff.2 hz.le⟩ ∈
      e '' {w : Metric.closedBall (0 : ℂ) 1 | ‖(w : ℂ)‖ < 1 ∧ ↑w ∈ A} :=
    mem_image_of_mem e ⟨hz, hzA⟩
  rw [← h.2.2] at hmem
  exact ⟨_, hmem.1⟩

end CurveDiagram
