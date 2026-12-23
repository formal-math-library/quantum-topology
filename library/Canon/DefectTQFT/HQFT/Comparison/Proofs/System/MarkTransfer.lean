/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.MarkEndMiddles
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.UnionAbsorb
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.SphereWeights
import Canon.Lemmas.HQFT.StateSum.Marks

/-!
# The sum of a system glued to a filling

A filling glued along a mark to a system turns the indicator of a colouring of its other mark
into its values at the colourings of the seam: the sum of the glued system is the value of the
filling times the vector of the first part.

## Main results

* `FieldTheoryResults.RimSystem.isMarkValue_push`: middles of a mark carried along a homeomorphism.
* `FieldTheoryResults.RimSystem.transferFunctional_markValue`: a filling as a functional of the seam.
* `FieldTheoryResults.RimSystem.systemSumWith_glue_mark`: the sum of the glued system.
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex Function Set HQFT
  HQFT.StateSum
open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT
open StateSum (assignSum TetWeights)
open scoped Manifold Classical

universe w w' v' v₁ u₁

noncomputable section

namespace FieldTheoryResults.RimSystem

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  (φ : FundamentalGroup.Concat X x ≃* G) {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}

section Push

variable (R : Reps k γ)

/-- The label of a colouring carried along a homeomorphism. -/
theorem label_push {M N : XManifold.{0} X x 2} (f : M.XHomeomorph N) (m : Mark x M)
    (c : m.Col φ R) (e : m.T.complex.toPreAbstractSimplicialComplex.OrdEdge) :
    (m.push f).label φ R ((Mark.pushIso f m).colEquiv φ R c).1 e = m.label φ R c.1 e :=
  (Mark.pushIso f m).colEquiv_label c e

/-- The state of a colouring carried along a homeomorphism. -/
theorem state_push {M N : XManifold.{0} X x 2} (f : M.XHomeomorph N) (m : Mark x M)
    (c : m.Col φ R) (t : m.T.complex.toPreAbstractSimplicialComplex.OrdTriangle) :
    (((Mark.pushIso f m).colEquiv φ R c).2 t : ℕ) = c.2 t :=
  (Mark.pushIso f m).colEquiv_triangle c t

/-- **The middles of a mark carried along a homeomorphism.** -/
theorem isMarkValue_push {W W' : XCobordism.{0} X x 2} {M N : XManifold.{0} X x 2}
    (f : M.XHomeomorph N) (m : Mark x M) {incl : M.M → W.W} {incl' : N.M → W'.W} (j : W.W → W'.W)
    (h : ∀ p, incl' (f.toDiffeomorph p) = j (incl p)) (c : m.Col φ R) (χ : W'.W → R.Label)
    (s : W'.W → ℕ) :
    IsMarkValue φ R (m.push f) incl' ((Mark.pushIso f m).colEquiv φ R c) χ s ↔
      IsMarkValue φ R m incl c (χ ∘ j) (s ∘ j) :=
  and_congr
    (forall_congr' fun e => Eq.congr (congrArg χ (h _)) (label_push φ R f m c e))
    (forall_congr' fun t => Eq.congr (congrArg s (h _)) (state_push φ R f m c t))

/-- The middle of an edge of a mark carried along a homeomorphism. -/
theorem edgePoint_push {M N : XManifold.{0} X x 2} (f : M.XHomeomorph N) (m : Mark x M)
    (e : m.T.complex.toPreAbstractSimplicialComplex.OrdEdge) :
    edgePoint (m.push f).T e = f.toDiffeomorph (edgePoint m.T e) := rfl

/-- The middle of a triangle of a mark carried along a homeomorphism. -/
theorem trianglePoint_push {M N : XManifold.{0} X x 2} (f : M.XHomeomorph N) (m : Mark x M)
    (t : m.T.complex.toPreAbstractSimplicialComplex.OrdTriangle) :
    trianglePoint (m.push f).T t = f.toDiffeomorph (trianglePoint m.T t) := rfl

/-- Values frozen at the middles of a mark to those of a colouring are those of the colouring. -/
theorem forall_eq_iff_isMarkValue {W : XCobordism.{0} X x 2} {M : XManifold.{0} X x 2}
    (m : Mark x M) {incl : M.M → W.W} {c : m.Col φ R} {κ : W.W → R.Label} {τ : W.W → ℕ}
    (h : IsMarkValue φ R m incl c κ τ) {E F : Finset W.W}
    (hE : E = Finset.univ.image fun e => incl (edgePoint m.T e))
    (hF : F = Finset.univ.image fun t => incl (trianglePoint m.T t))
    (χ : W.W → R.Label) (s : W.W → ℕ) :
    ((∀ r ∈ E, χ r = κ r) ∧ ∀ r ∈ F, s r = τ r) ↔ IsMarkValue φ R m incl c χ s := by
  subst hE hF
  simp only [Finset.forall_mem_image, Finset.mem_univ, true_implies]
  exact and_congr (forall_congr' fun e => Eq.congr_right (h.1 e))
    (forall_congr' fun t => Eq.congr_right (h.2 t))

/-- Frozen values of an incoming mark and the indicator of an outgoing one are the indicator of
both colourings. -/
theorem frozenAt_mul_markValue {W : XCobordism.{0} X x 2} {a : Mark x W.xBase₀}
    {b : Mark x W.xBase₁} {c₀ : a.Col φ R} (c₁ : b.Col φ R) {κ : W.W → R.Label} {τ : W.W → ℕ}
    (h : IsMarkValue φ R a W.incl₀ c₀ κ τ) {E F : Finset W.W}
    (hE : E = Finset.univ.image fun e => W.incl₀ (edgePoint a.T e))
    (hF : F = Finset.univ.image fun t => W.incl₀ (trianglePoint a.T t))
    (χ : W.W → R.Label) (s : W.W → ℕ) :
    frozenAt E F κ τ χ s * (if IsMarkValue φ R b W.incl₁ c₁ χ s then 1 else 0) =
      markFrozen φ R c₀ c₁ χ s := by
  have key := forall_eq_iff_isMarkValue φ R a h hE hF χ s
  rw [frozenAt, markFrozen]
  by_cases hQ : IsMarkValue φ R b W.incl₁ c₁ χ s
  · rw [if_pos hQ, mul_one]
    by_cases hA : IsMarkValue φ R a W.incl₀ c₀ χ s
    · rw [if_pos (key.2 hA), if_pos ⟨hQ, hA⟩]
    · rw [if_neg fun h => hA (key.1 h), if_neg fun h => hA h.2]
  · rw [if_neg hQ, mul_zero, if_neg fun h => hQ h.1]

end Push

/-- A system is linear in its functional. -/
theorem systemSumWith_sum_mul {W : Type} [TopologicalSpace W] {B : Set W} {T : TetraSystem W B}
    {H : Type w'} [Group H] (ρ : PathDegree W H) {K : Type w} [Field K] {J I₀ ι : Type*}
    [Nonempty J] [Nonempty I₀] (gp gn : TetWeights K J I₀) (col : H → Finset J)
    (st : J → J → J → Finset I₀) (d : J → K) (c : K) (S : Finset ι) (a : ι → K)
    (F : ι → (W → J) → (W → I₀) → K) :
    systemSumWith ρ T gp gn col st d c (fun χ s => ∑ i ∈ S, a i * F i χ s) =
      ∑ i ∈ S, a i * systemSumWith ρ T gp gn col st d c (F i) := by
  simp only [systemSumWith, assignSum, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun χ _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => ?_
  ring

section Glue

variable (hγ : γ.IsGFusion k) {n : G → ℕ} {S : ∀ a, Fin (n a) → C}
  (hS : ∀ a, γ.IsRepresentativeSimples k a (S a))
  [Nonempty (Reps.ofFamily hγ n S hS).Label]
  {V₀ W : XCobordism.{0} X x 2} {B₀ : Set V₀.W} {T₀ : TetraSystem V₀.W B₀}
  {m : Mark x V₀.xBase₁} {f : V₀.xBase₁.XHomeomorph W.xBase₀} {b : Mark x W.xBase₁}
  {U : Type} [TopologicalSpace U] {i₀ : C(V₀.W, U)} {i₁ : C(W.W, U)}
  (hi₁ : Injective i₁)
  (hglue : ∀ p, i₀ (V₀.incl₁ p) = i₁ (W.incl₀ (f.toDiffeomorph p)))
  (hmeet : ∀ q r, i₀ q = i₁ r → ∃ p, V₀.incl₁ p = q)
  (hi₀ : Injective i₀)
  (hm : ContainsMark T₀ m ⟨V₀.incl₁, V₀.isClosedEmbedding₁.continuous⟩)
  (hD : PivotalCategoryB.categoryDim k (S 1) ≠ 0)
  (F : Filling W (m.push f) b) {η : ∀ p, Path (W.charMap p) x}
  (hη₀ : ∀ v, ∃ h : W.xBase₀.charMap ((m.push f).T.vertex v) =
      W.charMap (W.incl₀ ((m.push f).T.vertex v)),
    ((η (W.incl₀ ((m.push f).T.vertex v))).cast h rfl).Homotopic ((m.push f).path v))
  (hη₁ : ∀ v, ∃ h : W.xBase₁.charMap (b.T.vertex v) = W.charMap (W.incl₁ (b.T.vertex v)),
    ((η (W.incl₁ (b.T.vertex v))).cast h rfl).Homotopic (b.path v))

include hi₀ hi₁ hglue hmeet hm hD hη₀ hη₁ in
/-- **A filling glued along a mark is, on the first part, its values at the colouring of the
seam.** -/
theorem transferFunctional_markValue (c₁ : b.Col φ (Reps.ofFamily hγ n S hS))
    (c : m.Col φ (Reps.ofFamily hγ n S hS)) (χ : V₀.W → (Reps.ofFamily hγ n S hS).Label)
    (s : V₀.W → ℕ) (hc : IsMarkValue φ (Reps.ofFamily hγ n S hS) m V₀.incl₁ c χ s) :
    transferFunctional T₀ (fillingSystem F) i₀ i₁ (pathsDegree φ W.charMap η)
        (Reps.ofFamily hγ n S hS).gp (Reps.ofFamily hγ n S hS).gn
        (Reps.ofFamily hγ n S hS).labelsOfDegree
        (fun p q r => Finset.range ((Reps.ofFamily hγ n S hS).rank p q r))
        (Reps.ofFamily hγ n S hS).weight (PivotalCategoryB.categoryDim k (S 1))
        (fun χ' s' => if IsMarkValue φ (Reps.ofFamily hγ n S hS) b W.incl₁ c₁ χ' s' then 1 else 0)
        χ s =
      F.value φ (Reps.ofFamily hγ n S hS) c₁ ((Mark.pushIso f m).colEquiv φ _ c) := by
  let c₀ := (Mark.pushIso f m).colEquiv φ (Reps.ofFamily hγ n S hS) c
  have hT := isGlued_fillingSystem F
  have hfree : ∀ r : (m.push f).T.Simplex 2, ∃ a, (fillingSystem F).mate a = none ∧
      Orbifold.faceMapping (fillingSystem F) a =
        (⟨W.incl₀, W.isClosedEmbedding₀.continuous⟩ : C(W.xBase₀.M, W.W)) ∘ r.toSingular :=
    fun r => (freeFaces_fillingSystem F).ge (Or.inl ⟨r, rfl⟩)
  have ha := containsMark_of_free hfree
  -- the middles that the parts share
  have hf : ∀ p, i₁ (W.incl₀ (f.toDiffeomorph p)) = i₀ (V₀.incl₁ p) := fun p => (hglue p).symm
  have hshare : ∀ q r, i₀ q = i₁ r →
      ∃ p, V₀.incl₁ p = q ∧ W.incl₀ (f.toDiffeomorph p) = r := fun q r h => by
    obtain ⟨p, rfl⟩ := hmeet q r h
    exact ⟨p, rfl, hi₁ ((hglue p).symm.trans h)⟩
  have hedge₀ : ∀ e, V₀.incl₁ (edgePoint m.T e) ∈ T₀.edgeCentres := fun e =>
    let ⟨t, p, q, hpq, he, _⟩ := hm.exists_edge e
    T₀.mem_edgeCentres.2 ⟨t, p, q, hpq, he.symm⟩
  have hedge₁ : ∀ e, W.incl₀ (edgePoint (m.push f).T e) ∈ (fillingSystem F).edgeCentres := fun e =>
    let ⟨t, p, q, hpq, he, _⟩ := ha.exists_edge e
    (fillingSystem F).mem_edgeCentres.2 ⟨t, p, q, hpq, he.symm⟩
  have hface₀ : ∀ t, V₀.incl₁ (trianglePoint m.T t) ∈ T₀.faceCentres := fun t =>
    let ⟨_, _, h, _⟩ := hm.exists_face t
    T₀.mem_faceCentres.2 ⟨_, _, h.symm⟩
  have hface₁ : ∀ t, W.incl₀ (trianglePoint (m.push f).T t) ∈ (fillingSystem F).faceCentres :=
    fun t =>
    let ⟨_, _, h, _⟩ := ha.exists_face t
    (fillingSystem F).mem_faceCentres.2 ⟨_, _, h.symm⟩
  have hV : T₀.vertexPoints.image i₀ ∩ (fillingSystem F).vertexPoints.image i₁ =
      Finset.univ.image fun v => i₀ (V₀.incl₁ (m.T.vertex v)) := by
    ext z
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨q, -, rfl⟩, r, hr, e⟩
      obtain ⟨p, rfl, rfl⟩ := hshare q r e.symm
      obtain ⟨v, hv⟩ := exists_vertex_eq hfree hT hr
      exact ⟨v, congrArg (fun y => i₀ (V₀.incl₁ y)) (f.toDiffeomorph.injective hv)⟩
    · rintro ⟨v, rfl⟩
      exact ⟨⟨_, hm.vertex_mem v, rfl⟩, _, ha.vertex_mem v, hf _⟩
  have hE : (T₀.edgeCentres.filter fun q => i₀ q ∈ (fillingSystem F).edgeCentres.image i₁) =
      Finset.univ.image fun e => V₀.incl₁ (edgePoint m.T e) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨-, r, hr, e⟩
      obtain ⟨p, rfl, rfl⟩ := hshare q r e.symm
      obtain ⟨v, hv⟩ := exists_edgePoint_eq hfree hT hr
      exact ⟨v, congrArg V₀.incl₁ (f.toDiffeomorph.injective hv)⟩
    · rintro ⟨v, rfl⟩
      exact ⟨hedge₀ v, _, hedge₁ v, hf _⟩
  have hE₁ : ((fillingSystem F).edgeCentres.filter fun r =>
      i₁ r ∈ T₀.edgeCentres.image i₀) =
      Finset.univ.image fun e => W.incl₀ (edgePoint (m.push f).T e) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hr, q, -, e⟩
      obtain ⟨p, -, rfl⟩ := hshare q r e
      obtain ⟨v, hv⟩ := exists_edgePoint_eq hfree hT hr
      exact ⟨v, congrArg W.incl₀ hv⟩
    · rintro ⟨v, rfl⟩
      exact ⟨hedge₁ v, _, hedge₀ v, (hglue _).trans
        (congrArg (fun p => i₁ (W.incl₀ p)) (edgePoint_push f m v).symm)⟩
  have hF₁ : ((fillingSystem F).faceCentres.filter fun r =>
      i₁ r ∈ T₀.faceCentres.image i₀) =
      Finset.univ.image fun t => W.incl₀ (trianglePoint (m.push f).T t) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hr, q, -, e⟩
      obtain ⟨p, -, rfl⟩ := hshare q r e
      obtain ⟨v, hv⟩ := exists_trianglePoint_eq hfree hr
      exact ⟨v, congrArg W.incl₀ hv⟩
    · rintro ⟨v, rfl⟩
      exact ⟨hface₁ v, _, hface₀ v, (hglue _).trans
        (congrArg (fun p => i₁ (W.incl₀ p)) (trianglePoint_push f m v).symm)⟩
  have hκ : IsMarkValue φ (Reps.ofFamily hγ n S hS) (m.push f) W.incl₀ c₀
      (extend i₀ χ (fun _ => Classical.arbitrary (Reps.ofFamily hγ n S hS).Label) ∘ i₁)
      (extend i₀ s (fun _ => Classical.arbitrary ℕ) ∘ i₁) :=
    ⟨fun e => (congrArg (fun p => extend i₀ χ (fun _ => Classical.arbitrary _) (i₁ (W.incl₀ p)))
        (edgePoint_push f m e)).trans ((congrArg (extend i₀ χ _) (hf _)).trans
          ((hi₀.extend_apply _ _ _).trans ((hc.1 e).trans (label_push φ _ f m c e).symm))),
    fun t => (congrArg (fun p => extend i₀ s (fun _ => Classical.arbitrary ℕ) (i₁ (W.incl₀ p)))
        (trianglePoint_push f m t)).trans ((congrArg (extend i₀ s _) (hf _)).trans
          ((hi₀.extend_apply _ _ _).trans ((hc.2 t).trans (state_push φ _ f m c t).symm)))⟩
  -- the frozen values are those of the colouring
  have hval : ∀ (χ' : W.W → (Reps.ofFamily hγ n S hS).Label) (s' : W.W → ℕ),
      frozenAt ((fillingSystem F).edgeCentres.filter fun r => i₁ r ∈ T₀.edgeCentres.image i₀)
        ((fillingSystem F).faceCentres.filter fun r => i₁ r ∈ T₀.faceCentres.image i₀)
        (extend i₀ χ (fun _ => Classical.arbitrary (Reps.ofFamily hγ n S hS).Label) ∘ i₁)
        (extend i₀ s (fun _ => Classical.arbitrary ℕ) ∘ i₁) χ' s' *
        (if IsMarkValue φ (Reps.ofFamily hγ n S hS) b W.incl₁ c₁ χ' s' then 1 else 0) =
      markFrozen φ (Reps.ofFamily hγ n S hS) c₀ c₁ χ' s' := by
    exact frozenAt_mul_markValue φ (Reps.ofFamily hγ n S hS) c₁ hκ hE₁ hF₁
  -- the weights of the seam cancel
  unfold transferFunctional
  rw [funext fun χ' => funext (hval χ'), systemSumWith_markFrozen φ hγ hS rfl hD η hη₀ hη₁ hT
    (isOriented_fillingSystem F) (freeFaces_fillingSystem F) F, hV, hE,
    Finset.card_image_of_injective _ fun v v' h =>
      m.T.vertex_injective (V₀.isClosedEmbedding₁.injective (hi₀ h)),
    Finset.card_univ, Fintype.card_fin]
  erw [Finset.prod_image fun e _ e' _ h => injective_edgePoint m.T
    (V₀.isClosedEmbedding₁.injective h)]
  have hw : gradedWeight hS (m.push f).T ((m.push f).colEquivGraded hγ hS
      (α := fun e => ((m.push f).deg φ e.1.1 e.1.2)⁻¹) (fun _ => (inv_inv _).symm) c₀) =
      (PivotalCategoryB.categoryDim k (S 1))⁻¹ ^ m.T.numVertices *
        ∏ e, (Reps.ofFamily hγ n S hS).weight (χ (V₀.incl₁ (edgePoint m.T e))) := by
    rw [gradedWeight, finprod_eq_prod_of_fintype]
    exact congrArg (_ * ·) (Finset.prod_congr rfl fun e _ =>
      congrArg (Reps.ofFamily hγ n S hS).weight ((label_push φ _ f m c e).trans (hc.1 e).symm))
  rw [hw, inv_pow]
  have h₁ : (PivotalCategoryB.categoryDim k (S 1)) ^ m.T.numVertices ≠ 0 := pow_ne_zero _ hD
  have h₂ : ∏ e, (Reps.ofFamily hγ n S hS).weight (χ (V₀.incl₁ (edgePoint m.T e))) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun e _ => FieldTheoryResults.SurgeryHQFT.weight_ne_zero _ hγ _
  field_simp
  exact mul_div_cancel_right₀ _ h₂

variable {B' : Set U} {T : TetraSystem U B'} {ρ : PathDegree U G} {ρ₀ : PathDegree V₀.W G}
  (hT₀ : T₀.IsGlued)
  (hρm : ∀ u v (p : Path (m.T.vertex u) (m.T.vertex v)),
    ρ₀.deg (p.map V₀.isClosedEmbedding₁.continuous) =
      holonomy φ V₀.xBase₁.charMap (m.path u) (m.path v) p)
  (e : Fin T₀.card ⊕ Fin (fillingSystem F).card ≃ Fin T.card)
  (h₀ : IsPart T₀ T i₀ (e ∘ Sum.inl)) (h₁ : IsPart (fillingSystem F) T i₁ (e ∘ Sum.inr))
  (hT : T.IsGlued)
  (hρ₀ : ∀ {p q : V₀.W} (γ' : Path p q), ρ₀.deg γ' = ρ.deg (γ'.map i₀.continuous))
  (hρ₁ : ∀ {p q : W.W} (γ' : Path p q),
    (pathsDegree φ W.charMap η).deg γ' = ρ.deg (γ'.map i₁.continuous))

include hi₀ hi₁ hglue hmeet hm hD hη₀ hη₁ hT₀ hρm h₀ h₁ hT hρ₀ hρ₁ in
/-- **The sum of a system glued to a filling** is the value of the filling times the sums of the
system at the colourings of the seam. -/
theorem systemSumWith_glue_mark
    (Φ : (V₀.W → (Reps.ofFamily hγ n S hS).Label) → (V₀.W → ℕ) → k)
    (hΦ : ∀ ⦃χ χ' s s'⦄, EqOn χ χ' ↑T₀.edgeCentres → EqOn s s' ↑T₀.faceCentres →
      Φ χ s = Φ χ' s')
    (c₁ : b.Col φ (Reps.ofFamily hγ n S hS)) :
    systemSumWith ρ T (Reps.ofFamily hγ n S hS).gp (Reps.ofFamily hγ n S hS).gn
        (Reps.ofFamily hγ n S hS).labelsOfDegree
        (fun p q r => Finset.range ((Reps.ofFamily hγ n S hS).rank p q r))
        (Reps.ofFamily hγ n S hS).weight (PivotalCategoryB.categoryDim k (S 1))
        (fun χ s => Φ (χ ∘ i₀) (s ∘ i₀) *
          if IsMarkValue φ (Reps.ofFamily hγ n S hS) b W.incl₁ c₁ (χ ∘ i₁) (s ∘ i₁) then 1 else 0) =
      ∑ c, F.value φ (Reps.ofFamily hγ n S hS) c₁ ((Mark.pushIso f m).colEquiv φ _ c) *
        systemSumWith ρ₀ T₀ (Reps.ofFamily hγ n S hS).gp (Reps.ofFamily hγ n S hS).gn
          (Reps.ofFamily hγ n S hS).labelsOfDegree
          (fun p q r => Finset.range ((Reps.ofFamily hγ n S hS).rank p q r))
          (Reps.ofFamily hγ n S hS).weight (PivotalCategoryB.categoryDim k (S 1))
          fun χ s => Φ χ s *
            if IsMarkValue φ (Reps.ofFamily hγ n S hS) m V₀.incl₁ c χ s then 1 else 0 := by
  have hfree : ∀ r : b.T.Simplex 2, ∃ a, (fillingSystem F).mate a = none ∧
      Orbifold.faceMapping (fillingSystem F) a =
        (⟨W.incl₁, W.isClosedEmbedding₁.continuous⟩ : C(W.xBase₁.M, W.W)) ∘ r.toSingular :=
    fun r => (freeFaces_fillingSystem F).ge (Or.inr ⟨r, rfl⟩)
  have hb := containsMark_of_free hfree
  refine (systemSumWith_union_transfer (Reps.ofFamily hγ n S hS).gp (Reps.ofFamily hγ n S hS).gn
    (Reps.ofFamily hγ n S hS).labelsOfDegree
    (fun p q r => Finset.range ((Reps.ofFamily hγ n S hS).rank p q r))
    (Reps.ofFamily hγ n S hS).weight (PivotalCategoryB.categoryDim k (S 1)) e
    (fun _ => rfl) (fun _ => rfl) h₀ h₁ hT hρ₀ hρ₁ hD
    (fun _ j _ => FieldTheoryResults.SurgeryHQFT.weight_ne_zero _ hγ j) (Φ₁ := Φ)
    (Φ₂ := fun χ' s' =>
      if IsMarkValue φ (Reps.ofFamily hγ n S hS) b W.incl₁ c₁ χ' s' then 1 else 0) hΦ
    fun χ χ' s s' he hf => if_congr (and_congr
      (forall_congr' fun ε => Eq.congr_left (he ?_))
      (forall_congr' fun t => Eq.congr_left (hf ?_))) rfl rfl).trans ?_
  · obtain ⟨t, p, q, hpq, h, -⟩ := hb.exists_edge ε
    exact Finset.mem_coe.2 ((fillingSystem F).mem_edgeCentres.2 ⟨t, p, q, hpq, h.symm⟩)
  · obtain ⟨_, _, h, -⟩ := hb.exists_face t
    exact Finset.mem_coe.2 ((fillingSystem F).mem_faceCentres.2 ⟨_, _, h.symm⟩)
  refine (systemSumWith_congr T₀ ρ₀ _ _ _ _ _ _ (Ψ := fun χ s => ∑ c,
    F.value φ (Reps.ofFamily hγ n S hS) c₁ ((Mark.pushIso f m).colEquiv φ _ c) *
      (Φ χ s * if IsMarkValue φ (Reps.ofFamily hγ n S hS) m V₀.incl₁ c χ s then 1 else 0))
    fun χ s hχ hs => ?_).trans
    (systemSumWith_sum_mul ρ₀ _ _ _ _ _ _ _ _ _)
  obtain ⟨c, hc⟩ : ∃ c, IsMarkValue φ (Reps.ofFamily hγ n S hS) m V₀.incl₁ c χ s :=
    hm.exists_isMarkValue φ (Reps.ofFamily hγ n S hS) hT₀ ρ₀ hρm
    (χ := χ) (s := s) (fun ε => hχ _ (by
      obtain ⟨t, p, q, hpq, h, -⟩ := hm.exists_edge ε
      exact T₀.mem_edgeCentres.2 ⟨t, p, q, hpq, h.symm⟩)) fun t => hs _ (by
      obtain ⟨_, _, h, -⟩ := hm.exists_face t
      exact T₀.mem_faceCentres.2 ⟨_, _, h.symm⟩)
  rw [transferFunctional_markValue φ hγ hS hi₁ hglue hmeet hi₀ hm hD F hη₀ hη₁ c₁ c χ s hc,
    Finset.sum_eq_single c (fun c' _ hne => mul_eq_zero_of_right _ (mul_eq_zero_of_right _
      (if_neg fun h => hne (eq_of_isMarkValue φ (Reps.ofFamily hγ n S hS)
        (incl := (⟨V₀.incl₁, V₀.isClosedEmbedding₁.continuous⟩ : C(V₀.xBase₁.M, V₀.W))) h hc))))
    fun h => absurd (Finset.mem_univ c) h, if_pos hc, mul_one, mul_comm]

end Glue

end FieldTheoryResults.RimSystem

end
