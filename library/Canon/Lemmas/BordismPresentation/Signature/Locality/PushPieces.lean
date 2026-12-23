/-
Pushing the outside of the cylinder over an end off it in a closed-up 3-manifold.
-/
import Canon.Lemmas.BordismPresentation.Signature.Locality.Push
import Canon.Lemmas.BordismPresentation.Signature.Wall.ThickeningPieces
import Canon.Lemmas.Bordism.CylinderCollar

/-!
# Pushing off the cylinder over an end

In a closed-up 3-manifold the cylinder over the bounding surface of the second end has corners:
its frontier is made of its side, where it meets the bordism, and of its two ends, where it
meets the bounding 3-manifolds of the source and of the target.  The closure of its outside is
pushed off it in three steps: along the seam of the side, with a speed which vanishes at the
ends, and then along the seams of the source and of the target.

## Main results

* `BordismPresentation.SignatureLayer.exists_push_keeping`: a push along a two-sided collar
  keeping two sets which are unions of downward, respectively upward, lines.
* `BordismB.CSig.TwoHom.exists_push_off_inclOut`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter BordismB

noncomputable section

namespace BordismPresentation.SignatureLayer

/-- A push with speed `w ≤ 0` keeps a set `C` which contains with a point of the band the lower
part of its line, keeps the outside of a set `K` which contains the upper part, and takes the
moving points of height zero off `K` where `K` has no points of negative height. -/
theorem exists_push_keeping {X S : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace S]
    [CompactSpace S] {b : ℝ × S → X} (hb : Topology.IsOpenEmbedding b) (w : C(S, ℝ))
    (hw : ∀ s, w s ∈ Icc (-1 : ℝ) 0) {ε : ℝ} (hε : 0 < ε) {C K : Set X}
    (hC : ∀ σ σ' s, σ' ≤ σ → σ < ε → w s < 0 → b (σ, s) ∈ C → b (σ', s) ∈ C)
    (hK : ∀ σ σ' s, σ' ≤ σ → σ < ε → w s < 0 → b (σ', s) ∈ K → b (σ, s) ∈ K)
    (hneg : ∀ σ s, σ < 0 → w s < 0 → b (σ, s) ∉ K) :
    ∃ Φ : C(unitInterval × X, X), (∀ x, Φ (0, x) = x) ∧ (∀ τ, ∀ x ∈ C, Φ (τ, x) ∈ C) ∧
      (∀ τ, ∀ x, x ∉ K → Φ (τ, x) ∉ K) ∧ (∀ s, w s < 0 → Φ (1, b (0, s)) ∉ K) ∧
      ∀ τ x, (∀ σ s, w s < 0 → x ≠ b (σ, s)) → Φ (τ, x) = x := by
  obtain ⟨Φ, hΦ0, hΦb, hout⟩ := exists_push hb w (ε := ε)
  have hfix : ∀ τ x, (∀ σ s, w s < 0 → x ≠ b (σ, s)) → Φ (τ, x) = x := fun τ x h => by
    by_cases hx : x ∈ range b
    · obtain ⟨⟨σ, s⟩, rfl⟩ := hx
      have h0 : w s = 0 := le_antisymm (hw s).2 (not_lt.1 fun h' => h σ s h' rfl)
      rw [hΦb, h0, mul_zero, zero_mul, add_zero]
    · exact hout τ x hx
  have hmove : ∀ τ x, Φ (τ, x) = x ∨ ∃ σ σ' s, σ' ≤ σ ∧ σ < ε ∧ w s < 0 ∧ x = b (σ, s) ∧
      Φ (τ, x) = b (σ', s) := fun τ x => by
    by_cases h : ∀ σ s, w s < 0 → x ≠ b (σ, s)
    · exact Or.inl (hfix τ x h)
    · push Not at h
      obtain ⟨σ, s, hs, rfl⟩ := h
      rcases le_or_gt ε |σ| with hσ | hσ
      · exact Or.inl (by rw [hΦb, max_eq_right (sub_nonpos.2 hσ), mul_zero, add_zero])
      · refine Or.inr ⟨σ, _, s, ?_, (le_abs_self σ).trans_lt hσ, hs, rfl, hΦb τ σ s⟩
        exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos τ.2.1 hs.le) (le_max_right _ _))
  refine ⟨Φ, hΦ0, fun τ x hx => ?_, fun τ x hx => ?_, fun s hs => ?_, hfix⟩
  · rcases hmove τ x with h | ⟨σ, σ', s, h₁, h₂, h₃, rfl, h⟩ <;> rw [h]
    · exact hx
    · exact hC σ σ' s h₁ h₂ h₃ hx
  · rcases hmove τ x with h | ⟨σ, σ', s, h₁, h₂, h₃, rfl, h⟩ <;> rw [h]
    · exact hx
    · exact fun h' => hx (hK σ σ' s h₁ h₂ h₃ h')
  · rw [hΦb, Set.Icc.coe_one, abs_zero, sub_zero, max_eq_left hε.le, one_mul, zero_add]
    exact hneg _ s (mul_neg_of_neg_of_pos hs hε) hs

/-- A homotopy of a closed piece which fixes the points of the closure of the outside extends by
the identity. -/
theorem exists_extend_of_fixed {A X : Type} [TopologicalSpace A] [TopologicalSpace X] {j : A → X}
    (hj : Topology.IsClosedEmbedding j) (Φ : C(unitInterval × A, A))
    (hfix : ∀ τ a, j a ∈ closure (range j)ᶜ → Φ (τ, a) = a) :
    ∃ Ψ : C(unitInterval × X, X), (∀ τ a, Ψ (τ, j a) = j (Φ (τ, a))) ∧
      ∀ τ x, x ∉ range j → Ψ (τ, x) = x := by
  classical
  let f : unitInterval × X → X := fun z =>
    if h : z.2 ∈ range j then j (Φ (z.1, h.choose)) else z.2
  have hfj : ∀ τ a, f (τ, j a) = j (Φ (τ, a)) := fun τ a => by
    have h : j a ∈ range j := mem_range_self a
    simp only [f, dif_pos h, hj.injective h.choose_spec]
  have hcl : ∀ z : unitInterval × X, z.2 ∈ closure (range j)ᶜ → f z = z.2 := by
    rintro ⟨τ, x⟩ hx
    by_cases h : x ∈ range j
    · obtain ⟨a, rfl⟩ := h
      rw [hfj, hfix τ a hx]
    · exact dif_neg h
  have hf : Continuous f := by
    have hG : Topology.IsClosedEmbedding (Prod.map id j : unitInterval × A → unitInterval × X) :=
      Topology.IsClosedEmbedding.id.prodMap hj
    rw [← continuousOn_univ, show (univ : Set (unitInterval × X)) =
      range (Prod.map id j : unitInterval × A → unitInterval × X) ∪
        Prod.snd ⁻¹' closure (range j)ᶜ from ?_]
    · refine ContinuousOn.union_of_isClosed ?_ (continuous_snd.continuousOn.congr hcl)
        hG.isClosed_range (isClosed_closure.preimage continuous_snd)
      refine hG.isInducing.continuousOn_image_iff (s := univ) |>.2 ?_ |> (image_univ ▸ ·)
      rw [continuousOn_univ]
      exact (hj.continuous.comp Φ.continuous).congr fun z => (hfj z.1 z.2).symm
    · refine (eq_univ_of_forall fun z => ?_).symm
      by_cases h : z.2 ∈ range j
      · obtain ⟨a, ha⟩ := h
        exact Or.inl ⟨(z.1, a), Prod.ext rfl ha⟩
      · exact Or.inr (subset_closure h)
  exact ⟨⟨f, hf⟩, hfj, fun τ x hx => dif_neg hx⟩

/-- An open embedding of one piece of a covering by two closed pieces is one of the whole off
the second piece. -/
theorem isOpenEmbedding_comp_of_notMem {T U V X : Type} [TopologicalSpace T] [TopologicalSpace U]
    [TopologicalSpace V] [TopologicalSpace X] {u : U → X} {v : V → X}
    (hu : Topology.IsClosedEmbedding u) (hv : IsClosed (range v))
    (hcov : range u ∪ range v = univ) {b : T → U} (hb : Topology.IsOpenEmbedding b)
    (hoff : ∀ z, u (b z) ∉ range v) : Topology.IsOpenEmbedding (u ∘ b) := by
  refine ⟨hu.isEmbedding.comp hb.isEmbedding, ?_⟩
  rw [← isClosed_compl_iff, show (range (u ∘ b))ᶜ = range v ∪ u '' (range b)ᶜ from ?_]
  · exact hv.union (hu.isClosedMap _ hb.isOpen_range.isClosed_compl)
  ext x
  constructor
  · intro hx
    rcases hcov.ge (mem_univ x) with ⟨a, rfl⟩ | h
    · exact Or.inr ⟨a, fun ⟨z, hz⟩ => hx ⟨z, congrArg u hz⟩, rfl⟩
    · exact Or.inl h
  · rintro (h | ⟨a, ha, rfl⟩) ⟨z, hz⟩
    · subst hz
      exact hoff z h
    · exact ha ⟨z, hu.injective hz⟩

/-- Each half of a gluing is the closure of the outside of the other. -/
theorem closure_compl_range_of_agree {U V X S : Type} [TopologicalSpace U] [CompactSpace U]
    [TopologicalSpace V] [TopologicalSpace X] [T2Space X] [TopologicalSpace S] {u : U → X}
    {v : V → X} (hu : Continuous u) (hi : Injective u) (hcov : range u ∪ range v = univ)
    {c : EuclideanHalfSpace 1 × S → U} (hc : Continuous c) (hci : Injective c)
    {c' : EuclideanHalfSpace 1 × S → V}
    (hagree : ∀ a b, u a = v b ↔ ∃ y,
      a = c (Manifold.halfLineMk 0, y) ∧ b = c' (Manifold.halfLineMk 0, y)) :
    closure (range v)ᶜ = range u := by
  refine Signature.closure_compl_eq_range (hu.isClosedEmbedding hi)
    ((union_comm _ _).trans hcov) hc hci fun a => ⟨?_, ?_⟩
  · rintro ⟨b, hb⟩
    obtain ⟨y, hy, -⟩ := (hagree a b).1 hb.symm
    exact ⟨y, hy⟩
  · rintro ⟨y, rfl⟩
    exact ⟨_, ((hagree _ _).2 ⟨y, rfl, rfl⟩).symm⟩

/-- Where an open collar splits over a closed subset of its base between two closed pieces each
of which is the closure of the outside of the other, it lies in the first exactly over that
subset. -/
theorem collar_mem_iff {S X : Type} [TopologicalSpace S] [TopologicalSpace X] {A₁ A₂ : Set X}
    (hA : closure A₂ᶜ = A₁) {γ : EuclideanHalfSpace 1 × S → X} (hγ : IsOpenMap γ)
    {B₁ B₂ : Set S} (hB : IsClosed B₁) (hcov : B₁ ∪ B₂ = univ) {ε : ℝ}
    (h₁ : ∀ t, t.1 0 < ε → ∀ y ∈ B₁, γ (t, y) ∈ A₁)
    (h₂ : ∀ t, t.1 0 < ε → ∀ y ∈ B₂, γ (t, y) ∈ A₂) {t : EuclideanHalfSpace 1}
    (ht : t.1 0 < ε) (y : S) : γ (t, y) ∈ A₁ ↔ y ∈ B₁ := by
  refine ⟨fun h => by_contra fun hy => ?_, h₁ t ht y⟩
  have hO : IsOpen (γ '' ({p | p.1.1 0 < ε} ∩ Prod.snd ⁻¹' B₁ᶜ)) :=
    hγ _ ((isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst)
      continuous_const).inter (hB.isOpen_compl.preimage continuous_snd))
  rw [← hA] at h
  obtain ⟨_, ⟨⟨t', y'⟩, ⟨ht', hy'⟩, rfl⟩, hout⟩ :=
    mem_closure_iff.1 h _ hO ⟨(t, y), ⟨ht, hy⟩, rfl⟩
  exact hout (h₂ t' ht' y' ((hcov.ge (mem_univ y')).resolve_left hy'))

/-- The two-sided collar of a seam lies in the first piece exactly at the non-positive
heights. -/
theorem seamBicollar_mem_range_left_iff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {E' : Type}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} {S : Type} [TopologicalSpace S] [ChartedSpace H' S]
    [IsManifold J ∞ S] {U : Type} [TopologicalSpace U] [ChartedSpace H U] [IsManifold I ∞ U]
    [T2Space U] {V : Type} [TopologicalSpace V] [ChartedSpace H V] [IsManifold I ∞ V] [T2Space V]
    {X : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    {cU : EuclideanHalfSpace 1 × S → U} {cV : EuclideanHalfSpace 1 × S → V}
    {oU : Manifold.Orientation I U} {oV : Manifold.Orientation I V}
    {oX : Manifold.Orientation I X} {u : U → X} {v : V → X}
    (h : IsSeamGluing I J cU cV oU oV oX u v) (hVi : Injective cV) (σ : ℝ) (y : S) :
    seamBicollar cU cV u v (σ, y) ∈ range u ↔ σ ≤ 0 := by
  refine ⟨fun ⟨a, ha⟩ => ?_, fun hσ =>
    ⟨_, (Signature.seamBicollar_of_nonpos_left cU cV u v hσ y).symm⟩⟩
  by_contra hσ
  rw [Signature.seamBicollar_of_nonneg h (not_le.1 hσ).le] at ha
  obtain ⟨y', -, hy'⟩ := (h.2.2.1.2 _ _).1 ha
  exact Signature.notMem_face_of_pos hVi (not_le.1 hσ) y
    ⟨(Manifold.halfLineMk 0, y'), Manifold.halfLineCoord_mk_of_nonneg le_rfl, hy'.symm⟩

/-- The speed of a push along the side of a bordism with corners: negative, and zero exactly on
the boundary of the side. -/
theorem exists_side_speed (M : ClosedOrientedManifold 1) :
    ∃ w : C((BordismB.cylinder M).carrier, ℝ), (∀ s, w s ∈ Icc (-1 : ℝ) 0) ∧
      ∀ s, w s < 0 ↔ s ∉ (𝓡∂ (1 + 1)).boundary (BordismB.cylinder M).carrier := by
  have hu : Continuous fun s => ((cylinderDiffeomorph M s).1 : ℝ) :=
    continuous_subtype_val.comp (continuous_fst.comp (cylinderDiffeomorph M).continuous)
  refine ⟨⟨fun s => -(((cylinderDiffeomorph M s).1 : ℝ) * (1 - (cylinderDiffeomorph M s).1)),
    (hu.mul (continuous_const.sub hu)).neg⟩, fun s => ?_, fun s => ?_⟩
  · have h₀ := (cylinderDiffeomorph M s).1.2
    refine ⟨?_, ?_⟩ <;> simp only [ContinuousMap.coe_mk] <;> nlinarith [h₀.1, h₀.2]
  have h₀ := (cylinderDiffeomorph M s).1.2
  have hmem : s ∈ (𝓡∂ (1 + 1)).boundary (BordismB.cylinder M).carrier ↔
      ((cylinderDiffeomorph M s).1 : ℝ) = 0 ∨ ((cylinderDiffeomorph M s).1 : ℝ) = 1 := by
    rw [(BordismB.cylinder M).boundary_eq]
    constructor
    · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · exact Or.inl ((cylinderInCollar_fst_eq_zero_iff p).2 hp)
      · exact Or.inr ((cylinderOutCollar_fst_eq_one_iff p).2 hp)
    · have hp : (Manifold.halfLineMk 0).1 0 = 0 := Manifold.halfLineCoord_mk_of_nonneg le_rfl
      have hp' : Manifold.halfLineCoord (Manifold.halfLineMk 0) = 0 :=
        Manifold.halfLineCoord_mk_of_nonneg le_rfl
      rintro (h | h)
      · refine Or.inl ⟨(Manifold.halfLineMk 0, (cylinderDiffeomorph M s).2), hp,
          (cylinderDiffeomorph M).injective (Prod.ext (Subtype.ext ?_) rfl)⟩
        exact ((cylinderInCollar_fst_eq_zero_iff _).2 hp').trans h.symm
      · refine Or.inr ⟨(Manifold.halfLineMk 0, (cylinderDiffeomorph M s).2), hp,
          (cylinderDiffeomorph M).injective (Prod.ext (Subtype.ext ?_) rfl)⟩
        exact ((cylinderOutCollar_fst_eq_one_iff _).2 hp').trans h.symm
  rw [hmem, not_or]
  simp only [ContinuousMap.coe_mk, neg_lt_zero]
  constructor
  · intro h
    exact ⟨fun h' => by simp [h'] at h, fun h' => by simp [h'] at h⟩
  · exact fun h => mul_pos (h₀.1.lt_of_ne' h.1) (sub_pos.2 (h₀.2.lt_of_ne h.2))

end BordismPresentation.SignatureLayer

namespace BordismB.CSig

open BordismPresentation BordismPresentation.SignatureLayer
variable {A B : Obj} {f g : Hom A B}

/-- The closure of the outside of the cylinder over the bounding surface of the second end is
pushed off it in the closed-up 3-manifold, keeping it outside. -/
theorem TwoHom.exists_push_off_inclOut (x : TwoHom f g) :
    ∃ Φ : C(unitInterval × x.closed.carrier, x.closed.carrier), (∀ q, Φ (0, q) = q) ∧
      (∀ τ, ∀ q ∈ closure (range x.inclOut)ᶜ, Φ (τ, q) ∈ closure (range x.inclOut)ᶜ) ∧
      ∀ q ∈ closure (range x.inclOut)ᶜ, Φ (1, q) ∉ range x.inclOut := by
  obtain ⟨G, G', P, Q, R, a₁, a₂, b₁, b₂, c, d, j₁, j₂, k₁, k₂, l₁, l₂, n, -, hQ, -, hR, hn,
    -, -, -, hO⟩ := x.isClosedUp
  rw [hO]
  obtain ⟨hG, hG', hk, -, -, ⟨ε₁, hε₁, hsrc⟩, ε₂, hε₂, htgt⟩ := hQ
  obtain ⟨hl, -, ⟨ε₃, hε₃, hlR⟩, -⟩ := hR
  obtain ⟨⟨ck₁, ck₂⟩, ⟨ik₁, ik₂⟩, ⟨kcov, kagree⟩, -⟩ := id hk
  obtain ⟨⟨cl₁, cl₂⟩, ⟨il₁, il₂⟩, ⟨lcov, lagree⟩, -⟩ := id hl
  obtain ⟨⟨cn, cT⟩, ⟨inn, iT⟩, ⟨ncov, nagree⟩, -⟩ := id hn
  have h0 : (Manifold.halfLineMk 0).1 0 = 0 := Manifold.halfLineCoord_mk_of_nonneg le_rfl
  have hmk : ∀ {σ : ℝ}, 0 ≤ σ → (Manifold.halfLineMk σ).1 0 = σ := fun h =>
    Manifold.halfLineCoord_mk_of_nonneg h
  -- the piece of the bordism with corners
  have hj : Topology.IsClosedEmbedding (n ∘ l₂) :=
    (cn.comp cl₂).isClosedEmbedding (inn.comp il₂)
  have hjp := Signature.IsRetractiblePiece.comp (I := (𝓡∂ 1).prod (𝓡∂ (1 + 1)))
    (hn.isRetractiblePiece_left (.of_continuous_injective_isOpenMap
      g.bounding.isLocalDiffeomorph_targetCollar.contMDiff.continuous
      g.bounding.injective_targetCollar g.bounding.isLocalDiffeomorph_targetCollar.isOpenMap)
      fun y => R.boundary_eq.ge (Or.inl (Or.inr ⟨(Manifold.halfLineMk 0, y), h0, rfl⟩)))
    (hl.isRetractiblePiece_right (.of_continuous_injective_isOpenMap
      f.bounding.isLocalDiffeomorph_targetCollar.contMDiff.continuous
      f.bounding.injective_targetCollar f.bounding.isLocalDiffeomorph_targetCollar.isOpenMap)
      fun y => Q.boundary_eq.ge (Or.inl (Or.inl ⟨(Manifold.halfLineMk 0, y), h0, rfl⟩)))
  -- the faces of the bordism with corners
  have hdisj : ∀ p p', Q.sourceCollar p ≠ Q.targetCollar p' := fun p p' h =>
    disjoint_left.1 Q.disjoint_range_sourceCollar_targetCollar ⟨p, rfl⟩ ⟨p', h.symm⟩
  have htR : ∀ y, R.targetCollar (Manifold.halfLineMk 0, y) =
      l₂ (Q.targetCollar (Manifold.halfLineMk 0, y)) := fun y => (hlR _ (h0.trans_lt hε₃)).symm
  have hfaces : ∀ q ∈ ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).boundary Q.carrier,
      (∃ y, q = Q.sourceCollar (Manifold.halfLineMk 0, y)) ∨
        ∃ y, q = Q.targetCollar (Manifold.halfLineMk 0, y) := by
    intro q hq
    rw [Q.boundary_eq] at hq
    rcases hq with (⟨⟨t, y⟩, ht, rfl⟩ | ⟨⟨t, y⟩, ht, rfl⟩) | (⟨⟨t, y⟩, -, rfl⟩ | ⟨⟨t, y⟩, -, rfl⟩)
    · obtain rfl : t = Manifold.halfLineMk 0 := Manifold.halfLine_ext (ht.trans h0.symm)
      exact Or.inl ⟨y, rfl⟩
    · obtain rfl : t = Manifold.halfLineMk 0 := Manifold.halfLine_ext (ht.trans h0.symm)
      exact Or.inr ⟨y, rfl⟩
    · exact isEmptyElim (cylinderDiffeomorph (ClosedOrientedManifold.empty 1) y).2
    · exact isEmptyElim (cylinderDiffeomorph (ClosedOrientedManifold.empty 1) y).2
  have hk₁cl : closure (range k₂)ᶜ = range k₁ := closure_compl_range_of_agree ck₁ ik₁ kcov
    P.isLocalDiffeomorph_outCollar.contMDiff.continuous P.injective_outCollar kagree
  have hk₂cl : closure (range k₁)ᶜ = range k₂ := closure_compl_range_of_agree ck₂ ik₂
    ((union_comm _ _).trans kcov)
    (TwoBordism.cylinder B.bounding.reverse).isLocalDiffeomorph_inCollar.contMDiff.continuous
    (TwoBordism.cylinder B.bounding.reverse).injective_inCollar
    fun a b => eq_comm.trans ((kagree b a).trans (exists_congr fun _ => and_comm))
  -- the closure of the outside
  set C : Set x.closed.carrier :=
    range x.inclTarget ∪ range (n ∘ l₁) ∪ range (n ∘ l₂ ∘ k₁) with hCdef
  set K : Set x.closed.carrier := range (n ∘ l₂ ∘ k₂) with hKdef
  have hCK : closure Kᶜ = C := by
    rw [hKdef, ← comp_assoc, range_comp (n ∘ l₂) k₂, Signature.closure_compl_image hj,
      range_comp n l₂, Signature.closure_compl_image (cn.isClosedEmbedding inn),
      closure_compl_range_of_agree cl₁ il₁ lcov
        f.bounding.isLocalDiffeomorph_targetCollar.contMDiff.continuous
        f.bounding.injective_targetCollar lagree,
      closure_compl_range_of_agree cT iT ((union_comm _ _).trans ncov)
        g.bounding.isLocalDiffeomorph_targetCollar.contMDiff.continuous
        g.bounding.injective_targetCollar
        (fun a b => eq_comm.trans ((nagree b a).trans (exists_congr fun _ => and_comm))),
      hk₁cl, hCdef, ← range_comp n l₁, ← range_comp (n ∘ l₂) k₁, comp_assoc]
  rw [hCK]
  -- the points of the piece in the closure of the outside
  have hCQ : ∀ q, n (l₂ q) ∈ C → q ∈ range k₁ ∨
      (∃ y, q = Q.sourceCollar (Manifold.halfLineMk 0, y)) ∨
        ∃ y, q = Q.targetCollar (Manifold.halfLineMk 0, y) := by
    rintro q ((⟨w, hw⟩ | ⟨p, hp⟩) | ⟨a, ha⟩)
    · obtain ⟨y, hy, -⟩ := (nagree _ _).1 hw.symm
      exact Or.inr (Or.inr ⟨y, il₂ (hy.trans (htR y))⟩)
    · obtain ⟨y, -, hy⟩ := (lagree _ _).1 (inn hp)
      exact Or.inr (Or.inl ⟨y, hy⟩)
    · exact Or.inl ⟨a, il₂ (inn ha)⟩
  have hsrcb : ∀ y, Q.sourceCollar (Manifold.halfLineMk 0, y) ∈
      ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).boundary Q.carrier := fun y =>
    Q.boundary_eq.ge (Or.inl (Or.inl ⟨(Manifold.halfLineMk 0, y), h0, rfl⟩))
  have htgtb : ∀ y, Q.targetCollar (Manifold.halfLineMk 0, y) ∈
      ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).boundary Q.carrier := fun y =>
    Q.boundary_eq.ge (Or.inl (Or.inr ⟨(Manifold.halfLineMk 0, y), h0, rfl⟩))
  -- the push along the side
  have hbQl := Signature.isLocalDiffeomorph_seamBicollar hk P.isLocalDiffeomorph_outCollar
    P.injective_outCollar (TwoBordism.cylinder B.bounding.reverse).isLocalDiffeomorph_inCollar
    (TwoBordism.cylinder B.bounding.reverse).injective_inCollar
  have hbQi := Signature.injective_seamBicollar hk P.injective_outCollar
    (TwoBordism.cylinder B.bounding.reverse).injective_inCollar
  have hkL := fun σ s => seamBicollar_mem_range_left_iff hk
    (TwoBordism.cylinder B.bounding.reverse).injective_inCollar σ s
  have hkR := fun σ s => Signature.seamBicollar_mem_range_right_iff hk P.injective_outCollar σ s
  set bQ : ℝ × (BordismB.cylinder B.manifold).carrier → Q.carrier := seamBicollar P.outCollar
    (TwoBordism.cylinder B.bounding.reverse).inCollar k₁ k₂ with hbQdef
  obtain ⟨w, hw, hw0⟩ := exists_side_speed B.manifold
  have hbd : ∀ σ s, w s < 0 ↔ bQ (σ, s) ∉ ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).boundary Q.carrier :=
    fun σ s => (hw0 s).trans <| not_congr <| by
      refine Iff.trans ?_ ((hbQl (σ, s)).isBoundaryPoint_iff (by simp))
      show _ ↔ (σ, s) ∈ (𝓘(ℝ, ℝ).prod (𝓡∂ (1 + 1))).boundary _
      rw [ModelWithCorners.boundary_of_boundaryless_left]
      exact ⟨fun h => ⟨mem_univ _, h⟩, fun h => h.2⟩
  obtain ⟨Φ₀, hΦ₀0, hΦ₀C, hΦ₀K, hΦ₀1, hΦ₀fix⟩ :=
    exists_push_keeping (hbQl.isLocalHomeomorph.isOpenEmbedding_of_injective hbQi) w hw
      (C := (n ∘ l₂) ⁻¹' C) (K := range k₂) (ε := 1) one_pos
      (fun σ σ' s hle _ hs h => Or.inr (by
        obtain ⟨a, ha⟩ : bQ (σ', s) ∈ range k₁ := (hkL σ' s).2 <| hle.trans <| (hkL σ s).1 <| by
          rcases hCQ _ h with h | ⟨y, hy⟩ | ⟨y, hy⟩
          · exact h
          · exact absurd (hy ▸ hsrcb y) ((hbd σ s).1 hs)
          · exact absurd (hy ▸ htgtb y) ((hbd σ s).1 hs)
        exact ⟨a, congrArg (n ∘ l₂) ha⟩))
      (fun σ σ' s hle _ _ h => (hkR σ s).2 (((hkR σ' s).1 h).trans hle))
      fun σ s hσ _ h => (not_le.2 hσ) ((hkR σ s).1 h)
  obtain ⟨Φ₁, hΦ₁j, hΦ₁out⟩ := exists_extend_of_fixed hj Φ₀ fun τ q hq =>
    hΦ₀fix τ q fun σ s hs e => (hbd σ s).1 hs (e ▸ hjp.2.1.le (Or.inl hq))
  have hΦ₁0 : ∀ p, Φ₁ (0, p) = p := fun p => by
    by_cases hp : p ∈ range (n ∘ l₂)
    · obtain ⟨q, rfl⟩ := hp
      rw [hΦ₁j, hΦ₀0]
    · exact hΦ₁out 0 p hp
  have hΦ₁C : ∀ τ, ∀ p ∈ C, Φ₁ (τ, p) ∈ C := fun τ p hp => by
    by_cases h : p ∈ range (n ∘ l₂)
    · obtain ⟨q, rfl⟩ := h
      rw [hΦ₁j]
      exact hΦ₀C τ q hp
    · rwa [hΦ₁out τ p h]
  have hΦ₁K : ∀ τ p, p ∉ K → Φ₁ (τ, p) ∉ K := fun τ p hp => by
    by_cases h : p ∈ range (n ∘ l₂)
    · obtain ⟨q, rfl⟩ := h
      rw [hΦ₁j]
      rintro ⟨z, hz⟩
      exact hΦ₀K τ q (fun ⟨z', hz'⟩ => hp ⟨z', congrArg (n ∘ l₂) hz'⟩)
        ⟨z, hj.injective hz⟩
    · rwa [hΦ₁out τ p h]
  -- the collars at the ends lie in the two halves over the two halves of their bases
  have hclc : IsClosed (range c) ∧ IsClosed (range d) ∧ IsClosed (range f.inclOut) ∧
      IsClosed (range g.inclOut) := ⟨(isCompact_range hG.continuous_left).isClosed,
    (isCompact_range hG'.continuous_left).isClosed,
    (isCompact_range hG.continuous_right).isClosed,
    (isCompact_range hG'.continuous_right).isClosed⟩
  have hS₁ := fun (t : EuclideanHalfSpace 1) (ht : t.1 0 < ε₁) y => collar_mem_iff hk₁cl
    Q.isLocalDiffeomorph_sourceCollar.isOpenMap hclc.1 hG.range_union
    (fun t ht => by rintro _ ⟨p, rfl⟩; exact ⟨_, (hsrc t ht).1 p⟩)
    (fun t ht => by rintro _ ⟨p, rfl⟩; exact ⟨_, (hsrc t ht).2 p⟩) ht y
  have hS₂ := fun (t : EuclideanHalfSpace 1) (ht : t.1 0 < ε₁) y => collar_mem_iff hk₂cl
    Q.isLocalDiffeomorph_sourceCollar.isOpenMap hclc.2.2.1
    ((union_comm _ _).trans hG.range_union)
    (fun t ht => by rintro _ ⟨p, rfl⟩; exact ⟨_, (hsrc t ht).2 p⟩)
    (fun t ht => by rintro _ ⟨p, rfl⟩; exact ⟨_, (hsrc t ht).1 p⟩) ht y
  have hT₁ := fun (t : EuclideanHalfSpace 1) (ht : t.1 0 < ε₂) y => collar_mem_iff hk₁cl
    Q.isLocalDiffeomorph_targetCollar.isOpenMap hclc.2.1 hG'.range_union
    (fun t ht => by rintro _ ⟨p, rfl⟩; exact ⟨_, (htgt t ht).1 p⟩)
    (fun t ht => by rintro _ ⟨p, rfl⟩; exact ⟨_, (htgt t ht).2 p⟩) ht y
  have hT₂ := fun (t : EuclideanHalfSpace 1) (ht : t.1 0 < ε₂) y => collar_mem_iff hk₂cl
    Q.isLocalDiffeomorph_targetCollar.isOpenMap hclc.2.2.2
    ((union_comm _ _).trans hG'.range_union)
    (fun t ht => by rintro _ ⟨p, rfl⟩; exact ⟨_, (htgt t ht).2 p⟩)
    (fun t ht => by rintro _ ⟨p, rfl⟩; exact ⟨_, (htgt t ht).1 p⟩) ht y
  -- the push along the seam of the source
  have hbR := Signature.isOpenEmbedding_seamBicollar_of_isSeamGluing hl
    f.bounding.isLocalDiffeomorph_targetCollar f.bounding.injective_targetCollar
    Q.isLocalDiffeomorph_sourceCollar Q.injective_sourceCollar
  have hlR' := fun σ y => Signature.seamBicollar_mem_range_right_iff hl
    f.bounding.injective_targetCollar σ y
  set bR : ℝ × f.closed.carrier → R.carrier :=
    seamBicollar f.bounding.targetCollar Q.sourceCollar l₁ l₂ with hbRdef
  have hbRsrc : ∀ {σ : ℝ}, 0 ≤ σ → ∀ y,
      bR (σ, y) = l₂ (Q.sourceCollar (Manifold.halfLineMk σ, y)) :=
    fun h y => Signature.seamBicollar_of_nonneg hl h y
  have hbRoff : ∀ z y, bR z ≠ l₂ (Q.targetCollar (Manifold.halfLineMk 0, y)) := by
    rintro ⟨σ, y⟩ y' e
    rw [hbRsrc ((hlR' σ y).1 ⟨_, e.symm⟩)] at e
    exact hdisj _ _ (il₂ e)
  have hbf : Topology.IsOpenEmbedding (n ∘ bR) := isOpenEmbedding_comp_of_notMem
    (cn.isClosedEmbedding inn) (isCompact_range cT).isClosed ncov hbR fun z ⟨w, hw⟩ => by
      obtain ⟨y, hy, -⟩ := (nagree _ _).1 hw.symm
      exact hbRoff z y (hy.trans (htR y))
  obtain ⟨Φ₂, hΦ₂0, hΦ₂C, hΦ₂K, hΦ₂1, hΦ₂fix⟩ := exists_push_keeping hbf
    (ContinuousMap.const _ (-1)) (fun _ => ⟨le_rfl, by norm_num⟩) (C := C) (K := K) hε₁
    (fun σ σ' y hle hσ _ h => by
      rcases le_or_gt σ' 0 with hσ' | hσ'
      · exact Or.inl (Or.inr ⟨_, congrArg n
          (Signature.seamBicollar_of_nonpos_left _ _ _ _ hσ' y).symm⟩)
      have h0σ := hσ'.trans_le hle
      have ht : (Manifold.halfLineMk σ).1 0 < ε₁ := by rwa [hmk h0σ.le]
      have ht' : (Manifold.halfLineMk σ').1 0 < ε₁ := by rw [hmk hσ'.le]; linarith
      rw [comp_apply, hbRsrc h0σ.le] at h
      rcases hCQ _ h with h | ⟨y', hy'⟩ | ⟨y', hy'⟩
      · obtain ⟨a, ha⟩ := (hS₁ _ ht' y).2 ((hS₁ _ ht y).1 h)
        exact Or.inr ⟨a, by rw [comp_apply, comp_apply, ha, comp_apply, hbRsrc hσ'.le]⟩
      · have := congrArg (fun r => r.1 0) (congrArg Subtype.val
          (congrArg Prod.fst (Q.injective_sourceCollar hy')))
        simp only [hmk h0σ.le, h0] at this
        exact absurd this h0σ.ne'
      · exact absurd hy' (hdisj _ _))
    (fun σ σ' y hle hσ _ ⟨z, hz⟩ => by
      have h0σ' := (hlR' σ' y).1 ⟨_, inn hz⟩
      have ht : (Manifold.halfLineMk σ).1 0 < ε₁ := by rwa [hmk (h0σ'.trans hle)]
      have ht' : (Manifold.halfLineMk σ').1 0 < ε₁ := by rw [hmk h0σ']; linarith
      simp only [comp_apply, hbRsrc h0σ'] at hz
      obtain ⟨a, ha⟩ := (hS₂ _ ht y).2 ((hS₂ _ ht' y).1 ⟨z, il₂ (inn hz)⟩)
      exact ⟨a, by rw [comp_apply, comp_apply, ha, comp_apply, hbRsrc (h0σ'.trans hle)]⟩)
    fun σ y hσ _ ⟨z, hz⟩ => not_le.2 hσ ((hlR' σ y).1 ⟨_, inn hz⟩)
  -- the push along the seam of the target
  set bT : ℝ × g.closed.carrier → x.closed.carrier := fun p =>
    seamBicollar R.targetCollar g.bounding.targetCollar n x.inclTarget (-p.1, p.2) with hbTdef
  have hbT : Topology.IsOpenEmbedding bT :=
    (Signature.isOpenEmbedding_seamBicollar_of_isSeamGluing hn R.isLocalDiffeomorph_targetCollar
      R.injective_targetCollar g.bounding.isLocalDiffeomorph_targetCollar
      g.bounding.injective_targetCollar).comp
      ((Homeomorph.neg ℝ).prodCongr (Homeomorph.refl g.closed.carrier)).isOpenEmbedding
  have hbTn : ∀ {σ : ℝ} {y}, bT (σ, y) ∈ range n → 0 ≤ σ := fun h => neg_nonpos.1
    ((seamBicollar_mem_range_left_iff hn g.bounding.injective_targetCollar _ _).1 h)
  have hbTR : ∀ {σ : ℝ}, 0 ≤ σ → σ < ε₃ → ∀ y,
      bT (σ, y) = n (l₂ (Q.targetCollar (Manifold.halfLineMk σ, y))) := fun {σ} h h' y => by
    show seamBicollar R.targetCollar g.bounding.targetCollar n x.inclTarget (-σ, y) = _
    rw [Signature.seamBicollar_of_nonpos_left _ _ _ _ (neg_nonpos.2 h), neg_neg,
      hlR _ (by rwa [hmk h])]
  obtain ⟨Φ₃, hΦ₃0, hΦ₃C, hΦ₃K, hΦ₃1, -⟩ := exists_push_keeping hbT
    (ContinuousMap.const _ (-1)) (fun _ => ⟨le_rfl, by norm_num⟩) (C := C) (K := K)
    (lt_min hε₂ hε₃)
    (fun σ σ' y hle hσ _ h => by
      rcases le_or_gt σ' 0 with hσ' | hσ'
      · exact Or.inl (Or.inl ((Signature.seamBicollar_mem_range_right_iff hn
          R.injective_targetCollar _ y).2 (neg_nonneg.2 hσ')))
      have h0σ := hσ'.trans_le hle
      obtain ⟨hσ₂, hσ₃⟩ := lt_min_iff.1 hσ
      have ht : (Manifold.halfLineMk σ).1 0 < ε₂ := by rwa [hmk h0σ.le]
      have ht' : (Manifold.halfLineMk σ').1 0 < ε₂ := by rw [hmk hσ'.le]; linarith
      rw [hbTR h0σ.le hσ₃] at h
      rcases hCQ _ h with h | ⟨y', hy'⟩ | ⟨y', hy'⟩
      · obtain ⟨a, ha⟩ := (hT₁ _ ht' y).2 ((hT₁ _ ht y).1 h)
        exact Or.inr ⟨a, by rw [comp_apply, comp_apply, ha, hbTR hσ'.le (by linarith)]⟩
      · exact absurd hy'.symm (hdisj _ _)
      · have := congrArg (fun r => r.1 0) (congrArg Subtype.val
          (congrArg Prod.fst (Q.injective_targetCollar hy')))
        simp only [hmk h0σ.le, h0] at this
        exact absurd this h0σ.ne')
    (fun σ σ' y hle hσ _ ⟨z, hz⟩ => by
      have h0σ' := hbTn ⟨_, hz⟩
      obtain ⟨hσ₂, hσ₃⟩ := lt_min_iff.1 hσ
      have ht : (Manifold.halfLineMk σ).1 0 < ε₂ := by rwa [hmk (h0σ'.trans hle)]
      have ht' : (Manifold.halfLineMk σ').1 0 < ε₂ := by rw [hmk h0σ']; linarith
      rw [hbTR h0σ' (by linarith)] at hz
      obtain ⟨a, ha⟩ := (hT₂ _ ht y).2 ((hT₂ _ ht' y).1 ⟨z, il₂ (inn hz)⟩)
      exact ⟨a, by rw [comp_apply, comp_apply, ha, hbTR (h0σ'.trans hle) hσ₃]⟩)
    fun σ y hσ _ ⟨z, hz⟩ => not_le.2 hσ (hbTn ⟨_, hz⟩)
  -- the three pushes one after the other
  refine ⟨⟨fun p => Φ₃ (p.1, Φ₂ (p.1, Φ₁ p)), by fun_prop⟩,
    fun p => by simp [hΦ₁0, hΦ₂0, hΦ₃0],
    fun τ p hp => hΦ₃C τ _ (hΦ₂C τ _ (hΦ₁C τ p hp)), fun p hp h => ?_⟩
  have h₂ : Φ₂ (1, Φ₁ (1, p)) ∈ K := by_contra fun h' => hΦ₃K 1 _ h' h
  have h₁ : Φ₁ (1, p) ∈ K := by_contra fun h' => hΦ₂K 1 _ h' h₂
  obtain ⟨z, rfl⟩ : p ∈ K := by_contra fun h' => hΦ₁K 1 _ h' h₁
  have hb : k₂ z ∈ ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).boundary Q.carrier := by
    rcases hCQ _ hp with ⟨a, ha⟩ | ⟨y, hy⟩ | ⟨y, hy⟩
    · obtain ⟨s, hs, -⟩ := (kagree a z).1 ha
      have hbs : bQ (0, s) = k₂ z := by
        rw [hbQdef, Signature.seamBicollar_of_nonpos_left _ _ _ _ le_rfl, neg_zero, ← hs, ha]
      by_contra hb
      refine hΦ₀1 s ((hbd 0 s).2 (hbs ▸ hb)) ?_
      obtain ⟨z', hz'⟩ := h₁
      exact ⟨z', hj.injective (hz'.trans ((hΦ₁j 1 (k₂ z)).trans (by rw [hbs])))⟩
    · exact hy ▸ hsrcb y
    · exact hy ▸ htgtb y
  have e₁ : Φ₁ (1, n (l₂ (k₂ z))) = n (l₂ (k₂ z)) := (hΦ₁j 1 (k₂ z)).trans
    (congrArg (n ∘ l₂) (hΦ₀fix 1 _ fun σ s hs e => (hbd σ s).1 hs (e ▸ hb)))
  rcases hfaces _ hb with ⟨y, hy⟩ | ⟨y, hy⟩
  · refine hΦ₂1 y (by norm_num) ?_
    rwa [comp_apply, hbRsrc le_rfl, ← hy, ← e₁]
  · have e₂ : Φ₂ (1, n (l₂ (k₂ z))) = n (l₂ (k₂ z)) := hΦ₂fix 1 _ fun σ s _ e =>
      hbRoff (σ, s) y ((inn e).symm.trans (congrArg l₂ hy))
    refine hΦ₃1 y (by norm_num) ?_
    rw [hbTR le_rfl hε₃, ← hy, ← e₂, ← e₁]
    exact h

end BordismB.CSig

end
