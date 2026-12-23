/-
The decorated dual of a family of functions on a glued bordism.
-/
import Canon.Lemmas.Bordism.GluingDomains
import Canon.Lemmas.DefectTQFT.SmoothBord.SmoothedDual
import Canon.Lemmas.OrientedStratified.GluingRecognition

/-!
# Duals of families on glued bordisms

Let a bordism be glued from two others, and let functions on it be such that the largest ones on
each part are given functions. Then their dual is glued from the duals of the parts.

## Main results

* `BordismB.IsTransverseFamily.exists_isEquiv_dual`: the inclusions of the parts give an equivalence
  from the glued duals.
* `BordismB.IsTransverseFamily.dual_comp_dual`: the dual is the composite of the duals of the parts.
* `DefectTQFT.SmoothedBordism.dual_comp_dual`: the same for smoothed coordinates.
-/

open Set Filter Topology MaximalAtlas Manifold OrientedStratified CategoryTheory
open scoped Manifold ContDiff

noncomputable section

universe u v v₁ v₂ w w₁ w₂

namespace OrientedStratified

variable {m : ℕ} {X P : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X]
  {o : Manifold.Orientation (𝓡∂ (m + 1)) X} [TopologicalSpace P] [T2Space P]
  [SecondCountableTopology P] [ChartedSpace (EuclideanSpace ℝ (Fin m)) P] [IsManifold (𝓡 m) ∞ P]
  {oP : Manifold.Orientation (𝓡 m) P} {V : Type v} [Fintype V] [LinearOrder V] {l : X → V → ℝ}
  {hl : ∀ x, IsTransverseAt (ofOrientation (innerOrientation o)) (fun x => l (innerVal x)) x}
  {W : Type w} [Fintype W] [LinearOrder W] {k : P → W → ℝ}

/-- A product with the line inside a bordism, along which the largest functions do not depend on the
line, is a joined collar of the strata. -/
theorem IsCollared.isOrientedIsoAt_expLine {s : ℤˣ} {M N : Closed.{0} m}
    {c : M.carrier × (Ici 0 : Set ℝ) → X} {d : N.carrier × (Ici 0 : Set ℝ) → X}
    (h : IsCollared (.ofLargest s _ _ hl) innerVal c d)
    (hk : ∀ x, IsTransverseAt (ofOrientation oP) k x) {f : P × ℝ → X} {p : P × ℝ}
    (hf : IsLocalDiffeomorphAt ((𝓡 m).prod 𝓘(ℝ, ℝ)) (𝓡∂ (m + 1)) ∞ f p)
    (ho : (oP.prod lineOrientation).PreservesAt o f p)
    (hkl : KeepsLargest (fun r : P × ℝ => k r.1) l f p) :
    ((Stratification.ofLargest s _ k hk).prodHalf.comap Gluing.expLine
      (Gluing.isOpenEmbedding_expLine _)).IsOrientedIsoAt h.strat f p := by
  obtain ⟨φ, he, hd, hφ⟩ := exists_lift_innerVal hf ((hf.isInteriorPoint_iff (by simp)).1
    BoundarylessManifold.isInteriorPoint) ho
  obtain ⟨e, h1, h2, μ, h3⟩ := hkl
  have h4 : KeepsLargest (fun r : P × ℝ => k r.1) (fun x => l (innerVal x)) φ p :=
    ⟨e, h1, (congrArg (fun z => largest (l z)) he.self_of_nhds).trans h2, μ, by
      filter_upwards [he, h3] with q hq hq'
      rwa [show innerVal (φ q) = f q from hq]⟩
  let ψ (q : P × ℝ) : P × (univ : Set ℝ) := (q.1, ⟨q.2, trivial⟩)
  have h5 := Stratification.IsOrientedIsoAt.of_comp_left (φ := ψ)
    (Stratification.isOrientedIsoAt_expHalf (.ofLargest s _ k hk) (ψ p))
    (Stratification.isOrientedIsoAt_comap _ Gluing.expLine (Gluing.isOpenEmbedding_expLine _) p)
    (by fun_prop)
  exact (h5.comp ((isOrientedIsoAt_prodLine hk hl (q := ψ p) hd hφ h4).toHalf.comp
    (h.isOrientedIsoAt (φ p)))).congr he.symm

end OrientedStratified

namespace DefectTQFT

variable {m : ℕ} {L : Fin (m + 2) → Type u} {A : DualLabels L}
  {F : (adjacencyLevel.{u} (m + 1)).Maps L}

section Labels

open Gluing

variable {M N P : DecoratedClosed F}

/-- If `A` gives the labels of two bordisms, then it gives those of the glued one. -/
theorem DecoratedBord.label_comp {W : DecoratedBord M N} {V : DecoratedBord N P}
    (hN : ∀ y, N.label y = A.labelAt N.strat y) (hW : ∀ x, W.label x = A.labelAt W.strat x)
    (hV : ∀ x, V.label x = A.labelAt V.strat x) (x : (W.comp V).carrier) :
    (W.comp V).label x = A.labelAt (W.comp V).strat x := by
  have hs (y : N.carrier) :
      N.label y = A.labelAt (W.comp V).strat (seam W.toBord V.toBord (y, 0)) := by
    rw [hN]
    exact ((A.labelAt_prodHalf fun _ => id).symm.trans (A.labelAt_eq
      (Stratification.isOrientedIsoAt_comap N.strat.prodHalf expLine (isOpenEmbedding_expLine _)
        (y, 0)).2)).trans (A.labelAt_eq (isOrientedIsoAt_incl W.toBord V.toBord 1 (y, 0)).2).symm
  rcases GluedSpace.exists_inl_or_inr x with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · by_cases hx : x ∈ range (outEnd W.toBord)
    · obtain ⟨y, rfl⟩ := hx
      exact (W.label_out _).trans ((hs y).trans (by rw [seam_zero]))
    · exact (hW x).trans (A.labelAt_eq (isOrientedIsoAt_inl _ _ x hx).2).symm
  · by_cases hx : x ∈ range (inEnd V.toBord)
    · obtain ⟨y, rfl⟩ := hx
      exact (V.label_in _).trans ((hs y).trans (by rw [seam_zero, GluedSpace.inl_seam]))
    · exact (hV x).trans (A.labelAt_eq (isOrientedIsoAt_inr _ _ x hx).2).symm

/-- If `A` gives the labels of two bordisms, then an equivalence of the stratified bordisms is one
of the decorated ones. -/
theorem DecoratedBord.toHom_eq_of_isEquiv {W V : DecoratedBord M N}
    (hW : ∀ x, W.label x = A.labelAt W.strat x) (hV : ∀ x, V.label x = A.labelAt V.strat x)
    {e : W.carrier ≃ₜ V.carrier} (he : Bord.IsEquiv W.toBord V.toBord e) : W.toHom = V.toHom :=
  toHom_eq_toHom_iff.2 ⟨e, he, fun x => (hV _).trans ((A.labelAt_eq (he.1 x)).trans (hW x).symm)⟩

end Labels

end DefectTQFT

namespace BordismB

open DefectTQFT

variable {m : ℕ} {X Y Z : ClosedOrientedManifold m} {W₁ : BordismB X Y} {W₂ : BordismB Y Z}
  {W : BordismB X Z} {j₁ : W₁.carrier → W.carrier} {j₂ : W₂.carrier → W.carrier}
  {I : Type v₁} {J : Type v} {K : Type v₂} [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J]
  [Fintype K] [LinearOrder K] {a : X.carrier → I → ℝ} {b : Y.carrier → J → ℝ}
  {c : Z.carrier → K → ℝ}
  {V₁ : Type w₁} {V₂ : Type w₂} {V : Type w} [Fintype V₁] [LinearOrder V₁] [Fintype V₂]
  [LinearOrder V₂] [Fintype V] [LinearOrder V] {k₁ : W₁.carrier → V₁ → ℝ} {k₂ : W₂.carrier → V₂ → ℝ}
  {l : W.carrier → V → ℝ}

variable {L : Fin (m + 2) → Type u} {A : DualLabels L}
  {F : (adjacencyLevel.{u} (m + 1)).Maps L} (hA : A.HasDualModels F)
  (ha : ∀ x, IsTransverseAt (ofOrientation (endOrientation X.orientation)) a x)
  (hb : ∀ x, IsTransverseAt (ofOrientation (endOrientation Y.orientation)) b x)
  (hc : ∀ x, IsTransverseAt (ofOrientation (endOrientation Z.orientation)) c x)

/-- Let the inclusions of two bordisms into a glued one and the joined collar of their common end
keep the largest functions. Then the dual of the glued bordism is glued from the duals of the
parts. -/
theorem IsTransverseFamily.exists_isEquiv_dual (hG : IsGluing W₁ W₂ W j₁ j₂)
    (h₁ : W₁.IsTransverseFamily a b k₁) (h₂ : W₂.IsTransverseFamily b c k₂)
    (h : W.IsTransverseFamily a c l)
    (hkl₁ : ∀ x ∈ (𝓡∂ (m + 1)).interior W₁.carrier, KeepsLargest k₁ l j₁ x)
    (hkl₂ : ∀ x ∈ (𝓡∂ (m + 1)).interior W₂.carrier, KeepsLargest k₂ l j₂ x)
    (hbl : ∀ y, KeepsLargest (fun r : Y.carrier × ℝ => b r.1) l
      (fun q => bicollar W₁ W₂ j₁ j₂ q.swap) (y, 0)) :
    ∃ e, Bord.IsEquiv ((h₁.dual hA ha hb).comp (h₂.dual hA hb hc)).toBord
      (h.dual hA ha hc).toBord e ∧ (∀ x, e (GluedSpace.inl _ _ x) = j₁ x) ∧
        ∀ x, e (GluedSpace.inr _ _ x) = j₂ x := by
  obtain ⟨hδ₁, hc₁⟩ := (h₁.exists_isCollared ((-1) ^ m) ha hb).choose_spec
  obtain ⟨hδ₂, hc₂⟩ := (h₂.exists_isCollared ((-1) ^ m) hb hc).choose_spec
  obtain ⟨hδ, hc₀⟩ := (h.exists_isCollared ((-1) ^ m) ha hc).choose_spec
  have hseam (y : Y.carrier) := by
    have hs : IsLocalDiffeomorphAt ((𝓡 m).prod 𝓘(ℝ)) (𝓘(ℝ).prod (𝓡 m)) ∞
        (Prod.swap : Y.carrier × ℝ → ℝ × Y.carrier) (y, 0) :=
      (Diffeomorph.prodComm (𝓡 m) 𝓘(ℝ) Y.carrier ℝ ∞).isLocalDiffeomorph (y, 0)
    have hβ := hG.isLocalDiffeomorphAt_bicollar y
    exact hc₀.isOrientedIsoAt_expLine hb (hs.comp _ _ hβ) (Orientation.PreservesAt.comp
      (f := Prod.swap) (hG.preservesAt_bicollar y) (preserves_swap_endOrientation _ (y, 0))
      (hβ.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))) (hbl y)
  refine Bord.exists_isEquiv_comp (W₁ := (h₁.dual hA ha hb).toBord)
    (W₂ := (h₂.dual hA hb hc).toBord) (V := (h.dual hA ha hc).toBord) hG.continuous_left
    hG.continuous_right hG.injective_left hG.injective_right
    (fun x => hG.range_union.ge (mem_univ x)) (fun x y => ?_) (fun x hx => ?_) (fun x hx => ?_)
    (c := fun q => bicollar W₁ W₂ j₁ j₂ q.swap) (fun y => (hseam y).2) (fun y => ?_) (fun y => ?_)
    ?_ ?_
  · refine (hG.eq_iff x y).trans (exists_congr fun z => ?_)
    rw [← lowCollar_zero (c := W₁.outCollar) hδ₁ z, ← lowCollar_zero (c := W₂.inCollar) hδ₂ z]
    exact Iff.rfl
  · have hx' := range_innerVal.le (hc₁.interior_strat.le hx)
    have hx₁ : x ∉ W₁.outCollar '' {p | p.1.1 0 = 0} := fun h' =>
      ModelWithCorners.compl_interior.ge (W₁.boundary_eq.ge (Or.inr h')) hx'
    exact (h₁.isIsoAt_dual hA ha hb ha hc h hx' (hG.isLocalDiffeomorphAt_left x hx₁)
      (hG.preservesAt_left x hx₁) (hkl₁ x hx')).1.2
  · have hx' := range_innerVal.le (hc₂.interior_strat.le hx)
    have hx₂ : x ∉ W₂.inCollar '' {p | p.1.1 0 = 0} := fun h' =>
      ModelWithCorners.compl_interior.ge (W₂.boundary_eq.ge (Or.inl h')) hx'
    exact (h₂.isIsoAt_dual hA hb hc ha hc h hx' (hG.isLocalDiffeomorphAt_right x hx₂)
      (hG.preservesAt_right x hx₂) (hkl₂ x hx')).1.2
  · filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds
      (neg_lt_zero.2 (div_pos hδ₁ four_pos))] with q hq h0
    exact (IsGluing.bicollar_of_nonpos h0 q.1).trans (congrArg j₁ (lowCollar_of_le
      (p := (q.1, ⟨-q.2, neg_nonneg.2 h0⟩)) hδ₁ (neg_lt.1 hq).le).symm)
  · filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds
      (div_pos hδ₂ four_pos)] with q hq h0
    exact (hG.bicollar_of_nonneg h0 q.1).trans (congrArg j₂ (lowCollar_of_le
      (p := (q.1, ⟨q.2, h0⟩)) hδ₂ (le_of_lt hq)).symm)
  · obtain ⟨ε, hε, he⟩ := hG.exists_inCollar
    refine ⟨_, lt_min hε (lt_min (div_pos hδ₁ four_pos) (div_pos hδ four_pos)), fun p hp => ?_⟩
    obtain ⟨h1, h2, h3⟩ := lt_min_iff.1 hp |>.imp_right lt_min_iff.1
    exact (congrArg j₁ (lowCollar_of_le hδ₁ h2.le)).trans ((he _
      ((halfLineCoord_mk_of_nonneg p.2.2).trans_lt h1)).trans (lowCollar_of_le hδ h3.le).symm)
  · obtain ⟨ε, hε, he⟩ := hG.exists_outCollar
    refine ⟨_, lt_min hε (lt_min (div_pos hδ₂ four_pos) (div_pos hδ four_pos)), fun p hp => ?_⟩
    obtain ⟨h1, h2, h3⟩ := lt_min_iff.1 hp |>.imp_right lt_min_iff.1
    exact (congrArg j₂ (lowCollar_of_le hδ₂ h2.le)).trans ((he _
      ((halfLineCoord_mk_of_nonneg p.2.2).trans_lt h1)).trans (lowCollar_of_le hδ h3.le).symm)

omit [Fintype I] [Fintype K] in
/-- If functions on a glued bordism are on both parts given ones, extended by zero, then the joined
collar keeps the largest functions. -/
theorem IsGluing.keepsLargest_bicollar (hG : IsGluing W₁ W₂ W j₁ j₂)
    (h₁ : W₁.IsTransverseFamily a b k₁) (h₂ : W₂.IsTransverseFamily b c k₂) {g₁ : V₁ → V}
    {g₂ : V₂ → V} (hg₁ : StrictMono g₁) (hg₂ : StrictMono g₂)
    (hl₁ : ∀ x, l (j₁ x) = Function.extend g₁ (k₁ x) 0)
    (hl₂ : ∀ x, l (j₂ x) = Function.extend g₂ (k₂ x) 0) (y : Y.carrier) :
    KeepsLargest (fun r : Y.carrier × ℝ => b r.1) l (fun q => bicollar W₁ W₂ j₁ j₂ q.swap)
      (y, 0) := by
  obtain ⟨e₁, he₁, δ₁, hδ₁, hb₁⟩ := h₁.exists_outCollar
  obtain ⟨e₂, he₂, δ₂, hδ₂, hb₂⟩ := h₂.exists_inCollar
  have hm₁ := hg₁.comp he₁
  have hm₂ := hg₂.comp he₂
  have hn (q : Y.carrier × ℝ) (h0 : q.2 ≤ 0) (hq : -δ₁ < q.2) :
      l (bicollar W₁ W₂ j₁ j₂ q.swap) = Function.extend (g₁ ∘ e₁) (b q.1) 0 := by
    refine (congrArg l (IsGluing.bicollar_of_nonpos h0 q.1)).trans ((hl₁ _).trans ?_)
    rw [hb₁ _ ((halfLineCoord_mk_of_nonneg (neg_nonneg.2 h0)).trans_lt (neg_lt.1 hq)),
      he₁.injective.extend_comp hg₁.injective]
    rfl
  have hp (q : Y.carrier × ℝ) (h0 : 0 ≤ q.2) (hq : q.2 < δ₂) :
      l (bicollar W₁ W₂ j₁ j₂ q.swap) = Function.extend (g₂ ∘ e₂) (b q.1) 0 := by
    refine (congrArg l (hG.bicollar_of_nonneg h0 q.1)).trans ((hl₂ _).trans ?_)
    rw [hb₂ _ ((halfLineCoord_mk_of_nonneg h0).trans_lt hq),
      he₂.injective.extend_comp hg₂.injective]
    rfl
  have hl := (congrArg largest (hn (y, 0) le_rfl (neg_lt_zero.2 hδ₁))).trans
    (largest_extend hm₁.injective (h₁.exists_pos_out y))
  have hl' := (congrArg largest (hp (y, 0) le_rfl hδ₂)).trans
    (largest_extend hm₂.injective (h₁.exists_pos_out y))
  have hr (f : J → V) : range (fun v : largest (b y) => f v) = (largest (b y)).image f := by
    rw [Finset.coe_image, image_eq_range]
    rfl
  have he (v) (hv : v ∈ largest (b y)) : g₂ (e₂ v) = g₁ (e₁ v) :=
    congrFun ((StrictMono.range_inj (hm₂.comp (Subtype.strictMono_coe _))
      (hm₁.comp (Subtype.strictMono_coe _))).1 ((hr (g₂ ∘ e₂)).trans
        ((congrArg _ (hl'.symm.trans hl)).trans (hr (g₁ ∘ e₁)).symm))) ⟨v, hv⟩
  refine ⟨g₁ ∘ e₁, hm₁.strictMonoOn _, hl, 1, ?_⟩
  filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds (neg_lt_zero.2 hδ₁),
    (isOpen_lt continuous_snd continuous_const).mem_nhds hδ₂] with q hq hq'
  refine ⟨continuousAt_const, one_pos, fun v hv w hw => ?_⟩
  rcases le_total q.2 0 with h0 | h0
  · rw [hn q h0 hq, hm₁.injective.extend_apply, hm₁.injective.extend_apply]
    exact (one_mul _).symm
  · rw [hp q h0 hq', Function.comp_apply, Function.comp_apply, ← he v hv, ← he w hw,
      ← Function.comp_apply (f := g₂), ← Function.comp_apply (f := g₂),
      hm₂.injective.extend_apply, hm₂.injective.extend_apply]
    exact (one_mul _).symm

/-- **Gluing of duals.** If functions on a glued bordism are on both parts given ones, extended by
zero, then their dual is the composite of the duals of the parts. -/
theorem IsTransverseFamily.dual_comp_dual (hG : IsGluing W₁ W₂ W j₁ j₂)
    (h₁ : W₁.IsTransverseFamily a b k₁) (h₂ : W₂.IsTransverseFamily b c k₂)
    (h : W.IsTransverseFamily a c l) {g₁ : V₁ → V} {g₂ : V₂ → V} (hg₁ : StrictMono g₁)
    (hg₂ : StrictMono g₂) (hl₁ : ∀ x, l (j₁ x) = Function.extend g₁ (k₁ x) 0)
    (hl₂ : ∀ x, l (j₂ x) = Function.extend g₂ (k₂ x) 0) (hk₁ : ∀ x, ∃ v, 0 < k₁ x v)
    (hk₂ : ∀ x, ∃ v, 0 < k₂ x v) :
    (h₁.dual hA ha hb).toHom ≫ (h₂.dual hA hb hc).toHom = (h.dual hA ha hc).toHom :=
  let ⟨_, he, _⟩ := h₁.exists_isEquiv_dual hA ha hb hc hG h₂ h
    (fun x _ => keepsLargest_of_extend hg₁ (hk₁ x) (.of_forall hl₁))
    (fun x _ => keepsLargest_of_extend hg₂ (hk₂ x) (.of_forall hl₂))
    (hG.keepsLargest_bicollar h₁ h₂ hg₁ hg₂ hl₁ hl₂)
  DecoratedBord.toHom_eq_of_isEquiv (DecoratedBord.label_comp (fun _ => rfl) (fun _ => rfl)
    fun _ => rfl) (fun _ => rfl) he

/-- If smoothed coordinates on a glued bordism are on both parts given ones, extended by zero, then
their dual is the composite of the duals of the parts. -/
theorem _root_.DefectTQFT.SmoothedBordism.dual_comp_dual {s : SmoothedTriangulation X}
    {t : SmoothedTriangulation Y} {r : SmoothedTriangulation Z} (hG : IsGluing W₁ W₂ W j₁ j₂)
    (u₁ : SmoothedBordism W₁ s t) (u₂ : SmoothedBordism W₂ t r) (u : SmoothedBordism W s r)
    {g₁ : Fin u₁.toTriangulation.numVertices → Fin u.toTriangulation.numVertices}
    {g₂ : Fin u₂.toTriangulation.numVertices → Fin u.toTriangulation.numVertices}
    (hg₁ : StrictMono g₁) (hg₂ : StrictMono g₂)
    (hl₁ : ∀ x, u.coord (j₁ x) = Function.extend g₁ (u₁.coord x) 0)
    (hl₂ : ∀ x, u.coord (j₂ x) = Function.extend g₂ (u₂.coord x) 0) :
    (u₁.dual hA).toHom ≫ (u₂.dual hA).toHom = (u.dual hA).toHom :=
  u₁.isTransverseFamily.dual_comp_dual hA _ _ _ hG u₂.isTransverseFamily u.isTransverseFamily hg₁
    hg₂ hl₁ hl₂ u₁.exists_pos u₂.exists_pos

end BordismB
