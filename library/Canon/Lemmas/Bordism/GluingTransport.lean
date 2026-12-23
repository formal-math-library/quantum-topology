/-
Path transports on a gluing of bordisms.
-/
import Canon.Bordism.Ends
import Canon.Lemmas.Bordism.Collar
import Canon.Lemmas.Bordism.GluingHomotopy
import Canon.Lemmas.Covering.TransportGluing
import Canon.Lemmas.Manifold.CollarCollapse

/-!
# Path transports on a gluing of bordisms

Let `X` be a gluing of the bordisms `W₁` and `W₂` along `N`, by `j₁ : W₁ → X` and
`j₂ : W₂ → X`.  Two path transports `ρ₁` on `W₁` and `ρ₂` on `W₂` with the same restriction to
`N` are the restrictions of exactly one path transport on `X`
(`BordismB.IsGluing.existsUnique_pathTransport`): flat bundles with chosen points in the fibres
glue along the seam, and in one way only.

The proof collapses the collars of `N` in `W₁` and `W₂`.  The collapse `E` of `X` carries the
open set `U`, the first piece together with the part `t < 1` of the collar of the second, into
the first piece, and likewise an open set `V` into the second piece; on `U ∩ V` it takes values
in the seam.  So `ρ₁` and `ρ₂` pull back to path transports on `U` and `V` which agree on
`U ∩ V`, and these glue by the Seifert–van Kampen theorem
(`PathTransport.existsUnique_of_isOpen_union`).  The glued transport restricts to the pull-backs
of `ρ₁` and `ρ₂` along the collapses of the pieces, which are gauge transforms of `ρ₁` and `ρ₂`
by functions equal to `1` on the seam (`PathTransport.comap_eq_gauge_of_homotopy`); a gauge
transformation of `X` puts the restrictions back.
-/

open Set Function Manifold Topology
open scoped unitInterval

noncomputable section

/-- A continuous map with values in the range of an embedding, as a map into the domain of the
embedding. -/
def ContinuousMap.liftOfEmbedding {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : Y → X} (hf : IsEmbedding f) (g : C(Z, X))
    (hg : ∀ z, g z ∈ range f) : C(Z, Y) :=
  ⟨fun z => hf.toHomeomorph.symm ⟨g z, hg z⟩,
    hf.toHomeomorph.symm.continuous.comp (g.continuous.subtype_mk hg)⟩

/-- The lift of a map through an embedding, followed by the embedding, is the map. -/
theorem ContinuousMap.apply_liftOfEmbedding {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {f : Y → X} (hf : IsEmbedding f) (g : C(Z, X))
    (hg : ∀ z, g z ∈ range f) (z : Z) : f (g.liftOfEmbedding hf hg z) = g z :=
  congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply ⟨g z, hg z⟩)

namespace BordismB

namespace IsGluing

variable {m : ℕ} {M N P : ClosedOrientedManifold m} {W₁ : BordismB M N} {W₂ : BordismB N P}
  {X : BordismB M P} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}

/-- The map of the first piece into a gluing, as a continuous map. -/
def left (h : IsGluing W₁ W₂ X j₁ j₂) : C(W₁.carrier, X.carrier) := ⟨j₁, h.continuous_left⟩

/-- The map of the second piece into a gluing, as a continuous map. -/
def right (h : IsGluing W₁ W₂ X j₁ j₂) : C(W₂.carrier, X.carrier) := ⟨j₂, h.continuous_right⟩

/-- The map of the first piece into a gluing is an embedding. -/
theorem isEmbedding_left (h : IsGluing W₁ W₂ X j₁ j₂) : IsEmbedding j₁ :=
  (h.continuous_left.isClosedEmbedding h.injective_left).isEmbedding

/-- The map of the second piece into a gluing is an embedding. -/
theorem isEmbedding_right (h : IsGluing W₁ W₂ X j₁ j₂) : IsEmbedding j₂ :=
  (h.continuous_right.isClosedEmbedding h.injective_right).isEmbedding

/-- The open set of a gluing made of the first piece and the part `t < 1` of the collar of the
seam in the second piece. -/
def leftNhd (_h : IsGluing W₁ W₂ X j₁ j₂) : Set X.carrier :=
  (j₂ '' (W₂.inCollar '' {q | halfLineCoord q.1 < 1})ᶜ)ᶜ

/-- The open set of a gluing made of the second piece and the part `t < 1` of the collar of the
seam in the first piece. -/
def rightNhd (_h : IsGluing W₁ W₂ X j₁ j₂) : Set X.carrier :=
  (j₁ '' (W₁.outCollar '' {q | halfLineCoord q.1 < 1})ᶜ)ᶜ

section Nhd

variable (h : IsGluing W₁ W₂ X j₁ j₂)

/-- The first piece together with the near part of the collar of the second is open. -/
theorem isOpen_leftNhd : IsOpen h.leftNhd := by
  have hop : IsOpen (W₂.inCollar '' {q | halfLineCoord q.1 < 1}) :=
    W₂.isOpenEmbedding_inCollar.isOpenMap _
      (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const)
  exact (h.continuous_right.isClosedMap _ hop.isClosed_compl).isOpen_compl

/-- The second piece together with the near part of the collar of the first is open. -/
theorem isOpen_rightNhd : IsOpen h.rightNhd := by
  have hop : IsOpen (W₁.outCollar '' {q | halfLineCoord q.1 < 1}) :=
    W₁.isOpenEmbedding_outCollar.isOpenMap _
      (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const)
  exact (h.continuous_left.isClosedMap _ hop.isClosed_compl).isOpen_compl

/-- A point of the second piece lies in the neighbourhood of the first piece exactly when it
lies in the near part of the collar. -/
theorem right_mem_leftNhd_iff (w : W₂.carrier) :
    j₂ w ∈ h.leftNhd ↔ w ∈ W₂.inCollar '' {q | halfLineCoord q.1 < 1} := by
  constructor
  · intro hw
    by_contra hn
    exact hw ⟨w, hn, rfl⟩
  · rintro hw ⟨w', hw', he⟩
    rw [h.injective_right he] at hw'
    exact hw' hw

/-- A point of the first piece lies in the neighbourhood of the second piece exactly when it
lies in the near part of the collar. -/
theorem left_mem_rightNhd_iff (w : W₁.carrier) :
    j₁ w ∈ h.rightNhd ↔ w ∈ W₁.outCollar '' {q | halfLineCoord q.1 < 1} := by
  constructor
  · intro hw
    by_contra hn
    exact hw ⟨w, hn, rfl⟩
  · rintro hw ⟨w', hw', he⟩
    rw [h.injective_left he] at hw'
    exact hw' hw

/-- The first piece lies in its neighbourhood. -/
theorem left_mem_leftNhd (w : W₁.carrier) : j₁ w ∈ h.leftNhd := by
  rintro ⟨w', hw', he⟩
  obtain ⟨y, -, rfl⟩ := (h.eq_iff _ _).1 he.symm
  exact hw' ⟨(halfLineMk 0, y), by simp [halfLineCoord_mk], rfl⟩

/-- The second piece lies in its neighbourhood. -/
theorem right_mem_rightNhd (w : W₂.carrier) : j₂ w ∈ h.rightNhd := by
  rintro ⟨w', hw', he⟩
  obtain ⟨y, rfl, -⟩ := (h.eq_iff _ _).1 he
  exact hw' ⟨(halfLineMk 0, y), by simp [halfLineCoord_mk], rfl⟩

/-- The neighbourhoods of the two pieces cover a gluing. -/
theorem leftNhd_union_rightNhd : h.leftNhd ∪ h.rightNhd = univ := by
  refine eq_univ_of_forall fun x => ?_
  have hx : x ∈ range j₁ ∪ range j₂ := h.range_union.symm ▸ mem_univ x
  rcases hx with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · exact Or.inl (h.left_mem_leftNhd w)
  · exact Or.inr (h.right_mem_rightNhd w)

end Nhd

/-- Path transports glue along the seam of a gluing, given homotopies of the identities of the
two pieces and of the gluing which collapse the near parts of the collars onto the seam. -/
theorem existsUnique_pathTransport_of_homotopy (h : IsGluing W₁ W₂ X j₁ j₂)
    {c₁ : C(W₁.carrier, W₁.carrier)} {c₂ : C(W₂.carrier, W₂.carrier)}
    (F₁ : (ContinuousMap.id W₁.carrier).Homotopy c₁)
    (F₂ : (ContinuousMap.id W₂.carrier).Homotopy c₂)
    {E : C(X.carrier, X.carrier)} (K : (ContinuousMap.id X.carrier).Homotopy E)
    (hK₁ : ∀ τ w, K (τ, j₁ w) = j₁ (F₁ (τ, w))) (hK₂ : ∀ τ w, K (τ, j₂ w) = j₂ (F₂ (τ, w)))
    (hF₁ : ∀ τ y, F₁ (τ, W₁.outCollar (halfLineMk 0, y)) = W₁.outCollar (halfLineMk 0, y))
    (hF₂ : ∀ τ y, F₂ (τ, W₂.inCollar (halfLineMk 0, y)) = W₂.inCollar (halfLineMk 0, y))
    (hc₁ : ∀ q : EuclideanHalfSpace 1 × N.carrier, halfLineCoord q.1 < 1 →
      c₁ (W₁.outCollar q) = W₁.outCollar (halfLineMk 0, q.2))
    (hc₂ : ∀ q : EuclideanHalfSpace 1 × N.carrier, halfLineCoord q.1 < 1 →
      c₂ (W₂.inCollar q) = W₂.inCollar (halfLineMk 0, q.2))
    {G : Type*} [Group G] (ρ₁ : PathTransport W₁.carrier G) (ρ₂ : PathTransport W₂.carrier G)
    (h₁₂ : ρ₁.comap W₁.outEnd = ρ₂.comap W₂.inEnd) :
    ∃! ρ : PathTransport X.carrier G, ρ.comap h.left = ρ₁ ∧ ρ.comap h.right = ρ₂ := by
  -- the values of the end map of the collapse
  have hE₁ : ∀ w, E (j₁ w) = j₁ (c₁ w) := fun w => by rw [← K.apply_one, hK₁, F₁.apply_one]
  have hE₂ : ∀ w, E (j₂ w) = j₂ (c₂ w) := fun w => by rw [← K.apply_one, hK₂, F₂.apply_one]
  have hEU : ∀ x ∈ h.leftNhd, E x ∈ range j₁ := by
    intro x hx
    have hx' : x ∈ range j₁ ∪ range j₂ := h.range_union.symm ▸ mem_univ x
    rcases hx' with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · exact ⟨c₁ w, (hE₁ w).symm⟩
    · obtain ⟨q, hq, rfl⟩ := (h.right_mem_leftNhd_iff w).1 hx
      exact ⟨W₁.outCollar (halfLineMk 0, q.2), by rw [hE₂, hc₂ q hq, h.seam]⟩
  have hEV : ∀ x ∈ h.rightNhd, E x ∈ range j₂ := by
    intro x hx
    have hx' : x ∈ range j₁ ∪ range j₂ := h.range_union.symm ▸ mem_univ x
    rcases hx' with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · obtain ⟨q, hq, rfl⟩ := (h.left_mem_rightNhd_iff w).1 hx
      exact ⟨W₂.inCollar (halfLineMk 0, q.2), by rw [hE₁, hc₁ q hq, h.seam]⟩
    · exact ⟨c₂ w, (hE₂ w).symm⟩
  have hEUV : ∀ x ∈ h.leftNhd ∩ h.rightNhd, E x ∈ range (j₁ ∘ W₁.outEnd) := by
    rintro x ⟨hxU, hxV⟩
    have hx' : x ∈ range j₁ ∪ range j₂ := h.range_union.symm ▸ mem_univ x
    rcases hx' with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · obtain ⟨q, hq, rfl⟩ := (h.left_mem_rightNhd_iff w).1 hxV
      exact ⟨q.2, by rw [hE₁, hc₁ q hq]; rfl⟩
    · obtain ⟨q, hq, rfl⟩ := (h.right_mem_leftNhd_iff w).1 hxU
      exact ⟨q.2, by rw [hE₂, hc₂ q hq, ← h.seam]; rfl⟩
  -- the maps of the two neighbourhoods to the pieces, and of their intersection to the seam
  let eU : C(h.leftNhd, W₁.carrier) :=
    (E.comp ⟨Subtype.val, continuous_subtype_val⟩).liftOfEmbedding h.isEmbedding_left
      fun x => hEU x.1 x.2
  let eV : C(h.rightNhd, W₂.carrier) :=
    (E.comp ⟨Subtype.val, continuous_subtype_val⟩).liftOfEmbedding h.isEmbedding_right
      fun x => hEV x.1 x.2
  have heU : ∀ x : h.leftNhd, j₁ (eU x) = E x := fun x =>
    ContinuousMap.apply_liftOfEmbedding h.isEmbedding_left _ _ x
  have heV : ∀ x : h.rightNhd, j₂ (eV x) = E x := fun x =>
    ContinuousMap.apply_liftOfEmbedding h.isEmbedding_right _ _ x
  have hseam : IsEmbedding (j₁ ∘ W₁.outEnd) :=
    h.isEmbedding_left.comp W₁.isClosedEmbedding_outCollar_zero.isEmbedding
  let s : C(↥(h.leftNhd ∩ h.rightNhd), N.carrier) :=
    (E.comp ⟨Subtype.val, continuous_subtype_val⟩).liftOfEmbedding hseam fun x => hEUV x.1 x.2
  have hs : ∀ x : ↥(h.leftNhd ∩ h.rightNhd), j₁ (W₁.outEnd (s x)) = E x := fun x =>
    ContinuousMap.apply_liftOfEmbedding hseam _ _ x
  -- the pulled back transports agree on the intersection
  have hσ : ∀ {a b : X.carrier} (p : Path a b) (hp : ∀ t, p t ∈ h.leftNhd)
      (hp' : ∀ t, p t ∈ h.rightNhd),
      (ρ₁.comap eU).toFun (p.subtypeMk hp) = (ρ₂.comap eV).toFun (p.subtypeMk hp') := by
    intro a b p hp hp'
    have hpp : ∀ t, p t ∈ h.leftNhd ∩ h.rightNhd := fun t => ⟨hp t, hp' t⟩
    have e1 : (ρ₁.comap eU).toFun (p.subtypeMk hp) =
        (ρ₁.comap W₁.outEnd).toFun ((p.subtypeMk hpp).map s.continuous) := by
      refine ρ₁.toFun_congr _ _ fun t => ?_
      apply h.injective_left
      change j₁ (eU ⟨p t, hp t⟩) = j₁ (W₁.outEnd (s ⟨p t, hpp t⟩))
      rw [heU, hs]
    have e2 : (ρ₂.comap eV).toFun (p.subtypeMk hp') =
        (ρ₂.comap W₂.inEnd).toFun ((p.subtypeMk hpp).map s.continuous) := by
      refine ρ₂.toFun_congr _ _ fun t => ?_
      apply h.injective_right
      change j₂ (eV ⟨p t, hp' t⟩) = j₂ (W₂.inEnd (s ⟨p t, hpp t⟩))
      rw [heV]
      exact (hs ⟨p t, hpp t⟩).symm.trans (h.seam _)
    rw [e1, e2, h₁₂]
  obtain ⟨Ψ, ⟨hΨU, hΨV⟩, hΨuniq⟩ := PathTransport.existsUnique_of_isOpen_union h.isOpen_leftNhd
    h.isOpen_rightNhd h.leftNhd_union_rightNhd (ρ₁.comap eU) (ρ₂.comap eV) hσ
  -- the gauge functions of the collapses
  let k₁ : W₁.carrier → G := fun w => ρ₁.toFun (F₁.evalAt w)
  let k₂ : W₂.carrier → G := fun w => ρ₂.toFun (F₂.evalAt w)
  have hk₁ : ∀ y, k₁ (W₁.outCollar (halfLineMk 0, y)) = 1 := fun y => by
    rw [← ρ₁.map_refl (W₁.outCollar (halfLineMk 0, y))]
    exact ρ₁.toFun_congr _ _ fun t => hF₁ t y
  have hk₂ : ∀ y, k₂ (W₂.inCollar (halfLineMk 0, y)) = 1 := fun y => by
    rw [← ρ₂.map_refl (W₂.inCollar (halfLineMk 0, y))]
    exact ρ₂.toFun_congr _ _ fun t => hF₂ t y
  let k : X.carrier → G := h.desc k₁ k₂
  have hkl : ∀ w, k (j₁ w) = k₁ w := fun w => h.desc_left _ _ w
  have hkr : ∀ w, k (j₂ w) = k₂ w := fun w => h.desc_right (fun y => by rw [hk₁, hk₂]) w
  -- a transport with the given restrictions is a gauge transform of `Ψ`
  have key : ∀ ρ : PathTransport X.carrier G, ρ.comap h.left = ρ₁ → ρ.comap h.right = ρ₂ →
      ρ.gauge k = Ψ := by
    intro ρ hρ₁ hρ₂
    have e1 : ρ.comap E = Ψ := by
      refine hΨuniq _ ⟨?_, ?_⟩
      · refine PathTransport.ext' fun γ => ?_
        rw [← hρ₁]
        exact ρ.toFun_congr _ _ fun t => (heU _).symm
      · refine PathTransport.ext' fun γ => ?_
        rw [← hρ₂]
        exact ρ.toFun_congr _ _ fun t => (heV _).symm
    have hκ : ∀ x, ρ.toFun (K.evalAt x) = k x := by
      intro x
      have hx' : x ∈ range j₁ ∪ range j₂ := h.range_union.symm ▸ mem_univ x
      rcases hx' with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · rw [hkl]
        change _ = ρ₁.toFun (F₁.evalAt w)
        rw [← hρ₁]
        exact ρ.toFun_congr _ _ fun t => hK₁ t w
      · rw [hkr]
        change _ = ρ₂.toFun (F₂.evalAt w)
        rw [← hρ₂]
        exact ρ.toFun_congr _ _ fun t => hK₂ t w
    rw [← e1, ρ.comap_eq_gauge_of_homotopy K]
    refine PathTransport.ext' fun {a b} γ => ?_
    change (k a)⁻¹ * ρ.toFun γ * k b =
      (ρ.toFun (K.evalAt a))⁻¹ * ρ.toFun (γ.map (ContinuousMap.id X.carrier).continuous) *
        ρ.toFun (K.evalAt b)
    rw [hκ, hκ]
    congr 2
  -- the glued transport on the two pieces
  have hΨ₁ : ∀ {a b : W₁.carrier} (γ : Path a b),
      Ψ.toFun (γ.map h.continuous_left) = (k₁ a)⁻¹ * ρ₁.toFun γ * k₁ b := by
    intro a b γ
    have hm : ∀ t, (γ.map h.continuous_left) t ∈ h.leftNhd := fun t => h.left_mem_leftNhd _
    have e1 : Ψ.toFun (γ.map h.continuous_left) =
        (ρ₁.comap eU).toFun ((γ.map h.continuous_left).subtypeMk hm) := by
      rw [← hΨU]
      exact Ψ.toFun_congr _ _ fun _ => rfl
    have e2 : (ρ₁.comap eU).toFun ((γ.map h.continuous_left).subtypeMk hm) =
        (ρ₁.comap c₁).toFun γ := by
      refine ρ₁.toFun_congr _ _ fun t => ?_
      apply h.injective_left
      change j₁ (eU ⟨j₁ (γ t), hm t⟩) = j₁ (c₁ (γ t))
      rw [heU, hE₁]
    rw [e1, e2, ρ₁.comap_eq_gauge_of_homotopy F₁]
    change (k₁ a)⁻¹ * ρ₁.toFun (γ.map (ContinuousMap.id W₁.carrier).continuous) * k₁ b = _
    congr 2
  have hΨ₂ : ∀ {a b : W₂.carrier} (γ : Path a b),
      Ψ.toFun (γ.map h.continuous_right) = (k₂ a)⁻¹ * ρ₂.toFun γ * k₂ b := by
    intro a b γ
    have hm : ∀ t, (γ.map h.continuous_right) t ∈ h.rightNhd := fun t => h.right_mem_rightNhd _
    have e1 : Ψ.toFun (γ.map h.continuous_right) =
        (ρ₂.comap eV).toFun ((γ.map h.continuous_right).subtypeMk hm) := by
      rw [← hΨV]
      exact Ψ.toFun_congr _ _ fun _ => rfl
    have e2 : (ρ₂.comap eV).toFun ((γ.map h.continuous_right).subtypeMk hm) =
        (ρ₂.comap c₂).toFun γ := by
      refine ρ₂.toFun_congr _ _ fun t => ?_
      apply h.injective_right
      change j₂ (eV ⟨j₂ (γ t), hm t⟩) = j₂ (c₂ (γ t))
      rw [heV, hE₂]
    rw [e1, e2, ρ₂.comap_eq_gauge_of_homotopy F₂]
    change (k₂ a)⁻¹ * ρ₂.toFun (γ.map (ContinuousMap.id W₂.carrier).continuous) * k₂ b = _
    congr 2
  refine ⟨Ψ.gauge fun x => (k x)⁻¹, ⟨?_, ?_⟩, fun ρ hρ => ?_⟩
  · refine PathTransport.ext' fun {a b} γ => ?_
    change ((k (j₁ a))⁻¹)⁻¹ * Ψ.toFun (γ.map h.continuous_left) * (k (j₁ b))⁻¹ = ρ₁.toFun γ
    rw [hΨ₁, hkl, hkl]
    group
  · refine PathTransport.ext' fun {a b} γ => ?_
    change ((k (j₂ a))⁻¹)⁻¹ * Ψ.toFun (γ.map h.continuous_right) * (k (j₂ b))⁻¹ = ρ₂.toFun γ
    rw [hΨ₂, hkr, hkr]
    group
  · rw [← key ρ hρ.1 hρ.2, PathTransport.gauge_gauge]
    simp only [mul_inv_cancel]
    exact ρ.gauge_one.symm

/-- **Path transports glue along the seam of a gluing of bordisms.**  Let `X` be a gluing of
`W₁` and `W₂` along `N`.  Two path transports, on `W₁` and on `W₂`, with the same restriction
to `N` are the restrictions of exactly one path transport on `X`. -/
theorem existsUnique_pathTransport (h : IsGluing W₁ W₂ X j₁ j₂) {G : Type*} [Group G]
    (ρ₁ : PathTransport W₁.carrier G) (ρ₂ : PathTransport W₂.carrier G)
    (h₁₂ : ρ₁.comap W₁.outEnd = ρ₂.comap W₂.inEnd) :
    ∃! ρ : PathTransport X.carrier G, ρ.comap h.left = ρ₁ ∧ ρ.comap h.right = ρ₂ := by
  have ho := W₁.isOpenEmbedding_outCollar
  have hi := W₂.isOpenEmbedding_inCollar
  exact h.existsUnique_pathTransport_of_homotopy (collarCollapse ho) (collarCollapse hi)
    (h.homotopy (collarCollapse ho) (collarCollapse hi) (collarCollapse_apply_zero ho)
      (collarCollapse_apply_zero hi))
    (h.homotopy_left _ _ _ _) (h.homotopy_right _ _ _ _) (collarCollapse_apply_zero ho)
    (collarCollapse_apply_zero hi)
    (fun q hq => by
      rw [← (collarCollapse ho).apply_one]
      exact collarCollapse_one_apply_of_le ho hq.le)
    (fun q hq => by
      rw [← (collarCollapse hi).apply_one]
      exact collarCollapse_one_apply_of_le hi hq.le) ρ₁ ρ₂ h₁₂

end IsGluing

end BordismB
