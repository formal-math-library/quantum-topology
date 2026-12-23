import Canon.CobordismLow.Structured.Proofs.Tower.Boxes
import Canon.CobordismLow.Structured.Proofs.Stage.LocalInParameter
import Canon.CobordismLow.Structured.Proofs.Tower.Existence
import Canon.CobordismLow.Structured.Proofs.Tower.Margin

/-!
# Bordisms whose parts are narrow

A property of parts says of an open set of points of a family whether the part of the family in it
is allowed.  It passes to pieces, and a part allowed in a window at one parameter has an allowed
neighbourhood.  A family is narrow when near each parameter it has a locally constant colouring
with each colour inside an allowed open set.  Narrow families form a subdiagram from which the
towers of stages may start: it is hereditary, decided near each parameter and has margins, and
pieces over small boxes of a thin member with allowed neighbourhoods are narrow.

## Main definitions

* `CobordismLow.Tower.IsPartProperty G`, `IsPartColouring G σ c`, `narrowSub G`.

## Main results

* `CobordismLow.Tower.isHereditary_narrowSub`, `isLocalInParameter_narrowSub`.
* `CobordismLow.Tower.hasWindowMargin_narrowSub`.
* `CobordismLow.Tower.exists_size_containsPieces_narrowSub`.
-/

open CategoryTheory Opposite Set Filter Canon Canon.Bordism
open scoped Topology

noncomputable section

namespace CobordismLow.Tower

open Opens (fieldBord value)

variable {n : ℕ} (D : FieldType n)

/-- A condition on an open set of points of a family. -/
abbrev PartProperty : Type :=
  ∀ ⦃m : ℕ⦄ ⦃k : Fin n → ℕ⦄ ⦃a : SimplexCategory⦄,
    StructuredFamily (fieldStructure D) m k a → Set (Point n a.len) → Prop

variable {D}

/-- A property of parts passes to pieces, and a compact part inside an allowed open set of a
window at one parameter has an allowed open neighbourhood in the family. -/
structure IsPartProperty (G : PartProperty D) : Prop where
  /-- The preimage of an allowed part under the parameter map of a piece is allowed. -/
  piece : ∀ {m m' : ℕ} {k k' : Fin n → ℕ} {a b : SimplexCategory}
    {σ : StructuredFamily (fieldStructure D) m k a}
    {τ : StructuredFamily (fieldStructure D) m' k' b}
    {c : C(TopologicalSimplex b.len, TopologicalSimplex a.len)}, Stage.IsPiece 0 σ τ c →
      ∀ W, G σ W → G τ ((fun q : Point n b.len ↦ ((q.1, c q.2) : Point n a.len)) ⁻¹' W)
  /-- A compact set over a point `x` inside an allowed part of a window at `x` lies in an
  allowed open part of the family. -/
  window : ∀ {m m' : ℕ} {k k' : Fin n → ℕ} {a : SimplexCategory}
    {σ : StructuredFamily (fieldStructure D) m k a} {x : TopologicalSimplex a.len} {c : Scale 0}
    {ρ : StructuredFamily (fieldStructure D) m' k' (SimplexCategory.mk 0)},
    IsWindowAt σ x c 0 ρ → ∀ W, IsOpen W → G ρ W → ∀ K : Set (Point n a.len), IsCompact K →
      (∀ z ∈ K, z.2 = x ∧
        ((z.1, (stdSimplex.vertex 0 : TopologicalSimplex 0)) : Point n 0) ∈ W ∩ ρ.family.total) →
      ∃ W', IsOpen W' ∧ K ⊆ W' ∧ G σ W'

variable {G : PartProperty D}

/-- A locally constant colouring with each colour inside an allowed open set. -/
def IsPartColouring (G : PartProperty D) {m : ℕ} {k : Fin n → ℕ} {a : SimplexCategory}
    (σ : StructuredFamily (fieldStructure D) m k a) {N : ℕ} (c : σ.family.total → Fin N) : Prop :=
  IsLocallyConstant c ∧ ∃ W : Fin N → Set (Point n a.len),
    (∀ j, IsOpen (W j)) ∧ ∀ p, p.1 ∈ W (c p) ∧ G σ (W (c p))

/-- Colourings by allowed parts restrict to pieces. -/
theorem IsPartColouring.piece (hG : IsPartProperty G) {m m' : ℕ} {k k' : Fin n → ℕ}
    {a b : SimplexCategory} {σ : StructuredFamily (fieldStructure D) m k a}
    {τ : StructuredFamily (fieldStructure D) m' k' b}
    {u : C(TopologicalSimplex b.len, TopologicalSimplex a.len)} (hτ : Stage.IsPiece 0 σ τ u)
    {N : ℕ} {c : σ.family.total → Fin N} (h : IsPartColouring G σ c) :
    IsPartColouring G τ fun p ↦ c ⟨(p.1.1, u p.1.2), hτ.mem_total p.1 p.2⟩ := by
  obtain ⟨hc, W, hW, hWc⟩ := h
  refine ⟨hc.comp_continuous ((continuous_subtype_val.fst.prodMk
    (u.continuous.comp continuous_subtype_val.snd)).subtype_mk _),
    fun j ↦ (fun q : Point n b.len ↦ ((q.1, u q.2) : Point n a.len)) ⁻¹' W j,
    fun j ↦ (hW j).preimage (continuous_fst.prodMk (u.continuous.comp continuous_snd)),
    fun p ↦ ⟨(hWc _).1, hG.piece hτ _ (hWc _).2⟩⟩

/-- The families coloured by allowed parts. -/
def partSub (hG : IsPartProperty G) : Local.Sub (fieldBord D) :=
  Local.Sub.ofMem
    (fun {_ _} σ ↦ ∃ (N : ℕ) (c : (StructuredFamily.family
      (σ : StructuredFamily (fieldStructure D) _ _ _)).total → Fin N), IsPartColouring G _ c)
    (fun f σ ⟨_, _, h⟩ ↦ ⟨_, _, h.piece hG (Stage.isPiece_simplicial 0 f σ)⟩)
    fun f _ σ ⟨_, _, h⟩ ↦ ⟨_, _, h.piece hG (Stage.isPiece_map 0 f σ)⟩

/-- The narrow families: coloured by allowed parts near each parameter. -/
def narrowSub (hG : IsPartProperty G) : Local.Sub (fieldBord D) :=
  Local.locallyMarked (Local.subMarking (P := PUnit) (partSub hG)) (Stage.fieldPullbacks D)

variable (hG : IsPartProperty G)

/-- The families coloured by allowed parts contain with a family all its pieces. -/
theorem isHereditary_partSub : Stage.IsHereditary (partSub hG) 0 :=
  fun _ _ _ _ _ _ _ hτ ⟨_, _, h⟩ ↦ ⟨_, _, h.piece hG hτ⟩

/-- Coloured families are narrow. -/
theorem partSub_le_narrowSub : partSub hG ≤ narrowSub hG :=
  fun _ _ _ h ↦ Local.le_locallyMarked (Local.subMarking (P := PUnit) (partSub hG))
    (Stage.fieldPullbacks D)
    (fun u σ _ h ↦ isHereditary_partSub hG σ _ u (Stage.isPiece_pullField 0 _ u) h)
    (S := PUnit.unit) h

/-- The narrow families contain with a family all its pieces. -/
theorem isHereditary_narrowSub : Stage.IsHereditary (narrowSub hG) 0 := by
  intro d d' L L' σ τ c hτ hσ x
  obtain ⟨S, O, hO, hx, h⟩ := hσ (c x)
  refine ⟨S, c ⁻¹' O, hO.preimage c.continuous, hx, fun {l} u hu ↦ ?_⟩
  refine isHereditary_partSub hG _ _ _ (hτ.pullField (e := SimplexCategory.mk l) u)
    (h (c.comp u) ?_)
  rintro _ ⟨y, rfl⟩
  exact hu ⟨y, rfl⟩

/-- Narrowness is decided near each parameter. -/
theorem isLocalInParameter_narrowSub : IsLocalInParameter (narrowSub hG) :=
  fun _ h ↦ Local.IsLocallyMarked.of_locally h

/-- The narrow families have the margin property for windows. -/
theorem hasWindowMargin_narrowSub : HasWindowMargin (narrowSub hG) := by
  classical
  intro m k a σ r x c hc d ρ hw hρ lo hi hlohi
  let pt : TopologicalSimplex 0 := stdSimplex.vertex 0
  have hr : r.1 x < 1 := (hc pt).trans_le (c.2 pt).2
  let c₀ : ℝ := (r.1 x + 1) / 2
  have hrc : r.1 x < c₀ := by simp only [c₀]; linarith
  obtain ⟨S₀, O₀, -, hpt, hO₀⟩ := hρ pt
  obtain ⟨N, col, hcol, W, hW, hWc⟩ := hO₀ (m := 0) (ContinuousMap.id _) fun y _ ↦ by
    rwa [point_eq y pt]
  have hin : ∀ z : Point n a.len, z ∈ closedWindow σ r c₀ 0 lo hi → z.2 = x →
      ((z.1, pt) : Point n 0) ∈
        (StructuredFamily.family (ρ : StructuredFamily (fieldStructure D) _ _ _)).total :=
    fun z hz hx ↦ hw.mem_total_of_mem_closedWindow hc (fun i _ ↦ hlohi i) hz hx pt
  have hcpt := isCompact_closedWindow σ r (c₀ := c₀) (by linarith [(r.2 x).1])
    (by simp only [c₀]; linarith) 0 lo hi
  let F : Set (Point n a.len) := closedWindow σ r c₀ 0 lo hi ∩ Prod.snd ⁻¹' {x}
  have : CompactSpace F :=
    isCompact_iff_compactSpace.1 (hcpt.inter_right (isClosed_singleton.preimage continuous_snd))
  let col' : F → Fin N := fun z ↦ col ⟨(z.1.1, pt), hin z.1 z.2.1 z.2.2⟩
  have hcol' : IsLocallyConstant col' := hcol.comp_continuous
    ((continuous_subtype_val.fst.prodMk continuous_const).subtype_mk _)
  -- each colour lies in an open set which is allowed in the family
  have hcolour : ∀ j, ∃ W' : Set (Point n a.len),
      IsOpen W' ∧ (∀ z, col' z = j → z.1 ∈ W') ∧ (W'.Nonempty → G σ W') := by
    intro j
    by_cases hj : ∃ z, col' z = j
    · obtain ⟨z₀, hz₀⟩ := hj
      obtain ⟨W', hW', hsub, hGW'⟩ := hG.window hw (W j) (hW j)
        (by
          obtain ⟨-, hGW⟩ := hWc ⟨(z₀.1.1, pt), hin z₀.1 z₀.2.1 z₀.2.2⟩
          have e : col ⟨(z₀.1.1, pt), hin z₀.1 z₀.2.1 z₀.2.2⟩ = j := hz₀
          rw [e] at hGW
          exact hGW)
        (Subtype.val '' (col' ⁻¹' {j}))
        ((hcol'.isClosed_fiber j).isCompact.image continuous_subtype_val) (by
          rintro _ ⟨z, hz, rfl⟩
          refine ⟨z.2.2, ?_, hin z.1 z.2.1 z.2.2⟩
          obtain ⟨hmem, -⟩ := hWc ⟨(z.1.1, pt), hin z.1 z.2.1 z.2.2⟩
          have e : col ⟨(z.1.1, pt), hin z.1 z.2.1 z.2.2⟩ = j := hz
          rw [e] at hmem
          exact hmem)
      exact ⟨W', hW', fun z hz ↦ hsub ⟨z, hz, rfl⟩, fun _ ↦ hGW'⟩
    · exact ⟨∅, isOpen_empty, fun z hz ↦ absurd ⟨z, hz⟩ hj, fun h ↦ absurd h Set.not_nonempty_empty⟩
  choose W' hW' hsub hGW' using hcolour
  obtain ⟨O, hO, e, he, heW⟩ := exists_colouring_nhds (X := Point n a.len) continuous_snd hcpt
    hW' hcol' fun z ↦ hsub _ z rfl
  refine ⟨O ∩ {s | r.1 s < c₀},
    inter_mem hO ((isOpen_lt r.1.continuous continuous_const).mem_nhds hrc),
    fun {d' L'} τ u hu hτ hspan ↦ ?_⟩
  let τs : StructuredFamily (fieldStructure D) _ _ _ := τ
  have hτσ : Stage.IsPiece 0 σ τs u := (isPiece_trim r σ).trans hτ
  have hz : ∀ q : τs.family.total, ((q.1.1, u q.1.2) : Point n a.len) ∈
      closedWindow σ r c₀ 0 lo hi ∩ Prod.snd ⁻¹' O := fun q ↦
    ⟨mem_closedWindow_of_isPiece hτ (fun i _ ↦ hspan i) q.2 (hu ⟨_, rfl⟩).2.le, (hu ⟨_, rfl⟩).1⟩
  exact partSub_le_narrowSub hG τ ⟨N, fun q ↦ e ⟨_, hz q⟩,
    he.comp_continuous ((continuous_subtype_val.fst.prodMk
      (u.continuous.comp continuous_subtype_val.snd)).subtype_mk _),
    fun j ↦ (fun q : Point n L'.unop.len ↦ ((q.1, u q.2) : Point n a.len)) ⁻¹' W' j,
    fun j ↦ (hW' j).preimage (continuous_fst.prodMk (u.continuous.comp continuous_snd)),
    fun q ↦ ⟨heW ⟨_, hz q⟩, hG.piece hτσ _ (hGW' _ ⟨_, heW ⟨_, hz q⟩⟩)⟩⟩

/-- **Small boxes are narrow.** Let the points of a family map to a compact space over the times
with totally disconnected fibres, and each point of that space have a neighbourhood over which the
family lies in an allowed open set.  Then the pieces over boxes of small size are narrow. -/
theorem exists_size_containsPieces_narrowSub {m : ℕ} {k : Fin n → ℕ} {a : SimplexCategory}
    {σ : StructuredFamily (fieldStructure D) m k a} {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {t : X → Fin n → ℝ} (ht : Continuous t)
    (hF : ∀ y, IsTotallyDisconnected (t ⁻¹' {y})) (g : σ.family.total → X) (hg : Continuous g)
    (htg : ∀ p, t (g p) = p.1.1.2) (V : X → Set X) (W : X → Set (Point n a.len))
    (hV : ∀ z, IsOpen (V z)) (hzV : ∀ z, z ∈ V z) (hW : ∀ z, IsOpen (W z))
    (hVW : ∀ z p, g p ∈ V z → p.1 ∈ W z) (hGW : ∀ z, G σ (W z)) :
    ∃ δ, 0 < δ ∧ ∀ L H : Fin n → ℝ, (∀ i, H i - L i ≤ δ) →
      ContainsPieces (narrowSub hG) 0 σ L H := by
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover V hV fun z _ ↦ mem_iUnion.2 ⟨z, hzV z⟩
  let e := S.equivFin
  obtain ⟨δ, hδ, hbox⟩ := exists_colouring_of_small_box ht
    (V := fun j ↦ V (e.symm j).1) (fun j ↦ hV _) (eq_univ_of_forall fun z ↦ by
      obtain ⟨i, hi, hz⟩ := mem_iUnion₂.1 (hS (mem_univ z))
      exact mem_iUnion.2 ⟨e ⟨i, hi⟩, by simpa using hz⟩) hF
  refine ⟨δ, hδ, fun L H hLH d' L' τ c hτ hin ↦ ?_⟩
  obtain ⟨col, hcol, hcolV⟩ := hbox L H hLH
  let τs : StructuredFamily (fieldStructure D) _ _ _ := τ
  let π : τs.family.total → σ.family.total := fun p ↦ ⟨(p.1.1, c p.1.2), hτ.mem_total p.1 p.2⟩
  have hπ : Continuous π := ((continuous_subtype_val.fst).prodMk
    (c.continuous.comp continuous_subtype_val.snd)).subtype_mk _
  have hmem : ∀ p, g (π p) ∈ t ⁻¹' Icc L H := fun p ↦ by
    obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
    have hb := (τs.family.isBordismFamily β).mem_box p.1 hβ
    rw [mem_preimage, htg]
    exact ⟨fun i ↦ ((hin i (Nat.zero_le _) p.1.2).1.trans (hb i).1.le),
      fun i ↦ ((hb i).2.le.trans (hin i (Nat.zero_le _) p.1.2).2)⟩
  exact partSub_le_narrowSub hG τ ⟨_, fun p ↦ col ⟨_, hmem p⟩,
    hcol.comp_continuous ((hg.comp hπ).subtype_mk _),
    fun j ↦ (fun q : Point n L'.unop.len ↦ ((q.1, c q.2) : Point n a.len)) ⁻¹' W (e.symm j).1,
    fun j ↦ (hW _).preimage (continuous_fst.prodMk (c.continuous.comp continuous_snd)),
    fun p ↦ ⟨hVW _ (π p) (hcolV ⟨_, hmem p⟩), hG.piece hτ _ (hGW _)⟩⟩

end CobordismLow.Tower
