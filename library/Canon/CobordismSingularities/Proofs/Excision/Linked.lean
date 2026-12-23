import Canon.CobordismLow.DimensionTwo.Proofs.Small.NarrowLocal
import Canon.CobordismSingularities.Proofs.Excision.LinkedNhds

/-!
# Bordisms with narrow parts which respect a linkage

A linkage is a closed relation between points with values, read over one parameter: it joins the
copies of one point of a configuration of strata in a family encoding it.  A family is linked
narrow when near each parameter it has a colouring by allowed open sets which gives linked points
one colour.  These families again form a hereditary subdiagram decided near each parameter, with
margins for windows.  A member has small boxes of this kind when each of its fibres over the times
has such a colouring: the fibres need not be totally disconnected.

## Main definitions

* `CobordismSingularities.Excision.IsLinkedConst R σ c`, `IsLinkedColouring G R σ c`.
* `CobordismSingularities.Excision.linkedPartSub hG R`, `linkedNarrowSub hG R`.

## Main results

* `CobordismSingularities.Excision.isHereditary_linkedNarrowSub`,
  `isLocalInParameter_linkedNarrowSub`, `hasWindowMargin_linkedNarrowSub`.
* `CobordismSingularities.Excision.exists_size_containsPieces_linkedNarrowSub`: small boxes.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism
open scoped Topology

noncomputable section

namespace CobordismSingularities.Excision

open CobordismLow
open CobordismLow.Opens (fieldBord value)
open CobordismLow.Tower (PartProperty IsPartProperty IsPartColouring)

variable {n : ℕ} (D : FieldType n)

/-- A relation between points with values. -/
abbrev Linkage : Type := Set ((Ambient n × D.Value) × (Ambient n × D.Value))

variable {D} {m m' : ℕ} {k k' : Fin n → ℕ} {a b : SimplexCategory}

/-- A point of a family with its value, without the parameter. -/
def pointValue (σ : StructuredFamily (fieldStructure D) m k a) (p : σ.family.total) :
    Ambient n × D.Value :=
  (p.1.1, value σ p)

/-- A colouring gives linked points at one time over one parameter one colour. -/
def IsLinkedConst (R : Linkage D) (σ : StructuredFamily (fieldStructure D) m k a) {ι : Type*}
    (c : σ.family.total → ι) : Prop :=
  ∀ p q : σ.family.total, p.1.2 = q.1.2 → p.1.1.2 = q.1.1.2 →
    (pointValue σ p, pointValue σ q) ∈ R → c p = c q

/-- A colouring by allowed parts which respects the linkage. -/
def IsLinkedColouring (G : PartProperty D) (R : Linkage D)
    (σ : StructuredFamily (fieldStructure D) m k a) {N : ℕ} (c : σ.family.total → Fin N) : Prop :=
  IsPartColouring G σ c ∧ IsLinkedConst R σ c

variable {G : PartProperty D} {R : Linkage D} {σ : StructuredFamily (fieldStructure D) m k a}
  {τ : StructuredFamily (fieldStructure D) m' k' b}
  {u : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)}

/-- A point of a piece has the coordinates and value of the point below it. -/
theorem pointValue_piece {i : ℕ} (hτ : Stage.IsPiece i σ τ u) (p : τ.family.total) :
    pointValue τ p = pointValue σ ⟨(p.1.1, u p.1.2), hτ.mem_total p.1 p.2⟩ :=
  Prod.ext rfl (hτ.value_eq p.1 p.2)

/-- Respecting the linkage restricts to pieces. -/
theorem IsLinkedConst.piece {i : ℕ} (hτ : Stage.IsPiece i σ τ u) {ι : Type*}
    {c : σ.family.total → ι} (h : IsLinkedConst R σ c) :
    IsLinkedConst R τ fun p ↦ c ⟨(p.1.1, u p.1.2), hτ.mem_total p.1 p.2⟩ := fun p q hpq htq hR ↦
  h _ _ (congrArg u hpq :) htq (by rwa [← pointValue_piece hτ, ← pointValue_piece hτ])

/-- Linked colourings restrict to pieces. -/
theorem IsLinkedColouring.piece (hG : IsPartProperty G) (hτ : Stage.IsPiece 0 σ τ u) {N : ℕ}
    {c : σ.family.total → Fin N} (h : IsLinkedColouring G R σ c) :
    IsLinkedColouring G R τ fun p ↦ c ⟨(p.1.1, u p.1.2), hτ.mem_total p.1 p.2⟩ :=
  ⟨h.1.piece hG hτ, h.2.piece hτ⟩

variable (hG : IsPartProperty G) (R)

/-- The families with a linked colouring by allowed parts. -/
def linkedPartSub : Local.Sub (fieldBord D) :=
  Local.Sub.ofMem
    (fun {_ _} σ ↦ ∃ (N : ℕ) (c : (StructuredFamily.family
      (σ : StructuredFamily (fieldStructure D) _ _ _)).total → Fin N), IsLinkedColouring G R _ c)
    (fun f σ ⟨_, _, h⟩ ↦ ⟨_, _, h.piece hG (Stage.isPiece_simplicial 0 f σ)⟩)
    fun f _ σ ⟨_, _, h⟩ ↦ ⟨_, _, h.piece hG (Stage.isPiece_map 0 f σ)⟩

/-- The families with a linked colouring by allowed parts near each parameter. -/
def linkedNarrowSub : Local.Sub (fieldBord D) :=
  Local.locallyMarked (Local.subMarking (P := PUnit) (linkedPartSub R hG))
    (Stage.fieldPullbacks D)

/-- The families with linked colourings contain with a family all its pieces. -/
theorem isHereditary_linkedPartSub : Stage.IsHereditary (linkedPartSub R hG) 0 :=
  fun _ _ _ _ _ _ _ hτ ⟨_, _, h⟩ ↦ ⟨_, _, h.piece hG hτ⟩

/-- Families with linked colourings are linked narrow. -/
theorem linkedPartSub_le_linkedNarrowSub : linkedPartSub R hG ≤ linkedNarrowSub R hG :=
  fun _ _ _ h ↦ Local.le_locallyMarked (Local.subMarking (P := PUnit) (linkedPartSub R hG))
    (Stage.fieldPullbacks D)
    (fun u σ _ h ↦ isHereditary_linkedPartSub R hG σ _ u (Stage.isPiece_pullField 0 _ u) h)
    (S := PUnit.unit) h

/-- The linked narrow families contain with a family all its pieces. -/
theorem isHereditary_linkedNarrowSub : Stage.IsHereditary (linkedNarrowSub R hG) 0 := by
  intro d d' L L' σ τ c hτ hσ x
  obtain ⟨S, O, hO, hx, h⟩ := hσ (c x)
  refine ⟨S, c ⁻¹' O, hO.preimage c.continuous, hx, fun {l} u hu ↦ ?_⟩
  refine isHereditary_linkedPartSub R hG _ _ _ (hτ.pullField (e := SimplexCategory.mk l) u)
    (h (c.comp u) ?_)
  rintro _ ⟨y, rfl⟩
  exact hu ⟨y, rfl⟩

/-- Linked narrowness is decided near each parameter. -/
theorem isLocalInParameter_linkedNarrowSub :
    Tower.IsLocalInParameter (linkedNarrowSub R hG) :=
  fun _ h ↦ Local.IsLocallyMarked.of_locally h

variable {R}

/-- The pairs of linked points of a compact part of a family form a closed set. -/
theorem isClosed_linkedPairs (hR : IsClosed R) {K : Set (Point n a.len)}
    (hK : K ⊆ σ.family.total) :
    IsClosed (Set.ofPred fun w : ↥K × ↥K ↦ (pointValue σ ⟨w.1.1, hK w.1.2⟩,
      pointValue σ ⟨w.2.1, hK w.2.2⟩) ∈ R ∧
        (w.1 : Point n a.len).1.2 = (w.2 : Point n a.len).1.2) := by
  have hg : Continuous fun z : ↥K ↦ pointValue σ ⟨z.1, hK z.2⟩ :=
    (continuous_fst.comp continuous_subtype_val).prodMk
      ((σ.str : TangentField D _).continuous_value.comp (continuous_subtype_val.subtype_mk _))
  have ht : Continuous fun z : ↥K ↦ z.1.1.2 :=
    continuous_snd.comp (continuous_fst.comp continuous_subtype_val)
  exact (hR.preimage ((hg.comp continuous_fst).prodMk (hg.comp continuous_snd))).inter
    (isClosed_eq (ht.comp continuous_fst) (ht.comp continuous_snd))

/-- The linked narrow families have the margin property for windows. -/
theorem hasWindowMargin_linkedNarrowSub (hR : IsClosed R) :
    Tower.HasWindowMargin (linkedNarrowSub R hG) := by
  classical
  intro m k a σ r x c hc d ρ hw hρ lo hi hlohi
  let pt : Canon.TopologicalSimplex 0 := stdSimplex.vertex 0
  have hr : r.1 x < 1 := (hc pt).trans_le (c.2 pt).2
  let c₀ : ℝ := (r.1 x + 1) / 2
  have hrc : r.1 x < c₀ := by simp only [c₀]; linarith
  obtain ⟨S₀, O₀, -, hpt, hO₀⟩ := hρ pt
  obtain ⟨N, col, ⟨hcol, W, hW, hWc⟩, hlink⟩ := hO₀ (m := 0) (ContinuousMap.id _) fun y _ ↦ by
    rwa [Tower.point_eq y pt]
  let K := Tower.closedWindow σ r c₀ 0 lo hi
  have hKσ : K ⊆ σ.family.total := fun z hz ↦ hz.1
  have hin : ∀ z : Point n a.len, z ∈ K → z.2 = x →
      ((z.1, pt) : Point n 0) ∈
        (StructuredFamily.family (ρ : StructuredFamily (fieldStructure D) _ _ _)).total :=
    fun z hz hx ↦ hw.mem_total_of_mem_closedWindow hc (fun i _ ↦ hlohi i) hz hx pt
  have hcpt : IsCompact K := Tower.isCompact_closedWindow σ r (c₀ := c₀) (by linarith [(r.2 x).1])
    (by simp only [c₀]; linarith) 0 lo hi
  let F : Set (Point n a.len) := K ∩ Prod.snd ⁻¹' {x}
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
    · exact ⟨∅, isOpen_empty, fun z hz ↦ absurd ⟨z, hz⟩ hj,
        fun h ↦ absurd h Set.not_nonempty_empty⟩
  choose W' hW' hsub hGW' using hcolour
  let ρs : StructuredFamily (fieldStructure D) _ _ _ := ρ
  have hvalue : ∀ z : F, pointValue ρs ⟨(z.1.1, pt), hin z.1 z.2.1 z.2.2⟩ =
      pointValue σ ⟨z.1, hKσ z.2.1⟩ := fun z ↦
    Prod.ext rfl ((hw.value_eq _ _).trans
      (congrArg (value σ) (Subtype.ext (Prod.ext rfl z.2.2.symm))))
  obtain ⟨O, hO, e, he, heW, helink⟩ := exists_linked_colouring_nhds (X := Point n a.len)
    continuous_snd hcpt (isClosed_linkedPairs hR hKσ) hW' hcol' (fun z ↦ hsub _ z rfl)
    fun z z' hQ ↦ hlink _ _ rfl hQ.2
      ((congrArg₂ (fun v v' ↦ (v, v') ∈ R) (hvalue z) (hvalue z')).mpr hQ.1)
  refine ⟨O ∩ {s | r.1 s < c₀},
    inter_mem hO ((isOpen_lt r.1.continuous continuous_const).mem_nhds hrc),
    fun {d' L'} τ u hu hτ hspan ↦ ?_⟩
  let τs : StructuredFamily (fieldStructure D) _ _ _ := τ
  have hτσ : Stage.IsPiece 0 σ τs u := (Tower.isPiece_trim r σ).trans hτ
  have hz : ∀ q : τs.family.total, ((q.1.1, u q.1.2) : Point n a.len) ∈ K ∩ Prod.snd ⁻¹' O :=
    fun q ↦ ⟨Tower.mem_closedWindow_of_isPiece hτ (fun i _ ↦ hspan i) q.2 (hu ⟨_, rfl⟩).2.le,
      (hu ⟨_, rfl⟩).1⟩
  refine linkedPartSub_le_linkedNarrowSub R hG τ ⟨N, fun q ↦ e ⟨_, hz q⟩,
    ⟨he.comp_continuous ((continuous_subtype_val.fst.prodMk
      (u.continuous.comp continuous_subtype_val.snd)).subtype_mk _),
    fun j ↦ (fun q : Point n L'.unop.len ↦ ((q.1, u q.2) : Point n a.len)) ⁻¹' W' j,
    fun j ↦ (hW' j).preimage (continuous_fst.prodMk (u.continuous.comp continuous_snd)),
    fun q ↦ ⟨heW ⟨_, hz q⟩, hG.piece hτσ _ (hGW' _ ⟨_, heW ⟨_, hz q⟩⟩)⟩⟩, fun p q hpq htq hpqR ↦ ?_⟩
  refine helink _ _ (congrArg u hpq :) ⟨?_, htq⟩
  rw [pointValue_piece hτσ, pointValue_piece hτσ] at hpqR
  exact hpqR

/-- **Small boxes.** When the fibre over each time of a member at one parameter, over its box
trimmed by one half, has a colouring by allowed open sets giving linked points one colour, its
pieces over small boxes there are linked narrow. -/
theorem exists_size_containsPieces_linkedNarrowSub (hR : IsClosed R) {d : Local.Index n}
    (y : ((fieldBord D).obj d) _⦋0⦌) {lo hi : Fin n → ℝ}
    (hlo : lo = fun j ↦ (Tower.trimGrid (Tower.halfScale 0) (StructuredFamily.family
      (y : StructuredFamily (fieldStructure D) _ _ _)).intervals j).lo 0 (stdSimplex.vertex 0))
    (hhi : hi = fun j ↦ (Tower.trimGrid (Tower.halfScale 0) (StructuredFamily.family
      (y : StructuredFamily (fieldStructure D) _ _ _)).intervals j).hi (Fin.last _)
        (stdSimplex.vertex 0))
    (hfib : ∀ v : Fin n → ℝ, ∃ (N : ℕ)
      (c : ↥{e | e ∈ Generic.memberOver (StructuredFamily.family
        (y : StructuredFamily (fieldStructure D) _ _ _)) (stdSimplex.vertex 0) lo hi ∧
          e.2 = v} → Fin N) (W : Fin N → Set (Point n 0)),
      IsLocallyConstant c ∧ (∀ j, IsOpen (W j)) ∧
      (∀ e, ((e.1, stdSimplex.vertex 0) : Point n 0) ∈ W (c e) ∧
        G (y : StructuredFamily (fieldStructure D) _ _ _) (W (c e))) ∧
      ∀ e e', ((e.1, value (y : StructuredFamily (fieldStructure D) _ _ _) ⟨_, e.2.1.1⟩),
        (e'.1, value (y : StructuredFamily (fieldStructure D) _ _ _) ⟨_, e'.2.1.1⟩)) ∈ R →
          c e = c e') :
    ∃ δ > 0, ∀ L H : Fin n → ℝ, (∀ i, H i - L i ≤ δ) → lo ≤ L → H ≤ hi →
      Tower.ContainsPieces (linkedNarrowSub R hG) 0
        (y : StructuredFamily (fieldStructure D) _ _ _) L H := by
  classical
  have hsub : Subsingleton (Canon.TopologicalSimplex (⦋0⦌ : SimplexCategory).len) :=
    inferInstanceAs (Subsingleton (stdSimplex ℝ (Fin 1)))
  subst hlo hhi
  let y' : StructuredFamily (fieldStructure D) _ _ ⦋0⦌ := y
  let s₀ : Canon.TopologicalSimplex (⦋0⦌ : SimplexCategory).len := stdSimplex.vertex 0
  let Lo : Fin n → ℝ := fun j ↦
    (Tower.trimGrid (Tower.halfScale 0) y'.family.intervals j).lo 0 s₀
  let Hi : Fin n → ℝ := fun j ↦
    (Tower.trimGrid (Tower.halfScale 0) y'.family.intervals j).hi (Fin.last _) s₀
  let T : Set (Point n (⦋0⦌ : SimplexCategory).len) :=
    (fun e ↦ (e, s₀)) '' Generic.memberOver y'.family s₀ Lo Hi
  have hT : IsCompact T := (Tower.isCompact_memberOver y'.family s₀ (Tower.halfScale 0) fun _ ↦
    show (1 / 2 : ℝ) < 1 by norm_num).image (continuous_id.prodMk continuous_const)
  have hTy : T ⊆ y'.family.total := by
    rintro _ ⟨e, he, rfl⟩
    exact he.1
  have hTmem : ∀ z ∈ T, z.1 ∈ Generic.memberOver y'.family s₀ Lo Hi := by
    rintro _ ⟨e, he, rfl⟩
    exact he
  let t : Point n (⦋0⦌ : SimplexCategory).len → Fin n → ℝ := fun z ↦ z.1.2
  have ht : Continuous t := continuous_snd.comp continuous_fst
  -- near each time one linked colouring works
  have key : ∀ v : Fin n → ℝ, ∃ r > 0, ∃ (N : ℕ) (d : ↥(T ∩ t ⁻¹' Metric.ball v r) → Fin N)
      (W : Fin N → Set (Point n (⦋0⦌ : SimplexCategory).len)), IsLocallyConstant d ∧
      (∀ j, IsOpen (W j)) ∧
      (∀ z, z.1 ∈ W (d z) ∧ G y' (W (d z))) ∧
      ∀ z z', t z.1 = t z'.1 → (pointValue y' ⟨z.1, hTy z.2.1⟩,
        pointValue y' ⟨z'.1, hTy z'.2.1⟩) ∈ R → d z = d z' := fun v ↦ by
    obtain ⟨N, c, W, hc, hW, hcW, hlink⟩ := hfib v
    let c' : ↥(T ∩ t ⁻¹' {v}) → Fin N := fun z ↦ c ⟨z.1.1, hTmem _ z.2.1, z.2.2⟩
    have hc' : IsLocallyConstant c' := hc.comp_continuous
      ((continuous_fst.comp continuous_subtype_val).subtype_mk _)
    have hval : ∀ z : ↥(T ∩ t ⁻¹' {v}), pointValue y' ⟨z.1, hTy z.2.1⟩ =
        (z.1.1, value y' ⟨(z.1.1, s₀), (hTmem _ z.2.1).1⟩) := fun z ↦
      Prod.ext rfl (congrArg (value y') (Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _))))
    let W₀ : Fin N → Set (Point n (⦋0⦌ : SimplexCategory).len) := fun j ↦
      if G y' (W j) then W j else ∅
    have hW₀ : ∀ j, IsOpen (W₀ j) := fun j ↦ by
      simp only [W₀]
      split_ifs
      exacts [hW j, isOpen_empty]
    obtain ⟨O, hO, d, hd, hdW, hdlink⟩ := exists_linked_colouring_nhds ht hT
      (isClosed_linkedPairs (σ := y') hR hTy) hW₀ hc' (fun z ↦ by
        have h := hcW ⟨z.1.1, hTmem _ z.2.1, z.2.2⟩
        simp only [W₀, c']
        rw [if_pos (by exact h.2)]
        have e : ((z.1.1, s₀) : Point n (⦋0⦌ : SimplexCategory).len) = z.1 :=
          Prod.ext rfl (Subsingleton.elim _ _)
        exact (congrArg (fun q ↦ q ∈ W (c _)) e).mp h.1)
      (fun z z' h ↦ hlink _ _ (by
        have h₁ := h.1
        rw [hval, hval] at h₁
        exact h₁))
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hO
    refine ⟨r, hr, N, fun z ↦ d ⟨z.1, z.2.1, hball z.2.2⟩, W,
      hd.comp_continuous (continuous_subtype_val.subtype_mk _), hW, fun z ↦ ?_,
      fun z z' hzz' h ↦ hdlink _ _ hzz' ⟨h, hzz'⟩⟩
    have h := hdW ⟨z.1, z.2.1, hball z.2.2⟩
    simp only [W₀] at h
    split_ifs at h with hG'
    · exact ⟨h, hG'⟩
    · exact absurd h (notMem_empty _)
  choose r hr N dcol W hdcol hW hdW hdlink using key
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (hT.image ht)
    (c := fun v : Fin n → ℝ ↦ Metric.ball v (r v)) (fun _ ↦ Metric.isOpen_ball)
    fun v _ ↦ mem_iUnion.2 ⟨v, Metric.mem_ball_self (hr _)⟩
  refine ⟨δ / 2, half_pos hδ, fun L H hLH hL hH d' L' τ u hτ hbox ↦ ?_⟩
  let τs : StructuredFamily (fieldStructure D) _ _ _ := τ
  have hin : ∀ p : τs.family.total, ((p.1.1, u p.1.2) : Point n _) ∈ T ∧
      p.1.1.2 ∈ Icc L H := fun p ↦ by
    have hb := τs.family.isBordismFamily_total.mem_box p.1 p.2
    have h₁ : p.1.1.2 ∈ Icc L H :=
      ⟨fun i ↦ ((hbox i (Nat.zero_le _) p.1.2).1.trans (hb i).1.le),
        fun i ↦ ((hb i).2.le.trans (hbox i (Nat.zero_le _) p.1.2).2)⟩
    have h₂ : (p.1.1, u p.1.2) ∈ y'.family.total := hτ.mem_total p.1 p.2
    refine ⟨⟨p.1.1, ⟨?_, hL.trans h₁.1, h₁.2.trans hH⟩, Prod.ext rfl (Subsingleton.elim _ _)⟩,
      h₁⟩
    rwa [Subsingleton.elim (u p.1.2) s₀] at h₂
  by_cases hne : Nonempty τs.family.total
  · obtain ⟨p₀⟩ := hne
    obtain ⟨v, hv⟩ := hleb p₀.1.1.2 ⟨_, (hin p₀).1, rfl⟩
    have hball : ∀ p : τs.family.total, p.1.1.2 ∈ Metric.ball v (r v) := fun p ↦ hv <| by
      rw [Metric.mem_ball, dist_pi_lt_iff hδ]
      intro j
      rw [Real.dist_eq, abs_lt]
      constructor <;>
        linarith [hLH j, (hin p).2.1 j, (hin p).2.2 j, (hin p₀).2.1 j, (hin p₀).2.2 j]
    let π : τs.family.total → ↥(T ∩ t ⁻¹' Metric.ball v (r v)) := fun p ↦
      ⟨(p.1.1, u p.1.2), (hin p).1, hball p⟩
    have hπ : Continuous π := ((continuous_subtype_val.fst).prodMk
      (u.continuous.comp continuous_subtype_val.snd)).subtype_mk _
    refine linkedPartSub_le_linkedNarrowSub R hG τ ⟨N v, fun p ↦ dcol v (π p),
      ⟨(hdcol v).comp_continuous hπ,
      fun j ↦ (fun q : Point n L'.unop.len ↦ ((q.1, u q.2) : Point n _)) ⁻¹' W v j,
      fun j ↦ (hW v j).preimage (continuous_fst.prodMk (u.continuous.comp continuous_snd)),
      fun p ↦ ⟨(hdW v (π p)).1, hG.piece hτ _ (hdW v (π p)).2⟩⟩, fun p q hpq htq hpqR ↦ ?_⟩
    rw [pointValue_piece hτ, pointValue_piece hτ] at hpqR
    exact hdlink v (π p) (π q) htq hpqR
  · exact linkedPartSub_le_linkedNarrowSub R hG τ ⟨1, fun _ ↦ 0,
      ⟨IsLocallyConstant.const _, fun _ ↦ univ, fun _ ↦ isOpen_univ,
        fun p ↦ absurd ⟨p⟩ hne⟩, fun _ _ _ _ _ ↦ rfl⟩

end CobordismSingularities.Excision
