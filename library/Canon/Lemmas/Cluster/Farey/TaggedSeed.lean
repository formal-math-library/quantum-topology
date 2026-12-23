/-
Seeds of tagged triangulations of a Farey set.
-/
import Canon.Lemmas.Cluster.Farey.TaggedVariable
import Canon.Lemmas.Cluster.SemifieldSeed.FlipSystem
import Canon.Lemmas.FareySet.ArcMatrix
import Canon.Lemmas.MarkedSurface.ArcSystem.Presentation

/-!
# Seeds of tagged triangulations

A seed belongs to a labelled tagged triangulation when its cluster consists of the variables of
the tagged arcs and, whichever way the tagged triangulation is written as a triangulation with
changed tags, its matrix is that of the triangulation and its coefficient at an arc that no loop
encloses is that of the square around the arc, tagged by the change.

* `Cluster.Farey.CuspModel.IsArcCoefficient`, `IsArcCoefficient.of_square`,
  `IsArcCoefficient.of_presentations`.
* `Cluster.Farey.CuspModel.IsTaggedSeed`, `IsTaggedSeed.of_presentation`.
-/

open Set FareySet FareySet.IdealTriangulation MarkedSurface ClusterAlgebra

namespace Cluster.Farey

variable {C G κ : Type*} [CircularOrder C] [Group G] [MulAction G C]

/-- A pair is a possible side of a triangle of labelled arcs: on the boundary or a lift of one of
them. -/
def IsSideOf (Y : κ → ArcOrbit C G) (t : Sym2 C) : Prop :=
  ¬ IsInnerPair t ∨ ∃ i, Quotient.mk _ t = (Y i).1

variable {S X ι : Type*} [TopologicalSpace S] [TopologicalSpace X] [MulAction G X]
  [SimplyConnectedSpace X] {p : X → S} {cusp : C → Filter X}

/-- The sides of a triangle of labelled arcs are the edges of a triangulation with these arcs. -/
theorem isSideOf_iff {V : FareySet.IdealTriangulation G p cusp ι} {Y : κ → ArcOrbit C G}
    {e : κ ↪ ι} (hV : V.ArcsAt Y e) {a b : C} (hab : a ≠ b) :
    IsSideOf Y s(a, b) ↔ V.IsEdge s(a, b) :=
  (hV.isEdge_iff hab).symm

namespace CuspModel

variable {D L : Type*} [Field L] {H : Chart D L} {κ₀ : Type*} {label : Sym2 C → Option κ₀}
  {π : C × C × C → D} (M : CuspModel H G label π) {P F : Type*} [CoefficientSemifield P] [Field F]
  (E : H.Evaluation P F)

/-- The coefficient of every square around the arc labelled `i`, tagged by a set of points. -/
def IsArcCoefficient (σ : Set (CuspOrbit C G)) (Y : κ → ArcOrbit C G) (i : κ) (y : P) : Prop :=
  ∀ p q r s : C, sbtw p q r → sbtw r s p → Quotient.mk _ s(p, r) = (Y i).1 →
    IsSideOf Y s(p, q) → IsSideOf Y s(q, r) → IsSideOf Y s(r, s) → IsSideOf Y s(s, p) →
      y = M.coefficient E (mark σ p) (mark σ q) (mark σ r) (mark σ s)

variable [Finite D] [IsFareyAction G C] {M E}

/-- The coefficient of one square around an arc is that of all. -/
theorem IsArcCoefficient.of_square {V : FareySet.IdealTriangulation G p cusp ι}
    {Y : κ → ArcOrbit C G} {e : κ ↪ ι} (hV : V.ArcsAt Y e) {i : κ} {p₁ q₁ r₁ s₁ : C}
    (c₁ : IdealTriangulation.IsCorner V.label p₁ q₁ r₁)
    (c₂ : IdealTriangulation.IsCorner V.label r₁ s₁ p₁)
    (hi : Quotient.mk _ s(p₁, r₁) = (Y i).1) {σ : Set (CuspOrbit C G)} {y : P}
    (hy : y = M.coefficient E (mark σ p₁) (mark σ q₁) (mark σ r₁) (mark σ s₁)) :
    M.IsArcCoefficient E σ Y i y := by
  intro p q r s h1 h2 hd e1 e2 e3 e4
  have nel : ∀ {a b c : C}, sbtw a b c → a ≠ b := fun h e => sbtw_irrefl_left (e ▸ h)
  have hpr : V.IsEdge s(p, r) := V.isEdge_of_label_eq_some (hV.label_eq_iff.2 hd)
  rw [isSideOf_iff hV (nel h1)] at e1
  rw [isSideOf_iff hV (nel h1.cyclic_left)] at e2
  rw [isSideOf_iff hV (nel h2)] at e3
  rw [isSideOf_iff hV (nel h2.cyclic_left)] at e4
  have d1 : IdealTriangulation.IsCorner V.label p q r := ⟨h1, e1, e2, V.isEdge_comm.1 hpr⟩
  have d2 : IdealTriangulation.IsCorner V.label r s p := ⟨h2, e3, e4, hpr⟩
  obtain ⟨g, hg⟩ := Quotient.exact (hi.trans hd.symm)
  rw [Sym2.map_mk, Sym2.eq_iff] at hg
  have hsmul : ∀ {v x y : C}, IdealTriangulation.IsCorner V.label v x y →
      IdealTriangulation.IsCorner V.label (g • v) (g • x) (g • y) := fun h =>
    (isCorner_smul_iff (fun g x y => V.label_smul_mk g x y) g).2 h
  have hc := M.coefficient_smul E g (p := mark σ p₁) (q := mark σ q₁) (r := mark σ r₁)
    (s := mark σ s₁) (nel c₁.1) (nel c₂.1) (nel c₂.1.cyclic_left).symm (nel c₁.1.cyclic_left)
  simp only [mark_fst, ← mark_smul] at hc
  rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain rfl := IsCorner.unique V.not_crosses (IsCorner.rotate (IsCorner.rotate d1))
      (IsCorner.rotate (IsCorner.rotate (hsmul c₁)))
    obtain rfl := IsCorner.unique V.not_crosses (IsCorner.rotate (IsCorner.rotate d2))
      (IsCorner.rotate (IsCorner.rotate (hsmul c₂)))
    rw [hy, hc]
  · obtain rfl := IsCorner.unique V.not_crosses (IsCorner.rotate (IsCorner.rotate d1))
      (IsCorner.rotate (IsCorner.rotate (hsmul c₂)))
    obtain rfl := IsCorner.unique V.not_crosses (IsCorner.rotate (IsCorner.rotate d2))
      (IsCorner.rotate (IsCorner.rotate (hsmul c₁)))
    rw [hy, ← hc, M.coefficient_half_turn]

omit [Finite D] in
/-- The coefficient at an arc that is enclosed in neither of two presentations of one tagged
triangulation is that of both. -/
theorem IsArcCoefficient.of_presentations [Finite κ] {T : FareySet.IdealTriangulation G p cusp ι}
    {hι : T.HasEnoughEdges} {σ τ : Set (CuspOrbit C G)} {Y₁ Y₂ : κ → ArcOrbit C G}
    (hi₁ : Function.Injective Y₁) (h₁ : (T.arcSystem hι).IsTriangulation (range Y₁))
    (hi₂ : Function.Injective Y₂) (h₂ : (T.arcSystem hι).IsTriangulation (range Y₂))
    (htag : ∀ i, ((T.arcSystem hι).tag (Y₁ i)).toggle σ = ((T.arcSystem hι).tag (Y₂ i)).toggle τ)
    {i : κ} (hn₁ : ∀ l o, ¬ IsLoopAround (Y₁ l) (Y₁ i) o)
    (hn₂ : ∀ l o, ¬ IsLoopAround (Y₂ l) (Y₂ i) o) {y : P}
    (hy : M.IsArcCoefficient E σ Y₁ i y) : M.IsArcCoefficient E τ Y₂ i y := by
  obtain ⟨e, he, hcase⟩ :=
    ArcSystem.exists_perm_of_toggle_tag_eq (S := T.arcSystem hι) hi₁ hi₂ h₁ h₂ htag
  have hei : e i = i := ArcSystem.perm_apply_eq_self (S := T.arcSystem hι) he hcase hn₁ hn₂
  have hside : ∀ {t : Sym2 C}, IsSideOf Y₂ t ↔ IsSideOf Y₁ t := fun {t} => or_congr_right
    ⟨fun ⟨j, hj⟩ => ⟨e j, he j ▸ hj⟩,
      fun ⟨j, hj⟩ => ⟨e.symm j, by rw [he, e.apply_symm_apply]; exact hj⟩⟩
  obtain ⟨V, ε, hV⟩ := T.exists_arcsAt hι hi₁ h₁
  have hmem : ∀ {j : κ} {a b : C}, Quotient.mk _ s(a, b) = (Y₁ j).1 →
      CuspOrbit.mk a ∈ (Y₁ j).ends ∧ CuspOrbit.mk b ∈ (Y₁ j).ends := fun {j a b} h => by
    obtain ⟨hia, hsa⟩ := ArcOrbit.isSimplePair_of_mk_eq h
    rw [show Y₁ j = ArcOrbit.mk _ hia hsa from Subtype.ext h.symm, ArcOrbit.ends_mk]
    exact ⟨mem_insert _ _, mem_insert_of_mem _ rfl⟩
  have hmark : ∀ {v : C} (j : κ), CuspOrbit.mk v ∈ (Y₁ j).ends →
      ¬ IsLoopAround (Y₁ (e j)) (Y₁ j) (CuspOrbit.mk v) → mark σ v = mark τ v :=
    fun j hj hne => mark_congr fun hp => ArcSystem.mem_iff_mem_of_presentations
      (S := T.arcSystem hι) he hcase htag ⟨_, rfl, hp⟩ hj hne
  -- a third cusp of a face at the arc
  have hapex : ∀ {a b c : C}, Quotient.mk _ s(a, c) = (Y₁ i).1 →
      IdealTriangulation.IsCorner V.label b c a → mark σ b = mark τ b := by
    intro a b c hac hc
    by_cases hp : IsPunctureCusp G b
    swap
    · rw [mark_of_not_isPunctureCusp σ hp, mark_of_not_isPunctureCusp τ hp]
    obtain ⟨j, hj⟩ := ((hV.isEdge_iff (IsEdge.ne (T := V) hc.2.1)).1 hc.2.1).resolve_left
      (not_not_intro (hp.isInnerPair (IsEdge.ne (T := V) hc.2.1)))
    refine hmark j (hmem hj).1 fun hl => ?_
    have hba : V.IsEdge s(b, a) := V.isEdge_comm.1 hc.2.2.2
    obtain ⟨k, hk⟩ := ((hV.isEdge_iff (IsEdge.ne (T := V) hba)).1 hba).resolve_left
      (not_not_intro (hp.isInnerPair (IsEdge.ne (T := V) hba)))
    have hkj : Y₁ k = Y₁ j := (h₁.enclosed (S := T.arcSystem hι) hl (mem_range_self _)).2 _
      (mem_range_self _) (hmem hk).1
    obtain ⟨l, -, a', -, hla, hl', ha'⟩ := exists_isLoopAround_of_corner
      (show V.HasEnoughEdges from hι) hc (label_eq_of_mk_eq (hj.trans (hkj ▸ hk.symm)))
    obtain rfl : l = Y₁ i := Subtype.ext (by rw [← hl', ← hac, Sym2.eq_swap])
    obtain rfl : a' = Y₁ j := Subtype.ext (ha'.symm.trans hj)
    have hji : e j = i := hi₁ (T.eq_of_isLoopAround_isLoopAround hι h₁ (mem_range_self _)
      (mem_range_self _) hl hla)
    exact ArcSystem.ne_of_isLoop (S := T.arcSystem hι) hla
      (congrArg Y₁ (e.injective (hji.trans hei.symm))).symm
  intro p q r s h1 h2 hd e1 e2 e3 e4
  rw [hside] at e1 e2 e3 e4
  rw [he, hei] at hd
  have hne : ¬ ∃ o, IsLoopAround (Y₁ (e i)) (Y₁ i) o := fun ⟨o, h⟩ =>
    ArcSystem.ne_of_isLoop (S := T.arcSystem hι) h (congrArg Y₁ hei)
  have nel : ∀ {a b c : C}, sbtw a b c → a ≠ b := fun h e => sbtw_irrefl_left (e ▸ h)
  have hpr : V.IsEdge s(p, r) := V.isEdge_of_label_eq_some (hV.label_eq_iff.2 hd)
  have d1 : IdealTriangulation.IsCorner V.label q r p := ⟨h1.cyclic_left,
    (isSideOf_iff hV (nel h1.cyclic_left)).1 e2, V.isEdge_comm.1 hpr,
    (isSideOf_iff hV (nel h1)).1 e1⟩
  have d2 : IdealTriangulation.IsCorner V.label s p r := ⟨h2.cyclic_left,
    (isSideOf_iff hV (nel h2.cyclic_left)).1 e4, hpr, (isSideOf_iff hV (nel h2)).1 e3⟩
  rw [← hmark i (hmem hd).1 fun h => hne ⟨_, h⟩, ← hmark i (hmem hd).2 fun h => hne ⟨_, h⟩,
    ← hapex hd d1, ← hapex (by rwa [Sym2.eq_swap]) d2]
  exact hy p q r s h1 h2 hd e1 e2 e3 e4

variable (M E) [DecidableEq ι] {T : FareySet.IdealTriangulation G p cusp ι}
  {hι : T.HasEnoughEdges} [Algebra (MonoidAlgebra ℤ P) F]

/-- A seed of a labelled tagged triangulation. -/
structure IsTaggedSeed (lab : κ → (T.arcSystem hι).Tagged) (S : SemifieldSeed P F κ) : Prop where
  /-- The labelling is one of a tagged triangulation. -/
  isLabelling : Cluster.FlipSystem.IsLabelling (ArcSystem.Tagged.Compatible (S := T.arcSystem hι))
    lab
  /-- The cluster consists of the variables of the tagged arcs. -/
  cluster_eq : S.x = fun i => M.taggedVar E (lab i)
  /-- The matrix is that of the triangulation under any presentation. -/
  isArcMatrix : ∀ {σ : Set (CuspOrbit C G)} {Y : κ → ArcOrbit C G}, Function.Injective Y →
    (T.arcSystem hι).IsTriangulation (range Y) →
    (∀ i, lab i = ((T.arcSystem hι).tag (Y i)).toggle σ) → IsArcMatrix ι p cusp Y S.B
  /-- The coefficient at an arc that no loop encloses is that of its square. -/
  isArcCoefficient : ∀ {σ : Set (CuspOrbit C G)} {Y : κ → ArcOrbit C G}, Function.Injective Y →
    (T.arcSystem hι).IsTriangulation (range Y) →
    (∀ i, lab i = ((T.arcSystem hι).tag (Y i)).toggle σ) →
    ∀ {i}, (∀ l q, ¬ IsLoopAround (Y l) (Y i) q) → M.IsArcCoefficient E σ Y i (S.y i)

variable {M E}

omit [Finite D] in
/-- A seed belongs to a tagged triangulation when one presentation gives its matrix and, arc by
arc, one presentation in which the arc is not enclosed gives its coefficient. -/
theorem IsTaggedSeed.of_presentations [Finite κ] {lab : κ → (T.arcSystem hι).Tagged}
    {S : SemifieldSeed P F κ}
    (hlab : Cluster.FlipSystem.IsLabelling (ArcSystem.Tagged.Compatible (S := T.arcSystem hι)) lab)
    (hx : S.x = fun i => M.taggedVar E (lab i)) {σ : Set (CuspOrbit C G)}
    {Y : κ → ArcOrbit C G} (hi : Function.Injective Y)
    (hY : (T.arcSystem hι).IsTriangulation (range Y))
    (htag : ∀ i, lab i = ((T.arcSystem hι).tag (Y i)).toggle σ) (hB : IsArcMatrix ι p cusp Y S.B)
    (hy : ∀ i, ∃ (τ : Set (CuspOrbit C G)) (Z : κ → ArcOrbit C G), Function.Injective Z ∧
      (T.arcSystem hι).IsTriangulation (range Z) ∧
      (∀ j, lab j = ((T.arcSystem hι).tag (Z j)).toggle τ) ∧
      (∀ l o, ¬ IsLoopAround (Z l) (Z i) o) ∧ M.IsArcCoefficient E τ Z i (S.y i)) :
    M.IsTaggedSeed E lab S where
  isLabelling := hlab
  cluster_eq := hx
  isArcMatrix {τ Z} hi' hZ htag' := by
    obtain ⟨e, he, hcase⟩ := ArcSystem.exists_perm_of_toggle_tag_eq (S := T.arcSystem hι) hi hi'
      hY hZ (σ := σ) (τ := τ) fun i => (htag i).symm.trans (htag' i)
    rw [show Z = Y ∘ e from funext he]
    have hrow : ∀ i x, S.B (e i) x = S.B i x ∧ S.B x (e i) = S.B x i := fun i x => by
      rcases hcase i with h | ⟨b, h | h⟩
      · rw [h]; exact ⟨rfl, rfl⟩
      · exact ⟨(isArcMatrix_pair hB h x).1.symm, (isArcMatrix_pair hB h x).2.symm⟩
      · exact isArcMatrix_pair hB h x
    convert isArcMatrix_relabel hB e using 1
    ext i j
    rw [Matrix.submatrix_apply, (hrow i _).1, (hrow j _).2]
  isArcCoefficient {τ Z} hi' hZ htag' i hn := by
    obtain ⟨τ₁, Z₁, hi₁, hZ₁, htag₁, hn₁, hy₁⟩ := hy i
    exact hy₁.of_presentations hi₁ hZ₁ hi' hZ (fun j => (htag₁ j).symm.trans (htag' j)) hn₁ hn

omit [Finite D] in
/-- A seed belongs to a tagged triangulation written as a triangulation with changed tags when it
has its matrix and the coefficients of the squares, the tags changed at the puncture for an
enclosed arc. -/
theorem IsTaggedSeed.of_presentation [Finite κ] [DecidableEq κ]
    {lab : κ → (T.arcSystem hι).Tagged} {S : SemifieldSeed P F κ}
    (hlab : Cluster.FlipSystem.IsLabelling (ArcSystem.Tagged.Compatible (S := T.arcSystem hι)) lab)
    (hx : S.x = fun i => M.taggedVar E (lab i)) {σ : Set (CuspOrbit C G)}
    {Y : κ → ArcOrbit C G} (hi : Function.Injective Y)
    (hY : (T.arcSystem hι).IsTriangulation (range Y))
    (htag : ∀ i, lab i = ((T.arcSystem hι).tag (Y i)).toggle σ) (hB : IsArcMatrix ι p cusp Y S.B)
    (hy : ∀ i, (∀ l o, ¬ IsLoopAround (Y l) (Y i) o) → M.IsArcCoefficient E σ Y i (S.y i))
    (hy' : ∀ i l o, IsLoopAround (Y l) (Y i) o →
      M.IsArcCoefficient E (symmDiff {o} σ) (Y ∘ Equiv.swap i l) i (S.y i)) :
    M.IsTaggedSeed E lab S := by
  refine .of_presentations hlab hx hi hY htag hB fun i => ?_
  by_cases h : ∃ l o, IsLoopAround (Y l) (Y i) o
  · obtain ⟨l, o, h⟩ := h
    refine ⟨symmDiff {o} σ, Y ∘ Equiv.swap i l, hi.comp (Equiv.injective _),
      by rwa [EquivLike.range_comp],
      fun j => (htag j).trans (hY.toggle_tag_swap (S := T.arcSystem hι) hi h σ j).symm,
      fun m o' hm => ?_, hy' i l o h⟩
    simp only [Function.comp_apply, Equiv.swap_apply_left] at hm
    exact (T.arcSystem hι).not_isLoop_of_isLoop hm _ _ h
  · push Not at h
    exact ⟨σ, Y, hi, hY, htag, h, hy i h⟩

end CuspModel

end Cluster.Farey
