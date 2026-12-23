/-
Diagrams with several basepoints from pointed families, joined when the families are.
-/
import Canon.Lemmas.FloerAnalysis.INV.Families
import Canon.Lemmas.FloerAnalysis.ISO.WitnessedSegments
import Canon.Lemmas.FloerAnalysis.MOV.MoveSymm

/-!
# Diagrams from pointed families

On the surface of a diagram with any number of basepoints every pointed family can be isotoped,
by fingers to the basepoints and a small translation, to one that crosses two given pointed
families and makes an admissible diagram with each, in both orders.  Hence steps between pointed
families on either side lift to admissible moves of diagrams, as long as only the isotopy class
of the family which stays is kept.

## Main results

* `FloerAnalysis.INV.IsGoodPair`: two families that make an admissible diagram.
* `FloerAnalysis.INV.exists_goodPair_of_steps`: steps of both families lift to admissible moves.
-/

open Set Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.INV

open HeegaardFloer.CurveFamily

variable {D : PointedDiagram} {a a' b b' : Fin D.d → Circle → D.Surface}

/-- A pointed family with the basepoints of a diagram is a family for diagrams on its surface. -/
theorem IsPointedFamily.isDiagramFamily (h : IsPointedFamily D.w a) :
    Isotopy.IsDiagramFamily D a :=
  ⟨h.isSmoothEmbedding, h.disjoint, h.notMem, h.component⟩

/-- The stationary isotopy of a pointed family to one with the same circles. -/
theorem IsPointedFamily.isSmoothCircleIsotopy (h : IsPointedFamily D.w a)
    (ha : range (range ∘ a') = range (range ∘ a)) :
    IsSmoothCircleIsotopy (range D.w) a a' :=
  ⟨fun i p => a i p.2, fun i => (h.isSmoothEmbedding i).contMDiff.comp contMDiff_snd, rfl,
    ha.symm, fun _ _ => ⟨fun i => ⟨h.isSmoothEmbedding i, disjoint_left.2 fun _ hx ⟨m, hm⟩ =>
      h.notMem m (hm ▸ mem_iUnion.2 ⟨i, hx⟩)⟩, h.disjoint⟩⟩

/-- Two families make an admissible diagram on the surface of `D` with its basepoints. -/
structure IsGoodPair (D : PointedDiagram) (a b : Fin D.d → Circle → D.Surface) : Prop where
  /-- The lower family. -/
  lower : IsPointedFamily D.w a
  /-- The upper family. -/
  upper : IsPointedFamily D.w b
  /-- They cross. -/
  crosses : Crosses a b
  /-- They are an admissible pair. -/
  admissible : Manifold3.IsAdmissibleDiagram univ a b (range D.w)

/-- The diagram of a good pair. -/
abbrev IsGoodPair.diagram (h : IsGoodPair D a b) : PointedDiagram :=
  Isotopy.withCircles h.lower.isDiagramFamily h.upper.isDiagramFamily h.crosses

/-- The two families of an admissible diagram are a good pair. -/
theorem isGoodPair_self (hD : D.IsAdmissible) : IsGoodPair D D.lower D.upper :=
  ⟨isPointedFamily_lower D, isPointedFamily_upper D, D.transverse, hD⟩

/-- The diagram of a good pair is admissible. -/
theorem IsGoodPair.isAdmissible (h : IsGoodPair D a b) : h.diagram.IsAdmissible :=
  h.admissible

/-- **A partner for two families.**  A pointed family is isotopic off the basepoints to one that
makes good pairs with two given pointed families in both orders. -/
theorem exists_partner (ha : IsPointedFamily D.w a) (ha' : IsPointedFamily D.w a')
    (hb : IsPointedFamily D.w b) :
    ∃ b₁, IsSmoothCircleIsotopy (range D.w) b b₁ ∧ IsGoodPair D a b₁ ∧ IsGoodPair D a' b₁ ∧
      IsGoodPair D b₁ a ∧ IsGoodPair D b₁ a' := by
  set U : Set D.Surface := ((⋃ i, range (a i)) ∪ ⋃ i, range (a' i))ᶜ with hU
  have hcl : ∀ {c : Fin D.d → Circle → D.Surface}, IsPointedFamily D.w c →
      IsClosed (⋃ i, range (c i)) := fun h => isClosed_iUnion_of_finite fun i =>
    (isCompact_range (h.isSmoothEmbedding i).isEmbedding.continuous).isClosed
  have hUo : IsOpen U := ((hcl ha).union (hcl ha')).isOpen_compl
  have hwU : range D.w ⊆ U := by
    rintro _ ⟨m, rfl⟩ (h | h)
    · exact ha.notMem m h
    · exact ha'.notMem m h
  have hd : ∀ {c : Fin D.d → Circle → D.Surface}, IsPointedFamily D.w c →
      Disjoint (range D.w) (⋃ i, range (c i)) := fun h =>
    disjoint_left.2 fun x ⟨m, hm⟩ hx => h.notMem m (hm ▸ hx)
  obtain ⟨b₁, T, -, -, hb₁, hiso, hx, hx', hw, hw'⟩ := Isotopy.exists_fingers_transverse
    hb.isDiagramFamily (finite_range D.w) subset_rfl (hd hb) hUo hwU ha.isDiagramFamily
    ha'.isDiagramFamily (disjoint_compl_left.mono_right subset_union_left)
    (disjoint_compl_left.mono_right subset_union_right)
  have hp : IsPointedFamily D.w b₁ :=
    ⟨hb₁.isSmoothEmbedding, hb₁.disjoint, hb₁.w_notMem, hb₁.component⟩
  exact ⟨b₁, hiso,
    ⟨ha, hp, Isotopy.crosses_swap hx, Isotopy.isAdmissible_withCircles ha.isDiagramFamily hb₁
      (Isotopy.crosses_swap hx) hw.symm⟩,
    ⟨ha', hp, Isotopy.crosses_swap hx', Isotopy.isAdmissible_withCircles ha'.isDiagramFamily hb₁
      (Isotopy.crosses_swap hx') hw'.symm⟩,
    ⟨hp, ha, hx, Isotopy.isAdmissible_withCircles hb₁ ha.isDiagramFamily hx hw⟩,
    ⟨hp, ha', hx', Isotopy.isAdmissible_withCircles hb₁ ha'.isDiagramFamily hx' hw'⟩⟩

/-- Good pairs with isotopic families give diagrams joined by an isotopy. -/
theorem IsGoodPair.areJoined_of_isotopy (h : IsGoodPair D a b) (h' : IsGoodPair D a' b')
    (ha : IsSmoothCircleIsotopy (range D.w) a a') (hb : IsSmoothCircleIsotopy (range D.w) b b') :
    h.diagram.AreJoinedByAdmissibleMoves ∅ h'.diagram ∅ :=
  MOV.areJoined_of_isMove h.isAdmissible h'.isAdmissible
    (.inr (.inl ⟨Diffeomorph.refl 𝓘(ℂ) D.Surface ∞, image_id _, image_empty _,
      by rw [union_empty]; exact ha, by rw [union_empty]; exact hb⟩))

/-- Good pairs with the same upper family and a lower step give joined diagrams. -/
theorem IsGoodPair.areJoined_of_lower (h : IsGoodPair D a b) (h' : IsGoodPair D a' b)
    (hs : IsFamilyStep D.w a a') :
    h.diagram.AreJoinedByAdmissibleMoves ∅ h'.diagram ∅ := by
  rcases hs.2.2 with hi | hsl
  · exact h.areJoined_of_isotopy h' hi (h.upper.isSmoothCircleIsotopy rfl)
  · exact MOV.areJoined_of_isMove h.isAdmissible h'.isAdmissible
      (.inr (.inr (.inl ⟨Diffeomorph.refl 𝓘(ℂ) D.Surface ∞, image_id _, image_empty _,
        .inr ⟨rfl, by rw [union_empty]; exact hsl⟩⟩)))

/-- Good pairs with the same lower family and an upper step give joined diagrams. -/
theorem IsGoodPair.areJoined_of_upper (h : IsGoodPair D a b) (h' : IsGoodPair D a b')
    (hs : IsFamilyStep D.w b b') :
    h.diagram.AreJoinedByAdmissibleMoves ∅ h'.diagram ∅ := by
  rcases hs.2.2 with hi | hsl
  · exact h.areJoined_of_isotopy h' (h.lower.isSmoothCircleIsotopy rfl) hi
  · exact MOV.areJoined_of_isMove h.isAdmissible h'.isAdmissible
      (.inr (.inr (.inl ⟨Diffeomorph.refl 𝓘(ℂ) D.Surface ∞, image_id _, image_empty _,
        .inl ⟨rfl, by rw [union_empty]; exact hsl⟩⟩)))

/-- **Steps lift to admissible moves.**  From a good pair, steps of both families lead through
admissible diagrams to a good pair whose lower family is isotopic to the last lower one and whose
upper family is the last upper one. -/
theorem exists_goodPair_of_steps (h : IsGoodPair D a b)
    (ha : Relation.ReflTransGen (IsFamilyStep D.w) a a')
    (hb : Relation.ReflTransGen (IsFamilyStep D.w) b b') :
    ∃ (a₁ : Fin D.d → Circle → D.Surface) (h₁ : IsGoodPair D a₁ b'),
      IsSmoothCircleIsotopy (range D.w) a' a₁ ∧
        h.diagram.AreJoinedByAdmissibleMoves ∅ h₁.diagram ∅ := by
  -- the lower circles move, the isotopy class of the upper ones stays
  obtain ⟨b₁, h₁, hiso₁, hj₁⟩ : ∃ (b₁ : Fin D.d → Circle → D.Surface) (h₁ : IsGoodPair D a' b₁),
      IsSmoothCircleIsotopy (range D.w) b b₁ ∧
        h.diagram.AreJoinedByAdmissibleMoves ∅ h₁.diagram ∅ := by
    clear hb
    induction ha with
    | refl =>
      exact ⟨b, h, h.upper.isSmoothCircleIsotopy rfl, MOV.areJoined_refl h.isAdmissible⟩
    | @tail c c' _ hs ih =>
      obtain ⟨b₁, h₁, hiso, hj⟩ := ih
      obtain ⟨b₂, hiso₂, g, g', -, -⟩ := exists_partner h₁.lower hs.2.1 h.upper
      exact ⟨b₂, g', hiso₂, MOV.areJoined_trans hj (MOV.areJoined_trans
        (h₁.areJoined_of_isotopy g (h₁.lower.isSmoothCircleIsotopy rfl)
          (MOV.isSmoothCircleIsotopy_trans (MOV.isSmoothCircleIsotopy_symm hiso) hiso₂))
        (g.areJoined_of_lower g' hs))⟩
  have hb' : Relation.ReflTransGen (IsFamilyStep D.w) b₁ b' :=
    (Relation.ReflTransGen.single
      ⟨h₁.upper, h.upper, .inl (MOV.isSmoothCircleIsotopy_symm hiso₁)⟩).trans hb
  clear hb hiso₁
  -- then the upper circles move, the isotopy class of the lower ones stays
  induction hb' with
  | refl => exact ⟨a', h₁, h₁.lower.isSmoothCircleIsotopy rfl, hj₁⟩
  | @tail c c' _ hs ih =>
    obtain ⟨a₁, g₁, hiso, hj⟩ := ih
    obtain ⟨a₂, hiso₂, -, -, g, g'⟩ := exists_partner g₁.upper hs.2.1 h₁.lower
    exact ⟨a₂, g', hiso₂, MOV.areJoined_trans hj (MOV.areJoined_trans
      (g₁.areJoined_of_isotopy g
        (MOV.isSmoothCircleIsotopy_trans (MOV.isSmoothCircleIsotopy_symm hiso) hiso₂)
        (g₁.upper.isSmoothCircleIsotopy rfl))
      (g.areJoined_of_upper g' hs))⟩

end FloerAnalysis.INV

end
