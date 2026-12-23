import Canon.Jacobi.Wheeling
import Canon.Jacobi.TreeDiagram
import Canon.Lemmas.Jacobi.TreeIso
import Canon.Lemmas.Jacobi.GlueSumLeft
import Canon.Lemmas.Jacobi.Wheeling.LinkKernel

/-!
# The gluing pairing of spaces of Jacobi diagrams

A mixed diagram `C`, with legs on a skeleton and free legs labelled by a set `Y`, is paired with
an open diagram `D` whose legs are labelled by `Y`: every leg of `D` is joined to a labelled leg
of `C` with the same label, in each possible way, and the diagrams in which no labelled leg of
`C` is left are added up. The result is a combination of diagrams on the skeleton alone.

## Main definitions

* `Jacobi.TangleDiagram.IsJoining`: the ways of joining the legs of an open diagram to labelled
  legs of a mixed diagram, label by label.
* `Jacobi.TangleDiagram.joinSum`: the sum of the diagrams joined in these ways.
* `Jacobi.TangleSpace.skeletonPart`: the projection of the space of mixed diagrams onto the
  space of the diagrams on the skeleton.
* `Jacobi.gluingPairing`: the pairing of the spaces of diagrams.
-/

namespace Jacobi

namespace TangleDiagram

variable {S Y : Type}

/-- The open diagram of one colour that underlies a diagram with legs of the colours `Y`: the
same graph, the colours forgotten. -/
noncomputable abbrev forgetColours (D : TangleDiagram Y) : TangleDiagram Unit where
  V := D.V
  L := D.L
  graph := D.graph
  legs := fun _ => Finset.univ.toList
  legs_nodup := fun _ => Finset.nodup_toList _
  legs_disjoint := fun u u' h => absurd (Subsingleton.elim u u') h
  legs_cover := fun l => ⟨(), Finset.mem_toList.mpr (Finset.mem_univ l)⟩
  linked_leg := D.linked_leg

/-- A way of joining the legs of the open diagram `D`, with legs labelled by `Y`, to labelled
legs of the mixed diagram `C`, whose sites are the components `Sum.inl s` of the skeleton and
the labels `Sum.inr y`: an injective map `φ` from the legs of `D` to the legs of `C` that sends
every leg with the label `y` to a leg with the label `y`, such that joining each leg `l` to the
leg `φ l` by an edge gives a diagram again: no circle without vertices closes, and every
connected component keeps a leg. -/
def IsJoining (D : TangleDiagram Y) (C : TangleDiagram (S ⊕ Y)) (φ : D.L ↪ C.L) : Prop :=
  (∀ y, ∀ l ∈ D.legs y, φ l ∈ C.legs (Sum.inr y)) ∧ D.forgetColours.GlueAdmissible C φ

open Classical in
/-- The sum of all ways of joining the legs of the open diagram `D` to labelled legs of the
mixed diagram `C`, label by label: the sum of the classes of the joined diagrams. -/
noncomputable def joinSum (k : Type*) [CommRing k] (κ : S ⊕ Y → SiteKind) (D : TangleDiagram Y)
    (C : TangleDiagram (S ⊕ Y)) : TangleSpace k κ :=
  ∑ φ : D.L ↪ C.L,
    if h : D.IsJoining C φ then TangleSpace.of k κ (D.forgetColours.glueInto C φ h.2) else 0

/-- The sum of the joined diagrams is a sum of glued diagrams, each leg of the open diagram
being glued at the site of its label. -/
theorem joinSum_eq_glueSum (k : Type*) [CommRing k] (κ : S ⊕ Y → SiteKind) (D : TangleDiagram Y)
    (C : TangleDiagram (S ⊕ Y)) :
    D.joinSum k κ C = D.forgetColours.glueSum k κ (fun l => Sum.inr (D.site l)) C := by
  classical
  unfold joinSum glueSum
  refine Finset.sum_congr rfl fun φ _ => ?_
  have hiff : (∀ y, ∀ l ∈ D.legs y, φ l ∈ C.legs (Sum.inr y))
      ↔ ∀ l, φ l ∈ C.legs (Sum.inr (D.site l)) :=
    ⟨fun h l => h _ l (D.mem_legs_site l), fun h y l hl => by
      have hm : φ l ∈ C.legs (Sum.inr (D.site l)) := h l
      rwa [D.site_eq_of_mem hl] at hm⟩
  by_cases hφ : D.IsJoining C φ
  · rw [dif_pos hφ, dif_pos ⟨hiff.mp hφ.1, hφ.2⟩]
  · rw [dif_neg hφ, dif_neg fun h => hφ ⟨hiff.mpr h.1, h.2⟩]

/-- The sum of the joined diagrams takes the same value on identified mixed diagrams. -/
theorem joinSum_iso_right (k : Type*) [CommRing k] (κ : S ⊕ Y → SiteKind) (D : TangleDiagram Y)
    {C C' : TangleDiagram (S ⊕ Y)} (h : Iso κ C C') : D.joinSum k κ C' = D.joinSum k κ C := by
  rw [joinSum_eq_glueSum, joinSum_eq_glueSum]
  exact glueSum_iso_right _ k κ _ h

/-- The sum of the joined diagrams takes the same value on identified open diagrams. -/
theorem joinSum_iso_left (k : Type*) [CommRing k] (κ : S ⊕ Y → SiteKind) {D D' : TangleDiagram Y}
    (h : Iso (fun _ : Y => SiteKind.asterisk) D D') (C : TangleDiagram (S ⊕ Y)) :
    D'.joinSum k κ C = D.joinSum k κ C := by
  obtain ⟨f, g, hgraph, hlegs⟩ := h
  rw [joinSum_eq_glueSum, joinSum_eq_glueSum]
  refine Eq.trans ?_ (glueSum_iso_left k κ (C := D.forgetColours) (C' := D'.forgetColours) f g
    hgraph _ C)
  refine congrArg (fun A => D'.forgetColours.glueSum k κ A C) (funext fun l => ?_)
  have e := site_of_iso g hlegs (g.symm l)
  rw [g.apply_symm_apply] at e
  exact congrArg Sum.inr e

/-- The sum of the joined diagrams changes sign when the cyclic order at a vertex of the mixed
diagram is reversed. -/
theorem joinSum_swapSlots_right (k : Type*) [CommRing k] (κ : S ⊕ Y → SiteKind)
    (D : TangleDiagram Y) (C : TangleDiagram (S ⊕ Y)) (v : C.V) {i j : Fin 3} (hij : i ≠ j) :
    D.joinSum k κ (C.swapSlots v i j) = - D.joinSum k κ C := by
  rw [joinSum_eq_glueSum, joinSum_eq_glueSum]
  exact glueSum_swapSlots_right _ C k κ _ v hij

/-- The sum of the joined diagrams changes sign when the cyclic order at a vertex of the open
diagram is reversed. -/
theorem joinSum_swapSlots_left (k : Type*) [CommRing k] (κ : S ⊕ Y → SiteKind)
    (D : TangleDiagram Y) (C : TangleDiagram (S ⊕ Y)) (v : D.V) {i j : Fin 3} (hij : i ≠ j) :
    (D.swapSlots v i j).joinSum k κ C = - D.joinSum k κ C := by
  rw [joinSum_eq_glueSum, joinSum_eq_glueSum]
  exact glueSum_swapSlots_left D.forgetColours C k κ _ v hij

/-- The sum of the joined diagrams respects the IHX relation of the mixed diagram. -/
theorem joinSum_ihx_right (k : Type*) [CommRing k] (κ : S ⊕ Y → SiteKind) (D : TangleDiagram Y)
    (C : TangleDiagram (S ⊕ Y)) (v w : C.V)
    (hC : C.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hvw : v ≠ w) :
    D.joinSum k κ C = D.joinSum k κ (C.ihxSwap v w 1 hC (by decide))
      + D.joinSum k κ (C.ihxSwap v w 2 hC (by decide)) := by
  rw [joinSum_eq_glueSum, joinSum_eq_glueSum, joinSum_eq_glueSum]
  exact glueSum_ihx_right _ C k κ _ v w hC hvw

/-- The sum of the joined diagrams respects the IHX relation of the open diagram. -/
theorem joinSum_ihx_left (k : Type*) [CommRing k] (κ : S ⊕ Y → SiteKind) (D : TangleDiagram Y)
    (C : TangleDiagram (S ⊕ Y)) (v w : D.V)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hvw : v ≠ w) :
    D.joinSum k κ C = (D.ihxSwap v w 1 hD (by decide)).joinSum k κ C
      + (D.ihxSwap v w 2 hD (by decide)).joinSum k κ C := by
  rw [joinSum_eq_glueSum, joinSum_eq_glueSum, joinSum_eq_glueSum]
  exact glueSum_ihx_left D.forgetColours C k κ _ v w hD hvw

/-- The sum of the joined diagrams respects the STU relations of the mixed diagram, when the
labels are free colours. -/
theorem joinSum_stu (k : Type*) [CommRing k] (κ : S ⊕ Y → SiteKind)
    (hy : ∀ y, κ (Sum.inr y) = SiteKind.asterisk ∨ κ (Sum.inr y) = SiteKind.circledAsterisk)
    (D : TangleDiagram Y) (C : TangleDiagram (S ⊕ Y)) (t : S ⊕ Y) (l₁ l₂ : List C.L)
    (p q : C.L) (hpq : p ≠ q) (ht : κ t = SiteKind.interval ∨ κ t = SiteKind.circle)
    (hl : C.legs t = l₁ ++ p :: q :: l₂) :
    D.joinSum k κ (C.fuse p q hpq)
      = D.joinSum k κ C - D.joinSum k κ (C.permLegs (Equiv.swap p q)) := by
  rw [joinSum_eq_glueSum, joinSum_eq_glueSum, joinSum_eq_glueSum]
  exact glueSum_stu _ C k κ _ t (fun l e => by
    rw [← e] at ht
    rcases hy (D.site l) with h | h <;> rcases ht with ht | ht <;> rw [h] at ht <;> cases ht)
    l₁ l₂ p q hpq ht hl

/-- The sum of the joined diagrams respects the link relations of the mixed diagram: those of a
colour of the skeleton side always, and those of a label when it is the only label. -/
theorem joinSum_link (k : Type*) [CommRing k] [Invertible (2 : k)] (κ : S ⊕ Y → SiteKind)
    (D : TangleDiagram Y) (C : TangleDiagram (S ⊕ Y)) (t : S ⊕ Y)
    (hY : ∀ y, t = Sum.inr y → Subsingleton Y) (ℓ : C.L)
    (ht : κ t = SiteKind.circledAsterisk) (hℓ : ℓ ∈ C.legs t) :
    ∑ v : {v : C.L // v ≠ ℓ},
      (if v.1 ∈ C.legs t then D.joinSum k κ (C.fuse v.1 ℓ v.2) else 0) = 0 := by
  simp only [joinSum_eq_glueSum]
  rcases t with s | y
  · exact glueSum_link _ C k κ _ (Sum.inl s) (fun l => Sum.inr_ne_inl) ℓ ht hℓ
  · have : Subsingleton Y := hY y rfl
    have hA : (fun l : D.L => (Sum.inr (D.site l) : S ⊕ Y)) = fun _ => Sum.inr y :=
      funext fun l => congrArg Sum.inr (Subsingleton.elim _ _)
    rw [hA]
    simp only [glueSum_const]
    exact diffOp_link D.forgetColours C k κ (Sum.inr y) (Sum.inr y) ℓ ht hℓ

/-- A mixed diagram without labelled legs, as a diagram on the skeleton. -/
def skeletonPart (C : TangleDiagram (S ⊕ Y)) (h : ∀ y, C.numLegs (Sum.inr y) = 0) :
    TangleDiagram S where
  V := C.V
  L := C.L
  graph := C.graph
  legs := fun s => C.legs (Sum.inl s)
  legs_nodup := fun s => C.legs_nodup (Sum.inl s)
  legs_disjoint := fun s t hst => C.legs_disjoint (Sum.inl s) (Sum.inl t) fun e =>
    hst (Sum.inl_injective e)
  legs_cover := fun l => by
    obtain ⟨o, ho⟩ := C.legs_cover l
    cases o with
    | inl s => exact ⟨s, ho⟩
    | inr y => rw [List.length_eq_zero_iff.mp (h y)] at ho; cases ho
  linked_leg := C.linked_leg

open Classical in
/-- The class on the skeleton of a mixed diagram: the class of the diagram itself, read on the
skeleton, when it has no labelled legs, and zero when it has a labelled leg. -/
noncomputable def skeletonClass (k : Type*) [CommRing k] (κ : S ⊕ Y → SiteKind)
    (C : TangleDiagram (S ⊕ Y)) : TangleSpace k (fun s => κ (Sum.inl s)) :=
  if h : ∀ y, C.numLegs (Sum.inr y) = 0 then TangleSpace.of k _ (C.skeletonPart h) else 0

/-- Identified mixed diagrams have the same class on the skeleton. -/
theorem skeletonClass_iso (k : Type*) [CommRing k] (κ : S ⊕ Y → SiteKind)
    {C C' : TangleDiagram (S ⊕ Y)} (h : Iso κ C C') :
    C'.skeletonClass k κ = C.skeletonClass k κ := by
  have hn : ∀ t, C'.numLegs t = C.numLegs t := fun t => TangleSpace.numLegs_eq_of_iso h t
  unfold skeletonClass
  by_cases hC : ∀ y, C.numLegs (Sum.inr y) = 0
  · rw [dif_pos hC, dif_pos fun y => (hn _).trans (hC y)]
    obtain ⟨f, g, hg, hl⟩ := h
    exact TangleSpace.of_iso ⟨f, g, hg, fun s => hl (Sum.inl s)⟩
  · rw [dif_neg hC, dif_neg fun hC' => hC fun y => (hn _).symm.trans (hC' y)]

/-- The class on the skeleton changes sign when the cyclic order at a vertex is reversed. -/
theorem skeletonClass_swapSlots (k : Type*) [CommRing k] (κ : S ⊕ Y → SiteKind)
    (C : TangleDiagram (S ⊕ Y)) (v : C.V) {i j : Fin 3} (hij : i ≠ j) :
    (C.swapSlots v i j).skeletonClass k κ = - C.skeletonClass k κ := by
  by_cases hC : ∀ y, C.numLegs (Sum.inr y) = 0
  · have e : (C.swapSlots v i j).skeletonClass k κ
        = TangleSpace.of k (fun s => κ (Sum.inl s)) ((C.skeletonPart hC).swapSlots v i j) :=
      dif_pos hC
    rw [e, skeletonClass, dif_pos hC]
    exact TangleSpace.of_swapSlots (C.skeletonPart hC) v hij
  · have e : (C.swapSlots v i j).skeletonClass k κ = 0 := dif_neg hC
    rw [e, skeletonClass, dif_neg hC, neg_zero]

/-- The class on the skeleton respects the IHX relation. -/
theorem skeletonClass_ihx (k : Type*) [CommRing k] (κ : S ⊕ Y → SiteKind)
    (C : TangleDiagram (S ⊕ Y)) (v w : C.V)
    (hC : C.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hvw : v ≠ w) :
    C.skeletonClass k κ = (C.ihxSwap v w 1 hC (by decide)).skeletonClass k κ
      + (C.ihxSwap v w 2 hC (by decide)).skeletonClass k κ := by
  by_cases h0 : ∀ y, C.numLegs (Sum.inr y) = 0
  · have e1 : (C.ihxSwap v w 1 hC (by decide)).skeletonClass k κ
        = TangleSpace.of k (fun s => κ (Sum.inl s))
          ((C.skeletonPart h0).ihxSwap v w 1 hC (by decide)) := dif_pos h0
    have e2 : (C.ihxSwap v w 2 hC (by decide)).skeletonClass k κ
        = TangleSpace.of k (fun s => κ (Sum.inl s))
          ((C.skeletonPart h0).ihxSwap v w 2 hC (by decide)) := dif_pos h0
    rw [e1, e2, skeletonClass, dif_pos h0]
    exact TangleSpace.of_ihx (C.skeletonPart h0) hC hvw
  · have e1 : (C.ihxSwap v w 1 hC (by decide)).skeletonClass k κ = 0 := dif_neg h0
    have e2 : (C.ihxSwap v w 2 hC (by decide)).skeletonClass k κ = 0 := dif_neg h0
    rw [e1, e2, skeletonClass, dif_neg h0, add_zero]

/-- The class on the skeleton respects the STU relations, when the labels are free colours. -/
theorem skeletonClass_stu (k : Type*) [CommRing k] (κ : S ⊕ Y → SiteKind)
    (hy : ∀ y, κ (Sum.inr y) = SiteKind.asterisk ∨ κ (Sum.inr y) = SiteKind.circledAsterisk)
    (C : TangleDiagram (S ⊕ Y)) (t : S ⊕ Y) (l₁ l₂ : List C.L) (p q : C.L) (hpq : p ≠ q)
    (ht : κ t = SiteKind.interval ∨ κ t = SiteKind.circle)
    (hl : C.legs t = l₁ ++ p :: q :: l₂) :
    (C.fuse p q hpq).skeletonClass k κ
      = C.skeletonClass k κ - (C.permLegs (Equiv.swap p q)).skeletonClass k κ := by
  obtain ⟨s, rfl⟩ : ∃ s : S, t = Sum.inl s := by
    rcases t with s | y
    · exact ⟨s, rfl⟩
    · rcases hy y with h | h <;> rcases ht with ht | ht <;> rw [h] at ht <;> cases ht
  have hq : ∀ y, q ∉ C.legs (Sum.inr y) := fun y h =>
    C.legs_disjoint (Sum.inl s) (Sum.inr y) Sum.inl_ne_inr (by rw [hl]; simp) h
  have h1 : ∀ y, (C.fuse p q hpq).numLegs (Sum.inr y) = C.numLegs (Sum.inr y) :=
    fun y => numLegs_fuse_of_notMem C p q hpq (Sum.inr y) (hq y)
  have h2 : ∀ y, (C.permLegs (Equiv.swap p q)).numLegs (Sum.inr y) = C.numLegs (Sum.inr y) :=
    fun y => List.length_map _
  unfold skeletonClass
  by_cases h0 : ∀ y, C.numLegs (Sum.inr y) = 0
  · rw [dif_pos fun y => (h1 y).trans (h0 y), dif_pos fun y => (h2 y).trans (h0 y), dif_pos h0]
    exact TangleSpace.of_stu (C.skeletonPart h0) hpq (s := s) ht hl
  · have e1 : ¬ ∀ y, (C.fuse p q hpq).numLegs (Sum.inr y) = 0 :=
      fun h => h0 fun y => (h1 y).symm.trans (h y)
    have e2 : ¬ ∀ y, (C.permLegs (Equiv.swap p q)).numLegs (Sum.inr y) = 0 :=
      fun h => h0 fun y => (h2 y).symm.trans (h y)
    rw [dif_neg e1, dif_neg e2, dif_neg h0, sub_zero]

/-- The class on the skeleton respects the link relations: those of a label vanish term by
term, since a labelled leg is left, and those of a colour of the skeleton side are link
relations of the diagrams on the skeleton. -/
theorem skeletonClass_link (k : Type*) [CommRing k] (κ : S ⊕ Y → SiteKind)
    (C : TangleDiagram (S ⊕ Y)) (t : S ⊕ Y) (ℓ : C.L) (ht : κ t = SiteKind.circledAsterisk)
    (hℓ : ℓ ∈ C.legs t) :
    ∑ v : {v : C.L // v ≠ ℓ},
      (if v.1 ∈ C.legs t then (C.fuse v.1 ℓ v.2).skeletonClass k κ else 0) = 0 := by
  unfold skeletonClass
  rcases t with s | y
  · have hq : ∀ y, ℓ ∉ C.legs (Sum.inr y) := fun y h =>
      C.legs_disjoint (Sum.inl s) (Sum.inr y) Sum.inl_ne_inr hℓ h
    have h1 : ∀ (v : {v : C.L // v ≠ ℓ}) (y : Y),
        (C.fuse v.1 ℓ v.2).numLegs (Sum.inr y) = C.numLegs (Sum.inr y) :=
      fun v y => numLegs_fuse_of_notMem C v.1 ℓ v.2 (Sum.inr y) (hq y)
    by_cases h0 : ∀ y, C.numLegs (Sum.inr y) = 0
    · refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_)
        (TangleSpace.of_link (k := k) (κ := fun s => κ (Sum.inl s)) (C.skeletonPart h0) ht hℓ)
      exact if_congr Iff.rfl (dif_pos fun y => (h1 v y).trans (h0 y)) rfl
    · refine Finset.sum_eq_zero fun v _ => ?_
      rw [dif_neg fun h => h0 fun y => (h1 v y).symm.trans (h y), ite_self]
  · refine Finset.sum_eq_zero fun v _ => ?_
    by_cases hv : v.1 ∈ C.legs (Sum.inr y)
    · rw [if_pos hv]
      exact dif_neg fun h => TangleSpace.numLegs_fuse_ne_zero C v.2 hv (h y)
    · rw [if_neg hv]

end TangleDiagram

namespace TangleSpace

open TangleDiagram

/-- The projection of the space of mixed diagrams, with the components `Sum.inl s` of the
skeleton and the labels `Sum.inr y`, onto the space of the diagrams on the skeleton: the class
of a diagram without labelled legs goes to the class of the same diagram on the skeleton, and
the class of a diagram with a labelled leg goes to zero. -/
noncomputable def skeletonPart (k : Type*) [CommRing k] {S Y : Type} (κ : S ⊕ Y → SiteKind)
    (hy : ∀ y, κ (Sum.inr y) = SiteKind.asterisk ∨ κ (Sum.inr y) = SiteKind.circledAsterisk) :
    TangleSpace k κ →ₗ[k] TangleSpace k (fun s => κ (Sum.inl s)) :=
  lift (fun C => C.skeletonClass k κ)
    (fun _ _ h => skeletonClass_iso k κ h)
    (fun C v _ _ hij => skeletonClass_swapSlots k κ C v hij)
    (fun C v w hC hvw => skeletonClass_ihx k κ C v w hC hvw)
    (fun C t l₁ l₂ p q hpq ht hl => skeletonClass_stu k κ hy C t l₁ l₂ p q hpq ht hl)
    (fun C t ℓ ht hℓ => skeletonClass_link k κ C t ℓ ht hℓ)

open Classical in
/-- The projection sends the class of a diagram without labelled legs to the class of the same
diagram on the skeleton, and the class of a diagram with a labelled leg to zero. -/
theorem skeletonPart_of (k : Type*) [CommRing k] {S Y : Type} (κ : S ⊕ Y → SiteKind)
    (hy : ∀ y, κ (Sum.inr y) = SiteKind.asterisk ∨ κ (Sum.inr y) = SiteKind.circledAsterisk)
    (C : TangleDiagram (S ⊕ Y)) :
    skeletonPart k κ hy (of k κ C)
      = if h : ∀ y, C.numLegs (Sum.inr y) = 0 then of k _ (C.skeletonPart h) else 0 :=
  lift_of _ _ _ _ _ _ C

end TangleSpace

/-- The gluing pairing `⟨C, D⟩` of spaces of Jacobi diagrams, as a bilinear map. The first space
is that of the mixed diagrams whose sites are the components `Sum.inl s` of a skeleton and the
labels `Sum.inr y` of free legs, the second that of the open diagrams with legs labelled by
`Y`, and the values lie in the space of the diagrams on the skeleton. On the classes of two
diagrams `C` and `D`, every leg of `D` is joined to a leg of `C` with the same label, different
legs to different legs, in each possible way; the results in which every labelled leg of `C`
has been used are diagrams on the skeleton, and their classes are added up. So the value is
zero unless `C` and `D` have equally many legs of each label, and then it is the sum over the
ways of joining all the legs of each label of `C` bijectively to the legs of that label of `D`.
For one label `y` this is the pairing `⟨C, D⟩_y` of `C(x | y)` and `B(y)` with values in `C(x)`,
and for the labels `y¹, …, yᵐ` the pairing `⟨C, D⟩_{y¹, …, yᵐ}`.

See more: cdm-vassiliev-book p.158
See more: cdm-vassiliev-book p.159

Convention: a joining after which some component has no leg on the skeleton counts as zero; the source says so for a closed circle without vertices and is silent on the rest. A single label may carry link relations; several labels are plain colours, as the pairing respects no link relations then. -/
noncomputable def gluingPairing (k : Type*) [CommRing k] [Invertible (2 : k)] {S Y : Type}
    (κ : S ⊕ Y → SiteKind)
    (hy : ∀ y, κ (Sum.inr y) = SiteKind.asterisk ∨
      (κ (Sum.inr y) = SiteKind.circledAsterisk ∧ Subsingleton Y)) :
    TangleSpace k κ →ₗ[k] TangleSpace k (fun _ : Y => SiteKind.asterisk) →ₗ[k]
      TangleSpace k (fun s => κ (Sum.inl s)) :=
  LinearMap.flip <| TangleSpace.lift
    (fun D => (TangleSpace.skeletonPart k κ fun y => (hy y).imp id And.left).comp
      (TangleSpace.lift (fun C => D.joinSum k κ C)
        (fun _ _ h => TangleDiagram.joinSum_iso_right k κ D h)
        (fun C v _ _ hij => TangleDiagram.joinSum_swapSlots_right k κ D C v hij)
        (fun C v w hC hvw => TangleDiagram.joinSum_ihx_right k κ D C v w hC hvw)
        (fun C t l₁ l₂ p q hpq ht hl =>
          TangleDiagram.joinSum_stu k κ (fun y => (hy y).imp id And.left) D C t l₁ l₂ p q hpq
            ht hl)
        (fun C t ℓ ht hℓ => TangleDiagram.joinSum_link k κ D C t
          (fun y e => ((hy y).resolve_left fun h => by rw [e, h] at ht; cases ht).2) ℓ ht hℓ)))
    (fun D E h => TangleSpace.hom_ext fun C => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, TangleSpace.lift_of, TangleSpace.lift_of,
        TangleDiagram.joinSum_iso_left k κ h C])
    (fun D v _ _ hij => TangleSpace.hom_ext fun C => by
      rw [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.comp_apply, TangleSpace.lift_of,
        TangleSpace.lift_of, TangleDiagram.joinSum_swapSlots_left k κ D C v hij, map_neg])
    (fun D v w hD hvw => TangleSpace.hom_ext fun C => by
      rw [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.comp_apply,
        LinearMap.comp_apply, TangleSpace.lift_of, TangleSpace.lift_of, TangleSpace.lift_of,
        TangleDiagram.joinSum_ihx_left k κ D C v w hD hvw, map_add])
    (fun _ _ _ _ _ _ _ hs _ => absurd hs (by simp))
    (fun _ _ _ hs _ => absurd hs (by simp))

/-- On the classes of two diagrams the pairing is the part on the skeleton of the sum of the
ways of joining the legs of the second diagram to labelled legs of the first. -/
@[simp]
theorem gluingPairing_of_of (k : Type*) [CommRing k] [Invertible (2 : k)] {S Y : Type}
    (κ : S ⊕ Y → SiteKind)
    (hy : ∀ y, κ (Sum.inr y) = SiteKind.asterisk ∨
      (κ (Sum.inr y) = SiteKind.circledAsterisk ∧ Subsingleton Y))
    (C : TangleDiagram (S ⊕ Y)) (D : TangleDiagram Y) :
    gluingPairing k κ hy (TangleSpace.of k κ C) (TangleSpace.of k _ D)
      = TangleSpace.skeletonPart k κ (fun y => (hy y).imp id And.left) (D.joinSum k κ C) := by
  rw [gluingPairing, LinearMap.flip_apply, TangleSpace.lift_of, LinearMap.comp_apply,
    TangleSpace.lift_of]

end Jacobi
