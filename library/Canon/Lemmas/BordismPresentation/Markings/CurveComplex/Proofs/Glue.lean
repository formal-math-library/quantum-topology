/-
The complex of literal curves from the complex of their classes.
-/
import Canon.Surface.LegoTeichmuller.Proofs.CurveComplex
import Canon.Surface.CurveGraph.Proofs.SlimHyperbolic
import Canon.Lemmas.BordismPresentation.Markings.CurveComplex.LiteralGraph
import Canon.Lemmas.BordismPresentation.Markings.WalkCover

/-!
# The complex of literal curves covered by classes

The curves whose class is near a given class form a piece of the complex of literal curves.  If
isotopic curves are joined inside their class and the closed paths inside a piece are null, the
complex of literal curves is connected, and simply connected, when that of classes is.

## Main results

* `BordismPresentation.CurveComplex.connected_of_classes`
* `BordismPresentation.CurveComplex.isSimplyConnectedWith_of_classes`
* `BordismPresentation.CurveComplex.literalGraph_connected_of_classes`,
  `BordismPresentation.CurveComplex.literalGraph_isSimplyConnectedWith_of_classes`: punctured
  surfaces.
-/

open Set Surface SimpleGraph BordismPresentation.FlagWalks

namespace BordismPresentation.CurveComplex

variable {S : Type*} [TopologicalSpace S]

/-- The class of a literal curve. -/
def classOf (C : {C : Set S // IsEssentialCurve C}) : EssentialCurveClass S :=
  EssentialCurveClass.mk C.1 C.2

/-- Every class is the class of a curve. -/
theorem exists_classOf_eq (a : EssentialCurveClass S) : ∃ C, classOf C = a := by
  obtain ⟨C, hC, rfl⟩ := a.exists_mk
  exact ⟨⟨C, hC⟩, rfl⟩

/-- Adjacent curves have near classes. -/
theorem near_classOf {C D : {C : Set S // IsEssentialCurve C}} (h : (literalGraph S).Adj C D) :
    Near (curveGraph S) (classOf C) (classOf D) :=
  (eq_or_ne (classOf C) (classOf D)).imp_right fun hne =>
    ⟨hne, C.1, D.1, ⟨C.2, rfl⟩, ⟨D.2, rfl⟩, h.2⟩

/-- A curve is joined to every curve of a near class through curves of the two classes, if
isotopic curves are joined inside their class. -/
theorem exists_walk_near
    (hC : ∀ C D : {C : Set S // IsEssentialCurve C}, classOf C = classOf D →
      ∃ p : (literalGraph S).Walk C D, ∀ x ∈ p.support, classOf x = classOf C)
    {C D : {C : Set S // IsEssentialCurve C}}
    (h : Near (curveGraph S) (classOf C) (classOf D)) :
    ∃ p : (literalGraph S).Walk C D,
      ∀ x ∈ p.support, classOf x = classOf C ∨ classOf x = classOf D := by
  rcases h with h | ⟨-, A, B, ⟨hA, eA⟩, ⟨hB, eB⟩, hAB⟩
  · obtain ⟨p, hp⟩ := hC C D h
    exact ⟨p, fun x hx => .inl (hp x hx)⟩
  obtain ⟨p, hp⟩ := hC C ⟨A, hA⟩ eA.symm
  obtain ⟨q, hq⟩ := hC ⟨B, hB⟩ D eB
  have hadj : (literalGraph S).Adj (⟨A, hA⟩ : {C : Set S // IsEssentialCurve C}) ⟨B, hB⟩ :=
    literalGraph_adj_of_disjoint hAB
  refine ⟨p.append (.cons hadj q), fun x hx => ?_⟩
  rw [Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons] at hx
  rcases hx with hx | rfl | hx
  exacts [.inl (hp x hx), .inl eA, .inr ((hq x hx).trans eB)]

/-- The pieces of curves with classes near a given one cover the literal complex. -/
theorem walkCover_classes
    (hC : ∀ C D : {C : Set S // IsEssentialCurve C}, classOf C = classOf D →
      ∃ p : (literalGraph S).Walk C D, ∀ x ∈ p.support, classOf x = classOf C)
    (F : ∀ C, Set ((literalGraph S).Walk C C))
    (hT : ∀ a C (p : (literalGraph S).Walk C C),
      (∀ x ∈ p.support, Near (curveGraph S) (classOf x) a) → WalkHomotopic F p .nil) :
    WalkCover F (triangleCells (curveGraph S))
      (fun a => {C | Near (curveGraph S) (classOf C) a}) where
  exists_mem C := ⟨classOf C, .refl _⟩
  exists_edge C D h := ⟨classOf C, .refl _, (near_classOf h).symm⟩
  nonempty a := (exists_classOf_eq a).imp fun C hC' => .inl hC'
  exists_index_walk a b C ha hb := by
    refine ⟨(stepWalk ha.symm).append (stepWalk hb), fun x hx => ?_⟩
    have key : ∀ {u v : EssentialCurveClass S} (h : Near (curveGraph S) u v),
        ∀ y ∈ (stepWalk h).support, y = u ∨ y = v := by
      intro u v h y hy
      by_cases e : u = v
      · subst e
        rw [stepWalk_self] at hy
        exact .inl (List.mem_singleton.1 hy)
      · rw [stepWalk_of_adj (h.resolve_left e)] at hy
        simpa using hy
    rw [Walk.mem_support_append_iff] at hx
    rcases hx with hx | hx <;> rcases key _ x hx with rfl | rfl
    exacts [ha, .refl _, .refl _, hb]
  nonempty_inter a b h := by
    obtain ⟨C, rfl⟩ := exists_classOf_eq a
    exact ⟨C, .refl _, .inr h⟩
  connected_piece a C D hCa hDa := by
    obtain ⟨E, rfl⟩ := exists_classOf_eq a
    obtain ⟨p, hp⟩ := exists_walk_near hC hCa
    obtain ⟨q, hq⟩ := exists_walk_near hC hDa
    refine ⟨p.append q.reverse, fun x hx => ?_⟩
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hx
    rcases hx with hx | hx
    · rcases hp x hx with e | e <;> show Near _ (classOf x) _ <;> rw [e]
      exacts [hCa, .refl _]
    · rcases hq x hx with e | e <;> show Near _ (classOf x) _ <;> rw [e]
      exacts [hDa, .refl _]
  connected_inter a b C D hab hCab hDab := by
    obtain ⟨E, rfl⟩ := exists_classOf_eq a
    obtain ⟨p, hp⟩ := exists_walk_near hC hCab.1
    obtain ⟨q, hq⟩ := exists_walk_near hC hDab.1
    refine ⟨p.append q.reverse, fun x hx => ?_⟩
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hx
    have hE : Near (curveGraph S) (classOf E) b := .inr hab
    simp only [mem_inter_iff, mem_ofPred_eq]
    rcases hx with hx | hx
    · rcases hp x hx with e | e <;> rw [e]
      exacts [hCab, ⟨.refl _, hE⟩]
    · rcases hq x hx with e | e <;> rw [e]
      exacts [hDab, ⟨.refl _, hE⟩]
  null_piece := hT
  exists_common a q hq := by
    obtain ⟨C, hC'⟩ := exists_classOf_eq a
    refine ⟨C, fun b hb => ?_⟩
    show Near (curveGraph S) (classOf C) b
    rw [hC']
    match q, hq with
    | .cons h₁ (.cons h₂ (.cons h₃ .nil)), _ =>
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl
      exacts [.refl _, .inr h₁, .inr h₃.symm, .refl _]
    | .nil, hq => simp [triangleCells] at hq
    | .cons _ .nil, hq => simp [triangleCells] at hq
    | .cons _ (.cons _ .nil), hq => simp [triangleCells] at hq
    | .cons _ (.cons _ (.cons _ (.cons _ _))), hq => simp [triangleCells] at hq

/-- The literal complex is connected if the complex of classes is. -/
theorem connected_of_classes
    (hC : ∀ C D : {C : Set S // IsEssentialCurve C}, classOf C = classOf D →
      ∃ p : (literalGraph S).Walk C D, ∀ x ∈ p.support, classOf x = classOf C)
    (hK : (curveGraph S).Connected) : (literalGraph S).Connected := by
  obtain ⟨a₀⟩ := hK.nonempty
  obtain ⟨C₀, -⟩ := exists_classOf_eq a₀
  have : Nonempty {C : Set S // IsEssentialCurve C} := ⟨C₀⟩
  refine ⟨fun C D => ?_⟩
  obtain ⟨q⟩ := hK (classOf C) (classOf D)
  suffices key : ∀ {a b} (q : (curveGraph S).Walk a b) (C D : {C : Set S // IsEssentialCurve C}),
      classOf C = a → classOf D = b → (literalGraph S).Reachable C D from key q C D rfl rfl
  intro a b q
  induction q with
  | nil => exact fun C D hC' hD' => ⟨(hC C D (hC'.trans hD'.symm)).choose⟩
  | @cons a c b h q ih =>
    intro C D hC' hD'
    obtain ⟨E, rfl⟩ := exists_classOf_eq c
    obtain ⟨p, -⟩ := exists_walk_near hC (C := C) (D := E) (.inr (hC' ▸ h))
    exact (Walk.reachable p).trans (ih E D rfl hD')

/-- The literal complex is simply connected if that of classes is, its pieces have no loops and
isotopic curves are joined inside their class. -/
theorem isSimplyConnectedWith_of_classes
    (hC : ∀ C D : {C : Set S // IsEssentialCurve C}, classOf C = classOf D →
      ∃ p : (literalGraph S).Walk C D, ∀ x ∈ p.support, classOf x = classOf C)
    (hT : ∀ a C (p : (literalGraph S).Walk C C),
      (∀ x ∈ p.support, Near (curveGraph S) (classOf x) a) →
        WalkHomotopic (triangleCells (literalGraph S)) p .nil)
    (hK : (curveGraph S).IsSimplyConnectedWith (triangleCells (curveGraph S))) :
    (literalGraph S).IsSimplyConnectedWith (triangleCells (literalGraph S)) :=
  ⟨connected_of_classes hC hK.1, fun _ p =>
    (walkCover_classes hC _ hT).walkHomotopic_nil hK.2 p⟩

/-- The literal complex of a punctured surface with `3 g + n ≥ 5` is connected, if isotopic
curves are joined inside their class. -/
theorem literalGraph_connected_of_classes {S Sbar : Type} [TopologicalSpace S]
    [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ} (hS : IsPuncturedSurface ι g n)
    (hgn : 5 ≤ 3 * g + n)
    (hC : ∀ C D : {C : Set S // IsEssentialCurve C}, classOf C = classOf D →
      ∃ p : (literalGraph S).Walk C D, ∀ x ∈ p.support, classOf x = classOf C) :
    (literalGraph S).Connected :=
  connected_of_classes hC (curveGraph_isSlimHyperbolic_proved ι g n hS hgn).1

/-- The literal complex of a punctured surface with `3 g + n ≥ 6` is simply connected, given
the two facts about the curves near one class. -/
theorem literalGraph_isSimplyConnectedWith_of_classes {S Sbar : Type*} [TopologicalSpace S]
    [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ} (hS : IsPuncturedSurface ι g n)
    (hgn : 6 ≤ 3 * g + n)
    (hC : ∀ C D : {C : Set S // IsEssentialCurve C}, classOf C = classOf D →
      ∃ p : (literalGraph S).Walk C D, ∀ x ∈ p.support, classOf x = classOf C)
    (hT : ∀ a C (p : (literalGraph S).Walk C C),
      (∀ x ∈ p.support, Near (curveGraph S) (classOf x) a) →
        WalkHomotopic (triangleCells (literalGraph S)) p .nil) :
    (literalGraph S).IsSimplyConnectedWith (triangleCells (literalGraph S)) :=
  isSimplyConnectedWith_of_classes hC hT (hS.curveGraph_isSimplyConnectedWith hgn)

end BordismPresentation.CurveComplex
