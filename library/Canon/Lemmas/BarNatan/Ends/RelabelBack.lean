/-
A relabelling of a tangle diagram followed by the relabelling back presents nothing.
-/
import Canon.Lemmas.BarNatan.Assembly.RelabellingMovie
import Canon.Lemmas.BarNatan.PlaneFrames
import Canon.Lemmas.BarNatan.Realization.Exists
import Canon.Lemmas.BarNatan.RelabelledFrame

/-!
# Relabelled back

A movie of relabellings of link diagrams that together change no name presents the product
cobordism.  An example is a relabelling of the record followed by the relabelling back, also one of
a tangle diagram with ends, inside every link diagram.

## Main results

* `BarNatan.Movie.exists_represents_snoc`: one more step in a movie that presents a cobordism.
* `BarNatan.TangleMovie.Renames.areIsotopic_nil`: movies of relabellings of link diagrams.
* `BarNatan.TangleMovie.areIsotopic_relabel_symm`: a relabelling and the relabelling back.
* `BarNatan.TangleContext.exists_renames_relabel_symm`,
  `BarNatan.TangleContext.areIsotopic_relabel_symm`: the same for tangle diagrams inside link diagrams.
-/

open Diagram

namespace BarNatan

/-- A movie that presents `S` with frames that show its diagrams, followed by a step that `E`
shows, presents the stack of `S` and `E` with such frames. -/
theorem Movie.exists_represents_snoc {X Y Z : OrientedTangleDiagram []} {m : Movie X Y}
    {F₀ : Knot.Frame X.toCode} {J : List (Σ Z : Σ P : PD, P.Orientation, Knot.Frame Z)}
    {F : Knot.Frame Y.toCode} {S : Knot.LinkCobordism F₀.link F.link}
    (hm : m.toKnot.Represents F₀ J F S) (hJ : m.HasPlaneFrames J) (hF : Y.IsPlaneRecord F)
    {s : MovieStep Y Z} {G : Knot.Frame Z.toCode} {E : Knot.LinkCobordism F.link G.link}
    (hs : s.toKnot.IsShownBy F G E) :
    ∃ J', (m.snoc s).toKnot.Represents F₀ J' G (S.stack E) ∧ (m.snoc s).HasPlaneFrames J' := by
  rcases m with _ | ⟨m, s'⟩
  · obtain ⟨J', hJ'⟩ := Knot.Movie.Represents.snoc hm hs
    exact ⟨J', hJ', (hasPlaneFrames_single s).2 ((Knot.Movie.represents_single _ _ _ _ _).1 hJ').1⟩
  · exact ⟨_, (Knot.Movie.represents_snoc_snoc _ s'.toKnot s.toKnot _ _ _ _).2
      ⟨J, F, S, E, rfl, hm, hs, FurtherTheory.isotopicB_self _⟩,
      (hasPlaneFrames_snoc_snoc m s' s).2 ⟨J, F, rfl, hF, hJ⟩⟩

open Knot in
/-- A movie of relabellings of link diagrams presents the product cobordism, between a frame that
shows the first diagram and the same frame with the names changed. -/
theorem TangleMovie.Renames.exists_represents {X Y : OrientedTangleDiagram []}
    {m : TangleMovie X Y} {f π} (h : m.Renames f π) {F : Frame X.toCode} (hF : X.IsPlaneRecord F) :
    ∃ (M : Movie X Y) (J : List (Σ Z : Σ P : PD, P.Orientation, Frame Z))
      (g : Y.toCode.1.Dart → X.toCode.1.Dart)
      (hm : Y.toCode.1.IsMarking Y.toCode.2 F.diagram (fun d => F.comp (g d)) fun d => F.par (g d)),
      M.toTangle = m ∧ (∀ d, f (Sum.inr ⟨(g d).1, (g d).2⟩) = Sum.inr ⟨d.1, d.2⟩) ∧
        M.toKnot.Represents F J (F.pull g π.symm hm) (LinkCobordism.cylinder F.link) ∧
        M.HasPlaneFrames J ∧ Y.IsPlaneRecord (F.pull g π.symm hm) := by
  induction h with
  | nil => exact ⟨.nil X, [], id, F.isMarking, rfl, fun _ => rfl,
      (Knot.Movie.represents_nil F F [] _).2 ⟨rfl, rfl, FurtherTheory.isotopicB_self _⟩,
      Movie.hasPlaneFrames_nil.2 rfl, hF⟩
  | @snoc Y Z m f π hm e r ρ h ih =>
    obtain ⟨M, J, g, hG, rfl, hg, hJ, hp, hY⟩ := ih
    obtain ⟨J', ⟨S, hS, hJ'⟩, hp'⟩ := Movie.exists_represents_snoc hJ hp hY (s := .relabel e r ρ h)
      ((F.pull g π.symm hG).isShownBy_rename h.isIsoVia
        h.out_dartEquiv ρ (s := (MovieStep.relabel e r ρ h).toKnot) rfl (fun _ _ => Iff.rfl)
        (fun _ _ => Iff.rfl) (fun _ _ => id) fun _ _ => id)
    refine ⟨M.snoc (.relabel e r ρ h), J', fun d => g (h.isIsoVia.dartEquiv.symm d),
      (F.pull g π.symm hG).isMarking_rename h.isIsoVia h.out_dartEquiv, rfl, fun d => ?_,
      ⟨S, FurtherTheory.isotopicB_compose (LinkCobordism.isotopic_stack_cylinder _) hS, hJ'⟩, hp',
      h.isPlaneRecord_frame hY⟩
    refine (congrArg (TangleDiagram.relabel e r) (hg _)).trans ?_
    exact congrArg (fun d : Z.toCode.1.Dart => (Sum.inr ⟨d.1, d.2⟩ :
      ArcEnd (Fin Z.numCrossings) (fun _ => 4) 0)) (h.isIsoVia.dartEquiv.apply_symm_apply d)

/-- A movie of relabellings of link diagrams that together change no name presents the same
cobordism as the movie without steps. -/
theorem TangleMovie.Renames.areIsotopic_nil {X : OrientedTangleDiagram []} {m : TangleMovie X X}
    {f π} (h : m.Renames f π) (hf : ∀ x, f x = x) (hπ : ∀ l, π l = l) : m.AreIsotopic (.nil X) := by
  obtain ⟨F, hF⟩ := AdditionalLemmas.exists_isPlaneRecord X
  obtain ⟨M, J, g, hm, rfl, hg, hJ, hp, -⟩ := h.exists_represents hF
  obtain rfl : g = id := funext fun d => by
    have h1 := Sum.inr_injective ((hf _).symm.trans (hg d))
    exact Prod.ext (congrArg Sigma.fst h1) (eq_of_heq (Sigma.mk.inj h1).2)
  obtain rfl : π = Equiv.refl _ := Equiv.ext hπ
  have h' : (Movie.nil X).toKnot.Represents F [] F (Knot.LinkCobordism.cylinder F.link) :=
    (Knot.Movie.represents_nil F F [] _).2 ⟨rfl, rfl, FurtherTheory.isotopicB_self _⟩
  exact .mk hJ h' (FurtherTheory.isotopicB_self _) hF hF hp (Movie.hasPlaneFrames_nil.2 rfl)

section Names

variable {s : List Bool} {X Y Z W : OrientedTangleDiagram s}

/-- Two marks name the same curve of a diagram. -/
def OrientedTangleDiagram.SameMark (X : OrientedTangleDiagram s) (u v : X.arcs.Mark) : Prop :=
  u = v ∨ u = v.map X.arcs.pair id

/-- The other name of a curve. -/
theorem OrientedTangleDiagram.map_map_pair (X : OrientedTangleDiagram s) (u : X.arcs.Mark) :
    (u.map X.arcs.pair id).map X.arcs.pair id = u := by
  rcases u with x | l
  · exact congrArg Sum.inl (X.arcs.pair_pair x)
  · rfl

theorem OrientedTangleDiagram.SameMark.trans {u v w : X.arcs.Mark} (h : X.SameMark u v)
    (h' : X.SameMark v w) : X.SameMark u w := by
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl
  · exact .inl rfl
  · exact .inr rfl
  · exact .inr rfl
  · exact .inl (X.map_map_pair w)

theorem OrientedTangleDiagram.SameMark.symm {u v : X.arcs.Mark} (h : X.SameMark u v) :
    X.SameMark v u := by
  rcases h with rfl | rfl
  · exact .inl rfl
  · exact .inr (X.map_map_pair v).symm

/-- A relabelling carries names of one curve to names of one curve. -/
theorem OrientedTangleDiagram.IsRelabelling.sameMark {e : Fin X.numCrossings ≃ Fin Y.numCrossings}
    {r : Fin X.numCrossings → Fin 4} {π : Fin X.arcs.loops ≃ Fin Y.arcs.loops}
    (h : X.IsRelabelling Y e r π) {u v : X.arcs.Mark} (huv : X.SameMark u v) :
    Y.SameMark (u.map (TangleDiagram.relabel e r) π) (v.map (TangleDiagram.relabel e r) π) := by
  rcases huv with rfl | rfl
  · exact .inl rfl
  · refine .inr ?_
    rcases v with x | l
    · exact congrArg Sum.inl (h.1 x).symm
    · rfl

/-- Three relabellings carry a curve to a curve as their composite does. -/
theorem exists_keeps_iff {A B : OrientedTangleDiagram s}
    {e₁ : Fin X.numCrossings ≃ Fin A.numCrossings} {r₁ : Fin X.numCrossings → Fin 4}
    {π₁ : Fin X.arcs.loops ≃ Fin A.arcs.loops} (h₁ : X.IsRelabelling A e₁ r₁ π₁)
    {e₂ : Fin A.numCrossings ≃ Fin B.numCrossings} {r₂ : Fin A.numCrossings → Fin 4}
    {π₂ : Fin A.arcs.loops ≃ Fin B.arcs.loops} (h₂ : A.IsRelabelling B e₂ r₂ π₂)
    {e₃ : Fin B.numCrossings ≃ Fin Y.numCrossings} {r₃ : Fin B.numCrossings → Fin 4}
    {π₃ : Fin B.arcs.loops ≃ Fin Y.arcs.loops} (h₃ : B.IsRelabelling Y e₃ r₃ π₃)
    (u : X.arcs.Mark) (u' : Y.arcs.Mark) :
    (∃ v v', (TangleStep.relabel e₁ r₁ π₁ h₁).Keeps u v ∧
      (TangleStep.relabel e₂ r₂ π₂ h₂).Keeps v v' ∧ (TangleStep.relabel e₃ r₃ π₃ h₃).Keeps v' u') ↔
      Y.SameMark (((u.map (TangleDiagram.relabel e₁ r₁) π₁).map
        (TangleDiagram.relabel e₂ r₂) π₂).map (TangleDiagram.relabel e₃ r₃) π₃) u' :=
  ⟨fun ⟨_, _, k₁, k₂, k₃⟩ => (h₃.sameMark ((h₂.sameMark k₁).trans k₂)).trans k₃,
    fun h => ⟨_, _, .inl rfl, .inl rfl, h⟩⟩

end Names

/-- Curves before and after a change that have a part in common have one in common after and before
it. -/
theorem OrientedPlanarArcCode.Share.symm {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}
    {D : OrientedPlanarArcCode (Fin d) ss s} {T T' : ∀ i, OrientedTangleDiagram (ss i)}
    {ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T}
    {ν' : Fin (Fintype.card (D.SeamLoop T')) ≃ D.SeamLoop T'}
    {R : ∀ i, (T i).arcs.Mark → (T' i).arcs.Mark → Prop}
    {R' : ∀ i, (T' i).arcs.Mark → (T i).arcs.Mark → Prop} (hR : ∀ i c c', R i c c' → R' i c' c)
    {u : D.CompositeMark T} {u' : D.CompositeMark T'} (h : D.Share ν ν' R u u') :
    D.Share ν' ν R' u' u := by
  rcases h with ⟨c, h, h'⟩ | ⟨i, c, c', hc, h, h'⟩
  · exact .inl ⟨c, h', h⟩
  · exact .inr ⟨i, c', c, hR i c c' hc, h', h⟩

section Back

variable {s : List Bool} {X Y : OrientedTangleDiagram s}
  {e : Fin X.numCrossings ≃ Fin Y.numCrossings} {r : Fin X.numCrossings → Fin 4}
  {π : Fin X.arcs.loops ≃ Fin Y.arcs.loops}

/-- A relabelling and the relabelling back change no name. -/
theorem map_relabel_symm (e : Fin X.numCrossings ≃ Fin Y.numCrossings)
    (r : Fin X.numCrossings → Fin 4) (π : Fin X.arcs.loops ≃ Fin Y.arcs.loops) (u : X.arcs.Mark) :
    (u.map (TangleDiagram.relabel e r) π).map
      (TangleDiagram.relabel e.symm fun c => -r (e.symm c)) π.symm = u := by
  rcases u with x | l
  · exact congrArg Sum.inl (TangleDiagram.relabel_symm_relabel e r x)
  · exact congrArg Sum.inr (π.symm_apply_apply l)

/-- A curve that a relabelling keeps is kept by the relabelling back. -/
theorem OrientedTangleDiagram.IsRelabelling.keeps_symm (h : X.IsRelabelling Y e r π)
    {u : X.arcs.Mark} {u' : Y.arcs.Mark} (hu : (TangleStep.relabel e r π h).Keeps u u') :
    (TangleStep.relabel _ _ _ h.symm).Keeps u' u := by
  have h1 := h.symm.sameMark (OrientedTangleDiagram.SameMark.symm hu)
  rwa [map_relabel_symm] at h1

/-- A relabelling of the record of a link diagram and the relabelling back present the same
cobordism as the movie without steps. -/
theorem TangleMovie.areIsotopic_relabel_symm {X Y : OrientedTangleDiagram []}
    {e : Fin X.numCrossings ≃ Fin Y.numCrossings} {r : Fin X.numCrossings → Fin 4}
    {π : Fin X.arcs.loops ≃ Fin Y.arcs.loops} (h : X.IsRelabelling Y e r π) :
    (((nil X).snoc (.relabel e r π h)).snoc (.relabel _ _ _ h.symm)).AreIsotopic (nil X) :=
  ((Renames.nil.snoc h).snoc h.symm).areIsotopic_nil
    (TangleDiagram.relabel_symm_relabel e r) π.symm_apply_apply

open TangleMovie in
/-- Inside every link diagram, a relabelling of the record of a tangle diagram and the relabelling
back become relabellings that together change no name. -/
theorem TangleContext.exists_renames_relabel_symm (E : TangleContext s [])
    (h : X.IsRelabelling Y e r π) {M : TangleMovie (E.fill X) (E.fill X)}
    (hM : E.IsPlaced (((nil X).snoc (.relabel e r π h)).snoc (.relabel _ _ _ h.symm)) M) :
    ∃ f π', M.Renames f π' ∧ (∀ x, f x = x) ∧ ∀ l, π' l = l := by
  cases hM with
  | snoc hM₁ t ρ₄ ρ₅ ρ₆ h₄ h₅ h₆ hK₂ =>
  cases hM₁ with
  | snoc hM₀ t ρ₁ ρ₂ ρ₃ h₁ h₂ h₃ hK₁ =>
  cases hM₀
  obtain ⟨e₁, r₁, π₁, k₁, rfl⟩ := ρ₁.exists_eq_relabel h₁
  obtain ⟨e₂, r₂, π₂, k₂, rfl⟩ := ρ₂.exists_eq_relabel h₂.1
  obtain ⟨e₃, r₃, π₃, k₃, rfl⟩ := ρ₃.exists_eq_relabel h₃
  obtain ⟨e₄, r₄, π₄, k₄, rfl⟩ := ρ₄.exists_eq_relabel h₄
  obtain ⟨e₅, r₅, π₅, k₅, rfl⟩ := ρ₅.exists_eq_relabel h₅.1
  obtain ⟨e₆, r₆, π₆, k₆, rfl⟩ := ρ₆.exists_eq_relabel h₆
  simp only [exists_keeps_iff] at hK₁ hK₂
  have hu := fun u => (hK₂ _ _).2 (((hK₁ u _).1 (.inl rfl)).symm
    (Fin.cases (fun _ _ => h.keeps_symm) fun _ _ _ => Eq.symm))
  refine ⟨_, _, (((((Renames.nil.snoc k₁).snoc k₂).snoc k₃).snoc k₄).snoc k₅).snoc k₆,
    fun x => ?_, fun l => ?_⟩
  · refine Sum.inl_injective ((hu (Sum.inl x)).resolve_right fun hx => ?_)
    have hs := congrArg (E.fill X).start (Sum.inl_injective hx)
    rw [k₆.2.2.1, k₅.2.2.1, k₄.2.2.1, k₃.2.2.1, k₂.2.2.1, k₁.2.2.1, (E.fill X).start_pair] at hs
    exact (Bool.eq_not_self _).1 hs
  · exact Sum.inr_injective ((hu (Sum.inr l)).elim id id)

open TangleMovie in
/-- Inside every link diagram, a relabelling of the record of a tangle diagram and the relabelling
back present the same cobordism as the movie without steps. -/
theorem TangleContext.areIsotopic_relabel_symm (E : TangleContext s [])
    (h : X.IsRelabelling Y e r π) {M M' : TangleMovie (E.fill X) (E.fill X)}
    (hM : E.IsPlaced (((nil X).snoc (.relabel e r π h)).snoc (.relabel _ _ _ h.symm)) M)
    (hM' : E.IsPlaced (nil X) M') : M.AreIsotopic M' := by
  cases hM'
  obtain ⟨f, π', hr, hf, hπ⟩ := E.exists_renames_relabel_symm h hM
  exact hr.areIsotopic_nil hf hπ

end Back

end BarNatan
