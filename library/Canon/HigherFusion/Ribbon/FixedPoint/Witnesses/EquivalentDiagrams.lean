import Canon.HigherCat.HomotopyRightKan.Witnesses.Criterion
import Canon.Lemmas.HigherCat.CoherentRan
import Canon.Lemmas.HigherCat.TargetInvariance
import Canon.Lemmas.HigherFusion.Condensation.SourceInvariance
import Canon.Lemmas.HigherFusion.Ribbon.CoherentInverse
import Canon.Lemmas.Supplements.HigherCat.CoherentEquivalence

/-!
# Equivalent diagrams of spaces

Two diagrams of simplicial sets are equivalent when levelwise weak equivalences join them to a
third one, a diagram of Kan complexes.  This is an equivalence relation, and homotopy right Kan
extensions respect it.

## Main definition

* `Supplements.AreEquivalent F F'`

## Main results

* `Supplements.isWeakEquivalence_reindex_corepresented`
* `Supplements.AreEquivalent.trans`, `Supplements.AreEquivalent.of_component`
* `Supplements.AreEquivalent.of_isHomotopyRightKanExtension`
-/

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace Supplements

variable {C D : Type} [SmallCategory C] [SmallCategory D]

/-- Two diagrams of simplicial sets are *equivalent* if levelwise weak equivalences join them to a
diagram of Kan complexes. -/
def AreEquivalent (F F' : D ⥤ SSet.{0}) : Prop :=
  ∃ (M : D ⥤ SSet.{0}) (a : F ⟶ M) (a' : F' ⟶ M), (∀ d, SSet.KanComplex (M.obj d)) ∧
    (∀ d, IsWeakEquivalence (a.app d)) ∧ ∀ d, IsWeakEquivalence (a'.app d)

variable {F F' F'' : D ⥤ SSet.{0}}

/-- Equivalence of diagrams is symmetric. -/
theorem AreEquivalent.symm (h : AreEquivalent F F') : AreEquivalent F' F :=
  let ⟨M, a, a', hM, ha, ha'⟩ := h
  ⟨M, a', a, hM, ha', ha⟩

/-- A levelwise weak equivalence to a diagram of Kan complexes is an equivalence. -/
theorem AreEquivalent.of_isWeakEquivalence (hF' : ∀ d, SSet.KanComplex (F'.obj d)) (a : F ⟶ F')
    (ha : ∀ d, IsWeakEquivalence (a.app d)) : AreEquivalent F F' :=
  ⟨F', a, 𝟙 F', hF', ha, fun _ => isWeakEquivalence_id _⟩

/-- A diagram of Kan complexes is equivalent to itself. -/
theorem AreEquivalent.refl (hF : ∀ d, SSet.KanComplex (F.obj d)) : AreEquivalent F F :=
  .of_isWeakEquivalence hF (𝟙 F) fun _ => isWeakEquivalence_id _

/-- Isomorphic diagrams of Kan complexes are equivalent. -/
theorem AreEquivalent.of_iso (hF' : ∀ d, SSet.KanComplex (F'.obj d)) (e : F ≅ F') :
    AreEquivalent F F' :=
  .of_isWeakEquivalence hF' e.hom fun d => isWeakEquivalence_of_isIso (e.hom.app d)

/-- Equivalent diagrams restrict to equivalent diagrams. -/
theorem AreEquivalent.restrict (h : AreEquivalent F F') (Φ : C ⥤ D) :
    AreEquivalent (Φ ⋙ F) (Φ ⋙ F') :=
  let ⟨M, a, a', hM, ha, ha'⟩ := h
  ⟨Φ ⋙ M, Functor.whiskerLeft Φ a, Functor.whiskerLeft Φ a', fun _ => hM _, fun _ => ha _,
    fun _ => ha' _⟩

/-- A coherent transformation to a diagram of Kan complexes whose components are weak equivalences
is an equivalence. -/
theorem AreEquivalent.of_component (hF' : ∀ d, SSet.KanComplex (F'.obj d))
    (c : (coherentNat F F') _⦋0⦌) (hc : ∀ d, IsWeakEquivalence (coherentNat.component c d)) :
    AreEquivalent F F' :=
  ⟨cobar F', cobar.transpose c, cobar.unit F', fun _ => coherentNat.kanComplex_of_kanComplex hF',
    fun d => (cobar.isWeakEquivalence_eval F' d).of_comp_right ((transpose_eval c d).symm ▸ hc d),
    cobar.isWeakEquivalence_unit_app F'⟩

/-- Two diagrams of Kan complexes that one diagram maps to by levelwise weak equivalences are
equivalent. -/
theorem AreEquivalent.of_span (hF' : ∀ d, SSet.KanComplex (F'.obj d)) (a : F'' ⟶ F) (b : F'' ⟶ F')
    (ha : ∀ d, IsWeakEquivalence (a.app d)) (hb : ∀ d, IsWeakEquivalence (b.app d)) :
    AreEquivalent F F' :=
  let ⟨c, hc, _⟩ := coherentNat.exists_isWeakEquivalence_component a b ha hb hF'
  .of_component hF' c hc

/-- Equivalence of diagrams is transitive. -/
theorem AreEquivalent.trans (h : AreEquivalent F F') (h' : AreEquivalent F' F'') :
    AreEquivalent F F'' := by
  obtain ⟨M, a, b, hM, ha, hb⟩ := h
  obtain ⟨N, a', b', hN, ha', hb'⟩ := h'
  obtain ⟨P, u, v, hP, hu, hv⟩ := AreEquivalent.of_span hN b a' hb ha'
  exact ⟨P, a ≫ u, b' ≫ v, hP, fun d => (ha d).comp (hu d), fun d => (hb' d).comp (hv d)⟩

/-- The coherent transformations from corepresented diagrams to a homotopy right Kan extension of
its restriction restrict without loss. -/
theorem isWeakEquivalence_reindex_corepresented {f : C ⥤ D} {G : Dᵒᵖ ⥤ SSet.{0}}
    (hG : ∀ d, SSet.KanComplex (G.obj d)) (h : IsHomotopyRightKanExtension f (𝟙 (f.op ⋙ G)))
    (d : Dᵒᵖ) :
    IsWeakEquivalence (coherentNat.reindex f.op (corepresented.{0} d ⋙ discrete) G) := by
  let e : corepresented.{0} d ⋙ discrete ≅ yoneda.obj d.unop ⋙ discrete :=
    Functor.isoWhiskerRight (NatIso.ofComponents fun K =>
      (Equiv.ulift.trans (opEquiv d K)).toIso) _
  have he (K) : IsWeakEquivalence (e.hom.app K) := isWeakEquivalence_of_isIso _
  have h₁ := ((isHomotopyRightKanExtension_id_iff hG).1 h d.unop).comp
    (HigherFusion.coherentNat.isWeakEquivalence_precomp (Functor.whiskerLeft f.op e.hom)
      (G := f.op ⋙ G) (fun K => he _) fun _ => hG _)
  rw [← coherentNat.precomp_reindex] at h₁
  exact (HigherFusion.coherentNat.isWeakEquivalence_precomp e.hom he hG).of_comp_left h₁

/-- A diagram of Kan complexes that is the homotopy right Kan extension of its restriction is
equivalent to the coherent right Kan extension of it. -/
theorem exists_isWeakEquivalence_coherentRan {f : C ⥤ D} {G : Dᵒᵖ ⥤ SSet.{0}}
    (hG : ∀ d, SSet.KanComplex (G.obj d)) (h : IsHomotopyRightKanExtension f (𝟙 (f.op ⋙ G))) :
    ∃ w : G ⟶ coherentRan f.op (f.op ⋙ G), ∀ d, IsWeakEquivalence (w.app d) := by
  let r : cobar G ⟶ coherentRan f.op (f.op ⋙ G) :=
    { app := fun d => coherentNat.reindex f.op (corepresented.{0} d ⋙ discrete) G
      naturality := fun _ _ _ => coherentNat.precomp_reindex f.op _ G }
  exact ⟨cobar.unit G ≫ r, fun d => (cobar.isWeakEquivalence_unit_app G d).comp
    (isWeakEquivalence_reindex_corepresented hG h d)⟩

/-- Diagrams of Kan complexes that are the homotopy right Kan extensions of their restrictions are
equivalent when these are. -/
theorem AreEquivalent.of_isHomotopyRightKanExtension {f : C ⥤ D} {G G' : Dᵒᵖ ⥤ SSet.{0}}
    (hG : ∀ d, SSet.KanComplex (G.obj d)) (hG' : ∀ d, SSet.KanComplex (G'.obj d))
    (h : IsHomotopyRightKanExtension f (𝟙 (f.op ⋙ G)))
    (h' : IsHomotopyRightKanExtension f (𝟙 (f.op ⋙ G')))
    (e : AreEquivalent (f.op ⋙ G) (f.op ⋙ G')) : AreEquivalent G G' := by
  obtain ⟨M, a, a', hM, ha, ha'⟩ := e
  obtain ⟨w, hw⟩ := exists_isWeakEquivalence_coherentRan hG h
  obtain ⟨w', hw'⟩ := exists_isWeakEquivalence_coherentRan hG' h'
  let m {V : Cᵒᵖ ⥤ SSet.{0}} (b : V ⟶ M) : coherentRan f.op V ⟶ coherentRan f.op M :=
    { app := fun _ => coherentNat.postcomp _ b
      naturality := fun _ _ _ => (coherentNat.precomp_postcomp _ b).symm }
  exact ⟨coherentRan f.op M, w ≫ m a, w' ≫ m a',
    fun _ => coherentNat.kanComplex_of_kanComplex hM,
    fun d => (hw d).comp (coherentNat.isWeakEquivalence_postcomp _ a ha (fun _ => hG _) hM),
    fun d => (hw' d).comp (coherentNat.isWeakEquivalence_postcomp _ a' ha' (fun _ => hG' _) hM)⟩

end Supplements

end
