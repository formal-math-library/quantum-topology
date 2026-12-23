import Canon.Lemmas.ComplementaryLemmas.SmallCocomplete.Thin
import Canon.Lemmas.InfinityCat.CoherentNerveDiscrete
import Canon.Lemmas.InfinityCat.Colimit
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.LocalizationNerve
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan

/-!
# The order of a small infinity-category with small colimits

A quasicategory whose simplices lie in a universe and which has all colimits of that universe is
the nerve of an ordered set, up to a trivial fibration: its objects, ordered by the existence of
arrows.  So functors into it are ordered by their values at objects, and a functor between two such
quasicategories is an equivalence as soon as it is one on the ordered sets.

## Main definitions and results

* `ComplementaryLemmas.SmallCocomplete.Objects E`: the ordered set of objects.
* `ComplementaryLemmas.SmallCocomplete.trivialFibrations_toOrder`: the trivial fibration to its nerve.
* `ComplementaryLemmas.SmallCocomplete.isEquivalence_of_order`: equivalences, read off on objects.
* `ComplementaryLemmas.SmallCocomplete.nonempty_edge_iff`: functors are ordered pointwise.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

noncomputable section

namespace ComplementaryLemmas.SmallCocomplete

/-- The objects of an infinity-category, ordered by the existence of arrows. -/
def Objects (E : SSet.{u}) : Type u := E _⦋0⦌

variable {E F : SSet.{u}}

instance [Quasicategory E] : Preorder (Objects E) where
  le x y := Nonempty (Edge (X := E) x y)
  le_refl x := ⟨Edge.id (X := E) x⟩
  le_trans x y z := fun ⟨e⟩ ⟨f⟩ => by
    have := SSet.quasicategory₂_truncation (E := E)
    obtain ⟨⟨w, -⟩⟩ := Truncated.Quasicategory₂.fill21 e.toTruncated f.toTruncated
    exact ⟨Edge.ofTruncated w⟩

/-- A vertex as an object. -/
def Objects.of (x : E _⦋0⦌) : Objects E := x

variable [Quasicategory E] [Quasicategory F]

variable (E) in
/-- The map to the nerve of the ordered set of objects. -/
def toOrder : E ⟶ nerve (Objects E) :=
  nerveHomMk (fun x => x) fun e => ⟨Edge.mk e rfl rfl⟩

/-- The element of an object. -/
theorem toOrder_app (x : E _⦋0⦌) : nerveEquiv ((toOrder E).app _ x) = Objects.of x :=
  congrArg nerveEquiv (nerveHomMk_app_zero _ _ x)

/-- **A small infinity-category with small colimits is an ordered set**, up to a trivial
fibration. -/
theorem trivialFibrations_toOrder (hE : ∀ K : SSet.{u}, HasColimitsOfShape K E) :
    trivialFibrations (toOrder E) := by
  unfold trivialFibrations
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {f g} sq => ?_⟩
  suffices ∃ t : Δ[n] ⟶ E, ∂Δ[n].ι ≫ t = f ∧ ∀ v, (t ≫ toOrder E).app _ v = g.app _ v by
    obtain ⟨t, h₁, h₂⟩ := this
    exact ⟨⟨{ l := t, fac_left := h₁, fac_right := nerve_hom_ext h₂ }⟩⟩
  have hv {m : ℕ} {f : (∂Δ[m + 1] : SSet.{u}) ⟶ E} {g : Δ[m + 1] ⟶ nerve (Objects E)}
      (sq : f ≫ toOrder E = ∂Δ[m + 1].ι ≫ g) {t : Δ[m + 1] ⟶ E} (ht : ∂Δ[m + 1].ι ≫ t = f)
      (v : (Δ[m + 1] : SSet.{u}) _⦋0⦌) : (t ≫ toOrder E).app _ v = g.app _ v := by
    have hw : v ∈ (∂Δ[m + 1] : Subcomplex.{u} _).obj (op ⦋0⦌) := by
      simp [boundary_obj_eq_univ]
    have h := congrArg (fun φ : (∂Δ[m + 1] : SSet.{u}) ⟶ _ => φ.app _ ⟨v, hw⟩) sq
    rw [← ht] at h
    exact h
  obtain _ | _ | n := n
  · let x : Objects E := nerveEquiv (g.app _ (stdSimplex.obj₀Equiv.symm 0))
    have : IsEmpty ((∂Δ[0] : SSet.{u}) _⦋0⦌) := ⟨fun ⟨v, h⟩ => by
      rw [boundary_zero] at h
      exact h⟩
    refine ⟨SSet.const (X := Δ[0]) (Y := E) x, hom_ext_of_isEmpty_vertex _ _, fun v => ?_⟩
    obtain rfl : v = stdSimplex.obj₀Equiv.symm 0 :=
      stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
    exact nerveEquiv.injective ((toOrder_app _).trans (const_app_zero (Y := E) x _))
  · have h (i : Fin 2) : nerveEquiv (g.app _ (stdSimplex.obj₀Equiv.symm i)) =
        (f.app _ (boundaryVertex 0 i) : Objects E) :=
      (congrArg (fun φ : (∂Δ[1] : SSet.{u}) ⟶ _ => nerveEquiv (φ.app _ (boundaryVertex 0 i)))
        sq.w.symm).trans (toOrder_app _)
    obtain ⟨t, ht⟩ := (boundary_one_extension_iff f).2 (by
      have h₁ := nerve_le_of_vertex_le g (show (0 : Fin 2) ≤ 1 by decide)
      rw [h, h] at h₁
      exact h₁)
    exact ⟨t, ht, hv sq.w ht⟩
  · obtain ⟨t, ht⟩ := exists_boundary_filler hE f
    exact ⟨t, ht, hv sq.w ht⟩

/-- Arrows lift along trivial fibrations. -/
theorem nonempty_edge_of_trivialFibrations {X Y : SSet.{u}} {q : X ⟶ Y} (hq : trivialFibrations q)
    {x x' : X _⦋0⦌} (e : Edge (q.app _ x) (q.app _ x')) : Nonempty (Edge x x') := by
  obtain ⟨σ, rfl, rfl⟩ := exists_boundary_one x x'
  obtain ⟨g, hg⟩ := (boundary_one_extension_iff (σ ≫ q)).2 ⟨e⟩
  have := hq _ (MorphismProperty.monomorphisms.infer_property ∂Δ[1].ι)
  have sq : CommSq σ ∂Δ[1].ι q g := ⟨hg.symm⟩
  exact (boundary_one_extension_iff σ).1 ⟨sq.lift, sq.fac_left⟩

/-- Trivial fibrations are equivalences. -/
theorem isEquivalence_of_trivialFibrations {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y]
    {q : X ⟶ Y} (hq : trivialFibrations q) : IsEquivalence q :=
  isEquivalence_of_trivialFibration q fun _ =>
    hq _ (MorphismProperty.monomorphisms.infer_property _)

/-- A map that reflects the order of objects and reaches every object up to equivalence is an
equivalence. -/
theorem isEquivalence_of_order (hE : ∀ K : SSet.{u}, HasColimitsOfShape K E)
    (hF : ∀ K : SSet.{u}, HasColimitsOfShape K F) (R : E ⟶ F)
    (h₁ : ∀ x y : E _⦋0⦌, Nonempty (Edge (R.app _ x) (R.app _ y)) → Nonempty (Edge x y))
    (h₂ : ∀ z : F _⦋0⦌, ∃ x : E _⦋0⦌,
      Nonempty (Edge (R.app _ x) z) ∧ Nonempty (Edge z (R.app _ x))) : IsEquivalence R := by
  let r : Objects E → Objects F := fun x => R.app (op ⦋0⦌) x
  have hr : Monotone r := fun x y ⟨e⟩ => ⟨e.map R⟩
  have : hr.functor.IsEquivalence :=
    { faithful := ⟨fun _ => Subsingleton.elim _ _⟩
      full := ⟨fun {x y} f => ⟨homOfLE (h₁ x y (leOfHom f)), Subsingleton.elim _ _⟩⟩
      essSurj := ⟨fun z => by
        obtain ⟨x, h, h'⟩ := h₂ z
        exact ⟨x, ⟨⟨homOfLE h, homOfLE h', Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩⟩⟩ }
  have e : R ≫ toOrder F = toOrder E ≫ nerveMap hr.functor := nerve_hom_ext fun x =>
    nerveEquiv.injective ((toOrder_app (R.app _ x)).trans (congrArg r (toOrder_app x)).symm)
  refine IsEquivalence.of_comp_right
    (isEquivalence_of_trivialFibrations (trivialFibrations_toOrder hF)) ?_
  rw [e]
  exact (isEquivalence_of_trivialFibrations (trivialFibrations_toOrder hE)).comp
    (CoherentNerve.isEquivalence_nerveMap hr.functor.asEquivalence)

/-- Maps into a small cocomplete infinity-category are ordered pointwise. -/
theorem nonempty_edge_iff (hE : ∀ K : SSet.{u}, HasColimitsOfShape K E) {A : SSet.{u}}
    {v v' : ((ihom A).obj E) _⦋0⦌} : Nonempty (Edge v v') ↔
      ∀ a : A _⦋0⦌, Nonempty (Edge ((homOfVertex v).app _ a) ((homOfVertex v').app _ a)) := by
  constructor
  · rintro ⟨e⟩ a
    rw [← evalAt_app_eq_homOfVertex_app, ← evalAt_app_eq_homOfVertex_app]
    exact ⟨e.map (evalAt E a)⟩
  · intro h
    obtain ⟨H, h₀, h₁⟩ := exists_nerve_homotopy (homOfVertex v ≫ toOrder E)
      (homOfVertex v' ≫ toOrder E) fun a =>
        ((toOrder_app _).trans_le (h a)).trans_eq (toOrder_app _).symm
    obtain ⟨e, -⟩ := exists_edge_of_homotopy H h₀ h₁
    rw [← diagramVertex_homOfVertex_eq v, ← diagramVertex_homOfVertex_eq v']
    refine nonempty_edge_of_trivialFibrations
      (trivialFibrations_ihom_map (trivialFibrations_toOrder hE) A) ?_
    rw [ihom_map_app_diagramVertex, ihom_map_app_diagramVertex]
    exact e

end ComplementaryLemmas.SmallCocomplete
