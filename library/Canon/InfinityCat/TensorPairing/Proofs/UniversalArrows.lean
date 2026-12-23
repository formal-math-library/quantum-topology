import Canon.InfinityCat.PresentableTensor.Proofs.UniversalArrow
import Canon.Lemmas.InfinityCat.EquivalenceFullyFaithful
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.LocalizationExistence
import Canon.Lemmas.InfinityCat.Monadicity.InvertibleArrows
import Canon.Lemmas.InfinityCat.Proofs.CocontinuousEquivalence
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence

/-!
# Universal arrows under change of source, functor and target

An invertible edge into the source of a universal arrow composes with it to a universal arrow,
an equivalence out of the target carries universal arrows to universal arrows, and a universal
arrow to a map followed by the component of a natural equivalence is universal to the other map.

## Main results

* `InfinityCat.IsUniversalArrow.comp_left`
* `InfinityCat.IsUniversalArrow.map_of_isEquivalence`
* `InfinityCat.IsUniversalArrow.of_isInvertibleTransformation`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

namespace InfinityCat

open SSet.Truncated (HomotopyCategory)

variable {C D E : SSet.{u}}

/-- An edge with the same underlying simplex and equal endpoints is universal as well. -/
theorem IsUniversalArrow.of_edge_eq_of_eq {G : D ⟶ C} {c c' : C _⦋0⦌} {d : D _⦋0⦌}
    {e : Edge c (G.app _ d)} (he : IsUniversalArrow G e) (hc : c = c')
    {e' : Edge c' (G.app _ d)} (h : e'.edge = e.edge) : IsUniversalArrow G e' := by
  subst hc
  rwa [Edge.ext h]

variable [Quasicategory C] [Quasicategory D]

/-- An invertible edge into the source of a universal arrow composes with it to a universal
arrow. -/
theorem IsUniversalArrow.comp_left {G : D ⟶ C} {c c' : C _⦋0⦌} {d : D _⦋0⦌}
    {f : Edge c c'} (hf : IsInvertibleEdge f) {e : Edge c' (G.app _ d)}
    (he : IsUniversalArrow G e) {e' : Edge c (G.app _ d)}
    (h : HomotopyCategory.homMk f.toTruncated ≫ HomotopyCategory.homMk e.toTruncated =
      HomotopyCategory.homMk e'.toTruncated) : IsUniversalArrow G e' := by
  have hf' : IsUniversalArrow (𝟙 C) f :=
    IsUniversalArrow.of_compStruct (γ := f) (Edge.CompStruct.idComp f) hf (isUniversalArrow_id c)
  obtain ⟨s⟩ : Nonempty (Edge.CompStruct f (e.map (𝟙 C)) e') :=
    (TwoCells.nonempty_compStruct_iff _ _ _).2 h
  intro y
  obtain ⟨φ, hφ, hφ'⟩ := IsUniversalArrow.comp_of_compStruct (G := 𝟙 C) hf' he s y
  exact ⟨φ, hφ, hφ'⟩

/-- An equivalence out of the target carries universal arrows to universal arrows. -/
theorem IsUniversalArrow.map_of_isEquivalence [Quasicategory E] {G : D ⟶ C} {c : C _⦋0⦌}
    {d : D _⦋0⦌} {e : Edge c (G.app _ d)} (he : IsUniversalArrow G e) {Q : C ⟶ E}
    (hQ : IsEquivalence Q) : IsUniversalArrow (G ≫ Q) (d := d) (e.map Q) :=
  IsUniversalArrow.comp_of_compStruct (e₁ := Edge.id (Q.app _ c))
    (isUniversalArrow_id_of_isHomotopyEquivalence Q
      (isFullyFaithful_iff.1 hQ.isFullyFaithful_mapSpace c)) he
    (Edge.CompStruct.idComp _)

namespace invertibleArrows

/-- The tautological cylinder of the invertible arrows. -/
noncomputable def eval (C : SSet.{u}) : (invertibleArrows C : SSet.{u}) ⊗ Δ[1] ⟶ C :=
  (β_ _ _).hom ≫ uncurry (invertibleArrows C).ι

omit [Quasicategory C] [Quasicategory D] in
/-- The evaluations are the ends of the tautological cylinder. -/
theorem ev_eq (i : Fin 2) : ev C i =
    lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ eval C := by
  have := comp_ev (𝟙 (invertibleArrows C : SSet.{u})) i
  rwa [Category.id_comp, Category.id_comp] at this

omit [Quasicategory C] [Quasicategory D] in
/-- An evaluation of an edge is the tautological cylinder beside an end. -/
theorem ev_app_edge (i : Fin 2) (a : (invertibleArrows C : SSet.{u}) _⦋1⦌) :
    (ev C i).app _ a = (eval C).app _
      (a, (Edge.id (stdSimplex.obj₀Equiv.symm i : (Δ[1] : SSet.{u}) _⦋0⦌)).edge) := by
  rw [ev_eq]
  exact congrArg (fun b => (eval C).app _ (a, b))
    (congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => (Δ[1] : SSet.{u}).map φ.op _) (Subsingleton.elim _ _))

/-- At a degenerate edge of a family the tautological cylinder is the family's cylinder. -/
theorem eval_app_ofCylinder {T : SSet.{u}} (g : T ⊗ Δ[1] ⟶ C)
    (hg : IsInvertibleTransformation g) (z : T _⦋0⦌) (s : (Δ[1] : SSet.{u}) _⦋1⦌) :
    (eval C).app _ ((Edge.id ((ofCylinder g hg).app _ z)).edge, s) =
      g.app _ ((Edge.id z).edge, s) := by
  have key : (ofCylinder g hg ▷ Δ[1]) ≫ eval C = g := by
    rw [eval, BraidedCategory.braiding_naturality_left_assoc, ← uncurry_natural_left,
      uncurry_ofCylinder]
  generalize ofCylinder g hg = γ at key ⊢
  subst key
  rw [← Edge.map_id]
  rfl

end invertibleArrows

/-- A universal arrow to `G` followed by the component of a natural equivalence from `G` to `G'`
is a universal arrow to `G'`. -/
theorem IsUniversalArrow.of_isInvertibleTransformation {G G' : D ⟶ C} {h : D ⊗ Δ[1] ⟶ C}
    (h₀ : ι₀ ≫ h = G) (h₁ : ι₁ ≫ h = G') (hh : IsInvertibleTransformation h) {c : C _⦋0⦌}
    {d : D _⦋0⦌} {e : Edge c (G.app _ d)} (he : IsUniversalArrow G e)
    {η : Edge (G.app _ d) (G'.app _ d)}
    (hη : η.edge = SSet.yonedaEquiv (lift (SSet.const d) (𝟙 Δ[1]) ≫ h))
    {e' : Edge c (G'.app _ d)}
    (hee' : HomotopyCategory.homMk e.toTruncated ≫ HomotopyCategory.homMk η.toTruncated =
      HomotopyCategory.homMk e'.toTruncated) : IsUniversalArrow G' e' := by
  let W : SSet.{u} := invertibleArrows C
  have : Quasicategory W := quasicategory_fullSubcomplex _
  let H : D ⟶ W := invertibleArrows.ofCylinder h hh
  have hid : IsInvertibleTransformation (fst Δ[0] Δ[1] ≫ SSet.const c) := fun k =>
    isInvertibleEdge_of_edge_eq (f := Edge.id ((SSet.const c : Δ[0] ⟶ C).app _ k)) (by
      rw [lift_fst_assoc, const_comp]
      exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => C.map φ.op _) (Subsingleton.elim _ _))
      (isInvertibleEdge_id _)
  let t : Δ[0] ⟶ W := invertibleArrows.ofCylinder _ hid
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let c₀ : W _⦋0⦌ := t.app _ pt
  let ev : Fin 2 → (W ⟶ C) := invertibleArrows.ev C
  have hc : ∀ i, (ev i).app _ c₀ = c := fun i => by
    change (t ≫ invertibleArrows.ev C i).app _ pt = c
    rw [invertibleArrows.comp_ev, invertibleArrows.uncurry_ofCylinder, lift_fst_assoc,
      Category.id_comp]
    simp
  have hev : ∀ i, IsUniversalArrow (ev i) (Edge.id ((ev i).app _ c₀)) := fun i =>
    isUniversalArrow_id_of_isHomotopyEquivalence _
      (isFullyFaithful_iff.1 (isEquivalence_of_trivialFibration _
      fun n => invertibleArrows.trivialFibrations_ev i _
        (MorphismProperty.monomorphisms.infer_property _)).isFullyFaithful_mapSpace c₀)
  obtain rfl : G = H ≫ ev 0 := h₀.symm.trans (invertibleArrows.ofCylinder_ev_zero h hh).symm
  obtain rfl : G' = H ≫ ev 1 := h₁.symm.trans (invertibleArrows.ofCylinder_ev_one h hh).symm
  obtain ⟨l, hl₀, hl₁, hl⟩ := exists_cylinder_lift_ends (invertibleArrows.trivialFibrations_ev 0)
    (snd Δ[0] Δ[1] ≫ SSet.yonedaEquiv.symm e.edge) (SSet.const c₀) (H.app _ d)
    (by rw [ι₀_snd_edge, const_comp]; exact congrArg SSet.const (hc 0))
    (by rw [ι₁_snd_edge, const_comp]; rfl)
  -- the arrow lifted to invertible arrows
  let k : Δ[1] ⟶ W := lift (SSet.const pt) (𝟙 Δ[1]) ≫ l
  have hk₀ : k ≫ ev 0 = SSet.yonedaEquiv.symm e.edge := by
    rw [Category.assoc, show l ≫ ev 0 = _ from hl, lift_snd_assoc, Category.id_comp]
  have hend : ∀ (i : Fin 2) (z : W _⦋0⦌),
      lift (𝟙 (Δ[0] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ l = SSet.const z →
      k.app _ (stdSimplex.obj₀Equiv.symm i) = z := fun i z hz => by
    have hlk : SSet.const (stdSimplex.obj₀Equiv.symm i) ≫ k =
        lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ l := by
      rw [← Category.assoc]
      congr 1
      exact CartesianMonoidalCategory.hom_ext _ _
        (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)
    rw [hz, const_comp] at hlk
    simpa using congrArg (fun φ : Δ[0] ⟶ W => φ.app _ pt) hlk
  let e₂ : Edge c₀ (H.app _ d) := Edge.mk (SSet.yonedaEquiv k)
    ((yonedaEquiv_symm_app_zero (SSet.yonedaEquiv k)).symm.trans
      (by rw [Equiv.symm_apply_apply]; exact hend 0 _ hl₀))
    ((yonedaEquiv_symm_app_one (SSet.yonedaEquiv k)).symm.trans
      (by rw [Equiv.symm_apply_apply]; exact hend 1 _ hl₁))
  have he₂ : (e₂.map (ev 0)).edge = e.edge := by
    change (ev 0).app _ (SSet.yonedaEquiv k) = _
    rw [← SSet.yonedaEquiv_comp, hk₀, Equiv.apply_symm_apply]
  have hu : IsUniversalArrow H e₂ :=
    IsUniversalArrow.of_comp (hev 0) (he.of_edge_eq_of_eq (hc 0).symm he₂)
      (Edge.CompStruct.idComp _)
  have hu₁ : IsUniversalArrow (H ≫ ev 1) (d := d) (e₂.map (ev 1)) :=
    IsUniversalArrow.comp_of_compStruct (e₁ := Edge.id ((ev 1).app _ c₀)) (hev 1) hu
      (Edge.CompStruct.idComp _)
  let e'' : Edge c ((H ≫ ev 1).app _ d) :=
    Edge.mk (e₂.map (ev 1)).edge ((e₂.map (ev 1)).src_eq.trans (hc 1)) (e₂.map (ev 1)).tgt_eq
  refine (hu₁.of_edge_eq_of_eq (hc 1) (e' := e'') rfl).congr_homMk ?_
  rw [← hee']
  refine ((congrArg (· ≫ _) (HomotopyCategory.homMk_id (V := (truncation 2).obj C) c)).trans
    (Category.id_comp _)).symm.trans ?_
  -- both composites are those of the square of the edge in `W` and the interval
  let p₀ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let p₁ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  let q : Edge p₀ p₁ := Edge.mk (SSet.yonedaEquiv (𝟙 Δ[1]))
    ((yonedaEquiv_symm_app_zero _).symm.trans (by rw [Equiv.symm_apply_apply]; rfl))
    ((yonedaEquiv_symm_app_one _).symm.trans (by rw [Equiv.symm_apply_apply]; rfl))
  refine homMk_comp_eq_of_edge_eq
    (LocalizationExistence.homMk_square (invertibleArrows.eval C) e₂ q).symm ?_ ?_ ?_ ?_
  · refine Eq.trans ?_ (invertibleArrows.eval_app_ofCylinder _ hid pt q.edge).symm
    exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => C.map φ.op c) (Subsingleton.elim _ _)
  · exact invertibleArrows.ev_app_edge 1 e₂.edge
  · exact he₂.symm.trans (invertibleArrows.ev_app_edge 0 e₂.edge)
  · refine hη.trans (Eq.trans ?_ (invertibleArrows.eval_app_ofCylinder h hh d q.edge).symm)
    exact congrArg (fun a => h.app _ (a, q.edge))
      (congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => D.map φ.op d) (Subsingleton.elim _ _))

end InfinityCat
