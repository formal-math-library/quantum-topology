import Canon.Lemmas.DerivedGeometry.SmoothDescent.ContractibleSections
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.DiscreteSections

/-!
# Vertices that detect sections of left fibrations

Vertices of `B` detect sections if each left fibration over `B` with contractible fibres over them
has contractible sections.  Then two sections of a left fibration whose fibres over these vertices
are discrete are homotopic as soon as they are joined in one fibre, over a vertex with edges to all
others: the vertices joined to the first section form a left fibration with contractible fibres.

## Main definitions and results

* `DerivedGeometry.DetectsSections`;
* `DerivedGeometry.exists_homotopy_of_detectsSections`: homotopies of sections.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open InfinityCat hiding const_app_vertex
open SatakeTheory.Tori

noncomputable section

namespace DerivedGeometry

variable {B : SSet.{u}}

/-- Vertices of the base *detect* sections if each left fibration that is contractible over them
has contractible sections. -/
def DetectsSections (P : Set (B _⦋0⦌)) : Prop :=
  ∀ W : Over B, SSet.leftFibrations W.hom →
    (∀ y ∈ P, SSet.trivialFibrations (toUnit (fibre W.hom y : SSet.{u}))) →
    HasContractibleSections W (𝟙 B)

variable {E : SSet.{u}} {p : E ⟶ B} (hp : SSet.leftFibrations p) {P : Set (B _⦋0⦌)}

/-- The vertices joined to a section. -/
abbrev joinedTo (p : E ⟶ B) (m : B ⟶ E) : E.Subcomplex :=
  InfinityCat.fullSubcomplex E {x | IsVerticallyJoined p x (m.app _ (p.app _ x))}

include hp

/-- The vertices joined to a section have contractible fibres where the fibration is discrete. -/
theorem trivialFibrations_fibre_joinedTo {m : B ⟶ E} (hm : m ≫ p = 𝟙 B) {y : B _⦋0⦌}
    (h : ∀ (n : ℕ) (u : (∂Δ[n + 2] : SSet.{u}) ⟶ (fibre p y : SSet.{u})),
      ∃ t : Δ[n + 2] ⟶ _, ∂Δ[n + 2].ι ≫ t = u) :
    SSet.trivialFibrations (toUnit (fibre ((joinedTo p m).ι ≫ p) y : SSet.{u})) := by
  have hm' (v : B _⦋0⦌) : p.app _ (m.app _ v) = v :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hm (op ⦋0⦌)) v
  have hmem (x : E _⦋0⦌) (hx : p.app _ x = y) :
      x ∈ (joinedTo p m).obj (op ⦋0⦌) ↔ IsVerticallyJoined p x (m.app _ y) :=
    (vertex_mem_fullSubcomplex_iff x).trans (hx ▸ Iff.rfl)
  rw [SSet.trivialFibrations, SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {a b} sq => ?_⟩
  let u : (∂Δ[n] : SSet.{u}) ⟶ joinedTo p m := a ≫ (fibre ((joinedTo p m).ι ≫ p) y).ι
  have hu : u ≫ (joinedTo p m).ι ≫ p = SSet.const y := by
    rw [Category.assoc, fibre_ι_comp, comp_const]
  have hv (x) : p.app _ (u.app _ x).1 = y :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hu (op ⦋0⦌)) x).trans (const_app_vertex _ _)
  have hj (x) : IsVerticallyJoined p (u.app _ x).1 (m.app _ y) := (hmem _ (hv x)).1 (u.app _ x).2
  suffices h' : ∃ w : Δ[n] ⟶ E, ∂Δ[n].ι ≫ w = u ≫ (joinedTo p m).ι ∧ w ≫ p = SSet.const y ∧
      ∀ x, w.app _ x ∈ (joinedTo p m).obj (op ⦋0⦌) by
    obtain ⟨w, hw, hwp, hwS⟩ := h'
    have hr := range_le_fullSubcomplex w fun x => (vertex_mem_fullSubcomplex_iff _).1 (hwS x)
    exact ⟨⟨⟨Subcomplex.lift (Subcomplex.lift w hr) (range_le_fibre _ _ _ (by
        rw [Subcomplex.lift_ι_assoc, hwp])), (cancel_mono (fibre _ y).ι).1
      ((cancel_mono (joinedTo p m).ι).1 (by
        rw [Category.assoc, Category.assoc, Subcomplex.lift_ι_assoc, Subcomplex.lift_ι, hw])),
      toUnit_unique _ _⟩⟩⟩
  clear_value u
  match n, u, hu, hv, hj with
  | 0, u, _, _, _ =>
    exact ⟨SSet.const (m.app _ y), SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun z =>
      (z.2 fun i => ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩).elim,
      (const_comp _ _).trans (congrArg SSet.const (hm' y)), fun x => (hmem _ (by
        rw [const_app_vertex, hm'])).2 (by rw [const_app_vertex]; exact .refl _)⟩
  | n + 1, u, hu, hv, hj =>
    obtain ⟨w, hw, hwp⟩ : ∃ w : Δ[n + 1] ⟶ E, ∂Δ[n + 1].ι ≫ w = u ≫ (joinedTo p m).ι ∧
        w ≫ p = SSet.const y := by
      match n, u, hu, hv, hj with
      | 0, u, _, hv, hj =>
        obtain ⟨e, he⟩ := isVerticallyJoined_of_span hp
          (isVerticallyJoined_of_span hp (hj (Eventual.endVertex 0)) (.refl _))
          (isVerticallyJoined_of_span hp (hj (Eventual.endVertex 1)) (.refl _))
        refine ⟨e.toMap, exists_extension_boundary_one (u ≫ (joinedTo p m).ι) e, ?_⟩
        rw [Edge.toMap, yonedaEquiv_symm_comp, he]
        exact yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans ((congrArg (B.σ 0)
          (hv _)).trans (InfinityCat.const_app_edge y (yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))).symm))
      | n + 1, u, hu, _, _ =>
        obtain ⟨t, ht⟩ := h n (Subcomplex.lift (u ≫ (joinedTo p m).ι) (range_le_fibre _ _ _ hu))
        exact ⟨t ≫ (fibre p y).ι, by rw [reassoc_of% ht, Subcomplex.lift_ι], by
          rw [Category.assoc, fibre_ι_comp, comp_const]⟩
    refine ⟨w, hw, hwp, fun x => ?_⟩
    have hx : x ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
      rw [boundary_obj_eq_univ 0 (n + 1) (by omega)]
      exact Set.mem_univ _
    exact (congrArg (fun f : (∂Δ[n + 1] : SSet.{u}) ⟶ E => f.app _ ⟨x, hx⟩ ∈
      (joinedTo p m).obj (op ⦋0⦌)) hw).mpr (u.app _ ⟨x, hx⟩).2

/-- **Sections of a left fibration that is discrete over vertices which detect sections** are
homotopic as soon as they are joined at a vertex with edges to all others. -/
theorem exists_homotopy_of_detectsSections (hP : DetectsSections P)
    (h : ∀ y ∈ P, ∀ (n : ℕ) (u : (∂Δ[n + 2] : SSet.{u}) ⟶ (fibre p y : SSet.{u})),
      ∃ t : Δ[n + 2] ⟶ _, ∂Δ[n + 2].ι ≫ t = u) {m m' : B ⟶ E} (hm : m ≫ p = 𝟙 B)
    (hm' : m' ≫ p = 𝟙 B) {y₀ : B _⦋0⦌} (hy₀ : ∀ y, Nonempty (Edge y₀ y))
    (hj : IsVerticallyJoined p (m'.app _ y₀) (m.app _ y₀)) :
    ∃ H : B ⊗ Δ[1] ⟶ E, H ≫ p = fst _ _ ∧ ι₀ ≫ H = m ∧ ι₁ ≫ H = m' := by
  have happ {l : B ⟶ E} (hl : l ≫ p = 𝟙 B) (v : B _⦋0⦌) : p.app _ (l.app _ v) = v :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hl (op ⦋0⦌)) v
  have hq : SSet.leftFibrations ((joinedTo p m).ι ≫ p) :=
    MorphismProperty.comp_mem leftHornInclusions.rlp _ _
      (leftFibrations_fullSubcomplex_ι _ fun _ _ a hx => isVerticallyJoined_of_edge hp hm a hx) hp
  have hr {l : B ⟶ E} (hl : l ≫ p = 𝟙 B) (h₀ : IsVerticallyJoined p (l.app _ y₀) (m.app _ y₀)) :=
    range_le_fullSubcomplex (P := {x | IsVerticallyJoined p x (m.app _ (p.app _ x))}) l fun y =>
      isVerticallyJoined_of_edge hp hm ((hy₀ y).some.map l) (by rwa [happ hl])
  obtain ⟨H, hH, h₀, h₁⟩ := (hP (Over.mk ((joinedTo p m).ι ≫ p)) hq fun y hy =>
    trivialFibrations_fibre_joinedTo hp hm (h y hy)).exists_homotopy
      (s := Subcomplex.lift m (hr hm (.refl _))) (t := Subcomplex.lift m' (hr hm' hj))
      ((Subcomplex.lift_ι_assoc _ _ _).trans hm) ((Subcomplex.lift_ι_assoc _ _ _).trans hm')
  exact ⟨H ≫ (joinedTo p m).ι, (Category.assoc _ _ _).trans (hH.trans (Category.comp_id _)),
    by rw [reassoc_of% h₀, Subcomplex.lift_ι], by rw [reassoc_of% h₁, Subcomplex.lift_ι]⟩

end DerivedGeometry
