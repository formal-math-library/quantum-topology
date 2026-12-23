import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Cocones
import Canon.Bridge.Proofs.InfinityCat.Equivalence.OfFullyFaithful
import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.AdjunctionFinal
import Canon.Lemmas.InfinityCat.CompactAdjoint
import Canon.Lemmas.InfinityCat.CompactRetract
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.Monadicity.InvertibleArrows
import Canon.Lemmas.InfinityCat.SmallColimits

/-!
# Invariance under equivalence

Full faithfulness is invariant under natural equivalence of functors, compactness under
isomorphism of objects in the homotopy category and under equivalences of infinity-categories, and
colimit cocones under natural equivalence of diagrams, with the same apex.  An invertible edge is
a colimit cocone on a point.

See more: Lurie, *Higher topos theory*, Sections 1.2.10 and 1.2.13.

## Main results

* `InfinityCat.IsFullyFaithful.of_areNaturallyEquivalent`
* `InfinityCat.isCardinalCompact_of_vertexIso`, `InfinityCat.IsEquivalence.isCardinalCompact_app`
* `InfinityCat.exists_isColimitCocone_point`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SSet hiding Homotopy

namespace InfinityCat

variable {A B K X Y : SSet.{u}}

/-- A functor naturally equivalent to a fully faithful one is fully faithful. -/
theorem IsFullyFaithful.of_areNaturallyEquivalent [Quasicategory A] [Quasicategory B] {f g : A ⟶ B}
    (hf : IsFullyFaithful f) (h : AreNaturallyEquivalent f g) : IsFullyFaithful g := by
  obtain ⟨H, rfl, rfl, hH⟩ := h
  rw [← invertibleArrows.ofCylinder_ev_zero H hH] at hf
  rw [← invertibleArrows.ofCylinder_ev_one H hH]
  refine isFullyFaithful_iff_isHomEquivalence.2 (IsHomEquivalence.comp ?_
    (.of_rlp (invertibleArrows.trivialFibrations_ev 1)))
  exact (isFullyFaithful_iff_isHomEquivalence.1 hf).of_comp
    (.of_rlp (invertibleArrows.trivialFibrations_ev 0))

/-- An object isomorphic to a compact one in the homotopy category is compact. -/
theorem isCardinalCompact_of_vertexIso [Quasicategory X] {x b : X _⦋0⦌} (h : X.VertexIso x b)
    {κ : Cardinal.{w}} (hb : SSet.IsCardinalCompact.{w} κ b) :
    SSet.IsCardinalCompact.{w} κ x :=
  isCardinalCompact_of_retract h.some.retract hb

/-- An equivalence carries compact objects to compact objects. -/
theorem IsEquivalence.isCardinalCompact_app {F : X ⟶ Y} (hF : IsEquivalence F) {x : X _⦋0⦌}
    {κ : Cardinal.{w}} (hx : SSet.IsCardinalCompact.{w} κ x) :
    SSet.IsCardinalCompact.{w} κ (F.app _ x) := by
  obtain ⟨hX, hY, -⟩ := id hF
  let F' : (⟨X, hX⟩ : SSet.QCat.{u}) ⟶ ⟨Y, hY⟩ := ObjectProperty.homMk F
  obtain ⟨G, ⟨a⟩, ⟨b⟩, -⟩ := exists_adjoints_of_isEquivalence (Φ := F') hF
  obtain ⟨adj⟩ := (Adjunction.nonempty_iff_bicategory F' G).2 ⟨a⟩
  obtain ⟨adj'⟩ := (Adjunction.nonempty_iff_bicategory G F').2 ⟨b⟩
  refine adj.isCardinalCompact_app (fun K hK p c _ hc ↦ (mapsToColimit_iff G.hom c).2 ?_) hx
  refine IsColimitCocone.sset ?_
  rw [coconeCylinder_coconeSpaceMap, coconeApex_coconeSpaceMap]
  exact adj'.isColimitCocone_comp (isColimitCocone_of_sset hc)

/-- An invertible edge out of `a` is a colimit cocone on the point at `a`. -/
theorem exists_isColimitCocone_point [Quasicategory X] {a b : X _⦋0⦌} {e : Edge a b}
    (he : IsInvertibleEdge e) :
    ∃ c : (coconeSpace (SSet.const (X := (Δ[0] : SSet.{u})) a)) _⦋0⦌,
      SSet.IsColimitCocone c ∧ coconeApex c = b := by
  let h : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ X := snd _ _ ≫ SSet.yonedaEquiv.symm e.edge
  have h₀ : ι₀ ≫ h = SSet.const a := by
    rw [← SSet.yonedaEquiv_symm_zero, ← e.src_eq, ← stdSimplex.δ_comp_yonedaEquiv_symm,
      ← Category.assoc]
    refine congrArg (· ≫ _) ?_
    simp [stdSimplex.δ_one_eq_const]
  have h₁ : ι₁ ≫ h = SSet.const b := by
    rw [← SSet.yonedaEquiv_symm_zero, ← e.tgt_eq, ← stdSimplex.δ_comp_yonedaEquiv_symm,
      ← Category.assoc]
    refine congrArg (· ≫ _) ?_
    simp [stdSimplex.δ_zero_eq_const]
  obtain ⟨c, hc, hb⟩ := exists_coconeCylinder_eq h b h₀ h₁
  refine ⟨c, IsColimitCocone.sset ?_, hb⟩
  rw [hc, hb, isColimitCocone_iff_isColimitCylinder]
  let H : SSet.Homotopy (SSet.const a : (Δ[0] : SSet.{u}) ⟶ X) (SSet.const b) :=
    Homotopy.ofCylinder h h₀ h₁
  refine ⟨_, H, rfl, isColimitCocone_ofHomotopy_of_isTerminal stdSimplex.isTerminalObj₀ H
    (stdSimplex.obj₀Equiv.symm 0) ?_⟩
  refine isEquivalenceEdge_of_edge_eq ?_ ((isInvertibleEdge_iff_isEquivalenceEdge e).1 he)
  refine (SSet.yonedaEquiv.apply_symm_apply e.edge).symm.trans ?_
  exact congrArg ((SSet.yonedaEquiv.symm e.edge).app (op ⦋1⦌)) (by ext i; fin_cases i <;> rfl)

/-- A colimit cocone moves along a natural equivalence of diagrams without moving the apex. -/
theorem exists_isColimitCocone_of_areNaturallyEquivalent [Quasicategory X] {h : K ⊗ Δ[1] ⟶ X}
    {x : X _⦋0⦌} (hh : IsColimitCocone h x) {p : K ⟶ X}
    (hp : AreNaturallyEquivalent (ι₀ ≫ h) p) :
    ∃ h' : K ⊗ Δ[1] ⟶ X, ι₀ ≫ h' = p ∧ IsColimitCocone h' x := by
  obtain ⟨H, hH₀, rfl, hH⟩ := hp
  obtain ⟨hx, -⟩ := id hh
  have hc : IsInvertibleTransformation (fst (Δ[0] : SSet.{u}) Δ[1] ≫ SSet.const x) := fun k ↦
    isInvertibleEdge_of_edge_eq (f := Edge.id x) (by
      rw [lift_fst_assoc, const_comp, SSet.const_app_vertex]
      exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ ↦ X.map φ.op x) (Subsingleton.elim _ _))
      (isInvertibleEdge_id _)
  let z : (invertibleArrows X : SSet.{u}) _⦋0⦌ :=
    SSet.yonedaEquiv (invertibleArrows.ofCylinder _ hc)
  have hz : ∀ i, (invertibleArrows.ev X i).app _ z = x := fun i ↦ by
    rw [← SSet.yonedaEquiv_comp]
    refine Eq.trans ?_ (SSet.yonedaEquiv_const x)
    fin_cases i
    · exact congrArg SSet.yonedaEquiv
        ((invertibleArrows.ofCylinder_ev_zero _ _).trans (ι₀_fst_assoc _ _))
    · exact congrArg SSet.yonedaEquiv
        ((invertibleArrows.ofCylinder_ev_one _ _).trans (ι₁_fst_assoc _ _))
  obtain ⟨l, hl₀, hl₁, hl⟩ := exists_cylinder_lift_ends
    (invertibleArrows.trivialFibrations_ev (C := X) 0) h (invertibleArrows.ofCylinder H hH) z
    ((invertibleArrows.ofCylinder_ev_zero H hH).trans hH₀)
    ((const_comp z _).trans ((congrArg SSet.const (hz 0)).trans hx.symm))
  refine ⟨l ≫ invertibleArrows.ev X 1, ?_, ?_⟩
  · rw [← Category.assoc, hl₀, invertibleArrows.ofCylinder_ev_one]
  · have hlz : IsColimitCocone l z :=
      (isColimitCocone_comp_iff_of_trivialFibration (invertibleArrows.trivialFibrations_ev 0)
        hl₁).1 (by rwa [hl, hz])
    have := (isColimitCocone_comp_iff_of_trivialFibration
      (invertibleArrows.trivialFibrations_ev 1) hl₁).2 hlz
    rwa [hz] at this

end InfinityCat
