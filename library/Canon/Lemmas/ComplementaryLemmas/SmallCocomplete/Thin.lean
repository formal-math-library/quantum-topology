import Canon.Lemmas.FurtherTheory.ProductTensor.DiscreteFamily
import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.AltSliceLeftFibration
import Canon.Lemmas.InfinityCat.ContractibleFibresTrivial
import Canon.Lemmas.InfinityCat.KanInvertible
import Canon.Lemmas.InfinityCat.LeftFibrationComposite
import Canon.Lemmas.InfinityCat.Stable.FullInclusion
import Canon.Lemmas.InfinityCat.Stable.ZeroCategory
import Canon.Lemmas.SSet.HomSpaceKanComplex

/-!
# Small infinity-categories with small colimits are thin

Let a quasicategory with its simplices in a universe have all colimits of that universe.  Then any
two arrows with the same ends are equal, in all higher dimensions too: otherwise an object would
have more arrows out of a coproduct than there are arrows at all.  So the infinity-category is an
ordered set up to equivalence.

## Main results

* `ComplementaryLemmas.SmallCocomplete.trivialFibrations_toUnit_homSpace`
* `ComplementaryLemmas.SmallCocomplete.exists_boundary_filler`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet hiding IsColimitCocone
open InfinityCat InfinityCat.DiscreteDiagram FurtherTheory.DiscreteDiagram

noncomputable section

namespace ComplementaryLemmas.SmallCocomplete

variable {E : SSet.{u}} {x y : E _⦋0⦌} {K : SSet.{u}}

/-- The cocone of a family of arrows. -/
abbrev arrowsCocone (a : K ⟶ homSpace E x y) : K ⊗ Δ[1] ⟶ E :=
  lift (snd _ _) (fst _ _) ≫ homSpaceCylinder a

/-- The cocone starts at the diagram of constant value. -/
theorem ι₀_arrowsCocone (a : K ⟶ homSpace E x y) : ι₀ ≫ arrowsCocone a = SSet.const x :=
  lift_const_zero_homSpaceCylinder a

/-- The cocone ends at its vertex. -/
theorem ι₁_arrowsCocone (a : K ⟶ homSpace E x y) : ι₁ ≫ arrowsCocone a = SSet.const y :=
  lift_const_one_homSpaceCylinder a

/-- An edge of cocones over the identity is a homotopy of families of arrows. -/
theorem exists_homotopy_of_edge {p : K ⟶ E} (hp : p = SSet.const x) (a b : K ⟶ homSpace E x y)
    (e : Edge
      (altSlice.coconeVertexOf (arrowsCocone a) y ((ι₀_arrowsCocone a).trans hp.symm)
        (ι₁_arrowsCocone a))
      (altSlice.coconeVertexOf (arrowsCocone b) y ((ι₀_arrowsCocone b).trans hp.symm)
        (ι₁_arrowsCocone b)))
    (he : (altSlice.forget p).app _ e.edge = E.σ 0 y) :
    ∃ H : K ⊗ Δ[1] ⟶ homSpace E x y, ι₀ ≫ H = a ∧ ι₁ ≫ H = b := by
  subst hp
  let G : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ E := e.edge.1.1
  let v : Δ[1] ⟶ E := e.edge.1.2
  have h₀ : ι₀ ≫ G = fst K _ ≫ SSet.const x := e.edge.2.1
  have h₁ : ι₁ ≫ G = snd K _ ≫ v := e.edge.2.2
  have hv : v = SSet.const y := SSet.yonedaEquiv.injective (he.trans
    (congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => E.map φ.op y) (SimplexCategory.isTerminalZero.hom_ext _ _)))
  obtain ⟨H, hH⟩ := exists_homSpaceCylinder_eq (x := x) (y := y) (lift (snd _ _) (fst _ _) ≫ G)
    (h₀.trans (SSet.comp_const _ _)) (by
      rw [hv, SSet.comp_const] at h₁
      exact h₁)
  have hend (i : Fin 2) (c : K ⟶ homSpace E x y)
      (hc : (altSlice (SSet.const x : K ⟶ E)).δ i.rev e.edge =
        altSlice.coconeVertexOf (arrowsCocone c) y (ι₀_arrowsCocone c) (ι₁_arrowsCocone c)) :
      lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ H = c := by
    refine homSpaceCylinder_injective ?_
    rw [homSpaceCylinder_comp, hH]
    ext d ⟨t, k⟩
    have := ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun w => w.1.1) hc) d)
      (((k, SSet.stdSimplex.isTerminalObj₀.from K |>.app d k), t) : ((K ⊗ Δ[0]) ⊗ Δ[1]).obj d)
    refine Eq.trans ?_ this
    refine congrArg (fun s => G.app d ((k, s), t)) (SSet.stdSimplex.ext _ _ fun j => ?_)
    fin_cases i <;> rfl
  exact ⟨H, hend 0 a e.src_eq, hend 1 b e.tgt_eq⟩

/-- Two edges with the same simplex differ by an identity. -/
theorem exists_compStruct_of_edge_eq {z z' : E _⦋0⦌} (f : Edge x z) (f' : Edge x z')
    (h : f.edge = f'.edge) :
    ∃ i : Edge z z', i.edge = E.σ 0 z ∧ Nonempty (Edge.CompStruct f i f') := by
  obtain rfl : z = z' := f.tgt_eq.symm.trans ((congrArg (E.δ 0) h).trans f'.tgt_eq)
  obtain rfl : f = f' := Edge.ext h
  exact ⟨Edge.id z, rfl, ⟨Edge.CompStruct.compId f⟩⟩

/-- **Arrows in a small infinity-category with small colimits.**  Any two families of arrows
between two objects are homotopic: otherwise there would be more arrows out of a coproduct than
arrows at all. -/
theorem exists_homotopy [Quasicategory E] (hE : ∀ K : SSet.{u}, HasColimitsOfShape K E)
    (a b : K ⟶ homSpace E x y) :
    ∃ H : K ⊗ Δ[1] ⟶ homSpace E x y,
      (ι₀ ≫ H = a ∧ ι₁ ≫ H = b) ∨ (ι₀ ≫ H = b ∧ ι₁ ≫ H = a) := by
  classical
  let c (S : Set (E _⦋1⦌)) : sset (E _⦋1⦌) ⊗ K ⟶ homSpace E x y :=
    mapFamily fun j => if j ∈ S then a else b
  obtain ⟨h, z, h₀, hz⟩ := hE (sset (E _⦋1⦌) ⊗ K) (SSet.const x)
  obtain ⟨ha, -⟩ := id hz
  have he (S : Set (E _⦋1⦌)) : Nonempty (Edge (altSlice.coconeVertex h z ha)
      (altSlice.coconeVertexOf (arrowsCocone (c S)) y ((ι₀_arrowsCocone (c S)).trans h₀.symm)
        (ι₁_arrowsCocone (c S)))) :=
    (hz.exists_edge_coconeVertexOf _ _).2
  let e (S : Set (E _⦋1⦌)) := (he S).some
  obtain ⟨S, T, hST, hne⟩ : ∃ S T, (altSlice.forget (ι₀ ≫ h)).app _ (e S).edge =
      (altSlice.forget (ι₀ ≫ h)).app _ (e T).edge ∧ S ≠ T := by
    by_contra hcon
    push Not at hcon
    exact Function.cantor_injective
      (fun S => (altSlice.forget (ι₀ ≫ h)).app _ (e S).edge) fun S T => hcon S T
  obtain ⟨i, hi, ⟨t⟩⟩ := exists_compStruct_of_edge_eq ((e S).map (altSlice.forget (ι₀ ≫ h)))
    ((e T).map (altSlice.forget (ι₀ ≫ h))) hST
  obtain ⟨e', he', -⟩ := (altSlice.leftFibrations_forget (ι₀ ≫ h)).exists_comparison (e S) (e T) t
  obtain ⟨H, H₀, H₁⟩ := exists_homotopy_of_edge h₀ (c S) (c T) e' (he'.trans (hi.trans
    (congrArg (E.σ 0) (yonedaEquiv_const y))))
  obtain ⟨j, hj⟩ : ∃ j, ¬ (j ∈ S ↔ j ∈ T) := by
    by_contra hcon
    push Not at hcon
    exact hne (Set.ext hcon)
  let r : K ⟶ sset (E _⦋1⦌) ⊗ K := lift (SSet.const j) (𝟙 K)
  have hr (U : Set (E _⦋1⦌)) : r ≫ c U = if j ∈ U then a else b := rfl
  refine ⟨r ▷ Δ[1] ≫ H, ?_⟩
  rw [ι₀_comp_assoc, ι₁_comp_assoc, H₀, H₁, hr, hr]
  by_cases hS : j ∈ S
  · have hT : j ∉ T := fun hT => hj (iff_of_true hS hT)
    exact Or.inl ⟨if_pos hS, if_neg hT⟩
  · have hT : j ∈ T := by_contra fun hT => hj (iff_of_false hS hT)
    exact Or.inr ⟨if_neg hS, if_pos hT⟩

/-- The mapping spaces with an element are contractible. -/
theorem trivialFibrations_toUnit_homSpace [Quasicategory E]
    (hE : ∀ K : SSet.{u}, HasColimitsOfShape K E) (e : Edge x y) :
    trivialFibrations (toUnit (homSpace E x y)) := by
  have := kanComplex_homSpace_of_quasicategory x y
  have hend (i : Fin 2) : lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 (Δ[0] : SSet.{u})) ≫
      fst Δ[1] Δ[0] ≫ SSet.yonedaEquiv.symm e.edge = SSet.const (E.δ i.rev e.edge) := by
    rw [lift_fst_assoc, const_comp]
    refine congrArg (fun φ => SSet.const (E.map φ e.edge)) (Quiver.Hom.unop_inj
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => ?_))))
    fin_cases i <;> fin_cases j <;> rfl
  obtain ⟨m, -⟩ := exists_homSpaceCylinder_eq (x := x) (y := y)
    (fst Δ[1] (Δ[0] : SSet.{u}) ≫ SSet.yonedaEquiv.symm e.edge)
    ((hend 0).trans (congrArg SSet.const e.src_eq)) ((hend 1).trans (congrArg SSet.const e.tgt_eq))
  have := HomInitial.quasicategory_point.{u}
  have hm : AreNaturallyEquivalent (𝟙 (homSpace E x y)) (stdSimplex.isTerminalObj₀.from _ ≫ m) := by
    obtain ⟨H, ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩⟩ := exists_homotopy hE (𝟙 (homSpace E x y))
      (stdSimplex.isTerminalObj₀.from _ ≫ m)
    · exact ⟨H, h₀, h₁, fun _ => isInvertibleEdge_of_kanComplex _⟩
    · exact AreNaturallyEquivalent.symm ⟨H, h₀, h₁, fun _ => isInvertibleEdge_of_kanComplex _⟩
  have : IsEquivalence (stdSimplex.isTerminalObj₀.from (homSpace E x y)) :=
    ⟨inferInstance, inferInstance, m, hm, by
      rw [stdSimplex.isTerminalObj₀.hom_ext (m ≫ stdSimplex.isTerminalObj₀.from _) (𝟙 _)]
      exact areNaturallyEquivalent_refl _⟩
  exact this.trivialFibrations_toUnit
    (ZeroCategory.trivialFibrations_toUnit_of_isTerminal stdSimplex.isTerminalObj₀)

/-- **A small infinity-category with small colimits is thin**: every boundary of dimension at least
two has a filler. -/
theorem exists_boundary_filler [Quasicategory E] (hE : ∀ K : SSet.{u}, HasColimitsOfShape K E)
    {n : ℕ} (b : (∂Δ[n + 2] : SSet.{u}) ⟶ E) : ∃ t : Δ[n + 2] ⟶ E, ∂Δ[n + 2].ι ≫ t = b := by
  let x : E _⦋0⦌ := b.app _ (boundaryVertex (n + 1) 0)
  let P : Set (E _⦋0⦌) := {y | Nonempty (Edge x y)}
  have hP (v : (∂Δ[n + 2] : SSet.{u}) _⦋0⦌) : b.app _ v ∈ P := by
    obtain ⟨i, rfl⟩ : ∃ i, v = boundaryVertex (n + 1) i :=
      ⟨stdSimplex.obj₀Equiv v.1, Subtype.ext (stdSimplex.obj₀Equiv.symm_apply_apply v.1).symm⟩
    let e : (∂Δ[n + 2] : SSet.{u}) _⦋1⦌ :=
      ⟨stdSimplex.edge (n + 2) 0 i (Fin.zero_le i), by simp [boundary_obj_eq_univ]⟩
    refine ⟨(Edge.mk (X := (∂Δ[n + 2] : SSet.{u})) e ?_ ?_).map b⟩
    · exact Subtype.ext (SSet.stdSimplex.ext _ _ fun j => by fin_cases j; rfl)
    · exact Subtype.ext (SSet.stdSimplex.ext _ _ fun j => by fin_cases j; rfl)
  have hb : Subcomplex.range b ≤ InfinityCat.fullSubcomplex E P := range_le_fullSubcomplex b hP
  have hx : IsHomInitial (InfinityCat.fullSubcomplex E P : SSet.{u})
      ((Subcomplex.lift b hb).app _ (boundaryVertex (n + 1) 0)) := fun y =>
    (isFullInclusion_infinityCat_fullSubcomplex P).trivialFibrations_homSpace
      (trivialFibrations_toUnit_homSpace hE ((vertex_mem_fullSubcomplex_iff _).1 y.2).some)
  obtain ⟨t, ht⟩ := isStronglyInitial_of_isHomInitial hx (n + 1) (Subcomplex.lift b hb) rfl
  refine ⟨t ≫ Subcomplex.ι _, ?_⟩
  rw [← Category.assoc, ht, Subcomplex.lift_ι]

end ComplementaryLemmas.SmallCocomplete
