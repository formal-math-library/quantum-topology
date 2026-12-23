/-
Invertible morphisms of symmetric monoidal functors.
-/
import Canon.HomologyTheories.Proofs.Currying.Basic
import Canon.Lemmas.InfinityCat.CoCartesianFactor
import Canon.Lemmas.InfinityCat.PointwiseInvertible
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.SymmetricMonoidal

/-!
# Invertible morphisms of symmetric monoidal functors

A morphism of symmetric monoidal functors is invertible when all its values are.  Its value at
the target of a coCartesian edge is invertible when the value at the source is, and, by the
Segal condition, its value over `{*, 1, …, m}` is invertible when those at the targets of
coCartesian edges over the `m` projections to `{*, 1}` are.

See more: Lurie, *Higher algebra*, Lemma 3.2.2.6.

## Main results

* `FieldTheoryResults.DefectTriple.isInvertibleEdge_funTensor_of_forall`
* `FieldTheoryResults.DefectTriple.isInvertibleEdge_value_target`
* `FieldTheoryResults.DefectTriple.isInvertibleEdge_value_of_segal`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat InfinityCat.LocalizationExistence

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {C V : SSet.{u}} {p : C ⟶ NFin.{u}} {q : V ⟶ NFin.{u}}

variable (p q) in
/-- The evaluation of symmetric monoidal functors. -/
abbrev evalFun : C ⊗ (FunTensor p q : SSet.{u}) ⟶ V :=
  MonoidalClosed.uncurry (FunTensor p q).ι

/-- The value at `c` of a morphism of symmetric monoidal functors. -/
abbrev valueEdge {x y : (FunTensor p q : SSet.{u}) _⦋0⦌} (ε : Edge x y) (c : C _⦋0⦌) :
    Edge ((evalFun p q).app _ (c, x)) ((evalFun p q).app _ (c, y)) :=
  (pairEdge (Edge.id c) ε).map (evalFun p q)

/-- A value of a morphism lies over a degenerate edge. -/
theorem app_valueEdge {x y : (FunTensor p q : SSet.{u}) _⦋0⦌} (ε : Edge x y) (c : C _⦋0⦌) :
    q.app _ (valueEdge ε c).edge = NFin.σ 0 (p.app _ c) := by
  refine (congrArg (fun φ : C ⊗ (FunTensor p q : SSet.{u}) ⟶ NFin.{u} =>
    φ.app _ (pairEdge (Edge.id c) ε).edge) (HomologyTheories.uncurry_funTensor_ι_comp p q)).trans ?_
  exact σ_naturality_apply p 0 c

/-- A symmetric monoidal functor takes coCartesian edges to coCartesian edges over their
images. -/
theorem isCoCartesianEdge_evalFun (x : (FunTensor p q : SSet.{u}) _⦋0⦌) {c c' : C _⦋0⦌}
    (φ : Edge c c') (hφ : IsCoCartesianEdge p φ.edge) :
    IsCoCartesianEdge q ((pairEdge φ (Edge.id x)).map (evalFun p q)).edge ∧
      q.app _ ((pairEdge φ (Edge.id x)).map (evalFun p q)).edge = p.app _ φ.edge := by
  have hx : IsSymMonFunctor p q ((homVertexEquiv C V).symm x.1) :=
    (vertex_mem_fullSubcomplex_iff _).1 x.2.2
  have he : ((pairEdge φ (Edge.id x)).map (evalFun p q)).edge =
      ((homVertexEquiv C V).symm x.1).app _ φ.edge := by
    rw [homVertexEquiv_symm_eq_lift_ev]
    refine (congrArg (fun ψ : C ⊗ (FunTensor p q : SSet.{u}) ⟶ V =>
      ψ.app _ (pairEdge φ (Edge.id x)).edge) (MonoidalClosed.uncurry_eq _)).trans ?_
    exact congrArg (fun z => ((ihom.ev C).app V).app _ ((φ.edge, z) : (C ⊗ _ : SSet.{u}) _⦋1⦌))
      ((σ_naturality_apply (FunTensor p q).ι 0 x).trans (const_app_one x.1 φ.edge).symm)
  exact ⟨he ▸ hx.2 _ hφ, (congrArg (fun ψ : C ⊗ (FunTensor p q : SSet.{u}) ⟶ NFin.{u} =>
    ψ.app _ (pairEdge φ (Edge.id x)).edge) (HomologyTheories.uncurry_funTensor_ι_comp p q)).trans
      rfl⟩

/-- **A morphism of symmetric monoidal functors is invertible when all its values are.** -/
theorem isInvertibleEdge_funTensor_of_forall [InnerFibration q] [Quasicategory V]
    {x y : (FunTensor p q : SSet.{u}) _⦋0⦌} (ε : Edge x y)
    (h : ∀ c : C _⦋0⦌, V.IsInvertibleEdge (valueEdge ε c).edge) : IsInvertibleEdge ε := by
  have hs : ((ihom C).map q).app _ ε.edge.1 =
      ((ihom C).obj NFin.{u}).σ 0 (homVertexEquiv C NFin.{u} p) := by
    obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 ε.edge.2.1
    rw [← hf]
    exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => ((ihom C).obj NFin.{u}).map r.op _)
      (Subsingleton.elim _ _)
  refine isInvertibleEdge_subcomplex ((ihom C).map q) (FunTensor p q) ε hs (fun a ha hv =>
    ⟨(Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨_, ha.symm⟩, fun v => ?_⟩) ?_
  · rcases hv v with e | e
    · exact Eq.mpr (congrArg (· ∈ _) e) ((vertex_mem_fullSubcomplex_iff _).1 x.2.2)
    · exact Eq.mpr (congrArg (· ∈ _) e) ((vertex_mem_fullSubcomplex_iff _).1 y.2.2)
  · refine (isInvertibleEdge_iff_edge _).2
      (isInvertibleEdge_of_components (ε.map (FunTensor p q).ι) fun c => ?_)
    refine cast (congrArg V.IsInvertibleEdge ?_) (h c)
    change (MonoidalClosed.uncurry (FunTensor p q).ι).app _ (C.σ 0 c, ε.edge) = _
    rw [MonoidalClosed.uncurry_eq]
    exact congrArg (fun z => ((ihom.ev C).app V).app _
      ((z, (FunTensor p q).ι.app _ ε.edge) : (C ⊗ _ : SSet.{u}) _⦋1⦌))
      (const_app_one c ((FunTensor p q).ι.app _ ε.edge)).symm

/-- **A morphism of symmetric monoidal functors invertible at the source of a coCartesian edge
is invertible at its target.** -/
theorem isInvertibleEdge_value_target [InnerFibration q] [Quasicategory V]
    {x y : (FunTensor p q : SSet.{u}) _⦋0⦌} (ε : Edge x y) {c c' : C _⦋0⦌} (φ : Edge c c')
    (hφ : IsCoCartesianEdge p φ.edge) (h : V.IsInvertibleEdge (valueEdge ε c).edge) :
    V.IsInvertibleEdge (valueEdge ε c').edge := by
  obtain ⟨ha, hl⟩ := arrowBelow_eq_eqToHom (p := q) (app_valueEdge ε c)
  obtain ⟨hb, hr⟩ := arrowBelow_eq_eqToHom (p := q) (app_valueEdge ε c')
  exact (isCoCartesianEdge_evalFun x φ hφ).1.isInvertibleEdge_of_square
    (isCoCartesianEdge_evalFun y φ hφ).1 ha hb hl hr (homMk_square (evalFun p q) φ ε) h

/-- **A morphism of symmetric monoidal functors invertible at the members of a family is
invertible at the family.** -/
theorem isInvertibleEdge_value_of_segal [IsSymmetricMonoidal q] [Quasicategory V]
    {x y : (FunTensor p q : SSet.{u}) _⦋0⦌} (ε : Edge x y) {m : ℕ} {c : C _⦋0⦌}
    (hc : p.app _ c = NFin.pt m) {a : Fin m → C _⦋0⦌} (φ : ∀ i, Edge c (a i))
    (hφ : ∀ i, IsCoCartesianEdge p (φ i).edge)
    (hρ : ∀ i, p.app _ (φ i).edge = (NFin.rho m i).edge)
    (h : ∀ i, V.IsInvertibleEdge (valueEdge ε (a i)).edge) :
    V.IsInvertibleEdge (valueEdge ε c).edge := by
  obtain ⟨F, hF, hE⟩ := IsSymmetricMonoidal.segal (p := q) m
  let q' : V ⟶ nerve FinPtd.{u} := q
  have : InnerFibration q' := (IsSymmetricMonoidal.isCoCartesianFibration (p := q)).1
  have hmem : (valueEdge ε c).edge ∈ (fibre q (NFin.pt m)).obj _ :=
    (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.σ 0, by
      rw [app_valueEdge, hc]; rfl⟩
  let L := Edge.mk' (X := (fibre q (NFin.pt m) : SSet.{u}))
    (⟨_, hmem⟩ : (fibre q (NFin.pt m) : SSet.{u}) _⦋1⦌)
  have ha : ∀ i, p.app _ (a i) = NFin.pt 1 := fun i => by
    rw [← (φ i).tgt_eq, δ_naturality_apply, hρ i, (NFin.rho m i).tgt_eq]
  have hL : IsInvertibleEdge (L.map (Pi.lift F)) := isInvertibleEdge_pi _ fun i =>
    isInvertibleEdge_of_edge_eq (f := L.map (F i))
      (congrArg (fun ψ => ψ.app _ L.edge) (Pi.lift_π F i).symm)
      (IsAssociatedFunctor.isInvertibleEdge_map (p := q') (hF i) L (e := (pairEdge (φ i) (Edge.id x)).map (evalFun p q))
        (e' := (pairEdge (φ i) (Edge.id y)).map (evalFun p q))
        (isCoCartesianEdge_evalFun x _ (hφ i)).1 (isCoCartesianEdge_evalFun y _ (hφ i)).1
        ((isCoCartesianEdge_evalFun x _ (hφ i)).2.trans (hρ i))
        ((isCoCartesianEdge_evalFun y _ (hφ i)).2.trans (hρ i))
        (l := valueEdge ε c) rfl (r := valueEdge ε (a i))
        ((app_valueEdge ε (a i)).trans (congrArg (NFin.σ 0) (ha i)))
        (homMk_square (evalFun p q) (φ i) ε) (h i))
  exact ((isInvertibleEdge_iff_edge _).1
    ((hE.isInvertibleEdge_of_map L hL).map (fibre q (NFin.pt m)).ι) :)

end FieldTheoryResults.DefectTriple
