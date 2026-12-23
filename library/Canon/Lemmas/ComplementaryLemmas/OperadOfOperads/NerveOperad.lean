import Canon.Lemmas.ComplementaryLemmas.OperadOfOperads.InertOperators
import Canon.Lemmas.ComplementaryLemmas.OperadOfOperads.MappingKan
import Canon.Lemmas.ComplementaryLemmas.OperadOfOperads.RelativeProduct
import Canon.Lemmas.FoundationalLemmas.CoherentProduct.RelativeProduct

/-!
# The operadic nerve of a fibrant simplicial coloured operad is an ∞-operad

Inert maps of pointed sets lift to maps of operators with units as operations, which are strictly
coCartesian, and a sequence of colours is the product of its members relative to the pointed sets.
Any other coCartesian edges over the projections `ρ^i` differ from these lifts by equivalences, so
they exhibit the sequence as a product as well.

## Main results

* `ComplementaryLemmas.NerveOperad.isCoCartesianEdge_inertMap`: the coCartesian edges over inert maps.
* `ComplementaryLemmas.NerveOperad.isInfinityOperad_operadicNerveProj`: the operadic nerve is an ∞-operad.

See more: Lurie, *Higher algebra*, Proposition 2.1.1.27.
-/

universe u v w

open CategoryTheory Simplicial SimplicialCategory Opposite ColoredOperad ColoredOperad.Tensor
open InfinityCat FurtherNotions.SimplicialOperad ComplementaryLemmas.InertOperators

noncomputable section

namespace ComplementaryLemmas.NerveOperad

variable {O : SimplicialColoredOperad.{u, v}}

/-- The vertex of the operadic nerve given by a sequence of colours. -/
def vertex (X : Operators O) : (operadicNerve O) _⦋0⦌ :=
  (CoherentNerve.ofNerve (Operators O)).app (op ⦋0⦌) (ComposableArrows.mk₀ X)

/-- The edge of the operadic nerve given by a map of operators. -/
def edge {X Y : Operators O} (f : X ⟶ Y) : (operadicNerve O) _⦋1⦌ :=
  (CoherentNerve.ofNerve (Operators O)).app (op ⦋1⦌) (ComposableArrows.mk₁ f)

/-- The source of the edge of a map of operators. -/
theorem δ_one_edge {X Y : Operators O} (f : X ⟶ Y) : (operadicNerve O).δ 1 (edge f) = vertex X :=
  (SSet.δ_naturality_apply _ _ _).symm.trans (congrArg _ (ComposableArrows.ext₀ rfl))

/-- The target of the edge of a map of operators. -/
theorem δ_zero_edge {X Y : Operators O} (f : X ⟶ Y) : (operadicNerve O).δ 0 (edge f) = vertex Y :=
  (SSet.δ_naturality_apply _ _ _).symm.trans (congrArg _ (ComposableArrows.ext₀ rfl))

/-- Every vertex of the operadic nerve is given by a sequence of colours. -/
theorem exists_vertex_eq (v : (operadicNerve O) _⦋0⦌) : ∃ X, vertex X = v :=
  ⟨_, (δ_one_edge _).symm.trans ((congrArg ((operadicNerve O).δ 1)
    (CoherentNerve.eq_ofOrderFunctor_mk₁ ((operadicNerve O).σ 0 v))).symm.trans
      (SSet.δ_comp_σ_succ_apply (0 : Fin 1) v))⟩

/-- The pointed set of a sequence of colours. -/
theorem proj_vertex (X : Operators O) :
    (operadicNerveProj O).app (op ⦋0⦌) (vertex X) = NFin.pt X.len :=
  ComposableArrows.ext₀ rfl

/-- The map of pointed sets of the edge of a map of operators. -/
theorem proj_edge {X Y : Operators O} (f : X ⟶ Y) :
    (operadicNerveProj O).app (op ⦋1⦌) (edge f) =
      ComposableArrows.mk₁ (C := FinPtd) ((indexFunctor O).map f) :=
  (CoherentNerve.toNerveApp_ofOrderFunctor isConstantOnEdges_indexFunctor 1 _).trans
    (ComposableArrows.ext₁ rfl rfl
      (((Category.id_comp _).trans (Category.comp_id _)).symm))

/-- The inert map of operators over an inert map of pointed sets gives a coCartesian edge. -/
theorem isCoCartesianEdge_inertMap (hO : O.IsFibrant) {m n : ℕ} {α : Fin m → Option (Fin n)}
    {pre : Fin n → Fin m} (h : ∀ i j, α i = some j ↔ i = pre j) (c : Fin m → O.Color) :
    IsCoCartesianEdge (operadicNerveProj O) (edge (inertMap h c)) :=
  have := fun Z : Operators O ↦ MappingKan.kanComplex_mapSpace hO ⟨m, c⟩ Z
  CoherentNerve.isCoCartesianEdge_ofNerve_app_mk₁ (indexFunctor O)
    isConstantOnEdges_indexFunctor (operadicNerveProj O) (fun _ _ ↦ rfl) (inertMap h c)
    (isStrictlyCoCartesian_inertMap h c)

/-- The points that the projection `ρ^i` sends to the point `1`. -/
theorem rho_eq_some_iff {n : ℕ} (i l : Fin n) (j : Fin 1) :
    FinPtd.rho.{w} n i l = some j ↔ l = (fun _ : Fin 1 ↦ i) j := by
  obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
  exact Option.ite_none_right_eq_some.trans (and_iff_left rfl)

/-- A sequence of colours is the product of its members relative to the pointed sets. -/
theorem isRelativeProduct_inertMap (hO : O.IsFibrant) {n : ℕ} (c : Fin n → O.Color) :
    IsRelativeProduct (operadicNerveProj O) (vertex (⟨n, c⟩ : Operators O))
      fun i ↦ edge (inertMap (rho_eq_some_iff.{max u v} i) c) :=
  have := MappingKan.kanComplex_mapSpace hO
  FoundationalLemmas.CoherentNerve.isRelativeProduct_ofNerve (indexFunctor O)
    isConstantOnEdges_indexFunctor (operadicNerveProj O) (fun _ _ ↦ rfl)
    (X := (⟨n, c⟩ : Operators O)) (Y := fun i ↦ ⟨1, c ∘ fun _ ↦ i⟩) _ _ (fun _ ↦ ⟨(sHom _ _).σ 0 (homEquiv' _ _ _),
      SSet.δ_comp_σ_succ_apply (0 : Fin 1) _, SSet.δ_comp_σ_self_apply (0 : Fin 1) _⟩)
    (existsUnique_comp_inertMap (fun _ ↦ rho_eq_some_iff.{max u v} _) c)

/-- **The operadic nerve of a fibrant simplicial coloured operad is an ∞-operad.** -/
theorem isInfinityOperad_operadicNerveProj (hO : O.IsFibrant) :
    IsInfinityOperad (operadicNerveProj O) := by
  have := MappingKan.kanComplex_mapSpace hO
  have hq : SSet.Quasicategory (operadicNerve O) := CoherentNerve.quasicategory_simplicialNerve
  have hp : SSet.InnerFibration (operadicNerveProj O) :=
    innerFibration_of_quasicategory_nerve (D := FinPtd.{max u v}) _
  have hN : SSet.Quasicategory NFin.{max u v} := inferInstanceAs (SSet.Quasicategory (nerve _))
  refine ⟨hq, fun x g hi hg ↦ ?_, fun n x e hx he ↦ ?_, fun n c hc ↦ ?_⟩
  · obtain ⟨⟨m, c⟩, rfl⟩ := exists_vertex_eq x
    obtain ⟨a, b, α, rfl⟩ := ComposableArrows.mk₁_surjective g
    obtain rfl : a = FinPtd.of m :=
      congrArg (fun s : ComposableArrows FinPtd.{max u v} 0 ↦ s.obj 0) hg
    obtain ⟨l⟩ := b
    choose pre hpre hpre' using hi
    have h : ∀ i j, α i = some j ↔ i = pre j := fun i j ↦ ⟨hpre' j i, fun h ↦ h ▸ hpre j⟩
    exact ⟨edge (inertMap h c), δ_one_edge _, proj_edge _, isCoCartesianEdge_inertMap hO h c⟩
  · obtain ⟨⟨m, c⟩, rfl⟩ := exists_vertex_eq x
    obtain rfl : m = n := congrArg
      (fun s : ComposableArrows FinPtd.{max u v} 0 ↦ (s.obj 0).card) ((proj_vertex _).symm.trans hx)
    have hr (i : Fin m) : (operadicNerveProj O).app _ (e i) = (operadicNerveProj O).app _
        (edge (inertMap (rho_eq_some_iff.{max u v} i) c)) :=
      (he i).2.1.trans (proj_edge (inertMap (rho_eq_some_iff.{max u v} i) c)).symm
    choose t h₂ h₁ hp' using fun i ↦ (he i).2.2.exists_two_simplex
      (edge (inertMap (rho_eq_some_iff.{max u v} i) c)) ((δ_one_edge _).trans (he i).1.symm)
      (NFin.σ 1 ((operadicNerveProj O).app _ (e i))) (SSet.δ_comp_σ_succ_apply (1 : Fin 2) _)
      ((SSet.δ_comp_σ_self_apply (1 : Fin 2) _).trans (hr i))
    refine RelativeProduct.isRelativeProduct_of_triangle (isRelativeProduct_inertMap hO c) t h₂ h₁
      (fun i ↦ ?_) hp'
    have := IsCoCartesianEdge.second_of_triangle hp (t i) ((h₂ i).symm ▸ (he i).2.2)
      ((h₁ i).symm ▸ isCoCartesianEdge_inertMap hO _ c)
    refine this.invStruct_of_degenerate (s := NFin.δ 0 ((operadicNerveProj O).app _ (e i))) ?_
    rw [SSet.δ_naturality_apply, hp' i]
    exact SSet.δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) (Fin.zero_le _) _
  · have hX (i : Fin n) : ∃ d : O.Color, vertex (⟨1, fun _ ↦ d⟩ : Operators O) = c i := by
      obtain ⟨⟨m, d⟩, h⟩ := exists_vertex_eq (c i)
      obtain rfl : m = 1 := congrArg (fun s : ComposableArrows FinPtd.{max u v} 0 ↦ (s.obj 0).card)
        ((proj_vertex _).symm.trans ((congrArg _ h).trans (hc i)))
      exact ⟨d 0, (congrArg (fun d ↦ vertex (⟨1, d⟩ : Operators O))
        (funext fun j ↦ congrArg d (Subsingleton.elim (α := Fin 1) _ _))).trans h⟩
    choose d hd using hX
    exact ⟨vertex (⟨n, d⟩ : Operators O),
      fun i ↦ edge (inertMap (rho_eq_some_iff.{max u v} i) d), proj_vertex _,
      fun i ↦ ⟨δ_one_edge _, (δ_zero_edge _).trans (hd i), proj_edge _,
        isCoCartesianEdge_inertMap hO _ d⟩⟩

end ComplementaryLemmas.NerveOperad
