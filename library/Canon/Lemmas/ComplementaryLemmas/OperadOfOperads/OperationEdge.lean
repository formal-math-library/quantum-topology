import Canon.Lemmas.InfinityCat.PrLDuality.NerveTrivialFibration
import Canon.Lemmas.FurtherNotions.LittleCubes.OperadicNerve

/-!
# The objects and the operations in an operadic nerve

The objects of the operadic nerve of a simplicial coloured operad `O` are the finite sequences of
colours.  Its morphisms from `X_1, …, X_n` to one colour `Z` over the map of pointed sets that leaves
out no `X_i` are the operations from the `X_i` to `Z`.

## Main definitions and results

* `ComplementaryLemmas.OperationEdge.sequence X`, `ComplementaryLemmas.OperationEdge.bijective_sequence`.
* `ComplementaryLemmas.OperationEdge.edge s`, `ComplementaryLemmas.OperationEdge.existsUnique_edge`.
-/

universe u v

open CategoryTheory Simplicial SimplicialCategory Opposite InfinityCat
open FurtherNotions.SimplicialOperad

noncomputable section

namespace ComplementaryLemmas.OperationEdge

variable {O : SimplicialColoredOperad.{u, v}} {n : ℕ}

/-- A finite sequence of colours as an object of the operadic nerve. -/
def sequence (X : Fin n → O.Color) : operadicNerve O _⦋0⦌ :=
  (CoherentNerve.ofNerve (Operators O)).app (op ⦋0⦌) (nerveEquiv.symm ⟨n, X⟩)

variable (O) in
/-- The objects of the operadic nerve are the finite sequences of colours. -/
theorem bijective_sequence :
    Function.Bijective fun X : Σ n, Fin n → O.Color => sequence X.2 := by
  refine ⟨fun X Y h => ?_, fun x => ?_⟩
  · have := nerveEquiv.symm.injective (CoherentNerve.ofNerve_app_injective _ _ h)
    cases X
    cases Y
    cases this
    rfl
  · exact ⟨⟨_, (x.obj ⟨⟨0⟩⟩).color⟩, (CoherentNerve.eq_ofNerve_zero x).symm⟩

/-- A sequence with `n` members lies over the pointed set `⟨n⟩`. -/
theorem proj_sequence (X : Fin n → O.Color) :
    (operadicNerveProj O).app _ (sequence X) = NFin.pt n :=
  ComposableArrows.ext₀ rfl

/-- The map `⟨n⟩ → ⟨1⟩` that sends only the base point to the base point. -/
abbrev collapse (n : ℕ) : FinPointed.of n ⟶ FinPointed.of 1 :=
  FinPointed.ofPartial fun _ => some (0 : Fin 1)

/-- Every member of a sequence lies in the fibre of `collapse`. -/
def fibreCollapse (n : ℕ) (j : Fin 1) : ColoredOperad.Tensor.fiber (collapse n) j ≃ Fin n where
  toFun i := i.1
  invFun i := ⟨i, congrArg some (Subsingleton.elim (0 : Fin 1) j)⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {X : Fin n → O.Color} {Z : O.Color}

/-- An operation as an operator to a sequence with one member. -/
def operator (s : (O.Mul (Fin n) X Z) _⦋0⦌) : (⟨n, X⟩ : Operators O) ⟶ ⟨1, fun _ => Z⟩ :=
  ColoredOperad.Tensor.Hom.mk (collapse n) fun j =>
    (O.level (op ⦋0⦌)).relabel (X := X) (fibreCollapse n j) s

/-- Every operator over `collapse n` comes from exactly one operation. -/
theorem existsUnique_operator (f : (⟨n, X⟩ : Operators O) ⟶ ⟨1, fun _ => Z⟩)
    (hf : f.base = collapse n) : ∃! s, operator s = f := by
  obtain ⟨b, m⟩ := f
  obtain rfl : b = collapse n := hf
  refine ⟨(O.level (op ⦋0⦌)).relabel (fibreCollapse n 0).symm (m 0),
    ColoredOperad.Tensor.Hom.ext' rfl fun j => ?_, fun s hs => ?_⟩
  · obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact heq_of_eq (((O.level (op ⦋0⦌)).relabel_trans _ _ _).trans
      ((O.level (op ⦋0⦌)).relabel_refl (m 0)))
  · have h := congrFun (eq_of_heq (ColoredOperad.Tensor.Hom.mk.inj hs).2) (0 : Fin 1)
    rw [← h]
    exact (((O.level (op ⦋0⦌)).relabel_trans (X := X) (fibreCollapse n 0).symm
      (fibreCollapse n 0) s).trans ((O.level (op ⦋0⦌)).relabel_refl s)).symm

/-- An operation from `X_1, …, X_n` to `Z` as a morphism of the operadic nerve. -/
def edge (s : (O.Mul (Fin n) X Z) _⦋0⦌) : operadicNerve O _⦋1⦌ :=
  (CoherentNerve.ofNerve (Operators O)).app (op ⦋1⦌) (ComposableArrows.mk₁ (operator s))

/-- The ends of the morphism of an operation. -/
theorem δ_edge (s : (O.Mul (Fin n) X Z) _⦋0⦌) :
    (operadicNerve O).δ 1 (edge s) = sequence X ∧
      (operadicNerve O).δ 0 (edge s) = sequence fun _ : Fin 1 => Z :=
  ⟨(SSet.δ_naturality_apply (CoherentNerve.ofNerve (Operators O)) 1 _).symm.trans
      (congrArg _ (ComposableArrows.ext₀ rfl)),
    (SSet.δ_naturality_apply (CoherentNerve.ofNerve (Operators O)) 0 _).symm.trans
      (congrArg _ (ComposableArrows.ext₀ rfl))⟩

/-- The morphism of an operation leaves out no member of its source. -/
theorem proj_edge (s : (O.Mul (Fin n) X Z) _⦋0⦌) :
    (operadicNerveProj O).app _ (edge s) =
      ComposableArrows.mk₁ (X₀ := FinPtd.of n) (X₁ := FinPtd.of 1) fun _ => some (0 : Fin 1) := by
  refine (CoherentNerve.toNerveApp_ofOrderFunctor isConstantOnEdges_indexFunctor 1
    (ComposableArrows.mk₁ (operator s))).trans ?_
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Every morphism from `X_1, …, X_n` to `Z` that leaves out no `X_i` comes from exactly one
operation. -/
theorem existsUnique_edge {e : operadicNerve O _⦋1⦌} (h₁ : (operadicNerve O).δ 1 e = sequence X)
    (h₀ : (operadicNerve O).δ 0 e = sequence fun _ : Fin 1 => Z)
    (he : (operadicNerveProj O).app _ e = ComposableArrows.mk₁ (X₀ := FinPtd.of n)
      (X₁ := FinPtd.of 1) fun _ => some (0 : Fin 1)) :
    ∃! s : (O.Mul (Fin n) X Z) _⦋0⦌, edge s = e := by
  obtain ⟨A, B, f, rfl⟩ : ∃ (A B : Operators O) (f : A ⟶ B),
      (CoherentNerve.ofNerve (Operators O)).app (op ⦋1⦌) (ComposableArrows.mk₁ f) = e :=
    ⟨_, _, _, (CoherentNerve.eq_ofOrderFunctor_mk₁ e).symm⟩
  have hA : A = ⟨n, X⟩ := congrArg (fun F : ComposableArrows (Operators O) 0 => F.obj 0)
    (CoherentNerve.ofNerve_app_injective _ _ ((SSet.δ_naturality_apply
      (CoherentNerve.ofNerve (Operators O)) 1 (ComposableArrows.mk₁ f)).trans h₁))
  have hB : B = ⟨1, fun _ => Z⟩ := congrArg (fun F : ComposableArrows (Operators O) 0 => F.obj 0)
    (CoherentNerve.ofNerve_app_injective _ _ ((SSet.δ_naturality_apply
      (CoherentNerve.ofNerve (Operators O)) 0 (ComposableArrows.mk₁ f)).trans h₀))
  subst hA hB
  have hf : f.base = collapse n := by
    have h := (CoherentNerve.toNerveApp_ofOrderFunctor isConstantOnEdges_indexFunctor 1
      (ComposableArrows.mk₁ f)).symm.trans he
    have h' : (indexFunctor O).map f = fun _ => some (0 : Fin 1) :=
      (Functor.congr_hom h (homOfLE (Fin.zero_le (1 : Fin 2)))).trans
        ((Category.id_comp _).trans (Category.comp_id _))
    refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x => ?_))
    rcases x with _ | i
    · exact f.base.hom.map_point
    · exact congrFun h' i
  obtain ⟨s, hs, hu⟩ := existsUnique_operator f hf
  refine ⟨s, congrArg (fun g => (CoherentNerve.ofNerve (Operators O)).app (op ⦋1⦌)
    (ComposableArrows.mk₁ g)) hs, fun s' hs' => hu s' ?_⟩
  exact (Functor.congr_hom (CoherentNerve.ofNerve_app_injective _ _ hs')
    (homOfLE (Fin.zero_le (1 : Fin 2)))).trans ((Category.id_comp _).trans (Category.comp_id _))

end ComplementaryLemmas.OperationEdge
