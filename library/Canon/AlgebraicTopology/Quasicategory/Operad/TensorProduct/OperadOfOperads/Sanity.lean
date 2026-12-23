import Canon.AlgebraicTopology.Quasicategory.Operad.TensorProduct.OperadOfOperads
import Canon.AlgebraicTopology.Quasicategory.Operad.TensorProduct.Sanity
import Canon.Lemmas.ComplementaryLemmas.OperadOfOperads.NerveOperad
import Canon.Lemmas.ComplementaryLemmas.OperadOfOperads.OperationEdge
import Canon.Lemmas.ComplementaryLemmas.OperadOfOperads.UnaryEquivalence
import Canon.Published2.OperadicNerve.Underlying

/-!
# Tests for the ∞-operad of ∞-operads

* It is an ∞-operad.
* The objects are the finite sequences of ∞-operads.
* The morphisms from `X_1, …, X_n` to one ∞-operad `Z` that leave out no `X_i` are the multilinear
  maps.
* Example: the smash product of pointed finite sets is such a morphism from two copies of the
  commutative ∞-operad to a third one.  There is none from them to the ∞-operad without colours.
* The fibre over `⟨1⟩` consists of the operations with one input.  The ∞-category of ∞-operads
  embeds into it, with the same objects, and the embedding is an equivalence.
-/

noncomputable section

namespace TensorProductSanity

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open InfinityCat (NFin FinPtd)

/-! ### The ∞-operad without colours -/

/-- Two maps of `Fin∗` out of an object with no non-base point agree. -/
theorem hom_eq_of_eq_zero {A B : FinPointed} (hA : A = FinPointed.of 0) (f g : A ⟶ B) :
    f = g := by
  subst hA
  exact hom_ext' fun k => k.elim0

/-- Two simplices of `N(Fin∗)` all of whose vertices are `⟨0⟩` agree. -/
theorem composableArrows_eq_of_obj_eq_zero {n : ℕ} (F G : ComposableArrows FinPointed n)
    (hF : ∀ i, F.obj i = FinPointed.of 0) (hG : ∀ i, G.obj i = FinPointed.of 0) : F = G :=
  CategoryTheory.Functor.ext (fun i => (hF i).trans (hG i).symm) fun i _ _ =>
    hom_eq_of_eq_zero (hF i) _ _

/-- A map `Δ[m] → N(Fin∗)` all of whose vertices go to `⟨0⟩` is constant at `⟨0⟩`. -/
theorem eq_const_zero {m : ℕ} (τ : Δ[m] ⟶ finPointedNerve.{u})
    (h : ∀ v : (Δ[m] : SSet.{u}) _⦋0⦌, (τ.app _ v).down.obj 0 = FinPointed.of 0) :
    τ = SSet.const (finStarVertex 0) := by
  ext n s
  refine ULift.ext _ _ (composableArrows_eq_of_obj_eq_zero _ _ (fun i => ?_) fun _ => rfl)
  have := h ((Δ[m] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ n.unop i).op s)
  rwa [NatTrans.naturality_apply] at this

/-- A map `Δ[m] → N(Fin∗)` constant at `⟨0⟩` on a simplicial subset containing every
vertex is constant at `⟨0⟩`. -/
theorem eq_const_zero_of_subcomplex {m : ℕ} (A : (Δ[m] : SSet.{u}).Subcomplex)
    (hA : ∀ v : (Δ[m] : SSet.{u}) _⦋0⦌, v ∈ A.obj (op ⦋0⦌)) {X : SSet.{u}} (σ : (A : SSet.{u}) ⟶ X)
    (τ : Δ[m] ⟶ finPointedNerve.{u}) (w : A.ι ≫ τ = σ ≫ SSet.const (finStarVertex 0)) :
    τ = SSet.const (finStarVertex 0) :=
  eq_const_zero τ fun v => congrArg (fun φ : (A : SSet.{u}) ⟶ finPointedNerve.{u} =>
    (φ.app _ ⟨v, hA v⟩).down.obj 0) w

/-- A square from a simplicial subset of `Δ[m]` containing every vertex to the
colourless preoperad has a lift. -/
theorem hasLift_colourless {m : ℕ} (A : (Δ[m] : SSet.{u}).Subcomplex)
    (hA : ∀ v : (Δ[m] : SSet.{u}) _⦋0⦌, v ∈ A.obj (op ⦋0⦌)) {σ : (A : SSet.{u}) ⟶ Δ[0]}
    {τ : Δ[m] ⟶ finPointedNerve.{u}}
    (sq : CommSq σ A.ι (SSet.const (finStarVertex 0)) τ) : sq.HasLift := by
  refine ⟨⟨⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _, ?_⟩⟩⟩
  rw [comp_const, eq_const_zero_of_subcomplex A hA σ τ sq.w.symm]

/-- Every edge of the colourless preoperad is coCartesian. -/
theorem isCocartesianEdge_colourless (e : (Δ[0] : SSet.{u}) _⦋1⦌) :
    IsCocartesianEdge (SSet.const (finStarVertex.{u} 0) : Δ[0] ⟶ finPointedNerve) e :=
  fun _ _ _ _ sq => hasLift_colourless _ (fun v => by simp) sq

/-- The colourless ∞-operad `Δ[0] → N(Fin∗)` at `⟨0⟩` (no colours). -/
def colourlessOperad : InfinityOperad.{u} where
  toSSet := Δ[0]
  proj := SSet.const (finStarVertex 0)
  isInfinityOperad := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro _ _ _ ⟨⟩
      exact ⟨fun sq => hasLift_colourless _ (fun v => by simp) sq⟩
    · intro x g hg hx
      have h0 : g.down.obj 0 = FinPointed.of 0 := congrArg (fun w => w.down.obj 0) hx
      have h1 : g.down.obj 1 = FinPointed.of 0 := by
        by_contra hne
        obtain ⟨i, hi, -⟩ := hg ⟨0, Nat.pos_of_ne_zero hne⟩
        rcases i with _ | k
        · exact Option.some_ne_none _ (hi.symm.trans (ap_none g.down.hom))
        · exact Nat.not_lt_zero _
            (Nat.lt_of_lt_of_eq k.2 (congrArg (fun a : FinPointed => (a : ℕ)) h0))
      refine ⟨stdSimplex.const 0 0 _,
        stdSimplex.obj₀Equiv.injective ((Fin.eq_zero _).trans (Fin.eq_zero _).symm), ULift.ext _ _
        (composableArrows_eq_of_obj_eq_zero _ _ (fun _ => rfl) fun i => ?_),
        isCocartesianEdge_colourless _⟩
      fin_cases i
      exacts [h0, h1]
    · intro n x e hx _
      obtain rfl : n = 0 := (congrArg (fun w => (w.down.obj 0 : ℕ)) hx).symm
      intro k ω₀ σ τ₀ τ _ _ _ hτ₀ _ _
      refine ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _, ?_,
        fun i => i.elim0⟩
      rw [comp_const, eq_const_zero_of_subcomplex _ (fun v => by
        rw [boundary_obj_eq_univ 0 (k + 1)]; trivial) ω₀ τ₀ hτ₀]
    · rintro (_ | n) c hc
      · exact ⟨stdSimplex.obj₀Equiv.symm 0, Fin.elim0, ULift.ext _ _
          (ComposableArrows.ext₀ rfl), fun i => i.elim0⟩
      · exact ((by decide : (0 : ℕ) ≠ 1) (congrArg (fun w => (w.down.obj 0 : ℕ)) (hc 0))).elim

/-! ### Objects and morphisms -/

section

open FurtherNotions.SimplicialOperad SSet.InfinityOperad ComplementaryLemmas

attribute [local instance 2000] Classical.decEq

/-- `Op(∞)^⊗` is an ∞-operad. -/
theorem isInfinityOperad_proj : InfinityCat.IsInfinityOperad OperadOfOperads.proj.{u} :=
  NerveOperad.isInfinityOperad_operadicNerveProj Fibrant.isFibrant_simplicialColoredOperad

/-- A finite sequence of ∞-operads as an object of `Op(∞)^⊗`. -/
abbrev sequence {n : ℕ} (X : Fin n → InfinityOperad.{u}) : OperadOfOperads.{u} _⦋0⦌ :=
  OperationEdge.sequence (O := simplicialColoredOperad.{u}) X

/-- The objects of `Op(∞)^⊗` are the finite sequences of ∞-operads. -/
theorem bijective_sequence :
    Function.Bijective fun X : Σ n, Fin n → InfinityOperad.{u} => sequence X.2 :=
  OperationEdge.bijective_sequence simplicialColoredOperad.{u}

variable {n : ℕ} {X : Fin n → InfinityOperad.{u}} {Z : InfinityOperad.{u}}

variable (X) in
/-- A sequence with `n` members lies over the pointed set `⟨n⟩`. -/
theorem proj_sequence : OperadOfOperads.proj.app _ (sequence X) = NFin.pt n :=
  OperationEdge.proj_sequence (O := simplicialColoredOperad.{u}) X

/-- A multilinear map as a morphism of `Op(∞)^⊗`. -/
abbrev operationEdge (s : (multimorphismSpace X Z : SSet.{u}) _⦋0⦌) : OperadOfOperads.{u} _⦋1⦌ :=
  OperationEdge.edge (O := simplicialColoredOperad.{u}) (X := X) s

/-- A multilinear map from the `X_i` to `Z` gives a morphism from their sequence to `Z`. -/
theorem δ_operationEdge (s : (multimorphismSpace X Z : SSet.{u}) _⦋0⦌) :
    OperadOfOperads.{u}.δ 1 (operationEdge s) = sequence X ∧
      OperadOfOperads.{u}.δ 0 (operationEdge s) = sequence fun _ : Fin 1 => Z :=
  OperationEdge.δ_edge (O := simplicialColoredOperad.{u}) s

/-- Every morphism from `X_1, …, X_n` to one ∞-operad `Z` that leaves out no `X_i` comes from
exactly one multilinear map. -/
theorem existsUnique_operationEdge {e : OperadOfOperads.{u} _⦋1⦌}
    (h₁ : OperadOfOperads.{u}.δ 1 e = sequence X)
    (h₀ : OperadOfOperads.{u}.δ 0 e = sequence fun _ : Fin 1 => Z)
    (he : OperadOfOperads.proj.app _ e = ComposableArrows.mk₁ (X₀ := FinPtd.of n)
      (X₁ := FinPtd.of 1) fun _ => some (0 : Fin 1)) :
    ∃! s : (multimorphismSpace X Z : SSet.{u}) _⦋0⦌, operationEdge s = e :=
  OperationEdge.existsUnique_edge (O := simplicialColoredOperad.{u}) h₁ h₀ he

/-! ### Examples -/

/-- The smash product of pointed finite sets, as an operation with two inputs. -/
def commProduct : (multimorphismSpace (fun _ : Fin 2 => commOperad.{u}) commOperad.{u} :
    SSet.{u}) _⦋0⦌ :=
  (Aux.MulSimplex.relabel finTwoEquiv (commMulSimplex.{u} ⦋0⦌)).toSimplex

/-- Example.  The commutative ∞-operad has a product: a morphism from two copies of it to a third
one. -/
theorem exists_edge_of_two_inputs : ∃ e : OperadOfOperads.{u} _⦋1⦌,
    OperadOfOperads.proj.app _ e = ComposableArrows.mk₁ (X₀ := FinPtd.of 2) (X₁ := FinPtd.of 1)
      fun _ => some (0 : Fin 1) :=
  ⟨operationEdge commProduct.{u}, OperationEdge.proj_edge (O := simplicialColoredOperad.{u}) _⟩

/-- The underlying ∞-category of the ∞-operad without colours has no objects. -/
theorem isEmpty_category_colourlessOperad :
    IsEmpty ((UnderlyingCategory.category colourlessOperad.{u}).carrier _⦋0⦌) := by
  refine ⟨fun v => ?_⟩
  have h := congrArg (fun w : finPointedNerve.{u} _⦋0⦌ => (w.down.obj 0 : ℕ))
    (FoundationalLemmas.LocalizationFibre.app_underlyingι colourlessOperad.{u}.proj v)
  exact Nat.zero_ne_one h

/-- There is no morphism from two copies of the commutative ∞-operad to the ∞-operad without colours
that leaves out neither of them. -/
theorem not_exists_edge_colourlessOperad : ¬ ∃ e : OperadOfOperads.{u} _⦋1⦌,
    OperadOfOperads.{u}.δ 1 e = sequence (fun _ : Fin 2 => commOperad.{u}) ∧
      OperadOfOperads.{u}.δ 0 e = sequence (fun _ : Fin 1 => colourlessOperad.{u}) ∧
      OperadOfOperads.proj.app _ e = ComposableArrows.mk₁ (X₀ := FinPtd.of 2) (X₁ := FinPtd.of 1)
        fun _ => some (0 : Fin 1) := by
  rintro ⟨e, h₁, h₀, he⟩
  obtain ⟨s, -, -⟩ := existsUnique_operationEdge h₁ h₀ he
  obtain ⟨v, -⟩ := FoundationalLemmas.LocalizationFibre.exists_underlyingι_app_eq
    (p := commOperad.{u}.proj) (finStarVertex.{u} 1) rfl
  exact isEmpty_category_colourlessOperad.false ((UnderlyingCategory.functorsOf
    (Aux.MulSimplex.ofSimplex s)).app _
      (show (UnderlyingCategory.categories (fun _ : Fin 2 => commOperad.{u}) ⊗ Δ[0] : SSet.{u}) _⦋0⦌
        from (fun _ => v, stdSimplex.obj₀Equiv.symm 0)))

/-! ### The fibre over `⟨1⟩` -/

/-- The fibre of `Op(∞)^⊗` over `⟨1⟩` is the homotopy coherent nerve of the simplicial category of
∞-operads and operations with one input. -/
def fibreIso : SimplicialNerve (Underlying simplicialColoredOperad.{u}) ≅
    (InfinityCat.underlying OperadOfOperads.proj.{u} : SSet.{u + 1}) :=
  Published2.OperadicNerve.underlyingIso simplicialColoredOperad.{u}

/-- The map of the ∞-category of ∞-operads to the fibre of `Op(∞)^⊗` over `⟨1⟩`. -/
def ofInfinityCategory : infinityCategory.{u} ⟶
    (InfinityCat.underlying OperadOfOperads.proj.{u} : SSet.{u + 1}) :=
  CoherentNerve.mapOfEnriched UnaryOperations.functor.{u} ≫ fibreIso.hom

/-- The ∞-category of ∞-operads embeds into the fibre. -/
theorem ofInfinityCategory_app_injective (d : SimplexCategoryᵒᵖ) :
    Function.Injective (ofInfinityCategory.{u}.app d) :=
  ((isIso_iff_bijective (fibreIso.hom.app d)).1 inferInstance).1.comp
    (CoherentNerve.comp_injective (fun _ _ h => h) fun X Y d =>
      UnaryOperations.onMaps_app_injective (X := X) (Y := Y) d)

/-- The embedding is bijective on objects. -/
theorem ofInfinityCategory_app_zero_surjective :
    Function.Surjective (ofInfinityCategory.{u}.app (op ⦋0⦌)) := by
  refine ((isIso_iff_bijective (fibreIso.hom.app (op ⦋0⦌))).1 inferInstance).2.comp fun x => ?_
  let y : infinityCategory.{u} _⦋0⦌ := (CoherentNerve.ofNerve SimplicialCat.{u}).app _
    (nerveEquiv.symm (ForgetEnrichment.of SSet.{u} (x.obj ⟨⟨0⟩⟩ : InfinityOperad.{u})))
  exact ⟨y, (CoherentNerve.eq_ofNerve_zero
    ((CoherentNerve.mapOfEnriched UnaryOperations.functor.{u}).app _ y)).trans
      (CoherentNerve.eq_ofNerve_zero x).symm⟩

/-- The embedding is an equivalence of ∞-categories. -/
theorem isEquivalence_ofInfinityCategory : InfinityCat.IsEquivalence ofInfinityCategory.{u} :=
  have := UnaryEquivalence.isEquivalence_functor.{u}.2.1
  UnaryEquivalence.isEquivalence_functor.comp (InfinityCat.isEquivalence_of_isIso fibreIso.hom)

end

end TensorProductSanity

end
