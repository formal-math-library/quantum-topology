import Canon.FoamCategories.Webster.Proofs.CrossingClasses.Positive

/-!
# Spanning in one weight

The vector of a triple has the weight of the colours less the roots of its black strands, which
determines the black strands. So vectors of that weight are combinations of the vectors of these
triples as soon as the vectors of all triples span.

## Main results

* `FloerLinks.Webster.eq_of_tripleWeight_eq`
* `FloerLinks.Webster.exists_sum_projectiveVector_of_mem`
-/

universe u

open CategoryTheory

open scoped LaurentPolynomial TensorProduct

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup RibbonDiagramB

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {w : List I}
  {hC : C.IsFiniteType} {hN : C.IsNormalized}

omit [Fintype I] [DecidableEq I] in
/-- The weight of the colours of a line of strands. -/
theorem lettersWeight_colours (L : ℕ → I → ℤ) : ∀ (m : ℕ) (u : List (Option I)),
    lettersWeight C L (Canon.Stendhal.colours m u) =
      ∑ j ∈ Finset.range (Canon.Stendhal.redCount u), L (m + j) +
        (((u.filterMap id : List I) : Multiset I).map fun i a => -C.cartan a i).sum
  | m, [] => by simp [Canon.Stendhal.colours, Canon.Stendhal.redCount]
  | m, none :: u => by
    rw [Canon.Stendhal.colours, lettersWeight_cons, lettersWeight_colours L (m + 1) u,
      Canon.Stendhal.redCount, Finset.sum_range_succ', List.filterMap_cons_none (f := id) (a := none) rfl]
    simp only [Nat.add_assoc, Nat.add_comm 1, Nat.add_zero, letterWeight]
    abel
  | m, some i :: u => by
    rw [Canon.Stendhal.colours, lettersWeight_cons, lettersWeight_colours L m u,
      Canon.Stendhal.redCount, List.filterMap_cons_some (f := id) (a := some i) rfl, ← Multiset.cons_coe,
      Multiset.map_cons, Multiset.sum_cons]
    simp only [letterWeight]
    abel

variable (C w) in
/-- The weight of the triples of a row with given black strands. -/
abbrev tripleWeight {n : ℕ} (r : Fin n → (I → ℕ) × Bool) (ν : Multiset I) : I → ℤ :=
  ∑ a, endWeight (r a) (C := C) (w := w) + (ν.map fun i a => -C.cartan a i).sum

include hC in
/-- The weight determines the black strands. -/
theorem eq_of_tripleWeight_eq {n : ℕ} (r : Fin n → (I → ℕ) × Bool) {ν ν' : Multiset I}
    (h : tripleWeight C w r ν = tripleWeight C w r ν') : ν = ν' := by
  have key : ∀ μ : Multiset I, (μ.map fun i a => -C.cartan a i).sum =
      -C.toWeight fun i => (μ.count i : ℤ) := fun μ => by
    induction μ using Multiset.induction_on with
    | empty =>
      rw [Multiset.map_zero, Multiset.sum_zero,
        show (fun i => (((0 : Multiset I).count i : ℕ) : ℤ)) = 0 from funext fun i => by simp,
        CartanDatum.toWeight_zero, neg_zero]
    | cons i μ ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, ih,
        show (fun j => (((i ::ₘ μ).count j : ℕ) : ℤ)) =
          Pi.single i 1 + fun j => ((μ.count j : ℕ) : ℤ) from funext fun j => by
            rw [Pi.add_apply, Pi.single_apply, Multiset.count_cons]
            push_cast
            ring,
        CartanDatum.toWeight_add, CartanDatum.toWeight_single, neg_add]
      rfl
  have h' := add_left_cancel h
  rw [key, key, neg_inj] at h'
  exact Multiset.ext.2 fun i => Nat.cast_injective (congrFun (hC.toWeight_injective h') i)

omit [Fintype I] in
/-- The weight of a triple without black strands left of all red ones. -/
theorem lettersWeight_groupWord_eq {n : ℕ} (r : Fin n → (I → ℕ) × Bool) {ν : Multiset I}
    (u : StendhalTriple (labels C w r) ν) (hu : kappaOrCard u 0 = 0) :
    lettersWeight C (rowWeights C w r)
        (groupWord (List.ofFn fun a : Fin n => (a.rev : ℕ)) (groupList r u)) =
      tripleWeight C w r ν := by
  have hred : ∀ v : List (Option I), (Multiset.map some ((v.filterMap id : List I) : Multiset I)) +
      Multiset.replicate (Canon.Stendhal.redCount v) none = (v : Multiset (Option I)) := by
    intro v
    induction v with
    | nil => rfl
    | cons a v ih =>
      cases a with
      | none =>
        rw [Canon.Stendhal.redCount, Multiset.replicate_succ, Multiset.add_cons,
          List.filterMap_cons_none (f := id) (a := none) rfl, ih, Multiset.cons_coe]
      | some i =>
        rw [Canon.Stendhal.redCount, List.filterMap_cons_some (f := id) (a := some i) rfl, ← Multiset.cons_coe i,
          Multiset.map_cons, Multiset.cons_add, ih, Multiset.cons_coe]
  have h := (hred u.word).trans (StendhalTriple.coe_word u)
  have hcount := congrArg (Multiset.count none) h
  simp only [Multiset.count_add, Multiset.count_replicate_self] at hcount
  rw [Multiset.count_eq_zero.2 (by simp), Multiset.count_eq_zero.2 (by simp), zero_add,
    zero_add] at hcount
  rw [hcount, add_left_inj] at h
  refine (congrArg (lettersWeight C _) (colours_word_eq_groupWord u hu)).symm.trans ?_
  rw [lettersWeight_colours, hcount, Multiset.map_injective (Option.some_injective I) h,
    ← Fin.sum_univ_eq_sum_range (fun j => rowWeights C w r (0 + j)) n]
  refine congrArg (· + _) (Finset.sum_congr rfl fun a _ => ?_)
  rw [zero_add]
  exact rowWeights_val r a

variable {S : STData C hC hN w} {col : Colouring C hC hN S.q w}

/-- The maps of diagrams keep weights. -/
theorem rtHom_mem_weight {n m : ℕ} {r : Fin n → (I → ℕ) × Bool} {r' : Fin m → (I → ℕ) × Bool}
    (T : Diagram r r') {x : I → ℤ} {v : (RibbonDiagramB.obj (rowObj col.obj r)).obj.V}
    (hv : v ∈ (RibbonDiagramB.obj (rowObj col.obj r)).obj.weight x) :
    rtHom col T v ∈ (RibbonDiagramB.obj (rowObj col.obj r')).obj.weight x := by
  have key : ∀ f : RibbonDiagramB.obj (rowObj col.obj r) ⟶ RibbonDiagramB.obj (rowObj col.obj r'),
      f.hom.1 v ∈ (RibbonDiagramB.obj (rowObj col.obj r')).obj.weight x :=
    fun f => f.hom.2.2 x v hv
  exact key _

variable (hvec : ∀ a, col.signedVec a ∈ (endObj col a).obj.weight (endWeight a (C := C) (w := w)))
include hvec

/-- The vector of a triple has its weight. -/
theorem projectiveVector_mem_weight {n : ℕ} (r : Fin n → (I → ℕ) × Bool) {ν : Multiset I}
    (u : StendhalTriple (labels C w r) ν) :
    projectiveVector col r u ∈
      (RibbonDiagramB.obj (rowObj col.obj r)).obj.weight (tripleWeight C w r ν) := by
  by_cases hu : kappaOrCard u 0 = 0
  · rw [← lettersWeight_groupWord_eq r u hu]
    have h := (eqToHom (congrArg (fun J => RibbonDiagramB.obj (listRow J))
      (map_endList col r))).hom.2.2 _ _ (rowVec_mem col (hvec := hvec) (L := rowWeights C w r)
        (forall₂_ofFn fun a => rowWeights_val r a.rev) (groupList r u))
    exact (projectiveVector_eq_rowVec col r u hu).symm ▸ h
  · rw [show projectiveVector col r u = 0 from if_neg hu]
    exact zero_mem _

/-- **Spanning in one weight.** -/
theorem exists_sum_projectiveVector_of_mem {n : ℕ} (r : Fin n → (I → ℕ) × Bool)
    (hspan : Submodule.span QSeries (Set.range fun p : Σ ν, StendhalTriple (labels C w r) ν =>
      ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r p.2 : Completion col r)) = ⊤)
    {ν : Multiset I} {x : (RibbonDiagramB.obj (rowObj col.obj r)).obj.V}
    (hx : x ∈ (RibbonDiagramB.obj (rowObj col.obj r)).obj.weight (tripleWeight C w r ν)) :
    ∃ b : StendhalTriple (labels C w r) ν → QSeries,
      ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] x : Completion col r) =
        ∑ u, (b u ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r u : Completion col r) := by
  classical
  let X := (RibbonDiagramB.obj (rowObj col.obj r)).obj
  let χ := tripleWeight C w r ν
  have hc : IsCompl (X.weight χ) (⨆ y ≠ χ, X.weight y) := by
    refine ⟨X.iSupIndep_weight χ, codisjoint_iff.2 ?_⟩
    rw [← iSup_split_single (fun y => X.weight y) χ]
    exact X.iSup_weight
  let π : X.V →ₗ[ℤ[T;T⁻¹]] X.V := (X.weight χ).subtype ∘ₗ Submodule.projectionOnto _ _ hc
  have hfix : ∀ v ∈ X.weight χ, π v = v := fun v hv => by
    show ((Submodule.projectionOnto _ _ hc v : X.weight χ) : X.V) = v
    rw [Submodule.projectionOnto_apply_of_mem_left hc hv]
  let vec : (Σ ν, StendhalTriple (labels C w r) ν) → QSeries ⊗[ℤ[T;T⁻¹]] X.V :=
    fun p => (1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r p.2
  have h : Submodule.span QSeries (Set.range vec) = ⊤ := hspan
  have h1 : π.baseChange QSeries ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] x) ∈
      Submodule.span QSeries (Set.range fun u : StendhalTriple (labels C w r) ν => vec ⟨ν, u⟩) := by
    refine Submodule.span_le.2 ?_
      (Submodule.apply_mem_span_image_of_mem_span (π.baseChange QSeries) (h.ge Submodule.mem_top))
    rintro _ ⟨_, ⟨⟨μ, u⟩, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, LinearMap.baseChange_tmul]
    by_cases hμ : μ = ν
    · subst hμ
      rw [hfix _ (projectiveVector_mem_weight hvec r u)]
      exact Submodule.subset_span ⟨u, rfl⟩
    · have h0 : π (projectiveVector col r u) = 0 :=
        ZeroMemClass.coe_eq_zero.2 ((Submodule.projectionOnto_apply_eq_zero_iff hc).2
          (Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem
            (fun e => hμ (eq_of_tripleWeight_eq (hC := hC) r e))
            (projectiveVector_mem_weight hvec r u))))
      rw [h0, TensorProduct.tmul_zero]
      exact zero_mem _
  rw [LinearMap.baseChange_tmul, hfix x hx] at h1
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun QSeries).1 h1
  refine ⟨b, hb.symm.trans (Finset.sum_congr rfl fun u _ => ?_)⟩
  exact (TensorProduct.smul_tmul' _ _ _).trans
    (congrArg (· ⊗ₜ[ℤ[T;T⁻¹]] _) (mul_one (b u)))

/-- **The images of vectors of triples under a crossing** are combinations of vectors of triples
with the same black strands. -/
theorem exists_sum_rtHom_positive {n : ℕ} (r : Fin n → (I → ℕ) × Bool) (i : Fin (n - 1))
    (hspan : Submodule.span QSeries (Set.range
      fun p : Σ ν, StendhalTriple (labels C w (r ∘ ⇑(crossingPerm i)⁻¹)) ν =>
        ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col (r ∘ ⇑(crossingPerm i)⁻¹) p.2 :
          Completion col (r ∘ ⇑(crossingPerm i)⁻¹))) = ⊤)
    (ν : Multiset I) (t : StendhalTriple (labels C w r) ν) :
    ∃ b : StendhalTriple (labels C w (r ∘ ⇑(crossingPerm i)⁻¹)) ν → QSeries,
      ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] rtHom col (.positive r i (.nil _)) (projectiveVector col r t) :
          Completion col (r ∘ ⇑(crossingPerm i)⁻¹)) =
        ∑ u, (b u ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col (r ∘ ⇑(crossingPerm i)⁻¹) u :
          Completion col (r ∘ ⇑(crossingPerm i)⁻¹)) := by
  refine exists_sum_projectiveVector_of_mem hvec _ hspan ?_
  have e : tripleWeight C w (r ∘ ⇑(crossingPerm i)⁻¹) ν = tripleWeight C w r ν := by
    refine congrArg (· + _) ?_
    exact Equiv.sum_comp (crossingPerm i)⁻¹ fun a => endWeight (r a) (C := C) (w := w)
  rw [e]
  exact rtHom_mem_weight _ (projectiveVector_mem_weight hvec r t)

end FloerLinks.Webster
