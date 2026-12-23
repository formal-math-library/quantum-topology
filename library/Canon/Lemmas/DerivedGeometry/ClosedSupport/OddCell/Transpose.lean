import Canon.Lemmas.DerivedGeometry.ClosedSupport.OddCell.Restriction
import Canon.Lemmas.DerivedGeometry.DGModule.BaseChangeHom

/-!
# The Frobenius adjunction of an odd cell

For `A = R[e]` the maps from the shifted restriction of a semifree `A`-module `M` to a semifree
`R`-module `N` are the maps `M → N ⊗ A`: the values `u`, `v` on `P i`, `Q i` correspond to the
value `u + e v` on `i`.  So shifted restriction is left adjoint to base change.

* `DerivedGeometry.IsOddCell.frobeniusUnit`: the map `M → (restriction M) ⊗ A`.
* `DerivedGeometry.IsOddCell.bijective_frobeniusUnit_comp`: it is a universal arrow.
-/

universe u v

open CategoryTheory DirectSum

namespace DerivedGeometry.IsOddCell

open Twist SemifreeModule

variable {k : Type v} [CommRing k] {R A : DGAlgCat.{u} k} {φ : R ⟶ A} {f : R.carrier}
  {e : A.carrier} (h : IsOddCell φ f e) {ι : Type u}

/-- The combination with the given two parts. -/
noncomputable def combine (x y : ι →₀ R.carrier) : ι →₀ A.carrier :=
  x.mapRange φ.toAlgHom (map_zero _) + e • y.mapRange φ.toAlgHom (map_zero _)

theorem fstMap_combine (x y : ι →₀ R.carrier) : h.fstMap (combine (φ := φ) (e := e) x y) = x :=
  Finsupp.ext fun i => h.fst_apply (x i) (y i)

theorem sndMap_combine (x y : ι →₀ R.carrier) : h.sndMap (combine (φ := φ) (e := e) x y) = y :=
  Finsupp.ext fun i => h.snd_apply (x i) (y i)

include h in
theorem combine_mem {σ : Type u} (deg : σ → ℤ) {n : ℤ} {x y : σ →₀ R.carrier}
    (hx : ∀ i, x i ∈ R.deg (n - deg i)) (hy : ∀ i, y i ∈ R.deg (n - 1 - deg i)) (i : σ) :
    combine (φ := φ) (e := e) x y i ∈ A.deg (n - deg i) := by
  show φ.toAlgHom (x i) + e * φ.toAlgHom (y i) ∈ A.deg (n - deg i)
  refine add_mem (φ.map_mem (hx i)) ?_
  convert SetLike.GradedMul.mul_mem h.gen_mem (φ.map_mem (hy i)) using 2
  ring

/-- The part without `e` of a combination of given elements. -/
theorem fstMap_linearCombination {σ : Type u} (w : ι → σ →₀ A.carrier) (z : ι →₀ A.carrier) :
    h.fstMap (Finsupp.linearCombination A.carrier w z) =
      Finsupp.linearCombination R.carrier (fun i => h.fstMap (w i)) (h.fstMap z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single i c => simp only [Finsupp.linearCombination_single, h.fstMap_smul, h.fstMap_single]

/-- The part at `e` of a combination of given elements. -/
theorem sndMap_linearCombination {σ : Type u} (w : ι → σ →₀ A.carrier) (z : ι →₀ A.carrier) :
    h.sndMap (Finsupp.linearCombination A.carrier w z) =
      Finsupp.linearCombination R.carrier (Sum.elim (fun i => h.fstMap (w i))
        fun i => h.sndMap (w i)) (h.shiftedPair z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single i c =>
    rw [Finsupp.linearCombination_single, h.sndMap_smul, h.shiftedPair_apply, h.sndMap_single,
      h.fstMap_single, twistMap_single, Finsupp.sumElim_single_single, map_add,
      Finsupp.linearCombination_single, Finsupp.linearCombination_single, Sum.elim_inl,
      Sum.elim_inr]

variable {M : SemifreeModule A} {N : SemifreeModule R}

/-- The value on `i` of the map corresponding to `g`. -/
noncomputable def transposeValue (g : (h.restriction M).toDGModule ⟶ N.toDGModule) (i : M.basis) :
    N.basis →₀ A.carrier :=
  combine (φ := φ) (e := e) (g.toLinearMap ((h.restriction M).gen (Sum.inl i)).val)
    (g.toLinearMap ((h.restriction M).gen (Sum.inr i)).val)

theorem fstMap_transposeValue (g : (h.restriction M).toDGModule ⟶ N.toDGModule) (i : M.basis) :
    h.fstMap (h.transposeValue g i) =
      g.toLinearMap ((h.restriction M).gen (Sum.inl i)).val :=
  h.fstMap_combine _ _

theorem sndMap_transposeValue (g : (h.restriction M).toDGModule ⟶ N.toDGModule) (i : M.basis) :
    h.sndMap (h.transposeValue g i) =
      g.toLinearMap ((h.restriction M).gen (Sum.inr i)).val :=
  h.sndMap_combine _ _

theorem linearCombination_sumElim {V : Type u} [AddCommGroup V] [Module R.carrier V]
    (w : ι ⊕ ι → V) (x y : ι →₀ R.carrier) :
    Finsupp.linearCombination R.carrier w (x.sumElim y) =
      Finsupp.linearCombination R.carrier (w ∘ Sum.inl) x +
        Finsupp.linearCombination R.carrier (w ∘ Sum.inr) y := by
  rw [Finsupp.sumElim_eq_add, map_add, Finsupp.linearCombination_mapDomain,
    Finsupp.linearCombination_mapDomain]

variable {σ : Type u} (δ : ι → ι →₀ A.carrier) (δN : σ → σ →₀ R.carrier)

/-- Values compatible with the differentials of the new generators combine to values compatible
with a base change. -/
theorem extendD_combine (u : ι ⊕ ι → σ →₀ R.carrier)
    (hu : ∀ s, extendD R δN (u s) = Finsupp.linearCombination R.carrier u (h.restrictionD δ s))
    (i : ι) :
    extendD A (fun j => (δN j).mapRange φ.toAlgHom (map_zero _))
        (combine (φ := φ) (e := e) (u (Sum.inl i)) (u (Sum.inr i))) =
      Finsupp.linearCombination A.carrier
        (fun i => combine (φ := φ) (e := e) (u (Sum.inl i)) (u (Sum.inr i))) (δ i) := by
  refine h.finsupp_ext ?_ ?_
  · rw [h.fstMap_extendD, h.fstMap_linearCombination, fstMap_combine, sndMap_combine, hu]
    show Finsupp.linearCombination R.carrier u
      ((h.fstMap (δ i)).sumElim (Finsupp.single i (-f))) + _ = _
    rw [linearCombination_sumElim, Finsupp.linearCombination_single, neg_smul, add_assoc]
    refine ((congrArg (_ + ·) (neg_add_cancel _)).trans (add_zero _)).trans ?_
    exact congrArg (fun w => Finsupp.linearCombination R.carrier w (h.fstMap (δ i)))
      (funext fun j => (h.fstMap_combine _ _).symm)
  · rw [h.sndMap_extendD, h.sndMap_linearCombination, sndMap_combine, hu]
    show -Finsupp.linearCombination R.carrier u (-h.shiftedPair (δ i)) = _
    rw [map_neg, neg_neg]
    refine congrArg (fun w => Finsupp.linearCombination R.carrier w _) (funext fun s => ?_)
    rcases s with j | j
    · exact (h.fstMap_combine _ _).symm
    · exact (h.sndMap_combine _ _).symm

/-- Values compatible with a base change have compatible parts. -/
theorem extendD_parts (w : ι → σ →₀ A.carrier)
    (hw : ∀ i, extendD A (fun j => (δN j).mapRange φ.toAlgHom (map_zero _)) (w i) =
      Finsupp.linearCombination A.carrier w (δ i)) (s : ι ⊕ ι) :
    extendD R δN (Sum.elim (fun i => h.fstMap (w i)) (fun i => h.sndMap (w i)) s) =
      Finsupp.linearCombination R.carrier
        (Sum.elim (fun i => h.fstMap (w i)) (fun i => h.sndMap (w i))) (h.restrictionD δ s) := by
  rcases s with i | i
  · have e₁ := ((h.fstMap_extendD δN (w i)).symm.trans
      (congrArg h.fstMap (hw i))).trans (h.fstMap_linearCombination w (δ i))
    refine (eq_sub_of_add_eq e₁).trans ?_
    show _ = Finsupp.linearCombination R.carrier _
      ((h.fstMap (δ i)).sumElim (Finsupp.single i (-f)))
    rw [linearCombination_sumElim, Finsupp.linearCombination_single, neg_smul]
    exact sub_eq_add_neg _ _
  · have e₂ := ((h.sndMap_extendD δN (w i)).symm.trans
      (congrArg h.sndMap (hw i))).trans (h.sndMap_linearCombination w (δ i))
    show _ = Finsupp.linearCombination R.carrier _ (-h.shiftedPair (δ i))
    rw [map_neg]
    exact neg_eq_iff_eq_neg.1 e₂

/-- The map `M → N ⊗ A` corresponding to a map out of the shifted restriction. -/
noncomputable def transpose (g : (h.restriction M).toDGModule ⟶ N.toDGModule) :
    M.toDGModule ⟶ (N.baseChange φ).toDGModule :=
  M.lift (fun i => h.transposeValue g i)
    (fun i => h.combine_mem N.degree (g.map_mem ((h.restriction M).gen_mem (Sum.inl i)))
      (g.map_mem ((h.restriction M).gen_mem (Sum.inr i))))
    (h.extendD_combine M.differential N.differential
      (fun s => g.toLinearMap ((h.restriction M).gen s).val)
      fun s => (h.restriction M).d_apply_gen g s)

theorem transpose_gen (g : (h.restriction M).toDGModule ⟶ N.toDGModule) (i : M.basis) :
    (h.transpose g).toLinearMap (M.gen i).val = h.transposeValue g i :=
  M.lift_gen _ _ _ i

/-- The parts of a map into a base change have the degrees of the new generators. -/
theorem parts_mem (F : M.toDGModule ⟶ (N.baseChange φ).toDGModule) (s : M.basis ⊕ M.basis) :
    Sum.elim (fun i => h.fstMap (F.toLinearMap (M.gen i).val : N.basis →₀ A.carrier))
        (fun i => h.sndMap (F.toLinearMap (M.gen i).val : N.basis →₀ A.carrier)) s ∈
      N.degSubgroup ((h.restriction M).degree s) := by
  rcases s with i | i
  · exact fun j => h.fst_mem (F.map_mem (M.gen_mem i) j)
  · intro j
    show h.snd _ ∈ R.deg (M.degree i - 1 - N.degree j)
    rw [sub_right_comm]
    exact h.snd_mem (F.map_mem (M.gen_mem i) j)

/-- **The transpose is a bijection.** -/
theorem transpose_bijective :
    Function.Bijective (h.transpose (M := M) (N := N)) := by
  refine ⟨fun g g' hg => ?_, fun F => ?_⟩
  · have key (i : M.basis) : h.transposeValue g i = h.transposeValue g' i := by
      rw [← h.transpose_gen g i, ← h.transpose_gen g' i, hg]
    refine (h.restriction M).hom_ext fun s => ?_
    rcases s with i | i
    · have := congrArg h.fstMap (key i)
      rw [fstMap_transposeValue, fstMap_transposeValue] at this
      exact this
    · have := congrArg h.sndMap (key i)
      rw [sndMap_transposeValue, sndMap_transposeValue] at this
      exact this
  · have hd := h.extendD_parts M.differential N.differential
      (fun i => (F.toLinearMap (M.gen i).val : N.basis →₀ A.carrier))
      fun i => M.d_apply_gen F i
    let G : (h.restriction M).toDGModule ⟶ N.toDGModule :=
      (h.restriction M).lift (N := N.toDGModule) _ (h.parts_mem F) hd
    have hG (s : M.basis ⊕ M.basis) := SemifreeModule.lift_gen (h.restriction M)
      (N := N.toDGModule) _ (h.parts_mem F) hd s
    refine ⟨G, M.hom_ext fun i => ?_⟩
    exact (h.transpose_gen G i).trans (h.finsupp_ext
      ((h.fstMap_transposeValue G i).trans (hG (Sum.inl i)))
      ((h.sndMap_transposeValue G i).trans (hG (Sum.inr i))))

variable (M) in
/-- The universal map `M → (restriction M) ⊗ A`. -/
noncomputable def frobeniusUnit :
    M.toDGModule ⟶ ((h.restriction M).baseChange φ).toDGModule :=
  h.transpose (𝟙 (h.restriction M).toDGModule)

/-- The transpose of a map is its base change after the unit. -/
theorem frobeniusUnit_comp (g : (h.restriction M).toDGModule ⟶ N.toDGModule) :
    h.frobeniusUnit M ≫ baseChangeHom φ g = h.transpose g := by
  refine M.hom_ext fun i => ?_
  rw [DGModule.comp_apply, frobeniusUnit, transpose_gen, transpose_gen, transposeValue]
  show (baseChangeHom φ g).toLinearMap
    ((h.restriction M).toBaseChange φ ((h.restriction M).gen (Sum.inl i)).val +
      e • (h.restriction M).toBaseChange φ ((h.restriction M).gen (Sum.inr i)).val) = _
  refine ((baseChangeHom φ g).toLinearMap.map_add _ _).trans (congrArg₂ (· + ·) ?_ ?_)
  · exact baseChangeHom_toBaseChange φ g _
  · exact ((baseChangeHom φ g).toLinearMap.map_smul _ _).trans
      (congrArg (e • ·) (baseChangeHom_toBaseChange φ g _))

/-- **Shifted restriction is left adjoint to base change along an odd cell.** -/
theorem bijective_frobeniusUnit_comp (M : SemifreeModule A) (N : SemifreeModule R) :
    Function.Bijective fun g : (h.restriction M).toDGModule ⟶ N.toDGModule =>
      h.frobeniusUnit M ≫ baseChangeHom φ g :=
  (funext h.frobeniusUnit_comp).symm ▸ h.transpose_bijective

end DerivedGeometry.IsOddCell
