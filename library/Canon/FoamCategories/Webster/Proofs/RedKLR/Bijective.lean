import Canon.FoamCategories.Webster.Proofs.RedKLR.Injective
import Canon.FoamCategories.Webster.Proofs.RedKLR.Surjective
import Canon.FoamCategories.Webster.Proofs.RedKLR.Degrees

/-!
# `B̃_w` as the diagrams between two orders of the red strands

For `w` one crossing of red strands the map from `B̃_w` into the KLR algebra of the extended datum
modulo red dots is an isomorphism onto the diagrams between the two orders, piece by piece of the
degree.  The dots on red strands are homogeneous, so the pieces modulo red dots stay independent.

## Main definitions

* `FloerLinks.Webster.RedKLR.crossingEquiv`: the isomorphism.

## Main statements

* `FloerLinks.Webster.RedKLR.crossingMap_bijective`: the map is bijective.
* `FloerLinks.Webster.RedKLR.iSupIndep_redDegreePiece`: the pieces modulo red dots are
  independent.
* `FloerLinks.Webster.RedKLR.map_crossingMap_degreePiece`: the diagrams of one degree go onto
  the elements of that degree, the crossing of red strands not counted.
* `FloerLinks.Webster.RedKLR.map_crossingMap_degreePiece_of_crossingDegree`: the same for the
  degree in units of `1 / D`, shifted by the pairing of the labels.
-/

noncomputable section

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

namespace FloerLinks.Webster.RedKLR

universe u v

open Canon.Stendhal (RedAlgebra redIdeal redDot redQuotientMap redContent extParams)
open KLR KLR.StendhalTriple
open KLRAlgebra (lo hi)
open FoamCat.Webster (crossingPerm)
open WStendhalDiagram (pairDegree)
open AddMonoidAlgebra (single)
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq

section Degrees

variable {I : Type u} {k : Type v} [Field k] {D : Canon.CartanDatum I}
  {P : Canon.KLRParameters D k} {l : ℕ} {lam : Fin l → I → ℕ} {μ : I →₀ ℕ}

/-- A dot on a red strand has degree `2`. -/
theorem redDot_mem_degreePiece (m : Fin l) :
    redDot P lam μ m ∈ Canon.KLR.degreePiece (extParams P lam) (redContent μ l) 2 := by
  refine sum_mem fun s _ => ?_
  have hm : (Sum.inr (m : ℕ) : I ⊕ ℕ) ∈ s.1 := by
    rw [← Multiset.mem_coe, s.2, Canon.Stendhal.toMultiset_redContent]
    simp
  have hd : Canon.KLR.dotDegree (Canon.Stendhal.redDatum D (Canon.Stendhal.redValue lam)) s.1
      (s.1.idxOf (Sum.inr (m : ℕ))) = 2 := by
    have h := List.idxOf_lt_length_iff.2 hm
    simp [Canon.KLR.dotDegree, List.getElem?_eq_getElem h, Canon.CartanDatum.dot,
      Canon.Stendhal.redDatum]
  rw [← hd]
  exact Canon.KLR.x_mul_e_mem_degreePiece (extParams P lam) _ s

variable (P lam μ) in
/-- The degree map modulo red dots. -/
def redDegreeMap : RedAlgebra P lam μ ⧸ redIdeal P lam μ →ₐ[k]
    AddMonoidAlgebra (RedAlgebra P lam μ ⧸ redIdeal P lam μ) ℤ :=
  Ideal.Quotient.liftₐ (redIdeal P lam μ)
    ((AddMonoidAlgebra.mapAlgHom ℤ (redQuotientMap P lam μ)).comp
      (Canon.KLR.degreeMap (extParams P lam) (redContent μ l)))
    fun a ha => by
      induction ha using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨m, rfl⟩ := hx
        rw [AlgHom.comp_apply,
          (Canon.KLR.mem_degreePiece (extParams P lam) _).1 (redDot_mem_degreePiece m),
          AddMonoidAlgebra.mapAlgHom_single]
        rw [show redQuotientMap P lam μ (redDot P lam μ m) = 0 from
          Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨m, rfl⟩),
          AddMonoidAlgebra.single_zero]
      | zero => exact map_zero _
      | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
      | smul r x _ hx => rw [smul_eq_mul, map_mul, hx, mul_zero]

/-- **The pieces modulo red dots are independent.** -/
theorem iSupIndep_redDegreePiece : iSupIndep (redDegreePiece P lam μ) := fun n => by
  rw [Submodule.disjoint_def]
  intro r hr hr'
  let c : (RedAlgebra P lam μ ⧸ redIdeal P lam μ) →ₗ[k] RedAlgebra P lam μ ⧸ redIdeal P lam μ :=
    { toFun := fun y => (redDegreeMap P lam μ y).coeff n
      map_add' := fun y z => by simp
      map_smul' := fun a y => by simp }
  have hq : ∀ {m : ℤ} {y}, y ∈ redDegreePiece P lam μ m → redDegreeMap P lam μ y = single m y := by
    rintro m _ ⟨y, hy, rfl⟩
    show ((AddMonoidAlgebra.mapAlgHom ℤ (redQuotientMap P lam μ)).comp _) y = _
    rw [AlgHom.comp_apply, (Canon.KLR.mem_degreePiece (extParams P lam) _).1 hy,
      AddMonoidAlgebra.mapAlgHom_single]
    rfl
  have hc : r = c r := by
    show r = (redDegreeMap P lam μ r).coeff n
    rw [hq hr, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  have : (⨆ j, ⨆ (_ : j ≠ n), redDegreePiece P lam μ j) ≤ LinearMap.ker c := by
    refine iSup₂_le fun j hj y hy => ?_
    show (redDegreeMap P lam μ y).coeff n = 0
    rw [hq hy, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hj.symm]
  rw [hc]
  exact LinearMap.mem_ker.1 (this hr')

end Degrees

variable {I : Type u} {k : Type v} [Field k] {C : QuantumGroup.CartanDatum I}
  {Q : I → I → MvPolynomial (Fin 2) k} (hQ : IsParameterPolynomials C Q) {l : ℕ}
  {lam : Fin l → I → ℕ} {i : Fin (l - 1)} {ν : Multiset I} {μ : I →₀ ℕ}
  (hν : Finsupp.toMultiset μ = ν)

/-- **The map of the crossing is bijective.** -/
theorem crossingMap_bijective : Function.Bijective (crossingMap hQ lam i hν) :=
  ⟨crossingMap_injective hQ hν, crossingMap_surjective hν⟩

variable (lam i) in
/-- **`B̃_w` is the space of diagrams between the two orders.** -/
def crossingEquiv :
    LocalWQuotient Q lam (crossingPerm i) ν ≃ₗ[k] crossingSpace hQ lam i μ :=
  LinearEquiv.ofBijective (crossingMap hQ lam i hν) (crossingMap_bijective hQ hν)

/-- The value of the isomorphism. -/
@[simp]
theorem crossingEquiv_apply (y : LocalWQuotient Q lam (crossingPerm i) ν) :
    crossingEquiv hQ lam i hν y = crossingMap hQ lam i hν y := rfl

/-- **The diagrams of one degree go onto the elements of that degree**, the crossing of red
strands not counted. -/
theorem map_crossingMap_degreePiece (n : ℤ) :
    ((WStendhalModule.degreePiece k lam (crossingPerm i) ν
      (fun x => pairDegree C (0 : Fin l → Fin l → ℤ) x.2.2) n).map LocalWQuotient.mk).map
        ((crossingSpace hQ lam i μ).subtype ∘ₗ crossingMap hQ lam i hν) =
      crossingSpace hQ lam i μ ⊓ redDegreePiece hQ.toOther lam μ n := by
  set A : ℤ → Submodule k (RedAlgebra hQ.toOther lam μ ⧸ redIdeal hQ.toOther lam μ) := fun n =>
    ((WStendhalModule.degreePiece k lam (crossingPerm i) ν
      (fun x => pairDegree C (0 : Fin l → Fin l → ℤ) x.2.2) n).map LocalWQuotient.mk).map
        ((crossingSpace hQ lam i μ).subtype ∘ₗ crossingMap hQ lam i hν) with hA
  show A n = _
  have hle : ∀ m, A m ≤ redDegreePiece hQ.toOther lam μ m := fun m =>
    Submodule.map_le_iff_le_comap.2 fun y hy => crossingMap_mem_redDegreePiece hQ lam i hν hy
  refine le_antisymm (le_inf (Submodule.map_le_iff_le_comap.2
    fun y _ => (crossingMap hQ lam i hν y).2) (hle n)) ?_
  have htop : crossingSpace hQ lam i μ ≤
      A n ⊔ ⨆ (j) (_ : j ≠ n), redDegreePiece hQ.toOther lam μ j := by
    intro y hy
    obtain ⟨x, hx⟩ := crossingMap_surjective (hQ := hQ) (i := i) hν ⟨y, hy⟩
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ x
    rw [← show (crossingMap hQ lam i hν (LocalWQuotient.mk v)).1 = y from congrArg Subtype.val hx]
    clear hx hy
    induction v using WStendhalModule.induction_linear with
    | zero => simp
    | add v w hv hw =>
      rw [map_add, map_add, Submodule.coe_add]
      exact add_mem hv hw
    | smul x c =>
      rw [map_smul, map_smul, Submodule.coe_smul]
      refine Submodule.smul_mem _ c ?_
      have hmem : (crossingMap hQ lam i hν (LocalWQuotient.mk (WStendhalModule.of x))).1 ∈
          A (pairDegree C (0 : Fin l → Fin l → ℤ) x.2.2) :=
        ⟨_, ⟨_, Submodule.subset_span ⟨x, rfl, rfl⟩, rfl⟩, rfl⟩
      rcases eq_or_ne (pairDegree C (0 : Fin l → Fin l → ℤ) x.2.2) n with h | h
      · exact Submodule.mem_sup_left (h ▸ hmem)
      · exact Submodule.mem_sup_right
          (Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem h (hle _ hmem)))
  calc crossingSpace hQ lam i μ ⊓ redDegreePiece hQ.toOther lam μ n
      ≤ (A n ⊔ ⨆ (j) (_ : j ≠ n), redDegreePiece hQ.toOther lam μ j) ⊓
          redDegreePiece hQ.toOther lam μ n := inf_le_inf_right _ htop
    _ = A n := by
      rw [sup_inf_assoc_of_le _ (hle n), (iSupIndep_redDegreePiece n).symm.eq_bot, sup_bot_eq]

/-- **The diagrams of one degree in units of `1 / D` go onto the elements of one degree**, shifted
by the pairing of the two red labels. -/
theorem map_crossingMap_degreePiece_of_crossingDegree [Fintype I] [DecidableEq I] (D : ℕ)
    [NeZero D] (n : ℤ) :
    ((WStendhalModule.degreePiece k lam (crossingPerm i) ν
      (fun x => FoamCat.Webster.crossingDegree C D lam i x.2.2)
      (D * n - FoamCat.Webster.redPair C D lam (lo i) (hi i))).map LocalWQuotient.mk).map
        ((crossingSpace hQ lam i μ).subtype ∘ₗ crossingMap hQ lam i hν) =
      crossingSpace hQ lam i μ ⊓ redDegreePiece hQ.toOther lam μ n := by
  rw [← map_crossingMap_degreePiece hQ hν n]
  simp only [WStendhalModule.degreePiece, crossingDegree_eq, sub_left_inj,
    mul_right_inj' (Nat.cast_ne_zero.2 (NeZero.ne D) : (D : ℤ) ≠ 0)]

end FloerLinks.Webster.RedKLR

end
