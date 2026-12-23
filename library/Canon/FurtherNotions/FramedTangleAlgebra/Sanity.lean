/-
Tests for the Kauffman tangle algebra of framed tangles.
-/
import Canon.BMW.TangleAlgebra.Sanity
import Canon.Lemmas.FurtherNotions.UndirectedTangle.KauffmanRelations
import Canon.Lemmas.FurtherNotions.UndirectedTangle.StateSum

/-!
# Tests for the Kauffman tangle algebra of framed tangles

* The skein relation `G - G⁻¹ = z (E - 1)` (`skein`, `G_mul_mk_crossing`), `G E = λ⁻¹ E`
  (`G_mul_E`), `E E = δ E` (`E_mul_E`), the braid relation (`braid`) and `E₁ E₂ E₁ = E₁`
  (`E_mul_E_mul_E`).
* In a product the first factor is on top (`mk_mul_mk`).
* The algebra is that of sliced diagrams up to regular isotopy (`exists_algEquiv`).
* On at most one strand the algebra is the ring of scalars, for suitable parameters
  (`bijective_algebraMap`), while on two strands a crossing is no scalar (`G_ne`).
-/

namespace FurtherNotions.FramedTangleAlgebraSanity

open FramedTangleAlgebra UndirectedTangle
open KauffmanTangleAlgebra.TangleAlgebraSanity (lam₀ evalHom evalHom_mk)
open TangleEval (K)

variable {R : Type*} [CommRing R] (lam : Rˣ) (δ z : R) {n : ℕ}

/-- **Agreement with diagrams**: the algebra of framed tangles is the algebra of sliced diagrams up
to regular isotopy, with the same basic elements. -/
theorem exists_algEquiv : ∃ e : FramedTangleAlgebra R lam δ z n ≃ₐ[R]
    KauffmanTangleAlgebra R lam δ z n, ∀ i, e (G lam δ z i) = KauffmanTangleAlgebra.G lam δ z i ∧
      e (E lam δ z i) = KauffmanTangleAlgebra.E lam δ z i :=
  ⟨diagramEquiv lam δ z, fun i => ⟨diagramEquiv_G lam δ z i, diagramEquiv_E lam δ z i⟩⟩

/-- The tangle with the other crossing, in the algebra of diagrams. -/
theorem diagramEquiv_mk_crossing (i : Fin (n - 1)) :
    diagramEquiv lam δ z (mk lam δ z (place i (crossing false))) =
      KauffmanTangleAlgebra.TangleAlgebraSanity.Gneg lam δ z i := by
  rw [diagramEquiv_mk, crossing_eq_ofRows]
  exact (congrArg _ (place_ofRows (w := [[.crossNeg]]) _ _
    (KauffmanTangleAlgebra.TangleAlgebraSanity.isSliced_crossNeg n i))).trans
      (kauffmanClass_ofRows lam δ z _ _)

/-- **The skein relation** `G - G⁻¹ = z (E - 1)`. -/
theorem skein (i : Fin (n - 1)) :
    G lam δ z i - mk lam δ z (place i (crossing false)) = z • (E lam δ z i - 1) := by
  apply (diagramEquiv lam δ z).injective
  simpa [diagramEquiv_G, diagramEquiv_E, diagramEquiv_mk_crossing] using
    KauffmanTangleAlgebra.TangleAlgebraSanity.skein lam δ z i

/-- The two crossings are inverse to each other. -/
theorem G_mul_mk_crossing (i : Fin (n - 1)) :
    G lam δ z i * mk lam δ z (place i (crossing false)) = 1 := by
  apply (diagramEquiv lam δ z).injective
  simpa [diagramEquiv_G, diagramEquiv_mk_crossing] using
    KauffmanTangleAlgebra.TangleAlgebraSanity.G_mul_Gneg lam δ z i

/-- **Untwisting**: `G E = λ⁻¹ E`. -/
theorem G_mul_E (i : Fin (n - 1)) : G lam δ z i * E lam δ z i = lam⁻¹ • E lam δ z i := by
  apply (diagramEquiv lam δ z).injective
  simpa [Units.smul_def, diagramEquiv_G, diagramEquiv_E] using
    KauffmanTangleAlgebra.TangleAlgebraSanity.G_mul_E lam δ z i

/-- **Free loops**: `E E = δ E`. -/
theorem E_mul_E (i : Fin (n - 1)) : E lam δ z i * E lam δ z i = δ • E lam δ z i := by
  apply (diagramEquiv lam δ z).injective
  simpa [diagramEquiv_E] using KauffmanTangleAlgebra.TangleAlgebraSanity.E_mul_E lam δ z i

/-- **The braid relation** on three strands. -/
theorem braid : G lam δ z (0 : Fin (3 - 1)) * G lam δ z 1 * G lam δ z 0 =
    G lam δ z (1 : Fin (3 - 1)) * G lam δ z 0 * G lam δ z 1 := by
  apply (diagramEquiv lam δ z).injective
  simpa [diagramEquiv_G] using KauffmanTangleAlgebra.TangleAlgebraSanity.braid lam δ z

/-- On three strands `E₁ E₂ E₁ = E₁`. -/
theorem E_mul_E_mul_E : E lam δ z (0 : Fin (3 - 1)) * E lam δ z 1 * E lam δ z 0 =
    E lam δ z (0 : Fin (3 - 1)) := by
  apply (diagramEquiv lam δ z).injective
  simpa [diagramEquiv_E] using KauffmanTangleAlgebra.TangleAlgebraSanity.E_mul_E_mul_E lam δ z

/-- **Stacking**: a product of two tangles is the first one on top of the second. -/
theorem mk_mul_mk {x y w : UndirectedTangle n n} (h : IsComp y x w) :
    mk lam δ z x * mk lam δ z y = mk lam δ z w := by
  rw [isComp_iff.1 h, ← map_mul]
  rfl

/-- A tangle with a vertical strand on its right. -/
theorem mk_isTensor {a b : ℕ} {a₁ c₁ a₂ c₂ : ℕ} {T : FramedTangleB a₁ c₁} {U : FramedTangleB a₂ c₂}
    (hU : T.IsTensor (FramedTangleB.strands [true]) U) (h)
    (h' : Supplements.MeetsFaces (a + 1) (b + 1) U) :
    UndirectedTangle.mk U h' =
      tensor (UndirectedTangle.mk T h : UndirectedTangle a b) (strands 1) :=
  have hT := existsUnique_isTensor (UndirectedTangle.mk T h : UndirectedTangle a b) (strands 1)
  hT.unique ⟨_, _, _, _, _, _, _, _, U, _, _, h', rfl, rfl, rfl, hU⟩ hT.choose_spec.1

/-- **Strands are counted from the left**: on three strands `G 0` is a crossing with a vertical
strand on its right. -/
theorem G_zero {a c : ℕ} {U : FramedTangleB a c}
    (hU : (FramedTangleB.crossing true true true).IsTensor (FramedTangleB.strands [true]) U) (h) :
    G lam δ z (0 : Fin (3 - 1)) = mk lam δ z (UndirectedTangle.mk U h) := by
  have hc : ∀ {p q : ℕ} (e : p = q) (x : UndirectedTangle p p),
      HEq (e ▸ x : UndirectedTangle q q) x := by
    rintro _ _ rfl _
    rfl
  have h₁ : HEq (place (0 : Fin (3 - 1)) (crossing true))
      (tensor (strands 0) (tensor (crossing true) (strands 1))) :=
    hc (rfl : 0 + (2 + 1) = 3) _
  rw [mk_isTensor hU _ h, G, eq_of_heq (h₁.trans (strands_zero_tensor _))]
  rfl

/-- On three strands `E 0` is a maximum below a minimum, both with a vertical strand on the
right. -/
theorem E_zero {a c a' c' : ℕ} {A : FramedTangleB a c} {B : FramedTangleB a' c'}
    (hA : (FramedTangleB.cap true).IsTensor (FramedTangleB.strands [true]) A)
    (hB : (FramedTangleB.cup true).IsTensor (FramedTangleB.strands [true]) B) (h h')
    {x : UndirectedTangle 3 3} (hx : IsComp (UndirectedTangle.mk A h : UndirectedTangle 3 1)
      (UndirectedTangle.mk B h') x) : E lam δ z (0 : Fin (3 - 1)) = mk lam δ z x := by
  have hr : ∀ {a b : ℕ} {w : List (List Diagram.Elementary)} (hw : Diagram.IsSliced w a b) (hw'),
      HEq (tensor (ofRows w hw) (strands 1)) (ofRows (w.map (Diagram.Sliced.pad 0 1)) hw') :=
    fun hw hw' => (strands_zero_tensor _).symm.trans (heq_of_eq (tensor_ofRows hw 0 1 hw'))
  have hcap : UndirectedTangle.mk A h = ofRows (m := 3) (n := 1) [[.max, .id]] (by decide) :=
    (show _ = tensor cap (strands 1) from mk_isTensor hA _ h).trans
      ((congrArg (tensor · (strands 1)) (ofRows_max true _).symm).trans
        (eq_of_heq (hr (a := 2) (b := 0) (w := [[.max]]) (by decide) (by decide))))
  have hcup : UndirectedTangle.mk B h' = ofRows (m := 1) (n := 3) [[.min, .id]] (by decide) :=
    (show _ = tensor cup (strands 1) from mk_isTensor hB _ h').trans
      ((congrArg (tensor · (strands 1)) cup_eq_ofRows).trans
        (eq_of_heq (hr (a := 0) (b := 2) (w := [[.min]]) (by decide) (by decide))))
  rw [isComp_iff.1 hx, hcap, hcup, comp_ofRows, E, comp_cap_cup_eq_ofRows]
  exact congrArg _ (place_ofRows (l := 0) (r := 1) (by decide) rfl (by decide))

/-! ### Values -/

/-- On two strands a crossing is no scalar. -/
theorem G_ne (r : K) : G lam₀ (10 : K) 8 (0 : Fin (2 - 1)) ≠ algebraMap K _ r := by
  intro h
  have h' := congrArg (fun x => evalHom 2 (diagramEquiv lam₀ (10 : K) 8 x) ![false, true]
    ![true, false]) h
  simp only [diagramEquiv_G, AlgEquiv.commutes, AlgHom.commutes, KauffmanTangleAlgebra.G,
    evalHom_mk, Matrix.algebraMap_matrix_apply] at h'
  revert h'
  rw [if_neg (by decide)]
  decide +kernel

/-- **No strand and one strand**: the algebra is the ring of scalars. -/
theorem bijective_algebraMap (hn : n ≤ 1) :
    Function.Bijective (algebraMap K (FramedTangleAlgebra K lam₀ 10 8 n)) := by
  refine (Function.Bijective.of_comp_iff' (diagramEquiv lam₀ (10 : K) 8).bijective _).1 ?_
  rw [show diagramEquiv lam₀ (10 : K) 8 ∘ algebraMap K (FramedTangleAlgebra K lam₀ 10 8 n) =
    algebraMap K _ from funext (diagramEquiv lam₀ (10 : K) 8).commutes]
  exact KauffmanTangleAlgebra.TangleAlgebraSanity.bijective_algebraMap_of_le_one hn

end FurtherNotions.FramedTangleAlgebraSanity
