/-
The Leibniz rule of a derivation for products of finite families.
-/
import Canon.FieldTheory.TranslationAction
import Canon.Lemmas.FieldTheory.FiniteProducts

/-!
# Derivations of a prefactorization algebra and finite families

A derivation of degree `k` satisfies the graded Leibniz rule for the products of two disjoint opens
and commutes with extensions. This is the same as the Leibniz rule for the products of all finite
families of pairwise disjoint opens, by which Costello and Gwilliam define derivations.

## Main results

* `PrefactorizationAlgebra.exists_derivation_iff`: the equivalence.
-/

universe v u w

open TopologicalSpace

namespace PrefactorizationAlgebra

variable {R : Type u} [CommRing R] {X : Type w} [TopologicalSpace X]
  {F : PrefactorizationAlgebra.{v} R X} {k : ℤ}

/-- **Derivations by finite families**: linear maps `D` of degree `k` on the values of a
prefactorization algebra are those of a derivation exactly if, for all elements `a₁, …, aₙ` over
pairwise disjoint opens inside `W`, the image of their product is the sum over `i` of the products
with `D aᵢ` in place of `aᵢ`, with the sign `(-1) ^ (k (|a₁| + ⋯ + |aᵢ₋₁|))`. -/
theorem exists_derivation_iff
    (D : ∀ (U : Opens X) {p q : ℤ}, p + k = q → (F.obj U).X p →ₗ[R] (F.obj U).X q) :
    (∃ δ : F.Derivation k, @δ.app = @D) ↔
      ∀ {L : List (Element F.obj)} {W : Opens X} {r : ℤ} (h : IsFamily L W r)
        (h' : ∀ i : Fin L.length, IsFamily
          (L.modify i fun a => ⟨a.support, a.deg + k, D a.support rfl a.val⟩) W (r + k)),
        D W rfl (F.finiteProducts.prod h) =
          ∑ i : Fin L.length, (k * ((L.take i).map Element.deg).sum).negOnePow •
            F.finiteProducts.prod (h' i) := by
  refine ⟨?_, fun H => ⟨⟨D, fun {U V} hUV p q h a => ?_,
    fun {U V W} hU hV hd p q r s hr hs a b => ?_⟩, rfl⟩⟩
  · rintro ⟨δ, rfl⟩ L
    induction L with
    | nil =>
      intro W r h h'
      obtain rfl : r = 0 := h.sum_deg.symm
      have h1 : F.listProd h = (F.extend bot_le).f 0 F.one := by rw [listProd]; rfl
      refine (congrArg (δ.app W rfl) h1).trans ((δ.app_extend _ _ _).trans ?_)
      rw [δ.app_one]
      simp
    | cons a L ih =>
      intro W r h h'
      have hS := union_le fun x (hx : x ∈ L) => h.le x (by simp [hx])
      have hr : a.deg + (L.map Element.deg).sum = r := by simpa using h.sum_deg
      have hL (i : Fin L.length) : IsFamily (L.modify i fun a =>
          ⟨a.support, a.deg + k, δ.app a.support rfl a.val⟩) (union L)
            ((L.map Element.deg).sum + k) := by
        refine h.tail.of_support_eq (List.ext_getElem (by simp) fun j _ _ => ?_) ?_
        · simp only [List.getElem_map, List.getElem_modify]
          split_ifs <;> rfl
        · have := (h' i.succ).sum_deg
          simp at this
          omega
      refine (congrArg (δ.app W rfl) (listProd_cons h h.tail hS h.disjoint_tail hr)).trans ?_
      rw [δ.app_mul]
      refine Eq.trans ?_ (Fin.sum_univ_succ _).symm
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Eq.trans ?_ (((congrArg (fun n : ℤ => n.negOnePow • _) (mul_zero k)).trans
          (congrArg (· • _) Int.negOnePow_zero)).trans (one_smul _ _)).symm
        exact (listProd_cons (h' (0 : Fin (L.length + 1))) h.tail hS h.disjoint_tail _).symm
      · have e := ih h.tail hL
        refine (congrArg _ (congrArg _ e)).trans ?_
        rw [map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 := listProd_cons (h' i.succ) (hL i) hS h.disjoint_tail
          (show a.deg + ((L.map Element.deg).sum + k) = r + k by omega)
        have h2 : (((a :: L).take i.succ).map Element.deg).sum =
            a.deg + ((L.take i).map Element.deg).sum := by simp
        rw [h2, mul_add, Int.negOnePow_add, Units.smul_def, Units.smul_def, Units.smul_def,
          map_zsmul, smul_smul, Units.val_mul]
        exact congrArg _ h1.symm
  · subst h
    have h0 := isFamily_single (A := F.obj) hUV a
    have h1 := isFamily_single (A := F.obj) hUV (D U rfl a)
    refine (congrArg (D V rfl) (listProd_single hUV h0)).symm.trans
      ((H h0 (Fin.cases h1 fun i => i.elim0)).trans ((Fin.sum_univ_one _).trans ?_))
    refine (((congrArg (fun n : ℤ => n.negOnePow • _) (mul_zero k)).trans
      (congrArg (· • _) Int.negOnePow_zero)).trans (one_smul _ _)).trans ?_
    exact listProd_single hUV h1
  · subst hs
    have h0 := isFamily_pair (A := F.obj) hU hV hd hr a b
    have h1 := isFamily_pair (A := F.obj) hU hV hd (show p + k + q = r + k by omega) (D U rfl a) b
    have h2 := isFamily_pair (A := F.obj) hU hV hd (show p + (q + k) = r + k by omega) a
      (D V rfl b)
    refine (congrArg (D W rfl) (listProd_pair hU hV hd hr h0)).symm.trans
      ((H h0 (Fin.cases h1 (Fin.cases h2 fun i => i.elim0))).trans ((Fin.sum_univ_two _).trans ?_))
    refine congrArg₂ (· + ·) ?_ ?_
    · refine (((congrArg (fun n : ℤ => n.negOnePow • _) (mul_zero k)).trans
        (congrArg (· • _) Int.negOnePow_zero)).trans (one_smul _ _)).trans ?_
      exact listProd_pair hU hV hd _ h1
    · refine (congrArg (fun n : ℤ => (k * n).negOnePow • _) (add_zero p)).trans (congrArg _ ?_)
      exact listProd_pair hU hV hd _ h2

end PrefactorizationAlgebra
