import Canon.Lemmas.FiniteTypeFoundations.Diagrams.PairingQuad
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.GaussianPairing
import Canon.Lemmas.FiniteTypeFoundations.SymplecticJacobi.StackSeries

/-!
# Exponentials of struts in a composition of top-substantial series

A factor of struts from the glued colours of the second series to its kept ones becomes a linear
change of the glued colours of the first series, and two exponentials of struts compose to an
exponential of struts.

## Main results

* `TsA.comp_mul_shiftExp`: the exponential shift.
* `TsA.comp_shiftExp`: the composite of two exponentials of struts.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi Jacobi.GaussianParts

variable {C D E : Type}

namespace DiagramSpace

/-- Renaming combined colours by an injective map. -/
theorem recolour_mix_of_injective [Fintype D] [Fintype E] {v : D → E} (hv : Function.Injective v)
    {M : C → D → ℚ} {M' : C → E → ℚ} (hM : ∀ c d, M' c (v d) = M c d)
    (h0 : ∀ c e, e ∉ Set.range v → M' c e = 0) (x : DiagramSpace ℚ C) :
    recolour ℚ v (mix M x) = mix M' x := by
  classical
  refine LinearMap.congr_fun (f := (recolour ℚ v).toLinearMap.comp (mix M).toLinearMap)
    (g := (mix M').toLinearMap) (hom_ext fun n L _ _ G col => ?_) x
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  change recolour ℚ v (mixHom M (of ℚ G col)) = mixHom M' (of ℚ G col)
  simp only [mixHom_of, map_sum, map_smul, recolour_of]
  refine Fintype.sum_of_injective (v ∘ ·) (hv.comp_left) _ _ (fun g hg => ?_) fun g => ?_
  · obtain ⟨l, hl⟩ : ∃ l, g l ∉ Set.range v := by
      by_contra hne
      push Not at hne
      choose g' hg' using hne
      exact hg ⟨g', funext hg'⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ l) (h0 _ _ hl), zero_smul]
  · simp [hM]

end DiagramSpace

namespace JacobiSeries

/-- Renaming combined colours of a series by an injective map. -/
theorem recolour_mix_of_injective [Fintype D] [Fintype E] {v : D → E} (hv : Function.Injective v)
    {M : C → D → ℚ} {M' : C → E → ℚ} (hM : ∀ c d, M' c (v d) = M c d)
    (h0 : ∀ c e, e ∉ Set.range v → M' c e = 0) (x : JacobiSeries ℚ C) :
    recolour ℚ v (mix M x) = mix M' x :=
  GradedCompletion.ext fun n => by
    simp only [mix, recolour, GradedCompletion.component_map,
      DiagramSpace.recolour_mix_of_injective hv hM h0]

end JacobiSeries

namespace TsA

open DiagramSpace

variable {h g f : ℕ}

/-- The exponential of struts from the bottom colours to the top ones with the coefficients `D`,
a morphism of top-substantial series. -/
def expLink (D : Matrix (Fin g) (Fin h) ℚ) : JacobiSeries ℚ (Fin h ⊕ Fin g) :=
  JacobiSeries.shiftExp (fun p : Fin g × Fin h => D p.1 p.2) Prod.fst Prod.snd

/-- Such an exponential joins no two bottom colours. -/
theorem expLink_mem_substantial (D : Matrix (Fin g) (Fin h) ℚ) :
    expLink D ∈ JacobiSeries.substantial ℚ (Set.range Sum.inr) :=
  JacobiSeries.shiftExp_mem_substantial _ _ _

/-- Such an exponential is top-substantial. -/
theorem expLink_mem (D : Matrix (Fin g) (Fin h) ℚ) : expLink D ∈ topSubstantial ℚ h g :=
  JacobiSeries.exp_mem_substantial (JacobiSeries.ofHomogeneous_mem_substantial 1
    (Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (strut_mem_substantialPart (by simp))))

/-- The change of colours of an exponential shift: a glued colour `i` becomes itself plus the
combination `D i` of the top colours of the other factor. -/
def shiftedColours (D : Matrix (Fin g) (Fin h) ℚ) :
    Fin g ⊕ Fin f → (Fin h ⊕ Fin f) ⊕ Fin g → ℚ :=
  Sum.elim (fun i => Sum.elim (Sum.elim (D i) 0) (Pi.single i 1))
    fun m => Pi.single (Sum.inl (Sum.inr m)) 1

/-- **The exponential shift.** A factor of struts from the bottom to the top colours of the second
series replaces each top colour of the first by itself plus a combination of top colours. -/
theorem comp_mul_shiftExp (x : TsA ℚ g f) (y : TsA ℚ h g)
    (hy : y.1 ∈ JacobiSeries.substantial ℚ (Set.range Sum.inr))
    (D : Matrix (Fin g) (Fin h) ℚ) :
    (comp x ⟨y.1 * expLink D, mul_mem y.2 (expLink_mem D)⟩).1 =
      JacobiSeries.recolour ℚ (Sum.elim _root_.id Sum.inl)
        (JacobiSeries.pairing ℚ (Fin h ⊕ Fin f) (Fin h) (Fin g)
          (JacobiSeries.mix (shiftedColours D) x.1) y.1) := by
  classical
  set X := JacobiSeries.recolour ℚ Sum.swap x.1 with hXdef
  have hX : X ∈ JacobiSeries.substantial ℚ (Set.range Sum.inr) :=
    JacobiSeries.recolour_mem_substantial Sum.swap
      (by rintro (a | a) ⟨b, hb⟩ <;> simp at hb ⊢) x.2
  set r : Fin g × Fin h → ℚ := fun p => D p.1 p.2
  set a : Fin g × Fin h → Fin g ⊕ Fin g := fun p => Sum.inr p.1
  set c : Fin g × Fin h → Fin f ⊕ Fin h := fun p => Sum.inr p.2
  set w := crossWeight ℚ (Fin g)
  have hE : JacobiSeries.recolour ℚ (pairingInr (C := Fin f)) (expLink D) =
      JacobiSeries.shiftExp r a c := by
    rw [expLink, JacobiSeries.shiftExp, JacobiSeries.shiftExp,
      JacobiSeries.recolour_exp_ofHomogeneous]
    refine congrArg _ (congrArg _ (Subtype.ext ?_))
    simp [shiftStruts, map_sum, recolour_strut, pairingInr, r, a, c]
  have hq : JacobiSeries.shiftQuadExp w r a c = 1 := by
    rw [JacobiSeries.shiftQuadExp]
    refine Eq.trans (congrArg GradedCompletion.exp ?_) GradedCompletion.exp_zero
    refine Eq.trans (congrArg (GradedCompletion.ofHomogeneous _ 1) (Subtype.ext ?_)) (map_zero _)
    simp [shiftQuad, w, a, crossWeight_mk]
  have hsc : shiftColours w r a c ∘ pairingInr (C := Fin f) =
      fun z => Pi.single (pairingInr z) 1 := by
    funext z d
    rcases z with z | z <;>
      simp [shiftColours, shiftMatrix, pairingInr, w, a, crossWeight_mk, Pi.single_apply]
  have hv : Function.Injective
      (Sum.map Sum.swap Sum.inl : (Fin h ⊕ Fin f) ⊕ Fin g → (Fin f ⊕ Fin h) ⊕ (Fin g ⊕ Fin g)) :=
    Sum.map_injective.mpr ⟨Sum.swap_leftInverse.injective, Sum.inl_injective⟩
  have hmixX : JacobiSeries.recolour ℚ (Sum.map Sum.swap Sum.inl)
      (JacobiSeries.mix (shiftedColours D) x.1) =
      JacobiSeries.mix (shiftColours w r a c ∘ (pairingInl ∘ Sum.swap)) x.1 := by
    refine JacobiSeries.recolour_mix_of_injective hv (fun z d => ?_) (fun z e he => ?_) x.1
    · rcases z with i | m
      · rcases d with (j | m) | i'
        · simp [shiftColours, shiftMatrix, pairingInl, w, r, a, c, crossWeight_mk,
            shiftedColours, Pi.single_apply, Fintype.sum_prod_type]
        · simp [shiftColours, shiftMatrix, pairingInl, w, r, a, c, crossWeight_mk,
            shiftedColours, Pi.single_apply]
        · simp [shiftColours, shiftMatrix, pairingInl, w, r, a, c, crossWeight_mk,
            shiftedColours, Pi.single_apply, eq_comm]
      · rcases d with (j | m') | i' <;>
          simp [shiftColours, shiftMatrix, pairingInl, shiftedColours, Pi.single_apply, eq_comm]
    · rcases e with (m' | j) | (i | i)
      · exact absurd ⟨Sum.inl (Sum.inr m'), rfl⟩ he
      · exact absurd ⟨Sum.inl (Sum.inl j), rfl⟩ he
      · exact absurd ⟨Sum.inr i, rfl⟩ he
      · rcases z with z | z <;>
          simp [shiftColours, shiftMatrix, pairingInl, Pi.single_apply]
  have hP : JacobiSeries.recolour ℚ (pairingInl (C' := Fin h)) X *
      JacobiSeries.recolour ℚ (pairingInr (C := Fin f)) y.1 ∈
      JacobiSeries.substantial ℚ (Set.range Sum.inr) :=
    JacobiSeries.mul_mem_substantial
      (JacobiSeries.recolour_mem_substantial _
        (by rintro (u | u) ⟨b, hb⟩ <;> simp [pairingInl] at hb ⊢) hX)
      (JacobiSeries.recolour_mem_substantial _
        (by rintro (u | u) ⟨b, hb⟩ <;> simp [pairingInr] at hb ⊢) hy)
  have hX2 : JacobiSeries.mix (shiftedColours D) x.1 ∈
      JacobiSeries.substantial ℚ (Set.range Sum.inr) :=
    JacobiSeries.mix_mem_substantial _ (by
      rintro (i | m) hc d ⟨i', rfl⟩
      · exact absurd ⟨i, rfl⟩ hc
      · simp [shiftedColours]) x.2
  have hP2 : JacobiSeries.recolour ℚ (pairingInl (C' := Fin h))
        (JacobiSeries.mix (shiftedColours D) x.1) *
      JacobiSeries.recolour ℚ (pairingInr (C := Fin h ⊕ Fin f)) y.1 ∈
      JacobiSeries.substantial ℚ (Set.range Sum.inr) :=
    JacobiSeries.mul_mem_substantial
      (JacobiSeries.recolour_mem_substantial _
        (by rintro (u | u) ⟨b, hb⟩ <;> simp [pairingInl] at hb ⊢) hX2)
      (JacobiSeries.recolour_mem_substantial _
        (by rintro (u | u) ⟨b, hb⟩ <;> simp [pairingInr] at hb ⊢) hy)
  let fold : (Fin h ⊕ Fin f) ⊕ Fin h → Fin f ⊕ Fin h := Sum.elim Sum.swap Sum.inr
  change JacobiSeries.recolour ℚ Sum.swap (JacobiSeries.pairing ℚ (Fin f) (Fin h) (Fin g) X
    (y.1 * expLink D)) = _
  rw [JacobiSeries.pairing_eq_wick hX
      (JacobiSeries.mul_mem_substantial hy (expLink_mem_substantial D)),
    JacobiSeries.pairing_eq_wick hX2 hy, map_mul, hE,
    ← mul_assoc, mul_comm _ (JacobiSeries.shiftExp r a c),
    JacobiSeries.wick_shiftExp_mul w r a c hP, hq, one_mul, map_mul, hXdef,
    JacobiSeries.recolour_recolour_apply, JacobiSeries.mix_recolour, JacobiSeries.mix_recolour,
    hsc, show JacobiSeries.mix (fun z => Pi.single (pairingInr z) 1) y.1 =
      JacobiSeries.recolour ℚ (pairingInr : Fin h ⊕ Fin g → (Fin f ⊕ Fin h) ⊕ (Fin g ⊕ Fin g))
        y.1 from by
      convert JacobiSeries.mix_single (k := ℚ)
        (pairingInr : Fin h ⊕ Fin g → (Fin f ⊕ Fin h) ⊕ (Fin g ⊕ Fin g)) y.1,
    ← hmixX,
    show (Sum.elim _root_.id Sum.inl : (Fin h ⊕ Fin f) ⊕ Fin h → Fin h ⊕ Fin f) =
      Sum.swap ∘ fold from funext fun z => by rcases z with (z | z) | z <;> rfl,
    ← JacobiSeries.recolour_recolour_apply]
  refine congrArg (JacobiSeries.recolour ℚ Sum.swap) ?_
  refine Eq.trans ?_ ((JacobiSeries.wick_recolour w fold _root_.id hP2).trans (by simp [w]))
  rw [map_mul, JacobiSeries.recolour_recolour_apply, JacobiSeries.recolour_recolour_apply]
  congr 3 <;>
    exact congrArg (fun u => JacobiSeries.recolour ℚ u)
      (funext fun z => by rcases z with (z | z) | z <;> rfl)

/-- The exponential of the struts inside a pairing of two exponentials of struts. -/
theorem shiftQuad_pairing (A : Matrix (Fin f) (Fin g) ℚ) (B : Matrix (Fin g) (Fin h) ℚ)
    (Q : Sym2 (Fin g) → ℚ) :
    (1 / 2 : ℚ) • shiftQuad (quadWeight Q)
      (Sum.elim (fun p : Fin f × Fin g => A p.1 p.2) fun p : Fin g × Fin h => B p.1 p.2)
      (Sum.elim (fun p => Sum.inl p.2) fun p => Sum.inr p.1)
      (Sum.elim (fun p => Sum.inl p.1) fun p => Sum.inr p.2) =
      (∑ m : Fin f, ∑ j : Fin h, (A * B) m j • strut ℚ (Sum.inl m) (Sum.inr j)) +
      recolour ℚ Sum.inl (strutsOfMatrix ℚ (A * JacobiSeries.halfWeight Q * A.transpose)) := by
  classical
  have h2 : ∑ m : Fin f, ∑ i : Fin g, ∑ m' : Fin f, ∑ i' : Fin g,
      (A m i * A m' i' * Q s(i, i')) •
        strut ℚ (Sum.inl m : Fin f ⊕ Fin h) (Sum.inl m') =
      (2 : ℚ) • recolour ℚ Sum.inl
        (strutsOfMatrix ℚ (A * JacobiSeries.halfWeight Q * A.transpose)) := by
    simp only [strutsOfMatrix, map_sum, map_smul, recolour_strut, Finset.smul_sum, smul_smul,
      JacobiSeries.halfWeight, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Finset.mul_sum, Finset.sum_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_comm.trans ?_
    refine Finset.sum_congr rfl fun m' _ => Finset.sum_comm.trans ?_
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      congrArg (· • _) ?_
    simp
    ring
  have h1 : ∑ m : Fin f, ∑ i : Fin g, ∑ i' : Fin g, ∑ j : Fin h,
      (A m i * B i' j * if i = i' then 1 else 0) • strut ℚ (Sum.inl m : Fin f ⊕ Fin h) (Sum.inr j) =
      ∑ m : Fin f, ∑ j : Fin h, (A * B) m j • strut ℚ (Sum.inl m) (Sum.inr j) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Matrix.mul_apply, Finset.sum_smul]
    refine Eq.trans ?_ Finset.sum_comm
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i (by intros; simp [Ne.symm, *]) (by simp)]
    simp
  have h3 : ∑ i' : Fin g, ∑ j : Fin h, ∑ m : Fin f, ∑ i : Fin g,
      (B i' j * A m i * if i' = i then 1 else 0) • strut ℚ (Sum.inr j : Fin f ⊕ Fin h) (Sum.inl m) =
      ∑ m : Fin f, ∑ j : Fin h, (A * B) m j • strut ℚ (Sum.inl m) (Sum.inr j) := by
    rw [← h1]
    refine Finset.sum_comm_cycle.trans (Finset.sum_congr rfl fun m _ => ?_)
    refine Finset.sum_comm_cycle.trans
      (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ =>
        Finset.sum_congr rfl fun j _ => congrArg₂ (· • ·) ?_ (strut_comm _ _))
    rw [mul_comm (B i' j)]
    simp only [eq_comm]
  simp only [shiftQuad, Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_add_distrib,
    quadWeight, Pi.add_apply, Function.comp_apply, Sym2.map_mk, Sum.swap_inl, Sum.swap_inr,
    rightWeight_inr, rightWeight_inl, rightWeight_inl', crossWeight_mk, Sum.elim_inl, Sum.elim_inr,
    Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, if_false, add_zero, zero_add, mul_zero, zero_smul,
    Finset.sum_const_zero]
  rw [h1, h2, h3]
  module

/-- **Two exponentials of struts compose to one:** with struts between bottom colours beside those
from bottom to top, the top-to-bottom matrices multiply and the middle struts are carried to the
bottom. -/
theorem comp_shiftExp (A : Matrix (Fin f) (Fin g) ℚ) (A' : Matrix (Fin f) (Fin f) ℚ)
    (B : Matrix (Fin g) (Fin h) ℚ) (B' : Matrix (Fin g) (Fin g) ℚ) (hB' : B'.IsSymm)
    (hx : expLink A * JacobiSeries.recolour ℚ Sum.inr (JacobiSeries.expStruts ℚ A') ∈
      topSubstantial ℚ g f)
    (hy : expLink B * JacobiSeries.recolour ℚ Sum.inr (JacobiSeries.expStruts ℚ B') ∈
      topSubstantial ℚ h g) :
    (comp ⟨_, hx⟩ ⟨_, hy⟩).1 = expLink (A * B) *
      JacobiSeries.recolour ℚ Sum.inr (JacobiSeries.expStruts ℚ (A' + A * B' * A.transpose)) := by
  classical
  set r : Fin f × Fin g ⊕ Fin g × Fin h → ℚ :=
    Sum.elim (fun p => A p.1 p.2) fun p => B p.1 p.2
  set a : Fin f × Fin g ⊕ Fin g × Fin h → Fin g ⊕ Fin g :=
    Sum.elim (fun p => Sum.inl p.2) fun p => Sum.inr p.1
  set c : Fin f × Fin g ⊕ Fin g × Fin h → Fin f ⊕ Fin h :=
    Sum.elim (fun p => Sum.inl p.1) fun p => Sum.inr p.2
  have hsym : ∀ i j, B' j i = B' i j := hB'.apply
  let Q : Sym2 (Fin g) → ℚ := Sym2.lift ⟨fun i j => 2 * B' i j, fun i j => by
    simp only [hsym i j]⟩
  have hQ : JacobiSeries.halfWeight Q = B' := by
    ext i j
    simp [JacobiSeries.halfWeight, Q]
  set X := JacobiSeries.recolour ℚ Sum.swap
    (expLink A * JacobiSeries.recolour ℚ Sum.inr (JacobiSeries.expStruts ℚ A')) with hXdef
  have hX : X ∈ JacobiSeries.substantial ℚ (Set.range Sum.inr) :=
    JacobiSeries.recolour_mem_substantial Sum.swap
      (by rintro (u | u) ⟨b, hb⟩ <;> simp at hb ⊢) hx
  have hE : JacobiSeries.recolour ℚ (pairingInl (C' := Fin h))
        (JacobiSeries.recolour ℚ Sum.swap (expLink A)) *
      JacobiSeries.recolour ℚ (pairingInr (C := Fin f)) (expLink B) =
      JacobiSeries.shiftExp r a c := by
    rw [expLink, expLink, JacobiSeries.recolour_recolour_apply, JacobiSeries.shiftExp,
      JacobiSeries.shiftExp, JacobiSeries.shiftExp, JacobiSeries.recolour_exp_ofHomogeneous,
      JacobiSeries.recolour_exp_ofHomogeneous, ← GradedCompletion.exp_add
        (by rw [GradedCompletion.component_ofHomogeneous, if_neg Nat.zero_ne_one])
        (by rw [GradedCompletion.component_ofHomogeneous, if_neg Nat.zero_ne_one])
        (Commute.all _ _), ← map_add]
    refine congrArg _ (congrArg _ (Subtype.ext ?_))
    simp [shiftStruts, map_sum, recolour_strut, Fintype.sum_sum_type, pairingInl, pairingInr,
      r, a, c, strut_comm (Sum.inl _) (Sum.inr _)]
  have hS : JacobiSeries.recolour ℚ Sum.swap
      (JacobiSeries.shiftQuadExp (quadWeight Q) r a c) =
      expLink (A * B) * JacobiSeries.recolour ℚ Sum.inr
        (JacobiSeries.expStruts ℚ (A * B' * A.transpose)) := by
    rw [JacobiSeries.shiftQuadExp, expLink, JacobiSeries.shiftExp, JacobiSeries.expStruts,
      JacobiSeries.recolour_exp_ofHomogeneous, JacobiSeries.recolour_exp_ofHomogeneous,
      ← GradedCompletion.exp_add
        (by rw [GradedCompletion.component_ofHomogeneous, if_neg Nat.zero_ne_one])
        (by rw [GradedCompletion.component_ofHomogeneous, if_neg Nat.zero_ne_one])
        (Commute.all _ _), ← map_add]
    refine congrArg _ (congrArg _ (Subtype.ext ?_))
    simp only [Algebra.algebraMap_self, RingHom.id_apply, r, a, c, shiftQuad_pairing, hQ]
    simp [shiftStruts, map_sum, recolour_strut, recolour_recolour_apply, Fintype.sum_prod_type,
      strutsOfMatrix]
  have hw : JacobiSeries.wick (C := Fin f ⊕ Fin h) (quadWeight Q) 1 = 1 := by
    refine GradedCompletion.ext fun n => ?_
    have h1 : (1 : JacobiSeries ℚ ((Fin f ⊕ Fin h) ⊕ (Fin g ⊕ Fin g))) ∈
        JacobiSeries.substantial ℚ (Set.range Sum.inr) := JacobiSeries.one_mem_substantial _
    have ht : JacobiSeries.truncation
        (1 : JacobiSeries ℚ ((Fin f ⊕ Fin h) ⊕ (Fin g ⊕ Fin g))) (4 * n + 1) = 1 := by
      simp [JacobiSeries.truncation, GradedCompletion.component_one]
    rw [JacobiSeries.component_wick _ h1 (Nat.lt_succ_self (4 * n)), ht, DiagramSpace.wick_apply,
      ← map_one (recolour ℚ (Sum.inl : Fin f ⊕ Fin h → _ ⊕ (Fin g ⊕ Fin g))), glueExp_recolour,
      show (fun z : Sym2 (Fin f ⊕ Fin h) => rightWeight (quadWeight Q) (z.map Sum.inl)) = 0 from
        funext fun z => by induction z using Sym2.ind with | _ u v => simp,
      glueExp_zero, keepLeft_recolour_inl, GradedCompletion.component_one]
    split_ifs with hn
    · subst hn
      exact degreeProj_eq_self SetLike.GradedOne.one_mem
    · exact degreeProj_eq_zero (Ne.symm hn) SetLike.GradedOne.one_mem
  have hpi : JacobiSeries.recolour ℚ (pairingInl (C' := Fin h)) X *
      JacobiSeries.recolour ℚ (pairingInr (C := Fin f)) (expLink B) =
      JacobiSeries.recolour ℚ Sum.inl
        (JacobiSeries.recolour ℚ Sum.inl (JacobiSeries.expStruts ℚ A')) *
        (JacobiSeries.shiftExp r a c * 1) := by
    rw [mul_one, ← hE, hXdef, map_mul, map_mul, JacobiSeries.recolour_recolour_apply,
      JacobiSeries.recolour_recolour_apply, JacobiSeries.recolour_recolour_apply,
      JacobiSeries.recolour_recolour_apply]
    rw [mul_comm (JacobiSeries.recolour ℚ _ (expLink A)), mul_assoc]
    rfl
  change JacobiSeries.recolour ℚ Sum.swap (JacobiSeries.pairing ℚ (Fin f) (Fin h) (Fin g) X
    (expLink B * JacobiSeries.recolour ℚ Sum.inr (JacobiSeries.expStruts ℚ B'))) = _
  rw [← hQ, mul_comm (expLink B),
    JacobiSeries.pairing_expQuad_mul Q hX (expLink_mem_substantial B), hpi,
    JacobiSeries.wick_recolour_inl_mul _ _ (JacobiSeries.mul_mem_substantial
      (JacobiSeries.shiftExp_mem_substantial r a c) (JacobiSeries.one_mem_substantial _)),
    JacobiSeries.wick_shiftExp_mul _ r a c (JacobiSeries.one_mem_substantial _), map_one, hw,
    mul_one, map_mul, hS, JacobiSeries.recolour_recolour_apply, hQ, JacobiSeries.expStruts_add,
    map_mul, mul_left_comm]
  rfl

end TsA

end FiniteTypeFoundations

end
