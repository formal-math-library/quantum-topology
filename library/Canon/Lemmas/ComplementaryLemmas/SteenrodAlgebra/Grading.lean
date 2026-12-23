import Canon.AlgebraicTopology.SteenrodAlgebra.Subalgebra
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# The grading of the Steenrod algebra

For every prime `p` the mod `p` Steenrod algebra is graded by the degrees of products of Steenrod
operations: the Adem relations are homogeneous. The augmentation vanishes in positive degrees.
-/

open DirectSum

noncomputable section

namespace ComplementaryLemmas.SteenrodGrading

open SteenrodAlgebra

variable (p : ℕ) [Fact p.Prime]

/-- The quotient map from the free algebra on the Steenrod operations. -/
abbrev mk : FreeAlgebra (ZMod p) Generator →ₐ[ZMod p] SteenrodAlgebra p :=
  RingQuot.mkAlgHom (ZMod p) (AdemRel p)

instance gradedMonoid : SetLike.GradedMonoid (homogeneous p) where
  one_mem := Submodule.subset_span ⟨[], rfl, map_one _⟩
  mul_mem i j a b ha hb := by
    have h : homogeneous p i * homogeneous p j ≤ homogeneous p (i + j) := by
      rw [homogeneous, homogeneous, Submodule.span_mul_span, Submodule.span_le]
      rintro _ ⟨_, ⟨l, rfl, rfl⟩, _, ⟨l', rfl, rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨l ++ l', by simp, by simp⟩
    exact h (Submodule.mul_mem_mul ha hb)

/-- A Steenrod operation as an element of its degree. -/
def generator (g : Generator) : homogeneous p (g.degree p) :=
  ⟨mk p (FreeAlgebra.ι _ g), Submodule.subset_span ⟨[g], by simp, by simp⟩⟩

/-- The map from the free algebra that sends each Steenrod operation to its degree. -/
def freeToDegrees : FreeAlgebra (ZMod p) Generator →ₐ[ZMod p] ⨁ n, homogeneous p n :=
  FreeAlgebra.lift (ZMod p) fun g => of (fun n => homogeneous p n) _ (generator p g)

variable {p}

/-- The word `w` is homogeneous of degree `n`. -/
def IsWeighted (n : ℕ) (w : FreeAlgebra (ZMod p) Generator) : Prop :=
  ∃ a : homogeneous p n, mk p w = a ∧ freeToDegrees p w = of (fun n => homogeneous p n) n a

theorem isWeighted_ι (g : Generator) : IsWeighted (g.degree p) (FreeAlgebra.ι (ZMod p) g) :=
  ⟨generator p g, rfl, FreeAlgebra.lift_ι_apply _ _⟩

theorem isWeighted_one : IsWeighted 0 (1 : FreeAlgebra (ZMod p) Generator) :=
  ⟨1, map_one _, map_one _⟩

theorem IsWeighted.mul {n m : ℕ} {u v : FreeAlgebra (ZMod p) Generator} (hu : IsWeighted n u)
    (hv : IsWeighted m v) : IsWeighted (n + m) (u * v) := by
  obtain ⟨a, ha, ha'⟩ := hu
  obtain ⟨b, hb, hb'⟩ := hv
  exact ⟨⟨a * b, SetLike.mul_mem_graded a.2 b.2⟩, by rw [map_mul, ha, hb],
    by rw [map_mul, ha', hb', of_mul_of]; rfl⟩

theorem isWeighted_zero (n : ℕ) : IsWeighted n (0 : FreeAlgebra (ZMod p) Generator) :=
  ⟨0, map_zero _, by rw [map_zero, map_zero]⟩

theorem IsWeighted.add {n : ℕ} {u v : FreeAlgebra (ZMod p) Generator} (hu : IsWeighted n u)
    (hv : IsWeighted n v) : IsWeighted n (u + v) := by
  obtain ⟨a, ha, ha'⟩ := hu
  obtain ⟨b, hb, hb'⟩ := hv
  exact ⟨a + b, by rw [map_add, ha, hb]; rfl, by rw [map_add, ha', hb', map_add]⟩

theorem IsWeighted.smul {n : ℕ} (c : ZMod p) {u : FreeAlgebra (ZMod p) Generator}
    (hu : IsWeighted n u) : IsWeighted n (c • u) := by
  obtain ⟨a, ha, ha'⟩ := hu
  refine ⟨c • a, by rw [map_smul, ha]; rfl, ?_⟩
  rw [map_smul, ha']
  exact ((DirectSum.lof (ZMod p) ℕ (fun n => homogeneous p n) n).map_smul c a).symm

theorem isWeighted_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (u : ι → FreeAlgebra (ZMod p) Generator) (hu : ∀ i ∈ s, IsWeighted n (u i)) :
    IsWeighted n (∑ i ∈ s, u i) :=
  Finset.sum_induction _ _ (fun _ _ => IsWeighted.add) (isWeighted_zero n) hu

theorem IsWeighted.congr {n m : ℕ} {u : FreeAlgebra (ZMod p) Generator} (hu : IsWeighted n u)
    (h : n = m) : IsWeighted m u := h ▸ hu

/-- Related words of the same degree have the same image. -/
theorem IsWeighted.eq {n : ℕ} {x y : FreeAlgebra (ZMod p) Generator} (hx : IsWeighted n x)
    (hy : IsWeighted n y) (h : AdemRel p x y) : freeToDegrees p x = freeToDegrees p y := by
  obtain ⟨a, ha, ha'⟩ := hx
  obtain ⟨b, hb, hb'⟩ := hy
  obtain rfl : a = b := Subtype.ext (ha.symm.trans ((RingQuot.mkAlgHom_rel (ZMod p) h).trans hb))
  exact ha'.trans hb'.symm

theorem isWeighted_prod : ∀ l : List Generator,
    IsWeighted (l.map (Generator.degree p)).sum (l.map (FreeAlgebra.ι (ZMod p))).prod
  | [] => isWeighted_one
  | g :: l => by
    rw [List.map_cons, List.map_cons, List.sum_cons, List.prod_cons]
    exact (isWeighted_ι g).mul (isWeighted_prod l)

theorem freeToDegrees_rel ⦃x y : FreeAlgebra (ZMod p) Generator⦄ (h : AdemRel p x y) :
    freeToDegrees p x = freeToDegrees p y := by
  have hP (i : ℕ) := isWeighted_ι (p := p) (.power i)
  have hβ := isWeighted_ι (p := p) .bockstein
  cases h with
  | power_zero => exact ((hP 0).congr (by simp [Generator.degree])).eq isWeighted_one .power_zero
  | bockstein_two h =>
    subst h
    exact hβ.eq (hP 1) (.bockstein_two rfl)
  | adem_two a b h ha hab =>
    subst h
    refine ((hP a).mul (hP b)).eq (isWeighted_sum _ _ fun j hj => .smul _ ?_)
      (.adem_two a b rfl ha hab)
    have := Finset.mem_range.1 hj
    exact ((hP _).mul (hP j)).congr (by simp only [Generator.degree, if_true]; omega)
  | bockstein_sq h => exact (hβ.mul hβ).eq (isWeighted_zero _) (.bockstein_sq h)
  | adem_odd a b h ha hab =>
    refine ((hP a).mul (hP b)).eq (isWeighted_sum _ _ fun j hj => .smul _ ?_)
      (.adem_odd a b h ha hab)
    have := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)).trans (Nat.div_le_self a p)
    refine ((hP _).mul (hP j)).congr ?_
    simp only [Generator.degree, if_neg h]
    rw [← mul_add, ← mul_add]
    congr 1
    omega
  | adem_odd_bockstein a b h ha hab =>
    have key (i : ℕ) (hi : i ≤ a) : Generator.degree p (.power (a + b - i)) +
        Generator.degree p (.power i) = Generator.degree p (.power a) +
          Generator.degree p (.power b) := by
      simp only [Generator.degree, if_neg h]
      rw [← mul_add, ← mul_add]
      congr 1
      omega
    refine (((hP a).mul hβ).mul (hP b)).eq ((isWeighted_sum _ _ fun i hi => .smul _ ?_).add
      (isWeighted_sum _ _ fun i hi => .smul _ ?_)) (.adem_odd_bockstein a b h ha hab)
    · have := key i ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)).trans (Nat.div_le_self a p))
      exact ((hβ.mul (hP _)).mul (hP i)).congr (by omega)
    · have hp : a - 1 ≤ p * (a - 1) := Nat.le_mul_of_pos_left _ (Fact.out : p.Prime).pos
      rw [Nat.mul_sub, mul_one] at hp
      have hpa := Nat.le_mul_of_pos_right p ha
      have := key i ((Finset.mem_range.1 hi).le.trans (Nat.div_le_of_le_mul (by omega)))
      exact (((hP _).mul hβ).mul (hP i)).congr (by omega)

variable (p)

/-- The map from the Steenrod algebra to the direct sum of its degrees. -/
def toDegrees : SteenrodAlgebra p →ₐ[ZMod p] ⨁ n, homogeneous p n :=
  RingQuot.liftAlgHom (ZMod p) ⟨freeToDegrees p, freeToDegrees_rel⟩

theorem toDegrees_mk (w : FreeAlgebra (ZMod p) Generator) :
    toDegrees p (mk p w) = freeToDegrees p w :=
  RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _

/-- The grading of the mod `p` Steenrod algebra. -/
instance gradedAlgebra : GradedAlgebra (homogeneous p) :=
  GradedAlgebra.ofAlgHom _ (toDegrees p)
    (RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun g => by
      change DirectSum.coeAlgHom (homogeneous p) (toDegrees p (mk p (FreeAlgebra.ι _ g))) = _
      rw [toDegrees_mk, freeToDegrees, FreeAlgebra.lift_ι_apply, DirectSum.coeAlgHom_of]
      rfl)))
    fun n ⟨x, hx⟩ => by
      change toDegrees p x = _
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨l, rfl, rfl⟩ := hx
        obtain ⟨a, ha, ha'⟩ := isWeighted_prod (p := p) l
        rw [toDegrees_mk, ha']
        exact congrArg _ (Subtype.ext ha.symm)
      | zero => exact (map_zero _).trans (map_zero _).symm
      | add x y hx hy hx' hy' => rw [map_add, hx', hy', ← map_add]; rfl
      | smul c x hx hx' =>
        rw [map_smul, hx']
        exact ((lof (ZMod p) ℕ (fun n => homogeneous p n) n).map_smul c ⟨x, hx⟩).symm

/-- The augmentation vanishes in positive degrees. -/
theorem augmentation_eq_zero {n : ℕ} {a : SteenrodAlgebra p} (hn : 0 < n)
    (ha : a ∈ homogeneous p n) : augmentation p a = 0 := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨l, rfl, rfl⟩ := ha
    have h : ∃ g ∈ l, g ≠ .power 0 := by
      by_contra! h
      refine hn.ne' (List.sum_eq_zero fun d hd => ?_)
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hd
      rw [h g hg]
      simp [Generator.degree]
    obtain ⟨g, hg, hg'⟩ := h
    rw [augmentation, RingQuot.liftAlgHom_mkAlgHom_apply, map_list_prod, List.map_map]
    refine List.prod_eq_zero (List.mem_map.2 ⟨g, hg, ?_⟩)
    rw [Function.comp_apply, FreeAlgebra.lift_ι_apply, if_neg hg']
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul c x _ hx => rw [map_smul, hx, smul_zero]

end ComplementaryLemmas.SteenrodGrading
