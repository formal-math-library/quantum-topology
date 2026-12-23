/-
Homotopy equivalence of A-infinity modules is an equivalence relation.
-/
import Canon.Lemmas.BorderedFloer.ModuleCategory.SplitSum
import Mathlib.Algebra.CharP.Two

/-!
# The homotopy category of A∞ modules

Morphisms of strictly unital A∞ modules over a differential algebra compose, homotopy is an
equivalence relation compatible with composition, and so homotopy equivalence is an equivalence
relation.

## Main results

* `BorderedFloer.AInfinityModule.boundary_composite`: the Leibniz rule for the boundary.
* `BorderedFloer.AInfinityModule.IsMorphism.composite`: composites of morphisms are morphisms.
* `BorderedFloer.AInfinityModule.IsHomotopyEquivalent.trans`: transitivity.
* `BorderedFloer.AInfinityModule.IsHomotopyEquivalent.of_equiv`: relabelled generators.
-/

open FurtherNotions

namespace BorderedFloer

namespace AInfinityModule

variable {A : Type*} [Ring A] [Algebra (ZMod 2) A] {I : Type*} [Fintype I] [DecidableEq I]
  {D : GroundedDGA A I} {M M' M'' M''' : AInfinityModule D}

/-- A map given on generators is its own negative over the field with two elements. -/
theorem matrix_add_self {G G' : Type*} (m : G → G' →₀ ZMod 2) : m + m = 0 :=
  ZModModule.add_self m

/-- The unit acts as the identity. -/
theorem op_one_eq (M : AInfinityModule D) : M.op [1] = rowOne :=
  funext M.op_one

/-- The boundary of a sum. -/
theorem boundary_add (f g : List A → M.Gen → M'.Gen →₀ ZMod 2) (as : List A) :
    boundary M M' (f + g) as = boundary M M' f as + boundary M M' g as := by
  simp only [boundary, splitSum_add_left, splitSum_add_right, algebraTerms_add]
  abel

/-- The boundary of zero. -/
theorem boundary_zero (as : List A) :
    boundary M M' (0 : List A → M.Gen → M'.Gen →₀ ZMod 2) as = 0 := by
  simp [boundary, splitSum_eq_sum, algebraTerms]

/-- The boundary is a derivation for composition. -/
theorem boundary_composite (f : List A → M.Gen → M'.Gen →₀ ZMod 2)
    (g : List A → M'.Gen → M''.Gen →₀ ZMod 2) (as : List A) :
    boundary M M'' (composite f g) as =
      composite (boundary M M' f) g as + composite f (boundary M' M'' g) as := by
  have hb : ∀ (N N' : AInfinityModule D) (h : List A → N.Gen → N'.Gen →₀ ZMod 2),
      boundary N N' h = splitSum h N'.op + splitSum N.op h + algebraTerms D h := fun _ _ _ => rfl
  simp only [composite, hb, Pi.add_apply, algebraTerms_splitSum, splitSum_add_left,
    splitSum_add_right, splitSum_assoc]
  have h := matrix_add_self (splitSum f (splitSum M'.op g) as)
  calc _ = splitSum f (splitSum g M''.op) as + splitSum M.op (splitSum f g) as +
        (splitSum (algebraTerms D f) g as + splitSum f (algebraTerms D g) as) +
          (splitSum f (splitSum M'.op g) as + splitSum f (splitSum M'.op g) as) := by
        rw [h, add_zero]
    _ = _ := by abel

/-- A composite of morphisms is a morphism. -/
theorem IsMorphism.composite {f : List A → M.Gen → M'.Gen →₀ ZMod 2}
    {g : List A → M'.Gen → M''.Gen →₀ ZMod 2} (hf : IsMorphism M M' f)
    (hg : IsMorphism M' M'' g) : IsMorphism M M'' (composite f g) where
  balanced := hf.balanced.splitSum hg.balanced
  vanishesOnOne := hf.vanishesOnOne.splitSum hg.vanishesOnOne
  boundary_eq_zero as := by
    have h₁ : boundary M M' f = 0 := funext hf.boundary_eq_zero
    have h₂ : boundary M' M'' g = 0 := funext hg.boundary_eq_zero
    rw [boundary_composite, h₁, h₂]
    simp [AInfinityModule.composite, splitSum_zero_left, splitSum_zero_right]

/-- Without inputs the identity is that of the generators. -/
theorem identity_nil (M : AInfinityModule D) : identity M [] = rowOne :=
  rfl

/-- The identity vanishes on non-empty lists. -/
theorem identity_of_ne_nil (M : AInfinityModule D) {as : List A} (h : as ≠ []) :
    identity M as = 0 := by
  cases as with
  | nil => exact absurd rfl h
  | cons a t => rfl

/-- The identity is a unit on the left. -/
theorem identity_composite {G : Type*} (f : List A → M.Gen → G →₀ ZMod 2) (as : List A) :
    splitSum (identity M) f as = f as := by
  rw [splitSum_eq_nil_mul _ _ fun _ => identity_of_ne_nil M, identity_nil, rowOne_rowMul]

/-- The identity is a unit on the right. -/
theorem composite_identity {G : Type*} (f : List A → G → M.Gen →₀ ZMod 2) (as : List A) :
    splitSum f (identity M) as = f as := by
  rw [splitSum_eq_mul_nil _ _ fun _ => identity_of_ne_nil M, identity_nil, rowMul_rowOne]

/-- The identity is a morphism. -/
theorem isMorphism_identity (M : AInfinityModule D) : IsMorphism M M (identity M) := by
  refine ⟨isBalanced_of_nil D (fun _ => identity_of_ne_nil M) fun x y h => ?_, fun as h => ?_,
    fun as => ?_⟩
  · by_contra e
    exact h (Finsupp.single_eq_of_ne fun hxy => e (congrArg _ hxy.symm))
  · exact identity_of_ne_nil M (List.ne_nil_of_mem h)
  · rw [boundary, identity_composite, composite_identity,
      algebraTerms_eq_zero D fun _ => identity_of_ne_nil M, add_zero, matrix_add_self]

/-- Homotopy is reflexive. -/
theorem IsHomotopic.refl (f : List A → M.Gen → M'.Gen →₀ ZMod 2) : IsHomotopic M M' f f :=
  ⟨0, isBalanced_zero D _ _, fun _ _ => rfl, fun as => by rw [boundary_zero, sub_self]⟩

/-- Homotopy is symmetric. -/
theorem IsHomotopic.symm {f g : List A → M.Gen → M'.Gen →₀ ZMod 2}
    (h : IsHomotopic M M' f g) : IsHomotopic M M' g f := by
  obtain ⟨k, hb, hv, e⟩ := h
  refine ⟨k, hb, hv, fun as => ?_⟩
  rw [← e as, ← neg_sub, ZModModule.neg_eq_self]

/-- Homotopy is transitive. -/
theorem IsHomotopic.trans {f g l : List A → M.Gen → M'.Gen →₀ ZMod 2}
    (h : IsHomotopic M M' f g) (h' : IsHomotopic M M' g l) : IsHomotopic M M' f l := by
  obtain ⟨k, hb, hv, e⟩ := h
  obtain ⟨k', hb', hv', e'⟩ := h'
  refine ⟨k + k', hb.add_family D hb', fun as ha => ?_, fun as => ?_⟩
  · rw [Pi.add_apply, hv as ha, hv' as ha, add_zero]
  · rw [boundary_add, ← e as, ← e' as]
    abel

/-- Composing with a morphism in front keeps homotopy. -/
theorem IsHomotopic.composite_left {f : List A → M.Gen → M'.Gen →₀ ZMod 2}
    {g g' : List A → M'.Gen → M''.Gen →₀ ZMod 2} (hf : IsMorphism M M' f)
    (h : IsHomotopic M' M'' g g') : IsHomotopic M M'' (composite f g) (composite f g') := by
  obtain ⟨k, hb, hv, e⟩ := h
  refine ⟨composite f k, hf.balanced.splitSum hb, hf.vanishesOnOne.splitSum hv, fun as => ?_⟩
  have h₁ : boundary M M' f = 0 := funext hf.boundary_eq_zero
  have h₂ : g = boundary M' M'' k + g' := funext fun l => eq_add_of_sub_eq (e l)
  rw [boundary_composite, h₁, h₂]
  simp [AInfinityModule.composite, splitSum_zero_left, splitSum_add_right]

/-- Composing with a morphism behind keeps homotopy. -/
theorem IsHomotopic.composite_right {f f' : List A → M.Gen → M'.Gen →₀ ZMod 2}
    {g : List A → M'.Gen → M''.Gen →₀ ZMod 2} (h : IsHomotopic M M' f f')
    (hg : IsMorphism M' M'' g) : IsHomotopic M M'' (composite f g) (composite f' g) := by
  obtain ⟨k, hb, hv, e⟩ := h
  refine ⟨composite k g, hb.splitSum hg.balanced, hv.splitSum hg.vanishesOnOne, fun as => ?_⟩
  have h₁ : boundary M' M'' g = 0 := funext hg.boundary_eq_zero
  have h₂ : f = boundary M M' k + f' := funext fun l => eq_add_of_sub_eq (e l)
  rw [boundary_composite, h₁, h₂]
  simp [AInfinityModule.composite, splitSum_zero_right, splitSum_add_left]

/-- Homotopy equivalence is reflexive. -/
theorem IsHomotopyEquivalent.refl (M : AInfinityModule D) : M.IsHomotopyEquivalent M := by
  have e : composite (identity M) (identity M) = identity M := funext (identity_composite _)
  exact ⟨identity M, identity M, isMorphism_identity M, isMorphism_identity M,
    e.symm ▸ IsHomotopic.refl _, e.symm ▸ IsHomotopic.refl _⟩

/-- Homotopy equivalence is symmetric. -/
theorem IsHomotopyEquivalent.symm (h : M.IsHomotopyEquivalent M') : M'.IsHomotopyEquivalent M :=
  let ⟨f, g, hf, hg, e, e'⟩ := h
  ⟨g, f, hg, hf, e', e⟩

/-- Homotopy equivalence is transitive. -/
theorem IsHomotopyEquivalent.trans (h : M.IsHomotopyEquivalent M')
    (h' : M'.IsHomotopyEquivalent M'') : M.IsHomotopyEquivalent M'' := by
  obtain ⟨f, g, hf, hg, e, e'⟩ := h
  obtain ⟨f', g', hf', hg', d, d'⟩ := h'
  refine ⟨composite f f', composite g' g, hf.composite hf', hg'.composite hg, ?_, ?_⟩
  · have h₁ : composite (composite f f') (composite g' g) =
        composite f (composite (composite f' g') g) :=
      funext fun as => (splitSum_assoc _ _ _ as).trans
        (congrArg (fun k => splitSum f k as) (funext fun l => (splitSum_assoc _ _ _ l).symm))
    have h₂ : composite f (composite (identity M') g) = composite f g :=
      congrArg (composite f) (funext (identity_composite g))
    rw [h₁]
    exact (((d.composite_right hg).composite_left hf).trans (h₂ ▸ IsHomotopic.refl _)).trans e
  · have h₁ : composite (composite g' g) (composite f f') =
        composite g' (composite (composite g f) f') :=
      funext fun as => (splitSum_assoc _ _ _ as).trans
        (congrArg (fun k => splitSum g' k as) (funext fun l => (splitSum_assoc _ _ _ l).symm))
    have h₂ : composite g' (composite (identity M') f') = composite g' f' :=
      congrArg (composite g') (funext (identity_composite f'))
    rw [h₁]
    exact (((e'.composite_right hf').composite_left hg').trans (h₂ ▸ IsHomotopic.refl _)).trans d'

/-- Modules that differ by the names of their generators only are homotopy equivalent. -/
theorem IsHomotopyEquivalent.of_equiv (e : M.Gen ≃ M'.Gen) (hi : ∀ x, M'.idem (e x) = M.idem x)
    (ho : ∀ as x y, M'.op as (e x) (e y) = M.op as x y) : M.IsHomotopyEquivalent M' := by
  classical
  let f : List A → M.Gen → M'.Gen →₀ ZMod 2 := fun as =>
    if as = [] then fun x => Finsupp.single (e x) 1 else 0
  let g : List A → M'.Gen → M.Gen →₀ ZMod 2 := fun as =>
    if as = [] then fun y => Finsupp.single (e.symm y) 1 else 0
  have hf : ∀ as ≠ [], f as = 0 := fun as h => if_neg h
  have hg : ∀ as ≠ [], g as = 0 := fun as h => if_neg h
  have hf₀ : f [] = fun x => Finsupp.single (e x) 1 := if_pos rfl
  have hg₀ : g [] = fun y => Finsupp.single (e.symm y) 1 := if_pos rfl
  have hfg₀ : rowMul (f []) (g []) = rowOne := funext fun x => by simp [hf₀, hg₀, rowMul, rowOne]
  have hgf₀ : rowMul (g []) (f []) = rowOne := funext fun x => by simp [hf₀, hg₀, rowMul, rowOne]
  have bf : IsBalanced D M.idem M'.idem f := isBalanced_of_nil D hf fun x y h => by
    rw [hf₀, Finsupp.single_apply_ne_zero] at h
    rw [h.1, hi]
  have bg : IsBalanced D M'.idem M.idem g := isBalanced_of_nil D hg fun x y h => by
    rw [hg₀, Finsupp.single_apply_ne_zero] at h
    rw [h.1, ← hi, e.apply_symm_apply]
  have hop : ∀ as, rowMul (f []) (M'.op as) = rowMul (M.op as) (f []) := fun as => by
    ext x y
    obtain ⟨z, rfl⟩ := e.surjective y
    rw [hf₀, rowMul, Finsupp.linearCombination_single, one_smul, ho, rowMul_apply, Finsupp.sum,
      Finset.sum_eq_single z]
    · simp
    · intro w _ hw
      simp [e.injective.ne hw]
    · intro h
      rw [Finsupp.notMem_support_iff.1 h, zero_mul]
  have df : ∀ as, boundary M M' f as = 0 := fun as => by
    rw [boundary, algebraTerms_eq_zero D hf, splitSum_eq_nil_mul _ _ hf,
      splitSum_eq_mul_nil _ _ hf, add_zero, hop, matrix_add_self]
  have dg : ∀ as, boundary M' M g as = 0 := fun as => by
    rw [boundary, algebraTerms_eq_zero D hg, splitSum_eq_nil_mul _ _ hg,
      splitSum_eq_mul_nil _ _ hg, add_zero]
    have h : rowMul (M'.op as) (g []) = rowMul (g []) (M.op as) :=
      calc _ = rowMul (rowMul (rowMul (g []) (f [])) (M'.op as)) (g []) := by
            rw [hgf₀, rowOne_rowMul]
        _ = _ := by
            rw [rowMul_assoc (g []), hop, rowMul_assoc, rowMul_assoc, hfg₀, rowMul_rowOne]
    rw [h, matrix_add_self]
  have hfg : composite f g = identity M := funext fun as => by
    rw [composite, splitSum_eq_nil_mul _ _ hf]
    rcases eq_or_ne as [] with rfl | h
    · exact hfg₀
    · rw [hg as h, rowMul_zero, identity_of_ne_nil M h]
  have hgf : composite g f = identity M' := funext fun as => by
    rw [composite, splitSum_eq_nil_mul _ _ hg]
    rcases eq_or_ne as [] with rfl | h
    · exact hgf₀
    · rw [hf as h, rowMul_zero, identity_of_ne_nil M' h]
  exact ⟨f, g, ⟨bf, fun as h => hf as (List.ne_nil_of_mem h), df⟩,
    ⟨bg, fun as h => hg as (List.ne_nil_of_mem h), dg⟩, hfg ▸ IsHomotopic.refl _,
    hgf ▸ IsHomotopic.refl _⟩

end AInfinityModule

end BorderedFloer
