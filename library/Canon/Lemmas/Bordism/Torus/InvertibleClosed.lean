import Canon.Lemmas.Bordism.Torus.HandleCuts
import Canon.Lemmas.Bordism.Torus.PlaneFunctions
import Canon.Lemmas.Bordism.Torus.ProductCuts
import Canon.Lemmas.HigherCat.TwoFold.Invertible

/-!
# Closed 1-morphisms when the 2-morphisms are invertible

If all 2-morphisms have invertible values, so do the closed 1-morphisms: squaring the second
function gives a 2-morphism from the empty 1-morphism to two copies of a closed 1-morphism, one
of them reversed, so their product is invertible, and hence so is each of them.

## Main results

* `HigherBord.StructuredSubset.exists_pair_cell`: a cell in two disjoint pieces as a pair.
* `HigherBord.StructuredSubset.invHor_cell_of_closed`: closed 1-morphisms.
-/

open Bundle Set Function Filter CategoryTheory Simplicial Opposite TensorCat HigherCat
open HigherCat.TwoFold
open scoped ContDiff Topology

namespace HigherBord

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  {n m a b : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}
  {Z : (symmMonoidalFun (PBordStrGamma F E n (1 + 1)) C).Obj}

namespace StructuredSubset

/-- The components of a tuple of pieces are the pieces. -/
theorem push_segalMorphism_tupleCell (N : Fin m → StructuredSubset F E n V)
    {f : V → Fin (1 + 1) → ℝ} (hf : ContDiff ℝ ∞ f) {I : Cuts a b} (h : ∀ β, (N β).Fits f I)
    (hdisj : Pairwise (Disjoint on fun β => (N β).carrier)) (β : Fin m) :
    (tupleCell N f hf I h hdisj).push (SegalGamma.segalMorphism m β) =
      (N β).cell f hf I (h β) := by
  have hval : ∀ β', (SegalGamma.segalMorphism m β).hom.toFun β'.succ = (0 : Fin 1).succ ↔
      β' = β := fun β' => by
    simp [SegalGamma.segalMorphism, Fin.val_inj]
  refine push_tupleCell N hf h hdisj _ (N β) (h β) (fun v hv _ => ⟨β, (hval β).2 rfl, hv⟩)
    fun β' hβ' v u => ?_
  obtain rfl := (hval β').1 hβ'
  exact ⟨v, u, rfl, rfl, rfl⟩

omit [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  [FiniteDimensional ℝ V] in
/-- The structure of a restriction to an open set is that of the manifold. -/
theorem exists_total_restrict (N : StructuredSubset F E n V) {O : Set V} (hO : IsOpen O)
    (v : (N.restrict O hO).carrier) (u : tangentSpace (N.restrict O hO).carrier (v : V)) :
    ∃ (v₀ : N.carrier) (u₀ : tangentSpace N.carrier (v₀ : V)), (v₀ : V) = v ∧ (u₀ : V) = u ∧
      N.total v₀ u₀ = (N.restrict O hO).total v u := by
  have hu : (u : V) ∈ tangentSpace N.carrier (v : V) := by
    rw [← tangentSpace_inter_of_isOpen (M := N.carrier) hO v.2.2]
    exact u.2
  exact ⟨⟨v, v.2.1⟩, ⟨u, hu⟩, rfl, rfl, (N.total_restrict hO (u' := ⟨u, hu⟩) rfl).symm⟩

/-- A cell whose part over the box lies in two disjoint open sets is the product of its two
pieces. -/
theorem exists_pair_cell (N : StructuredSubset F E n V) {f : V → Fin (1 + 1) → ℝ}
    (hf : ContDiff ℝ ∞ f) {I : Cuts a b} (h : N.Fits f I) {O₀ O₁ : Set V} (hO₀ : IsOpen O₀)
    (hO₁ : IsOpen O₁) (hd : Disjoint O₀ O₁) (h₀ : (N.restrict O₀ hO₀).Fits f I)
    (h₁ : (N.restrict O₁ hO₁).Fits f I)
    (hcover : ∀ v ∈ N.carrier, I.InBox (f v) → v ∈ O₀ ∨ v ∈ O₁) :
    ∃ q : Cell (PBordStrGamma F E n (1 + 1)) 2 a b,
      q.push foldMorphism = N.cell f hf I h ∧
        q.push (SegalGamma.segalMorphism 2 0) = (N.restrict O₀ hO₀).cell f hf I h₀ ∧
        q.push (SegalGamma.segalMorphism 2 1) = (N.restrict O₁ hO₁).cell f hf I h₁ := by
  let P : Fin 2 → StructuredSubset F E n V := ![N.restrict O₀ hO₀, N.restrict O₁ hO₁]
  have hP : ∀ β, (P β).Fits f I := Fin.forall_fin_two.2 ⟨h₀, h₁⟩
  have key : Disjoint (N.carrier ∩ O₀) (N.carrier ∩ O₁) :=
    hd.mono inter_subset_right inter_subset_right
  have hdisj : Pairwise (Disjoint on fun β => (P β).carrier) :=
    show ∀ β β', β ≠ β' → Disjoint (P β).carrier (P β').carrier from
      Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun hne => absurd rfl hne, fun _ => key⟩,
        Fin.forall_fin_two.2 ⟨fun _ => key.symm, fun hne => absurd rfl hne⟩⟩
  refine ⟨tupleCell P f hf I hP hdisj, ?_, push_segalMorphism_tupleCell P hf hP hdisj 0,
    push_segalMorphism_tupleCell P hf hP hdisj 1⟩
  refine push_tupleCell P hf hP hdisj _ N h (fun v hv hv' => ?_)
    (Fin.forall_fin_two.2
        ⟨fun _ => N.exists_total_restrict hO₀, fun _ => N.exists_total_restrict hO₁⟩)
  rcases hcover v hv hv' with hv'' | hv''
  · exact ⟨0, rfl, hv, hv''⟩
  · exact ⟨1, rfl, hv, hv''⟩

/-- Closed 1-morphisms are invertible when all 2-morphisms are: the case where the interval of
the second direction is `[-2, 2]`. -/
theorem invHor_cell_of_closed_aux (hC : IsSymmetricMonoidalComplete C)
    (hvert : ∀ q : Cell (PBordStrGamma F E n (1 + 1)) 1 1 1, InvVert C Z q)
    (N : StructuredSubset F E n V) {f : V → Fin (1 + 1) → ℝ} (hf : ContDiff ℝ ∞ f)
    {I : Cuts 1 0} (h : N.Fits f I) (hl : I.left 1 0 = -2) (hr : I.right 1 0 = 2)
    (hcl : ∀ v ∈ N.carrier, I.InBox (f v) → ¬ I.Zone (f v 0)) :
    InvHor C Z (N.cell f hf I h) := by
  let W : Set (Fin (1 + 1) → ℝ) := {z | I.InBox z → ¬ I.Zone (z 0)}
  have hW : ∀ v ∈ N.carrier, f v ∈ W := hcl
  let J : Cuts 1 1 := Cuts.mk (I 0) (IntSimplex.constPair 0 (-3) (-2) (1 / 2) 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  let J₁ : Cuts 1 0 := Cuts.mk (I 0) (IntSimplex.const 0 0 (1 / 2) 2 (by norm_num))
  have hInI : ∀ x y : ℝ, I.left 0 0 < x ∧ x < I.right 0 (Fin.last _) → -2 < y → y < 2 →
      I.InBox ![x, y] := fun x y hx hy hy' =>
    Fin.forall_fin_two.2 ⟨hx, hl.trans_lt hy, lt_of_lt_of_eq hy' hr.symm⟩
  -- the functions `(s, t²)`
  let φ : (Fin (1 + 1) → ℝ) → Fin (1 + 1) → ℝ := planeMap (fun x _ => x) fun _ y => y ^ 2
  have hφ : ContDiff ℝ ∞ φ := contDiff_planeMap (contDiff_apply ℝ ℝ 0)
    ((contDiff_apply ℝ ℝ 1).pow 2)
  have hJ : I.PlaneFits W univ (fun x _ => x) (fun _ y => y ^ 2) J := by
    have hin : ∀ x y, J.InBox ![x, y ^ 2] → I.InBox ![x, y] := fun x y hb => by
      have h1 : -3 < y ^ 2 ∧ y ^ 2 < 2 := hb 1
      exact hInI x y (hb 0) (by nlinarith [h1.2]) (by nlinarith [h1.2])
    refine ⟨fun x y _ hb => ⟨hin x y hb, mem_univ _⟩, fun x y _ _ j hlo hhi => Or.inl ⟨?_, ?_⟩,
      fun x y hw hb j hlo hhi => absurd ⟨j, hlo, hhi⟩ (hw (hin x y hb))⟩
    · exact deriv_const x _
    · have hy : deriv (fun y' : ℝ => y' ^ 2) y = 2 * y := by
        simp
      rw [hy]
      intro h0
      obtain rfl : y = 0 := by linarith
      obtain rfl | rfl : j = (0 : Fin 2) ∨ j = (1 : Fin 2) := by
        rcases j with ⟨_ | _ | j, hj⟩
        exacts [Or.inl rfl, Or.inr rfl, absurd hj (show ¬ j + 2 < 2 by omega)]
      · have : (0 : ℝ) ^ 2 ≤ -2 := hhi
        norm_num at this
      · have : (1 / 2 : ℝ) ≤ 0 ^ 2 := hlo
        norm_num at this
  have hfJ := h.comp_planeMap hf hφ hW hJ
  have hq := hvert (N.cell _ (hφ.comp hf) J hfJ)
  have htop : J.select (𝟙 _) (SimplexCategory.δ 0) = J₁ := by
    refine Cuts.ext_ends (Fin.forall_fin_two.2 ⟨fun j => rfl, fun j => ?_⟩)
      (Fin.forall_fin_two.2 ⟨fun j => rfl, fun j => ?_⟩) <;>
      obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _ <;> rfl
  have hfJ₁ : N.Fits (φ ∘ f) J₁ := htop ▸ hfJ.select _ _
  -- the bottom is empty, so the top is invertible
  have htop' : InvHor C Z (N.cell _ (hφ.comp hf) J₁ hfJ₁) := by
    have h₁ := invHor_vertFace_of_invVert hC hq 1 0
    rw [Cell.vertFace, Cell.vertFace, N.reindex_cell _ hfJ, N.reindex_cell _ hfJ,
      N.cell_congr (hf' := hφ.comp hf) (hfJ.select _ (SimplexCategory.δ 0)) hfJ₁ rfl htop] at h₁
    refine h₁ (invHor_cell_of_forall_not_inBox hC N _ _ fun v _ hv => ?_)
    have : φ (f v) 1 < -2 := (hv 1).2
    have e : φ (f v) 1 = f v 1 ^ 2 := rfl
    nlinarith [sq_nonneg (f v 1)]
  -- the two halves
  let O₀ : Set V := {v | 0 < f v 1}
  let O₁ : Set V := {v | f v 1 < 0}
  have hf1 : Continuous fun v => f v 1 := ((continuous_apply 1).comp hf.continuous :)
  have hO₀ : IsOpen O₀ := isOpen_lt continuous_const hf1
  have hO₁ : IsOpen O₁ := isOpen_lt hf1 continuous_const
  let R₀ : Set (Fin (1 + 1) → ℝ) := {z | 1 / 2 ≤ z 1}
  let R₁ : Set (Fin (1 + 1) → ℝ) := {z | z 1 ≤ -(1 / 2)}
  have hR₀ : IsClosed R₀ := isClosed_le continuous_const (continuous_apply 1)
  have hR₁ : IsClosed R₁ := isClosed_le (continuous_apply 1) continuous_const
  have hRO₀ : ∀ v ∈ N.carrier, f v ∈ R₀ → v ∈ O₀ := fun v _ (hv : 1 / 2 ≤ f v 1) =>
    show 0 < f v 1 by linarith
  have hRO₁ : ∀ v ∈ N.carrier, f v ∈ R₁ → v ∈ O₁ := fun v _ (hv : f v 1 ≤ -(1 / 2)) =>
    show f v 1 < 0 by linarith
  let W₀ : Set (Fin (1 + 1) → ℝ) := {z | z ∈ W ∧ 0 < z 1}
  have hW₀ : ∀ v ∈ N.carrier, v ∈ O₀ → f v ∈ W₀ := fun v hv hv' => ⟨hW v hv, hv'⟩
  let T' : ℝ → ℝ → ℝ → ℝ := fun p _ y => (1 - p) * y ^ 2 + p * y
  have hT' : ContDiff ℝ ∞ fun z : (Fin (1 + 1) → ℝ) × ℝ =>
      planeMap (fun x _ => x) (T' z.2) z.1 := by
    refine contDiff_pi.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · show ContDiff ℝ ∞ fun z : (Fin (1 + 1) → ℝ) × ℝ => z.1 0
      exact (contDiff_apply ℝ ℝ (0 : Fin (1 + 1))).comp contDiff_fst
    show ContDiff ℝ ∞ fun z : (Fin (1 + 1) → ℝ) × ℝ => (1 - z.2) * z.1 1 ^ 2 + z.2 * z.1 1
    exact ((contDiff_const.sub contDiff_snd).mul (((contDiff_apply ℝ ℝ 1).comp contDiff_fst).pow 2)
      ).add (contDiff_snd.mul ((contDiff_apply ℝ ℝ 1).comp contDiff_fst))
  have hp₀ : ∀ p : Icc (0 : ℝ) 1,
      I.PlaneFits W₀ R₀ (fun x _ => x) (T' p) (Cuts.lerp J₁ J₁ p) := by
    intro p
    rw [Cuts.lerp_self]
    have hin : ∀ x y, 0 < y → J₁.InBox ![x, T' p x y] → I.InBox ![x, y] ∧ 1 / 2 ≤ y :=
      fun x y hy hb => by
        have h1 : 1 / 2 < (1 - p.1) * y ^ 2 + p.1 * y ∧ (1 - p.1) * y ^ 2 + p.1 * y < 2 := hb 1
        have h2 : 1 / 2 ≤ y := by
          by_contra hy'
          nlinarith [p.2.1, p.2.2, mul_le_mul_of_nonneg_left (show y ^ 2 ≤ 1 / 2 by nlinarith)
            (sub_nonneg.2 p.2.2)]
        have h3 : y < 2 := by
          by_contra hy'
          nlinarith [p.2.1, p.2.2, mul_le_mul_of_nonneg_left (show 2 ≤ y ^ 2 by nlinarith)
            (sub_nonneg.2 p.2.2)]
        exact ⟨hInI x y (hb 0) (by linarith) h3, h2⟩
    refine ⟨fun x y hw hb => hin x y hw.2 hb, fun x y hw _ j _ _ => Or.inl ⟨deriv_const x _, ?_⟩,
      fun x y hw hb j hlo hhi => absurd ⟨j, hlo, hhi⟩ (hw.1 (hin x y hw.2 hb).1)⟩
    have hd : deriv (T' p x) y = (1 - p.1) * (2 * y) + p.1 * 1 :=
      (((hasDerivAt_id y).fun_pow 2).congr_deriv (by simp)
        |>.const_mul _ |>.add ((hasDerivAt_id y).const_mul _)).deriv
    rw [hd]
    have hy : (0 : ℝ) < y := hw.2
    intro h0
    rcases eq_or_lt_of_le p.2.1 with hp | hp
    · rw [← hp] at h0
      linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 p.2.2) hy.le]
  have e0 : φ ∘ f = planeMap (fun x _ => x) (T' 0) ∘ f :=
    funext fun v => funext fun i => by fin_cases i <;> simp [φ, T', planeMap]
  have hφ0 : ∀ p : ℝ, ContDiff ℝ ∞ (planeMap (fun x _ => x) (T' p)) := fun p =>
    hT'.comp (contDiff_id.prodMk contDiff_const)
  have hfit : ∀ p : Icc (0 : ℝ) 1,
      (N.restrict O₀ hO₀).Fits (planeMap (fun x _ => x) (T' p) ∘ f) J₁ := fun p =>
    h.restrict_comp_planeMap hf (hφ0 p) hO₀ hR₀ hRO₀ hW₀
      (Cuts.lerp_self J₁ p ▸ hp₀ p)
  have hf₀ : (N.restrict O₀ hO₀).Fits (φ ∘ f) J₁ := e0 ▸ hfit 0
  have hf₁ : (N.restrict O₁ hO₁).Fits (φ ∘ f) J₁ := by
    have hin : ∀ x y, y < 0 → J₁.InBox ![x, y ^ 2] → I.InBox ![x, y] ∧ y ≤ -(1 / 2) :=
      fun x y hy hb => by
        have h1 : 1 / 2 < y ^ 2 ∧ y ^ 2 < 2 := hb 1
        exact ⟨hInI x y (hb 0) (by nlinarith) (by linarith), by nlinarith⟩
    refine h.restrict_comp_planeMap hf hφ hO₁ hR₁ hRO₁ (W := {z | z ∈ W ∧ z 1 < 0})
      (fun v hv hv' => ⟨hW v hv, hv'⟩)
      ⟨fun x y hw hb => hin x y hw.2 hb, fun x y hw _ j _ _ => Or.inl ⟨deriv_const x _, ?_⟩,
        fun x y hw hb j hlo hhi => absurd ⟨j, hlo, hhi⟩ (hw.1 (hin x y hw.2 hb).1)⟩
    have hy : deriv (fun y' : ℝ => y' ^ 2) y = 2 * y := by
      simp
    rw [hy]
    have : y < 0 := hw.2
    linarith
  have hcover : ∀ v ∈ N.carrier, J₁.InBox (φ (f v)) → v ∈ O₀ ∨ v ∈ O₁ := fun v _ hv => by
    rcases lt_trichotomy (f v 1) 0 with hlt | heq | hgt
    · exact Or.inr hlt
    · have : 1 / 2 < f v 1 ^ 2 := (hv 1).1
      rw [heq] at this
      norm_num at this
    · exact Or.inl hgt
  obtain ⟨q, hq0, hqP, hqQ⟩ := N.exists_pair_cell (hφ.comp hf) hfJ₁ hO₀ hO₁
    (Set.disjoint_left.2 fun v (h0 : 0 < f v 1) (h1 : f v 1 < 0) => absurd h0 h1.not_gt)
    hf₀ hf₁ hcover
  have hends : ∀ (O : Set V) (hO : IsOpen O) (hO' : (N.restrict O hO).Fits (φ ∘ f) J₁)
      (i : Fin 2), InvObj C Z (((N.restrict O hO).cell _ (hφ.comp hf) J₁ hO').horFace i).toObj := by
    intro O hO hO' i
    rw [Cell.horFace, (N.restrict O hO).reindex_cell _ hO']
    refine invObj_cell_of_forall_not_inBox hC _ _ _ fun v hv hv' => ?_
    have hx := hv' 0
    have h1 : 1 / 2 < f v 1 ^ 2 ∧ f v 1 ^ 2 < 2 := hv' 1
    let j := (SimplexCategory.δ i).toOrderHom (0 : Fin 1)
    refine hcl v hv.1 (Fin.forall_fin_two.2 ⟨?_, hl.trans_lt (by nlinarith [h1.2]),
      lt_of_lt_of_eq (by nlinarith [h1.2]) hr.symm⟩) ⟨j, hx.1.le, hx.2.le⟩
    exact ⟨((I 0).a_mono 0 j (Fin.zero_le _) _).trans_lt hx.1,
      hx.2.trans_le ((I 0).b_mono j _ (Fin.le_last _) _)⟩
  have hP : InvHor C Z ((N.restrict O₀ hO₀).cell _ (hφ.comp hf) J₁ hf₀) := by
    rw [← hqP]
    refine invHor_segalMorphism_of_fold hC q (by rw [hq0]; exact htop') ?_ 0
    exact Fin.forall_fin_two.2 ⟨fun i => by rw [hqP]; exact hends O₀ hO₀ hf₀ i,
      fun i => by rw [hqQ]; exact hends O₁ hO₁ hf₁ i⟩
  -- the upper half is the 1-morphism
  obtain ⟨hN, heN⟩ := exists_cell_narrow h hf J₁
    (Fin.forall_fin_two.2 ⟨fun j => le_rfl, fun j => by
      obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact hl.le.trans (by norm_num : (-2 : ℝ) ≤ 1 / 2)⟩)
    (Fin.forall_fin_two.2 ⟨fun j => le_rfl, fun j => by
      obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact (le_of_eq hr.symm : (2 : ℝ) ≤ I.right 1 (0 : Fin 1))⟩)
  have hbox : ∀ v ∈ N.carrier, J₁.InBox (f v) → v ∈ O₀ := fun v _ hv =>
    show 0 < f v 1 from lt_trans (by norm_num : (0 : ℝ) < 1 / 2) (hv 1).1
  have e1 : f = planeMap (fun x _ => x) (T' 1) ∘ f :=
    funext fun v => funext fun i => by fin_cases i <;> simp [T', planeMap]
  have hN₀ : (N.restrict O₀ hO₀).Fits f J₁ := e1.symm ▸ hfit 1
  refine (invHor_congr hC (heN.trans (congrArg Cell.cls
    (N.cell_restrict hf hO₀ hN hN₀ hbox)).symm)).2 ((invHor_congr hC ?_).1 hP)
  exact ((congrArg Cell.cls ((N.restrict O₀ hO₀).cell_congr hf₀ (hfit 0) e0 rfl)).trans
    (piZero_mk_cell_restrict_eq_of_planeMap (S' := fun _ x _ => x) h hf hT' hO₀ hR₀ hRO₀
      hW₀ hp₀ (hf₀ := (hφ0 0).comp hf) (hf₁ := (hφ0 1).comp hf)
      (hfit 0) (hfit 1))).trans
    (congrArg Cell.cls ((N.restrict O₀ hO₀).cell_congr (hfit 1) hN₀ e1.symm rfl))

/-- **Closed 1-morphisms are invertible when all 2-morphisms are**: if no point of the manifold
over the box lies over one of the two intervals of the first direction, the value at the cell is
an invertible 1-morphism. -/
theorem invHor_cell_of_closed (hC : IsSymmetricMonoidalComplete C)
    (hvert : ∀ q : Cell (PBordStrGamma F E n (1 + 1)) 1 1 1, InvVert C Z q)
    (N : StructuredSubset F E n V) {f : V → Fin (1 + 1) → ℝ} (hf : ContDiff ℝ ∞ f)
    {I : Cuts 1 0} (h : N.Fits f I) (hcl : ∀ v ∈ N.carrier, I.InBox (f v) → ¬ I.Zone (f v 0)) :
    InvHor C Z (N.cell f hf I h) := by
  have hlt : I.left 1 (0 : Fin 1) < I.right 1 (0 : Fin 1) := (I 1).lt _ _
  let l := I.left 1 (0 : Fin 1)
  let r := I.right 1 (0 : Fin 1)
  let α : Fin (1 + 1) → ℝ := ![1, 4 / (r - l)]
  let β : Fin (1 + 1) → ℝ := ![0, -2 - 4 / (r - l) * l]
  let J : Cuts 1 0 := Cuts.mk (I 0) (IntSimplex.const 0 0 (-2) 2 (by norm_num))
  have hne : r - l ≠ 0 := (sub_pos.2 hlt).ne'
  obtain ⟨h', e⟩ := N.piZero_mk_cell_eq_of_affine hf (I := I) (J := J) α β
    (Fin.forall_fin_two.2 ⟨one_pos, div_pos (by norm_num) (sub_pos.2 hlt)⟩)
    (Fin.forall_fin_two.2 ⟨fun j => by simp [α, β, J, Cuts.left, Cuts.mk], fun j => by
      obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      show (-2 : ℝ) = 4 / (r - l) * l + (-2 - 4 / (r - l) * l)
      ring⟩)
    (Fin.forall_fin_two.2 ⟨fun j => by simp [α, β, J, Cuts.right, Cuts.mk], fun j => by
      obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      show (2 : ℝ) = 4 / (r - l) * r + (-2 - 4 / (r - l) * l)
      field_simp
      ring⟩)
    (g := fun v i => α i * f v i + β i)
    (contDiff_pi.2 fun i => (contDiff_const.mul (contDiff_pi.1 hf i)).add contDiff_const)
    (fun _ _ => rfl) h
  refine (invHor_congr hC e).2 (N.invHor_cell_of_closed_aux hC hvert _ h' rfl rfl
    fun v hv hb hz => ?_)
  obtain ⟨j, hj, hj'⟩ := hz
  have h0 : I.left 0 0 < 1 * f v 0 + 0 ∧ 1 * f v 0 + 0 < I.right 0 (Fin.last _) := hb 0
  have h1 : (-2 : ℝ) < 4 / (r - l) * f v 1 + (-2 - 4 / (r - l) * l) ∧
      4 / (r - l) * f v 1 + (-2 - 4 / (r - l) * l) < 2 := hb 1
  have hγ : (0 : ℝ) < 4 / (r - l) := div_pos (by norm_num) (sub_pos.2 hlt)
  have hr' : 4 / (r - l) * (r - l) = 4 := div_mul_cancel₀ _ hne
  refine hcl v hv (Fin.forall_fin_two.2 ⟨by simpa using h0,
    show l < f v 1 by nlinarith [h1.1], show f v 1 < r by nlinarith [h1.2]⟩) ⟨j, ?_, ?_⟩
  · exact le_of_le_of_eq (hj : I.left 0 j ≤ _) (by simp [α, β])
  · exact le_of_eq_of_le (by simp [α, β]) (hj' : _ ≤ I.right 0 j)

end StructuredSubset

end HigherBord
