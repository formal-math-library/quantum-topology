/-
The A∞ functor from an A∞ category to a differential graded category.
-/
import Canon.Lemmas.ChainFactorization.HochschildInvariance.LeadingTerms
import Canon.Lemmas.ChainFactorization.Rectification.Category

/-!
# The A∞ functor from an A∞ category to its category of operators

A path `t` from `X` to `Y` gives a pair of operators: the first sends a non-empty path `s` that ends
in `X` to `μ(s t)`, and the second sends the empty path to `t` if `t` is a single arrow, both up to
sign.

* `ChainFactorization.yonedaPair`: this pair.
* `ChainFactorization.yonedaFunctor`: the functor.
-/

universe w u u'

open CategoryTheory GradedLinearQuiver Quiver

namespace ChainFactorization

noncomputable section

variable {K : Type w} [CommRing K] {Q : GradedLinearQuiver.{w, u} K} {M : Type*} [AddCommGroup M]
  [Module K M] {X Y Z W : Q.Obj} {l m n : ℤ}

omit [Module K M] in
/-- The values of an A∞ functor to a differential graded category on the blocks of a path. -/
theorem sum_cuts_eq {R : GradedLinearQuiver.{w, u'} K} {φ : Q.Obj → R.Obj}
    (F : ∀ {Z W : Q.Obj}, Path Z W → (φ Z ⟶ φ W)) (t : Path X Y) :
    ∀ G : ∀ Z, Path (φ X) (φ Z) → Path Z Y → M, (∀ Z p r, 2 ≤ p.length → G Z p r = 0) →
      ((cuts F t).map fun c => G c.1 c.2.1 c.2.2).sum = G X .nil t -
        G X (Path.nil.cons (F .nil)) t + splitSum t fun Z a b => G Z (Path.nil.cons (F a)) b := by
  induction t with
  | nil =>
    intro G _
    simp only [cuts, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      splitSum_nil, sub_add_cancel]
  | cons t e ih =>
    intro G hG
    have h₁ := ih (fun Z p r => G Z p (r.cons e)) fun Z p r h => hG Z p _ h
    have h₂ := ih (fun Z p r => G _ (p.cons (F (r.cons e))) .nil) fun Z p r h =>
      hG _ _ _ (h.trans (Nat.le_succ _))
    have h₃ : ∀ {Z : Q.Obj} (a : Path X Z) (b : Path Z _),
        G _ ((Path.nil.cons (F a)).cons (F b)) .nil = 0 := fun a b => hG _ _ _ le_rfl
    rw [cuts, sum_map_flatMap_pair, splitSum_cons_last, List.sum_map_add, h₁, h₂, h₃, sub_zero,
      splitSum_congr t fun _ a b => h₃ a (b.cons e), splitSum_zero, add_zero, add_assoc]

/-- The first arrow of a path is the value of the identity functor. -/
abbrev idArrow (a : Path X Y) : X ⟶ Y := ⟨_, idMap a, idMap_mem a⟩

theorem shiftedSign_idArrow (s : Path Z X) (a : Path X Y) :
    shiftedSign (s.cons (idArrow a)) = shiftedSign s + shiftedSign a := by
  simp only [shiftedSign, pathDeg, Path.length_cons, Nat.cast_add, Nat.cast_one]
  ring

theorem splitSum_idMap (s : Path Z X) (t : Path X Y) (ht : t.length ≠ 0) :
    ∀ {g : Path Z Y → M}, IsArrowLinear g →
      (splitSum t fun _ a b => g ((s.cons (idArrow a)).comp b)) = g (s.comp t) := by
  induction t with
  | nil => exact absurd rfl ht
  | cons t e ih =>
    intro g hg
    rw [splitSum_cons_last]
    rcases t with _ | ⟨t, e'⟩
    · rw [splitSum_nil, hg.eq_zero s _ rfl, zero_add, Path.comp_nil]
      exact congrArg (fun e => g (s.cons e)) (idMap_arrow e)
    · rw [hg.eq_zero s _ (idMap_cons_cons t e' e), add_zero]
      exact ih (Nat.succ_ne_zero _) (hg.comp_right (Path.nil.cons e))

omit [Module K M] in
/-- A sum over the ways to cut a path, without the first summand. -/
theorem splitSum_first (t : Path X Y) : ∀ G : ∀ Z, Path X Z → Path Z Y → M,
    (splitSum t fun Z a b => if a.length = 0 then 0 else G Z a b) =
      splitSum t G - G X .nil t := by
  induction t with
  | nil => simp [splitSum_nil]
  | cons t e ih =>
    intro G
    rw [splitSum_cons_last, splitSum_cons_last, ih fun Z a b => G Z a (b.cons e),
      if_neg (show (t.cons e).length ≠ 0 from Nat.succ_ne_zero _), sub_add_eq_add_sub]

omit [Module K M] in
/-- A sum over the ways to cut a path in two non-empty parts. -/
theorem splitSum_ends (t : Path X Y) (ht : t.length ≠ 0) (G : ∀ Z, Path X Z → Path Z Y → M) :
    (splitSum t fun Z a b => if a.length = 0 ∨ b.length = 0 then 0 else G Z a b) =
      splitSum t G - G X .nil t - G Y t .nil := by
  rcases t with _ | ⟨t, e⟩
  · exact absurd rfl ht
  · simp only [splitSum_cons_last, Path.length_cons, Path.length_nil, Nat.succ_ne_zero, or_false,
      or_true, if_true, add_zero, splitSum_first t fun Z a b => G Z a (b.cons e)]
    abel

theorem muSum_idMap (A : AInfinityCategory Q) (t : Path X Y) :
    muSum A (idMap : Path X Y → _) t = A.μ t := by
  have h₀ : ∀ {U V W V' : Q.Obj} (a : Path U V) (e : V ⟶ W) (c : Path W V'),
      a.length ≠ 0 ∨ c.length ≠ 0 → idMap ((a.cons e).comp c) = 0 := fun a e c h =>
    idMap_eq_zero _ (by
      rw [Path.length_comp, Path.length_cons]
      omega)
  have h₁ := splitSum_sub_first_mem (⊥ : Submodule K (Q.Hom X Y)) t
    (G := fun _ a r => splitSum r fun _ b c =>
      ((shiftedSign a).negOnePow : ℤ) • idMap ((a.cons (muArrow A b)).comp c)) fun _ a r _ ha =>
    splitSum_mem _ r fun _ b c _ => by rw [h₀ a _ c (.inl ha), smul_zero, Submodule.mem_bot]
  have h₂ := splitSum_sub_last_mem (⊥ : Submodule K (Q.Hom X Y)) t
    (G := fun _ b c => ((shiftedSign (.nil : Path X X)).negOnePow : ℤ) •
      idMap ((Path.nil.cons (muArrow A b)).comp c)) fun _ b c _ hc => by
    rw [h₀ .nil _ c (.inr hc), smul_zero, Submodule.mem_bot]
  rw [Submodule.mem_bot, sub_eq_zero] at h₁ h₂
  refine (h₁.trans h₂).trans ?_
  exact one_smul ℤ (A.μ t)

variable (A : AInfinityCategory Q)

/-- The first operator that a path gives. -/
def yonedaFst (t : Path X Y) : operators Q X Y (shiftedSign t + 1) :=
  ⟨fun Z s => if s.length = 0 then 0 else
    ((shiftedSign t * shiftedSign s + 1).negOnePow : ℤ) • A.μ (s.comp t), fun Z =>
    ⟨IsArrowLinear.iteLength (((isArrowLinear_mu A).comp_right t).signSmul fun i =>
      (shiftedSign t * i + 1).negOnePow), fun s => by
        have h := mu_mem A (s.comp t)
        rw [shiftedSign_comp] at h
        beta_reduce
        split_ifs
        · exact zero_mem _
        · exact zsmul_mem (by convert h using 2; ring) _⟩⟩

theorem yonedaFst_eq (t : Path X Y) (s : Path Z X) : (yonedaFst A t).1 Z s = if s.length = 0 then 0
    else ((shiftedSign t * shiftedSign s + 1).negOnePow : ℤ) • A.μ (s.comp t) := rfl

theorem yonedaFst_nil (t : Path X Y) : (yonedaFst A t).1 X .nil = 0 := by
  rw [yonedaFst_eq, Path.length_nil, if_pos rfl]

theorem yonedaFst_apply (t : Path X Y) {s : Path Z X} (hs : s.length ≠ 0) : (yonedaFst A t).1 Z s =
    ((shiftedSign t * shiftedSign s + 1).negOnePow : ℤ) • A.μ (s.comp t) := if_neg hs

/-- The second operator that a path gives. -/
def yonedaSnd (t : Path X Y) : operators Q X Y (shiftedSign t) :=
  ⟨fun Z s => ((shiftedSign t + 1).negOnePow : ℤ) • idMap (s.comp t), fun Z =>
    ⟨isArrowLinear_const_smul ((isArrowLinear_map (AInfinityFunctor.id A)).comp_right t) _,
      fun s => by
        rw [← shiftedSign_comp, shiftedSign, sub_add_eq_add_sub]
        exact zsmul_mem (idMap_mem (s.comp t)) _⟩⟩

theorem yonedaSnd_apply (t : Path X Y) (s : Path Z X) : (yonedaSnd A t).1 Z s =
    ((shiftedSign t + 1).negOnePow : ℤ) • idMap (s.comp t) := rfl

/-- The pair of operators that a path gives. -/
def yonedaPair (t : Path X Y) : pairs Q X Y (shiftedSign t + 1) :=
  ⟨((yonedaFst A t).1, (yonedaSnd A t).1), ⟨(yonedaFst A t).2, yonedaFst_nil A t⟩,
    mem_operators_of_eq (add_sub_cancel_right _ _).symm (yonedaSnd A t).2⟩

theorem pull_yonedaFst (a : Path X Y) {g : Path Z Y → M} (hg : IsArrowLinear g) (p : Path Z W)
    (e : W ⟶ X) : pull (yonedaFst A a) g (p.cons e) = splitSum p fun _ u v =>
      (((shiftedSign a + 1) * shiftedSign u +
        (shiftedSign a * shiftedSign (v.cons e) + 1)).negOnePow : ℤ) •
          g (u.cons (muArrow A ((v.cons e).comp a))) := by
  have h : g ((p.cons e).cons (opArrow (yonedaFst A a) .nil)) = 0 :=
    hg.eq_zero _ _ (yonedaFst_nil A a) .nil
  rw [pull_apply, splitSum_cons_last, h, smul_zero, add_zero]
  refine splitSum_congr p fun _ u v => ?_
  rw [← insert_opArrow _ hg, yonedaFst_apply A a (s := v.cons e) (Nat.succ_ne_zero _), map_zsmul,
    negOnePow_smul_smul]
  exact congrArg _ (hg.insert_apply u .nil (muArrow A _))

theorem pull_yonedaSnd (a : Path X Y) (ha : a.length ≠ 0) {g : Path Z Y → M} (hg : IsArrowLinear g)
    (s : Path Z X) : pull (yonedaSnd A a) g s =
      ((shiftedSign a * shiftedSign s + (shiftedSign a + 1)).negOnePow : ℤ) •
        g (s.cons (idArrow a)) := by
  have h := splitSum_sub_last_mem (⊥ : Submodule K M) s (G := fun _ u v =>
    ((shiftedSign a * shiftedSign u).negOnePow : ℤ) • g (u.cons (opArrow (yonedaSnd A a) v)))
      fun _ u v _ hv => by
    have h₀ : (yonedaSnd A a).1 _ v = 0 := by
      rw [yonedaSnd_apply, idMap_eq_zero _ (by rw [Path.length_comp]; omega), smul_zero]
    have h : g (u.cons (opArrow (yonedaSnd A a) v)) = 0 := hg.eq_zero _ _ h₀ .nil
    rw [h, smul_zero, Submodule.mem_bot]
  rw [Submodule.mem_bot, sub_eq_zero] at h
  rw [pull_apply, h, ← insert_opArrow _ hg, yonedaSnd_apply, Path.nil_comp, map_zsmul,
    negOnePow_smul_smul]
  exact congrArg _ (hg.insert_apply s .nil (idArrow a))

theorem muSum_congr {g h : Path X Y → M} (t : Path X Y)
    (H : ∀ r, r.length ≠ 0 → shiftedSign r = shiftedSign t + 1 → g r = h r) :
    muSum A g t = muSum A h t := by
  rw [muSum_apply, muSum_apply]
  refine splitSum_congr_mem t fun _ a r har => splitSum_congr_mem r fun _ b c hbc =>
    congrArg _ (H _ ?_ ?_)
  · rw [Path.length_comp, Path.length_cons]
    omega
  · rw [← har, ← hbc, shiftedSign_comp, shiftedSign_comp, shiftedSign_comp, shiftedSign_muArrow]
    ring

/-- The part of the law of the functor for the first operators. -/
theorem yonedaFst_relation (t : Path X Y) (ht : t.length ≠ 0) (s : Path Z X) :
    -(opDiff A (yonedaFst A t)).1 Z s +
      (splitSum t fun _ a b => if a.length = 0 ∨ b.length = 0 then 0
        else (((shiftedSign a + 1) * shiftedSign b).negOnePow : ℤ) •
          (opComp (yonedaFst A a) (yonedaFst A b)).1 Z s) =
      muSum A (fun r => (yonedaFst A r).1 Z s) t := by
  rcases s with _ | ⟨p, e⟩
  · have h₁ : ∀ V (a : Path X V) (b : Path V Y),
        (opComp (yonedaFst A a) (yonedaFst A b)).1 X .nil = 0 := fun _ a b =>
      opComp_nil _ _ (yonedaFst_nil A a)
    have h₂ : (fun r : Path X Y => (yonedaFst A r).1 X .nil) = 0 := funext (yonedaFst_nil A)
    simp only [h₁, h₂, smul_zero, ite_self, splitSum_zero, map_zero,
      opDiff_nil A _ (yonedaFst_nil A t), neg_zero, add_zero, Pi.zero_apply]
  · let U : ∀ V, Path X V → Path V Y → Q.Hom Z Y := fun _ c d => splitSum p fun _ a b =>
      ((shiftedSign a).negOnePow : ℤ) • A.μ ((a.cons (muArrow A ((b.cons e).comp c))).comp d)
    have h₁ : ∀ V (a : Path X V) (b : Path V Y), a.comp b = t →
        (((shiftedSign a + 1) * shiftedSign b).negOnePow : ℤ) •
          (opComp (yonedaFst A a) (yonedaFst A b)).1 Z (p.cons e) =
            ((shiftedSign t * shiftedSign (p.cons e)).negOnePow : ℤ) • U V a b := by
      intro V a b hab
      change _ • pull (yonedaFst A a) ((yonedaFst A b).1 Z) (p.cons e) = _
      rw [pull_yonedaFst A a ((yonedaFst A b).2 Z).1, splitSum_zsmul, splitSum_zsmul]
      refine splitSum_congr_mem p fun _ u v huv => ?_
      have h : shiftedSign (p.cons e) = shiftedSign u + shiftedSign (v.cons e) := by
        rw [← huv, ← Path.comp_cons, shiftedSign_comp]
      rw [yonedaFst_apply A b (s := u.cons (muArrow A ((v.cons e).comp a))) (Nat.succ_ne_zero _),
        negOnePow_smul_smul, negOnePow_smul_smul, negOnePow_smul_smul, shiftedSign_muArrow,
        shiftedSign_comp, h, ← hab, shiftedSign_comp]
      exact congrArg (· • _) (negOnePow_eq_of_even
        ⟨shiftedSign a * shiftedSign b + shiftedSign b + 1, by ring⟩)
    have h₂ : pull (yonedaFst A t) A.μ (p.cons e) =
        ((shiftedSign t * shiftedSign (p.cons e) + 1).negOnePow : ℤ) • U Y t .nil := by
      rw [pull_yonedaFst A t (isArrowLinear_mu A), splitSum_zsmul]
      refine splitSum_congr_mem p fun _ u v huv => ?_
      have h : shiftedSign (p.cons e) = shiftedSign u + shiftedSign (v.cons e) := by
        rw [← huv, ← Path.comp_cons, shiftedSign_comp]
      rw [negOnePow_smul_smul, h]
      exact congrArg (· • _) (negOnePow_eq_of_even ⟨0, by ring⟩)
    have h₃ : muSum A ((yonedaFst A t).1 Z) (p.cons e) =
        ((shiftedSign t * (shiftedSign (p.cons e) + 1) + 1).negOnePow : ℤ) •
          muSum A (fun r => A.μ (r.comp t)) (p.cons e) := by
      rw [← Pi.smul_apply, ← map_zsmul]
      exact muSum_congr A _ fun r hr hr' => by rw [yonedaFst_apply A t hr, hr']; rfl
    have h₄ : muSum A (fun r => (yonedaFst A r).1 Z (p.cons e)) t =
        (((shiftedSign t + 1) * shiftedSign (p.cons e) + 1).negOnePow : ℤ) •
          muSum A (fun r => A.μ ((p.cons e).comp r)) t := by
      rw [← Pi.smul_apply, ← map_zsmul]
      exact muSum_congr A _ fun r _ hr' => by
        rw [yonedaFst_apply A r (s := p.cons e) (Nat.succ_ne_zero _), hr']
        rfl
    have h₅ : muSum A (fun r => A.μ (r.comp t)) (p.cons e) + splitSum t U - U X .nil t +
        ((shiftedSign (p.cons e)).negOnePow : ℤ) • muSum A (fun r => A.μ ((p.cons e).comp r)) t =
          0 := by
      have h := muSum_cons_comp A (g := A.μ) p e t
      have h' := muSum_cons A ((isArrowLinear_mu A).comp_right t) p e
      simp only [Path.comp_assoc] at h'
      rw [muSum_mu, Pi.zero_apply, splitSum_comm] at h
      have h'' : ((shiftedSign (p.cons e)).negOnePow : ℤ) •
          muSum A (fun r => A.μ ((p.cons e).comp r)) t = splitSum t fun _ a r => splitSum r
            fun _ b c => ((shiftedSign ((p.cons e).comp a)).negOnePow : ℤ) •
              A.μ ((((p.cons e).comp a).cons (muArrow A b)).comp c) := by
        rw [muSum_apply, splitSum_zsmul]
        refine splitSum_congr t fun _ a r => ?_
        rw [splitSum_zsmul]
        refine splitSum_congr r fun _ b c => ?_
        rw [negOnePow_smul_smul, shiftedSign_comp, ← Path.comp_assoc, Path.comp_cons]
      have habel : ∀ x y z w : Q.Hom Z Y, x + y + z - y + w = x + z + w := fun x y z w => by abel
      rw [h', h'']
      exact (habel _ _ _ _).trans h.symm
    change -(pull (yonedaFst A t) A.μ (p.cons e) - ((shiftedSign t + 1).negOnePow : ℤ) •
      muSum A ((yonedaFst A t).1 Z) (p.cons e)) + _ = _
    have h₆ : (splitSum t fun V a b => if a.length = 0 ∨ b.length = 0 then 0
        else (((shiftedSign a + 1) * shiftedSign b).negOnePow : ℤ) •
          (opComp (yonedaFst A a) (yonedaFst A b)).1 Z (p.cons e)) =
            ((shiftedSign t * shiftedSign (p.cons e)).negOnePow : ℤ) •
              (splitSum t U - U X .nil t - U Y t .nil) := by
      rw [smul_sub, smul_sub, splitSum_zsmul, ← splitSum_ends t ht fun V a b => _ • U V a b]
      exact splitSum_congr_mem t fun V a b hab => by rw [h₁ V a b hab]
    have h₇ : ((shiftedSign t + 1 +
        (shiftedSign t * (shiftedSign (p.cons e) + 1) + 1)).negOnePow : ℤ) =
          (shiftedSign t * shiftedSign (p.cons e)).negOnePow :=
      negOnePow_eq_of_even ⟨shiftedSign t + 1, by ring⟩
    rw [h₂, h₃, h₄, h₆, negOnePow_smul_smul, h₇, negOnePow_succ (_ * _), negOnePow_succ (_ * _),
      add_one_mul, neg_smul, neg_smul,
      ← negOnePow_smul_smul (shiftedSign t * _) (shiftedSign (p.cons e)),
      eq_neg_of_add_eq_zero_right h₅]
    simp only [smul_add, smul_sub, smul_neg]
    abel

/-- The part of the law of the functor for the second operators. -/
theorem yonedaSnd_relation (t : Path X Y) (ht : t.length ≠ 0) (s : Path Z X) :
    -((opDiff A (yonedaSnd A t)).1 Z s +
        ((shiftedSign t + 1).negOnePow : ℤ) • (yonedaFst A t).1 Z s) +
      (splitSum t fun _ a b => if a.length = 0 ∨ b.length = 0 then 0
        else (((shiftedSign a + 1) * shiftedSign b).negOnePow : ℤ) •
          (opComp (yonedaSnd A a) (yonedaFst A b)).1 Z s) =
      muSum A (fun r => (yonedaSnd A r).1 Z s) t := by
  have h₁ := pull_yonedaSnd A t ht (isArrowLinear_mu A) s
  have h₂ : muSum A ((yonedaSnd A t).1 Z) s = 0 := by
    rw [← Pi.zero_apply (M := fun _ => Q.Hom Z Y) s, ← map_zero (muSum A)]
    exact muSum_congr A s fun r hr _ => by
      rw [yonedaSnd_apply, idMap_eq_zero _ (by rw [Path.length_comp]; omega), smul_zero]
      rfl
  have h₃ : (splitSum t fun _ a b => if a.length = 0 ∨ b.length = 0 then 0
      else (((shiftedSign a + 1) * shiftedSign b).negOnePow : ℤ) •
        (opComp (yonedaSnd A a) (yonedaFst A b)).1 Z s) =
      ((shiftedSign t * shiftedSign s + shiftedSign t).negOnePow : ℤ) •
        (A.μ (s.comp t) - A.μ (s.cons (idArrow t))) := by
    have h : A.μ ((s.cons (idArrow (.nil : Path X X))).comp t) = 0 :=
      (isArrowLinear_mu A).eq_zero s _ rfl t
    have h' := splitSum_ends t ht fun _ a b =>
      ((shiftedSign t * shiftedSign s + shiftedSign t).negOnePow : ℤ) •
        A.μ ((s.cons (idArrow a)).comp b)
    rw [← splitSum_zsmul, splitSum_idMap s t ht (isArrowLinear_mu A), h, smul_zero, sub_zero] at h'
    rw [smul_sub]
    refine Eq.trans (splitSum_congr_mem t fun V a b hab => ?_) h'
    split_ifs with h
    · rfl
    · rw [not_or] at h
      change _ • pull (yonedaSnd A a) ((yonedaFst A b).1 Z) s = _
      rw [pull_yonedaSnd A a h.1 ((yonedaFst A b).2 Z).1,
        yonedaFst_apply A b (s := s.cons (idArrow a)) (Nat.succ_ne_zero _), negOnePow_smul_smul,
        negOnePow_smul_smul, shiftedSign_idArrow, ← hab, shiftedSign_comp]
      exact congrArg (· • _) (negOnePow_eq_of_even ⟨shiftedSign a * shiftedSign b + 1, by ring⟩)
  change -(pull (yonedaSnd A t) A.μ s - ((shiftedSign t).negOnePow : ℤ) •
    muSum A ((yonedaSnd A t).1 Z) s + ((shiftedSign t + 1).negOnePow : ℤ) •
      (yonedaFst A t).1 Z s) + _ = _
  rw [h₁, h₂, h₃, smul_zero, sub_zero, ← add_assoc (_ * _), negOnePow_succ, neg_smul, smul_sub]
  rcases s with _ | ⟨p, e⟩
  · have h : muSum A (fun r => (yonedaSnd A r).1 X .nil) t =
        ((shiftedSign t + 1 + 1).negOnePow : ℤ) • A.μ t := by
      rw [← muSum_idMap, ← Pi.smul_apply, ← map_zsmul]
      exact muSum_congr A t fun r _ hr => by rw [yonedaSnd_apply, Path.nil_comp, hr]; rfl
    have h' : ((shiftedSign t * shiftedSign (.nil : Path X X) + shiftedSign t).negOnePow : ℤ) =
        (shiftedSign t + 1 + 1).negOnePow :=
      negOnePow_eq_of_even ⟨-1, by simp only [shiftedSign, pathDeg, Path.length_nil]; ring⟩
    rw [h, h', yonedaFst_nil, Path.nil_comp, smul_zero]
    abel
  · have h : muSum A (fun r => (yonedaSnd A r).1 Z (p.cons e)) t = 0 := by
      rw [← Pi.zero_apply (M := fun _ => Q.Hom Z Y) t, ← map_zero (muSum A)]
      exact muSum_congr A t fun r hr _ => by
        rw [yonedaSnd_apply, idMap_eq_zero _ (by rw [Path.length_comp, Path.length_cons]; omega),
          smul_zero]
        rfl
    rw [h, yonedaFst_apply A t (s := p.cons e) (Nat.succ_ne_zero _), negOnePow_smul_smul,
      negOnePow_eq_of_even (i := shiftedSign t + 1 + _)
        (j := shiftedSign t * shiftedSign (p.cons e) + shiftedSign t) ⟨1, by ring⟩]
    abel

theorem isArrowLinear_yonedaFst (s : Path Z X) :
    IsArrowLinear fun t : Path X Y => (yonedaFst A t).1 Z s := by
  rcases s with _ | ⟨p, e⟩
  · simp only [yonedaFst_nil]
    exact isArrowLinear_zero
  · simp only [fun t : Path X Y => yonedaFst_apply A t (s := p.cons e) (Nat.succ_ne_zero _)]
    exact ((isArrowLinear_mu A).comp_left (p.cons e)).signSmul fun i =>
      (i * shiftedSign (p.cons e) + 1).negOnePow

theorem isArrowLinear_yonedaSnd (s : Path Z X) :
    IsArrowLinear fun t : Path X Y => (yonedaSnd A t).1 Z s :=
  ((isArrowLinear_map (AInfinityFunctor.id A)).comp_left s).signSmul fun i => (i + 1).negOnePow

/-- The value of a path under the functor. -/
def yonedaMap (t : Path X Y) : (rectification A).quiver.Hom X Y :=
  if t.length = 0 then 0 else (rectification A).of _ (yonedaPair A t)

theorem yonedaMap_nil : yonedaMap A (.nil : Path X X) = 0 := if_pos rfl

theorem isArrowLinear_yonedaMap : IsArrowLinear (yonedaMap A : Path X Y → _) :=
  IsArrowLinear.iteLength fun _ _ _ p c f g s => Subtype.ext (Prod.ext
    (funext fun _ => funext fun r => (isArrowLinear_yonedaFst A r).map_combination p c f g s)
    (funext fun _ => funext fun r => (isArrowLinear_yonedaSnd A r).map_combination p c f g s))

theorem yonedaMap_mem (t : Path X Y) :
    yonedaMap A t ∈ (rectification A).quiver.homDeg X Y (pathDeg t + 1 - t.length) := by
  rw [yonedaMap, ← sub_add_eq_add_sub]
  split_ifs
  · exact zero_mem _
  · exact (rectification A).of_mem (yonedaPair A t)

theorem muSum_map {N : Type*} [AddCommGroup N] [Module K N] (L : M →ₗ[K] N) (g : Path X Y → M)
    (t : Path X Y) : L (muSum A g t) = muSum A (fun r => L (g r)) t := by
  rw [muSum_apply, muSum_apply, ← LinearMap.toAddMonoidHom_coe, splitSum_map]
  refine splitSum_congr t fun _ a r => ?_
  rw [splitSum_map]
  exact splitSum_congr r fun _ b c => map_zsmul L _ _

theorem yonedaMap_relation (t : Path X Y) :
    (rectification A).delta X Y (yonedaMap A t) + (splitSum t fun Z a b =>
      (rectification A).mul X Z Y (yonedaMap A a) (yonedaMap A b)) = muSum A (yonedaMap A) t := by
  by_cases ht : t.length = 0
  · rcases t with _ | ⟨t, e⟩
    · have h : yonedaMap A ((Path.nil.cons (muArrow A (.nil : Path X X))).comp .nil) = 0 :=
        (isArrowLinear_yonedaMap A).eq_zero .nil _ (A.μ_nil X) .nil
      rw [muSum_apply, splitSum_nil, splitSum_nil, splitSum_nil, yonedaMap_nil, h, map_zero,
        map_zero, smul_zero, add_zero]
    · exact absurd ht (Nat.succ_ne_zero _)
  · have h₁ : (rectification A).delta X Y (yonedaMap A t) =
        -(rectification A).of _ (pairDiff A (yonedaPair A t)) := by
      rw [yonedaMap, if_neg ht]
      exact (rectification A).delta_of (yonedaPair A t)
    have h₂ : ∀ Z (a : Path X Z) (b : Path Z Y),
        (rectification A).mul X Z Y (yonedaMap A a) (yonedaMap A b) =
          if a.length = 0 ∨ b.length = 0 then 0 else
            (((shiftedSign a + 1) * shiftedSign b).negOnePow : ℤ) •
              (rectification A).of _ (pairProd (yonedaPair A a) (yonedaPair A b)) := by
      intro Z a b
      by_cases ha : a.length = 0
      · rw [if_pos (.inl ha), yonedaMap, if_pos ha, map_zero, LinearMap.zero_apply]
      by_cases hb : b.length = 0
      · rw [if_pos (.inr hb), yonedaMap, yonedaMap, if_pos hb, map_zero]
      rw [if_neg (not_or.2 ⟨ha, hb⟩), yonedaMap, yonedaMap, if_neg ha, if_neg hb, Pieces.mul_of]
      exact congrArg (· • _) (negOnePow_eq_of_even ⟨shiftedSign a + 1, by ring⟩)
    rw [h₁, splitSum_congr t h₂]
    refine Subtype.ext (Prod.ext (funext fun Z => funext fun s => ?_)
      (funext fun Z => funext fun s => ?_))
    · let L : (rectification A).quiver.Hom X Y →ₗ[K] Q.Hom Z Y :=
        LinearMap.proj s ∘ₗ LinearMap.proj Z ∘ₗ LinearMap.fst K _ _ ∘ₗ Submodule.subtype _
      refine Eq.trans (congrArg (_ + ·) ((splitSum_map L.toAddMonoidHom t _).trans
        (splitSum_congr t fun V a b => ?_))) ((yonedaFst_relation A t ht s).trans
          ((muSum_congr A t fun r hr _ => ?_).trans (muSum_map A L (yonedaMap A) t).symm))
      · split_ifs <;> rfl
      · rw [yonedaMap, if_neg hr]
        rfl
    · let L : (rectification A).quiver.Hom X Y →ₗ[K] Q.Hom Z Y :=
        LinearMap.proj s ∘ₗ LinearMap.proj Z ∘ₗ LinearMap.snd K _ _ ∘ₗ Submodule.subtype _
      refine Eq.trans (congrArg₂ (· + ·) ?_ ((splitSum_map L.toAddMonoidHom t _).trans
        (splitSum_congr t fun V a b => ?_))) ((yonedaSnd_relation A t ht s).trans
          ((muSum_congr A t fun r hr _ => ?_).trans (muSum_map A L (yonedaMap A) t).symm))
      · have h : (opDiff A (pairs.snd (yonedaPair A t))).1 = (opDiff A (yonedaSnd A t)).1 :=
          opDiff_congr A (add_sub_cancel_right _ _) rfl
        exact congrArg (fun ω : PathFun Q X Y => -(ω Z s + _)) h
      · split_ifs
        · rfl
        · have h : (opComp (pairs.snd (yonedaPair A a)) (yonedaFst A b)).1 =
            (opComp (yonedaSnd A a) (yonedaFst A b)).1 :=
              opComp_congr _ (add_sub_cancel_right _ _) rfl
          exact congrArg (fun ω : PathFun Q X Y =>
            (((shiftedSign a + 1) * shiftedSign b).negOnePow : ℤ) • ω Z s) h
      · rw [yonedaMap, if_neg hr]
        rfl

/-- The value of a path under the functor, as an arrow. -/
abbrev yonedaArrow (t : Path X Y) : @Quiver.Hom (rectification A).quiver.Obj _ X Y :=
  ⟨_, yonedaMap A t, yonedaMap_mem A t⟩

theorem sum_cuts_yonedaArrow (t : Path X Y) :
    ((cuts (Q := Q) (R := (rectification A).quiver) (φ := fun X => X) (yonedaArrow A) t).map
      fun c => (rectification A).category.μ (c.2.1.cons (yonedaArrow A c.2.2))).sum =
        muSum A (yonedaMap A) t := by
  refine (sum_cuts_eq (Q := Q) (R := (rectification A).quiver) (φ := fun X => X) (yonedaArrow A) t
    (fun Z p r => (rectification A).category.μ (p.cons (yonedaArrow A r)))
      fun Z p r hp => ?_).trans ?_
  · exact (rectification A).category_isDG _ (by
      rw [Path.length_cons]
      omega)
  · have h : (rectification A).category.μ
        ((Path.nil.cons (yonedaArrow A (.nil : Path X X))).cons (yonedaArrow A t)) = 0 :=
      (isArrowLinear_mu (rectification A).category).eq_zero .nil (yonedaArrow A .nil)
        (yonedaMap_nil A) (Path.nil.cons (yonedaArrow A t))
    refine Eq.trans ?_ (yonedaMap_relation A t)
    rw [h, sub_zero]
    rfl

/-- **The A∞ functor** from an A∞ category to the differential graded category of operators. -/
def yonedaFunctor : AInfinityFunctor A (rectification A).category where
  obj X := X
  map := yonedaMap A
  map_mem := yonedaMap_mem A
  map_nil _ := yonedaMap_nil A
  map_add p f g s := by
    have h := (isArrowLinear_yonedaMap A).map_combination p 1 f g s
    rwa [one_smul, one_smul] at h
  map_smul p c f s := (isArrowLinear_yonedaMap A).map_smul p s _ c f
  relation := sum_cuts_yonedaArrow A

end

end ChainFactorization
