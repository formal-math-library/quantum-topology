import Canon.FoamCategories.Webster.Proofs.CapBraid

/-!
# The algebra above a cap acts on the modules below it

For each arrangement above a cap take the diagrams below modulo what the box kills in the gap
of that arrangement. If a loop under the box is a scalar, the algebra of the row above acts on
their sum from the left, a dot or a crossing by its diagram below the cap, and commutes with the
algebra below (Webster, Lemma 7.17).

## Main definitions

* `FloerLinks.Webster.Stendhal.CapSum`: the sum over the arrangements.
* `FloerLinks.Webster.Stendhal.capAction`: the action.

## Main statements

* `FloerLinks.Webster.Stendhal.capAction_e_single`,
  `FloerLinks.Webster.Stendhal.capAction_x_single`,
  `FloerLinks.Webster.Stendhal.capAction_tau_single`: its values.
-/

noncomputable section

namespace FloerLinks.Webster.Stendhal

open Canon Canon.Stendhal

universe u v

open StendhalAlgebra (e x tau)
open FoamCat.Webster (gapSkip)
open scoped Classical

variable {I : Type u} {D : CartanDatum I} {k : Type v} [CommRing k] {P : KLRParameters D k}
  {l : ℕ} {Λ : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)} {g ν : I →₀ ℕ}
  {R : Set (StendhalAlgebra P (boxLabels Λ j) g)} {w : Triple ν l}

variable (P Λ R ν) in
/-- The sum over the arrangements above of the diagrams below modulo what the box kills. -/
abbrev CapSum : Type _ :=
  (w : Triple ν l) → StendhalAlgebra P Λ (ν + g) ⧸ capKilled P Λ R w

variable (R) in
/-- The element of the sum given by a diagram below one arrangement. -/
def capClass (w : Triple ν l) : StendhalAlgebra P Λ (ν + g) →ₗ[k] CapSum P Λ ν R :=
  LinearMap.single k (fun w => StendhalAlgebra P Λ (ν + g) ⧸ capKilled P Λ R w) w ∘ₗ
    (capKilled P Λ R w).mkQ

/-- A diagram goes to zero exactly when the box kills it. -/
lemma capClass_eq_zero {y : StendhalAlgebra P Λ (ν + g)} :
    capClass R w y = 0 ↔ y ∈ capKilled P Λ R w := by
  simp [capClass, Pi.single_eq_zero_iff]

/-- Two congruent diagrams give one element. -/
lemma capClass_congr {y y' : StendhalAlgebra P Λ (ν + g)} (h : y - y' ∈ capKilled P Λ R w) :
    capClass R w y = capClass R w y' := by
  rwa [← sub_eq_zero, ← map_sub, capClass_eq_zero]

/-- Maps out of the sum agree when they agree on each diagram below each arrangement. -/
lemma capSum_hom_ext {M : Type*} [AddCommGroup M] [Module k M]
    {F F' : CapSum P Λ ν R →ₗ[k] M} (h : ∀ w y, F (capClass R w y) = F' (capClass R w y)) :
    F = F' :=
  LinearMap.pi_ext' fun w => Submodule.linearMap_qext _ (LinearMap.ext fun y => h w y)

variable (P Λ R) in
/-- The values of the vertical strands. -/
def eEnd (w : Triple ν l) : Module.End k (CapSum P Λ ν R) :=
  LinearMap.single k (fun w => StendhalAlgebra P Λ (ν + g) ⧸ capKilled P Λ R w) w ∘ₗ
    LinearMap.proj w

/-- A map out of the sum given below each arrangement. -/
def capLift {M : Type*} [AddCommGroup M] [Module k M]
    (f : Triple ν l → StendhalAlgebra P Λ (ν + g) →ₗ[k] M)
    (hf : ∀ w, capKilled P Λ R w ≤ LinearMap.ker (f w)) : CapSum P Λ ν R →ₗ[k] M :=
  LinearMap.lsum k _ k fun w => (capKilled P Λ R w).liftQ (f w) (hf w)

/-- A map out of the sum takes its values below each arrangement. -/
lemma capLift_capClass {M : Type*} [AddCommGroup M] [Module k M]
    (f : Triple ν l → StendhalAlgebra P Λ (ν + g) →ₗ[k] M)
    (hf : ∀ w, capKilled P Λ R w ≤ LinearMap.ker (f w)) (w : Triple ν l)
    (y : StendhalAlgebra P Λ (ν + g)) : capLift f hf (capClass R w y) = f w y := by
  simp only [capLift, capClass, LinearMap.lsum_apply, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.coe_proj, Function.eval, LinearMap.coe_single, LinearMap.sum_apply]
  rw [Finset.sum_eq_single w (fun x _ h => by rw [Pi.single_eq_of_ne h, map_zero])
    (fun h => absurd (Finset.mem_univ w) h), Pi.single_eq_same]
  rfl

variable (P Λ R) in
/-- The values of the dots. -/
def xEnd (b : ℕ) : Module.End k (CapSum P Λ ν R) :=
  capLift (fun w => capClass R w ∘ₗ LinearMap.mulLeft k (dotOp P Λ g j b w)) fun _ _ hy =>
    LinearMap.mem_ker.2 (capClass_eq_zero.2 (dotOp_mul_mem b hy))

variable (P Λ R) in
/-- The values of the crossings. -/
def tauEnd (hR : HasBlackEdges R) (s : I → kˣ) (b : ℕ) : Module.End k (CapSum P Λ ν R) :=
  capLift (fun w => capClass R (w.swap b) ∘ₗ LinearMap.mulLeft k (crossOp P Λ g j s b w))
    fun _ _ hy => LinearMap.mem_ker.2 (capClass_eq_zero.2 (crossOp_mul_mem hR s b hy))

/-- Vertical strands keep their arrangement. -/
lemma eEnd_capClass (w w' : Triple ν l) (y : StendhalAlgebra P Λ (ν + g)) :
    eEnd P Λ R w (capClass R w' y) = if w = w' then capClass R w' y else 0 := by
  split_ifs with h
  · subst h
    simp [eEnd, capClass]
  · simp [eEnd, capClass, Pi.single_eq_of_ne h]

/-- A dot acts by its diagram below the cap. -/
lemma xEnd_capClass (b : ℕ) (w : Triple ν l) (y : StendhalAlgebra P Λ (ν + g)) :
    xEnd P Λ R b (capClass R w y) = capClass R w (dotOp P Λ g j b w * y) :=
  capLift_capClass _ _ w y

/-- A crossing acts by its diagram below the cap. -/
lemma tauEnd_capClass (hR : HasBlackEdges R) (s : I → kˣ) (b : ℕ) (w : Triple ν l)
    (y : StendhalAlgebra P Λ (ν + g)) :
    tauEnd P Λ R hR s b (capClass R w y) =
      capClass R (w.swap b) (crossOp P Λ g j s b w * y) :=
  capLift_capClass _ _ w y

/-- Elements of the sum are congruent along equal arrangements. -/
lemma capClass_triple {w' : Triple ν l} (h : w = w') (y : StendhalAlgebra P Λ (ν + g)) :
    capClass R w y = capClass R w' y := by
  subst h
  rfl

/-- Swapping two distant pairs of entries in either order gives one list. -/
lemma swapAt_swapAt : ∀ (L : List (Option I)) (a b : ℕ), a + 1 < b →
    KLR.swapAt (KLR.swapAt L b) a = KLR.swapAt (KLR.swapAt L a) b
  | [], a, b, _ => by simp [KLR.swapAt]
  | [x], a, b + 1, _ => by cases a <;> simp [KLR.swapAt]
  | x :: y :: L, 0, b + 2, _ => by simp [KLR.swapAt]
  | x :: y :: L, a + 1, b + 1, h => by simp [KLR.swapAt, swapAt_swapAt (y :: L) a b (by omega)]
  | _, _, 0, h => absurd h (by omega)
  | _ :: _ :: _, 0, 1, h => absurd h (by omega)

/-- Swaps at two distant places commute. -/
lemma swap_swap_comm (w : Triple ν l) {a b : ℕ} (hab : a + 1 < b) :
    (w.swap b).swap a = (w.swap a).swap b :=
  Triple.ext (swapAt_swapAt w.1 a b hab)

variable (P Λ R) in
/-- The values of the generators of the algebra above the cap. -/
def capGen (hR : HasBlackEdges R) (s : I → kˣ) : Gen ν l → Module.End k (CapSum P Λ ν R)
  | .e w => eEnd P Λ R w
  | .x b => xEnd P Λ R b
  | .tau b => tauEnd P Λ R hR s b

/-- An endomorphism scales the diagrams below `w` by `f`. -/
def Scales (w : Triple ν l) (F : Module.End k (CapSum P Λ ν R))
    (f : StendhalAlgebra P Λ (ν + g)) : Prop :=
  ∀ y, F (capClass R w y) = capClass R w (f * y)

/-- Products scale by products. -/
lemma Scales.mul {F F' : Module.End k (CapSum P Λ ν R)} {f f' : StendhalAlgebra P Λ (ν + g)}
    (h : Scales w F f) (h' : Scales w F' f') : Scales w (F * F') (f * f') := fun y => by
  rw [Module.End.mul_apply, h' y, h, mul_assoc]

/-- Powers scale by powers. -/
lemma Scales.pow {F : Module.End k (CapSum P Λ ν R)} {f : StendhalAlgebra P Λ (ν + g)}
    (h : Scales w F f) : ∀ n : ℕ, Scales w (F ^ n) (f ^ n)
  | 0 => fun y => by simp
  | n + 1 => by rw [pow_succ, pow_succ]; exact (h.pow n).mul h

/-- Sums scale by sums. -/
lemma Scales.sum {ι : Type*} {S : Finset ι} {F : ι → Module.End k (CapSum P Λ ν R)}
    {f : ι → StendhalAlgebra P Λ (ν + g)} (h : ∀ c ∈ S, Scales w (F c) (f c)) :
    Scales w (∑ c ∈ S, F c) (∑ c ∈ S, f c) := fun y => by
  rw [Finset.sum_mul, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun c hc => h c hc y

/-- Multiples scale by multiples. -/
lemma Scales.smul {F : Module.End k (CapSum P Λ ν R)} {f : StendhalAlgebra P Λ (ν + g)}
    (h : Scales w F f) (c : k) : Scales w (c • F) (c • f) := fun y => by
  rw [smul_mul_assoc, map_smul, LinearMap.smul_apply, h]

/-- A dot scales. -/
lemma scales_xEnd (b : ℕ) : Scales w (xEnd P Λ R b) (dotOp P Λ g j b w) :=
  fun y => xEnd_capClass b w y

/-- The values of the generators satisfy the relations of the row above. -/
theorem capGen_rel (hR : HasBlackEdges R) {s : I → kˣ} (hs : HasFrameLoops P Λ R s ν)
    ⦃A B : FreeAlgebra k (Gen ν l)⦄ (h : Rel P (Λ ∘ gapSkip j) ν A B) :
    FreeAlgebra.lift k (capGen P Λ R hR s) A = FreeAlgebra.lift k (capGen P Λ R hR s) B := by
  refine capSum_hom_ext fun w y => ?_
  cases h with
  | e_mul_e u v =>
    simp only [map_mul, apply_ite (FreeAlgebra.lift k _), map_zero, FreeAlgebra.lift_ι_apply,
      capGen, Module.End.mul_apply, eEnd_capClass]
    rcases eq_or_ne u v with rfl | huv
    · rcases eq_or_ne u w with rfl | huw
      · simp [eEnd_capClass]
      · simp [eEnd_capClass, huw]
    · rw [if_neg huv]
      rcases eq_or_ne v w with rfl | hvw
      · simp [eEnd_capClass, huv]
      · simp [hvw]
  | sum_e =>
    simp [capGen, eEnd_capClass]
  | x_out a ha =>
    simp only [map_zero, FreeAlgebra.lift_ι_apply, capGen, xEnd_capClass, LinearMap.zero_apply]
    have hg := gapPos_le (j : ℕ) w.1
    rw [w.length_eq] at hg
    rw [dotOp_of_ge P Λ j g (by omega),
      StendhalAlgebra.x_out P Λ (by rw [KLR.size_add]; omega), zero_mul, map_zero]
  | tau_out a ha =>
    simp only [map_zero, FreeAlgebra.lift_ι_apply, capGen, tauEnd_capClass, LinearMap.zero_apply]
    have hg := gapPos_le (j : ℕ) w.1
    rw [w.length_eq] at hg
    have hn : w.1[a + 1]? = none := by
      rw [List.getElem?_eq_none_iff, w.length_eq]; omega
    rcases lt_or_ge (gapPos j w.1) a with hlt | hge
    · rw [crossOp_of_gt P Λ j g s hlt, StendhalAlgebra.tau_out P Λ (by rw [KLR.size_add]; omega),
        zero_mul, map_zero]
    · rcases eq_or_lt_of_le hge with he | hlt'
      · rw [crossOp, if_neg (by omega), if_neg (by omega), if_pos he, hn, zero_mul, map_zero]
      · obtain hb : gapPos j w.1 = a + 1 := by omega
        rcases hv : w.1[a]? with _ | ⟨_ | i⟩
        · rw [crossOp, if_neg (by omega), if_neg (by omega), if_neg (by omega), hv, zero_mul,
            map_zero]
        · rw [crossOp_before_red P Λ j g s hb hv, zero_mul, map_zero]
        · rw [crossOp_before P Λ j g s hb hv,
            StendhalAlgebra.tau_out P Λ (by rw [KLR.size_add]; omega), zero_mul, zero_mul,
            map_zero]
  | x_mul_e a u =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply, capGen, Module.End.mul_apply, eEnd_capClass,
      xEnd_capClass]
    split_ifs <;> simp [xEnd_capClass]
  | tau_mul_e a u =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply, capGen, Module.End.mul_apply, eEnd_capClass,
      tauEnd_capClass]
    rcases eq_or_ne u w with rfl | huw
    · simp [tauEnd_capClass]
    · have : u.swap a ≠ w.swap a := fun e => huw (by simpa using congrArg (Triple.swap · a) e)
      simp [huw, this]
  | x_red u l₁ l₂ hu =>
    simp only [map_mul, map_zero, FreeAlgebra.lift_ι_apply, capGen, Module.End.mul_apply,
      eEnd_capClass, LinearMap.zero_apply]
    split_ifs with h
    · subst h
      rw [xEnd_capClass, capClass_eq_zero]
      exact mul_mem_frameKilled_right (dotOp_red_mem hu rfl) y
    · exact map_zero _
  | tau_red u l₁ l₂ hu =>
    simp only [map_mul, map_zero, FreeAlgebra.lift_ι_apply, capGen, Module.End.mul_apply,
      eEnd_capClass, LinearMap.zero_apply]
    split_ifs with h
    · subst h
      rw [tauEnd_capClass, capClass_eq_zero]
      exact mul_mem_frameKilled_right (crossOp_red_mem hR hu rfl) y
    · exact map_zero _
  | x_mul_x a b =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply, capGen, Module.End.mul_apply, xEnd_capClass]
    congr 1
    rw [← mul_assoc, ← mul_assoc]
    congr 1
    unfold dotOp
    split_ifs <;> exact StendhalAlgebra.x_mul_x P Λ _ _
  | tau_mul_tau a b hab =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply, capGen, Module.End.mul_apply, tauEnd_capClass,
      ← mul_assoc, crossOp_mul_crossOp_of_lt hab]
    refine capClass_triple ?_ _
    exact swap_swap_comm w hab
  | tau_mul_x a b hb hb' =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply, capGen, Module.End.mul_apply, xEnd_capClass,
      tauEnd_capClass, ← mul_assoc, crossOp_mul_dotOp_of_ne hb hb']
  | tau_mul_x_left u l₁ l₂ p q hu =>
    simp only [map_mul, map_sub, map_zero, apply_ite (FreeAlgebra.lift k _),
      FreeAlgebra.lift_ι_apply, capGen, Module.End.mul_apply, eEnd_capClass]
    rcases eq_or_ne u w with rfl | huw
    swap
    · split_ifs <;> first | contradiction | simp [eEnd_capClass, huw]
    rw [if_pos rfl, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
      xEnd_capClass, tauEnd_capClass, tauEnd_capClass, xEnd_capClass, ← map_sub, ← mul_assoc,
      ← mul_assoc, ← sub_mul]
    have := mul_mem_frameKilled_right (crossOp_dotOp_left_mem (s := s) hR hu rfl) y
    split_ifs with hpq
    · rw [eEnd_capClass, if_pos rfl]
      have hs' : u.swap l₁.length = u :=
        Triple.ext (by rw [Triple.swap_val_append hu rfl, hu, hpq.1])
      rw [← capClass_triple hs' y]
      refine capClass_congr ?_
      rwa [if_pos hpq, sub_mul, one_mul] at this
    · rw [LinearMap.zero_apply, capClass_eq_zero]
      rwa [if_neg hpq, sub_zero] at this
  | x_mul_tau_left u l₁ l₂ p q hu =>
    simp only [map_mul, map_sub, map_zero, apply_ite (FreeAlgebra.lift k _),
      FreeAlgebra.lift_ι_apply, capGen, Module.End.mul_apply, eEnd_capClass]
    rcases eq_or_ne u w with rfl | huw
    swap
    · split_ifs <;> first | contradiction | simp [eEnd_capClass, huw]
    rw [if_pos rfl, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
      tauEnd_capClass, xEnd_capClass, xEnd_capClass, tauEnd_capClass, ← map_sub, ← mul_assoc,
      ← mul_assoc, ← sub_mul]
    have := mul_mem_frameKilled_right (dotOp_crossOp_left_mem (s := s) hR hu rfl) y
    split_ifs with hpq
    · rw [eEnd_capClass, if_pos rfl]
      have hs' : u.swap l₁.length = u :=
        Triple.ext (by rw [Triple.swap_val_append hu rfl, hu, hpq.1])
      rw [← capClass_triple hs' y]
      refine capClass_congr ?_
      rwa [if_pos hpq, sub_mul, one_mul] at this
    · rw [LinearMap.zero_apply, capClass_eq_zero]
      rwa [if_neg hpq, sub_zero] at this
  | tau_sq_black u l₁ l₂ i i' hu =>
    simp only [map_mul, KLR.map_evalPair, FreeAlgebra.lift_ι_apply, capGen, Module.End.mul_apply,
      eEnd_capClass]
    rcases eq_or_ne u w with rfl | huw
    swap
    · simp [huw]
    simp only [if_true, tauEnd_capClass]
    rw [show KLR.evalPair (P.Q i i') (xEnd P Λ R l₁.length) (xEnd P Λ R (l₁.length + 1))
        (capClass R u y) = capClass R u (KLR.evalPair (P.Q i i') (dotOp P Λ g j l₁.length u)
          (dotOp P Λ g j (l₁.length + 1) u) * y) from
      Scales.sum (fun c _ => (((scales_xEnd _).pow _).mul ((scales_xEnd _).pow _)).smul _) y,
      capClass_triple (Triple.swap_swap u _)]
    refine capClass_congr ?_
    rw [← mul_assoc, ← sub_mul]
    exact mul_mem_frameKilled_right (crossOp_sq_black_mem hR hu rfl) y
  | tau_sq_black_red u l₁ l₂ i m hu hm =>
    simp only [map_mul, map_pow, FreeAlgebra.lift_ι_apply, capGen, Module.End.mul_apply,
      eEnd_capClass]
    rcases eq_or_ne u w with rfl | huw
    swap
    · simp [huw]
    simp only [if_true, tauEnd_capClass]
    rw [(scales_xEnd (w := u) _).pow _ y, capClass_triple (Triple.swap_swap u _)]
    refine capClass_congr ?_
    rw [← mul_assoc, ← sub_mul]
    exact mul_mem_frameKilled_right (crossOp_sq_black_red_mem hR hs hu hm rfl) y
  | tau_sq_red_black u l₁ l₂ i m hu hm =>
    simp only [map_mul, map_pow, FreeAlgebra.lift_ι_apply, capGen, Module.End.mul_apply,
      eEnd_capClass]
    rcases eq_or_ne u w with rfl | huw
    swap
    · simp [huw]
    simp only [if_true, tauEnd_capClass]
    rw [(scales_xEnd (w := u) _).pow _ y, capClass_triple (Triple.swap_swap u _)]
    refine capClass_congr ?_
    rw [← mul_assoc, ← sub_mul]
    exact mul_mem_frameKilled_right (crossOp_sq_red_black_mem hR hs hu hm rfl) y
  | braid_black u l₁ l₂ i i' i'' hu =>
    simp only [map_mul, map_sub, map_zero, apply_ite (FreeAlgebra.lift k _),
      KLR.map_dividedDiff, FreeAlgebra.lift_ι_apply, capGen, Module.End.mul_apply, eEnd_capClass]
    rcases eq_or_ne u w with rfl | huw
    swap
    · split_ifs <;> first | contradiction | simp [eEnd_capClass, huw]
    obtain ⟨-, -, -, -, h5, h6⟩ := swap_braid_triple hu rfl
    simp only [if_true, LinearMap.sub_apply, Module.End.mul_apply, tauEnd_capClass]
    rw [capClass_triple (Triple.ext (h6.trans h5.symm)), ← map_sub, ← mul_assoc, ← mul_assoc,
      ← mul_assoc, ← mul_assoc, ← sub_mul]
    have := mul_mem_frameKilled_right (braid_black_mem (s := s) hR hu rfl) y
    split_ifs with hi
    · rw [Module.End.mul_apply, eEnd_capClass, if_pos rfl,
        show KLR.dividedDiff (P.Q i i') (xEnd P Λ R l₁.length) (xEnd P Λ R (l₁.length + 1))
            (xEnd P Λ R (l₁.length + 2)) (capClass R u y) =
          capClass R u (KLR.dividedDiff (P.Q i i') (dotOp P Λ g j l₁.length u)
            (dotOp P Λ g j (l₁.length + 1) u) (dotOp P Λ g j (l₁.length + 2) u) * y) from
        Scales.sum (fun c _ => ((Scales.sum fun q _ =>
          ((scales_xEnd _).pow _).mul ((scales_xEnd _).pow _)).mul
            ((scales_xEnd _).pow _)).smul _) y,
        capClass_triple (show u = ((u.swap l₁.length).swap (l₁.length + 1)).swap l₁.length from
          Triple.ext (by rw [h5, hu, hi]))]
      refine capClass_congr ?_
      rwa [if_pos hi, sub_mul] at this
    · rw [LinearMap.zero_apply, capClass_eq_zero]
      rwa [if_neg hi, sub_zero] at this
  | braid_red_middle u l₁ l₂ i i' m hu hm =>
    simp only [map_mul, map_sub, map_zero, map_sum, map_pow, apply_ite (FreeAlgebra.lift k _),
      FreeAlgebra.lift_ι_apply, capGen, Module.End.mul_apply, eEnd_capClass]
    rcases eq_or_ne u w with rfl | huw
    swap
    · split_ifs <;> first | contradiction | simp [eEnd_capClass, huw]
    obtain ⟨-, -, -, -, h5, h6⟩ := swap_braid_triple hu rfl
    simp only [if_true, LinearMap.sub_apply, Module.End.mul_apply, tauEnd_capClass]
    rw [capClass_triple (Triple.ext (h6.trans h5.symm)), ← map_sub, ← mul_assoc, ← mul_assoc,
      ← mul_assoc, ← mul_assoc, ← sub_mul]
    have := mul_mem_frameKilled_right (braid_red_middle_mem hR hs hu hm rfl) y
    split_ifs with hi
    · rw [Module.End.mul_apply, eEnd_capClass, if_pos rfl,
        show (∑ c ∈ Finset.range ((Λ ∘ gapSkip j) m i), xEnd P Λ R l₁.length ^ c *
            xEnd P Λ R (l₁.length + 2) ^ ((Λ ∘ gapSkip j) m i - 1 - c) :
              Module.End k (CapSum P Λ ν R)) (capClass R u y) =
          capClass R u ((∑ c ∈ Finset.range ((Λ ∘ gapSkip j) m i),
            dotOp P Λ g j l₁.length u ^ c *
              dotOp P Λ g j (l₁.length + 2) u ^ ((Λ ∘ gapSkip j) m i - 1 - c)) * y) from
        Scales.sum (fun c _ => ((scales_xEnd _).pow _).mul ((scales_xEnd _).pow _)) y,
        capClass_triple (show u = ((u.swap l₁.length).swap (l₁.length + 1)).swap l₁.length from
          Triple.ext (by rw [h5, hu, hi]))]
      refine capClass_congr ?_
      rwa [if_pos hi, sub_mul] at this
    · rw [LinearMap.zero_apply, capClass_eq_zero]
      rwa [if_neg hi, sub_zero] at this
  | braid_red_outer u l₁ l₂ p q r hu hpr =>
    simp only [map_mul, map_sub, map_zero, FreeAlgebra.lift_ι_apply, capGen,
      Module.End.mul_apply, eEnd_capClass]
    rcases eq_or_ne u w with rfl | huw
    swap
    · simp [huw]
    obtain ⟨-, -, -, -, h5, h6⟩ := swap_braid_triple hu rfl
    simp only [if_true, LinearMap.sub_apply, Module.End.mul_apply, tauEnd_capClass,
      LinearMap.zero_apply]
    rw [capClass_triple (Triple.ext (h6.trans h5.symm)), ← map_sub, ← mul_assoc, ← mul_assoc,
      ← mul_assoc, ← mul_assoc, ← sub_mul, capClass_eq_zero]
    exact mul_mem_frameKilled_right (braid_red_outer_mem (s := s) hR hu hpr rfl) y

variable (P Λ R) in
/-- **The algebra above a cap acts on the sum.** -/
def capAction (hR : HasBlackEdges R) {s : I → kˣ} (hs : HasFrameLoops P Λ R s ν) :
    TensorProductAlgebra P (Λ ∘ gapSkip j) ν →ₐ[k] Module.End k (CapSum P Λ ν R) :=
  TensorProductAlgebra.descend (StendhalAlgebra.lift (capGen P Λ R hR s) (capGen_rel hR hs))
    fun u hu => by
      obtain ⟨i, L, hL⟩ := hu
      rw [StendhalAlgebra.e, StendhalAlgebra.lift_mk]
      refine capSum_hom_ext fun w y => ?_
      simp only [capGen, eEnd_capClass, LinearMap.zero_apply]
      split_ifs with h
      swap
      · rfl
      subst h
      rw [capClass_eq_zero, ← one_mul y]
      refine mul_mem_frameKilled_right (carries_one.mem fun z => ?_) y
      rw [one_mul]
      refine Submodule.mem_sup_right ?_
      simp only [violatedPart, LinearMap.mem_ker, AlgHom.toLinearMap_apply]
      refine TensorProductAlgebra.e_eq_zero_of_isViolated P Λ ⟨i, ?_⟩
      rw [insertBox_val, hL]
      obtain ⟨n, hn⟩ : ∃ n, gapPos (j : ℕ) (some i :: L) = n + 1 :=
        ⟨gapPos (j : ℕ) L, by simp [gapPos]⟩
      exact ⟨L.take n ++ z.1 ++ L.drop n, by simp [hn]⟩

variable {hR : HasBlackEdges R} {s : I → kˣ} {hs : HasFrameLoops P Λ R s ν}

/-- Vertical strands act by projection. -/
theorem capAction_e_single (u : Triple ν l) (y : StendhalAlgebra P Λ (ν + g)) :
    capAction P Λ R hR hs (TensorProductAlgebra.e P (Λ ∘ gapSkip j) u) (capClass R w y) =
      if u = w then capClass R w y else 0 := by
  rw [capAction, TensorProductAlgebra.e, TensorProductAlgebra.descend_ofStendhal,
    StendhalAlgebra.e, StendhalAlgebra.lift_mk]
  exact eEnd_capClass u w y

/-- A dot acts by its diagram below the cap. -/
theorem capAction_x_single (b : ℕ) (y : StendhalAlgebra P Λ (ν + g)) :
    capAction P Λ R hR hs
        (TensorProductAlgebra.ofStendhal P (Λ ∘ gapSkip j) ν (x P (Λ ∘ gapSkip j) ν b))
        (capClass R w y) = capClass R w (dotOp P Λ g j b w * y) := by
  rw [capAction, TensorProductAlgebra.descend_ofStendhal, StendhalAlgebra.x,
    StendhalAlgebra.lift_mk]
  exact xEnd_capClass b w y

/-- A crossing acts by its diagram below the cap. -/
theorem capAction_tau_single (b : ℕ) (y : StendhalAlgebra P Λ (ν + g)) :
    capAction P Λ R hR hs
        (TensorProductAlgebra.ofStendhal P (Λ ∘ gapSkip j) ν (tau P (Λ ∘ gapSkip j) ν b))
        (capClass R w y) = capClass R (w.swap b) (crossOp P Λ g j s b w * y) := by
  rw [capAction, TensorProductAlgebra.descend_ofStendhal, StendhalAlgebra.tau,
    StendhalAlgebra.lift_mk]
  exact tauEnd_capClass hR s b w y

end FloerLinks.Webster.Stendhal

end
