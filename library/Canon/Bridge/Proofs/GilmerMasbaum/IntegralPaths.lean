/-
Integrality of the paths of forks of Temperley–Lieb morphisms.
-/
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.StablePaths

/-!
# Paths of forks with coefficients in a subring

When a subring of the field holds the loop value, the quantum integers below the order and their
inverses, the Jones–Wenzl idempotents, the forks, the merges and their paths are combinations of
diagrams with coefficients in the subring, and a closed path followed by its own merges is a unit
of the subring.

## Main definitions

* `Canon.TL.integralHoms R δ n m`: the morphisms with coefficients in `R`;
* `Canon.TL.stableIntegralHoms R δ n m`: their stable tangles.

## Main results

* `Canon.TL.forkPath_mem_stableIntegralHoms`, `Canon.TL.mergePath_mem_stableIntegralHoms`
* `Canon.TL.exists_mergePath_mul_forkPath_self`
-/

noncomputable section

open CategoryTheory Finset
open Canon.PlanarMatching (petalSize)

namespace Canon.TL

variable {K : Type*} [Field K] (R : Subring K) {δ : K}

variable (δ) in
/-- The morphisms that are combinations of diagrams with coefficients in `R`. -/
def integralHoms (n m : ℕ) : Submodule R (TLCat.of δ n ⟶ TLCat.of δ m) :=
  Submodule.span R (Set.range (diagram δ (n := n) (m := m)))

variable {R} {n m p : ℕ}

theorem diagram_mem_integralHoms (D : PlanarMatching n m) :
    diagram δ D ∈ integralHoms R δ n m :=
  Submodule.subset_span ⟨D, rfl⟩

theorem id_mem_integralHoms (n : ℕ) : 𝟙 (TLCat.of δ n) ∈ integralHoms R δ n n := by
  rw [← diagram_id]
  exact diagram_mem_integralHoms _

theorem smul_mem_integralHoms {c : K} (hc : c ∈ R) {f : TLCat.of δ n ⟶ TLCat.of δ m}
    (hf : f ∈ integralHoms R δ n m) : c • f ∈ integralHoms R δ n m :=
  Submodule.smul_mem _ (⟨c, hc⟩ : R) hf

theorem mem_integralHoms_top (f : TLCat.of δ n ⟶ TLCat.of δ m) :
    f ∈ integralHoms (⊤ : Subring K) δ n m := by
  induction f using hom_induction with
  | h0 => exact zero_mem _
  | hadd _ _ h h' => exact add_mem h h'
  | hsingle D c => exact smul_mem_integralHoms (Subring.mem_top c) (diagram_mem_integralHoms D)

/-- A property closed under sums and multiples from `R` holds on integral morphisms if it holds
on diagrams. -/
theorem integralHoms_induction {motive : ∀ f, f ∈ integralHoms R δ n m → Prop}
    (diag : ∀ D, motive (diagram δ D) (diagram_mem_integralHoms D))
    (zero : motive 0 (zero_mem _))
    (add : ∀ f g hf hg, motive f hf → motive g hg → motive (f + g) (add_mem hf hg))
    (smul : ∀ (c : K) (hc : c ∈ R) f hf, motive f hf →
      motive (c • f) (smul_mem_integralHoms hc hf))
    {f : TLCat.of δ n ⟶ TLCat.of δ m} (hf : f ∈ integralHoms R δ n m) : motive f hf := by
  refine Submodule.span_induction (p := motive) ?_ zero add (fun c f h => smul c.1 c.2 f h) hf
  rintro _ ⟨D, rfl⟩
  exact diag D

variable (hδR : δ ∈ R)
include hδR

theorem comp_mem_integralHoms {f : TLCat.of δ n ⟶ TLCat.of δ m} {g : TLCat.of δ m ⟶ TLCat.of δ p}
    (hf : f ∈ integralHoms R δ n m) (hg : g ∈ integralHoms R δ m p) :
    f ≫ g ∈ integralHoms R δ n p := by
  induction hf using integralHoms_induction with
  | diag D =>
    induction hg using integralHoms_induction with
    | diag E =>
      rw [diagram_comp]
      exact smul_mem_integralHoms (pow_mem hδR _) (diagram_mem_integralHoms _)
    | zero => simp
    | add g g' _ _ h h' => rw [Preadditive.comp_add]; exact add_mem h h'
    | smul c hc g _ h => rw [Linear.comp_smul]; exact smul_mem_integralHoms hc h
  | zero => simp
  | add f f' _ _ h h' => rw [Preadditive.add_comp]; exact add_mem h h'
  | smul c hc f _ h => rw [Linear.smul_comp]; exact smul_mem_integralHoms hc h

/-- Closure traces of integral morphisms lie in `R`. -/
theorem closureTrace_mem_of_mem_integralHoms {f : TLCat.of δ n ⟶ TLCat.of δ n}
    (hf : f ∈ integralHoms R δ n n) : closureTrace f ∈ R := by
  induction hf using integralHoms_induction with
  | diag D => rw [closureTrace_diagram]; exact pow_mem hδR _
  | zero => simp
  | add f f' _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul c hc f _ h => rw [map_smul]; exact mul_mem hc h

omit hδR

theorem padRight_mem_integralHoms {k N M : ℕ} (hN : n + k = N) (hM : m + k = M)
    {f : TLCat.of δ n ⟶ TLCat.of δ m} (hf : f ∈ integralHoms R δ n m) :
    padRight k hN hM f ∈ integralHoms R δ N M := by
  induction hf using integralHoms_induction with
  | diag D =>
    rw [padRight_apply, tensorHom_diagram_id, castHom_diagram]
    exact diagram_mem_integralHoms _
  | zero => simp
  | add f f' _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul c hc f _ h => rw [map_smul]; exact smul_mem_integralHoms hc h

theorem tensorHom_id_mem_integralHoms (i : ℕ) {f : TLCat.of δ n ⟶ TLCat.of δ m}
    (hf : f ∈ integralHoms R δ n m) :
    tensorHom δ (𝟙 (TLCat.of δ i)) f ∈ integralHoms R δ (i + n) (i + m) := by
  induction hf using integralHoms_induction with
  | diag D => rw [tensorHom_id_diagram]; exact diagram_mem_integralHoms _
  | zero => simp [tensorHom_zero]
  | add f f' _ _ h h' => rw [tensorHom_add]; exact add_mem h h'
  | smul c hc f _ h => rw [tensorHom_smul]; exact smul_mem_integralHoms hc h

variable (R δ) in
/-- The stable tangles of the morphisms with coefficients in `R`. -/
def stableIntegralHoms (n m : ℕ) : Submodule R (StableTangle δ) :=
  (integralHoms R δ n m).map ((stableOf (δ := δ) (n := n) (m := m)).restrictScalars R)

variable {x y : StableTangle δ}

theorem stableOf_mem_stableIntegralHoms {f : TLCat.of δ n ⟶ TLCat.of δ m}
    (hf : f ∈ integralHoms R δ n m) : stableOf f ∈ stableIntegralHoms R δ n m :=
  ⟨f, hf, rfl⟩

theorem one_mem_stableIntegralHoms (n : ℕ) :
    (1 : StableTangle δ) ∈ stableIntegralHoms R δ n n :=
  ⟨𝟙 _, id_mem_integralHoms n, stableOf_id n⟩

theorem pad_mem_stableIntegralHoms {k N M : ℕ} (hN : n + k = N) (hM : m + k = M)
    (hx : x ∈ stableIntegralHoms R δ n m) : x ∈ stableIntegralHoms R δ N M := by
  obtain ⟨f, hf, rfl⟩ := hx
  exact ⟨padRight k hN hM f, padRight_mem_integralHoms hN hM hf, stableOf_padRight hN hM f⟩

theorem sh_mem_stableIntegralHoms (i : ℕ) (hx : x ∈ stableIntegralHoms R δ n m) :
    (stableStrands δ).sh i x ∈ stableIntegralHoms R δ (i + n) (i + m) := by
  obtain ⟨f, hf, rfl⟩ := hx
  exact ⟨_, tensorHom_id_mem_integralHoms i hf, (sh_stableOf i f).symm⟩

include hδR in
theorem mul_mem_stableIntegralHoms (hx : x ∈ stableIntegralHoms R δ m p)
    (hy : y ∈ stableIntegralHoms R δ n m) : x * y ∈ stableIntegralHoms R δ n p := by
  obtain ⟨f, hf, rfl⟩ := hx
  obtain ⟨g, hg, rfl⟩ := hy
  exact ⟨g ≫ f, comp_mem_integralHoms hδR hg hf, (stableOf_mul g f).symm⟩

include hδR in
theorem arcCup_mem_stableIntegralHoms :
    ∀ c : ℕ, (stableStrands δ).arcCup c ∈ stableIntegralHoms R δ 0 (c + c)
  | 0 => by
    rw [StrandShift.arcCup_zero]
    exact one_mem_stableIntegralHoms 0
  | c + 1 => by
    rw [StrandShift.arcCup_succ]
    refine mul_mem_stableIntegralHoms hδR (pad_mem_stableIntegralHoms (k := c) rfl (by omega)
      (sh_mem_stableIntegralHoms c (stableOf_mem_stableIntegralHoms
        (diagram_mem_integralHoms (PlanarMatching.nestedCup 1)))))
      (pad_mem_stableIntegralHoms (k := 0) rfl (by omega) (arcCup_mem_stableIntegralHoms c))

include hδR in
theorem arcCap_mem_stableIntegralHoms :
    ∀ c : ℕ, (stableStrands δ).arcCap c ∈ stableIntegralHoms R δ (c + c) 0
  | 0 => by
    rw [StrandShift.arcCap_zero]
    exact one_mem_stableIntegralHoms 0
  | c + 1 => by
    rw [StrandShift.arcCap_succ]
    refine mul_mem_stableIntegralHoms hδR
      (pad_mem_stableIntegralHoms (k := 0) (by omega) rfl (arcCap_mem_stableIntegralHoms c))
      (pad_mem_stableIntegralHoms (k := c) (by omega) rfl
        (sh_mem_stableIntegralHoms c (stableOf_mem_stableIntegralHoms
          (diagram_mem_integralHoms (PlanarMatching.nestedCap 1)))))

variable {q : Kˣ} {r : ℕ} (hR : ∀ d : ℕ, d < r → qInt q d ∈ R ∧ (qInt q d)⁻¹ ∈ R)
include hδR hR

theorem projection_mem_stableIntegralHoms :
    ∀ {c : ℕ}, c < r → (stableStrands δ).projection q c ∈ stableIntegralHoms R δ c c
  | 0, _ => by
    rw [StrandShift.projection_zero]
    exact one_mem_stableIntegralHoms 0
  | 1, _ => by
    rw [StrandShift.projection_one]
    exact one_mem_stableIntegralHoms 1
  | c + 2, hc => by
    have hP := pad_mem_stableIntegralHoms (k := 1) (N := c + 2) (M := c + 2) rfl rfl
      (projection_mem_stableIntegralHoms (c := c + 1) (by omega))
    have hE : (stableStrands δ).sh c ((stableStrands δ).cup * (stableStrands δ).cap) ∈
        stableIntegralHoms R δ (c + 2) (c + 2) :=
      sh_mem_stableIntegralHoms c (mul_mem_stableIntegralHoms hδR (m := 0)
        (stableOf_mem_stableIntegralHoms (diagram_mem_integralHoms (PlanarMatching.nestedCup 1)))
        (stableOf_mem_stableIntegralHoms (diagram_mem_integralHoms (PlanarMatching.nestedCap 1))))
    rw [StrandShift.projection, Nat.add_sub_cancel]
    refine add_mem hP ?_
    rw [div_eq_mul_inv]
    exact Submodule.smul_mem _ (⟨_, mul_mem (hR (c + 1) (by omega)).1 (hR (c + 2) hc).2⟩ : R)
      (mul_mem_stableIntegralHoms hδR (mul_mem_stableIntegralHoms hδR hP hE) hP)

theorem projections_mem_stableIntegralHoms {a b : ℕ} (ha : a < r) (hb : b < r) :
    (stableStrands δ).projection q a * (stableStrands δ).sh a ((stableStrands δ).projection q b) ∈
      stableIntegralHoms R δ (a + b) (a + b) :=
  mul_mem_stableIntegralHoms hδR
    (pad_mem_stableIntegralHoms rfl rfl (projection_mem_stableIntegralHoms hδR hR ha))
    (sh_mem_stableIntegralHoms a (projection_mem_stableIntegralHoms hδR hR hb))

theorem fork_mem_stableIntegralHoms {x y z a b c : ℕ} (ha : x + y = a) (hb : y + z = b)
    (hc : x + z = c) (ha' : a < r) (hb' : b < r) (hc' : c < r) :
    (stableStrands δ).fork q x y z ∈ stableIntegralHoms R δ c (a + b) := by
  rw [StrandShift.fork_eq q _ ha hb hc]
  exact mul_mem_stableIntegralHoms hδR (mul_mem_stableIntegralHoms hδR
      (projections_mem_stableIntegralHoms hδR hR ha' hb')
      (pad_mem_stableIntegralHoms (k := z) (by omega) (by omega)
        (sh_mem_stableIntegralHoms x (arcCup_mem_stableIntegralHoms hδR y))))
    (projection_mem_stableIntegralHoms hδR hR hc')

theorem merge_mem_stableIntegralHoms {x y z a b c : ℕ} (ha : x + y = a) (hb : y + z = b)
    (hc : x + z = c) (ha' : a < r) (hb' : b < r) (hc' : c < r) :
    (stableStrands δ).merge q x y z ∈ stableIntegralHoms R δ (a + b) c := by
  rw [StrandShift.merge_eq q _ ha hb hc]
  exact mul_mem_stableIntegralHoms hδR (mul_mem_stableIntegralHoms hδR
      (projection_mem_stableIntegralHoms hδR hR hc')
      (pad_mem_stableIntegralHoms (k := z) (by omega) (by omega)
        (sh_mem_stableIntegralHoms x (arcCap_mem_stableIntegralHoms hδR y))))
    (projections_mem_stableIntegralHoms hδR hR ha' hb')

variable {k N : ℕ} {b c : ℕ → ℕ} (hk : k < r)
include hk

theorem forkPath_mem_stableIntegralHoms (h0 : c 0 = 0)
    (hc : ∀ t < N, truncatedCG k (c t) (b t) (c (t + 1)) = 1) :
    (stableStrands δ).forkPath q b c N ∈
      stableIntegralHoms R δ (c N) (∑ t ∈ range N, b t) := by
  induction N with
  | zero => rw [h0]; exact one_mem_stableIntegralHoms 0
  | succ N ih =>
    obtain ⟨x, y, z, ha, hb, hd, hl⟩ := exists_vertex (hc N (by omega))
    rw [StrandShift.forkPath, StrandShift.forkOf_eq q _ ha hb hd]
    exact mul_mem_stableIntegralHoms hδR
      (pad_mem_stableIntegralHoms (k := b N) rfl (sum_range_succ b N).symm
        (ih fun t ht => hc t (by omega)))
      (fork_mem_stableIntegralHoms hδR hR ha hb hd (by omega) (by omega) (by omega))

theorem mergePath_mem_stableIntegralHoms (h0 : c 0 = 0)
    (hc : ∀ t < N, truncatedCG k (c t) (b t) (c (t + 1)) = 1) :
    (stableStrands δ).mergePath q b c N ∈
      stableIntegralHoms R δ (∑ t ∈ range N, b t) (c N) := by
  induction N with
  | zero => rw [h0]; exact one_mem_stableIntegralHoms 0
  | succ N ih =>
    obtain ⟨x, y, z, ha, hb, hd, hl⟩ := exists_vertex (hc N (by omega))
    rw [StrandShift.mergePath, StrandShift.mergeOf_eq q _ ha hb hd]
    exact mul_mem_stableIntegralHoms hδR
      (merge_mem_stableIntegralHoms hδR hR ha hb hd (by omega) (by omega) (by omega))
      (pad_mem_stableIntegralHoms (k := b N) (sum_range_succ b N).symm rfl
        (ih fun t ht => hc t (by omega)))

omit hk hδR in
/-- Quantum factorials below the order are units of the subring. -/
theorem qFactorial_mem {d : ℕ} (hd : d < r) :
    qFactorial q d ∈ R ∧ (qFactorial q d)⁻¹ ∈ R := by
  rw [qFactorial]
  refine ⟨Subring.prod_mem _ fun j hj => (hR _ ?_).1, ?_⟩
  · have := mem_range.1 hj; omega
  · rw [← prod_inv_distrib]
    refine Subring.prod_mem _ fun j hj => (hR _ ?_).2
    have := mem_range.1 hj
    omega

variable (hδ : δ = -qInt q 2) (hq : ∀ d : ℕ, 0 < d → d < k + 2 → qInt q d ≠ 0)
  (hkr : k + 2 ≤ r)
include hδ hq hkr

omit hδR hk in
/-- A path of forks followed by its own merges is a unit of the subring times the idempotent. -/
theorem exists_mergePath_mul_forkPath_self (h0 : c 0 = 0)
    (hc : ∀ t < N, truncatedCG k (c t) (b t) (c (t + 1)) = 1) :
    ∃ u : K, (stableStrands δ).mergePath q b c N * (stableStrands δ).forkPath q b c N =
        u • (stableStrands δ).projection q (c N) ∧ u ≠ 0 ∧ u ∈ R ∧ u⁻¹ ∈ R := by
  induction N with
  | zero =>
    refine ⟨1, ?_, one_ne_zero, one_mem _, by simp [one_mem]⟩
    rw [h0, StrandShift.projection_zero]
    simp [StrandShift.mergePath, StrandShift.forkPath]
  | succ N ih =>
    obtain ⟨u, hu, hu0, huR, huR'⟩ := ih fun t ht => hc t (by omega)
    obtain ⟨x, y, z, ha, hb, hd, hl⟩ := exists_vertex (hc N (by omega))
    set f := qFactorial q with hfdef
    have hf : ∀ {d}, d < k + 2 → f d ≠ 0 := fun h =>
      RobertsDouble.qFactorial_ne_zero_of_lt q hq h
    have hfR : ∀ {d}, d < k + 2 → f d ∈ R ∧ (f d)⁻¹ ∈ R := fun {d} h =>
      qFactorial_mem hR (d := d) (by omega)
    refine ⟨u * ((-1) ^ y * (f x * f y * f z * f (x + y + z + 1)) /
      (f (x + y) * f (y + z) * f (x + z + 1))), ?_, ?_, ?_, ?_⟩
    · rw [StrandShift.mergePath, StrandShift.forkPath, StrandShift.forkOf_eq q _ ha hb hd,
        StrandShift.mergeOf_eq q _ ha hb hd, mul_assoc, ← mul_assoc _ _ (StrandShift.fork ..),
        hu, smul_mul_assoc, mul_smul_comm,
        (stableStrands δ).projection_mul_fork hδ hq ha (by omega),
        (stableStrands δ).merge_mul_fork hδ hq (by omega) (by omega) (by omega), smul_smul, hd]
    · exact mul_ne_zero hu0 (div_ne_zero
        (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (mul_ne_zero (mul_ne_zero
          (mul_ne_zero (hf (by omega)) (hf (by omega))) (hf (by omega))) (hf (by omega))))
        (mul_ne_zero (mul_ne_zero (hf (by omega)) (hf (by omega))) (hf (by omega))))
    · rw [div_eq_mul_inv, mul_inv, mul_inv]
      exact mul_mem huR (mul_mem (mul_mem (pow_mem (neg_mem (one_mem R)) _) (mul_mem (mul_mem
        (mul_mem (hfR (by omega)).1 (hfR (by omega)).1) (hfR (by omega)).1) (hfR (by omega)).1))
        (mul_mem (mul_mem (hfR (by omega)).2 (hfR (by omega)).2) (hfR (by omega)).2))
    · rw [mul_inv, inv_div, div_eq_mul_inv, mul_inv, mul_inv, mul_inv, mul_inv]
      refine mul_mem huR' (mul_mem (mul_mem (mul_mem (hfR (by omega)).1 (hfR (by omega)).1)
        (hfR (by omega)).1) (mul_mem ?_ (mul_mem (mul_mem (mul_mem (hfR (by omega)).2
          (hfR (by omega)).2) (hfR (by omega)).2) (hfR (by omega)).2)))
      rw [← inv_pow, show (-1 : K)⁻¹ = -1 by norm_num]
      exact pow_mem (neg_mem (one_mem R)) _

end Canon.TL

end
