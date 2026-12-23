/-
The symmetry of the labelled product from commuting operators of the loops.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Plus.LabelledProduct
import Mathlib.LinearAlgebra.Prod
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Cyclic modules of commuting operators

The operators of the loops act on the complexes of the standard pairs, commute, and commute with
every triangle map at a fixed label.  When they generate these complexes from the tops, the
identity of the two cuts of a rectangle makes the labelled product of the tops symmetric.  Modulo
a nilpotent element the operators flip one band at a time, which is enough to generate.

## Main results

* `FloerAnalysis.Surgery.eq_top_of_flips`: flips modulo a nilpotent element generate.
* `FloerAnalysis.Surgery.eq_reflect_of_operators`: the symmetry of the labelled product.
-/

namespace FloerAnalysis.Surgery

open Submodule

variable {R : Type*} [CommRing R] {ι : Type*}

/-- A submodule that reaches every vector up to multiples of a nilpotent element is everything. -/
theorem eq_top_of_forall_add {M : Type*} [AddCommGroup M] [Module R M] {U : R} (hU : IsNilpotent U)
    {p : Submodule R M} (h : ∀ v, ∃ a ∈ p, ∃ v', v = a + U • v') : p = ⊤ := by
  obtain ⟨N, hN⟩ := hU
  refine eq_top_iff'.2 fun v => ?_
  suffices ∀ n, ∀ v, ∃ a ∈ p, ∃ v', v = a + U ^ n • v' by
    obtain ⟨a, ha, v', rfl⟩ := this N v
    simpa [hN] using ha
  intro n
  induction n with
  | zero => exact fun v => ⟨0, p.zero_mem, v, by simp⟩
  | succ n ih =>
    intro v
    obtain ⟨a, ha, v', rfl⟩ := ih v
    obtain ⟨b, hb, v'', rfl⟩ := h v'
    exact ⟨a + U ^ n • b, p.add_mem ha (p.smul_mem _ hb), v'', by
      rw [smul_add, smul_smul, ← pow_succ]; abel⟩

/-- **Flips generate.**  Modulo a nilpotent element every vector of a spanning family other than
the top is the image of one of lower height under one of the operators, and the operators raise
the heights, which are bounded.  Then an invariant submodule with a vector that is the top plus
higher ones modulo the nilpotent element is everything. -/
theorem eq_top_of_flips {M G : Type*} [AddCommGroup M] [Module R M] {U : R} (hU : IsNilpotent U)
    {E : ι → Module.End R M} {e : G → M} (hspan : span R (Set.range e) = ⊤) (height : G → ℕ)
    {bound : ℕ} (hbound : ∀ x, height x ≤ bound) (top : G)
    (hflip : ∀ x, x ≠ top → ∃ i y v, height x = height y + 1 ∧ E i (e y) = e x + U • v)
    (hraise : ∀ i y,
      E i (e y) ∈ span R (e '' {x | height y < height x}) ⊔
        LinearMap.range (U • (LinearMap.id : M →ₗ[R] M)))
    {p : Submodule R M} {v₀ : M} (hv₀ : v₀ ∈ p)
    (hlead : v₀ - e top ∈
      span R (e '' {x | height top < height x}) ⊔ LinearMap.range (U • (LinearMap.id : M →ₗ[R] M)))
    (hinv : ∀ i, ∀ v ∈ p, E i v ∈ p) : p = ⊤ := by
  refine eq_top_of_forall_add hU ?_
  set T : Submodule R M := LinearMap.range (U • (LinearMap.id : M →ₗ[R] M)) with hT
  have hTinv : ∀ i, ∀ v ∈ T, E i v ∈ T := by
    rintro i _ ⟨v, rfl⟩
    exact ⟨E i v, by simp⟩
  -- `H h` is the part above the height `h`, up to multiples of the nilpotent element
  set H : ℕ → Submodule R M := fun h => span R (e '' {x | h < height x}) ⊔ T with hH
  have hmono : ∀ {h h'}, h ≤ h' → H h' ≤ H h := fun hh =>
    sup_le_sup_right (span_mono (Set.image_mono fun x hx => lt_of_le_of_lt hh hx)) T
  have hEH : ∀ i {h h'}, h' ≤ h + 1 → ∀ v ∈ H h, E i v ∈ H h' := by
    intro i h h' hh v hv
    refine (map_le_iff_le_comap.1 (?_ : map (E i) (H h) ≤ H h')) hv
    rw [hH, Submodule.map_sup, map_span]
    refine sup_le (span_le.2 ?_) (le_sup_of_le_right (map_le_iff_le_comap.2 (hTinv i)))
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact hmono (show h' ≤ height y by have : h < height y := hy; omega) (hraise i y)
  -- the submodule reaches each vector up to higher ones
  have hreach : ∀ n x, height x < n → ∃ a ∈ p, e x - a ∈ H (height x) := by
    intro n
    induction n with
    | zero => exact fun x hx => absurd hx (Nat.not_lt_zero _)
    | succ n ih =>
      intro x hx
      by_cases hxt : x = top
      · subst hxt
        exact ⟨v₀, hv₀, by rw [← neg_sub]; exact (H _).neg_mem hlead⟩
      obtain ⟨i, y, v, hy, hEy⟩ := hflip x hxt
      obtain ⟨a, ha, hay⟩ := ih y (by omega)
      refine ⟨E i a, hinv i a ha, ?_⟩
      rw [show e x - E i a = E i (e y - a) + -(U • v) by rw [map_sub, hEy]; abel]
      exact (H _).add_mem (hEH i hy.le _ hay) ((H _).neg_mem (mem_sup_right ⟨v, rfl⟩))
  -- downwards on the heights
  have hall : ∀ n x, bound < height x + n → e x ∈ p ⊔ T := by
    intro n
    induction n with
    | zero => exact fun x hx => absurd (hbound x) (by omega)
    | succ n ih =>
      intro x hx
      obtain ⟨a, ha, hax⟩ := hreach _ x (Nat.lt_succ_self _)
      have hle : H (height x) ≤ p ⊔ T := by
        refine sup_le (span_le.2 ?_) le_sup_right
        rintro _ ⟨z, hz, rfl⟩
        exact ih z (by have : height x < height z := hz; omega)
      simpa using (p ⊔ T).add_mem (mem_sup_left ha) (hle hax)
  intro v
  obtain ⟨a, ha, b, ⟨v', rfl⟩, rfl⟩ := mem_sup.1 ((span_le.2 (Set.range_subset_iff.2 fun x =>
    hall (bound + 1) x (by omega)) : span R (Set.range e) ≤ p ⊔ T) (hspan.ge (mem_top (x := v))))
  exact ⟨a, ha, v', rfl⟩

universe v

variable {N W X : Type v} [AddCommGroup N] [Module R N] [AddCommGroup W] [Module R W]
  [AddCommGroup X] [Module R X]

/-- **The labelled product is symmetric.**  The commuting operators generate `N` and `W` from
their tops and each value of `a` from the top of its parity in `X`; the maps commute with them,
and `G l (c k) = P (k - l) (a (k + l))`. -/
theorem eq_reflect_of_operators (EN : ι → Module.End R N) (EW : ι → Module.End R W)
    (EX : ι → Module.End R X) (hcN : ∀ i j, Commute (EN i) (EN j))
    (hcW : ∀ i j, Commute (EW i) (EW j)) (hcX : ∀ i j, Commute (EX i) (EX j)) {θ : N} {w : W}
    (x₀ x₁ : X)
    (hN : ∀ p : Submodule R N, θ ∈ p → (∀ i, ∀ v ∈ p, EN i v ∈ p) → p = ⊤)
    (hW : ∀ p : Submodule R W, w ∈ p → (∀ i, ∀ v ∈ p, EW i v ∈ p) → p = ⊤)
    (c : ℤ → N) (G : ℤ → N →ₗ[R] W) (hG : ∀ l i v, G l (EN i v) = EW i (G l v))
    (a : ℤ → X) (P : ℤ → X →ₗ[R] W) (hP : ∀ m i v, P m (EX i v) = EW i (P m v))
    (ha : ∀ n, ∀ p : Submodule R X, (if Even n then x₀ else x₁) ∈ p →
      (∀ i, ∀ v ∈ p, EX i v ∈ p) → a n ∈ p)
    (h : ∀ k l, G l (c k) = P (k - l) (a (k + l))) (h₀ : c 0 = θ) (h₁ : c 1 = θ)
    (hG₀ : Function.Bijective (G 0)) (hG₁ : Function.Bijective (G 1)) (k : ℤ) :
    c k = c (1 - k) := by
  set gen : Set (Module.End R N × Module.End R W × Module.End R X) :=
    Set.range fun i => (EN i, EW i, EX i)
  have hcomm : ∀ u ∈ gen, ∀ v ∈ gen, u * v = v * u := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact Prod.ext (hcN i j) (Prod.ext (hcW i j) (hcX i j))
  set T := Algebra.adjoin R gen
  let _ : CommRing T :=
    { (inferInstance : Ring T) with
      mul_comm := fun u v => Subtype.ext <| by
        have hv : ∀ u' ∈ gen, Commute u' (v : Module.End R N × Module.End R W × Module.End R X) :=
          fun u' hu' => Algebra.commute_of_mem_adjoin_of_forall_mem_commute v.2
            fun v' hv' => hcomm u' hu' v' hv'
        exact (Algebra.commute_of_mem_adjoin_of_forall_mem_commute u.2
          fun u' hu' => (hv u' hu').symm).symm }
  let _ : Module T N := Module.compHom N ((RingHom.fst _ _).comp T.val.toRingHom)
  let _ : Module T W :=
    Module.compHom W (((RingHom.fst _ _).comp (RingHom.snd _ _)).comp T.val.toRingHom)
  let _ : Module T X :=
    Module.compHom X (((RingHom.snd _ _).comp (RingHom.snd _ _)).comp T.val.toRingHom)
  have mem : ∀ i, (EN i, EW i, EX i) ∈ T := fun i => Algebra.subset_adjoin ⟨i, rfl⟩
  -- linear maps that commute with the operators are linear over `T`
  have lin : ∀ {A B : Type v} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
      (πA : (Module.End R N × Module.End R W × Module.End R X) →ₐ[R] Module.End R A)
      (πB : (Module.End R N × Module.End R W × Module.End R X) →ₐ[R] Module.End R B)
      (F : A →ₗ[R] B), (∀ i v, F (πA (EN i, EW i, EX i) v) = πB (EN i, EW i, EX i) (F v)) →
      ∀ (t : T) (v : A), F (πA t.1 v) = πB t.1 (F v) := by
    intro A B _ _ _ _ πA πB F hF t
    refine Algebra.adjoin_induction (p := fun u _ => ∀ v, F (πA u v) = πB u (F v)) ?_ ?_ ?_ ?_ t.2
    · rintro _ ⟨i, rfl⟩
      exact hF i
    · intro r v
      rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply,
        Module.algebraMap_end_apply, map_smul]
    · intro u u' _ _ hu hu' v
      simp [map_add, hu, hu']
    · intro u u' _ _ hu hu' v
      simp [map_mul, hu, hu']
  -- the orbit of a vector is an invariant submodule
  have orbit : ∀ {A : Type v} [AddCommGroup A] [Module R A]
      (π : (Module.End R N × Module.End R W × Module.End R X) →ₐ[R] Module.End R A) (v : A),
      ∃ p : Submodule R A, v ∈ p ∧ (∀ i, ∀ z ∈ p, π (EN i, EW i, EX i) z ∈ p) ∧
        ∀ z ∈ p, ∃ t : T, π t.1 v = z := by
    intro A _ _ π v
    refine ⟨LinearMap.range ((LinearMap.applyₗ v).comp (π.comp T.val).toLinearMap),
      ⟨1, by simp⟩, ?_, fun z ⟨t, ht⟩ => ⟨t, ht⟩⟩
    rintro i _ ⟨t, rfl⟩
    exact ⟨⟨_, mem i⟩ * t, by simp⟩
  have cyclicN : ∀ y, ∃ t : T, t • θ = y := by
    obtain ⟨p, hp, hinv, hmem⟩ := orbit (AlgHom.fst R _ _) θ
    exact fun y => hmem y ((hN p hp hinv).ge mem_top)
  have cyclicW : ∀ y, ∃ t : T, t • w = y := by
    obtain ⟨p, hp, hinv, hmem⟩ := orbit ((AlgHom.fst R _ _).comp (AlgHom.snd R _ _)) w
    exact fun y => hmem y ((hW p hp hinv).ge mem_top)
  have cyclicX : ∀ n, ∃ t : T, t • (if Even n then x₀ else x₁) = a n := fun n => by
    obtain ⟨p, hp, hinv, hmem⟩ := orbit ((AlgHom.snd R _ _).comp (AlgHom.snd R _ _))
      (if Even n then x₀ else x₁)
    exact hmem _ (ha n p hp hinv)
  let G' : ℤ → N →ₗ[T] W := fun l =>
    { toFun := G l
      map_add' := (G l).map_add
      map_smul' := fun t v => lin (AlgHom.fst R _ _)
        ((AlgHom.fst R _ _).comp (AlgHom.snd R _ _)) (G l) (hG l) t v }
  choose B hB using cyclicX
  choose A hA using fun m => cyclicW (P m (if Even m then x₀ else x₁))
  refine eq_reflect_of_cyclic cyclicN cyclicW c G' A B (fun k l => ?_) h₀ h₁ hG₀ hG₁ k
  show G l (c k) = _
  rw [h k l, mul_comm, mul_smul, hA, ← hB]
  refine (lin ((AlgHom.snd R _ _).comp (AlgHom.snd R _ _))
    ((AlgHom.fst R _ _).comp (AlgHom.snd R _ _)) (P (k - l)) (hP _) (B (k + l)) _).trans ?_
  simp [Int.even_sub, Int.even_add]
  rfl

end FloerAnalysis.Surgery
