import Canon.FockRosly.Bracket
import Canon.LinearAlgebraicGroup.Representation.Sanity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Tests for the Fock–Rosly bracket

* orientations: one end of each edge, so the set of all half-edges is none, nor are both ends of
  one edge; each graph has one, and it and its reversal partition the half-edges;
* `O(G^E)`: it holds the inverse determinant of each factor, for one factor it consists of the
  restrictions of regular functions, two families of factors give the tensor product, and a dense
  subgroup has the same algebra;
* a Fock–Rosly bracket has an orientation, a solution of the Yang–Baxter equation and an invariant
  symmetric part; on one loop it is the bivector of Semenov-Tian-Shansky, and on two loops at a
  vertex the unlinked, linked and nested values of Theorem 7.4 of the source;
* for one loop in `GL₂` and the standard r-matrix of `gl₂` the bracket exists, with the value
  `-1` of `{U₀₀, U₀₁}` at `[[1, 1], [0, 1]]`;
* a derivation of `O(G^E)` is determined by its values on the matrix entries, so there is at most
  one Fock–Rosly bracket for each tensor;
* for two loops `x`, `y` at one vertex whose ends alternate, `G = GL₁` and `r = ½ 1 ⊗ 1` the
  bracket exists and is `{x, y} = x y`, `{x, x} = 0`; the zero bracket and the opposite bracket
  are not Fock–Rosly brackets, and with nested loops the bracket of `x` and `y` is zero;
* on an edge between two vertices only the antisymmetric part of `r` enters, and half-edges at
  different vertices are not coupled.
-/

namespace Combinatorics.CiliatedGraph.BracketSanity

open LinearAlgebraicGroup LinearAlgebraicGroup.RepresentationSanity TensorProduct
open scoped Topology

noncomputable section

section Uniqueness

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)} {E : Type*}

/-- The determinant of one factor, in `O(G^E)`. -/
def detFun (G : Subgroup (GL n ℂ)) (e : E) : powerRegularFunctions G E :=
  ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℂ) • ∏ i, entryFun G e (σ i) i

theorem detFun_apply (e : E) (g : E → G) :
    (detFun G e).1 g = ((g e : GL n ℂ) : Matrix n n ℂ).det := by
  rw [Matrix.det_apply', detFun]
  simp [entryFun, Finset.sum_apply, Finset.prod_apply]

/-- A derivation of `O(G^E)` that kills the matrix entries is zero. -/
theorem derivation_eq_zero_of_entryFun
    (δ : powerRegularFunctions G E →ₗ[ℂ] powerRegularFunctions G E)
    (hmul : ∀ a b, δ (a * b) = δ a * b + a * δ b) (h : ∀ e i j, δ (entryFun G e i j) = 0) :
    δ = 0 := by
  have h1 : δ 1 = 0 := by simpa using hmul 1 1
  have hprod : ∀ (s : Finset n) (F : n → powerRegularFunctions G E), (∀ i, δ (F i) = 0) →
      δ (∏ i ∈ s, F i) = 0 := by
    classical
    intro s F hF
    induction s using Finset.induction_on with
    | empty => simpa using h1
    | insert a s ha ih => rw [Finset.prod_insert ha, hmul, hF, ih, zero_mul, mul_zero, add_zero]
  have halg : ∀ (c : ℂ) (hc : algebraMap ℂ ((E → G) → ℂ) c ∈ powerRegularFunctions G E),
      δ ⟨_, hc⟩ = 0 := fun c hc => by
    have : (⟨_, hc⟩ : powerRegularFunctions G E) = c • 1 :=
      Subtype.ext (Algebra.algebraMap_eq_smul_one c)
    rw [this, map_smul, h1, smul_zero]
  refine LinearMap.ext fun a => ?_
  rw [LinearMap.zero_apply]
  obtain ⟨a, ha⟩ := a
  suffices ∀ a (ha : a ∈ powerRegularFunctions G E), δ ⟨a, ha⟩ = 0 from this a ha
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | algebraMap c => exact halg c _
  | add x y hx hy px py =>
    rw [show (⟨x + y, _⟩ : powerRegularFunctions G E) = ⟨x, hx⟩ + ⟨y, hy⟩ from rfl, map_add, px,
      py, add_zero]
  | mul x y hx hy px py =>
    rw [show (⟨x * y, _⟩ : powerRegularFunctions G E) = ⟨x, hx⟩ * ⟨y, hy⟩ from rfl, hmul, px, py,
      zero_mul, mul_zero, add_zero]
  | mem x hx =>
    obtain ⟨⟨e, f, hf⟩, rfl⟩ := hx
    have hm : ∀ f ∈ regularFunctions n ℂ, (fun g : E → G => f (g e)) ∈ powerRegularFunctions G E :=
      fun f hf => Algebra.subset_adjoin ⟨(e, ⟨f, hf⟩), rfl⟩
    suffices ∀ f (hf : f ∈ regularFunctions n ℂ), δ ⟨_, hm f hf⟩ = 0 from this f hf
    intro f hf
    induction hf using Algebra.adjoin_induction with
    | algebraMap c => exact halg c (hm _ ((regularFunctions n ℂ).algebraMap_mem c))
    | add x y hx hy px py =>
      rw [show (⟨_, hm (x + y) (add_mem hx hy)⟩ : powerRegularFunctions G E) =
          ⟨_, hm x hx⟩ + ⟨_, hm y hy⟩
        from rfl, map_add, px, py, add_zero]
    | mul x y hx hy px py =>
      rw [show (⟨_, hm (x * y) (mul_mem hx hy)⟩ : powerRegularFunctions G E) =
          ⟨_, hm x hx⟩ * ⟨_, hm y hy⟩
        from rfl, hmul, px, py, zero_mul, mul_zero, add_zero]
    | mem x hx =>
      rcases hx with ⟨⟨i, j⟩, rfl⟩ | rfl
      · exact h e i j
      · have hd : δ (detFun G e) = 0 := by
          rw [detFun, map_sum]
          exact Finset.sum_eq_zero fun σ _ => by
            rw [map_smul, hprod _ _ fun i => h e _ _, smul_zero]
        set v : powerRegularFunctions G E := ⟨_, hm _ (Algebra.subset_adjoin (Or.inr rfl))⟩
        have hvd : v * detFun G e = 1 := Subtype.ext (funext fun g => by
          change (((g e : GL n ℂ) : Matrix n n ℂ).det)⁻¹ * (detFun G e).1 g = 1
          rw [detFun_apply]
          exact inv_mul_cancel₀ ((Matrix.isUnit_iff_isUnit_det _).mp
            (g e : GL n ℂ).isUnit).ne_zero)
        have hz : δ v * detFun G e = 0 := by
          have := hmul v (detFun G e)
          rwa [hvd, h1, hd, mul_zero, add_zero, eq_comm] at this
        calc δ v = δ v * (detFun G e * v) := by rw [mul_comm _ v, hvd, mul_one]
          _ = 0 := by rw [← mul_assoc, hz, zero_mul]

/-- Brackets with the same values on matrix entries are equal. -/
theorem bracket_eq_of_entryFun {P P' : PoissonAlgebra ℂ (powerRegularFunctions G E)}
    (h : ∀ e i j f k l, P.bracket (entryFun G e i j) (entryFun G f k l) =
      P'.bracket (entryFun G e i j) (entryFun G f k l)) : P.bracket = P'.bracket := by
  have hskew : ∀ (Q : PoissonAlgebra ℂ (powerRegularFunctions G E)) a b,
      Q.bracket a b = -Q.bracket b a := fun Q a b => by
    have := Q.bracket_self (a + b)
    simp only [map_add, LinearMap.add_apply, Q.bracket_self, zero_add, add_zero] at this
    exact eq_neg_of_add_eq_zero_right this
  have hright : ∀ a, (∀ e i j, P.bracket a (entryFun G e i j) = P'.bracket a (entryFun G e i j)) →
      P.bracket a = P'.bracket a := fun a ha => by
    refine sub_eq_zero.mp (derivation_eq_zero_of_entryFun _ (fun b c => ?_) fun e i j => ?_)
    · simp only [LinearMap.sub_apply, P.leibniz, P'.leibniz]
      ring
    · rw [LinearMap.sub_apply, ha, sub_self]
  refine LinearMap.ext fun a => hright a fun e i j => ?_
  rw [hskew P, hskew P', LinearMap.congr_fun (hright (entryFun G e i j) (h e i j)) a]

theorem isFockRoslyBracket_unique {V H : Type*} [Finite V] [Finite H] (Γ : CiliatedGraph V H)
    {S : Set H} {r : lieAlgebra G ⊗[ℂ] lieAlgebra G}
    {P P' : PoissonAlgebra ℂ (powerRegularFunctions G S)} (hP : Γ.IsFockRoslyBracket G S r P)
    (hP' : Γ.IsFockRoslyBracket G S r P') : P.bracket = P'.bracket :=
  bracket_eq_of_entryFun fun e i j f k l =>
    Subtype.ext (funext fun g => (hP.2.2 e f i j k l g).trans (hP'.2.2 e f i j k l g).symm)

end Uniqueness

section Coordinates

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)} {E E' : Type*}

/-- The inverse determinant of a factor lies in `O(G^E)`. -/
theorem inv_det_mem_powerRegularFunctions (e : E) :
    (fun g : E → G => (((g e : GL n ℂ) : Matrix n n ℂ).det)⁻¹) ∈ powerRegularFunctions G E :=
  Algebra.subset_adjoin ⟨(e, ⟨_, Algebra.subset_adjoin (Or.inr rfl)⟩), rfl⟩

/-- The determinant of a factor is invertible in `O(G^E)`. -/
theorem isUnit_detFun (e : E) : IsUnit (detFun G e) :=
  IsUnit.of_mul_eq_one ⟨_, inv_det_mem_powerRegularFunctions e⟩ (Subtype.ext (funext fun g => by
    change (detFun G e).1 g * (((g e : GL n ℂ) : Matrix n n ℂ).det)⁻¹ = 1
    rw [detFun_apply]
    exact mul_inv_cancel₀
      ((Matrix.isUnit_iff_isUnit_det _).mp (g e : GL n ℂ).isUnit).ne_zero))

/-- On the special linear group the determinant of a factor is `1`. -/
theorem detFun_eq_one (hG : ∀ u ∈ G, ((u : GL n ℂ) : Matrix n n ℂ).det = 1) (e : E) :
    detFun G e = 1 :=
  Subtype.ext (funext fun g => (detFun_apply e g).trans (hG _ (g e).2))

theorem detFun_specialLinearSubgroup (e : E) : detFun (specialLinearSubgroup n) e = 1 :=
  detFun_eq_one (fun _ hu => by simpa [specialLinearSubgroup] using hu) e

/-- For one factor the algebra consists of the restrictions of the regular functions. -/
theorem mem_powerRegularFunctions_unit (a : (Unit → G) → ℂ) :
    a ∈ powerRegularFunctions G Unit ↔
      ∃ f ∈ regularFunctions n ℂ, a = fun g => f (g () : GL n ℂ) := by
  refine ⟨fun ha => ?_, ?_⟩
  · induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨⟨e, f⟩, rfl⟩ := hx
      exact ⟨f, f.2, rfl⟩
    | algebraMap c => exact ⟨_, (regularFunctions n ℂ).algebraMap_mem c, rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨f, hf, rfl⟩ := hx
      obtain ⟨f', hf', rfl⟩ := hy
      exact ⟨_, add_mem hf hf', rfl⟩
    | mul x y _ _ hx hy =>
      obtain ⟨f, hf, rfl⟩ := hx
      obtain ⟨f', hf', rfl⟩ := hy
      exact ⟨_, mul_mem hf hf', rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact Algebra.subset_adjoin ⟨((), ⟨f, hf⟩), rfl⟩

theorem comp_mem_powerRegularFunctions (i : E → E') {a : (E → G) → ℂ}
    (ha : a ∈ powerRegularFunctions G E) :
    (fun g : E' → G => a (g ∘ i)) ∈ powerRegularFunctions G E' := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨⟨e, f⟩, rfl⟩ := hx
    exact Algebra.subset_adjoin ⟨(i e, f), rfl⟩
  | algebraMap c => exact (powerRegularFunctions G E').algebraMap_mem c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

variable (G E E')

/-- The product of a function of one family of factors and one of another family. -/
def juxtapose : powerRegularFunctions G E ⊗[ℂ] powerRegularFunctions G E' →ₗ[ℂ]
    ((E ⊕ E' → G) → ℂ) :=
  TensorProduct.lift (LinearMap.mk₂ ℂ (fun a b g => a.1 (g ∘ Sum.inl) * b.1 (g ∘ Sum.inr))
    (fun _ _ _ => funext fun _ => by simp [add_mul])
    (fun _ _ _ => funext fun _ => by simp [mul_assoc])
    (fun _ _ _ => funext fun _ => by simp [mul_add])
    (fun _ _ _ => funext fun _ => by simp [mul_left_comm]))

/-- `O(G^E) ⊗ O(G^E') → O(G^(E ⊔ E'))` is injective. -/
theorem juxtapose_injective : Function.Injective (juxtapose G E E') := by
  classical
  let b := Module.Basis.ofVectorSpace ℂ (powerRegularFunctions G E')
  intro z w h
  obtain ⟨c, rfl⟩ := (TensorProduct.equivFinsuppOfBasisRight b).symm.surjective z
  obtain ⟨d, rfl⟩ := (TensorProduct.equivFinsuppOfBasisRight b).symm.surjective w
  suffices c = d by rw [this]
  refine Finsupp.ext fun j => Subtype.ext (funext fun x => ?_)
  have hval : ∀ (c : _ →₀ powerRegularFunctions G E) (y : E' → G),
      juxtapose G E E' ((TensorProduct.equivFinsuppOfBasisRight b).symm c) (Sum.elim x y) =
        (Finsupp.linearCombination ℂ b (c.mapRange (fun a => a.1 x) rfl)).1 y := fun c y => by
    rw [TensorProduct.equivFinsuppOfBasisRight_symm_apply, Finsupp.linearCombination_apply,
      Finsupp.sum_mapRange_index (by simp)]
    simp [Finsupp.sum, juxtapose, map_sum, Finset.sum_apply]
  have hx : Finsupp.linearCombination ℂ b (c.mapRange (fun a => a.1 x) rfl) =
      Finsupp.linearCombination ℂ b (d.mapRange (fun a => a.1 x) rfl) :=
    Subtype.ext (funext fun y => by rw [← hval, ← hval, h])
  simpa using DFunLike.congr_fun (b.linearIndependent hx) j

/-- The image of `O(G^E) ⊗ O(G^E')` is all of `O(G^(E ⊔ E'))`. -/
theorem range_juxtapose :
    LinearMap.range (juxtapose G E E') = (powerRegularFunctions G (E ⊕ E')).toSubmodule := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨z, rfl⟩
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      exact (powerRegularFunctions G (E ⊕ E')).mul_mem (comp_mem_powerRegularFunctions Sum.inl a.2)
        (comp_mem_powerRegularFunctions Sum.inr b.2)
    | add z w hz hw => rw [map_add]; exact add_mem hz hw
  · intro F hF
    induction hF using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨⟨e | e, f⟩, rfl⟩ := hx
      · exact ⟨⟨_, Algebra.subset_adjoin ⟨(e, f), rfl⟩⟩ ⊗ₜ 1,
          funext fun g => by simp [juxtapose]⟩
      · exact ⟨1 ⊗ₜ ⟨_, Algebra.subset_adjoin ⟨(e, f), rfl⟩⟩,
          funext fun g => by simp [juxtapose]⟩
    | algebraMap c => exact ⟨c • (1 ⊗ₜ 1), funext fun g => by simp [juxtapose]⟩
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy =>
      obtain ⟨z, rfl⟩ := hx
      obtain ⟨w, rfl⟩ := hy
      clear * -
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add z z' hz hz' => rw [map_add, add_mul]; exact add_mem hz hz'
      | tmul a b =>
        induction w using TensorProduct.induction_on with
        | zero => simp
        | add w w' hw hw' => rw [map_add, mul_add]; exact add_mem hw hw'
        | tmul a' b' => exact ⟨(a * a') ⊗ₜ (b * b'), funext fun g => by simp [juxtapose]; ring⟩

variable {G E E'}

/-- A subgroup dense in a larger one has the same algebra: restriction is bijective. -/
theorem existsUnique_extension [Finite E] {G' : Subgroup (GL n ℂ)} (hle : G ≤ G')
    (hd : (G' : Set (GL n ℂ)) ⊆ @closure _ (zariskiTopology n ℂ) (G : Set (GL n ℂ)))
    (F : powerRegularFunctions G E) :
    ∃! F' : powerRegularFunctions G' E,
      ∀ g : E → G, F'.1 (fun e => ⟨g e, hle (g e).2⟩) = F.1 g := by
  classical
  have hvan : ∀ a ∈ powerRegularFunctions G' E,
      (∀ g : E → G, a (fun e => ⟨g e, hle (g e).2⟩) = 0) → a = 0 := by
    intro a ha
    have hupd : ∀ (g : E → G') (e : E), ∃ f ∈ regularFunctions n ℂ,
        ∀ u : G', a (Function.update g e u) = f u := fun g e => by
      induction ha using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨⟨e', f⟩, rfl⟩ := hx
        by_cases he : e' = e
        · exact ⟨f, f.2, fun u => by simp [he]⟩
        · exact ⟨_, (regularFunctions n ℂ).algebraMap_mem (f.1 (g e')),
            fun u => by simp [he]⟩
      | algebraMap c => exact ⟨_, (regularFunctions n ℂ).algebraMap_mem c, fun u => rfl⟩
      | add x y _ _ hx hy =>
        obtain ⟨f, hf, hf'⟩ := hx
        obtain ⟨k, hk, hk'⟩ := hy
        exact ⟨_, add_mem hf hk, fun u => by simp [hf', hk']⟩
      | mul x y _ _ hx hy =>
        obtain ⟨f, hf, hf'⟩ := hx
        obtain ⟨k, hk, hk'⟩ := hy
        exact ⟨_, mul_mem hf hk, fun u => by simp [hf', hk']⟩
    intro h0
    have key : ∀ s : Finset E, ∀ g : E → G', (∀ e ∉ s, (g e : GL n ℂ) ∈ G) → a g = 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact fun g hg => h0 fun e => ⟨g e, hg e (Finset.notMem_empty e)⟩
      | insert e s he ih =>
        intro g hg
        obtain ⟨f, hf, hf'⟩ := hupd g e
        have hclosed : IsClosed[zariskiTopology n ℂ] {u : GL n ℂ | f u = 0} :=
          (AlgebraicSet.isClosed_iff _ _).mpr ⟨{⟨f, hf⟩}, by ext; simp [AlgebraicSet.zeroLocus]⟩
        have hsub : (G : Set (GL n ℂ)) ⊆ {u | f u = 0} := fun u hu => by
          refine (hf' ⟨u, hle hu⟩).symm.trans (ih _ fun e' he' => ?_)
          by_cases h : e' = e
          · subst h; simpa using hu
          · simpa [h] using hg e' (by simp [h, he'])
        have := (@closure_minimal _ (zariskiTopology n ℂ) _ _ hsub hclosed) (hd (g e).2)
        rw [← Function.update_eq_self e g, hf']
        exact this
    let _ := Fintype.ofFinite E
    exact funext fun g => key Finset.univ g fun e he => absurd (Finset.mem_univ e) he
  obtain ⟨F, hF⟩ := F
  obtain ⟨F', hF', hres⟩ : ∃ F' ∈ powerRegularFunctions G' E,
      ∀ g : E → G, F' (fun e => ⟨g e, hle (g e).2⟩) = F g := by
    induction hF using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨⟨e, f⟩, rfl⟩ := hx
      exact ⟨_, Algebra.subset_adjoin ⟨(e, f), rfl⟩, fun g => rfl⟩
    | algebraMap c => exact ⟨_, (powerRegularFunctions G' E).algebraMap_mem c, fun g => rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨f, hf, hf'⟩ := hx
      obtain ⟨k, hk, hk'⟩ := hy
      exact ⟨_, add_mem hf hk, fun g => by simp [hf', hk']⟩
    | mul x y _ _ hx hy =>
      obtain ⟨f, hf, hf'⟩ := hx
      obtain ⟨k, hk, hk'⟩ := hy
      exact ⟨_, mul_mem hf hk, fun g => by simp [hf', hk']⟩
  refine ⟨⟨F', hF'⟩, hres, fun K hK => Subtype.ext (sub_eq_zero.mp ?_)⟩
  exact hvan _ (sub_mem K.2 hF') fun g => sub_eq_zero.mpr ((hK g).trans (hres g).symm)

end Coordinates

section Graphs

/-- Two loops at one vertex, with half-edges `0`, `2` and `1`, `3`, met in the order of the
numbers: the ends alternate. -/
def linkedLoops : CiliatedGraph Unit (Fin 4) where
  vert _ := ()
  flip h := h + 2
  flip_flip := by decide
  flip_ne := by decide
  order _ := inferInstance

/-- Two loops at one vertex, with half-edges `0`, `3` and `1`, `2`: the second inside the first. -/
def nestedLoops : CiliatedGraph Unit (Fin 4) where
  vert _ := ()
  flip h := 3 - h
  flip_flip := by decide
  flip_ne := by decide
  order _ := inferInstance

/-- One edge between two vertices. -/
def segment : CiliatedGraph (Fin 2) (Fin 2) where
  vert h := h
  flip h := h + 1
  flip_flip := by decide
  flip_ne := by decide
  order _ := inferInstance

theorem isOrientation_linkedLoops : linkedLoops.IsOrientation ({0, 1} : Set (Fin 4)) := by
  intro h
  fin_cases h <;> simp [linkedLoops]

theorem isOrientation_linkedLoops_other : linkedLoops.IsOrientation ({2, 1} : Set (Fin 4)) := by
  intro h
  fin_cases h <;> simp [linkedLoops]

theorem isOrientation_nestedLoops : nestedLoops.IsOrientation ({0, 1} : Set (Fin 4)) := by
  intro h
  fin_cases h <;> simp [nestedLoops]

theorem not_isOrientation_univ : ¬ linkedLoops.IsOrientation (Set.univ : Set (Fin 4)) :=
  fun h => (h 0).mp trivial trivial

theorem not_isOrientation_empty : ¬ linkedLoops.IsOrientation (∅ : Set (Fin 4)) :=
  fun h => (h 0).mpr (Set.notMem_empty _)

/-- The two half-edges of one loop are as many as there are edges, but no orientation. -/
theorem not_isOrientation_loop : ¬ linkedLoops.IsOrientation ({0, 2} : Set (Fin 4)) :=
  fun h => (h 0).mp (by simp) (by simp [linkedLoops])

/-- A set of half-edges is an orientation exactly if it and its reversal partition the half-edges:
it holds one end of each edge, and the reversal the other. -/
theorem isOrientation_iff_isCompl {V H : Type*} [Finite V] [Finite H] (Γ : CiliatedGraph V H)
    (S : Set H) : Γ.IsOrientation S ↔ IsCompl S (Γ.flip '' S) := by
  rw [← eq_compl_iff_isCompl, Set.ext_iff]
  refine forall_congr' fun h => iff_congr Iff.rfl (not_congr ⟨fun hh => ⟨_, hh, Γ.flip_flip h⟩, ?_⟩)
  rintro ⟨k, hk, rfl⟩
  rwa [Γ.flip_flip]

/-- The reversal of an orientation is an orientation. -/
theorem isOrientation_image_flip {V H : Type*} [Finite V] [Finite H] (Γ : CiliatedGraph V H)
    {S : Set H} (hS : Γ.IsOrientation S) : Γ.IsOrientation (Γ.flip '' S) := by
  rw [isOrientation_iff_isCompl] at hS ⊢
  rw [Set.image_image]
  simpa [Γ.flip_flip] using hS.symm

/-- Every ciliated graph has an orientation. -/
theorem exists_isOrientation {V H : Type*} [Finite V] [Finite H] (Γ : CiliatedGraph V H) :
    ∃ S : Set H, Γ.IsOrientation S := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin H
  refine ⟨{h | e h < e (Γ.flip h)}, fun h => ?_⟩
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Γ.flip_flip, not_lt]
  exact ⟨le_of_lt, fun hh => lt_of_le_of_ne hh fun he => Γ.flip_ne h (e.injective he).symm⟩

/-- An orientation holds half of the half-edges. -/
theorem two_mul_ncard_of_isOrientation {V H : Type*} [Finite V] [Finite H]
    (Γ : CiliatedGraph V H) {S : Set H} (hS : Γ.IsOrientation S) :
    2 * S.ncard = Nat.card H := by
  have hc := ((isOrientation_iff_isCompl Γ S).mp hS).compl_eq
  rw [← Set.ncard_add_ncard_compl S, hc, Set.ncard_image_of_injective S
    (Function.LeftInverse.injective Γ.flip_flip), two_mul]

theorem linkedLoops_before_iff (h h' : Fin 4) : linkedLoops.Before h h' ↔ h < h' :=
  ⟨fun ⟨_, hlt⟩ => hlt, fun hlt => ⟨rfl, hlt⟩⟩

theorem nestedLoops_before_iff (h h' : Fin 4) : nestedLoops.Before h h' ↔ h < h' :=
  ⟨fun ⟨_, hlt⟩ => hlt, fun hlt => ⟨rfl, hlt⟩⟩

theorem segment_not_before (h h' : Fin 2) : ¬ segment.Before h h' := by
  rintro ⟨hv, hlt⟩
  have : h = h' := hv
  subst this
  exact lt_irrefl (α := {k : Fin 2 // segment.vert k = segment.vert h}) ⟨h, rfl⟩ hlt

end Graphs

section Segment

variable {n : Type*} [Fintype n] [DecidableEq n] (G : Subgroup (GL n ℂ))

theorem coupling_segment (r : lieAlgebra G ⊗[ℂ] lieAlgebra G) (h h' : Fin 2) :
    coupling segment G r h h' =
      if h = h' then (2 : ℂ)⁻¹ • (r - TensorProduct.comm ℂ _ _ r) else 0 := by
  simp [coupling, segment_not_before]

theorem coupling_linkedLoops (r : lieAlgebra G ⊗[ℂ] lieAlgebra G) :
    coupling linkedLoops G r 0 3 = r ∧
      coupling linkedLoops G r 2 1 = -TensorProduct.comm ℂ _ _ r := by
  simp [coupling, linkedLoops_before_iff]

end Segment

section GLTwo

/-- The group `GL₂`, as a subgroup of itself. -/
abbrev glTwo : Subgroup (GL (Fin 2) ℂ) :=
  ⊤

/-- A matrix unit in the Lie algebra of `GL₂`. -/
def unitTwo (i j : Fin 2) : lieAlgebra glTwo :=
  ⟨Matrix.single i j 1, mem_lieAlgebra_top _⟩

/-- At the source of an edge the matrix is multiplied on the right. -/
theorem endField_source_unitTwo :
    endField glTwo false (Matrix.single 0 1 1) 0 0 (unitTwo 1 0) = 1 := by
  simp [endField, unitTwo]

/-- At the target of an edge the matrix is multiplied on the left, with a sign. -/
theorem endField_target_unitTwo :
    endField glTwo true (Matrix.single 0 1 1) 1 1 (unitTwo 1 0) = -1 := by
  simp [endField, unitTwo]

/-- A half-edge meets itself with half the antisymmetric combination. -/
theorem lift_coupling_unitTwo :
    TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂ (endField glTwo false 1 0 1)
        (endField glTwo false 1 1 0))
      (coupling segment glTwo (unitTwo 0 1 ⊗ₜ[ℂ] unitTwo 1 0) 0 0) = 2⁻¹ := by
  simp [coupling, endField, unitTwo]

end GLTwo

section Loop

/-- One loop at one vertex, its source first. -/
def oneLoop : CiliatedGraph Unit (Fin 2) where
  vert _ := ()
  flip h := h + 1
  flip_flip := by decide
  flip_ne := by decide
  order _ := inferInstance

theorem oneLoop_before_iff (h h' : Fin 2) : oneLoop.Before h h' ↔ h < h' :=
  ⟨fun ⟨_, hlt⟩ => hlt, fun hlt => ⟨rfl, hlt⟩⟩

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)}

/-- On one loop the bracket is that of the bivector `ρ^(ad,ad) + t^(r,l) - t^(l,r)` of
Semenov-Tian-Shansky, for the left and right invariant fields `l`, `r`, `ad = r - l` and the
antisymmetric and symmetric parts `ρ`, `t` of the tensor. -/
theorem bracket_oneLoop {r : lieAlgebra G ⊗[ℂ] lieAlgebra G}
    {P : PoissonAlgebra ℂ (powerRegularFunctions G ({0} : Set (Fin 2)))}
    (hP : oneLoop.IsFockRoslyBracket G {0} r P) (i j k l : n) (g : ({0} : Set (Fin 2)) → G) :
    let U : Matrix n n ℂ := ((g ⟨0, rfl⟩ : GL n ℂ) : Matrix n n ℂ)
    let L := fun i j => endField G false U i j
    let R := fun i j => -endField G true U i j
    let pair := fun p q => TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂ p q)
    (P.bracket (entryFun G ⟨0, rfl⟩ i j) (entryFun G ⟨0, rfl⟩ k l)).1 g =
      pair (R i j - L i j) (R k l - L k l)
          ((2 : ℂ)⁻¹ • (r - TensorProduct.comm ℂ _ _ r)) +
        pair (R i j) (L k l) ((2 : ℂ)⁻¹ • (r + TensorProduct.comm ℂ _ _ r)) -
        pair (L i j) (R k l) ((2 : ℂ)⁻¹ • (r + TensorProduct.comm ℂ _ _ r)) := by
  intro U L R pair
  rw [hP.2.2]
  simp only [Fintype.sum_bool, coupling, oneLoop_before_iff, edgeEnd]
  simp [oneLoop, pair, L, R, U]
  clear hP
  induction r using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp; ring
  | add x y hx hy => simp only [map_add] at hx hy ⊢; linear_combination hx + hy

end Loop

section TwoLoops

/-!
### Two loops at one vertex

The three cases of the mixed bivector in Theorem 7.4 of the source, for any group: with
`ad = R - L` for the fields `R`, `L` on the two sides and `t` the symmetric part of the tensor.
-/

/-- Two loops at one vertex, with half-edges `0`, `1` and `2`, `3`: one after the other. -/
def unlinkedLoops : CiliatedGraph Unit (Fin 4) where
  vert _ := ()
  flip h := ![1, 0, 3, 2] h
  flip_flip := by decide
  flip_ne := by decide
  order _ := inferInstance

theorem unlinkedLoops_before_iff (h h' : Fin 4) : unlinkedLoops.Before h h' ↔ h < h' :=
  ⟨fun ⟨_, hlt⟩ => hlt, fun hlt => ⟨rfl, hlt⟩⟩

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)}

/-- For unlinked loops the bivector is `r^(ad,ad)`. -/
theorem bracket_unlinkedLoops {r : lieAlgebra G ⊗[ℂ] lieAlgebra G}
    {P : PoissonAlgebra ℂ (powerRegularFunctions G ({0, 2} : Set (Fin 4)))}
    (hP : unlinkedLoops.IsFockRoslyBracket G {0, 2} r P) (i j k l : n)
    (g : ({0, 2} : Set (Fin 4)) → G) :
    let X : ({0, 2} : Set (Fin 4)) := ⟨0, by simp⟩
    let Y : ({0, 2} : Set (Fin 4)) := ⟨2, by simp⟩
    let L := fun (e : ({0, 2} : Set (Fin 4))) i j =>
      endField G false ((g e : GL n ℂ) : Matrix n n ℂ) i j
    let R := fun (e : ({0, 2} : Set (Fin 4))) i j =>
      -endField G true ((g e : GL n ℂ) : Matrix n n ℂ) i j
    let pair := fun p q => TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂ p q)
    (P.bracket (entryFun G X i j) (entryFun G Y k l)).1 g =
      pair (R X i j - L X i j) (R Y k l - L Y k l) r := by
  intro X Y L R pair
  rw [hP.2.2]
  simp only [Fintype.sum_bool, coupling, unlinkedLoops_before_iff, edgeEnd]
  simp [unlinkedLoops, pair, L, R, X, Y]
  clear hP
  induction r using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp; ring
  | add x y hx hy => simp only [map_add] at hx hy ⊢; linear_combination hx + hy

/-- For linked loops the bivector is `r^(ad,ad) + 2 t^(R,L)`. -/
theorem bracket_linkedLoops {r : lieAlgebra G ⊗[ℂ] lieAlgebra G}
    {P : PoissonAlgebra ℂ (powerRegularFunctions G ({0, 1} : Set (Fin 4)))}
    (hP : linkedLoops.IsFockRoslyBracket G {0, 1} r P) (i j k l : n)
    (g : ({0, 1} : Set (Fin 4)) → G) :
    let X : ({0, 1} : Set (Fin 4)) := ⟨0, by simp⟩
    let Y : ({0, 1} : Set (Fin 4)) := ⟨1, by simp⟩
    let L := fun (e : ({0, 1} : Set (Fin 4))) i j =>
      endField G false ((g e : GL n ℂ) : Matrix n n ℂ) i j
    let R := fun (e : ({0, 1} : Set (Fin 4))) i j =>
      -endField G true ((g e : GL n ℂ) : Matrix n n ℂ) i j
    let pair := fun p q => TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂ p q)
    let t := (2 : ℂ)⁻¹ • (r + TensorProduct.comm ℂ _ _ r)
    (P.bracket (entryFun G X i j) (entryFun G Y k l)).1 g =
      pair (R X i j - L X i j) (R Y k l - L Y k l) r +
        2 * pair (R X i j) (L Y k l) t := by
  intro X Y L R pair t
  rw [hP.2.2]
  simp only [Fintype.sum_bool, coupling, linkedLoops_before_iff, edgeEnd]
  simp [linkedLoops, pair, t, L, R, X, Y]
  clear hP
  induction r using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp; ring
  | add x y hx hy => simp only [map_add] at hx hy ⊢; linear_combination hx + hy

/-- For nested loops the bivector is `r^(ad,ad) - 2 t^(R,R) + 2 t^(R,L)`. -/
theorem bracket_nestedLoops {r : lieAlgebra G ⊗[ℂ] lieAlgebra G}
    {P : PoissonAlgebra ℂ (powerRegularFunctions G ({0, 1} : Set (Fin 4)))}
    (hP : nestedLoops.IsFockRoslyBracket G {0, 1} r P) (i j k l : n)
    (g : ({0, 1} : Set (Fin 4)) → G) :
    let X : ({0, 1} : Set (Fin 4)) := ⟨0, by simp⟩
    let Y : ({0, 1} : Set (Fin 4)) := ⟨1, by simp⟩
    let L := fun (e : ({0, 1} : Set (Fin 4))) i j =>
      endField G false ((g e : GL n ℂ) : Matrix n n ℂ) i j
    let R := fun (e : ({0, 1} : Set (Fin 4))) i j =>
      -endField G true ((g e : GL n ℂ) : Matrix n n ℂ) i j
    let pair := fun p q => TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂ p q)
    let t := (2 : ℂ)⁻¹ • (r + TensorProduct.comm ℂ _ _ r)
    (P.bracket (entryFun G X i j) (entryFun G Y k l)).1 g =
      pair (R X i j - L X i j) (R Y k l - L Y k l) r -
        2 * pair (R X i j) (R Y k l) t + 2 * pair (R X i j) (L Y k l) t := by
  intro X Y L R pair t
  rw [hP.2.2]
  simp only [Fintype.sum_bool, coupling, nestedLoops_before_iff, edgeEnd]
  simp [nestedLoops, pair, t, L, R, X, Y]
  clear hP
  induction r using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp; ring
  | add x y hx hy => simp only [map_add] at hx hy ⊢; linear_combination hx + hy

end TwoLoops

section Clauses

attribute [local instance] LieRing.ofAssociativeRing

/-- A graph without edges. -/
def noEdges : CiliatedGraph Unit (Fin 0) where
  vert _ := ()
  flip h := h
  flip_flip h := h.elim0
  flip_ne h := h.elim0
  order _ := inferInstance

/-- The zero bracket. -/
def zeroBracket (A : Type*) [CommRing A] [Algebra ℂ A] : PoissonAlgebra ℂ A where
  bracket := 0
  bracket_self _ := rfl
  jacobi _ _ _ := by simp
  leibniz _ _ _ := by simp

/-- Without an orientation there is no Fock–Rosly bracket. -/
theorem not_isFockRoslyBracket_empty_sources :
    ¬ linkedLoops.IsFockRoslyBracket (⊤ : Subgroup (GL (Fin 2) ℂ)) (∅ : Set (Fin 4)) 0
      (zeroBracket _) :=
  fun h => not_isOrientation_empty h.1

/-- The antisymmetric tensor `E₀₁ ∧ E₁₀` is no r-matrix: the Yang–Baxter equation fails. -/
theorem not_isFockRoslyBracket_wedge :
    ¬ noEdges.IsFockRoslyBracket glTwo (∅ : Set (Fin 0))
      (unitTwo 0 1 ⊗ₜ[ℂ] unitTwo 1 0 - unitTwo 1 0 ⊗ₜ[ℂ] unitTwo 0 1) (zeroBracket _) := by
  intro h
  let c : Fin 2 → Fin 2 → lieAlgebra glTwo →ₗ[ℂ] ℂ := fun i j =>
    Matrix.entryLinearMap ℂ ℂ i j ∘ₗ
      ((lieAlgebra glTwo).incl : lieAlgebra glTwo →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
  have key := congrArg (TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂ (c 0 0)
    (TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂ (c 0 1) (c 1 0))))) h.2.1.1
  simp [LieAlgebra.classicalYangBaxter, LieModule.toModuleHom_apply, c, unitTwo,
    TensorProduct.tmul_sub, TensorProduct.sub_tmul, Ring.lie_def] at key

/-- The tensor `E₀₁ ⊗ E₀₁` solves the equation, but its symmetric part is not invariant. -/
theorem not_isFockRoslyBracket_square :
    ¬ noEdges.IsFockRoslyBracket glTwo (∅ : Set (Fin 0))
      (unitTwo 0 1 ⊗ₜ[ℂ] unitTwo 0 1) (zeroBracket _) := by
  intro h
  let c : Fin 2 → Fin 2 → lieAlgebra glTwo →ₗ[ℂ] ℂ := fun i j =>
    Matrix.entryLinearMap ℂ ℂ i j ∘ₗ
      ((lieAlgebra glTwo).incl : lieAlgebra glTwo →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
  have key := congrArg (TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂ (c 0 0) (c 0 1)))
    (h.2.1.2 (unitTwo 1 0))
  simp [c, unitTwo, Ring.lie_def] at key

end Clauses

section LoopTwo

/-!
### The bracket of one loop in `GL₂`

With the standard r-matrix `E₀₁ ⊗ E₁₀ + ½ (E₀₀ ⊗ E₀₀ + E₁₁ ⊗ E₁₁)` of `gl₂` the bracket of
Semenov-Tian-Shansky exists. Here left and right fields differ and the symmetric part is not
central.
-/

attribute [local instance] LieRing.ofAssociativeRing

/-- The edge of the loop. -/
abbrev loopEdge : Set (Fin 2) :=
  {0}

/-- The algebra of the functions on `GL₂`, as the power over one edge. -/
abbrev LoopFun : Subalgebra ℂ ((loopEdge → glTwo) → ℂ) :=
  powerRegularFunctions glTwo loopEdge

/-- The edge, as an element of the set. -/
abbrev theEdge : loopEdge :=
  ⟨0, rfl⟩

/-- An entry of the matrix of the loop. -/
def coord (i j : Fin 2) : LoopFun :=
  entryFun glTwo theEdge i j

/-- A flow on `GL₂` whose velocity in each entry is regular gives a derivation. -/
theorem exists_derivation (φ : ℂ → GL (Fin 2) ℂ → GL (Fin 2) ℂ) (hφ : ∀ u, φ 0 u = u)
    (L : Fin 2 → Fin 2 → GL (Fin 2) ℂ → ℂ) (hL : ∀ i j, L i j ∈ regularFunctions (Fin 2) ℂ)
    (hd : ∀ u i j, HasDerivAt (fun t => (φ t u : Matrix (Fin 2) (Fin 2) ℂ) i j) (L i j u) 0) :
    ∃ δ : LoopFun →ₗ[ℂ] LoopFun, (∀ a b, δ (a * b) = δ a * b + a * δ b) ∧
      ∀ i j g, (δ (coord i j)).1 g = L i j (g theEdge : GL (Fin 2) ℂ) := by
  have he : ∀ i j, (fun u : GL (Fin 2) ℂ => (u : Matrix (Fin 2) (Fin 2) ℂ) i j) ∈
      regularFunctions (Fin 2) ℂ := fun i j => Algebra.subset_adjoin (Or.inl ⟨(i, j), rfl⟩)
  have hreg : ∀ f ∈ regularFunctions (Fin 2) ℂ, ∃ k ∈ regularFunctions (Fin 2) ℂ,
      ∀ u, HasDerivAt (fun t => f (φ t u)) (k u) 0 := by
    intro f hf
    induction hf using Algebra.adjoin_induction with
    | algebraMap c => exact ⟨0, zero_mem _, fun u => hasDerivAt_const (0 : ℂ) c⟩
    | add x y _ _ px py =>
      obtain ⟨a, ha, ha'⟩ := px
      obtain ⟨b, hb, hb'⟩ := py
      exact ⟨a + b, add_mem ha hb, fun u => (ha' u).add (hb' u)⟩
    | mul x y hx hy px py =>
      obtain ⟨a, ha, ha'⟩ := px
      obtain ⟨b, hb, hb'⟩ := py
      refine ⟨a * y + x * b, add_mem (mul_mem ha hy) (mul_mem hx hb), fun u => ?_⟩
      have h := (ha' u).mul (hb' u)
      simp only [hφ] at h
      exact h
    | mem x hx =>
      rcases hx with ⟨⟨i, j⟩, rfl⟩ | rfl
      · exact ⟨L i j, hL i j, fun u => hd u i j⟩
      · let e : Fin 2 → Fin 2 → GL (Fin 2) ℂ → ℂ := fun i j u =>
          (u : Matrix (Fin 2) (Fin 2) ℂ) i j
        let v : GL (Fin 2) ℂ → ℂ := fun u => ((u : Matrix (Fin 2) (Fin 2) ℂ).det)⁻¹
        refine ⟨-((L 0 0 * e 1 1 + e 0 0 * L 1 1 - (L 0 1 * e 1 0 + e 0 1 * L 1 0)) * (v * v)),
          neg_mem (mul_mem (sub_mem (add_mem (mul_mem (hL _ _) (he _ _))
            (mul_mem (he _ _) (hL _ _))) (add_mem (mul_mem (hL _ _) (he _ _))
            (mul_mem (he _ _) (hL _ _)))) (mul_mem (Algebra.subset_adjoin (Or.inr rfl))
              (Algebra.subset_adjoin (Or.inr rfl)))), fun u => ?_⟩
        have h := (((hd u 0 0).mul (hd u 1 1)).sub ((hd u 0 1).mul (hd u 1 0))).inv
          (show (φ 0 u : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (φ 0 u : Matrix (Fin 2) (Fin 2) ℂ) 1 1 -
            (φ 0 u : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * (φ 0 u : Matrix (Fin 2) (Fin 2) ℂ) 1 0 ≠ 0
            by rw [← Matrix.det_fin_two]
               exact ((Matrix.isUnit_iff_isUnit_det _).mp (φ 0 u).isUnit).ne_zero)
        simp only [hφ] at h
        refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
        · simp only [Pi.neg_apply, Pi.mul_apply, Pi.sub_apply, Pi.add_apply, e, v,
            Matrix.det_fin_two, hφ]
          rw [inv_eq_one_div]
          ring_nf
          simp only [inv_pow]
          ring
        · simp [Matrix.det_fin_two]
  let move : ℂ → (loopEdge → glTwo) → loopEdge → glTwo := fun t g e =>
    ⟨φ t (g e : GL (Fin 2) ℂ), Subgroup.mem_top _⟩
  have hmove : ∀ g, move 0 g = g := fun g => funext fun e => Subtype.ext (hφ _)
  have hex : ∀ a : LoopFun, ∃ b : LoopFun, ∀ g,
      HasDerivAt (fun t => a.1 (move t g)) (b.1 g) 0 := by
    suffices ∀ a ∈ LoopFun, ∃ b ∈ LoopFun, ∀ g, HasDerivAt (fun t => a (move t g)) (b g) 0 by
      intro a
      obtain ⟨b, hb, h⟩ := this a.1 a.2
      exact ⟨⟨b, hb⟩, h⟩
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | algebraMap c => exact ⟨0, zero_mem _, fun g => hasDerivAt_const (0 : ℂ) c⟩
    | add x y _ _ px py =>
      obtain ⟨a, ha, ha'⟩ := px
      obtain ⟨b, hb, hb'⟩ := py
      exact ⟨a + b, add_mem ha hb, fun g => (ha' g).add (hb' g)⟩
    | mul x y hx hy px py =>
      obtain ⟨a, ha, ha'⟩ := px
      obtain ⟨b, hb, hb'⟩ := py
      refine ⟨a * y + x * b, add_mem (mul_mem ha hy) (mul_mem hx hb), fun g => ?_⟩
      have h := (ha' g).mul (hb' g)
      simp only [hmove] at h
      exact h
    | mem x hx =>
      obtain ⟨⟨e, f, hf⟩, rfl⟩ := hx
      obtain ⟨k, hk, hk'⟩ := hreg f hf
      exact ⟨_, Algebra.subset_adjoin ⟨(e, ⟨k, hk⟩), rfl⟩, fun g => hk' _⟩
  choose δ hδ using hex
  refine ⟨{ toFun := δ
            map_add' := fun a b => Subtype.ext (funext fun g =>
              (hδ (a + b) g).unique ((hδ a g).add (hδ b g)))
            map_smul' := fun c a => Subtype.ext (funext fun g =>
              (hδ (c • a) g).unique ((hδ a g).const_mul c)) },
    fun a b => Subtype.ext (funext fun g => (hδ (a * b) g).unique ?_),
    fun i j g => (hδ (coord i j) g).unique (hd _ i j)⟩
  have h := (hδ a g).mul (hδ b g)
  simp only [hmove] at h
  exact h

/-- The exponential of `t` times a matrix unit, as a matrix. -/
def unitCurve (p q : Fin 2) (t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  1 + Matrix.single p q (if p = q then Complex.exp t - 1 else t)

theorem hasDerivAt_unitCurve (p q i j : Fin 2) :
    HasDerivAt (fun t => unitCurve p q t i j) (Matrix.single p q (1 : ℂ) i j) 0 := by
  have h1 : HasDerivAt (fun t => if p = q then Complex.exp t - 1 else t) (1 : ℂ) 0 := by
    by_cases h : p = q
    · simpa [h] using (Complex.hasDerivAt_exp 0).sub_const 1
    · simp only [h, if_false]
      exact hasDerivAt_id' (0 : ℂ)
  simp only [unitCurve, Matrix.add_apply, Matrix.single_apply]
  by_cases h : p = i ∧ q = j
  · simpa [h] using h1.const_add ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j)
  · simpa [h] using hasDerivAt_const (0 : ℂ) ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j)

/-- The exponential of `t` times a matrix unit, in `GL₂`. -/
def unitFlow (p q : Fin 2) (t : ℂ) : GL (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (unitCurve p q t)
    (by fin_cases p <;> fin_cases q <;> simp [unitCurve, Matrix.det_fin_two])

theorem unitFlow_zero (p q : Fin 2) : unitFlow p q 0 = 1 :=
  Units.ext (Matrix.ext fun i j => by simp [unitFlow, unitCurve])

/-- The field of a matrix unit at an end of the loop, on the entries. -/
theorem exists_unitField (b : Bool) (p q : Fin 2) :
    ∃ δ : LoopFun →ₗ[ℂ] LoopFun, (∀ a c, δ (a * c) = δ a * c + a * δ c) ∧
      ∀ i j, δ (coord i j) = if b then -(if i = p then coord q j else 0)
        else if j = q then coord i p else 0 := by
  let L : Fin 2 → Fin 2 → GL (Fin 2) ℂ → ℂ := fun i j u =>
    if b then -(if i = p then (u : Matrix (Fin 2) (Fin 2) ℂ) q j else 0)
      else if j = q then (u : Matrix (Fin 2) (Fin 2) ℂ) i p else 0
  obtain ⟨δ, hmul, hval⟩ := exists_derivation
    (fun t u => if b then unitFlow p q (-t) * u else u * unitFlow p q t)
    (fun u => by cases b <;> simp [unitFlow_zero]) L
    (fun i j => by
      have he : ∀ i j, (fun u : GL (Fin 2) ℂ => (u : Matrix (Fin 2) (Fin 2) ℂ) i j) ∈
          regularFunctions (Fin 2) ℂ := fun i j => Algebra.subset_adjoin (Or.inl ⟨(i, j), rfl⟩)
      cases b <;> simp only [L] <;> split_ifs <;>
        first
          | exact he _ _
          | exact neg_mem (he _ _)
          | exact zero_mem _
          | (simp only [neg_zero]; exact zero_mem _))
    (fun u i j => by
      cases b
      · refine ((HasDerivAt.fun_sum (u := Finset.univ) fun (k : Fin 2) _ => (hasDerivAt_unitCurve p q k j).const_mul
          ((u : Matrix (Fin 2) (Fin 2) ℂ) i k)).congr_deriv ?_).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t => ?_)
        · fin_cases p <;> simp [L, Matrix.single_apply, eq_comm, Fin.sum_univ_two]
        · simp [unitFlow, Matrix.mul_apply]
      · have hneg : ∀ k, HasDerivAt (fun t => unitCurve p q (-t) i k)
            (-Matrix.single p q (1 : ℂ) i k) 0 := fun k => by
          have h := (hasDerivAt_unitCurve p q i k).comp_of_eq (0 : ℂ) (hasDerivAt_neg 0)
            neg_zero.symm
          rw [mul_neg_one] at h
          exact h
        refine ((HasDerivAt.fun_sum (u := Finset.univ) fun (k : Fin 2) _ => (hneg k).mul_const
          ((u : Matrix (Fin 2) (Fin 2) ℂ) k j)).congr_deriv ?_).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t => ?_)
        · fin_cases q <;> simp [L, Matrix.single_apply, eq_comm, Fin.sum_univ_two]
        · simp [unitFlow, Matrix.mul_apply])
  exact ⟨δ, hmul, fun i j => Subtype.ext (funext fun g => by
    rw [hval]
    cases b <;> simp only [L] <;> split_ifs <;> simp [coord, entryFun])⟩

/-- The field of a matrix unit at the source (`false`) or the target (`true`) of the loop. -/
def unitField (b : Bool) (p q : Fin 2) : LoopFun →ₗ[ℂ] LoopFun :=
  (exists_unitField b p q).choose

theorem unitField_mul (b : Bool) (p q : Fin 2) (a c : LoopFun) :
    unitField b p q (a * c) = unitField b p q a * c + a * unitField b p q c :=
  (exists_unitField b p q).choose_spec.1 a c

theorem unitField_coord (b : Bool) (p q i j : Fin 2) :
    unitField b p q (coord i j) = if b then -(if i = p then coord q j else 0)
      else if j = q then coord i p else 0 :=
  (exists_unitField b p q).choose_spec.2 i j

/-- The wedge of two derivations, on two functions. -/
def wedgeTwo (D D' : LoopFun →ₗ[ℂ] LoopFun) : LoopFun →ₗ[ℂ] LoopFun →ₗ[ℂ] LoopFun :=
  LinearMap.mk₂ ℂ (fun a b => D a * D' b - D' a * D b)
    (fun a a' b => by simp only [map_add]; ring)
    (fun c a b => by simp only [map_smul, smul_mul_assoc, ← smul_sub])
    (fun a b b' => by simp only [map_add]; ring)
    (fun c a b => by simp only [map_smul, mul_smul_comm, ← smul_sub])

theorem wedgeTwo_apply (D D' : LoopFun →ₗ[ℂ] LoopFun) (a b : LoopFun) :
    wedgeTwo D D' a b = D a * D' b - D' a * D b :=
  rfl

/-- The bivector of Semenov-Tian-Shansky of `gl₂`. -/
def loopForm : LoopFun →ₗ[ℂ] LoopFun →ₗ[ℂ] LoopFun :=
  (2 : ℂ)⁻¹ • (wedgeTwo (unitField false 0 1) (unitField false 1 0) +
      wedgeTwo (unitField true 0 1) (unitField true 1 0) +
      wedgeTwo (unitField false 0 0) (unitField true 0 0) +
      wedgeTwo (unitField false 1 1) (unitField true 1 1)) +
    wedgeTwo (unitField false 0 1) (unitField true 1 0)

theorem loopForm_apply (a b : LoopFun) : loopForm a b =
    (2 : ℂ)⁻¹ • (unitField false 0 1 a * unitField false 1 0 b -
        unitField false 1 0 a * unitField false 0 1 b +
      (unitField true 0 1 a * unitField true 1 0 b - unitField true 1 0 a * unitField true 0 1 b) +
      (unitField false 0 0 a * unitField true 0 0 b - unitField true 0 0 a * unitField false 0 0 b) +
      (unitField false 1 1 a * unitField true 1 1 b -
        unitField true 1 1 a * unitField false 1 1 b)) +
    (unitField false 0 1 a * unitField true 1 0 b - unitField true 1 0 a * unitField false 0 1 b) :=
  rfl

theorem loopForm_skew (a b : LoopFun) : loopForm a b = -loopForm b a := by
  rw [loopForm_apply, loopForm_apply]
  simp only [Algebra.smul_def]
  ring

theorem loopForm_mul (a b c : LoopFun) :
    loopForm a (b * c) = loopForm a b * c + b * loopForm a c := by
  rw [loopForm_apply, loopForm_apply, loopForm_apply]
  simp only [unitField_mul, Algebra.smul_def]
  ring

theorem mul_loopForm (a b c : LoopFun) :
    loopForm (a * b) c = loopForm a c * b + a * loopForm b c := by
  rw [loopForm_skew, loopForm_mul, loopForm_skew c a, loopForm_skew c b]
  ring

/-- The brackets of the entries. -/
theorem loopForm_coord :
    loopForm (coord 0 0) (coord 0 1) = -(coord 0 0 * coord 0 1) ∧
    loopForm (coord 0 0) (coord 1 0) = coord 0 0 * coord 1 0 ∧
    loopForm (coord 0 0) (coord 1 1) = 0 ∧
    loopForm (coord 0 1) (coord 1 0) = coord 0 0 * coord 1 1 - coord 0 0 * coord 0 0 ∧
    loopForm (coord 0 1) (coord 1 1) = -(coord 0 0 * coord 0 1) ∧
    loopForm (coord 1 0) (coord 1 1) = coord 0 0 * coord 1 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine Subtype.ext (funext fun g => ?_) <;>
    simp [loopForm_apply, unitField_coord] <;> ring

/-- All brackets of two entries. -/
theorem loopForm_coord_all :
    loopForm (coord 0 1) (coord 0 0) = coord 0 0 * coord 0 1 ∧
    loopForm (coord 1 0) (coord 0 0) = -(coord 0 0 * coord 1 0) ∧
    loopForm (coord 1 1) (coord 0 0) = 0 ∧
    loopForm (coord 1 0) (coord 0 1) = coord 0 0 * coord 0 0 - coord 0 0 * coord 1 1 ∧
    loopForm (coord 1 1) (coord 0 1) = coord 0 0 * coord 0 1 ∧
    loopForm (coord 1 1) (coord 1 0) = -(coord 0 0 * coord 1 0) ∧
    ∀ i j, loopForm (coord i j) (coord i j) = 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := loopForm_coord
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun i j => ?_⟩
  case refine_7 =>
    rw [loopForm_apply]
    simp only [Algebra.smul_def]
    ring
  all_goals rw [loopForm_skew]
  all_goals simp only [h1, h2, h3, h4, h5, h6, neg_neg, neg_zero, neg_sub]

/-- The Jacobiator of the bivector. -/
def jacobiator (a b c : LoopFun) : LoopFun :=
  loopForm a (loopForm b c) + loopForm b (loopForm c a) + loopForm c (loopForm a b)

theorem jacobiator_rotate (a b c : LoopFun) : jacobiator a b c = jacobiator b c a := by
  simp only [jacobiator]
  abel

theorem jacobiator_eq_zero_of_third {a b : LoopFun}
    (h : ∀ i j, jacobiator a b (coord i j) = 0) (c : LoopFun) : jacobiator a b c = 0 := by
  let δ : LoopFun →ₗ[ℂ] LoopFun :=
    loopForm a ∘ₗ loopForm b + loopForm b ∘ₗ loopForm.flip a + loopForm.flip (loopForm a b)
  have hδ : ∀ c, δ c = jacobiator a b c := fun c => rfl
  have h0 : δ = 0 := derivation_eq_zero_of_entryFun δ (fun x y => by
    simp only [hδ, jacobiator, mul_loopForm, loopForm_mul, map_add]
    rw [loopForm_skew x a, loopForm_skew y a]
    simp only [map_neg]
    ring) fun e i j => by
      obtain ⟨e, he⟩ := e
      obtain rfl : e = 0 := he
      exact (hδ _).trans (h i j)
  rw [← hδ, h0, LinearMap.zero_apply]

theorem jacobiator_coord (i j k l : Fin 2) :
    ∀ p q, jacobiator (coord i j) (coord k l) (coord p q) = 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := loopForm_coord
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := loopForm_coord_all
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> intro p q <;> fin_cases p <;>
    fin_cases q <;>
    simp only [Fin.zero_eta, Fin.mk_one, jacobiator, h1, h2, h3, h4, h5, h6, g1, g2, g3, g4, g5,
      g6, g7, map_neg, map_sub, map_zero, loopForm_mul] <;>
    ring

/-- The bracket of Semenov-Tian-Shansky on `O(GL₂)`. -/
def loopBracket : PoissonAlgebra ℂ LoopFun where
  bracket := loopForm
  bracket_self a := by
    rw [loopForm_apply]
    simp only [Algebra.smul_def]
    ring
  jacobi a b c := by
    have h1 : ∀ a i j k l, jacobiator (coord i j) (coord k l) a = 0 := fun a i j k l =>
      jacobiator_eq_zero_of_third (fun p q => jacobiator_coord i j k l p q) a
    have h2 : ∀ a b i j, jacobiator (coord i j) a b = 0 := fun a b i j =>
      jacobiator_eq_zero_of_third (fun p q => by
        rw [jacobiator_rotate, jacobiator_rotate]; exact h1 a p q i j) b
    have h3 : jacobiator a b c = 0 := jacobiator_eq_zero_of_third (fun p q => by
      rw [jacobiator_rotate, jacobiator_rotate]; exact h2 a b p q) c
    rw [jacobiator, loopForm_skew c (loopForm a b), loopForm_skew c a, map_neg] at h3
    linear_combination h3
  leibniz := loopForm_mul

/-- The standard r-matrix of `gl₂`. -/
def standardTwo : lieAlgebra glTwo ⊗[ℂ] lieAlgebra glTwo :=
  unitTwo 0 1 ⊗ₜ[ℂ] unitTwo 1 0 +
    (2 : ℂ)⁻¹ • (unitTwo 0 0 ⊗ₜ[ℂ] unitTwo 0 0 + unitTwo 1 1 ⊗ₜ[ℂ] unitTwo 1 1)

theorem lie_unitTwo (i j k l : Fin 2) :
    ⁅unitTwo i j, unitTwo k l⁆ =
      (if j = k then unitTwo i l else 0) - (if l = i then unitTwo k j else 0) := by
  refine Subtype.ext ?_
  rw [LieSubalgebra.coe_bracket, Ring.lie_def, AddSubgroupClass.coe_sub]
  split_ifs with h1 h2 h2 <;> simp [unitTwo, *]

theorem eq_sum_unitTwo (x : lieAlgebra glTwo) :
    x = ∑ i, ∑ j, (x : Matrix (Fin 2) (Fin 2) ℂ) i j • unitTwo i j := by
  refine Subtype.ext (Matrix.ext fun a b => ?_)
  fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two, unitTwo]

/-- It solves the Yang–Baxter equation and its symmetric part is invariant. -/
theorem isRMatrix_standardTwo :
    LieAlgebra.IsClassicalYangBaxter ℂ standardTwo ∧
      ∀ x : lieAlgebra glTwo, ⁅x, standardTwo + TensorProduct.comm ℂ _ _ standardTwo⁆ = 0 := by
  refine ⟨?_, fun x => ?_⟩
  · simp [LieAlgebra.IsClassicalYangBaxter, LieAlgebra.classicalYangBaxter, standardTwo,
      LieModule.toModuleHom_apply, lie_unitTwo, TensorProduct.tmul_add, TensorProduct.add_tmul,
      TensorProduct.tmul_sub, TensorProduct.sub_tmul, TensorProduct.smul_tmul',
      TensorProduct.tmul_smul]
    simp only [TensorProduct.neg_tmul, TensorProduct.tmul_neg, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul]
    module
  · rw [eq_sum_unitTwo x]
    simp [Fin.sum_univ_two, standardTwo, lie_unitTwo, TensorProduct.tmul_sub,
      TensorProduct.sub_tmul, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
    simp only [TensorProduct.neg_tmul, TensorProduct.tmul_neg, ← TensorProduct.smul_tmul']
    module

/-- **The bracket of Semenov-Tian-Shansky is the Fock–Rosly bracket of one loop in `GL₂`.** -/
theorem isFockRoslyBracket_loopBracket :
    oneLoop.IsFockRoslyBracket glTwo loopEdge standardTwo loopBracket := by
  refine ⟨fun h => by fin_cases h <;> simp [oneLoop, loopEdge], isRMatrix_standardTwo, ?_⟩
  intro e f i j k l g
  obtain ⟨e, he⟩ := e
  obtain rfl : e = 0 := he
  obtain ⟨f, hf⟩ := f
  obtain rfl : f = 0 := hf
  change (loopForm (coord i j) (coord k l)).1 g = _
  rw [loopForm_apply]
  simp only [unitField_coord, Bool.false_eq_true, if_false, if_true]
  simp only [Fintype.sum_bool, coupling, oneLoop_before_iff, edgeEnd]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    (simp [oneLoop, standardTwo, endField, unitTwo, coord, entryFun]
     try ring)

/-- On the matrix `[[1, 1], [0, 1]]` the bracket of the entries `(0, 0)` and `(0, 1)` is `-1`;
with the fields on other sides or another share of a half-edge it would be another number. -/
theorem exists_isFockRoslyBracket_gl2 :
    ∃ P, oneLoop.IsFockRoslyBracket glTwo ({0} : Set (Fin 2)) standardTwo P ∧
      (P.bracket (entryFun glTwo ⟨0, rfl⟩ 0 0) (entryFun glTwo ⟨0, rfl⟩ 0 1)).1
        (fun _ => ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 1; 0, 1]
          (by simp [Matrix.det_fin_two]), Subgroup.mem_top _⟩) = -1 := by
  refine ⟨loopBracket, isFockRoslyBracket_loopBracket, ?_⟩
  change (loopForm (coord 0 0) (coord 0 1)).1 _ = -1
  rw [loopForm_coord.1]
  simp [coord, entryFun]

end LoopTwo

section Torus

/-- The group `GL₁`, as a subgroup of itself. -/
abbrev torus : Subgroup (GL (Fin 1) ℂ) :=
  ⊤

/-- The identity matrix in the Lie algebra of `GL₁`. -/
def unitVector : lieAlgebra torus :=
  ⟨1, mem_lieAlgebra_top 1⟩

/-- The tensor `½ 1 ⊗ 1`. -/
def torusTensor : lieAlgebra torus ⊗[ℂ] lieAlgebra torus :=
  (2 : ℂ)⁻¹ • (unitVector ⊗ₜ unitVector)

attribute [local instance] LieRing.ofAssociativeRing in
/-- As `GL₁` is abelian, every tensor is an r-matrix. -/
theorem isRMatrix_torus (r : lieAlgebra torus ⊗[ℂ] lieAlgebra torus) :
    LieAlgebra.IsClassicalYangBaxter ℂ r ∧
      ∀ x : lieAlgebra torus, ⁅x, r + TensorProduct.comm ℂ _ _ r⁆ = 0 := by
  have h : ∀ x y : lieAlgebra torus, ⁅x, y⁆ = 0 := fun x y => Subtype.ext (Matrix.ext fun i j => by
    rw [LieSubalgebra.coe_bracket, Ring.lie_def]
    simp [Matrix.mul_apply, Subsingleton.elim i 0, Subsingleton.elim j 0, mul_comm])
  have hμ : (LieModule.toModuleHom ℂ (lieAlgebra torus) (lieAlgebra torus) :
      lieAlgebra torus ⊗[ℂ] lieAlgebra torus →ₗ[ℂ] lieAlgebra torus) = 0 :=
    TensorProduct.ext' fun x y => by simp [LieModule.toModuleHom_apply, h]
  refine ⟨by simp [LieAlgebra.IsClassicalYangBaxter, LieAlgebra.classicalYangBaxter, hμ],
    fun x => ?_⟩
  induction r + TensorProduct.comm ℂ _ _ r using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [h]
  | add a b ha hb => simp [lie_add, ha, hb]

theorem comm_torusTensor : TensorProduct.comm ℂ _ _ torusTensor = torusTensor := by
  simp [torusTensor]

/-- The scalar `exp t` in `GL₁`. -/
def scal (t : ℂ) : GL (Fin 1) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of fun _ _ => Complex.exp t) (by simp)

theorem coe_scal (t : ℂ) (i j : Fin 1) :
    (scal t : Matrix (Fin 1) (Fin 1) ℂ) i j = Complex.exp t :=
  rfl

variable {E : Type} [DecidableEq E]

/-- Multiplication of the factor `e` by `exp t`. -/
def shift (e : E) (t : ℂ) (g : E → torus) : E → torus :=
  Function.update g e ⟨(g e : GL (Fin 1) ℂ) * scal t, trivial⟩

theorem shift_zero (e : E) (g : E → torus) : shift e 0 g = g := by
  have h : scal 0 = 1 := Units.ext (Matrix.ext fun i j => by
    rw [coe_scal, Complex.exp_zero, Subsingleton.elim i j]
    simp)
  rw [shift, Function.update_eq_self_iff]
  exact Subtype.ext (by simp [h])

theorem exists_deriv_regular (f : GL (Fin 1) ℂ → ℂ) (hf : f ∈ regularFunctions (Fin 1) ℂ) :
    ∃ k ∈ regularFunctions (Fin 1) ℂ, ∀ u, HasDerivAt (fun t => f (u * scal t)) (k u) 0 := by
  have h0 : scal 0 = 1 := Units.ext (Matrix.ext fun i j => by
    rw [coe_scal, Complex.exp_zero, Subsingleton.elim i j]
    simp)
  induction hf using Algebra.adjoin_induction with
  | algebraMap c => exact ⟨0, zero_mem _, fun u => hasDerivAt_const (0 : ℂ) c⟩
  | add x y _ _ px py =>
    obtain ⟨a, ha, ha'⟩ := px
    obtain ⟨b, hb, hb'⟩ := py
    exact ⟨a + b, add_mem ha hb, fun u => (ha' u).add (hb' u)⟩
  | mul x y hx hy px py =>
    obtain ⟨a, ha, ha'⟩ := px
    obtain ⟨b, hb, hb'⟩ := py
    refine ⟨a * y + x * b, add_mem (mul_mem ha hy) (mul_mem hx hb), fun u => ?_⟩
    have h := (ha' u).mul (hb' u)
    simp only [h0, mul_one] at h
    exact h
  | mem x hx =>
    rcases hx with ⟨⟨i, j⟩, rfl⟩ | rfl
    · refine ⟨_, Algebra.subset_adjoin (Or.inl ⟨(i, j), rfl⟩), fun u => ?_⟩
      have h : (fun t => ((u * scal t : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) i j) =
          fun t => (u : Matrix (Fin 1) (Fin 1) ℂ) i j * Complex.exp t := funext fun t => by
        rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one, coe_scal, Subsingleton.elim j 0]
      rw [h]
      simpa using (Complex.hasDerivAt_exp 0).const_mul ((u : Matrix (Fin 1) (Fin 1) ℂ) i j)
    · refine ⟨_, neg_mem (Algebra.subset_adjoin (Or.inr rfl)), fun u => ?_⟩
      have h : (fun t => (((u * scal t : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ).det)⁻¹) =
          fun t => ((u : Matrix (Fin 1) (Fin 1) ℂ).det)⁻¹ * Complex.exp (-t) := funext fun t => by
        rw [Units.val_mul, Matrix.det_mul, mul_inv, Matrix.det_fin_one (scal t).val, coe_scal,
          Complex.exp_neg]
      rw [h]
      simpa using ((hasDerivAt_id (0 : ℂ)).neg.cexp).const_mul
        ((u : Matrix (Fin 1) (Fin 1) ℂ).det)⁻¹

theorem exists_deriv (e : E) (a : powerRegularFunctions torus E) :
    ∃ b : powerRegularFunctions torus E,
      ∀ g, HasDerivAt (fun t => a.1 (shift e t g)) (b.1 g) 0 := by
  obtain ⟨a, ha⟩ := a
  suffices ∀ a ∈ powerRegularFunctions torus E, ∃ b ∈ powerRegularFunctions torus E,
      ∀ g, HasDerivAt (fun t => a (shift e t g)) (b g) 0 by
    obtain ⟨b, hb, h⟩ := this a ha
    exact ⟨⟨b, hb⟩, h⟩
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | algebraMap c => exact ⟨0, zero_mem _, fun g => hasDerivAt_const (0 : ℂ) c⟩
  | add x y _ _ px py =>
    obtain ⟨a, ha, ha'⟩ := px
    obtain ⟨b, hb, hb'⟩ := py
    exact ⟨a + b, add_mem ha hb, fun g => (ha' g).add (hb' g)⟩
  | mul x y hx hy px py =>
    obtain ⟨a, ha, ha'⟩ := px
    obtain ⟨b, hb, hb'⟩ := py
    refine ⟨a * y + x * b, add_mem (mul_mem ha hy) (mul_mem hx hb), fun g => ?_⟩
    have h := (ha' g).mul (hb' g)
    simp only [shift_zero] at h
    exact h
  | mem x hx =>
    obtain ⟨⟨e', f, hf⟩, rfl⟩ := hx
    by_cases he : e' = e
    · subst he
      obtain ⟨k, hk, hk'⟩ := exists_deriv_regular f hf
      refine ⟨_, Algebra.subset_adjoin ⟨(e', ⟨k, hk⟩), rfl⟩, fun g => ?_⟩
      simpa [shift] using hk' (g e' : GL (Fin 1) ℂ)
    · refine ⟨0, zero_mem _, fun g => ?_⟩
      simp only [shift, ne_eq, he, not_false_eq_true, Function.update_of_ne]
      exact hasDerivAt_const _ _

/-- The invariant vector field of the factor `e`. -/
def field (e : E) : powerRegularFunctions torus E →ₗ[ℂ] powerRegularFunctions torus E where
  toFun a := (exists_deriv e a).choose
  map_add' a b := Subtype.ext (funext fun g => ((exists_deriv e (a + b)).choose_spec g).unique
    (((exists_deriv e a).choose_spec g).add ((exists_deriv e b).choose_spec g)))
  map_smul' c a := Subtype.ext (funext fun g => ((exists_deriv e (c • a)).choose_spec g).unique
    (((exists_deriv e a).choose_spec g).const_mul c))

theorem field_eq (e : E) {a b : powerRegularFunctions torus E}
    (h : ∀ g, HasDerivAt (fun t => a.1 (shift e t g)) (b.1 g) 0) : field e a = b :=
  Subtype.ext (funext fun g => ((exists_deriv e a).choose_spec g).unique (h g))

theorem field_mul (e : E) (a b : powerRegularFunctions torus E) :
    field e (a * b) = field e a * b + a * field e b :=
  field_eq e fun g => by
    have h := ((exists_deriv e a).choose_spec g).mul ((exists_deriv e b).choose_spec g)
    simp only [shift_zero] at h
    exact h

theorem field_entryFun (e f : E) (i j : Fin 1) :
    field e (entryFun torus f i j) = if e = f then entryFun torus f i j else 0 := by
  refine field_eq e fun g => ?_
  split_ifs with h
  · subst h
    have hval : (fun t => (entryFun torus e i j).1 (shift e t g)) =
        fun t => ((g e : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) i j * Complex.exp t :=
      funext fun t => by
        simp only [entryFun, shift, Function.update_self, Units.val_mul, Matrix.mul_apply,
          Fin.sum_univ_one, coe_scal]
        rw [Subsingleton.elim (0 : Fin 1) j]
    rw [hval]
    simpa [entryFun] using (Complex.hasDerivAt_exp 0).const_mul
      (((g e : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) i j)
  · simp only [entryFun, shift, ne_eq, Ne.symm h, not_false_eq_true, Function.update_of_ne]
    exact hasDerivAt_const _ _

theorem field_comm (e f : E) (a : powerRegularFunctions torus E) :
    field e (field f a) = field f (field e a) := by
  refine sub_eq_zero.mp (LinearMap.congr_fun (derivation_eq_zero_of_entryFun
    (field e ∘ₗ field f - field f ∘ₗ field e) (fun b c => ?_) fun e' i j => ?_) a)
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, field_mul, map_add]
    ring
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, field_entryFun]
    by_cases h1 : f = e' <;> by_cases h2 : e = e' <;> simp [field_entryFun, h1, h2]

/-- The bracket `a ∧ b` of the vector fields of two factors. -/
def wedgeBracket (e f : E) : PoissonAlgebra ℂ (powerRegularFunctions torus E) where
  bracket := LinearMap.mk₂ ℂ (fun a b => field e a * field f b - field f a * field e b)
    (fun a a' b => by simp only [map_add]; ring)
    (fun c a b => by simp only [map_smul, smul_mul_assoc, ← smul_sub])
    (fun a b b' => by simp only [map_add]; ring)
    (fun c a b => by simp only [map_smul, mul_smul_comm, ← smul_sub])
  bracket_self a := by simp [mul_comm]
  jacobi a b c := by
    simp only [LinearMap.mk₂_apply, LinearMap.sub_apply, field_mul, map_sub, field_comm f e]
    ring
  leibniz a b c := by
    simp only [LinearMap.mk₂_apply, field_mul]
    ring

/-- The sources of the two loops. -/
abbrev sources : Set (Fin 4) :=
  {0, 1}

/-- The loop from `0`. -/
def loopX : sources :=
  ⟨0, Or.inl rfl⟩

/-- The loop from `1`. -/
def loopY : sources :=
  ⟨1, Or.inr rfl⟩

theorem eq_loopX_or_eq_loopY (e : sources) : e = loopX ∨ e = loopY :=
  e.2.imp Subtype.ext fun h => Subtype.ext h

theorem endField_unitVector (a : Bool) (U : Matrix (Fin 1) (Fin 1) ℂ) (i j : Fin 1) :
    endField torus a U i j unitVector = (if a then -1 else 1) * U i j := by
  cases a <;> simp [endField, unitVector]

theorem lift_endField_torusTensor (a b : Bool) (U W : Matrix (Fin 1) (Fin 1) ℂ)
    (i j k l : Fin 1) :
    TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂ (endField torus a U i j)
      (endField torus b W k l)) torusTensor =
      2⁻¹ * ((if a then -1 else 1) * U i j * ((if b then -1 else 1) * W k l)) := by
  simp [torusTensor, endField_unitVector]

/-- The Fock–Rosly bracket of two linked loops in `GL₁`. -/
theorem isFockRoslyBracket_linkedLoops :
    linkedLoops.IsFockRoslyBracket torus sources torusTensor (wedgeBracket loopX loopY) := by
  refine ⟨isOrientation_linkedLoops, isRMatrix_torus torusTensor, ?_⟩
  intro e f i j k l g
  simp only [coupling, linkedLoops_before_iff, comm_torusTensor, sub_self, smul_zero,
    Fintype.sum_bool]
  have hne : loopX ≠ loopY := fun h => absurd (congrArg Subtype.val h) (by decide)
  rcases eq_loopX_or_eq_loopY e with rfl | rfl <;> rcases eq_loopX_or_eq_loopY f with rfl | rfl <;>
    simp [wedgeBracket, field_entryFun, hne, hne.symm] <;>
    simp [edgeEnd, linkedLoops, loopX, loopY, lift_endField_torusTensor, entryFun] <;> ring

/-- The bracket of the two loops is the product of the loops, not zero. -/
theorem wedgeBracket_loops :
    ((wedgeBracket loopX loopY).bracket (entryFun torus loopX 0 0) (entryFun torus loopY 0 0)).1
      (fun _ => 1) = 1 := by
  have hne : loopX ≠ loopY := fun h => absurd (congrArg Subtype.val h) (by decide)
  simp [wedgeBracket, field_entryFun, hne, hne.symm]
  simp [entryFun]

/-- The opposite bracket is not the Fock–Rosly bracket. -/
theorem not_isFockRoslyBracket_linkedLoops_swap :
    ¬ linkedLoops.IsFockRoslyBracket torus sources torusTensor (wedgeBracket loopY loopX) := by
  intro h
  have h1 := congrArg (fun B => (B (entryFun torus loopX 0 0) (entryFun torus loopY 0 0)).1
    (fun _ => (1 : torus))) (isFockRoslyBracket_unique linkedLoops h isFockRoslyBracket_linkedLoops)
  have hne : loopX ≠ loopY := fun h => absurd (congrArg Subtype.val h) (by decide)
  simp [wedgeBracket, field_entryFun, hne, hne.symm] at h1
  simp [entryFun] at h1
  norm_num at h1

/-- For nested loops the coupling of the two loops cancels. -/
theorem isFockRoslyBracket_nestedLoops :
    nestedLoops.IsFockRoslyBracket torus sources torusTensor (wedgeBracket loopX loopX) := by
  refine ⟨isOrientation_nestedLoops, isRMatrix_torus torusTensor, ?_⟩
  intro e f i j k l g
  simp only [coupling, nestedLoops_before_iff, comm_torusTensor, sub_self, smul_zero,
    Fintype.sum_bool]
  have hne : loopX ≠ loopY := fun h => absurd (congrArg Subtype.val h) (by decide)
  rcases eq_loopX_or_eq_loopY e with rfl | rfl <;> rcases eq_loopX_or_eq_loopY f with rfl | rfl <;>
    simp [wedgeBracket, edgeEnd, nestedLoops, loopX, loopY, lift_endField_torusTensor,
      Fin.lt_def, Fin.ext_iff]

/-- The inverse of the coordinate is a regular function on the torus. -/
theorem inv_mem_powerRegularFunctions_torus :
    (fun g : Unit → torus => (((g () : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ).det)⁻¹) ∈
      powerRegularFunctions torus Unit :=
  inv_det_mem_powerRegularFunctions ()

/-- Complex conjugation is not a regular function on the torus. -/
theorem conj_notMem_powerRegularFunctions :
    (fun g : Unit → torus =>
        starRingEnd ℂ (((g () : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) 0 0))
      ∉ powerRegularFunctions torus Unit := by
  intro h
  obtain ⟨b, hb⟩ := exists_deriv () ⟨_, h⟩
  have h1 : HasDerivAt (fun t : ℂ => starRingEnd ℂ (Complex.exp t)) (b.1 fun _ => 1) 0 := by
    have := hb fun _ => (1 : torus)
    simpa [shift, coe_scal] using this
  have h2 := h1.comp_of_eq (1 : ℂ)
    (Complex.hasStrictDerivAt_log Complex.one_mem_slitPlane).hasDerivAt Complex.log_one.symm
  refine RepresentationSanity.not_differentiableAt_conj
    (h2.congr_of_eventuallyEq ?_).differentiableAt
  filter_upwards [isOpen_ne.mem_nhds (one_ne_zero (α := ℂ))] with z hz
  simp [Function.comp, Complex.exp_log hz]

end Torus

end

end Combinatorics.CiliatedGraph.BracketSanity
