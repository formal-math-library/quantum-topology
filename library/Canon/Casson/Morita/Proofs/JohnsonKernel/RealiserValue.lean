/-
The values of the inner automorphisms behind the first handle.
-/
import Canon.Casson.Morita.Proofs.JohnsonKernel.InnerPairs
import Canon.Casson.Morita.Proofs.JohnsonKernel.KernelGeneration
import Canon.Casson.Morita.Proofs.JohnsonKernel.PushValue

/-!
# The values of the inner automorphisms behind

An automorphism of the handles behind the first one that is a conjugation modulo their word keeps
the classes, and its value is minus the class of `a 0`, `b 0` and the class of the conjugating
word: the value is additive in the word and carried by the elements behind, and for the push of
the second handle it is found from the values of the brackets and the relation of the handles.

## Main results

* `FiniteTypeFoundations.JohnsonKernel.johnsonValue_tail_realiser`: the value.
-/

noncomputable section

namespace FiniteTypeFoundations.JohnsonKernel

open Surface.Johnson (wordStabilizer genA genB)
open MoritaCore (Vec cl blockTwist)

variable {n : ℕ}

/-- An element behind that keeps the classes keeps them with the new handle. -/
theorem tail_mem_ker {θ : wordStabilizer n} (h : homologyHom n θ = 1) :
    tail n θ ∈ (homologyHom (n + 1)).ker :=
  LinearEquiv.ext fun x => by
    obtain ⟨p, q, v, rfl⟩ := exists_withHandle x
    rw [homologyHom_tail, h]
    rfl

/-- The value of the brackets of the second handle. -/
theorem johnsonValue_tail_pushBracket {u v : wordStabilizer (n + 2)} (hu : u ∈ pushGroup n)
    (hv : v ∈ pushGroup n) (hk : tail (n + 2) (pushBracket u v) ∈ (homologyHom (n + 3)).ker) :
    (johnsonValue ⟨_, hk⟩).toAdd = tripleClass (behindVec (classA (n + 1)))
      (behindVec (behindVec (pushVec u))) (behindVec (behindVec (pushVec v))) := by
  obtain ⟨u₂, hu₂, v₂, hv₂, eu, ev, e⟩ := exists_exchange_conj_pushBracket hu hv
  have h := johnsonValue_conj (exchange 0) ⟨_, homologyHom_pushBracket hu₂ hv₂⟩ (e ▸ hk)
  simp only [← e] at h
  rw [h, toAdd_ofAdd]
  refine (congrArg (classAct (exchange 0))
    (johnsonValue_pushBracket hu₂ hv₂ (homologyHom_pushBracket hu₂ hv₂))).trans ?_
  rw [classAct_tripleClass, eu, ev]
  simp only [← homologyHom_apply]
  have hA : homologyHom (n + 3) (exchange 0) (classA (n + 2)) = behindVec (classA (n + 1)) := by
    rw [classA, ← withHandle_zero_zero (n := n + 1), homologyHom_exchange]
    rfl
  have hX : ∀ x : Vec (n + 1), homologyHom (n + 3) (exchange 0) (behindVec (withHandle 0 0 x)) =
      behindVec (behindVec x) := fun x => homologyHom_exchange 0 0 0 0 x
  rw [hA, hX, hX]

/-- The value of the product of the brackets along the second handle. -/
theorem johnsonValue_tail_handleBrackets :
    (johnsonValue ⟨tail (n + 2) (handleBrackets n).prod,
      tail_mem_ker (handleBrackets_prod_mem (n := n)).2⟩).toAdd =
      tripleClass (classA (n + 2)) (classB (n + 2)) (behindVec (classA (n + 1))) := by
  set A₁ := behindVec (classA (n + 1))
  have hk : ∀ k : Fin (n + 1), tail (n + 2) (pushBracket (pushGen (.inr k))⁻¹
      (pushGen (.inl k))⁻¹) ∈ (homologyHom (n + 3)).ker := fun k =>
    tail_mem_ker (homologyHom_pushBracket (inv_mem (pushGen_mem _)) (inv_mem (pushGen_mem _)))
  have e : (⟨tail (n + 2) (handleBrackets n).prod, tail_mem_ker (handleBrackets_prod_mem (n := n)).2⟩ :
      (homologyHom (n + 3)).ker) = (List.ofFn fun k : Fin (n + 1) => ⟨_, hk k⟩).prod := by
    refine Subtype.ext ?_
    show tail (n + 2) (List.ofFn fun k : Fin (n + 1) => _).prod = _
    rw [SubmonoidClass.coe_list_prod, List.map_ofFn, map_list_prod, List.map_ofFn]
    rfl
  rw [e, map_list_prod, List.map_ofFn, List.prod_ofFn, toAdd_prod]
  have hv : ∀ k : Fin (n + 1), (johnsonValue ⟨_, hk k⟩).toAdd =
      -tripleClass (Pi.single (.inl k.succ.succ) 1) (Pi.single (.inr k.succ.succ) 1) A₁ :=
    fun k => by
    rw [johnsonValue_tail_pushBracket (inv_mem (pushGen_mem _)) (inv_mem (pushGen_mem _)),
      pushVec_inv (pushGen_mem _), pushVec_inv (pushGen_mem _), pushVec_pushGen, pushVec_pushGen,
      map_neg, map_neg, map_neg, map_neg, behindVec_single, behindVec_single, behindVec_single,
      behindVec_single]
    simp only [behind, Sum.map_inl, Sum.map_inr]
    set X : Vec (n + 3) := Pi.single (.inl k.succ.succ) 1
    set Y : Vec (n + 3) := Pi.single (.inr k.succ.succ) 1
    rw [← tripleClass_rotate A₁ (-Y) (-X), ← tripleClass_swap X Y A₁]
    simp [tripleClass, wedgeTriple, MoritaCore.wedgeTensor]
    abel
  simp only [Function.comp_apply, hv, Finset.sum_neg_distrib]
  have hs := sum_tripleClass (g := n + 3) A₁
  have hA₁ : A₁ = Pi.single (.inl (Fin.succ 0)) 1 := by
    simp only [A₁, classA_eq_single, behindVec_single]
    rfl
  have hB : classB (n + 2) = Pi.single (.inr 0) 1 := by
    ext a
    rcases a with i | i <;> induction i using Fin.cases <;> simp [withHandle, Fin.succ_ne_zero]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hs
  have h1 : tripleClass (Pi.single (.inl (Fin.succ 0)) 1) (Pi.single (.inr (Fin.succ 0)) 1) A₁ =
      0 := by
    rw [hA₁, tripleClass_rotate (Pi.single (.inl (Fin.succ (0 : Fin (n + 2)))) (1 : ℤ)),
      tripleClass_self]
  rw [h1, zero_add, add_eq_zero_iff_eq_neg] at hs
  rw [classA_eq_single (n + 2), hB, hs]

/-- **The value of an inner automorphism behind.** -/
theorem johnsonValue_tail_realiser {θ : wordStabilizer (n + 2)}
    {w : FreeGroup (Fin (n + 2) ⊕ Fin (n + 2))} (hw : Realises θ w) :
    ∃ hk : tail (n + 2) θ ∈ (homologyHom (n + 3)).ker, johnsonValue ⟨_, hk⟩ =
      Multiplicative.ofAdd (-tripleClass (classA (n + 2)) (classB (n + 2)) (behindVec (cl w))) := by
  have hπ : ∀ p k h, blockQuotient (n + 3) (blockTwist p k h) = 1 := blockQuotient_blockTwist
  have hk : ∀ {φ x}, Realises φ x → tail (n + 2) φ ∈ (homologyHom (n + 3)).ker :=
    fun hx => tail_mem_ker (homologyHom_realises hx)
  let val : ∀ {φ x}, Realises φ x → TripleClass (n + 3) := fun hx =>
    (johnsonValue ⟨_, hk hx⟩).toAdd
  have hcongr : ∀ {φ ψ x y} (hx : Realises φ x) (hy : Realises ψ y), cl x = cl y →
      val hx = val hy := fun hx hy h => congrArg Multiplicative.toAdd
    (johnsonValue_blockQuotient (map_tail_realiser_congr _ hπ hx hy h))
  have hmul : ∀ {φ ψ x y} (hx : Realises φ x) (hy : Realises ψ y),
      val (hx.mul hy) = val hx + val hy := fun {φ ψ x y} hx hy => by
    simp only [val]
    rw [← toAdd_mul, ← map_mul]
    exact congrArg Multiplicative.toAdd (congrArg _ (Subtype.ext (map_mul _ φ ψ)))
  let M : Vec (n + 2) →+ TripleClass (n + 3) := AddMonoidHom.mk'
    (fun v => -tripleClass (classB (n + 2)) (behindVec v) (classA (n + 2))) fun u v => by
      rw [map_add, tripleClass_add, neg_add]
  have hreal : ∀ v : Vec (n + 2), ∃ φ x, Realises φ x ∧ cl x = v := fun v => by
    obtain ⟨x, hx⟩ := MoritaCore.exists_cl_eq v
    obtain ⟨φ, -, hφ⟩ : x ∈ realisedWords (⊤ : Subgroup (wordStabilizer (n + 2))) :=
      realisedWords_top (n + 1) ▸ trivial
    exact ⟨φ, x, hφ, hx⟩
  choose φ₀ x₀ hφ₀ hx₀ using hreal
  let L : Vec (n + 2) →+ TripleClass (n + 3) := AddMonoidHom.mk' (fun v => val (hφ₀ v))
    fun u v => (hcongr (hφ₀ (u + v)) ((hφ₀ u).mul (hφ₀ v))
      (by simp [hx₀])).trans (hmul (hφ₀ u) (hφ₀ v))
  have hL : ∀ {φ x} (hx : Realises φ x), val hx = L (cl x) := fun hx =>
    hcongr hx (hφ₀ _) (hx₀ _).symm
  -- the classes with the expected value
  have step : ∀ (ψ : wordStabilizer (n + 2)) {v v'}, homologyHom (n + 2) ψ v = v' → L v = M v →
      L v' = M v' := by
    intro ψ v v' hv he
    have h := (hφ₀ v).conj ψ
    rw [← hv, homologyHom_apply, ← hx₀ v, ← MoritaCore.cl_apply, ← hL h]
    have e : val h = classAct (tail (n + 2) ψ) (val (hφ₀ v)) := by
      have hm : tail (n + 2) ψ * tail (n + 2) (φ₀ v) * (tail (n + 2) ψ)⁻¹ ∈
          (homologyHom (n + 3)).ker := by
        rw [← map_inv, ← map_mul, ← map_mul]
        exact hk h
      exact (congrArg (fun z => (johnsonValue z).toAdd) (Subtype.ext (by simp) :
        (⟨_, hk h⟩ : (homologyHom (n + 3)).ker) = ⟨_, hm⟩)).trans
        (johnsonValue_conj (tail (n + 2) ψ) ⟨_, hk (hφ₀ v)⟩ hm)
    rw [e, show val (hφ₀ v) = L v from rfl, he]
    simp only [M, AddMonoidHom.mk'_apply, map_neg, classAct_tripleClass, ← homologyHom_apply,
      classA, classB, behindVec, LinearMap.coe_mk, AddHom.coe_mk, homologyHom_tail, map_zero]
    rw [MoritaCore.cl_apply, hx₀, ← homologyHom_apply]
  have base : L (Pi.single (.inl 0) 1) = M (Pi.single (.inl 0) 1) := by
    have h := realises_handlePush (n + 1)
    have e1 : val h = (johnsonValue ⟨tail (n + 2) (handleBrackets n).prod,
        tail_mem_ker (handleBrackets_prod_mem (n := n)).2⟩).toAdd := congrArg Multiplicative.toAdd
      (johnsonValue_blockQuotient (map_tail_handlePush_mul_alpha _ hπ))
    rw [hL h, johnsonValue_tail_handleBrackets, MoritaCore.cl_inv, map_neg,
      show cl (genA (0 : Fin (n + 2))) = Pi.single (.inl 0) 1 from MoritaCore.cl_of _,
      neg_eq_iff_eq_neg, classA_eq_single (n + 1)] at e1
    rw [e1, ← tripleClass_rotate (classA (n + 2))]
    rfl
  have hbasis : ∀ c : TripleSystem.Curve (n + 2), L (curveClass c) = M (curveClass c) := by
    have hfalse : ∀ k : Fin (n + 2), L (curveClass (k, false)) = M (curveClass (k, false)) := by
      intro k
      induction k using Fin.induction with
      | zero => exact base
      | succ k ih =>
        have e := homologyHom_exchange_curveClass k (k.castSucc, false)
        exact step (exchange k) (by simpa using e) ih
    rintro ⟨k, _ | _⟩
    · exact hfalse k
    · rcases homologyHom_turn_curveClass k (k, false) with e | e
      · exact step (turn k) (by simpa using e) (hfalse k)
      · have h := step (turn k) (by simpa using e) (hfalse k)
        rwa [map_neg, map_neg, neg_inj] at h
  have hLM : L = M := by
    refine AddMonoidHom.ext fun v => ?_
    rw [pi_eq_sum_univ' v, map_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_zsmul, map_zsmul]
    congr 1
    rcases a with k | k
    exacts [hbasis (k, false), hbasis (k, true)]
  refine ⟨hk hw, Multiplicative.toAdd.injective ?_⟩
  rw [toAdd_ofAdd, show (johnsonValue ⟨_, hk hw⟩).toAdd = _ from hL hw, hLM]
  exact congrArg Neg.neg (tripleClass_rotate _ _ _)

end FiniteTypeFoundations.JohnsonKernel

end
