/-
The values of the brackets of the pushes.
-/
import Canon.Casson.Morita.Proofs.Core.ThirdTermElement
import Canon.Casson.Morita.Proofs.JohnsonKernel.InnerValue
import Canon.Casson.Morita.Proofs.JohnsonKernel.PushKernel
import Canon.Lemmas.FiniteTypeFoundations.JohnsonKernel.TorelliValues

/-!
# The values of the brackets of the pushes

Johnson's value of the bracket of two pushes along the first handle is the class of `a 0` wedge
the classes of the two pushes: it is additive in each, it is carried by the twists behind the
first handle, and it is known for the two pushes of the handle one and for the first pushes of the
handles one and two.

## Main results

* `FiniteTypeFoundations.JohnsonKernel.johnsonValue_congr`: a value read in a quotient.
* `FiniteTypeFoundations.JohnsonKernel.johnsonValue_pushBracket`: the value of a bracket.
-/

noncomputable section

open scoped commutatorElement

namespace FiniteTypeFoundations.JohnsonKernel

open Surface.Johnson (wordStabilizer)
open MoritaCore (Vec omega blockTwist blockTwists)

variable {g n : ℕ}

/-- The kernel of a map that keeps the values. -/
theorem johnsonValue_congr {G : Type*} [Group G] {π : wordStabilizer g →* G}
    (hval : ∀ θ : (homologyHom g).ker, π θ = 1 → johnsonValue θ = 1)
    {θ φ : (homologyHom g).ker} (h : π θ = π φ) : johnsonValue θ = johnsonValue φ := by
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul]
  exact hval _ (by simp [h])

/-- The values die on the normal closure of the twists of blocks. -/
theorem exists_johnsonValue_eq_one_of_mem {θ : wordStabilizer g}
    (hθ : θ ∈ Subgroup.normalClosure (blockTwists g)) :
    ∃ h : θ ∈ (homologyHom g).ker, johnsonValue ⟨θ, h⟩ = 1 := by
  have hN : (johnsonValue (g := g).ker.map (homologyHom g).ker.subtype).Normal := by
    refine ⟨fun x hx q => ?_⟩
    obtain ⟨⟨a, ha⟩, ha1, rfl⟩ := hx
    have hq : q * a * q⁻¹ ∈ (homologyHom g).ker :=
      Subgroup.Normal.conj_mem inferInstance a ha q
    refine ⟨⟨_, hq⟩, ?_, rfl⟩
    refine MonoidHom.mem_ker.2 (Multiplicative.toAdd.injective ?_)
    rw [johnsonValue_conj q ⟨a, ha⟩ hq, MonoidHom.mem_ker.1 ha1]
    exact map_zero (classAct q)
  obtain ⟨⟨a, ha⟩, ha1, rfl⟩ := (Subgroup.normalClosure_le_normal
    (N := johnsonValue (g := g).ker.map (homologyHom g).ker.subtype) (fun x hx => by
      obtain ⟨p, k, hpk, rfl⟩ := hx
      have hb : blockTwist p k hpk ∈ (homologyHom g).ker := LinearEquiv.ext fun v => by
        rw [homologyHom_apply, show MoritaCore.classMatrix (blockTwist p k hpk : MoritaCore.Aut g)
          = 1 from MoritaCore.crossed_blockTwistAut.1, Matrix.one_mulVec]
        rfl
      exact ⟨⟨_, hb⟩, MonoidHom.mem_ker.2 (johnsonValue_blockTwist hpk hb), rfl⟩) hθ)
  exact ⟨ha, ha1⟩

/-- The quotient by the twists of blocks. -/
abbrev blockQuotient (g : ℕ) :
    wordStabilizer g →* wordStabilizer g ⧸ Subgroup.normalClosure (blockTwists g) :=
  QuotientGroup.mk' _

/-- It kills the twists of blocks. -/
theorem blockQuotient_blockTwist (p k : ℕ) (h : p + k ≤ g) :
    blockQuotient g (blockTwist p k h) = 1 :=
  (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure ⟨p, k, h, rfl⟩)

/-- It keeps the values. -/
theorem johnsonValue_blockQuotient {θ φ : (homologyHom g).ker}
    (h : blockQuotient g θ = blockQuotient g φ) : johnsonValue θ = johnsonValue φ :=
  johnsonValue_congr (fun _ hψ =>
    (exists_johnsonValue_eq_one_of_mem ((QuotientGroup.eq_one_iff _).1 hψ)).2) h

/-- It loses nothing of the action. -/
theorem homologyHom_eq_of_blockQuotient {θ φ : wordStabilizer g}
    (h : blockQuotient g θ = blockQuotient g φ) : homologyHom g θ = homologyHom g φ := by
  obtain ⟨hk, -⟩ := exists_johnsonValue_eq_one_of_mem (θ := θ * φ⁻¹)
    ((QuotientGroup.eq_one_iff _).1
      (show blockQuotient g (θ * φ⁻¹) = 1 by rw [map_mul, map_inv, h, mul_inv_cancel]))
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul]
  exact MonoidHom.mem_ker.1 hk

/-- The bracket of two pushes as an element acting trivially. -/
abbrev bracketElement (u v : pushGroup n) : (homologyHom (n + 2)).ker :=
  ⟨pushBracket u.1 v.1, homologyHom_pushBracket u.2 v.2⟩

/-- The value as a homomorphism in the first push. -/
def bracketValueHom (v : pushGroup n) : pushGroup n →* Multiplicative (TripleClass (n + 2)) :=
  MonoidHom.mk' (fun u => johnsonValue (bracketElement u v)) fun u u' => by
    rw [← map_mul]
    refine johnsonValue_blockQuotient ?_
    show blockQuotient _ (pushBracket (u.1 * u'.1) v.1) =
      blockQuotient _ (pushBracket u.1 v.1 * pushBracket u'.1 v.1)
    rw [map_mul]
    exact map_pushBracket_mul _ (fun p k h => blockQuotient_blockTwist p k h) u.2 u'.2 v.2

/-- The value with the order changed. -/
theorem bracketValueHom_swap (u v : pushGroup n) :
    bracketValueHom u v = (bracketValueHom v u)⁻¹ := by
  show johnsonValue (bracketElement v u) = (johnsonValue (bracketElement u v))⁻¹
  rw [← map_inv]
  exact congrArg _ (Subtype.ext (pushBracket_swap u.2 v.2))

/-- The class of `a 0`. -/
theorem classA_eq_single (m : ℕ) : classA m = Pi.single (.inl 0) 1 := by
  ext a; rcases a with i | i <;> induction i using Fin.cases <;>
    simp [withHandle, Fin.succ_ne_zero]

/-- A class behind. -/
theorem behindVec_single (a : Fin n ⊕ Fin n) :
    behindVec (Pi.single a (1 : ℤ)) = Pi.single (behind n a) 1 := by
  ext b; rcases a with j | j <;> rcases b with i | i <;> induction i using Fin.cases <;>
    simp [behindVec, withHandle, behind, Pi.single_apply, Fin.succ_ne_zero]

/-- The classes behind add. -/
theorem behindVec_add (v w : Vec n) : behindVec (v + w) = behindVec v + behindVec w := by
  ext b; rcases b with i | i <;> induction i using Fin.cases <;> simp [behindVec, withHandle]

/-- The expected value. -/
def bracketClass (v : pushGroup n) : pushGroup n →* Multiplicative (TripleClass (n + 2)) :=
  MonoidHom.mk' (fun u => Multiplicative.ofAdd (tripleClass (classA (n + 1))
    (behindVec (pushVec u.1)) (behindVec (pushVec v.1)))) fun u u' => by
    rw [← ofAdd_add, ← tripleClass_add, Subgroup.coe_mul, pushVec_mul u.2 u'.2,
      behindVec_add]

/-- The pairs of generators of product at least zero. -/
theorem bracketValueHom_gen {a b : Fin (n + 1) ⊕ Fin (n + 1)} (hab : a ≠ b)
    (h : 0 ≤ omega (Pi.single a (1 : ℤ)) (Pi.single b 1)) :
    bracketValueHom (genPush b) (genPush a) = bracketClass (genPush b) (genPush a) := by
  obtain ⟨φ, hφ, ha, hb⟩ := exists_twist_map_pair hab h
  have hN := Subgroup.mem_normalizer_iff.1 (tail_mem_normalizer_pushGroup hφ)
  -- the value of a pair carried by `φ`
  have key : ∀ (c d : Fin (n + 1) ⊕ Fin (n + 1)),
      homologyHom (n + 1) φ (Pi.single c 1) = Pi.single a 1 →
      homologyHom (n + 1) φ (Pi.single d 1) = Pi.single b 1 →
      bracketValueHom (genPush d) (genPush c) = bracketClass (genPush d) (genPush c) →
      bracketValueHom (genPush b) (genPush a) = bracketClass (genPush b) (genPush a) := by
    intro c d hc hd hbase
    have hk : tail (n + 1) φ * pushBracket (pushGen c) (pushGen d) * (tail (n + 1) φ)⁻¹ ∈
        (homologyHom (n + 2)).ker :=
      Subgroup.Normal.conj_mem inferInstance _
        (homologyHom_pushBracket (pushGen_mem c) (pushGen_mem d)) _
    have e : johnsonValue ⟨_, hk⟩ = johnsonValue (bracketElement (genPush a) (genPush b)) :=
      johnsonValue_blockQuotient (by
        show blockQuotient _ (_ * _ * _) = blockQuotient _ (pushBracket (pushGen a) (pushGen b))
        rw [conj_tail_pushBracket φ (pushGen_mem c) (pushGen_mem d)]
        exact map_pushBracket_congr _ (fun p k h => blockQuotient_blockTwist p k h)
          ((hN _).1 (pushGen_mem c)) (pushGen_mem a) ((hN _).1 (pushGen_mem d)) (pushGen_mem b)
          (by rw [pushVec_conj_tail φ (pushGen_mem c), pushVec_pushGen, hc, pushVec_pushGen])
          (by rw [pushVec_conj_tail φ (pushGen_mem d), pushVec_pushGen, hd, pushVec_pushGen]))
    refine e.symm.trans (Multiplicative.toAdd.injective ?_)
    rw [johnsonValue_conj (tail (n + 1) φ)
      (bracketElement (genPush c) (genPush d)) hk]
    show classAct _ (bracketValueHom (genPush d) (genPush c)).toAdd = _
    rw [hbase]
    show classAct (tail (n + 1) φ) (tripleClass (classA (n + 1))
        (behindVec (pushVec (pushGen c))) (behindVec (pushVec (pushGen d)))) =
      tripleClass (classA (n + 1)) (behindVec (pushVec (pushGen a)))
        (behindVec (pushVec (pushGen b)))
    rw [classAct_tripleClass, pushVec_pushGen, pushVec_pushGen, pushVec_pushGen, pushVec_pushGen,
      ← hc, ← hd]
    simp [behindVec, ← homologyHom_apply, homologyHom_tail]
  have hπ : ∀ p k (h : p + k ≤ n + 2), blockQuotient (n + 2) (blockTwist p k h) = 1 :=
    fun p k h => blockQuotient_blockTwist p k h
  rw [classA_eq_single] at ha
  rcases hb with hb | ⟨j, rfl, hb⟩
  · have hB0 : classB n = Pi.single (.inr 0) 1 := by
      ext x
      rcases x with i | i <;> induction i using Fin.cases <;>
        simp [withHandle, Fin.succ_ne_zero]
    refine key (.inl 0) (.inr 0) ha (hB0 ▸ hb) ?_
    obtain ⟨a0, -, -, -, -, -, hA, hB⟩ := front_values (n := n)
    have hC := congrArg ((blockQuotient (n + 2)).comp (front n)) handlePushA_commutator
    simp only [MonoidHom.comp_apply, map_mul, map_inv, map_front_blockTwist _ hπ, inv_one,
      one_mul, a0, hA, hB] at hC
    have he : blockQuotient (n + 2) (pushBracket (pushGen (.inr (0 : Fin (n + 1))))⁻¹
        (pushGen (.inl 0))⁻¹) = blockQuotient (n + 2) (front n (handlePush 1 * alpha 0)) := by
      have hx := ((commute_alpha_of_mem_pushGroup (mul_mem (mul_mem (mul_mem
        (inv_mem (pushGen_mem (.inr (0 : Fin (n + 1))))) (inv_mem (pushGen_mem (.inl 0))))
          (pushGen_mem (.inr 0))) (pushGen_mem (.inl 0)))).map (blockQuotient (n + 2))).eq
      simp only [pushGen, Sum.elim_inl, Sum.elim_inr, map_mul, map_inv, a0, pushA_zero,
        pushB_zero, hC, mul_inv_cancel_left] at hx ⊢
      rw [← pushA_zero, ← pushB_zero, pushBracket_inv_inv]
      simp only [pushCommutator, Fin.val_zero, push, map_mul, map_inv, hC, pow_two]
      rw [← mul_assoc, ← hx]
    have hm : front n (handlePush 1 * alpha 0) ∈ (homologyHom (n + 2)).ker :=
      (homologyHom_eq_of_blockQuotient he).symm.trans
        (homologyHom_pushBracket (inv_mem (pushGen_mem _)) (inv_mem (pushGen_mem _)))
    have h1 : bracketValueHom ((genPush (n := n) (.inl 0))⁻¹) ((genPush (.inr 0))⁻¹) =
        johnsonValue ⟨_, hm⟩ := johnsonValue_blockQuotient he
    have h2 : bracketValueHom ((genPush (n := n) (.inl 0))⁻¹) ((genPush (.inr 0))⁻¹) =
        (bracketValueHom (genPush (.inr 0)) (genPush (.inl 0)))⁻¹ := by
      rw [map_inv, bracketValueHom_swap ((genPush (n := n) (.inl 0))⁻¹) (genPush (.inr 0)), inv_inv,
        map_inv]
    have h3 := h2.symm.trans h1
    rw [inv_eq_iff_eq_inv] at h3
    refine h3.trans (Multiplicative.toAdd.injective ?_)
    obtain ⟨_, hf⟩ := johnsonValue_window_handlePush (n := n) (by omega)
    rw [show johnsonValue ⟨_, hm⟩ = _ from hf, toAdd_inv, toAdd_ofAdd, neg_neg]
    show _ = tripleClass _ _ _
    simp [classA_eq_single, pushVec_pushGen, behindVec_single, behind]
  · refine key (.inl 0) (.inl 1) ha hb ?_
    have hm : ⁅pushA (n := j + 1) 0, pushA (n := j + 1) 1⁆ ∈ (homologyHom (j + 3)).ker := by
      have h := homologyHom_pushBracket (pushGen_mem (n := j + 1) (.inl 0)) (pushGen_mem (.inl 1))
      rw [pushBracket, pushVec_pushGen, pushVec_pushGen] at h
      simpa [pushGen] using h
    have h1 : bracketValueHom (genPush (n := j + 1) (.inl 1)) (genPush (.inl 0)) =
        johnsonValue ⟨_, hm⟩ := congrArg (⇑johnsonValue) (show bracketElement
          (genPush (.inl 0)) (genPush (.inl 1)) = ⟨_, hm⟩ from Subtype.ext (by
      show pushBracket (pushGen _) (pushGen _) = _
      rw [pushBracket, pushVec_pushGen, pushVec_pushGen]
      simp [pushGen]))
    refine h1.trans (Multiplicative.toAdd.injective ?_)
    obtain ⟨_, hc⟩ := johnsonValue_pushA_commutator (n := j)
    rw [hc, toAdd_ofAdd]
    show _ = tripleClass _ _ _
    simp [classA_eq_single, pushVec_pushGen, behindVec_single, behind]

/-- **The value of a bracket.** -/
theorem johnsonValue_pushBracket {u v : wordStabilizer (n + 2)} (hu : u ∈ pushGroup n)
    (hv : v ∈ pushGroup n) (h : pushBracket u v ∈ (homologyHom (n + 2)).ker) :
    (johnsonValue ⟨pushBracket u v, h⟩).toAdd =
      tripleClass (classA (n + 1)) (behindVec (pushVec u)) (behindVec (pushVec v)) := by
  have hx : ∀ (v : pushGroup n) (u : pushGroup n), pushVec u.1 = 0 →
      bracketClass v u = 1 := fun v u hu => by
    show Multiplicative.ofAdd _ = 1
    simp [hu, tripleClass_zero]
  have hxv : ∀ v : pushGroup n, bracketValueHom v ⟨alpha 0, alpha_push_mem_pushGroup.1⟩ = 1 :=
    fun v => (congrArg (⇑johnsonValue) (show bracketElement
      ⟨alpha 0, alpha_push_mem_pushGroup.1⟩ v = 1 from
        Subtype.ext (pushBracket_alpha v.2))).trans (map_one _)
  have hgen : ∀ a b, bracketValueHom (genPush (n := n) b) (genPush a) =
      bracketClass (genPush b) (genPush a) := by
    intro a b
    by_cases hab : a = b
    · subst hab
      refine ((congrArg (⇑johnsonValue) (show bracketElement (genPush a) (genPush a) = 1 from
        Subtype.ext (by simp [pushBracket]))).trans (map_one _)).trans ?_
      show (1 : Multiplicative (TripleClass (n + 2))) = Multiplicative.ofAdd (tripleClass _ _ _)
      rw [← tripleClass_rotate, tripleClass_self]
      rfl
    rcases le_total 0 (omega (Pi.single a (1 : ℤ)) (Pi.single b 1)) with h | h
    · exact bracketValueHom_gen hab h
    · rw [bracketValueHom_swap, bracketValueHom_gen (Ne.symm hab)
        (by rw [MoritaCore.omega_swap (Pi.single a 1)]; simpa using h)]
      show (Multiplicative.ofAdd (tripleClass _ _ _))⁻¹ = Multiplicative.ofAdd (tripleClass _ _ _)
      rw [← ofAdd_neg]
      set A := classA (n + 1)
      set X := behindVec (pushVec (pushGen a))
      set Y := behindVec (pushVec (pushGen b))
      rw [← tripleClass_rotate A X Y, ← tripleClass_rotate A Y X, tripleClass_swap X Y A]
      simp [tripleClass_swap Y X A]
  have hb : ∀ (b : Fin (n + 1) ⊕ Fin (n + 1)) (u : pushGroup n),
      bracketValueHom (genPush b) u = bracketClass (genPush b) u := fun b u => by
    rw [eq_prod_pushVec _ (hxv _) u, eq_prod_pushVec _ (hx _ _ pushVec_alpha) u]
    simp only [hgen]
  have hall : bracketValueHom ⟨v, hv⟩ ⟨u, hu⟩ = bracketClass ⟨v, hv⟩ ⟨u, hu⟩ := by
    rw [eq_prod_pushVec _ (hxv _) ⟨u, hu⟩, eq_prod_pushVec _ (hx _ _ pushVec_alpha) ⟨u, hu⟩]
    refine Finset.prod_congr rfl fun a _ => congrArg (· ^ _) ?_
    rw [bracketValueHom_swap, hb]
    show (Multiplicative.ofAdd (tripleClass _ _ _))⁻¹ = Multiplicative.ofAdd (tripleClass _ _ _)
    rw [← ofAdd_neg]
    set A := classA (n + 1)
    set X := behindVec (pushVec (pushGen a))
    set Y := behindVec (pushVec v)
    rw [← tripleClass_rotate A X Y, ← tripleClass_rotate A Y X, tripleClass_swap Y X A]
  exact congrArg Multiplicative.toAdd hall

end FiniteTypeFoundations.JohnsonKernel

end
