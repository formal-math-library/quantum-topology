/-
The elements of the subgroups of the standard curves with the values of triples and pairs.
-/
import Canon.Casson.Morita.Proofs.JohnsonKernel.CurveDetection
import Canon.Casson.Morita.Proofs.JohnsonKernel.FlipNormaliser
import Canon.Casson.Morita.Proofs.JohnsonKernel.InnerPairs
import Canon.Casson.Morita.Proofs.JohnsonKernel.RealiserValue

/-!
# Triples and pairs

For three standard curves on distinct handles an element of the three subgroups has the value of
their triple, and for a handle and a curve off it an element of the subgroup of the curve has the
value of the pair and the curve; the latter are the inner elements behind a move of the handle to
the first.  An element of the subgroup of a curve whose value avoids the handle of another curve
comes from behind that curve, so the two subgroups commute there.

## Main results

* `FiniteTypeFoundations.JohnsonKernel.exists_triple_element`: the triples.
* `FiniteTypeFoundations.JohnsonKernel.exists_isPair`: the pairs.
* `FiniteTypeFoundations.JohnsonKernel.commute_of_value`: the commutation.
-/

noncomputable section

namespace FiniteTypeFoundations.JohnsonKernel

open Surface.Johnson (wordStabilizer)
open MoritaCore (Vec cl omega blockTwist)
open TripleSystem (Curve dual)

variable {g n : ℕ} {G : Type*} [Group G]

/-- The value of two. -/
theorem fin_val_two : ((2 : Fin (n + 3)) : ℕ) = 2 :=
  show 2 % (n + 3) = 2 from Nat.mod_eq_of_lt (by omega)

/-- The pushes are products of twists. -/
theorem pushGroup_le_twistGroup : pushGroup n ≤ twistGroup (n + 2) := by
  obtain ⟨hA, hG⟩ := twists_mem_twistGroup (n + 1)
  have hs : ∀ j, shift n j ∈ twistGroup (n + 2) := fun j => by
    by_cases h : j < n + 1
    · rw [show j = ((⟨j, h⟩ : Fin (n + 1)) : ℕ) from rfl, shift_eq]
      exact (hG _).2
    · rw [shift, dif_neg h]; exact one_mem _
  have hp : ∀ {u}, u ∈ twistGroup (n + 2) → ∀ i, push u i ∈ twistGroup (n + 2) := by
    intro u hu i
    induction i with
    | zero => exact hu
    | succ i ih => exact mul_mem (mul_mem (hs _) ih) (inv_mem (hs _))
  refine (Subgroup.closure_le _).2 ?_
  rintro _ (rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩)
  exacts [(hA 0).1, hp (fixingGroup_le_twistGroup n mem_fixingGroup.2.1) _,
    hp (fixingGroup_le_twistGroup n mem_fixingGroup.2.2) _]

/-- Powers by units commute only if the elements do. -/
theorem commute_of_zpow {a b : G} {s s' : ℤ} (hs : IsUnit s) (hs' : IsUnit s')
    (h : Commute (a ^ s) (b ^ s')) : Commute a b := by
  rcases Int.isUnit_iff.1 hs with rfl | rfl <;> rcases Int.isUnit_iff.1 hs' with rfl | rfl <;>
    simpa using h

/-- Curves on three distinct handles. -/
theorem injective_fst_three {c d e : Curve g} (h1 : c.1 ≠ d.1) (h2 : d.1 ≠ e.1) (h3 : c.1 ≠ e.1) :
    Function.Injective fun i => (![c, d, e] i).1 := fun i i' h => by
  fin_cases i <;> fin_cases i' <;>
    first
      | rfl
      | exact absurd h h1
      | exact absurd h.symm h1
      | exact absurd h h2
      | exact absurd h.symm h2
      | exact absurd h h3
      | exact absurd h.symm h3

/-- A conjugation that moves both to commuting elements. -/
theorem commute_of_conj {a b r : G} {s s' : ℤ} (hs : IsUnit s) (hs' : IsUnit s')
    (h : Commute ((r * a * r⁻¹) ^ s) ((r * b * r⁻¹) ^ s')) : Commute a b := by
  have h' := (commute_of_zpow hs hs' h).map (MulAut.conj r⁻¹).toMonoidHom
  simpa [mul_assoc] using h'

/-- Moves keep distinct handles distinct. -/
theorem Moves.fst_ne {π : wordStabilizer (n + 2) →* G} {θ : wordStabilizer (n + 2)}
    {σ : Equiv.Perm (Curve (n + 2))} (hθ : Moves π θ σ) {c d : Curve (n + 2)} (h : c.1 ≠ d.1) :
    (σ c).1 ≠ (σ d).1 := fun e => by
  rcases TripleSystem.eq_or_eq_dual e with e' | e'
  · exact h (congrArg Prod.fst (σ.injective e')).symm
  · rw [← hθ.apply_dual] at e'
    exact h (congrArg Prod.fst (σ.injective e')).symm

section Pairs

variable (π : wordStabilizer (n + 2) →* G)

/-- An element with the value of a handle and a curve, in the subgroup of the curve. -/
def IsPair (j : Fin (n + 2)) (c : Curve (n + 2)) (y : G) : Prop :=
  y ∈ curveSubgroup π c ∧ HasValue π y (curveTriple (j, false) (j, true) c)

variable {π}

/-- Moves carry pairs to pairs, up to an inverse. -/
theorem IsPair.conj {θ : wordStabilizer (n + 2)} {σ : Equiv.Perm (Curve (n + 2))} {y : G}
    {j : Fin (n + 2)} {c : Curve (n + 2)} (h : IsPair π j c y) (hθ : Moves π θ σ) :
    ∃ s : ℤ, IsUnit s ∧ IsPair π (σ (j, false)).1 (σ c) ((π θ * y * (π θ)⁻¹) ^ s) := by
  obtain ⟨s, hs, e⟩ := hθ.classAct_curveTriple (j, false) (j, true) c
  rw [show ((j, true) : Curve (n + 2)) = dual (j, false) from rfl, hθ.apply_dual] at e
  have hv := h.2.conj θ
  rw [show ((j, true) : Curve (n + 2)) = dual (j, false) from rfl, e] at hv
  generalize σ (j, false) = p at hv ⊢
  obtain ⟨k, b⟩ := p
  cases b
  · refine ⟨s, hs, zpow_mem ((hθ c).1.conj_mem h.1) _, ?_⟩
    have h' := hv.zpow s
    rwa [smul_smul, Int.isUnit_mul_self hs, one_smul] at h'
  · refine ⟨-s, hs.neg, zpow_mem ((hθ c).1.conj_mem h.1) _, ?_⟩
    have h' := hv.zpow (-s)
    rw [smul_smul, neg_mul, Int.isUnit_mul_self hs, neg_one_zsmul, curveTriple,
      ← tripleClass_swap] at h'
    exact h'

end Pairs

variable {π : wordStabilizer (n + 3) →* G}
variable (hπ : ∀ p h (hph : p + h ≤ n + 3), π (blockTwist p h hph) = 1)
  (hker : π.ker ≤ (homologyHom (n + 3)).ker) (hinner : ∀ θ w, Realises θ w → π θ = 1)
  (hval : ∀ θ : (homologyHom (n + 3)).ker, π θ = 1 → johnsonValue θ = 1)
include hπ hker hinner hval

omit hval in
/-- **The inner elements behind are the pairs of the first handle.** -/
theorem exists_pairHom : ∃ ι : Multiplicative (Vec (n + 2)) →* G,
    (∀ φ : wordStabilizer (n + 2), homologyHom (n + 2) φ = 1 → ∀ v,
      Commute (π (tail (n + 2) φ)) (ι v)) ∧
    (∀ φ v, π (tail (n + 2) φ) * ι v * (π (tail (n + 2) φ))⁻¹ ∈ ι.range) ∧
    ∀ c : Curve (n + 2),
      IsPair π 0 (c.1.succ, c.2) (ι (Multiplicative.ofAdd (-curveClass c))) := by
  obtain ⟨ι, hι⟩ := exists_innerHom π hπ
  refine ⟨ι, fun φ h1 v => ?_, fun φ v => ⟨_, (conj_tail_innerHom π ι hι φ v.toAdd).symm⟩,
    fun c => ⟨?_, ?_⟩⟩
  · have h := conj_tail_innerHom π ι hι φ v.toAdd
    rw [h1, ofAdd_toAdd] at h
    exact mul_inv_eq_iff_eq_mul.1 h
  · rw [ofAdd_neg, map_inv, inv_mem_iff]
    exact innerHom_mem_curveSubgroup π hπ ι hι
      (flip_mem_normalizer π hπ hker hinner) c
  · obtain ⟨w, hw⟩ := MoritaCore.exists_cl_eq (-curveClass c)
    obtain ⟨θ, -, hθ⟩ : w ∈ realisedWords (⊤ : Subgroup (wordStabilizer (n + 2))) :=
      realisedWords_top (n + 1) ▸ trivial
    obtain ⟨hk, e⟩ := johnsonValue_tail_realiser hθ
    rw [← hw, ← hι θ w hθ]
    refine ⟨⟨_, hk⟩, rfl, ?_⟩
    rw [e, toAdd_ofAdd, hw, map_neg, ← neg_one_zsmul (behindVec (curveClass c)),
      ← one_smul ℤ (classA (n + 2)), ← one_smul ℤ (classB (n + 2)), tripleClass_smul, one_mul,
      one_mul, neg_one_zsmul, neg_neg, behindVec_curveClass, classA_eq_curveClass,
      show classB (n + 2) = curveClass ((0 : Fin (n + 3)), true) from
        curveClass_withHandle.2.1.symm]

omit hval in
/-- **The pairs.** -/
theorem exists_isPair (j : Fin (n + 3)) (c : Curve (n + 3)) (hc : c.1 ≠ j) :
    ∃ y, IsPair π j c y := by
  obtain ⟨ι, -, -, hp⟩ := exists_pairHom hπ hker hinner
  obtain ⟨θ, σ, hθ, hσ⟩ := exists_move (π := π) hπ (flip_mem_normalizer π hπ hker hinner)
    (m := 1) (by omega) (fun _ => ((j, false) : Curve (n + 3)))
    (fun _ _ _ => Subsingleton.elim _ _)
  have hj : σ (j, false) = (0, false) := hσ 0
  have h0 : (σ c).1 ≠ 0 := by
    have := hθ.fst_ne (c := c) (d := (j, false)) hc
    rwa [hj] at this
  obtain ⟨k, hk⟩ := Fin.exists_succ_eq.2 h0
  have h := hp (k, (σ c).2)
  rw [hk] at h
  obtain ⟨s, -, h'⟩ := h.conj hθ.inv
  rw [show σ⁻¹ (0, false) = (j, false) by rw [← hj]; exact σ.symm_apply_apply _,
    show σ⁻¹ (σ c) = c from σ.symm_apply_apply _] at h'
  exact ⟨_, h'⟩

/-- Pairs of the first handle are inner elements. -/
theorem IsPair.eq_of_zero {c : Curve (n + 3)} {y y' : G} (h : IsPair π 0 c y)
    (h' : IsPair π 0 c y') : y = y' :=
  eq_of_hasValue hπ hker hinner hval h.1 h'.1 h.2 h'.2

/-- The triple of the first curves of the first three handles. -/
theorem exists_triple_first : ∃ y, y ∈ curveSubgroup π ((0 : Fin (n + 3)), false) ∧
    y ∈ curveSubgroup π (1, false) ∧ y ∈ curveSubgroup π (2, false) ∧
    HasValue π y (curveTriple (0, false) (1, false) (2, false)) := by
  have h0 := pushGen_mem (n := n + 1) (.inl 0)
  have h1 := pushGen_mem (n := n + 1) (.inl 1)
  have hk := homologyHom_pushBracket h0 h1
  set y := π (pushBracket (pushA (n := n + 1) 0) (pushA 1)) with hy
  have hy0 : y ∈ curveSubgroup π ((0 : Fin (n + 3)), false) := by
    rw [curveSubgroup_zero]; exact ⟨_, ⟨pushBracket_mem h0 h1, hk⟩, rfl⟩
  have hy1 : y ∈ curveSubgroup π ((1 : Fin (n + 3)), false) :=
    map_pushBracket_mem_curveSubgroup π hπ hker hinner
  have hv : HasValue π y (curveTriple (0, false) (1, false) (2, false)) := by
    refine ⟨⟨_, hk⟩, rfl, ?_⟩
    rw [johnsonValue_pushBracket h0 h1 hk, pushVec_pushGen, pushVec_pushGen,
      show Pi.single (Sum.inl (0 : Fin (n + 2))) (1 : ℤ) = curveClass (0, false) from rfl,
      show Pi.single (Sum.inl (1 : Fin (n + 2))) (1 : ℤ) = curveClass (1, false) from rfl,
      behindVec_curveClass, behindVec_curveClass, classA_eq_curveClass]
    rfl
  have hσ := moves_exchange (π := π) hπ (1 : Fin (n + 2))
  set σ := (Equiv.swap (1 : Fin (n + 2)).castSucc (1 : Fin (n + 2)).succ).prodCongr
    (Equiv.refl Bool)
  have e1 : (1 : Fin (n + 2)).castSucc = (1 : Fin (n + 3)) := rfl
  have e2 : (1 : Fin (n + 2)).succ = (2 : Fin (n + 3)) := rfl
  have s0 : σ (0, false) = (0, false) :=
    Prod.ext (Equiv.swap_apply_of_ne_of_ne (by simp)
      (Fin.succ_ne_zero _).symm) rfl
  have s1 : σ (1, false) = (2, false) :=
    Prod.ext ((congrArg _ e1.symm).trans ((Equiv.swap_apply_left _ _).trans e2)) rfl
  have s2 : σ (2, false) = (1, false) :=
    Prod.ext ((congrArg _ e2.symm).trans ((Equiv.swap_apply_right _ _).trans e1)) rfl
  refine ⟨y, hy0, hy1, ?_, hv⟩
  have g0 := (hσ (0, false)).1.conj_mem hy0
  have g1 := (hσ (1, false)).1.conj_mem hy1
  rw [s0] at g0
  rw [s1] at g1
  have hv' := hv.conj (exchange (1 : Fin (n + 2)))
  rw [curveTriple, classAct_tripleClass_hom, homologyHom_exchange_curveClass,
    homologyHom_exchange_curveClass, homologyHom_exchange_curveClass] at hv'
  change HasValue π _ (curveTriple (σ (0, false)) (σ (1, false)) (σ (2, false))) at hv'
  rw [s0, s1, s2, curveTriple, tripleClass_swap_right] at hv'
  have e := eq_of_hasValue hπ hker hinner hval (inv_mem g0) hy0 hv'.inv
    (by rwa [neg_neg])
  exact e ▸ inv_mem g1

/-- **The triples.** -/
theorem exists_triple_element {c d e : Curve (n + 3)} (h1 : c.1 ≠ d.1) (h2 : d.1 ≠ e.1)
    (h3 : c.1 ≠ e.1) : ∃ y, y ∈ curveSubgroup π c ∧ y ∈ curveSubgroup π d ∧
      y ∈ curveSubgroup π e ∧ HasValue π y (curveTriple c d e) := by
  obtain ⟨θ, σ, hθ, hσ⟩ := exists_move (π := π) hπ (flip_mem_normalizer π hπ hker hinner)
    (m := 3) (by omega) ![c, d, e] (injective_fst_three h1 h2 h3)
  obtain ⟨y, hy0, hy1, hy2, hv⟩ := exists_triple_first hπ hker hinner hval
  have hi : ∀ {x : Curve (n + 3)} {x' : Curve (n + 3)}, σ x = x' → σ⁻¹ x' = x :=
    fun h => h ▸ σ.symm_apply_apply _
  have e0 : σ⁻¹ ((0 : Fin (n + 3)), false) = c := hi (hσ 0)
  have e1 : σ⁻¹ ((1 : Fin (n + 3)), false) = d := hi (hσ 1)
  have e2 : σ⁻¹ ((2 : Fin (n + 3)), false) = e := hi (hσ 2)
  obtain ⟨s, hs, es⟩ := hθ.inv.classAct_curveTriple ((0 : Fin (n + 3)), false) (1, false) (2, false)
  refine ⟨(π θ⁻¹ * y * (π θ⁻¹)⁻¹) ^ s, zpow_mem (e0 ▸ (hθ.inv _).1.conj_mem hy0) _,
    zpow_mem (e1 ▸ (hθ.inv _).1.conj_mem hy1) _, zpow_mem (e2 ▸ (hθ.inv _).1.conj_mem hy2) _, ?_⟩
  have h := (hv.conj θ⁻¹).zpow s
  rwa [es, smul_smul, Int.isUnit_mul_self hs, one_smul, e0, e1, e2] at h

/-- An element of the subgroup of `a 1` whose value lies behind it comes from behind. -/
theorem exists_tail_of_value {y : G} {v : TripleClass (n + 3)}
    (hy : y ∈ curveSubgroup π ((1 : Fin (n + 3)), false)) (hv : HasValue π y v)
    (hmem : v ∈ AddSubgroup.closure {v | ∃ d e : Curve (n + 3),
      (2 ≤ (d.1 : ℕ) ∧ 2 ≤ (e.1 : ℕ)) ∧ v = curveTriple (1, false) d e}) :
    ∃ φ ∈ twistGroup (n + 2), homologyHom (n + 2) φ = 1 ∧ π (tail (n + 2) φ) = y := by
  set H := curveSubgroup π ((1 : Fin (n + 3)), false) ⊓
    (twistGroup (n + 2) ⊓ (homologyHom (n + 2)).ker).map (π.comp (tail (n + 2))) with hH
  suffices h : ∃ z ∈ H, HasValue π z v by
    obtain ⟨z, ⟨hz, φ, hφ, rfl⟩, hzv⟩ := h
    exact ⟨φ, hφ.1, hφ.2, eq_of_hasValue hπ hker hinner hval hz hy hzv hv⟩
  refine exists_hasValue_of_mem_closure ?_ hmem
  rintro _ ⟨⟨i, a⟩, ⟨l, b⟩, ⟨hi, hl⟩, rfl⟩
  change 2 ≤ (i : ℕ) at hi
  change 2 ≤ (l : ℕ) at hl
  obtain ⟨i', rfl⟩ : ∃ i' : Fin (n + 1), i = i'.succ.succ :=
    ⟨⟨(i : ℕ) - 2, by omega⟩, Fin.ext (by simp; omega)⟩
  obtain ⟨l', rfl⟩ : ∃ l' : Fin (n + 1), l = l'.succ.succ :=
    ⟨⟨(l : ℕ) - 2, by omega⟩, Fin.ext (by simp; omega)⟩
  set u := pushGen (n := n) (bif a then .inr i' else .inl i')
  set u' := pushGen (n := n) (bif b then .inr l' else .inl l')
  have hu := pushGen_mem (n := n) (bif a then .inr i' else .inl i')
  have hu' := pushGen_mem (n := n) (bif b then .inr l' else .inl l')
  have hin : pushBracket u u' ∈ pushGroup n ⊓ (homologyHom (n + 2)).ker :=
    ⟨pushBracket_mem hu hu', homologyHom_pushBracket hu hu'⟩
  refine ⟨π (tail (n + 2) (pushBracket u u')), ⟨map_tail_mem_curveSubgroup π hin, _,
    ⟨pushGroup_le_twistGroup hin.1, hin.2⟩, rfl⟩, ?_⟩
  obtain ⟨v₁, hv₁, v₂, hv₂, e₁, e₂, e⟩ := exists_exchange_conj_pushBracket hu hu'
  have h : HasValue π (π (pushBracket v₁ v₂))
      (curveTriple (0, false) (i'.succ.succ, a) (l'.succ.succ, b)) := by
    refine ⟨⟨_, homologyHom_pushBracket hv₁ hv₂⟩, rfl, ?_⟩
    refine (johnsonValue_pushBracket hv₁ hv₂ _).trans ?_
    rw [e₁, e₂, pushVec_pushGen, pushVec_pushGen,
      show Pi.single (bif a then Sum.inr i' else Sum.inl i') (1 : ℤ) = curveClass (i', a) from rfl,
      show Pi.single (bif b then Sum.inr l' else Sum.inl l') (1 : ℤ) = curveClass (l', b) from rfl,
      ← curveClass_withHandle.2.2 i' a, ← curveClass_withHandle.2.2 l' b,
      behindVec_curveClass, behindVec_curveClass, classA_eq_curveClass]
  have hswap : ∀ x : Fin (n + 1),
      Equiv.swap (0 : Fin (n + 2)).castSucc (0 : Fin (n + 2)).succ x.succ.succ = x.succ.succ :=
    fun x => Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
      fun e => Fin.succ_ne_zero _ (Fin.succ_injective _ e)
  have h' := h.conj (exchange (0 : Fin (n + 2)))
  rw [← map_inv, ← map_mul, ← map_mul, ← e, curveTriple, classAct_tripleClass_hom,
    homologyHom_exchange_curveClass, homologyHom_exchange_curveClass,
    homologyHom_exchange_curveClass,
    hswap i', hswap l'] at h'
  simpa using h'

/-- **An element whose value avoids a curve commutes with the subgroup of that curve.** -/
theorem commute_of_value {c h : Curve (n + 3)} (hch : c.1 ≠ h.1) {y z : G}
    {v : TripleClass (n + 3)} (hy : y ∈ curveSubgroup π c) (hv : HasValue π y v)
    (hmem : v ∈ AddSubgroup.closure {v | ∃ d e : Curve (n + 3),
      (d.1 ≠ c.1 ∧ d.1 ≠ h.1 ∧ e.1 ≠ c.1 ∧ e.1 ≠ h.1) ∧ v = curveTriple c d e})
    (hz : z ∈ curveSubgroup π h) : Commute y z := by
  obtain ⟨θ, σ, hθ, hσ⟩ := exists_move (π := π) hπ (flip_mem_normalizer π hπ hker hinner)
    (m := 2) (by omega) ![h, c] (fun i i' e => by
      fin_cases i <;> fin_cases i' <;>
        first | rfl | exact absurd e hch | exact absurd e.symm hch)
  have h0 : σ h = ((0 : Fin (n + 3)), false) := hσ 0
  have h1 : σ c = ((1 : Fin (n + 3)), false) := hσ 1
  have hy' := (hθ c).1.conj_mem hy
  have hz' := (hθ h).1.conj_mem hz
  rw [h1] at hy'
  rw [h0, curveSubgroup_zero] at hz'
  have hm := hθ.classAct_mem_closure (P := fun d e => d.1 ≠ c.1 ∧ d.1 ≠ h.1 ∧ e.1 ≠ c.1 ∧
    e.1 ≠ h.1) c hmem
  obtain ⟨φ, hφ, h1φ, e⟩ := exists_tail_of_value hπ hker hinner hval hy' (hv.conj θ)
    (AddSubgroup.closure_mono (by
      rintro _ ⟨d, f, ⟨a1, a2, a3, a4⟩, rfl⟩
      have key : ∀ x : Curve (n + 3), (σ⁻¹ x).1 ≠ c.1 → (σ⁻¹ x).1 ≠ h.1 → 2 ≤ (x.1 : ℕ) := by
        intro x b1 b2
        have c1 := hθ.fst_ne b1
        have c2 := hθ.fst_ne b2
        rw [h1, show σ (σ⁻¹ x) = x from σ.apply_symm_apply x] at c1
        rw [h0, show σ (σ⁻¹ x) = x from σ.apply_symm_apply x] at c2
        have a0 : (x.1 : ℕ) ≠ 0 := fun e => c2 (Fin.ext e)
        have a1 : (x.1 : ℕ) ≠ 1 := fun e => c1 (Fin.ext (e.trans (Fin.val_one (n + 1)).symm))
        omega
      exact ⟨d, f, ⟨key d a1 a2, key f a3 a4⟩, by rw [h1]⟩) hm)
  have := commute_tail_pushKernel π hπ hker hφ h1φ hz'
  rw [e] at this
  exact commute_of_conj (r := π θ) isUnit_one isUnit_one (by simpa only [zpow_one] using this)

omit hπ hker hinner hval in
/-- The value of a pair avoids every handle but that of its curve. -/
theorem curveTriple_pair_mem {j k : Fin g} {c : Curve g} (hck : c.1 ≠ k) :
    curveTriple (j, false) (j, true) c ∈ AddSubgroup.closure
      {v | ∃ d e : Curve g, (d.1 ≠ c.1 ∧ d.1 ≠ k ∧ e.1 ≠ c.1 ∧ e.1 ≠ k) ∧
        v = curveTriple c d e} := by
  have hgen : ∀ l, l ≠ k → curveTriple (l, false) (l, true) c ∈ AddSubgroup.closure
      {v | ∃ d e : Curve g, (d.1 ≠ c.1 ∧ d.1 ≠ k ∧ e.1 ≠ c.1 ∧ e.1 ≠ k) ∧
        v = curveTriple c d e} := by
    intro l hl
    by_cases hlc : l = c.1
    · subst hlc
      obtain ⟨i, b⟩ := c
      have h0 : curveTriple (i, false) (i, true) (i, b) = 0 := by
        cases b
        · rw [curveTriple, ← tripleClass_rotate, ← tripleClass_rotate, tripleClass_self]
        · rw [curveTriple, ← tripleClass_rotate, tripleClass_self]
      rw [h0]
      exact zero_mem _
    · exact AddSubgroup.subset_closure
        ⟨(l, false), (l, true), ⟨hlc, hl, hlc, hl⟩, (tripleClass_rotate _ _ _).symm.trans
          (tripleClass_rotate _ _ _).symm⟩
  by_cases hj : j = k
  · subst hj
    rw [eq_neg_of_add_eq_zero_left
      ((Finset.add_sum_erase Finset.univ (fun l => curveTriple (l, false) (l, true) c)
        (Finset.mem_univ j)).trans (sum_curveTriple c))]
    exact neg_mem (sum_mem fun l hl => hgen l (Finset.mem_erase.1 hl).1)
  · exact hgen j hj

/-- A move of the handle to the first carries its pairs to inner elements behind. -/
theorem IsPair.conj_mem_range {ι : Multiplicative (Vec (n + 2)) →* G}
    (hι : ∀ c : Curve (n + 2),
      IsPair π 0 (c.1.succ, c.2) (ι (Multiplicative.ofAdd (-curveClass c))))
    {θ : wordStabilizer (n + 3)} {σ : Equiv.Perm (Curve (n + 3))} (hθ : Moves π θ σ)
    {j : Fin (n + 3)} {c : Curve (n + 3)} {y : G} (hy : IsPair π j c y) (hc : c.1 ≠ j)
    (hj : (σ (j, false)).1 = 0) : π θ * y * (π θ)⁻¹ ∈ ι.range := by
  obtain ⟨s, hs, h'⟩ := hy.conj hθ
  rw [hj] at h'
  have h0 : (σ c).1 ≠ 0 := hj ▸ hθ.fst_ne (c := c) (d := (j, false)) hc
  obtain ⟨k, hk⟩ := Fin.exists_succ_eq.2 h0
  have h'' := hι (k, (σ c).2)
  rw [hk] at h''
  have h : (π θ * y * (π θ)⁻¹) ^ s ∈ ι.range :=
    ⟨_, (IsPair.eq_of_zero hπ hker hinner hval h' h'').symm⟩
  rcases Int.isUnit_iff.1 hs with rfl | rfl
  · rwa [zpow_one] at h
  · rwa [zpow_neg, zpow_one, inv_mem_iff] at h

/-- **The pairs of one handle commute.** -/
theorem IsPair.commute {j : Fin (n + 3)} {c d : Curve (n + 3)} {y z : G} (hy : IsPair π j c y)
    (hz : IsPair π j d z) (hc : c.1 ≠ j) (hd : d.1 ≠ j) : Commute y z := by
  obtain ⟨ι, -, -, hp⟩ := exists_pairHom hπ hker hinner
  obtain ⟨θ, σ, hθ, hσ⟩ := exists_move (π := π) hπ (flip_mem_normalizer π hπ hker hinner)
    (m := 1) (by omega) (fun _ => ((j, false) : Curve (n + 3)))
    (fun _ _ _ => Subsingleton.elim _ _)
  have hj : (σ (j, false)).1 = 0 := congrArg Prod.fst (hσ 0)
  obtain ⟨a, ha⟩ := hy.conj_mem_range hπ hker hinner hval hp hθ hc hj
  obtain ⟨b, hb⟩ := hz.conj_mem_range hπ hker hinner hval hp hθ hd hj
  refine commute_of_conj (r := π θ) isUnit_one isUnit_one ?_
  rw [zpow_one, zpow_one, ← ha, ← hb]
  exact (Commute.all a b).map ι

/-- **The pairs of two handles of dual curves commute.** -/
theorem IsPair.commute_dual {j k : Fin (n + 3)} {c : Curve (n + 3)} {y z : G}
    (hy : IsPair π j c y) (hz : IsPair π k (dual c) z) (hjk : j ≠ k) (hc : c.1 ≠ j)
    (hc' : c.1 ≠ k) : Commute y z := by
  obtain ⟨ι, hcomm, -, hp⟩ := exists_pairHom hπ hker hinner
  obtain ⟨θ, σ, hθ, hσ⟩ := exists_move (π := π) hπ (flip_mem_normalizer π hπ hker hinner)
    (m := 3) (by omega) ![(j, false), dual c, (k, false)]
    (injective_fst_three hc.symm hc' hjk)
  have hj : σ (j, false) = ((0 : Fin (n + 3)), false) := hσ 0
  have h1 : σ (dual c) = ((1 : Fin (n + 3)), false) := hσ 1
  have hk : σ (k, false) = ((2 : Fin (n + 3)), false) := hσ 2
  have hc1 : σ c = (((0 : Fin (n + 2)).succ : Fin (n + 3)), true) := by
    rw [← TripleSystem.dual_dual c, hθ.apply_dual, h1]; rfl
  obtain ⟨s, hs, hy'⟩ := hy.conj hθ
  rw [hj, hc1] at hy'
  have ey := IsPair.eq_of_zero hπ hker hinner hval hy' (hp (0, true))
  obtain ⟨s', hs', hz'⟩ := hz.conj hθ
  rw [hk, h1] at hz'
  obtain ⟨φ, -, hφ1, e⟩ := exists_tail_of_value hπ hker hinner hval hz'.1 hz'.2
    (AddSubgroup.subset_closure ⟨(2, false), (2, true),
      ⟨le_of_eq fin_val_two.symm, le_of_eq fin_val_two.symm⟩,
      (tripleClass_rotate _ _ _).symm.trans (tripleClass_rotate _ _ _).symm⟩)
  exact commute_of_conj hs hs' (ey ▸ e ▸ (hcomm φ hφ1 _).symm)

end FiniteTypeFoundations.JohnsonKernel

end
