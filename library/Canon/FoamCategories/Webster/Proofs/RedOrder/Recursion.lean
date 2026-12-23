import Canon.FoamCategories.Webster.Proofs.RedOrder.ModCoefficients

/-!
# Recursions of the graded dimensions modulo dots

Modulo the dots of colours that occur once, a last strand of another colour satisfies the
recursion of a black last strand. A last strand of such a colour whose relations are multiples of
its dot satisfies that of a red last strand.

## Main statements

* `FloerLinks.Webster.RedOrder.one_sub_mul_modGdim_extend`: a colour outside the set.
* `FloerLinks.Webster.RedOrder.modGdim_extend_of_mem`: a colour in the set.
-/

noncomputable section

namespace FloerLinks.Webster.RedOrder

universe u v

open Canon Canon.Stendhal
open Canon.StendhalAlgebra (e x tau)
open Canon.TensorProductAlgebra (ofStendhal corner degreePiece)
open LaurentPolynomial (T)
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {D : Canon.CartanDatum I} {k : Type v} [Field k] {P : KLRParameters D k}
  {m L : ℕ} {lam : Fin m → I → ℕ} {Λ : Fin L → I → ℕ} {ν N : I →₀ ℕ}
  {π : Placement lam Λ ν N} {p : Option I} (h : AddsLastStrand π p) {S : Set I}

include h

/-- A colour occurs in the smaller content at most as often as in the larger one. -/
theorem apply_le_apply (w : Triple ν m) (i : I) : ν i ≤ N i := by
  rw [← count_some w i, ← count_some (h.extend w) i, h.extend_val, List.count_append]
  exact Nat.le_add_right _ _

variable {z : Triple N L} (g : h.Degrees P z) (w : Triple ν m)

/-- The image of the coefficients in a corner modulo dots. -/
theorem map_mkQ_evalT (δ : ℤ) :
    (h.gradedCoeffs g g.cycle w δ).map ((dotSpace P Λ N S).mkQ.comp (h.evalT P z)) =
      modCorner P Λ S (h.extend w) z δ := by
  rw [Submodule.map_comp, modCorner]
  congr 1
  ext y
  constructor
  · rintro ⟨G, hG, rfl⟩
    exact h.evalT_mem_corner g hG
  · intro hy
    obtain ⟨G, hG, he⟩ := h.exists_mem_gradedCoeffs_evalT_eq g hy
    exact ⟨G, hG, he⟩

/-- Modulo dots, the corner has the dimension of the coefficients less that of the relations. -/
theorem finrank_map_reduceCoeffs_cycle (hp : p ≠ none) (hdot : p ≠ none → 0 < g.dot)
    (hS : ∀ i ∈ S, N i ≤ 1) (hne : ∀ i ∈ S, p ≠ some i) (δ : ℤ) :
    Module.finrank k ((h.gradedCoeffs g g.cycle w δ).map (reduceCoeffs P h S z)) =
      Module.finrank k (modCorner P Λ S (h.extend w) z δ) +
        Module.finrank k ((h.gradedCoeffs g g.rel w δ).map (reduceCoeffs P h S z)) := by
  set X := h.gradedCoeffs g g.cycle w δ
  set Y := h.gradedCoeffs g g.rel w δ
  set q := reduceCoeffs P h S z
  set f := (dotSpace P Λ N S).mkQ.comp (h.evalT P z)
  have hS' : ∀ i ∈ S, ν i ≤ 1 := fun i hi => (apply_le_apply h w i).trans (hS i hi)
  have := h.finiteDimensional_gradedCoeffs g g.cycle w hdot δ
  have := h.finiteDimensional_gradedCoeffs g g.rel w hdot δ
  have hqf : X ⊓ LinearMap.ker q ≤ X ⊓ LinearMap.ker f := by
    refine le_inf inf_le_left fun G hG => ?_
    have hG0 := (reduceCoeffs_eq_zero_iff h S z G).1 hG.2
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, ← G.sum_single, map_finsuppSum]
    refine sum_mem fun c _ => ?_
    beta_reduce
    rw [h.evalT_single]
    refine sum_mem fun d _ => mul_mem_dotSpace ?_ _
    have hd := hG0 c d
    generalize G c d = y at hd ⊢
    induction hd using Submodule.iSup_induction' with
    | mem i y hy =>
      obtain ⟨b, rfl⟩ := hy
      rw [LinearMap.mulLeft_apply, map_mul, π.quotientHom_ofStendhal P,
        ← unit_mul_singleDot_of_ne h (hne i i.2), map_mul,
        (commute_ofStendhal_singleDot (hS i i.2) _).symm.eq, mul_assoc]
      exact singleDot_mul_mem_dotSpace i.2 _
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  have hker : (X ⊓ LinearMap.ker f).map q = (Y.map q).map (modRelationMap P h S z) := by
    rw [← Submodule.map_comp, show (modRelationMap P h S z).comp q = q.comp (h.relationMap P z) from
      LinearMap.ext (modRelationMap_reduceCoeffs h S z)]
    refine le_antisymm ?_ ?_
    · rintro _ ⟨G, ⟨hGX, hGf⟩, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero] at hGf
      obtain ⟨G', hG', hG'X, hG'0⟩ := exists_correction_of_mem_dotSpace h hS g (LinearMap.ker q)
        (fun i hi a ha => by
          obtain ⟨H, hH, rfl⟩ := h.exists_mem_gradedCoeffs_evalT_eq g ha
          refine ⟨h.scale P z (ofStendhal P lam ν (singleDot P lam ν i)) H,
            (reduceCoeffs_eq_zero_iff h S z _).2 fun c d => ?_,
            scale_mem_gradedCoeffs h (hS' i hi) g hH,
            (singleDot_mul_evalT_of_ne h (hS i hi) (hne i hi) z H).symm⟩
          simpa [AddsLastStrand.scale] using singleDot_mul_mem_dotSpace hi (H c d)) hGX hGf
      obtain ⟨H, hH, hHG⟩ := h.exists_relationMap_eq g hp hG'X hG'0
      refine ⟨H, hH, ?_⟩
      rw [LinearMap.comp_apply, hHG, map_sub, LinearMap.mem_ker.1 hG', sub_zero]
    · rintro _ ⟨H, hH, rfl⟩
      refine ⟨h.relationMap P z H, ⟨h.relationMap_mem_gradedCoeffs g hp hH, ?_⟩, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply,
        h.evalT_relations (by rw [h.relations_eq_range hp]; exact ⟨H, rfl⟩), map_zero]
  have hinj : Module.finrank k ((Y.map q).map (modRelationMap P h S z)) =
      Module.finrank k (Y.map q) := by
    have h0 : Y.map q ⊓ LinearMap.ker (modRelationMap P h S z) = ⊥ := by
      refine eq_bot_iff.2 fun F hF => (Submodule.mem_bot k).2 ?_
      obtain ⟨⟨G, hG, rfl⟩, hF0⟩ := hF
      refine modRelationMap_eq_zero h hp ?_ hF0
      rw [modRestrict_reduceCoeffs, h.restrict_eq_self (h.mem_quotientCoeffs_of_mem g hG)]
    have e := finrank_map_add_finrank_inf_ker (Y.map q) (modRelationMap P h S z)
    rwa [h0, finrank_bot, add_zero] at e
  have e1 := finrank_map_add_finrank_inf_ker X q
  have e2 := finrank_map_add_finrank_inf_ker X f
  have e3 := finrank_map_add_finrank_inf_ker (X ⊓ LinearMap.ker f) q
  have e4 : (X ⊓ LinearMap.ker f) ⊓ LinearMap.ker q = X ⊓ LinearMap.ker q :=
    le_antisymm (inf_le_inf_right _ inf_le_left) (le_inf hqf inf_le_right)
  rw [hker, hinj, e4] at e3
  rw [map_mkQ_evalT h g w δ] at e2
  have e2' : Module.finrank k (modCorner P Λ S (h.extend w) z δ) +
      Module.finrank k ↥(X ⊓ LinearMap.ker f) = Module.finrank k X := e2
  omega

/-- The recursion at a last strand of a colour outside the set. -/
theorem one_sub_mul_modGdim_extend (hp : p ≠ none) (hdot : p ≠ none → 0 < g.dot)
    (hS : ∀ i ∈ S, N i ≤ 1) (hne : ∀ i ∈ S, p ≠ some i) :
    (1 - T g.dot) * modGdim P Λ S (h.extend w) z =
      ∑ d : h.lengths z, (T (g.cycle d) - T (g.rel d)) * modGdim P lam S w (h.inner z d) := by
  have hT : ∀ (a : ℤ) (f : LaurentPolynomial ℤ) (n : ℤ), (T a * f).coeff n = f.coeff (n - a) :=
    fun a f n => by
      rw [T, AddMonoidAlgebra.coeff_single_mul_apply, one_mul, neg_add_eq_sub]
  refine LaurentPolynomial.ext fun δ => ?_
  simp only [sub_mul, one_mul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_sub_distrib, hT,
    coeff_modGdim]
  have e1 := finrank_map_reduceCoeffs_cycle h g w hp hdot hS hne δ
  have e2 := finrank_map_reduceCoeffs_cycle h g w hp hdot hS hne (δ - g.dot)
  have e3 := finrank_map_reduceCoeffs_step h (S := S) g g.cycle w hp hdot δ
  have e4 := finrank_map_reduceCoeffs_step h (S := S) g g.rel w hp hdot δ
  zify at e1 e2 e3 e4
  linarith

/-- The recursion at a last strand of a colour in the set, when its relations are multiples of
its dot. -/
theorem modGdim_extend_of_mem {j : I} (hp : p = some j) (hj : j ∈ S) (hν : ν j = 0)
    (hdot : g.dot = D.dot j j) (hS : ∀ i ∈ S, N i ≤ 1)
    (hrel : ∀ d, ∃ r, h.relation P z d = singleDot P Λ N j * r) :
    modGdim P Λ S (h.extend w) z =
      ∑ d : h.lengths z, T (g.cycle d) * modGdim P lam S w (h.inner z d) := by
  have hpn : p ≠ none := by simp [hp]
  have hdot' : p ≠ none → 0 < g.dot := fun _ => by
    have := D.d_pos j
    rw [hdot, show D.dot j j = D.d j * D.a j j from rfl, D.a_self]
    positivity
  have hS' : ∀ i ∈ S, ν i ≤ 1 := fun i hi => (apply_le_apply h w i).trans (hS i hi)
  have hT : ∀ (a : ℤ) (f : LaurentPolynomial ℤ) (n : ℤ), (T a * f).coeff n = f.coeff (n - a) :=
    fun a f n => by
      rw [T, AddMonoidAlgebra.coeff_single_mul_apply, one_mul, neg_add_eq_sub]
  refine LaurentPolynomial.ext fun δ => ?_
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, hT, coeff_modGdim]
  set X := h.gradedCoeffs g g.cycle w δ
  set q : (ℕ →₀ (h.lengths z → TensorProductAlgebra P lam ν)) →ₗ[k]
      (h.lengths z → ModDots P lam ν S) :=
    (Finsupp.lapply 0).comp (reduceCoeffs P h S z)
  set f := (dotSpace P Λ N S).mkQ.comp (h.evalT P z)
  have := h.finiteDimensional_gradedCoeffs g g.cycle w hdot' δ
  have hrel0 : ∀ d, h.coord P z (h.relation P z d) 0 = 0 := fun d => by
    obtain ⟨r, hr⟩ := hrel d
    have e : h.coord P z (h.relation P z d) =
        h.coord P z (x P Λ N (KLR.size ν + m) * r) := by
      refine h.coord_congr ?_
      rw [hr, ← mul_assoc (π.unit P), unit_mul_singleDot_self h hp hν,
        ← mul_assoc (π.unit P), ← (h.commute_x_unit _).eq]
    rw [e, h.coord_x_mul hpn, Finsupp.mapDomain_of_notMem_range _ _ (by simp)]
  have hqf : X ⊓ LinearMap.ker q = X ⊓ LinearMap.ker f := by
    refine le_antisymm ?_ ?_
    · intro G hG
      refine ⟨hG.1, ?_⟩
      have hG0 : ∀ d, G 0 d ∈ dotSpace P lam ν S := fun d => by
        have := congrFun (LinearMap.mem_ker.1 hG.2) d
        simpa [q] using this
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero,
        show G = Finsupp.single 0 (G 0) +
          (Finsupp.comapDomain Nat.succ G Nat.succ_injective.injOn).mapDomain Nat.succ from
          Finsupp.ext fun c => by
            rcases c with _ | c
            · simp [Finsupp.mapDomain_of_notMem_range]
            · simp [Finsupp.mapDomain_apply Nat.succ_injective, Finsupp.comapDomain_apply],
        map_add]
      refine add_mem ?_ ?_
      · rw [h.evalT_single]
        refine sum_mem fun d _ => mul_mem_dotSpace ?_ _
        have hd := hG0 d
        generalize G 0 d = y at hd ⊢
        induction hd using Submodule.iSup_induction' with
        | mem i y hy =>
          obtain ⟨b, rfl⟩ := hy
          rw [LinearMap.mulLeft_apply, map_mul, π.quotientHom_ofStendhal P]
          by_cases hij : (i : I) = j
          · rw [hij, singleDot_eq_zero hν, map_zero, map_zero, zero_mul]
            exact zero_mem _
          rw [← unit_mul_singleDot_of_ne h (by rw [hp]; simpa using Ne.symm hij), map_mul,
            (commute_ofStendhal_singleDot (hS i i.2) _).symm.eq, mul_assoc]
          exact singleDot_mul_mem_dotSpace i.2 _
        | zero => rw [map_zero]; exact zero_mem _
        | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
      · rw [← singleDot_mul_evalT_self h (hS j hj) hp hν]
        exact singleDot_mul_mem_dotSpace hj _
    · intro G hG
      refine ⟨hG.1, ?_⟩
      have hGf := hG.2
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero] at hGf
      obtain ⟨G', hG', hG'X, hG'0⟩ := exists_correction_of_mem_dotSpace h hS g (LinearMap.ker q)
        (fun i hi a ha => by
          obtain ⟨H, hH, rfl⟩ := h.exists_mem_gradedCoeffs_evalT_eq g ha
          by_cases hij : i = j
          · subst hij
            rw [← hdot] at hH
            refine ⟨H.mapDomain Nat.succ, ?_, mapDomain_succ_mem_gradedCoeffs h hpn g hH,
              (singleDot_mul_evalT_self h (hS i hi) hp hν z H).symm⟩
            refine LinearMap.mem_ker.2 (funext fun d => ?_)
            simp [q, reduceCoeffs_mapDomain, Finsupp.mapDomain_of_notMem_range]
          · have hne : p ≠ some i := by rw [hp]; simpa using Ne.symm hij
            refine ⟨h.scale P z (ofStendhal P lam ν (singleDot P lam ν i)) H, ?_,
              scale_mem_gradedCoeffs h (hS' i hi) g hH,
              (singleDot_mul_evalT_of_ne h (hS i hi) hne z H).symm⟩
            refine LinearMap.mem_ker.2 (funext fun d => ?_)
            simpa [q, AddsLastStrand.scale] using singleDot_mul_mem_dotSpace hi (H 0 d)) hG.1 hGf
      obtain ⟨H, -, hHG⟩ := h.exists_relationMap_eq g hpn hG'X hG'0
      have h0 : q (h.relationMap P z H) = 0 := by
        clear hHG
        induction H using Finsupp.induction_linear with
        | zero => simp
        | add H H' hH hH' => rw [map_add, map_add, hH, hH', add_zero]
        | single c v =>
          rw [h.relationMap_single, map_sum]
          refine Finset.sum_eq_zero fun d _ => funext fun d' => ?_
          rcases c with _ | c
          · simp [q, AddsLastStrand.scale, hrel0]
          · simp only [q, LinearMap.comp_apply, Finsupp.lapply_apply, reduceCoeffs_apply,
              h.apply_iterate_mapDomain]
            simp
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      rwa [hHG, map_sub, LinearMap.mem_ker.1 hG', sub_zero] at h0
  have himage : X.map q =
      Submodule.pi Set.univ fun d => modCorner P lam S w (h.inner z d) (δ - g.cycle d) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨G, hG, rfl⟩ d -
      exact ⟨G 0 d, by simpa using hG.1 0 d, by simp [q]⟩
    · intro v hv
      choose a ha hav using fun d => hv d (Set.mem_univ _)
      refine ⟨Finsupp.single 0 a, ⟨fun c d => ?_, fun h' => absurd h' hpn⟩, funext fun d => ?_⟩
      · rcases c with _ | c
        · simpa using ha d
        · simp
      · simpa [q] using hav d
  have e1 := finrank_map_add_finrank_inf_ker X q
  have e2 := finrank_map_add_finrank_inf_ker X f
  rw [← hqf, map_mkQ_evalT h g w δ] at e2
  have e5 : Module.finrank k (X.map q) =
      ∑ d : h.lengths z, Module.finrank k (modCorner P lam S w (h.inner z d) (δ - g.cycle d)) := by
    rw [himage, ← Module.finrank_pi_fintype k]
    exact LinearEquiv.finrank_eq
      { toFun := fun v d => ⟨v.1 d, v.2 d (Set.mem_univ _)⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun v => ⟨fun d => v d, fun d _ => (v d).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have e2' : Module.finrank k (modCorner P Λ S (h.extend w) z δ) +
      Module.finrank k ↥(X ⊓ LinearMap.ker q) = Module.finrank k X := e2
  rw [← Nat.cast_sum]
  norm_cast
  omega

end FloerLinks.Webster.RedOrder

end
