/-
Two complex structures that are conjugate to each other on a summand.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.BorderAlgebra
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.TwoFramings
import Canon.Lemmas.InstantonFloer.ComplexAppend

/-!
# Conjugate complex structures on a summand

Let a linear map be the sum of two maps, and let two complex structures commute with it that agree
on the first summand and are conjugate to each other on the second one.  The complex framings for
the two structures differ by the sign `(-1) ^ (k + l)`, if the second map has a complex framing with
`k` unknowns and `l` equations.

## Main results

* `FloerAnalysis.Orientation.isFraming_append_of_split`: framings of two summands, side by side.
* `FloerAnalysis.Orientation.exists_isComplexFraming_conjugate`: the complex framings.
-/

open SingularInstanton

noncomputable section

namespace FloerAnalysis.Orientation

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T] {D : U → T}
  {U0 U1 U2 : Submodule ℝ U} {T0 T1 T2 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {P : U →ₗ[ℝ] U}
  {R : T →ₗ[ℝ] T}

/-- Framings of two summands, side by side. -/
theorem isFraming_append_of_split (hD : IsLinearMap ℝ fun u : U0 => D u)
    (hU1 : ∀ u, u ∈ U1 ↔ u ∈ U0 ∧ P u = u) (hU2 : ∀ u, u ∈ U2 ↔ u ∈ U0 ∧ P u = 0)
    (hT1 : ∀ f, f ∈ T1 ↔ f ∈ T0 ∧ R f = f) (hT2 : ∀ f, f ∈ T2 ↔ f ∈ T0 ∧ R f = 0)
    (hP : ∀ u ∈ U0, P u ∈ U1) (hR : ∀ f ∈ T0, R f ∈ T1) (hDP : ∀ u ∈ U0, D (P u) = R (D u))
    (hQ1 : ∀ q ∈ Q0, (fun u => q (P u)) ∈ Q0) (hQ2 : ∀ q ∈ Q0, (fun u => q (u - P u)) ∈ Q0)
    {b c : Border U T} (hb : b.IsFraming D U1 T1 Q0) (hc : c.IsFraming D U2 T2 Q0) :
    ((b.transport id P).append (c.transport id fun u => u - P u)).IsFraming D U0 T0 Q0 := by
  obtain ⟨m, n, ψ, Q, A⟩ := b
  obtain ⟨m', n', ψ', Q', A'⟩ := c
  have hP2 (u) (hu : u ∈ U0) : u - P u ∈ U2 :=
    (hU2 _).2 ⟨sub_mem hu ((hU1 _).1 (hP u hu)).1, by
      rw [map_sub, ((hU1 _).1 (hP u hu)).2, sub_self]⟩
  have hR2 (f) (hf : f ∈ T0) : f - R f ∈ T2 :=
    (hT2 _).2 ⟨sub_mem hf ((hT1 _).1 (hR f hf)).1, by
      rw [map_sub, ((hT1 _).1 (hR f hf)).2, sub_self]⟩
  have hDsub (u) (hu : u ∈ U0) : D (u - P u) = D u - R (D u) :=
    (hD.map_sub ⟨u, hu⟩ ⟨P u, ((hU1 _).1 (hP u hu)).1⟩).trans (congrArg (D u - ·) (hDP u hu))
  have hψ (p : Fin m → ℝ) : R (∑ j, p j • ψ j) = ∑ j, p j • ψ j := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, ((hT1 (ψ j)).1 (hb.1 j)).2]
  have hψ' (p : Fin m' → ℝ) : R (∑ j, p j • ψ' j) = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_smul, ((hT2 (ψ' j)).1 (hc.1 j)).2, smul_zero]
  -- the extended map is the sum of the extended maps
  let g : U × (Fin (m + m') → ℝ) → T × (Fin (n + n') → ℝ) := Border.extend D (Fin.append ψ ψ')
    (fun u => Fin.append (Q (P u)) (Q' (u - P u))) (Matrix.of fun i j => Fin.addCases
      (fun i₁ => Fin.addCases (A i₁) 0 j) (fun i₂ => Fin.addCases 0 (A' i₂) j) i)
  have hg (u) (p : Fin m → ℝ) (p' : Fin m' → ℝ) : g (u, Fin.append p p') =
      (D u + (∑ j, p j • ψ j + ∑ j, p' j • ψ' j),
        Fin.append (Q (P u) + A.mulVec p) (Q' (u - P u) + A'.mulVec p')) := by
    refine Prod.ext (congrArg (D u + ·) ?_) (funext fun i => ?_)
    · simp [Fin.sum_univ_add]
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
        simp [g, Border.extend, Matrix.mulVec, dotProduct, Fin.sum_univ_add]
  have key {u} (hu : u ∈ U0) (p p' f y y') :
      g (u, Fin.append p p') = (f, Fin.append y y') ↔ Border.extend D ψ Q A (P u, p) = (R f, y) ∧
        Border.extend D ψ' Q' A' (u - P u, p') = (f - R f, y') := by
    have h1 (y₁ y₂ : Fin n → ℝ) (z₁ z₂ : Fin n' → ℝ) :
        Fin.append y₁ z₁ = Fin.append y₂ z₂ ↔ y₁ = y₂ ∧ z₁ = z₂ := by
      refine ⟨fun h => ⟨funext fun i => ?_, funext fun i => ?_⟩, fun h => by rw [h.1, h.2]⟩
      · simpa using congrFun h (Fin.castAdd n' i)
      · simpa using congrFun h (Fin.natAdd n i)
    rw [hg]
    simp only [Border.extend, Prod.mk.injEq, hDP u hu, hDsub u hu, h1]
    have h2 : D u + (∑ j, p j • ψ j + ∑ j, p' j • ψ' j) = f ↔
        R (D u) + ∑ j, p j • ψ j = R f ∧ D u - R (D u) + ∑ j, p' j • ψ' j = f - R f := by
      refine ⟨?_, fun h => ?_⟩
      · rintro rfl
        simp only [map_add, hψ, hψ']
        constructor <;> abel
      · linear_combination (norm := module) h.1 + h.2
    tauto
  refine ⟨fun j => ?_, fun i => ?_, fun u hu v hv => funext fun i => ?_,
    fun a u hu => funext fun i => ?_, fun f hf y => ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa [Border.append, Border.transport, Border.ψ] using ((hT1 _).1 (hb.1 j)).1
    · simpa [Border.append, Border.transport, Border.ψ] using ((hT2 _).1 (hc.1 j)).1
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa [Border.append, Border.transport, Border.Q] using hQ1 _ (hb.2.1 i)
    · simpa [Border.append, Border.transport, Border.Q] using hQ2 _ (hc.2.1 i)
  · change Fin.append (Q (P (u + v))) (Q' (u + v - P (u + v))) i =
      Fin.append (Q (P u)) (Q' (u - P u)) i + Fin.append (Q (P v)) (Q' (v - P v)) i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa [Border.Q] using congrFun (hb.2.2.1 _ (hP u hu) _ (hP v hv)) i
    · rw [map_add, add_sub_add_comm]
      simpa [Border.Q] using congrFun (hc.2.2.1 _ (hP2 u hu) _ (hP2 v hv)) i
  · change Fin.append (Q (P (a • u))) (Q' (a • u - P (a • u))) i =
      a * Fin.append (Q (P u)) (Q' (u - P u)) i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa [Border.Q] using congrFun (hb.2.2.2.1 a _ (hP u hu)) i
    · rw [map_smul, ← smul_sub]
      simpa [Border.Q] using congrFun (hc.2.2.2.1 a _ (hP2 u hu)) i
  · obtain ⟨y, y', rfl⟩ : ∃ y₁ y₂, y = Fin.append (m := n) (n := n') y₁ y₂ :=
      ⟨_, _, (Fin.append_castAdd_natAdd (f := y)).symm⟩
    obtain ⟨⟨u, p⟩, ⟨hu, he⟩, h1⟩ := hb.2.2.2.2 _ (hR f hf) y
    obtain ⟨⟨u', p'⟩, ⟨hu', he'⟩, h1'⟩ := hc.2.2.2.2 _ (hR2 f hf) y'
    have h2 : P (u + u') = u := by
      rw [map_add, ((hU1 _).1 hu).2, ((hU2 _).1 hu').2, add_zero]
    have h3 := add_mem ((hU1 _).1 hu).1 ((hU2 _).1 hu').1
    refine ⟨(u + u', Fin.append p p'), ⟨h3, (key h3 p p' f y y').2 ?_⟩, ?_⟩
    · rw [h2, add_sub_cancel_left]
      exact ⟨he, he'⟩
    · rintro ⟨v, q⟩ ⟨hv, hq⟩
      obtain ⟨q, q', rfl⟩ : ∃ q₁ q₂, q = Fin.append (m := m) (n := m') q₁ q₂ :=
        ⟨_, _, (Fin.append_castAdd_natAdd (f := q)).symm⟩
      obtain ⟨h4, h4'⟩ := (key hv q q' f y y').1 hq
      obtain ⟨h5, rfl⟩ := Prod.mk.inj (h1 (P v, q) ⟨hP v hv, h4⟩)
      obtain ⟨h5', rfl⟩ := Prod.mk.inj (h1' (v - P v, q') ⟨hP2 v hv, h4'⟩)
      rw [← h5, ← h5', add_sub_cancel]

/-- The permutation of `k` pairs that exchanges the two members of each pair. -/
def swapPairs (k : ℕ) : Equiv.Perm (Fin (k * 2)) :=
  finProdFinEquiv.permCongr (Equiv.prodCongrRight fun _ => Equiv.swap 0 1)

theorem divNat_swapPairs {k : ℕ} (j : Fin (k * 2)) : (swapPairs k j).divNat = j.divNat :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (j.divNat, Equiv.swap 0 1 j.modNat))

theorem modNat_swapPairs {k : ℕ} (j : Fin (k * 2)) :
    (swapPairs k j).modNat = Equiv.swap 0 1 j.modNat :=
  congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (j.divNat, Equiv.swap 0 1 j.modNat))

theorem sign_swapPairs (k : ℕ) : Equiv.Perm.sign (swapPairs k) = (-1) ^ k := by
  simp [swapPairs, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_prodCongrRight]

/-- The permutation of `m` places followed by `k` pairs that exchanges the two members of each
pair. -/
def swapLast (m k : ℕ) : Equiv.Perm (Fin (m + k * 2)) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr 1 (swapPairs k))

theorem swapLast_castAdd {m k : ℕ} (j : Fin m) :
    swapLast m k (Fin.castAdd (k * 2) j) = Fin.castAdd (k * 2) j := by
  simp [swapLast, Equiv.permCongr_apply]

theorem swapLast_natAdd {m k : ℕ} (j : Fin (k * 2)) :
    swapLast m k (Fin.natAdd m j) = Fin.natAdd m (swapPairs k j) := by
  simp [swapLast, Equiv.permCongr_apply]

theorem sign_swapLast (m k : ℕ) : Equiv.Perm.sign (swapLast m k) = (-1) ^ k := by
  rw [swapLast, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_one, one_mul,
    sign_swapPairs]

/-- The functions of a complex framing are homogeneous. -/
theorem ofComplex_smul {J : T → T} {k l : ℕ} {ψ : Fin k → T} {Q : U → Fin l → ℂ}
    {M : Matrix (Fin l) (Fin k) ℂ} (h : (Border.ofComplex J k l ψ Q M).IsFraming D U0 T0 Q0)
    (a : ℝ) {u : U} (hu : u ∈ U0) (i : Fin l) : Q (a • u) i = a * Q u i := by
  have h1 (e : Fin 2) : (if (e : ℕ) = 0 then (Q (a • u) i).re else (Q (a • u) i).im) =
      a * if (e : ℕ) = 0 then (Q u i).re else (Q u i).im := by
    obtain ⟨j, rfl, rfl⟩ : ∃ j : Fin (l * 2), j.divNat = i ∧ j.modNat = e :=
      ⟨_, Prod.ext_iff.1 (finProdFinEquiv.symm_apply_apply (i, e))⟩
    exact congrFun (h.2.2.2.1 a u hu) j
  exact Complex.ext (by simpa using h1 0) (by simpa using h1 1)

/-- **Complex structures that are conjugate on a summand.** -/
theorem exists_isComplexFraming_conjugate (hD : IsLinearMap ℝ fun u : U0 => D u)
    (hU1 : ∀ u, u ∈ U1 ↔ u ∈ U0 ∧ P u = u) (hU2 : ∀ u, u ∈ U2 ↔ u ∈ U0 ∧ P u = 0)
    (hT1 : ∀ f, f ∈ T1 ↔ f ∈ T0 ∧ R f = f) (hT2 : ∀ f, f ∈ T2 ↔ f ∈ T0 ∧ R f = 0)
    (hP : ∀ u ∈ U0, P u ∈ U1) (hR : ∀ f ∈ T0, R f ∈ T1) (hDP : ∀ u ∈ U0, D (P u) = R (D u))
    (hQ1 : ∀ q ∈ Q0, (fun u => q (P u)) ∈ Q0) (hQ2 : ∀ q ∈ Q0, (fun u => q (u - P u)) ∈ Q0)
    {K I : U →ₗ[ℝ] U} {K' I' : T → T} (hKP : ∀ u ∈ U0, P (K u) = K (P u))
    (hI1 : ∀ u ∈ U1, I u = K u) (hI2 : ∀ u ∈ U2, I u = -K u)
    (hI1' : ∀ f ∈ T1, I' f = K' f) (hI2' : ∀ f ∈ T2, I' f = -K' f)
    (hK' : ∀ f ∈ T2, K' (K' f) = -f) {b c : Border U T} (hb : b.IsComplexFraming D K K' U1 T1 Q0)
    (hc : c.IsComplexFraming D K K' U2 T2 Q0) :
    ∃ f g : Border U T, f.IsComplexFraming D K K' U0 T0 Q0 ∧ g.IsComplexFraming D I I' U0 T0 Q0 ∧
      f.m = b.m + c.m ∧ f.n = b.n + c.n ∧
      relSign D (U0 : Set U) T0 Q0 g f = (-1) ^ ((c.m + c.n) / 2) := by
  obtain ⟨k, l, ψ, Q, M, rfl, hQ, hb, hψ⟩ := exists_eq_ofComplex hb
  obtain ⟨k', l', ψ', Q', M', rfl, hQ', hc, hψ'⟩ := exists_eq_ofComplex hc
  have hP2 (u) (hu : u ∈ U0) : u - P u ∈ U2 :=
    (hU2 _).2 ⟨sub_mem hu ((hU1 _).1 (hP u hu)).1, by
      rw [map_sub, ((hU1 _).1 (hP u hu)).2, sub_self]⟩
  have hF := isFraming_append_of_split hD hU1 hU2 hT1 hT2 hP hR hDP hQ1 hQ2 hb hc
  -- the two borders
  let F : Border U T := (Border.ofComplex K' k l ψ (fun u => Q (P u)) M).append
    (Border.ofComplex K' k' l' ψ' (fun u => Q' (u - P u)) M')
  let G : Border U T := (Border.ofComplex I' k l ψ (fun u => Q (P u)) M).append
    (Border.ofComplex I' k' l' (fun j => K' (ψ' j))
      (fun u i => Complex.I * (starRingEnd ℂ) (Q' (u - P u) i)) (M'.map (starRingEnd ℂ)))
  have hF' : F.IsFraming D U0 T0 Q0 := hF
  have h1 (j) : G.ψ j = F.ψ (swapLast (k * 2) k' j) := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp [-Fin.coe_modNat, F, G, Border.ofComplex, Border.append, Border.ψ, swapLast_castAdd,
        hI1' _ (hψ _).1]
    · have h4 : I' (K' (ψ' j.divNat)) = ψ' j.divNat := by
        rw [hI2' _ (hψ' _).2, hK' _ (hψ' _).1, neg_neg]
      simp only [F, G, Border.ofComplex, Border.append, Border.ψ, swapLast_natAdd, divNat_swapPairs,
        modNat_swapPairs, Fin.append_right, h4]
      generalize j.modNat = a
      fin_cases a <;> rfl
  have h2 (u i) : G.Q u i = F.Q u (swapLast (l * 2) l' i) := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp [F, G, Border.ofComplex, Border.append, Border.Q, swapLast_castAdd]
    · simp only [F, G, Border.ofComplex, Border.append, Border.Q, swapLast_natAdd, divNat_swapPairs,
        modNat_swapPairs, Fin.append_right]
      generalize i.modNat = a
      fin_cases a <;> simp
  have h3 (i j) : G.M i j = F.M (swapLast (l * 2) l' i) (swapLast (k * 2) k' j) := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp [F, G, Border.ofComplex, Border.append, Border.M, swapLast_castAdd]
    · simp [F, G, Border.ofComplex, Border.append, Border.M, swapLast_castAdd, swapLast_natAdd]
    · simp [F, G, Border.ofComplex, Border.append, Border.M, swapLast_castAdd, swapLast_natAdd]
    · simp only [F, G, Border.ofComplex, Border.append, Border.M, swapLast_natAdd, divNat_swapPairs,
        modNat_swapPairs, Matrix.of_apply, Fin.addCases_right]
      generalize i.modNat = a
      generalize j.modNat = b
      fin_cases a <;> fin_cases b <;> simp
  have hG : G.IsFraming D U0 T0 Q0 := isFraming_reindex (f := G) (g := F) _ _ h1 h2 h3 hF'
  refine ⟨F, G, ⟨_, _, _, _, _, Border.append_ofComplex .., fun u hu i => ?_, hF'⟩,
    ⟨_, _, _, _, _, Border.append_ofComplex .., fun u hu i => ?_, hG⟩, rfl, rfl, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa only [Fin.append_left, hKP u hu] using hQ _ (hP u hu) i
    · simpa only [Fin.append_right, hKP u hu, map_sub] using hQ' _ (hP2 u hu) i
  · have h4 : I u = K (P u) - K (u - P u) := by
      rw [← hI1 _ (hP u hu), sub_eq_add_neg, ← hI2 _ (hP2 u hu), ← map_add, add_sub_cancel]
    have h5 : P (I u) = K (P u) := by
      rw [h4, map_sub, hKP _ ((hU1 _).1 (hP u hu)).1, hKP _ ((hU2 _).1 (hP2 u hu)).1,
        ((hU1 _).1 (hP u hu)).2, ((hU2 _).1 (hP2 u hu)).2, map_zero, sub_zero]
    have h6 : I u - P (I u) = K ((-1 : ℝ) • (u - P u)) := by
      rw [h5, h4, neg_one_smul, map_neg]
      abel
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa only [Fin.append_left, h5] using hQ _ (hP u hu) i
    · have h7 := hQ' _ (U2.smul_mem (-1) (hP2 u hu)) i
      rw [ofComplex_smul hc (-1) (hP2 u hu), ← h6] at h7
      simp only [Fin.append_right, h7]
      simp
  · have h4 : (Equiv.Perm.sign (swapLast (l * 2) l') : ℤ) * Equiv.Perm.sign (swapLast (k * 2) k') =
        (-1) ^ ((k' * 2 + l' * 2) / 2) := by
      rw [sign_swapLast, sign_swapLast, show (k' * 2 + l' * 2) / 2 = l' + k' by omega, pow_add]
      simp
    exact (relSign_reindex (f := G) (g := F) hD rfl rfl (swapLast (k * 2) k') (swapLast (l * 2) l')
      h1 h2 h3 hF').trans h4

end FloerAnalysis.Orientation
