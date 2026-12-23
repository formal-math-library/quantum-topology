/-
Complex framings by given vectors and functions.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.NearMaps
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexFramings

/-!
# Complex framings by given vectors and functions

## Main results

* `FloerAnalysis.Orientation.exists_isComplexFraming_of_separating`: if a map that commutes with
  complex structures is framed by some vectors and functions, it has a complex framing by vectors
  and functions of the same kind.
* `FloerAnalysis.Orientation.carryBorder_ofComplex`: complex borders are carried to complex borders.
-/

open SingularInstanton
open FarTopology.InstantonClosed.Cylinder (divNat_finProdFinEquiv)
open FurtherProofs.InstantonKnot (exists_isComplexFraming_of_isFraming)

noncomputable section

namespace FloerAnalysis.Orientation

/-- **Complex framings by given vectors and functions.**  Let vectors in `T1` and functions in `Q1`
frame a map that commutes with complex structures, where `Q1` separates the unknowns with images in
`T1`.  Then the map has a complex framing by vectors in `T1` and functions in `Q1`. -/
theorem exists_isComplexFraming_of_separating {U T : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup T] [Module ℝ T] {U0 : Submodule ℝ U} {T0 T1 : Submodule ℝ T} {Q0 Q1 : Set (U → ℝ)}
    {D : U → T} {J : U → U} {JT : T → T} {b : Border U T} (hb : b.IsFraming D U0 T0 Q0)
    (hbT : ∀ j, b.ψ j ∈ T1) (hbQ : ∀ i, (fun u => b.Q u i) ∈ Q1) (hT : T1 ≤ T0) (hQ : Q1 ⊆ Q0)
    (hD : IsLinearMap ℝ fun u : U0 => D u) (hJ : IsLinearMap ℝ fun u : U0 => J u)
    (hJU : ∀ u ∈ U0, J u ∈ U0) (hJJ : ∀ u ∈ U0, J (J u) = -u)
    (hJT : IsLinearMap ℝ fun f : T1 => JT f) (hJT1 : ∀ f ∈ T1, JT f ∈ T1)
    (hJJT : ∀ f ∈ T1, JT (JT f) = -f) (hDJ : ∀ u ∈ U0, D (J u) = JT (D u))
    (hQl : ∀ q ∈ Q1, IsLinearMap ℝ fun u : U0 => q u)
    (hsep : ∀ u ∈ U0, D u ∈ T1 → (∀ q ∈ Q1, q u = 0) → u = 0)
    (hQJ : ∀ q ∈ Q1, (fun u => -q (J u)) ∈ Q1) :
    ∃ c : Border U T, c.IsComplexFraming D J JT U0 T0 Q0 ∧ (∀ j, c.ψ j ∈ T1) ∧
      ∀ i, (fun u => c.Q u i) ∈ Q1 := by
  -- the unknowns with images in `T1`
  let U' : Submodule ℝ U := (T1.comap (hD.mk' _)).map U0.subtype
  have hU' (u) : u ∈ U' ↔ u ∈ U0 ∧ D u ∈ T1 :=
    ⟨by rintro ⟨v, hv, rfl⟩; exact ⟨v.2, hv⟩, fun hu => ⟨⟨u, hu.1⟩, hu.2, rfl⟩⟩
  have hle : U' ≤ U0 := fun u hu => ((hU' u).1 hu).1
  have hb' : b.IsFraming D U' T1 Q1 := by
    refine ⟨hbT, hbQ, fun u hu v hv => hb.2.2.1 u (hle hu) v (hle hv),
      fun c u hu => hb.2.2.2.1 c u (hle hu), fun f hf y => ?_⟩
    refine (existsUnique_congr fun x => and_congr_left fun hx => ?_).1 (hb.2.2.2.2 f (hT hf) y)
    have h1 : D x.1 = f - ∑ j, x.2 j • b.ψ j := eq_sub_of_add_eq (congrArg Prod.fst hx)
    rw [SetLike.mem_coe, SetLike.mem_coe, hU',
      and_iff_left (h1 ▸ T1.sub_mem hf (T1.sum_mem fun j _ => T1.smul_mem _ (hbT j)))]
  obtain ⟨-, ⟨k, l, ψ, Q, M, rfl, hQI, hc⟩, -⟩ := exists_isComplexFraming_of_isFraming hb' hbT
    ((hD.mk' _ ∘ₗ Submodule.inclusion hle).isLinear)
    ((hJ.mk' _ ∘ₗ Submodule.inclusion hle).isLinear)
    (fun u hu => (hU' _).2 ⟨hJU u (hle hu), hDJ u (hle hu) ▸ hJT1 _ ((hU' u).1 hu).2⟩)
    (fun u hu => hJJ u (hle hu)) hJT hJT1 hJJT hJT1 (fun u hu => hDJ u (hle hu))
    (fun q hq => ((hQl q hq).mk' _ ∘ₗ Submodule.inclusion hle).isLinear)
    (fun u hu => hsep u (hle hu) ((hU' u).1 hu).2) hQJ
  -- the same framing for all unknowns, with functions that are complex linear on all of them
  have hre (i : Fin l) : (fun u => (Q u i).re) ∈ Q1 := by
    simpa [Border.ofComplex, Border.Q, divNat_finProdFinEquiv] using hc.2.1 (finProdFinEquiv (i, 0))
  let Q' (u : U) (i : Fin l) : ℂ := ⟨(Q u i).re, -(Q (J u) i).re⟩
  let c := Border.ofComplex JT k l ψ Q' M
  have hcQ (i) : (fun u => c.Q u i) ∈ Q1 := by
    by_cases hi : (i.modNat : ℕ) = 0
    · convert hre i.divNat using 1
      exact funext fun u => if_pos hi
    · convert hQJ _ (hre i.divNat) using 1
      exact funext fun u => if_neg hi
  refine ⟨c, ⟨k, l, ψ, Q', M, rfl, fun u hu i => ?_, fun j => hT (hc.1 j), fun i => hQ (hcQ i),
    fun u hu v hv => funext fun i => (hQl _ (hcQ i)).map_add ⟨u, hu⟩ ⟨v, hv⟩, fun a u hu =>
      funext fun i => (hQl _ (hcQ i)).map_smul a ⟨u, hu⟩, fun f hf y => ?_⟩, hc.1, hcQ⟩
  · have h1 : (Q (-u) i).re = -(Q u i).re := (hQl _ (hre i)).map_neg ⟨u, hu⟩
    exact Complex.ext (by simp [Q']) (by simp [Q', hJJ u hu, h1])
  obtain ⟨⟨w, p⟩, ⟨hw, hwp⟩, -⟩ := hb.2.2.2.2 f hf 0
  have h1 : D w = f - ∑ j, p j • b.ψ j := eq_sub_of_add_eq (congrArg Prod.fst hwp)
  have h2 : f - D w ∈ T1 := by
    rw [h1, sub_sub_cancel]
    exact T1.sum_mem fun j _ => T1.smul_mem _ (hbT j)
  refine ((Equiv.subRight ((w, 0) : U × (Fin c.m → ℝ))).existsUnique_congr fun {x} => ?_).2
    (hc.2.2.2.2 (f - D w) h2 (y - c.Q w))
  have h3 (hx : x.1 ∈ U0) : Border.extend D c.ψ c.Q c.M (x - (w, 0)) =
      Border.extend D c.ψ c.Q c.M x - (D w, c.Q w) := by
    have h4 : D (x.1 - w) = D x.1 - D w := hD.map_sub ⟨_, hx⟩ ⟨w, hw⟩
    have h5 : c.Q (x.1 - w) = c.Q x.1 - c.Q w :=
      funext fun i => (hQl _ (hcQ i)).map_sub ⟨_, hx⟩ ⟨w, hw⟩
    simp only [Border.extend, Prod.fst_sub, Prod.snd_sub, sub_zero, h4, h5, Prod.mk_sub_mk]
    exact Prod.ext (sub_add_eq_add_sub _ _ _) (sub_add_eq_add_sub _ _ _)
  have h4 (hx : x.1 - w ∈ U') : Border.extend D (Border.ofComplex JT k l ψ Q M).ψ
      (Border.ofComplex JT k l ψ Q M).Q (Border.ofComplex JT k l ψ Q M).M (x - (w, 0)) =
        Border.extend D c.ψ c.Q c.M (x - (w, 0)) := by
    have h5 : Q (x.1 - w) = Q' (x.1 - w) :=
      funext fun i => Complex.ext rfl (by simp [Q', hQI _ hx i])
    exact congrArg (fun (q : Fin l → ℂ) => (_, (fun i : Fin (l * 2) =>
      if (i.modNat : ℕ) = 0 then (q i.divNat).re else (q i.divNat).im) + _)) h5
  refine ⟨fun ⟨h, h'⟩ => ?_, fun ⟨h, h'⟩ => ?_⟩
  · have h5 := h3 h
    rw [h'] at h5
    have h6 : D (x.1 - w) = f - D w - ∑ j, (x - (w, 0)).2 j • c.ψ j :=
      eq_sub_of_add_eq (congrArg Prod.fst h5)
    have h7 : x.1 - w ∈ U' := (hU' _).2 ⟨U0.sub_mem h hw,
      h6 ▸ T1.sub_mem h2 (T1.sum_mem fun j _ => T1.smul_mem _ (hc.1 j))⟩
    exact ⟨h7, (h4 h7).trans h5⟩
  · have h5 : x.1 ∈ U0 := (U0.sub_mem_iff_left hw).1 (hle h)
    exact ⟨h5, sub_left_injective ((h3 h5).symm.trans ((h4 h).symm.trans h'))⟩

/-- **Complex borders are carried to complex borders.** -/
theorem carryBorder_ofComplex {U T U' T' : Type*} {JT : T → T} {JT' : T' → T'} {k l : ℕ}
    {ψ : Fin k → T} {Q : U → Fin l → ℂ} {M : Matrix (Fin l) (Fin k) ℂ} {Ψ : T → T'}
    {Θ : (U → ℝ) → U' → ℝ} (hΨ : ∀ j, Ψ (JT (ψ j)) = JT' (Ψ (ψ j))) :
    carryBorder Ψ Θ (Border.ofComplex JT k l ψ Q M) = Border.ofComplex JT' k l (fun j => Ψ (ψ j))
      (fun w i => ⟨Θ (fun u => (Q u i).re) w, Θ (fun u => (Q u i).im) w⟩) M := by
  have h1 : (fun j : Fin (k * 2) => Ψ (if (j.modNat : ℕ) = 0 then ψ j.divNat else
      JT (ψ j.divNat))) = fun j => if (j.modNat : ℕ) = 0 then Ψ (ψ j.divNat) else
        JT' (Ψ (ψ j.divNat)) := funext fun j => by
    rw [apply_ite Ψ, hΨ]
  have h2 : (fun (w : U') (i : Fin (l * 2)) => Θ (fun u => if (i.modNat : ℕ) = 0 then
      (Q u i.divNat).re else (Q u i.divNat).im) w) = fun w i => if (i.modNat : ℕ) = 0 then
        Θ (fun u => (Q u i.divNat).re) w else Θ (fun u => (Q u i.divNat).im) w :=
    funext fun w => funext fun i => by split_ifs <;> rfl
  exact congrArg₂ (fun a b => (⟨k * 2, l * 2, a, b, _⟩ : Border U' T')) h1 h2

end FloerAnalysis.Orientation

end
