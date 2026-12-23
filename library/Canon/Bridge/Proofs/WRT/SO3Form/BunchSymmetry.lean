/-
Operators with the sectors of a bunch are symmetric on the paths of forks.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.CombReflect
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SliceMonodromy

/-!
# Symmetry of operators with the sectors of a bunch

What factors through the idempotent of a colour is turned over to what factors through the same
one, and an operator with the sectors of a bunch sees that colour only.  As the identity of the
bunch comes from such morphisms up to negligible ones, with real coefficients, the matrix entries
of the operator between two morphisms from no points are real and symmetric in them.

## Main results

* `Canon.TL.apply_one_mem_of_forall_projection`: the identity from the idempotents of the colours;
* `Canon.BHMVPlanar.exists_mem_apply_eq_of_hasBunchSectors`: the symmetry.
-/

noncomputable section

open CategoryTheory Finset
open Canon.PlanarMatching (petalSize)
open Canon.Skein.Encircling (loopEigen)

namespace Canon

namespace TL

variable {K : Type*} [Field K] {R : Subring K} {δ : K} {q : Kˣ} {r : ℕ}
  {V : Type*} [AddCommGroup V] [Module K V]

/-- An `R`-submodule holds the value at the identity of every row of a linear map on stable
tangles if it holds those at what factors integrally through the idempotent of each colour below
`n` and through that of `n`. -/
theorem apply_one_mem_of_forall_projection (hδR : δ ∈ R) (hδ : δ = -qInt q 2)
    (hq : ∀ d : ℕ, 0 < d → d < r → qInt q d ≠ 0)
    (hR : ∀ d : ℕ, d < r → qInt q d ∈ R ∧ (qInt q d)⁻¹ ∈ R) {n : ℕ} (hn : n < r)
    (M : Submodule R V) : ∀ (N : ℕ) (L : StableTangle δ →ₗ[K] V),
      (∀ c < n, ∀ g ∈ stableIntegralHoms R δ c N, ∀ h ∈ stableIntegralHoms R δ N c,
        L (g * (stableStrands δ).projection q c * h) ∈ M) →
      (∀ x y, L (x * (stableStrands δ).projection q n * y) ∈ M) → L 1 ∈ M
  | 0, L, h₁, h₂ => by
    rcases Nat.eq_zero_or_pos n with rfl | h0
    · simpa using h₂ 1 1
    · simpa using h₁ 0 h0 1 (one_mem_stableIntegralHoms 0) 1 (one_mem_stableIntegralHoms 0)
  | N + 1, L, h₁, h₂ => by
    refine apply_one_mem_of_forall_projection hδR hδ hq hR hn M N L (fun c hc g hg h hh => ?_) h₂
    set S := stableStrands δ
    set P := S.projection q with hP
    have hrec : P (c + 1) = P c + (qInt q c / qInt q (c + 1 : ℕ)) •
        (P c * S.sh (c - 1) S.cup * (S.sh (c - 1) S.cap * P c)) := S.projection_succ' _ c
    have hg' := pad_mem_stableIntegralHoms (k := 1) rfl rfl hg
    have hh' := pad_mem_stableIntegralHoms (k := 1) rfl rfl hh
    have htop : L (g * P (c + 1) * h) ∈ M := by
      rcases (show c + 1 < n ∨ c + 1 = n by omega) with hlt | heq
      · exact h₁ _ hlt _ hg' _ hh'
      · rw [heq]; exact h₂ g h
    rw [show g * P c * h = g * P (c + 1) * h - (qInt q c / qInt q (c + 1 : ℕ)) •
      (g * (P c * S.sh (c - 1) S.cup * (S.sh (c - 1) S.cap * P c)) * h) by
        rw [hrec, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, add_sub_cancel_right],
      map_sub, map_smul]
    refine sub_mem htop ?_
    rcases c with - | d
    · simp [qInt, qNat]
    have hcoef : qInt q (d + 1 : ℕ) / qInt q (d + 1 + 1 : ℕ) ∈ R := by
      rw [div_eq_mul_inv]
      exact mul_mem (hR _ (by omega)).1 (hR _ (by omega)).2
    refine Submodule.smul_mem M (⟨_, hcoef⟩ : R) ?_
    simp only [Nat.add_sub_cancel]
    have hsub : P (d + 1) * P d = P (d + 1) := by
      simpa using S.sh_projection_mul_sh hδ hq (show d + 1 < r by omega) (i := 0) (j := 0) (m := d)
        le_rfl (by omega)
    have hmid : P (d + 1) * S.sh d S.cup = P (d + 1) * S.sh d S.cup * P d := by
      conv_lhs => rw [← hsub]
      rw [mul_assoc, S.projection_comm q S.cup le_rfl, ← mul_assoc]
    rw [show g * (P (d + 1) * S.sh d S.cup * (S.sh d S.cap * P (d + 1))) * h =
        g * (P (d + 1) * S.sh d S.cup) * P d * (S.sh d S.cap * P (d + 1) * h) by
      conv_lhs => rw [hmid]
      simp only [mul_assoc]]
    have hcup : S.sh d S.cup ∈ stableIntegralHoms R δ d (d + 2) := sh_mem_stableIntegralHoms d
      (stableOf_mem_stableIntegralHoms (diagram_mem_integralHoms (PlanarMatching.nestedCup 1)))
    have hcap : S.sh d S.cap ∈ stableIntegralHoms R δ (d + 2) d := sh_mem_stableIntegralHoms d
      (stableOf_mem_stableIntegralHoms (diagram_mem_integralHoms (PlanarMatching.nestedCap 1)))
    have hPc := pad_mem_stableIntegralHoms (k := 1) rfl rfl
      (projection_mem_stableIntegralHoms hδR hR (show d + 1 < r by omega))
    exact h₁ d (by omega) _ (mul_mem_stableIntegralHoms hδR hg'
      (mul_mem_stableIntegralHoms hδR hPc hcup)) _
      (mul_mem_stableIntegralHoms hδR (mul_mem_stableIntegralHoms hδR hcap hPc) hh')

/-- A morphism of no points is a scalar, the same after reflection. -/
theorem closureTrace_reflect_zero
    {Φ : ∀ n m : ℕ, (TLCat.of δ n ⟶ TLCat.of δ m) →ₗ[K] (TLCat.of δ m ⟶ TLCat.of δ n)}
    (hΦ : ∀ n m (D : PlanarMatching n m), Φ n m (diagram δ D) = diagram δ D.reflect)
    (f : TLCat.of δ 0 ⟶ TLCat.of δ 0) : closureTrace (Φ 0 0 f) = closureTrace f := by
  induction f using hom_induction with
  | h0 => simp
  | hadd f f' h h' => simp only [map_add, h, h']
  | hsingle D c =>
    rw [map_smul, hΦ, show D.reflect = D from PlanarMatching.ext (funext fun w =>
      w.elim Fin.elim0 Fin.elim0)]

end TL

namespace BHMVPlanar

variable {g : ℕ} {A : ℂˣ} {δ : ℂ} {r : ℕ} {R : Subring ℂ}
  {Φ : ∀ n m : ℕ, (TLCat.of δ n ⟶ TLCat.of δ m) →ₗ[ℂ] (TLCat.of δ m ⟶ TLCat.of δ n)}

/-- **Operators with the sectors of a bunch are symmetric.**  The bunch is that of the bundles of
a row from `s` on, up to `s'`, and `P` is integral, turned over to itself and absorbs their
idempotents.  If two functionals on the vectors of the row are, on what the idempotent of the row
fixes, a multiple from `R` of the pairings with two reflected morphisms, then each at the image
of the vector of the other morphism has one and the same value, which is in `R`. -/
theorem exists_mem_apply_eq_of_hasBunchSectors (hδ0 : δ ≠ 0) (hδR : δ ∈ R)
    (hδq : δ = -qInt (A ^ 2) 2) (hq : ∀ d : ℕ, 0 < d → d < r → qInt (A ^ 2) d ≠ 0)
    (hR : ∀ d : ℕ, d < r → qInt (A ^ 2) d ∈ R ∧ (qInt (A ^ 2) d)⁻¹ ∈ R)
    (hev : ∀ c, loopEigen A c ∈ R) {n₀ : ℕ} (hn₀ : n₀ < r)
    (hΦ : ∀ n m (D : PlanarMatching n m), Φ n m (TL.diagram δ D) = TL.diagram δ D.reflect)
    {a : Fin g → ℕ} {b : ℕ → ℕ}
    (hkill : ∀ (k : ℕ) (x y : TL.StableTangle δ),
      (Submodule.mkQ _ (petalVector A δ a (TL.stableClose hδ0 (petalSize a)
        (x * (TL.stableStrands δ).sh k ((TL.stableStrands δ).projection (A ^ 2) n₀) * y))) :
          bhmvStateSpace ℂ A [g]) = 0)
    (hb : ∀ j : Fin g, b (2 * (j : ℕ)) = a j ∧ b (2 * (j : ℕ) + 1) = a j)
    {s s' k n : ℕ} (hs' : s' ≤ 2 * g) (hk : ∑ t ∈ range s, b t = k)
    (hn : ∑ t ∈ range s', b t = k + n)
    {T : Module.End ℂ (bhmvStateSpace ℂ A [g])} (hT : HasBunchSectors δ T a k n)
    {P : TLCat.of δ n ⟶ TLCat.of δ n} (hP : P ∈ TL.integralHoms R δ n n)
    (hPΦ : TL.stableOf (Φ n n P) = TL.stableOf P)
    (hPb : ∀ t, s ≤ t → t < s' → (TL.stableStrands δ).sh (∑ u ∈ range t, b u)
      ((TL.stableStrands δ).projection (A ^ 2) (b t)) *
        (TL.stableStrands δ).sh k (TL.stableOf P) = (TL.stableStrands δ).sh k (TL.stableOf P))
    {f f' : TLCat.of δ 0 ⟶ TLCat.of δ (petalSize a)}
    (hf : f ∈ TL.integralHoms R δ 0 (petalSize a)) (hf' : f' ∈ TL.integralHoms R δ 0 (petalSize a))
    (hfix : ∀ t < 2 * g, (TL.stableStrands δ).sh (∑ u ∈ range t, b u)
      ((TL.stableStrands δ).projection (A ^ 2) (b t)) * TL.stableOf f = TL.stableOf f)
    (hfix' : ∀ t < 2 * g, (TL.stableStrands δ).sh (∑ u ∈ range t, b u)
      ((TL.stableStrands δ).projection (A ^ 2) (b t)) * TL.stableOf f' = TL.stableOf f')
    (hPf : (TL.stableStrands δ).sh k (TL.stableOf P) * TL.stableOf f = TL.stableOf f)
    (hPf' : (TL.stableStrands δ).sh k (TL.stableOf P) * TL.stableOf f' = TL.stableOf f')
    {ψ ψ' : bhmvStateSpace ℂ A [g] →ₗ[ℂ] ℂ} {c : ℂ} (hc : c ∈ R)
    (hψ : ∀ u, u ≫ TL.petalIdem δ a = u →
      ψ (Submodule.mkQ _ (petalVector A δ a u)) = c * TL.closureTrace (u ≫ Φ _ _ f'))
    (hψ' : ∀ u, u ≫ TL.petalIdem δ a = u →
      ψ' (Submodule.mkQ _ (petalVector A δ a u)) = c * TL.closureTrace (u ≫ Φ _ _ f)) :
    ∃ t ∈ R, ψ (T (Submodule.mkQ _ (petalVector A δ a f))) = t ∧
      ψ' (T (Submodule.mkQ _ (petalVector A δ a f'))) = t := by
  set S := TL.stableStrands δ
  obtain ⟨τ, hτ, hτmul, hτone, hτsh, hτcup, hτcap⟩ := TL.exists_stableReflect hΦ
  set p := TL.stableOf P
  have hτp : τ p = p := (hτ _ _ _).trans hPΦ
  obtain ⟨l, hl⟩ : ∃ l, petalSize a = k + n + l := Nat.le.dest (by
    rw [← hn, ← TL.sum_range_two_mul_eq_petalSize a hb]
    exact sum_le_sum_of_subset (range_mono hs')) |>.imp fun _ => Eq.symm
  -- the vector of the bunch in a morphism
  let W : (TLCat.of δ 0 ⟶ TLCat.of δ (petalSize a)) → TL.StableTangle δ →ₗ[ℂ]
      bhmvStateSpace ℂ A [g] := fun u => (Submodule.mkQ _).comp ((petalVector A δ a).comp
    ((TL.stableClose hδ0 (petalSize a)).comp ((LinearMap.mulRight ℂ (TL.stableOf u)).comp
      ((S.sh k).toLinearMap.comp ((LinearMap.mulLeft ℂ p).comp (LinearMap.mulRight ℂ p))))))
  have hW : ∀ u x, W u x = Submodule.mkQ _ (petalVector A δ a
      (TL.stableClose hδ0 _ (S.sh k (p * (x * p)) * TL.stableOf u))) := fun u x => rfl
  have hW1 : ∀ u, S.sh k p * TL.stableOf u = TL.stableOf u →
      W u 1 = Submodule.mkQ _ (petalVector A δ a u) := fun u hu => by
    rw [hW, one_mul, map_mul (S.sh k), mul_assoc, hu, hu, TL.stableClose_stableOf]
  -- morphisms of the bunch
  let pad : (TLCat.of δ n ⟶ TLCat.of δ n) → (TLCat.of δ (petalSize a) ⟶ TLCat.of δ (petalSize a)) :=
    fun F => eqToHom (TL.of_congr hl) ≫ TL.tensorHom δ (TL.tensorHom δ (𝟙 (TLCat.of δ k)) F)
      (𝟙 (TLCat.of δ l)) ≫ eqToHom (TL.of_congr hl.symm)
  have hWF : ∀ u F, W u (TL.stableOf F) = Submodule.mkQ _ (petalVector A δ a
      (u ≫ pad (P ≫ F ≫ P))) := fun u F => by
    rw [hW, show p = TL.stableOf P from rfl, TL.stableOf_mul, TL.stableOf_mul, Category.assoc,
      TL.stableClose_sh_stableOf_mul hδ0 hl, TL.stableClose_stableOf]
  have hpad : ∀ F, pad F = TL.castHom hl.symm hl.symm
      (TL.padRight l rfl rfl (TL.tensorHom δ (𝟙 (TLCat.of δ k)) F)) := fun F => by
    rw [TL.padRight_apply, TL.castHom_rfl]
    rfl
  have hΦpad : ∀ F, TL.stableOf (Φ _ _ (pad F)) = S.sh k (τ (TL.stableOf F)) := fun F => by
    rw [← hτ, hpad, TL.stableOf_castHom, TL.stableOf_padRight, ← TL.sh_stableOf,
      StrandShift.antiMap_sh S hτsh]
  have hcomm : ∀ t < 2 * g, ∀ x ∈ TL.stableHoms δ n n, ∀ u : TL.StableTangle δ,
      S.sh (∑ v ∈ range t, b v) (S.projection (A ^ 2) (b t)) * u = u →
      S.sh (∑ v ∈ range t, b v) (S.projection (A ^ 2) (b t)) * (S.sh k (p * (x * p)) * u) =
        S.sh k (p * (x * p)) * u := fun t ht x hx u hu => by
    rcases (show t < s ∨ (s ≤ t ∧ t < s') ∨ s' ≤ t by omega) with h | ⟨h, h'⟩ | h
    · obtain ⟨d, hd⟩ := Nat.le.dest (show ∑ v ∈ range t, b v + b t ≤ k by
        rw [← hk, ← sum_range_succ]
        exact sum_le_sum_of_subset (range_mono h))
      have hk' : S.sh (∑ v ∈ range t, b v) (S.sh (b t + d) (p * (x * p))) =
          S.sh k (p * (x * p)) := S.sh_sh (by omega) _
      rw [← mul_assoc, ← hk', ← map_mul, S.projection_comm (A ^ 2) _ (by omega), map_mul,
        mul_assoc, hu]
    · rw [map_mul, ← mul_assoc, ← mul_assoc, hPb t h h']
    · obtain ⟨d, hd⟩ := Nat.le.dest (show k + n ≤ ∑ v ∈ range t, b v by
        rw [← hn]
        exact sum_le_sum_of_subset (range_mono h))
      have hmem : p * (x * p) ∈ TL.stableHoms δ n n :=
        TL.mul_mem_stableHoms (TL.stableOf_mem P) (TL.mul_mem_stableHoms hx (TL.stableOf_mem P))
      rw [← mul_assoc, ← ((TL.isHom_of_mem_stableHoms hmem).sh k).comm _ hd hd, mul_assoc, hu]
  have hu : ∀ u F, (∀ t < 2 * g, S.sh (∑ v ∈ range t, b v) (S.projection (A ^ 2) (b t)) *
      TL.stableOf u = TL.stableOf u) →
      (u ≫ pad (P ≫ F ≫ P)) ≫ TL.petalIdem δ a = u ≫ pad (P ≫ F ≫ P) := fun u F hfix => by
    have e : u ≫ pad (P ≫ F ≫ P) = TL.stableClose hδ0 _
        (S.sh k (p * (TL.stableOf F * p)) * TL.stableOf u) := by
      rw [show p = TL.stableOf P from rfl, TL.stableOf_mul, TL.stableOf_mul, Category.assoc,
        TL.stableClose_sh_stableOf_mul hδ0 hl, TL.stableClose_stableOf]
    rw [e, ← TL.stableClose_stableOf_mul, TL.stableOf_petalIdem_mul hδq a hb _ fun t ht =>
      hcomm t ht _ (TL.stableOf_mem F) _ (hfix t ht)]
  -- the two functions of a stable tangle of the bunch
  let L : TL.StableTangle δ →ₗ[ℂ] ℂ × ℂ :=
    ((ψ.comp T).comp (W f)).prod (((ψ'.comp T).comp (W f')).comp τ)
  let M : Submodule R (ℂ × ℂ) :=
    { carrier := {v | v.1 ∈ R ∧ v.1 = v.2}
      zero_mem' := ⟨zero_mem R, rfl⟩
      add_mem' := fun hv hw => ⟨add_mem hv.1 hw.1, congrArg₂ (· + ·) hv.2 hw.2⟩
      smul_mem' := fun x v hv => ⟨mul_mem x.2 hv.1, congrArg ((x : ℂ) * ·) hv.2⟩ }
  suffices h : L 1 ∈ M by
    obtain ⟨h1, h2⟩ := h
    simp only [L, LinearMap.prod_apply, Function.prod, LinearMap.comp_apply, hτone,
      hW1 f hPf, hW1 f' hPf'] at h1 h2
    exact ⟨_, h1, rfl, h2.symm⟩
  refine TL.apply_one_mem_of_forall_projection hδR hδq hq hR hn₀ M n L
    (fun d hd G₀ hG₀ H₀ hH₀ => ?_) fun x y => ?_
  · obtain ⟨H, hH, rfl⟩ := hH₀
    obtain ⟨G, hG, rfl⟩ := hG₀
    simp only [LinearMap.restrictScalars_apply]
    have hclasp : TL.IsInternalClasp (TL.jonesWenzl δ d) := by
      refine (TL.isJonesWenzl_jonesWenzl fun e _ he => ?_).isInternalClasp
      rw [show δ = -(((A ^ 2 : ℂˣ) : ℂ) + (((A ^ 2)⁻¹ : ℂˣ) : ℂ)) from hδq.trans
        ((neg_qInt_sq_two A).symm.trans (by simp [inv_pow])), chebyshevS_eval_neg_eq_qInt]
      exact (mul_ne_zero (pow_ne_zero _ (by norm_num)) (hq (e + 1) e.succ_pos (by omega))).isUnit
    set J := (TL.jonesWenzl δ d).asHom
    have hF : TL.stableOf G * S.projection (A ^ 2) d * TL.stableOf H = TL.stableOf (H ≫ J ≫ G) := by
      rw [TL.projection_stableStrands (A ^ 2) hδq, TL.stableOf_mul, TL.stableOf_mul]
    have hJΦ : TL.stableOf (Φ d d J) = TL.stableOf J := by
      rw [← hτ, ← TL.projection_stableStrands (A ^ 2) hδq,
        StrandShift.antiMap_projection (A ^ 2) S hτmul hτone hτsh hτcup hτcap]
    have hJ : TL.stableOf J ∈ TL.stableIntegralHoms R δ d d :=
      TL.projection_stableStrands (A ^ 2) hδq d ▸
        TL.projection_mem_stableIntegralHoms hδR hR (show d < r by omega)
    have hτF : τ (TL.stableOf (H ≫ J ≫ G)) = TL.stableOf (Φ _ _ G ≫ J ≫ Φ _ _ H) := by
      rw [hτ, TL.reflect_comp_of_diagram hΦ, TL.reflect_comp_of_diagram hΦ, Category.assoc,
        ← TL.stableOf_mul, ← TL.stableOf_mul, hJΦ, TL.stableOf_mul, TL.stableOf_mul]
    have heig : ∀ u (H₁ : TLCat.of δ n ⟶ TLCat.of δ d) (G₁ : TLCat.of δ d ⟶ TLCat.of δ n),
        T (W u (TL.stableOf (H₁ ≫ J ≫ G₁))) =
          loopEigen A d • W u (TL.stableOf (H₁ ≫ J ≫ G₁)) := fun u H₁ G₁ => by
      simp only [hWF, pad, show P ≫ (H₁ ≫ J ≫ G₁) ≫ P = (P ≫ H₁) ≫ J ≫ (G₁ ≫ P) by
        simp only [Category.assoc]]
      exact hT d l hl _ hclasp u (P ≫ H₁) (G₁ ≫ P)
    refine (congrArg (fun z => L z ∈ M) hF).mpr ?_
    simp only [L, LinearMap.prod_apply, Function.prod, LinearMap.comp_apply, hτF, heig,
      map_smul, smul_eq_mul]
    rw [hWF, hWF, hψ _ (hu f _ hfix), hψ' _ (hu f' _ hfix')]
    refine ⟨mul_mem (hev d) (mul_mem hc ?_), congrArg (fun z => loopEigen A d * (c * z)) ?_⟩
    · have hΦint : ∀ {i j : ℕ} {u : TLCat.of δ i ⟶ TLCat.of δ j},
          u ∈ TL.integralHoms R δ i j → Φ i j u ∈ TL.integralHoms R δ j i := fun {i j u} hu => by
        induction hu using TL.integralHoms_induction with
        | diag D => rw [hΦ]; exact TL.diagram_mem_integralHoms _
        | zero => rw [map_zero]; exact zero_mem _
        | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
        | smul c hc x _ hx => rw [map_smul]; exact TL.smul_mem_integralHoms hc hx
      have hmem : TL.stableOf (f ≫ pad (P ≫ (H ≫ J ≫ G) ≫ P) ≫ Φ _ _ f') ∈
          TL.stableIntegralHoms R δ 0 0 := by
        rw [← TL.stableOf_mul, ← TL.stableOf_mul, hpad, TL.stableOf_castHom,
          TL.stableOf_padRight, ← TL.sh_stableOf, ← TL.stableOf_mul, ← TL.stableOf_mul,
          ← TL.stableOf_mul, ← TL.stableOf_mul]
        have hp := TL.stableOf_mem_stableIntegralHoms hP
        refine TL.mul_mem_stableIntegralHoms hδR (TL.mul_mem_stableIntegralHoms hδR
          (TL.stableOf_mem_stableIntegralHoms (hΦint hf')) ?_)
          (TL.stableOf_mem_stableIntegralHoms hf)
        exact TL.pad_mem_stableIntegralHoms (k := l) hl.symm hl.symm (TL.sh_mem_stableIntegralHoms k
          (TL.mul_mem_stableIntegralHoms hδR (TL.mul_mem_stableIntegralHoms hδR hp
            (TL.mul_mem_stableIntegralHoms hδR (TL.mul_mem_stableIntegralHoms hδR
              (TL.stableOf_mem_stableIntegralHoms hG) hJ)
              (TL.stableOf_mem_stableIntegralHoms hH))) hp))
      rw [← TL.stableClose_stableOf hδ0 ((f ≫ pad (P ≫ (H ≫ J ≫ G) ≫ P)) ≫ Φ _ _ f'),
        Category.assoc]
      exact TL.closureTrace_mem_of_mem_integralHoms hδR
        (TL.stableClose_mem_integralHoms hδ0 hmem)
    · rw [← TL.closureTrace_reflect_zero hΦ, TL.reflect_comp_of_diagram hΦ]
      refine congrArg TL.closureTrace ?_
      rw [← TL.stableClose_stableOf hδ0 (Φ _ _ (Φ 0 _ f') ≫ _),
        ← TL.stableClose_stableOf hδ0 ((f' ≫ _) ≫ _)]
      refine congrArg (TL.stableClose hδ0 0) ?_
      have hinv : Φ _ _ (Φ 0 _ f') = f' := by
        clear hψ hfix' hPf' hf' L
        induction f' using TL.hom_induction with
        | h0 => simp
        | hadd x y hx hy => simp only [map_add, hx, hy]
        | hsingle D e => rw [map_smul, map_smul, hΦ, hΦ, PlanarMatching.reflect_reflect]
      rw [hinv, TL.reflect_comp_of_diagram hΦ]
      simp only [← TL.stableOf_mul]
      rw [hΦpad, hpad (P ≫ (_ ≫ J ≫ _) ≫ P), TL.stableOf_castHom,
        TL.stableOf_padRight, ← TL.sh_stableOf]
      simp only [← TL.stableOf_mul, hτmul, hτ, hPΦ, hJΦ, mul_assoc]
      rfl
  · have h0 : ∀ u x' y', W u (x' * S.projection (A ^ 2) n₀ * y') = 0 := fun u x' y' => by
      rw [hW, show S.sh k (p * (x' * S.projection (A ^ 2) n₀ * y' * p)) * TL.stableOf u =
        S.sh k (p * x') * S.sh k (S.projection (A ^ 2) n₀) *
          (S.sh k (y' * p) * TL.stableOf u) by simp only [map_mul, mul_assoc]]
      exact hkill _ _ _
    have hτP : τ (x * S.projection (A ^ 2) n₀ * y) = τ y * S.projection (A ^ 2) n₀ * τ x := by
      rw [hτmul, hτmul, StrandShift.antiMap_projection (A ^ 2) S hτmul hτone hτsh hτcup hτcap,
        mul_assoc]
    have hzero : L (x * S.projection (A ^ 2) n₀ * y) = 0 := by
      simp only [L, LinearMap.prod_apply, Function.prod, LinearMap.comp_apply, hτP, h0, map_zero]
      rfl
    exact hzero ▸ zero_mem M

end BHMVPlanar

end Canon

end
