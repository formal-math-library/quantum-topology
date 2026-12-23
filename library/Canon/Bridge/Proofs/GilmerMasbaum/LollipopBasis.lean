/-
The basis of lollipop combs of the state space with coefficients in a subring.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopCount
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopForks
import Canon.Bridge.Proofs.GilmerMasbaum.PathBasis

/-!
# The lollipop basis over a subring

At a primitive `2 p`-th root of unity `A`, `p = 2 m + 1`, and over a subring `R` of `ℂ` that holds
`A`, its inverse and the inverses of the `A ^ d - A ^ (-d)`, `p ∤ d`, the vectors of the lollipop
combs with loops coloured below `m` are a basis over `R` of the span of the links, with diagonal
probes.  So the vectors with prescribed colours on some of the loops and of their sticks are a
basis over `R` of what the other probes do not see: this is how surfaces with banded points sit in
the space of a surface without, a point of colour `2 e` as a stick on a loop of colour `e`.

## Main results

* `Canon.BHMVPlanar.exists_lollipopBasis_span_eq`: the basis and its probes;
* `Canon.BHMVPlanar.mem_span_lollipop_of_probes`: a combination of links that the probes outside
  a set of combs do not see is a combination over `R` of that set.
-/

noncomputable section

open Set Function Polynomial CategoryTheory Module
open Canon.PlanarMatching (petalSize)
open Canon.Skein.Encircling (loopEigen rootPoly_dvd)
open scoped Manifold

namespace Canon.BHMVPlanar

variable {g m : ℕ} {A : ℂˣ} {R : Subring ℂ}

/-- The vector of a lollipop comb: its forks closed by the petals of its loops. -/
def lollipopVector (A : ℂˣ) {δ : ℂ} (hδ : δ ≠ 0) (x : LollipopPath (2 * m - 1) m g) :
    bhmvStateSpace ℂ A [g] :=
  Submodule.mkQ _ (petalVector A δ (fun j => (x.1.1 j : ℕ))
    (TL.stableClose hδ (petalSize fun j => (x.1.1 j : ℕ))
      ((TL.stableStrands δ).lollipopForkPath (A ^ 2) x.loops x.sticks x.colours g)))

variable {δ : ℂ} (hm : 1 ≤ m) (hord : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1)))
  (hA : (A : ℂ) ∈ R) (hA' : ((A⁻¹ : ℂˣ) : ℂ) ∈ R)
  (hR : ∀ d : ℕ, ¬ 2 * m + 1 ∣ d → ((A : ℂ) ^ d - ((A⁻¹ : ℂˣ) : ℂ) ^ d)⁻¹ ∈ R)
  (hδ : δ = -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2)) (hδ0 : δ ≠ 0)
include hm hord hA hA' hR hδ

/-- The vectors of lollipop combs are combinations of links over the subring and have probes
there, diagonal with units of the subring; a probe kills the petals coloured otherwise. -/
theorem exists_lollipopProbes :
    ∃ (φ : LollipopPath (2 * m - 1) m g → bhmvStateSpace ℂ A [g] →ₗ[ℂ] ℂ)
      (u : LollipopPath (2 * m - 1) m g → ℂ),
      (∀ x : LollipopPath (2 * m - 1) m g,
        lollipopVector A hδ0 x ∈ Submodule.span R (range (bhmvStateSpace.vector ℂ A))) ∧
      (∀ x, φ x ∈ Submodule.span R (bracketPairings A [g])) ∧
      (∀ x y, φ x (lollipopVector A hδ0 y) = if y = x then u x else 0) ∧
      (∀ x, u x ≠ 0 ∧ u x ∈ R ∧ (u x)⁻¹ ∈ R) ∧
      ∀ (x : LollipopPath (2 * m - 1) m g) (a : Fin g → ℕ), (∀ j, a j < m) →
        (∃ j, a j ≠ x.1.1 j) → ∀ f : TLCat.of δ 0 ⟶ TLCat.of δ (petalSize a),
          f ≫ TL.petalIdem δ a = f → φ x (Submodule.mkQ _ (petalVector A δ a f)) = 0 := by
  classical
  have hA2 : IsPrimitiveRoot ((A : ℂ) ^ 2) (2 * m + 1) := hord.pow (by omega) rfl
  have hA4 : IsPrimitiveRoot ((A : ℂ) ^ 4) (2 * m + 1) := by
    have := hA2.pow_of_coprime 2 (Nat.coprime_two_left.2 ⟨m, rfl⟩)
    rwa [← pow_mul] at this
  have hδq : δ = -qInt (A ^ 2) 2 := hδ.trans (neg_qInt_sq_two A)
  have hδR : δ ∈ R := hδ ▸ neg_mem (add_mem (pow_mem hA _) (pow_mem hA' _))
  have hQ : ∀ d : ℕ, d < 2 * m + 1 → qInt (A ^ 2) d ∈ R ∧ (qInt (A ^ 2) d)⁻¹ ∈ R :=
    fun d hd => qInt_mem_of_sub_inv_mem hA hA' hord hm hR hd
  have hq : ∀ d : ℕ, 0 < d → d < 2 * m - 1 + 2 → qInt (A ^ 2) (d : ℤ) ≠ 0 := fun d h1 h2 =>
    qInt_ne_zero_of_isPrimitiveRoot_sq (m := 2 * m + 1) (by push_cast; rwa [← pow_mul]) h1
      (by omega)
  have hu : ∀ j : ℕ, 1 ≤ j → j < 2 * m - 1 + 1 → (Chebyshev.S ℂ j).eval δ ≠ 0 := fun j _ hj => by
    rw [show δ = ((-A ^ 2 : ℂˣ) : ℂ) + (((-A ^ 2)⁻¹ : ℂˣ) : ℂ) by rw [hδ]; simp [inv_pow]; ring]
    exact chebyshevS_ne_zero_of_isPrimitiveRoot_sq (by push_cast; rwa [neg_sq, ← pow_mul])
      (by omega : j + 1 < 2 * m + 1)
  have hG : ∀ n ≤ 2 * (2 * m - 1), IsUnit (TL.gramMatrix δ n).det := fun n hn =>
    hδ ▸ isUnit_det_gramMatrix_of_pow_four (by omega) hA4 (by omega)
  have htr : ∀ a : ℕ, a < m → TL.closureTrace (TL.jonesWenzl δ a).asHom ≠ 0 ∧
      TL.closureTrace (TL.jonesWenzl δ a).asHom ∈ R ∧
        (TL.closureTrace (TL.jonesWenzl δ a).asHom)⁻¹ ∈ R := fun a ha => by
    refine ⟨TL.closureTrace_jonesWenzl_ne_zero hu (by omega), ?_⟩
    rw [TL.closureTrace_jonesWenzl a fun k h1 h2 => (hu k h1 (by omega)).isUnit, hδ,
      show ((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2) = ((A ^ 2 : ℂˣ) : ℂ) + (((A ^ 2)⁻¹ : ℂˣ) : ℂ) by simp,
      chebyshevS_eval_neg_eq_qInt, mul_inv, ← inv_pow, show (-1 : ℂ)⁻¹ = -1 by norm_num]
    exact ⟨mul_mem (pow_mem (neg_mem (one_mem R)) _) (hQ (a + 1) (by omega)).1,
      mul_mem (pow_mem (neg_mem (one_mem R)) _) (hQ (a + 1) (by omega)).2⟩
  set Q : ℂ[X] := ∏ k ∈ Finset.Icc 1 (2 * m - 2), (X - C (loopEigen A k))
  have hQR : ∀ i, Q.coeff i ∈ R := fun i => by
    have hmap : (∏ k ∈ Finset.Icc 1 (2 * m - 2), (X - C (⟨loopEigen A k, by
        rw [loopEigen]; exact sub_mem (neg_mem (pow_mem hA _)) (pow_mem hA' _)⟩ : R))).map
          R.subtype = Q := by
      simp [Q, Polynomial.map_prod]
    rw [← hmap, coeff_map]
    exact SetLike.coe_mem _
  have hQd := eval_prod_loopEigen_mem hA hA' hR (N := 2 * m - 2) (by omega)
  have hQ0 : Q.eval δ ^ g ≠ 0 :=
    pow_ne_zero _ (hδ ▸ eval_prod_loopEigen_ne_zero hA2 (by omega))
  let a : LollipopPath (2 * m - 1) m g → Fin g → ℕ := fun x j => (x.1.1 j : ℕ)
  have hak : ∀ x j, a x j ≤ 2 * m - 1 := fun x j => by
    have := (x.1.1 j).isLt; simp only [a]; omega
  let cl : ∀ x : LollipopPath (2 * m - 1) m g, TLCat.of δ 0 ⟶ TLCat.of δ (petalSize (a x)) :=
    fun x => TL.stableClose hδ0 _
      ((TL.stableStrands δ).lollipopForkPath (A ^ 2) x.loops x.sticks x.colours g)
  have hcl : ∀ x, cl x ∈ TL.integralHoms R δ 0 (petalSize (a x)) := fun x => by
    have h := TL.lollipopForkPath_mem_stableIntegralHoms hδR hQ (k := 2 * m - 1) (by omega)
      x.colours_zero (fun t ht => x.truncatedCG_sticks (t := t) ht)
      fun t ht => x.truncatedCG_colours (t := t) ht
    rw [x.colours_self, TL.sum_range_add_self_eq_petalSize _ x.loops_eq] at h
    exact TL.stableClose_mem_integralHoms hδ0 h
  have hy : ∀ x : LollipopPath (2 * m - 1) m g,
      ∃ y ∈ TL.integralHoms R δ (petalSize (a x)) 0, TL.stableOf y =
        (TL.stableStrands δ).lollipopMergePath (A ^ 2) x.loops x.sticks x.colours g := by
    intro x
    have h := TL.lollipopMergePath_mem_stableIntegralHoms hδR hQ (k := 2 * m - 1) (by omega)
      x.colours_zero (fun t ht => x.truncatedCG_sticks (t := t) ht)
      fun t ht => x.truncatedCG_colours (t := t) ht
    rw [x.colours_self, TL.sum_range_add_self_eq_petalSize _ x.loops_eq] at h
    exact h
  choose y hyR hy using hy
  choose e heR he using fun x : LollipopPath (2 * m - 1) m g =>
    TL.stableOf_petalIdem_mem_stableIntegralHoms hδR hQ hδq (a x) fun j => by
      have := (x.1.1 j).isLt; simp only [a]; omega
  choose φ hφ hval using fun x : LollipopPath (2 * m - 1) m g =>
    exists_probe_of_mem_integralHoms (g := g) (N := 2 * m - 2) hQR
      hδ (fun n hn => hG n (by omega)) (a x)
      (TL.comp_mem_integralHoms hδR (heR x) (hyR x))
  have htrace : ∀ (x : LollipopPath (2 * m - 1) m g) (b : Fin g → ℕ), (∀ j, b j < m) →
      ∀ f : TLCat.of δ 0 ⟶ TLCat.of δ (petalSize b), f ≫ TL.petalIdem δ b = f →
      φ x (Submodule.mkQ _ (petalVector A δ b f)) = if h : b = a x then
        Q.eval δ ^ g * ((∏ j, (TL.closureTrace (TL.jonesWenzl δ (b j)).asHom)⁻¹) *
          TL.closureTrace (f ≫ eqToHom (TL.of_congr (congrArg petalSize h)) ≫ y x)) else 0 := by
    intro x b hb f hfix
    rw [hval x b (fun j => by
      have := (x.1.1 j).isLt; have := hb j; simp only [a]; omega) (fun j => rootPoly_dvd A (by
      have := (x.1.1 j).isLt; have := hb j; simp only [a]; omega)) f]
    have he' : ∀ f : TLCat.of δ 0 ⟶ TLCat.of δ (petalSize (a x)),
        f ≫ e x = f ≫ TL.petalIdem δ (a x) := fun f => by
      rw [← TL.stableClose_stableOf hδ0 (f ≫ e x),
        ← TL.stableClose_stableOf hδ0 (f ≫ TL.petalIdem _ _), ← TL.stableOf_mul, ← TL.stableOf_mul]
      exact congrArg (fun s => TL.stableClose hδ0 _ (s * TL.stableOf f)) (he x)
    rw [← Category.assoc, ← Category.assoc, he']
    conv_lhs => rw [← hfix]
    rw [show ((f ≫ TL.petalIdem δ b) ≫ TL.petalBand δ b (a x)) ≫
        TL.petalIdem δ (a x) = f ≫ (TL.petalIdem δ b ≫ TL.petalBand δ b (a x) ≫
          TL.petalIdem δ (a x)) by simp only [Category.assoc],
      TL.petalIdem_comp_petalBand_comp hu (fun j => by have := hb j; omega) (hak x) hG]
    split_ifs with h
    · simp only [Linear.comp_smul, Linear.smul_comp, map_smul, smul_eq_mul, ← Category.assoc, hfix]
    · simp
  have hfix : ∀ z : LollipopPath (2 * m - 1) m g, cl z ≫ TL.petalIdem δ (a z) = cl z := fun z => by
    rw [← TL.stableClose_stableOf_mul hδ0, TL.stableOf_petalIdem_mul_lollipopForkPath hδq hq _
      z.loops_eq z.colours_zero (fun t ht => z.truncatedCG_sticks ht)
      fun t ht => z.truncatedCG_colours ht]
  have hone : ∀ (x z : LollipopPath (2 * m - 1) m g) (h : a z = a x),
      ∃ c : ℂ, TL.closureTrace (cl z ≫ eqToHom (TL.of_congr (congrArg petalSize h)) ≫ y x) = c ∧
        (z ≠ x → c = 0) ∧ (z = x → c ≠ 0 ∧ c ∈ R ∧ c⁻¹ ∈ R) := by
    rintro ⟨⟨b, σ', p'⟩, hp'⟩ ⟨⟨b', σ, p⟩, hp⟩ h
    obtain rfl : b' = b := funext fun j => Fin.ext (congrFun h j)
    set x : LollipopPath (2 * m - 1) m g := ⟨(b', σ', p'), hp'⟩
    set z : LollipopPath (2 * m - 1) m g := ⟨(b', σ, p), hp⟩
    have hcomp : cl z ≫ eqToHom (TL.of_congr (congrArg petalSize h)) ≫ y x =
        TL.stableClose hδ0 0
          ((TL.stableStrands δ).lollipopMergePath (A ^ 2) x.loops x.sticks x.colours g *
            (TL.stableStrands δ).lollipopForkPath (A ^ 2) x.loops z.sticks z.colours g) := by
      rw [eqToHom_refl, Category.id_comp, ← hy x, TL.stableClose_stableOf_mul]
      rfl
    have h1 : TL.closureTrace (TL.stableClose hδ0 0 (1 : TL.StableTangle δ)) = 1 := by
      rw [← TL.stableOf_id 0, TL.stableClose_stableOf, TL.closureTrace_id, pow_zero]
    obtain ⟨c, hc, hc0, hc1⟩ := TL.exists_lollipopMergePath_mul_forkPath (a := x.loops) hQ hδq hq
      (le_of_eq (by omega)) z.colours_zero x.colours_zero
      (fun t ht => z.truncatedCG_sticks (t := t) ht) (fun t ht => x.truncatedCG_sticks (t := t) ht)
      (fun t ht => z.truncatedCG_colours (t := t) ht)
      fun t ht => x.truncatedCG_colours (t := t) ht
    refine ⟨c, ?_, fun hne => hc0 fun e => hne ?_, fun e => hc1 ?_⟩
    · rw [hcomp, hc, z.colours_self, StrandShift.projection_zero, map_smul, map_smul, h1,
        smul_eq_mul, mul_one]
    · exact LollipopPath.ext_of_eq (fun _ => rfl) (fun t ht => (e.1 t ht).symm)
        fun t ht => (e.2 t ht).symm
    · exact ⟨fun t _ => (congrArg (fun w => LollipopPath.sticks w t) e).symm,
        fun t _ => (congrArg (fun w => LollipopPath.colours w t) e).symm⟩
  choose c hc hcne hceq using hone
  refine ⟨φ, fun x => Q.eval δ ^ g *
      ((∏ j, (TL.closureTrace (TL.jonesWenzl δ (a x j)).asHom)⁻¹) * c x x rfl),
    fun x => mkQ_petalVector_mem_span _ (hcl x), hφ, fun x z => ?_, fun x => ?_,
    fun x b hb hne f hf => ?_⟩
  · rw [lollipopVector, htrace x (a z) (fun j => (z.1.1 j).isLt) (cl z) (hfix z)]
    split_ifs with h h' h'
    · subst h'
      rw [hc]
    · rw [hc x z h, hcne x z h h', mul_zero, mul_zero]
    · exact absurd (congrArg a h') h
    · rfl
  · obtain ⟨h0, hcR, hcR'⟩ := hceq x x rfl rfl
    have hlt := fun j => htr (a x j) (x.1.1 j).isLt
    refine ⟨mul_ne_zero hQ0 (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ =>
      inv_ne_zero (hlt j).1) h0), mul_mem (pow_mem (hδ ▸ hQd.1) _) (mul_mem
      (Subring.prod_mem _ fun j _ => (hlt j).2.2) hcR), ?_⟩
    rw [mul_inv, mul_inv, ← inv_pow, ← Finset.prod_inv_distrib]
    exact mul_mem (pow_mem (hδ ▸ hQd.2) _) (mul_mem
      (Subring.prod_mem _ fun j _ => by rw [inv_inv]; exact (hlt j).2.1) hcR')
  · rw [htrace x b hb f hf, dif_neg fun h => by
      obtain ⟨j, hj⟩ := hne
      exact hj (congrFun h j)]

/-- **The lollipop combs are a basis over the subring of the span of the links**, with diagonal
probes; a probe kills the petals coloured otherwise. -/
theorem exists_lollipopBasis_span_eq :
    ∃ (b : Basis (LollipopPath (2 * m - 1) m g) ℂ (bhmvStateSpace ℂ A [g]))
      (φ : LollipopPath (2 * m - 1) m g → bhmvStateSpace ℂ A [g] →ₗ[ℂ] ℂ)
      (u : LollipopPath (2 * m - 1) m g → ℂ),
      (∀ x : LollipopPath (2 * m - 1) m g, b x = lollipopVector A hδ0 x) ∧
      Submodule.span R (range b) = Submodule.span R (range (bhmvStateSpace.vector ℂ A)) ∧
      (∀ x, φ x ∈ Submodule.span R (bracketPairings A [g])) ∧
      (∀ x v, φ x v = u x * b.repr v x) ∧
      (∀ x, u x ≠ 0 ∧ u x ∈ R ∧ (u x)⁻¹ ∈ R) ∧
      ∀ (x : LollipopPath (2 * m - 1) m g) (a : Fin g → ℕ), (∀ j, a j < m) →
        (∃ j, a j ≠ x.1.1 j) → ∀ f : TLCat.of δ 0 ⟶ TLCat.of δ (petalSize a),
          f ≫ TL.petalIdem δ a = f →
            b.repr (Submodule.mkQ _ (petalVector A δ a f)) x = 0 := by
  classical
  obtain ⟨φ, u, hv, hφ, hdiag, hu, hkill⟩ :=
    exists_lollipopProbes (g := g) hm hord hA hA' hR hδ hδ0
  obtain ⟨hfin, hle⟩ := finrank_bhmvStateSpace_le_card_colouredPath (g := g) hm hord
  rw [← card_lollipopPath (by omega : m ≤ 2 * m - 1 + 1)] at hle
  have hli : LinearIndependent ℂ (lollipopVector A hδ0 : LollipopPath (2 * m - 1) m g → _) :=
    Fintype.linearIndependent_iff.2 fun c hc x => by
      have := congrArg (φ x) hc
      simpa [map_sum, hdiag, (hu x).1] using this
  have hb := Basis.coe_mk hli (hli.span_eq_top_of_card_eq_finrank'
    (le_antisymm hli.fintype_card_le_finrank hle)).ge
  set b := Basis.mk hli (hli.span_eq_top_of_card_eq_finrank'
    (le_antisymm hli.fintype_card_le_finrank hle)).ge
  have hφb : ∀ x v, φ x v = u x * b.repr v x := fun x v => by
    conv_lhs => rw [← b.sum_repr v]
    rw [map_sum, Finset.sum_eq_single x]
    · rw [map_smul, smul_eq_mul, congrFun hb x, hdiag, if_pos rfl]
      ring
    · intro y _ hy
      rw [map_smul, congrFun hb y, hdiag, if_neg hy, smul_zero]
    · exact fun h => absurd (Finset.mem_univ x) h
  refine ⟨b, φ, u, fun x => congrFun hb x, le_antisymm (Submodule.span_le.2 ?_)
    (Submodule.span_le.2 ?_), hφ, hφb, hu, fun x a ha hne f hf => ?_⟩
  · rintro _ ⟨x, rfl⟩
    rw [hb]
    exact hv x
  · rintro _ ⟨L, rfl⟩
    rw [SetLike.mem_coe, ← b.sum_repr (bhmvStateSpace.vector ℂ A L)]
    refine Submodule.sum_mem _ fun x _ => ?_
    suffices h : b.repr (bhmvStateSpace.vector ℂ A L) x ∈ R from
      Submodule.smul_mem _ (⟨_, h⟩ : R) (Submodule.subset_span ⟨x, rfl⟩)
    have hx : b.repr (bhmvStateSpace.vector ℂ A L) x =
        φ x (bhmvStateSpace.vector ℂ A L) * (u x)⁻¹ := by
      rw [hφb, mul_comm (u x), mul_assoc, mul_inv_cancel₀ (hu x).1, mul_one]
    rw [hx]
    exact mul_mem (apply_vector_mem_of_mem_span_bracket hA hA' (hφ x) L) (hu x).2.2
  · have := hkill x a ha hne f hf
    rw [hφb, mul_eq_zero] at this
    exact this.resolve_left (hu x).1

omit hm hord hA hA' hR hδ in
/-- A combination of links over the subring that the probes outside a set of combs do not see is a
combination over the subring of the vectors of that set. -/
theorem mem_span_lollipop_of_probes {s : Set (LollipopPath (2 * m - 1) m g)}
    {b : Basis (LollipopPath (2 * m - 1) m g) ℂ (bhmvStateSpace ℂ A [g])}
    (hb : Submodule.span R (range b) = Submodule.span R (range (bhmvStateSpace.vector ℂ A)))
    {v : bhmvStateSpace ℂ A [g]}
    (hv : v ∈ Submodule.span R (range (bhmvStateSpace.vector ℂ A)))
    (h : ∀ x ∉ s, b.repr v x = 0) : v ∈ Submodule.span R (b '' s) := by
  classical
  rw [← hb] at hv
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hv
  refine Submodule.sum_mem _ fun x _ => ?_
  by_cases hx : x ∈ s
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hx, rfl⟩)
  · have hc : (c x : ℂ) = 0 := by
      rw [← h x hx]
      simp [Subring.smul_def, map_sum, Finsupp.single_apply]
    rw [Subring.smul_def, hc, zero_smul]
    exact zero_mem _

end Canon.BHMVPlanar

end
