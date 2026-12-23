/-
The basis of the even colours and its probes at the root of the positive theory.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.CombReflect
import Canon.Bridge.Proofs.WRT.SO3Form.Root
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SliceModel

/-!
# The basis of even colours

At a primitive `2 r`-th root, `r = 2 m + 1`, the coloured paths whose petals are even and below
`2 m - 1` are as many as those with petals below `m`, which bound the dimension.  Probes for the
product of the factors of the even loop values pair their vectors with all vectors of even petals
up to `2 m` through the band, and at the root of the positive theory each has a positive value on
its own vector.

## Main definitions

* `WRT.EvenPath`, `WRT.evenPetals`: the coloured paths with even petals, and their petals.

## Main results

* `WRT.card_evenPath`: their number;
* `WRT.exists_evenBasis`: the basis, the probes and the positive values;
* `WRT.petalVector_projection_eq_zero`: the colour `2 m` kills in rows of petals.
-/

noncomputable section

open CategoryTheory Module Polynomial Canon
open Canon.PlanarMatching (petalSize)
open Canon.BHMVPlanar (ColouredPath petalVector)
open Canon.Skein.Encircling (loopEigen rootPoly)

namespace WRT

variable {m g : ℕ}

/-- The coloured paths at the level `2 m - 1` whose petals are even. -/
abbrev EvenPath (m g : ℕ) : Type :=
  {x : ColouredPath (2 * m - 1) (2 * m - 1) g // ∀ j, Even (x.1.1 j : ℕ)}

/-- The petals of a coloured path with even petals. -/
def evenPetals (x : EvenPath m g) (j : Fin g) : ℕ := (x.1.1.1 j : ℕ)

theorem evenPetals_spec (hm : 1 ≤ m) (x : EvenPath m g) (j : Fin g) :
    Even (evenPetals x j) ∧ evenPetals x j ≤ 2 * m - 2 := by
  refine ⟨x.2 j, ?_⟩
  have := (x.1.1.1 j).isLt
  simp only [evenPetals]
  omega

/-- The coloured paths with even petals are as many as those with petals below `m`. -/
theorem card_evenPath (m g : ℕ) :
    Fintype.card (EvenPath m g) = Fintype.card (ColouredPath (2 * m - 1) m g) := by
  classical
  rw [BHMVPlanar.card_colouredPath]
  let d : Fin m → Fin (2 * m - 1) := fun b => ⟨2 * b, by omega⟩
  let σ : Fin m → Fin m := fun b =>
    ⟨if 2 * (b : ℕ) < m then 2 * b else 2 * m - 1 - 2 * b, by split_ifs <;> omega⟩
  have hσ : Function.Bijective σ := Finite.injective_iff_bijective.1 fun b b' h => by
    have := congrArg Fin.val h
    simp only [σ] at this
    ext
    split_ifs at this <;> omega
  refine Eq.trans ?_ (Fintype.sum_bijective (fun a : Fin g → Fin m => σ ∘ a) hσ.comp_left _ _
    fun a => (TL.petalMultiplicity_flip (k := 2 * m - 1) (fun j => ((σ ∘ a) j : ℕ))
      (fun j => (d (a j) : ℕ)) (fun j => ?_) 0 (Nat.zero_le _)))
  · simp only [TL.petalMultiplicity_eq_card_colourPaths _ (Nat.zero_le _)]
    rw [← Finset.card_sigma, ← Finset.card_univ]
    refine Finset.card_bij'
      (fun x _ => ⟨fun j => ⟨(x.1.1.1 j : ℕ) / 2, by have := (x.1.1.1 j).isLt; omega⟩, x.1.1.2⟩)
      (fun y hy => ⟨⟨(d ∘ y.1, y.2), (Finset.mem_sigma.1 hy).2⟩, fun j => even_two_mul _⟩)
      (fun x _ => ?_) (fun y _ => Finset.mem_univ _) (fun x _ => ?_) fun y _ => ?_
    · refine Finset.mem_sigma.2 ⟨Finset.mem_univ _, ?_⟩
      convert x.1.2 using 3
      exact Nat.two_mul_div_two_of_even (x.2 _)
    · refine Subtype.ext (Subtype.ext (Prod.ext (funext fun j => Fin.ext ?_) rfl))
      exact Nat.two_mul_div_two_of_even (x.2 j)
    · refine Sigma.ext (funext fun j => Fin.ext ?_) HEq.rfl
      show 2 * ((y.1 j : ℕ)) / 2 = y.1 j
      omega
  · simp only [Function.comp_apply, σ, d]
    constructor
    · split_ifs <;> omega
    · split_ifs with h
      · exact Or.inl rfl
      · exact Or.inr (by omega)

/-- An anti-automorphism exchanging cup and cap turns a path of forks into one of merges. -/
theorem _root_.Canon.StrandShift.antiMap_forkPath {K : Type*} [Field K] (q : Kˣ) {δ : K}
    {B : Type*} [Ring B] [Algebra K B] (S : StrandShift δ B) {τ : B →ₗ[K] B}
    (hmul : ∀ x y, τ (x * y) = τ y * τ x) (hone : τ 1 = 1)
    (hsh : ∀ x, τ (S.shift x) = S.shift (τ x)) (hcup : τ S.cup = S.cap) (hcap : τ S.cap = S.cup)
    (b c : ℕ → ℕ) (t : ℕ) : τ (S.forkPath q b c t) = S.mergePath q b c t := by
  induction t with
  | zero => exact hone
  | succ t ih =>
    rw [StrandShift.forkPath, StrandShift.mergePath, hmul, StrandShift.forkOf,
      StrandShift.mergeOf, StrandShift.antiMap_fork q S hmul hone hsh hcup hcap, ih]

/-- The products of the factors of the loop values of the even numbers of strands divide one
another. -/
theorem rootPoly_two_mul_dvd {R : Type*} [CommRing R] (A : Rˣ) {i j : ℕ} (h : i ≤ j) :
    rootPoly A (2 * i) ∣ rootPoly A (2 * j) := by
  induction j, h using Nat.le_induction with
  | base => exact dvd_rfl
  | succ j _ ih =>
    rw [Nat.mul_succ, rootPoly]
    exact ih.mul_left _

section Root

variable {A : ℂˣ} {δ : ℂ} (hm : 1 ≤ m) (hord : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1)))
  (hδA : δ = -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2))
include hm hord hδA

omit hm in
/-- The product of the factors of the even loop values up to `4 m - 2` is not zero at the loop
value. -/
theorem eval_rootPoly_ne_zero {i : ℕ} (hi : i ≤ 2 * m - 1) :
    (rootPoly A (2 * i)).eval δ ≠ 0 := by
  induction i with
  | zero => simp [rootPoly]
  | succ i ih =>
    rw [Nat.mul_succ, rootPoly, eval_mul]
    refine mul_ne_zero ?_ (ih (by omega))
    have hA2 : IsPrimitiveRoot ((A : ℂ) ^ 2) (2 * m + 1) := hord.pow (by omega) rfl
    have hA4 : IsPrimitiveRoot ((A : ℂ) ^ 4) (2 * m + 1) := by
      have := hA2.pow_of_coprime 2 (Nat.coprime_two_left.2 ⟨m, rfl⟩)
      rwa [← pow_mul] at this
    have hne : ∀ e : ℕ, 0 < e → e < 2 * m + 1 →
        (A : ℂ) ^ (2 * e) - ((A⁻¹ : ℂˣ) : ℂ) ^ (2 * e) ≠ 0 := fun e h0 h1 h => by
      refine hA4.pow_ne_one_of_pos_of_lt (Nat.pos_iff_ne_zero.1 h0) h1 ?_
      rw [← pow_mul, show 4 * e = 2 * e + 2 * e by ring, pow_add]
      nth_rw 2 [sub_eq_zero.1 h]
      rw [← mul_pow, Units.mul_inv, one_pow]
    rw [eval_sub, eval_X, eval_C, hδA, loopEigen,
      show -((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2) - (-(A : ℂ) ^ (2 * (2 * i + 2) + 2) -
        ((A⁻¹ : ℂˣ) : ℂ) ^ (2 * (2 * i + 2) + 2)) =
        ((A : ℂ) ^ (2 * (i + 1)) - ((A⁻¹ : ℂˣ) : ℂ) ^ (2 * (i + 1))) *
          ((A : ℂ) ^ (2 * (i + 2)) - ((A⁻¹ : ℂˣ) : ℂ) ^ (2 * (i + 2))) by
        have h : (A : ℂ) ^ (2 * (i + 1)) * ((A⁻¹ : ℂˣ) : ℂ) ^ (2 * (i + 1)) = 1 := by
          rw [← mul_pow, Units.mul_inv, one_pow]
        linear_combination (((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) * h]
    exact mul_ne_zero (hne _ (by omega) (by omega)) (hne _ (by omega) (by omega))

/-- The idempotent of the colour `2 m` kills in the vectors of rows of petals. -/
theorem petalVector_projection_eq_zero (hδ0 : δ ≠ 0) (a : Fin g → ℕ) (k : ℕ)
    (x y : TL.StableTangle δ) :
    (Submodule.mkQ _ (petalVector A δ a (TL.stableClose hδ0 (petalSize a)
      (x * (TL.stableStrands δ).sh k ((TL.stableStrands δ).projection (A ^ 2) (2 * m)) * y))) :
        bhmvStateSpace ℂ A [g]) = 0 := by
  have hA4 : IsPrimitiveRoot ((A : ℂ) ^ 4) (2 * m + 1) := by
    have := (hord.pow (by omega) rfl : IsPrimitiveRoot ((A : ℂ) ^ 2) (2 * m + 1)).pow_of_coprime 2
      (Nat.coprime_two_left.2 ⟨m, rfl⟩)
    rwa [← pow_mul] at this
  have hA : orderOf (A ^ 4) = 2 * m + 1 := by
    rw [← orderOf_units, Units.val_pow_eq_pow_val, ← hA4.eq_orderOf]
  have hδA' : δ = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 := hδA.trans (by ring)
  refine BHMVPlanar.rowVector_eq_zero_of_isNegligible (r := 2 * m + 1) (by omega) hA
    (Nat.cast_ne_zero.2 (by omega)) hδA' hδ0 a ?_
  rw [TL.projection_stableStrands (n := 2 * m) _ (BHMVPlanar.loop_eq_neg_qInt_two hδA'),
    TL.sh_stableOf]
  refine TL.isNegligible_stableClose_mul_mul hδ0 _ (TL.IsNegligible.id_tensorHom k ?_) _ _
  refine TL.isNegligible_jonesWenzl
    (fun i _ hi => Skein.BoxAlgebra.eval_S_ne_zero hA hδA' (by omega)) ?_
  have h := chebyshevS_eq_zero_of_isPrimitiveRoot_sq (by omega : 2 ≤ 2 * m + 1)
    (Skein.BoxAlgebra.isPrimitiveRoot_sq_neg_sq hA)
  rwa [show ((-A ^ 2 : ℂˣ) : ℂ) + (((-A ^ 2)⁻¹ : ℂˣ) : ℂ) = δ by
    rw [hδA']; simp [inv_pow, sub_eq_add_neg]] at h

variable (hδc : δ = ((2 * Real.cos (Real.pi / (2 * m + 1)) : ℝ) : ℂ))
include hδc

omit hm hord hδA in
/-- The traces of the idempotents below the order are positive. -/
theorem exists_closureTrace_jonesWenzl_pos {a : ℕ} (ha : a + 1 < 2 * m + 1) :
    ∃ t : ℝ, 0 < t ∧ TL.closureTrace (TL.jonesWenzl δ a).asHom = (t : ℂ) := by
  refine ⟨_, eval_chebyshevS_two_cos_pos (n := a) ha, ?_⟩
  rw [TL.closureTrace_jonesWenzl a fun k _ hk => by
      rw [eval_chebyshevS_eq_ofReal hδc]
      exact (Complex.ofReal_ne_zero.2 (eval_chebyshevS_two_cos_pos (by omega)).ne').isUnit,
    eval_chebyshevS_eq_ofReal hδc]

/-- **The basis of even colours and its probes.** -/
theorem exists_evenBasis
    {Φ : ∀ n k : ℕ, (TLCat.of δ n ⟶ TLCat.of δ k) →ₗ[ℂ] (TLCat.of δ k ⟶ TLCat.of δ n)}
    (hΦ : ∀ n k (D : PlanarMatching n k), Φ n k (TL.diagram δ D) = TL.diagram δ D.reflect) :
    ∃ (f : ∀ x : EvenPath m g, TLCat.of δ 0 ⟶ TLCat.of δ (petalSize (evenPetals x)))
      (ψ : EvenPath m g → bhmvStateSpace ℂ A [g] →ₗ[ℂ] ℂ) (w : EvenPath m g → ℝ)
      (B : Basis (EvenPath m g) ℂ (bhmvStateSpace ℂ A [g])),
      (∀ x, f x ∈ TL.integralHoms Complex.ofRealHom.range δ 0 (petalSize (evenPetals x))) ∧
      (∀ x, ∀ t < 2 * g, (TL.stableStrands δ).sh (∑ s ∈ Finset.range t, x.1.bundles s)
        ((TL.stableStrands δ).projection (A ^ 2) (x.1.bundles t)) * TL.stableOf (f x) =
          TL.stableOf (f x)) ∧
      (∀ x, f x ≫ TL.petalIdem δ (evenPetals x) = f x) ∧
      (∀ x (b : Fin g → ℕ), (∀ j, Even (b j) ∧ b j ≤ 2 * m) → ∀ u,
        ψ x (Submodule.mkQ _ (petalVector A δ b u)) = TL.closureTrace (u ≫
          TL.petalBand δ b (evenPetals x) ≫ TL.petalIdem δ (evenPetals x) ≫ Φ _ _ (f x))) ∧
      (∀ x, B x = Submodule.mkQ _ (petalVector A δ (evenPetals x) (f x))) ∧
      (∀ x, 0 < w x) ∧ ∀ x z, ψ x (B z) = if z = x then (w x : ℂ) else 0 := by
  classical
  set R := Complex.ofRealHom.range
  have hδq : δ = -qInt (A ^ 2) 2 := hδA.trans (BHMVPlanar.neg_qInt_sq_two A)
  have hδR : δ ∈ R := loop_mem_real hδc
  have hQ : ∀ d : ℕ, d < 2 * m + 1 → qInt (A ^ 2) d ∈ R ∧ (qInt (A ^ 2) d)⁻¹ ∈ R :=
    fun d _ => qInt_mem_real hδA hδc
  have hq : ∀ d : ℕ, 0 < d → d < 2 * m - 1 + 2 → qInt (A ^ 2) (d : ℤ) ≠ 0 := fun d h1 h2 =>
    qInt_ne_zero_of_lt hδA hδc h1 (by omega)
  have hδ0 : δ ≠ 0 := hδq ▸ neg_ne_zero.2 (hq 2 two_pos (by omega))
  have hu : ∀ j : ℕ, 1 ≤ j → j < 2 * m - 1 + 1 → (Chebyshev.S ℂ j).eval δ ≠ 0 := fun j _ hj => by
    rw [eval_chebyshevS_eq_ofReal hδc]
    exact Complex.ofReal_ne_zero.2 (eval_chebyshevS_two_cos_pos (by omega)).ne'
  have hA4 : IsPrimitiveRoot ((A : ℂ) ^ 4) (2 * m + 1) := by
    have := (hord.pow (by omega) rfl : IsPrimitiveRoot ((A : ℂ) ^ 2) (2 * m + 1)).pow_of_coprime 2
      (Nat.coprime_two_left.2 ⟨m, rfl⟩)
    rwa [← pow_mul] at this
  have hG : ∀ n ≤ 2 * (2 * m - 1), IsUnit (TL.gramMatrix δ n).det := fun n hn =>
    hδA ▸ BHMVPlanar.isUnit_det_gramMatrix_of_pow_four (by omega) hA4 (by omega)
  set Q := rootPoly A (2 * (2 * m - 1))
  have hQ0 : Q.eval δ ^ g ≠ 0 := pow_ne_zero _ (eval_rootPoly_ne_zero hord hδA le_rfl)
  obtain ⟨τ, hτ, hτmul, hτone, hτsh, hτcup, hτcap⟩ := TL.exists_stableReflect hΦ
  have hpath : ∀ x : EvenPath m g,
      ∃ f ∈ TL.integralHoms R δ 0 (petalSize (evenPetals x)),
        TL.stableOf f = (TL.stableStrands δ).forkPath (A ^ 2) x.1.bundles x.1.colours (2 * g) := by
    intro x
    have h := TL.forkPath_mem_stableIntegralHoms hδR hQ (k := 2 * m - 1) (by omega) x.1.colours_zero
      fun t ht => x.1.truncatedCG_colours (t := t) ht
    rw [x.1.colours_two_mul_self, TL.sum_range_two_mul_eq_petalSize _ x.1.bundles_two_mul] at h
    exact h
  choose f hfR hf using hpath
  have hfix : ∀ x, ∀ t < 2 * g, (TL.stableStrands δ).sh (∑ s ∈ Finset.range t, x.1.bundles s)
      ((TL.stableStrands δ).projection (A ^ 2) (x.1.bundles t)) * TL.stableOf (f x) =
        TL.stableOf (f x) := fun x t ht => by
    rw [hf]
    exact TL.sh_projection_mul_forkPath hδq hq x.1.colours_zero
      (fun s hs => x.1.truncatedCG_colours hs) ht
  have hidem : ∀ x, f x ≫ TL.petalIdem δ (evenPetals x) = f x := fun x => by
    rw [← TL.stableClose_stableOf hδ0 (f x), ← TL.stableClose_stableOf_mul,
      TL.stableOf_petalIdem_mul hδq (evenPetals x) x.1.bundles_two_mul _ (hfix x)]
  choose φ _ hφ using fun x : EvenPath m g =>
    BHMVPlanar.exists_probe_of_mem_integralHoms (g := g) (R := (⊤ : Subring ℂ))
      (N := 2 * (2 * m - 1)) (A := A) (q := Q) (fun _ => Subring.mem_top _) hδA hG (evenPetals x)
      (TL.mem_integralHoms_top (TL.petalIdem δ (evenPetals x) ≫ Φ _ _ (f x)))
  let ψ := fun x => (Q.eval δ ^ g)⁻¹ • φ x
  have hψ : ∀ x (b : Fin g → ℕ), (∀ j, Even (b j) ∧ b j ≤ 2 * m) → ∀ u,
      ψ x (Submodule.mkQ _ (petalVector A δ b u)) = TL.closureTrace (u ≫
        TL.petalBand δ b (evenPetals x) ≫ TL.petalIdem δ (evenPetals x) ≫ Φ _ _ (f x)) := by
    intro x b hb u
    have hle : ∀ j, b j + evenPetals x j ≤ 2 * (2 * m - 1) := fun j => by
      have := (evenPetals_spec hm x j).2
      have := (hb j).2
      omega
    simp only [ψ, LinearMap.smul_apply, smul_eq_mul]
    rw [hφ x b hle (fun j => ?_) u, inv_mul_cancel_left₀ hQ0]
    obtain ⟨i, hi⟩ := (hb j).1.add (evenPetals_spec hm x j).1
    have := hle j
    rw [hi, ← two_mul]
    exact rootPoly_two_mul_dvd A (by omega)
  have hone : ∀ x z : EvenPath m g, ∃ t : ℝ, (z = x → 0 < t) ∧
      ψ x (Submodule.mkQ _ (petalVector A δ (evenPetals z) (f z))) =
        if z = x then (t : ℂ) else 0 := by
    intro x z
    have hspec := fun y : EvenPath m g => fun j => evenPetals_spec hm y j
    rw [hψ x _ (fun j => ⟨(hspec z j).1, by have := (hspec z j).2; omega⟩)]
    conv in f z ≫ _ => rw [← hidem z]
    rw [Category.assoc, show TL.petalIdem δ (evenPetals z) ≫
        TL.petalBand δ (evenPetals z) (evenPetals x) ≫ TL.petalIdem δ (evenPetals x) ≫
          Φ _ _ (f x) = (TL.petalIdem δ (evenPetals z) ≫
        TL.petalBand δ (evenPetals z) (evenPetals x) ≫ TL.petalIdem δ (evenPetals x)) ≫
          Φ _ _ (f x) by simp only [Category.assoc],
      TL.petalIdem_comp_petalBand_comp hu (fun j => by have := (hspec z j).2; omega)
        (fun j => by have := (hspec x j).2; omega) hG]
    split_ifs with h hxz hxz
    · subst hxz
      choose t ht ht' using fun j => exists_closureTrace_jonesWenzl_pos hδc
        (a := evenPetals z j) (by have := (hspec z j).2; omega)
      obtain ⟨u, hu0, hu'⟩ := exists_mergePath_mul_forkPath_pos hδA hδc hm z.1.colours_zero
        (b := z.1.bundles) (fun s hs => z.1.truncatedCG_colours (t := s) hs)
      refine ⟨(∏ j, (t j)⁻¹) * u, fun _ =>
        mul_pos (Finset.prod_pos fun j _ => inv_pos.2 (ht j)) hu0, ?_⟩
      simp only [eqToHom_refl, Category.comp_id, Linear.smul_comp, Linear.comp_smul, map_smul,
        smul_eq_mul, ← Category.assoc, hidem, ht']
      rw [← TL.stableClose_stableOf hδ0 (f z ≫ Φ _ _ (f z)), ← TL.stableOf_mul, ← hτ, hf,
        StrandShift.antiMap_forkPath (A ^ 2) _ hτmul hτone hτsh hτcup hτcap, hu',
        z.1.colours_two_mul_self, StrandShift.projection_zero, map_smul, map_smul,
        ← TL.stableOf_id 0, TL.stableClose_stableOf, TL.closureTrace_id, pow_zero]
      push_cast
      simp
    · refine ⟨1, fun e => absurd e hxz, ?_⟩
      obtain ⟨⟨⟨b', p'⟩, hp'⟩, he'⟩ := z
      obtain ⟨⟨⟨b, p⟩, hp⟩, he⟩ := x
      obtain rfl : b' = b := funext fun j => Fin.ext (congrFun h j)
      set x : EvenPath m g := ⟨⟨(b', p), hp⟩, he⟩
      set z : EvenPath m g := ⟨⟨(b', p'), hp'⟩, he'⟩
      obtain ⟨c, hc, hiff⟩ := TL.exists_mergePath_mul_forkPath hδq hq z.1.colours_zero
        x.1.colours_zero (b := x.1.bundles) (N := 2 * g)
        (fun s hs => z.1.truncatedCG_colours (t := s) hs)
        fun s hs => x.1.truncatedCG_colours (t := s) hs
      have hc0 : c = 0 := by_contra fun h0 => hxz (Subtype.ext (Subtype.ext (Prod.ext rfl
        (funext fun s => Fin.ext (by
          simpa [ColouredPath.colours, x, z, s.isLt] using hiff.1 h0 s (by omega))))))
      simp only [Linear.smul_comp, Linear.comp_smul, map_smul, smul_eq_mul, ← Category.assoc,
        hidem]
      refine mul_eq_zero_of_right _ ?_
      erw [eqToHom_refl, Category.comp_id,
        ← TL.stableClose_stableOf hδ0 (f z ≫ Φ 0 (petalSize (evenPetals z)) (f x))]
      rw [← TL.stableOf_mul]
      erw [← hτ]
      erw [hf x]
      rw [hf,
        StrandShift.antiMap_forkPath (A ^ 2) _ hτmul hτone hτsh hτcup hτcap,
        show z.1.bundles = x.1.bundles from rfl, hc, hc0]
      simp
    · exact absurd (congrArg evenPetals hxz) h
    · exact ⟨1, fun e => absurd e hxz, by simp⟩
  choose t htpos ht using hone
  obtain ⟨hfin, hle⟩ :=
    BHMVPlanar.finrank_bhmvStateSpace_le_card_colouredPath (g := g) hm hord
  set v := fun x : EvenPath m g =>
    (Submodule.mkQ _ (petalVector A δ (evenPetals x) (f x)) : bhmvStateSpace ℂ A [g])
  have hdiag : ∀ x z, ψ x (v z) = if z = x then (t x x : ℂ) else 0 := fun x z => by
    rw [ht x z]
    split_ifs with e
    · rw [e]
    · rfl
  have hli : LinearIndependent ℂ v := Fintype.linearIndependent_iff.2 fun c hc x => by
    have := congrArg (ψ x) hc
    simpa [map_sum, hdiag, (htpos x x rfl).ne'] using this
  rw [← card_evenPath] at hle
  refine ⟨f, ψ, fun x => t x x, Basis.mk hli (hli.span_eq_top_of_card_eq_finrank'
    (le_antisymm hli.fintype_card_le_finrank hle)).ge, hfR, hfix, hidem, hψ, fun x => ?_,
    fun x => htpos x x rfl, fun x z => ?_⟩
  · rw [Basis.mk_apply]
  · rw [Basis.mk_apply]
    exact hdiag x z

end Root

end WRT

end
