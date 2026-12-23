import Canon.Lemmas.ClassicalLanglands.DiscInclusion.Basic

/-!
# The functions on the disc as a completion

The kernels of restriction from the disc to the neighbourhoods of the graphs are the powers of
the first one, which is finitely generated; and for an affine open containing the graphs the
restriction to the disc identifies the quotients by the powers of the ideal of the graphs. So
lattices in a band over the curve are lattices over the disc.

## Main results

* `ClassicalLanglands.discKer_eq_pow`
* `ClassicalLanglands.IsDiscInclusion.comap_discKer`
* `ClassicalLanglands.IsDiscInclusion.exists_sub_mem`
-/

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace Ideal

/-- A power of a sum of two ideals is the power of the first modulo the second. -/
theorem pow_succ_sup_le {R : Type*} [CommRing R] (I J : Ideal R) (e : ℕ) :
    (I ⊔ J) ^ (e + 1) ≤ I ^ (e + 1) ⊔ J := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ (I ⊔ J), pow_succ I]
    refine (Ideal.mul_mono_left ih).trans (Ideal.mul_le.2 fun r hr t ht => ?_)
    obtain ⟨r₁, hr₁, r₂, hr₂, rfl⟩ := Submodule.mem_sup.1 hr
    obtain ⟨t₁, ht₁, t₂, ht₂, rfl⟩ := Submodule.mem_sup.1 ht
    rw [add_mul, mul_add r₁, add_assoc]
    exact Submodule.add_mem_sup (Ideal.mul_mem_mul hr₁ ht₁)
      (J.add_mem (J.mul_mem_left _ ht₂) (J.mul_mem_right _ hr₂))

/-- In a ring complete for a tower whose first ideal is finitely generated, the ideals of the tower
are the powers of the first one. -/
theorem eq_pow_succ_of_tower {R : Type*} [CommRing R] (K : ℕ → Ideal R) (hanti : Antitone K)
    (hsep : ∀ r, (∀ n, r ∈ K n) → r = 0)
    (hcomp : ∀ s : ℕ → R, (∀ n, s (n + 1) - s n ∈ K n) → ∃ C, ∀ n, C - s n ∈ K n)
    (hpow : ∀ m n, m ≤ n → K m ≤ K 0 ^ (m + 1) ⊔ K n) (hle : ∀ n, K 0 ^ (n + 1) ≤ K n)
    (hfg : (K 0).FG) (n : ℕ) : K n = K 0 ^ (n + 1) := by
  refine le_antisymm ?_ (hle n)
  have hfgn : (K 0 ^ (n + 1)).FG := hfg.pow
  obtain ⟨N, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hfgn
  have hg' : span (Set.range g) = K 0 ^ (n + 1) := hg
  let m : ℕ → ℕ := fun j => (n + 1) * (j + 1) - 1
  have hm : ∀ j, m j + 1 = (n + 1) * (j + 1) := fun j =>
    Nat.sub_add_cancel (Nat.mul_pos n.succ_pos j.succ_pos)
  have hm0 : m 0 = n := by simp [m]
  have hmono : Monotone m := fun i j h =>
    Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right h 1)) 1
  have hid : ∀ j, j ≤ m j := fun j => by
    have h₁ := hm j
    have h₂ : 1 * (j + 1) ≤ (n + 1) * (j + 1) := Nat.mul_le_mul_right _ n.succ_pos
    omega
  have hle0 : K 0 ^ (n + 1) ≤ K (m 0) := hm0.symm ▸ hle n
  have hcomp' : ∀ s : ℕ → R, (∀ j, s (j + 1) - s j ∈ K (m j)) →
      ∃ C, ∀ j, C - s j ∈ K (m j) := by
    intro s hs
    have hs' : ∀ i j, i ≤ j → s j - s i ∈ K (m i) := by
      intro i j h
      induction j, h using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        rw [show s (k + 1) - s i = (s (k + 1) - s k) + (s k - s i) by abel]
        exact add_mem (hanti (hmono hk) (hs k)) ih
    obtain ⟨C, hC⟩ := hcomp s fun j => hanti (hid j) (hs j)
    refine ⟨C, fun j => ?_⟩
    rw [show C - s j = (C - s (m j)) + (s (m j) - s j) by abel]
    exact add_mem (hC _) (hs' _ _ (hid j))
  have hle' : ∀ j, K (m 0) ^ (j + 1) ≤ K (m j) := by
    intro j
    have h0 : K (m 0) ≤ K 0 ^ (n + 1) ⊔ K (m j) :=
      (hm0.symm ▸ hpow n (m j) (hm0 ▸ hmono j.zero_le) : _)
    refine (Ideal.pow_right_mono h0 _).trans ((pow_succ_sup_le _ _ j).trans (sup_le ?_ le_rfl))
    rw [← pow_mul, ← hm j]
    exact hle _
  have h := eq_span_range_of_tower (fun j => K (m j)) (hanti.comp_monotone hmono)
    (fun r hr => hsep r fun j => hanti (hid j) (hr j)) hcomp'
    (fun i j h => (hpow _ _ (hmono h)).trans (sup_le_sup_right
      (by rw [hm i, pow_mul]; exact Ideal.pow_right_mono hle0 _) _))
    hle' g (fun k => hle0 (hg' ▸ subset_span ⟨k, rfl⟩))
    (by
      rw [hg', hm0]
      exact hpow n (m 1) (hm0 ▸ hmono zero_le_one))
  rw [hg', hm0] at h
  exact h.le

end Ideal

namespace ClassicalLanglands

variable {B : Scheme.{u}} {X S : Over B} {ι : Type v} [Fintype ι] (x : ι → (S ⟶ X))
  [IsProper X.hom] [IsAffine S.left]

/-- The kernel of restriction to the graphs is finitely generated. -/
theorem fg_discKer_zero : (discKer x 0).FG := by
  have hfg : (nbhdIdeal x 1).FG :=
    Scheme.IdealSheafData.fg_ideal_comap (X := (graphsNeighbourhood x).obj 1) _
      (fg_graphsIdeal x) _
  obtain ⟨N, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hfg
  have hgI : ∀ i, g i ∈ nbhdIdeal x 1 := fun i => hg ▸ Submodule.subset_span ⟨i, rfl⟩
  have hlift : ∀ i, ∃ r ∈ discKer x 0, discRestrict x 1 r = g i := fun i => by
    have := hgI i
    rwa [← map_discKer_zero x 1,
      Ideal.mem_map_iff_of_surjective _ (surjective_discRestrict x 1)] at this
  choose r hr hrg using hlift
  have hr1 : discKer x 0 ≤ Ideal.span (Set.range r) ⊔ discKer x 1 := fun t ht => by
    have hmem := Ideal.mem_map_of_mem (discRestrict x 1) ht
    rw [map_discKer_zero, show nbhdIdeal x 1 = Ideal.span (Set.range g) from hg.symm,
      show Set.range g = discRestrict x 1 '' Set.range r by
        rw [← Set.range_comp]; exact congrArg Set.range (funext fun i => (hrg i).symm),
      ← Ideal.map_span] at hmem
    have key := Ideal.comap_map_of_surjective _ (surjective_discRestrict x 1)
      (Ideal.span (Set.range r))
    rw [← RingHom.ker_eq_comap_bot] at key
    exact key.le hmem
  rw [Ideal.eq_span_range_of_tower (discKer x) (antitone_discKer x)
    (eq_zero_of_forall_mem_discKer x) (exists_sub_mem_discKer x)
    (fun _ _ h => discKer_le_pow_sup x h) (discKer_zero_pow_le x) r hr hr1]
  exact Submodule.fg_span (Set.finite_range r)

/-- The kernels of restriction to the neighbourhoods are the powers of the first one. -/
theorem discKer_eq_pow (n : ℕ) : discKer x n = discKer x 0 ^ (n + 1) :=
  Ideal.eq_pow_succ_of_tower (discKer x) (antitone_discKer x) (eq_zero_of_forall_mem_discKer x)
    (exists_sub_mem_discKer x) (fun _ _ h => discKer_le_pow_sup x h) (discKer_zero_pow_le x)
    (fg_discKer_zero x) n

variable {x}

omit [IsProper X.hom] [IsAffine S.left] in
/-- Functions on an affine open containing the graphs restricted to a neighbourhood. -/
theorem IsDiscInclusion.discRestrict_appLE {i : Spec (discRing x) ⟶ pullback X.hom S.hom}
    (hi : IsDiscInclusion x i) (W : (pullback X.hom S.hom).Opens) (hW : ⊤ ≤ i ⁻¹ᵁ W) (n : ℕ)
    (hn : ⊤ ≤ (graphsIdeal x ^ (n + 1)).subschemeι ⁻¹ᵁ W) (a : Γ(pullback X.hom S.hom, W)) :
    discRestrict x n ((Scheme.ΓSpecIso (discRing x)).hom (i.appLE W ⊤ hW a)) =
      (graphsIdeal x ^ (n + 1)).subschemeι.appLE W ⊤ hn a := by
  have e : i.appLE W ⊤ hW ≫ (neighbourhoodToDisc x n).appTop =
      (graphsIdeal x ^ (n + 1)).subschemeι.appLE W ⊤ hn := by
    simp only [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    refine (Scheme.Hom.appLE_comp_appLE (neighbourhoodToDisc x n) i W ⊤ _ hW _).trans ?_
    congr 1
    exact hi n
  rw [appTop_neighbourhoodToDisc] at e
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e) a

omit [IsProper X.hom] [IsAffine S.left] in
/-- An affine open containing the graphs contains their neighbourhoods. -/
theorem le_subschemeι_preimage (W : (pullback X.hom S.hom).Opens)
    (hsupp : ((graphsIdeal x).support : Set ↑(pullback X.hom S.hom)) ⊆ W) (n : ℕ) :
    ⊤ ≤ (graphsIdeal x ^ (n + 1)).subschemeι ⁻¹ᵁ W := fun z _ => hsupp <| by
  rw [← Scheme.IdealSheafData.support_pow_succ (graphsIdeal x) n,
    ← Scheme.IdealSheafData.range_subschemeι]
  exact ⟨z, rfl⟩

omit [IsProper X.hom] [IsAffine S.left] in
/-- Restriction to a neighbourhood from an affine open containing the graphs is surjective, with
the power of the ideal of the graphs as kernel. -/
theorem surjective_and_ker_appLE (W : (pullback X.hom S.hom).affineOpens) (n : ℕ)
    (hn : ⊤ ≤ (graphsIdeal x ^ (n + 1)).subschemeι ⁻¹ᵁ W.1) :
    Function.Surjective ((graphsIdeal x ^ (n + 1)).subschemeι.appLE W.1 ⊤ hn) ∧
      RingHom.ker ((graphsIdeal x ^ (n + 1)).subschemeι.appLE W.1 ⊤ hn).hom =
        (graphsIdeal x).ideal W ^ (n + 1) := by
  set ιn := (graphsIdeal x ^ (n + 1)).subschemeι
  let r : Γ((graphsIdeal x ^ (n + 1)).subscheme, ιn ⁻¹ᵁ W.1) ⟶
      Γ((graphsIdeal x ^ (n + 1)).subscheme, ⊤) :=
    (graphsIdeal x ^ (n + 1)).subscheme.presheaf.map (homOfLE hn).op
  have : IsIso (homOfLE hn) := ⟨homOfLE le_top, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have : IsIso r := inferInstance
  have hr : Function.Bijective r := ConcreteCategory.bijective_of_isIso r
  refine ⟨hr.2.comp (ιn.app_surjective _ W.2), ?_⟩
  have hk : RingHom.ker (ιn.app W.1).hom = (graphsIdeal x ^ (n + 1)).ideal W := by
    rw [← Scheme.Hom.ker_apply, Scheme.IdealSheafData.ker_subschemeι]
  show RingHom.ker (r.hom.comp (ιn.app W.1).hom) = _
  rw [RingHom.ker_comp_of_injective _ hr.1, hk, Scheme.IdealSheafData.ideal_pow]
  rfl

omit [IsProper X.hom] [IsAffine S.left] in
/-- The disc sees the powers of the ideal of the graphs on an affine open containing them. -/
theorem IsDiscInclusion.comap_discKer {i : Spec (discRing x) ⟶ pullback X.hom S.hom}
    (hi : IsDiscInclusion x i) (W : (pullback X.hom S.hom).affineOpens)
    (hsupp : ((graphsIdeal x).support : Set ↑(pullback X.hom S.hom)) ⊆ W.1)
    (hW : ⊤ ≤ i ⁻¹ᵁ W.1) (n : ℕ) :
    (discKer x n).comap ((i.appLE W.1 ⊤ hW) ≫ (Scheme.ΓSpecIso (discRing x)).hom).hom =
      (graphsIdeal x).ideal W ^ (n + 1) := by
  rw [← (surjective_and_ker_appLE W n (le_subschemeι_preimage W.1 hsupp n)).2]
  ext a
  rw [Ideal.mem_comap, mem_discKer, RingHom.mem_ker]
  exact Iff.of_eq (congrArg (· = 0)
    (hi.discRestrict_appLE W.1 hW n (le_subschemeι_preimage W.1 hsupp n) a))

omit [IsProper X.hom] [IsAffine S.left] in
/-- A function on the disc is congruent to one on the affine open modulo every kernel. -/
theorem IsDiscInclusion.exists_sub_mem {i : Spec (discRing x) ⟶ pullback X.hom S.hom}
    (hi : IsDiscInclusion x i) (W : (pullback X.hom S.hom).affineOpens)
    (hsupp : ((graphsIdeal x).support : Set ↑(pullback X.hom S.hom)) ⊆ W.1)
    (hW : ⊤ ≤ i ⁻¹ᵁ W.1) (n : ℕ) (r : discRing x) :
    ∃ a, r - ((i.appLE W.1 ⊤ hW) ≫ (Scheme.ΓSpecIso (discRing x)).hom).hom a ∈ discKer x n := by
  obtain ⟨a, ha⟩ := (surjective_and_ker_appLE W n (le_subschemeι_preimage W.1 hsupp n)).1
    (discRestrict x n r)
  refine ⟨a, (mem_discKer x).2 ?_⟩
  rw [map_sub, sub_eq_zero, ← ha]
  exact (hi.discRestrict_appLE W.1 hW n (le_subschemeι_preimage W.1 hsupp n) a).symm

end ClassicalLanglands
