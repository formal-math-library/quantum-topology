import Canon.AlgebraicTopology.Spectrum.Equivariant.MahowaldInvariant.Monoid
import Canon.Lemmas.ComplementaryLemmas.EquivariantStems.StableClass

/-!
# Equivariant Mahowald invariants and geometric fixed points

The equivariant Mahowald invariants of the stable `C₂`-maps of degree `l` with geometric fixed
points `α` are the classes of degree `l + k σ`, `k ≥ 0`, with geometric fixed points `α` that are
not further divisible.
-/

open CategoryTheory Topology OnePoint Set SymmetricSpectrum

namespace ComplementaryLemmas.EquivariantStems

open BasedMap

variable {l : ℤ} {α : stableStem l} {f g : C2SphereMap}

lemma htp_of_eq_mul_pow {k : ℕ} (h : f.toStem = g.toStem * C2SphereMap.eulerClass.toStem ^ k) :
    (f.p - f.m : ℤ) = g.p - g.m ∧ (f.q - f.n : ℤ) = g.q - g.n - k ∧
      Htp true ((f.p : ℤ) - f.m, (f.q : ℤ) - f.n) (sphereMap f.map)
        (sphereMap g.map * place true 0 ^ k) := by
  have h1 := congrArg stemMulEquiv h
  rw [map_mul, stemMulEquiv_eulerClass_pow, stemMulEquiv_toStem, stemMulEquiv_toStem] at h1
  obtain ⟨h2, h3⟩ := Stem.sigma_mk_eq_iff.1 h1
  have h4 : (f.p - f.m : ℤ) = g.p - g.m + 0 := congrArg Prod.fst h2
  have h5 : (f.q - f.n : ℤ) = g.q - g.n + -k := congrArg Prod.snd h2
  exact ⟨by omega, by omega, h3⟩

lemma fixed_mul_euler_pow (F : BasedMap Coordinates Coordinates) (k : ℕ) :
    fixed (F * place true 0 ^ k) = fixed F := by
  rw [fixed_mul ((isStable_euler_pow k).equivariant rfl ()), Stem.fixed_euler_pow, mul_one]

lemma fixedPoints_infty (f : C2SphereMap) : f.fixedPoints ∞ = ∞ :=
  (SignSphere.isEmbedding_incl f.m f.n).injective
    ((f.exists_incl_eq ∞).choose_spec.trans f.isEquivariant.1)

lemma isStable_fixed_data (f : C2SphereMap) (hf : (f.p : ℤ) = f.m + l) :
    IsStableMap false (l, 0) (fixed (sphereMap f.map)) := by
  have h := isStable_fixed (g := false) (isStable_data f)
  rwa [sub_eq_of_eq_add' hf] at h

lemma htp_fixed {k : ℕ} (h : f.toStem = g.toStem * C2SphereMap.eulerClass.toStem ^ k)
    (hf : (f.p : ℤ) = f.m + l) :
    Htp false (l, 0) (fixed (sphereMap f.map)) (fixed (sphereMap g.map)) := by
  obtain ⟨-, -, H, hH, h0, h1⟩ := htp_of_eq_mul_pow h
  rw [sub_eq_of_eq_add' hf] at hH
  exact ⟨fun t => fixed (H t), isStable_fixed hH, congrArg fixed h0,
    (congrArg fixed h1).trans (fixed_mul_euler_pow _ k)⟩

/-- The equivariant invariants of a class with geometric fixed points `α` have geometric fixed
points `α`. -/
theorem toStem_eq_fixed (hq : f.q = f.n) (hf : IsStableClass (.refl _) (.refl _) f.fixedPoints α)
    (h : g.toStem ∈ Monoid.mahowaldInvariant C2SphereMap.eulerClass.toStem f.toStem) :
    (g.n : ℤ) ≤ g.q ∧ ∃ hg : (g.p : ℤ) = g.m + l,
      toStem l α = Stem.mk _ (isStable_fixed_data g hg) := by
  obtain ⟨k, h, -⟩ := h
  obtain ⟨⟨j, hj, hj'⟩, -, h1, h2⟩ := isStableClass_iff.1 hf
  obtain ⟨h3, h4, -⟩ := htp_of_eq_mul_pow h
  refine ⟨by omega, by omega, h2.trans (Stem.mk_eq_iff.2 ?_)⟩
  rw [← fixed_sphereMap]
  exact htp_fixed h (by omega)

/-- A class of degree `l + k σ` with geometric fixed points `α` is an equivariant invariant of a
class with geometric fixed points `α` if it is not further divisible. -/
theorem exists_mem_mahowaldInvariant (hg : (g.p : ℤ) = g.m + l) {k : ℕ} (hq : g.q = g.n + k)
    (h : toStem l α = Stem.mk _ (isStable_fixed_data g hg))
    (hk : ∀ γ : C2Stem, g.toStem * C2SphereMap.eulerClass.toStem ^ k ≠
      γ * C2SphereMap.eulerClass.toStem ^ (k + 1)) :
    ∃ f : C2SphereMap, f.q = f.n ∧ IsStableClass (.refl _) (.refl _) f.fixedPoints α ∧
      g.toStem ∈ Monoid.mahowaldInvariant C2SphereMap.eulerClass.toStem f.toStem := by
  have h1 : IsStableMap true (l, 0) (sphereMap g.map * place true 0 ^ k) :=
    (isStable_data g).mul (by ext <;> simp [hg, hq]) (isStable_euler_pow k)
  obtain ⟨f, ⟨h2, -⟩, ⟨h3, -⟩, h4⟩ := exists_c2SphereMap (Stem.mk _ h1) (l.natAbs + 2, 0)
  have h5 : f.toStem = g.toStem * C2SphereMap.eulerClass.toStem ^ k := by
    refine stemMulEquiv.injective (h4.trans ?_)
    rw [map_mul, stemMulEquiv_eulerClass_pow, stemMulEquiv_toStem]
    exact Stem.sigma_mk_congr (by ext <;> simp [hg, hq]) rfl
  obtain ⟨h6, h7, -⟩ := htp_of_eq_mul_pow h5
  simp only at h2 h3
  have hf : (f.p : ℤ) = f.m + l := by omega
  refine ⟨f, by omega, isStableClass_iff.2 ⟨⟨f.p - l.toNat - 2, by omega, by omega⟩,
    fixedPoints_infty f, ?_⟩, k, h5, fun γ h => hk γ (h5.symm.trans h)⟩
  rw [← fixed_sphereMap]
  exact ⟨isStable_fixed_data f hf, h.trans (Stem.mk_eq_iff.2 (htp_fixed h5 hf)).symm⟩

end ComplementaryLemmas.EquivariantStems
