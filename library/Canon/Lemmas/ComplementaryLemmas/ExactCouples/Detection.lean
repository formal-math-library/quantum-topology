import Canon.AlgebraicTopology.AdamsSpectralSequence.Sphere
import Canon.Lemmas.ComplementaryLemmas.ExactCouples.Differential

/-!
# Detection in an exact couple

Suppose that `i` is injective in negative filtration, as in the exact couple of an Adams resolution.
If the class of `y ∈ D^{s,n}` in `E_∞` vanishes, then the image of `y` in `D^{0,n}` has filtration
at least `s + 1`. So this image is weakly detected by the class of `y`.
-/

universe w

open CategoryTheory

noncomputable section

namespace ComplementaryLemmas.ExactCouples

variable {X : ExactCouple.{w}}

theorem kernelIter_eq_bot (hX : ∀ s₀ s₁ h n, s₀ < 0 → Function.Injective (X.i s₀ s₁ h n).hom)
    (a : ℕ) : ∀ s n : ℤ, s ≤ 0 → X.kernelIter a s n = ⊥ := by
  induction a with
  | zero => exact fun _ _ _ => rfl
  | succ a ih =>
    intro s n hs
    change (X.kernelIter a (s - 1) n).comap _ = ⊥
    rw [ih (s - 1) n (by omega)]
    exact (AddMonoidHom.ker_eq_bot_iff _).2 (hX _ _ _ _ (by omega))

/-- If `i` is injective in negative filtration, then an element of `D^{s,n}` killed by a power of
`i` is killed by `iˢ`. -/
theorem kernelIter_le (hX : ∀ s₀ s₁ h n, s₀ < 0 → Function.Injective (X.i s₀ s₁ h n).hom)
    (s : ℕ) : ∀ (t n : ℤ) (a : ℕ), t = s → X.kernelIter a t n ≤ X.kernelIter s t n := by
  induction s with
  | zero => exact fun t n a ht => (kernelIter_eq_bot hX a t n (by omega)).le
  | succ s ih =>
    rintro t n (_ | a) ht
    · exact bot_le
    · exact AddSubgroup.comap_mono (ih (t - 1) n a (by omega))

theorem toPageInfty_eq_zero_iff {s n : ℤ} (y : X.D s n) :
    X.toPageInfty s n y = 0 ↔ (X.j s n).hom y ∈ ⨆ m, (X.kernelIter m s n).map (X.j s n).hom :=
  (QuotientAddGroup.eq_zero_iff _).trans AddSubgroup.mem_addSubgroupOf

/-- If the class of `y ∈ D^{s,n}` in `E_∞` vanishes, then `iˢ y` has filtration at least `s + 1`. -/
theorem iIter_mem_filtration (hX : ∀ s₀ s₁ h n, s₀ < 0 → Function.Injective (X.i s₀ s₁ h n).hom)
    {s : ℕ} {n : ℤ} {y : X.D s n} (h : X.toPageInfty s n y = 0) :
    (X.iIter s 0 s n (zero_add _)).hom y ∈ X.filtration (s + 1) n := by
  obtain ⟨z, hz, hzy⟩ := (iSup_le fun a => AddSubgroup.map_mono (kernelIter_le hX s s n a rfl) :
    ⨆ a, (X.kernelIter a s n).map (X.j s n).hom ≤ (X.kernelIter s s n).map (X.j s n).hom)
    ((toPageInfty_eq_zero_iff y).1 h)
  have hyz : (X.j s n).hom (y - z) = 0 := by rw [map_sub, hzy, sub_self]
  obtain ⟨w, hw : (X.i s (s + 1 : ℕ) (by simp) n).hom w = y - z⟩ :=
    (ShortComplex.ab_exact_iff _).1 (X.exact_i_j s (s + 1 : ℕ) (by simp) n) (y - z) hyz
  have hz' : (X.iIter s 0 s n (zero_add _)).hom z = 0 := (ker_iIter X s 0 s n (zero_add _)).ge hz
  refine ⟨w, ?_⟩
  rw [iIter_succ X s 0 s (s + 1 : ℕ) n (zero_add _) (zero_add _) (by simp), AddCommGrpCat.hom_comp,
    AddMonoidHom.comp_apply, hw, map_sub, hz', sub_zero]

/-- The image of `y ∈ D^{s,n}` in `D^{0,n}` is weakly detected by the class of `y` in `E_∞`. -/
theorem weaklyDetects_toPageInfty
    (hX : ∀ s₀ s₁ h n, s₀ < 0 → Function.Injective (X.i s₀ s₁ h n).hom) {s : ℕ} {n : ℤ}
    (y : X.D s n) :
    X.WeaklyDetects ((X.iIter s 0 s n (zero_add _)).hom y) s (X.toPageInfty s n y) := by
  by_cases h : X.toPageInfty s n y = 0
  · exact Or.inr ⟨h, iIter_mem_filtration hX h⟩
  · exact Or.inl ⟨h, y, rfl, rfl⟩

end ComplementaryLemmas.ExactCouples
