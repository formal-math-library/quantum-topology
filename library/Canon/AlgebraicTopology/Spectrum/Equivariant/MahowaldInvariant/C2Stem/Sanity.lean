import Canon.AlgebraicTopology.Spectrum.Equivariant.MahowaldInvariant.C2Stem

namespace ComplementaryLemmas.C2StemSanity

open OnePoint SignSphere

/-- A based `C₂`-map `S⁰ → S^σ` sends `0` to one of the two fixed points `0` and `∞` of `S^σ`. -/
theorem map_zero_eq_or (f : C(SignSphere 0 0, SignSphere 0 1)) (hf : IsEquivariant f) :
    f (0 : (Fin 0 → ℝ) × (Fin 0 → ℝ)) = (0 : (Fin 0 → ℝ) × (Fin 1 → ℝ)) ∨
      f (0 : (Fin 0 → ℝ) × (Fin 0 → ℝ)) = ∞ := by
  have h := hf.2 (0 : (Fin 0 → ℝ) × (Fin 0 → ℝ))
  have h0 : flip (((0 : (Fin 0 → ℝ) × (Fin 0 → ℝ))) : SignSphere 0 0) =
      (0 : (Fin 0 → ℝ) × (Fin 0 → ℝ)) := congrArg OnePoint.some (Subsingleton.elim _ _)
  rw [h0] at h
  generalize f (0 : (Fin 0 → ℝ) × (Fin 0 → ℝ)) = w at h
  induction w using OnePoint.rec with
  | infty => exact Or.inr rfl
  | coe w =>
    have hw : w.2 = -w.2 := congrArg (fun v : (Fin 0 → ℝ) × (Fin 1 → ℝ) => v.2)
      (OnePoint.coe_injective h)
    exact Or.inl (congrArg OnePoint.some (Prod.ext (Subsingleton.elim _ _) (self_eq_neg.1 hw)))

/-- Suspensions have the same class: `f ∧ id` of `S^{r+sσ}` represents the class of `f`. -/
theorem toStem_suspend (f f' : C2SphereMap) (r s : ℕ) (hp : f'.p = f.p + r) (hq : f'.q = f.q + s)
    (hm : f'.m = f.m + r) (hn : f'.n = f.n + s)
    (h : ∀ z, f'.map z = hm ▸ hn ▸ suspend r s f.map (hp ▸ hq ▸ z)) : f'.toStem = f.toStem := by
  obtain ⟨p, q, m, n, f, hf⟩ := f
  obtain ⟨p', q', m', n', f', hf'⟩ := f'
  simp only at hp hq hm hn
  subst hp hq hm hn
  refine congrArg ((↑) : C2StableMap → C2Stem) (Subtype.ext ?_)
  refine Prod.ext (congrArg Multiplicative.ofAdd (Prod.ext (by simp) (by simp))) ?_
  exact (congrArg extend (funext h)).trans (extend_suspend r s f)

/-- Homotopic based `C₂`-maps have the same class. -/
theorem toStem_eq_of_homotopicWith {p q m n : ℕ} {f g : C(SignSphere p q, SignSphere m n)}
    (hf : IsEquivariant f) (hg : IsEquivariant g) (h : f.HomotopicWith g IsEquivariant) :
    C2SphereMap.toStem ⟨p, q, m, n, f, hf⟩ = C2SphereMap.toStem ⟨p, q, m, n, g, hg⟩ :=
  C2StableMap.homotopic.eq.2 ⟨p, q, m, n, f, g, h, rfl, rfl⟩

end ComplementaryLemmas.C2StemSanity
