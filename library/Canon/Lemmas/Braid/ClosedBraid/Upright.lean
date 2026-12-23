/-
Isotopies of braided links with the vertical field.
-/
import Canon.Lemmas.Braid.Braided
import Canon.Lemmas.Braid.ConfLoop
import Canon.Lemmas.Knot.Reparam

/-!
# Isotopies through braided links carry the vertical field

While a link moves through links that are braided about the vertical axis, the constant vertical
field stays a normal field.  So the isotopies by which braided links are brought to closed braids
are isotopies of framed links, for the blackboard framing of the projection along the axis.

## Main results

* `Braid.upright_isotopic_of_curveFamily`: a smooth family of braided links is a framed isotopy
  for the vertical field.
* `Braid.upright_isotopic_reparam`: reparametrising a braided link.
* `Braid.ClosedBraid.upright_isotopic_of_strandFamily`: families of strands around the axis.
* `Braid.ClosedBraid.upright_isotopic_of_confHomotopic`: homotopic loops of configurations.
-/

open scoped Manifold ContDiff

namespace Braid

variable {n m : ℕ}

/-- **A family of braided links is a framed isotopy for the vertical field.** A jointly smooth
family of curves whose members over the unit interval are links braided about the vertical axis
gives a framed isotopy from the first link to the last, both with the vertical field. -/
theorem upright_isotopic_of_curveFamily
    (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    (h : IsBraided L) (h' : IsBraided L') (Γ : ℝ → Fin m → ℝ → EuclideanSpace ℝ (Fin 3))
    (hΓ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Γ p.1 i p.2)
    (hper : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i, Function.Periodic (Γ u i) (2 * Real.pi))
    (hbr : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i t,
      0 < Γ u i t 0 * deriv (Γ u i) t 1 - Γ u i t 1 * deriv (Γ u i) t 0)
    (hinj : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i j s t, Γ u i s = Γ u j t →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (h0 : ∀ i t, Γ 0 i t = L i t) (h1 : ∀ i t, Γ 1 i t = L' i t) :
    (upright L h).IsotopicB (upright L' h') := by
  refine Knot.FramedLink.isotopic_of_family _ _ Γ (fun _ _ _ => EuclideanSpace.single 2 1) hΓ
    (fun _ => contDiff_const) hper ?_ hinj (fun _ _ _ _ => rfl) ?_ h0 (fun _ _ => rfl) h1
    (fun _ _ => rfl)
  · intro u hu i t hzero
    have := hbr u hu i t
    rw [hzero] at this
    simp at this
  · intro u hu i t c
    exact single_ne_smul_of_pos (hbr u hu i t) c

/-- A reparametrisation of a braided link is braided. -/
theorem IsBraided.reparam
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsBraided L) (φ : Fin m → ℝ → ℝ) (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (hpos : ∀ i t, 0 < deriv (φ i) t)
    (hper : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi) :
    IsBraided (L.reparam φ hφ hpos hper) := by
  intro i t
  have hd : HasDerivAt (fun s => L i (φ i s)) (deriv (φ i) t • deriv (L i) (φ i t)) t := by
    have h1 : HasDerivAt (L i) (deriv (L i) (φ i t)) (φ i t) :=
      ((L.contDiff i).differentiable (by simp) _).hasDerivAt
    have h2 : HasDerivAt (φ i) (deriv (φ i) t) t :=
      ((hφ i).differentiable (by simp) _).hasDerivAt
    exact h1.scomp t h2
  have hde : deriv (L.reparam φ hφ hpos hper i) t = deriv (φ i) t • deriv (L i) (φ i t) :=
    hd.deriv
  rw [hde]
  simp only [Knot.Link.reparam_apply, PiLp.smul_apply, smul_eq_mul]
  have h3 := h i (φ i t)
  have h4 := hpos i t
  have h5 := mul_pos h4 h3
  linarith

/-- **Reparametrising a braided link** by orientation-preserving diffeomorphisms of the circles
gives a link that is isotopic to it as a framed link with the vertical field. -/
theorem upright_isotopic_reparam
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsBraided L) (φ : Fin m → ℝ → ℝ) (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (hpos : ∀ i t, 0 < deriv (φ i) t)
    (hper : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi) :
    (upright L h).IsotopicB (upright (L.reparam φ hφ hpos hper) (h.reparam φ hφ hpos hper)) := by
  have hχ : ∀ (u : ℝ) (i : Fin m), ContDiff ℝ ∞ fun t : ℝ => (1 - u) * t + u * φ i t :=
    fun u i => (contDiff_const.mul contDiff_id).add (contDiff_const.mul (hφ i))
  have hχpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ (i : Fin m) (t : ℝ),
      0 < deriv (fun t : ℝ => (1 - u) * t + u * φ i t) t := by
    intro u hu i t
    have hd : HasDerivAt (fun t : ℝ => (1 - u) * t + u * φ i t)
        ((1 - u) * 1 + u * deriv (φ i) t) t :=
      ((hasDerivAt_id t).const_mul _).add
        ((((hφ i).differentiable (by simp)).differentiableAt).hasDerivAt.const_mul _)
    rw [hd.deriv]
    have hp := hpos i t
    rcases hu.2.lt_or_eq with hlt | heq
    · have : 0 ≤ u * deriv (φ i) t := mul_nonneg hu.1 hp.le
      linarith
    · rw [heq]
      linarith
  have hχper : ∀ (u : ℝ) (i : Fin m) (t : ℝ),
      (1 - u) * (t + 2 * Real.pi) + u * φ i (t + 2 * Real.pi) =
        (1 - u) * t + u * φ i t + 2 * Real.pi := by
    intro u i t
    rw [hper]
    ring
  refine upright_isotopic_of_curveFamily _ _ h _ (fun u i t => L i ((1 - u) * t + u * φ i t))
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    exact (L.contDiff i).comp (((contDiff_const.sub contDiff_fst).mul contDiff_snd).add
      (contDiff_fst.mul ((hφ i).comp contDiff_snd)))
  · intro u hu i
    exact (L.reparam _ (hχ u) (hχpos u hu) (hχper u)).periodic i
  · intro u hu i t
    exact h.reparam _ (hχ u) (hχpos u hu) (hχper u) i t
  · intro u hu i j s t hst
    exact (L.reparam _ (hχ u) (hχpos u hu) (hχper u)).injective hst
  · intro i t
    simp
  · intro i t
    simp

namespace ClosedBraid

/-- A link that winds around the axis along a family of strands is braided. -/
theorem isBraided_of_strands (ρ : Equiv.Perm (Fin n)) (P : Fin n → ℝ → ℝ × ℝ)
    (hP : ∀ k, ContDiff ℝ ∞ (P k)) (hpos : ∀ k θ, 0 < (P k θ).1) (f : Fin m → Fin n)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    (hL : ∀ c t, L c t = cyl (P (f c) (Function.minimalPeriod ρ (f c) * t))
      (Function.minimalPeriod ρ (f c) * t)) : IsBraided L := by
  intro c t
  have hfun : (L c : ℝ → EuclideanSpace ℝ (Fin 3)) = fun t =>
      cyl (P (f c) (Function.minimalPeriod ρ (f c) * t)) (Function.minimalPeriod ρ (f c) * t) :=
    funext (hL c)
  rw [hfun, cyl_mul_deriv_sub (hP (f c))]
  exact mul_pos (pow_pos (hpos _ _) 2) (Nat.cast_pos.2 (minimalPeriod_pos ρ (f c)))

/-- **Isotopy of links that wind around the axis, with the vertical field.** In the situation of
`Braid.ClosedBraid.isotopic_of_strandFamily` the two links are isotopic as framed links with the
vertical field: all the links of the family are braided. -/
theorem upright_isotopic_of_strandFamily (ρ : Equiv.Perm (Fin n)) (f : Fin m → Fin n)
    (hf : ∀ k : Fin n, ∃! c : Fin m, ρ.SameCycle (f c) k) (P : ℝ → Fin n → ℝ → ℝ × ℝ)
    (hP : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => P p.1 k p.2)
    (hρ : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ k θ, P u k (θ + 2 * Real.pi) = P u (ρ k) θ)
    (hinj : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ θ, Function.Injective fun k => P u k θ)
    (hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ k θ, 0 < (P u k θ).1)
    (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    (h : IsBraided L) (h' : IsBraided L')
    (hL : ∀ c t, L c t = cyl (P 0 (f c) (Function.minimalPeriod ρ (f c) * t))
      (Function.minimalPeriod ρ (f c) * t))
    (hL' : ∀ c t, L' c t = cyl (P 1 (f c) (Function.minimalPeriod ρ (f c) * t))
      (Function.minimalPeriod ρ (f c) * t)) :
    (upright L h).IsotopicB (upright L' h') := by
  have hPu : ∀ u k, ContDiff ℝ ∞ (P u k) := fun u k =>
    (hP k).comp (contDiff_const.prodMk contDiff_id)
  refine upright_isotopic_of_curveFamily L L' h h'
    (fun u c t => cyl (P u (f c) (Function.minimalPeriod ρ (f c) * t))
      (Function.minimalPeriod ρ (f c) * t)) ?_ ?_ ?_ ?_ (fun c t => (hL c t).symm)
    (fun c t => (hL' c t).symm)
  · intro c
    exact contDiff_cyl ((hP (f c)).comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)))
      (contDiff_const.mul contDiff_snd)
  · intro u hu c
    exact periodic_strandCurve ρ (P u) (hρ u hu) (f c)
  · intro u hu c t
    rw [cyl_mul_deriv_sub (hPu u (f c))]
    exact mul_pos (pow_pos (hpos u hu _ _) 2) (Nat.cast_pos.2 (minimalPeriod_pos ρ (f c)))
  · intro u hu c c' s t hst
    exact strandCurve_eq_imp ρ (P u) (hρ u hu) (hinj u hu) (hpos u hu) hf hst

/-- **Homotopic loops of configurations close up to isotopic framed links.** Two links that wind
around the axis along two homotopic loops of configurations, with components through the same
base slots, are isotopic as framed links with the vertical field. -/
theorem upright_isotopic_of_confHomotopic {ρ : Equiv.Perm (Fin n)} {r z r' z' : Fin n → ℝ → ℝ}
    (hh : ConfHomotopic ρ r z r' z') (f : Fin m → Fin n)
    (hf : ∀ k : Fin n, ∃! c : Fin m, ρ.SameCycle (f c) k)
    (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    (h : IsBraided L) (h' : IsBraided L')
    (hL : ∀ c t, L c t = cyl (r (f c) (Function.minimalPeriod ρ (f c) * t),
      z (f c) (Function.minimalPeriod ρ (f c) * t)) (Function.minimalPeriod ρ (f c) * t))
    (hL' : ∀ c t, L' c t = cyl (r' (f c) (Function.minimalPeriod ρ (f c) * t),
      z' (f c) (Function.minimalPeriod ρ (f c) * t)) (Function.minimalPeriod ρ (f c) * t)) :
    (upright L h).IsotopicB (upright L' h') := by
  obtain ⟨R, Z, hR, hZ, h1, rfl, rfl, rfl, rfl⟩ := hh
  exact upright_isotopic_of_strandFamily ρ f hf (fun u k θ => (R u k θ, Z u k θ))
    (fun k => (hR k).prodMk (hZ k))
    (fun u hu k θ => Prod.ext ((h1 u hu).shift_r k θ) ((h1 u hu).shift_z k θ))
    (fun u hu θ k l hkl => (h1 u hu).inj θ k l (congrArg Prod.fst hkl) (congrArg Prod.snd hkl))
    (fun u hu k θ => (h1 u hu).pos k θ) L L' h h' hL hL'

/-- A link that winds around the axis along a loop of configurations is braided. -/
theorem isBraided_of_confLoop {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}
    (hc : IsConfLoop ρ r z) (f : Fin m → Fin n)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    (hL : ∀ c t, L c t = cyl (r (f c) (Function.minimalPeriod ρ (f c) * t),
      z (f c) (Function.minimalPeriod ρ (f c) * t)) (Function.minimalPeriod ρ (f c) * t)) :
    IsBraided L :=
  isBraided_of_strands ρ (fun k θ => (r k θ, z k θ))
    (fun k => (hc.contDiff_r k).prodMk (hc.contDiff_z k)) (fun k θ => hc.pos k θ) f L hL

end ClosedBraid

end Braid
