/-
Potentials of local cocycles on bands.
-/
import Canon.Lemmas.FloerAnalysis.MOV.CocycleKilled
import Canon.Lemmas.FloerAnalysis.MOV.StarPotential
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Potentials on bands

A cocycle with a potential on the core of a band has one on the band: it is carried over the strip
above the band, and periodically so.

## Main results

* `FloerAnalysis.exists_potential_band`.
-/

open Set Filter Topology IsLocalCocycle

noncomputable section

namespace FloerAnalysis

variable {X G : Type*} [TopologicalSpace X] [Group G] {φ : X → X → G}

/-- A cocycle killed by the core of a band has a potential on each open middle part of it. -/
theorem exists_potential_band (hφ : IsLocalCocycle φ) {e : ℝ × ℝ → X} (he : Continuous e)
    (ho : IsOpenMap e) (hper : ∀ t s, e (t + 1, s) = e (t, s))
    (hinj : ∀ q q', e q = e q' → ∃ k : ℤ, q' = (q.1 + k, q.2)) {δ : ℝ} (hδ : 0 < δ)
    (h : Killed φ (range fun t => e (t, 0))) :
    ∃ k : X → G, ∀ x ∈ e '' (univ ×ˢ Ioo (-δ) δ), ∀ᶠ y in 𝓝 x, k x = φ x y * k y := by
  classical
  set S : Set (ℝ × ℝ) := univ ×ˢ Ioo (-δ) δ
  have hSo : IsOpen S := isOpen_univ.prod isOpen_Ioo
  have hS : Convex ℝ S := convex_univ.prod (convex_Ioo _ _)
  have h0 : ∀ t, ((t, 0) : ℝ × ℝ) ∈ S := fun t => ⟨trivial, by simpa using hδ, hδ⟩
  obtain ⟨ν, hν⟩ := exists_follows_starConvex hφ (hS.starConvex (h0 0))
    (f := fun q : S => e q) (he.comp continuous_subtype_val)
  obtain ⟨u, hu⟩ := h
  -- made equal to the potential on the core
  set a := (ν ⟨(0, 0), h0 0⟩)⁻¹ * u (e (0, 0))
  set μ : S → G := fun q => ν q * a
  have hμ : Follows φ (fun q : S => e q) μ := fun q => (hν q).mono fun q' hq => by
    simp only [μ, hq, smul_eq_mul, mul_assoc]
  have hrow : ∀ t, μ ⟨(t, 0), h0 t⟩ = u (e (t, 0)) := by
    have h1 : Follows φ (fun t : ℝ => e (t, 0)) fun t => u (e (t, 0)) := fun t =>
      (tendsto_nhdsWithin_iff.2 ⟨(by fun_prop : Continuous fun t : ℝ => e (t, 0)).tendsto t,
        Eventually.of_forall fun s => mem_range_self s⟩).eventually (hu _ (mem_range_self t))
    have h2 := hμ.comp (f := fun t : ℝ => (⟨(t, 0), h0 t⟩ : S)) (by fun_prop)
    exact fun t => congrFun (h2.eq h1 (s₀ := 0) (by simp [μ, a])) t
  have hmem : ∀ {q : ℝ × ℝ} (k : ℤ), q ∈ S → (q.1 + k, q.2) ∈ S := fun _ hq => ⟨trivial, hq.2⟩
  have hev : ∀ (k : ℤ) (q : ℝ × ℝ), e (q.1 + k, q.2) = e q := fun k q => by
    simpa using Function.Periodic.int_mul (f := fun t => e (t, q.2)) (fun t => hper t q.2) k q.1
  have hμper : ∀ (k : ℤ) (q : S), μ ⟨_, hmem k q.2⟩ = μ q := by
    intro k
    have : PreconnectedSpace S := Subtype.preconnectedSpace hS.isPreconnected
    have h2 := hμ.comp (f := fun q : S => (⟨_, hmem k q.2⟩ : S)) (by fun_prop)
    have h2' : Follows φ (fun q : S => e q) fun q : S => μ ⟨_, hmem k q.2⟩ := by
      simpa [Function.comp_def, hev] using h2
    refine fun q => congrFun (h2'.eq hμ (s₀ := ⟨(0, 0), h0 0⟩) ?_) q
    show μ ⟨((0 : ℝ) + k, 0), _⟩ = μ ⟨(0, 0), h0 0⟩
    rw [hrow, hrow]
    exact congrArg u (by simpa using hev k (0, 0))
  refine ⟨fun x => if hx : ∃ q : S, e q = x then μ hx.choose else 1, ?_⟩
  have hval : ∀ q : S, (if hx : ∃ q' : S, e q' = e q then μ hx.choose else 1) = μ q := fun q => by
    have hx : ∃ q' : S, e q' = e q := ⟨q, rfl⟩
    rw [dif_pos hx]
    obtain ⟨k, hk⟩ := hinj _ _ hx.choose_spec
    rw [← hμper k hx.choose]
    exact congrArg μ (Subtype.ext hk.symm)
  rintro _ ⟨q, hq, rfl⟩
  refine Eventually.filter_mono (ho.nhds_le q) (eventually_map.2 ?_)
  have hn := hμ ⟨q, hq⟩
  rw [nhds_subtype_eq_comap, eventually_comap] at hn
  filter_upwards [hn, hSo.mem_nhds hq] with q' hq' hq'S
  have := hq' ⟨q', hq'S⟩ rfl
  simp only [smul_eq_mul] at this
  rw [hval ⟨q, hq⟩, hval ⟨q', hq'S⟩]
  exact this

end FloerAnalysis

end
