import Canon.Lemmas.EulerStructure.Locus.TubeReplace
import Canon.Lemmas.EulerStructure.TubeTransport

/-!
# Homologous fields on a region

A relative vector field on a region is replaced inside a solid torus by a moving family of fields
written in the coordinates of the tube.  The last field of the family is homologous to the first.

## Main results

* `Manifold3.IsChargeStructure.homologousOn_of_homotopy`
* `Knot.Tube.exists_homologousOn`
-/

open Manifold3.IsChargeStructure Set
open scoped ContDiff Manifold unitInterval

noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {C : Set (ℝ × ℝ × ℝ → M)} {R : Set M}
  {u : ∀ x : M, TangentSpace (𝓡 3) x}

/-- A homotopy of relative vector fields on a region joins homologous fields. -/
theorem Manifold3.IsChargeStructure.homologousOn_of_homotopy {F : ℝ → ∀ x : M, TangentSpace (𝓡 3) x}
    (hF : ContinuousOn (fun q : ℝ × M => (⟨q.2, F q.1 q.2⟩ : TangentBundle (𝓡 3) M)) (Icc 0 1 ×ˢ R))
    (hout : ∀ t ∈ Icc (0 : ℝ) 1, IsOutwardOn C R (F t)) : HomologousOn C R (F 0) (F 1) := by
  have hrel : ∀ t ∈ Icc (0 : ℝ) 1, IsRelativeOn C R (F t) := fun t ht =>
    ⟨hF.comp (Continuous.prodMk_right t).continuousOn fun x hx => ⟨ht, hx⟩, hout t ht⟩
  refine ⟨hrel 0 ⟨le_rfl, zero_le_one⟩, hrel 1 ⟨zero_le_one, le_rfl⟩, fun x _ => ?_⟩
  have hsub : connectedComponentIn R x \ {x} ⊆ R :=
    sdiff_subset.trans (connectedComponentIn_subset R x)
  exact ⟨F, hF.mono (prod_mono subset_rfl hsub), fun t ht => ⟨fun y hy => (hout t ht).1 y (hsub hy),
    fun c hc q hq hy => (hout t ht).2 c hc q hq (hsub hy)⟩, fun _ _ => ⟨rfl, rfl⟩⟩

namespace Knot.Tube

variable {L : Link (𝓡 3) M 1}

/-- **A field replaced inside a solid torus.**  The moving family `g` of coordinates starts at the
field `u`, has no zeros and does not change on the edge of the solid torus and on the boundary of
the region. -/
theorem exists_homologousOn [T2Space M] (T : Tube L) (ρ : ℝ) (hu : IsRelativeOn C R u)
    {g : ℝ × ℝ × ℂ → ℝ × ℂ} (hg : ContinuousOn g (Icc 0 1 ×ˢ {p | T 0 p ∈ R ∧ ‖p.2‖ ≤ ρ}))
    (hper : ∀ s t w, g (s, t + 2 * Real.pi, w) = g (s, t, w))
    (hzero : ∀ p, T 0 p ∈ R → ‖p.2‖ ≤ ρ → g (0, p) = T.coords 0 u p)
    (hedge : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, T 0 p ∈ R → ‖p.2‖ = ρ → g (s, p) = T.coords 0 u p)
    (hbd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, T 0 p ∈ R → ‖p.2‖ ≤ ρ →
      (∃ c ∈ C, ∃ q : ℝ × ℝ × ℝ, q.2.2 = 0 ∧ c q = T 0 p) → g (s, p) = T.coords 0 u p)
    (hne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, T 0 p ∈ R → ‖p.2‖ ≤ ρ → g (s, p) ≠ 0) :
    ∃ v : ∀ x : M, TangentSpace (𝓡 3) x, HomologousOn C R u v ∧
      (∀ p, T 0 p ∈ R → ‖p.2‖ ≤ ρ →
        v (T 0 p) = mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T 0) p (g (1, p))) ∧
      ∀ x ∈ R, (∀ p, ‖p.2‖ ≤ ρ → T 0 p ≠ x) → v x = u x := by
  classical
  set S : Set (ℝ × ℂ) := {p | T 0 p ∈ R ∧ ‖p.2‖ ≤ ρ} with hS
  let D : ℝ → ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := fun s p =>
    mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T 0) p (g (s, p))
  have hDu : ∀ s p, g (s, p) = T.coords 0 u p → D s p = u (T 0 p) := fun s p e => by
    simp only [D, e]
    exact T.mfderiv_coords 0 p
  have hDper : ∀ s t w, D s (t + 2 * Real.pi, w) = D s (t, w) := fun s t w => by
    have h := T.mfderiv_add_int_mul 0 t 1 w (g (s, t, w))
    rw [Int.cast_one, one_mul] at h
    simp only [D, hper]
    exact h
  -- the moving vectors as maps from the unit interval
  have hφ : Continuous fun q : S × I => (⟨T 0 q.1, D q.2 q.1⟩ : TangentBundle (𝓡 3) M) :=
    T.continuous_tangent_apply 0 (continuous_subtype_val.comp continuous_fst)
      (hg.comp_continuous (f := fun q : S × I => ((q.2 : ℝ), (q.1 : ℝ × ℂ))) (by fun_prop)
        fun q => ⟨q.2.2, q.1.2⟩)
  let φ : ℝ × ℂ → C(I, TangentBundle (𝓡 3) M) := fun p =>
    if h : p ∈ S then ⟨fun s => ⟨T 0 p, D s p⟩, (hφ.comp (Continuous.prodMk_right (⟨p, h⟩ : S)) :)⟩
    else .const I ⟨T 0 0, (0 : EuclideanSpace ℝ (Fin 3))⟩
  have hφS : ∀ p ∈ S, ∀ s, φ p s = ⟨T 0 p, D s p⟩ := fun p hp s => by simp only [φ, dif_pos hp]; rfl
  have hφc : ContinuousOn φ S := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (ContinuousMap.continuous_of_continuous_uncurry (S.domRestrict φ)
      (hφ.congr fun q => (hφS q.1 q.1.2 q.2).symm))
  obtain ⟨F, hF, hin, hoff⟩ := T.exists_replace ρ (A := R)
    (f := fun x => ContinuousMap.const I (⟨x, u x⟩ : TangentBundle (𝓡 3) M))
    (ContinuousMap.continuous_const'.comp_continuousOn hu.1) (fun _ => φ)
    (fun i => by rw [Subsingleton.elim i 0]; exact hφc)
    (fun i t z => by
      by_cases h : (t, z) ∈ S
      · have h' : (t + 2 * Real.pi, z) ∈ S := ⟨(T.periodic 0 t z).symm ▸ h.1, h.2⟩
        ext s : 1
        rw [hφS _ h, hφS _ h', T.periodic, hDper]
      · have h' : (t + 2 * Real.pi, z) ∉ S := fun h' => h ⟨T.periodic 0 t z ▸ h'.1, h'.2⟩
        simp only [φ, dif_neg h, dif_neg h'])
    (fun i p hp hA => by
      rw [Subsingleton.elim i 0] at hA ⊢
      ext s : 1
      rw [hφS _ ⟨hA, hp.le⟩, hDu s p (hedge s s.2 p hA hp)]
      rfl)
  let H : ℝ → ∀ x : M, TangentSpace (𝓡 3) x := fun t x => (F x (projIcc 0 1 zero_le_one t)).2
  have hFH : ∀ t x (y : EuclideanSpace ℝ (Fin 3)), F x (projIcc 0 1 zero_le_one t) = ⟨x, y⟩ →
      H t x = y := fun t x y h =>
    congrArg (fun z : TangentBundle (𝓡 3) M => (z.2 : EuclideanSpace ℝ (Fin 3))) h
  have hFin : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ S,
      F (T 0 p) (projIcc 0 1 zero_le_one t) = ⟨T 0 p, D t p⟩ := fun t ht p hp => by
    rw [hin 0 p hp.2, hφS p hp, projIcc_of_mem _ ht]
  have hFoff : ∀ t x, (∀ p, ‖p.2‖ ≤ ρ → T 0 p ≠ x) →
      F x (projIcc 0 1 zero_le_one t) = ⟨x, u x⟩ := fun t x hx => by
    rw [hoff x fun i p hp => by rw [Subsingleton.elim i 0]; exact hx p hp]
    rfl
  have hHc : ContinuousOn (fun q : ℝ × M => (⟨q.2, H q.1 q.2⟩ : TangentBundle (𝓡 3) M))
      (Icc 0 1 ×ˢ R) := by
    refine ((continuous_eval (F := C(I, TangentBundle (𝓡 3) M))).comp_continuousOn
      ((hF.comp continuous_snd.continuousOn fun q hq => hq.2).prodMk
        (continuous_projIcc (h := zero_le_one (α := ℝ)) |>.comp continuous_fst).continuousOn)).congr
          fun q hq => ?_
    obtain ⟨y, hy⟩ : ∃ y : EuclideanSpace ℝ (Fin 3),
        F q.2 (projIcc 0 1 zero_le_one q.1) = ⟨q.2, y⟩ := by
      by_cases hx : ∀ p, ‖p.2‖ ≤ ρ → T 0 p ≠ q.2
      · exact ⟨_, hFoff q.1 q.2 hx⟩
      · push Not at hx
        obtain ⟨p, hp, hpq⟩ := hx
        exact ⟨D q.1 p, hpq ▸ hFin q.1 hq.1 p ⟨hpq ▸ hq.2, hp⟩⟩
    exact (congrArg (Bundle.TotalSpace.mk q.2) (hFH _ _ _ hy)).trans hy.symm
  have hHu : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ R,
      (∀ p ∈ S, T 0 p = x → g (t, p) = T.coords 0 u p) → H t x = u x := fun t ht x hx h => by
    by_cases hx' : ∀ p, ‖p.2‖ ≤ ρ → T 0 p ≠ x
    · exact hFH t x _ (hFoff t x hx')
    · push Not at hx'
      obtain ⟨p, hp, rfl⟩ := hx'
      exact (hFH t _ _ (hFin t ht p ⟨hx, hp⟩)).trans (hDu t p (h p ⟨hx, hp⟩ rfl))
  have hout : ∀ t ∈ Icc (0 : ℝ) 1, IsOutwardOn C R (H t) := fun t ht => by
    refine ⟨fun x hx h0 => ?_, fun c hc q hq hx => ?_⟩
    · by_cases hx' : ∀ p, ‖p.2‖ ≤ ρ → T 0 p ≠ x
      · exact hu.2.1 x hx ((hFH t x _ (hFoff t x hx')).symm.trans h0)
      · push Not at hx'
        obtain ⟨p, hp, rfl⟩ := hx'
        exact hne t ht p hx hp (T.mfderiv_injective 0 p
          (((hFH t _ _ (hFin t ht p ⟨hx, hp⟩)).symm.trans h0).trans (map_zero _).symm))
    · rw [hHu t ht _ hx fun p hp e => hbd t ht p hp.1 hp.2 ⟨c, hc, q, hq, e.symm⟩]
      exact hu.2.2 c hc q hq hx
  have h0 : ∀ x ∈ R, H 0 x = u x := fun x hx =>
    hHu 0 ⟨le_rfl, zero_le_one⟩ x hx fun p hp _ => hzero p hp.1 hp.2
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h2 := homologousOn_of_homotopy hHc hout
  exact ⟨H 1, ⟨hu, h2.2.1, fun x hx => (h2.2.2 x hx).imp fun F hF => ⟨hF.1, hF.2.1, fun y hy =>
    ⟨(hF.2.2 y hy).1.trans (h0 y (connectedComponentIn_subset R x hy.1)), (hF.2.2 y hy).2⟩⟩⟩,
    fun p hp hρ => hFH _ _ _ (hFin 1 h1 p ⟨hp, hρ⟩), fun x _ hx => hFH _ _ _ (hFoff 1 x hx)⟩

end Knot.Tube
