/-
The index of a holomorphic current depends on its relative class.
-/
import Canon.Lemmas.EmbeddedContact.Index.Unique
import Canon.Lemmas.EmbeddedContact.IndexLimits.Additivity
import Canon.Lemmas.EmbeddedContact.SurfaceClass.ChernNumber
import Canon.Lemmas.EmbeddedContact.SurfaceClass.Invariance

/-!
# The index of a relative class

Hutchings (*An index inequality for embedded pseudoholomorphic curves in symplectizations*, §2)
defines the index of a relative class by `c_τ` and `Q_τ` of one surface that represents it.  Such a
surface gives the index of a holomorphic current of this class.

## Main results

* `EmbeddedContact.HasFamilyIndex.eq_of_hasFamilyClass`: families of surfaces.
* `EmbeddedContact.Parametrises.hasECHIndex_iff`: holomorphic currents.
-/

open Manifold3 Set
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {ψ ψ' : (x : M) → TangentSpace (𝓡 3) x} {p m : Set M →₀ ℕ} {v : Parametrisation M}

/-- **The index of a family of surfaces** is that of one surface with the same class. -/
theorem HasFamilyIndex.eq_of_hasFamilyClass {K : Type*} [Fintype K] {u : K → Parametrisation M}
    {d : K → ℕ} {I I' : ℤ} (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (hJ : IsCompatibleStructure α J)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hu : HasFamilyEnds α u d p m) (hd : ∀ k, d k ≠ 0) (hv : v.HasEnds α p m)
    (hc : HasFamilyClass (⋃ C ∈ p.support ∪ m.support, C) v u d)
    (h : HasFamilyIndex α J ψ u d p m I)
    (h' : HasFamilyIndex α J ψ' (fun _ : Unit => v) (fun _ => 1) p m I') : I = I' := by
  obtain ⟨ψ₀, hψ, hψα, hψC⟩ := exists_isFrameOn_reebOrbits hα hn
  have hv' : HasFamilyEnds α (fun _ : Unit => v) (fun _ => 1) p m :=
    ⟨fun _ => p, fun _ => m, fun _ => hv, by simp, by simp⟩
  obtain ⟨n, hn₀⟩ := exists_forall_hasOrbitIndex hα hn hJ hψ hψC
  have hA (C) (hC : C ∈ p.support ∪ m.support) : C ∈ reebOrbits α :=
    (Finset.mem_union.1 hC).elim (hv.isOrbitSet.1 C) (hv.isOrbitSet.2 C)
  have hidx (C) (hC : C ∈ p.support ∪ m.support) (k) (hk : k ∈ Finset.Icc 1 (max (p C) (m C))) :
      HasOrbitIndex α J ψ₀ C k (n C k) := hn₀ C (hA C hC) k (Finset.mem_Icc.1 hk).1
  obtain ⟨c, q, -, hcu, hq, -⟩ := h.of_isFrameOn hα hn hJ he hψ hψα hψC hu
  obtain ⟨c', q', -, hcv, hq', -⟩ := h'.of_isFrameOn hα hn hJ he hψ hψα hψC hv'
  -- the intersections with the cylinders over the orbits
  choose γ T hγ hγC using fun C : ↥(reebOrbits α) => C.2
  have hcyl {w : Parametrisation M} (hw : IsFramedSurface α ψ₀ w) (C : Set M) : ∃ x : ℤ,
      ∀ hC : C ∈ reebOrbits α,
        HasRelativeIntersection α ψ₀ w (orbitCylinder (γ ⟨C, hC⟩) (T ⟨C, hC⟩)) x := by
    by_cases hC : C ∈ reebOrbits α
    · obtain ⟨x, hx⟩ := exists_hasRelativeIntersection hα he hψ hw
        ((isCurve_orbitCylinder hα hJ (hγ ⟨C, hC⟩)).1.isFramedSurface hψ hψC)
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h => absurd h hC⟩
  choose x hx using fun k => hcyl (hcu k).1
  choose y hy using hcyl (hcv ()).1
  have hxy (C : Set M) (hC : C ∈ reebOrbits α) : y C = ∑ k, d k * x k C :=
    (hy C hC).eq_sum_of_hasFamilyClass hα hJ he (hγ ⟨C, hC⟩) (fun k => hx k C hC) hA hc
  have h1 := sum_relativeIntersection_eq hα hJ he hψ hu hu hq
    (fun k C hC => ⟨_, _, hγ ⟨C, hC⟩, hγC ⟨C, hC⟩, hx k C hC⟩)
    (fun k C hC => ⟨_, _, hγ ⟨C, hC⟩, hγC ⟨C, hC⟩, hx k C hC⟩)
  have h2 := sum_relativeIntersection_eq hα hJ he hψ hv' hv' hq'
    (fun _ C hC => ⟨_, _, hγ ⟨C, hC⟩, hγC ⟨C, hC⟩, hy C hC⟩)
    (fun _ C hC => ⟨_, _, hγ ⟨C, hC⟩, hγC ⟨C, hC⟩, hy C hC⟩)
  have h3 (r : Set M →₀ ℕ) (hr : IsOrbitSet α r) :
      (r.sum fun C a => (a : ℤ) * ∑ _k : Unit, ((1 : ℕ) : ℤ) * y C) =
        r.sum fun C a => (a : ℤ) * ∑ k, (d k : ℤ) * x k C :=
    Finsupp.sum_congr fun C hC => by simp [hxy C (hr C hC)]
  have h4 : c' () = ∑ k, d k * c k := by
    obtain ⟨P, N, hPN, rfl, rfl⟩ := id hu
    have hs (r : K → Set M →₀ ℕ) (k : K) : (r k).support ⊆ (∑ k, d k • r k).support :=
      fun C hC => by
        rw [Finsupp.mem_support_iff, Finsupp.finsetSum_apply, Ne, Finset.sum_eq_zero_iff]
        exact fun h => mul_ne_zero (hd k) (Finsupp.mem_support_iff.1 hC) (h k (Finset.mem_univ k))
    exact hc.relativeChernNumber_eq hα he hA hv hPN
      (fun k => Finset.union_subset_union (hs P k) (hs N k)) (hcv ()) hcu
  rw [HasFamilyIndex.unique hα hJ he hu ⟨c, q, n, hcu, hq, hidx, rfl⟩ h,
    HasFamilyIndex.unique hα hJ he hv' ⟨c', q', n, hcv, hq', hidx, rfl⟩ h', indexValue, indexValue,
    h1, h2, h3 m hv.isOrbitSet.2, h3 p hv.isOrbitSet.1]
  simp [h4]

/-- **The index of a holomorphic current** is the number `c_τ + Q_τ + CZ^I_τ` of its relative class,
computed with any surface `v` of this class. -/
theorem Parametrises.hasECHIndex_iff {𝒞 : Set (ℝ × M) →₀ ℕ} {u : ↥𝒞.support → Parametrisation M}
    {c q : ℤ} {n : Set M → ℕ → ℤ} (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (hJ : IsCompatibleStructure α J)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hu : Parametrises α J p m 𝒞 u) (hv : v.HasEnds α p m)
    (hc : HasFamilyClass (⋃ C ∈ p.support ∪ m.support, C) v u fun k => 𝒞 (k : Set (ℝ × M)))
    (hcv : HasRelativeChernNumber α ψ v c) (hq : HasRelativeIntersection α ψ v v q)
    (hidx : ∀ C ∈ p.support ∪ m.support, ∀ k ∈ Finset.Icc 1 (max (p C) (m C)),
      HasOrbitIndex α J ψ C k (n C k)) {I : ℤ} :
    HasECHIndex α J p m 𝒞 I ↔ I = c + q + (coverSum n p - coverSum n m) := by
  have h1 : HasFamilyIndex α J ψ (fun _ : Unit => v) (fun _ => 1) p m
      (c + q + (coverSum n p - coverSum n m)) :=
    ⟨fun _ => c, fun _ _ => q, n, fun _ => hcv, fun _ _ => hq, hidx, by simp [indexValue]⟩
  obtain ⟨I₀, h2, h3⟩ := existsUnique_hasECHIndex hα hn hJ he ⟨u, hu⟩
  have h4 {I : ℤ} (h : HasECHIndex α J p m 𝒞 I) : I = c + q + (coverSum n p - coverSum n m) := by
    obtain ⟨-, ψ', -, -, u', hu', hI⟩ := h
    choose φ hφ using fun i => exists_isReparametrisation hα hJ (hu'.isCurve i) (hu.isCurve i)
      ((hu'.image_eq i).trans (hu.image_eq i).symm)
    exact HasFamilyIndex.eq_of_hasFamilyClass hα hn hJ he hu.exists_ends
      (fun k => Finsupp.mem_support_iff.1 k.2) hv hc
        (HasFamilyIndex.of_isReparametrisation hφ (fun i => (hu.isCurve i).2.2.2.1) hI) h1
  exact ⟨h4, fun h => h ▸ h4 h2 ▸ h2⟩

end EmbeddedContact
