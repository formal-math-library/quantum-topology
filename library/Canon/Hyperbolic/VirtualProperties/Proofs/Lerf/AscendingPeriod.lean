/-
The union over a periodic side in a 3-manifold group is finitely generated.
-/
import Canon.Hyperbolic.VirtualProperties.Proofs.Lerf.AscendingSurface
import Canon.Lemmas.LowDimensionalTopology.Lerf.Periodic

/-!
# The kernel over a periodic side is a surface group

When the subgroup `⟨U, k⟩` of a periodic side is the group of a closed orientable 3-manifold and
the surface subgroups of the ambient group are co-Hopfian, the union of the conjugates of a
finitely generated `U` by the powers of `k` is `U` itself.

## Main results

* `LowDimensionalTopology.IsPeriodicSide.ascendingUnion_eq_of_manifold`
* `LowDimensionalTopology.IsPeriodicSide.fg_ascendingUnion_of_manifold`
-/

open Function
open scoped Manifold ContDiff
open Canon

namespace LowDimensionalTopology.IsPeriodicSide

/-- An endomorphism that is injective is onto when this holds for an isomorphic group. -/
private theorem surjective_of_injective_congr {A B : Type*} [Group A] [Group B] (e : A ≃* B)
    (h : ∀ f : B →* B, Injective f → Surjective f) (f : A →* A) (hf : Injective f) :
    Surjective f := fun a => by
  obtain ⟨b, hb⟩ := h (e.toMonoidHom.comp (f.comp e.symm.toMonoidHom))
    (e.injective.comp (hf.comp e.symm.injective)) (e a)
  exact ⟨e.symm b, e.injective hb⟩

variable {K : Type} [Group K] {S : Finset K} {U : Subgroup K} {k : K} {E : Set K}

/-- **The kernel over a periodic side.**  In a 3-manifold group the union of the conjugates of the
finitely generated group of a periodic side is that group. -/
theorem ascendingUnion_eq_of_manifold (P : IsPeriodicSide S U k E) (hU : U.FG) {M : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (hor : IsOrientableManifold 3 M) (hbd : manifoldBoundary 3 M = ∅) {x₀ : M}
    (e : periodGroup U k ≃* FundamentalGroup M x₀)
    (hco : ∀ (g : ℕ) (V : Subgroup K),
      Nonempty (V ≃* PresentedGroup {SurfaceWord.orientableWord g}) →
        ∀ f : V →* V, Injective f → Surjective f) :
    ascendingUnion P.conj_mem = U := by
  obtain ⟨f, hfk, hker⟩ := P.exists_character
  let J := periodGroup U k
  have hUJ : U ≤ J := fun u hu => Subgroup.subset_closure (Or.inl hu)
  let k' : J := ⟨k, Subgroup.subset_closure (Or.inr rfl)⟩
  let φ : FundamentalGroup M x₀ →* Multiplicative ℤ := f.comp e.symm.toMonoidHom
  let ι : FundamentalGroup M x₀ →* K := J.subtype.comp e.symm.toMonoidHom
  have hι : Injective ι := J.subtype_injective.comp e.symm.injective
  have hιe : ∀ j : J, ι (e j) = j := fun j => by simp [ι]
  have hφe : ∀ j : J, φ (e j) = f j := fun j => by simp [φ]
  have hιt : ι (e k')⁻¹ = k⁻¹ := by rw [map_inv, hιe]
  have hkerι : ∀ x, x ∈ φ.ker ↔ ι x ∈ ascendingUnion P.conj_mem := fun x => by
    rw [← hker]
    constructor
    · exact fun hx => ⟨e.symm x, hx, rfl⟩
    · rintro ⟨j, hj, hje⟩
      rwa [show x = e j from hι (by rw [hιe]; exact hje.symm), MonoidHom.mem_ker, hφe]
  have hrange : ∀ u ∈ U, ∃ x, ι x = u := fun u hu => ⟨e ⟨u, hUJ hu⟩, hιe _⟩
  -- the transported subgroup
  have hWfg : (U.comap ι).FG := by
    have hmap : (U.comap ι).map ι = U := Subgroup.map_comap_eq_self fun u hu => hrange u hu
    have := (Group.fg_iff_subgroup_fg _).2 (show ((U.comap ι).map ι).FG by rw [hmap]; exact hU)
    refine (Group.fg_iff_subgroup_fg _).1 (Group.fg_of_surjective
      (f := ((U.comap ι).equivMapOfInjective ι hι).symm.toMonoidHom) ?_)
    exact ((U.comap ι).equivMapOfInjective ι hι).symm.surjective
  obtain ⟨hW, -⟩ := eq_ker_of_conj_le hor hbd (φ := φ) (W := U.comap ι) hWfg
    (fun x hx => (hkerι x).2 (le_ascendingUnion _ hx)) (t := (e k')⁻¹)
    (by
      rw [map_inv, hφe, hfk]
      decide)
    (fun w hw => by
      rw [Subgroup.mem_comap, map_mul, map_mul, map_inv ι ((e k')⁻¹), hιt, inv_inv]
      exact P.conj_mem _ hw)
    (fun x hx => by
      obtain ⟨i, hi⟩ := (hkerι x).1 hx
      refine ⟨i, ?_⟩
      rw [Subgroup.mem_comap, map_mul, map_mul, map_inv ι (((e k')⁻¹) ^ i), map_pow, hιt]
      simpa [inv_pow] using hi)
    (fun g V hV f' hf' => by
      obtain ⟨eV⟩ := hV
      exact surjective_of_injective_congr (V.equivMapOfInjective ι hι)
        (hco g _ ⟨((V.equivMapOfInjective ι hι).symm).trans eV⟩) f' hf')
  refine le_antisymm (fun u hu => ?_) (le_ascendingUnion _)
  obtain ⟨x, rfl⟩ : ∃ x, ι x = u := ⟨e ⟨u, ascendingUnion_le _ hu⟩, hιe _⟩
  exact (hW ▸ (hkerι x).2 hu : x ∈ U.comap ι)

/-- The union over a periodic side in a 3-manifold group is finitely generated. -/
theorem fg_ascendingUnion_of_manifold (P : IsPeriodicSide S U k E) (hU : U.FG) {M : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (hor : IsOrientableManifold 3 M) (hbd : manifoldBoundary 3 M = ∅) {x₀ : M}
    (e : periodGroup U k ≃* FundamentalGroup M x₀)
    (hco : ∀ (g : ℕ) (V : Subgroup K),
      Nonempty (V ≃* PresentedGroup {SurfaceWord.orientableWord g}) →
        ∀ f : V →* V, Injective f → Surjective f) :
    (ascendingUnion P.conj_mem).FG :=
  (P.ascendingUnion_eq_of_manifold hU hor hbd e hco).symm ▸ hU

end LowDimensionalTopology.IsPeriodicSide
