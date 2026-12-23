/-
Comparison of the universal bundles of two successive extended symmetry groups.
-/
import Canon.Bridge.Proofs.StableHomotopy.MilnorJoin
import Canon.Lemmas.StableHomotopy.ThomHomotopyEquivalence
import Canon.Lemmas.SymmetryType.JoinRetraction
import Canon.Lemmas.SymmetryType.SphereQuotient

/-!
# The universal bundles of successive extended symmetry groups

For a stabilization with extended symmetry groups `Ĥ_m`, a map of Milnor's joins
`EĤ_{m+1} → EĤ_m` commutes with the action of `Ĥ_m`
(`SymmetryType.Stabilization.exists_joinRetraction`).  It is inverse, up to equivariant homotopy,
to the map induced by `î_m`, which so induces weak equivalences of Thom spectra over the two
joins.
-/

open Matrix Set Topology StiefelThom
open scoped unitInterval

namespace SymmetryType.Stabilization

variable {n : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType n H}
  (T : S.Stabilization) (k : ℕ)

/-- Enlarging the universal bundle along `î_m` is a weak equivalence of the spectra of Thom spaces
of every group that acts through `Ĥ_m`. -/
theorem weakEquivalences_spectrumMap_joinMap {Γ : Type} [Group Γ] (φ : Γ →* T.extendedGroup k)
    (ε : Γ →* ℤˣ) {m : ℕ} (ρ : Γ →* orthogonalGroup (Fin m) ℝ) (c : Bool) (N : ℕ) :
    SequentialSpectrum.weakEquivalences
      (spectrumMap (n := N) (φ := MonoidHom.id Γ) (ρ := ρ) (ρ' := ρ) (fun _ => rfl)
        (f := ReflectionJoin.map ε φ ε ((T.extendedIncl k).comp φ) (T.extendedIncl k))
        (ReflectionJoin.map_smul (ι := MonoidHom.id Γ) (fun _ => rfl) (fun _ => rfl))
        (ReflectionJoin.continuous_map (T.continuous_extendedIncl k)) c) := by
  obtain ⟨r, hr⟩ := T.exists_joinRetraction k
  let ι : C(MilnorJoin.Point (T.extendedGroup k), MilnorJoin.Point (T.extendedGroup (k + 1))) :=
    ⟨MilnorJoin.mapFun (T.extendedIncl k),
      MilnorJoin.continuous_mapFun (T.continuous_extendedIncl k)⟩
  have hι : ∀ g x, ι (g • x) = T.extendedIncl k g • ι x := MilnorJoin.mapFun_smul _
  obtain ⟨h, h0, h1, hh⟩ := MilnorJoin.exists_equivariant_homotopy_id (r.comp ι) univ
    fun g _ x => (congrArg r (hι g x)).trans (hr g (ι x))
  obtain ⟨h', h0', h1', hh'⟩ := MilnorJoin.exists_equivariant_homotopy_id (ι.comp r)
    (range (T.extendedIncl k)) (by
      rintro _ ⟨g, rfl⟩ x
      exact (congrArg ι (hr g x)).trans (hι g (r x)))
  refine weakEquivalences_spectrumMap_of_homotopyInverse ρ
    (f := ReflectionJoin.map ε φ ε ((T.extendedIncl k).comp φ) (T.extendedIncl k))
    (g := fun p => ((r p.1, p.2) : ReflectionJoin ε φ))
    (ReflectionJoin.map_smul (ι := MonoidHom.id Γ) (fun _ => rfl) (fun _ => rfl))
    (ReflectionJoin.continuous_map (T.continuous_extendedIncl k))
    (fun γ p => Prod.ext (hr (φ γ) p.1) rfl)
    ((r.continuous.comp continuous_fst).prodMk continuous_snd)
    (h := fun q => ((h (q.1.1, q.2), q.1.2) : ReflectionJoin ε φ))
    (fun t γ p => Prod.ext (hh (φ γ) (mem_univ _) t p.1) rfl)
    ((h.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
      (continuous_snd.comp continuous_fst))
    (fun p => Prod.ext (h0 p.1) rfl) (fun p => Prod.ext (h1 p.1) rfl)
    (h' := fun q => ((h' (q.1.1, q.2), q.1.2) :
      ReflectionJoin ε ((T.extendedIncl k).comp φ)))
    (fun t γ p => Prod.ext (hh' _ (mem_range_self (φ γ)) t p.1) rfl)
    ((h'.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
      (continuous_snd.comp continuous_fst))
    (fun p => Prod.ext (h0' p.1) rfl) (fun p => Prod.ext (h1' p.1) rfl) c

end SymmetryType.Stabilization
