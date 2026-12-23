import Canon.Lemmas.DerivedGeometry.DGModule.PerfectModules
import Canon.Lemmas.DerivedGeometry.DGModule.TorAmplitude

/-!
# Perfect dg modules of bounded Tor amplitude

A dg module is perfect of Tor amplitude `[a, b]` exactly when it is perfect and a given semifree
resolution of it has this amplitude, so it does not matter which resolution is taken.

## Main results

* `DerivedGeometry.DGModule.isPerfectOfTorAmplitude_iff_of_resolution`;
* `DerivedGeometry.DGModule.isPerfectOfTorAmplitude_iff_of_quasiIso`;
* `DerivedGeometry.DGModule.isPerfectOfTorAmplitude_toDGModule`: finite complexes.
-/

universe u v

open CategoryTheory

namespace DerivedGeometry.DGModule

variable {k : Type v} [CommRing k]

/-- A map homotopic to a quasi-isomorphism is a quasi-isomorphism. -/
theorem IsHomotopicTo.quasiIsomorphisms {A : DGAlgCat.{u} k} {M N : DGModule A} {f g : M ⟶ N}
    (h : IsHomotopicTo f g) (hg : quasiIsomorphisms A g) : quasiIsomorphisms A f := by
  have hfg {n : ℤ} {x : M.carrier} (hx : x ∈ M.cycles n) :
      f.toLinearMap x - g.toLinearMap x ∈ N.boundaries n := by
    obtain ⟨s, hs, e⟩ := h
    refine ⟨s x, by simpa using hs.1 hx.1, ?_⟩
    have e' := DFunLike.congr_fun e x
    rw [homD_apply, show M.d x = 0 from hx.2, map_zero, smul_zero, sub_zero] at e'
    exact e'
  refine fun n => ⟨fun y hy => ?_, fun x hx hb => (hg n).2 x hx ?_⟩
  · obtain ⟨x, hx, e⟩ := (hg n).1 y hy
    exact ⟨x, hx, by simpa using add_mem (hfg hx) e⟩
  · simpa using sub_mem hb (hfg hx)

variable {R : CommDGAlgCat.{u} k} {M N : DGModule R.obj} {F : SemifreeModule R.obj} {a b : ℤ}

/-- A dg module is perfect of Tor amplitude `[a, b]` if and only if it is perfect and a given
semifree resolution of it has Tor amplitude `[a, b]`. -/
theorem isPerfectOfTorAmplitude_iff_of_resolution {p : F.toDGModule ⟶ M}
    (hp : quasiIsomorphisms R.obj p) :
    M.IsPerfectOfTorAmplitude a b ↔ M.IsPerfect ∧ F.HasTorAmplitude a b := by
  refine ⟨fun ⟨Q, hQ, hr, hT⟩ => ⟨⟨Q, hQ, hr⟩, ?_⟩, fun ⟨h, hT⟩ =>
    ⟨F, isSemifreeResolution_iff.2 ⟨p, hp⟩, (isPerfect_iff_of_resolution hp).1 h, hT⟩⟩
  obtain ⟨q, hq⟩ := isSemifreeResolution_iff.1 hQ
  obtain ⟨g, hg⟩ := exists_comp_isHomotopicTo hq p
  exact (SemifreeModule.hasTorAmplitude_iff_of_quasiIso g
    ((quasiIsomorphisms R.obj).of_postcomp g q hq (hg.quasiIsomorphisms hp))).2 hT

/-- Quasi-isomorphic modules are perfect of the same Tor amplitudes. -/
theorem isPerfectOfTorAmplitude_iff_of_quasiIso {f : M ⟶ N} (hf : quasiIsomorphisms R.obj f) :
    M.IsPerfectOfTorAmplitude a b ↔ N.IsPerfectOfTorAmplitude a b := by
  obtain ⟨F, p, hp⟩ := exists_resolution M
  rw [isPerfectOfTorAmplitude_iff_of_resolution hp, isPerfect_iff_of_quasiIso hf,
    isPerfectOfTorAmplitude_iff_of_resolution
      ((quasiIsomorphisms R.obj).comp_mem p f hp hf)]

/-- A finite complex of free modules is perfect of the Tor amplitudes that it has. -/
theorem isPerfectOfTorAmplitude_toDGModule [Finite F.basis] :
    F.toDGModule.IsPerfectOfTorAmplitude a b ↔ F.HasTorAmplitude a b := by
  have h1 : quasiIsomorphisms R.obj (𝟙 F.toDGModule) := fun n =>
    ⟨fun y hy => ⟨y, hy, by simp [zero_mem]⟩, fun _ _ h => h⟩
  rw [isPerfectOfTorAmplitude_iff_of_resolution h1, isPerfect_iff_of_resolution h1]
  exact and_iff_right F.isRetractOfFinite

end DerivedGeometry.DGModule
