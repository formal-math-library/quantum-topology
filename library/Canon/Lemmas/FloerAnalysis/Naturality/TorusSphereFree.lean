/-
The torus of two angles has no sphere of the positive class.
-/
import Canon.FloerAnalysis.Naturality.Vertex
import Canon.Lemmas.HeegaardFloer.ClassMultiplicity
import Canon.Lemmas.HeegaardFloer.TorusSphereMaps

/-!
# The torus is sphere-free

A continuous sphere in the first symmetric product of the torus of two angles lifts to the plane,
so its two halves are homotopic relative to their common boundary.  Its multiplicity at a point
off one half is then zero.  So no structure has a holomorphic sphere of the positive class, and
every set of structures is sphere-free.

## Main results

* `FloerAnalysis.TorusSpheres.not_isUnitSphere`: no pair of maps is such a sphere.
* `FloerAnalysis.TorusSpheres.isSphereFree`: every set of fields is sphere-free.
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Metric HeegaardFloer

noncomputable section

namespace FloerAnalysis.TorusSpheres

/-- The first symmetric product of the torus of two angles. -/
abbrev SymT : Type := SymmetricProductSpace AngleTorus 1

/-- The point of the symmetric product with angles the parts of `w`. -/
def cover : C(ℂ, SymT) :=
  ⟨fun w => SymmetricProductSpace.mk fun _ => AngleTorus.proj w,
    SymmetricProductSpace.isQuotientMap_mk.continuous.comp
      (continuous_pi fun _ => AngleTorus.continuous_proj)⟩

theorem cover_eq_iff {w w' : ℂ} :
    cover w = cover w' ↔ Circle.exp (w - w').re = 1 ∧ Circle.exp (w - w').im = 1 := by
  have : cover w = cover w' ↔
      Circle.exp w.re = Circle.exp w'.re ∧ Circle.exp w.im = Circle.exp w'.im :=
    ⟨fun h => Prod.ext_iff.1 (congrFun (TorusModel.mk_injective h) 0),
      fun h => congrArg SymmetricProductSpace.mk (funext fun _ => Prod.ext h.1 h.2)⟩
  rw [this, Complex.sub_re, Complex.sub_im, Circle.exp_sub, Circle.exp_sub, div_eq_one,
    div_eq_one]

/-- A map of the plane to the symmetric product of the torus lifts to the plane. -/
theorem exists_lift (u : C(ℂ, SymT)) : ∃ θ : C(ℂ, ℂ), ∀ z, cover (θ z) = u z := by
  let f : C(ℂ, AngleTorus) := ⟨fun z => TorusModel.symmDiffeomorph.symm (u z) 0,
    (continuous_apply 0).comp (TorusModel.symmDiffeomorph.symm.continuous.comp u.continuous)⟩
  obtain ⟨θ₁, ⟨-, h₁⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨fun z => (f z).1, AngleTorus.continuous_fst.comp f.continuous⟩ 0
    (((f 0).1 : ℂ).arg) (Circle.exp_arg _)
  obtain ⟨θ₂, ⟨-, h₂⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨fun z => (f z).2, AngleTorus.continuous_snd.comp f.continuous⟩ 0
    (((f 0).2 : ℂ).arg) (Circle.exp_arg _)
  refine ⟨⟨fun z => (θ₁ z : ℂ) + (θ₂ z : ℂ) * Complex.I, by fun_prop⟩, fun z => ?_⟩
  show SymmetricProductSpace.mk
    (fun _ : Fin 1 => AngleTorus.proj ((θ₁ z : ℂ) + (θ₂ z : ℂ) * Complex.I)) = u z
  have e : AngleTorus.proj ((θ₁ z : ℂ) + (θ₂ z : ℂ) * Complex.I) = f z := by
    show AngleTorus.mk (Circle.exp _) (Circle.exp _) = f z
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      sub_zero, add_zero, zero_add]
    exact Prod.ext (congrFun h₁ z) (congrFun h₂ z)
  rw [show (fun _ : Fin 1 => AngleTorus.proj ((θ₁ z : ℂ) + (θ₂ z : ℂ) * Complex.I)) =
      TorusModel.symmDiffeomorph.symm (u z) from funext fun i => by
        rw [e, Subsingleton.elim i 0]; rfl]
  rw [← TorusModel.symmDiffeomorph_apply]
  exact TorusModel.symmDiffeomorph.apply_symm_apply (u z)

/-- A sphere in the torus has multiplicity zero at a point off one of its halves. -/
theorem eq_zero_of_hasMultiplicity {z : AngleTorus} {u v : C(ℂ, SymT)}
    (huv : ∀ ζ : ℂ, ζ ≠ 0 → u ζ = v ζ⁻¹)
    (hz : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → ∀ p, SymmetricProductSpace.mk p = u ζ → ∀ k, p k ≠ z) {n : ℤ}
    (hn : HasMultiplicity SymmetricProductSpace.mk z (v.restrict (closedBall (0 : ℂ) 1)) n) :
    n = 0 := by
  let conjMap : C(ℂ, ℂ) := ⟨fun ζ => conj ζ, Complex.continuous_conj⟩
  obtain ⟨θu, hθu⟩ := exists_lift (u.comp conjMap)
  obtain ⟨θv, hθv⟩ := exists_lift v
  have hcirc : ∀ ζ : ℂ, ‖ζ‖ = 1 → v ζ = u (conj ζ) := fun ζ hζ => by
    have h0 : ζ ≠ 0 := fun h => by simp [h] at hζ
    rw [huv _ (by simpa using h0), ← Complex.inv_eq_conj hζ, inv_inv]
  have hconn : IsConnected (sphere (0 : ℂ) 1) :=
    isConnected_sphere (by simp) 0 zero_le_one
  have : PreconnectedSpace (sphere (0 : ℂ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 hconn.isPreconnected
  let δ : C(sphere (0 : ℂ) 1, ℂ) :=
    ⟨fun ζ => θv ζ.1 - θu ζ.1, (θv.continuous.comp continuous_subtype_val).sub
      (θu.continuous.comp continuous_subtype_val)⟩
  have hδ : ∀ ζ, Circle.exp (δ ζ).re = 1 ∧ Circle.exp (δ ζ).im = 1 := fun ζ =>
    cover_eq_iff.1 (((hθv _).trans (hcirc _ (mem_sphere_zero_iff_norm.1 ζ.2))).trans
      (hθu _).symm)
  let one : sphere (0 : ℂ) 1 := ⟨1, by simp⟩
  set c := δ one with hc
  have hconst : ∀ ζ, δ ζ = c := fun ζ => Complex.ext
    (Circle.isCoveringMap_exp.const_of_comp (g := fun ζ => (δ ζ).re)
      (Complex.continuous_re.comp δ.continuous) (fun a b => (hδ a).1.trans (hδ b).1.symm) ζ one)
    (Circle.isCoveringMap_exp.const_of_comp (g := fun ζ => (δ ζ).im)
      (Complex.continuous_im.comp δ.continuous) (fun a b => (hδ a).2.trans (hδ b).2.symm) ζ one)
  let H : C(unitInterval × closedBall (0 : ℂ) 1, SymT) :=
    cover.comp ⟨fun a => (1 - (a.1.1 : ℂ)) * θv a.2.1 + (a.1.1 : ℂ) * (θu a.2.1 + c), by fun_prop⟩
  let w : C(closedBall (0 : ℂ) 1, SymT) := (u.comp conjMap).restrict (closedBall (0 : ℂ) 1)
  have hbd : ∀ (t : unitInterval) (ζ : closedBall (0 : ℂ) 1), ‖(ζ : ℂ)‖ = 1 →
      H (t, ζ) = v ζ.1 := fun t ζ hζ => by
    show cover ((1 - (t.1 : ℂ)) * θv ζ.1 + (t.1 : ℂ) * (θu ζ.1 + c)) = _
    have h : θv ζ.1 - θu ζ.1 = c := hconst ⟨ζ.1, mem_sphere_zero_iff_norm.2 hζ⟩
    rw [← hθv ζ.1, show θu ζ.1 + c = θv ζ.1 by linear_combination -h]
    congr 1
    ring
  let P : Fin 1 → Set AngleTorus := fun _ => {z}ᶜ
  have hoff : ∀ ζ : ℂ, ‖ζ‖ = 1 → v ζ ∈ torus.model SymmetricProductSpace.mk P := fun ζ hζ => by
    obtain ⟨p, hp⟩ := SymmetricProductSpace.mk_surjective (v ζ)
    exact ⟨p, fun k => hz _ (by simp [hζ]) p (hp.trans (hcirc ζ hζ)) k, hp⟩
  have hwd : ∀ t : unitInterval, IsWhitneyDisk (torus.model SymmetricProductSpace.mk P)
      (torus.model SymmetricProductSpace.mk P) (v (-Complex.I)) (v Complex.I)
      ⟨fun ζ => H (t, ζ), by fun_prop⟩ := fun t =>
    ⟨fun ζ hζ => (hbd t ζ (by simp [hζ])).trans (congrArg v hζ),
      fun ζ hζ => (hbd t ζ (by simp [hζ])).trans (congrArg v hζ),
      fun ζ h1 _ => (hbd t ζ h1).symm ▸ hoff ζ.1 h1,
      fun ζ h1 _ => (hbd t ζ h1).symm ▸ hoff ζ.1 h1⟩
  have hw : HasMultiplicity SymmetricProductSpace.mk z w 0 := by
    refine ⟨∅, 0, fun ζ hζ => ⟨?_, fun h => absurd h (Finset.notMem_empty ζ)⟩,
      fun ζ h => absurd h (Finset.notMem_empty ζ), by simp⟩
    rintro ⟨p, hp, k, hk⟩
    refine absurd hk (hz (conj ζ) (by simpa using hζ) p (hp.trans ?_) k)
    rw [diskExtension, dif_pos hζ]
    rfl
  refine ClassMultiplicity.hasMultiplicity_eq_of_homotopicWith
    SymmetricProductSpace.isQuotientMap_mk SymmetricProductSpace.mk_eq_mk_iff
    (a := P) (b := P) (fun k h => h rfl) (fun k h => h rfl) (x := v (-Complex.I))
    (y := v Complex.I) ⟨⟨⟨H, fun ζ => ?_, fun ζ => ?_⟩, hwd⟩⟩ hn hw
  · show cover ((1 - ((0 : ℝ) : ℂ)) * θv ζ.1 + ((0 : ℝ) : ℂ) * (θu ζ.1 + c)) = v ζ.1
    simp [hθv]
  · show cover ((1 - ((1 : ℝ) : ℂ)) * θv ζ.1 + ((1 : ℝ) : ℂ) * (θu ζ.1 + c)) = u (conj ζ.1)
    refine (cover_eq_iff.2 ?_).trans (hθu ζ.1)
    simpa using hδ one

/-- **The torus has no sphere of the positive class**, for any field of endomorphisms. -/
theorem not_isUnitSphere (z : AngleTorus) (F : EndomorphismField 𝓘(ℝ, Fin 1 → ℂ) SymT)
    (u v : C(ℂ, SymT)) : ¬ GenericPaths.IsUnitSphere SymmetricProductSpace.mk z F u v :=
  fun ⟨_, _, U, V, hUV, _, _, hz, hn⟩ =>
    one_ne_zero (eq_zero_of_hasMultiplicity (u := U.curry 1) (v := V.curry 1) (hUV 1) hz hn)

/-- Every set of fields on the symmetric product of the torus is sphere-free. -/
theorem isSphereFree (a b : Fin 1 → Set AngleTorus) (z : AngleTorus)
    (U : Set (EndomorphismField 𝓘(ℝ, Fin 1 → ℂ) SymT)) :
    GenericPaths.IsSphereFree SymmetricProductSpace.mk a b z U :=
  fun F _ u v h => absurd h (not_isUnitSphere z F u v)

end FloerAnalysis.TorusSpheres
