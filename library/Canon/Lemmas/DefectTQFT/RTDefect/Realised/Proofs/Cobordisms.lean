/-
Every class of decorated bordisms is that of a defect cobordism.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.Realised.Bordisms
import Canon.Lemmas.DefectTQFT.RTDefect.Realised.ChangedEnds
import Canon.Lemmas.DefectTQFT.RTDefect.Realised.EndSurfaces
import Canon.Lemmas.DefectTQFT.RTDefect.Realised.Proofs.SmoothTriangulation
import Canon.Lemmas.FurtherTheory.PointDefects.SubdividedPieces
import Canon.Lemmas.FurtherTheory.RTDefect.Category.Unions
import Canon.Lemmas.Triangulation.LinearSubdivision

/-!
# Decorated bordisms are smooth

Every morphism of the defect bordism category between the complexes of two defect surfaces is the
class of a defect cobordism between them.

## Main results

* `DefectTQFT.RTDefect.exists_toHom_eq`.
-/

open DefectTQFT.StratifiedComplex FurtherTheory FurtherTheory.PointDefects FurtherTheory.RTDefect
open FieldTheoryResults.RTDefect (surfaceSpace)
open scoped Manifold ContDiff

universe u

namespace DefectTQFT

/-- A subdivision of a complex on which a continuous selection of affine maps is linear. -/
theorem StratifiedComplex.exists_iso_of_selection {n c : ℕ} {L : Fin (n + 1) → Type u}
    (P : StratifiedComplex L c) {m : ℕ} {f : P.Space → Fin m → ℝ} (hf : Continuous f)
    {A : Set ((ℕ → ℝ) →ᵃ[ℝ] (Fin m → ℝ))} (hA : A.Finite) (hfA : ∀ z, ∃ a ∈ A, f z = a z.1) :
    ∃ (R : StratifiedComplex L c) (g : ℕ → ℕ → ℝ) (C : Iso R P) (F : ℕ → Fin m → ℝ),
      IsLinearChart R P g C.toHomeomorph ∧
        ∀ x, f (C.toHomeomorph x) = ∑ i ∈ R.vertexFinset, x.1 i • F i := by
  classical
  let e : (Fin m → ℝ) →ₗ[ℝ] (ℕ → ℝ) := Function.ExtendByZero.linearMap ℝ Fin.val
  have he : Function.Injective e := fun w w' h => funext fun i => by
    simpa [e, Fin.val_injective.extend_apply] using congrFun h i.1
  obtain ⟨R, g, C, hC, hlab, hmem, hlin, htop⟩ := exists_linear_subdivision P (fun z => e (f z))
    (e.continuous_of_finiteDimensional.comp hf) (Finset.range m) (fun z k hk =>
      Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => hk (Finset.mem_range.2 (hi ▸ i.2)))
    (hA.toFinset.image fun a => e.toAffineMap.comp a) fun z => by
      obtain ⟨a, ha, h⟩ := hfA z
      exact ⟨_, Finset.mem_image_of_mem _ (hA.mem_toFinset.2 ha), congrArg e h⟩
  have H : IsLinearChart R P g C := ⟨hC, hlab, fun s t k hs ht hsT _ hsupp _ => by
    obtain ⟨V, hV, -, -, hVne, hsgn⟩ := htop s k hs hsT
    obtain rfl : V = t := Finset.eq_of_subset_of_card_le (fun l hl => by
      by_contra hlt
      obtain ⟨j, hj⟩ := hVne l hl
      exact hj (hsupp j l hlt)) (by omega)
    exact hsgn⟩
  obtain ⟨E, hE⟩ := exists_iso_of_isLinearChart H
  obtain rfl : E.toHomeomorph = C := Homeomorph.ext hE
  refine ⟨R, g, E, fun i => if h : g i ∈ P.points then f ⟨g i, h⟩ else 0, H, fun x => he ?_⟩
  rw [← Finset.sum_subset (Finset.filter_subset _ _ : R.support x.1 ⊆ R.vertexFinset) fun i _ hi =>
    by rw [eq_zero_of_support_subset x subset_rfl hi, zero_smul], map_sum]
  simp only [map_smul]
  refine hlin _ x.2.2.2.1 x subset_rfl _ fun i hi z hz => ?_
  rw [dif_pos (hz ▸ z.2)]
  exact congrArg (fun z => e (f z)) (Subtype.ext hz)

namespace RTDefect

variable {D : DefectData.{u} 3}

/-- **Decorated bordisms are smooth.**  Every morphism of the defect bordism category between the
complexes of two defect surfaces is the class of a defect cobordism between them. -/
theorem exists_toHom_eq {S K : DefectSurface D} (f : S.shape ⟶ K.shape) :
    ∃ M : DefectCobordism S K, M.shape.toHom = f := by
  obtain ⟨W, rfl⟩ := Quotient.exists_rep f
  obtain ⟨b, r, hin, hout, hb⟩ := exists_endSurfaces W
  obtain ⟨_, _, c, T, θ, A, hc, hci, hc0, hT, hθ, hA, hθA⟩ := W.exists_smoothTriangulation
    (isOfClass_sum S.isRealisation.1 K.isRealisation.1) b hb
  obtain ⟨R, g, C, F, hC, hF⟩ := W.complex.exists_iso_of_selection
    (f := fun z => (T.toHomeomorph.symm (θ z)).1)
    (continuous_subtype_val.comp (T.toHomeomorph.symm.continuous.comp θ.continuous)) hA hθA
  obtain ⟨M', N', P', a, a', hP⟩ := exists_isSubdivision W hC
  obtain ⟨rfl, -, hi, ho⟩ := id hP
  obtain ⟨g₁, hg₁⟩ := hi.exists_evalAt hC.eval (marks_in P'.hasEnds) (marks_in W.hasEnds)
  obtain ⟨g₂, hg₂⟩ := ho.exists_evalAt hC.eval (marks_out P'.hasEnds) (marks_out W.hasEnds)
  obtain ⟨T₁, v₁, h₁, hS⟩ := exists_isRealisation_of_linear S.isRealisation rfl a hg₁
  obtain ⟨T₂, v₂, h₂, hK⟩ := exists_isRealisation_of_linear K.isRealisation rfl a' hg₂
  obtain ⟨m, L, v, φ, hv, hV, hL, hφ⟩ := exists_spaceComplex P'.complex
  let ψ : L.stdRealization ≃ₜ W.complex.Space := φ.symm.trans (C.toHomeomorph.trans θ)
  have hΦ : ∀ z, (T.toHomeomorph.symm (ψ z)).1 =
      (Fintype.linearCombination ℝ fun i => F (v i)).toContinuousLinearMap z.1 := fun z => by
    refine (hF (φ.symm z)).trans ?_
    rw [← hV, Finset.sum_image fun _ _ _ _ h => hv.injective h]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans
      (Fintype.linearCombination_apply ℝ _ _).symm
    rw [← hφ, φ.apply_symm_apply]
  suffices h : ∃ X : DefectCobordism (retriangulate S M' h₁) (retriangulate K N' h₂), X.shape = P'
    from h.elim fun X hX => exists_toHom_eq_of_isSubdivision W hP h₁ hS h₂ hK X hX
  refine exists_defectCobordism (S := retriangulate S M' h₁) (K := retriangulate K N' h₂) P' hc hci
    (hT.ofHomeomorph_of_linear hΦ) hv hL (fun t ht x hx => by
      simpa using hV.ge (subset_vertexFinset ht hx)) (C.toHomeomorph.trans θ)
    (fun x z hz => ?_) (fun x q hq => ?_) fun x q hq => ?_
  · show θ (C.toHomeomorph (φ.symm z)) = θ (C.toHomeomorph x)
    rw [φ.symm_apply_eq.2 (Subtype.ext (funext fun i => (hz i).trans (hφ x i).symm))]
  · have h : (C.toHomeomorph q) = (b (.inl (surfaceSpace S (a.toHomeomorph x)))).1 :=
      Subtype.ext ((hi x q hq).trans (hin _).symm)
    exact (congrArg θ h).trans ((hθ _).trans ((hc0 _).symm.trans
      (congrArg (fun y => c (Manifold.halfLineMk 0, .inl y)) (hS x).symm)))
  · have h : (C.toHomeomorph q) = (b (.inr (surfaceSpace K (a'.toHomeomorph x)))).1 :=
      Subtype.ext ((ho x q hq).trans (hout _).symm)
    exact (congrArg θ h).trans ((hθ _).trans ((hc0 _).symm.trans
      (congrArg (fun y => c (Manifold.halfLineMk 0, .inr y)) (hK x).symm)))

end RTDefect

end DefectTQFT
