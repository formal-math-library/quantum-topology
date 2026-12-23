/-
Tests for the symplectic form of the twisted character variety.
-/
import Canon.FurtherTheory.LagrangianFloer.FramedLagrangians.SymplecticForm
import Canon.Lemmas.TopologicalTheories.SkeinFloer.InfinitesimalRigidity
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TwistedVariety.TorusFamily
import Canon.Lemmas.FurtherNotions.SkeinFloer.FramedPair
import Canon.Lemmas.FurtherNotions.SkeinFloer.TangentCocycles

/-!
# Tests for the symplectic form of the twisted character variety

The twisted character variety of a surface of genus `g = n + 1` is a complex symplectic manifold of
dimension `6 * g - 6`.  Twisted representations are irreducible, and the tangent space at the class
of `ρ` consists of the cocycles with values in `Ad ρ`, up to coboundaries.  The form is the cup
product of cocycles, followed by the trace form, and this determines the complex structure and the
form.  They are the same for all standard generators.  For the torus there is one point, and in
genus two the form takes the value `2` on either handle.
-/

noncomputable section

namespace FurtherTheory.LagrangianFloer.SymplecticFormSanity

open CharacterVariety Function Manifold Set Topology TwistedCharacterVariety
open FarTopology.SkeinFloer hiding Coord
open scoped Manifold ContDiff MatrixGroups Matrix.Norms.Operator

variable {n : ℕ}

/-- The twisted representations of the free group on standard generators. -/
abbrev Rep (n : ℕ) : Type := TwistedRep (MulEquiv.refl (FreeGroup (Fin n ⊕ Fin n)))

/-- The form is holomorphic, closed and non-degenerate, and the complex dimension is `6 * g - 6` in
genus `g = n + 1`. -/
theorem isHolomorphicSymplecticForm (n : ℕ) : IsHolomorphicSymplecticForm (form n) ∧
    ∀ x : TwistedCharacterVariety (n + 1),
      Module.finrank ℂ (TangentSpace 𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) x) = 6 * (n + 1) - 6 := by
  refine ⟨FurtherNotions.isHolomorphicSymplecticForm_form n, fun x => ?_⟩
  refine (Module.finrank_prod (R := ℂ) (M := Coord (n * 3)) (M' := Coord (n * 3))).trans ?_
  simp
  omega

/-- **Twisted representations are irreducible**, only `±1` fixes them, and the form is
non-degenerate at their classes. -/
theorem eq_zero_of_forall_form_eq_zero (ρ : Rep (n + 1)) :
    (¬ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ γ, ∃ μ : ℂ, (ρ.1 γ).1.mulVec v = μ • v) ∧
    (∀ A : SL(2, ℂ), (∀ γ, A * ρ.1 γ * A⁻¹ = ρ.1 γ) ↔ A = 1 ∨ A = -1) ∧
    ∀ v, (∀ w, form n (mk ρ) ![v, w] = 0) → v = 0 := by
  have h := LagrangianFloer.not_exists_eigenvector (surfaceRelator_mem_commutator (n + 1)) ρ.2
  refine ⟨h, fun A => ⟨fun hA => ?_, ?_⟩, fun v hv => ?_⟩
  · exact eq_one_or_eq_neg_one_of_conjRep_eq h
      (MonoidHom.ext fun γ => (conjRep_apply_eq A ρ.1 γ).trans (hA γ))
  · rintro (rfl | rfl) γ <;> simp
  · exact (FurtherNotions.isHolomorphicSymplecticForm_form n).1.2 _ v hv

/-- **The cup product**: the classes of a holomorphic family of representations are a holomorphic
family, on which the form is the cup product of cocycles followed by the trace form. -/
theorem form_mfderiv {m : ℕ} {ρ : Coord m → Rep (n + 1)} {t : Coord m}
    (hρ : ContDiffAt ℂ ω (fun t => (ρ t).matrices) t) :
    ContMDiffAt 𝓘(ℂ, Coord m) 𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) ω (fun t => mk (ρ t)) t ∧
    ∀ v w : Coord m, form n (mk (ρ t))
        ![mfderiv 𝓘(ℂ, Coord m) 𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) (fun t => mk (ρ t)) t v,
          mfderiv 𝓘(ℂ, Coord m) 𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) (fun t => mk (ρ t)) t w] =
      twistedCharacterForm (n + 1) (ρ t).matrices (fderiv ℂ (fun t => (ρ t).matrices) t v)
        (fderiv ℂ (fun t => (ρ t).matrices) t w) :=
  (FurtherNotions.isTwistedCharacterVariety_form n).2.2 m ρ t hρ

/-- The cocycle `dρ ρ⁻¹` of a family of representations in a direction. -/
def cocycle {m : ℕ} (ρ : Coord m → Rep n) (t v : Coord m) (γ : FreeGroup (Fin n ⊕ Fin n)) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  fderiv ℂ (fun t => ((ρ t).1 γ).1) t v * ((ρ t).1 γ)⁻¹.1

/-- **The cup product in group cohomology**: on the group of the surface without a point the cup
product of two cocycles, followed by the trace form, is the coboundary of a function `h`.  The form
is the value of `h` at the loop around the point. -/
theorem exists_form_eq {m : ℕ} {ρ : Coord m → Rep (n + 1)} {t : Coord m}
    (hρ : ContDiffAt ℂ ω (fun t => (ρ t).matrices) t) (v w : Coord m) :
    ∃ h : FreeGroup (Fin (n + 1) ⊕ Fin (n + 1)) → ℂ,
      (∀ γ δ, h (γ * δ) - h γ - h δ = (cocycle ρ t v γ *
        (((ρ t).1 γ).1 * cocycle ρ t w δ * ((ρ t).1 γ)⁻¹.1)).trace) ∧
      form n (mk (ρ t))
        ![mfderiv 𝓘(ℂ, Coord m) 𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) (fun t => mk (ρ t)) t v,
          mfderiv 𝓘(ℂ, Coord m) 𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) (fun t => mk (ρ t)) t w] =
      h (Surface.surfaceRelator (n + 1)) := by
  have hR := analyticAt_apply (R := fun t => (ρ t).1) (.refl _) hρ.analyticAt
  obtain ⟨h, hh⟩ := exists_traceCup_eq (.refl _) hR v w
  exact ⟨h, fun γ δ => (congrFun₂ hh γ δ).symm, ((form_mfderiv hρ).2 v w).trans
    (FurtherNotions.twistedSurfaceForm_eq_of_traceCup (.refl _) hR (fun t => (ρ t).2)
      fun γ δ => (congrFun₂ hh γ δ).symm)⟩

/-- **The tangent space consists of cocycles up to coboundaries**, and the form is non-degenerate
there. -/
theorem forall_form_eq_zero_iff {m : ℕ} {ρ : Coord m → Rep (n + 1)} {t : Coord m}
    (hρ : ContDiffAt ℂ ω (fun t => (ρ t).matrices) t) (v : Coord m) :
    (∀ w, form n (mk (ρ t))
      ![mfderiv 𝓘(ℂ, Coord m) 𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) (fun t => mk (ρ t)) t v, w] = 0) ↔
      ∃ X : Matrix (Fin 2) (Fin 2) ℂ, X.trace = 0 ∧
        ∀ γ, cocycle ρ t v γ = X - ((ρ t).1 γ).1 * X * ((ρ t).1 γ)⁻¹.1 := by
  refine Iff.trans ⟨fun h => (FurtherNotions.isHolomorphicSymplecticForm_form n).1.2 _ _ h,
    fun h w => ?_⟩ (FurtherNotions.mfderiv_classes_eq_zero_iff
      (FurtherNotions.isTwistedCharacterVariety_form n) hρ v)
  rw [h]
  exact (form n (mk (ρ t))).map_coord_zero 0 rfl

/-- **The complex structure and the form are unique**: every complex manifold with a `2`-form, whose
points are the classes of twisted representations and which has this property, is identified with
the twisted character variety. -/
theorem exists_diffeomorph {M : Type} [TopologicalSpace M]
    [ChartedSpace (Coord (n * 3) × Coord (n * 3)) M]
    [IsManifold 𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) ω M]
    {σ : (x : M) → TangentSpace 𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) x [⋀^Fin 2]→L[ℂ] ℂ}
    {c : Rep (n + 1) → M} (hc : IsTwistedCharacterVariety σ c) :
    ∃ F : TwistedCharacterVariety (n + 1) ≃ₘ^ω⟮𝓘(ℂ, Coord (n * 3) × Coord (n * 3)),
        𝓘(ℂ, Coord (n * 3) × Coord (n * 3))⟯ M, (∀ ρ, F (mk ρ) = c ρ) ∧
      ∀ x (v w : TangentSpace 𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) x),
        σ (F x) ![mfderiv 𝓘(ℂ, Coord (n * 3) × Coord (n * 3))
            𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) F x v,
          mfderiv 𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) 𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) F x w] =
            form n x ![v, w] := by
  obtain ⟨F, hF, hF'⟩ := exists_diffeomorph_of_isTwistedCharacterVariety
    (FurtherNotions.isTwistedCharacterVariety_form n) hc
  exact ⟨F, fun ρ => hF ρ ρ rfl, hF'⟩

/-- **The mapping class group acts by symplectic maps**: other standard generators with the same
loop around the point give the same complex symplectic manifold. -/
theorem exists_diffeomorph_of_isConj
    (e : FreeGroup (Fin (n + 1) ⊕ Fin (n + 1)) ≃* FreeGroup (Fin (n + 1) ⊕ Fin (n + 1)))
    (he : IsConj (Surface.surfaceRelator (n + 1)) (e (Surface.surfaceRelator (n + 1)))) :
    ∃ F : TwistedCharacterVariety (n + 1) ≃ₘ^ω⟮𝓘(ℂ, Coord (n * 3) × Coord (n * 3)),
        𝓘(ℂ, Coord (n * 3) × Coord (n * 3))⟯ TwistedCharacterVariety (n + 1),
      (∀ ρ ρ' : Rep (n + 1), ρ'.1 = ρ.1.comp e.toMonoidHom → F (mk ρ) = mk ρ') ∧
      ∀ x (v w : TangentSpace 𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) x),
        form n (F x) ![mfderiv 𝓘(ℂ, Coord (n * 3) × Coord (n * 3))
            𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) F x v,
          mfderiv 𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) 𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) F x w] =
            form n x ![v, w] := by
  have h : ∀ ρ : Rep (n + 1), ρ.1 (e (Surface.surfaceRelator (n + 1))) = -1 := fun ρ => by
    obtain ⟨a, ha⟩ := isConj_iff.1 he
    rw [← ha, map_mul, map_mul, map_inv, show ρ.1 (Surface.surfaceRelator (n + 1)) = -1 from ρ.2]
    simp
  obtain ⟨F, hF, hF'⟩ := exists_diffeomorph
    ((FurtherNotions.isTwistedCharacterVariety_classOf e).of_isConj (e' := .refl _) he.symm
      (c' := fun ρ => mk ⟨ρ.1.comp e.toMonoidHom, h ρ⟩) fun ρ ρ' hρ => congrArg mk (Subtype.ext
        (congrArg (fun ρ : FreeGroup (Fin (n + 1) ⊕ Fin (n + 1)) →* SL(2, ℂ) =>
          ρ.comp e.toMonoidHom) hρ)))
  exact ⟨F, fun ρ ρ' hρ => (hF ρ).trans (congrArg mk (Subtype.ext hρ.symm)), hF'⟩

/-- **For the torus there is one point**, the class of the anticommuting pair, and the form is
zero. -/
theorem exists_eq_one : ∃ ρ : Rep 1, (ρ.1 (.of (.inl 0))).1 = !![Complex.I, 0; 0, -Complex.I] ∧
    (ρ.1 (.of (.inr 0))).1 = !![0, 1; -1, 0] ∧ ∀ x, x = mk ρ ∧ form 0 x = 0 := by
  obtain ⟨ρ, -, ha, hb⟩ := FurtherNotions.exists_twistedRep (.refl _) (x := 1) (g := 0) (by simp)
  refine ⟨ρ, ha, hb, fun x => ⟨?_, ContinuousAlternatingMap.ext fun v => ?_⟩⟩
  · obtain ⟨ρ', rfl⟩ := Quot.exists_rep x
    have h : ∀ ρ : Rep 1, ρ.1 (.of (.inl 0)) * ρ.1 (.of (.inr 0)) * (ρ.1 (.of (.inl 0)))⁻¹ *
        (ρ.1 (.of (.inr 0)))⁻¹ = -1 := fun ρ => by
      simpa [Surface.surfaceRelator] using ρ.2
    obtain ⟨A, hA, hA'⟩ := exists_conj_of_commutator_eq_neg_one (h ρ') (h ρ)
    exact Quot.sound ⟨A, DFunLike.congr_fun (FreeGroup.ext_hom _
      ((MulAut.conj A).toMonoidHom.comp ρ'.1)
        (Sum.rec (Fin.forall_fin_one.2 hA.symm) (Fin.forall_fin_one.2 hA'.symm)))⟩
  · exact (form 0 x).map_coord_zero 0
      (Prod.ext (funext fun i => i.elim0) (funext fun i => i.elim0) : (v 0 : Coord 0 × Coord 0) = 0)

/-- **A value of the form** in genus two: on the representations which take the generators of one
handle to `diag (eˢ, e⁻ˢ)` and `diag (eᵗ, e⁻ᵗ)` and those of the other to a fixed anticommuting pair
it is `2 ds ∧ dt` at `s = t = 0`. -/
theorem exists_form_eq_two (i : Fin 2) : ∃ ρ : Coord 2 → Rep 2,
    (∀ t, (ρ t).1 (.of (.inl i)) = expMatrix (t 0) ∧ (ρ t).1 (.of (.inr i)) = expMatrix (t 1) ∧
      ((ρ t).1 (.of (.inl i.rev))).1 = !![Complex.I, 0; 0, -Complex.I] ∧
      ((ρ t).1 (.of (.inr i.rev))).1 = !![0, 1; -1, 0]) ∧
    form 1 (mk (ρ 0)) ![mfderiv 𝓘(ℂ, Coord 2) 𝓘(ℂ, Coord (1 * 3) × Coord (1 * 3))
        (fun t => mk (ρ t)) 0 (Pi.single 0 1 : Coord 2),
      mfderiv 𝓘(ℂ, Coord 2) 𝓘(ℂ, Coord (1 * 3) × Coord (1 * 3))
        (fun t => mk (ρ t)) 0 (Pi.single 1 1 : Coord 2)] = 2 := by
  let e : FreeGroup (Fin 2 ⊕ Fin 2) ≃* FreeGroup (Fin 2 ⊕ Fin 2) :=
    FreeGroup.freeGroupCongr (.sumCongr (.swap 0 i) (.swap 0 i))
  have he : IsConj (e (Surface.surfaceRelator 2)) (Surface.surfaceRelator 2) := by
    refine isConj_iff.2 ?_
    fin_cases i
    · exact ⟨1, by simp [e, Surface.surfaceRelator]⟩
    · refine ⟨FreeGroup.of (.inl 0) * .of (.inr 0) * (.of (.inl 0))⁻¹ * (.of (.inr 0))⁻¹, ?_⟩
      simp [e, Surface.surfaceRelator, mul_assoc]
  have hneg : ∀ ρ : FreeGroup (Fin 2 ⊕ Fin 2) →* SL(2, ℂ), ρ (e (Surface.surfaceRelator 2)) = -1 →
      ρ (Surface.surfaceRelator 2) = -1 := fun ρ h => by
    obtain ⟨a, ha⟩ := isConj_iff.1 he
    rw [← ha, map_mul, map_mul, h, map_inv]
    simp
  obtain ⟨r, hr⟩ := exists_isExpFamily e
  have h := hr.twistedSurfaceForm_eq_two
  have hR := analyticAt_apply (R := fun t => (r t).1) e h.1.analyticAt
  let ρ : Coord 2 → Rep 2 := fun t => ⟨(r t).1, hneg _ (r t).2⟩
  have hρ : ContDiffAt ℂ ω (fun t => (ρ t).matrices) 0 :=
    (analyticAt_generatorTuple (.refl _) hR).contDiffAt
  have hi : ∀ i : Fin 2, Equiv.swap 0 i 0 = i ∧ Equiv.swap 0 i 1 = i.rev := by decide
  refine ⟨ρ, fun t => by simpa [e, hi] using hr t, ((form_mfderiv (n := 1) hρ).2 _ _).trans ?_⟩
  have h1 := twistedSurfaceForm_eq_of_isConj (e' := .refl _) he hR (fun t => (r t).2)
    (fun t => hneg _ (r t).2) (Pi.single 0 1) (Pi.single 1 1)
  exact h1.symm.trans h.2

end FurtherTheory.LagrangianFloer.SymplecticFormSanity

end
