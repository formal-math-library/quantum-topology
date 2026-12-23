import Canon.CobordismLow.Powers.Proofs.Continuous
import Canon.CobordismLow.Structured.Proofs.Assembly.Over
import Canon.CobordismLow.Structured.Proofs.Frames.OverContractible
import Canon.CobordismGeneral.Slices.Proofs.Evaluation

/-!
# Theories over a contractible set of directions are objects

Over a contractible set of the base of a principal `O(n)`-bundle with a section, framed bordisms
with one chosen point map to the bordisms with classes by weak equivalences, whatever the point.
So, given the framed theorem in dimension `n`, evaluation at the framed point there is a weak
equivalence from theories to objects.

## Main definitions

* `CobordismGeneral.Slices.framedOver π hπ hp`: framed bordisms at a point over a set.
* `CobordismGeneral.Slices.pointOver π hπ hp`: the framed point at that point.

## Main results

* `CobordismGeneral.Slices.exists_retraction_at`: retractions onto the orbit of any point.
* `CobordismGeneral.Slices.isWeakEquivalence_framedOver_app`
* `CobordismGeneral.Slices.isWeakEquivalence_evalAt_pointOver`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord Canon.Bordism CobordismLow
open scoped unitInterval

noncomputable section

namespace CobordismGeneral.Slices

variable {n : ℕ}

/-- Evaluation of coherent transformations at the framed point is a weak equivalence into the
targets for which evaluation of framed theories at the point is one. -/
theorem isWeakEquivalence_evalAt_framedPoint {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (hD : IsSymmetricMonoidalComplete D)
    (h : HigherCat.IsWeakEquivalence (PBordFrGamma.evalPoint n D)) :
    HigherCat.IsWeakEquivalence (coherentNat.evalAt (F := Functor.uncurry.obj (PBordFrGamma n n))
      (G := Functor.uncurry.obj D) (objectIndex n) (PBordFrGamma.point n)) := by
  obtain ⟨E, hE, hev⟩ := exists_coreToContinuousBord n D hD
  have h' : HigherCat.IsWeakEquivalence (coherentNat.evalAt (G := Functor.uncurry.obj D)
      (objectIndex n) (continuousPoint n)) :=
    hE.of_comp_left (h.of_homotopyClass_eq hev)
  have hto := Bridge.isWeakEquivalence_precomp (α := toContinuousBord n)
    (G := Functor.uncurry.obj D) (isWeakEquivalence_toContinuousBord_app n)
    (fun d => (hD.2 d.1).2.1 d.2.unop)
  refine IsWeakEquivalence.of_comp_left hto ?_
  rw [coherentNat.precomp_evalAt, toContinuousBord_app_point]
  exact h'

variable {P X : Type} [TopologicalSpace P] [TopologicalSpace X]
  [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) P]

/-- An equivariant retraction onto the orbit of one point gives one onto the orbit of any. -/
theorem exists_retraction_at {q : P} (φ : C(P, Matrix.orthogonalGroup (Fin n) ℝ))
    (L : C(I × P, P)) (hφ : ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) p, φ (g • p) = g * φ p)
    (hL : ∀ t (g : Matrix.orthogonalGroup (Fin n) ℝ) p, L (t, g • p) = g • L (t, p))
    (hL₀ : ∀ p, L (0, p) = p) (hL₁ : ∀ p, L (1, p) = φ p • q) (p₀ : P) :
    ∃ (ψ : C(P, Matrix.orthogonalGroup (Fin n) ℝ)) (K : C(I × P, P)),
      (∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) p, ψ (g • p) = g * ψ p) ∧ ψ p₀ = 1 ∧
        (∀ t (g : Matrix.orthogonalGroup (Fin n) ℝ) p, K (t, g • p) = g • K (t, p)) ∧
          (∀ p, K (0, p) = p) ∧ ∀ p, K (1, p) = ψ p • p₀ := by
  let ψ : C(P, Matrix.orthogonalGroup (Fin n) ℝ) :=
    ⟨fun p ↦ φ p * (φ p₀)⁻¹, φ.continuous.mul continuous_const⟩
  let M : C(I × P, P) := ⟨fun z ↦ φ z.2 • (φ p₀)⁻¹ • L (σ z.1, p₀),
    (φ.continuous.comp continuous_snd).smul ((L.continuous.comp
      (g := fun y ↦ L y) (f := fun z : I × P ↦ (σ z.1, p₀))
      ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_const)).const_smul
        (φ p₀)⁻¹)⟩
  let H₁ : ContinuousMap.Homotopy (ContinuousMap.id P) ⟨fun p ↦ φ p • q,
      φ.continuous.smul continuous_const⟩ :=
    ⟨L, hL₀, hL₁⟩
  let H₂ : ContinuousMap.Homotopy
      (⟨fun p ↦ φ p • q, φ.continuous.smul continuous_const⟩ : C(P, P))
      ⟨fun p ↦ ψ p • p₀, ψ.continuous.smul continuous_const⟩ :=
    ⟨M, fun p ↦ by simp [M, hL₁], fun p ↦ by simp [M, ψ, hL₀, mul_smul]⟩
  refine ⟨ψ, (H₁.trans H₂).toContinuousMap, fun g p ↦ ?_, mul_inv_cancel _, fun t g p ↦ ?_,
    fun p ↦ (H₁.trans H₂).apply_zero p, fun p ↦ (H₁.trans H₂).apply_one p⟩
  · change φ (g • p) * (φ p₀)⁻¹ = g * (φ p * (φ p₀)⁻¹)
    rw [hφ, mul_assoc]
  · change (H₁.trans H₂) (t, g • p) = g • (H₁.trans H₂) (t, p)
    rw [ContinuousMap.Homotopy.trans_apply, ContinuousMap.Homotopy.trans_apply]
    split
    · exact hL _ g p
    · exact (congrArg (· • _) (hφ g p)).trans (mul_smul _ _ _)

variable (π : C(P, X)) (hπ : ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) p, π (g • p) = π p)
  {S : Set X} {p₀ : P} (hp : π p₀ ∈ S)

/-- Framed bordisms at a point over a set, as bordisms with classes over it. -/
def framedOver :
    Functor.uncurry.obj (PBordFrGamma n n) ⟶ (valuesOver π hπ S).toDiagram :=
  Local.Sub.lift (orbitAtPoint p₀ ≫ frameFieldMap P) (valuesOver π hπ S) fun {_ _} _ _ ↦ hp

/-- The framed point at a point over a set. -/
def pointOver : ((valuesOver π hπ S).toDiagram.obj (objectIndex n)) _⦋0⦌ :=
  ((framedOver π hπ hp).app (objectIndex n)).app (op ⦋0⦌) (PBordFrGamma.point n)

/-- **Over a contractible set with a section, framed bordisms at any of its points map to the
bordisms with classes by weak equivalences.** -/
theorem isWeakEquivalence_framedOver_app
    (h : IsPrincipalBundle (Matrix.orthogonalGroup (Fin n) ℝ) π) [ContractibleSpace S]
    (hsec : ∃ s : S → P, Continuous s ∧ ∀ x, π (s x) = x) (d : Local.Index n) :
    HigherCat.IsWeakEquivalence ((framedOver π hπ hp).app d) := by
  let A : SubMulAction (Matrix.orthogonalGroup (Fin n) ℝ) P :=
    { carrier := π ⁻¹' S
      smul_mem' := fun g p hpA ↦ show π (g • p) ∈ S from (hπ g p).symm ▸ hpA }
  obtain ⟨s, hs, hsπ⟩ := hsec
  obtain ⟨q, φ, L, hφ, -, hL, hL₀, hL₁⟩ :=
    exists_retraction_of_contractible (π := π) A h (fun _ ↦ Iff.rfl) hs hsπ
  obtain ⟨ψ, K, hψ, h₁, hK, hK₀, hK₁⟩ :=
    exists_retraction_at φ L hφ hL hL₀ hL₁ (⟨p₀, hp⟩ : A)
  let ι := mapPoint (n := n) (inclPoint A) (inclPoint_smul A)
  let hadm := isAdmissible_mapPoint (n := n) (inclPoint A) (inclPoint_smul A)
  have hover : ∀ v : (structureClassType n A).Value, classBase π hπ (ι v) ∈ S := fun v ↦
    Quotient.inductionOn v fun z ↦ z.1.2
  let j : Opens.fieldBord (structureClassType n A) ⟶ (valuesOver π hπ S).toDiagram :=
    Local.Sub.lift (Opens.fieldBordMap ι hadm) (valuesOver π hπ S) fun {_ _} _ _ ↦ hover _
  have hj : IsIso (j.app d) := by
    let full := Opens.valueSub (structureClassType n A) fun x ↦ classBase π hπ (ι x) ∈ S
    let toFull : Opens.fieldBord (structureClassType n A) ⟶ full.toDiagram :=
      Local.Sub.lift (𝟙 _) full fun {_ _} _ _ ↦ hover _
    have hfull : IsIso (toFull.app d) := ⟨full.ι.app d, rfl, rfl⟩
    have hrest : IsIso (Local.Sub.restrictMap (Opens.fieldBordMap ι hadm) full
        (valuesOver π hπ S) (Opens.mapsInto_fieldBordMap ι hadm fun v ↦ classBase π hπ v ∈ S)) :=
      Opens.isIso_restrictMap_fieldBordMap ι hadm (fun v ↦ classBase π hπ v ∈ S)
        (isEmbedding_mapPoint_inclPoint A) (isAdmissible_of_mapPoint A)
        (fun y hy ↦ mem_range_mapPoint_inclPoint A y (by
          induction y using Quotient.inductionOn with
          | _ z => exact hy))
    have e : j.app d = toFull.app d ≫ (Local.Sub.restrictMap (Opens.fieldBordMap ι hadm) full
        (valuesOver π hπ S)
          (Opens.mapsInto_fieldBordMap ι hadm fun v ↦ classBase π hπ v ∈ S)).app d := rfl
    rw [e]
    exact IsIso.comp_isIso' hfull (NatIso.isIso_app_of_isIso _ d)
  have e : (framedOver π hπ hp).app d =
      (orbitAtPoint (⟨p₀, hp⟩ : A)).app d ≫ (frameFieldMap (n := n) A).app d ≫ j.app d := by
    ext L x
    rfl
  rw [e]
  exact (isWeakEquivalence_orbitAtPoint_app ψ hψ K hK h₁ hK₀ hK₁ d).comp
    ((isWeakEquivalence_frameFieldMap_of_retraction ψ hψ h₁ K hK hK₀ hK₁ d).comp
      (isWeakEquivalence_of_isIso _))

/-- **Theories over a contractible set with a section are objects**, in the targets for which
this holds of framed theories. -/
theorem isWeakEquivalence_evalAt_pointOver
    (h : IsPrincipalBundle (Matrix.orthogonalGroup (Fin n) ℝ) π) [ContractibleSpace S]
    (hsec : ∃ s : S → P, Continuous s ∧ ∀ x, π (s x) = x)
    {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (hD : IsSymmetricMonoidalComplete D)
    (hev : HigherCat.IsWeakEquivalence (PBordFrGamma.evalPoint n D)) :
    HigherCat.IsWeakEquivalence (coherentNat.evalAt (F := (valuesOver π hπ S).toDiagram)
      (G := Functor.uncurry.obj D) (objectIndex n) (pointOver π hπ hp)) := by
  rw [pointOver, ← coherentNat.precomp_evalAt]
  exact (Bridge.isWeakEquivalence_precomp (isWeakEquivalence_framedOver_app π hπ hp h hsec)
    fun d ↦ (hD.2 d.1).2.1 d.2.unop).comp (isWeakEquivalence_evalAt_framedPoint hD hev)

end CobordismGeneral.Slices
