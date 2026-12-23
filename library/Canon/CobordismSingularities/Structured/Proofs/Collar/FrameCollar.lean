import Canon.CobordismSingularities.Structured.Proofs.Collar.FrameIdentification
import Canon.CobordismSingularities.Structured.Proofs.Collar.Recorded
import Canon.CobordismSingularities.Structured.Proofs.Collar.ShadowUnique
import Canon.CobordismSingularities.Structured.Proofs.Collar.ConfigRotation
import Canon.CobordismSingularities.Structured.Proofs.Excision.ConfigRestrict

/-!
# Collar families of configurations and frames with walls

The collar family of a configuration of the point datum and a family of frames with walls along it
is the one with the shadow that the two pair to and with the recorded walls of the frames.  There
is at most one.  It restricts as the configuration and the frames do, rotating both changes
nothing, and without deepest stratum below there is none in it.

## Main definitions

* `CobordismSingularities.Collar.IsFrameCollar u w σ τ`: `τ` is that collar family.

## Main results

* `CobordismSingularities.Collar.IsFrameCollar.eq`: there is at most one.
* `CobordismSingularities.Collar.IsFrameCollar.of_restriction`: naturality.
* `CobordismSingularities.Collar.IsFrameCollar.rotate`: invariance.
* `CobordismSingularities.Collar.IsFrameCollar.codim_le`: lower to lower.
-/

open CategoryTheory Set Canon Canon.Bordism
open CobordismLow.Opens (value)
open CobordismSingularities.Excision (IsPartRestriction)
open CobordismSingularities.Structured.Excision (ConfigShape Walls rotWalls rotBox_mul collarType
  forgetCollar exists_mkValue mkValue foldedPoint)

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k m m' : ℕ} {K K' : Fin n → ℕ} {a b : SimplexCategory} {X : ConfigShape n (k + 1)}

section Walls

variable {T T' : Type} [TopologicalSpace T] [TopologicalSpace T']
  {u : C(T, X.Frame (Fin.last k).succ)} {w : T → Walls n}

/-- Along rotated frames the rotated walls extend to the same walls over the orbits. -/
theorem orbitWalls_rotate (u' : C(T, X.Frame (Fin.last k).succ))
    (γ : T → Matrix.orthogonalGroup (Fin (n - (Fin.last k).succ)) ℝ)
    (hu : ∀ s, u' s = γ s • u s) :
    orbitWalls u' (fun s ↦ rotWalls (γ s) (w s)) = orbitWalls u w := by
  funext s f j
  ext x
  constructor
  · rintro ⟨g, hg, hx⟩
    refine ⟨g * γ s, by rw [mul_smul, ← hu, hg], ?_⟩
    show ((x.1.1, (x.1.2.1, Structured.Excision.rotBox (g * γ s)⁻¹ x.1.2.2)), x.2) ∈ w s j
    rw [mul_inv_rev, rotBox_mul]
    exact hx
  · rintro ⟨g, hg, hx⟩
    refine ⟨g * (γ s)⁻¹, by rw [hu, smul_smul, inv_mul_cancel_right, hg], ?_⟩
    show ((x.1.1, (x.1.2.1, Structured.Excision.rotBox (γ s)⁻¹
      (Structured.Excision.rotBox (g * (γ s)⁻¹)⁻¹ x.1.2.2))), x.2) ∈ w s j
    rw [← rotBox_mul, mul_inv_rev, inv_inv, inv_mul_cancel_left]
    exact hx

end Walls

variable {u : C(Canon.TopologicalSimplex a.len, X.Frame (Fin.last k).succ)}
  {w : Canon.TopologicalSimplex a.len → Walls n}
  {σ : StructuredFamily (fieldStructure (Excision.configType (pointShape n k))) m K a}
  {τ τ' : StructuredFamily (fieldStructure (collarType X)) m K a}

variable (u w σ τ) in
/-- `τ` is the collar family of the configuration `σ` and the frames `u` with the walls `w`: a
recorded configuration whose shadow is the pair of the two and whose walls are those along the
frames. -/
structure IsFrameCollar : Prop where
  /-- It is a configuration. -/
  config : Structured.Excision.IsConfig (forgetCollar τ)
  /-- Its products are recorded. -/
  collar : Structured.Excision.IsCollarFamily τ
  /-- Its shadow is the pair. -/
  shadow : IsShadow (pairField (classPairMap (pointShape n k) (X.Frame (Fin.last k).succ))
    isAdmissible_classPairMap u σ) τ
  /-- Its walls are those along the frames. -/
  recorded : IsRecordedBy τ (frameIdentification u w)

/-- **There is at most one collar family.** -/
theorem IsFrameCollar.eq (h : IsFrameCollar u w σ τ) (h' : IsFrameCollar u w σ τ') : τ = τ' :=
  eq_of_isShadow_of_isRecordedBy h.shadow h'.shadow h.recorded h'.recorded h.config h'.config
    h.collar h'.collar

/-- **Naturality.** The collar family restricts as the configuration and the frames do. -/
theorem IsFrameCollar.of_restriction (h : IsFrameCollar u w σ τ)
    {σ₁ : StructuredFamily (fieldStructure (Excision.configType (pointShape n k))) m' K' b}
    {τ₁ : StructuredFamily (fieldStructure (collarType X)) m' K' b}
    {c : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)}
    {φ : Fin m → Option (Fin m')} (hσ₁ : IsPartRestriction σ σ₁ c φ)
    (hτ₁ : IsPartRestriction τ τ₁ c φ) (hI : τ₁.family.intervals = σ₁.family.intervals) :
    IsFrameCollar (u.comp c) (w ∘ c) σ₁ τ₁ := by
  classical
  have hpart : ∀ {D : FieldType n} {ρ : StructuredFamily (fieldStructure D) m K a}
      {ρ₁ : StructuredFamily (fieldStructure D) m' K' b}, IsPartRestriction ρ ρ₁ c φ →
      ∀ γ p, p ∈ ρ₁.family.part γ ↔ timeParam p ∈ ρ₁.family.intervals.box ∧
        ∃ β ∈ Finset.univ.filter (fun β ↦ φ β = some γ), (p.1, c p.2) ∈ ρ.family.part β :=
    fun hρ γ p ↦ (hρ.part γ p).trans (by simp)
  have hτf : IsPartRestriction (forgetCollar τ) (forgetCollar τ₁) c φ :=
    ⟨hτ₁.box, hτ₁.part, fun p hp hp' ↦ congrArg Prod.fst (hτ₁.value_eq p hp hp')⟩
  have hσp : IsPartRestriction
      (pairField (classPairMap (pointShape n k) (X.Frame (Fin.last k).succ))
        isAdmissible_classPairMap u σ)
      (pairField (classPairMap (pointShape n k) (X.Frame (Fin.last k).succ))
        isAdmissible_classPairMap (u.comp c) σ₁) c φ :=
    ⟨hσ₁.box, hσ₁.part,
      fun p hp hp' ↦ congrArg (fun v ↦ classMk v (u (c p.2))) (hσ₁.value_eq p hp hp')⟩
  exact
    { config := Structured.Excision.IsConfig.of_restriction hτf h.config
      collar := Structured.Excision.IsCollarFamily.of_restriction hτ₁ h.collar
      shadow := IsShadow.of_pullback h.shadow _ τ₁ c _ hI (hpart hσp)
        (fun p hp ↦ hσp.value_eq p.1 p.2 hp) (hpart hτ₁)
        fun p hp ↦ hτ₁.value_eq p.1 p.2 hp
      recorded := h.recorded.of_pullback τ₁ c _ (hpart hτ₁) fun p hp ↦ hτ₁.value_eq p.1 p.2 hp }

/-- **Invariance.** Rotating the configuration and the frames with their walls changes
nothing. -/
theorem IsFrameCollar.rotate (h : IsFrameCollar u w σ τ)
    (γ : C(Canon.TopologicalSimplex a.len, Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ))
    {u' : C(Canon.TopologicalSimplex a.len, X.Frame (Fin.last k).succ)}
    (hu : ∀ s, u' s = γ s • u s) :
    IsFrameCollar u' (fun s ↦ rotWalls (c := (Fin.last k).succ) (γ s) (w s))
      (rotateConfig γ σ) τ := by
  have hpair : pairField (classPairMap (pointShape n k) (X.Frame (Fin.last k).succ))
      isAdmissible_classPairMap u' (rotateConfig γ σ) =
        pairField (classPairMap (pointShape n k) (X.Frame (Fin.last k).succ))
          isAdmissible_classPairMap u σ :=
    StructuredFamily.eq_of_value_eq rfl fun p hp _ ↦ by
      show classMk (pointRotate (γ p.2) (value σ ⟨p, hp⟩)) (u' p.2) = _
      rw [hu]
      exact classMk_pointRotate _ _ _
  refine ⟨h.config, h.collar, hpair ▸ h.shadow, ?_⟩
  have he : frameIdentification u' (fun s ↦ rotWalls (c := (Fin.last k).succ) (γ s) (w s)) =
      frameIdentification (n := n) (a := a) u w :=
    funext fun p ↦ congrFun (orbitWalls_rotate u' (fun s ↦ γ s) hu) p.2
  exact he ▸ h.recorded

/-- **Lower to lower.** Over a configuration without wall the collar family has no deepest
stratum. -/
theorem IsFrameCollar.codim_le (h : IsFrameCollar u w σ τ)
    (hσ : ∀ p : σ.family.total, Excision.codim (value σ p) ≤ k) (p : τ.family.total) :
    Structured.Excision.codim (value (forgetCollar τ) p) ≤ k := by
  by_contra hlt
  obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
  obtain ⟨i, r, e⟩ := exists_mkValue (value (forgetCollar τ) p)
  obtain rfl : i = (Fin.last k).succ := Fin.ext <| by
    have h' : Structured.Excision.codim (value (forgetCollar τ) p) = i := by rw [← e]; rfl
    have := i.isLt
    simp only [Fin.val_succ, Fin.val_last]
    omega
  obtain ⟨zS, ⟨q, hq, hval, -⟩, hc, -, -⟩ := (h.shadow.top β).symm.subset
    (show ((foldedPoint p.1 (value (forgetCollar τ) p)).1, collarFrameClass r) ∈ topShadow τ β from
      ⟨r, rfl, p.1, hβ, Prod.ext rfl e⟩)
  have hc' := codim_eq_of_classMk_eq hval
  change Excision.codim (value σ ⟨q, σ.family.mem_total_of_mem_part hq⟩) = _ at hc'
  have := hσ ⟨q, σ.family.mem_total_of_mem_part hq⟩
  omega

end CobordismSingularities.Collar
