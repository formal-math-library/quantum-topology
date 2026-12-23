import Canon.CobordismLow.Structured.Proofs.Assembly.Deform
import Canon.CobordismProgram.Noncompact.Proofs.StructureExcision.ClassDeform
import Canon.CobordismProgram.Noncompact.Proofs.StructureExcision.OverSet

/-!
# The comparison along an equivariant deformation over a part of the base

Let the part of the bundle over `V` deform equivariantly, staying over `V`, into the part over
`A ⊆ V`, keeping that part there.  The bordisms with classes satisfying a stable condition over `A`
then include by a weak equivalence at every index into those over `V`, so the locality of the
comparison passes from `A` to `V`.

## Main results

* `CobordismProgram.isWeakEquivalence_classesOverSub_of_deformation`.
* `CobordismProgram.isLocal_classOverMap_of_deformation`.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat Topology
open HigherBord CobordismLow CobordismGeneral
open CobordismLow.Opens (fieldBord fieldBordMap value valueSub atTime deformValue)

noncomputable section

namespace CobordismProgram

attribute [local instance] labelledModObj labelledIsModHom

variable {n : ℕ} {L P X : Type} [TopologicalSpace L] [TopologicalSpace P] [TopologicalSpace X]
  [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) P]
  [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) L]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) L]
  {R : FrameCondition n L} (hR : IsRotationStable R)
  (hF : Tower.IsPointProperty (frameProperty R))
  (hC : Tower.IsPointProperty (classProperty (P := P) R))
  {π : C(P, X)} {A V : Set X} {H : unitInterval × {p : P // π p ∈ V} → P}

include hR in
/-- **Deformations over a part of the base.** The bordisms with classes satisfying the condition
over `A` include by a weak equivalence in those over `V`, at every index. -/
theorem isWeakEquivalence_classesOverSub_of_deformation
    (hπ : ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) p, π (g • p) = π p) (hAV : A ⊆ V)
    (hHc : Continuous H)
    (hH : ∀ t (g : Matrix.orthogonalGroup (Fin n) ℝ) (p : P) (hp : π p ∈ V)
      (hgp : π (g • p) ∈ V), H (t, ⟨g • p, hgp⟩) = g • H (t, ⟨p, hp⟩))
    (hV : ∀ q, π (H q) ∈ V) (h₀ : ∀ p, H (0, p) = p.1) (h₁ : ∀ p, π (H (1, p)) ∈ A)
    (hA : ∀ q, π q.2.1 ∈ A → π (H q) ∈ A) (d : Local.Index n) :
    HigherCat.IsWeakEquivalence
      ((Local.Sub.homOfLE (classesOverSub_mono hπ hC hAV)).app d) := by
  let c := inclPoint (overSet π hπ V)
  let hc := inclPoint_smul (overSet π hπ V)
  have hB := isPointProperty_classProperty_comap hR hC c hc
  let G : C(unitInterval × overSet π hπ V, overSet π hπ V) :=
    ⟨fun q ↦ ⟨H (q.1, ⟨q.2.1, q.2.2⟩), hV _⟩,
      (hHc.comp (continuous_fst.prodMk
        ((continuous_subtype_val.comp continuous_snd).subtype_mk fun q ↦ q.2.2))).subtype_mk _⟩
  have hG : ∀ t (g : Matrix.orthogonalGroup (Fin n) ℝ) x, G (t, g • x) = g • G (t, x) :=
    fun t g x ↦ Subtype.ext (hH t g x.1 x.2 ((hπ g x.1).symm ▸ x.2))
  let WA := fun x ↦ liesOver hπ A (classValueMap L c hc x)
  let WV := fun x ↦ liesOver hπ V (classValueMap L c hc x)
  let SA := Local.Sub.inter (Tower.pointSub hB) (valueSub _ WA)
  let SV := Local.Sub.inter (Tower.pointSub hB) (valueSub _ WV)
  have hle : SA ≤ SV := fun _ _ _ hz ↦ ⟨hz.1, fun p ↦ hAV (hz.2 p)⟩
  have hmemA : ∀ t x, WA x → WA (atTime (classValueFamily L G hG) t x) := fun t x ↦
    Quotient.inductionOn x fun z hz ↦ hA (t, ⟨z.1.1.1, z.1.1.2⟩) hz
  have hmemV : ∀ t x, WV x → WV (atTime (classValueFamily L G hG) t x) := fun t x _ ↦
    liesOver_classValueMap hπ V _
  have hmem₁ : ∀ {e : Local.Index n} {l : SimplexCategoryᵒᵖ} (z : (SV.toDiagram.obj e).obj l),
      SA.Mem (((SV.ι ≫ fieldBordMap (atTime (classValueFamily L G hG) 1)
        (isAdmissible_classValueFamily G hG 1)).app e).app l z) := fun z ↦ by
    refine ⟨fun p ↦ ?_, fun p ↦ ?_⟩
    · let τ : StructuredFamily (fieldStructure
        (labelledClassType (n := n) (overSet π hπ V) L)) _ _ _ := z.1
      obtain ⟨w, hw⟩ := Quotient.exists_rep (value τ p)
      exact (classProperty_iff_rep hR _ p ((G (1, w.1.1), w.1.2), w.2)
        (congrArg (atTime (classValueFamily L G hG) 1) hw.symm)).2
        ((classProperty_iff_rep hR τ p w hw.symm).1 (z.2.1 p))
    · let τ : StructuredFamily (fieldStructure
        (labelledClassType (n := n) (overSet π hπ V) L)) _ _ _ := z.1
      show WA (atTime (classValueFamily L G hG) 1 (value τ p))
      exact Quotient.inductionOn (motive := fun y ↦ WA (atTime (classValueFamily L G hG) 1 y))
        (value τ p) fun w ↦ h₁ ⟨w.1.1.1, w.1.1.2⟩
  let r : SV.toDiagram ⟶ SA.toDiagram := Local.Sub.lift _ SA hmem₁
  have hwe : HigherCat.IsWeakEquivalence ((Local.Sub.homOfLE hle).app d) := by
    refine isWeakEquivalence_of_homotopyInverse _ (r.app d) ?_ ?_
    · exact homotopyClass_eq_id_classFamily G hG hR hB (fun x ↦ Subtype.ext (h₀ _)) WA hmemA d _
        rfl
    · exact homotopyClass_eq_id_classFamily G hG hR hB (fun x ↦ Subtype.ext (h₀ _)) WV hmemV d _
        rfl
  have hiA := isIso_classLift c hc hR hB hC (liesOver hπ A) IsEmbedding.subtypeVal
    fun y hy ↦ mem_range_of_liesOver hπ V y (hAV hy)
  have hiV := isIso_classLift c hc hR hB hC (liesOver hπ V) IsEmbedding.subtypeVal
    (mem_range_of_liesOver hπ V)
  let ZA : SA.toDiagram ⟶ (classesOverSub hπ hC A).toDiagram :=
    classLift c hc hR hB hC (liesOver hπ A)
  let ZV : SV.toDiagram ⟶ (classesOverSub hπ hC V).toDiagram :=
    classLift c hc hR hB hC (liesOver hπ V)
  have : IsIso ZA := hiA
  have : IsIso ZV := hiV
  have hsq : ZA ≫ Local.Sub.homOfLE (classesOverSub_mono hπ hC hAV) =
      Local.Sub.homOfLE hle ≫ ZV := rfl
  rw [← IsIso.eq_inv_comp] at hsq
  rw [hsq, NatTrans.comp_app, NatTrans.comp_app]
  exact (isWeakEquivalence_of_isIso _).comp (hwe.comp (isWeakEquivalence_of_isIso _))

/-- The comparison that is local over `A` is local over `V`. -/
theorem isLocal_classOverMap_of_deformation
    (h : IsPrincipalBundle (Matrix.orthogonalGroup (Fin n) ℝ) π) (hAV : A ⊆ V)
    (hHc : Continuous H)
    (hH : ∀ t (g : Matrix.orthogonalGroup (Fin n) ℝ) (p : P) (hp : π p ∈ V)
      (hgp : π (g • p) ∈ V), H (t, ⟨g • p, hgp⟩) = g • H (t, ⟨p, hp⟩))
    (hV : ∀ q, π (H q) ∈ V) (h₀ : ∀ p, H (0, p) = p.1) (h₁ : ∀ p, π (H (1, p)) ∈ A)
    (hA : ∀ q, π q.2.1 ∈ A → π (H q) ∈ A)
    (hl : Local.IsLocal (classOverMap h.map_smul hR hF hC A)) :
    Local.IsLocal (classOverMap h.map_smul hR hF hC V) := by
  let _ := frameSubModObj hR hF
  have := frameSubIsModHom hR hF
  have hle : extSub A ≤ extSub V := fun _ _ hσ s ↦ hAV (hσ s)
  have := kanComplex_extSub V
  exact Local.Sub.isLocal_restrictMap_of_homOfLE (labelledFieldMap P hR hF)
    (labelledOrbitsOver_mono hR hF hAV) (classesOverSub_mono h.map_smul hC hAV) _ _
    (isLocal_orbitsOver (Tower.pointSub hF).toDiagram h hle
      (isWeakEquivalence_extSub_of_deformation h hAV hHc hH hV h₀ h₁ hA))
    (Local.isLocal_of_levelwise fun d ↦ isWeakEquivalence_classesOverSub_of_deformation hR hC
      h.map_smul hAV hHc hH hV h₀ h₁ hA d) hl

end CobordismProgram
