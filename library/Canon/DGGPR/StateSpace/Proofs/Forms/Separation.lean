import Canon.DGGPR.StateSpace.Proofs.Forms.WordForm
import Canon.DGGPR.StateSpace.Proofs.Presentation.Monoidal

/-!
# The bichrome cofillings separate the vectors of the standard surfaces

On a standard surface every functional on the quotient by the minimal kernel is the pairing with a
bichrome cofilling. So the common kernel of these pairings is the minimal one there.

## Main results

* `DGGPR.bichromeKernel_le_pointedKernel`.
-/

open CategoryTheory MonoidalCategory TensorCat Canon Canon.SpinTQFT DGGPR.Spanning
  DGGPR.StateSpace DGGPR.Universal FieldTheoryResults.DGGPR
open DefectTQFT.HandlebodyModel (handleSurface)

universe v

noncomputable section

namespace DGGPR

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RigidCategory C]

/-- **The bichrome cofillings separate the vectors of the standard surfaces.** -/
theorem bichromeKernel_le_pointedKernel (hC : TensorCat.IsFiniteTensorCategory k C)
    (h1 : Simple (𝟙_ C)) {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) {F : C}
    {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {hF : TensorCat.IsDualCoend (𝟭 C) F i} {w : F ⊗ F ⟶ 𝟙_ C}
    (hw : TensorCat.IsLeftCoendPairing F i w) (hnd : TensorCat.IsNondegeneratePairing w)
    (hu : IsDistinguishedInvertible (𝟙_ C))
    {Λ : 𝟙_ C ⟶ F} (hI : Lyubashenko.IsNonzeroIntegral hF Λ)
    {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t) (ht0 : t ≠ 0) {D dm : k} (hD : D ≠ 0)
    (hdm : dm ≠ 0) (hR : Lyubashenko.IsRenormalizationPair k θ i Λ D (D / dm))
    {Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty → k} (hZ : IsInvariantExtension θ hF Λ t D dm Z)
    {Z' : BichromeCobordism i (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty → k} (hZ' : IsBichromeExtension θ hF Λ t D dm Z') {g : ℕ}
    {L : CobordismLaws C}
    [∀ T : Cob L, FiniteDimensional k ((pointedKernel (value hZ.congr)).Space T)] {G : C}
    (hG₀ : Projective G) (hG : Epi (toRightCoendLeg i G)) (hG1 : 𝟙 G ≠ 0)
    (hone : ∀ (b : Bool) (A : (isProjective C).FullSubcategory),
      HasClosings (L := L) (value hZ.congr) (Shrink.half b) i w t (P := modelBundle A)
        (couponReading k i g (fingerRow A.obj)) (exists_projective_fingerRow A.property))
    (htwo : ∀ A B : (isProjective C).FullSubcategory,
      HasClosings (L := L) (value hZ.congr) Shrink.id i w t
        (P := ⟨(modelBundle A).obj ⊗ (modelBundle B).obj,
          (ht.2.1.2 _ (modelBundle B).obj (modelBundle A).property).1⟩)
        (pairReading k i g (fingerRow B.obj) (fingerRow A.obj))
        (exists_projective_pairFingerRow A.obj B.property))
    (hbound : HasRowBounds (L := L) (value hZ.congr) g F)
    (hcap : HasRowCaps (L := L) (value hZ.congr) g θ) (hpres : HasPresentations L) :
    (FillingKernel.ofForms (bichromeForms Z' (L := L)) comp_mem_bichromeForms).carrier
        ⟨handleSurface g⟩ ≤
      (pointedKernel (value hZ.congr)).carrier ⟨handleSurface g⟩ := by
  let M := handleSiteModel hC h1 hu ht ht0 hG hnd hone htwo hbound hG₀ hG1 hcap
  intro v hv
  refine (Submodule.Quotient.mk_eq_zero _).1
    ((Module.forall_dual_apply_eq_zero_iff k _).1 fun α => ?_)
  obtain ⟨x, hx⟩ := M.exists_form hC h1 hu ht ht0 (hpres _ _) α
  have hfill : ∀ (A : (isProjective C).FullSubcategory) (X : Fin (g + 1) → C)
      (φ : 𝟙_ C ⟶ rowObj (fillingRow g (fingerRow A.obj) X)),
      M.fill (false, A) (couponReading k i g (fingerRow A.obj) X φ) =
        FillingKernel.map (underRowIso g L (false, A)).inv
          (rowClass L _ g (Shrink.half true) (exists_projective_fingerRow A.property) X φ) :=
    fun A X φ => (memberReading hG hnd hone hbound (false, A)).equiv_rd hC h1 hu ht ht0 ⟨X, φ⟩
  have hα := mem_bichromeForms_of_form hC h1 hθ hw hnd hI ht hD hdm hR hZ hZ' hG (α := α) (x := x)
    (fun A v => by
      obtain ⟨f, rfl⟩ := (M.fill (false, A)).surjective v
      obtain ⟨φ, rfl⟩ := surjective_couponReading (k := k) i (g := g) (r := fingerRow A.obj)
        (X := fun _ => G) (fun _ => hG) (modelBundle A).property f
      exact ⟨_, φ, hfill A _ φ⟩)
    fun A X φ => (congrArg (fun v => α (FillingKernel.map _ v)) (hfill A X φ).symm).trans
      (hx (false, A) _)
  have e : Finsupp.linearCombination k (fun y => α (FillingKernel.classOf _ y)) =
      α ∘ₗ ((pointedKernel (value hZ.congr)).carrier ⟨handleSurface g⟩).mkQ :=
    Finsupp.lhom_ext' fun y => LinearMap.ext_ring <| by
      simp [FillingKernel.classOf]
  exact (LinearMap.congr_fun e v).symm.trans (FillingKernel.mem_ofForms.1 hv _ hα)

end DGGPR

end
