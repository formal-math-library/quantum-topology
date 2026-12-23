/-
The caps of the two sites act on the fillings of the row of four as caps on the coupons.
-/
import Canon.DGGPR.Proofs.Local.Substitution
import Canon.DGGPR.Proofs.Local.VectorLinearity
import Canon.DGGPR.StateSpace.Proofs.Handle.Model
import Canon.DGGPR.StateSpace.Proofs.Linking.CapGluing
import Canon.DGGPR.StateSpace.Proofs.Linking.Comm
import Canon.DGGPR.StateSpace.Proofs.Model.CapFamily

/-!
# The caps on the fillings

A filling with a row of two parts, read on the surface under a finger at one of the sites and
followed by the cap of the other site, has the class of the filling of the remaining part whose
coupon is followed by the cap of a finger.

## Main results

* `FieldTheoryResults.DGGPR.map_capHom_rowClass`: the cap of a site on a filling.
* `FieldTheoryResults.DGGPR.hasRowCaps`: **the caps of the two sites**.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter Function TensorCat Canon
  Canon.SpinTQFT DGGPR DGGPR.Spanning DGGPR.Finger DGGPR.Universal
open CGP (tubeWidth)
open DGGPR.StateSpace
open DefectTQFT.HandlebodyModel (footRow_eq_map footLabel)

noncomputable section

universe v

namespace FieldTheoryResults.DGGPR

section Surfaces

variable {C : Type (v + 1)} {g : ℕ}

/-- The abscissae of a row of two in a half are the feet of the arch there. -/
theorem rowLegs_half (c : Bool) (A : C) :
    rowLegs (Shrink.half c) (fingerRow A) = capLegs c A := by
  cases c <;>
    norm_num [rowLegs, capLegs, capCentre, rowSpot, List.ofFn_succ, Shrink.half,
      Handlebody.rowPlace, DGGPR.Spanning.legPlace, halfSign, outward]

/-- The abscissae of the row of four are the feet of the arches at both halves. -/
theorem rowLegs_four (A B : C) :
    rowLegs Shrink.id (fingerRow B ++ fingerRow A) = capLegs false B ++ capLegs true A := by
  norm_num [rowLegs, capLegs, capCentre, rowSpot, List.ofFn_succ, Handlebody.rowPlace,
    DGGPR.Spanning.legPlace, halfSign, outward]

/-- The ends of the feet of the loops. -/
theorem map_snd_footLegs (X : Fin (g + 1) → C) : (footLegs X).map Prod.snd = footRows X := by
  rw [footLegs, List.map_map, show footRows X = _ from footRow_eq_map X]
  rfl

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {L : CobordismLaws C}

/-- A filling read on an equal set of marked points. -/
theorem exists_graph_marks_eq {R S : DecoratedSurface C}
    {m m' : Set (MarkedPoint C S.surface)} {hm : m.Finite} {hi : InjOn MarkedPoint.pt m}
    {hm' : m'.Finite} {hi' : InjOn MarkedPoint.pt m'} (h : m' = m)
    (W : BordismB R.surface S.surface)
    (G : CobordismGraph (S := R) (S' := (⟨S.toExtendedSurface, m', hm', hi'⟩ : DecoratedSurface C))
      W) (n : ℤ)
    (hG : (⟨W, G, n⟩ : DecoratedCobordism R ⟨S.toExtendedSurface, m', hm', hi'⟩).IsAdmissible) :
    ∃ (G₀ : CobordismGraph (S := R)
        (S' := (⟨S.toExtendedSurface, m, hm, hi⟩ : DecoratedSurface C)) W)
      (h₀ : (⟨W, G₀, n⟩ : DecoratedCobordism R ⟨S.toExtendedSurface, m, hm, hi⟩).IsAdmissible),
      G₀.figure = G.figure ∧
        Cob.homMk (S := (⟨R⟩ : Cob L)) (T := ⟨⟨S.toExtendedSurface, m, hm, hi⟩⟩) ⟨W, G₀, n⟩ h₀ =
          Cob.homMk (S := (⟨R⟩ : Cob L)) (T := ⟨⟨S.toExtendedSurface, m', hm', hi'⟩⟩) ⟨W, G, n⟩
              hG ≫ Cob.ofIso (marksIso h) := by
  subst h
  refine ⟨G, hG, rfl, ?_⟩
  rw [show (marksIso (S := S) (hm := hm') (hi := hi') (hm' := hm) (hi' := hi) rfl) =
    SurfaceIso.refl _ from SurfaceIso.ext_apply fun _ => rfl, Cob.ofIso_refl]
  exact (Category.comp_id _).symm

end Surfaces

variable {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RigidCategory C]

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {θ : 𝟭 C ≅ 𝟭 C} [IsAlgClosed k] {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {m : F ⊗ F ⟶ F} {ε : F ⟶ 𝟙_ C} {Λ : 𝟙_ C ⟶ F}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} {dm D : k}
  {hF : IsDualCoend (𝟭 C) F i}
  {Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty → k}
  (hC : IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C)) (hθ : IsRibbon θ)
  (hu : IsDistinguishedInvertible (𝟙_ C)) (hm : IsDualCoendMul (𝟭 C) hF m)
  (hε : IsCoendCounit (𝟭 C) F i ε) (hΛi : IsTwoSidedIntegral m ε Λ)
  (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t)
  (hZ : IsInvariantExtension θ hF Λ t D dm Z) {L' : CobordismLaws C} {g : ℕ}

include hC h1 hθ hu hm hε hΛi ht in
/-- **The cap of a site on a filling.**  A filling with a row, read on the surface under a finger
over a surface with the rest of the row and followed by the cap, has the class of the filling of
the rest with the coupon followed by the cap of the middle part. -/
theorem map_capHom_rowClass {s s' : Shrink} {row row' : List (C × Bool)}
    (hrow : ∃ j, Projective (row.get j).1) (hrow' : ∃ j, Projective (row'.get j).1)
    {M : Set (MarkedPoint C (Handlebody.surface g))} {hM : M.Finite}
    {hMi : InjOn MarkedPoint.pt M}
    (σ : Site (⟨Handlebody.extendedSurface g, M, hM, hMi⟩ : DecoratedSurface C)) {b : Bool} {A : C}
    (hplane : ∀ a, σ.plane a = (siteDisc g 1 b).map g (squash (tubeWidth 1) a))
    (hcol : σ.spot.colour = A) {lL lR : List (ℝ × C × Bool)} {X : Fin (g + 1) → C}
    (hlegs : rowLegs s row = lL ++ capLegs b A ++ lR) (hlegs' : rowLegs s' row' = lL ++ lR)
    (hfarL : ∀ a ∈ lL, a.1 ≤ capCentre b - 3 / 10)
    (hfarR : ∀ a ∈ lR, capCentre b + 3 / 10 ≤ a.1)
    {L R : FreeMonoidalCategory (C × Bool)} (hL : lL.map Prod.snd = RibbonDiagramB.ends L)
    (hR : (lR ++ footLegs X).map Prod.snd = RibbonDiagramB.ends R)
    (h : RibbonDiagramB.ends (L.tensor ((capRow A).tensor R)) = fillingRow g row X)
    (h' : RibbonDiagramB.ends (L.tensor (FreeMonoidalCategory.unit.tensor R)) =
      fillingRow g row' X)
    (φ : 𝟙_ C ⟶ rowObj (fillingRow g row X))
    (hs : (rowSurface g s row).marks = σ.surface.marks) (hs' : (rowSurface g s' row').marks = M) :
    FillingKernel.map (K := pointedKernel (value (L := L') hZ.congr))
        (Cob.ofIso (L := L') (S := ⟨rowSurface g s row⟩)
            (T := ⟨⟨Handlebody.extendedSurface g, σ.surface.marks, σ.surface.finite_marks,
              σ.surface.injOn_pt⟩⟩) (marksIso (S := rowSurface g s row) hs) ≫ capHom σ)
        (rowClass L' (value hZ.congr) g s hrow X φ) =
      FillingKernel.map (K := pointedKernel (value (L := L') hZ.congr))
        (Cob.ofIso (L := L') (S := ⟨rowSurface g s' row'⟩)
          (T := ⟨⟨Handlebody.extendedSurface g, M, hM, hMi⟩⟩)
          (marksIso (S := rowSurface g s' row') hs'))
        (rowClass L' (value hZ.congr) g s' hrow' X (φ ≫ middleCap θ L R A h h')) := by
  set φ' := φ ≫ middleCap θ L R A h h'
  obtain ⟨G, hGa, hG, hGe⟩ := exists_graph_marks_eq (L := L')
    (R := (DecoratedSurface.empty : DecoratedSurface C)) (S := rowSurface g s row)
    (hm := σ.surface.finite_marks) (hi := σ.surface.injOn_pt) hs (Handlebody.bordism g)
    (rowFilling g s row X φ).graph 0 (isAdmissible_rowFilling (.inl hrow))
  have hbelow : MatchesBelow (R := DecoratedSurface.empty) (S := σ.surface) (Handlebody.bordism g)
      G.figure 4 (straightRibbons (R := DecoratedSurface.empty) (S := σ.surface)
        (Handlebody.bordism g) σ.surface.marks 4) := by
    rw [hG]
    exact hs ▸ matchesBelow_rowFilling g s row X φ
  obtain ⟨G₀, hG₀a, hG₀, hG₀e⟩ := homMk_comp_capHom (L := L')
    (R := (DecoratedSurface.empty : DecoratedSurface C)) (σ := σ) (Handlebody.bordism g) G 0 hGa
    hbelow
  obtain ⟨G₁, hG₁a, hG₁, hG₁e⟩ := exists_graph_marks_eq (L := L')
    (R := (DecoratedSurface.empty : DecoratedSurface C)) (S := rowSurface g s' row')
    (hm := hM) (hi := hMi) hs' (Handlebody.bordism g)
    (rowFilling g s' row' X φ').graph 0 (isAdmissible_rowFilling (.inl hrow'))
  simp only [rowClass, FillingKernel.map_classOf]
  refine (congrArg _ ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ capHom σ) hGe.symm).trans hG₀e))).trans
      (Eq.trans ?_ (congrArg _ hG₁e))
  obtain ⟨E, heval, hfam⟩ := exists_cappedFamily hθ σ hplane hcol hlegs hlegs' hfarL hfarR hL hR h
    h' φ G₀ G₁ (hG₀.trans (congrArg _ hG)) hG₁
  have hP : ∃ e ∈ (RibbonDiagramB.OtherBridge.line
      (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))).ends ++
      (RibbonDiagramB.OtherBridge.line
        (L.tensor (FreeMonoidalCategory.unit.tensor R))).ends, Projective e.1 := by
    obtain ⟨j, hj⟩ := hrow'
    refine ⟨row'.get j, List.mem_append_right _ ?_, hj⟩
    rw [RibbonDiagramB.OtherBridge.ends_line, h']
    exact List.mem_append_left _ (List.get_mem _ _)
  have hproj : HasProjectivePoints
      (⟨Handlebody.extendedSurface g, M, hM, hMi⟩ : DecoratedSurface C) := by
    subst hs'
    exact hasProjectivePoints_rowSurface hrow'
  have hvec := IsCubeFamily.vector_eq (L := L')
    (T := ⟨⟨Handlebody.extendedSurface g, M, hM, hMi⟩⟩) hZ.congr hfam
    (Fin.forall_fin_two.2 ⟨hG₀a, hG₁a⟩) fun V hV hVa => by
      have := hZ.sum_mul_eq_zero_of_isCubeFamily hC h1 hθ hu hm hε hΛi ht hP ![1, -1]
        (by rw [Fin.sum_univ_two, heval, ← add_smul]; norm_num) hV hVa
      simpa [Fin.sum_univ_two, add_neg_eq_zero] using this
  refine (bijective_toUniversal (τ := value (L := L') hZ.congr)
    (P := fun T : Cob L' => HasProjectivePoints T.surface) hproj).1 ?_
  rw [toUniversal_classOf, toUniversal_classOf]
  exact hvec

include hC h1 hθ hu hm hε hΛi ht in
variable (g) in
/-- **The caps of the two sites on the fillings.** -/
theorem hasRowCaps : HasRowCaps (value (L := L') hZ.congr) g θ := by
  intro p X φ
  constructor
  · rw [capLeftCoupon_eq (R := rowTree (fingerRow p.1.obj ++ footRows X)) θ (ends_rowTree _) φ
      (h := congrArg (fingerRow p.2.obj ++ ·) (ends_rowTree _)) (h' := ends_rowTree _)]
    refine Eq.trans ?_ ((map_capHom_rowClass hC h1 hθ hu hm hε hΛi ht hZ
      (exists_projective_pairFingerRow _ p.2.property) (exists_projective_fingerRow p.1.property)
      ((rowSitePair g).upper false p.1.obj p.2.obj) (b := false) (A := p.2.obj)
      (fun a => plane_upperSite g true _ _ a) rfl
      (lL := []) (lR := capLegs true p.1.obj) (rowLegs_four p.1.obj p.2.obj)
      (rowLegs_half true p.1.obj) (by simp) (fun a ha => ?_) (L := FreeMonoidalCategory.unit)
      (R := rowTree (fingerRow p.1.obj ++ footRows X)) rfl
      (by rw [List.map_append, map_snd_footLegs, ends_rowTree]; rfl)
      (congrArg (fingerRow p.2.obj ++ ·) (ends_rowTree _)) (ends_rowTree _) φ
      (marks_double_rowSitePair g false p.1.obj p.2.obj).symm
      (marks_surface_rowSite g true p.1.obj).symm).trans ?_)
    · exact LinearMap.congr_fun (congrArg FillingKernel.map (congrArg (CategoryStruct.comp · _)
        (congrArg Cob.ofIso (SurfaceIso.ext_apply fun _ => rfl)))) _
    · have := (abs_le.1 (abs_sub_capCentre_of_mem_capLegs ha).le).1
      norm_num [capCentre, halfSign, outward] at this ⊢
      linarith
    · exact LinearMap.congr_fun (congrArg FillingKernel.map
        (congrArg Cob.ofIso (SurfaceIso.ext_apply fun _ => rfl))) _
  · rw [capRightCoupon_eq (L := rowTree (fingerRow p.2.obj)) (R := rowTree (footRows X)) θ
      (ends_rowTree _) (ends_rowTree _) φ
      (h := (congrArg₂ (· ++ ·) (ends_rowTree _) (congrArg (fingerRow p.1.obj ++ ·)
        (ends_rowTree _))).trans (List.append_assoc _ _ _).symm)
      (h' := congrArg₂ (· ++ ·) (ends_rowTree _) (ends_rowTree _))]
    refine Eq.trans ?_ ((map_capHom_rowClass hC h1 hθ hu hm hε hΛi ht hZ
      (exists_projective_pairFingerRow _ p.2.property) (exists_projective_fingerRow p.2.property)
      ((rowSitePair g).upper true p.2.obj p.1.obj) (b := true) (A := p.1.obj)
      (fun a => plane_upperSite g false _ _ a) rfl
      (lL := capLegs false p.2.obj) (lR := [])
      ((rowLegs_four p.1.obj p.2.obj).trans (List.append_nil _).symm)
      ((rowLegs_half false p.2.obj).trans (List.append_nil _).symm) (fun a ha => ?_) (by simp)
      (L := rowTree (fingerRow p.2.obj)) (R := rowTree (footRows X)) (ends_rowTree _).symm
      (by rw [List.nil_append, map_snd_footLegs, ends_rowTree])
      ((congrArg₂ (· ++ ·) (ends_rowTree _) (congrArg (fingerRow p.1.obj ++ ·)
        (ends_rowTree _))).trans (List.append_assoc _ _ _).symm)
      (congrArg₂ (· ++ ·) (ends_rowTree _) (ends_rowTree _)) φ
      (marks_double_rowSitePair g true p.2.obj p.1.obj).symm
      (marks_surface_rowSite g false p.2.obj).symm).trans ?_)
    · refine LinearMap.congr_fun (congrArg FillingKernel.map ?_) _
      refine ((Category.assoc _ _ _).symm.trans (congrArg (CategoryStruct.comp · _)
        ((Cob.ofIso_comp_ofIso _ _).trans
          (congrArg Cob.ofIso (SurfaceIso.ext_apply fun _ => rfl)))))
    · have := (abs_le.1 (abs_sub_capCentre_of_mem_capLegs ha).le).2
      norm_num [capCentre, halfSign, outward] at this ⊢
      linarith
    · exact LinearMap.congr_fun (congrArg FillingKernel.map
        (congrArg Cob.ofIso (SurfaceIso.ext_apply fun _ => rfl))) _

end FieldTheoryResults.DGGPR

end
