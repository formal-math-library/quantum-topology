/-
Dual graphs on closed sheets have the map of pictures.
-/
import Canon.DefectTQFT.Proofs.FRS.DoubleExists
import Canon.DefectTQFT.RTDefect.Proofs.Clauses.ThickWalls
import Canon.DefectTQFT.RTDefect.Proofs.DualDrawing.FlatPicture
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.DualSubstitution.FilledPrescription
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.DualSubstitution.FillingParts
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.DualSubstitution.Fillings

/-!
# Dual graphs and pictures

A dual graph on the sheets of a model without rims has the map of the graph with all triangles
filled by vertices and edges.  On every sheet the filled graph follows the prescription, so it is a
picture of the model and dual graphs have the maps of pictures.

## Main results

* `FieldTheoryResults.RTDefect.IsSheeting.exists_diffeomorph`: the sheets are the parts of the surface.
* `FieldTheoryResults.RTDefect.graphsHavePictures`.
-/

open Set Function CategoryTheory MonoidalCategory BordismB DGGPR
open DefectTQFT DefectTQFT.RTDefect DefectTQFT.FRS
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

section Sheets

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {S S' : BordismB.ExtendedSurface} {P : CircleModel θ S}
  {P' : CircleModel θ S'} {V : BordismB S.surface S'.surface}
  {F : BordismB.ClosedOrientedManifold 2} {M : DefectTQFT.RTDefect.WallModel k P P' V}
  {A : WallAlgebra θ} {Ψ : F.carrier × ℝ → V.carrier}
  {incl : ∀ i, (M.sheet i).carrier → F.carrier} (h : IsSheeting M A Ψ incl)

include h

/-- The sheet of every point of the surface. -/
theorem IsSheeting.exists_locallyConstant :
    ∃ c : LocallyConstant F.carrier (Fin M.count), ∀ i x, c (incl i x) = i := by
  let e : (Σ i, (M.sheet i).carrier) ≃ₜ F.carrier :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ h.bijective)
      (continuous_sigma fun i => (h.isLocalDiffeomorph i).contMDiff.continuous)
  refine ⟨⟨fun x => (e.symm x).1, IsLocallyConstant.comp_continuous
    (g := fun p : Σ i, (M.sheet i).carrier => p.1) ((IsLocallyConstant.iff_continuous _).2
      (continuous_sigma fun _ => continuous_const)) e.symm.continuous⟩, fun i x => ?_⟩
  exact congrArg Sigma.fst (e.symm_apply_apply ⟨i, x⟩)

/-- **The sheets are the parts of the surface.** -/
theorem IsSheeting.exists_diffeomorph {c : LocallyConstant F.carrier (Fin M.count)}
    (hc : ∀ i x, c (incl i x) = i) (i : Fin M.count) :
    ∃ e : (manifoldPart F c i).carrier ≃ₘ⟮𝓡 2, 𝓡∂ 2⟯ (M.sheet i).carrier,
      (∀ x, incl i (e x) = x.1) ∧
        ∀ x, (manifoldPart F c i).orientation.PreservesAt (M.sheet i).orientation e x := by
  have hd : IsLocalDiffeomorph (𝓡∂ 2) (𝓡 2) ∞
      fun x => (⟨incl i x, hc i x⟩ : fiberOpens c i) :=
    Manifold.isLocalDiffeomorph_codRestrict_opens (h.isLocalDiffeomorph i) _ (hc i)
  let d := hd.diffeomorphOfBijective ⟨fun x y hxy => eq_of_heq (Sigma.mk.inj (h.bijective.injective
    (a₁ := ⟨i, x⟩) (a₂ := ⟨i, y⟩) (congrArg Subtype.val hxy))).2, fun y => by
      obtain ⟨⟨j, x⟩, hx⟩ := h.bijective.surjective y.1
      obtain rfl : j = i := (hc j x).symm.trans ((congrArg c hx).trans y.2)
      exact ⟨x, Subtype.ext hx⟩⟩
  have hde : ∀ x, incl i (d.symm x) = x.1 := fun x => congrArg Subtype.val (d.apply_symm_apply x)
  refine ⟨d.symm, hde, fun x => ?_⟩
  exact Manifold.Orientation.PreservesAt.of_comp_left (h.preserves i _)
    ((preserves_manifoldPartIncl F c i x).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => (hde y).symm))
    ((h.isLocalDiffeomorph i).mdifferentiable (by simp) _)
    (d.symm.contMDiff.mdifferentiableAt (by simp))

end Sheets

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}

/-- **Dual graphs have pictures.** -/
theorem graphsHavePictures (Z : RTTheory k θ D) (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) : GraphsHavePictures Z := by
  intro S S' P P' V F T hP hP' hT M A Ψ incl hM G hG n
  have : IsEmpty (Fin P.count ⊕ Fin P'.count) := by rw [hP, hP']; infer_instance
  have hmarks : ∀ (R : BordismB.ExtendedSurface) (Q : CircleModel θ R) (p : Bool), Q.count = 0 →
      (Q.marked p).marks = ∅ := fun R Q p hQ => by
    have : IsEmpty (Fin Q.count) := hQ ▸ Fin.isEmpty
    exact range_eq_empty _
  have hsurj : ∀ x, ∃ i y, incl i y = x := fun x => by
    obtain ⟨⟨i, y⟩, h⟩ := hM.bijective.surjective x
    exact ⟨i, y, h⟩
  have hinj : Injective Ψ := by
    rintro ⟨x, t⟩ ⟨y, u⟩ h
    obtain ⟨i, x, rfl⟩ := hsurj x
    obtain ⟨j, y, rfl⟩ := hsurj y
    rw [← hM.band_eq, ← hM.band_eq] at h
    obtain ⟨rfl, h'⟩ := Sigma.mk.inj (M.injective_band (a₁ := ⟨i, (x, t)⟩) (a₂ := ⟨j, (y, u)⟩) h)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq h')
    rfl
  have hpos : ∀ p, (F.orientation.prod (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) lineOrientation)
      ).PreservesAt V.orientation Ψ p := by
    rintro ⟨x, t⟩
    obtain ⟨i, x, rfl⟩ := hsurj x
    have hd := (hM.isLocalDiffeomorph i).mdifferentiable (by simp) x
    exact Manifold.Orientation.PreservesAt.of_comp_right (j := Prod.map (incl i) id) (w := (x, t))
      ((hM.preserves i x).prodMap (Manifold.Orientation.preservesAt_id _ _) hd mdifferentiableAt_id)
      ((Manifold.Orientation.preserves_iff_forall_preservesAt.1 (M.preserves_band i)
        (x, t)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun p =>
          hM.band_eq i p.1 p.2)) (hG.1.1.mdifferentiableAt (by simp))
      (hd.prodMap mdifferentiableAt_id)
  obtain ⟨square, core, hdr, L, pos, hcore, -, hrole, -, hface, R, H, hR, -, hH,
    hmap⟩ := exists_filledDrawing Z hθ hD (hmarks _ P true hP) (hmarks _ P' false hP') hT hinj
      hpos hG
  obtain ⟨c, hc⟩ := hM.exists_locallyConstant
  choose e hincl he using hM.exists_diffeomorph hc
  have hdisc := R.nonempty_face_homeomorph hT hdr hcore hface (fun t i => ⟨_, (hrole t i).1⟩)
    fun t => by
      rw [hR t]
      exact exists_centre_siteData A.obj (pos t)
  have hkind : ∀ i, ∃ kind, ∀ Ds : FRS.Double (M.sheet i),
      ((R.part c i).flatGraph.toNetwork (e i) (he i) kind).IsFRS Ds := by
    intro i
    have key : ∀ (B : WallAlgebra θ), B = A → ∀ (X : FRS.WorldSheet k B.obj), IsEmpty X.Bulk →
        IsEmpty X.Bdry → ∀ (e : (manifoldPart F c i).carrier ≃ₘ⟮𝓡 2, 𝓡∂ 2⟯ X.carrier)
          (he : ∀ x, (manifoldPart F c i).orientation.PreservesAt X.orientation e x),
        ∃ kind, ∀ Ds : FRS.Double X, ((R.part c i).flatGraph.toNetwork e he kind).IsFRS Ds := by
      rintro B rfl X _ _ e he
      exact exists_kind_isFRS (R.part c i) (fun t => ⟨pos t.1, hR t.1⟩)
        (R.nonempty_part_face_homeomorph c i hdisc) e he
    exact key _ (hM.algebra_eq i) _ (M.isWallSheet i).isEmpty_bulk
      ⟨fun b => isEmptyElim (M.exists_port i b).choose⟩ (e i) (he i)
  choose kind hkind using hkind
  refine ⟨H, FlatGraph.isPicture M hP hP' e he (fun i => (R.part c i).flatGraph) kind
    (fun i => hkind i (FRS.Double.nonempty (M.sheet i)).some) ?_, hmap n⟩
  rw [hH, R.thickenedFigure_eq_iSup c hG.1]
  refine iSup_congr fun i => congrArg _ (funext fun p => ?_)
  rw [hM.band_eq, hincl]

end FieldTheoryResults.RTDefect

end
