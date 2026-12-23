/-
The orientation of the closed model.
-/
import Canon.Lemmas.CassonGordon.Model.ClosedModel

/-!
# The orientation of the closed model

The orientation of `P` orients the induced free part exactly; on each copy of the filling a sign
makes the orientation of the filling agree with it along the end.  The orientation of the model
so obtained is kept by `G`, and on the core of `P` it is that of `P`.

## Main results

* `CassonGordon.CornerData.exists_orientation_model`.
-/

open Set Function Topology Metric Manifold AlgebraicTopology Pointwise
open scoped Manifold ContDiff

noncomputable section

namespace CassonGordon

namespace CornerData

variable {Γ G P ι Z N : Type} [CommGroup Γ] [CommGroup G] [TopologicalSpace P] [T2Space P]
  [MulAction Γ P] [ContinuousConstSMul Γ P] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) P]
  [Finite ι] [Nonempty ι] [TopologicalSpace Z] [MulAction G Z] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) N] [MulAction G N]
  [Finite Γ] [Finite G] [T2Space Z] [ContinuousConstSMul G Z]
  (C : CornerData Γ P ι) (φ : Γ →* G) (F : Filling φ C.rot Z N)

/-- **The orientation of the closed model**: kept by `G`, and that of `P` on the core. -/
theorem exists_orientation_model {OP : singularChain P 4 → P → Prop} (hOP : IsOrientation OP)
    (hkeep : ∀ h : Γ, MapsOrientation ((Homeomorph.smul h : P ≃ₜ P) : C(P, P)) OP OP) :
    ∃ O : singularChain (C.Model φ F) 4 → C.Model φ F → Prop, IsOrientation O ∧
      (∀ g : G, MapsOrientation ((Homeomorph.smul g : C.Model φ F ≃ₜ C.Model φ F) :
        C(C.Model φ F, C.Model φ F)) O O) ∧
      MapsOrientation (subsetInclusion C.core) (pullbackOrientation (C.coreMap φ F) O) OP := by
  let A := InducedQuotient φ C.Punctured
  let incl : C(C.Punctured, P) := ⟨Subtype.val, continuous_subtype_val⟩
  have hincl : IsOpenEmbedding incl := C.puncture.isOpen.isOpenEmbedding_subtypeVal
  set OY := pullbackOrientation incl OP
  have hOY : IsOrientation OY := hOP.pullback hincl.isLocalHomeomorph
  have hkeepY : ∀ h : Γ, MapsOrientation
      ((Homeomorph.smul h : C.Punctured ≃ₜ C.Punctured) : C(C.Punctured, C.Punctured)) OY OY :=
    fun h => mapsOrientation_pullbackOrientation_of_commute (Homeomorph.smul h).injective
      (Homeomorph.smul h).isOpenMap (gA := ((Homeomorph.smul h : P ≃ₜ P) : C(P, P)))
      (Homeomorph.smul h).injective (fun _ => rfl) (hkeep h)
  set OA := inducedOrientation φ OY
  have hOA : IsOrientation OA := isOrientation_inducedOrientation hOY hkeepY
  have hAkeep := mapsOrientation_smul_inducedOrientation (φ := φ) hOY hkeepY
  -- the signs of the copies
  have ha : IsOpenEmbedding fun p => C.cornerEnd φ (flipLine p) :=
    (C.isOpenEmbedding_cornerEnd φ).comp
      ((Homeomorph.refl (Sheets ι (EndBase φ C.rot))).prodCongr (Homeomorph.neg ℝ)).isOpenEmbedding
  have hs : ∀ q : ι, IsOpenEmbedding (Prod.map (Sheets.mk q) id :
      EndBase φ C.rot × ℝ → Sheets ι (EndBase φ C.rot) × ℝ) :=
    fun q => (Sheets.isOpenEmbedding_mk q).prodMap IsOpenEmbedding.id
  let aq : ι → C(EndBase φ C.rot × ℝ, A) := fun q =>
    ⟨fun p => C.cornerEnd φ (Sheets.mk q p.1, -p.2), (ha.comp (hs q)).continuous⟩
  choose u hu using fun q => F.exists_units_mapsOrientation hOA hAkeep (a := aq q)
    (ha.comp (hs q)) fun g l t => C.cornerEnd_smul φ g q l (-t)
  -- the orientation of the copies
  let fB : ι → C(Z, Sheets ι Z) := fun q =>
    ⟨Sheets.mk q, (Sheets.isOpenEmbedding_mk q).continuous⟩
  let PB : ι → singularChain Z 4 → Z → Prop := fun q => signedOrientation (u q) F.orientation
  have hPB : ∀ q, IsOrientation (PB q) := fun q => F.isOrientation.signed (by norm_num) (u q)
  have hBagree : OrientationsAgree (N := fun _ : ι => Z) fB PB := by
    intro i j a b z z' e hz hz'
    obtain rfl : i = j := (congrArg Sheets.index e :)
    obtain rfl : a = b := (congrArg Sheets.proj e :)
    have h := ((hPB i).homologousRel hz hz').singularChainPush_compl (f := fB i)
      (Sheets.isOpenEmbedding_mk i).injective
    rwa [image_singleton] at h
  set OB := gluedOrientation fB PB
  have hOB : IsOrientation OB := isOrientation_gluedOrientation
    (N := fun _ : ι => Z) (fun q => Sheets.isOpenEmbedding_mk q)
    (fun b => ⟨Sheets.index b, Sheets.proj b, rfl⟩) hPB hBagree
  -- the orientation of the cylinders
  let fE : ι → C(EndBase φ C.rot × ℝ, Sheets ι (EndBase φ C.rot) × ℝ) := fun q =>
    ⟨Prod.map (Sheets.mk q) id, (hs q).continuous⟩
  let PE : ι → singularChain (EndBase φ C.rot × ℝ) 4 → EndBase φ C.rot × ℝ → Prop := fun q =>
    pullbackOrientation (aq q) OA
  have hPE : ∀ q, IsOrientation (PE q) := fun q => hOA.pullback (ha.comp (hs q)).isLocalHomeomorph
  have hEagree : OrientationsAgree (N := fun _ : ι => EndBase φ C.rot × ℝ) fE PE := by
    intro i j a b z z' e hz hz'
    obtain rfl : i = j := (congrArg (fun p => Sheets.index p.1) e :)
    obtain rfl : a = b := (hs i).injective e
    have h := ((hPE i).homologousRel hz hz').singularChainPush_compl (f := fE i) (hs i).injective
    rwa [image_singleton] at h
  set OE := gluedOrientation fE PE
  have hOE : IsOrientation OE := isOrientation_gluedOrientation
    (N := fun _ : ι => EndBase φ C.rot × ℝ) hs
    (fun p => ⟨Sheets.index p.1, (Sheets.proj p.1, p.2), rfl⟩) hPE hEagree
  let a : C(Sheets ι (EndBase φ C.rot) × ℝ, A) := ⟨_, ha.continuous⟩
  let b : C(Sheets ι (EndBase φ C.rot) × ℝ, Sheets ι Z) :=
    ⟨F.sheetsEnd ι, F.isOpenEmbedding_sheetsEnd.continuous⟩
  have haO : MapsOrientation a OE OA :=
    mapsOrientation_gluedOrientation_of_forall ha.injective hOA fun q =>
      show MapsOrientation (aq q) (PE q) OA from
        mapsOrientation_pullbackOrientation_self hOA (ha.comp (hs q)).injective
  have hbO : MapsOrientation b OE OB :=
    mapsOrientation_gluedOrientation_of_forall F.isOpenEmbedding_sheetsEnd.injective hOB
      fun q z p hz => by
        have e : b.comp (fE q) = (fB q).comp
            ⟨F.cylinder, F.isCylinderEnd.isOpenEmbedding.continuous⟩ := rfl
        rw [e, singularChainPush_comp]
        exact mapsOrientation_gluedOrientation (f := fB) (O := PB) q _ _ (hu q z p hz)
  have hBkeep : ∀ g : G,
      MapsOrientation ((Homeomorph.smul g : Sheets ι Z ≃ₜ Sheets ι Z) : C(Sheets ι Z, Sheets ι Z))
        OB OB := fun g =>
    mapsOrientation_gluedOrientation_of_forall (Homeomorph.smul g).injective hOB fun q z x hz => by
      have e : ((Homeomorph.smul g : Sheets ι Z ≃ₜ Sheets ι Z) : C(Sheets ι Z, Sheets ι Z)).comp
          (fB q) = (fB q).comp ((Homeomorph.smul g : Z ≃ₜ Z) : C(Z, Z)) := rfl
      rw [e, singularChainPush_comp]
      exact mapsOrientation_gluedOrientation (f := fB) (O := PB) q _ _
        ((F.mapsOrientation_smul g _ fun _ => rfl).signed (u q) z x hz)
  obtain ⟨O, hO, hlO, -, hsmul⟩ := exists_orientation_glued
    (C.isEquivariantGluing_modelGluing φ F) hOA hOB hOE (a := a) (b := b)
    (by
      rintro x ⟨p, rfl⟩
      exact ⟨flipLine p, congrArg (C.cornerEnd φ) (flipLine_flipLine p)⟩)
    (fun p => by
      refine (inl_end (flipLine p)).trans ?_
      rw [flipLine_flipLine]
      rfl)
    haO hbO
  refine ⟨O, hO, fun g => ?_, ?_⟩
  · exact hsmul g (hAkeep g) (hBkeep g)
  -- the orientation on the core
  let i : C(↥C.core, C.Punctured) :=
    ⟨fun x => ⟨x.1, C.not_mem_range_centre x.2⟩, continuous_subtype_val.subtype_mk _⟩
  have hi : Injective i := fun x y e => Subtype.ext (congrArg Subtype.val e :)
  have hio : IsOpenMap i := fun S hS => by
    refine isOpen_induced_iff.2 ⟨_, C.isOpen_core.isOpenMap_subtype_val S hS, ?_⟩
    ext y
    exact ⟨fun ⟨x, hx, e⟩ => ⟨x, hx, Subtype.ext e⟩,
      fun ⟨x, hx, e⟩ => ⟨x, hx, congrArg Subtype.val e⟩⟩
  intro z x hz
  have h1 := mapsOrientation_pullbackOrientation_of_comp_eq (g := i) hi hio
    (p := C.coreMap φ F) (p' := (C.modelInl φ F).comp (inducedClass φ 1)) (fun _ => rfl) z x hz
  have h2 : MapsOrientation (ContinuousMap.id C.Punctured)
      (pullbackOrientation ((C.modelInl φ F).comp (inducedClass φ 1)) O)
      (pullbackOrientation (inducedClass φ 1) OA) := by
    refine mapsOrientation_pullbackOrientation_of_forall injective_id IsOpenMap.id
      (fun y y' e => congrArg (C.modelInl φ F) e) fun w y hw => ?_
    have : T1Space (C.modelGluing φ F).Space := inferInstanceAs (T1Space (C.Model φ F))
    refine hlO.reflect (C.modelGluing φ F).isOpenEmbedding_inl hOA hO ?_
    rw [← singularChainPush_comp, ← singularChainPush_comp]
    exact hw
  have h3 := h2 _ _ h1
  rw [pullbackOrientation_inducedOrientation hOY hkeepY 1, ← singularChainPush_comp] at h3
  have h4 := mapsOrientation_pullbackOrientation_self (ι := incl) hOP hincl.injective _ _ h3
  rw [← singularChainPush_comp] at h4
  exact h4

end CornerData

end CassonGordon
