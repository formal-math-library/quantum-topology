import Canon.Lemmas.DerivedGeometry.BaseChange.FlatPushout
import Canon.Lemmas.DerivedGeometry.Sieves.EtaleCobaseChange
import Canon.Lemmas.InfinityCat.CorepresentedFibreProductClasses
import Canon.Lemmas.InfinityCat.PullbackCoproductClasses

/-!
# Coproducts over a corepresented left fibration, on models

When semifree algebras model animated algebras, let `L` be a left fibration over animated algebras
corepresented over an algebra with model `R` and let a vertex `b` of `L` be modelled by a cell
extension `E` of `R`.  The coproduct of `b` and a vertex `s`, the end of the strongly initial
vertex of the fibre product of left fibrations corepresented by them, is modelled by the cobase
change of `E` along a model of `s`, with its two arrows.

## Main results

* `DerivedGeometry.AffineDescent.exists_coproduct_push`.
-/

universe u

open CategoryTheory Limits SSet Simplicial SimplicialCategory Opposite CoherentNerve InfinityCat
  CommDGAlgCat

open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat

/-- The image of a class followed by that of an arrow over a map. -/
theorem imageClass_comp_imageClass_comp_eqToHom {A Y S : SSet.{u}} [Quasicategory A]
    [Quasicategory Y] {f : A ⟶ Y} {π : Y ⟶ S} {φ : A ⟶ S} (h : f ≫ π = φ) {y : Y _⦋0⦌}
    {a₀ a₁ : A _⦋0⦌} (j : hoObj y ⟶ hoObj (f.app _ a₀)) (c : hoObj a₀ ⟶ hoObj a₁) {y₁ : Y _⦋0⦌}
    (e₁ : f.app _ a₁ = y₁) {s₀ s₁ : S _⦋0⦌} (h₀ : φ.app _ a₀ = s₀) (h₁ : φ.app _ a₁ = s₁)
    {i : hoObj (π.app _ y) ⟶ hoObj s₀} {m : hoObj s₀ ⟶ hoObj s₁}
    (hc : imageClass φ c ≫ eqToHom (congrArg hoObj h₁) = eqToHom (congrArg hoObj h₀) ≫ m)
    (ea : π.app _ (f.app _ a₀) = s₀) (e : π.app _ y₁ = s₁)
    (hj : imageClass π j ≫ eqToHom (congrArg hoObj ea) = i) :
    imageClass π (j ≫ imageClass f c ≫ eqToHom (congrArg hoObj e₁)) ≫
      eqToHom (congrArg hoObj e) = i ≫ m := by
  subst h e₁ h₀ h₁
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hc hj ⊢
  rw [imageClass_comp, imageClass_imageClass, hc]
  exact (Category.comp_id _).trans (congrArg (· ≫ m) ((Category.comp_id _).symm.trans hj))

/-- The end of the image of an arrow of a slice under an edge. -/
theorem imageClass_edgeClass_comp_eqToHom {A S : SSet.{u}} [Quasicategory A] (φ : A ⟶ S)
    {a₀ a₁ : A _⦋0⦌} (η : Edge a₀ a₁) {s₀ s₁ : S _⦋0⦌} (ε : Edge s₀ s₁)
    (hη : φ.app _ η.edge = ε.edge) (h₀ : φ.app _ a₀ = s₀) (h₁ : φ.app _ a₁ = s₁) :
    imageClass φ (edgeClass η) ≫ eqToHom (congrArg hoObj h₁) =
      eqToHom (congrArg hoObj h₀) ≫ edgeClass ε :=
  edgeClass_comp_eqToHom (η.map φ) ε hη h₀ h₁

/-- The end of an edge over another one. -/
theorem app_target_eq_of_app_edge {A S : SSet.{u}} {φ : A ⟶ S} {a₀ a₁ : A _⦋0⦌} (η : Edge a₀ a₁)
    {s₀ s₁ : S _⦋0⦌} (ε : Edge s₀ s₁) (hη : φ.app _ η.edge = ε.edge) : φ.app _ a₁ = s₁ :=
  (η.map φ).tgt_eq.symm.trans ((congrArg (S.δ 0) hη).trans ε.tgt_eq)

end InfinityCat

namespace DerivedGeometry.AffineDescent

variable {k : Type u} [CommRing k] [Algebra ℚ k]

open CellExtension in
/-- **The coproduct over a corepresented left fibration is modelled by the cobase change.** -/
theorem exists_coproduct_push (hT : InfinityCat.IsEquivalence (toAnimated k)) {L Y P : SSet.{u + 1}}
    {p : L ⟶ animatedAlgebras k} (hp : leftFibrations p) {x : L _⦋0⦌} (hx : IsStronglyInitial x)
    {g : Y ⟶ L} {h : P ⟶ L} (hg : leftFibrations g) (hh : leftFibrations h) {y : Y _⦋0⦌}
    (hy : IsStronglyInitial y) {q : P _⦋0⦌} (hq : IsStronglyInitial q)
    {R : (semifreeAlgebras k).Obj} (ix : hoObj (p.app _ x) ≅ modelled R) (E : CellExtension R.1)
    (ib : hoObj (p.app _ (h.app _ q)) ≅ modelled (semifreeTotal E))
    {β : hoObj x ⟶ hoObj (h.app _ q)}
    (hβ : imageClass p β ≫ ib.hom = ix.hom ≫ modelledMap (Y := semifreeTotal E) E.incl) :
    ∃ (F : CellExtension R.1) (ia : hoObj (p.app _ (g.app _ y)) ≅ modelled (semifreeTotal F))
      (v : L _⦋0⦌) (i₁ : hoObj (g.app _ y) ⟶ hoObj v) (i₂ : hoObj (h.app _ q) ⟶ hoObj v)
      (iv : hoObj (p.app _ v) ≅ modelled (semifreePushout F E)),
      (∀ α : hoObj x ⟶ hoObj (g.app _ y),
        imageClass p α ≫ ia.hom = ix.hom ≫ modelledMap (Y := semifreeTotal F) F.incl) ∧
      (∀ z : L _⦋0⦌, Function.Bijective fun t : hoObj v ⟶ hoObj z => (i₁ ≫ t, i₂ ≫ t)) ∧
      (∃ z : (pullback g h) _⦋0⦌, IsStronglyInitial z ∧
        g.app _ ((pullback.fst g h).app _ z) = v) ∧
      imageClass p i₁ ≫ iv.hom =
        ia.hom ≫ modelledMap (Y := semifreePushout F E) (E.push F.incl).incl ∧
      imageClass p i₂ ≫ iv.hom =
        ib.hom ≫ modelledMap (Y := semifreePushout F E) (E.pushHom F.incl) := by
  have := animatedAlgebras.quasicategory k
  have hDG : Quasicategory (SimplicialNerve (semifreeAlgebras k).Obj) := quasicategory_dgAlgebra k
  have : Quasicategory (DGAlgebra k) := hDG
  have : ∀ U V : (semifreeAlgebras k).Obj, SSet.KanComplex (sHom U V) :=
    fun U V => kanComplex_mapsUnderForms V.1 U.2
  have := hp.innerFibration
  have : Quasicategory L := quasicategory_of_innerFibration p
  have := hg.innerFibration
  have := hh.innerFibration
  have : Quasicategory Y := quasicategory_of_innerFibration g
  have : Quasicategory P := quasicategory_of_innerFibration h
  obtain ⟨a⟩ := hx.nonempty_edge (g.app _ y)
  obtain ⟨F, ia, hia⟩ := exists_modelledMap_incl hT (a.map p) ix
  have hα : ∀ α : hoObj x ⟶ hoObj (g.app _ y),
      imageClass p α ≫ ia.hom = ix.hom ≫ modelledMap (Y := semifreeTotal F) F.incl := fun α => by
    rw [hx.hom_eq α (edgeClass a)]
    exact hia
  let εa : Edge (vertexOf R) (vertexOf (semifreeTotal F)) :=
    morphismEdge (homOfMap (X := R) (Y := semifreeTotal F) F.incl)
  let εb : Edge (vertexOf R) (vertexOf (semifreeTotal E)) :=
    morphismEdge (homOfMap (X := R) (Y := semifreeTotal E) E.incl)
  obtain ⟨w, hw, hwa, hwb⟩ := exists_isStronglyInitial_pullback_restrictSlice F E
  let jx : hoObj (p.app _ x) ⟶ hoObj ((toAnimated k).app _ (vertexOf R)) := ix.hom
  let jy : hoObj (p.app _ (g.app _ y)) ⟶
      hoObj ((toAnimated k).app _ (vertexOf (semifreeTotal F))) := ia.hom
  let jq : hoObj (p.app _ (h.app _ q)) ⟶
      hoObj ((toAnimated k).app _ (vertexOf (semifreeTotal E))) := ib.hom
  have : IsIso jx := ix.isIso_hom
  have : IsIso jy := ia.isIso_hom
  have : IsIso jq := ib.isIso_hom
  obtain ⟨z, fa, fb, hz, hfa, hfb, hza, hzb, -, ⟨ja, ea, hja⟩, jb, eb, hjb⟩ :=
    SSet.leftFibrations.exists_isStronglyInitial_pullback_of_classes hT hp hx hg hh
      (leftFibrations_restrictSlice_incl F) (leftFibrations_restrictSlice_incl E) hy hq
      (HomInitial.isStronglyInitial_identity _) (HomInitial.isStronglyInitial_identity _) εa εb
      (restrictSlice_identity _) (restrictSlice_identity _) jx jy jq (edgeClass a)
      (hα _) β hβ hw
  obtain ⟨ηa, hηa⟩ := altSlice.exists_edge_identity
    (morphismEdge (homOfMap (X := semifreeTotal F) (Y := semifreePushout F E) (E.push F.incl).incl))
  obtain ⟨ηb, hηb⟩ := altSlice.exists_edge_identity
    (morphismEdge (homOfMap (X := semifreeTotal E) (Y := semifreePushout F E) (E.pushHom F.incl)))
  have hA : leftFibrations (altSlice.forget (SSet.const (vertexOf (semifreeTotal F)) :
      (Δ[0] : SSet.{u + 1}) ⟶ DGAlgebra k)) := altSlice.leftFibrations_forget _
  have hB : leftFibrations (altSlice.forget (SSet.const (vertexOf (semifreeTotal E)) :
      (Δ[0] : SSet.{u + 1}) ⟶ DGAlgebra k)) := altSlice.leftFibrations_forget _
  have hiA := hA.innerFibration
  have hiB := hB.innerFibration
  have : Quasicategory (underSlice (semifreeTotal F)) :=
    @quasicategory_of_innerFibration _ _
      (altSlice.forget (SSet.const (vertexOf (semifreeTotal F)) :
        (Δ[0] : SSet.{u + 1}) ⟶ DGAlgebra k)) hiA hDG
  have : Quasicategory (underSlice (semifreeTotal E)) :=
    @quasicategory_of_innerFibration _ _
      (altSlice.forget (SSet.const (vertexOf (semifreeTotal E)) :
        (Δ[0] : SSet.{u + 1}) ⟶ DGAlgebra k)) hiB hDG
  let ka := ja ≫ imageClass fa (edgeClass ηa) ≫
    eqToHom (congrArg hoObj ((congrArg (fa.app _) hwa).symm.trans hza.symm))
  let kb := jb ≫ imageClass fb (edgeClass ηb) ≫
    eqToHom (congrArg hoObj ((congrArg (fb.app _) hwb).symm.trans hzb.symm))
  have hfa' : fa ≫ g ≫ p = altSlice.forget _ ≫ toAnimated k :=
    hfa.trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (restrictSlice_forget _)))
  have hfb' : fb ≫ h ≫ p = altSlice.forget _ ≫ toAnimated k :=
    hfb.trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (restrictSlice_forget _)))
  have hv : p.app _ (g.app _ ((pullback.fst g h).app _ z)) =
      (toAnimated k).app _ (vertexOf (semifreePushout F E)) := by
    refine (congrArg ((g ≫ p).app _) (hza.trans (congrArg (fa.app _) hwa))).trans ?_
    refine (congrArg (fun φ : underSlice (semifreeTotal F) ⟶ animatedAlgebras k =>
      φ.app _ _) hfa').trans ?_
    exact congrArg ((toAnimated k).app _) (app_target_eq_of_app_edge ηa _ hηa)
  refine ⟨F, ia, g.app _ ((pullback.fst g h).app _ z), imageClass g ka,
    imageClass h kb ≫ eqToHom (congrArg hoObj (snd_app_pullback z)), eqToIso (congrArg hoObj hv),
    hα, fun t => ?_, ⟨z, hz, rfl⟩, ?_, ?_⟩
  · refine ⟨fun u u' huu => ?_, fun c => ?_⟩
    · simp only [Prod.mk.injEq] at huu
      exact (existsUnique_of_isStronglyInitial_pullback hg hh hy hq hz ka kb t _ _).unique
        ⟨huu.1, huu.2⟩ ⟨rfl, rfl⟩
    · obtain ⟨u, hu, -⟩ :=
        existsUnique_of_isStronglyInitial_pullback hg hh hy hq hz ka kb t c.1 c.2
      exact ⟨u, Prod.ext hu.1 hu.2⟩
  · rw [imageClass_imageClass]
    exact imageClass_comp_imageClass_comp_eqToHom hfa' ja (edgeClass ηa)
      ((congrArg (fa.app _) hwa).symm.trans hza.symm) rfl
      (congrArg ((toAnimated k).app _) (app_target_eq_of_app_edge ηa _ hηa))
      (imageClass_edgeClass_comp_eqToHom _ ηa ((morphismEdge (homOfMap (X := semifreeTotal F)
        (Y := semifreePushout F E) (E.push F.incl).incl)).map (toAnimated k))
        (congrArg ((toAnimated k).app _) hηa) rfl (congrArg ((toAnimated k).app _) (app_target_eq_of_app_edge ηa _ hηa))) ea hv hja
  · have hcomp : imageClass p (imageClass h kb ≫ eqToHom (congrArg hoObj (snd_app_pullback z))) =
        imageClass (h ≫ p) kb ≫ eqToHom (congrArg hoObj (congrArg (p.app _) (snd_app_pullback z))) := by
      rw [← imageClass_imageClass h p kb]
      generalize snd_app_pullback z = e
      revert e
      generalize g.app _ ((pullback.fst g h).app _ z) = v
      rintro rfl
      simp
    rw [hcomp]
    refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (eqToHom_trans _ (congrArg hoObj hv)))).trans ?_
    exact imageClass_comp_imageClass_comp_eqToHom hfb' jb (edgeClass ηb)
      ((congrArg (fb.app _) hwb).symm.trans hzb.symm) rfl
      (congrArg ((toAnimated k).app _) (app_target_eq_of_app_edge ηb _ hηb))
      (imageClass_edgeClass_comp_eqToHom _ ηb ((morphismEdge (homOfMap (X := semifreeTotal E)
        (Y := semifreePushout F E) (E.pushHom F.incl))).map (toAnimated k))
        (congrArg ((toAnimated k).app _) hηb) rfl (congrArg ((toAnimated k).app _) (app_target_eq_of_app_edge ηb _ hηb))) eb
        ((congrArg (p.app _) (snd_app_pullback z)).trans hv) hjb

end DerivedGeometry.AffineDescent

end
