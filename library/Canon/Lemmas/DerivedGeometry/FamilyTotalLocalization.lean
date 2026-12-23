import Canon.Lemmas.DerivedGeometry.FamilyRelativeNerve
import Canon.Lemmas.DerivedGeometry.FamilyTupleLocalization
import Canon.Lemmas.FurtherTheory.InfinityCat.LocalizationOfFibres
import Canon.Lemmas.InfinityCat.LocalizationBridgeConverse

/-!
# A family of localisations is one localisation

Let a category `T` over `Cᵒᵖ × Fin_*` have strongly coCartesian lifts, and let a family compare it,
localised at a class `W` on each object of `C`, with the quasi-coherent sheaves of a functor to
prestacks.  Then the functor from `T` to the family of these categories of sheaves is the
localisation at `W`.

## Main results

* `DerivedGeometry.isStableVertical_basePart`: the maps of the class over identities of `C`.
* `DerivedGeometry.isLocalization_of_fibres`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry

open Prestack QCohFibration InfinityCat.RelativeLocalization

variable {C : Type (u + 1)} [Category.{u} C] {T : Type (u + 1)} [Category.{u} T]

/-- The objects of `C` of a category over `Cᵒᵖ × Fin_*`. -/
abbrev operatorObject (pr : T ⥤ Cᵒᵖ × FinPtd.{u + 1}) : T ⥤ Cᵒᵖ :=
  pr ⋙ CategoryTheory.Prod.fst Cᵒᵖ FinPtd.{u + 1}

/-- The maps of a class that lie over identities of `C`. -/
def basePart (pr : T ⥤ Cᵒᵖ × FinPtd.{u + 1}) (W : MorphismProperty T) : MorphismProperty T :=
  fun A _ f => (operatorObject pr).IsHomLift (𝟙 ((operatorObject pr).obj A)) f ∧ W f

variable {pr : T ⥤ Cᵒᵖ × FinPtd.{u + 1}}

/-- A strongly coCartesian map with an isomorphism of pointed sets is strongly coCartesian over
`C`. -/
theorem isStronglyCocartesian_operatorObject {A B : T} {φ : A ⟶ B}
    (h : pr.IsStronglyCocartesian (pr.map φ) φ) [IsIso (pr.map φ).2] :
    (operatorObject pr).IsStronglyCocartesian ((operatorObject pr).map φ) φ where
  toIsHomLift := IsHomLift.map _ _
  universal_property' {D} w g hg := by
    have e : (pr.map φ).1 ≫ w = (pr.map g).1 :=
      @IsHomLift.eq_of_isHomLift _ _ _ _ (operatorObject pr) _ _ _ g hg
    let w' : pr.obj B ⟶ pr.obj D := Prod.mkHom w (inv (pr.map φ).2 ≫ (pr.map g).2)
    have hw : pr.map φ ≫ w' = pr.map g := Prod.ext e (IsIso.hom_inv_id_assoc _ _)
    have : pr.IsHomLift (pr.map φ ≫ w') g := hw ▸ IsHomLift.map pr g
    obtain ⟨χ, ⟨hχ, hfac⟩, huniq⟩ :=
      Functor.IsStronglyCocartesian.universal_property pr (pr.map φ) φ w' _ rfl g
    have hmap : w' = pr.map χ := IsHomLift.eq_of_isHomLift pr w' χ
    refine ⟨χ, ⟨?_, hfac⟩, fun χ' ⟨h₁, h₂⟩ => huniq χ' ⟨?_, h₂⟩⟩
    · rw [show w = (operatorObject pr).map χ from congrArg Prod.fst hmap]
      exact IsHomLift.map _ _
    · have e₁ : w = (pr.map χ').1 :=
        @IsHomLift.eq_of_isHomLift _ _ _ _ (operatorObject pr) _ _ w χ' h₁
      have e₂ : (pr.map φ).2 ≫ (pr.map χ').2 = (pr.map g).2 :=
        congrArg Prod.snd ((pr.map_comp φ χ').symm.trans (congrArg (fun t => pr.map t) h₂))
      rw [show w' = pr.map χ' from Prod.ext e₁ ((IsIso.inv_comp_eq _).2 e₂.symm)]
      exact IsHomLift.map _ _

/-- Maps over identities compose to a map over an identity. -/
theorem isHomLift_id_comp_id {I : Type*} [Category* I] {p : T ⥤ I} {a b c : T} {f : a ⟶ b}
    {g : b ⟶ c} (hf : p.IsHomLift (𝟙 (p.obj a)) f) (hg : p.IsHomLift (𝟙 (p.obj b)) g) :
    p.IsHomLift (𝟙 (p.obj a)) (f ≫ g) := by
  have hb : p.obj b = p.obj a := IsHomLift.codomain_eq p (𝟙 (p.obj a)) f
  refine IsHomLift.of_fac' _ _ _ rfl ((IsHomLift.codomain_eq p (𝟙 (p.obj b)) g).trans hb) ?_
  rw [Functor.map_comp, IsHomLift.fac' p (𝟙 (p.obj a)) f, IsHomLift.fac' p (𝟙 (p.obj b)) g]
  simp

section Lifts

variable (hp : ∀ (a : T) {i : Cᵒᵖ × FinPtd.{u + 1}} (g : pr.obj a ⟶ i),
  ∃ (b : T) (ψ : a ⟶ b), pr.IsStronglyCocartesian g ψ)

include hp

/-- Over every map of `C` there is a strongly coCartesian map that keeps the pointed set. -/
theorem exists_lift_operatorObject (a : T) {c : Cᵒᵖ} (f : (operatorObject pr).obj a ⟶ c) :
    ∃ (b : T) (ψ : a ⟶ b), (operatorObject pr).IsStronglyCocartesian f ψ ∧
      pr.IsStronglyCocartesian (pr.map ψ) ψ ∧ IsIso (pr.map ψ).2 := by
  let g : pr.obj a ⟶ ((c, (pr.obj a).2) : Cᵒᵖ × FinPtd.{u + 1}) := Prod.mkHom f (𝟙 _)
  obtain ⟨b, ψ, hψ⟩ := hp a g
  have := hψ.toIsHomLift
  have hb : pr.obj b = (c, (pr.obj a).2) := IsHomLift.codomain_eq pr g ψ
  have hf := IsHomLift.fac' pr g ψ
  have h₂ : IsIso (pr.map ψ).2 := by
    rw [hf]
    simp only [g, prod_comp, eqToHom_snd]
    infer_instance
  have h' : pr.IsStronglyCocartesian (pr.map ψ) ψ := isStronglyCocartesian_map_self hψ
  refine ⟨b, ψ, isStronglyCocartesian_of_isHomLift_of_self (isStronglyCocartesian_operatorObject h')
    (IsHomLift.of_fac' _ _ _ rfl (congrArg Prod.fst hb) ?_), h', h₂⟩
  refine (congrArg Prod.fst hf).trans ?_
  simp [g, eqToHom_fst]

/-- A map that is strongly coCartesian over `C` is strongly coCartesian, with an isomorphism of
pointed sets. -/
theorem isStronglyCocartesian_of_operatorObject {a b : T} {i j : Cᵒᵖ} {f : i ⟶ j} {φ : a ⟶ b}
    (h : (operatorObject pr).IsStronglyCocartesian f φ) :
    pr.IsStronglyCocartesian (pr.map φ) φ ∧ IsIso (pr.map φ).2 := by
  have := h.toIsHomLift
  obtain rfl := IsHomLift.domain_eq (operatorObject pr) f φ
  obtain ⟨b', ψ, hψ, hψ', hψ₂⟩ := exists_lift_operatorObject hp a f
  let χ := Functor.IsCocartesian.codomainUniqueUpToIso (operatorObject pr) f ψ φ
  have hfac : ψ ≫ χ.hom = φ := Functor.IsCocartesian.fac (operatorObject pr) f ψ φ
  have : pr.IsHomLift (pr.map χ.hom) χ.hom := IsHomLift.map _ _
  have : IsIso (pr.map χ.hom).2 := (CategoryTheory.Prod.snd Cᵒᵖ FinPtd.{u + 1}).map_isIso _
  rw [← hfac, Functor.map_comp]
  exact ⟨inferInstance, inferInstanceAs (IsIso ((pr.map ψ).2 ≫ (pr.map χ.hom).2))⟩

/-- A map whose image is an isomorphism is an isomorphism followed by a map over an identity. -/
theorem exists_isIso_comp_eq {a b : T} (f : a ⟶ b) [IsIso (pr.map f)] :
    ∃ (a' : T) (χ : a ⟶ a') (g : a' ⟶ b), IsIso χ ∧ χ ≫ g = f ∧
      pr.IsHomLift (𝟙 (pr.obj a')) g := by
  obtain ⟨a', χ, hχ⟩ := hp a (pr.map f)
  have : IsIso χ := Functor.IsStronglyCocartesian.isIso_of_base_isIso pr (pr.map f) χ
  have := hχ.toIsHomLift
  have ha : pr.obj a' = pr.obj b := IsHomLift.codomain_eq _ (pr.map f) χ
  refine ⟨a', χ, inv χ ≫ f, inferInstance, IsIso.hom_inv_id_assoc χ f,
    IsHomLift.of_fac' _ _ _ rfl ha.symm ?_⟩
  have e := IsHomLift.fac' pr (pr.map f) χ
  simp only [Functor.map_comp, Functor.map_inv]
  rw [IsIso.inv_comp_eq, e]
  simp

variable {W : MorphismProperty T} [W.RespectsIso]
  (hWiso : ∀ ⦃a b : T⦄ (f : a ⟶ b), W f → IsIso (pr.map f))
  (hW : IsStableVertical pr (verticalPart pr W))

include hWiso hW

/-- A class of maps over isomorphisms is closed under composition if its part over identities
is. -/
theorem comp_mem_of_verticalPart {a b c : T} (f : a ⟶ b) (g : b ⟶ c) (hf : W f) (hg : W g) :
    W (f ≫ g) := by
  have := hWiso g hg
  obtain ⟨b', χ, g', hχ, rfl, hg'⟩ := exists_isIso_comp_eq hp g
  have h₁ : W (f ≫ χ) := MorphismProperty.RespectsIso.postcomp W χ f hf
  have h₂ : W g' := (MorphismProperty.cancel_left_of_respectsIso W χ g').1 hg
  have := hWiso _ h₁
  obtain ⟨a', ξ, f', hξ, hf', hf''⟩ := exists_isIso_comp_eq hp (f ≫ χ)
  have h₃ : W f' := (MorphismProperty.cancel_left_of_respectsIso W ξ f').1 (hf' ▸ h₁)
  rw [← Category.assoc, ← hf', Category.assoc]
  exact MorphismProperty.RespectsIso.precomp W ξ _
    (hW.comp f' g' ⟨hf'', h₃⟩ ⟨hg', h₂⟩).2

/-- **The maps of a stable class over identities of `C` are stable.** -/
theorem isStableVertical_basePart : IsStableVertical (operatorObject pr) (basePart pr W) where
  vertical _ _ _ hf := hf.1
  iso a b f _ hf := ⟨hf, by
    have h : W (𝟙 a) := (hW.iso (𝟙 a) inferInstance).2
    simpa using MorphismProperty.RespectsIso.postcomp W f (𝟙 a) h⟩
  comp a b d f g hf hg :=
    ⟨isHomLift_id_comp_id hf.1 hg.1, comp_mem_of_verticalPart hp hWiso hW f g hf.2 hg.2⟩
  transport a a' b b' i j g φ φ' w w' hφ hφ' hw' hsq hw := by
    obtain ⟨h₁, i₁⟩ := isStronglyCocartesian_of_operatorObject hp hφ
    obtain ⟨h₂, i₂⟩ := isStronglyCocartesian_of_operatorObject hp hφ'
    obtain rfl := IsHomLift.domain_eq (operatorObject pr) (𝟙 j) w'
    refine ⟨hw', ?_⟩
    have := hWiso w hw.2
    have : IsIso (pr.map w').1 := by
      rw [show (pr.map w').1 = _ from IsHomLift.fac' (operatorObject pr)
        (𝟙 ((operatorObject pr).obj a')) w']
      infer_instance
    have e : (pr.map φ).2 ≫ (pr.map w').2 = (pr.map w).2 ≫ (pr.map φ').2 :=
      congrArg Prod.snd ((pr.map_comp φ w').symm.trans
        ((congrArg (fun t => pr.map t) hsq).trans (pr.map_comp w φ')))
    have : IsIso (pr.map w).2 := (CategoryTheory.Prod.snd Cᵒᵖ FinPtd.{u + 1}).map_isIso (pr.map w)
    have : IsIso (pr.map w').2 := by
      rw [(IsIso.eq_inv_comp (pr.map φ).2).2 e]
      infer_instance
    have : IsIso (pr.map w') := (isIso_prod_iff _ _).2 ⟨inferInstance, inferInstance⟩
    obtain ⟨a₁, χ, v, hχ, hv, hv'⟩ := exists_isIso_comp_eq hp w
    obtain ⟨a₁', χ', v', hχ', hv₁, hv₁'⟩ := exists_isIso_comp_eq hp w'
    have hWv : W v := (MorphismProperty.cancel_left_of_respectsIso W χ v).1 (hv ▸ hw.2)
    let θ : a₁ ⟶ a₁' := inv χ ≫ φ ≫ χ'
    have hθ : pr.IsStronglyCocartesian (pr.map θ) θ := by
      have : pr.IsHomLift (pr.map (inv χ)) (inv χ) := IsHomLift.map _ _
      have : pr.IsHomLift (pr.map χ') χ' := IsHomLift.map _ _
      simp only [θ, Functor.map_comp]
      infer_instance
    have hsq' : θ ≫ v' = v ≫ φ' := by
      simp only [θ, Category.assoc]
      rw [hv₁, hsq, ← hv, Category.assoc, IsIso.inv_hom_id_assoc]
    rw [← hv₁]
    refine MorphismProperty.RespectsIso.precomp W χ' v' (hW.transport (pr.map θ) θ φ' v v' hθ ?_
      hv₁' hsq' ⟨hv', hWv⟩).2
    have hb : pr.obj b = pr.obj a₁ := IsHomLift.codomain_eq pr (𝟙 (pr.obj a₁)) v
    have hb' : pr.obj b' = pr.obj a₁' := IsHomLift.codomain_eq pr (𝟙 (pr.obj a₁')) v'
    refine isStronglyCocartesian_of_isHomLift_of_self h₂ (IsHomLift.of_fac' _ _ _ hb hb' ?_)
    have e₃ := (pr.map_comp θ v').symm.trans
      ((congrArg (fun t => pr.map t) hsq').trans (pr.map_comp v φ'))
    rw [IsHomLift.fac' pr (𝟙 (pr.obj a₁)) v, IsHomLift.fac' pr (𝟙 (pr.obj a₁')) v'] at e₃
    simp only [Category.id_comp, eqToHom_trans] at e₃
    exact (eqToHom_comp_iff _ _ _).1 e₃.symm

omit hW in
/-- A functor that inverts the maps of the class over identities of `C` inverts the class. -/
theorem isInvertibleEdge_of_basePart {E : SSet.{u + 1}} [Quasicategory E] (F : nerve T ⟶ E)
    (hF : ∀ e, nerveEdges (basePart pr W) e → E.IsInvertibleEdge (F.app _ e)) (e : (nerve T) _⦋1⦌)
    (he : W (e : ComposableArrows T 1).hom) : E.IsInvertibleEdge (F.app _ e) := by
  obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  have := hWiso f he
  obtain ⟨a', χ, g, hχ, rfl, hg⟩ := exists_isIso_comp_eq hp f
  refine isInvertibleEdge_app_comp F (LocalizationExistence.isInvertibleEdge_app F
    (isInvertibleEdge_nerve_mk₁ χ))
      (hF _ ⟨?_, (MorphismProperty.cancel_left_of_respectsIso W χ g).1 he⟩)
  have hb : pr.obj b = pr.obj a' := IsHomLift.codomain_eq pr (𝟙 (pr.obj a')) g
  refine IsHomLift.of_fac' _ _ _ rfl (congrArg Prod.fst hb) ?_
  refine (congrArg Prod.fst (IsHomLift.fac' pr (𝟙 (pr.obj a')) g)).trans ?_
  simp [eqToHom_fst]
  rfl

end Lifts

section Localization

/-- The chains of the small category are those of `C`. -/
def smallChains : nerve (AsSmall.{u + 1} Cᵒᵖ) ⟶ nerve Cᵒᵖ where
  app _ := ↾fun s => (s ⋙ AsSmall.down : ComposableArrows Cᵒᵖ _)
  naturality _ _ _ := rfl

instance : IsIso (smallChains (C := C)) :=
  ⟨{ app := fun _ => ↾fun s => (s ⋙ AsSmall.up : ComposableArrows (AsSmall.{u + 1} Cᵒᵖ) _),
     naturality := fun _ _ _ => rfl }, rfl, rfl⟩

variable {k : Type u} [CommRing k] [Algebra ℚ k] {G : C ⥤ Prestack k}

variable (G) in
/-- The objects of `C` of the family of the categories `QCoh (G c)`. -/
abbrev totalObject : total G ⟶ nerve Cᵒᵖ :=
  Export.relativeNerve.proj (diagram G) ≫ smallChains

/-- Quasi-coherent sheaves and their tuples form a quasicategory. -/
theorem quasicategory_qcohTensor (Y : Prestack k) :
    Quasicategory (QCohTensor Y : SSet.{u + 1}) :=
  have := quasicategory_dgAlgebra k
  have := (isSymmetricMonoidal_qcohProj
    (isCoCartesianFamily_moduleFamilyProj k) Y).isCoCartesianFibration.1
  quasicategory_of_innerFibration (qcohProj Y)

variable {W : MorphismProperty T}
  {Λ : ∀ c, (operatorFibre pr c : SSet.{u + 1}) ⟶ QCohTensor (G.obj c)} {Ψ : nerve T ⟶ total G}

/-- The functor of an object is the restriction to the fibre over it. -/
theorem isLocalizationAt_fibreLift_of_isLocalization (c : C)
    (hb : Ψ ≫ totalObject G = nerveMap (operatorObject pr))
    (hΛ : Λ c ≫ inclusion G c = (operatorFibre pr c).ι ≫ Ψ)
    (h : InfinityCat.IsLocalization (Λ c) {e | W (show ComposableArrows T 1 from e.1).hom}) :
    IsLocalizationAt (nerveEdges ((basePart pr W).inverseImage Functor.Fiber.fiberInclusion))
      (fibreLift hb (op c)) := by
  let ν := nerveFamilyFibreIso pr c
  let v : (QCohTensor (G.obj c) : SSet.{u + 1}) ≅
      (fibre (totalObject G) (nerveEquiv.symm (op c)) : SSet.{u + 1}) :=
    InfinityCat.Monadicity.fibreValueIso (diagram G) smallChains (AsSmall.up.obj (op c))
  have hv : v.hom ≫ (fibre (totalObject G) (nerveEquiv.symm (op c))).ι = inclusion G c := rfl
  have e : fibreLift hb (op c) = ν.hom ≫ Λ c ≫ v.hom := by
    refine (cancel_mono (fibre (totalObject G) (nerveEquiv.symm (op c))).ι).1
      ((fibreLift_ι hb (op c)).trans ?_)
    simp only [Category.assoc]
    rw [hv, hΛ, ← Category.assoc, nerveFamilyFibreIso_hom_ι]
  have := quasicategory_qcohTensor (G.obj c)
  have := quasicategory_of_iso v
  have := quasicategory_of_iso ν
  rw [e]
  refine isLocalizationAt_iso_comp ν (fun x => ⟨fun hx => ⟨?_, hx⟩, fun hx => hx.2⟩)
    (isLocalizationAt_comp_of_isEquivalence (isLocalizationAt_mem_of_isLocalization h)
      (isEquivalence_of_isIso v.hom))
  obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective x
  have := f.2
  have ha : (operatorObject pr).obj a.1 = op c := a.2
  exact (congrArg (fun i => (operatorObject pr).IsHomLift (𝟙 i) f.1) ha).mpr f.2

/-- **A functor whose restrictions to the objects of `C` are localisations is a localisation.** -/
theorem isLocalization_of_fibres (hp : ∀ (a : T) {i : Cᵒᵖ × FinPtd.{u + 1}} (g : pr.obj a ⟶ i),
      ∃ (b : T) (ψ : a ⟶ b), pr.IsStronglyCocartesian g ψ) [W.RespectsIso]
    (hWiso : ∀ ⦃a b : T⦄ (f : a ⟶ b), W f → IsIso (pr.map f))
    (hW : IsStableVertical pr (verticalPart pr W))
    (hΨ : Ψ ≫ QCohFibration.proj G = lift (operatorToSmall pr) (operatorToNFin pr))
    (hcc : ∀ {A B : T} (φ : A ⟶ B), pr.IsStronglyCocartesian (pr.map φ) φ →
      IsCoCartesianEdge (QCohFibration.proj G) (Ψ.app _ (ComposableArrows.mk₁ φ)))
    (hΛ : ∀ c, Λ c ≫ inclusion G c = (operatorFibre pr c).ι ≫ Ψ)
    (h : ∀ c, InfinityCat.IsLocalization (Λ c)
      {e | W (show ComposableArrows T 1 from e.1).hom}) :
    InfinityCat.IsLocalization Ψ {e | W (e : ComposableArrows T 1).hom} := by
  have hq : IsCoCartesianFibration (totalObject G) :=
    InfinityCat.Monadicity.isCoCartesianFibration_proj_comp (fun _ => quasicategory_qcohTensor _) _
  have := hq.1
  have : Quasicategory (total G) := quasicategory_of_innerFibration (totalObject G)
  have hb : Ψ ≫ totalObject G = nerveMap (operatorObject pr) :=
    congrArg (fun t => t ≫ fst _ _ ≫ smallChains) hΨ
  refine isLocalization_of_isLocalizationAt_mem (isLocalizationAt_of_generated
    (FurtherTheory.isLocalizationAt_of_large_fibres (fun a c f => ?_)
      (isStableVertical_basePart hp hWiso hW) hq hb fun c =>
        isLocalizationAt_fibreLift_of_isLocalization c.unop hb (hΛ c.unop) (h c.unop))
    (fun _ he => he.2) fun E _ F => isInvertibleEdge_of_basePart hp hWiso F)
  obtain ⟨b, ψ, h₁, h₂, h₃⟩ := exists_lift_operatorObject hp a f
  refine ⟨b, ψ, h₁, InfinityCat.Monadicity.isCoCartesianEdge_comp_iso _
    ((hcc ψ h₂).comp_of_app (q := fst _ _) (isCoCartesianEdge_fst_of_invertible ?_))⟩
  have e : ((QCohFibration.proj G).app _ (Ψ.app (op ⦋1⦌) (ComposableArrows.mk₁ ψ))).2 =
      ComposableArrows.mk₁ (pr.map ψ).2 :=
    (congrArg (fun t : nerve T ⟶ nerve (AsSmall.{u + 1} Cᵒᵖ) ⊗ NFin.{u + 1} =>
      (t.app (op ⦋1⦌) (ComposableArrows.mk₁ ψ)).2) hΨ).trans (ComposableArrows.ext₁ rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm)
  rw [e]
  exact isInvertibleEdge_nerve_mk₁ (pr.map ψ).2

end Localization

end DerivedGeometry
