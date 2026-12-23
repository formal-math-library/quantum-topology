import Canon.DerivedGeometry.CrystalComparison
import Canon.Lemmas.DerivedGeometry.EmptyFamilyComparison
import Canon.Lemmas.DerivedGeometry.QCohFibration.SectionsOfBase
import Canon.Lemmas.SatakeTheory.ForgetfulFunctor.Values

/-!
# Invariants of objects in a localisation over a base

Let a functor over `Cᵒᵖ × Fin_*` be a localisation.  Then objects of one fibre with equivalent
images in the fibre have isomorphic images under every functor on the fibre that inverts the maps.

## Main results

* `DerivedGeometry.nonempty_iso_of_isLocalization_fibre`
* `DerivedGeometry.nonempty_iso_of_isLocalization_family`: the case of the family of the categories
  of sheaves on the values of a functor to prestacks.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat InfinityCat.RelativeLocalization

noncomputable section

namespace DerivedGeometry

variable {C : Type (u + 1)} [Category.{u} C] {T : Type (u + 1)} [Category.{u} T]
  {pr : T ⥤ Cᵒᵖ × FinPtd.{u + 1}} {i : Cᵒᵖ × FinPtd.{u + 1}}

/-- Maps in a fibre lie over identities. -/
theorem verticalPart_fiber_iff {W : MorphismProperty T} {x y : pr.Fiber i} (f : x ⟶ y) :
    verticalPart pr W f.1 ↔ W f.1 := by
  obtain ⟨a, rfl⟩ := x
  exact and_iff_right f.2

/-- **Objects of a fibre with equivalent images in a localisation have isomorphic images under
every functor on the fibre that inverts the maps.** -/
theorem nonempty_iso_of_isLocalization_fibre
    (hp : ∀ (a : T) {i : Cᵒᵖ × FinPtd.{u + 1}} (g : pr.obj a ⟶ i),
      ∃ (b : T) (ψ : a ⟶ b), pr.IsStronglyCocartesian g ψ)
    {W : MorphismProperty T} [W.RespectsIso]
    (hWiso : ∀ ⦃a b : T⦄ (f : a ⟶ b), W f → IsIso (pr.map f))
    (hW : IsStableVertical pr (verticalPart pr W)) {E : SSet.{u + 1}}
    {q : E ⟶ nerve (Cᵒᵖ × FinPtd.{u + 1})} {Φ : nerve T ⟶ E} (hΦ : Φ ≫ q = nerveMap pr)
    (h : InfinityCat.IsLocalization Φ {e | W (show ComposableArrows T 1 from e).hom})
    {A : Type (u + 1)} [Category.{u} A] {D : Type (u + 1)} [Category.{u} D]
    (Ψ : A ⥤ pr.Fiber i) [Ψ.IsEquivalence] {H : A ⥤ D}
    (hH : ∀ ⦃x y : A⦄ (f : x ⟶ y), verticalPart pr W (Ψ.map f).1 → IsIso (H.map f)) {x y : A}
    {v w : (fibre q (nerveEquiv.symm i) : SSet.{u + 1}) _⦋0⦌}
    (hv : v.1 = Φ.app (op ⦋0⦌) (ComposableArrows.mk₀ (Ψ.obj x).1))
    (hw : w.1 = Φ.app (op ⦋0⦌) (ComposableArrows.mk₀ (Ψ.obj y).1))
    (e : (fibre q (nerveEquiv.symm i) : SSet.{u + 1}).VertexIso v w) :
    Nonempty (H.obj x ≅ H.obj y) := by
  have := h.1
  have hloc : IsLocalizationAt (nerveEdges (verticalPart pr W)) Φ :=
    (isLocalizationAt_vertical_iff.{u, u + 1} hp hWiso Φ).2
      (isLocalizationAt_mem_of_isLocalization h)
  have := (exists_fibre_localization hp hW hΦ hloc).1.1
  have := quasicategory_fibre q (nerveEquiv.symm i)
  have key := isLocalization_of_isLocalizationAt_mem (isLocalizationAt_fibreLift hp hW hΦ hloc i)
  have hz : ∀ (z : A) {t : (fibre q (nerveEquiv.symm i) : SSet.{u + 1}) _⦋0⦌},
      t.1 = Φ.app (op ⦋0⦌) (ComposableArrows.mk₀ (Ψ.obj z).1) →
        (fibreLift hΦ i).app (op ⦋0⦌) (ComposableArrows.mk₀ (Ψ.obj z)) = t := fun z t ht => by
    have e₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (fibreLift_ι hΦ i) (op ⦋0⦌))
      (ComposableArrows.mk₀ (Ψ.obj z))
    have e₂ := congrArg (Φ.app (op ⦋0⦌)) (nerveMap_app_mk₀
      (Functor.Fiber.fiberInclusion : pr.Fiber i ⥤ T) (Ψ.obj z))
    exact Subtype.ext (e₁.trans (e₂.trans ht.symm))
  have hH' : ∀ ⦃a b : pr.Fiber i⦄ (f : a ⟶ b), (verticalPart pr W).inverseImage
      (Functor.Fiber.fiberInclusion : pr.Fiber i ⥤ T) f → IsIso ((Ψ.inv ⋙ H).map f) :=
    fun a b f hf => hH _ ((verticalPart_fiber_iff _).2
      (((W.inverseImage (Functor.Fiber.fiberInclusion : pr.Fiber i ⥤ T)).arrow_mk_iso_iff
        (Arrow.isoMk (Ψ.asEquivalence.counitIso.app a) (Ψ.asEquivalence.counitIso.app b)
          (Ψ.asEquivalence.counitIso.hom.naturality f).symm)).2 hf.2))
  obtain ⟨j⟩ := SatakeTheory.nonempty_iso_of_isLocalization key (x := Ψ.obj x) (y := Ψ.obj y)
    (by rwa [hz x hv, hz y hw]) hH'
  exact ⟨H.mapIso (Ψ.asEquivalence.unitIso.app x) ≪≫ j ≪≫
    H.mapIso (Ψ.asEquivalence.unitIso.app y).symm⟩

section Family

variable {k : Type u} [CommRing k] [Algebra ℚ k] {G : C ⥤ Prestack k} {c : C}

/-- The sheaves on `G c` lie, in the family, over `c` and over their pointed finite sets. -/
theorem sheavesAt_comp_familyProj :
    sheavesAt G c ≫ familyProj G = Prestack.qcohProj (G.obj c) ≫ constantPairs c := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_
  exact congrArg (fun t : (Prestack.QCohTensor (G.obj c) : SSet.{u + 1}).obj n =>
    (show ComposableArrows Cᵒᵖ _ from (Functor.const _).obj (op c)).prod'
      (show ComposableArrows FinPtd.{u + 1} _ from (Prestack.qcohProj (G.obj c)).app n t))
    ((Prestack.QCohTensor (G.obj c) : SSet.{u + 1}).map_id_apply n x)

omit [Algebra ℚ k] in
/-- The pairing with an object keeps chains apart. -/
instance : Mono (constantPairs c) :=
  let r : nerve (Cᵒᵖ × FinPtd.{u + 1}) ⟶ NFin.{u + 1} :=
    { app := fun _ => ↾fun x => ((x : ComposableArrows (Cᵒᵖ × FinPtd.{u + 1}) _) ⋙
        CategoryTheory.Prod.snd _ _ : ComposableArrows FinPtd.{u + 1} _) }
  mono_of_mono_fac (show constantPairs c ≫ r = 𝟙 _ from rfl)

/-- The restriction to `c` of a functor to the family lies over pointed finite sets. -/
theorem comp_qcohProj_of_restrict {Φ : nerve T ⟶ sheafFamily G}
    (hΦ : Φ ≫ familyProj G = nerveMap pr)
    {l : (operatorFibre pr c : SSet.{u + 1}) ⟶ Prestack.QCohTensor (G.obj c)}
    (hl : l ≫ sheavesAt G c = (operatorFibre pr c).ι ≫ Φ) :
    l ≫ Prestack.qcohProj (G.obj c) = (operatorFibre pr c).ι ≫ operatorToNFin pr := by
  rw [← cancel_mono (constantPairs c), Category.assoc, Category.assoc, fibre_ι_nerveMap,
    ← sheavesAt_comp_familyProj, reassoc_of% hl, hΦ]

/-- **The same for the family of the categories of sheaves**: objects over `c` and one point with
equivalent sheaves on `G c` have isomorphic images under every functor that inverts the maps. -/
theorem nonempty_iso_of_isLocalization_family
    (hp : ∀ (a : T) {i : Cᵒᵖ × FinPtd.{u + 1}} (g : pr.obj a ⟶ i),
      ∃ (b : T) (ψ : a ⟶ b), pr.IsStronglyCocartesian g ψ)
    {W : MorphismProperty T} [W.RespectsIso]
    (hWiso : ∀ ⦃a b : T⦄ (f : a ⟶ b), W f → IsIso (pr.map f))
    (hW : IsStableVertical pr (verticalPart pr W)) {Φ : nerve T ⟶ sheafFamily G}
    (hΦ : Φ ≫ familyProj G = nerveMap pr)
    (h : InfinityCat.IsLocalization Φ {e | W (show ComposableArrows T 1 from e).hom})
    {l : (operatorFibre pr c : SSet.{u + 1}) ⟶ Prestack.QCohTensor (G.obj c)}
    (hl : l ≫ sheavesAt G c = (operatorFibre pr c).ι ≫ Φ)
    {A : Type (u + 1)} [Category.{u} A] {D : Type (u + 1)} [Category.{u} D]
    (Ψ : A ⥤ pr.Fiber (op c, FinPtd.of 1)) [Ψ.IsEquivalence] {H : A ⥤ D}
    (hH : ∀ ⦃x y : A⦄ (f : x ⟶ y), verticalPart pr W (Ψ.map f).1 → IsIso (H.map f)) {x y : A}
    {a b : (operatorFibre pr c : SSet.{u + 1}) _⦋0⦌}
    (ha : a.1 = ComposableArrows.mk₀ (Ψ.obj x).1) (hb : b.1 = ComposableArrows.mk₀ (Ψ.obj y).1)
    (e : (Prestack.QCohTensor (G.obj c) : SSet.{u + 1}).VertexIso (l.app _ a) (l.app _ b)) :
    Nonempty (H.obj x ≅ H.obj y) := by
  have := quasicategory_dgAlgebra k
  have := (Prestack.isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k)
    (G.obj c)).isCoCartesianFibration.1
  have := QCohFibration.quasicategory_QCohTensor (G.obj c)
  have hproj : ∀ (z : A) {a : (operatorFibre pr c : SSet.{u + 1}) _⦋0⦌},
      a.1 = ComposableArrows.mk₀ (Ψ.obj z).1 →
        (Prestack.qcohProj (G.obj c)).app _ (l.app _ a) = NFin.pt.{u + 1} 1 := fun z a ha => by
    have e₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (comp_qcohProj_of_restrict hΦ hl)
      (op ⦋0⦌)) a
    have e₂ := congrArg ((operatorToNFin pr).app (op ⦋0⦌)) ha
    refine e₁.trans (e₂.trans (ComposableArrows.ext₀ ?_))
    exact congrArg Prod.snd (Ψ.obj z).2
  let M : (underlying (Prestack.qcohProj (G.obj c)) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨l.app _ a, (vertex_mem_fibre_iff _ _ _).2 (hproj x ha)⟩
  let N : (underlying (Prestack.qcohProj (G.obj c)) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨l.app _ b, (vertex_mem_fibre_iff _ _ _).2 (hproj y hb)⟩
  have hMN : (underlying (Prestack.qcohProj (G.obj c)) : SSet.{u + 1}).VertexIso M N :=
    nonempty_iso_underlying e.some
  let R : (underlying (Prestack.qcohProj (G.obj c)) : SSet.{u + 1}) ⟶
      (fibre (familyProj G) (nerveEquiv.symm ((op c, FinPtd.of 1) : Cᵒᵖ × FinPtd.{u + 1})) :
        SSet.{u + 1}) :=
    Subcomplex.lift ((underlying (Prestack.qcohProj (G.obj c))).ι ≫ sheavesAt G c)
      (range_le_fibre _ _ _ (by
        rw [Category.assoc, sheavesAt_comp_familyProj, ← Category.assoc, fibre_ι_comp, const_comp]
        exact congrArg SSet.const (ComposableArrows.ext₀ rfl)))
  have hR : ∀ (z : A) {a : (operatorFibre pr c : SSet.{u + 1}) _⦋0⦌},
      a.1 = ComposableArrows.mk₀ (Ψ.obj z).1 → (sheavesAt G c).app (op ⦋0⦌) (l.app _ a) =
        Φ.app (op ⦋0⦌) (ComposableArrows.mk₀ (Ψ.obj z).1) := fun z a ha => by
    have e₁ := ConcreteCategory.congr_hom (NatTrans.congr_app hl (op ⦋0⦌)) a
    have e₂ := congrArg (Φ.app (op ⦋0⦌)) ha
    exact e₁.trans e₂
  exact nonempty_iso_of_isLocalization_fibre hp hWiso hW hΦ h Ψ hH (v := R.app _ M)
    (w := R.app _ N) (hR x ha) (hR y hb) (nonempty_hoIso_map R hMN)

end Family

end DerivedGeometry
