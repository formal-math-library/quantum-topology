import Canon.Lemmas.DerivedGeometry.AnimatedDG.DiscreteTensor
import Canon.Lemmas.DerivedGeometry.AnimatedDG.ResolvedPoints
import Canon.Lemmas.DerivedGeometry.MappingPrestack.TranslationModels
import Canon.Lemmas.InfinityCat.CechConerveEdge
import Canon.Lemmas.InfinityCat.HoEquivalence

/-!
# Coproducts of discrete animated algebras

For algebras `R` and `A` with `R` flat over the ground ring, the tensor product `R ⊗ A` is the
coproduct of `R` and `A` in the homotopy category of animated algebras: the tensor product of
their resolutions resolves it.

## Main results

* `DerivedGeometry.existsUnique_ofAlgebraFunctor_desc`
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat CommDGAlgCat
open SSet.Truncated (HomotopyCategory)
open scoped TensorProduct

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- Two maps of resolutions over one map to an algebra have one class. -/
theorem classOfHom_eq_of_comp_proj {X : (semifreeAlgebras k).Obj} {B : CommAlgCat.{u} k}
    {f g : X.1 ⟶ (resolvedObj k B).1}
    (h : f ≫ resolutionProj ((degreeZeroAlgebras k).obj B) =
      g ≫ resolutionProj ((degreeZeroAlgebras k).obj B)) :
    classOfHom (homOfMap (X := X) (Y := resolvedObj k B) f) =
      classOfHom (homOfMap (X := X) (Y := resolvedObj k B) g) := by
  obtain ⟨γ, h₁, h₀⟩ := exists_edge_of_map_over (X := X) (Y := resolvedObj k B)
    (surjective_resolutionProj _ fun _ hm _ hb =>
      CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg (k := k) (A := B) hm.ne hb)
    (resolutionProj_exists_primitive _) h
  exact ((homMk_edgeOfHom_eq_iff _ _).2 ⟨γ, h₁, h₀⟩).symm

variable (k) in
/-- The class of the map of resolutions of a map of algebras. -/
abbrev resolvedArrow {R S : CommAlgCat.{u} k} (φ : R ⟶ S) :
    modelled (resolvedObj k R) ⟶ modelled (resolvedObj k S) :=
  (hoToAnimated k).map (classOfHom ((resolvedSemifree k).map φ))

/-- The tensor product of resolutions resolves the tensor product, compatibly with the maps of
the factors. -/
theorem exists_tensorObj_iso_resolved (R A : CommAlgCat.{u} k) [Module.Flat k R] :
    ∃ e : modelled (tensorObj (resolvedObj k R) (resolvedObj k A)) ≅
        modelled (resolvedObj k (CommAlgCat.of k (R ⊗[k] A))),
      (hoToAnimated k).map (classOfHom (tensorInl (resolvedObj k R) (resolvedObj k A))) ≫ e.hom =
          resolvedArrow k (CommAlgCat.ofHom Algebra.TensorProduct.includeLeft) ∧
        (hoToAnimated k).map (classOfHom (tensorInr (resolvedObj k R) (resolvedObj k A))) ≫ e.hom =
          resolvedArrow k (CommAlgCat.ofHom Algebra.TensorProduct.includeRight) := by
  let X := resolvedObj k R
  let Y := resolvedObj k A
  let B := CommAlgCat.of k (R ⊗[k] A)
  let T := tensorObj X Y
  let Z := resolvedObj k B
  let q := resolutionProj ((degreeZeroAlgebras k).obj B)
  let r : T.1 ⟶ (degreeZeroAlgebras k).obj B := tensorToOfAlgebra
    (resolutionProj ((degreeZeroAlgebras k).obj R)) (resolutionProj ((degreeZeroAlgebras k).obj A))
  have hsurj : ∀ C : CommAlgCat.{u} k,
      Function.Surjective (resolutionProj ((degreeZeroAlgebras k).obj C)).hom.toAlgHom := fun C =>
    surjective_resolutionProj _ fun _ hm _ hb =>
      CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg (k := k) (A := C) hm.ne hb
  have hr : Function.Surjective r.hom.toAlgHom :=
    surjective_tensorToOfAlgebra (hsurj R) (hsurj A)
  have hrker : ∀ a, r.hom.toAlgHom a = 0 → T.1.obj.d a = 0 →
      ∃ c, r.hom.toAlgHom c = 0 ∧ T.1.obj.d c = a :=
    exists_primitive_tensorToOfAlgebra Y.2 (hsurj R) (resolutionProj_exists_primitive _)
      (hsurj A) (resolutionProj_exists_primitive _)
  obtain ⟨t, ht⟩ := exists_map_over (X := T) (Y := Z) (hsurj B)
    (resolutionProj_exists_primitive _) r
  obtain ⟨s, hs⟩ := exists_map_over (X := Z) (Y := T) hr hrker q
  let tc := classOfHom (homOfMap (X := T) (Y := Z) t)
  let sc := classOfHom (homOfMap (X := Z) (Y := T) s)
  have hst : sc ≫ tc = 𝟙 _ := by
    refine ((classOfHom_comp _ _).trans (congrArg classOfHom (homOfMap_comp s t).symm)).trans ?_
    refine (classOfHom_eq_of_comp_proj (X := Z) (B := B) (g := 𝟙 Z.1) ?_).trans ?_
    · rw [Category.assoc, ht, hs, Category.id_comp]
    · rw [classOfHom, homOfMap_id, edgeOfHom_id]
      exact HomotopyCategory.homMk_id _
  have hts : tc ≫ sc = 𝟙 _ := by
    refine ((classOfHom_comp _ _).trans (congrArg classOfHom (homOfMap_comp t s).symm)).trans ?_
    obtain ⟨γ, h₁, h₀⟩ := exists_edge_of_map_over (X := T) (Y := T) hr hrker
      (f := t ≫ s) (g := 𝟙 T.1) (by rw [Category.assoc, hs, ht, Category.id_comp])
    refine ((homMk_edgeOfHom_eq_iff _ _).2 ⟨γ, h₁, h₀⟩).symm.trans ?_
    rw [classOfHom, homOfMap_id, edgeOfHom_id]
    exact HomotopyCategory.homMk_id _
  refine ⟨(hoToAnimated k).mapIso ⟨tc, sc, hts, hst⟩, ?_, ?_⟩
  · rw [Functor.mapIso_hom]
    refine ((hoToAnimated k).map_comp _ _).symm.trans (congrArg (hoToAnimated k).map ?_)
    refine ((classOfHom_comp _ _).trans (congrArg classOfHom (homOfMap_comp _ t).symm)).trans ?_
    refine classOfHom_eq_of_comp_proj ?_
    rw [Category.assoc, ht]
    exact (tensorLeft_tensorToOfAlgebra _ _).trans (resolutionMap_proj _).symm
  · rw [Functor.mapIso_hom]
    refine ((hoToAnimated k).map_comp _ _).symm.trans (congrArg (hoToAnimated k).map ?_)
    refine ((classOfHom_comp _ _).trans (congrArg classOfHom (homOfMap_comp _ t).symm)).trans ?_
    refine classOfHom_eq_of_comp_proj ?_
    rw [Category.assoc, ht]
    exact (tensorRight_tensorToOfAlgebra _ _).trans (resolutionMap_proj _).symm

/-- The animated algebra of the resolution of an algebra is modelled by the resolution. -/
theorem mk_resolvedPoints_toAnimated (R : CommAlgCat.{u} k) :
    HomotopyCategory.mk (V := (SSet.truncation 2).obj (animatedAlgebras k : SSet.{u + 1}))
        ((resolvedPoints k ≫ toAnimated k).app _ (nerveEquiv.symm R)) =
      modelled (resolvedObj k R) :=
  congrArg (fun v => HomotopyCategory.mk
      (V := (SSet.truncation 2).obj (animatedAlgebras k : SSet.{u + 1}))
      ((toAnimated k).app _ ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋0⦌) v)))
    (ComposableArrows.ext₀ rfl :
      (nerveEquiv.symm R : ComposableArrows _ 0) ⋙ resolvedSemifree k =
        nerveEquiv.symm ((resolvedSemifree k).obj R))

/-- The class of a resolved map is the image of the edge of the map. -/
theorem homMk_resolvedPoints_toAnimated {R S : CommAlgCat.{u} k} (φ : R ⟶ S) :
    HomotopyCategory.homMk
        ((nerve.edgeMk φ).map (resolvedPoints k ≫ toAnimated k)).toTruncated =
      eqToHom (mk_resolvedPoints_toAnimated R) ≫ resolvedArrow k φ ≫
        eqToHom (mk_resolvedPoints_toAnimated S).symm := by
  obtain ⟨p, q, h⟩ := exists_homMk_eq_of_edge_eq
    ((nerve.edgeMk φ).map (resolvedPoints k ≫ toAnimated k))
    ((edgeOfHom (resolvedObj k R) (resolvedObj k S) ((resolvedSemifree k).map φ)).map (toAnimated k))
    (congrArg (fun v => (toAnimated k).app _
        ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌) v))
      (ComposableArrows.ext₁ rfl rfl ((Category.comp_id _).symm.trans (Category.id_comp _).symm) :
        (ComposableArrows.mk₁ φ) ⋙ resolvedSemifree k =
          ComposableArrows.mk₁ ((resolvedSemifree k).map φ)))
  exact h

/-- An isomorphism of functors of homotopy categories on the class of an edge. -/
theorem homMk_map_eq_conj {P S : SSet.{u}} {f g : P ⟶ S}
    (η : (SSet.hoFunctor.map f).toFunctor ≅ (SSet.hoFunctor.map g).toFunctor)
    {x y : P _⦋0⦌} (e : SSet.Edge x y) :
    HomotopyCategory.homMk (e.map g).toTruncated =
      η.inv.app (HomotopyCategory.mk x) ≫ HomotopyCategory.homMk (e.map f).toTruncated ≫
        η.hom.app (HomotopyCategory.mk y) := by
  refine ((Iso.eq_inv_comp (η.app (HomotopyCategory.mk x))).2 ?_)
  exact (η.hom.naturality (HomotopyCategory.homMk e.toTruncated)).symm

/-- A composite in the middle of a composite may be replaced by an equal one. -/
theorem comp_congr_middle {C : Type*} [Category C] {a b c d e f : C} (i : a ⟶ b) (j : e ⟶ f)
    {x : b ⟶ e} {p : b ⟶ c} {m : c ⟶ d} {q : d ⟶ e} (h : x = p ≫ m ≫ q) :
    i ≫ x ≫ j = i ≫ p ≫ m ≫ q ≫ j := by
  simp [h]

/-- The class of a map of algebras among animated algebras, through resolutions. -/
theorem homMk_ofAlgebraFunctor
    (η : (SSet.hoFunctor.map (resolvedPoints k ≫ toAnimated k)).toFunctor ≅
      (SSet.hoFunctor.map (animatedAlgebras.ofAlgebraFunctor k)).toFunctor)
    {R S : CommAlgCat.{u} k} (φ : R ⟶ S) :
    HomotopyCategory.homMk ((nerve.edgeMk φ).map
        (animatedAlgebras.ofAlgebraFunctor k)).toTruncated =
      η.inv.app (HomotopyCategory.mk (nerveEquiv.symm R)) ≫
        eqToHom (mk_resolvedPoints_toAnimated R) ≫ resolvedArrow k φ ≫
        eqToHom (mk_resolvedPoints_toAnimated S).symm ≫
        η.hom.app (HomotopyCategory.mk (nerveEquiv.symm S)) := by
  refine (homMk_map_eq_conj η (nerve.edgeMk φ)).trans ?_
  exact comp_congr_middle _ _ (homMk_resolvedPoints_toAnimated φ)

/-- The desc out of conjugated legs. -/
theorem existsUnique_conj {C : Type*} [Category C] {a b c a' b' c' y : C} (α : a' ≅ a)
    (β : b' ≅ b) (γ : c' ≅ c) {l : a ⟶ c} {r : b ⟶ c}
    (h : ∀ (f : a ⟶ y) (g : b ⟶ y), ∃! u, l ≫ u = f ∧ r ≫ u = g) {l' : a' ⟶ c'} {r' : b' ⟶ c'}
    (hl : l' = α.hom ≫ l ≫ γ.inv) (hr : r' = β.hom ≫ r ≫ γ.inv) (f : a' ⟶ y) (g : b' ⟶ y) :
    ∃! u, l' ≫ u = f ∧ r' ≫ u = g := by
  subst hl hr
  obtain ⟨v, ⟨hv₁, hv₂⟩, huniq⟩ := h (α.inv ≫ f) (β.inv ≫ g)
  refine ⟨γ.hom ≫ v, ⟨by simp [hv₁], by simp [hv₂]⟩, fun u ⟨hu₁, hu₂⟩ => ?_⟩
  have : γ.inv ≫ u = v := huniq _ ⟨by rw [← hu₁]; simp, by rw [← hu₂]; simp⟩
  rw [← this, Iso.hom_inv_id_assoc]

/-- **Tensor products are coproducts of discrete animated algebras.** -/
theorem existsUnique_ofAlgebraFunctor_desc (hE : InfinityCat.IsEquivalence (toAnimated k))
    (R A : CommAlgCat.{u} k) [Module.Flat k R] {y : (animatedAlgebras k) _⦋0⦌}
    (f : HomotopyCategory.mk (V := (SSet.truncation 2).obj (animatedAlgebras k : SSet.{u + 1}))
        ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm R)) ⟶ HomotopyCategory.mk y)
    (g : HomotopyCategory.mk (V := (SSet.truncation 2).obj (animatedAlgebras k : SSet.{u + 1}))
        ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)) ⟶ HomotopyCategory.mk y) :
    ∃! u, HomotopyCategory.homMk ((nerve.edgeMk (CommAlgCat.ofHom
            (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := R) (B := A)))).map
            (animatedAlgebras.ofAlgebraFunctor k)).toTruncated ≫ u = f ∧
        HomotopyCategory.homMk ((nerve.edgeMk (CommAlgCat.ofHom
            (Algebra.TensorProduct.includeRight (R := k) (A := R) (B := A)))).map
            (animatedAlgebras.ofAlgebraFunctor k)).toTruncated ≫ u = g := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨η⟩ := (areNaturallyEquivalent_resolvedPoints_toAnimated k).nonempty_iso_hoFunctor
  obtain ⟨e, he₁, he₂⟩ := exists_tensorObj_iso_resolved R A
  let α : ∀ C : CommAlgCat.{u} k, HomotopyCategory.mk
      (V := (SSet.truncation 2).obj (animatedAlgebras k : SSet.{u + 1}))
        ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm C)) ≅
      modelled (resolvedObj k C) := fun C =>
    (η.app (HomotopyCategory.mk (nerveEquiv.symm C))).symm ≪≫
      eqToIso (mk_resolvedPoints_toAnimated C)
  have hα : ∀ {C C' : CommAlgCat.{u} k} (φ : C ⟶ C'),
      HomotopyCategory.homMk ((nerve.edgeMk φ).map
          (animatedAlgebras.ofAlgebraFunctor k)).toTruncated =
        (α C).hom ≫ resolvedArrow k φ ≫ (α C').inv := fun {C C'} φ => by
    refine (homMk_ofAlgebraFunctor η φ).trans ?_
    exact (Category.assoc _ _ _).symm
  refine existsUnique_conj (α R) (α A) (α (CommAlgCat.of k (R ⊗[k] A)) ≪≫ e.symm)
    (fun f g => existsUnique_modelled_desc hE (resolvedObj k R) (resolvedObj k A) f g) ?_ ?_ f g
  · refine (hα _).trans (congrArg (_ ≫ ·) ?_)
    simp only [Iso.trans_inv, Iso.symm_inv]
    rw [← reassoc_of% he₁]
  · refine (hα _).trans (congrArg (_ ≫ ·) ?_)
    simp only [Iso.trans_inv, Iso.symm_inv]
    rw [← reassoc_of% he₂]

end DerivedGeometry
