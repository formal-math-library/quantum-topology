import Canon.HigherCat.ModelObject.Sanity
import Canon.Lemmas.InfinityCat.ColimitInterchange
import Canon.Lemmas.FurtherNotions.FullyDualizable.ImageEdge
import Canon.Lemmas.FurtherNotions.FullyDualizable.Units
import Canon.FurtherNotions.FullyDualizable

/-!
# Tests of the universal part with duals

The universal part with duals is determined up to equivalence over `D`, and the fully dualizable
objects form the essential image of each: they are the values of symmetric monoidal functors from
categories with duals, and being fully dualizable is invariant under isomorphism. A category with
duals is its own universal part.

The universal part of a commutative monoid, a symmetric monoidal category with only identity
morphisms, is its group of units, in every dimension. So the natural numbers are not their own
universal part, the trivial monoid is not that of the integers, and the integers are not that of the
trivial monoid; and an element of a monoid is fully dualizable exactly when it is invertible.

Finite-dimensional vector spaces are fully dualizable in the category of vector spaces. So is the
zero space in the category of the line and the zero space, but it is no longer so when identity
2-morphisms are added: the notion depends on the dimension.
-/

namespace ComparisonTheorems.FullyDualizable

universe u

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.InftyNCat HigherCat.SymmMonoidalObject HigherCat.ModelObjectSanity
open HigherCat.StrictModel
open InfinityCat.TwoCells (nonempty_compStruct_iff)

section General

variable {n : ℕ} {C : SSet.{u + 1}} {L : nerve (InftyNCat.{u} n) ⟶ C} {hL : IsModel L}
  {D : SymmMonoidalObject C}

/-- The value at `⟨1⟩` of the image of a `Γ`-object is the image of its value there. -/
theorem evalAt_imageDiagram (A : SegalGamma ⥤ InftyNCat.{u} n) :
    (SSet.evalAt C (SegalGamma.vertex (1 : ℕ))).app _ (SSet.diagramVertex (imageDiagram L A)) =
      L.app (op ⦋0⦌) (nerveEquiv.symm (A.obj (1 : ℕ))) :=
  (SSet.evalAt_app_diagramVertex _ _).trans
    (congrArg (L.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))

/-- The object `v` of `D` is isomorphic to the image of the object `x` of `A` under the symmetric
monoidal functor `F`. -/
def IsImage {A : SegalGamma ⥤ InftyNCat.{u} n}
    (F : SSet.Edge (X := SSet.Fun SegalGamma.liftedNerve C)
      (SSet.diagramVertex (imageDiagram L A)) (SSet.diagramVertex D.diagram))
    (x : (A.obj (1 : ℕ)).obj.Obj) (v : (objectSpace L D) _⦋0⦌) : Prop :=
  ∃ σ : C _⦋2⦌, C.δ 2 σ = ((nerve.edgeMk (pick x)).map L).edge ∧
    C.δ 0 σ = (F.map (SSet.evalAt C (SegalGamma.vertex (1 : ℕ)))).edge ∧
      C.δ 1 σ = (SSet.mapSpace.edge (SSet.yonedaEquiv.symm v)).edge

open SSet.Truncated in
/-- The images of the objects of a category with duals lie in the essential image of every universal
part. -/
theorem UniversalPart.exists_isImage (P : UniversalPart L hL D)
    {A : SegalGamma ⥤ InftyNCat.{u} n} (hA : IsSymmetricMonoidalComplete (A ⋙ ObjectProperty.ι _))
    (hd : HasDuals (A ⋙ ObjectProperty.ι _))
    {F : SSet.Edge (X := SSet.Fun SegalGamma.liftedNerve C)
      (SSet.diagramVertex (imageDiagram L A)) (SSet.diagramVertex D.diagram)}
    {x : (A.obj (1 : ℕ)).obj.Obj} {v : (objectSpace L D) _⦋0⦌} (h : IsImage F x v) :
    ∃ y, IsImage P.functor y v := by
  obtain ⟨_, hloc⟩ := isModel_iff.1 hL
  obtain ⟨σ, h₂, h₀, h₁⟩ := h
  obtain ⟨f, ⟨s⟩⟩ := P.exists_factor A hA hd F
  let ev := SSet.evalAt C (SegalGamma.vertex.{u + 1} (1 : ℕ))
  let a : SSet.Edge (imagePoint L) (ev.app _ (SSet.diagramVertex (imageDiagram L A))) :=
    ((nerve.edgeMk (pick x)).map L).ofEq rfl (evalAt_imageDiagram A).symm
  let w : SSet.Edge (imagePoint L) (ev.app _ (SSet.diagramVertex D.diagram)) :=
    (SSet.mapSpace.edge (SSet.yonedaEquiv.symm v)).ofEq rfl
      (SSet.evalAt_app_diagramVertex D.diagram _).symm
  obtain ⟨e, he⟩ := InfinityCat.exists_compStruct a (f.map ev)
  obtain ⟨p, ⟨cs⟩⟩ := InfinityCat.exists_homotopicL_of_surjective hloc
    (fun φ => exists_Q_map_eq_of_point φ) (e.ofEq rfl (evalAt_imageDiagram P.part))
  obtain ⟨y, rfl⟩ := (pick_bijective _).2 p
  let b : SSet.Edge (imagePoint L) (ev.app _ (SSet.diagramVertex (imageDiagram L P.part))) :=
    ((nerve.edgeMk (pick y)).map L).ofEq rfl (evalAt_imageDiagram P.part).symm
  have hb : Nonempty (SSet.Edge.CompStruct b (SSet.Edge.id _) e) :=
    ⟨SSet.Edge.CompStruct.mk cs.simplex cs.d₂
      (cs.d₀.trans (congrArg (fun z => (SSet.Edge.id z).edge) (evalAt_imageDiagram P.part).symm))
      cs.d₁⟩
  have hw : Nonempty (SSet.Edge.CompStruct a (F.map ev) w) := ⟨SSet.Edge.CompStruct.mk σ h₂ h₀ h₁⟩
  rw [nonempty_compStruct_iff] at he hb hw
  have hs := (nonempty_compStruct_iff _ _ _).1 ⟨s.map ev⟩
  obtain ⟨τ⟩ := (nonempty_compStruct_iff b (P.functor.map ev) w).2 (by
    rw [← hw, ← hs, ← Category.assoc, he, ← hb]
    exact congrArg (· ≫ _) ((Category.comp_id _).symm.trans
      (congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _).symm)))
  exact ⟨y, τ.simplex, τ.d₂, τ.d₀, τ.d₁⟩

/-- The fully dualizable objects form the essential image of every universal part. -/
theorem UniversalPart.isFullyDualizable_iff (P : UniversalPart L hL D)
    (v : (objectSpace L D) _⦋0⦌) : IsFullyDualizable L hL D v ↔ ∃ x, IsImage P.functor x v :=
  ⟨fun ⟨P', _, h⟩ => P.exists_isImage P'.isSymmetricMonoidal P'.hasDuals h, fun h => ⟨P, h⟩⟩

open SSet.Truncated in
/-- An object that is isomorphic to a fully dualizable object is fully dualizable. -/
theorem IsFullyDualizable.of_compStruct {v w : (objectSpace L D) _⦋0⦌}
    (h : IsFullyDualizable L hL D v)
    (hvw : Nonempty (SSet.Edge.CompStruct (SSet.mapSpace.edge (SSet.yonedaEquiv.symm v))
      (SSet.Edge.id _) (SSet.mapSpace.edge (SSet.yonedaEquiv.symm w)))) :
    IsFullyDualizable L hL D w := by
  have := (isModel_iff.1 hL).1
  obtain ⟨P, x, σ, h₂, h₀, h₁⟩ := h
  let i := (P.functor.map (SSet.evalAt C (SegalGamma.vertex (1 : ℕ)))).ofEq
    (evalAt_imageDiagram P.part) (SSet.evalAt_app_diagramVertex D.diagram _)
  have hv := (nonempty_compStruct_iff ((nerve.edgeMk (pick x)).map L) i
    (SSet.mapSpace.edge (SSet.yonedaEquiv.symm v))).1 ⟨SSet.Edge.CompStruct.mk σ h₂ h₀ h₁⟩
  obtain ⟨τ⟩ := (nonempty_compStruct_iff ((nerve.edgeMk (pick x)).map L) i
    (SSet.mapSpace.edge (SSet.yonedaEquiv.symm w))).2 (hv.trans ((Category.comp_id _).symm.trans
      ((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _).symm).trans
        ((nonempty_compStruct_iff _ _ _).1 hvw))))
  exact ⟨P, x, τ.simplex, τ.d₂, τ.d₀, τ.d₁⟩

/-- A fully dualizable object comes from a fully dualizable object of a symmetric monoidal complete
n-fold Segal space. -/
theorem IsFullyDualizable.mem_fullyDualizableSpace {v : (objectSpace L D) _⦋0⦌}
    (h : IsFullyDualizable L hL D v) : v ∈ (fullyDualizableSpace L hL D).obj (op ⦋0⦌) := by
  obtain ⟨P, x, σ, h₂, h₀, h₁⟩ := h
  obtain ⟨H, H₀, H₁, hH⟩ := InfinityCat.exists_homotopy_of_edge P.functor
  rw [SSet.homOfVertex_diagramVertex_eq] at H₀ H₁
  exact (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 ⟨P.part, H, x, σ, P.isSymmetricMonoidal,
    H₀, H₁, ⟨_, 𝟙 _, x, P.isSymmetricMonoidal.1, P.hasDuals, IsEquivalentObj.refl _ _⟩, h₂,
    h₀.trans (hH _), h₁⟩

open SSet.Truncated in
/-- An endomorphism over `D` of a universal part is isomorphic to the identity. -/
theorem UniversalPart.nonempty_compStruct_id [SSet.Quasicategory C] (P : UniversalPart L hL D)
    {X : (SSet.Fun SegalGamma.liftedNerve C) _⦋0⦌}
    (a : SSet.Edge (SSet.diagramVertex (imageDiagram L P.part)) X)
    (b : SSet.Edge X (SSet.diagramVertex (imageDiagram L P.part)))
    (h : HomotopyCategory.homMk a.toTruncated ≫ HomotopyCategory.homMk b.toTruncated ≫
      HomotopyCategory.homMk P.functor.toTruncated =
        HomotopyCategory.homMk P.functor.toTruncated) :
    Nonempty (SSet.Edge.CompStruct a b (SSet.Edge.id _)) := by
  obtain ⟨c, hc⟩ := InfinityCat.exists_compStruct a b
  have h₁ := (nonempty_compStruct_iff a b c).1 hc
  have h₂ := (nonempty_compStruct_iff _ _ _).1 (P.factor_unique _ P.isSymmetricMonoidal P.hasDuals
    P.functor c (SSet.Edge.id _)
    ((nonempty_compStruct_iff _ _ _).2 (by rw [← h₁, Category.assoc, h]))
    ((nonempty_compStruct_iff _ _ _).2
      ((congrArg (· ≫ _) (HomotopyCategory.homMk_id _)).trans (Category.id_comp _))))
  exact (nonempty_compStruct_iff _ _ _).2 (h₁.trans ((Category.comp_id _).symm.trans
    ((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _).symm).trans h₂)))

/-- The universal part with duals is determined up to equivalence: two universal parts are joined
by functors over `D` that are inverse to one another. -/
theorem UniversalPart.exists_equivalence (P P' : UniversalPart L hL D) :
    ∃ (f : SSet.Edge (X := SSet.Fun SegalGamma.liftedNerve C)
        (SSet.diagramVertex (imageDiagram L P.part)) (SSet.diagramVertex (imageDiagram L P'.part)))
      (g : SSet.Edge (X := SSet.Fun SegalGamma.liftedNerve C)
        (SSet.diagramVertex (imageDiagram L P'.part)) (SSet.diagramVertex (imageDiagram L P.part))),
      Nonempty (SSet.Edge.CompStruct f P'.functor P.functor) ∧
        Nonempty (SSet.Edge.CompStruct g P.functor P'.functor) ∧
        Nonempty (SSet.Edge.CompStruct f g (SSet.Edge.id _)) ∧
        Nonempty (SSet.Edge.CompStruct g f (SSet.Edge.id _)) := by
  have := (isModel_iff.1 hL).1
  obtain ⟨f, hf⟩ := P'.exists_factor _ P.isSymmetricMonoidal P.hasDuals P.functor
  obtain ⟨g, hg⟩ := P.exists_factor _ P'.isSymmetricMonoidal P'.hasDuals P'.functor
  have hf' := (nonempty_compStruct_iff _ _ _).1 hf
  have hg' := (nonempty_compStruct_iff _ _ _).1 hg
  exact ⟨f, g, hf, hg, P.nonempty_compStruct_id f g (by rw [hg', hf']),
    P'.nonempty_compStruct_id g f (by rw [hf', hg'])⟩

open SSet.Truncated in
/-- A category with duals is its own universal part. -/
theorem exists_universalPart_of_hasDuals {B : SegalGamma ⥤ InftyNCat.{u} n}
    (hB : IsSymmetricMonoidalComplete (B ⋙ ObjectProperty.ι _))
    (hd : HasDuals (B ⋙ ObjectProperty.ι _)) (hD : D.diagram = imageDiagram L B) :
    ∃ P : UniversalPart L hL D, P.part = B ∧
      P.functor.edge = (SSet.Edge.id (X := SSet.Fun SegalGamma.liftedNerve C)
        (SSet.diagramVertex D.diagram)).edge := by
  have := (isModel_iff.1 hL).1
  obtain ⟨d, hs⟩ := D
  obtain rfl : d = imageDiagram L B := hD
  have key : ∀ {x y : (SSet.Fun SegalGamma.liftedNerve C) _⦋0⦌} (f g : SSet.Edge x y),
      Nonempty (SSet.Edge.CompStruct f (SSet.Edge.id _) g) ↔
        HomotopyCategory.homMk f.toTruncated = HomotopyCategory.homMk g.toTruncated :=
    fun f g => (nonempty_compStruct_iff _ _ _).trans (Eq.congr_left
      ((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _)))
  exact ⟨{ part := B
           isSymmetricMonoidal := hB
           hasDuals := hd
           functor := SSet.Edge.id _
           exists_factor := fun A _ _ F => ⟨F, (key F F).2 rfl⟩
           factor_unique := fun A _ _ F f f' h h' =>
            (key f f').2 (((key f F).1 h).trans ((key f' F).1 h').symm) }, rfl, rfl⟩

open SSet.Truncated in
/-- When `D` is the image of a category with duals, the functor from every universal part to `D` is
an equivalence. -/
theorem UniversalPart.exists_inverse_of_hasDuals (P : UniversalPart L hL D)
    {B : SegalGamma ⥤ InftyNCat.{u} n} (hB : IsSymmetricMonoidalComplete (B ⋙ ObjectProperty.ι _))
    (hd : HasDuals (B ⋙ ObjectProperty.ι _)) (hD : D.diagram = imageDiagram L B) :
    ∃ g, Nonempty (SSet.Edge.CompStruct P.functor g (SSet.Edge.id _)) ∧
      Nonempty (SSet.Edge.CompStruct g P.functor (SSet.Edge.id _)) := by
  have := (isModel_iff.1 hL).1
  obtain ⟨d, hs⟩ := D
  obtain rfl : d = imageDiagram L B := hD
  obtain ⟨g, hg⟩ := P.exists_factor B hB hd (SSet.Edge.id _)
  exact ⟨g, P.nonempty_compStruct_id P.functor g (by
    rw [(nonempty_compStruct_iff g P.functor _).1 hg]
    exact (congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _)), hg⟩

/-- When `D` is the image of a category with duals, all its objects are fully dualizable. -/
theorem isFullyDualizable_of_diagram_eq {B : SegalGamma ⥤ InftyNCat.{u} n}
    (hB : IsSymmetricMonoidalComplete (B ⋙ ObjectProperty.ι _))
    (hd : HasDuals (B ⋙ ObjectProperty.ι _)) (hD : D.diagram = imageDiagram L B)
    (v : (objectSpace L D) _⦋0⦌) : IsFullyDualizable L hL D v := by
  obtain ⟨_, hloc⟩ := isModel_iff.1 hL
  obtain ⟨P, -, -⟩ := exists_universalPart_of_hasDuals (hL := hL) hB hd hD
  obtain ⟨p, ⟨cs⟩⟩ := InfinityCat.exists_homotopicL_of_surjective hloc
    (fun φ => exists_Q_map_eq_of_point φ)
    ((SSet.mapSpace.edge (SSet.yonedaEquiv.symm v)).ofEq rfl (underlying_eq_of_diagram_eq hD))
  obtain ⟨x, rfl⟩ := (pick_bijective _).2 p
  obtain ⟨d, hs⟩ := D
  obtain rfl : d = imageDiagram L B := hD
  exact ⟨P, P.exists_isImage hB hd (F := SSet.Edge.id _) (x := x) ⟨_, cs.d₂, cs.d₀.trans
    ((congrArg (fun z => (SSet.Edge.id z).edge) (evalAt_imageDiagram B).symm).trans
      (congrArg SSet.Edge.edge (SSet.Edge.map_id _ _)).symm), cs.d₁⟩⟩

/-- Natural transformations send the objects of a category with duals to fully dualizable
objects. -/
theorem UniversalPart.isFullyDualizable_of_natTrans (P : UniversalPart L hL D)
    {A B : SegalGamma ⥤ InftyNCat.{u} n} (g : A ⟶ B)
    (hA : IsSymmetricMonoidalComplete (A ⋙ ObjectProperty.ι _))
    (hd : HasDuals (A ⋙ ObjectProperty.ι _)) (hD : D.diagram = imageDiagram L B)
    (x : (A.obj (1 : ℕ)).obj.Obj) (v : (objectSpace L D) _⦋0⦌)
    (hv : (SSet.mapSpace.edge (SSet.yonedaEquiv.symm v)).edge = ((nerve.edgeMk
      (pick (((g.app (1 : ℕ)).hom.app (op (zeroIndex n))).app (op ⦋0⦌) x))).map L).edge) :
    IsFullyDualizable L hL D v := by
  obtain ⟨d, hs⟩ := D
  obtain rfl : d = imageDiagram L B := hD
  let c := ((nerve.nonempty_compStruct_iff (pick x) (g.app (1 : ℕ)) _).2 (pick_comp x _)).some.map L
  exact ⟨P, P.exists_isImage hA hd (F := imageEdge L g) (x := x)
    ⟨_, c.d₂, c.d₀.trans (imageEdge_map_evalAt L g (1 : ℕ)).symm, c.d₁.trans hv.symm⟩⟩

end General

/-! ### Commutative monoids -/

section Units

variable {n : ℕ} {C : SSet.{1}} {L : nerve (InftyNCat.{0} n) ⟶ C} {hL : IsModel L}
  {D : SymmMonoidalObject C} {M : Type} [AddCommMonoid M]

/-- The universal part of a commutative monoid is the inclusion of its group of units. -/
theorem exists_universalPart_units (hD : D.diagram = imageDiagram L (monoidObject n M)) :
    ∃ P : UniversalPart L hL D, P.part = monoidObject n (AddUnits M) ∧
      P.functor.edge = (imageEdge L (monoidHom n (AddUnits.coeHom M))).edge := by
  obtain ⟨_, hloc⟩ := isModel_iff.1 hL
  obtain ⟨d, hs⟩ := D
  obtain rfl : d = imageDiagram L (monoidObject n M) := hD
  exact ⟨{ part := monoidObject n (AddUnits M)
           isSymmetricMonoidal :=
            GammaCompleteSanity.isSymmetricMonoidalComplete_monoidGamma n (AddUnits M)
           hasDuals := (hasDuals_monoidGamma_iff (AddUnits M) n).2 fun x => AddGroup.isAddUnit x
           functor := imageEdge L (monoidHom n (AddUnits.coeHom M))
           exists_factor := fun A _ hA =>
            exists_compStruct_imageEdge (bijective_comp_units hloc A hA M).2
           factor_unique := fun A _ hA F f f' ⟨s⟩ ⟨s'⟩ =>
            nonempty_compStruct_id_of_imageEdge (bijective_comp_units hloc A hA M).1 s s' },
    rfl, rfl⟩

/-- The fully dualizable objects of a commutative monoid are its invertible elements. -/
theorem isFullyDualizable_monoid_iff (hD : D.diagram = imageDiagram L (monoidObject n M))
    (x : Fin 1 → M) (v : (objectSpace L D) _⦋0⦌)
    (hv : (SSet.mapSpace.edge (SSet.yonedaEquiv.symm v)).edge =
      ((nerve.edgeMk (pick (A := (monoidObject n M).obj (1 : ℕ)) x)).map L).edge) :
    IsFullyDualizable L hL D v ↔ IsAddUnit (x 0) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨D', F, d, -, hd, he⟩ := (mem_fullyDualizableSpace_iff_of_discrete hL (monoidObject n M)
      hD (GammaCompleteSanity.isSymmetricMonoidalComplete_monoidGamma n M)
      (fun _ => NUpleSimplicialSpace.isIso_toComponents_app _
        fun _ => isIso_toComponentsSSet_app_discrete _) x v hv).1 h.mem_fullyDualizableSpace
    have e := (isEquivalentObj_const_discrete_iff n (Fin 1 → M) _ x).1 he
    exact e ▸ isAddUnit_of_hasDuals hd F d
  · obtain ⟨P, -, -⟩ := exists_universalPart_units (hL := hL) hD
    exact P.isFullyDualizable_of_natTrans (monoidHom n (AddUnits.coeHom M))
      (GammaCompleteSanity.isSymmetricMonoidalComplete_monoidGamma n (AddUnits M))
      ((hasDuals_monoidGamma_iff (AddUnits M) n).2 fun x => AddGroup.isAddUnit x) hD
      (fun _ => h.addUnit) v (hv.trans (congrArg (fun y =>
        ((nerve.edgeMk (pick (A := (monoidObject n M).obj (1 : ℕ)) y)).map L).edge)
          (funext fun j => congrArg x (Subsingleton.elim j 0))))

/-- If the universal part of a commutative monoid is a commutative monoid, this is its group of
units. -/
theorem UniversalPart.nonempty_addEquiv {N : Type} [AddCommMonoid N]
    (hD : D.diagram = imageDiagram L (monoidObject n M)) (P : UniversalPart L hL D)
    (hP : P.part = monoidObject n N) : Nonempty (N ≃+ AddUnits M) := by
  obtain ⟨_, hloc⟩ := isModel_iff.1 hL
  obtain ⟨P', hP', -⟩ := exists_universalPart_units (hL := hL) hD
  obtain ⟨f, g, -, -, ⟨s⟩, ⟨s'⟩⟩ := P.exists_equivalence P'
  obtain ⟨e⟩ := nonempty_iso_of_compStruct s s'
  rw [hP, hP'] at e
  obtain ⟨i⟩ := nonempty_iso_of_diagramFunctor (C := ⟨C, inferInstance⟩)
    (L := ObjectProperty.homMk L) hloc (S := gammaSet.obj (AddCommMonCat.of N))
    (T := gammaSet.obj (AddCommMonCat.of (AddUnits M))) e
  obtain ⟨a, ha, -⟩ := existsUnique_monoidHom_of_natTrans (M := N) (N := AddUnits M) n
    (Functor.whiskerRight i.hom (ofSet n))
  obtain ⟨b, hb, -⟩ := existsUnique_monoidHom_of_natTrans (M := AddUnits M) (N := N) n
    (Functor.whiskerRight i.inv (ofSet n))
  have ha' : ∀ x : Fin 1 → N, i.hom.app (1 : ℕ) x = a ∘ x := fun x =>
    congrArg (fun φ : (monoidObject n N).obj (1 : ℕ) ⟶ (monoidObject n (AddUnits M)).obj (1 : ℕ) =>
      (φ.hom.app (op (zeroIndex n))).app (op ⦋0⦌) x) ha
  have hb' : ∀ x : Fin 1 → AddUnits M, i.inv.app (1 : ℕ) x = b ∘ x := fun x =>
    congrArg (fun φ : (monoidObject n (AddUnits M)).obj (1 : ℕ) ⟶ (monoidObject n N).obj (1 : ℕ) =>
      (φ.hom.app (op (zeroIndex n))).app (op ⦋0⦌) x) hb
  refine ⟨a.toAddEquiv b (AddMonoidHom.ext fun x => ?_) (AddMonoidHom.ext fun x => ?_)⟩
  · exact congrFun (((hb' _).symm.trans (congrArg (i.inv.app (1 : ℕ)) (ha' fun _ => x).symm)).trans
      (ConcreteCategory.congr_hom (i.hom_inv_id_app (1 : ℕ)) fun _ => x)) (0 : Fin 1)
  · exact congrFun (((ha' _).symm.trans (congrArg (i.hom.app (1 : ℕ)) (hb' fun _ => x).symm)).trans
      (ConcreteCategory.congr_hom (i.inv_hom_id_app (1 : ℕ)) fun _ => x)) (0 : Fin 1)

variable (n)

/-- There is a model in which a commutative monoid is a symmetric monoidal object. -/
theorem exists_model_monoid (M : Type) [AddCommMonoid M] :
    ∃ (C : SSet.{1}) (L : nerve (InftyNCat.{0} n) ⟶ C) (_ : IsModel L) (D : SymmMonoidalObject C),
      D.diagram = imageDiagram L (monoidObject n M) := by
  obtain ⟨C, L, hL⟩ := exists_isModel.{0} n
  obtain ⟨D, hD⟩ := exists_symmMonoidalObject hL (monoidObject n M)
    (GammaCompleteSanity.isSymmetricMonoidalComplete_monoidGamma n M)
  exact ⟨C, L, hL, D, hD⟩

/-- The natural numbers are not their own universal part: `1` has no dual. -/
theorem exists_forall_part_ne_nat :
    ∃ (C : SSet.{1}) (L : nerve (InftyNCat.{0} n) ⟶ C) (hL : IsModel L) (D : SymmMonoidalObject C),
      D.diagram = imageDiagram L (monoidObject n ℕ) ∧
        ∀ P : UniversalPart L hL D, P.part ≠ monoidObject n ℕ := by
  obtain ⟨C, L, hL, D, hD⟩ := exists_model_monoid n ℕ
  refine ⟨C, L, hL, D, hD, fun P hP => ?_⟩
  obtain ⟨e⟩ := P.nonempty_addEquiv hD hP
  exact zero_ne_one (e.injective (Subsingleton.elim _ _))

/-- The trivial monoid is not the universal part of the integers: it is too small. -/
theorem exists_forall_part_ne_trivial :
    ∃ (C : SSet.{1}) (L : nerve (InftyNCat.{0} n) ⟶ C) (hL : IsModel L) (D : SymmMonoidalObject C),
      D.diagram = imageDiagram L (monoidObject n ℤ) ∧
        ∀ P : UniversalPart L hL D, P.part ≠ monoidObject n PUnit.{1} := by
  obtain ⟨C, L, hL, D, hD⟩ := exists_model_monoid n ℤ
  refine ⟨C, L, hL, D, hD, fun P hP => ?_⟩
  obtain ⟨e⟩ := P.nonempty_addEquiv hD hP
  exact zero_ne_one ((toAddUnits.trans e.symm).injective (Subsingleton.elim _ _))

/-- The integers are not the universal part of the trivial monoid, although every functor to it
factors through them: the factorisation is not unique. -/
theorem exists_forall_part_ne_int :
    ∃ (C : SSet.{1}) (L : nerve (InftyNCat.{0} n) ⟶ C) (hL : IsModel L) (D : SymmMonoidalObject C),
      D.diagram = imageDiagram L (monoidObject n PUnit.{1}) ∧
        ∀ P : UniversalPart L hL D, P.part ≠ monoidObject n ℤ := by
  obtain ⟨C, L, hL, D, hD⟩ := exists_model_monoid n PUnit.{1}
  refine ⟨C, L, hL, D, hD, fun P hP => ?_⟩
  obtain ⟨e⟩ := P.nonempty_addEquiv hD hP
  exact zero_ne_one (e.injective (Subsingleton.elim _ _))

/-- The universal part of the trivial monoid is trivial. -/
theorem exists_forall_exists_inverse :
    ∃ (C : SSet.{1}) (L : nerve (InftyNCat.{0} n) ⟶ C) (hL : IsModel L) (D : SymmMonoidalObject C),
      D.diagram = imageDiagram L (monoidObject n PUnit.{1}) ∧ ∀ P : UniversalPart L hL D,
        ∃ g, Nonempty (SSet.Edge.CompStruct P.functor g (SSet.Edge.id _)) ∧
          Nonempty (SSet.Edge.CompStruct g P.functor (SSet.Edge.id _)) := by
  obtain ⟨C, L, hL, D, hD⟩ := exists_model_monoid n PUnit.{1}
  exact ⟨C, L, hL, D, hD, fun P => P.exists_inverse_of_hasDuals (B := monoidObject n PUnit.{1})
    (GammaCompleteSanity.isSymmetricMonoidalComplete_monoidGamma n PUnit.{1})
    ((hasDuals_monoidGamma_iff PUnit.{1} n).2 fun _ => isAddUnit_of_subsingleton _) hD⟩

/-- There are fully dualizable objects and others: among the natural numbers `0` is fully dualizable
and `1` is not. -/
theorem exists_isFullyDualizable_and_not :
    ∃ (C : SSet.{1}) (L : nerve (InftyNCat.{0} n) ⟶ C) (hL : IsModel L) (D : SymmMonoidalObject C)
      (v w : (objectSpace L D) _⦋0⦌), D.diagram = imageDiagram L (monoidObject n ℕ) ∧
        IsFullyDualizable L hL D v ∧ ¬ IsFullyDualizable L hL D w := by
  obtain ⟨C, L, hL, D, hD⟩ := exists_model_monoid n ℕ
  have key : ∀ a : ℕ, ∃ v, IsFullyDualizable L hL D v ↔ IsAddUnit a := fun a => by
    obtain ⟨g, hg⟩ := exists_vertex_pick (underlying_eq_of_diagram_eq hD) (fun _ => a)
    exact ⟨SSet.yonedaEquiv g, isFullyDualizable_monoid_iff hD (fun _ => a) _
      ((congrArg (fun k => (SSet.mapSpace.edge k).edge)
        (Equiv.symm_apply_apply SSet.yonedaEquiv g)).trans hg)⟩
  obtain ⟨v, hv⟩ := key 0
  obtain ⟨w, hw⟩ := key 1
  exact ⟨C, L, hL, D, v, w, hD, hv.2 isAddUnit_zero, fun h => by simpa using hw.1 h⟩

end Units

/-! ### Vector spaces -/

/-- Finite-dimensional vector spaces are fully dualizable objects of the category of vector
spaces. -/
theorem UniversalPart.isFullyDualizable_vect {K : Type u} [Field K] {C : SSet.{u + 2}}
    {L : nerve (InftyNCat.{u + 1} 1) ⟶ C} {hL : IsModel L} {D : SymmMonoidalObject C}
    (P : UniversalPart L hL D) (hD : D.diagram = imageDiagram L (ObjectProperty.lift _ (vectGamma K)
      (GammaCompleteSanity.isSymmetricMonoidalComplete_vectGamma K).2))
    (x : ((vectGamma K).obj (1 : ℕ)).Obj) (hx : Module.Finite K (vectGamma.space K x))
    (v : (objectSpace L D) _⦋0⦌)
    (hv : (SSet.mapSpace.edge (SSet.yonedaEquiv.symm v)).edge =
      ((nerve.edgeMk (pick (A := ⟨(vectGamma K).obj (1 : ℕ),
        (GammaCompleteSanity.isSymmetricMonoidalComplete_vectGamma K).2 _⟩) x)).map L).edge) :
    IsFullyDualizable L hL D v := by
  obtain ⟨y, rfl⟩ := (mem_fullyDualizableCore_vectGamma_iff_mem_range K x).1
    ((mem_fullyDualizableCore_vectGamma_iff K x).2 hx)
  exact P.isFullyDualizable_of_natTrans
    (A := ObjectProperty.lift _ (fdVectGamma K)
      (GammaCompleteSanity.isSymmetricMonoidalComplete_fdVectGamma K).2)
    (B := ObjectProperty.lift _ (vectGamma K)
      (GammaCompleteSanity.isSymmetricMonoidalComplete_vectGamma K).2)
    { app := fun m => ObjectProperty.homMk ((fdVectIncl K).app m)
      naturality := fun _ _ f => ObjectProperty.hom_ext _ ((fdVectIncl K).naturality f) }
    (GammaCompleteSanity.isSymmetricMonoidalComplete_fdVectGamma K) (hasDuals_fdVectGamma K) hD y v
    hv

/-! ### The dimension matters -/

section ZeroLine

variable {C : SSet.{1}} {D : SymmMonoidalObject C}

/-- In dimension one the zero space is a fully dualizable object of the category of the line and the
zero space. -/
theorem isFullyDualizable_zeroPoint {L : nerve (InftyNCat.{0} 1) ⟶ C} {hL : IsModel L}
    (hD : D.diagram = imageDiagram L zeroLineObject) (v : (objectSpace L D) _⦋0⦌) :
    IsFullyDualizable L hL D v :=
  isFullyDualizable_of_diagram_eq (B := zeroLineObject) isSymmetricMonoidalComplete_zeroLineGamma
    hasDuals_zeroLineGamma hD v

/-- With identity 2-morphisms added, in dimension two, the zero space is no longer fully
dualizable. -/
theorem not_isFullyDualizable_zeroPoint {L : nerve (InftyNCat.{0} 2) ⟶ C} {hL : IsModel L}
    (hD : D.diagram = imageDiagram L zeroLineTwoObject) (v : (objectSpace L D) _⦋0⦌)
    (hv : (SSet.mapSpace.edge (SSet.yonedaEquiv.symm v)).edge =
      ((nerve.edgeMk (pick (A := zeroLineTwoObject.obj (1 : ℕ)) (zeroLineNerve.zeroPoint 1))).map
        L).edge) : ¬ IsFullyDualizable L hL D v := fun h =>
  (not_mem_fullyDualizableSpace_zeroPoint hL D hD v hv).1 h.mem_fullyDualizableSpace

end ZeroLine

end ComparisonTheorems.FullyDualizable
