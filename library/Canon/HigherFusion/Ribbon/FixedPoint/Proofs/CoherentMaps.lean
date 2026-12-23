import Canon.CobordismLurie.FunctorCategory.Proofs.Restriction
import Canon.HigherFusion.Ribbon.FixedPoint.Proofs.FamilyMaps
import Canon.HigherFusion.Ribbon.FixedPoint.Proofs.MapExtension
import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.ConstantFamilies
import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.Kan
import Canon.Lemmas.Supplements.HigherCat.SimplicialStrings
import Canon.Lemmas.Links3.Proofs.SimplicialSet.InjectivelyFibrant

/-!
# Families of maps and coherent transformations

The maps from a diagram to an injectively fibrant and locally constant one stay the same, up to weak
equivalence, over the elements with an operator to a simplex, and over the boxes with a family of
frames.  So the families of maps over the simplices form a Kan complex that is weakly equivalent to
the coherent transformations.

## Main results

* `Supplements.kanComplex_familyMaps`
* `Supplements.exists_isWeakEquivalence_familyMaps`: for diagrams on elements.
* `Supplements.exists_isWeakEquivalence_frameMaps`: for diagrams on boxes, over frames.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherBord HigherFusion
open CobordismProgram.Bisimplicial (diag)
open AdditionalLemmas.SegalCompletion (toDiag isWeakEquivalence_toDiag)
open FurtherTheory.AnimatedEquivalence (diagFlip)
open Published3 (IsInjectivelyFibrant)
open Published3.Links.InjectivelyFibrant (isInjectivelyFibrant_iff)

noncomputable section

namespace Supplements

section Restrict

variable {C E : Type} [SmallCategory C] [SmallCategory E]

/-- Maps of diagrams restrict along functors. -/
def restrictMaps (Φ : E ⥤ C) (A N : C ⥤ SSet.{0}) :
    Canon.mapSpace A N ⟶ Canon.mapSpace (Φ ⋙ A) (Φ ⋙ N) where
  app _ := ↾fun φ => Functor.whiskerLeft Φ φ

variable {P : C ⥤ Type} {A N : C ⥤ SSet.{0}}

/-- Maps to sections are maps to the diagram on the elements. -/
def mapsToSections (A : C ⥤ SSet.{0}) (H : P.Elements ⥤ SSet.{0}) :
    Canon.mapSpace A (descend H) ≅ Canon.mapSpace (CategoryOfElements.π P ⋙ A) H :=
  NatIso.ofComponents (fun l =>
    (show (A ⋙ tensorRight (SSet.stdSimplex.obj l.unop) ⟶ descend H) ≃
      (CategoryOfElements.π P ⋙ A ⋙ tensorRight (SSet.stdSimplex.obj l.unop) ⟶ H) from
    { toFun φ := Functor.whiskerLeft (CategoryOfElements.π P) φ ≫ descend.counit H
      invFun ψ := descend.lift ψ
      left_inv φ := NatTrans.ext <| funext fun c => NatTrans.ext <| funext fun m =>
        ConcreteCategory.hom_ext _ _ fun b => Subtype.ext <| funext fun w => funext fun u => by
          have h := congrArg (fun t => (t.app m b).1 w (𝟙 w.1)) (φ.naturality u)
          exact h.trans (congrArg (((φ.app c).app m b).1 w) (Category.comp_id u))
      right_inv ψ := NatTrans.ext <| funext fun w => NatTrans.ext <| funext fun m =>
        ConcreteCategory.hom_ext _ _ fun b => congrArg ((ψ.app w).app m)
          (congrArg (fun t => t.app m b)
            ((A ⋙ tensorRight (SSet.stdSimplex.obj l.unop)).map_id w.1)) }).toIso)

/-- If the sections of an injectively fibrant diagram over the elements have its values, then the
maps to it stay the same over the elements. -/
theorem isWeakEquivalence_restrictMaps (hN : IsInjectivelyFibrant N)
    (h : ∀ w, IsWeakEquivalence ((descend.counit (CategoryOfElements.π P ⋙ N)).app w))
    (hP : ∀ c, Nonempty (P.obj c)) :
    IsWeakEquivalence (restrictMaps (CategoryOfElements.π P) A N) := by
  let η : N ⟶ descend (CategoryOfElements.π P ⋙ N) := descend.lift (𝟙 _)
  have e (w : P.Elements) :
      η.app w.1 ≫ (descend.counit (CategoryOfElements.π P ⋙ N)).app w = 𝟙 _ :=
    SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun b =>
      congrArg (fun t => t.app m b) (N.map_id w.1)
  have hη (c : C) : IsWeakEquivalence (η.app c) := by
    obtain ⟨x⟩ := hP c
    exact .of_comp_right (h (P.elementsMk c x))
      ((e (P.elementsMk c x)).symm ▸ isWeakEquivalence_id _)
  have h' := (Bridge.isWeakEquivalence_iff _).1
    (Canon.mapSpace.isWeakEquivalence_postcomp_of_levelwise
      (fun c => (Bridge.isWeakEquivalence_iff _).2 (hη c)) ((isInjectivelyFibrant_iff _).2 hN)
      ((isInjectivelyFibrant_iff _).2 (isInjectivelyFibrant_descend
        (isInjectivelyFibrant_constant hN P))) A)
  have key : restrictMaps (CategoryOfElements.π P) A N =
      Canon.mapSpace.postcomp A η ≫ (mapsToSections A _).hom :=
    SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun φ => NatTrans.ext <| funext fun w =>
      (congrArg (φ.app w.1 ≫ ·) (e w)).symm.trans (Category.assoc _ _ _).symm
  rw [key]
  exact h'.comp (isWeakEquivalence_of_isIso _)

end Restrict

section Families

variable {P : PictureCellᵒᵖ ⥤ Type} {A N : P.Elements ⥤ SSet.{0}}

variable (P) in
/-- The elements with an operator to a simplex are the elements with a simplex of the simplicial set
of these operators. -/
def operatorElements (p : SimplexCategory) :
    (operatorsOver P p).Elements ⥤ (simplicesOver P (operatorSSet p)).Elements where
  obj x := ⟨⟨x.1, x.2.1⟩, x.2.2⟩
  map f := ⟨⟨f.1, congrArg Prod.fst f.2⟩, congrArg Prod.snd f.2⟩

variable (P) in
/-- The inverse functor. -/
def elementOperators (p : SimplexCategory) :
    (simplicesOver P (operatorSSet p)).Elements ⥤ (operatorsOver P p).Elements where
  obj x := ⟨x.1.1, (x.1.2, x.2)⟩
  map f := ⟨f.1.1, Prod.ext f.1.2 f.2⟩

/-- **The maps to a locally constant diagram stay the same over the operators to a simplex.** -/
theorem isWeakEquivalence_restrictMaps_fst (hN : IsInjectivelyFibrant N) (hc : IsLocallyConstant N)
    (p : SimplexCategory) :
    IsWeakEquivalence (restrictMaps (CategoryOfElements.map (operatorsOver.fst P p)) A N) := by
  have h := isWeakEquivalence_restrictMaps (A := A) (P := simplicesOver P (operatorSSet p)) hN
    (fun w => isWeakEquivalence_counit_simplicesOver (isWeakEquivalence_toUnit_operatorSSet p)
      (isInjectivelyFibrant_constant hN _)
      (fun e he _ _ _ _ f hf => hc e he f.1 hf) w)
    (fun c => ⟨OrderHom.const _ 0⟩)
  let B (F : P.Elements ⥤ SSet.{0}) := CategoryOfElements.π (simplicesOver P (operatorSSet p)) ⋙ F
  have : IsIso (restrictMaps (operatorElements P p) (B A) (B N)) :=
    ⟨restrictMaps (elementOperators P p) _ _, rfl, rfl⟩
  exact h.comp (isWeakEquivalence_of_isIso (restrictMaps (operatorElements P p) (B A) (B N)))

/-- The maps over the operators to all simplices have the same homotopy type. -/
theorem isWeakEquivalence_familyMapSpaces_map (hN : IsInjectivelyFibrant N)
    (hc : IsLocallyConstant N) {p q : SimplexCategoryᵒᵖ} (θ : p ⟶ q) :
    IsWeakEquivalence ((familyMapSpaces A N).map θ) :=
  (isWeakEquivalence_restrictMaps_fst (A := A) hN hc p.unop).of_comp_left
    (isWeakEquivalence_restrictMaps_fst (A := A) hN hc q.unop)

variable (A N)

/-- The projection from the product with a point. -/
def forgetPoint : A ⋙ tensorRight Δ[0] ⟶ A where
  app x := fst (A.obj x) Δ[0]

/-- The maps from one diagram to another, as constant families. -/
def mapsToDiag : Canon.mapSpace A N ⟶ diag.obj (familyMapSpaces A N) :=
  restrictMaps (CategoryOfElements.map (operatorsOver.fst P ⦋0⦌)) A N ≫
    toDiag.app (familyMapSpaces A N)

/-- The families of maps, as constant homotopies. -/
def familiesToDiag : familyMaps A N ⟶ diag.obj (familyMapSpaces A N) :=
  familyMaps.precomp (forgetPoint A) N ≫
    toDiag.app (familyMapSpaces A N).flip ≫ (diagFlip _).hom

variable {A N}

/-- The constant families are all families of homotopies up to weak equivalence. -/
theorem isWeakEquivalence_mapsToDiag (hN : IsInjectivelyFibrant N) (hc : IsLocallyConstant N) :
    IsWeakEquivalence (mapsToDiag A N) :=
  (isWeakEquivalence_restrictMaps_fst hN hc _).comp
    (isWeakEquivalence_toDiag fun _ => isWeakEquivalence_familyMapSpaces_map hN hc _)

/-- The constant homotopies are all families of homotopies up to weak equivalence. -/
theorem isWeakEquivalence_familiesToDiag (hN : IsInjectivelyFibrant N) :
    IsWeakEquivalence (familiesToDiag A N) := by
  let r : A ⟶ A ⋙ tensorRight Δ[0] :=
    { app x := lift (𝟙 (A.obj x)) (SSet.stdSimplex.isTerminalObj₀.from _)
      naturality x y f := CartesianMonoidalCategory.hom_ext _ _ (by simp)
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) }
  have h : forgetPoint A ≫ r = 𝟙 _ := NatTrans.ext <| funext fun x =>
    CartesianMonoidalCategory.hom_ext _ _ (by simp [r, forgetPoint])
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  have : IsIso (familyMaps.precomp (forgetPoint A) N) :=
    ⟨familyMaps.precomp r N, SSet.hom_ext fun p => ConcreteCategory.hom_ext _ _ fun φ => rfl,
      SSet.hom_ext fun p => ConcreteCategory.hom_ext _ _ fun φ => NatTrans.ext <| funext fun w =>
        (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (NatTrans.congr_app h _)).trans
          (Category.id_comp _))⟩
  exact (isWeakEquivalence_of_isIso _).comp ((isWeakEquivalence_toDiag fun n =>
    isWeakEquivalence_familyMapSpaces_flip_map hN n).comp (isWeakEquivalence_of_isIso _))

/-- A map of diagrams gives the same vertex in both ways. -/
theorem mapsToDiag_app_ofHom (u : A ⟶ N) :
    (mapsToDiag A N).app (op ⦋0⦌) (Canon.mapSpace.ofHom u) =
      (familiesToDiag A N).app (op ⦋0⦌)
        (Functor.whiskerLeft (CategoryOfElements.map (operatorsOver.fst P ⦋0⦌)) u) :=
  (toDiag_app_zero (V := familyMapSpaces A N) _).trans
    (toDiag_app_zero (V := (familyMapSpaces A N).flip) _).symm

/-- The simplex of an element with an operator to a part of a simplex. -/
def partSimplex {n : ℕ} (K : (Δ[n] : SSet.{0}).Subcomplex) :
    (partOver P K).toFunctor ⟶ pictureParam.op ⋙ (K : SSet.{0}) where
  app J := ↾fun x => ⟨_, x.2⟩

/-- An element with an operator to a part is an element with a simplex of the part. -/
theorem bijective_partSimplex {n : ℕ} (K : (Δ[n] : SSet.{0}).Subcomplex) (J : PictureCellᵒᵖ) :
    Function.Bijective fun x : (partOver P K).toFunctor.obj J =>
      (((partOver P K).ι ≫ operatorsOver.fst P ⦋n⦌).app J x, (partSimplex K).app J x) :=
  ⟨fun _ _ h => Subtype.ext (Prod.ext (congrArg (fun z => z.1) h)
      (congrArg (fun z : P.obj J × (K : SSet.{0}).obj (pictureParam.op.obj J) =>
        SSet.stdSimplex.asOrderHom z.2.1) h)),
    fun z => ⟨⟨(z.1, SSet.stdSimplex.asOrderHom z.2.1), z.2.2⟩, rfl⟩⟩

/-- **The families of maps to a locally constant diagram form a Kan complex.** -/
theorem kanComplex_familyMaps (hN : IsInjectivelyFibrant N) (hc : IsLocallyConstant N) :
    SSet.KanComplex (familyMaps A N) := by
  refine CobordismLurie.Equivariant.kanComplex_of_hornFilling fun n i f => ?_
  obtain ⟨u, hu⟩ := exists_partMap f
  obtain ⟨j, hj⟩ := exists_ne i
  obtain ⟨ψ, hψ⟩ := exists_constant_map (bijective_partSimplex (P := P) Λ[n + 1, i])
    (isWeakEquivalence_toUnit_horn i) (fun J x => ⟨⟨(x, OrderHom.const _ i),
      (mem_horn_iff_isInFacets _).2 ⟨j, hj, fun ⟨_, h⟩ => hj h.symm⟩⟩, rfl⟩) hN hc u
  obtain ⟨H, h₀, h₁⟩ := Canon.mapSpace.exists_homotopy_of_π₀_eq
    ((isInjectivelyFibrant_iff _).2 (isInjectivelyFibrant_elements hN)) hψ
  obtain ⟨γ, hγ⟩ := exists_extension_of_homotopy (partOver P Λ[n + 1, i])
    (isInjectivelyFibrant_elements (α := operatorsOver.fst P ⦋n + 1⦌) hN)
    (Functor.whiskerLeft (CategoryOfElements.map (operatorsOver.fst P ⦋n + 1⦌)) ψ) H h₀ h₁
  exact ⟨(SSet.yonedaEquiv (X := familyMaps A N)).symm γ, SSet.hom_ext fun m =>
    ConcreteCategory.hom_ext _ _ fun b => NatTrans.ext <| funext fun ⟨J, y⟩ =>
      (congrArg (fun t => t.app (partOver.mk b y)) hγ).trans (hu b y)⟩

end Families

section Coherent

variable {D : Type} [SmallCategory D] {A N : D ⥤ SSet.{0}}

open CobordismLurie.FunctorCategory (mapsToCoherent mapsToCoherent_app_apply
  isWeakEquivalence_mapsToCoherent)

/-- A map of diagrams, as a coherent transformation. -/
theorem mapsToCoherent_ofHom (u : A ⟶ N) :
    (mapsToCoherent A N).app (op ⦋0⦌) (Canon.mapSpace.ofHom u) = coherentNat.ofNatTrans u := by
  refine Subtype.ext (funext fun m => funext fun σ => SSet.hom_ext fun r => ?_)
  ext ⟨y, t, s⟩
  exact (mapsToCoherent_app_apply A N _ σ y t s).trans
    (congrArg (fun z => z.app r y) (u.naturality σ.hom)).symm

/-- A Kan complex that is weakly equivalent to the space of maps to an injectively fibrant diagram
is weakly equivalent to the coherent transformations. -/
theorem exists_isWeakEquivalence_of_maps (hN : IsInjectivelyFibrant N) {K Z : SSet.{0}}
    [SSet.KanComplex K] {a : Canon.mapSpace A N ⟶ Z} {b : K ⟶ Z} (ha : IsWeakEquivalence a)
    (hb : IsWeakEquivalence b) {k : (A ⟶ N) → K _⦋0⦌}
    (hk : ∀ u, a.app (op ⦋0⦌) (Canon.mapSpace.ofHom u) = b.app (op ⦋0⦌) (k u)) :
    ∃ f : coherentNat A N ⟶ K, IsWeakEquivalence f ∧
      ∀ u, SSet.mapπ₀ f (SSet.π₀.mk (coherentNat.ofNatTrans u)) = SSet.π₀.mk (k u) := by
  have hc : IsWeakEquivalence (mapsToCoherent A N) := (Bridge.isWeakEquivalence_iff _).1
    (isWeakEquivalence_mapsToCoherent A ((isInjectivelyFibrant_iff _).2 hN))
  obtain ⟨d, hd⟩ := (hb K).2 (HomotopyClass.mk (𝟙 _))
  obtain ⟨d, rfl⟩ := HomotopyClass.mk_surjective d
  obtain ⟨f, hf⟩ := (hc K).2 (HomotopyClass.mk (a ≫ d))
  obtain ⟨f, rfl⟩ := HomotopyClass.mk_surjective f
  have hd' : IsWeakEquivalence d :=
    hb.of_comp_left ((isWeakEquivalence_id _).of_homotopyClass_eq hd.symm)
  refine ⟨f, hc.of_comp_left ((ha.comp hd').of_homotopyClass_eq hf.symm), fun u => ?_⟩
  rw [← mapsToCoherent_ofHom]
  exact (congrFun (mapπ₀_eq_of_homotopyClass_mk_eq hf) (SSet.π₀.mk (Canon.mapSpace.ofHom u))).trans
    ((congrArg (fun z => SSet.π₀.mk (d.app (op ⦋0⦌) z)) (hk u)).trans
      (congrFun (mapπ₀_eq_of_homotopyClass_mk_eq hd) (SSet.π₀.mk (k u))))

end Coherent

/-- **The coherent transformations to a locally constant diagram are its families of maps.** -/
theorem exists_isWeakEquivalence_familyMaps {P : PictureCellᵒᵖ ⥤ Type} {A N : P.Elements ⥤ SSet.{0}}
    (hN : IsInjectivelyFibrant N) (hc : IsLocallyConstant N) :
    ∃ f : coherentNat A N ⟶ familyMaps A N, IsWeakEquivalence f ∧ ∀ u : A ⟶ N,
      SSet.mapπ₀ f (SSet.π₀.mk (coherentNat.ofNatTrans u)) = SSet.π₀.mk (X := familyMaps A N)
        (Functor.whiskerLeft (CategoryOfElements.map (operatorsOver.fst P ⦋0⦌)) u) := by
  have := kanComplex_familyMaps (A := A) hN hc
  exact exists_isWeakEquivalence_of_maps hN (isWeakEquivalence_mapsToDiag hN hc)
    (isWeakEquivalence_familiesToDiag hN) mapsToDiag_app_ofHom

/-- **The coherent transformations to a locally constant diagram are its families of maps over
frames.** -/
theorem exists_isWeakEquivalence_frameMaps {A N : PictureCellᵒᵖ ⥤ SSet.{0}}
    (hN : IsInjectivelyFibrant N)
    (hc : IsLocallyConstant (CategoryOfElements.π frameFamilies ⋙ N)) :
    ∃ f : coherentNat A N ⟶ frameMaps A N, IsWeakEquivalence f ∧ ∀ u : A ⟶ N,
      SSet.mapπ₀ f (SSet.π₀.mk (coherentNat.ofNatTrans u)) = SSet.π₀.mk (frameMaps.ofHom u) := by
  have hN' := isInjectivelyFibrant_constant hN frameFamilies
  have := kanComplex_familyMaps (A := CategoryOfElements.π frameFamilies ⋙ A) hN' hc
  exact exists_isWeakEquivalence_of_maps hN ((isWeakEquivalence_restrictMaps hN
    (isWeakEquivalence_counit hN' hc) fun _ => ⟨fun _ => 1⟩).comp
      (isWeakEquivalence_mapsToDiag hN' hc)) (isWeakEquivalence_familiesToDiag hN') fun u =>
    mapsToDiag_app_ofHom (Functor.whiskerLeft (CategoryOfElements.π frameFamilies) u)

end Supplements

end
