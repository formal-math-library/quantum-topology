import Canon.Lemmas.DerivedGeometry.AffineDescent.CoproductModels
import Canon.Lemmas.DerivedGeometry.AffineDescent.CopowerSystem
import Canon.Lemmas.DerivedGeometry.AffineDescent.DiagramClasses
import Canon.Lemmas.DerivedGeometry.FlatDescent.ExtensionSections

/-!
# The classes of a diagram of copowers

Over a left fibration corepresented at an algebra with model `R`, let a cosimplicial diagram have
as its value at `⦋n + 1⦌` the coproduct of a vertex `b` modelled by a cell extension `E` of `R` and
of that at `⦋n⦌`.  Then the classes on homology of any model of the diagram by semifree algebras
are under that of `R`, with a class from that of `E`, and each first coface has the class of a
cobase change of `E`.

## Main results

* `DerivedGeometry.AffineDescent.exists_copowerClasses`: the copower structure.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite InfinityCat CommDGAlgCat

noncomputable section

namespace DerivedGeometry.AffineDescent

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The image of the class of an arrow of a diagram is that of the composite diagram. -/
theorem imageClass_diagramHo_map {I : Type (u + 1)} [Category.{u + 1} I] {L B : SSet.{u + 1}}
    (G : nerve I ⟶ L) (p : L ⟶ B) {i j : I} (θ : i ⟶ j) :
    imageClass p ((diagramHo G).map θ) = (diagramHo (G ≫ p)).map θ :=
  imageClass_imageClass G p (nerveToHo.map θ)

/-- A square goes along a functor and comparisons of its values. -/
theorem map_square_eq {C D : Type*} [Category C] [Category D] (Φ : C ⥤ D) {A B A' B' : C}
    {a : A ⟶ A'} {b : B ⟶ B'} {g : A ⟶ B} {f : A' ⟶ B'} (h : g ≫ b = a ≫ f) {PA PB QA QB : D}
    {μA : Φ.obj A' ⟶ QA} {μB : Φ.obj B' ⟶ QB} {m : QA ⟶ QB} (hμ : Φ.map f ≫ μB = μA ≫ m)
    {νA : PA ⟶ Φ.obj A} {νB : PB ⟶ Φ.obj B} {g' : PA ⟶ PB} (hν : g' ≫ νB = νA ≫ Φ.map g) :
    g' ≫ νB ≫ Φ.map b ≫ μB = (νA ≫ Φ.map a ≫ μA) ≫ m := by
  rw [← Category.assoc g', hν, Category.assoc, ← Φ.map_comp_assoc, h, Φ.map_comp_assoc, hμ]
  simp only [Category.assoc]

open CellExtension in
/-- **The classes of a model of a diagram of copowers.** -/
theorem exists_copowerClasses (hT : InfinityCat.IsEquivalence (toAnimated k)) {L : SSet.{u + 1}}
    {p : L ⟶ animatedAlgebras k} (hp : leftFibrations p) {x : L _⦋0⦌} (hx : IsStronglyInitial x)
    {R : (semifreeAlgebras k).Obj} (ix : hoObj (p.app _ x) ≅ modelled R) (E : CellExtension R.1)
    {b : L _⦋0⦌} (ib : hoObj (p.app _ b) ≅ modelled (semifreeTotal E))
    {β₀ : hoObj x ⟶ hoObj b}
    (hβ₀ : imageClass p β₀ ≫ ib.hom = ix.hom ≫ modelledMap (Y := semifreeTotal E) E.incl)
    {d : nerve (AsSmall.{u + 1} SimplexCategory) ⟶ L}
    (β : hoObj b ⟶ (diagramHo d).obj (AsSmall.up.obj ⦋0⦌))
    (hcop : ∀ (n : ℕ) (z : L _⦋0⦌), Function.Bijective
      fun t : (diagramHo d).obj (AsSmall.up.obj ⦋n + 1⦌) ⟶ hoObj z =>
        ((diagramHo d).map (AsSmall.up.map (SimplexCategory.δ (0 : Fin (n + 2)))) ≫ t,
          β ≫ (diagramHo d).map
            (AsSmall.up.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0)) ≫ t))
    {c : nerve (AsSmall.{u + 1} SimplexCategory) ⟶ DGAlgebra k}
    {Φ : ((truncation 2).obj (animatedAlgebras k : SSet.{u + 1})).HomotopyCategory ⥤
      HomologyClasses k} (μ : ∀ A, Φ.obj (modelled A) ≅ (homologyClasses k).obj A)
    (ν : diagramHo (d ≫ p) ⋙ Φ ≅ diagramClasses c)
    (hμ : ∀ {A B : (semifreeAlgebras k).Obj} (f : A.1 ⟶ B.1),
      Φ.map (modelledMap f) ≫ (μ B).hom =
        (μ A).hom ≫ (homologyClasses k).map (homOfMap (X := A) (Y := B) f)) :
    ∃ h : CopowerStructure E (ofSmallSimplices ⋙ diagramClasses c), h.point =
      (μ (semifreeTotal E)).inv ≫ Φ.map (ib.inv ≫ imageClass p β) ≫ ν.hom.app _ := by
  have := animatedAlgebras.quasicategory k
  have := hp.innerFibration
  have : Quasicategory L := quasicategory_of_innerFibration p
  have hμ' : ∀ {A B : (semifreeAlgebras k).Obj} (f : A.1 ⟶ B.1),
      (homologyClasses k).map (homOfMap (X := A) (Y := B) f) ≫ (μ B).inv =
        (μ A).inv ≫ Φ.map (modelledMap f) := fun {A B} f => by
    rw [Iso.comp_inv_eq, Category.assoc, hμ, Iso.inv_hom_id_assoc]
  let G := diagramHo d
  let α : ∀ i, hoObj x ⟶ G.obj i := fun i => edgeClass (hx.nonempty_edge
    (d.app (op ⦋0⦌) (nerveEquiv.symm i))).some
  let A : ∀ i, modelled R ⟶ (diagramHo (d ≫ p)).obj i := fun i => ix.inv ≫ imageClass p (α i)
  have hA : ∀ {i j} (θ : i ⟶ j), A i ≫ (diagramHo (d ≫ p)).map θ = A j := fun {i j} θ =>
    (congrArg (A i ≫ ·) (imageClass_diagramHo_map d p θ).symm).trans ((Category.assoc _ _ _).trans
      (congrArg (ix.inv ≫ ·) ((imageClass_comp p _ _).symm.trans
        (congrArg (imageClass p) (hx.hom_eq _ _)))))
  let a : ∀ i, (homologyClasses k).obj R ⟶ (diagramClasses c).obj i := fun i =>
    (μ R).inv ≫ Φ.map (A i) ≫ ν.hom.app i
  let γ : (homologyClasses k).obj (semifreeTotal E) ⟶
      (diagramClasses c).obj (AsSmall.up.obj ⦋0⦌) :=
    (μ (semifreeTotal E)).inv ≫ Φ.map (ib.inv ≫ imageClass p β) ≫ ν.hom.app _
  refine ⟨{ base := fun Δ => a (AsSmall.up.obj Δ), base_map := fun {Δ Δ'} θ => ?_, point := γ,
            incl_point := ?_, coface := fun n => ?_ }, rfl⟩
  · change a _ ≫ (diagramClasses c).map (AsSmall.up.map θ) = a _
    simp only [a, Category.assoc]
    rw [← ν.hom.naturality (AsSmall.up.map θ), Functor.comp_map, ← Φ.map_comp_assoc, hA]
  · change (homologyClasses k).map (homOfMap (X := R) (Y := semifreeTotal E) E.incl) ≫ γ =
      a (AsSmall.up.obj ⦋0⦌)
    simp only [a, γ]
    rw [← Category.assoc, hμ' (B := semifreeTotal E) E.incl, Category.assoc]
    refine (congrArg ((μ R).inv ≫ ·) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ ν.hom.app _) (Φ.map_comp _ _).symm))).trans ?_
    have e : modelledMap (Y := semifreeTotal E) E.incl ≫ ib.inv = ix.inv ≫ imageClass p β₀ :=
      (ib.comp_inv_eq).2 ((ix.eq_inv_comp).2 hβ₀.symm |>.trans (Category.assoc _ _ _).symm)
    refine congrArg (fun t => (μ R).inv ≫ Φ.map t ≫ ν.hom.app _) ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ imageClass p β) e).trans
      ((Category.assoc _ _ _).trans (congrArg (ix.inv ≫ ·) ((imageClass_comp p _ _).symm.trans
        (congrArg (imageClass p) (hx.hom_eq _ _))))))
  · let δ₀ : (AsSmall.up.obj ⦋n⦌ : AsSmall.{u + 1} SimplexCategory) ⟶ AsSmall.up.obj ⦋n + 1⦌ :=
      AsSmall.up.map (SimplexCategory.δ (0 : Fin (n + 2)))
    let v₀ : (AsSmall.up.obj ⦋0⦌ : AsSmall.{u + 1} SimplexCategory) ⟶ AsSmall.up.obj ⦋n + 1⦌ :=
      AsSmall.up.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0)
    obtain ⟨F, ia, iv, hF, h₁, h₂⟩ := exists_coproduct_models hT hp hx ix E ib hβ₀
      (a := d.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj ⦋n⦌)))
      (v := d.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj ⦋n + 1⦌)))
      (i₁ := G.map δ₀) (i₂ := β ≫ G.map v₀) (fun z =>
        ⟨fun t t' e => (hcop n z).1 (Prod.ext (congrArg Prod.fst e :)
          ((Category.assoc _ _ _).symm.trans ((congrArg Prod.snd e :).trans (Category.assoc _ _ _)))),
          fun y => by
            obtain ⟨t, ht⟩ := (hcop n z).2 y
            exact ⟨t, Prod.ext (congrArg Prod.fst ht :)
              ((Category.assoc _ _ _).trans (congrArg Prod.snd ht :))⟩⟩)
    refine ⟨F, (ν.app _).symm ≪≫ Φ.mapIso ia ≪≫ μ _, (ν.app _).symm ≪≫ Φ.mapIso iv ≪≫ μ _,
      ?_, ?_, ?_⟩
    · refine (map_square_eq Φ (a := 𝟙 _) (b := ia.hom) (g := A _) ?_ (hμ (B := semifreeTotal F) F.incl)
        (νA := (μ R).inv) ?_).trans ?_
      · exact (Category.assoc _ _ _).trans ((congrArg (ix.inv ≫ ·) (hF _)).trans
          ((ix.inv_hom_id_assoc _).trans (Category.id_comp _).symm))
      · exact ((Category.assoc _ _ _).trans (congrArg ((μ R).inv ≫ ·)
          ((Category.assoc _ _ _).trans ((congrArg (Φ.map (A _) ≫ ·) (ν.hom_inv_id_app _)).trans
            (Category.comp_id _)))))
      · rw [Φ.map_id, Category.id_comp, Iso.inv_hom_id, Category.id_comp]
    · exact map_square_eq Φ (a := ia.hom) (b := iv.hom) (g := (diagramHo (d ≫ p)).map δ₀)
        ((congrArg (· ≫ iv.hom) (imageClass_diagramHo_map d p δ₀).symm).trans h₁)
        (hμ (A := semifreeTotal F) (B := semifreePushout F E) (E.push F.incl).incl)
        (ν.inv.naturality δ₀)
    · refine (Category.assoc _ _ _).symm.trans ((map_square_eq Φ (a := 𝟙 _) (b := iv.hom)
        (g := (ib.inv ≫ imageClass p β) ≫ (diagramHo (d ≫ p)).map v₀) ?_
        (hμ (A := semifreeTotal E) (B := semifreePushout F E) (E.pushHom F.incl))
        (νA := (μ (semifreeTotal E)).inv) ?_).trans ?_)
      · refine (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans ?_)
        refine ((congrArg (ib.inv ≫ ·) ?_).trans (ib.inv_hom_id_assoc _)).trans
          (Category.id_comp _).symm
        refine (congrArg (fun t => imageClass p β ≫ t ≫ iv.hom)
          (imageClass_diagramHo_map d p v₀).symm).trans ?_
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ iv.hom)
          (imageClass_comp p _ _).symm).trans h₂)
      · refine (Category.assoc _ _ _).trans ?_
        refine (congrArg (γ ≫ ·) (ν.inv.naturality v₀)).trans ?_
        refine (Category.assoc _ _ _).trans (congrArg ((μ (semifreeTotal E)).inv ≫ ·) ?_)
        exact (Category.assoc _ _ _).trans ((congrArg (Φ.map (ib.inv ≫ imageClass p β) ≫ ·)
          (ν.hom_inv_id_app_assoc _ _)).trans (Φ.map_comp _ _).symm)
      · rw [Φ.map_id, Category.id_comp, Iso.inv_hom_id, Category.id_comp]

end DerivedGeometry.AffineDescent

end
