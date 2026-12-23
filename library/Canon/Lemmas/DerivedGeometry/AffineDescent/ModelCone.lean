import Canon.Lemmas.DerivedGeometry.AffineDescent.AffineForget
import Canon.Lemmas.DerivedGeometry.AffineDescent.CopowerClasses
import Canon.Lemmas.DerivedGeometry.AffineDescent.CopowerDescent
import Canon.Lemmas.DerivedGeometry.AffineStack.EtaleDescent
import Canon.Lemmas.DerivedGeometry.LocallyTrivialPoints
import Canon.Lemmas.DerivedGeometry.MappingPrestack.DescentTransfer
import Canon.Lemmas.DerivedGeometry.Sieves.EtaleCobaseChange
import Canon.Lemmas.DerivedGeometry.Sieves.EtaleDescent
import Canon.Lemmas.DerivedGeometry.Sieves.SliceIdentity
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.RestrictsExtension
import Canon.Lemmas.InfinityCat.SegalConservative

/-!
# The apex of a diagram of copowers over an affine

Let `x` be a strongly initial vertex of a left fibration `L` over animated algebras, `x ⟶ b` an
edge over an étale covering and `D` a cosimplicial diagram in `L` whose value at `⦋n + 1⦌` is the
coproduct of `b` and that at `⦋n⦌`.  Then `D` lifts to a diagram under an object `z` so that its
value at `⦋0⦌` is the coproduct of `z` and `b`.

## Main results

* `DerivedGeometry.AffineDescent.exists_cone`: limit cones of algebras extend to `L`.
* `DerivedGeometry.AffineDescent.exists_apex`: the apex.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat InfinityCat.ConeCylinder CoherentNerve CommDGAlgCat
open InfinityCat.LeftLocalization (Restricts slice sliceEnd identityArrow sliceEnd_identityArrow
  leftFibrations_sliceEnd)

noncomputable section

namespace InfinityCat

/-- Components of a homotopy of diagrams in the homotopy category are natural. -/
theorem diagramHo_map_comp_component {I : Type u} [Category.{u} I] {B : SSet.{u}} [Quasicategory B]
    {f g : nerve I ⟶ B} (K : nerve I ⊗ Δ[1] ⟶ B) (h₀ : ι₀ ≫ K = f) (h₁ : ι₁ ≫ K = g) {i j : I}
    (θ : i ⟶ j) :
    (diagramHo f).map θ ≫ edgeClass (MapEdge.component K h₀ h₁ (nerveEquiv.symm j)) =
      edgeClass (MapEdge.component K h₀ h₁ (nerveEquiv.symm i)) ≫ (diagramHo g).map θ :=
  (homMk_component_square K h₀ h₁ (nerve.edgeMk θ)).symm

/-- A pair of maps that induces bijections still does so after composition with an isomorphism. -/
theorem bijective_comp_of_isIso {C : Type*} [Category C] {A B P P' Z : C} {i₁ : A ⟶ P}
    {i₂ : B ⟶ P} (h : Function.Bijective fun t : P ⟶ Z => (i₁ ≫ t, i₂ ≫ t)) (e : P ⟶ P')
    [IsIso e] : Function.Bijective fun t : P' ⟶ Z => ((i₁ ≫ e) ≫ t, (i₂ ≫ e) ≫ t) := by
  have he : Function.Bijective fun t : P' ⟶ Z => e ≫ t :=
    ⟨fun a b hab => (cancel_epi e).1 hab, fun t => ⟨inv e ≫ t, IsIso.hom_inv_id_assoc e t⟩⟩
  simpa only [Function.comp_def, Category.assoc] using h.comp he

/-- The inclusion under the cone point takes the edge of an arrow to that of the arrow. -/
theorem edgeMk_map_inclMap {I : Type u} [Category.{u} I] {i j : I} (θ : i ⟶ j) :
    (nerve.edgeMk θ).map (inclMap I) = nerve.edgeMk (WithInitial.incl.map θ) :=
  SSet.Edge.ext (ComposableArrows.ext₁ rfl rfl (by
    exact Eq.trans rfl ((Category.id_comp _).trans (Category.comp_id _)).symm))

/-- The classes along a diagram restricted from a cone. -/
theorem diagramHo_inclMap_comp_map {I : Type u} [Category.{u} I] {B : SSet.{u}}
    (G : nerve (WithInitial I) ⟶ B) {i j : I} (θ : i ⟶ j) :
    (diagramHo (inclMap I ≫ G)).map θ = (diagramHo G).map (WithInitial.incl.map θ) :=
  (congrArg (fun e : SSet.Edge (nerveEquiv.symm (WithInitial.incl.obj i))
    (nerveEquiv.symm (WithInitial.incl.obj j)) => edgeClass (SSet.Edge.map e G))
      (edgeMk_map_inclMap θ) :)

/-- The functor of a map of nerves restricted from a cone. -/
theorem functorOfNerveMap_inclMap_comp_map {I : Type u} [Category.{u} I] {D : Type u}
    [Category.{u} D] (G : nerve (WithInitial I) ⟶ nerve D) {i j : I} (θ : i ⟶ j) :
    (functorOfNerveMap (inclMap I ≫ G)).map θ =
      (functorOfNerveMap G).map (WithInitial.incl.map θ) :=
  (congrArg (fun e : SSet.Edge (nerveEquiv.symm (WithInitial.incl.obj i))
    (nerveEquiv.symm (WithInitial.incl.obj j)) => nerve.homEquiv (SSet.Edge.map e G))
      (edgeMk_map_inclMap θ) :)

/-- The class of an arrow of an equal diagram, after the equality of its source. -/
theorem eqToHom_comp_diagramHo_map {I : Type u} [Category.{u} I] {B : SSet.{u}}
    {G G' : nerve I ⟶ B} (h : G = G') {i j : I} (θ : i ⟶ j)
    {a : ((truncation 2).obj B).HomotopyCategory} (ha : a = (diagramHo G).obj i) :
    eqToHom ha ≫ (diagramHo G).map θ ≫ eqToHom (congrArg (fun φ => (diagramHo φ).obj j) h) =
      eqToHom (ha.trans (congrArg (fun φ => (diagramHo φ).obj i) h)) ≫ (diagramHo G').map θ := by
  subst h
  simp

end InfinityCat

namespace DerivedGeometry.AffineDescent

variable {k : Type u} [CommRing k] [Algebra ℚ k] {L : SSet.{u + 1}}
  {r : L ⟶ animatedAlgebras k}

omit [Algebra ℚ k] in
/-- A diagram is naturally equivalent to one over a diagram of models. -/
theorem exists_strict_lift (hT : InfinityCat.IsEquivalence (toAnimated k)) (hr : leftFibrations r)
    {I : Type (u + 1)} [Category.{u + 1} I] (D : nerve I ⟶ L) :
    ∃ (c : nerve I ⟶ DGAlgebra k) (D₁ : nerve I ⟶ L),
      D₁ ≫ r = c ≫ toAnimated k ∧ AreNaturallyEquivalent D₁ D := by
  have := animatedAlgebras.quasicategory k
  have := hr.innerFibration
  have : Quasicategory L := quasicategory_of_innerFibration r
  obtain ⟨-, -, G, -, hG⟩ := hT
  have h := ((hG.comp_left (D ≫ r)).symm)
  rw [Category.comp_id, ← Category.assoc] at h
  obtain ⟨H, h₀, h₁, hH⟩ := h
  have sq : CommSq D ι₀ r H := ⟨h₀.symm⟩
  have := leftAnodyne_ι₀ (nerve I) r hr
  let M := sq.lift
  refine ⟨(D ≫ r) ≫ G, ι₁ ≫ M, by rw [Category.assoc, sq.fac_right, h₁], ?_⟩
  refine AreNaturallyEquivalent.symm ⟨M, sq.fac_left, rfl, fun m =>
    (isInvertibleEdge_iff_edge _).2 (hr.isInvertibleEdge_of_map (by
      have h := (isInvertibleEdge_iff_edge _).1 (hH m)
      rwa [show r.app _ (SSet.Edge.mk' (SSet.yonedaEquiv (lift (SSet.const m) (𝟙 Δ[1]) ≫ M))).edge =
        (SSet.Edge.mk' (SSet.yonedaEquiv (lift (SSet.const m) (𝟙 Δ[1]) ≫ H))).edge from
          (SSet.yonedaEquiv_comp _ _).symm.trans (by rw [Category.assoc, sq.fac_right]; rfl)]))⟩

/-- **Limit cones of algebras extend to a corepresented left fibration.** -/
theorem exists_cone (hT : InfinityCat.IsEquivalence (toAnimated k)) (hr : leftFibrations r)
    {x : L _⦋0⦌} (hx : IsStronglyInitial x) {Q : Type (u + 1)} [Category.{u + 1} Q]
    {c : nerve (WithInitial Q) ⟶ DGAlgebra k}
    (hc : IsLimitCone (stdSimplex.isTerminalObj₀.from (DGAlgebra k)) c) {D : nerve Q ⟶ L}
    (hD : D ≫ r = inclMap Q ≫ c ≫ toAnimated k) :
    ∃ C : nerve (WithInitial Q) ⟶ L, inclMap Q ≫ C = D ∧ C ≫ r = c ≫ toAnimated k := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have := hr.innerFibration
  have : Quasicategory L := quasicategory_of_innerFibration r
  let X := c ≫ toAnimated k
  let j : Over.mk (inclMap Q ≫ X) ⟶ Over.mk X := Over.homMk (inclMap Q) rfl
  have : Mono j.left := inferInstanceAs (Mono (inclMap Q))
  have hspec : Restricts j (Prestack.Spec (r.app _ x)).1 :=
    (isLocalAlong_iff_restricts j (Prestack.Spec (r.app _ x)).2).1
      (Prestack.isLocalAlong_spec_of_areNaturallyEquivalent hT (r.app _ x) (Iso.refl _)
        (areNaturallyEquivalent_refl X) (inclMap Q) (Category.comp_id _)
        (by rw [Iso.refl_hom, Category.id_comp]; exact hc))
  obtain ⟨z, hz⟩ := (LeftLocalization.restricts_of_isStronglyInitial
    (W := (Prestack.Spec (r.app _ x)).1) (W' := Over.mk r) (Prestack.Spec (r.app _ x)).2 hr
    (HomInitial.isStronglyInitial_identity (r.app _ x)) hx (SSet.yonedaEquiv_const _).symm j
    hspec).exists_comp_eq (Over.homMk D hD)
  exact ⟨z.left, congrArg CommaMorphism.left hz, Over.w z⟩

/-- A coproduct of any two vertices, modelled by a cobase change. -/
theorem exists_coproduct_vertex (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hr : leftFibrations r) {x : L _⦋0⦌} (hx : IsStronglyInitial x)
    {R : (semifreeAlgebras k).Obj} (ix : hoObj (r.app _ x) ≅ modelled R) (E : CellExtension R.1)
    {b : L _⦋0⦌} (ib : hoObj (r.app _ b) ≅ modelled (CellExtension.semifreeTotal E))
    {β₀ : hoObj x ⟶ hoObj b}
    (hβ₀ : imageClass r β₀ ≫ ib.hom =
      ix.hom ≫ modelledMap (Y := CellExtension.semifreeTotal E) E.incl) (a : L _⦋0⦌) :
    ∃ (G : CellExtension R.1) (ia : hoObj (r.app _ a) ≅ modelled (CellExtension.semifreeTotal G))
      (v : L _⦋0⦌) (i₁ : hoObj a ⟶ hoObj v) (i₂ : hoObj b ⟶ hoObj v)
      (iv : hoObj (r.app _ v) ≅ modelled (CellExtension.semifreePushout G E)),
      (∀ z : L _⦋0⦌, Function.Bijective fun t : hoObj v ⟶ hoObj z => (i₁ ≫ t, i₂ ≫ t)) ∧
      imageClass r i₁ ≫ iv.hom = ia.hom ≫
        modelledMap (Y := CellExtension.semifreePushout G E) (E.push G.incl).incl ∧
      imageClass r i₂ ≫ iv.hom = ib.hom ≫
        modelledMap (Y := CellExtension.semifreePushout G E) (E.pushHom G.incl) := by
  have := animatedAlgebras.quasicategory k
  have := hr.innerFibration
  have : Quasicategory L := quasicategory_of_innerFibration r
  obtain ⟨ιa, hιa, ha⟩ := exists_slice_vertex a
  obtain ⟨ιb, hιb, hb⟩ := exists_slice_vertex b
  suffices key : ∀ {Y P : SSet.{u + 1}} {g : Y ⟶ L} {h : P ⟶ L}, leftFibrations g →
      leftFibrations h → ∀ {y : Y _⦋0⦌}, IsStronglyInitial y → ∀ {q : P _⦋0⦌},
      IsStronglyInitial q → g.app _ y = a → h.app _ q = b →
      ∃ (G : CellExtension R.1) (ia : hoObj (r.app _ a) ≅ modelled (CellExtension.semifreeTotal G))
        (v : L _⦋0⦌) (i₁ : hoObj a ⟶ hoObj v) (i₂ : hoObj b ⟶ hoObj v)
        (iv : hoObj (r.app _ v) ≅ modelled (CellExtension.semifreePushout G E)),
        (∀ z : L _⦋0⦌, Function.Bijective fun t : hoObj v ⟶ hoObj z => (i₁ ≫ t, i₂ ≫ t)) ∧
        imageClass r i₁ ≫ iv.hom = ia.hom ≫
          modelledMap (Y := CellExtension.semifreePushout G E) (E.push G.incl).incl ∧
        imageClass r i₂ ≫ iv.hom = ib.hom ≫
          modelledMap (Y := CellExtension.semifreePushout G E) (E.pushHom G.incl) from
    key (altSlice.leftFibrations_forget _) (altSlice.leftFibrations_forget _) hιa hιb ha hb
  rintro Y P g h hg hh y hy q hq rfl rfl
  obtain ⟨G, ia, v, i₁, i₂, iv, -, hbij, -, h₁, h₂⟩ := exists_coproduct_push hT hr hx
    hg hh hy hq ix E ib hβ₀
  exact ⟨G, ia, v, i₁, i₂, iv, hbij, h₁, h₂⟩

/-- The arrow from the cone point to the vertex at `⦋0⦌`. -/
abbrev apexArrow : (WithInitial.star : WithInitial (AsSmall.{u + 1} SimplexCategory)) ⟶ WithInitial.incl.obj (AsSmall.up.obj ⦋0⦌ : AsSmall.{u + 1} SimplexCategory) :=
  WithInitial.starInitial.to _

/-- **Universality at the cone point.**  In a cone of a diagram of copowers over a limit cone of
algebras the value at `⦋0⦌` is the coproduct of the cone point and `b`. -/
theorem bijective_of_cone (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hr : leftFibrations r) {x : L _⦋0⦌} (hx : IsStronglyInitial x)
    {R : (semifreeAlgebras k).Obj} (ix : hoObj (r.app _ x) ≅ modelled R) {E : CellExtension R.1}
    (hE : IsFaithfullyFlatMap E.incl) {b : L _⦋0⦌}
    (ib : hoObj (r.app _ b) ≅ modelled (CellExtension.semifreeTotal E)) {β₀ : hoObj x ⟶ hoObj b}
    (hβ₀ : imageClass r β₀ ≫ ib.hom =
      ix.hom ≫ modelledMap (Y := CellExtension.semifreeTotal E) E.incl)
    {c : nerve (WithInitial (AsSmall.{u + 1} SimplexCategory)) ⟶ DGAlgebra k}
    (hq : IsQuasiIsoAtVertices
      (unitDiagram c (WithInitial.map ofSmallSimplices.{u})).complex.apexConeMap)
    {C : nerve (WithInitial (AsSmall.{u + 1} SimplexCategory)) ⟶ L} (hC : C ≫ r = c ≫ toAnimated k)
    (β : hoObj b ⟶ (diagramHo (inclMap (AsSmall.{u + 1} SimplexCategory) ≫ C)).obj (AsSmall.up.obj ⦋0⦌ : AsSmall.{u + 1} SimplexCategory))
    (hcop : ∀ (n : ℕ) (z : L _⦋0⦌), Function.Bijective
      fun t : (diagramHo (inclMap (AsSmall.{u + 1} SimplexCategory) ≫ C)).obj (AsSmall.up.obj ⦋n + 1⦌) ⟶ hoObj z =>
        ((diagramHo (inclMap (AsSmall.{u + 1} SimplexCategory) ≫ C)).map
            (AsSmall.up.map (SimplexCategory.δ (0 : Fin (n + 2)))) ≫ t,
          β ≫ (diagramHo (inclMap (AsSmall.{u + 1} SimplexCategory) ≫ C)).map
            (AsSmall.up.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0)) ≫ t)) (z : L _⦋0⦌) :
    Function.Bijective fun t : (diagramHo C).obj (WithInitial.incl.obj (AsSmall.up.obj ⦋0⦌ : AsSmall.{u + 1} SimplexCategory)) ⟶ hoObj z =>
      ((diagramHo C).map apexArrow ≫ t, β ≫ t) := by
  have := animatedAlgebras.quasicategory k
  have := hr.innerFibration
  have : Quasicategory L := quasicategory_of_innerFibration r
  obtain ⟨Φ, μ, ν, hΦ, hμ⟩ := exists_classTransport hT (c := c) (X := C ≫ r)
    (hC ▸ areNaturallyEquivalent_refl _)
  let ν₀ : diagramHo ((inclMap (AsSmall.{u + 1} SimplexCategory) ≫ C) ≫ r) ⋙ Φ ≅ diagramClasses (inclMap (AsSmall.{u + 1} SimplexCategory) ≫ c) :=
    NatIso.ofComponents (fun i => ν.app (WithInitial.incl.obj i))
      fun θ => (congrArg (· ≫ _) (congrArg Φ.map
        (diagramHo_inclMap_comp_map (C ≫ r) θ))).trans
      ((ν.hom.naturality (WithInitial.incl.map θ)).trans (congrArg (_ ≫ ·)
        (functorOfNerveMap_inclMap_comp_map (c ≫ homologyNerve k) θ).symm))
  obtain ⟨h₀, hpoint⟩ := exists_copowerClasses hT hr hx ix E ib hβ₀ (d := inclMap (AsSmall.{u + 1} SimplexCategory) ≫ C) β hcop
    μ ν₀ hμ
  let v := WithInitial.map ofSmallSimplices.{u}
  have hmap : ∀ {i j : AsSmall.{u} SimplexCategory} (f : i ⟶ j),
      (ofSmallSimplices ⋙ diagramClasses (inclMap _ ≫ c)).map f =
        (WithInitial.incl ⋙ v ⋙ diagramClasses c).map f := fun f =>
    functorOfNerveMap_inclMap_comp_map (c ≫ homologyNerve k) (ofSmallSimplices.map f)
  let h : CopowerStructure E (WithInitial.incl ⋙ v ⋙ diagramClasses c) :=
    { base := h₀.base
      base_map := fun {Δ Δ'} f => (congrArg (h₀.base Δ ≫ ·) (hmap _).symm).trans (h₀.base_map f)
      point := h₀.point
      incl_point := h₀.incl_point
      coface := fun n => by
        obtain ⟨F, κ, κ', e₁, e₂, e₃⟩ := h₀.coface n
        exact ⟨F, κ, κ', e₁, (congrArg (· ≫ _) (hmap _).symm).trans e₂,
          (congrArg (h₀.point ≫ · ≫ _) (hmap _).symm).trans e₃⟩ }
  obtain ⟨G, ia, w, i₁, i₂, iw, huniv, h₁, h₂⟩ := exists_coproduct_vertex hT hr hx ix E ib hβ₀
    (C.app (op ⦋0⦌) (nerveEquiv.symm WithInitial.star))
  let aug : hoObj (C.app (op ⦋0⦌) (nerveEquiv.symm WithInitial.star)) ⟶
      (diagramHo C).obj (WithInitial.incl.obj (AsSmall.up.obj ⦋0⦌ : AsSmall.{u + 1} SimplexCategory)) := (diagramHo C).map apexArrow
  obtain ⟨j, hj⟩ := (huniv _).2 (aug, β)
  have hj₁' : i₁ ≫ j = aug := congrArg Prod.fst hj
  have hj₂' : i₂ ≫ j = β := congrArg Prod.snd hj
  let ρ : (homologyClasses k).obj (CellExtension.semifreeTotal G) ≅
      (diagramClasses c).obj (v.obj .star) :=
    (μ _).symm ≪≫ Φ.mapIso ia.symm ≪≫ ν.app _
  let jc : (homologyClasses k).obj (CellExtension.semifreePushout G E) ⟶
      (diagramClasses c).obj (v.obj (.of (smallSimplex 0))) :=
    (μ _).inv ≫ Φ.map (iw.inv ≫ imageClass r j) ≫ ν.hom.app _
  have hμ' : ∀ {A B : (semifreeAlgebras k).Obj} (f : A.1 ⟶ B.1),
      (homologyClasses k).map (homOfMap (X := A) (Y := B) f) ≫ (μ B).inv =
        (μ A).inv ≫ Φ.map (modelledMap f) := fun {A B} f => by
    rw [Iso.comp_inv_eq, Category.assoc, hμ, Iso.inv_hom_id_assoc]
  have hj₁ : (homologyClasses k).map (homOfMap
      (X := CellExtension.semifreeTotal G) (Y := CellExtension.semifreePushout G E)
        (E.push G.incl).incl) ≫ jc =
      ρ.hom ≫ (diagramClasses c).map (v.map (ModuleDiagram.augmentationArrow ⦋0⦌)) := by
    have key : modelledMap (Y := CellExtension.semifreePushout G E) (E.push G.incl).incl ≫
        iw.inv ≫ imageClass r j =
          ia.inv ≫ (diagramHo (C ≫ r)).map (v.map (ModuleDiagram.augmentationArrow ⦋0⦌)) := by
      refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ imageClass r j)
        ((iw.comp_inv_eq).2 ((ia.eq_inv_comp).2 h₁.symm |>.trans (Category.assoc _ _ _).symm))).trans
          ((Category.assoc _ _ _).trans (congrArg (ia.inv ≫ ·) ?_))))
      exact (imageClass_comp r i₁ j).symm.trans ((congrArg (imageClass r) hj₁').trans
        ((imageClass_diagramHo_map C r apexArrow).trans (congrArg (diagramHo (C ≫ r)).map
          (WithInitial.starInitial.hom_ext _ _))))
    refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hμ' _)).trans
      ((Category.assoc _ _ _).trans (congrArg ((μ _).inv ≫ ·) ?_)))).trans
        (Category.assoc _ _ _).symm
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ((Φ.map_comp _ _).symm.trans
      ((congrArg Φ.map key).trans (Φ.map_comp _ _)))).trans ((Category.assoc _ _ _).trans
        ((congrArg (Φ.map ia.inv ≫ ·) (ν.hom.naturality _)).trans (Category.assoc _ _ _).symm)))
  have hj₂ : (homologyClasses k).map (homOfMap
      (X := CellExtension.semifreeTotal E) (Y := CellExtension.semifreePushout G E)
        (E.pushHom G.incl)) ≫ jc = h.point := by
    refine Eq.trans ?_ hpoint.symm
    have key : modelledMap (Y := CellExtension.semifreePushout G E) (E.pushHom G.incl) ≫
        iw.inv ≫ imageClass r j = ib.inv ≫ imageClass r β :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ imageClass r j)
        ((iw.comp_inv_eq).2 ((ib.eq_inv_comp).2 h₂.symm |>.trans (Category.assoc _ _ _).symm))).trans
          ((Category.assoc _ _ _).trans (congrArg (ib.inv ≫ ·)
            ((imageClass_comp r i₂ j).symm.trans (congrArg (imageClass r) hj₂')))))
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hμ' _)).trans
      ((Category.assoc _ _ _).trans (congrArg ((μ _).inv ≫ ·) ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) ((Φ.map_comp _ _).symm.trans (congrArg Φ.map key)))))))
  have hjc := unitDiagram.isIso_of_copowerStructure hE h hq G ρ jc hj₁ hj₂
  let e : Φ.obj (modelled (CellExtension.semifreePushout G E)) ≅
      (diagramHo (C ≫ r) ⋙ Φ).obj (WithInitial.incl.obj
        (AsSmall.up.obj ⦋0⦌ : AsSmall.{u + 1} SimplexCategory)) :=
    μ _ ≪≫ @asIso _ _ _ _ jc hjc ≪≫ (ν.app _).symm
  have he : Φ.map (iw.inv ≫ imageClass r j) = e.hom :=
    ((congrArg ((μ _).hom ≫ ·) ((Category.assoc _ _ _).trans (congrArg ((μ _).inv ≫ ·)
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (ν.hom_inv_id_app _)).trans
        (Category.comp_id _)))))).trans ((μ _).hom_inv_id_assoc _)).symm
  have hf : IsIso (iw.inv ≫ imageClass r j) :=
    @Functor.ReflectsIsomorphisms.reflects _ _ _ _ Φ hΦ _ _ _ (he ▸ e.isIso_hom)
  have : IsIso (imageClass r j) := by
    rw [← iw.hom_inv_id_assoc (imageClass r j)]
    exact @IsIso.comp_isIso' _ _ _ _ _ _ _ iw.isIso_hom hf
  have : IsIso j := isIso_of_isIso_imageClass hr j
  rw [show (diagramHo C).map apexArrow = i₁ ≫ j from hj₁'.symm, ← hj₂']
  exact bijective_comp_of_isIso (huniv z) j

/-- **Cones of diagrams of copowers over diagrams of models.** -/
theorem exists_universal_cone (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hr : leftFibrations r) {x : L _⦋0⦌} (hx : IsStronglyInitial x) {b : L _⦋0⦌}
    (e : SSet.Edge x b) (he : r.app _ e.edge ∈ etaleCoverings k)
    {c₀ : nerve (AsSmall.{u + 1} SimplexCategory) ⟶ DGAlgebra k}
    {D : nerve (AsSmall.{u + 1} SimplexCategory) ⟶ L} (hD : D ≫ r = c₀ ≫ toAnimated k)
    (β : hoObj b ⟶ (diagramHo D).obj (AsSmall.up.obj ⦋0⦌))
    (hcop : ∀ (n : ℕ) (z : L _⦋0⦌), Function.Bijective
      fun t : (diagramHo D).obj (AsSmall.up.obj ⦋n + 1⦌) ⟶ hoObj z =>
        ((diagramHo D).map (AsSmall.up.map (SimplexCategory.δ (0 : Fin (n + 2)))) ≫ t,
          β ≫ (diagramHo D).map (AsSmall.up.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0)) ≫ t)) :
    ∃ (C : nerve (WithInitial (AsSmall.{u + 1} SimplexCategory)) ⟶ L)
      (β' : hoObj b ⟶ (diagramHo C).obj (WithInitial.incl.obj (AsSmall.up.obj ⦋0⦌))),
      inclMap _ ≫ C = D ∧ HEq β' β ∧ ∀ z : L _⦋0⦌, Function.Bijective
        fun t : (diagramHo C).obj (WithInitial.incl.obj (AsSmall.up.obj ⦋0⦌)) ⟶ hoObj z =>
          ((diagramHo C).map apexArrow ≫ t, β' ≫ t) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨R, ⟨ix⟩⟩ := exists_model hT (r.app _ x)
  obtain ⟨E, ib, hy, hflat, -, hff⟩ := exists_model_extension hT (e.map r) ix he.1 he.2
  have hE : IsFaithfullyFlatMap E.incl := ⟨hff, hflat.2⟩
  have hβ₀ : imageClass r (edgeClass e) ≫ ib.hom =
      ix.hom ≫ modelledMap (Y := CellExtension.semifreeTotal E) E.incl := hy
  obtain ⟨Φ, μ, ν, -, hμ⟩ := exists_classTransport hT (c := c₀) (X := D ≫ r)
    (hD ▸ areNaturallyEquivalent_refl _)
  obtain ⟨h, -⟩ := exists_copowerClasses hT hr hx ix E ib hβ₀ (d := D) β hcop μ ν hμ
  obtain ⟨c, rfl, hq, hlim⟩ := unitDiagram.exists_limitCone_of_copowerStructure c₀
    toSmallSimplices.{u} ofSmallSimplices.{u} rfl rfl hE h
  obtain ⟨C, rfl, hC⟩ := exists_cone hT hr hx hlim (hD.trans (Category.assoc _ _ _))
  exact ⟨C, β, rfl, HEq.rfl, bijective_of_cone hT hr hx ix hE ib hβ₀ hq hC β hcop⟩

omit [Algebra ℚ k] in
/-- A diagram of copowers transported along a homotopy. -/
theorem bijective_transport [Quasicategory L] {b : L _⦋0⦌}
    {D₁ D : nerve (AsSmall.{u + 1} SimplexCategory) ⟶ L}
    (γ : diagramHo D₁ ≅ diagramHo D) (β : hoObj b ⟶ (diagramHo D).obj (AsSmall.up.obj ⦋0⦌))
    (n : ℕ) (z : ((truncation 2).obj L).HomotopyCategory)
    (h : Function.Bijective fun t : (diagramHo D).obj (AsSmall.up.obj ⦋n + 1⦌) ⟶ z =>
      ((diagramHo D).map (AsSmall.up.map (SimplexCategory.δ (0 : Fin (n + 2)))) ≫ t,
        β ≫ (diagramHo D).map (AsSmall.up.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0)) ≫ t)) :
    Function.Bijective fun t : (diagramHo D₁).obj (AsSmall.up.obj ⦋n + 1⦌) ⟶ z =>
      ((diagramHo D₁).map (AsSmall.up.map (SimplexCategory.δ (0 : Fin (n + 2)))) ≫ t,
        (β ≫ γ.inv.app _) ≫
          (diagramHo D₁).map (AsSmall.up.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0)) ≫ t) := by
  have hb := (((γ.app _).homFromEquiv (Z := z)).symm.prodCongr (Equiv.refl _)).bijective.comp
    (h.comp ((γ.app _).homFromEquiv (Z := z)).bijective)
  refine (iff_of_eq (congrArg Function.Bijective (funext fun t => Prod.ext ?_ ?_))).1 hb
  · change (γ.app _).hom ≫ _ ≫ (γ.app _).inv ≫ t = _
    simp
  · change β ≫ _ ≫ γ.inv.app _ ≫ t = (β ≫ γ.inv.app _) ≫ _
    exact ((congrArg (β ≫ ·) (γ.inv.naturality_assoc _ _)).trans (Category.assoc _ _ _).symm)

/-- **A cone lifts to the slice under its apex**, along a homotopy from its base. -/
theorem exists_lift_of_cone [Quasicategory L]
    (C : nerve (WithInitial (AsSmall.{u + 1} SimplexCategory)) ⟶ L)
    {D : nerve (AsSmall.{u + 1} SimplexCategory) ⟶ L}
    (K : nerve (AsSmall.{u + 1} SimplexCategory) ⊗ Δ[1] ⟶ L)
    (k₀ : ι₀ ≫ K = inclMap _ ≫ C) (k₁ : ι₁ ≫ K = D)
    (γ : (diagramHo C).obj (WithInitial.incl.obj (AsSmall.up.obj ⦋0⦌)) ≅
      (diagramHo D).obj (AsSmall.up.obj ⦋0⦌))
    (hγ : γ.hom = edgeClass (MapEdge.component K k₀ k₁
      (nerveEquiv.symm (AsSmall.up.obj ⦋0⦌ : AsSmall.{u + 1} SimplexCategory)))) {b : L _⦋0⦌}
    (β : hoObj b ⟶ (diagramHo D).obj (AsSmall.up.obj ⦋0⦌))
    (huniv : ∀ z : L _⦋0⦌, Function.Bijective
      fun t : (diagramHo C).obj (WithInitial.incl.obj (AsSmall.up.obj ⦋0⦌)) ⟶ hoObj z =>
        ((diagramHo C).map apexArrow ≫ t, (β ≫ γ.inv) ≫ t)) :
    ∃ (z : L _⦋0⦌) (D' : nerve (AsSmall.{u + 1} SimplexCategory) ⟶ slice z)
      (hD' : D' ≫ sliceEnd z = D)
      (κ : hoObj (identityArrow z) ⟶
        hoObj (D'.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj ⦋0⦌)))),
      ∀ w, Function.Bijective fun t : (diagramHo D).obj (AsSmall.up.obj ⦋0⦌) ⟶ w =>
        ((imageClass (sliceEnd z) κ ≫
            eqToHom (congrArg (fun φ : nerve (AsSmall.{u + 1} SimplexCategory) ⟶ L =>
              hoObj (φ.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj ⦋0⦌)))) hD')) ≫ t,
          β ≫ t) := by
  let o : AsSmall.{u + 1} SimplexCategory := AsSmall.up.obj ⦋0⦌
  let z := C.app (op ⦋0⦌) (nerveEquiv.symm WithInitial.star)
  refine ⟨z, ?_⟩
  let π := sliceEnd z
  have hπ : leftFibrations π := leftFibrations_sliceEnd z
  have := hπ.innerFibration
  have : Quasicategory (slice z) :=
    quasicategory_of_innerFibration π
  let id₀ : (slice z) _⦋0⦌ := identityArrow z
  have hstar : IsStronglyInitial
      (nerveEquiv.symm (WithInitial.star : WithInitial (AsSmall.{u + 1} SimplexCategory))) :=
    fun n σ hσ => nerve_boundary_extension_of_isInitial (X := WithInitial.star)
      WithInitial.starInitial n σ hσ
  obtain ⟨C', hC', hid⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial hπ C hstar id₀
    (sliceEnd_identityArrow z)
  have sq : CommSq (inclMap _ ≫ C') ι₀ π K := ⟨by rw [Category.assoc, hC', k₀]⟩
  have := leftAnodyne_ι₀ (nerve (AsSmall.{u + 1} SimplexCategory)) π hπ
  let M := sq.lift
  have hM : (ι₁ ≫ M) ≫ π = D := by rw [Category.assoc, sq.fac_right, k₁]
  let e : hoObj ((inclMap _ ≫ C').app (op ⦋0⦌) (nerveEquiv.symm o)) ⟶
      hoObj ((ι₁ ≫ M).app (op ⦋0⦌) (nerveEquiv.symm o)) :=
    edgeClass (MapEdge.component M sq.fac_left rfl (nerveEquiv.symm o))
  let κ₀ : hoObj id₀ ⟶ (diagramHo C').obj (WithInitial.incl.obj o) :=
    eqToHom (congrArg hoObj hid.symm) ≫ (diagramHo C').map apexArrow
  refine ⟨ι₁ ≫ M, hM, κ₀ ≫ e, fun w => ?_⟩
  have hκ₀ : imageClass π κ₀ ≫ eqToHom (congrArg (fun φ : nerve (WithInitial _) ⟶ L =>
        hoObj (φ.app (op ⦋0⦌) (nerveEquiv.symm (WithInitial.incl.obj o)))) hC') =
      eqToHom (congrArg hoObj (sliceEnd_identityArrow z)) ≫ (diagramHo C).map apexArrow := by
    refine (congrArg (· ≫ _) (imageClass_comp π _ _)).trans ((Category.assoc _ _ _).trans ?_)
    refine (congrArg (_ ≫ · ≫ _) (imageClass_diagramHo_map C' π apexArrow)).trans ?_
    refine (congrArg (· ≫ _) (eqToHom_map _ _)).trans ?_
    exact eqToHom_comp_diagramHo_map hC' apexArrow _
  have he : imageClass π e ≫ eqToHom (congrArg (fun φ : nerve (AsSmall.{u + 1} SimplexCategory) ⟶ L =>
        hoObj (φ.app (op ⦋0⦌) (nerveEquiv.symm o))) hM) =
      eqToHom (congrArg (fun φ : nerve (WithInitial _) ⟶ L =>
        hoObj (φ.app (op ⦋0⦌) (nerveEquiv.symm (WithInitial.incl.obj o)))) hC') ≫ γ.hom := by
    rw [hγ]
    exact edgeClass_comp_eqToHom ((MapEdge.component M sq.fac_left rfl (nerveEquiv.symm o)).map π) _
      ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) sq.fac_right))))
      (congrArg (fun φ : nerve (WithInitial _) ⟶ L =>
        φ.app (op ⦋0⦌) (nerveEquiv.symm (WithInitial.incl.obj o))) hC')
      (congrArg (fun φ : nerve (AsSmall.{u + 1} SimplexCategory) ⟶ L =>
        φ.app (op ⦋0⦌) (nerveEquiv.symm o)) hM)
  have hκ : imageClass π (κ₀ ≫ e) ≫ eqToHom (congrArg (fun φ : nerve (AsSmall.{u + 1} SimplexCategory) ⟶ L =>
        hoObj (φ.app (op ⦋0⦌) (nerveEquiv.symm o))) hM) =
      eqToHom (congrArg hoObj (sliceEnd_identityArrow z)) ≫ (diagramHo C).map apexArrow ≫ γ.hom :=
    (congrArg (· ≫ _) (imageClass_comp π _ _)).trans ((Category.assoc _ _ _).trans
      ((congrArg (imageClass π κ₀ ≫ ·) he).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ γ.hom) hκ₀).trans (Category.assoc _ _ _)))))
  obtain ⟨w, rfl⟩ := Truncated.HomotopyCategory.mk_surjective w
  have hb := bijective_comp_of_isIso (huniv w) γ.hom
  have hβ : (β ≫ γ.inv) ≫ γ.hom = β :=
    (Category.assoc _ _ _).trans ((congrArg (β ≫ ·) γ.inv_hom_id).trans (Category.comp_id _))
  replace hb := Eq.mp (congrArg (fun a : hoObj b ⟶ (diagramHo D).obj o => Function.Bijective
    fun t : (diagramHo D).obj o ⟶ hoObj w =>
      (((diagramHo C).map apexArrow ≫ γ.hom) ≫ t, a ≫ t)) hβ) hb
  have hE := ((eqToIso (congrArg hoObj
    (sliceEnd_identityArrow z))).symm.homFromEquiv.prodCongr (Equiv.refl _)).bijective.comp hb
  refine (iff_of_eq (congrArg Function.Bijective ?_)).1 hE
  funext t
  refine Eq.symm (Prod.ext ?_ ?_)
  · exact (congrArg (· ≫ t) hκ).trans (Category.assoc _ _ _)
  · rfl

/-- **The apex of a diagram of copowers.** -/
theorem exists_apex (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hr : leftFibrations r) {x : L _⦋0⦌} (hx : IsStronglyInitial x) {b : L _⦋0⦌}
    (e : SSet.Edge x b) (he : r.app _ e.edge ∈ etaleCoverings k)
    (D : nerve (AsSmall.{u + 1} SimplexCategory) ⟶ L)
    (β : hoObj b ⟶ (diagramHo D).obj (AsSmall.up.obj ⦋0⦌))
    (hcop : ∀ (n : ℕ) z, Function.Bijective
      fun t : (diagramHo D).obj (AsSmall.up.obj ⦋n + 1⦌) ⟶ z =>
        ((diagramHo D).map (AsSmall.up.map (SimplexCategory.δ (0 : Fin (n + 2)))) ≫ t,
          β ≫ (diagramHo D).map (AsSmall.up.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0)) ≫ t)) :
    ∃ (z : L _⦋0⦌) (D' : nerve (AsSmall.{u + 1} SimplexCategory) ⟶ slice z)
      (hD' : D' ≫ sliceEnd z = D)
      (κ : hoObj (identityArrow z) ⟶
        hoObj (D'.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj ⦋0⦌)))),
      ∀ w, Function.Bijective fun t : (diagramHo D).obj (AsSmall.up.obj ⦋0⦌) ⟶ w =>
        ((imageClass (sliceEnd z) κ ≫
            eqToHom (congrArg (fun φ : nerve (AsSmall.{u + 1} SimplexCategory) ⟶ L =>
              hoObj (φ.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj ⦋0⦌)))) hD')) ≫ t,
          β ≫ t) := by
  have := animatedAlgebras.quasicategory k
  have := hr.innerFibration
  have : Quasicategory L := quasicategory_of_innerFibration r
  obtain ⟨c₀, D₁, hD₁, hDD⟩ := exists_strict_lift hT hr D
  obtain ⟨K, k₀, k₁, hK⟩ := hDD
  have : ∀ i, IsIso (edgeClass (MapEdge.component K k₀ k₁ i)) := fun i =>
    (isInvertibleEdge_iff_isIso_class _).1 (isInvertibleEdge_of_edge_eq (f := SSet.Edge.mk'
      (SSet.yonedaEquiv (lift (SSet.const i) (𝟙 Δ[1]) ≫ K))) rfl (hK i))
  let γ : diagramHo D₁ ≅ diagramHo D :=
    NatIso.ofComponents (fun i =>
      @asIso _ _ _ _ (edgeClass (MapEdge.component K k₀ k₁ (nerveEquiv.symm i))) (this _))
      fun θ => diagramHo_map_comp_component K k₀ k₁ θ
  obtain ⟨C, β₁, hC, hβ₁, huniv⟩ := exists_universal_cone hT hr hx e he hD₁
    (β ≫ γ.inv.app _) fun n z => bijective_transport γ β n (hoObj z) (hcop n (hoObj z))
  subst hC
  obtain rfl := eq_of_heq hβ₁
  exact exists_lift_of_cone C K k₀ k₁ (γ.app _) rfl β huniv

end DerivedGeometry.AffineDescent

end
