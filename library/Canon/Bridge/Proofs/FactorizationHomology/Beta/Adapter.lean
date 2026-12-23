/-
Universal cocones from readings of families of planes in coordinates.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Beta.Pasting
import Canon.Bridge.Proofs.FactorizationHomology.Beta.SmoothDiscs
import Canon.Bridge.Proofs.FactorizationHomology.Reading.Comparison
import Canon.Bridge.Proofs.FactorizationHomology.Reading.Unary

/-!
# Readings of families of planes along covers

A functor on families of surfaces reads the morphisms of families of planes in coordinates as
tensor products over the fibres, coherently, and restricts along one-member families to a linear
functor on disjoint unions of planes.  Pasted along the covers of these unions, its readings give
the input of the representations of powers: a functor of several variables for every cover and,
for every morphism, the tensor product over the fibres of its map of planes.

## Main results

* `FactorizationHomology.Bridge.coverFunctor`: the functor of several variables of a cover.
* `FactorizationHomology.Bridge.coverIso`: its reading at a morphism;
  `coverIso_id`, `coverIso_comp`.
* `FactorizationHomology.Bridge.exists_universal_of_readings`: the universal cocone at a surface
  from a bicolimit of the representations of powers; `exists_universal_of_readings_single` for
  the restriction along one-member families carried along isomorphisms of the values.
-/

universe w

open CategoryTheory Limits InfinityCat InfinityCat.OperadicNerve PrTensor
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FactorizationHomology.Bridge

/-- The families of oriented surfaces. -/
abbrev SurfaceFam : Type (w + 2) :=
  OperadicNerve.Fam (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false)

/-- The functor to one-member families of oriented surfaces. -/
abbrev surfaceSingle : Surface.{w + 1} false ⥤ SurfaceFam.{w} :=
  singleFunctor fun j => Surface.Hom.injective j

/-- The morphism of families of planes over a morphism lies over its one-member morphism. -/
theorem DiskCover.familyHom_comp_surfaceSingle {D D' : Surface.{w + 1} false} (b : DiskCover D)
    (b' : DiskCover D') (f : D ⟶ D') :
    b.familyHom b' f ≫ b'.unionHom = b.unionHom ≫ surfaceSingle.map f :=
  Subtype.ext (funext fun a => congrArg (fun g : Surface.plane.{w + 1} false ⟶ D' =>
    Sum.inr (⟨(0 : Fin 1), g⟩ : Σ _ : Fin 1, Surface.plane.{w + 1} false ⟶ D'))
      (b.component_comp b' f a))

variable {k : Type w} [Field k] {H : Type w} [CommRing H] [HopfAlgebra k H] (T : SubsetTensor k H)
  {hC : ContinuousComp SurfaceFam.{w}} {Q : SurfaceFam.{w} → Prop}
  (G : DiskFunctor.{w, w + 1} hC Q) (hplanes : ∀ n, Q (Disk2Op.planes.{w + 1} n))
  (hsingle : ∀ D : {D : Surface.{w + 1} false // D.IsDiskUnion false}, Q (surfaceSingle.obj D.1))
  {F : DiskFunctor.{w, w + 1} (C := Surface.{w + 1} false) (Surface.continuous_comp false)
    (Surface.IsDiskUnion false)} (L : F.LinearStructure k)
  (e : ∀ D, G.obj ⟨_, hsingle D⟩ ⥤ F.obj D)
  (ε : ∀ {D D' : {D : Surface.{w + 1} false // D.IsDiskUnion false}} (f : D.1 ⟶ D'.1),
    (G.map ⟨_, hsingle D⟩ ⟨_, hsingle D'⟩).obj ⟨surfaceSingle.map f⟩ ⋙ e D' ≅
      e D ⋙ (F.map D D').obj ⟨f⟩)
  (c : ∀ n, Variables k H n ⥤ G.obj ⟨_, hplanes n⟩)

/-- The functor of several variables of a cover: the coordinates of the planes, followed by the
morphism from their family to the covered surface. -/
abbrev coverFunctor (D : {D : Surface.{w + 1} false // D.IsDiskUnion false}) (b : DiskCover D.1) :
    Variables k H b.card ⥤ (valuePr L D).carrier :=
  (c b.card ⋙ (G.map ⟨_, hplanes b.card⟩ ⟨_, hsingle D⟩).obj ⟨b.unionHom⟩) ⋙ e D

variable (κ : ∀ {l n} (φ : Disk2Op.planes.{w + 1} l ⟶ Disk2Op.planes n) (σ : Fin l → Fin n),
  (∀ a, Fam.Hom.index φ a = some (σ a)) →
    (c l ⋙ (G.map ⟨_, hplanes l⟩ ⟨_, hplanes n⟩).obj ⟨φ⟩ ≅ T.fibreValue σ ⋙ c n))

/-- The reading of the functors of covers at a morphism. -/
def coverIso {D D' : {D : Surface.{w + 1} false // D.IsDiskUnion false}} (b : DiskCover D.1)
    (b' : DiskCover D'.1) (f : D.1 ⟶ D'.1) :
    coverFunctor G hplanes hsingle L e c D b ⋙ (F.map D D').obj ⟨f⟩ ≅
      T.fibreValue (b.index b' f) ⋙ coverFunctor G hplanes hsingle L e c D' b' :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (ε f).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (G.pasteIso (p := ⟨_, hplanes b.card⟩) (p' := ⟨_, hplanes b'.card⟩)
      (x := ⟨_, hsingle D⟩) (x' := ⟨_, hsingle D'⟩) (b.familyHom_comp_surfaceSingle b' f)
      (κ (b.familyHom b' f) (b.index b' f) fun _ => rfl)) (e D') ≪≫
    Functor.associator _ _ _

theorem coverIso_hom_app {D D' : {D : Surface.{w + 1} false // D.IsDiskUnion false}}
    (b : DiskCover D.1) (b' : DiskCover D'.1) (f : D.1 ⟶ D'.1) (y : Variables k H b.card) :
    (coverIso T G hplanes hsingle L e ε c κ b b' f).hom.app y =
      (ε f).inv.app (((G.map ⟨_, hplanes b.card⟩ ⟨_, hsingle D⟩).obj ⟨b.unionHom⟩).obj
          ((c b.card).obj y)) ≫
        (e D').map ((G.pasteIso (p := ⟨_, hplanes b.card⟩) (p' := ⟨_, hplanes b'.card⟩)
          (x := ⟨_, hsingle D⟩) (x' := ⟨_, hsingle D'⟩) (b.familyHom_comp_surfaceSingle b' f)
          (κ (b.familyHom b' f) (b.index b' f) fun _ => rfl)).hom.app y) := by
  simp [coverIso]

variable
  (ε_id : ∀ D x, (ε (𝟙 D.1)).hom.app x ≫ (F.mapId D).hom.app ((e D).obj x) =
    (e D).map ((eqToIso (congrArg (fun m => (G.map ⟨_, hsingle D⟩ ⟨_, hsingle D⟩).obj ⟨m⟩)
      (surfaceSingle.map_id D.1)) ≪≫ G.mapId ⟨_, hsingle D⟩).hom.app x))
  (κ_id : ∀ {n} (σ : Fin n → Fin n)
    (hσ : ∀ a, Fam.Hom.index (𝟙 (Disk2Op.planes.{w + 1} n)) a = some (σ a))
    (υ : T.fibreValue σ ≅ 𝟭 _),
    (∀ x v j, Comod.Hom.toLinearMap (υ.hom.app x j) (T.fibrePure σ x v j) = v j) →
    ∀ y, (κ (𝟙 (Disk2Op.planes.{w + 1} n)) σ hσ).hom.app y ≫ (c n).map (υ.hom.app y) =
      (G.mapId ⟨_, hplanes n⟩).hom.app ((c n).obj y))

include ε_id κ_id in
/-- The reading at an identity. -/
theorem coverIso_id (D : {D : Surface.{w + 1} false // D.IsDiskUnion false}) (b : DiskCover D.1)
    (υ : T.fibreValue (b.index b (𝟙 D.1)) ≅ 𝟭 _)
    (hυ : ∀ x v j, Comod.Hom.toLinearMap (υ.hom.app x j)
      (T.fibrePure (b.index b (𝟙 D.1)) x v j) = v j) (y : Variables k H b.card) :
    (coverIso T G hplanes hsingle L e ε c κ b b (𝟙 D.1)).hom.app y ≫
        (coverFunctor G hplanes hsingle L e c D b).map (υ.hom.app y) =
      (F.mapId D).hom.app ((coverFunctor G hplanes hsingle L e c D b).obj y) := by
  have hκ : ∀ {n} (φ : Disk2Op.planes.{w + 1} n ⟶ Disk2Op.planes n) (hφ : φ = 𝟙 _)
      (σ : Fin n → Fin n) (hσ : ∀ a, Fam.Hom.index φ a = some (σ a))
      (υ : T.fibreValue σ ≅ 𝟭 _),
      (∀ x v j, Comod.Hom.toLinearMap (υ.hom.app x j) (T.fibrePure σ x v j) = v j) →
      ∀ y, (κ φ σ hσ).hom.app y ≫ (c n).map (υ.hom.app y) =
        (eqToIso (congrArg (fun m => (G.map ⟨_, hplanes n⟩ ⟨_, hplanes n⟩).obj ⟨m⟩) hφ) ≪≫
          G.mapId ⟨_, hplanes n⟩).hom.app ((c n).obj y) := by
    rintro n φ rfl σ hσ υ hυ y
    refine (κ_id σ hσ υ hυ y).trans ?_
    simp
  have key : ∀ (m : surfaceSingle.obj D.1 ⟶ surfaceSingle.obj D.1) (hm : m = 𝟙 _)
      (w : b.familyHom b (𝟙 D.1) ≫ b.unionHom = b.unionHom ≫ m),
      (e D).map ((G.pasteIso (p := ⟨_, hplanes b.card⟩) (p' := ⟨_, hplanes b.card⟩)
          (x := ⟨_, hsingle D⟩) (x' := ⟨_, hsingle D⟩) w
          (κ (b.familyHom b (𝟙 D.1)) (b.index b (𝟙 D.1)) fun _ => rfl)).hom.app y ≫
        ((G.map ⟨_, hplanes b.card⟩ ⟨_, hsingle D⟩).obj ⟨b.unionHom⟩).map
          ((c b.card).map (υ.hom.app y))) =
      (e D).map ((eqToIso (congrArg (fun m => (G.map ⟨_, hsingle D⟩ ⟨_, hsingle D⟩).obj ⟨m⟩)
        hm) ≪≫ G.mapId ⟨_, hsingle D⟩).hom.app
          (((G.map ⟨_, hplanes b.card⟩ ⟨_, hsingle D⟩).obj ⟨b.unionHom⟩).obj
            ((c b.card).obj y))) := by
    rintro m rfl w
    refine (congrArg (e D).map (G.pasteIso_id b.familyHom_id w _ (υ.hom.app y) (𝟙 _) ((hκ _
      b.familyHom_id _ (fun _ => rfl) υ hυ y).trans (Category.comp_id _).symm))).trans ?_
    simp
  rw [coverIso_hom_app, Category.assoc]
  erw [← Functor.map_comp]
  erw [key _ (surfaceSingle.map_id D.1)]
  rw [← ε_id]
  exact Iso.inv_hom_id_app_assoc _ _ _

variable
  (ε_comp : ∀ {D D' D'' : {D : Surface.{w + 1} false // D.IsDiskUnion false}} (f : D.1 ⟶ D'.1)
    (g : D'.1 ⟶ D''.1) (h : D.1 ⟶ D''.1) (w : f ≫ g = h) (x : G.obj ⟨_, hsingle D⟩),
    (e D'').map ((G.mapComp (D := ⟨_, hsingle D⟩) (D' := ⟨_, hsingle D'⟩)
        (D'' := ⟨_, hsingle D''⟩) (surfaceSingle.map f) (surfaceSingle.map g) (surfaceSingle.map h)
        ((surfaceSingle.map_comp f g).symm.trans (congrArg _ w))).hom.app x) ≫
      (ε g).hom.app (((G.map ⟨_, hsingle D⟩ ⟨_, hsingle D'⟩).obj ⟨surfaceSingle.map f⟩).obj x) ≫
        ((F.map D' D'').obj ⟨g⟩).map ((ε f).hom.app x) =
    (ε h).hom.app x ≫ (F.mapComp f g h w).hom.app ((e D).obj x))
  (κ_comp : ∀ {l m n} (φ : Disk2Op.planes.{w + 1} l ⟶ Disk2Op.planes m)
    (ψ : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes n)
    (χ : Disk2Op.planes.{w + 1} l ⟶ Disk2Op.planes n)
    (hχ : φ ≫ ψ = χ) (σ : Fin l → Fin m) (σ' : Fin m → Fin n) (σ'' : Fin l → Fin n)
    (hσ : ∀ a, Fam.Hom.index φ a = some (σ a)) (hσ' : ∀ a, Fam.Hom.index ψ a = some (σ' a))
    (hσ'' : ∀ a, Fam.Hom.index χ a = some (σ'' a))
    (υ : T.fibreValue σ'' ≅ T.fibreValue σ ⋙ T.fibreValue σ'),
    (∀ x v j, Comod.Hom.toLinearMap (υ.hom.app x j) (T.fibrePure σ'' x v j) =
      T.fibrePure σ' _ (T.fibrePure σ x v) j) →
    ∀ y, (κ χ σ'' hσ'').hom.app y ≫ (c n).map (υ.hom.app y) =
      (G.mapComp (D := ⟨_, hplanes l⟩) (D' := ⟨_, hplanes m⟩) (D'' := ⟨_, hplanes n⟩)
          φ ψ χ hχ).hom.app ((c l).obj y) ≫
        ((G.map ⟨_, hplanes m⟩ ⟨_, hplanes n⟩).obj ⟨ψ⟩).map ((κ φ σ hσ).hom.app y) ≫
          (κ ψ σ' hσ').hom.app ((T.fibreValue σ).obj y))

include ε_comp κ_comp in
/-- The readings compose. -/
theorem coverIso_comp {D D' D'' : {D : Surface.{w + 1} false // D.IsDiskUnion false}}
    (b : DiskCover D.1) (b' : DiskCover D'.1) (b'' : DiskCover D''.1) (f : D.1 ⟶ D'.1)
    (g : D'.1 ⟶ D''.1) (h : D.1 ⟶ D''.1) (w : f ≫ g = h)
    (υ : T.fibreValue (b.index b'' h) ≅
      T.fibreValue (b.index b' f) ⋙ T.fibreValue (b'.index b'' g))
    (hυ : ∀ x v j, Comod.Hom.toLinearMap (υ.hom.app x j) (T.fibrePure (b.index b'' h) x v j) =
      T.fibrePure (b'.index b'' g) _ (T.fibrePure (b.index b' f) x v) j)
    (y : Variables k H b.card) :
    (coverIso T G hplanes hsingle L e ε c κ b b'' h).hom.app y ≫
        (coverFunctor G hplanes hsingle L e c D'' b'').map (υ.hom.app y) =
      (F.mapComp f g h w).hom.app ((coverFunctor G hplanes hsingle L e c D b).obj y) ≫
        ((F.map D' D'').obj ⟨g⟩).map
            ((coverIso T G hplanes hsingle L e ε c κ b b' f).hom.app y) ≫
          (coverIso T G hplanes hsingle L e ε c κ b' b'' g).hom.app
            ((T.fibreValue (b.index b' f)).obj y) := by
  have hφ : b.familyHom b' f ≫ b'.familyHom b'' g = b.familyHom b'' h :=
    (b.familyHom_comp b' b'' f g).trans (congrArg _ w)
  have hm : surfaceSingle.map f ≫ surfaceSingle.map g = surfaceSingle.map h :=
    (surfaceSingle.map_comp f g).symm.trans (congrArg _ w)
  let u := ((G.map ⟨_, hplanes b.card⟩ ⟨_, hsingle D⟩).obj ⟨b.unionHom⟩).obj ((c b.card).obj y)
  have hp := congrArg (e D'').map (G.pasteIso_comp (p := ⟨_, hplanes b.card⟩)
    (p' := ⟨_, hplanes b'.card⟩) (p'' := ⟨_, hplanes b''.card⟩) (x := ⟨_, hsingle D⟩)
    (x' := ⟨_, hsingle D'⟩) (x'' := ⟨_, hsingle D''⟩) hφ hm (b.familyHom_comp_surfaceSingle b' f)
    (b'.familyHom_comp_surfaceSingle b'' g) (b.familyHom_comp_surfaceSingle b'' h)
    (κ _ _ fun _ => rfl) (κ _ _ fun _ => rfl) (κ _ _ fun _ => rfl)
    (κ_comp _ _ _ hφ _ _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) υ hυ y))
  simp only [Functor.map_comp] at hp
  rw [coverIso_hom_app, coverIso_hom_app, coverIso_hom_app, Category.assoc]
  erw [hp]
  have hε : (F.mapComp f g h w).hom.app ((e D).obj u) ≫
      ((F.map D' D'').obj ⟨g⟩).map ((ε f).inv.app u) ≫
        (ε g).inv.app
          (((G.map ⟨_, hsingle D⟩ ⟨_, hsingle D'⟩).obj ⟨surfaceSingle.map f⟩).obj u) =
      (ε h).inv.app u ≫ (e D'').map ((G.mapComp (D := ⟨_, hsingle D⟩) (D' := ⟨_, hsingle D'⟩)
        (D'' := ⟨_, hsingle D''⟩) (surfaceSingle.map f) (surfaceSingle.map g)
        (surfaceSingle.map h) hm).hom.app u) := by
    rw [← cancel_mono ((ε g).hom.app _ ≫ ((F.map D' D'').obj ⟨g⟩).map ((ε f).hom.app u))]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
    rw [← Functor.map_comp, Iso.inv_hom_id_app]
    erw [CategoryTheory.Functor.map_id, Category.comp_id, ε_comp f g h w u,
      Iso.inv_hom_id_app_assoc]
  simp only [Functor.map_comp, Category.assoc]
  erw [reassoc_of% ((ε g).inv.naturality)]
  erw [reassoc_of% hε]

include ε_id κ_id ε_comp κ_comp in
/-- **The universal cocone at a surface from coherent readings on families of planes.** -/
theorem exists_universal_of_readings
    (hμ : ∀ D b, IsUniversal (piTests fun _ : Fin b.card => idTests (comodPr k H))
      (idTests (valuePr L D)) (coverFunctor G hplanes hsingle L e c D b))
    {M : Surface.{w + 1} false} [BoundarylessManifold M.corners M] {M₀ : Type w}
    [TopologicalSpace M₀] (q : M ≃ₜ M₀) {D : Canon.PresentableLinearCategory.{w, w, w + 1} k}
    {hobj : ∀ U : Canon.DiscOpens 2 M₀, IsLocallyPresentable.{w} (Canon.AlgebraicRep
      (Canon.groupFunctorPi k (Canon.affineGroupPoints k H) U.components))}
    {hmap : ∀ ⦃U V : Canon.DiscOpens 2 M₀⦄ (h : U ≤ V),
      PreservesColimitsOfSize.{w, w} (Canon.discRestrict (Canon.affineGroupPoints k H) 2 M₀ h)}
    {σ : Canon.repDiscPseudofunctor (Canon.affineGroupPoints k H) 2 M₀ hobj hmap ⟶
      Canon.constPseudofunctor _ D}
    (hσ : Canon.IsBicolimit σ) :
    ∃ K : F.PathCocone M D.carrier, L.IsUniversal K :=
  exists_universal_of_repBicolimit T L (coverFunctor G hplanes hsingle L e c)
    (coverIso T G hplanes hsingle L e ε c κ) q hμ
    (coverIso_id T G hplanes hsingle L e ε c κ ε_id κ_id)
    (coverIso_comp T G hplanes hsingle L e ε c κ ε_comp κ_comp) hσ

omit ε_id ε_comp in
include κ_id κ_comp in
/-- The universal cocone at a surface for the restriction along one-member families of a functor
on families, carried along isomorphisms of the values. -/
theorem exists_universal_of_readings_single
    (hΦ : ∀ X Y : Surface.{w + 1} false, Continuous fun f : X ⟶ Y => surfaceSingle.map f)
    (hP : ∀ X : Surface.{w + 1} false, X.IsDiskUnion false → Q (surfaceSingle.obj X))
    (V : {D : Surface.{w + 1} false // D.IsDiskUnion false} → Cat.{w, w + 1})
    (i : ∀ D, V D ⥤ G.obj (DiskFunctor.comapObj surfaceSingle hP D))
    (ev : ∀ D, G.obj (DiskFunctor.comapObj surfaceSingle hP D) ⥤ V D)
    (hie : ∀ D, i D ⋙ ev D = 𝟭 (V D))
    (hei : ∀ D, ev D ⋙ i D = 𝟭 (G.obj (DiskFunctor.comapObj surfaceSingle hP D)))
    (L' : ((G.comap (hC := Surface.continuous_comp false) surfaceSingle hΦ hP).conj V i ev hie
      hei).LinearStructure k)
    (hμ : ∀ D b, IsUniversal (piTests fun _ : Fin b.card => idTests (comodPr k H))
      (idTests (valuePr L' D)) (coverFunctor G hplanes (fun D => hP D.1 D.2) L' ev c D b))
    {M : Surface.{w + 1} false} [BoundarylessManifold M.corners M] {M₀ : Type w}
    [TopologicalSpace M₀] (q : M ≃ₜ M₀) {D : Canon.PresentableLinearCategory.{w, w, w + 1} k}
    {hobj : ∀ U : Canon.DiscOpens 2 M₀, IsLocallyPresentable.{w} (Canon.AlgebraicRep
      (Canon.groupFunctorPi k (Canon.affineGroupPoints k H) U.components))}
    {hmap : ∀ ⦃U V : Canon.DiscOpens 2 M₀⦄ (h : U ≤ V),
      PreservesColimitsOfSize.{w, w} (Canon.discRestrict (Canon.affineGroupPoints k H) 2 M₀ h)}
    {σ : Canon.repDiscPseudofunctor (Canon.affineGroupPoints k H) 2 M₀ hobj hmap ⟶
      Canon.constPseudofunctor _ D}
    (hσ : Canon.IsBicolimit σ) :
    ∃ K : ((G.comap (hC := Surface.continuous_comp false) surfaceSingle hΦ hP).conj V i ev hie
      hei).PathCocone M D.carrier, L'.IsUniversal K :=
  exists_universal_of_readings T G hplanes (fun D => hP D.1 D.2) L' ev
    (fun f => G.comapConjIso surfaceSingle hΦ hP V i ev hie hei f) c κ
    (fun D x => G.comapConjIso_id surfaceSingle hΦ hP V i ev hie hei D x) κ_id
    (fun f g h w x => G.comapConjIso_comp surfaceSingle hΦ hP V i ev hie hei f g h w x) κ_comp
    hμ q hσ

end FactorizationHomology.Bridge

end
