import Canon.Lemmas.CategoryTheory.Abelian.DerivedContraction
import Canon.Lemmas.CategoryTheory.Sites.CechDescent
import Canon.Lemmas.CategoryTheory.Sites.ElementSums
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.SmallExtension

/-!
# Complexes of sheaves on a Čech nerve

Let `Y` be a presheaf of nonempty sets on a site. The inverse image of sheaves on the Čech nerve of
`Y` is fully faithful. This is also true on bounded below derived categories of sheaves of modules.
For the proof, a new first vertex contracts the simplices.

## Main results

* `CategoryTheory.CechSite.fullyFaithfulPullbackSheaf`
* `CategoryTheory.CechSite.full_and_faithful_mapDerivedPlus_pullbackSheaf`
-/

open CategoryTheory Limits Opposite CategoryOfElements Simplicial

noncomputable section

namespace CategoryTheory.CechSite

section FullyFaithful

universe w v u v' u'

variable {C : Type u} [Category.{v} C] {Y : Cᵒᵖ ⥤ Type w} {D : Type u'} [Category.{v'} D]

section

variable {K L : Cᵒᵖ ⥤ D} (φ : (proj Y).op ⋙ K ⟶ (proj Y).op ⋙ L)

/-- A map of inverse images at a simplex, as a map of values at the object over which it lies. -/
def valueMap (P : CechSite Y) : K.obj (op P.base) ⟶ L.obj (op P.base) := φ.app (op P)

/-- The maps of values are compatible with the maps of simplices. -/
theorem map_comp_valueMap {P Q : CechSite Y} (f : P ⟶ Q) :
    K.map f.base.op ≫ valueMap φ P = valueMap φ Q ≫ L.map f.base.op :=
  φ.naturality f.op

/-- A map of inverse images at a simplex depends only on the object over which it lies. -/
theorem valueMap_eq (P : CechSite Y) (t : Y.obj (op P.base)) :
    valueMap φ P = valueMap φ (point t) := by
  have h (P : CechSite Y) (i : Fin (P.dim.len + 1)) :
      valueMap φ P = valueMap φ (point (P.vertex i)) := by
    have := map_comp_valueMap φ (P.toPoint i (𝟙 P.base) (map_id_apply _))
    change K.map (𝟙 _) ≫ _ = _ ≫ L.map (𝟙 _) at this
    rw [K.map_id, L.map_id] at this
    exact (Category.id_comp _).symm.trans (this.trans (Category.comp_id _))
  exact (h P 0).trans ((h (edge (P.vertex 0) t) (0 : Fin 2)).symm.trans
    (h (edge (P.vertex 0) t) (1 : Fin 2)))

end

variable [∀ c, Nonempty (Y.obj c)]

/-- The inverse image of presheaves on a Čech nerve is fully faithful. -/
def fullyFaithfulPullback : ((Functor.whiskeringLeft _ _ D).obj (proj Y).op).FullyFaithful where
  preimage {K _} φ :=
    { app c := valueMap φ (point (Classical.arbitrary (Y.obj (op c.unop))))
      naturality c _ u :=
        let P : CechSite Y := point (Classical.arbitrary (Y.obj (op c.unop)))
        (congrArg (K.map u ≫ ·) (valueMap_eq φ (P.restrict u.unop) _).symm).trans
          (map_comp_valueMap φ (P.restrictMap u.unop)) }
  map_preimage φ := NatTrans.ext (funext fun P ↦ (valueMap_eq φ P.unop _).symm)
  preimage_map _ := rfl

variable {J : GrothendieckTopology C}

/-- The inverse image of sheaves on a Čech nerve is fully faithful. -/
def fullyFaithfulPullbackSheaf : (pullbackSheaf Y J D).FullyFaithful where
  preimage φ := ⟨fullyFaithfulPullback.preimage φ.hom⟩
  map_preimage φ := ObjectProperty.hom_ext _ (fullyFaithfulPullback.map_preimage φ.hom)
  preimage_map _ := rfl

instance : (pullbackSheaf Y J D).Full := fullyFaithfulPullbackSheaf.full

instance : (pullbackSheaf Y J D).Faithful := fullyFaithfulPullbackSheaf.faithful

end FullyFaithful

section Cone

universe w v u

variable {C : Type u} [Category.{v} C] {Y : Cᵒᵖ ⥤ Type w}

/-- The simplex with a new first vertex. -/
def cone (P : CechSite Y) (t : Y.obj (op P.base)) : CechSite Y :=
  ⟨⦋P.dim.len + 1⦌, P.base, Fin.cons (α := fun _ ↦ Y.obj (op P.base)) t P.vertex⟩

/-- The map of dimensions that keeps a new first vertex. -/
def coneFace {m n : SimplexCategory} (φ : m ⟶ n) : ⦋m.len + 1⦌ ⟶ ⦋n.len + 1⦌ :=
  SimplexCategory.mkHom ⟨Fin.cases 0 fun i ↦ (φ.toOrderHom i).succ, fun i j h ↦ by
    induction i using Fin.cases with
    | zero => exact Fin.zero_le _
    | succ i =>
      induction j using Fin.cases with
      | zero => exact absurd h (Fin.not_le.2 i.succ_pos)
      | succ j => exact Fin.succ_le_succ_iff.2 (φ.toOrderHom.monotone (Fin.succ_le_succ_iff.1 h))⟩

/-- The map of simplices with a new first vertex. -/
def coneMap {P Q : CechSite Y} (f : P ⟶ Q) {s : Y.obj (op P.base)} {t : Y.obj (op Q.base)}
    (h : Y.map f.base.op t = s) : cone P s ⟶ cone Q t :=
  ⟨coneFace f.face, f.base, fun i ↦ by
    induction i using Fin.cases with
    | zero => exact h
    | succ i => exact f.map_vertex i⟩

/-- The extension of the identity map to the cones is the identity. -/
theorem coneFace_id (n : SimplexCategory) : coneFace (𝟙 n) = 𝟙 _ :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ by
    induction i using Fin.cases <;> rfl))

/-- The extension to the cones is compatible with composition. -/
theorem coneFace_comp {l m n : SimplexCategory} (φ : l ⟶ m) (ψ : m ⟶ n) :
    coneFace (φ ≫ ψ) = coneFace φ ≫ coneFace ψ :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ by
    induction i using Fin.cases <;> rfl))

/-- The morphism from a simplex with a new first vertex to the old simplex. -/
def coneBase (P : CechSite Y) (t : Y.obj (op P.base)) : cone P t ⟶ P :=
  ⟨SimplexCategory.Hom.mk ⟨Fin.succ, Fin.strictMono_succ.monotone⟩, 𝟙 _,
    fun i ↦ map_id_apply (P.vertex i)⟩

/-- The morphism from a simplex with a new first vertex to this vertex. -/
def coneVertex (P : CechSite Y) (t : Y.obj (op P.base)) : cone P t ⟶ point t :=
  (cone P t).toPoint (0 : Fin (P.dim.len + 1 + 1)) (𝟙 _) (map_id_apply t)

/-- The morphism of points that a morphism gives. -/
def pointMap {c d : C} (u : c ⟶ d) {s : Y.obj (op c)} {t : Y.obj (op d)} (h : Y.map u.op t = s) :
    point s ⟶ point t :=
  ⟨𝟙 _, u, fun _ ↦ h⟩

variable (Y)

/-- The simplices with a new first vertex, as a functor. -/
def coneFunctor : ((proj Y).op ⋙ Y).Elements ⥤ (CechSite Y)ᵒᵖ where
  obj p := op (cone p.1.unop p.2)
  map f := (coneMap f.1.unop f.2).op
  map_id _ := Quiver.Hom.unop_inj (hom_ext (coneFace_id _) rfl)
  map_comp _ _ := Quiver.Hom.unop_inj (hom_ext (coneFace_comp _ _) rfl)

/-- The points, as a functor. -/
def pointFunctor : Y.Elements ⥤ (CechSite Y)ᵒᵖ where
  obj p := op (point (c := p.1.unop) p.2)
  map f := (pointMap f.1.unop f.2).op
  map_id _ := rfl
  map_comp _ _ := Quiver.Hom.unop_inj (hom_ext (Category.comp_id _).symm rfl)

/-- The morphisms from the simplices with a new first vertex to the old simplices. -/
def coneBaseTrans : π ((proj Y).op ⋙ Y) ⟶ coneFunctor Y where
  app p := (coneBase p.1.unop p.2).op
  naturality _ _ _ := Quiver.Hom.unop_inj (hom_ext (SimplexCategory.Hom.ext _ _ rfl)
    ((Category.id_comp _).trans (Category.comp_id _).symm))

/-- The morphisms from the simplices with a new first vertex to this vertex. -/
def coneVertexTrans :
    Functor.Elements.precomp (proj Y).op Y ⋙ pointFunctor Y ⟶ coneFunctor Y where
  app p := (coneVertex p.1.unop p.2).op
  naturality _ _ f := Quiver.Hom.unop_inj (hom_ext (SimplexCategory.Hom.ext_zero_left _ _)
    ((Category.id_comp _).trans (Category.comp_id _).symm))

end Cone

section Sheaf

variable {C : Type 1} [Category.{0} C] {Y : Cᵒᵖ ⥤ Type} {J : GrothendieckTopology C}

/-- A sieve contains a morphism, if it contains the restriction along its map of objects. -/
theorem mem_of_restrictMap_mem {P Q : CechSite Y} {T : Sieve Q} {f : P ⟶ Q}
    (h : T (Q.restrictMap f.base)) : T f := by
  let g : P ⟶ Q.restrict f.base := ⟨f.face, 𝟙 _, fun j ↦
    (map_id_apply (Y.map f.base.op (Q.vertex j))).trans (f.map_vertex j)⟩
  have hg : g ≫ Q.restrictMap f.base = f := hom_ext (Category.id_comp _) (Category.id_comp _)
  exact hg ▸ T.downward_closed h g

variable [EssentiallySmall.{0} C] (J) (R : Type) [CommRing R]

/-- The sums of copies of the sections of a sheaf on a Čech nerve. -/
abbrev copies : Sheaf (topology Y J) (ModuleCat.{0} R) ⥤ Sheaf (topology Y J) (ModuleCat.{0} R) :=
  sumSheaf _ _ R (π ((proj Y).op ⋙ Y))

/-- The sums of the sections of a sheaf on a Čech nerve on the simplices with a new vertex. -/
abbrev cones : Sheaf (topology Y J) (ModuleCat.{0} R) ⥤ Sheaf (topology Y J) (ModuleCat.{0} R) :=
  sumSheaf _ _ R (coneFunctor Y)

/-- The sums of the sections of a sheaf on a Čech nerve on the points. -/
abbrev points : Sheaf (topology Y J) (ModuleCat.{0} R) ⥤ Sheaf J (ModuleCat.{0} R) :=
  sumSheaf _ _ R (pointFunctor Y)

instance : PreservesFiniteColimits (copies (Y := Y) J R) :=
  preservesFiniteColimits_sumSheaf fun _ _ T hT ↦ ⟨T, hT, fun _ _ h ↦ h⟩

instance : PreservesFiniteColimits (cones (Y := Y) J R) :=
  preservesFiniteColimits_sumSheaf fun _ _ T hT ↦
    ⟨(baseSieve T).functorPullback (proj Y), hT, fun _ _ h ↦ mem_of_restrictMap_mem h⟩

instance : PreservesFiniteColimits (points (Y := Y) J R) :=
  preservesFiniteColimits_sumSheaf fun _ _ T hT ↦
    ⟨baseSieve T, hT, fun _ _ h ↦ mem_of_restrictMap_mem h⟩

instance (c : Cᵒᵖ) :
    HasLimitsOfShape (StructuredArrow c (proj Y).op) (ModuleCat.{0} R) :=
  hasLimitsOfShape_of_essentiallySmall.{0, 0} _ _

/-- The map from the sums of copies of the sections to the sections. -/
def copiesFold : copies (Y := Y) J R ⟶ 𝟭 _ :=
  Functor.whiskerLeft (sheafToPresheaf _ _) (Functor.whiskerRight (foldTrans _ _)
    (presheafToSheaf _ _)) ≫ (sheafificationAdjunction _ _).counit

/-- The map from the sums of copies of the sections to the sums of the sections on the simplices
with a new vertex. -/
def copiesToCones : copies (Y := Y) J R ⟶ cones J R :=
  Functor.whiskerLeft (sheafToPresheaf _ _) (Functor.whiskerRight (Functor.whiskerRight
    ((Functor.whiskeringLeft _ _ _).map (coneBaseTrans Y)) (sum _ _)) (presheafToSheaf _ _))

/-- The map from the sums of the sections on the points to those on the simplices with a new
vertex. -/
def pointsToCones : points (Y := Y) J R ⋙ pullbackSheaf Y J _ ⟶ cones J R :=
  Functor.whiskerLeft (sheafToPresheaf _ _ ⋙ (Functor.whiskeringLeft _ _ _).obj (pointFunctor Y) ⋙
    sum Y _) ((proj Y).pushforwardContinuousSheafificationCompatibility _ _ _).inv ≫
      Functor.whiskerLeft (sheafToPresheaf _ _) (Functor.whiskerRight (Functor.whiskerRight
        ((Functor.whiskeringLeft _ _ _).map (coneVertexTrans Y)) (sum ((proj Y).op ⋙ Y) _))
          (presheafToSheaf _ _))

omit [EssentiallySmall.{0} C] in
/-- Let `τ` be a map of functors to the simplices that lies over the identity. On inverse images, it
gives an isomorphism of the sums. -/
theorem isIso_sum_map {E : Type 1} [Category.{0} E] {W : E ⥤ Type}
    {F G : W.Elements ⥤ (CechSite Y)ᵒᵖ} (τ : F ⟶ G) (hτ : ∀ p, IsIso (τ.app p).unop.base)
    (K : Cᵒᵖ ⥤ ModuleCat.{0} R) :
    IsIso ((sum W _).map (Functor.whiskerRight τ ((proj Y).op ⋙ K))) :=
  have (p : W.Elements) : IsIso ((Functor.whiskerRight τ ((proj Y).op ⋙ K)).app p) :=
    show IsIso (((proj Y).op ⋙ K).map (τ.app p)) from
      IsCartesian.isIso_map (K := (proj Y).op ⋙ K) (τ.app p).unop (hτ p)
  have := NatIso.isIso_of_isIso_app (Functor.whiskerRight τ ((proj Y).op ⋙ K))
  inferInstance

instance [∀ c, Nonempty (Y.obj c)] (N : Sheaf (topology Y J) (ModuleCat.{0} R)) :
    Epi ((copiesFold J R).app N) :=
  have (P : (CechSite Y)ᵒᵖ) : Nonempty (((proj Y).op ⋙ Y).obj P) :=
    inferInstanceAs (Nonempty (Y.obj (op P.unop.base)))
  have : Epi ((foldTrans ((proj Y).op ⋙ Y) (ModuleCat.{0} R)).app N.obj) := inferInstance
  epi_comp' ((presheafToSheaf _ _).map_epi _)
    (inferInstanceAs (Epi ((sheafificationAdjunction _ _).counit.app N)))

instance (K : Sheaf J (ModuleCat.{0} R)) :
    IsIso ((copiesToCones J R).app ((pullbackSheaf Y J _).obj K)) :=
  have := isIso_sum_map R (coneBaseTrans Y) (fun _ ↦ inferInstanceAs (IsIso (𝟙 _))) K.obj
  inferInstanceAs (IsIso ((presheafToSheaf (topology Y J) _).map ((sum _ _).map
    (Functor.whiskerRight (coneBaseTrans Y) ((proj Y).op ⋙ K.obj)))))

instance (K : Sheaf J (ModuleCat.{0} R)) :
    IsIso ((pointsToCones J R).app ((pullbackSheaf Y J _).obj K)) :=
  have := isIso_sum_map R (coneVertexTrans Y) (fun _ ↦ inferInstanceAs (IsIso (𝟙 _))) K.obj
  IsIso.comp_isIso' (inferInstanceAs (IsIso
    (((proj Y).pushforwardContinuousSheafificationCompatibility _ _ J).inv.app _)))
      (inferInstanceAs (IsIso ((presheafToSheaf (topology Y J) _).map
        ((sum _ _).map (Functor.whiskerRight (coneVertexTrans Y) ((proj Y).op ⋙ K.obj))))))

/-- The inverse image on the Čech nerve of a presheaf of nonempty sets is fully faithful on bounded
below derived categories of sheaves of modules. -/
theorem full_and_faithful_mapDerivedPlus_pullbackSheaf [∀ c, Nonempty (Y.obj c)]
    [HasDerivedCategory (Sheaf J (ModuleCat.{0} R))]
    [HasDerivedCategory (Sheaf (topology Y J) (ModuleCat.{0} R))] :
    (pullbackSheaf Y J (ModuleCat.{0} R)).mapDerivedPlus.Full ∧
      (pullbackSheaf Y J (ModuleCat.{0} R)).mapDerivedPlus.Faithful :=
  ((proj Y).sheafAdjunctionCocontinuous _ _ _).full_and_faithful_mapDerivedPlus_of_contraction
    (copiesFold J R) (copiesToCones J R) (pointsToCones J R) (fun _ ↦ inferInstance)
      (fun _ ↦ inferInstance) fun _ ↦ inferInstance

end Sheaf

end CategoryTheory.CechSite
