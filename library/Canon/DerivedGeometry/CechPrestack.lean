import Canon.DerivedGeometry.IntegralTransform.PathReplacement
import Canon.Export.Higher.RelativeNerve
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.ElementsOver
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.FurtherNotions.RanFactorisation.DiagramOverBase

/-!
# The Čech nerve of a map of prestacks

The fibre powers `X ×_Y ⋯ ×_Y X` of a map `f : X ⟶ Y` of prestacks form a simplicial prestack, the
Čech nerve of `f`.  They are fibre products in the infinity-category of prestacks: a point is a
point of `Y` with points of `X` and paths from it to their images.  So they are strict fibre
products of the path replacement of `f`, which is a left fibration.

A family of points `v i` of `Y` over algebras `A i` is a family of maps `Spec (A i) ⟶ Y`, and so a
map to `Y` from the disjoint union of these affines.

## Main definitions

* `DerivedGeometry.fibrePower f n`: the fibre powers of `f`.
* `DerivedGeometry.cechNerve f`: the Čech nerve of `f`.
* `DerivedGeometry.cechNerve.augmented f`, `DerivedGeometry.cechNerve.augmentation f`: with its maps
  to `Y`, and these maps on the points of all levels.
* `DerivedGeometry.atlasPoints v`, `DerivedGeometry.atlasPoints.proj v`: the disjoint union of the
  affines of the points `v i`, and its map to `Y`.
* `DerivedGeometry.fibrePowerObj f n`, `DerivedGeometry.strictCechNerve f`,
  `DerivedGeometry.familyUnion F`: strict fibre powers, their relative nerve and disjoint unions of
  simplicial sets.

## Main results

* `DerivedGeometry.leftFibrations_fibrePowerObj_image`,
  `DerivedGeometry.familyUnion.leftFibrations_desc`: strict fibre powers and disjoint unions of left
  fibrations are left fibrations.
-/

universe u

open CategoryTheory SSet Simplicial Opposite
open InfinityCat (leftFibrations_nerveMap_π)

namespace DerivedGeometry

section Strict

variable {X Y : SSet.{u}}

/-- The `n`-th fibre power of `f : X ⟶ Y`: tuples of `n + 1` simplices of `X` with a common
image, together with that image. -/
def fibrePowerObj (f : X ⟶ Y) (n : SimplexCategory) : SSet.{u} where
  obj m := {p : Y.obj m × (Fin (n.len + 1) → X.obj m) // ∀ a, f.app m (p.2 a) = p.1}
  map {m l} φ := ↾fun p ↦ ⟨(Y.map φ p.1.1, fun a ↦ X.map φ (p.1.2 a)), fun a ↦ by
    dsimp only
    rw [NatTrans.naturality_apply f φ, p.2 a]⟩
  map_id _ := by
    refine ConcreteCategory.hom_ext _ _ fun p ↦ Subtype.ext (Prod.ext ?_ (funext fun _ ↦ ?_))
    · exact Functor.map_id_apply Y _ _
    · exact Functor.map_id_apply X _ _
  map_comp φ ψ := by
    refine ConcreteCategory.hom_ext _ _ fun p ↦ Subtype.ext (Prod.ext ?_ (funext fun _ ↦ ?_))
    · exact Functor.map_comp_apply Y _ _ _
    · exact Functor.map_comp_apply X _ _ _

/-- The common image of a tuple, as a map from the fibre power to `Y`. -/
def fibrePowerObj.image (f : X ⟶ Y) (n : SimplexCategory) : fibrePowerObj f n ⟶ Y where
  app _ := ↾fun p ↦ p.1.1
  naturality _ _ _ := rfl

/-- The simplicial object `n ↦ X ×_Y ⋯ ×_Y X` (`n + 1` factors) of the fibre powers of
`f : X ⟶ Y`, a map `θ : [m] ⟶ [n]` re-indexing a tuple by `a ↦ θ a`. -/
def strictFibrePower (f : X ⟶ Y) : AsSmall.{u} SimplexCategoryᵒᵖ ⥤ SSet.{u} where
  obj n := fibrePowerObj f (AsSmall.down.obj n).unop
  map θ :=
    { app := fun _ ↦ ↾fun p ↦
        ⟨(p.1.1, fun a ↦ p.1.2 ((AsSmall.down.map θ).unop.toOrderHom a)), fun _ ↦ p.2 _⟩
      naturality := fun _ _ _ ↦ rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The simplicial set of the simplices of all the fibre powers of `f`: their relative nerve. -/
noncomputable def strictCechNerve (f : X ⟶ Y) : SSet.{u} :=
  Export.relativeNerve (strictFibrePower f)

/-- The map to `Y` from all the fibre powers: a tuple goes to its common image. -/
noncomputable def strictCechNerve.augmentation (f : X ⟶ Y) : strictCechNerve f ⟶ Y where
  app n := ↾fun s ↦ ((show Export.RelativeNerveSimplex (strictFibrePower f) n.unop from s).family
    n.unop (𝟙 _)).1.1
  naturality {n m} φ := by
    refine ConcreteCategory.hom_ext _ _ fun s ↦ ?_
    have h := (show Export.RelativeNerveSimplex (strictFibrePower f) n.unop from s).compat
      n.unop m.unop φ.unop (𝟙 _)
    have h' := congrArg (fun p ↦ p.1.1) h
    refine Eq.trans ?_ h'
    change ((show Export.RelativeNerveSimplex (strictFibrePower f) n.unop from s).family
      m.unop (𝟙 _ ≫ φ.unop)).1.1 = _
    congr 1

/-- The disjoint union of a family of simplicial sets. -/
def familyUnion {ι : Type u} (F : ι → SSet.{u}) : SSet.{u} where
  obj m := Σ i, (F i).obj m
  map φ := ↾fun p ↦ ⟨p.1, (F p.1).map φ p.2⟩
  map_id m := by
    refine ConcreteCategory.hom_ext _ _ fun p ↦ ?_
    exact congrArg (Sigma.mk p.1) (Functor.map_id_apply _ _ _)
  map_comp φ ψ := by
    refine ConcreteCategory.hom_ext _ _ fun p ↦ ?_
    exact congrArg (Sigma.mk p.1) (Functor.map_comp_apply _ _ _ _)

/-- The map out of a disjoint union given by maps out of its members. -/
def familyUnion.desc {ι : Type u} {F : ι → SSet.{u}} (p : ∀ i, F i ⟶ Y) : familyUnion F ⟶ Y where
  app m := ↾fun x ↦ (p x.1).app m x.2
  naturality m l φ := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    exact NatTrans.naturality_apply (p x.1) φ x.2

/-- The fibre powers of a left fibration are left fibrations. -/
theorem leftFibrations_fibrePowerObj_image {X Y : SSet.{u}} {f : X ⟶ Y} (hf : leftFibrations f)
    (n : SimplexCategory) : leftFibrations (fibrePowerObj.image f n) := by
  intro K L i hi
  refine ⟨fun {top bot} sq ↦ ?_⟩
  have (a : Fin (n.len + 1)) : ∃ l : L ⟶ X, i ≫ l = top ≫
      { app := fun _ ↦ ↾fun p ↦ p.1.2 a, naturality := fun _ _ _ ↦ rfl } ∧ l ≫ f = bot := by
    have := hf i hi
    have sq' : CommSq (top ≫ { app := fun _ ↦ ↾fun p ↦ p.1.2 a, naturality := fun _ _ _ ↦ rfl })
        i f bot := ⟨by
      rw [← sq.w]
      ext m t
      exact (top.app m t).2 a⟩
    exact ⟨sq'.lift, sq'.fac_left, sq'.fac_right⟩
  choose l hl hlf using this
  refine ⟨⟨⟨{ app := fun m ↦ ↾fun t ↦ ⟨(bot.app m t, fun a ↦ (l a).app m t), fun a ↦
                ConcreteCategory.congr_hom (NatTrans.congr_app (hlf a) m) t⟩
              naturality := fun m m' φ ↦ ?_ }, ?_, ?_⟩⟩⟩
  · refine ConcreteCategory.hom_ext _ _ fun t ↦ Subtype.ext (Prod.ext ?_ (funext fun a ↦ ?_))
    · exact NatTrans.naturality_apply bot φ t
    · exact NatTrans.naturality_apply (l a) φ t
  · ext m t
    refine Subtype.ext (Prod.ext ?_ (funext fun a ↦ ?_))
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w m) t).symm
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (hl a) m) t
  · rfl

end Strict

section Union

variable {Y : SSet.{u + 1}} {ι : Type (u + 1)} {F : ι → SSet.{u + 1}}

/-- A category with one object and one morphism, in the universe of the index types. -/
abbrev AtlasPoint : Type (u + 1) :=
  InducedCategory (Discrete PUnit.{u + 1}) fun _ : PUnit.{u + 2} ↦ ⟨PUnit.unit⟩

variable (F) in
/-- The index of a simplex of a disjoint union, as a map to a discrete category. -/
def familyUnion.index : familyUnion F ⟶
    nerve (((Functor.const AtlasPoint.{u}).obj ι).Elements) where
  app _ := ↾fun x ↦ (Functor.const _).obj ⟨PUnit.unit, x.1⟩
  naturality _ _ _ := rfl

/-- All simplices of a horn in a disjoint union lie in one summand. -/
theorem exists_index_horn {n : ℕ} {k : Fin (n + 2)} (hk : k < Fin.last (n + 1))
    (σ : (Λ[n + 1, k] : SSet.{u + 1}) ⟶ familyUnion F) :
    ∃ i : ι, ∀ (d : SimplexCategoryᵒᵖ) (x : (Λ[n + 1, k] : SSet.{u + 1}).obj d),
      (σ.app d x).1 = i := by
  let G : AtlasPoint.{u} ⥤ Type (u + 1) := (Functor.const _).obj ι
  have sq : CommSq (σ ≫ familyUnion.index F) (Λ[n + 1, k]).ι (nerveMap (CategoryOfElements.π G))
      (SSet.const (nerveEquiv.symm (show AtlasPoint.{u} from PUnit.unit))) :=
    ⟨by
      ext d x
      refine ComposableArrows.ext (fun _ ↦ rfl) fun _ _ ↦ ?_
      exact InducedCategory.hom_ext (Subsingleton.elim _ _)⟩
  have := (leftFibrations_nerveMap_π G) _ (.intro k hk)
  let L := sq.lift
  let top : ComposableArrows G.Elements (n + 1) := SSet.yonedaEquiv L
  refine ⟨(top.obj 0).2, fun d x ↦ ?_⟩
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left d) x
  refine (congrArg (fun c : ComposableArrows G.Elements d.unop.len ↦ (c.obj 0).2) h).symm.trans ?_
  change ((L.app d x.1).obj 0).2 = _
  rw [← Equiv.symm_apply_apply stdSimplex.objEquiv x.1, ← Equiv.symm_apply_apply SSet.yonedaEquiv L,
    SSet.yonedaEquiv_symm_app_objEquiv_symm]
  exact (top.map (homOfLE (Fin.zero_le _))).2.symm

/-- **A disjoint union of left fibrations is a left fibration.** -/
theorem familyUnion.leftFibrations_desc {p : ∀ i, F i ⟶ Y} (hp : ∀ i, leftFibrations (p i)) :
    leftFibrations (familyUnion.desc p) := by
  intro _ _ _ ⟨k, hk⟩
  rename_i n
  refine ⟨fun {σ τ} sq ↦ ?_⟩
  obtain ⟨i, hi⟩ := exists_index_horn hk σ
  let inj : F i ⟶ familyUnion F :=
    { app := fun d ↦ ↾fun x ↦ ⟨i, x⟩
      naturality := fun _ _ _ ↦ rfl }
  have hlift : ∀ (d : SimplexCategoryᵒᵖ) (x : (Λ[n + 1, k] : SSet.{u + 1}).obj d),
      ∃ y, inj.app d y = σ.app d x := fun d x ↦ by
    have h := hi d x
    generalize σ.app d x = p at h ⊢
    obtain ⟨j, y⟩ := p
    subst h
    exact ⟨y, rfl⟩
  choose σ' hσ' using hlift
  let σ₁ : (Λ[n + 1, k] : SSet.{u + 1}) ⟶ F i :=
    { app := fun d ↦ ↾σ' d
      naturality := fun d d' φ ↦ by
        refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
        refine eq_of_heq (Sigma.mk.inj_iff.1 (?_ : inj.app d' _ = inj.app d' _)).2
        refine (hσ' d' _).trans ((NatTrans.naturality_apply σ φ x).trans ?_)
        exact (congrArg ((familyUnion F).map φ) (hσ' d x).symm).trans rfl }
  have hσ₁ : σ₁ ≫ inj = σ := by ext d x; exact hσ' d x
  have sq' : CommSq σ₁ (Λ[n + 1, k]).ι (p i) τ := ⟨by rw [← sq.w, ← hσ₁]; rfl⟩
  have := hp i _ (.intro k hk)
  exact ⟨⟨{
    l := sq'.lift ≫ inj
    fac_left := by rw [← Category.assoc, sq'.fac_left, hσ₁]
    fac_right := by rw [Category.assoc]; exact sq'.fac_right }⟩⟩

end Union

variable {k : Type u} [CommRing k] {X Y : Prestack k}

/-- The start of the paths of a path replacement is a left fibration. -/
theorem Prestack.leftFibrations_pathReplacement_proj (f : X ⟶ Y) :
    leftFibrations (Hom.points (pathReplacement.proj f)) :=
  leftHornInclusions.rlp.comp_mem _ _
    (MorphismProperty.pullback_fst (P := leftHornInclusions.rlp) _ _
      Y.property.leftFibrations_ends)
    (MorphismProperty.pullback_fst (P := leftHornInclusions.rlp) _ _ X.property)

/-- The *fibre power* `X ×_Y ⋯ ×_Y X` with `n + 1` factors of a map `f : X ⟶ Y` of prestacks, the
`n`-th term of the Čech nerve of `f`: its points are the tuples of a point `y` of `Y`, points
`x₀, …, xₙ` of `X` and paths from `y` to the images of the `xᵢ`.

See more: gaitsgory-rozenblyum-vol1 p.150
Convention: fibre products are those of functors to spaces, so that a point carries paths; they are formed as strict fibre products of the path replacement of `f`. -/
noncomputable def fibrePower (f : X ⟶ Y) (n : SimplexCategory) : Prestack k :=
  ⟨Over.mk (fibrePowerObj.image (Prestack.Hom.points (Prestack.pathReplacement.proj f)) n ≫ Y.proj),
    leftHornInclusions.rlp.comp_mem _ _
      (leftFibrations_fibrePowerObj_image (Prestack.leftFibrations_pathReplacement_proj f) n)
      Y.property⟩

/-- The *Čech nerve* of a map `f : X ⟶ Y` of prestacks: the simplicial prestack
`[n] ↦ X ×_Y ⋯ ×_Y X` with `n + 1` factors, where `θ : [m] ⟶ [n]` re-indexes a tuple by `a ↦ θ a`
(Gaitsgory–Rozenblyum, volume 1, p.149 and p.150).

See more: standard textbooks
Convention: this is the Čech nerve in the infinity-category of prestacks; the functor from `Δᵒᵖ` is given strictly, by maps of left fibrations over animated algebras. -/
noncomputable def cechNerve (f : X ⟶ Y) : SimplicialObject (Prestack k) where
  obj n := fibrePower f n.unop
  map θ := ObjectProperty.homMk (Over.homMk
    { app := fun _ ↦ ↾fun p ↦ ⟨(p.1.1, fun a ↦ p.1.2 (θ.unop.toOrderHom a)), fun _ ↦ p.2 _⟩
      naturality := fun _ _ _ ↦ rfl } rfl)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The Čech nerve of `f` with the maps of prestacks from its levels to `Y`, which take a tuple to
its point of `Y`: an augmented simplicial prestack. -/
noncomputable def cechNerve.augmented (f : X ⟶ Y) : SimplicialObject.Augmented (Prestack k) where
  left := cechNerve f
  right := Y
  hom :=
    { app := fun _ ↦ ObjectProperty.homMk (Over.homMk (fibrePowerObj.image _ _) rfl)
      naturality := fun _ _ _ ↦ (Category.comp_id _).symm }

/-- The points of all levels of a simplicial prestack, as a simplicial set over animated algebras:
the relative nerve, whose vertices are a level with a point of the prestack at that level. -/
noncomputable def Prestack.totalPoints (U : SimplicialObject (Prestack k)) :
    Over (animatedAlgebras k) :=
  Over.mk (FurtherNotions.relativeNerveDesc (Functor.whiskerLeft
    (AsSmall.down.{_, _, u + 1} ⋙ U ⋙ ObjectProperty.ι _) (Over.forgetCocone _).ι))

/-- The map over animated algebras given by an augmented simplicial prestack on the points of all
levels: a point of a level goes to its image under the map of prestacks from this level. -/
noncomputable def Prestack.totalPoints.map (U : SimplicialObject.Augmented (Prestack k)) :
    totalPoints U.left ⟶ U.right.obj :=
  Over.homMk (FurtherNotions.relativeNerveDesc (Functor.whiskerLeft AsSmall.down.{_, _, u + 1}
    (Functor.whiskerRight U.hom (ObjectProperty.ι _ ⋙ Over.forget _)))) (by
      ext n s
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.points_proj (U.hom.app _)) n) _)

/-- The *augmentation* of the Čech nerve of a map `f : X ⟶ Y` of prestacks: the maps of prestacks
from its levels `X ×_Y ⋯ ×_Y X` to `Y`, as one map from the points of all levels.

See more: gaitsgory-rozenblyum-vol1 p.150
Convention: the map from the Čech nerve to `Y` is given on all levels at once, on the simplicial set of the points of all levels, which has the same maps to prestacks as the geometric realisation; it is a map over animated algebras, made of the maps of prestacks from the levels to `Y`, and determines them. -/
noncomputable def cechNerve.augmentation (f : X ⟶ Y) :
    Export.relativeNerve (AsSmall.down.{_, _, u + 1} ⋙ cechNerve f ⋙ ObjectProperty.ι _ ⋙
      Over.forget _) ⟶ Y.points :=
  (Prestack.totalPoints.map (cechNerve.augmented f)).left

variable {ι : Type (u + 1)}

/-- The disjoint union of a family of prestacks, formed over each algebra. -/
noncomputable def Prestack.disjointUnion (U : ι → Prestack k) : Prestack k :=
  ⟨Over.mk (familyUnion.desc fun i ↦ (U i).proj),
    familyUnion.leftFibrations_desc fun i ↦ (U i).property⟩

/-- The map out of a disjoint union given by maps out of its members. -/
noncomputable def Prestack.disjointUnion.desc {U : ι → Prestack k} (f : ∀ i, U i ⟶ Y) :
    disjointUnion U ⟶ Y :=
  ObjectProperty.homMk (Over.homMk (familyUnion.desc fun i ↦ Hom.points (f i)) (by
    ext m x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.points_proj (f x.1)) m) x.2))

/-- Yoneda: a point of `Y` over `A` is the value at the identity of a map `Spec A ⟶ Y`. -/
theorem Prestack.exists_map_spec (y : Y.points _⦋0⦌) :
    ∃ f : Spec (Y.proj.app _ y) ⟶ Y, (Hom.points f).app _ (Spec.identityPoint _) = y := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨f, hf, hfy⟩ := Y.property.exists_map_of_isStronglyInitial (Spec (Y.proj.app _ y)).proj
    (InfinityCat.HomInitial.isStronglyInitial_identity _) y (Spec.proj_identityPoint _).symm
  exact ⟨ObjectProperty.homMk (Over.homMk f hf), hfy⟩

/-- The map `Spec A ⟶ Y` of a point `y` of `Y` over an algebra `A`: a map that takes the identity of
`A` to `y`, which is unique up to equivalence by the Yoneda lemma. -/
noncomputable def Prestack.mapOfPoint (y : Y.points _⦋0⦌) : Spec (Y.proj.app _ y) ⟶ Y :=
  (exists_map_spec y).choose

/-- The disjoint union `⊔ Spec (A i)` of the affines of a family of points `v i` of `Y`, that is, of
maps `Spec (A i) ⟶ Y`, where `A i` is the algebra over which `v i` lies (as in
Gaitsgory–Rozenblyum, volume 1, p.187).

See more: standard textbooks
Convention: the coproduct is taken of prestacks, point by point and not sheafified; it is formed for any family of maps, and that the family is an atlas is a condition of its own. -/
noncomputable def atlasPoints (v : ι → Y.points _⦋0⦌) : Prestack k :=
  Prestack.disjointUnion fun i ↦ Prestack.Spec (Y.proj.app _ (v i))

/-- The map to `Y` from the disjoint union of the affines of the points `v i`, which on the affine
of `v i` is the map `Spec (A i) ⟶ Y` of this point.

See more: standard textbooks -/
noncomputable def atlasPoints.proj (v : ι → Y.points _⦋0⦌) : atlasPoints v ⟶ Y :=
  Prestack.disjointUnion.desc fun i ↦ Prestack.mapOfPoint (v i)

end DerivedGeometry
