/-
Preimages of intervals under a real function on a surface.
-/
import Canon.FactorizationHomology.IntervalLocallyConstant
import Canon.FactorizationHomology.IntervalOperad
import Canon.FactorizationHomology.SurfaceOperad
import Canon.InfinityCat.NerveHomotopy
import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.FactorizationHomology.Interval
import Canon.Lemmas.FactorizationHomology.MfldOperad
import Canon.Lemmas.FactorizationHomology.SurfaceExcision.DisjointUnionOpens
import Canon.Lemmas.FactorizationHomology.SurfaceExcision.PreimageLocallyConstant

/-!
# Preimages of intervals in a surface

A continuous real function `p` on a surface `M` with values in an interval `J` cuts `M` into
the open subsets `p ⁻¹' U`, for `U` a disc-like open subset of `J`.  Disjoint subsets of `J`
have disjoint preimages, unions have unions as preimages and inclusions are kept, so the
preimages give a monoidal map of coloured operads from the disks in `J` to the surfaces over
`M`.  A functor on surfaces composed with it is evaluated on the open subsets `p ⁻¹' U` of
`M`: for `M = Y × ℝ` and `p` the projection, this is how the inclusions of intervals in the
line act on the values on the subsets `Y × U`.

A map of coloured operads to the surfaces over `M` is presented by two maps: a map to the
surfaces, and a cocone with vertex `M` under its restriction to the one-member families, whose
edges are the structure embeddings in `M`.

## Main definitions

* `FactorizationHomology.Mfld2Op.preimage M J p hp`: the preimage functor of `p`, from the
  `1`-disks in `J` to the surfaces over `M`: the symmetric monoidal map from the families of
  disc-like open subsets of `J` to the ∞-category of surfaces that sends `U` to the open subset
  `p ⁻¹' U` of `M`, together with the cocone of the inclusions of these subsets in `M`, which
  extends that map from the one-member families and ends constantly at `M`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory
open scoped Manifold ContDiff

noncomputable section

namespace FactorizationHomology

namespace Surface

variable {s : Bool} (M : Surface.{u} s) {J : Set ℝ} (p : C(M, ℝ))
  (hp : ∀ x, p x ∈ J)

omit M in
theorem isOpen_preimage_of_isDiscLike {X : Type*} [TopologicalSpace X] (p : C(X, ℝ))
    (hp : ∀ x, p x ∈ J) {U : Set ℝ} (hU : IntervalOp.IsDiscLike J U) : IsOpen (p ⁻¹' U) := by
  obtain ⟨O, hO, h⟩ := hU.exists_isOpen
  have h' : p ⁻¹' U = p ⁻¹' O := by
    ext x
    rw [Set.mem_preimage, Set.mem_preimage, h]
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, hp x⟩⟩
  rw [h']
  exact hO.preimage p.continuous

/-- The preimage under `p` of a disc-like open subset `U` of `J`, an open subset of the surface
`M`; it is open because `p` takes its values in `J`, in which `U` is open. -/
def preimageOpens (U : {U : Set ℝ // IntervalOp.IsDiscLike J U}) : TopologicalSpace.Opens M :=
  ⟨p ⁻¹' U.1, isOpen_preimage_of_isDiscLike p hp U.2⟩

/-- The family of surfaces made of the preimages under `p` of the members of a family of
disc-like open subsets of `J`, each an open subset of `M` with the restricted framing or
orientation. -/
abbrev preimageFam (X : IntervalOp.Fam.{u} J) :
    InfinityCat.OperadicNerve.Fam (Surface.forget.{u} s) (Surface.continuous_comp.{u} s) :=
  ⟨X.card, fun i => M.restrict (M.preimageOpens p hp (X.down.2 i))⟩

variable {M p hp} in
theorem preimageOpens_mono {X Y : IntervalOp.Fam.{u} J} {i : Fin X.card} {j : Fin Y.card}
    (h : X.mem i ⊆ Y.mem j) :
    M.preimageOpens p hp (X.down.2 i) ≤ M.preimageOpens p hp (Y.down.2 j) :=
  fun _ hx => h hx

/-- What the preimage of a morphism of families does with the member of index `i`: it is
discarded if the morphism discards it, and otherwise it is included in the preimage of the
member that contains it. -/
def preimageComponent {X Y : IntervalOp.Fam.{u} J} (f : X ⟶ Y) (i : Fin X.card) :
    InfinityCat.OperadicNerve.Fam.Component (M.preimageFam p hp X) (M.preimageFam p hp Y) i :=
  (f.down.1 i).pelim (Sum.inl PUnit.unit) fun j hj =>
    Sum.inr ⟨j, M.homOfLE (preimageOpens_mono (f.down.2.2 i j hj))⟩

theorem preimageComponent_of_eq_some {X Y : IntervalOp.Fam.{u} J} (f : X ⟶ Y) {i : Fin X.card}
    {j : Fin Y.card} (h : f.down.1 i = some j) :
    M.preimageComponent p hp f i =
      Sum.inr ⟨j, M.homOfLE (preimageOpens_mono (f.down.2.2 i j h))⟩ := by
  have key : ∀ (o : Option (Fin Y.card)) (F : ∀ j, o = some j →
      InfinityCat.OperadicNerve.Fam.Component (M.preimageFam p hp X) (M.preimageFam p hp Y) i)
      (h : o = some j), o.pelim (Sum.inl PUnit.unit) F = F j h := by
    intro o F h
    subst h
    rfl
  exact key _ _ h

theorem preimageComponent_of_eq_none {X Y : IntervalOp.Fam.{u} J} (f : X ⟶ Y) {i : Fin X.card}
    (h : f.down.1 i = none) : M.preimageComponent p hp f i = Sum.inl PUnit.unit := by
  have key : ∀ (o : Option (Fin Y.card)) (F : ∀ j, o = some j →
      InfinityCat.OperadicNerve.Fam.Component (M.preimageFam p hp X) (M.preimageFam p hp Y) i),
      o = none → o.pelim (Sum.inl PUnit.unit) F = Sum.inl PUnit.unit := by
    intro o F h
    subst h
    rfl
  exact key _ _ h

theorem preimageComponent_eq_inr_iff {X Y : IntervalOp.Fam.{u} J} (f : X ⟶ Y) {i : Fin X.card}
    {j : Fin Y.card} (g : (M.preimageFam p hp X).2 i ⟶ (M.preimageFam p hp Y).2 j) :
    M.preimageComponent p hp f i = Sum.inr ⟨j, g⟩ ↔
      ∃ h : f.down.1 i = some j, g = M.homOfLE (preimageOpens_mono (f.down.2.2 i j h)) := by
  constructor
  · intro hc
    by_cases hnone : f.down.1 i = none
    · rw [M.preimageComponent_of_eq_none p hp f hnone] at hc
      exact absurd hc (by simp)
    · obtain ⟨j', hfi⟩ := Option.ne_none_iff_exists'.1 hnone
      rw [M.preimageComponent_of_eq_some p hp f hfi] at hc
      obtain ⟨rfl, hg⟩ := Sigma.mk.inj (Sum.inr.inj hc)
      exact ⟨hfi, (eq_of_heq hg).symm⟩
  · rintro ⟨h, rfl⟩
    exact M.preimageComponent_of_eq_some p hp f h

theorem forget_map_homOfLE {U V : TopologicalSpace.Opens M} (h : U ≤ V) (x : U) :
    (Surface.forget.{u} s).map (M.homOfLE h) x = TopologicalSpace.Opens.inclusion h x :=
  M.toContinuousMap_homOfLE h x

theorem forget_map_ofRestrict (U : TopologicalSpace.Opens M) (x : U) :
    (Surface.forget.{u} s).map (M.ofRestrict U) x = (x : M) :=
  M.toContinuousMap_ofRestrict U x

theorem coe_forget_map_homOfLE {U V : TopologicalSpace.Opens M} (h : U ≤ V) (x : U) :
    ((show V from (Surface.forget.{u} s).map (M.homOfLE h) x) : M) = (x : M) :=
  congrArg Subtype.val (M.forget_map_homOfLE h x)

theorem injective_forget_map_homOfLE {U V : TopologicalSpace.Opens M} (h : U ≤ V) :
    Function.Injective ((Surface.forget.{u} s).map (M.homOfLE h)) := fun x y hxy =>
  Set.inclusion_injective h
    ((M.forget_map_homOfLE h x).symm.trans (hxy.trans (M.forget_map_homOfLE h y)))

theorem injective_forget_map_ofRestrict (U : TopologicalSpace.Opens M) :
    Function.Injective ((Surface.forget.{u} s).map (M.ofRestrict U)) := fun x y hxy =>
  Subtype.ext ((M.forget_map_ofRestrict U x).symm.trans
    (hxy.trans (M.forget_map_ofRestrict U y)))

theorem disjoint_range_forget_map_homOfLE {U U' V : TopologicalSpace.Opens M} (h : U ≤ V)
    (h' : U' ≤ V) (hd : Disjoint (U : Set M) (U' : Set M)) :
    Disjoint (Set.range ((Surface.forget.{u} s).map (M.homOfLE h)))
      (Set.range ((Surface.forget.{u} s).map (M.homOfLE h'))) := by
  rw [Set.disjoint_left]
  rintro z ⟨x, rfl⟩ ⟨y, hxy⟩
  have hxy' : ((show U' from y) : M) = ((show U from x) : M) :=
    (M.coe_forget_map_homOfLE h' y).symm.trans
      ((congrArg (fun z : V => (z : M)) hxy).trans (M.coe_forget_map_homOfLE h x))
  exact Set.disjoint_left.1 hd (show U from x).2 (hxy' ▸ (show U' from y).2)

theorem injective_of_preimageComponent_eq {X Y : IntervalOp.Fam.{u} J} (f : X ⟶ Y)
    (i : Fin X.card) (j : Fin Y.card)
    (g : (M.preimageFam p hp X).2 i ⟶ (M.preimageFam p hp Y).2 j)
    (hg : M.preimageComponent p hp f i = Sum.inr ⟨j, g⟩) :
    Function.Injective ((Surface.forget.{u} s).map g) := by
  obtain ⟨h, rfl⟩ := (M.preimageComponent_eq_inr_iff p hp f g).1 hg
  exact M.injective_forget_map_homOfLE _

theorem disjoint_of_preimageComponent_eq {X Y : IntervalOp.Fam.{u} J} (f : X ⟶ Y)
    (i i' : Fin X.card) (j : Fin Y.card)
    (g : (M.preimageFam p hp X).2 i ⟶ (M.preimageFam p hp Y).2 j)
    (g' : (M.preimageFam p hp X).2 i' ⟶ (M.preimageFam p hp Y).2 j) (hii' : i ≠ i')
    (hg : M.preimageComponent p hp f i = Sum.inr ⟨j, g⟩)
    (hg' : M.preimageComponent p hp f i' = Sum.inr ⟨j, g'⟩) :
    Disjoint (Set.range ((Surface.forget.{u} s).map g))
      (Set.range ((Surface.forget.{u} s).map g')) := by
  obtain ⟨h, rfl⟩ := (M.preimageComponent_eq_inr_iff p hp f g).1 hg
  obtain ⟨h', rfl⟩ := (M.preimageComponent_eq_inr_iff p hp f g').1 hg'
  exact M.disjoint_range_forget_map_homOfLE _ _ ((f.down.2.1 i i' j h h' hii').preimage p)

/-- The morphism of families of surfaces given by the preimages of a morphism of families of
disc-like open subsets: the inclusions of the preimages of the members that are kept. -/
def preimageHom {X Y : IntervalOp.Fam.{u} J} (f : X ⟶ Y) :
    M.preimageFam p hp X ⟶ M.preimageFam p hp Y :=
  ⟨fun i => M.preimageComponent p hp f i, M.injective_of_preimageComponent_eq p hp f,
    M.disjoint_of_preimageComponent_eq p hp f⟩

theorem preimageHom_id (X : IntervalOp.Fam.{u} J) :
    M.preimageHom p hp (𝟙 X) = 𝟙 (M.preimageFam p hp X) :=
  Subtype.ext <| funext fun i => by
    refine (M.preimageComponent_of_eq_some p hp (𝟙 X) (j := i) rfl).trans ?_
    rw [M.homOfLE_refl]
    rfl

theorem preimageHom_comp {X Y Z : IntervalOp.Fam.{u} J} (f : X ⟶ Y) (g : Y ⟶ Z) :
    M.preimageHom p hp (f ≫ g) = M.preimageHom p hp f ≫ M.preimageHom p hp g :=
  Subtype.ext <| funext fun i => by
    change M.preimageComponent p hp (f ≫ g) i =
      InfinityCat.OperadicNerve.Fam.compComponent (M.preimageComponent p hp f i)
        fun j => M.preimageComponent p hp g j
    rcases hfi : f.down.1 i with _ | j
    · rw [M.preimageComponent_of_eq_none p hp f hfi,
        M.preimageComponent_of_eq_none p hp (f ≫ g) (i := i)
          (show (f.down.1 i).bind g.down.1 = none by rw [hfi]; rfl)]
      rfl
    · rw [M.preimageComponent_of_eq_some p hp f hfi]
      rcases hgj : g.down.1 j with _ | m
      · rw [M.preimageComponent_of_eq_none p hp (f ≫ g) (i := i)
          (show (f.down.1 i).bind g.down.1 = none by rw [hfi]; exact hgj)]
        simp [InfinityCat.OperadicNerve.Fam.compComponent,
          M.preimageComponent_of_eq_none p hp g hgj]
      · rw [M.preimageComponent_of_eq_some p hp (f ≫ g) (i := i) (j := m)
          (show (f.down.1 i).bind g.down.1 = some m by rw [hfi]; exact hgj)]
        simp [InfinityCat.OperadicNerve.Fam.compComponent,
          M.preimageComponent_of_eq_some p hp g hgj, Sigma.map, M.homOfLE_comp]

/-- The functor, from the category of finite families of disc-like open subsets of `J` to the
category of finite families of surfaces, that replaces every member `U` of a family by the
open subset `p ⁻¹' U` of `M`, with the framing or orientation restricted from `M`.  A morphism
of families, which discards some members and includes the others, pairwise disjoint, in
members of the target, goes to the morphism that discards the same members and includes the
preimages of the others: for framed surfaces the inclusions carry the constant homotopy of
framings. -/
def _root_.FactorizationHomology.Mfld2Op.preimage.functor : IntervalOp.Fam.{u} J ⥤
    InfinityCat.OperadicNerve.Fam (Surface.forget.{u} s) (Surface.continuous_comp.{u} s) where
  obj X := M.preimageFam p hp X
  map f := M.preimageHom p hp f
  map_id X := M.preimageHom_id p hp X
  map_comp f g := M.preimageHom_comp p hp f g

theorem _root_.FactorizationHomology.Mfld2Op.preimage.functor_comp_indexFunctor :
    Mfld2Op.preimage.functor M p hp ⋙ InfinityCat.OperadicNerve.Fam.indexFunctor _ _ =
      IntervalOp.Fam.index.{u} J := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun X Y f => heq_of_eq ?_
  funext i
  change Sum.elim (fun _ => none) (fun q => some q.1) (M.preimageComponent p hp f i) = f.down.1 i
  by_cases hnone : f.down.1 i = none
  · rw [M.preimageComponent_of_eq_none p hp f hnone, hnone]
    rfl
  · obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 hnone
    rw [M.preimageComponent_of_eq_some p hp f hj, hj]
    rfl

theorem injective_of_inr_ofRestrict_eq (U : TopologicalSpace.Opens M) (j : Fin 1)
    (g : M.restrict U ⟶ M)
    (hg : (Sum.inr ⟨(0 : Fin 1), M.ofRestrict U⟩ :
      PUnit.{u + 1} ⊕ (Σ _ : Fin 1, (M.restrict U ⟶ M))) = Sum.inr ⟨j, g⟩) :
    Function.Injective ((Surface.forget.{u} s).map g) := by
  obtain ⟨rfl, hg'⟩ := Sigma.mk.inj (Sum.inr.inj hg)
  obtain rfl := eq_of_heq hg'
  exact M.injective_forget_map_ofRestrict _

/-- The inclusion in `M` of the preimage of a disc-like open subset of `J`, as a morphism of
one-member families of surfaces. -/
def preimageLeg (U : IntervalOp.Disc.{u} J) :
    M.preimageFam p hp (IntervalOp.Fam.single U.down.2) ⟶
      InfinityCat.OperadicNerve.Fam.singleObj (Surface.forget.{u} s)
        (Surface.continuous_comp.{u} s) M :=
  ⟨fun _ => Sum.inr ⟨(0 : Fin 1), M.ofRestrict _⟩,
    fun _ j g hg => M.injective_of_inr_ofRestrict_eq _ j g hg,
    fun i i' _ _ _ hii' _ _ => absurd (Subsingleton.elim i i') hii'⟩

theorem preimageLeg_naturality {U U' : IntervalOp.Disc.{u} J} (a : U ⟶ U') :
    (IntervalOp.Disc.single.{u} J ⋙ Mfld2Op.preimage.functor M p hp).map a ≫ M.preimageLeg p hp U' =
      M.preimageLeg p hp U := by
  refine Subtype.ext (funext fun i => ?_)
  have h1 : ((IntervalOp.Disc.single.{u} J ⋙ Mfld2Op.preimage.functor M p hp).map a ≫
      M.preimageLeg p hp U').1 i = InfinityCat.OperadicNerve.Fam.compComponent
        (M.preimageComponent p hp ((IntervalOp.Disc.single.{u} J).map a) i)
        (M.preimageLeg p hp U').1 := rfl
  rw [h1, M.preimageComponent_of_eq_some p hp ((IntervalOp.Disc.single.{u} J).map a)
    (i := i) (j := i) rfl]
  exact congrArg (fun g : M.restrict (M.preimageOpens p hp U.down) ⟶ M =>
    (Sum.inr ⟨(0 : Fin 1), g⟩ :
      PUnit.{u + 1} ⊕ (Σ _ : Fin 1, (M.restrict (M.preimageOpens p hp U.down) ⟶ M))))
    (M.homOfLE_ofRestrict _)

/-- The cocone of the inclusions in `M` of the preimages under `p`: under the diagram that
sends a disc-like open subset `U` of `J` to the one-member family of the open subset `p ⁻¹' U`
of `M`, the cocone whose vertex is the one-member family of `M` and whose leg at `U` is the
inclusion of `p ⁻¹' U` in `M`. -/
def _root_.FactorizationHomology.Mfld2Op.preimage.cocone :
    Limits.Cocone (IntervalOp.Disc.single.{u} J ⋙ Mfld2Op.preimage.functor M p hp) where
  pt := InfinityCat.OperadicNerve.Fam.singleObj _ _ M
  ι :=
    { app := fun U => M.preimageLeg p hp U
      naturality := fun _ _ a =>
        (M.preimageLeg_naturality p hp a).trans (Category.comp_id _).symm }

theorem _root_.FactorizationHomology.Mfld2Op.preimage.transformationFunctor_comp_indexFunctor :
    InfinityCat.transformationFunctor (Mfld2Op.preimage.cocone M p hp).ι ⋙
        InfinityCat.OperadicNerve.Fam.indexFunctor _ _ =
      (Functor.const _).obj (InfinityCat.FinPtd.of.{u + 1} 1) := by
  refine Functor.hext ?_ ?_
  · rintro ⟨i, U⟩
    fin_cases i <;> rfl
  · rintro ⟨i, U⟩ ⟨i', U'⟩ ⟨f, a⟩
    fin_cases i <;> fin_cases i'
    · refine heq_of_eq ?_
      funext j
      change Sum.elim (fun _ => none) (fun q => some q.1)
        ((𝟙 _ ≫ (Mfld2Op.preimage.functor M p hp).map
          ((IntervalOp.Disc.single.{u} J).map a)).1 j) = some j
      rw [Category.id_comp]
      exact congrArg (Sum.elim (fun _ => none) (fun q => some q.1))
        (M.preimageComponent_of_eq_some p hp ((IntervalOp.Disc.single.{u} J).map a)
          (i := j) (j := j) rfl)
    · refine heq_of_eq ?_
      funext j
      change Sum.elim (fun _ => none) (fun q => some q.1)
        (((Mfld2Op.preimage.cocone M p hp).ι.app U ≫ 𝟙 _).1 j) = some j
      rw [Category.comp_id]
      exact congrArg some (Subsingleton.elim (α := Fin 1) _ _)
    · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom f) (by decide)
    · refine heq_of_eq ?_
      funext j
      change Sum.elim (fun _ => none) (fun q => some q.1)
        ((𝟙 (InfinityCat.OperadicNerve.Fam.singleObj (Surface.forget.{u} s)
          (Surface.continuous_comp.{u} s) M) ≫ 𝟙 _).1 j) = some j
      rw [Category.comp_id]
      rfl

end Surface

namespace Mfld2Op

variable {s : Bool}

/-- The map of the preimages lies over the nerve of pointed finite sets: it keeps the number
of members of a family and the maps of index sets. -/
theorem preimage.functor_comp_proj (M : Surface.{u} s) {J : Set ℝ} (p : C(M, ℝ))
    (hp : ∀ x, p x ∈ J) :
    (nerveMap (preimage.functor M p hp) ≫ Mfld2Op.ofNerve s) ≫ (Mfld2Op s).2 =
      (IntervalOp.{u} J).2 := by
  ext d x
  refine (Mfld2Op.proj_ofNerve s d _).trans ?_
  exact congrArg (fun F : IntervalOp.Fam.{u} J ⥤ InfinityCat.FinPtd.{u + 1} =>
    (show ComposableArrows (IntervalOp.Fam.{u} J) d.unop.len from x) ⋙ F)
    (preimage.functor_comp_indexFunctor M p hp)

/-- The constant map at the vertex of a surface lies over the constant map at the vertex
`⟨1⟩` of the nerve of pointed finite sets. -/
theorem const_pt_comp_proj (M : Surface.{u} s) (X : SSet.{u + 1}) :
    (SSet.const (Mfld2Op.pt M) : X ⟶ (Mfld2Op.{u} s).1) ≫ (Mfld2Op s).2 =
      SSet.const (InfinityCat.NFin.pt 1) :=
  (SSet.const_comp _ _).trans (congrArg SSet.const (Mfld2Op.proj_pt M))

/-- The cocone of the inclusions lies over the vertex `⟨1⟩` of the nerve of pointed finite
sets, the image of the vertex of `M`: its values are surfaces and its edges are embeddings
of surfaces. -/
theorem preimage.cocone_comp_proj (M : Surface.{u} s) {J : Set ℝ} (p : C(M, ℝ))
    (hp : ∀ x, p x ∈ J) :
    (InfinityCat.nerveCocone (preimage.cocone M p hp) ≫ Mfld2Op.ofNerve s) ≫ (Mfld2Op s).2 =
      SSet.const (Mfld2Op.pt M) ≫ (Mfld2Op s).2 := by
  refine Eq.trans ?_ (const_pt_comp_proj M _).symm
  ext d x
  refine (Mfld2Op.proj_ofNerve s d _).trans ?_
  refine (congrArg (fun F =>
    ((SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv x.2)).toFunctor.prod'
      (show ComposableArrows (IntervalOp.Disc.{u} J) d.unop.len from x.1)) ⋙ F)
    (preimage.transformationFunctor_comp_indexFunctor M p hp)).trans ?_
  exact Functor.hext (fun _ ↦ rfl) (fun a b f ↦ heq_of_eq rfl)

/-- The map of the preimages is symmetric monoidal: where a member of the target is the
disjoint union of the members sent to it, its preimage is the disjoint union of theirs. -/
theorem preimage.isSymMonFunctor_map (M : Surface.{u} s) {J : Set ℝ} (p : C(M, ℝ))
    (hp : ∀ x, p x ∈ J) :
    InfinityCat.IsSymMonFunctor (IntervalOp.{u} J).2 (Mfld2Op.{u} s).2
      (nerveMap (preimage.functor M p hp) ≫ Mfld2Op.ofNerve s) := by
  refine ⟨preimage.functor_comp_proj M p hp,
    fun (e : ComposableArrows (IntervalOp.Fam.{u} J) 1) he => ?_⟩
  obtain ⟨X, Y, f, rfl⟩ : ∃ (X Y : IntervalOp.Fam.{u} J) (f : X ⟶ Y),
      e = ComposableArrows.mk₁ f := ComposableArrows.mk₁_surjective e
  have hedge : (nerveMap (preimage.functor M p hp) ≫ Mfld2Op.ofNerve s).app (Opposite.op ⦋1⦌)
      (ComposableArrows.mk₁ f :) =
      InfinityCat.OperadicNerve.edge (M.preimageHom p hp f) :=
    congrArg ((CoherentNerve.ofNerve _).app _)
      (CoherentNerve.mk₁_comp f (preimage.functor M p hp))
  refine (congrArg (InfinityCat.IsCoCartesianEdge (Mfld2Op.{u} s).2) hedge).mpr ?_
  refine InfinityCat.OperadicNerve.isCoCartesianEdge_edge_of_forall_isDisjointUnion _
    fun j inc hinc => ?_
  have hindex : ∀ i, f.down.1 i = some j →
      InfinityCat.OperadicNerve.Fam.Hom.index (M.preimageHom p hp f) i = some j := fun i hi => by
    change Sum.elim (fun _ => none) (fun q => some q.1) (M.preimageComponent p hp f i) = some j
    rw [M.preimageComponent_of_eq_some p hp f hi]
    rfl
  have hinc' : ∀ i, ∃ h, inc i = M.homOfLE (Surface.preimageOpens_mono (p := p) (hp := hp)
      (f.down.2.2 i.1 j h)) := fun i => by
    obtain ⟨h, h'⟩ := (M.preimageComponent_eq_inr_iff p hp f (inc i)).1 (hinc i)
    exact ⟨h, h'⟩
  choose hh hinc'' using hinc'
  obtain rfl : inc = fun i => M.homOfLE (Surface.preimageOpens_mono (f.down.2.2 i.1 j (hh i))) :=
    funext hinc''
  refine Surface.isDisjointUnion_homOfLE M _ _ _ (fun i i' hii' => ?_) fun x hx => ?_
  · exact (f.down.2.1 i.1 i'.1 j (hh i) (hh i') fun h => hii' (Subtype.ext h)).preimage p
  · have hxj := IntervalOp.Fam.mem_subset_pushMem_of_isCoCartesianEdge f he j hx
    simp only [IntervalOp.Fam.pushMem, Set.mem_iUnion] at hxj
    obtain ⟨i, hi, hxi⟩ := hxj
    exact Set.mem_iUnion.2 ⟨⟨i, hindex i hi⟩, hxi⟩

/-- Over the vertex `0` the cocone of the inclusions is the map of the preimages on the
one-member families. -/
theorem preimage.ι₀_cocone (M : Surface.{u} s) {J : Set ℝ} (p : C(M, ℝ))
    (hp : ∀ x, p x ∈ J) :
    SSet.ι₀ ≫ InfinityCat.nerveCocone (preimage.cocone M p hp) ≫ Mfld2Op.ofNerve s =
      nerveMap (IntervalOp.Disc.single.{u} J) ≫
        nerveMap (preimage.functor M p hp) ≫ Mfld2Op.ofNerve s := by
  rw [InfinityCat.ι₀_nerveCocone_assoc]
  rfl

/-- Over the vertex `1` the cocone of the inclusions is constant at the surface. -/
theorem preimage.ι₁_cocone (M : Surface.{u} s) {J : Set ℝ} (p : C(M, ℝ))
    (hp : ∀ x, p x ∈ J) :
    SSet.ι₁ ≫ InfinityCat.nerveCocone (preimage.cocone M p hp) ≫ Mfld2Op.ofNerve s =
      SSet.const (Mfld2Op.pt M) := by
  rw [InfinityCat.ι₁_nerveCocone_assoc]
  rfl

/-- The first component of the preimage functor is locally constant when `p` is the projection
of a product over the interior of the interval `J`: the inclusion of the preimages of two disks
that are isotopic in `J` has an inverse up to isotopy, which slides along the product. -/
theorem preimage.isLocallyConstant_map (M : Surface.{u} s) {J : Set ℝ} (p : C(M, ℝ))
    (hp : ∀ x, p x ∈ J) (hJ : J.OrdConnected) {Y : Type u} [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace 1) Y]
    (e : Diffeomorph ((𝓡∂ 1).prod 𝓘(ℝ)) M.corners
      (Y × (⟨interior J, isOpen_interior⟩ : TopologicalSpace.Opens ℝ))
      (⟨p ⁻¹' interior J, isOpen_interior.preimage p.continuous⟩ : TopologicalSpace.Opens M) ∞)
    (he : ∀ y, p (e y).1 = y.2.1) :
    IntervalOp.IsLocallyConstant J
      (nerveMap (preimage.functor M p hp) ≫ Mfld2Op.ofNerve s) := by
  intro U U' h
  have hle : M.preimageOpens p hp ⟨U, h.isDiscLike_left⟩ ≤
      M.preimageOpens p hp ⟨U', h.isDiscLike_right⟩ := fun x hx => h.subset hx
  refine InfinityCat.isInvertibleEdge_of_edge_eq ?_ (Mfld2Op.isInvertibleEdge_edge_singleHom
    (Surface.isIsotopyEquivalence_homOfLE_preimage hJ e he hp h rfl rfl hle))
  refine (congrArg ((Mfld2Op.ofNerve s).app _) ?_).symm
  refine (CoherentNerve.mk₁_comp _ _).trans (congrArg ComposableArrows.mk₁ ?_)
  refine Subtype.ext (funext fun i => ?_)
  refine (M.preimageComponent_of_eq_some p hp
    (IntervalOp.Fam.homMk (X := IntervalOp.Fam.single h.isDiscLike_left)
      (Y := IntervalOp.Fam.single h.isDiscLike_right) some
      (IntervalOp.Fam.isAdmissible_some_single h.isDiscLike_left h.isDiscLike_right h.subset))
    (i := i) (j := i) rfl).trans ?_
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  rfl

/-- The *preimage functor* `p⁻¹` of a continuous real function `p` on the surface `M` with
values in the set `J`: the map of coloured operads from the `1`-disks in `J` to the surfaces
over `M`, monoidal for disjoint unions, that sends a disk `U` to `p ⁻¹' U ↪ M`.

A map of coloured operads to the surfaces over `M` is given by a map to the surfaces and, on
the one-member families, embeddings in `M` compatible with it: the second component extends
the first from the one-member families and is constant at `M` at its other end.  A morphism of families over `M` needs nothing more, for
every member of a family is a one-member family by discarding the others.

* The first component is defined on the simplicial set of finite families of disc-like open
  subsets of `J`.  It sends a family `(U_i)` to the family of the open subsets `p ⁻¹' U_i` of
  `M`, each with the framing or orientation restricted from `M`, and the edge that includes
  pairwise disjoint `U_i` in a member `V` to the edge of the inclusions of the `p ⁻¹' U_i` in
  `p ⁻¹' V`; these are strict, with constant homotopies of framings.  It commutes with the maps
  to the nerve of pointed finite sets and preserves coCartesian edges: it is a symmetric
  monoidal map of the categories of operators of the two coloured operads.  When `J` is an
  interval and `p` is a smooth bundle over its interior, hence a product, it is locally constant:
  it carries the isotopy equivalences of disks to invertible edges.  It is then a map out of the
  disks whose embeddings form spaces, by the localisation of Proposition 2.19.
* The second component is the cocone of the inclusions in `M`.  It is defined on the product
  with `Δ[1]` of the nerve of the partially ordered set of disc-like open subsets of `J`; over
  the vertex `0` it is the first component on the one-member families, over the vertex `1` it is
  constant at `M`, its edge at `U` is the inclusion of `p ⁻¹' U` in `M`, and it lies over the
  vertex `⟨1⟩` of the nerve of pointed finite sets.

For a collar-gluing `f` of `M` and `J = [-1, 1]` this is the functor `f⁻¹` from the `1`-disks in
`[-1, 1]` to the surfaces over `M`: the image of the cocone under a functor `F` on surfaces is
the canonical cocone from the values `F (f ⁻¹' U)` to `F M`, and excision asks it to exhibit
`F M` as the relative tensor product.  For `J` the real line and `p` the second projection of a
product `Y × ℝ` the first component sends an interval `U` to `Y × U`: it is the algebra over
the `1`-disks that the product is, by the inclusions of intervals inside a larger interval.
The disks in `J` form an ordinary coloured operad, with no topology on the embeddings, so a map
out of the disks with spaces of embeddings is given as a locally constant map on these.

See more: ayala-francis-factorization-homology p.18 ; ayala-francis-factorization-homology p.14 ; bzbj-integrating-quantum-groups p.18
Convention: the case n = 2, k = 1 of surface excision, N a set J of reals, bundles smooth: products over the interior of an interval; over an end point every map is one. Map (3) is given as a locally constant map on ordinary disks (Remark 2.20), a slice map as an operad map and a cocone to M. -/
def preimage (M : Surface.{u} s) (J : Set ℝ) (p : C(M, ℝ)) (hp : ∀ x, p x ∈ J) :
    {F : (IntervalOp.{u} J).1 ⟶ (Mfld2Op.{u} s).1 //
        InfinityCat.IsSymMonFunctor (IntervalOp J).2 (Mfld2Op s).2 F ∧
          ∀ (Y : Type u) [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 1) Y]
            [IsManifold (𝓡∂ 1) ∞ Y]
            (e : Diffeomorph ((𝓡∂ 1).prod 𝓘(ℝ)) M.corners
              (Y × (⟨interior J, isOpen_interior⟩ : TopologicalSpace.Opens ℝ))
              (⟨p ⁻¹' interior J, isOpen_interior.preimage p.continuous⟩ :
                TopologicalSpace.Opens M) ∞),
            J.OrdConnected → (∀ y, p (e y).1 = y.2.1) → IntervalOp.IsLocallyConstant J F} ×
      {c : nerve (IntervalOp.Disc.{u} J) ⊗ Δ[1] ⟶ (Mfld2Op.{u} s).1 //
        c ≫ (Mfld2Op s).2 = SSet.const (Mfld2Op.pt M) ≫ (Mfld2Op s).2 ∧
          SSet.ι₁ ≫ c = SSet.const (Mfld2Op.pt M)} :=
  (⟨nerveMap (preimage.functor M p hp) ≫ Mfld2Op.ofNerve s, preimage.isSymMonFunctor_map M p hp,
      fun _ _ _ _ e hJ he => preimage.isLocallyConstant_map M p hp hJ e he⟩,
    ⟨InfinityCat.nerveCocone (preimage.cocone M p hp) ≫ Mfld2Op.ofNerve s,
      preimage.cocone_comp_proj M p hp, preimage.ι₁_cocone M p hp⟩)

end Mfld2Op

end FactorizationHomology
