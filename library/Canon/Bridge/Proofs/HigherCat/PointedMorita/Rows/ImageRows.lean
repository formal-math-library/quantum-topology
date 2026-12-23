/-
The rows cut down to the images of the row at `(0, …, 0)`.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Pointed.Under
import Canon.Lemmas.InfinityCat.NerveInnerFibration

/-!
# The images of the row at `(0, …, 0)`

In a family of rows the full simplicial subset of a row on the images of the objects of the row
at `(0, …, 0)` is strictly functorial in the multi-index.  If the degeneracies keep coCartesian
edges it is a coCartesian fibration over the nerve of pointed finite sets and all maps between
these subsets keep coCartesian edges.

## Main definitions and results

* `HigherCat.Bridge.imageRow`, `HigherCat.Bridge.imageRowIncl`,
  `HigherCat.Bridge.imageRowProj`
* `HigherCat.Bridge.isCoCartesianFibration_imageRowProj`
* `HigherCat.Bridge.isCoCartesianEdge_imageRow_map`
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat

namespace HigherCat.Bridge

variable {m : ℕ} (𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u})

/-- The objects of a row which are images of objects of the row at `(0, …, 0)`. -/
abbrev imageObjects (l : (Fin m → SimplexCategory)ᵒᵖ) : Set ((𝒱.obj l) _⦋0⦌) :=
  Set.range ((𝒱.map (toZero l.unop).op).app (op ⦋0⦌))

/-- The maps between rows send images of the row at `(0, …, 0)` to such images. -/
theorem range_imageRow_map_le {l l' : (Fin m → SimplexCategory)ᵒᵖ} (g : l ⟶ l') :
    Subcomplex.range ((InfinityCat.fullSubcomplex _ (imageObjects 𝒱 l)).ι ≫ 𝒱.map g) ≤
      InfinityCat.fullSubcomplex _ (imageObjects 𝒱 l') := by
  refine range_le_fullSubcomplex _ fun y => ?_
  obtain ⟨x, hx⟩ := (vertex_mem_fullSubcomplex_iff _).1 y.2
  refine ⟨x, ?_⟩
  show _ = (𝒱.map g).app _ y.1
  have hg : g.unop ≫ toZero l.unop = toZero l'.unop :=
    funext fun _ => SimplexCategory.isTerminalZero.hom_ext _ _
  rw [← hx, ← hg, op_comp, Functor.map_comp]
  rfl

/-- The full simplicial subsets of the rows on the images of the row at `(0, …, 0)`. -/
noncomputable def imageRow : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u} where
  obj l := (InfinityCat.fullSubcomplex _ (imageObjects 𝒱 l) : SSet.{u})
  map g := Subcomplex.lift _ (range_imageRow_map_le 𝒱 g)
  map_id l := (cancel_mono (InfinityCat.fullSubcomplex _ (imageObjects 𝒱 l)).ι).1 (by
    rw [Subcomplex.lift_ι, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp])
  map_comp {_ _ l''} g g' :=
    (cancel_mono (InfinityCat.fullSubcomplex _ (imageObjects 𝒱 l'')).ι).1 (by
      rw [Subcomplex.lift_ι, Category.assoc, Subcomplex.lift_ι, ← Category.assoc _ _ (𝒱.map g'),
        Subcomplex.lift_ι, Category.assoc, Functor.map_comp])

/-- The images of the row at `(0, …, 0)` inside the rows. -/
noncomputable def imageRowIncl : imageRow 𝒱 ⟶ 𝒱 where
  app l := (InfinityCat.fullSubcomplex _ (imageObjects 𝒱 l)).ι
  naturality _ _ g := Subcomplex.lift_ι _ (range_imageRow_map_le 𝒱 g)

variable {𝒱}

/-- The projections of the images of the row at `(0, …, 0)`. -/
noncomputable def imageRowProj (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}) :
    imageRow 𝒱 ⟶ (Functor.const _).obj NFin.{u} :=
  imageRowIncl 𝒱 ≫ π

variable {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}}

/-- An edge between images which is coCartesian in the row is coCartesian among the images. -/
theorem isCoCartesianEdge_imageRowProj {l : (Fin m → SimplexCategory)ᵒᵖ}
    (e : (imageRow 𝒱).obj l _⦋1⦌)
    (he : IsCoCartesianEdge (π.app l) (((imageRowIncl 𝒱).app l).app _ e)) :
    IsCoCartesianEdge ((imageRowProj π).app l) e :=
  (isCoCartesianEdge_fullSubcomplex_ι (imageObjects 𝒱 l) e).comp he

variable (hπ : ∀ l, IsCoCartesianFibration (π.app l))
  (hdeg : ∀ (l : Fin m → SimplexCategory) (e : (𝒱.obj (op (zeroIndex m))) _⦋1⦌),
    IsCoCartesianEdge (π.app (op (zeroIndex m))) e →
      IsCoCartesianEdge (π.app (op l)) ((𝒱.map (toZero l).op).app _ e))

include hπ in
/-- The images of the row at `(0, …, 0)` form quasicategories. -/
theorem quasicategory_imageRow (l : (Fin m → SimplexCategory)ᵒᵖ) :
    SSet.Quasicategory ((imageRow 𝒱).obj l) := by
  have : SSet.InnerFibration (π.app l : 𝒱.obj l ⟶ NFin.{u}) := (hπ l).1
  have : SSet.Quasicategory (𝒱.obj l) :=
    have : SSet.Quasicategory NFin.{u} :=
      inferInstanceAs (SSet.Quasicategory (nerve FinPtd.{u}))
    quasicategory_of_innerFibration (Y := NFin.{u}) (π.app l : 𝒱.obj l ⟶ NFin.{u})
  exact InfinityCat.quasicategory_fullSubcomplex _

include hπ in
/-- The projection of the images of the row at `(0, …, 0)` is an inner fibration. -/
theorem innerFibration_imageRowProj (l : (Fin m → SimplexCategory)ᵒᵖ) :
    SSet.InnerFibration ((imageRowProj π).app l : (imageRow 𝒱).obj l ⟶ NFin.{u}) :=
  have := quasicategory_imageRow hπ l
  innerFibration_of_quasicategory_nerve (D := FinPtd.{u}) _

include hπ hdeg

omit hdeg in
/-- Every arrow out of an image has a coCartesian lift which is the image of a coCartesian edge
of the row at `(0, …, 0)`. -/
theorem exists_image_coCartesian {l : (Fin m → SimplexCategory)ᵒᵖ}
    (x : (imageRow 𝒱).obj l _⦋0⦌) (f : NFin.{u} _⦋1⦌)
    (hf : NFin.{u}.δ 1 f = ((imageRowProj π).app l).app _ x) :
    ∃ e₀ : (𝒱.obj (op (zeroIndex m))) _⦋1⦌, IsCoCartesianEdge (π.app (op (zeroIndex m))) e₀ ∧
      ∃ e : (imageRow 𝒱).obj l _⦋1⦌, e.1 = (𝒱.map (toZero l.unop).op).app _ e₀ ∧
        ((imageRow 𝒱).obj l).δ 1 e = x ∧ ((imageRowProj π).app l).app _ e = f := by
  obtain ⟨x₀, hx₀⟩ := (vertex_mem_fullSubcomplex_iff _).1 x.2
  have hw : 𝒱.map (toZero l.unop).op ≫ π.app l = π.app (op (zeroIndex m)) :=
    (π.naturality _).trans (Category.comp_id _)
  have hbase : (π.app (op (zeroIndex m))).app _ x₀ = ((imageRowProj π).app l).app _ x := by
    show _ = (π.app l).app _ x.1
    rw [← hx₀, ← hw]
    rfl
  obtain ⟨e₀, hs, hp, he₀⟩ := (hπ (op (zeroIndex m))).2 x₀ f (hf.trans hbase.symm)
  refine ⟨e₀, he₀, ⟨(𝒱.map (toZero l.unop).op).app _ e₀, fun v =>
    ⟨(𝒱.obj (op (zeroIndex m))).map v.op e₀,
      NatTrans.naturality_apply (𝒱.map (toZero l.unop).op) v.op e₀⟩⟩, rfl, Subtype.ext ?_, ?_⟩
  · show (𝒱.obj l).δ 1 ((𝒱.map (toZero l.unop).op).app _ e₀) = x.1
    rw [← hx₀, ← hs]
    exact (δ_naturality_apply _ 1 e₀).symm
  · show (π.app l).app _ ((𝒱.map (toZero l.unop).op).app _ e₀) = f
    rw [← hp]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hw _) e₀

/-- The images of the row at `(0, …, 0)` form coCartesian fibrations. -/
theorem isCoCartesianFibration_imageRowProj (l : (Fin m → SimplexCategory)ᵒᵖ) :
    IsCoCartesianFibration
      ((imageRowProj π).app l : (imageRow 𝒱).obj l ⟶ NFin.{u}) := by
  refine ⟨innerFibration_imageRowProj hπ l, fun x f hf => ?_⟩
  obtain ⟨e₀, he₀, e, he, hs, hp⟩ := exists_image_coCartesian hπ x f hf
  exact ⟨e, hs, hp, isCoCartesianEdge_imageRowProj e
    ((congrArg (IsCoCartesianEdge (π.app l)) he).mpr (hdeg l.unop e₀ he₀))⟩

/-- The maps between the images keep coCartesian edges. -/
theorem isCoCartesianEdge_imageRow_map {l l' : (Fin m → SimplexCategory)ᵒᵖ} (g : l ⟶ l')
    {e : (imageRow 𝒱).obj l _⦋1⦌} (he : IsCoCartesianEdge ((imageRowProj π).app l) e) :
    IsCoCartesianEdge ((imageRowProj π).app l') (((imageRow 𝒱).map g).app _ e) := by
  obtain ⟨e₀, he₀, e', he', hs, hp⟩ := exists_image_coCartesian hπ
    (((imageRow 𝒱).obj l).δ 1 e) (((imageRowProj π).app l).app _ e)
    (δ_naturality_apply _ 1 e).symm
  refine isCoCartesianEdge_app_of_exists (D := FinPtd.{u}) ((imageRow 𝒱).map g)
    (innerFibration_imageRowProj hπ l) (innerFibration_imageRowProj hπ l') he hs hp
    (isCoCartesianEdge_imageRowProj e'
      ((congrArg (IsCoCartesianEdge (π.app l)) he').mpr (hdeg l.unop e₀ he₀))) ?_
  refine isCoCartesianEdge_imageRowProj _ ((congrArg (IsCoCartesianEdge (π.app l')) ?_).mpr
    (hdeg l'.unop e₀ he₀))
  show (𝒱.map g).app _ e'.1 = _
  have hg : g.unop ≫ toZero l.unop = toZero l'.unop :=
    funext fun _ => SimplexCategory.isTerminalZero.hom_ext _ _
  rw [he', ← hg, op_comp, Functor.map_comp]
  rfl

end HigherCat.Bridge
