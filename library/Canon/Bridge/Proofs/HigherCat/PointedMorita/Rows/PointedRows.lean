/-
Rows of pointed objects over the images of the row at `(0, …, 0)`.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Pointed.Compatible
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Pointed.Existence
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.Degeneracy
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.FibreSquares
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.FullPartImages
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.PointedTransfer
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.PointedUnits

/-!
# Pointed objects over the images of the row at `(0, …, 0)`

Let `U : 𝒱' ⟶ 𝒱` forget the pointings of rows of pointed objects.  The pointed objects of a row
over the images of the row at `(0, …, 0)` form a natural left fibration over these images, which
contains the images of the pointed row at `(0, …, 0)` as a full part.  Over every pointed finite
set it has strongly initial objects, compatible with the maps between rows, so it satisfies the
Segal conditions that the images do.

## Main definitions and results

* `HigherCat.Bridge.overImageRow`, `HigherCat.Bridge.overFibre`, `HigherCat.Bridge.toOverFibre`
* `HigherCat.Bridge.exists_overFibre_initial`
* `HigherCat.Bridge.isFullImage_toOverFibre`
-/

universe u

open CategoryTheory Simplicial Opposite Limits InfinityCat
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace HigherCat.Bridge

variable {m : ℕ} {𝒱 𝒱' : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}} {π' : 𝒱' ⟶ (Functor.const _).obj NFin.{u}}
  {U : 𝒱' ⟶ 𝒱}

/-- The pointed objects of a row over the images of the row at `(0, …, 0)`. -/
noncomputable abbrev overImagePart (U : 𝒱' ⟶ 𝒱) (l : (Fin m → SimplexCategory)ᵒᵖ) :
    (𝒱'.obj l).Subcomplex :=
  (InfinityCat.fullSubcomplex _ (imageObjects 𝒱 l)).preimage (U.app l)

/-- The maps between rows keep the pointed objects over images. -/
theorem range_overImageRow_map_le (U : 𝒱' ⟶ 𝒱) {l l' : (Fin m → SimplexCategory)ᵒᵖ}
    (g : l ⟶ l') : Subcomplex.range ((overImagePart U l).ι ≫ 𝒱'.map g) ≤ overImagePart U l' := by
  rintro d _ ⟨y, rfl⟩
  change (U.app l').app d ((𝒱'.map g).app d y.1) ∈
    (InfinityCat.fullSubcomplex _ (imageObjects 𝒱 l')).obj d
  rw [show (U.app l').app d ((𝒱'.map g).app d y.1) = (𝒱.map g).app d ((U.app l).app d y.1) from
    ConcreteCategory.congr_hom (NatTrans.congr_app (U.naturality g) d) y.1]
  exact range_imageRow_map_le 𝒱 g _ ⟨⟨_, y.2⟩, rfl⟩

/-- The pointed objects over the images, as rows. -/
noncomputable def overImageRow (U : 𝒱' ⟶ 𝒱) : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u} where
  obj l := (overImagePart U l : SSet.{u})
  map g := Subcomplex.lift _ (range_overImageRow_map_le U g)
  map_id l := (cancel_mono (overImagePart U l).ι).1 (by
    rw [Subcomplex.lift_ι, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp])
  map_comp {_ _ l''} g g' :=
    (cancel_mono (overImagePart U l'').ι).1 (by
      rw [Subcomplex.lift_ι, Category.assoc, Subcomplex.lift_ι, ← Category.assoc _ _ (𝒱'.map g'),
        Subcomplex.lift_ι, Category.assoc, Functor.map_comp])

/-- Forgetting the pointings of objects over images. -/
noncomputable def overImageForget (U : 𝒱' ⟶ 𝒱) : overImageRow U ⟶ imageRow 𝒱 where
  app l := (InfinityCat.fullSubcomplex _ (imageObjects 𝒱 l)).fromPreimage (U.app l)
  naturality _ l' g := by
    refine (cancel_mono (InfinityCat.fullSubcomplex _ (imageObjects 𝒱 l')).ι).1 ?_
    ext d x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (U.naturality g) d) x.1

/-- The images among the pointed objects lie over images. -/
theorem range_imageRowIncl_le (U : 𝒱' ⟶ 𝒱) (l : (Fin m → SimplexCategory)ᵒᵖ) :
    Subcomplex.range ((imageRowIncl 𝒱').app l) ≤ overImagePart U l := by
  rintro d _ ⟨y, rfl⟩ v
  obtain ⟨x, hx⟩ := y.2 v
  refine ⟨(U.app (op (zeroIndex m))).app _ x, ?_⟩
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (U.naturality (toZero l.unop).op) _)
    x).symm.trans ((congrArg ((U.app l).app _) hx).trans ?_)
  exact NatTrans.naturality_apply (U.app l) v.op _

/-- The images of the pointed row at `(0, …, 0)` among the pointed objects over images. -/
noncomputable def imageToOver (U : 𝒱' ⟶ 𝒱) : imageRow 𝒱' ⟶ overImageRow U where
  app l := Subcomplex.lift _ (range_imageRowIncl_le U l)
  naturality _ l' _ := (cancel_mono (overImagePart U l').ι).1 rfl

/-- The projections of the pointed objects over images. -/
noncomputable abbrev overImageProj (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}) (U : 𝒱' ⟶ 𝒱)
    (l : Fin m → SimplexCategory) : (overImageRow U).obj (op l) ⟶ NFin.{u} :=
  (overImageForget U).app (op l) ≫
    ((imageRowProj π).app (op l) : (imageRow 𝒱).obj (op l) ⟶ NFin.{u})

/-- The maps between rows keep the projections. -/
theorem overImageRow_map_proj (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}) (U : 𝒱' ⟶ 𝒱)
    {l l' : Fin m → SimplexCategory} (w : l ⟶ l') :
    (overImageRow U).map w.op ≫ overImageProj π U l = overImageProj π U l' := by
  rw [← Category.assoc, (overImageForget U).naturality, Category.assoc]
  exact congrArg (_ ≫ ·) (imageRow_map_proj π w)

/-- The pointed objects over images, over a pointed finite set. -/
noncomputable abbrev overFibre (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}) (U : 𝒱' ⟶ 𝒱) (k : ℕ)
    (l : Fin m → SimplexCategory) : ((overImageRow U).obj (op l)).Subcomplex :=
  fibre (S := NFin.{u}) (overImageProj π U l) (NFin.pt k)

/-- The map of these fibres given by a map between rows. -/
noncomputable abbrev overFibreMap (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}) (U : 𝒱' ⟶ 𝒱)
    (k : ℕ) {l l' : Fin m → SimplexCategory} (w : l ⟶ l') :
    (overFibre π U k l' : SSet.{u}) ⟶ (overFibre π U k l : SSet.{u}) :=
  fibreOverMap ((overImageRow U).map w.op) (overImageRow_map_proj π U w) (NFin.pt k)

/-- The maps of these fibres compose. -/
theorem overFibreMap_comp (k : ℕ) {l l' l'' : Fin m → SimplexCategory} (w : l ⟶ l')
    (w' : l' ⟶ l'') :
    overFibreMap π U k w' ≫ overFibreMap π U k w = overFibreMap π U k (w ≫ w') := by
  refine (fibreOverMap_comp _ _ _ _ _).trans ?_
  congr 1
  rw [op_comp, Functor.map_comp]

/-- Forgetting the pointings over a pointed finite set. -/
noncomputable abbrev overFibreForget (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}) (U : 𝒱' ⟶ 𝒱)
    (k : ℕ) (l : Fin m → SimplexCategory) :
    (overFibre π U k l : SSet.{u}) ⟶ (imageFibre π k l : SSet.{u}) :=
  fibreComp ((overImageForget U).app (op l)) _ (NFin.pt k)

/-- Forgetting the pointings is natural. -/
theorem overFibreMap_forget (k : ℕ) {l l' : Fin m → SimplexCategory} (w : l ⟶ l') :
    overFibreMap π U k w ≫ overFibreForget π U k l =
      overFibreForget π U k l' ≫ imageFibreMap π k w := by
  have e : ∀ l, overFibreForget π U k l ≫ (imageFibre π k l).ι =
      (overFibre π U k l).ι ≫ (overImageForget U).app (op l) :=
    fun l => Subcomplex.fromPreimage_ι _ _
  refine (cancel_mono (imageFibre π k l).ι).1 ?_
  rw [Category.assoc, e, fibreOverMap_ι_assoc, Category.assoc, fibreOverMap_ι,
    ← Category.assoc (overFibreForget π U k l'), e, Category.assoc,
    (overImageForget U).naturality]

variable (hU : ∀ l, IsPointedObjects (π.app l) (π'.app l) (U.app l))

include hU in
/-- The images among the pointed objects keep the projections. -/
theorem imageToOver_proj (l : Fin m → SimplexCategory) :
    (imageToOver U).app (op l) ≫ overImageProj π U l =
      ((imageRowProj π').app (op l) : (imageRow 𝒱').obj (op l) ⟶ NFin.{u}) := by
  refine Eq.trans ?_ (congrArg ((imageRowIncl 𝒱').app (op l) ≫ ·) (hU (op l)).2.1.1)
  rfl

/-- The fibres of the images among the pointed objects, in those over images. -/
noncomputable abbrev toOverFibre (k : ℕ) (l : Fin m → SimplexCategory) :
    (imageFibre π' k l : SSet.{u}) ⟶ (overFibre π U k l : SSet.{u}) :=
  fibreOverMap ((imageToOver U).app (op l)) (imageToOver_proj hU l) (NFin.pt k)

/-- The inclusions of the images among the pointed objects commute with maps between rows. -/
theorem imageFibreMap_toOverFibre (k : ℕ) {l l' : Fin m → SimplexCategory} (w : l ⟶ l') :
    imageFibreMap π' k w ≫ toOverFibre hU k l = toOverFibre hU k l' ≫ overFibreMap π U k w := by
  refine (cancel_mono (overFibre π U k l).ι).1 ?_
  simp only [Category.assoc, fibreOverMap_ι, fibreOverMap_ι_assoc]
  exact congrArg (_ ≫ ·) ((imageToOver U).naturality w.op)

include hU in
/-- The images among the pointed objects inject into those over images. -/
theorem mono_toOverFibre (k : ℕ) (l : Fin m → SimplexCategory) : Mono (toOverFibre hU k l) := by
  have : Mono ((imageToOver U).app (op l) ≫ (overImagePart U (op l)).ι) :=
    inferInstanceAs (Mono (InfinityCat.fullSubcomplex _ (imageObjects 𝒱' (op l))).ι)
  have : Mono ((imageToOver U).app (op l)) :=
    mono_of_mono _ (overImagePart U (op l)).ι
  exact mono_of_mono_fac (fibreOverMap_ι _ (imageToOver_proj hU l) _)

/-- The images among the pointed objects form a full part of those over images. -/
theorem isFullImage_toOverFibre (k : ℕ) (l : Fin m → SimplexCategory) :
    IsFullImage (toOverFibre hU k l) := by
  intro d σ hσ
  have hmem : σ.1.1 ∈ (InfinityCat.fullSubcomplex _ (imageObjects 𝒱' (op l))).obj d := fun v => by
    obtain ⟨a, ha⟩ := hσ (v.toOrderHom 0)
    rw [SimplexCategory.eq_const_of_zero v]
    exact (congrArg (fun x : (overFibre π U k l : SSet.{u}) _⦋0⦌ =>
      x.1.1 ∈ imageObjects 𝒱' (op l)) ha).mp ((vertex_mem_fullSubcomplex_iff _).1 a.1.2)
  refine ⟨⟨⟨σ.1.1, hmem⟩, ?_⟩, rfl⟩
  exact (congrArg (fun φ => φ.app d ⟨σ.1.1, hmem⟩ ∈ (Subcomplex.ofSimplex (NFin.pt.{u} k)).obj d)
    (imageToOver_proj hU l)).mp σ.2

include hU in
/-- The pointed objects over images form left fibrations over the images, fibre by fibre. -/
theorem isCoCartesianFibration_overFibreForget (k : ℕ) (l : Fin m → SimplexCategory) :
    IsCoCartesianFibration (overFibreForget π U k l) ∧
      ∀ e, IsCoCartesianEdge (overFibreForget π U k l) e :=
  have sq : IsPullback (overImagePart U (op l)).ι ((overImageForget U).app (op l)) (U.app (op l))
      (InfinityCat.fullSubcomplex _ (imageObjects 𝒱 (op l))).ι :=
    isPullback_fromPreimage _ _
  isCoCartesianFibration_fibreComp ((hU _).2.2.1.of_isPullback sq)
    (fun _ => .of_isPullback sq ((hU _).2.2.2.1 _)) _ _

include hU in
/-- The pointed objects over images form quasicategories, fibre by fibre. -/
theorem quasicategory_overFibre (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l)) (k : ℕ)
    (l : Fin m → SimplexCategory) : Quasicategory (overFibre π U k l : SSet.{u}) :=
  have := quasicategory_imageFibre hπ k l
  have := (isCoCartesianFibration_overFibreForget hU k l).1.1
  quasicategory_of_innerFibration (overFibreForget π U k l)

/-- A strongly initial object of the pointed objects over a pointed finite set stays one among
those over images. -/
theorem isStronglyInitial_overFibre {k : ℕ} {l : Fin m → SimplexCategory}
    (z : (overFibre π U k l : SSet.{u}) _⦋0⦌)
    {y : (fibre (S := NFin.{u}) (π'.app (op l) : 𝒱'.obj (op l) ⟶ NFin.{u}) (NFin.pt k) :
      SSet.{u}) _⦋0⦌} (hy : y.1 = z.1.1) (h : IsStronglyInitial y)
    (hw : U.app (op l) ≫ π.app (op l) = π'.app (op l)) : IsStronglyInitial z := by
  intro n σ hσ
  have hρ : overImageProj π U l = (overImagePart U (op l)).ι ≫ π'.app (op l) := by
    rw [← hw]
    rfl
  let ρ : (overFibre π U k l : SSet.{u}) ⟶
      (fibre (S := NFin.{u}) (π'.app (op l) : 𝒱'.obj (op l) ⟶ NFin.{u}) (NFin.pt k) : SSet.{u}) :=
    fibreOverMap (overImagePart U (op l)).ι hρ.symm (NFin.pt k)
  obtain ⟨τ, hτ⟩ := h n (σ ≫ ρ) ((congrArg (fun x => ρ.app _ x) hσ).trans (Subtype.ext hy.symm))
  have hv : ∀ x : (Δ[n + 1] : SSet.{u}) _⦋0⦌,
      (τ.app _ x).1 ∈ (overImagePart U (op l)).obj (op ⦋0⦌) := fun x => by
    have hx : x ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := fun hs => by
      simpa using Fintype.card_le_of_surjective _ hs
    exact (congrArg (fun φ => (φ.app _ ⟨x, hx⟩).1 ∈ (overImagePart U (op l)).obj (op ⦋0⦌))
      hτ).mpr (σ.app _ ⟨x, hx⟩).1.2
  let τ₁ : Δ[n + 1] ⟶ (overImagePart U (op l) : SSet.{u}) :=
    Subcomplex.lift (τ ≫ Subcomplex.ι _) (by
      rintro d _ ⟨x, rfl⟩
      refine InfinityCat.range_le_fullSubcomplex (τ ≫ Subcomplex.ι _ ≫ U.app (op l))
        (fun v => (vertex_mem_fullSubcomplex_iff _).1 (hv v)) _ ⟨x, rfl⟩)
  refine ⟨Subcomplex.lift τ₁ (range_le_fibre _ _ _ ?_), ?_⟩
  · refine Eq.trans ?_ ((congrArg (τ ≫ ·) (fibre_ι_comp _ _)).trans (SSet.comp_const _ _))
    exact congrArg (τ₁ ≫ ·) hρ
  · have : Mono ((overFibre π U k l).ι ≫ (overImagePart U (op l)).ι) :=
      @mono_comp _ _ _ _ _ _ inferInstance _
        (inferInstanceAs (Mono (overImagePart U (op l)).ι))
    refine (cancel_mono ((overFibre π U k l).ι ≫ (overImagePart U (op l)).ι)).1 ?_
    exact congrArg (· ≫ Subcomplex.ι _) hτ

/-- The images of one coCartesian edge out of no points give, in every row, strongly initial
pointed objects over images, kept by all maps between rows. -/
theorem exists_overFibre_initial {S : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + m)}
    (h : IsRowPresentation π S)
    (hU : ∀ l, IsPointedObjects (π.app l) (π'.app l) (U.app l)) (k : ℕ) :
    ∃ z : ∀ l, (overFibre π U k l : SSet.{u}) _⦋0⦌, (∀ l, IsStronglyInitial (z l)) ∧
      ∀ {l l' : Fin m → SimplexCategory} (w : l ⟶ l'),
        (overFibreMap π U k w).app _ (z l') = z l := by
  obtain ⟨hπ, Y, B, -, -, hY, -⟩ := h
  let o := op (zeroIndex m)
  obtain ⟨e₀, x, he₀, -, -, -⟩ := (hU o).2.2.2.2
  have := (hU o).1
  let f₀ : SSet.Edge (NFin.pt.{u} 0) (NFin.pt k) :=
    nerve.edgeMk ((fun _ => none) : FinPtd.of.{u} 0 ⟶ FinPtd.of k)
  have hs : (π'.app o).app _ ((𝒱'.obj o).δ 1 e₀) = NFin.pt 0 :=
    (δ_naturality_apply _ 1 e₀).trans ((congrArg (NFin.{u}.δ 1) he₀).trans (NFin.fold 0).src_eq)
  obtain ⟨f, hf₁, hfp, hf⟩ := (hU o).1.1.2 _ f₀.edge (f₀.src_eq.trans hs.symm)
  have hπ' : ∀ l, 𝒱'.map (toZero l).op ≫ π'.app (op l) = π'.app o := fun l =>
    (π'.naturality (toZero l).op).trans (Category.comp_id _)
  have hz₀ : (π'.app o).app _ ((𝒱'.obj o).δ 0 f) = NFin.pt k :=
    (δ_naturality_apply _ 0 f).trans ((congrArg (NFin.{u}.δ 0) hfp).trans f₀.tgt_eq)
  have hp : ∀ l, (π'.app (op l)).app _ ((𝒱'.map (toZero l).op).app _ ((𝒱'.obj o).δ 0 f)) =
      NFin.pt k := fun l =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app (hπ' l) _) _).trans hz₀
  have hi : ∀ l, (U.app (op l)).app _ ((𝒱'.map (toZero l).op).app _ ((𝒱'.obj o).δ 0 f)) ∈
      (InfinityCat.fullSubcomplex _ (imageObjects 𝒱 (op l))).obj (op ⦋0⦌) := fun l =>
    (vertex_mem_fullSubcomplex_iff _).2 ⟨_, (ConcreteCategory.congr_hom
      (NatTrans.congr_app (U.naturality (toZero l).op) _) _).symm⟩
  let z : ∀ l, (overFibre π U k l : SSet.{u}) _⦋0⦌ := fun l =>
    ⟨⟨(𝒱'.map (toZero l).op).app _ ((𝒱'.obj o).δ 0 f), hi l⟩, (vertex_mem_fibre_iff _ _ _).2
      ((ConcreteCategory.congr_hom (NatTrans.congr_app (hU (op l)).2.1.1 _) _).trans (hp l))⟩
  refine ⟨z, fun l => ?_, fun {l l'} w => Subtype.ext (Subtype.ext ?_)⟩
  · obtain ⟨e, x', he, hce, hx', hinit⟩ := (hU (op l)).2.2.2.2
    have := (hU (op l)).1
    refine isStronglyInitial_overFibre (π' := π') (z l) (y := ⟨_, (vertex_mem_fibre_iff _ _ _).2
      (hp l)⟩) rfl ?_ (hU (op l)).2.1.1
    refine isStronglyInitial_of_coCartesian_pt_zero he hce hx' hinit
      (f := (𝒱'.map (toZero l).op).app _ f)
      ((hU o).isCoCartesianEdge_map (hU (op l)) (U.naturality (toZero l).op)
        (fun e he => isCoCartesianEdge_map_toZero hπ hY l e he) hf) ?_ _
      (δ_naturality_apply _ 0 f)
    rw [← δ_naturality_apply, ← hs, ← hf₁]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (hπ' l) _) _
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app ((𝒱'.map_comp (toZero l').op
      w.op).symm.trans ?_) (op ⦋0⦌)) ((𝒱'.obj o).δ 0 f))
    rw [← op_comp]
    exact congrArg (fun g => 𝒱'.map g.op) (hom_zeroIndex_ext _ _)

end HigherCat.Bridge
