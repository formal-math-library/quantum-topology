/-
The algebras of the rows as maps into the rows, by evaluation at identities.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.FibreSquares
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.FullPartMonomorphism
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.NestedFibres
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.Segal
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.SliceLevels

/-!
# The values of algebras of the rows

Evaluation at the identity of `⟨k⟩` sends the maps over the base into a power by a trivial
fibration to the maps into the row over a given map to the nerve of pointed finite sets, and so
the algebras of a row by a homotopy monomorphism of cores of maps to the maps into the images of
the row at `(0, …, 0)`.

## Main definitions and results

* `HigherCat.Bridge.valueBase`, `HigherCat.Bridge.rowAlgValue`
* `HigherCat.Bridge.exists_rlp_overHom_value`
* `HigherCat.Bridge.isHomotopyPullback_diag_coreMap_rowAlgValue`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite Limits InfinityCat
open CartesianMonoidalCategory (fst snd lift)
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace HigherCat.Bridge

/-- The map to the nerve of pointed finite sets which the values of algebras lie over. -/
noncomputable abbrev valueBase {n : ℕ} (k : SegalGamma) (I : Fin n → SimplexCategory) :
    NDelta.over.{u} I ⟶ NFin.{u} :=
  NDelta.overProj.{u} I ≫ lift (SSet.const (gammaIdentity k)) (𝟙 _) ≫ InfinityCat.gammaBase.{u} n k

variable {m n : ℕ}

/-- Maps over the base into a power go by a trivial fibration to the maps over a given map to the
nerve of pointed finite sets. -/
theorem exists_rlp_overHom_value {V : SSet.{u}} {q : V ⟶ NFin.{u}}
    (hq : IsCoCartesianFibration q) (k : SegalGamma) (I : Fin n → SimplexCategory) :
    ∃ e : (overHom (NDelta.overProj.{u} I) (deltaPower.proj q n k) : SSet.{u}) ⟶
        (fibre (S := (ihom (NDelta.over.{u} I)).obj NFin.{u}) ((ihom (NDelta.over.{u} I)).map q)
          (homVertexEquiv _ NFin.{u} (valueBase k I)) : SSet.{u}),
      (MorphismProperty.monomorphisms SSet.{u}).rlp e ∧
        e ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫
          (ihom (NDelta.over.{u} I)).map ((deltaPower q n k).ι ≫ fst _ _ ≫
            evalAt (gammaIdentity k) V) := by
  let O := NDelta.over.{u} I
  let t := NDelta.overProj.{u} I
  let g : NDelta.{u} n ⟶ NFin.{u} :=
    lift (SSet.const (gammaIdentity k)) (𝟙 _) ≫ InfinityCat.gammaBase.{u} n k
  obtain ⟨a, ha₁, ha₂, ha⟩ := hq.exists_evaluation_trivialFibration
    (P := Under (FinPtd.ofGamma.{u}.obj k)) (g := InfinityCat.gammaBase.{u} n k) Under.mkIdInitial
    (IsPullback.of_hasPullback q g)
  have sq := (isPullback_fibre_toPoint ((ihom O).map (pullback.snd q g))
    (homVertexEquiv O _ t)).paste_horiz ((IsPullback.of_hasPullback q g).map (ihom O))
  have hv : (SSet.const (homVertexEquiv O _ t) : nerve (DeltaN.{u} 0) ⟶ _) ≫ (ihom O).map g =
      SSet.const (homVertexEquiv O _ (valueBase k I)) := by
    rw [SSet.const_comp]
    refine congrArg SSet.const ?_
    refine ((Equiv.symm_apply_eq _).1 ?_)
    rw [homVertexEquiv_symm_ihom_map, Equiv.symm_apply_apply]
  rw [hv] at sq
  let φ := sq.isoIsPullback _ _ (isPullback_fibre_toPoint ((ihom O).map q)
    (homVertexEquiv O _ (valueBase k I)))
  refine ⟨overHomMap t a ha₁ ≫ φ.hom,
    (MorphismProperty.cancel_right_of_respectsIso _ _ _).2 (rlp_overHomMap t a ha₁ ha), ?_⟩
  rw [Category.assoc, IsPullback.isoIsPullback_hom_fst]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (Subcomplex.lift_ι _ _)).trans
    ((Category.assoc _ _ _).trans (congrArg (Subcomplex.ι _ ≫ ·) ?_)))
  refine ((ihom O).map_comp _ _).symm.trans (congrArg _ (ha₂.trans ?_))
  refine ((comp_lift_const_uncurry (gammaIdentity k) _ (𝟙 _) ((deltaPower q n k).ι ≫ fst _ _) (𝟙 _)
    ?_).trans (Category.comp_id _)).symm.trans (Category.assoc _ _ _)
  rw [Category.comp_id, CategoryTheory.Functor.map_id]
  exact (Category.comp_id _).symm

variable {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}}

/-- The values of the maps over the base into the images of the row at `(0, …, 0)`. -/
noncomputable abbrev valueHom (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}) (k : SegalGamma)
    (I : Fin n → SimplexCategory) (l : Fin m → SimplexCategory) :
    ((ihom (NDelta.over.{u} I)).obj ((imageRow 𝒱).obj (op l))).Subcomplex :=
  fibre (S := (ihom (NDelta.over.{u} I)).obj NFin.{u})
    ((ihom (NDelta.over.{u} I)).map
      ((imageRowProj π).app (op l) : (imageRow 𝒱).obj (op l) ⟶ NFin.{u}))
    (homVertexEquiv _ NFin.{u} (valueBase k I))

/-- The map of values given by a map of rows. -/
noncomputable abbrev rowValueMap (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}) (k : SegalGamma)
    (I : Fin n → SimplexCategory) {l l' : Fin m → SimplexCategory} (w : l ⟶ l') :
    (valueHom π k I l' : SSet.{u}) ⟶ (valueHom π k I l : SSet.{u}) :=
  fibreOverMap ((ihom (NDelta.over.{u} I)).map ((imageRow 𝒱).map w.op))
    (ihom_map_comp_eq _ _ (imageRow_map_proj π w)) _

/-- The values inside the rows. -/
noncomputable abbrev valueIncl (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}) (k : SegalGamma)
    (I : Fin n → SimplexCategory) (l : Fin m → SimplexCategory) :
    (valueHom π k I l : SSet.{u}) ⟶ (ihom (NDelta.over.{u} I)).obj (𝒱.obj (op l)) :=
  (valueHom π k I l).ι ≫ (ihom _).map ((imageRowIncl 𝒱).app (op l))

instance (k : SegalGamma) (I : Fin n → SimplexCategory) (l : Fin m → SimplexCategory) :
    Mono (valueIncl π k I l) :=
  have : Mono ((imageRowIncl 𝒱).app (op l)) :=
    inferInstanceAs (Mono (InfinityCat.fullSubcomplex _ (imageObjects 𝒱 (op l))).ι)
  mono_comp _ _

/-- The maps of values, inside the rows. -/
theorem valueMap_incl (k : SegalGamma) (I : Fin n → SimplexCategory)
    {l l' : Fin m → SimplexCategory} (w : l ⟶ l') :
    rowValueMap π k I w ≫ valueIncl π k I l =
      valueIncl π k I l' ≫ (ihom (NDelta.over.{u} I)).map (𝒱.map w.op) := by
  rw [fibreOverMap_ι_assoc, Category.assoc, ← CategoryTheory.Functor.map_comp,
    ← CategoryTheory.Functor.map_comp, (imageRowIncl 𝒱).naturality]

/-- A simplex of maps into a simplicial set has values in a full simplicial subset if all its
vertices do. -/
theorem mem_range_ihom_map_fullSubcomplex {O B : SSet.{u}} (P : Set (B _⦋0⦌))
    {Δ : SimplexCategoryᵒᵖ} (z : ((ihom O).obj B).obj Δ)
    (hv : ∀ v : ⦋0⦌ ⟶ Δ.unop, ((ihom O).obj B).map v.op z ∈
      (Subcomplex.range ((ihom O).map (InfinityCat.fullSubcomplex B P).ι)).obj _) :
    z ∈ (Subcomplex.range ((ihom O).map (InfinityCat.fullSubcomplex B P).ι)).obj Δ := by
  refine mem_range_ihom_map_ι (InfinityCat.fullSubcomplex B P) ⊤ (fun _ b _ h v => ?_) z
    ⟨((ihom O).map (Subcomplex.topIso B).inv).app Δ z, ?_⟩ hv
  · have h' := h v (𝟙 _)
    rwa [op_id, Functor.map_id_apply] at h'
  · rw [ihom_map_app_app, show (Subcomplex.topIso B).inv ≫ (⊤ : B.Subcomplex).ι = 𝟙 _ from rfl,
      CategoryTheory.Functor.map_id]
    rfl

section Algebras

variable (k : SegalGamma) (I : Fin n → SimplexCategory)

/-- The values of the algebras of a row lie in the images of the row at `(0, …, 0)`, over the
base. -/
theorem range_rowAlg_value_le (l : Fin m → SimplexCategory) :
    Subcomplex.range (((rowAlg π n k I l).ι ≫ rowIncl π n k I l) ≫
        (ihom (NDelta.over.{u} I)).map (rowEval (n := n) 𝒱 k l)) ≤
      Subcomplex.range (valueIncl π k I l) := by
  rintro Δ _ ⟨x, rfl⟩
  let O := NDelta.over.{u} I
  let φ := ((rowAlg π n k I l).ι ≫ rowIncl π n k I l) ≫ (ihom O).map (rowEval (n := n) 𝒱 k l)
  have hv : ∀ v : ⦋0⦌ ⟶ Δ.unop, ((ihom O).obj (𝒱.obj (op l))).map v.op (φ.app Δ x) ∈
      (Subcomplex.range ((ihom O).map
        (InfinityCat.fullSubcomplex _ (imageObjects 𝒱 (op l))).ι)).obj _ := fun v => by
    rw [← NatTrans.naturality_apply]
    obtain ⟨c, hc⟩ := exists_compositeAlg_of_rowAlg ((rowAlg π n k I l : SSet.{u}).map v.op x)
    have hle : Subcomplex.range (𝒱.map (toZero l).op) ≤
        InfinityCat.fullSubcomplex _ (imageObjects 𝒱 (op l)) :=
      range_le_fullSubcomplex _ fun a => ⟨a, rfl⟩
    refine ⟨((ihom O).map (Subcomplex.lift _ hle)).app _ (((ihom O).map
      (rowEval (n := n) 𝒱 k (zeroIndex m))).app _ ((rowIncl π n k I (zeroIndex m)).app _ c.1)), ?_⟩
    rw [ihom_map_app_app, Subcomplex.lift_ι]
    refine Eq.trans ?_ (congrArg (((ihom O).map (rowEval (n := n) 𝒱 k l)).app _) hc.symm)
    rw [ihom_map_app_app _ (rowDegeneracy 𝒱 n k l), rowEval_naturality, ← ihom_map_app_app]
  obtain ⟨w, hw⟩ := mem_range_ihom_map_fullSubcomplex (imageObjects 𝒱 (op l)) (φ.app Δ x) hv
  refine ⟨⟨w, ?_⟩, hw⟩
  have hbase : (deltaPower (π.app (op l)) n k).ι ≫ rowEval (n := n) 𝒱 k l ≫
      (π.app (op l) : 𝒱.obj (op l) ⟶ NFin.{u}) = deltaPower.proj (π.app (op l)) n k ≫
        lift (SSet.const (gammaIdentity k)) (𝟙 _) ≫ InfinityCat.gammaBase.{u} n k := by
    rw [rowEval, Category.assoc, ← evalAt_naturality]
    refine (deltaPower_ι_fst_comp_assoc (π.app (op l)) n k _).trans ?_
    rw [deltaPower.proj, Category.assoc]
    refine congrArg (fun φ => Subcomplex.ι _ ≫ snd _ _ ≫ φ) ?_
    exact ((comp_lift_const_uncurry (gammaIdentity k) _ (𝟙 _)
      (MonoidalClosed.curry (InfinityCat.gammaBase.{u} n k)) (𝟙 _)
        (by rw [Category.comp_id, CategoryTheory.Functor.map_id, Category.comp_id])).trans
      (Category.comp_id _)).trans
        (congrArg (lift _ (𝟙 _) ≫ ·) (MonoidalClosed.uncurry_curry _))
  have h : ((ihom O).map (π.app (op l) : 𝒱.obj (op l) ⟶ NFin.{u})).app Δ (φ.app Δ x) ∈
      (Subcomplex.ofSimplex (homVertexEquiv O NFin.{u} (valueBase k I))).obj Δ := by
    have hx := rowAlg_le_rowHom π k I l _ x.2
    show ((ihom O).map _).app Δ (((ihom O).map _).app Δ (((ihom O).map _).app Δ x.1)) ∈ _
    rw [ihom_map_app_app, ihom_map_app_app, hbase, ← ihom_map_app_app]
    have hle : (Subcomplex.ofSimplex (homVertexEquiv O _ (NDelta.overProj.{u} I))).image
        ((ihom O).map (lift (SSet.const (gammaIdentity k)) (𝟙 _) ≫ InfinityCat.gammaBase.{u} n k)) ≤
          Subcomplex.ofSimplex (homVertexEquiv O NFin.{u} (valueBase k I)) := by
      rw [Subcomplex.image_ofSimplex]
      refine le_of_eq (congrArg Subcomplex.ofSimplex ((Equiv.symm_apply_eq _).1 ?_))
      rw [homVertexEquiv_symm_ihom_map, Equiv.symm_apply_apply]
    exact hle _ ⟨_, hx, rfl⟩
  rw [show φ.app Δ x = ((ihom O).map _).app Δ w from hw.symm, ihom_map_app_app] at h
  exact h

/-- The values of the algebras of a row. -/
noncomputable def rowAlgValue (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}) (k : SegalGamma)
    (I : Fin n → SimplexCategory) (l : Fin m → SimplexCategory) :
    (rowAlg π n k I l : SSet.{u}) ⟶ (valueHom π k I l : SSet.{u}) :=
  Subcomplex.lift _ (range_rowAlg_value_le k I l) ≫ inv (Subcomplex.toRange (valueIncl π k I l))

/-- The values of the algebras of a row, inside the rows. -/
theorem rowAlgValue_incl (l : Fin m → SimplexCategory) :
    rowAlgValue π k I l ≫ valueIncl π k I l =
      ((rowAlg π n k I l).ι ≫ rowIncl π n k I l) ≫
        (ihom (NDelta.over.{u} I)).map (rowEval (n := n) 𝒱 k l) := by
  have h : inv (Subcomplex.toRange (valueIncl π k I l)) ≫ valueIncl π k I l =
      (Subcomplex.range (valueIncl π k I l)).ι := by
    rw [IsIso.inv_comp_eq, Subcomplex.toRange_ι]
  rw [rowAlgValue, Category.assoc, h]
  exact Subcomplex.lift_ι _ _

/-- The algebras of a row inside all maps. -/
noncomputable abbrev rowAlgIncl (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}) (k : SegalGamma)
    (I : Fin n → SimplexCategory) (l : Fin m → SimplexCategory) :
    (rowAlg π n k I l : SSet.{u}) ⟶ (ihom (NDelta.over.{u} I)).obj (rowBase 𝒱 n k l) :=
  (rowAlg π n k I l).ι ≫ rowIncl π n k I l

variable (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l))
  (hdeg : ∀ (l : Fin m → SimplexCategory) (e : (𝒱.obj (op (zeroIndex m))) _⦋1⦌),
    IsCoCartesianEdge (π.app (op (zeroIndex m))) e →
      IsCoCartesianEdge (π.app (op l)) ((𝒱.map (toZero l).op).app _ e))
  {l l' : Fin m → SimplexCategory}

include hπ hdeg in
/-- The maps of rows send algebras to algebras. -/
theorem range_rowAlgShift_le (w : l ⟶ l') :
    Subcomplex.range (rowAlgIncl π k I l' ≫ (ihom (NDelta.over.{u} I)).map
        ((ihom (gammaUnder.{u}.obj (op k))).map (𝒱.map w.op) ▷ NDelta.{u} n)) ≤
      Subcomplex.range (rowAlgIncl π k I l) := by
  rw [Subcomplex.range_comp, Subcomplex.range_comp (rowAlg π n k I l').ι,
    Subcomplex.range_comp (rowAlg π n k I l).ι]
  simp only [Subfunctor.range_ι]
  exact image_rowImage_row_le hπ hdeg k I w

/-- The map of algebras given by a map of rows. -/
noncomputable def rowAlgShift (w : l ⟶ l') :
    (rowAlg π n k I l' : SSet.{u}) ⟶ (rowAlg π n k I l : SSet.{u}) :=
  Subcomplex.lift _ (range_rowAlgShift_le k I hπ hdeg w) ≫
    inv (Subcomplex.toRange (rowAlgIncl π k I l))

/-- The maps of algebras, inside all maps. -/
theorem rowAlgShift_incl (w : l ⟶ l') :
    rowAlgShift k I hπ hdeg w ≫ rowAlgIncl π k I l =
      rowAlgIncl π k I l' ≫ (ihom (NDelta.over.{u} I)).map
        ((ihom (gammaUnder.{u}.obj (op k))).map (𝒱.map w.op) ▷ NDelta.{u} n) := by
  have h : inv (Subcomplex.toRange (rowAlgIncl π k I l)) ≫ rowAlgIncl π k I l =
      (Subcomplex.range (rowAlgIncl π k I l)).ι := by
    rw [IsIso.inv_comp_eq, Subcomplex.toRange_ι]
  rw [rowAlgShift, Category.assoc, h]
  exact Subcomplex.lift_ι _ _

/-- The values are natural in the row. -/
theorem rowAlgShift_value (w : l ⟶ l') :
    rowAlgShift k I hπ hdeg w ≫ rowAlgValue π k I l =
      rowAlgValue π k I l' ≫ rowValueMap π k I w := by
  refine (cancel_mono (valueIncl π k I l)).1 ?_
  rw [Category.assoc, Category.assoc, rowAlgValue_incl, valueMap_incl]
  refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (rowAlgValue_incl (π := π) k I l'))).symm
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (rowAlgShift_incl k I hπ hdeg w)).trans ?_)
  simp only [Category.assoc, ← CategoryTheory.Functor.map_comp, rowEval_naturality]

end Algebras

end HigherCat.Bridge
