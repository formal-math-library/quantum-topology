/-
Completeness of the composite algebras in the rows of a bicategory.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Rows.InvertibleArrows
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Rows.UpleSegal
import Canon.Lemmas.Checks.InfinityCat.Proofs.ClassifyingDiagram

/-!
# Completeness of the composite algebras in the rows of a bicategory

Composite algebras in the rows of a symmetric monoidal bicategory are complete in the direction of
the maps of algebras and in that of the rows: algebras which are equivalent up to invertible 2-cells
are joined by paths.

## Main definitions and results

* `ComparisonTheorems.TCPresentation.rowOvers`: the maps into the rows over a map to the pointed finite
  sets.
* `ComparisonTheorems.TCPresentation.isCompleteSegalSpace_rowAlgs`: the directions of the rows.
* `ComparisonTheorems.TCPresentation.satisfiesCSS_of_isAlgRows_rows`: the rows of a bicategory.
-/

open CategoryTheory Limits Simplicial SSet Opposite MonoidalCategory HomotopicalAlgebra
open SSet.modelCategoryQuillen HigherCat HigherCat.Bridge
open InfinityCat hiding sliceFunctor

universe w v u

namespace ComparisonTheorems.TCPresentation

/-- The cores of the maps out of `J` into the maps out of `O` are those of the maps out of
`O ⊗ J`. -/
noncomputable def coreMapsTensorIso (O J : SSet.{u}) : ihom O ⋙ coreMaps J ≅ coreMaps (O ⊗ J) :=
  NatIso.ofComponents (fun V =>
    { hom := InfinityCat.coreMap ((ihomTensorIso O J).hom.app V)
      inv := InfinityCat.coreMap ((ihomTensorIso O J).inv.app V)
      hom_inv_id := (InfinityCat.coreMap_comp _ _).symm.trans
        ((congrArg InfinityCat.coreMap ((ihomTensorIso O J).hom_inv_id_app V)).trans
          (InfinityCat.coreMap_id _))
      inv_hom_id := (InfinityCat.coreMap_comp _ _).symm.trans
        ((congrArg InfinityCat.coreMap ((ihomTensorIso O J).inv_hom_id_app V)).trans
          (InfinityCat.coreMap_id _)) })
    fun f => (InfinityCat.coreMap_comp _ _).symm.trans
      ((congrArg InfinityCat.coreMap ((ihomTensorIso O J).hom.naturality f)).trans
        (InfinityCat.coreMap_comp _ _))

section Fibres

variable {D : Type u} [Category.{0} D] {X Y : SSet.{u}} {p : X ⟶ nerve D} {q : Y ⟶ nerve D}
  (hp : IsCoCartesianFibration p) (hq : IsCoCartesianFibration q) {a : X ⟶ Y} (ha : a ≫ q = p)

include hp in
/-- Composition with a coCartesian fibration is a fibration of the cores of the maps into the maps
out of `O`. -/
theorem fibration_coreMap_ihom_ihom_map (O J : SSet.{u}) :
    Fibration (InfinityCat.coreMap ((ihom J).map ((ihom O).map p))) := by
  have := hp.1
  have := quasicategory_of_innerFibration p
  have : Fibration ((coreMaps (O ⊗ J)).map p) :=
    InfinityCat.fibration_coreMap_ihom_map p hp.exists_lift_equivalence (O ⊗ J)
  change Fibration ((ihom O ⋙ coreMaps J).map p)
  rw [← NatIso.naturality_2 (coreMapsTensorIso O J) p]
  infer_instance

include hp hq in
/-- The maps over a given map to the base, among all maps. -/
theorem isHomotopyPullback_coreMap_fibreOverMap_ι (O J : SSet.{u}) (t : O ⟶ nerve D) :
    IsHomotopyPullback
      (InfinityCat.coreMap ((ihom J).map (fibreOverMap ((ihom O).map a) (ihom_map_comp_eq O a ha)
        (homVertexEquiv O _ t))))
      (InfinityCat.coreMap ((ihom J).map (fibre ((ihom O).map p) (homVertexEquiv O _ t)).ι))
      (InfinityCat.coreMap ((ihom J).map (fibre ((ihom O).map q) (homVertexEquiv O _ t)).ι))
      (InfinityCat.coreMap ((ihom J).map ((ihom O).map a))) := by
  have := hp.1
  have := hq.1
  have := quasicategory_of_innerFibration p
  have := quasicategory_of_innerFibration q
  have := fun Q : SSet.{u} => fun [Quasicategory Q] => InfinityCat.kanComplex_core ((ihom J).obj Q)
  have := fibration_coreMap_ihom_ihom_map hp O J
  have := fibration_coreMap_ihom_ihom_map hq O J
  have pb : ∀ {V : SSet.{u}} [Quasicategory V] (p : V ⟶ nerve D) [InnerFibration p]
      [Fibration (InfinityCat.coreMap ((ihom J).map ((ihom O).map p)))],
      IsPullback
        (InfinityCat.coreMap ((ihom J).map (fibre ((ihom O).map p) (homVertexEquiv O _ t)).ι))
        (InfinityCat.coreMap ((ihom J).map (toNervePoint _)))
        (InfinityCat.coreMap ((ihom J).map ((ihom O).map p)))
        (InfinityCat.coreMap ((ihom J).map (SSet.const (homVertexEquiv O _ t)))) := fun p =>
    (InfinityCat.isPullback_coreMap ((isPullback_fibre_toPoint _ _).flip.map (ihom J))).flip
  refine isHomotopyPullback_map_isPullback (pb p) (pb q) ?_ ?_ ?_
  all_goals simp only [← InfinityCat.coreMap_comp, ← Functor.map_comp, ha, fibreOverMap_ι]
  rfl

end Fibres

section Algebras

variable {m n : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}} (k : SegalGamma) (I : Fin n → SimplexCategory)

/-- The maps into the rows over a given map to the pointed finite sets. -/
noncomputable def rowOvers (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}) (k : SegalGamma)
    (I : Fin n → SimplexCategory) : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u} where
  obj l := (fibre (S := (ihom (NDelta.over.{u} I)).obj NFin.{u})
    ((ihom (NDelta.over.{u} I)).map (π.app l : 𝒱.obj l ⟶ NFin.{u}))
    (homVertexEquiv _ NFin.{u} (valueBase k I)) : SSet.{u})
  map f := fibreOverMap ((ihom (NDelta.over.{u} I)).map (𝒱.map f))
    (ihom_map_comp_eq _ _ ((π.naturality f).trans (Category.comp_id _))) _
  map_id l := (cancel_mono (Subcomplex.ι _)).1 (by simp)
  map_comp f g := (cancel_mono (Subcomplex.ι _)).1 (by simp)

/-- The maps over a given map to the pointed finite sets, among all maps into the rows. -/
noncomputable def rowOversι (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}) (k : SegalGamma)
    (I : Fin n → SimplexCategory) : rowOvers π k I ⟶ 𝒱 ⋙ ihom (NDelta.over.{u} I) where
  app _ := Subcomplex.ι _
  naturality _ _ f := fibreOverMap_ι _
    (ihom_map_comp_eq _ _ ((π.naturality f).trans (Category.comp_id _))) _

variable (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l))
  (hdeg : ∀ (l : Fin m → SimplexCategory) (e : (𝒱.obj (op (zeroIndex m))) _⦋1⦌),
    IsCoCartesianEdge (π.app (op (zeroIndex m))) e →
      IsCoCartesianEdge (π.app (op l)) ((𝒱.map (toZero l).op).app _ e))

/-- The values of the algebras of the rows. -/
noncomputable def rowAlgsValue : rowAlgs k I hπ hdeg ⟶ rowOvers π k I where
  app l := rowAlgValue π k I l.unop ≫ valueInto π k I l.unop
  naturality l l' f := by
    change rowAlgShift k I hπ hdeg f.unop ≫ rowAlgValue π k I l'.unop ≫ valueInto π k I l'.unop =
      (rowAlgValue π k I l.unop ≫ valueInto π k I l.unop) ≫ fibreOverMap _
        (ihom_map_comp_eq _ _ ((π.naturality f).trans (Category.comp_id _))) _
    refine (cancel_mono (Subcomplex.ι _)).1 ?_
    simp only [Category.assoc, fibreOverMap_ι, valueInto_ι]
    rw [← Category.assoc, rowAlgShift_value, Category.assoc, valueMap_incl, ← valueInto_ι,
      Category.assoc]
    rfl

include hπ in
/-- The values of the algebras of a row are a homotopy monomorphism of cores of maps. -/
theorem isHomotopyPullback_diag_coreMap_rowAlgsValue (l : Fin m → SimplexCategory) (J : SSet.{u}) :
    IsHomotopyPullback (𝟙 _) (𝟙 _)
      (InfinityCat.coreMap ((ihom J).map (rowAlgValue π k I l ≫ valueInto π k I l)))
      (InfinityCat.coreMap ((ihom J).map (rowAlgValue π k I l ≫ valueInto π k I l))) := by
  have := quasicategory_valueHom hπ (k := k) (I := I) (l := l)
  have := quasicategory_rowAlg (n := n) hπ k I l
  have := (hπ (op l)).1.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have := quasicategory_of_innerFibration (Y := NFin.{u}) (π.app (op l) : 𝒱.obj (op l) ⟶ NFin.{u})
  have := fun (Q : SSet.{u}) [Quasicategory Q] =>
    SSet.kanComplex_core_of_quasicategory ((ihom J).obj Q)
  have h := isHomotopyPullback_diag_comp (isHomotopyPullback_diag_coreMap_rowAlgValue hπ J)
    (isHomotopyPullback_diag_core_of_full (valueInto π k I l) isFullImage_valueInto J)
  rw [← SSet.coreMap_comp, ← Functor.map_comp, ← SSet.coreMap_id] at h
  have h' := (isHomotopyPullback_coreMap_iff_sset rfl).2 h
  rwa [InfinityCat.coreMap_id] at h'

include hπ in
/-- A direction of the rows in which the algebras form a Segal space and the chains of the rows a
complete Segal space is complete. -/
theorem isCompleteSegalSpace_rowAlgs {s : SimplexCategory ⥤ (Fin m → SimplexCategory)}
    {J : SSet.{u}} (hT : IsSegalSpace (s.op ⋙ rowAlgs k I hπ hdeg ⋙ coreMaps J))
    (hE : IsCompleteSegalSpace (s.op ⋙ 𝒱 ⋙ coreMaps (NDelta.over.{u} I ⊗ J))) :
    IsCompleteSegalSpace (s.op ⋙ rowAlgs k I hπ hdeg ⋙ coreMaps J) := by
  have hK : ∀ l : Fin m → SimplexCategory,
      SSet.KanComplex ((rowOvers π k I ⋙ coreMaps J).obj (op l)) := fun l => by
    have := (hπ (op l)).1.1
    have : Quasicategory ((rowOvers π k I).obj (op l)) := quasicategory_fibre _ _
    exact InfinityCat.kanComplex_core ((ihom J).obj ((rowOvers π k I).obj (op l)))
  have : SSet.KanComplex ((s.op ⋙ rowOvers π k I ⋙ coreMaps J) _⦋0⦌) := hK (s.obj ⦋0⦌)
  have : SSet.KanComplex ((s.op ⋙ rowOvers π k I ⋙ coreMaps J) _⦋1⦌) := hK (s.obj ⦋1⦌)
  exact isCompleteSegalSpace_of_square hT (hE.of_iso (Functor.isoWhiskerLeft (s.op ⋙ 𝒱)
      (coreMapsTensorIso (NDelta.over.{u} I) J)).symm)
    (Functor.whiskerLeft s.op (Functor.whiskerRight (rowAlgsValue k I hπ hdeg) (coreMaps J)))
    (Functor.whiskerLeft s.op (Functor.whiskerRight (rowOversι π k I) (coreMaps J)))
    (isHomotopyPullback_diag_coreMap_rowAlgsValue k I hπ (s.obj ⦋0⦌) J)
    (isHomotopyPullback_diag_coreMap_rowAlgsValue k I hπ (s.obj ⦋1⦌) J)
    (isHomotopyPullback_coreMap_fibreOverMap_ι (hπ (op (s.obj ⦋0⦌))).1 (hπ (op (s.obj ⦋1⦌))).1
      ((π.naturality (s.map (SimplexCategory.σ 0)).op).trans (Category.comp_id _)) _ J
      (valueBase k I))

end Algebras

/-- Composite algebras in the rows of a bicategory are complete in the direction of the maps of
algebras and in that of the rows, if the rows are symmetric monoidal and compatible with geometric
realizations. -/
theorem satisfiesCSS_of_isAlgRows_rows {B : Type u} [Bicategory.{w, v} B]
    {π : rows B ⟶ (Functor.const _).obj NFin.{max u v w}} {n : ℕ} (hn : 1 ≤ n)
    (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l))
    (hdeg : ∀ (l : Fin 1 → SimplexCategory) (e : ((rows B).obj (op (zeroIndex 1))) _⦋1⦌),
      IsCoCartesianEdge (π.app (op (zeroIndex 1))) e →
        IsCoCartesianEdge (π.app (op l)) (((rows B).map (toZero l).op).app _ e))
    (hc : IsCompatibleRows (nerve (DeltaCat.{max u v w} 1)ᵒᵖ) π)
    {Y : SegalGamma ⥤ NUpleSimplicialSpace.{max u v w} (n + 1 + 1)} (hY : IsAlgRows π n Y)
    (k : SegalGamma) {i : Fin (n + 1 + 1)} (hi : n ≤ i) : SatisfiesCSS (Y.obj k) i := by
  have := hπ (op (zeroIndex 1))
  have hgood : ∀ (D : SSet.{max u v w}) (r : D ⟶ NDelta.{max u v w} 1),
      IsDeltaOfSymmetric (π.app (op (zeroIndex 1))) r → HasGoodRelativeTensorProducts r :=
    fun _ _ hr => hasGoodRelativeTensorProducts_of_isDeltaOfSymmetric hc.1 hr
  intro K
  induction i using Fin.addCases with
  | left i =>
    obtain rfl : i = Fin.last n := Fin.ext (le_antisymm (Nat.le_of_lt_succ i.2) hi)
    have := quasicategory_rowAlg (n := n) hπ k
    exact (nonempty_slice_castAdd_last_iso hπ hdeg hn hgood hY k _).elim fun e =>
      (Checks.ClassifyingDiagram.isCompleteSegalSpace _).of_iso e.symm
  | right i =>
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain ⟨e⟩ := nonempty_slice_natAdd_iso hπ hdeg hn hgood hY k 0 (zeroAfter (Fin.natAdd _ 0) K)
    have hE : ∀ (l : Fin 1 → SimplexCategory) (L : SSet.{max u v w}),
        IsCompleteSegalSpace ((sliceFunctor 0 l).op ⋙ rows B ⋙ coreMaps L) := fun _ L =>
      isCompleteSegalSpace_chainSpaces B L
    exact (isCompleteSegalSpace_rowAlgs k _ hπ hdeg
      ((isNUpleSegal_of_isAlgRows_rows hn hπ hdeg hc hY k _ _).of_iso e) (hE _ _)).of_iso e.symm

end ComparisonTheorems.TCPresentation
