import Canon.DerivedGeometry.ClassifyingMap
import Canon.LanglandsStatement.SatakeFunctor.RepresentationSheaf
import Canon.LanglandsStatement.SatakeFunctor.RepresentationSheaf.ModuleDiagram.Sanity
import Canon.LanglandsStatement.SatakeFunctor.RepresentationSheaf.PowerRepresentation.Sanity
import Canon.LanglandsStatement.SatakeFunctor.RepresentationSheaf.TorsorFrame.Sanity
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.Stackification
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ClassifyingPairs
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.LanglandsTheory.RepresentationExistence.Criterion
import Canon.Lemmas.LanglandsTheory.RepresentationExistence.StackSheaf
import Canon.Lemmas.LanglandsTheory.RepresentationSheaf.Determined
import Canon.Lemmas.LanglandsTheory.RepresentationSheaf.FreeSheaf
import Canon.Lemmas.LanglandsTheory.RepresentationSheaf.StructureSheaf

/-!
# Tests for the sheaves of representations

* A map of trivial torsors takes `r ⊗ v` to `g (f r ⊗ v)`, on a character to `f r · g(x) ⊗ v`.
* **Restriction**: for the map of classifying prestacks of a homomorphism of groups, followed by the
  given map, the sheaf of a representation is that of its restriction.  So pulling back to the
  point forgets the action.
* The structure sheaf is the sheaf of the trivial line for every map, and of no representation
  of another rank or with a point that moves a vector, so of no nonzero weight of the
  multiplicative group, and of no zero representation.
* The free sheaf of rank two is the sheaf of the plane with trivial action, and the structure
  sheaf is not.
* On the classifying stack every representation has exactly one sheaf, up to equivalence, and a
  sheaf determines its representation: for each weight of the multiplicative group some sheaf has
  this weight alone, and a sheaf of the weight one is not that for another map to the same prestack.
* Whether a sheaf is that of a representation can be read off along every lift of the torsors over
  the resolutions of their algebras, and from the classes of its vectors at frames.
-/

namespace LanglandsStatement.RepresentationSheafSanity

universe u

open CategoryTheory Simplicial Opposite SimplicialCategory MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry CommDGAlgCat InfinityCat SSet
  UnitTupleClasses
open scoped TensorProduct

noncomputable section

section Modules

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {n : ℕ}

/-- The modules map by the maps of algebras. -/
theorem modules_map_algHom (V : PowerRepresentation k H n) {o o' : PowerTorsor k H n} (m : o ⟶ o') :
    (V.modules.map m).algHom = ((degreeZeroAlgebras k).map m.base).hom :=
  rfl

/-- The modules map by the maps `R ⊗ V ⟶ R' ⊗ V`. -/
theorem modules_map_apply (V : PowerRepresentation k H n) {o o' : PowerTorsor k H n} (m : o ⟶ o')
    (x : o.base ⊗[k] V.carrier) : (V.modules.map m).apply x = V.moduleMap m x :=
  rfl

/-- The map of modules is that of frames on the vectors of the representation. -/
theorem moduleMap_one_tmul (V : PowerRepresentation k H n) {o o' : PowerTorsor k H n} (m : o ⟶ o')
    (v : V.carrier) : V.moduleMap m (1 ⊗ₜ[k] v) = V.frameChange m v := by
  change V.action o'.base m.elem (m.base.hom 1 ⊗ₜ[k] v) = V.action o'.base m.elem (1 ⊗ₜ[k] v)
  rw [map_one]

/-- On a character the map of modules is that of algebras times the value of the element. -/
theorem moduleMap_character (x : Fin n → H) (hx : ∀ i, IsGroupLikeElem k (x i))
    {o o' : PowerTorsor k H n} (m : o ⟶ o') (r : o.base) :
    (characterRepresentation x hx).moduleMap m (r ⊗ₜ[k] (1 : k)) =
      (m.base.hom r * ∏ i, (m.elem i).1.ofConv (x i)) ⊗ₜ[k] (1 : k) :=
  action_character x hx _ _ _ 1

end Modules

section Restriction

variable {k : Type u} [Field k] {H H' : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {n : ℕ} (π : H →ₐc[k] H')

/-- The powers of a homomorphism of groups that is given on functions. -/
def powerHom : powerGroup k H' n ⟶ powerGroup k H n where
  app R := GrpCat.ofHom ((pointsPrecomp π R).compLeft (Fin n))

/-- The trivial torsors along a homomorphism of groups. -/
abbrev powerTorsors : PowerTorsor k H' n ⥤ PowerTorsor k H n :=
  (ClassicalPrestack.classifyingHom (powerHom π)).toFunctor

/-- The map of classifying prestacks of a homomorphism of groups. -/
def powerMap : powerClassifying k H' n ⟶ powerClassifying k H n :=
  ClassicalPrestack.animatedPointsMap (ClassicalPrestack.classifyingHom (powerHom π))

variable {V : PowerRepresentation k H n} {W : PowerRepresentation k H' n}
  (θ : V.carrier ≃ₗ[k] W.carrier)

/-- The modules of `V` and `W` over the same algebra. -/
def modulesMap (o : PowerTorsor k H' n) :
    V.modules.obj ((powerTorsors π).obj o) ⟶ W.modules.obj o :=
  DGModuleOver.homMk (𝟙 _) (θ.toLinearMap.lTensor o.base).toAddMonoidHom
    (fun a x => (θ.toLinearMap.baseChange o.base).map_smul a x)
    (fun {d x} hx => by
      rcases eq_or_ne d 0 with rfl | hd
      · exact DGModule.mem_zeroDeg_zero _ _
      · obtain rfl : x = 0 := DGModule.eq_zero_of_mem_zeroDeg _ hd hx
        exact (map_zero (θ.toLinearMap.lTensor o.base)).symm ▸ zero_mem _)
    fun _ => map_zero _

/-- **Restriction**: if the points of the one group act on `W` as their images in the other act on
`V`, then the sheaf of `V` is that of `W`, for the map of classifying prestacks followed by the
given one. -/
theorem isRepresentationSheaf_restrict [Algebra ℚ k] {Y : Prestack k}
    {η : powerClassifying k H n ⟶ Y.obj} {E : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hθ : ∀ (R : CommAlgCat.{u} k) (g : Fin n → HopfAlgebra.Points k H' R) (v : V.carrier),
      θ.toLinearMap.lTensor R (V.action R (fun i => pointsPrecomp π R (g i)) (1 ⊗ₜ v)) =
        W.action R g (1 ⊗ₜ θ v))
    (h : IsRepresentationSheaf η V E) : IsRepresentationSheaf (powerMap π ≫ η) W E := by
  obtain ⟨S, P, q, hS, hq, hP⟩ := h
  have hm : ∀ {o o' : PowerTorsor k H' n} (m : o ⟶ o'), θ.toLinearMap.lTensor o'.base ∘ₗ
      (V.moduleMap ((powerTorsors π).map m) : o.base ⊗[k] V.carrier →ₗ[k] o'.base ⊗[k] V.carrier) =
        W.moduleMap m ∘ₗ θ.toLinearMap.lTensor o.base := fun {o o'} m =>
    TensorProduct.ext' fun r v => by
      have h₁ (U : Type u) [AddCommGroup U] [Module k U] (w : U) :
          m.base.hom r ⊗ₜ[k] w = m.base.hom r • ((1 : o'.base) ⊗ₜ[k] w) := by
        simp [TensorProduct.smul_tmul']
      refine (congrArg (fun t => θ.toLinearMap.baseChange o'.base (V.action o'.base
        (fun i => pointsPrecomp π o'.base (m.elem i)) t)) (h₁ _ v)).trans
          (Eq.trans ?_ (congrArg (W.action o'.base m.elem) (h₁ _ (θ v))).symm)
      rw [map_smul, map_smul, map_smul]
      exact congrArg (m.base.hom r • ·) (hθ o'.base m.elem v)
  let q' : (powerTorsors π ⋙ P) ⋙ underlyingModules k ⟶ W.modules :=
    { app o := q.app ((powerTorsors π).obj o) ≫ modulesMap π θ o
      naturality {o o'} m := by
        have h := q.naturality ((powerTorsors π).map m)
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ modulesMap π θ o') h).trans
          ((Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)))
        refine congrArg (q.app _ ≫ ·) (DGModuleOver.hom_ext
          ((Category.comp_id _).trans (Category.id_comp _).symm) fun x => ?_)
        exact LinearMap.congr_fun (hm m) x }
  refine ⟨nerveMap (powerTorsors π) ≫ S, powerTorsors π ⋙ P, q', ?_, fun o => ⟨?_, ?_⟩, ?_⟩
  · exact hS.comp_left (nerveMap (powerTorsors π))
  · exact (hq ((powerTorsors π).obj o)).1
  · let t := modulesMap π θ o
    let M := (V.modules.obj ((powerTorsors π).obj o)).module.restrictScalars
      (q.app ((powerTorsors π).obj o)).algHom
    let N := (W.modules.obj o).module.restrictScalars (q'.app o).algHom
    let t' : M ⟶ N :=
      { toLinearMap :=
          { toFun := t.apply
            map_add' := t.apply_add
            map_smul' := fun a x => t.apply_smul _ x }
        map_mem := t.apply_mem
        map_d := t.apply_d }
    refine MorphismProperty.comp_mem _ (q.app ((powerTorsors π).obj o)).map t'
      (hq ((powerTorsors π).obj o)).2 (DGModule.quasiIsomorphisms_of_bijective
        (θ.lTensor o.base).bijective fun d y hy => ⟨(θ.lTensor o.base).symm y, ?_,
          (θ.lTensor o.base).apply_symm_apply y⟩)
    rcases eq_or_ne d 0 with rfl | hd
    · exact DGModule.mem_zeroDeg_zero _ _
    · obtain rfl : y = 0 := DGModule.eq_zero_of_mem_zeroDeg _ hd hy
      exact (map_zero (θ.lTensor o.base).symm).symm ▸ zero_mem _
  · rw [Category.assoc, ← ModuleDiagramSanity.nerveMap_comp]
    exact CatTransfer.areNaturallyEquivalentOver_comp_left (nerveMap (powerTorsors π)) hP

variable (k n) in
/-- A vector space as a representation of the trivial group. -/
def vectorSpace (U : Type u) [AddCommGroup U] [Module k U] [FiniteDimensional k U] :
    PowerRepresentation k k n where
  carrier := U
  coact _ := (TensorProduct.mk k U k).flip 1
  coassoc _ := LinearMap.ext fun v => by simp
  counit _ := LinearMap.ext fun v => by simp
  commute _ := LinearMap.ext fun v => by simp

/-- **The pullback to the point is the underlying vector space**. -/
theorem isRepresentationSheaf_vectorSpace [Algebra ℚ k] {Y : Prestack k}
    {η : powerClassifying k H n ⟶ Y.obj} {E : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (h : IsRepresentationSheaf η V E) :
    IsRepresentationSheaf (powerMap (Bialgebra.counitBialgHom k H) ≫ η)
      (vectorSpace k n V.carrier) E := by
  refine isRepresentationSheaf_restrict _ (W := vectorSpace k n V.carrier) (.refl k V.carrier)
    (fun R g v => ?_) h
  obtain rfl : g = 1 := funext fun i => (LanglandsTheory.PowerGroup.pointsEquiv k k R).injective
    (Subsingleton.elim _ _)
  have h₁ : (fun i => pointsPrecomp (Bialgebra.counitBialgHom k H) R
      ((1 : Fin n → HopfAlgebra.Points k k R) i)) = 1 := funext fun _ => map_one _
  rw [h₁, action_one, action_one]
  exact LinearMap.congr_fun (LinearMap.lTensor_id R V.carrier) _

/-- **Pullback**: if the pullback of `E` along a map of prestacks is the sheaf of `V`, then `E` is
that for the composite map. -/
theorem isRepresentationSheaf_of_underlyingPullback [Algebra ℚ k] {Y Z : Prestack k} (f : Z ⟶ Y)
    {η : powerClassifying k H n ⟶ Z.obj} {V : PowerRepresentation k H n}
    {E : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (h : IsRepresentationSheaf η V ((Prestack.underlyingPullback f).app _ E)) :
    IsRepresentationSheaf (η ≫ f.hom) V E := by
  obtain ⟨S, P, q, hS, hq, hP⟩ := h
  have hf : Prestack.dgPointsMap f ≫ Prestack.dgPoints.point Y =
      Prestack.dgPoints.point Z ≫ f.hom.left := by
    rw [Prestack.dgPointsMap, Prestack.dgPoints.point, Subcomplex.lift_ι_assoc, Category.assoc,
      whiskerRight_fst]
    rfl
  have hE : Prestack.sectionMap Z ((Prestack.underlyingPullback f).app _ E) =
      Prestack.dgPointsMap f ≫ Prestack.sectionMap Y E := by
    unfold Prestack.sectionMap
    rfl
  refine ⟨S ≫ Prestack.dgPointsMap f, P, q, ?_, hq, ?_⟩
  · exact (congrArg (AreNaturallyEquivalent (η.left ≫ f.hom.left)) ((Category.assoc _ _ _).trans
      ((congrArg (S ≫ ·) hf.symm).trans (Category.assoc _ _ _).symm))).mp (hS.comp_right f.hom.left)
  · exact (congrArg (AreNaturallyEquivalentOver (moduleFamilyProj k) · (semifreeDiagram P))
      ((congrArg (S ≫ ·) hE).trans (Category.assoc _ _ _).symm)).mp hP

end Restriction

section Line

variable {k : Type u} [Field k]

/-- **Example**: the structure sheaf is the sheaf of the trivial line, for every map. -/
theorem isRepresentationSheaf_structureSheaf [Algebra ℚ k] {H : Type u} [CommRing H]
    [HopfAlgebra k H] {n : ℕ} {Y : Prestack k} (η : powerClassifying k H n ⟶ Y.obj)
    (V : PowerRepresentation k H n) (c : V.carrier ≃ₗ[k] k)
    (hV : ∀ (R : CommAlgCat.{u} k) (g) (v : V.carrier), V.action R g (1 ⊗ₜ[k] v) = 1 ⊗ₜ[k] v) :
    IsRepresentationSheaf η V (Prestack.structureSheaf Y) := by
  have hs : Prestack.sectionMap Y (Prestack.structureSheaf Y) =
      Prestack.dgPoints.algebra Y ≫ unitSection k :=
    (InfinityCat.homVertexEquiv _ _).symm_apply_apply _
  have hval : ∀ y, ∃ R, tupleOf ((Prestack.sectionMap Y (Prestack.structureSheaf Y)).app _ y) =
      unitTuple R := fun y => ⟨_, (congrArg tupleOf (ConcreteCategory.congr_hom
        (NatTrans.congr_app hs _) y)).trans (tupleOf_unitSection _)⟩
  choose R hR using hval
  refine LanglandsTheory.isRepresentationSheaf_iff.2 ⟨fun y M hM j _ =>
      (unitMultiple M (R y) (hM.symm.trans (hR y)) j).comp c.toLinearMap.toAddMonoidHom,
    fun y M hM j e a v => by
      change unitMultiple _ _ _ _ (c (a • v)) = _ • unitMultiple _ _ _ _ (c v)
      rw [map_smul, smul_eq_mul, unitMultiple_mul], ?_, ?_, ?_⟩
  · intro y M hM j e b w hw
    obtain rfl : M = unitTuple (R y) := hM.symm.trans (hR y)
    refine isFreelyGenerated_of_isFrame _ (isFrame_unitCycle (R y) j)
      (c.finrank_eq.trans (Module.finrank_self k)) w (fun i => c (b i))
      (fun i h => b.ne_zero i (c.map_eq_zero_iff.1 h)) hw
  · intro y M hM j e e' m _ s _ v
    exact (scalarExtension_one_tmul _ _ _ (hV _ _ v)).symm
  · intro ε
    dsimp only
    intro hM hM' i j hij o e e' _ v x x' hx hx'
    exact single_sub_mem ((Prestack.dgPoints.algebra Y).app _ ε) _
      (ConcreteCategory.congr_hom (NatTrans.congr_app hs _) ε) (hM.symm.trans (hR _))
      (hM'.symm.trans (hR _)) i j hij (c v) x x' hx hx'

section NonExample

variable [Algebra ℚ k] {H : Type u} [CommRing H] [HopfAlgebra k H] {n : ℕ} {Y : Prestack k}
  (η : powerClassifying k H n ⟶ Y.obj)

/-- **Example**: the structure sheaf is the sheaf of the trivial character. -/
theorem isRepresentationSheaf_trivialCharacter :
    IsRepresentationSheaf η (characterRepresentation (k := k) (H := H) (n := n) (fun _ => 1)
      fun _ => .one) (Prestack.structureSheaf Y) :=
  isRepresentationSheaf_structureSheaf η _ (LinearEquiv.refl k k) fun R g v =>
    (action_character _ _ R g 1 v).trans (by simp; rfl)

/-- **Non-example**: a representation that is not of rank one does not have the structure sheaf as
its sheaf, whatever the map to the prestack. -/
theorem not_isRepresentationSheaf_of_finrank {V : PowerRepresentation k H n}
    (hV : Module.finrank k V.carrier ≠ 1) :
    ¬ IsRepresentationSheaf η V (Prestack.structureSheaf Y) :=
  mt (LanglandsTheory.StructureSheafClasses.finrank_eq_one η V) hV

/-- **Non-example**: nor does one with a point, over some algebra, that moves some vector: it does
not suffice that the rational points fix them all. -/
theorem not_isRepresentationSheaf_of_moved {V : PowerRepresentation k H n} {R : CommAlgCat.{u} k}
    {g : Fin n → HopfAlgebra.Points k H R} {v : V.carrier}
    (hv : V.action R g (1 ⊗ₜ[k] v) ≠ 1 ⊗ₜ[k] v) :
    ¬ IsRepresentationSheaf η V (Prestack.structureSheaf Y) :=
  fun h => hv (LanglandsTheory.StructureSheafClasses.action_eq η V h R g v)

/-- **Non-example**: the structure sheaf is the sheaf of no zero representation. -/
theorem not_isRepresentationSheaf_zero (V : PowerRepresentation k H n) [Subsingleton V.carrier] :
    ¬ IsRepresentationSheaf η V (Prestack.structureSheaf Y) :=
  not_isRepresentationSheaf_of_finrank η fun h => by
    rw [Module.finrank_zero_of_subsingleton] at h
    exact zero_ne_one h

end NonExample

end Line

open WithConv in
/-- **Non-example**: for a map from the classifying prestack of the multiplicative group over
the rationals the structure sheaf is not the sheaf of the character of weight one. -/
theorem not_isRepresentationSheaf_weight_one {Y : Prestack ℚ}
    (η : powerClassifying ℚ (AddMonoidAlgebra ℚ ℤ) 1 ⟶ Y.obj) :
    ¬ IsRepresentationSheaf η
      (characterRepresentation (fun _ => AddMonoidAlgebra.single 1 1) fun _ =>
        ⟨by simp, by simp⟩) (Prestack.structureSheaf Y) := by
  intro h
  let p : HopfAlgebra.Points ℚ (AddMonoidAlgebra ℚ ℤ) ℚ := HopfAlgebra.Points.ofAlgHom ℚ _
    (AddMonoidAlgebra.lift ℚ ℚ ℤ
      ((Units.coeHom ℚ).comp (zpowersHom ℚˣ (Units.mk0 2 two_ne_zero))))
  have h1 := LanglandsTheory.StructureSheafClasses.action_eq η _ h (CommAlgCat.of ℚ ℚ) (fun _ => p)
    (1 : ℚ)
  have h2 := (action_character _ _ (CommAlgCat.of ℚ ℚ) (fun _ => p) 1 (1 : ℚ)).symm.trans h1
  have h3 := congrArg (TensorProduct.lid ℚ ℚ) h2
  simp [p] at h3
  have h4 : AddMonoidAlgebra.lift ℚ ℚ ℤ ((Units.coeHom ℚ).comp (zpowersHom ℚˣ
      (Units.mk0 2 two_ne_zero))) (AddMonoidAlgebra.single (1 : ℤ) (1 : ℚ)) =
        (1 : ℚ) • (1 : ℚ) := h3
  rw [AddMonoidAlgebra.lift_single] at h4
  simp at h4

section FreeRank

open LanglandsTheory.FreeSheafClasses
open RanContractible (coefficientTuple baseChangeSection)

variable {k : Type u} [Field k] [Algebra ℚ k] {H : Type u} [CommRing H] [HopfAlgebra k H] {n : ℕ}
  {Y : Prestack k}

/-- **Example**: the free sheaf of rank `m` is the sheaf of the representation of dimension `m`
with trivial action, for every map. -/
theorem isRepresentationSheaf_freeSheaf (η : powerClassifying k H n ⟶ Y.obj) {m : ℕ}
    (V : PowerRepresentation k H n) (c : V.carrier ≃ₗ[k] (Fin m → k))
    (hV : ∀ (R : CommAlgCat.{u} k) (g) (v : V.carrier), V.action R g (1 ⊗ₜ[k] v) = 1 ⊗ₜ[k] v) :
    IsRepresentationSheaf η V (freeSheaf Y m) := by
  have hs := sectionMap_freeSheaf Y m
  have hval : ∀ y, ∃ R, tupleOf ((Prestack.sectionMap Y (freeSheaf Y m)).app _ y) =
      coefficientTuple (freeComplex k m) R := fun y => ⟨_, (congrArg tupleOf
        (ConcreteCategory.congr_hom (NatTrans.congr_app hs _) y)).trans rfl⟩
  choose R hR using hval
  refine LanglandsTheory.isRepresentationSheaf_iff.2 ⟨fun y M hM j _ =>
      (freeClasses M (R y) (hM.symm.trans (hR y)) j).comp c.toLinearMap.toAddMonoidHom,
    fun y M hM j e a v => by
      change freeClasses _ _ _ _ (c (a • v)) = _ • freeClasses _ _ _ _ (c v)
      rw [map_smul, freeClasses_smul], ?_, ?_, ?_⟩
  · intro y M hM j e b w hw
    obtain rfl : M = coefficientTuple (freeComplex k m) (R y) := hM.symm.trans (hR y)
    have hd : Module.finrank k V.carrier = m := c.finrank_eq.trans (Module.finrank_fin_fun k)
    let b₀ : Module.Basis (Fin (Module.finrank k V.carrier)) k V.carrier :=
      (Module.Basis.ofEquivFun c).reindex (finCongr hd).symm
    refine LanglandsTheory.isFreelyGenerated_of_basis
      (φ := (freeClasses (coefficientTuple (freeComplex k m) (R y)) (R y) rfl j).comp
        c.toLinearMap.toAddMonoidHom)
      (fun a v => by
        change freeClasses (coefficientTuple (freeComplex k m) (R y)) (R y) rfl j (c (a • v)) = _
        rw [map_smul, freeClasses_smul]
        rfl)
      (b := b₀) (w := fun i => freeCycle j (finCongr hd i)) (fun i => ?_) hw ?_
    · change _ = freeClasses (coefficientTuple (freeComplex k m) (R y)) (R y) rfl j (c (b₀ i))
      have hb : c (b₀ i) = Pi.single (finCongr hd i) 1 := by
        simp [b₀, Module.Basis.coe_ofEquivFun]
      rw [hb, freeClasses_apply]
      refine Eq.symm ((Finset.sum_eq_single (finCongr hd i) (fun l _ hl => ?_)
        fun h => absurd (Finset.mem_univ _) h).trans ?_)
      · rw [Pi.single_eq_of_ne hl, map_zero]
        exact zero_smul ((tensorForms (R y).1).obj (op ⦋0⦌)).zeroHomology
          (QuotientAddGroup.mk (freeCycle j l) : (levelModule _ j).homology 0)
      · rw [Pi.single_eq_same, map_one]
        exact one_smul ((tensorForms (R y).1).obj (op ⦋0⦌)).zeroHomology
          (QuotientAddGroup.mk (freeCycle j (finCongr hd i)) : (levelModule _ j).homology 0)
    · clear hw w
      revert b₀ b
      generalize Module.finrank k V.carrier = d at hd
      subst hd
      intro _ _
      exact isFreelyGenerated_freeCycle j
  · intro y M hM j e e' l _ s _ v
    exact (scalarExtension_one_tmul _ _ _ (hV _ _ v)).symm
  · intro ε
    dsimp only
    intro hM hM' i j hij o e e' _ v x x' hx hx'
    exact free_single_sub_mem ((Prestack.dgPoints.algebra Y).app _ ε) _
      (ConcreteCategory.congr_hom (NatTrans.congr_app hs _) ε) (hM.symm.trans (hR _))
      (hM'.symm.trans (hR _)) i j hij (c v) x x' hx hx'

variable (k H n) in
omit [Algebra ℚ k] in
/-- The plane with trivial action. -/
def trivialPlane : PowerRepresentation k H n where
  carrier := Fin 2 → k
  coact _ := (TensorProduct.mk k (Fin 2 → k) H).flip 1
  coassoc _ := LinearMap.ext fun v => by simp [Algebra.TensorProduct.one_def]
  counit _ := LinearMap.ext fun v => by simp
  commute _ := LinearMap.ext fun v => by simp

omit [Algebra ℚ k] in
/-- Every point fixes the plane. -/
theorem action_trivialPlane (R : CommAlgCat.{u} k) (g : Fin n → HopfAlgebra.Points k H R)
    (v : Fin 2 → k) : (trivialPlane k H n).action R g (1 ⊗ₜ[k] v) = 1 ⊗ₜ[k] v := by
  unfold PowerRepresentation.action
  generalize hl : List.ofFn (fun i => (trivialPlane k H n).factorAction R i (g i)) = l
  have h : ∀ f ∈ l, f (1 ⊗ₜ[k] v) = 1 ⊗ₜ[k] v := by
    subst hl
    intro f hf
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hf
    exact (factorAction_tmul_of_coact (trivialPlane k H n) R i (g i) v 1 rfl 1).trans (by simp; rfl)
  clear hl
  induction l with
  | nil => rfl
  | cons f l ih =>
    rw [List.prod_cons, Module.End.mul_apply, ih fun x hx => h x (List.mem_cons_of_mem _ hx)]
    exact h f List.mem_cons_self

/-- **Example**: the sheaf of the plane with trivial action is free of rank two, and is not the
structure sheaf. -/
theorem isRepresentationSheaf_trivialPlane (η : powerClassifying k H n ⟶ Y.obj) :
    IsRepresentationSheaf η (trivialPlane k H n) (freeSheaf Y 2) ∧
      ¬ IsRepresentationSheaf η (trivialPlane k H n) (Prestack.structureSheaf Y) :=
  ⟨isRepresentationSheaf_freeSheaf η _ (LinearEquiv.refl k (Fin 2 → k)) action_trivialPlane,
    not_isRepresentationSheaf_of_finrank η fun h =>
      absurd ((Module.finrank_fin_fun k).symm.trans h) (by decide)⟩

end FreeRank

section Existence

variable {k : Type u} [Field k] [Algebra ℚ k] {H : Type u} [CommRing H] [HopfAlgebra k H] {n : ℕ}

/-- **On the classifying stack every representation has exactly one sheaf**, up to equivalence. -/
theorem exists_isRepresentationSheaf_iff {Y : Prestack k} {η : powerClassifying k H n ⟶ Y.obj}
    (hη : IsUniversalMapTo IsDerivedStack η) (V : PowerRepresentation k H n) :
    ∃ E : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌, ∀ E' : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌,
      IsRepresentationSheaf η V E' ↔ (Prestack.QCoh Y : SSet.{u + 1}).VertexIso E E' := by
  obtain ⟨E, hE⟩ := LanglandsTheory.exists_hasFrameClasses hη V
  refine ⟨E, fun E' => ⟨fun h => LanglandsTheory.vertexIso_of_hasFrameClasses hη hE
    (LanglandsTheory.isRepresentationSheaf_iff.1 h), fun i => ?_⟩⟩
  obtain ⟨S, P, q, hS, hq, hP⟩ := LanglandsTheory.isRepresentationSheaf_iff.2 hE
  have hM := (isCoCartesianFamily_moduleFamilyProj k).1
  exact ⟨S, P, q, hS, hq, CatTransfer.areNaturallyEquivalentOver_trans hM
    (CatTransfer.areNaturallyEquivalentOver_symm hM
      (CatTransfer.areNaturallyEquivalentOver_comp_left S
        (LanglandsTheory.areNaturallyEquivalentOver_sheafModules i))) hP⟩

/-- **Every representation has a sheaf**, on the classifying stack. -/
theorem exists_isRepresentationSheaf_classifying (V : PowerRepresentation k H n) :
    ∃ (Y : Prestack k) (η : powerClassifying k H n ⟶ Y.obj)
      (E : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌),
      IsUniversalMapTo IsDerivedStack η ∧ IsRepresentationSheaf η V E := by
  obtain ⟨W, η, hη⟩ := exists_isUniversalMapTo_isDerivedStack (powerClassifying k H n)
  obtain ⟨E, hE⟩ := LanglandsTheory.exists_hasFrameClasses (Y := ⟨W, hη.1⟩) hη V
  exact ⟨⟨W, hη.1⟩, η, E, hη, LanglandsTheory.isRepresentationSheaf_iff.2 hE⟩

/-- **Every representation has a sheaf**, for some map to a prestack. -/
theorem exists_isRepresentationSheaf (V : PowerRepresentation k H n) :
    ∃ (Y : Prestack k) (η : powerClassifying k H n ⟶ Y.obj)
      (E : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌), IsRepresentationSheaf η V E :=
  have ⟨Y, η, E, _, h⟩ := exists_isRepresentationSheaf_classifying V
  ⟨Y, η, E, h⟩

/-- **A sheaf determines its representation**, whatever the map to the prestack. -/
theorem exists_equiv_of_isRepresentationSheaf {Y : Prestack k}
    {η : powerClassifying k H n ⟶ Y.obj} {V V' : PowerRepresentation k H n}
    {E : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌} (hE : IsRepresentationSheaf η V E)
    (hE' : IsRepresentationSheaf η V' E) :
    ∃ θ : V.carrier ≃ₗ[k] V'.carrier,
      ∀ i v, V'.coact i (θ v) = θ.toLinearMap.rTensor H (V.coact i v) :=
  LanglandsTheory.exists_equiv_of_isRepresentationSheaf hE hE'

/-- The multiplicative group acting on the line with weight `a`. -/
abbrev weightLine (a : ℤ) : PowerRepresentation ℚ (AddMonoidAlgebra ℚ ℤ) 1 where
  carrier := ℚ
  coact _ := (TensorProduct.mk ℚ ℚ (AddMonoidAlgebra ℚ ℤ)).flip (AddMonoidAlgebra.single a 1)
  coassoc _ := LinearMap.ext fun v => by simp
  counit _ := LinearMap.ext fun v => by simp
  commute h := absurd (Subsingleton.elim _ _) h

/-- A point acts on the line of weight `a` by its value at the weight. -/
theorem action_weightLine (a : ℤ) (R : CommAlgCat.{0} ℚ)
    (g : Fin 1 → HopfAlgebra.Points ℚ (AddMonoidAlgebra ℚ ℤ) R) (v : ℚ) :
    (weightLine a).action R g (1 ⊗ₜ[ℚ] v) = (1 * (g 0).1.ofConv (weight a)) ⊗ₜ[ℚ] v := by
  simp only [PowerRepresentation.action, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
    List.prod_nil, mul_one]
  exact factorAction_tmul_of_coact (weightLine a) R 0 (g 0) v _ rfl 1

/-- Lines of different weights are not isomorphic. -/
theorem weight_eq {a b : ℤ} (θ : (weightLine b).carrier ≃ₗ[ℚ] (weightLine a).carrier)
    (hθ : ∀ i v, (weightLine a).coact i (θ v) =
      θ.toLinearMap.rTensor _ ((weightLine b).coact i v)) : b = a := by
  let c : ℚ := θ (1 : ℚ)
  have hc : c ≠ 0 := fun h => one_ne_zero (α := ℚ) (θ.map_eq_zero_iff.1 h)
  have hw : c ⊗ₜ[ℚ] weight a = c ⊗ₜ[ℚ] weight b := hθ 0 (1 : ℚ)
  have hw' := congrArg (TensorProduct.lid ℚ (AddMonoidAlgebra ℚ ℤ)) hw
  rw [TensorProduct.lid_tmul, TensorProduct.lid_tmul] at hw'
  exact (AddMonoidAlgebra.single_left_injective (one_ne_zero (α := ℚ))
    (smul_right_injective _ hc hw')).symm

/-- **Example**: for every weight of the multiplicative group some sheaf is that of this weight and
of no other. -/
theorem exists_isRepresentationSheaf_weight (a : ℤ) :
    ∃ (Y : Prestack ℚ) (η : powerClassifying ℚ (AddMonoidAlgebra ℚ ℤ) 1 ⟶ Y.obj)
      (E : (Prestack.QCoh Y : SSet.{1}) _⦋0⦌),
        ∀ b : ℤ, IsRepresentationSheaf η (weightLine b) E ↔ b = a := by
  obtain ⟨Y, η, E, h⟩ := exists_isRepresentationSheaf (weightLine a)
  refine ⟨Y, η, E, fun b => ⟨fun hb => ?_, fun hb => hb ▸ h⟩⟩
  obtain ⟨θ, hθ⟩ := exists_equiv_of_isRepresentationSheaf hb h
  exact weight_eq θ hθ

/-- **The map to the prestack matters**: for some two maps a sheaf of a representation for the one
is not its sheaf for the other. -/
theorem exists_isRepresentationSheaf_one_map :
    ∃ (Y : Prestack ℚ) (η η' : powerClassifying ℚ (AddMonoidAlgebra ℚ ℤ) 1 ⟶ Y.obj)
      (V : PowerRepresentation ℚ (AddMonoidAlgebra ℚ ℤ) 1)
      (E : (Prestack.QCoh Y : SSet.{1}) _⦋0⦌),
        IsRepresentationSheaf η V E ∧ ¬ IsRepresentationSheaf η' V E := by
  obtain ⟨Y, η, E, h⟩ := exists_isRepresentationSheaf (weightLine 1)
  let π : AddMonoidAlgebra ℚ ℤ →ₐc[ℚ] AddMonoidAlgebra ℚ ℤ :=
    (Bialgebra.unitBialgHom ℚ _).comp (Bialgebra.counitBialgHom ℚ _)
  refine ⟨Y, η, powerMap π ≫ η, weightLine 1, E, h, fun h' => ?_⟩
  have h₀ : IsRepresentationSheaf (powerMap π ≫ η) (weightLine 0) E := by
    refine isRepresentationSheaf_restrict π (W := weightLine 0) (.refl ℚ ℚ) (fun R g v => ?_) h
    refine (congrArg _ (action_weightLine 1 R _ v)).trans
      (Eq.trans ?_ (action_weightLine 0 R g v).symm)
    have h₁ : (pointsPrecomp π R (g 0)).1.ofConv (weight 1) = 1 := by
      change (g 0).1.ofConv (π (weight 1)) = 1
      simp [π]
    have h₂ : (g 0).1.ofConv (weight 0) = 1 := map_one (g 0).1.ofConv
    rw [h₁, h₂]
    rfl
  obtain ⟨θ, hθ⟩ := exists_equiv_of_isRepresentationSheaf h' h₀
  exact absurd (weight_eq θ hθ) (by decide)

/-- **The choice of lifts does not matter**: along every lift of the torsors to points over the
resolutions of their algebras, the sheaves of `V` are those with the resolutions of its modules. -/
theorem isRepresentationSheaf_iff_of_lift {Y : Prestack k}
    {η : powerClassifying k H n ⟶ Y.obj} {V : PowerRepresentation k H n}
    {E : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌}
    {S : nerve (PowerTorsor k H n) ⟶ (Prestack.dgPoints Y : SSet.{u + 1})}
    (hS : S ≫ Prestack.dgPoints.algebra Y =
      nerveMap (ActedFunctor.QuotientPoint.forget _) ≫ resolvedPoints k)
    (hη : AreNaturallyEquivalent η.left (S ≫ Prestack.dgPoints.point Y)) :
    IsRepresentationSheaf η V E ↔ AreNaturallyEquivalentOver (moduleFamilyProj k)
      (S ≫ Prestack.sectionMap Y E)
      (semifreeDiagram (V.torsorPairs ⋙ DGModulePair.resolution k)) :=
  ⟨fun h => CatTransfer.areNaturallyEquivalentOver_comp_left
      (nerveLiftHomsIso.{u + 1, u, u + 1} (PowerTorsor k H n)).hom
      (LanglandsTheory.areNaturallyEquivalentOver_resolvedPairs
        (LanglandsTheory.isRepresentationSheaf_iff.1 h) hS hη),
    fun h => ⟨S, _, V.torsorResolution, hη, fun o =>
      ⟨V.isHomologyBijective_torsorResolution o, V.quasiIsomorphisms_torsorResolution o⟩, h⟩⟩

/-- **The sheaf of a representation through classes at frames**: for a trivial torsor with an edge
from its image to a dg point, every vector has a class in the homology there, the classes of a basis
generate it freely, and the classes change by the action of the group and go to each other along
edges. -/
theorem isRepresentationSheaf_iff_hasFrameClasses {Y : Prestack k}
    {η : powerClassifying k H n ⟶ Y.obj} {V : PowerRepresentation k H n}
    {E : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌} :
    IsRepresentationSheaf η V E ↔ LanglandsTheory.HasFrameClasses η V E :=
  LanglandsTheory.isRepresentationSheaf_iff

end Existence

end

end LanglandsStatement.RepresentationSheafSanity
