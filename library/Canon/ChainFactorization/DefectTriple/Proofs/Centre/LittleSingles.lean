/-
Little cubes as families of single cubes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Properties.Restriction
import Canon.InfinityCat.LittleCubesAlgebras
import Canon.Lemmas.FactorizationHomology.CubeFamiliesEnvelope

/-!
# Little cubes as families of single cubes

A morphism of little cubes is a rectilinear morphism between families of single cubes, so the
operad of little cubes is the part of the families of unions of cubes on families of single
cubes, over pointed finite sets.

See more: Lurie, *Higher algebra*, Definition 5.1.0.2.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.littleToSingles`: the map.
* `FieldTheoryResults.DefectTriple.isIso_littleToSingles`: it is an isomorphism.
* `FieldTheoryResults.DefectTriple.littleToSingles_proj`: it lies over pointed finite sets.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite InfinityCat FactorizationHomology
open FactorizationHomology.CubeCollage (cubesObj homAt indexMap cubesPart toGamma toSingleCubes)

universe w

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {n : ℕ}

/-- The family of single cubes. -/
abbrev singlesFamily (n m : ℕ) : CubeObj.Families n := CubeObj.family fun _ : Fin m => 1

/-- The morphism of little cubes of a morphism of families of single cubes. -/
abbrev singlesToLittle {m l : ℕ} (F : singlesFamily n m ⟶ singlesFamily n l) :
    CubeFam.Hom n m l :=
  CubeObj.forget (Equiv.sigmaUnique (Fin m) fun _ => Fin 1)
    (Equiv.sigmaUnique (Fin l) fun _ => Fin 1) F

theorem index_singlesToLittle {m l : ℕ} (F : singlesFamily n m ⟶ singlesFamily n l) :
    (singlesToLittle F).index = OperadicNerve.Fam.Hom.index F := by
  funext c
  simpa using CubeObj.index_forget (Equiv.sigmaUnique (Fin m) fun _ => Fin 1)
    (Equiv.sigmaUnique (Fin l) fun _ => Fin 1) F c

theorem exists_homeomorph_singlesToLittle (n m l : ℕ) :
    ∃ φ : (singlesFamily n m ⟶ singlesFamily n l) ≃ₜ CubeFam.Hom n m l,
      ∀ F, φ F = singlesToLittle F := by
  have hβ : ∀ β : Fin m → Option (Fin l),
      ∃ φ : {F : singlesFamily n m ⟶ singlesFamily n l // OperadicNerve.Fam.Hom.index F = β} ≃ₜ
        {f : CubeFam.Hom n m l // f.index = β}, ∀ F, (φ F).1 = singlesToLittle F.1 := fun β => by
    obtain ⟨φ, hφ⟩ := CubeObj.exists_forget_homeomorph (Equiv.sigmaUnique (Fin m) fun _ => Fin 1)
      (Equiv.sigmaUnique (Fin l) fun _ => Fin 1) (X := singlesFamily n m)
      (Y := singlesFamily n l) β
    refine ⟨φ.trans (Homeomorph.setCongr (Set.ext fun f => ?_)), fun F => hφ F⟩
    simp only [funext_iff]
    exact forall_congr' fun c => by simp
  choose φ hφ using hβ
  let inv : CubeFam.Hom n m l → (singlesFamily n m ⟶ singlesFamily n l) := fun f =>
    ((φ f.index).symm ⟨f, rfl⟩).1
  have key : ∀ β (f : {f : CubeFam.Hom n m l // f.index = β}),
      inv f.1 = ((φ β).symm f).1 := by
    rintro _ ⟨f, rfl⟩
    rfl
  refine ⟨{
    toFun := singlesToLittle
    invFun := inv
    left_inv := fun F => ?_
    right_inv := fun f => (hφ _ _).symm.trans (congrArg Subtype.val ((φ _).apply_symm_apply _))
    continuous_toFun := CubeObj.continuous_forget _ _
    continuous_invFun := continuous_iff_continuousAt.2 fun f => ?_ }, fun _ => rfl⟩
  · refine (key _ ⟨singlesToLittle F, index_singlesToLittle F⟩).trans ?_
    refine congrArg Subtype.val ((φ _).symm_apply_eq.2 (Subtype.ext ?_) :
      (φ _).symm _ = ⟨F, rfl⟩)
    exact (hφ _ ⟨F, rfl⟩).symm
  · have ho := (CubeFam.isLocallyConstant_hom_index (k := n) m l).isOpen_fiber f.index
    refine ContinuousOn.continuousAt ?_ (ho.mem_nhds rfl)
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    exact (continuous_subtype_val.comp (φ f.index).symm.continuous).congr fun g => (key _ g).symm

/-- Families of single cubes and little cubes have the same spaces of morphisms. -/
def littleHomeomorph (n m l : ℕ) :
    (singlesFamily n m ⟶ singlesFamily n l) ≃ₜ CubeFam.Hom n m l :=
  (exists_homeomorph_singlesToLittle n m l).choose

theorem littleHomeomorph_apply {m l : ℕ} (F : singlesFamily n m ⟶ singlesFamily n l) :
    littleHomeomorph n m l F = singlesToLittle F :=
  (exists_homeomorph_singlesToLittle n m l).choose_spec F

/-- A morphism of families of single cubes as one of numbers of cubes. -/
def toCollageHom (n m l : ℕ) :
    (singlesFamily n m ⟶ singlesFamily n l) ≃ₜ (cubesObj n m ⟶ cubesObj n l) where
  toFun F := ⟨(CubeObj.toRectHom F).1,
    fun _ _ => (CubeObj.toRectHom F).2, fun _ => CubeCollage.isCubes_cubesObj m⟩
  invFun f := CubeObj.ofRectHom ⟨f.1,
    f.2.1 (CubeCollage.isCubes_cubesObj m) (CubeCollage.isCubes_cubesObj l)⟩
  left_inv F := (CubeObj.homHomeomorph _ _).symm_apply_apply F
  right_inv f := Subtype.ext (congrArg Subtype.val ((CubeObj.homHomeomorph (singlesFamily n m)
    (singlesFamily n l)).apply_symm_apply ⟨f.1,
      f.2.1 (CubeCollage.isCubes_cubesObj m) (CubeCollage.isCubes_cubesObj l)⟩) :)
  continuous_toFun := Continuous.subtype_mk
    (continuous_subtype_val.comp (CubeObj.homHomeomorph _ _).continuous) _
  continuous_invFun := (CubeObj.homHomeomorph (singlesFamily n m)
    (singlesFamily n l)).symm.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)

theorem toCollageHom_comp {m l p : ℕ} (F : singlesFamily n m ⟶ singlesFamily n l)
    (G : singlesFamily n l ⟶ singlesFamily n p) :
    toCollageHom n m p (F ≫ G) = toCollageHom n m l F ≫ toCollageHom n l p G :=
  Subtype.ext (congrArg Subtype.val (CubeObj.toRectHom_comp F G) :)

/-- A morphism of little cubes as a morphism of numbers of cubes. -/
def littleHom (n m l : ℕ) : CubeFam.Hom n m l ≃ₜ (cubesObj n m ⟶ cubesObj n l) :=
  (littleHomeomorph n m l).symm.trans (toCollageHom n m l)

theorem littleHom_singlesToLittle {m l : ℕ} (F : singlesFamily n m ⟶ singlesFamily n l) :
    littleHom n m l (singlesToLittle F) = toCollageHom n m l F := by
  show toCollageHom n m l ((littleHomeomorph n m l).symm (singlesToLittle F)) = _
  rw [← littleHomeomorph_apply, Homeomorph.symm_apply_apply]

theorem littleHom_id (m : ℕ) : littleHom n m m (CubeFam.Hom.id n m) = 𝟙 (cubesObj n m) :=
  (congrArg (littleHom n m m) (CubeObj.forget_id (X := singlesFamily n m) _).symm).trans
    ((littleHom_singlesToLittle _).trans (Subtype.ext rfl))

theorem littleHom_comp {m l p : ℕ} (f : CubeFam.Hom n m l) (g : CubeFam.Hom n l p) :
    littleHom n m p (f.comp g) = littleHom n m l f ≫ littleHom n l p g := by
  obtain ⟨F, rfl⟩ := (littleHomeomorph n m l).surjective f
  obtain ⟨G, rfl⟩ := (littleHomeomorph n l p).surjective g
  rw [littleHomeomorph_apply, littleHomeomorph_apply, littleHom_singlesToLittle,
    littleHom_singlesToLittle]
  exact (congrArg (littleHom n m p) (CubeObj.forget_comp _ _ _ F G).symm).trans
    ((littleHom_singlesToLittle _).trans (toCollageHom_comp F G))

theorem index_littleHom {m l : ℕ} (f : CubeFam.Hom n m l) :
    (indexMap (littleHom n m l f)).toFun = CubeFam.Hom.index f := by
  obtain ⟨F, rfl⟩ := (littleHomeomorph n m l).surjective f
  rw [littleHomeomorph_apply, littleHom_singlesToLittle]
  exact (CubeObj.index_toRectHom F).trans (index_singlesToLittle F).symm

/-- The little cubes as numbers of cubes, as a simplicial functor. -/
def littleFunctor (n : ℕ) : EnrichedFunctor SSet.{0} (CubeFam n) (CubeCollage n) where
  obj := cubesObj n
  map m l := TopCat.toSSet.map (TopCat.isoOfHomeo (X := TopCat.of (m ⟶ l))
    (Y := TopCat.of (cubesObj n m ⟶ cubesObj n l)) (littleHom n m l)).hom
  map_id m := by
    refine (Category.assoc _ _ _).trans ?_
    rw [← Functor.map_comp]
    refine congrArg (fun f => Functor.LaxMonoidal.ε TopCat.toSSet ≫ TopCat.toSSet.map f) ?_
    ext u
    exact littleHom_id (n := n) m
  map_comp m l p := by
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _)
    rw [Functor.LaxMonoidal.μ_natural]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    rw [← Functor.map_comp, ← Functor.map_comp]
    refine congrArg (fun f => Functor.LaxMonoidal.μ TopCat.toSSet _ _ ≫ TopCat.toSSet.map f) ?_
    ext q
    exact littleHom_comp q.1 q.2

instance isIso_littleFunctor_map (m l : CubeFam n) : IsIso ((littleFunctor n).map m l) :=
  inferInstanceAs (IsIso (TopCat.toSSet.mapIso (TopCat.isoOfHomeo (X := TopCat.of (m ⟶ l))
    (Y := TopCat.of (cubesObj n m ⟶ cubesObj n l)) (littleHom n m l))).hom)

/-- The little cubes as numbers of cubes in the collage. -/
def littleToPart (n : ℕ) : LittleCubesOperad n ⟶ (cubesPart n : SSet.{0}) :=
  Subfunctor.lift
    { app := fun d => ↾fun S => (EnrichedFunctor.comp SSet
        (show EnrichedFunctor SSet.{0} _ (CubeFam n) from S) (littleFunctor n) :
          (CubeCollage.nerve n).obj d)
      naturality := fun d d' f => by
        ext S
        rfl }
    (by
      rintro d _ ⟨S, rfl⟩ i
      exact CubeCollage.isCubes_cubesObj _)

theorem littleToPart_app_bijective (d : SimplexCategoryᵒᵖ) :
    Function.Bijective ((littleToPart n).app d) := by
  constructor
  · rintro ⟨o₁, m₁, _, _⟩ ⟨o₂, m₂, _, _⟩ h
    have ho : o₁ = o₂ := funext fun i =>
      Sum.inl.inj (congrFun (congrArg EnrichedFunctor.obj (congrArg Subtype.val h)) i)
    subst ho
    have hm : m₁ = m₂ := funext fun i => funext fun j =>
      (cancel_mono ((littleFunctor n).map (o₁ i) (o₁ j))).1
        (congrFun (congrFun (eq_of_heq (EnrichedFunctor.mk.inj (congrArg Subtype.val h)).2) i) j)
    subst hm
    rfl
  · rintro ⟨⟨a, m, hid, hcomp⟩, hS⟩
    have ho : ∀ i, ∃ k : CubeFam n, (littleFunctor n).obj k = a i := fun i => by
      have h : CubeCollage.IsCubes (a i) := hS i.as.down
      rcases hi : a i with k | X
      · exact ⟨k, rfl⟩
      · exact absurd h (by rw [hi]; exact CubeCollage.not_isCubes_familyObj X)
    choose o ho using ho
    obtain rfl : (fun i => (littleFunctor n).obj (o i)) = a := funext ho
    have hex : ∀ i j, ∃ g, g ≫ (littleFunctor n).map (o i) (o j) = m i j := fun i j => by
      have := isIso_littleFunctor_map (o i) (o j)
      let g := inv ((littleFunctor n).map (o i) (o j))
      have hg : g ≫ (littleFunctor n).map (o i) (o j) = 𝟙 _ := IsIso.inv_hom_id _
      exact ⟨m i j ≫ g, (Category.assoc _ _ _).trans
        ((congrArg (m i j ≫ ·) hg).trans (Category.comp_id _))⟩
    choose l hl using hex
    refine ⟨⟨o, l, fun i => ?_, fun i j k => ?_⟩, Subtype.ext ?_⟩
    · refine (cancel_mono ((littleFunctor n).map (o i) (o i))).1 ((Category.assoc _ _ _).trans ?_)
      exact (congrArg (eId SSet i ≫ ·) (hl i i)).trans
        ((hid i).trans ((littleFunctor n).map_id (o i)).symm)
    · refine (cancel_mono ((littleFunctor n).map (o i) (o k))).1 ((Category.assoc _ _ _).trans ?_)
      refine (congrArg (eComp SSet i j k ≫ ·) (hl i k)).trans ((hcomp i j k).trans ?_)
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine Eq.trans ?_ (congrArg ((l i j ⊗ₘ l j k) ≫ ·)
        ((littleFunctor n).map_comp (o i) (o j) (o k))).symm
      refine Eq.trans ?_ (Category.assoc _ _ _)
      exact congrArg (· ≫ eComp SSet _ _ _)
        (((tensorHom_comp_tensorHom _ _ _ _).trans (congrArg₂ (· ⊗ₘ ·) (hl i j) (hl j k))).symm)
    · exact EnrichedFunctor.ext _ (fun _ => rfl) fun i j => (Category.comp_id _).trans (hl i j)

/-- The little cubes as families of single cubes, in the universe `w`. -/
def littleToSingles (n : ℕ) :
    LittleCubesOperad.lift.{w} n ⟶ (singleCubes.{w} n : SSet.{w}) :=
  SSet.uliftFunctor.{w, 0}.map (littleToPart n) ≫ toSingleCubes.{w} n

theorem isIso_littleToSingles : IsIso (littleToSingles.{w} n) := by
  have : ∀ d, IsIso ((littleToPart n).app d) := fun d =>
    (isIso_iff_bijective _).2 (littleToPart_app_bijective d)
  have : IsIso (littleToPart n) := NatIso.isIso_of_isIso_app _
  have := CubeCollage.isIso_toSingleCubes.{w} (n := n)
  have h : IsIso (SSet.uliftFunctor.{w, 0}.map (littleToPart n)) :=
    Functor.map_isIso SSet.uliftFunctor.{w, 0} (littleToPart n)
  exact IsIso.comp_isIso' h this

theorem littleToPart_toGamma :
    littleToPart n ≫ (cubesPart n).ι ≫ (toGamma n).toNerve ≫ nerveMap FinPtd.ofSegal.{0} =
      LittleCubesOperad.proj n := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun S => ?_
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j f => heq_of_eq ?_
  let σ : EnrichedFunctor SSet.{0} (SimplicialThickening (ULift.{0} (Fin (d.unop.len + 1))))
      (CubeFam n) := S
  let e := (σ.map ⟨⟨i⟩⟩ ⟨⟨j⟩⟩).app (op ⦋0⦌) (ComposableArrows.mk₀
    (Canon.CoherentProjection.twoPointPath (J := ULift.{0} (Fin (d.unop.len + 1)))
      ⟨⟨i⟩⟩ ⟨⟨j⟩⟩ f.le))
  refine (index_littleHom (TopCat.toSSetObjEquiv _ _ e (stdSimplex.vertex 0))).trans ?_
  refine Eq.trans ?_ (congrArg CubeFam.Hom.index
    ((CoherentNerve.underlying_map σ _).trans (CubeFam.homEquiv'_symm_eq _))).symm
  refine congrArg CubeFam.Hom.index ?_
  show _ = TopCat.toSSetObjEquiv _ _ _ _
  congr 1
  exact Subsingleton.elim _ _

theorem littleToSingles_proj :
    littleToSingles.{w} n ≫ (singleCubes.{w} n).ι ≫ cubeFamilies.proj n =
      LittleCubesOperad.liftProj.{w} n := by
  show (SSet.uliftFunctor.{w, 0}.map (littleToPart n) ≫ toSingleCubes.{w} n) ≫ _ = _
  refine ((Category.assoc _ _ _).trans (congrArg (SSet.uliftFunctor.map (littleToPart n) ≫ ·)
    (show toSingleCubes.{w} n ≫ (singleCubes n).ι ≫ cubeFamilies.proj n = _ from
      CubeCollage.cubesToFamilies_proj))).trans ?_
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun S => ?_
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (littleToPart_toGamma (n := n)) d) S.down
  exact (congrArg (fun y => (y ⋙ LittleCubesOperad.liftFinPtd : ComposableArrows FinPtd.{w} _)) h)

end FieldTheoryResults.DefectTriple

end
