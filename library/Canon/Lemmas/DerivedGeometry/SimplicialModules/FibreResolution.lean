import Canon.Lemmas.DerivedGeometry.DGModule.SemilinearResolution
import Canon.Lemmas.DerivedGeometry.DGModule.SingleTuples
import Canon.Lemmas.DerivedGeometry.SimplicialModules.SumLevels

/-!
# Resolving complexes of simplicial modules by tuples

The functorial semifree resolution, applied at every level to a complex of modules over a
simplicial algebra, gives a tuple with one position over it whose complex maps to the given one
by a natural quasi-isomorphism.

## Main definitions and results

* `DerivedGeometry.SimplicialModuleTuple.fibreResolution A`: the functor to the tuples over `A`.
* `DerivedGeometry.SimplicialModuleTuple.resolutionCounit A`, with `quasiIso_resolutionCounit`.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat SimplicialDifferential DirectSum

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

namespace DGModuleOver

variable {X Y : DGModuleOver.{u} k} (f : X ⟶ Y)

/-- Maps that commute with the resolution maps do so on elements. -/
theorem apply_resolutionMap_of_comm
    {g : ((resolution k).obj X).toDGModuleOver ⟶ ((resolution k).obj Y).toDGModuleOver}
    (h : g ≫ resolutionMap Y = resolutionMap X ≫ f)
    (x : ((resolution k).obj X).module.toDGModule.carrier) :
    (resolutionMap Y).apply (g.apply x) = f.apply ((resolutionMap X).apply x) := by
  rw [← comp_apply g, h, comp_apply]

/-- The resolution map is natural on elements. -/
theorem apply_resolutionMap_map (x : ((resolution k).obj X).module.toDGModule.carrier) :
    (resolutionMap Y).apply (Hom.apply ((resolution k).map f) x) =
      f.apply ((resolutionMap X).apply x) :=
  apply_resolutionMap_of_comm f (resolutionMap_naturality f) x

end DGModuleOver

namespace SimplicialModuleTuple

variable (A : SimplicialObject (CommAlgCat.{u} k))

/-- The resolved levels of the complexes over `A`, as simplicial tuples with one position. -/
noncomputable def resolvedLevels :
    ModuleComplex (algebraRing A) ⥤ SimplicialObject (ModuleTuple.{u} k) where
  obj K :=
    { obj := fun n => ModuleTuple.single (dgAlgebras A n)
        ((DGModuleOver.resolution k).obj (((sumLevels A).obj K).obj n)).module.toDGModule
      map := fun {n l} θ => ModuleTuple.singleHom (R := dgAlgebras A n) (S := dgAlgebras A l)
        ((DGModuleOver.resolution k).map (((sumLevels A).obj K).map θ))
      map_id := fun n => by
        rw [((sumLevels A).obj K).map_id, (DGModuleOver.resolution k).map_id]
        exact ModuleTuple.singleHom_id (R := dgAlgebras A n)
      map_comp := fun {n l m} θ η => by
        rw [((sumLevels A).obj K).map_comp, (DGModuleOver.resolution k).map_comp]
        exact ModuleTuple.singleHom_comp (R := dgAlgebras A n) (S := dgAlgebras A l)
          (T := dgAlgebras A m) _ _ }
  map f :=
    { app := fun n => ModuleTuple.singleHom (R := dgAlgebras A n) (S := dgAlgebras A n)
        ((DGModuleOver.resolution k).map (((sumLevels A).map f).app n))
      naturality := fun n l θ => by
        refine (ModuleTuple.singleHom_comp _ _).symm.trans
          (Eq.trans (congrArg _ ?_) (ModuleTuple.singleHom_comp _ _))
        exact ((DGModuleOver.resolution k).map_comp _ _).symm.trans
          ((congrArg _ (((sumLevels A).map f).naturality θ)).trans
            ((DGModuleOver.resolution k).map_comp _ _)) }
  map_id K := NatTrans.ext (funext fun n => by
    change ModuleTuple.singleHom (R := dgAlgebras A n) (S := dgAlgebras A n)
      ((DGModuleOver.resolution k).map (((sumLevels A).map (𝟙 K)).app n)) = _
    rw [(sumLevels A).map_id, NatTrans.id_app, (DGModuleOver.resolution k).map_id]
    exact ModuleTuple.singleHom_id (R := dgAlgebras A n))
  map_comp f g := NatTrans.ext (funext fun n => by
    change ModuleTuple.singleHom (R := dgAlgebras A n) (S := dgAlgebras A n)
      ((DGModuleOver.resolution k).map (((sumLevels A).map (f ≫ g)).app n)) = _
    rw [(sumLevels A).map_comp, NatTrans.comp_app, (DGModuleOver.resolution k).map_comp]
    exact ModuleTuple.singleHom_comp (R := dgAlgebras A n) (S := dgAlgebras A n)
      (T := dgAlgebras A n) _ _)

/-- The resolved levels are simplicial module tuples. -/
theorem isSimplicialModuleTuple_resolvedLevels (K : ModuleComplex (algebraRing A)) :
    IsSimplicialModuleTuple (k := k) ((resolvedLevels A).obj K) :=
  ⟨fun _ _ hi => if_neg hi,
    fun _ => ⟨rfl, rfl⟩, fun _ _ => ⟨_, rfl⟩⟩

/-- The resolution of the complexes over `A`, as tuples. -/
noncomputable def resolvedTuple : ModuleComplex (algebraRing A) ⥤ SimplicialModuleTuple k :=
  ObjectProperty.lift _ (resolvedLevels A) (isSimplicialModuleTuple_resolvedLevels A)

/-- The resolution lies over `A`. -/
theorem base_resolvedTuple (K : ModuleComplex (algebraRing A)) :
    (base k).obj ((resolvedTuple A).obj K) = singleBase A :=
  rfl

/-- The resolution of a map lies over the identity. -/
theorem isHomLift_resolvedTuple_map {K L : ModuleComplex (algebraRing A)} (f : K ⟶ L) :
    (base k).IsHomLift (𝟙 (singleBase A)) ((resolvedTuple A).map f) :=
  IsHomLift.map (base k) ((resolvedTuple A).map f)

/-- **The resolution of the complexes over `A` by tuples over it.** -/
noncomputable def fibreResolution :
    ModuleComplex (algebraRing A) ⥤ (base k).Fiber (singleBase A) where
  obj K := ⟨(resolvedTuple A).obj K, base_resolvedTuple A K⟩
  map f := ⟨(resolvedTuple A).map f, isHomLift_resolvedTuple_map A f⟩
  map_id K := Subtype.ext ((resolvedTuple A).map_id K)
  map_comp f g := Subtype.ext ((resolvedTuple A).map_comp f g)

variable {A} (K : ModuleComplex (algebraRing A))

/-- The resolution map at a level, on elements. -/
noncomputable def resolvedProj (n : SimplexCategoryᵒᵖ) :
    (fibreLevel ((fibreResolution A).obj K) n).carrier →+ (levelDGModule K n).carrier :=
  AddMonoidHom.mk' (DGModuleOver.resolutionMap (((sumLevels A).obj K).obj n)).apply
    (DGModuleOver.resolutionMap (((sumLevels A).obj K).obj n)).apply_add

/-- The resolution map is linear over the algebra of the level. -/
theorem resolvedProj_smul (n : SimplexCategoryᵒᵖ) (r : A.obj n)
    (x : (fibreLevel ((fibreResolution A).obj K) n).carrier) :
    resolvedProj K n (toFibreAlgebra ((fibreResolution A).obj K) n r • x) =
      (show (algebraRing A ⋙ forget₂ CommRingCat RingCat).obj n from r) •
        (show (sumModule K).obj n from resolvedProj K n x) :=
  (DGModuleOver.resolutionMap (((sumLevels A).obj K).obj n)).apply_smul r x

/-- The resolution map respects degrees. -/
theorem resolvedProj_mem (n : SimplexCategoryᵒᵖ) {m : ℤ}
    {x : (fibreLevel ((fibreResolution A).obj K) n).carrier}
    (hx : x ∈ (fibreLevel ((fibreResolution A).obj K) n).deg m) :
    resolvedProj K n x ∈ (levelDGModule K n).deg m :=
  (DGModuleOver.resolutionMap (((sumLevels A).obj K).obj n)).apply_mem hx

/-- The resolution map commutes with the differentials. -/
theorem resolvedProj_d (n : SimplexCategoryᵒᵖ)
    (x : (fibreLevel ((fibreResolution A).obj K) n).carrier) :
    resolvedProj K n ((fibreLevel ((fibreResolution A).obj K) n).d x) =
      (sumDifferential K).app n (resolvedProj K n x) :=
  (DGModuleOver.resolutionMap (((sumLevels A).obj K).obj n)).apply_d x

/-- The operators of the resolution. -/
theorem levelMap_fibreResolution {n l : SimplexCategoryᵒᵖ} (θ : n ⟶ l)
    (x : (fibreLevel ((fibreResolution A).obj K) n).carrier) :
    ((fibreResolution A).obj K).1.levelMap (onlyPosition ((fibreResolution A).obj K)) θ x =
      DGModuleOver.Hom.apply ((DGModuleOver.resolution k).map (((sumLevels A).obj K).map θ)) x :=
  ModuleTuple.extend_singleHom (R := dgAlgebras A n) (S := dgAlgebras A l)
    ((DGModuleOver.resolution k).map (((sumLevels A).obj K).map θ)) _ x

/-- The resolution map commutes with the operators. -/
theorem resolvedProj_levelMap {n l : SimplexCategoryᵒᵖ} (θ : n ⟶ l)
    (x : (fibreLevel ((fibreResolution A).obj K) n).carrier) :
    resolvedProj K l (((fibreResolution A).obj K).1.levelMap
        (onlyPosition ((fibreResolution A).obj K)) θ x) =
      (sumModule K).map θ (resolvedProj K n x) := by
  rw [levelMap_fibreResolution]
  exact DGModuleOver.apply_resolutionMap_map (((sumLevels A).obj K).map θ) x

/-- The resolution of a map at a level. -/
theorem levelHom_fibreResolution_map {L : ModuleComplex (algebraRing A)} (f : K ⟶ L)
    (n : SimplexCategoryᵒᵖ) (x : (fibreLevel ((fibreResolution A).obj K) n).carrier) :
    levelHom ((fibreResolution A).map f).1
        (fibre_onlyPosition ((fibreResolution A).map f).1 (𝟙 A)
          (isHomLift_fibre ((fibreResolution A).map f))) n x =
      DGModuleOver.Hom.apply ((DGModuleOver.resolution k).map (((sumLevels A).map f).app n)) x :=
  ModuleTuple.extend_singleHom (R := dgAlgebras A n) (S := dgAlgebras A n)
    ((DGModuleOver.resolution k).map (((sumLevels A).map f).app n)) _ x

/-- The resolution map is natural in the complex. -/
theorem resolvedProj_levelHom {L : ModuleComplex (algebraRing A)} (f : K ⟶ L)
    (n : SimplexCategoryᵒᵖ) (x : (fibreLevel ((fibreResolution A).obj K) n).carrier) :
    resolvedProj L n (levelHom ((fibreResolution A).map f).1
        (fibre_onlyPosition ((fibreResolution A).map f).1 (𝟙 A)
          (isHomLift_fibre ((fibreResolution A).map f))) n x) =
      (sumHom f).app n (resolvedProj K n x) := by
  rw [levelHom_fibreResolution_map]
  exact DGModuleOver.apply_resolutionMap_map (((sumLevels A).map f).app n) x

/-- The resolution map in one degree. -/
noncomputable def counitTerm (m : ℤ) : degreeTerm ((fibreResolution A).obj K) m ⟶ K.X m :=
  PresheafOfModules.homMk
    { app := fun n => AddCommGrpCat.ofHom
        ((sumPart K n m).comp ((resolvedProj K n).comp
          (degreeValue ((fibreResolution A).obj K) m n)))
      naturality := fun n l θ => AddCommGrpCat.ext fun x =>
        (congrArg (sumPart K l m) (resolvedProj_levelMap K θ
          (degreeValue ((fibreResolution A).obj K) m n x))).trans (sumPart_map K θ _ m) }
    fun n r x => (congrArg (sumPart K n m) (resolvedProj_smul K n r
      (degreeValue ((fibreResolution A).obj K) m n x))).trans
        (DFinsupp.smul_apply (β := fun i => (K.X i).obj n) _ _ m)

/-- The values of the resolution map. -/
theorem counitTerm_apply (m : ℤ) (n : SimplexCategoryᵒᵖ)
    (x : (degreeTerm ((fibreResolution A).obj K) m).obj n) :
    (counitTerm K m).app n x =
      sumPart K n m (resolvedProj K n (degreeValue ((fibreResolution A).obj K) m n x)) :=
  rfl

/-- The resolution map of complexes. -/
noncomputable def counitHom : (fibreComplex A).obj ((fibreResolution A).obj K) ⟶ K where
  f := counitTerm K
  comm' i j h := PresheafOfModules.hom_ext fun n => ModuleCat.hom_ext (LinearMap.ext fun x => by
    obtain rfl : j = i - 1 := eq_sub_of_add_eq h
    refine (sumPart_sumDifferential_sub K n
      (resolvedProj K n (degreeValue ((fibreResolution A).obj K) i n x)) i).symm.trans ?_
    exact congrArg (sumPart K n (i - 1)) ((resolvedProj_d K n _).symm.trans
      (congrArg (resolvedProj K n) (degreeValue_d _ i (i - 1) h n x).symm)))

variable (A) in
/-- The natural map from the complexes of the resolutions. -/
noncomputable def resolutionCounit : fibreResolution A ⋙ fibreComplex A ⟶ 𝟭 _ where
  app K := counitHom K
  naturality K L f := HomologicalComplex.hom_ext _ _ fun m => PresheafOfModules.hom_ext fun n =>
    ModuleCat.hom_ext (LinearMap.ext fun x =>
      (congrArg (sumPart L n m) (resolvedProj_levelHom K f n
        (degreeValue ((fibreResolution A).obj K) m n x))).trans
          (sumPart_sumHom f n
            (resolvedProj K n (degreeValue ((fibreResolution A).obj K) m n x)) m))

/-- The resolution map is a quasi-isomorphism. -/
theorem quasiIso_resolutionCounit : QuasiIso ((resolutionCounit A).app K) := by
  refine (quasiIso_iff_forall_level _).2 fun m n => ?_
  let X := (fibreResolution A).obj K
  let π := resolvedProj K n
  obtain ⟨hs, hi⟩ := DGModuleOver.isAcyclicSurjection_resolutionMap (((sumLevels A).obj K).obj n)
  have hs' : ∀ (i : ℤ) (v : (K.X i).obj n),
      ∃ y : (fibreLevel X n).carrier, y ∈ (fibreLevel X n).deg i ∧ π y = sumOf K n i v :=
    fun i v => hs i (sumOf K n i v) ⟨v, rfl⟩
  have hi' : ∀ (i : ℤ) (y : (fibreLevel X n).carrier), y ∈ (fibreLevel X n).deg i → π y = 0 →
      (fibreLevel X n).d y = 0 → ∃ v : (fibreLevel X n).carrier,
        v ∈ (fibreLevel X n).deg (i + 1) ∧ π v = 0 ∧ (fibreLevel X n).d v = y := hi
  refine ⟨fun z hz => ?_, fun x w hx hw => ?_⟩
  · obtain ⟨y, hy, hyz⟩ := hs' m z
    obtain ⟨v, hv, hv₀, hdv⟩ := hi' (m - 1) _ ((fibreLevel X n).d_mem hy)
      ((resolvedProj_d K n y).trans ((congrArg ((sumDifferential K).app n) hyz).trans
        ((sumDifferential_sumOf n m z).trans ((congrArg (sumOf K n (m - 1)) hz).trans
          (map_zero _))))) ((fibreLevel X n).d_d y)
    rw [sub_add_cancel] at hv
    refine ⟨⟨y - v, sub_mem hy hv⟩, 0, degreeValue_injective X (m - 1) n ?_, ?_⟩
    · refine (degreeValue_d X m (m - 1) (sub_add_cancel m 1) n _).trans
        (Eq.trans ?_ (map_zero _).symm)
      exact (map_sub (fibreLevel X n).d y v).trans (sub_eq_zero.2 hdv.symm)
    · rw [map_zero, add_zero]
      have hπ : π (y - v) = sumOf K n m z := by rw [map_sub, hv₀, sub_zero, hyz]
      exact (sumPart_sumOf_same K n m z).symm.trans (congrArg (sumPart K n m) hπ).symm
  · obtain ⟨y, hy, hyw⟩ := hs' (m + 1) w
    have hx' : (fibreLevel X n).d (degreeValue X m n x) = 0 :=
      (degreeValue_d X m (m - 1) (sub_add_cancel m 1) n x).symm.trans
        ((congrArg (degreeValue X (m - 1) n) hx).trans (map_zero _))
    have hdy : (fibreLevel X n).d y ∈ (fibreLevel X n).deg m := by
      simpa using (fibreLevel X n).d_mem hy
    have key : ∀ (j : ℤ) (_ : j = m), sumOf K n j ((K.d (m + 1) j).app n w) =
        sumOf K n m ((K.d (m + 1) m).app n w) := by
      rintro j rfl
      rfl
    have hπx : π (degreeValue X m n x) = π ((fibreLevel X n).d y) :=
      (sumOf_sumPart_of_mem K (resolvedProj_mem K n x.2)).symm.trans
        ((congrArg (sumOf K n m) hw).trans (((sumDifferential_sumOf n (m + 1) w).trans
          (key _ (add_sub_cancel_right m 1))).symm.trans
            ((congrArg ((sumDifferential K).app n) hyw.symm).trans (resolvedProj_d K n y).symm)))
    obtain ⟨v, hv, -, hdv⟩ := hi' m (degreeValue X m n x - (fibreLevel X n).d y)
      (sub_mem x.2 hdy) ((map_sub π _ _).trans (sub_eq_zero.2 hπx))
      ((map_sub (fibreLevel X n).d _ _).trans
        ((congrArg₂ (· - ·) hx' ((fibreLevel X n).d_d y)).trans (sub_zero _)))
    refine ⟨⟨y + v, add_mem hy hv⟩, degreeValue_injective X m n ?_⟩
    refine Eq.trans ?_ (degreeValue_d X (m + 1) m rfl n _).symm
    exact ((map_add (fibreLevel X n).d y v).trans ((congrArg _ hdv).trans
      (add_sub_cancel _ _))).symm

end SimplicialModuleTuple

end DerivedGeometry
