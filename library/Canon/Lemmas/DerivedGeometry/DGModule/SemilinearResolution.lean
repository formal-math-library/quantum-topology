import Canon.Lemmas.DerivedGeometry.DGModule.Resolution
import Canon.Lemmas.DerivedGeometry.DGModule.SemilinearMaps

/-!
# The semifree resolution is functorial over varying algebras

The resolution of a dg module uses every cycle and every bounding element, so a semilinear map
carries generators to generators, stage by stage.  This makes the resolution a functor on pairs of
a dg algebra and a module, with the resolution map a natural transformation.

## Main definitions

* `DerivedGeometry.DGModuleOver.resolution`: the functor to pairs with a semifree module;
* `DerivedGeometry.DGModuleOver.resolutionMap`: the natural map, an acyclic surjection.
-/

universe u v

open CategoryTheory

namespace DerivedGeometry

variable {k : Type v} [CommRing k]

namespace DGModuleOver

open DGModule.Resolution SemifreeModule

variable {X Y Z : DGModuleOver.{u} k} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- The image of a homogeneous element. -/
def mapHomog (x : X.module.Homog) : Y.module.Homog :=
  ⟨x.degree, f.apply x.val, f.apply_mem x.mem⟩

theorem apply_zero : f.apply 0 = 0 := map_zero f.map.toLinearMap

/-- The map of the generators of the first stage. -/
def startBasisMap : StartBasis X.module → StartBasis Y.module
  | .inl z => .inl ⟨mapHomog f z.1, by
      rw [mapHomog, ← f.apply_d, z.2, apply_zero]⟩
  | .inr (.inl x) => .inr (.inl (mapHomog f x))
  | .inr (.inr x) => .inr (.inr (mapHomog f x))

/-- A map of the generators of the `n`-th stages over `f`. -/
structure StageMap (n : ℕ) where
  /-- The map of generators. -/
  h : (stage X.module n).M.basis → (stage Y.module n).M.basis
  degree_eq : ∀ i, (stage Y.module n).M.degree (h i) = (stage X.module n).M.degree i
  differential_eq : ∀ i, (stage Y.module n).M.differential (h i) =
    pushChain f.algHom h ((stage X.module n).M.differential i)
  value_eq : ∀ i, (stage Y.module n).f.toLinearMap ((stage Y.module n).M.gen (h i)).val =
    f.apply ((stage X.module n).f.toLinearMap ((stage X.module n).M.gen i).val)

namespace StageMap

variable {f} {n : ℕ} (S : StageMap f n)

/-- The map of stages. -/
noncomputable def hom : (stage X.module n).M.toDGModule ⟶
    (stage Y.module n).M.toDGModule.restrictScalars f.algHom :=
  semilinearMap f.algHom S.h S.degree_eq S.differential_eq

theorem value_chain (x : (stage X.module n).M.basis →₀ X.alg.carrier) :
    (stage Y.module n).f.toLinearMap (pushChain f.algHom S.h x) =
      f.apply ((stage X.module n).f.toLinearMap x) :=
  ((stage Y.module n).M.apply_eq_extend (stage Y.module n).f _).trans
    ((linearCombination_pushChain f.algHom S.h f.map S.value_eq x).trans
      (congrArg f.apply ((stage X.module n).M.apply_eq_extend (stage X.module n).f x).symm))

/-- The map of the cycles that are killed with their bounding elements. -/
noncomputable def killMap (q : Kill (stage X.module n)) : Kill (stage Y.module n) where
  z := ⟨q.z.degree, pushChain f.algHom S.h q.cycle,
    pushChain_mem f.algHom S.h S.degree_eq q.z.mem⟩
  w := f.apply q.w
  w_mem := f.apply_mem q.w_mem
  d_z := (S.hom.map_d q.z.val).symm.trans
    ((congrArg S.hom.toLinearMap q.d_z).trans (map_zero _))
  d_w := (f.apply_d q.w).symm.trans
    ((congrArg f.apply q.d_w).trans (S.value_chain q.cycle).symm)

/-- The map of the next stages. -/
noncomputable def next : StageMap f (n + 1) where
  h := Sum.map S.h S.killMap
  degree_eq := by
    rintro (i | q)
    exacts [S.degree_eq i, rfl]
  differential_eq := by
    rintro (i | q)
    · exact (congrArg (Finsupp.mapDomain Sum.inl) (S.differential_eq i)).trans
        (pushChain_mapDomain f.algHom S.h Sum.inl Sum.inl (Sum.map S.h S.killMap)
          (fun _ => rfl) _).symm
    · exact (pushChain_mapDomain f.algHom S.h Sum.inl Sum.inl (Sum.map S.h S.killMap)
          (fun _ => rfl) _).symm
  value_eq := by
    rintro (i | q)
    · exact (nextMap_gen (stage Y.module n) (Sum.inl (S.h i))).trans ((S.value_eq i).trans
        (congrArg f.apply (nextMap_gen (stage X.module n) (Sum.inl i)).symm))
    · exact (nextMap_gen (stage Y.module n) (Sum.inr (S.killMap q))).trans
        (congrArg f.apply (nextMap_gen (stage X.module n) (Sum.inr q)).symm)

end StageMap

/-- The map of the first stages. -/
noncomputable def startStageMap : StageMap f 0 where
  h := startBasisMap f
  degree_eq := by rintro (z | x | x) <;> rfl
  differential_eq := by
    rintro (z | x | x)
    · exact (map_zero (pushChain f.algHom (startBasisMap f))).symm
    · exact (pushChain_single f.algHom (startBasisMap f)
        (Sum.inr (Sum.inr x) : StartBasis X.module) 1).trans
          (congrArg _ (map_one f.algHom.toAlgHom)) |>.symm
    · exact (map_zero (pushChain f.algHom (startBasisMap f))).symm
  value_eq i := by
    refine (startMap_gen Y.module (startBasisMap f i)).trans
      (Eq.trans ?_ (congrArg f.apply (startMap_gen X.module i)).symm)
    rcases i with z | x | x
    exacts [rfl, rfl, (f.apply_d _).symm]

/-- The maps of all stages. -/
noncomputable def stageMap : ∀ n, StageMap f n
  | 0 => startStageMap f
  | n + 1 => (stageMap n).next

theorem killMap_ext {P : Approx X.module} {q q' : Kill P} (hd : q.z.degree = q'.z.degree)
    (hz : q.z.val = q'.z.val) (hw : q.w = q'.w) : q = q' := by
  obtain ⟨z, w, _, _, _⟩ := q
  obtain ⟨z', w', _, _, _⟩ := q'
  obtain rfl := DGModule.Homog.ext hd hz
  obtain rfl := hw
  rfl

theorem stageMap_id : ∀ n i, (stageMap (𝟙 X) n).h i = i
  | 0, i => by
    rcases i with z | x | x <;> rfl
  | n + 1, .inl i => congrArg Sum.inl (stageMap_id n i)
  | n + 1, .inr q => congrArg Sum.inr (killMap_ext rfl
      ((congrArg (fun h => pushChain (𝟙 X.alg) h q.cycle) (funext (stageMap_id n))).trans
        (pushChain_id q.cycle)) rfl)

theorem stageMap_comp : ∀ n i,
    (stageMap (f ≫ g) n).h i = (stageMap g n).h ((stageMap f n).h i)
  | 0, i => by
    rcases i with z | x | x <;> rfl
  | n + 1, .inl i => congrArg Sum.inl (stageMap_comp n i)
  | n + 1, .inr q => congrArg Sum.inr (killMap_ext rfl
      ((congrArg (fun h => pushChain (f.algHom ≫ g.algHom) h q.cycle)
        (funext (stageMap_comp n))).trans (pushChain_pushChain _ _ _ _ q.cycle).symm) rfl)

/-- The map of all generators. -/
noncomputable def totalBasisMap : Total X.module → Total Y.module
  | .inl i => .inl (startBasisMap f i)
  | .inr ⟨n, q⟩ => .inr ⟨n, (stageMap f n).killMap q⟩

theorem totalBasisMap_incl : ∀ n i,
    totalBasisMap f (incl X.module n i) = incl Y.module n ((stageMap f n).h i)
  | 0, _ => rfl
  | n + 1, .inl i => totalBasisMap_incl n i
  | _ + 1, .inr _ => rfl

theorem totalDegree_map (t : Total X.module) :
    totalDegree Y.module (totalBasisMap f t) = totalDegree X.module t := by
  obtain ⟨n, i, rfl⟩ := exists_incl X.module t
  rw [totalBasisMap_incl, totalDegree_incl, totalDegree_incl, (stageMap f n).degree_eq]

theorem totalDifferential_map (t : Total X.module) :
    totalDifferential Y.module (totalBasisMap f t) =
      pushChain f.algHom (totalBasisMap f) (totalDifferential X.module t) := by
  obtain ⟨n, i, rfl⟩ := exists_incl X.module t
  rw [totalBasisMap_incl, totalDifferential_incl, totalDifferential_incl,
    (stageMap f n).differential_eq,
    pushChain_mapDomain f.algHom (stageMap f n).h (incl X.module n) (incl Y.module n)
      (totalBasisMap f) (totalBasisMap_incl f n)]

theorem totalValue_map (t : Total X.module) :
    totalValue Y.module (totalBasisMap f t) = f.apply (totalValue X.module t) := by
  obtain ⟨n, i, rfl⟩ := exists_incl X.module t
  rw [totalBasisMap_incl, totalValue_incl, totalValue_incl, (stageMap f n).value_eq]

theorem totalBasisMap_id (t : Total X.module) : totalBasisMap (𝟙 X) t = t := by
  obtain ⟨n, i, rfl⟩ := exists_incl X.module t
  rw [totalBasisMap_incl, stageMap_id]

theorem totalBasisMap_comp (t : Total X.module) :
    totalBasisMap (f ≫ g) t = totalBasisMap g (totalBasisMap f t) := by
  obtain ⟨n, i, rfl⟩ := exists_incl X.module t
  rw [totalBasisMap_incl, totalBasisMap_incl, totalBasisMap_incl, stageMap_comp]

/-- The map of resolutions. -/
noncomputable def resolutionHom :
    (⟨X.alg, total X.module⟩ : SemifreeOver.{u} k) ⟶ ⟨Y.alg, total Y.module⟩ :=
  ⟨f.algHom, semilinearMap (M := total X.module) (M' := total Y.module) f.algHom
    (totalBasisMap f) (totalDegree_map f) (totalDifferential_map f)⟩

theorem resolutionHom_gen (t : Total X.module) :
    (resolutionHom f).apply ((total X.module).gen t).val =
      ((total Y.module).gen (totalBasisMap f t)).val :=
  (pushChain_single f.algHom (totalBasisMap f) t 1).trans
    (congrArg _ (map_one f.algHom.toAlgHom))

variable (k) in
/-- The semifree resolution, functorial in the algebra and the module. -/
noncomputable def resolution : DGModuleOver.{u} k ⥤ SemifreeOver.{u} k where
  obj X := ⟨X.alg, total X.module⟩
  map f := resolutionHom f
  map_id X := hom_ext_gen (M := total X.module) (Y := ⟨X.alg, (total X.module).toDGModule⟩) rfl
    fun t => (resolutionHom_gen (𝟙 X) t).trans
      (congrArg (fun t => ((total X.module).gen t).val) (totalBasisMap_id t))
  map_comp {X _ Z} f g := hom_ext_gen (M := total X.module)
    (Y := ⟨Z.alg, (total Z.module).toDGModule⟩) rfl fun t =>
      (resolutionHom_gen (f ≫ g) t).trans
        ((congrArg (fun t => ((total Z.module).gen t).val) (totalBasisMap_comp f g t)).trans
          ((congrArg (resolutionHom g).apply (resolutionHom_gen f t)).trans
            (resolutionHom_gen g _)).symm)

/-- The resolution map, over the identity of the algebra. -/
noncomputable def resolutionMap (X : DGModuleOver.{u} k) :
    ((resolution k).obj X).toDGModuleOver ⟶ X :=
  ⟨𝟙 X.alg,
    { toLinearMap :=
        { toFun := fun x => (totalMap X.module).toLinearMap x
          map_add' := (totalMap X.module).toLinearMap.map_add
          map_smul' := (totalMap X.module).toLinearMap.map_smul }
      map_mem := (totalMap X.module).map_mem
      map_d := (totalMap X.module).map_d }⟩

theorem resolutionMap_gen (t : Total X.module) :
    (resolutionMap X).apply ((total X.module).gen t).val = totalValue X.module t := by
  change (totalMap X.module).toLinearMap ((total X.module).gen t).val = _
  unfold totalMap
  exact SemifreeModule.lift_gen (M := total X.module) _ _ _ t

/-- The resolution map is natural. -/
theorem resolutionMap_naturality :
    (show ((resolution k).obj X).toDGModuleOver ⟶ ((resolution k).obj Y).toDGModuleOver from
      (resolution k).map f) ≫ resolutionMap Y = resolutionMap X ≫ f := by
  refine hom_ext_gen (M := total X.module) ?_ fun t => ?_
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact ((congrArg (resolutionMap Y).apply (resolutionHom_gen f t)).trans
      (resolutionMap_gen _)).trans
      ((totalValue_map f t).trans (congrArg f.apply (resolutionMap_gen t).symm))

/-- The resolution map is an acyclic surjection. -/
theorem isAcyclicSurjection_resolutionMap (X : DGModuleOver.{u} k) :
    DGModule.IsAcyclicSurjection (resolutionMap X).map :=
  isAcyclicSurjection_totalMap X.module

end DGModuleOver

end DerivedGeometry
