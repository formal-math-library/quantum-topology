import Canon.Lemmas.Algebra.SimplicialModules.CotensorTotal
import Canon.Lemmas.Algebra.SimplicialModules.HomologyTransfer
import Mathlib.Algebra.Order.Ring.GeomSum

/-!
# The homotopy-constant replacement of a complex of simplicial modules

The total complex `Q K` of the cotensors of `K` with all simplices is at the level `p` the
totalization of `K ^ Δ[p]`.  So `Q` takes total quasi-isomorphisms to quasi-isomorphisms, the map
`K → Q K` is a total quasi-isomorphism, and it is a quasi-isomorphism when `K` is already of the
form `Q K'`.

## Main results

* `SimplicialDifferential.quasiIso_cotensorTotal_map`.
* `SimplicialDifferential.totalQuasiIsos_toCotensorTotal`.
* `SimplicialDifferential.quasiIso_toCotensorTotal_cotensorTotal`.
-/

universe u

open CategoryTheory Opposite Simplicial DirectSum

namespace SimplicialDifferential

variable {A : SimplicialObject CommRingCat.{u}} {K L : ModuleComplex A}

section Generators

/-- An element of one bidegree in the sum of the total complex. -/
noncomputable def totalOf (K : ModuleComplex A) (p : SimplexCategoryᵒᵖ) (q : ℕ) (m : ℤ) :
    (cotensorObj (K.X m) ⦋q⦌).obj p →+ (sumModule (cotensorTotalObj K)).obj p :=
  (sumOf (cotensorTotalObj K) p ((q : ℤ) + m)).comp
    ((bidegreeInclusion K q m _ rfl).app p).hom.toAddMonoidHom

theorem sumOf_bidegreeInclusion (p : SimplexCategoryᵒᵖ) (q : ℕ) (m n : ℤ) (h : (q : ℤ) + m = n)
    (v : (cotensorObj (K.X m) ⦋q⦌).obj p) :
    sumOf (cotensorTotalObj K) p n ((bidegreeInclusion K q m n h).app p v) =
      totalOf K p q m v := by
  subst h
  rfl

/-- Additive maps out of the sum of the total complex agree when they agree on the bidegrees. -/
theorem total_addHom_ext {G : Type u} [AddCommGroup G] {p : SimplexCategoryᵒᵖ}
    {φ ψ : (sumModule (cotensorTotalObj K)).obj p →+ G}
    (h : ∀ (q : ℕ) (m : ℤ) v, φ (totalOf K p q m v) = ψ (totalOf K p q m v)) : φ = ψ := by
  refine DirectSum.addHom_ext (f := φ) (g := ψ) fun n x => ?_
  refine DFunLike.congr_fun (PresheafOfModules.familySum_addHom_ext
    (φ := φ.comp (sumOf (cotensorTotalObj K) p n)) (ψ := ψ.comp (sumOf (cotensorTotalObj K) p n))
    fun ⟨⟨(q, m), hn⟩⟩ v => ?_) x
  exact (congrArg φ (sumOf_bidegreeInclusion p q m n hn v)).trans ((h q m v).trans
    (congrArg ψ (sumOf_bidegreeInclusion p q m n hn v)).symm)

/-- The operators of a sum on an element of one degree. -/
theorem sumModule_map_sumOf (K : ModuleComplex A) {p p' : SimplexCategoryᵒᵖ} (θ : p ⟶ p') (n : ℤ)
    (v : (K.X n).obj p) :
    (sumModule K).map θ (sumOf K p n v) = sumOf K p' n ((K.X n).map θ v) :=
  (DirectSum.map_of (fun n => ((K.X n).presheaf.map θ).hom) n v :)

/-- The sum of the faces of an element of one degree. -/
theorem faceSum_sumOf (K : ModuleComplex A) (l : ℕ) (n : ℤ) (v : (K.X n).obj (op ⦋l + 1⦌)) :
    faceSum (sumModule K) l (sumOf K _ n v) = sumOf K _ n (faceSum (K.X n) l v) := by
  rw [faceSum_apply, faceSum_apply]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (map_sum (sumOf K _ n) _ _).symm
  exact (congrArg _ (sumModule_map_sumOf K _ n v)).trans (map_zsmul (sumOf K _ n) _ _).symm

theorem totalOf_map {p p' : SimplexCategoryᵒᵖ} (θ : p ⟶ p') (q : ℕ) (m : ℤ)
    (v : (cotensorObj (K.X m) ⦋q⦌).obj p) :
    (sumModule (cotensorTotalObj K)).map θ (totalOf K p q m v) =
      totalOf K p' q m ((cotensorObj (K.X m) ⦋q⦌).map θ v) :=
  (sumModule_map_sumOf (cotensorTotalObj K) θ _ _).trans (congrArg (sumOf (cotensorTotalObj K) p' _)
    (PresheafOfModules.naturality_apply (bidegreeInclusion K q m _ rfl) θ v).symm)

theorem faceSum_totalOf (l q : ℕ) (m : ℤ) (v : (cotensorObj (K.X m) ⦋q⦌).obj (op ⦋l + 1⦌)) :
    faceSum (sumModule (cotensorTotalObj K)) l (totalOf K _ q m v) =
      totalOf K _ q m (faceSum (cotensorObj (K.X m) ⦋q⦌) l v) :=
  (faceSum_sumOf (cotensorTotalObj K) l _ _).trans (congrArg (sumOf (cotensorTotalObj K) _ _)
    (app_faceSum _ (bidegreeInclusion K q m _ rfl) l v).symm)

theorem sumHom_totalOf (f : K ⟶ L) (p : SimplexCategoryᵒᵖ) (q : ℕ) (m : ℤ)
    (v : (cotensorObj (K.X m) ⦋q⦌).obj p) :
    (sumHom ((cotensorTotal A).map f)).app p (totalOf K p q m v) =
      totalOf L p q m ((cotensorMap (f.f m) ⦋q⦌).app p v) := by
  refine (sumHom_sumOf ((cotensorTotal A).map f) p _ _).trans (congrArg (sumOf _ p _) ?_)
  exact congrArg (fun η : cotensorObj (K.X m) ⦋q⦌ ⟶ totalTerm L _ => η.app p v)
    (bidegreeInclusion_map f q m _ rfl)

theorem app_zsmul_add {M N : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)} (a : ℤ)
    (f g : M ⟶ N) (p : SimplexCategoryᵒᵖ) (v : M.obj p) :
    (a • f + g).app p v = a • f.app p v + g.app p v := by
  rw [PresheafOfModules.add_app, PresheafOfModules.zsmul_app]
  rfl

theorem sumDifferential_totalOf_zero (p : SimplexCategoryᵒᵖ) (m : ℤ)
    (v : (cotensorObj (K.X m) ⦋0⦌).obj p) :
    (sumDifferential (cotensorTotalObj K)).app p (totalOf K p 0 m v) =
      totalOf K p 0 (m - 1) ((cotensorMap (K.d m (m - 1)) ⦋0⦌).app p v) := by
  refine (sumDifferential_sumOf p _ _).trans ?_
  refine Eq.trans (congrArg (sumOf (cotensorTotalObj K) p _) ?_)
    (sumOf_bidegreeInclusion p 0 (m - 1) (((0 : ℕ) : ℤ) + m - 1) (by omega) _)
  refine (congrArg (fun η : cotensorObj (K.X m) ⦋0⦌ ⟶ totalTerm K _ => η.app p v)
    (bidegreeInclusion_differential K 0 m _ _ rfl (sub_add_cancel _ 1))).trans ?_
  rw [bidegreeDifferential]
  simp only [facePart, add_zero, pow_zero, one_smul]
  rfl

theorem sumDifferential_totalOf_succ (p : SimplexCategoryᵒᵖ) (q : ℕ) (m : ℤ)
    (v : (cotensorObj (K.X m) ⦋q + 1⦌).obj p) :
    (sumDifferential (cotensorTotalObj K)).app p (totalOf K p (q + 1) m v) =
      ((-1 : ℤ) ^ (q + 1)) •
          totalOf K p (q + 1) (m - 1) ((cotensorMap (K.d m (m - 1)) ⦋q + 1⦌).app p v) +
        totalOf K p q m ((cotensorFace (K.X m) q).app p v) := by
  refine (sumDifferential_sumOf p _ _).trans ?_
  refine Eq.trans (congrArg (sumOf (cotensorTotalObj K) p _)
    (congrArg (fun η : cotensorObj (K.X m) ⦋q + 1⦌ ⟶ totalTerm K _ => η.app p v)
      (bidegreeInclusion_differential K (q + 1) m _ _ rfl (sub_add_cancel _ 1)))) ?_
  rw [bidegreeDifferential, facePart_succ]
  refine (congrArg (sumOf (cotensorTotalObj K) p _) (app_zsmul_add _ _ _ _ _)).trans ?_
  refine (map_add _ _ _).trans (congrArg₂ (· + ·)
    ((map_zsmul _ _ _).trans (congrArg _ ?_)) ?_)
  · exact sumOf_bidegreeInclusion p (q + 1) (m - 1) _ (by omega) _
  · exact sumOf_bidegreeInclusion p q m _ (by push_cast; omega) _

end Generators

section Levels

/-- The bidegrees of the sum of a level, sorted by the simplex. -/
noncomputable def toLevels (K : ModuleComplex A) (p : SimplexCategoryᵒᵖ) :
    (sumModule (cotensorTotalObj K)).obj p →+
      ⨁ q : ℕ, (sumModule ((cotensorComplex ⦋q⦌).obj K)).obj p :=
  DirectSum.toAddMonoid fun n => PresheafOfModules.familyAddDesc
      (M := bidegreeTerm K n) p fun x =>
    (DirectSum.of (fun q : ℕ => (sumModule ((cotensorComplex ⦋q⦌).obj K)).obj p) x.down.1.1).comp
      (sumOf ((cotensorComplex ⦋x.down.1.1⦌).obj K) p x.down.1.2)

/-- The sorted bidegrees, put back in the sum of the level. -/
noncomputable def ofLevels (K : ModuleComplex A) (p : SimplexCategoryᵒᵖ) :
    (⨁ q : ℕ, (sumModule ((cotensorComplex ⦋q⦌).obj K)).obj p) →+
      (sumModule (cotensorTotalObj K)).obj p :=
  DirectSum.toAddMonoid fun q => DirectSum.toAddMonoid fun m => totalOf K p q m

theorem toLevels_totalOf (p : SimplexCategoryᵒᵖ) (q : ℕ) (m : ℤ)
    (v : (cotensorObj (K.X m) ⦋q⦌).obj p) :
    toLevels K p (totalOf K p q m v) =
      DirectSum.of (fun q : ℕ => (sumModule ((cotensorComplex ⦋q⦌).obj K)).obj p) q
        (sumOf ((cotensorComplex ⦋q⦌).obj K) p m v) := by
  refine (DirectSum.toAddMonoid_of _ _ _).trans ?_
  exact PresheafOfModules.familyAddDesc_inclusion_apply (M := bidegreeTerm K ((q : ℤ) + m))
    _ ⟨⟨(q, m), rfl⟩⟩ v

theorem ofLevels_of (p : SimplexCategoryᵒᵖ) (q : ℕ) (m : ℤ)
    (v : (cotensorObj (K.X m) ⦋q⦌).obj p) :
    ofLevels K p (DirectSum.of (fun q : ℕ => (sumModule ((cotensorComplex ⦋q⦌).obj K)).obj p) q
        (sumOf ((cotensorComplex ⦋q⦌).obj K) p m v)) = totalOf K p q m v := by
  simp only [ofLevels, sumOf]
  erw [DirectSum.toAddMonoid_of, DirectSum.toAddMonoid_of]
  rfl

/-- The sum of a level of the total complex, as the sum over `q` of those of the cotensors. -/
noncomputable def levelEquiv (K : ModuleComplex A) (p : SimplexCategoryᵒᵖ) :
    (sumModule (cotensorTotalObj K)).obj p ≃+
      ⨁ q : ℕ, (sumModule ((cotensorComplex ⦋q⦌).obj K)).obj p :=
  AddMonoidHom.toAddEquiv (toLevels K p) (ofLevels K p)
    (total_addHom_ext fun q m v =>
      (congrArg (ofLevels K p) (toLevels_totalOf p q m v)).trans (ofLevels_of p q m v))
    (DirectSum.addHom_ext' fun q => DirectSum.addHom_ext fun m v =>
      (congrArg (toLevels K p) (ofLevels_of p q m v)).trans (toLevels_totalOf p q m v))

theorem levelEquiv_totalOf (p : SimplexCategoryᵒᵖ) (q : ℕ) (m : ℤ)
    (v : (cotensorObj (K.X m) ⦋q⦌).obj p) :
    levelEquiv K p (totalOf K p q m v) =
      DirectSum.of (fun q : ℕ => (sumModule ((cotensorComplex ⦋q⦌).obj K)).obj p) q
        (sumOf ((cotensorComplex ⦋q⦌).obj K) p m v) :=
  toLevels_totalOf p q m v

/-- Exchange of the level and the simplex, on sums. -/
noncomputable def flipSum (K : ModuleComplex A) (p : SimplexCategoryᵒᵖ) (q : ℕ) :
    (sumModule ((cotensorComplex ⦋q⦌).obj K)).obj p ≃+
      (sumModule ((cotensorComplex p.unop).obj K)).obj (op ⦋q⦌) :=
  DFinsupp.mapRange.addEquiv fun m => cotensorFlip (K.X m) ⦋q⦌ p.unop

/-- A level of the total complex is the totalization of a cotensor. -/
noncomputable def totalLevelEquiv (K : ModuleComplex A) (p : SimplexCategoryᵒᵖ) :
    (sumModule (cotensorTotalObj K)).obj p ≃+
      ⨁ q : ℕ, (sumModule ((cotensorComplex p.unop).obj K)).obj (op ⦋q⦌) :=
  (levelEquiv K p).trans (DFinsupp.mapRange.addEquiv fun q => flipSum K p q)

theorem totalLevelEquiv_totalOf (p : SimplexCategoryᵒᵖ) (q : ℕ) (m : ℤ)
    (v : (cotensorObj (K.X m) ⦋q⦌).obj p) :
    totalLevelEquiv K p (totalOf K p q m v) =
      DirectSum.of (fun q : ℕ => (sumModule ((cotensorComplex p.unop).obj K)).obj (op ⦋q⦌)) q
        (sumOf ((cotensorComplex p.unop).obj K) (op ⦋q⦌) m
          (cotensorFlip (K.X m) ⦋q⦌ p.unop v)) := by
  classical
  rw [totalLevelEquiv, AddEquiv.trans_apply, levelEquiv_totalOf]
  refine (DirectSum.map_of (fun q => (flipSum K p q).toAddMonoidHom) q _).trans ?_
  exact congrArg (DirectSum.of _ q)
    (DirectSum.map_of (fun m => (cotensorFlip (K.X m) ⦋q⦌ p.unop).toAddMonoidHom) m v)

private theorem sum_smul_app {C : Type*} [Category C] {R : Cᵒᵖ ⥤ RingCat.{u}}
    {M N : PresheafOfModules.{u} R} {ι : Type} (s : Finset ι) (c : ι → ℤ) (η : ι → (M ⟶ N))
    (p : Cᵒᵖ) (v : M.obj p) :
    (∑ i ∈ s, c i • η i).app p v = ∑ i ∈ s, c i • (η i).app p v := by
  let e : (M ⟶ N) →+ (M.obj p →+ N.obj p) :=
    AddMonoidHom.mk' (fun η => (η.app p).hom.toAddMonoidHom) fun _ _ => rfl
  refine (DFunLike.congr_fun ((map_sum e _ s).trans
    (Finset.sum_congr rfl fun i _ => map_zsmul e _ _)) v).trans ?_
  exact AddMonoidHom.finsetSum_apply _ _ _

theorem cotensorFace_apply (M : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)) (q : ℕ)
    (p : SimplexCategoryᵒᵖ) (v : (cotensorObj M ⦋q + 1⦌).obj p) :
    (cotensorFace M q).app p v = ∑ i : Fin (q + 2),
      ((-1 : ℤ) ^ (i : ℕ)) • ((cotensorPre (SimplexCategory.δ i)).app M).app p v :=
  sum_smul_app (M := cotensorSimplicial M _⦋q + 1⦌) (N := cotensorSimplicial M _⦋q⦌) _ _
    (fun i => (cotensorSimplicial M).δ i) p v

theorem cotensorFlip_cotensorFace (M : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat))
    (q : ℕ) (p : SimplexCategoryᵒᵖ) (v : (cotensorObj M ⦋q + 1⦌).obj p) :
    cotensorFlip M ⦋q⦌ p.unop ((cotensorFace M q).app p v) =
      faceSum (cotensorObj M p.unop) q (cotensorFlip M ⦋q + 1⦌ p.unop v) := by
  rw [faceSum_apply]
  refine (congrArg _ (cotensorFace_apply M q p v)).trans ((map_sum _ _ _).trans
    (Finset.sum_congr rfl fun i _ => (map_zsmul _ _ _).trans (congrArg _ ?_)))
  exact cotensor_ext M p.unop fun _ _ _ => rfl

theorem cotensorFlip_map {M N : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)}
    (g : M ⟶ N) (q : SimplexCategory) (p : SimplexCategoryᵒᵖ) (v : (cotensorObj M q).obj p) :
    cotensorFlip N q p.unop ((cotensorMap g q).app p v) =
      (cotensorMap g p.unop).app (op q) (cotensorFlip M q p.unop v) :=
  cotensor_ext N p.unop fun _ _ _ => rfl

/-- The differential of a level of the total complex is the total differential. -/
theorem totalLevelEquiv_sumDifferential (p : SimplexCategoryᵒᵖ)
    (x : (sumModule (cotensorTotalObj K)).obj p) :
    totalLevelEquiv K p ((sumDifferential (cotensorTotalObj K)).app p x) =
      totalMap _ (sumDifferential ((cotensorComplex p.unop).obj K)) (totalLevelEquiv K p x) := by
  classical
  refine DFunLike.congr_fun (total_addHom_ext
    (φ := (totalLevelEquiv K p).toAddMonoidHom.comp
      ((sumDifferential (cotensorTotalObj K)).app p).hom.toAddMonoidHom)
    (ψ := (totalMap _ (sumDifferential ((cotensorComplex p.unop).obj K))).comp
      (totalLevelEquiv K p).toAddMonoidHom) fun q m v => ?_) x
  change totalLevelEquiv K p ((sumDifferential (cotensorTotalObj K)).app p (totalOf K p q m v)) =
    totalMap _ _ (totalLevelEquiv K p (totalOf K p q m v))
  rw [totalLevelEquiv_totalOf, totalMap, DirectSum.toAddMonoid_of, AddMonoidHom.add_apply]
  cases q with
  | zero =>
    rw [sumDifferential_totalOf_zero, totalLevelEquiv_totalOf, AddMonoidHom.zero_apply, add_zero,
      pow_zero, one_smul, AddMonoidHom.comp_apply]
    exact congrArg (DirectSum.of _ 0)
      ((congrArg (sumOf ((cotensorComplex p.unop).obj K) _ _) (cotensorFlip_map _ _ _ v)).trans
        (sumDifferential_sumOf (K := (cotensorComplex p.unop).obj K) (op ⦋0⦌) m _).symm)
  | succ q =>
    rw [sumDifferential_totalOf_succ, map_add, map_zsmul, totalLevelEquiv_totalOf,
      totalLevelEquiv_totalOf, AddMonoidHom.smul_apply, AddMonoidHom.comp_apply,
      AddMonoidHom.comp_apply]
    refine congrArg₂ (· + ·) (congrArg _ (congrArg (DirectSum.of _ (q + 1))
      ((congrArg (sumOf ((cotensorComplex p.unop).obj K) _ _) (cotensorFlip_map _ _ _ v)).trans
        (sumDifferential_sumOf (K := (cotensorComplex p.unop).obj K) (op ⦋q + 1⦌) m _).symm)))
      (congrArg (DirectSum.of _ q) ?_)
    refine Eq.trans ?_ (faceSum_sumOf ((cotensorComplex p.unop).obj K) q m _).symm
    exact congrArg _ (cotensorFlip_cotensorFace (K.X m) q p v)

theorem totalLevelEquiv_sumHom (f : K ⟶ L) (p : SimplexCategoryᵒᵖ)
    (x : (sumModule (cotensorTotalObj K)).obj p) :
    totalLevelEquiv L p ((sumHom ((cotensorTotal A).map f)).app p x) =
      totalHom _ (sumHom ((cotensorComplex p.unop).map f)) (totalLevelEquiv K p x) := by
  classical
  refine DFunLike.congr_fun (total_addHom_ext
    (φ := (totalLevelEquiv L p).toAddMonoidHom.comp
      ((sumHom ((cotensorTotal A).map f)).app p).hom.toAddMonoidHom)
    (ψ := (totalHom _ (sumHom ((cotensorComplex p.unop).map f))).comp
      (totalLevelEquiv K p).toAddMonoidHom) fun q m v => ?_) x
  change totalLevelEquiv L p ((sumHom ((cotensorTotal A).map f)).app p (totalOf K p q m v)) =
    totalHom _ _ (totalLevelEquiv K p (totalOf K p q m v))
  rw [sumHom_totalOf, totalLevelEquiv_totalOf, totalLevelEquiv_totalOf]
  refine Eq.trans ?_ (DirectSum.map_of _ q _).symm
  exact congrArg (DirectSum.of _ q)
    ((congrArg (sumOf ((cotensorComplex p.unop).obj L) _ _) (cotensorFlip_map _ _ _ v)).trans
      (sumHom_sumOf ((cotensorComplex p.unop).map f) (op ⦋q⦌) m _).symm)

/-- Cotensors keep total quasi-isomorphisms. -/
theorem totalQuasiIsos_cotensorComplex_map {f : K ⟶ L} (hf : totalQuasiIsos A f)
    (p : SimplexCategory) : totalQuasiIsos A ((cotensorComplex p).map f) := by
  refine totalQuasiIsos_of_comp (totalQuasiIsos_constants p K) ?_
  have h : f ≫ constantsComplex p L = constantsComplex p K ≫ (cotensorComplex p).map f :=
    HomologicalComplex.hom_ext _ _ fun n => (constants p).naturality (f.f n)
  rw [← h]
  exact (totalQuasiIsos A).comp_mem _ _ hf (totalQuasiIsos_constants p L)

/-- **The total complex of cotensors takes total quasi-isomorphisms to quasi-isomorphisms.** -/
theorem quasiIso_cotensorTotal_map {f : K ⟶ L} (hf : totalQuasiIsos A f) :
    QuasiIso ((cotensorTotal A).map f) := by
  refine quasiIso_of_forall_isHomologyEquiv _ fun p => ?_
  refine IsHomologyEquiv.of_square (F := (totalLevelEquiv K p).symm.toAddMonoidHom)
    (F' := (totalLevelEquiv L p).symm.toAddMonoidHom) (totalLevelEquiv K p).symm.bijective
    (totalLevelEquiv L p).symm.bijective (fun x => ?_) (fun x => ?_) (fun x => ?_)
    (totalQuasiIsos_cotensorComplex_map hf p.unop)
  · refine (totalLevelEquiv K p).symm_apply_eq.2 ?_
    exact ((totalLevelEquiv_sumDifferential p _).trans
      (congrArg _ ((totalLevelEquiv K p).apply_symm_apply x))).symm
  · refine (totalLevelEquiv L p).symm_apply_eq.2 ?_
    exact ((totalLevelEquiv_sumDifferential p _).trans
      (congrArg _ ((totalLevelEquiv L p).apply_symm_apply x))).symm
  · refine ((totalLevelEquiv L p).symm_apply_eq.2 ?_).symm
    exact ((totalLevelEquiv_sumHom f p _).trans
      (congrArg _ ((totalLevelEquiv K p).apply_symm_apply x))).symm

end Levels

section Columns

/-- A map of complexes between the values of two functors, given in every degree. -/
private def homOfSquares {C : Type*} [Category C] [Preadditive C] {F G : C ⥤ C} [F.Additive]
    [G.Additive] {K : ChainComplex C ℤ} (f : ∀ i, F.obj (K.X i) ⟶ G.obj (K.X i))
    (h : ∀ i j, CommSq (f i) (F.map (K.d i j)) (G.map (K.d i j)) (f j)) :
    (F.mapHomologicalComplex _).obj K ⟶ (G.mapHomologicalComplex _).obj K where
  f := f
  comm' i j _ := (h i j).w

/-- The alternating sum of the precompositions with the faces, for complexes. -/
noncomputable def faceComplex (K : ModuleComplex A) (q : ℕ) :
    (cotensorComplex ⦋q + 1⦌).obj K ⟶ (cotensorComplex ⦋q⦌).obj K :=
  homOfSquares (fun m => cotensorFace (K.X m) q) fun i j =>
    CommSq.mk (g := cotensorMap (K.d i j) _) (cotensorFace_naturality (K.d i j) q)

/-- The alternating signs of an even last index add up to one. -/
theorem sum_neg_one_pow_of_odd {q : ℕ} (hq : Odd q) :
    ∑ i : Fin (q + 2), ((-1 : ℤ) ^ (i : ℕ)) = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (-1 : ℤ) ^ i), neg_one_geom_sum,
    if_neg (by simpa [Nat.even_add, Nat.not_even_iff_odd] using hq)]

/-- An alternating sum of an odd number of faces after the constants is the constants. -/
theorem constantsComplex_comp_faceComplex (K : ModuleComplex A) {q : ℕ} (hq : Odd q) :
    constantsComplex ⦋q + 1⦌ K ≫ faceComplex K q = constantsComplex ⦋q⦌ K := by
  refine HomologicalComplex.hom_ext _ _ fun m => ?_
  change constantsApp (K.X m) ⦋q + 1⦌ ≫ cotensorFace (K.X m) q = constantsApp (K.X m) ⦋q⦌
  refine PresheafOfModules.hom_ext fun p => ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
  refine (cotensorFace_apply (K.X m) q p _).trans ?_
  refine (Finset.sum_congr rfl fun i _ => congrArg _ (congrArg (fun η => η.app p v)
    (congrArg (fun ζ => NatTrans.app ζ (K.X m))
      (constants_comp_cotensorPre (A := A) (SimplexCategory.δ i))))).trans ?_
  refine (Finset.sum_smul (R := ℤ) (f := fun i : Fin (q + 2) => (-1 : ℤ) ^ (i : ℕ))
    (x := ((constants ⦋q⦌).app (K.X m)).app p v)).symm.trans ?_
  rw [sum_neg_one_pow_of_odd hq, one_smul]
  rfl

/-- The faces of every second simplex are total quasi-isomorphisms. -/
theorem totalQuasiIsos_faceComplex (K : ModuleComplex A) {q : ℕ} (hq : Odd q) :
    totalQuasiIsos A (faceComplex K q) := by
  refine totalQuasiIsos_of_comp (totalQuasiIsos_constants ⦋q + 1⦌ K) ?_
  rw [constantsComplex_comp_faceComplex K hq]
  exact totalQuasiIsos_constants ⦋q⦌ K

/-- The columns of the totalization of the total complex. -/
abbrev Column (K : ModuleComplex A) (q : ℕ) : Type u :=
  ⨁ l : ℕ, (sumModule ((cotensorComplex ⦋q⦌).obj K)).obj (op ⦋l⦌)

/-- The differential of a column. -/
noncomputable abbrev columnMap (K : ModuleComplex A) (q : ℕ) : Column K q →+ Column K q :=
  totalMap _ (sumDifferential ((cotensorComplex ⦋q⦌).obj K))

/-- The maps between neighbouring columns. -/
noncomputable abbrev columnFace (K : ModuleComplex A) (q : ℕ) : Column K (q + 1) →+ Column K q :=
  totalHom _ (sumHom (faceComplex K q))

theorem columnFace_columnFace (K : ModuleComplex A) (q : ℕ) (x : Column K (q + 1 + 1)) :
    columnFace K q (columnFace K (q + 1) x) = 0 := by
  refine DFinsupp.ext fun l => ?_
  rw [totalHom_apply, totalHom_apply]
  refine sum_ext _ fun n => ?_
  rw [sumPart_sumHom, sumPart_sumHom]
  refine Eq.trans ?_ (map_zero (sumPart ((cotensorComplex ⦋q⦌).obj K) (op ⦋l⦌) n)).symm
  exact congrArg (fun η : cotensorObj (K.X n) ⦋q + 1 + 1⦌ ⟶ cotensorObj (K.X n) ⦋q⦌ =>
    η.app (op ⦋l⦌) (sumPart ((cotensorComplex ⦋q + 1 + 1⦌).obj K) (op ⦋l⦌) n (x l)))
      (cotensorFace_comp_cotensorFace (K.X n) q)

/-- **The zeroth column is the whole totalization up to homology.** -/
theorem isHomologyEquiv_column_zero (K : ModuleComplex A) :
    IsHomologyEquiv (columnMap K 0) (columnTotal (columnMap K) (columnFace K))
      (DirectSum.of (Column K) 0) :=
  isHomologyEquiv_zero_column (columnMap K) (columnFace K)
    (fun q => totalMap_totalMap _ _ (sumDifferential_comp_self _))
    (fun q => totalHom_sumHom_totalMap (faceComplex K q)) (columnFace_columnFace K)
    fun i => totalQuasiIsos_faceComplex K ⟨i, rfl⟩

/-- The totalization of the total complex, in columns, with the sign of the two indices. -/
noncomputable def columnsEquiv (K : ModuleComplex A) :
    (⨁ l : ℕ, (sumModule (cotensorTotalObj K)).obj (op ⦋l⦌)) ≃+ ⨁ q : ℕ, Column K q := by
  classical
  refine AddMonoidHom.toAddEquiv
    (DirectSum.toAddMonoid fun l => (DirectSum.toAddMonoid fun q : ℕ => ((-1 : ℤ) ^ (l * q)) •
      (DirectSum.of (Column K) q).comp (DirectSum.of _ l)).comp
        (levelEquiv K (op ⦋l⦌)).toAddMonoidHom)
    (DirectSum.toAddMonoid fun q => DirectSum.toAddMonoid fun l => ((-1 : ℤ) ^ (l * q)) •
      (DirectSum.of (fun l : ℕ => (sumModule (cotensorTotalObj K)).obj (op ⦋l⦌)) l).comp
        ((levelEquiv K (op ⦋l⦌)).symm.toAddMonoidHom.comp (DirectSum.of _ q))) ?_ ?_
  · refine DirectSum.addHom_ext' fun l => total_addHom_ext fun q m v => ?_
    simp only [AddMonoidHom.comp_apply, DirectSum.toAddMonoid_of, AddEquiv.coe_toAddMonoidHom,
      levelEquiv_totalOf, AddMonoidHom.smul_apply, map_zsmul, smul_smul, ← mul_pow, neg_one_mul,
      neg_neg, one_pow, one_smul, AddMonoidHom.id_apply]
    rw [← levelEquiv_totalOf, AddEquiv.symm_apply_apply]
  · refine DirectSum.addHom_ext' fun q => DirectSum.addHom_ext fun l x => ?_
    simp only [AddMonoidHom.comp_apply, DirectSum.toAddMonoid_of, AddEquiv.coe_toAddMonoidHom,
      AddMonoidHom.smul_apply, map_zsmul, AddEquiv.apply_symm_apply, smul_smul, ← mul_pow,
      neg_one_mul, neg_neg, one_pow, one_smul, AddMonoidHom.id_apply]

theorem columnsEquiv_totalOf (l q : ℕ) (m : ℤ) (v : (cotensorObj (K.X m) ⦋q⦌).obj (op ⦋l⦌)) :
    columnsEquiv K (DirectSum.of (fun l : ℕ => (sumModule (cotensorTotalObj K)).obj (op ⦋l⦌)) l
        (totalOf K _ q m v)) =
      ((-1 : ℤ) ^ (l * q)) • DirectSum.of (Column K) q (DirectSum.of _ l
        (sumOf ((cotensorComplex ⦋q⦌).obj K) (op ⦋l⦌) m v)) := by
  classical
  simp only [columnsEquiv, AddMonoidHom.toAddEquiv_apply, DirectSum.toAddMonoid_of,
    AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, levelEquiv_totalOf,
    AddMonoidHom.smul_apply]

theorem totalMap_of_zero (M : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)) (d : M ⟶ M)
    (y : M.obj (op ⦋0⦌)) :
    totalMap M d (DirectSum.of (fun l : ℕ => M.obj (op ⦋l⦌)) 0 y) =
      DirectSum.of (fun l : ℕ => M.obj (op ⦋l⦌)) 0 (d.app (op ⦋0⦌) y) := by
  simp [totalMap]

theorem totalMap_of_succ (M : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)) (d : M ⟶ M)
    (l : ℕ) (y : M.obj (op ⦋l + 1⦌)) :
    totalMap M d (DirectSum.of (fun l : ℕ => M.obj (op ⦋l⦌)) (l + 1) y) =
      ((-1 : ℤ) ^ (l + 1)) •
          DirectSum.of (fun l : ℕ => M.obj (op ⦋l⦌)) (l + 1) (d.app (op ⦋l + 1⦌) y) +
        DirectSum.of (fun l : ℕ => M.obj (op ⦋l⦌)) l (faceSum M l y) := by
  simp [totalMap]

theorem columnTotal_of_zero {G : ℕ → Type u} [∀ q, AddCommGroup (G q)] (d : ∀ q, G q →+ G q)
    (F : ∀ q, G (q + 1) →+ G q) (y : G 0) :
    columnTotal d F (DirectSum.of G 0 y) = DirectSum.of G 0 (d 0 y) := by
  simp [columnTotal]

theorem columnTotal_of_succ {G : ℕ → Type u} [∀ q, AddCommGroup (G q)] (d : ∀ q, G q →+ G q)
    (F : ∀ q, G (q + 1) →+ G q) (q : ℕ) (y : G (q + 1)) :
    columnTotal d F (DirectSum.of G (q + 1) y) =
      ((-1 : ℤ) ^ (q + 1)) • DirectSum.of G (q + 1) (d (q + 1) y) + DirectSum.of G q (F q y) := by
  simp [columnTotal]

/-- The differential of the totalization is that of the columns. -/
theorem columnsEquiv_totalMap (x : ⨁ l : ℕ, (sumModule (cotensorTotalObj K)).obj (op ⦋l⦌)) :
    columnsEquiv K (totalMap _ (sumDifferential (cotensorTotalObj K)) x) =
      columnTotal (columnMap K) (columnFace K) (columnsEquiv K x) := by
  refine DFunLike.congr_fun (f := (columnsEquiv K).toAddMonoidHom.comp
    (totalMap _ (sumDifferential (cotensorTotalObj K))))
    (g := (columnTotal (columnMap K) (columnFace K)).comp (columnsEquiv K).toAddMonoidHom)
    (DirectSum.addHom_ext' fun l => total_addHom_ext fun q m v => ?_) x
  change columnsEquiv K (totalMap _ _ (DirectSum.of _ l (totalOf K _ q m v))) =
    columnTotal _ _ (columnsEquiv K (DirectSum.of _ l (totalOf K _ q m v)))
  have hface : ∀ (q l : ℕ) (v : (cotensorObj (K.X m) ⦋q + 1⦌).obj (op ⦋l⦌)),
      columnFace K q (DirectSum.of _ l (sumOf ((cotensorComplex ⦋q + 1⦌).obj K) _ m v)) =
        DirectSum.of _ l (sumOf ((cotensorComplex ⦋q⦌).obj K) _ m
          ((cotensorFace (K.X m) q).app (op ⦋l⦌) v)) := fun q l v =>
    (DirectSum.map_of _ l _).trans (congrArg _ (sumHom_sumOf (faceComplex K q) _ m v))
  have hdiff : ∀ (q l : ℕ) (v : (cotensorObj (K.X m) ⦋q⦌).obj (op ⦋l⦌)),
      (sumDifferential ((cotensorComplex ⦋q⦌).obj K)).app (op ⦋l⦌)
          (sumOf ((cotensorComplex ⦋q⦌).obj K) _ m v) =
        sumOf ((cotensorComplex ⦋q⦌).obj K) _ (m - 1)
          ((cotensorMap (K.d m (m - 1)) ⦋q⦌).app (op ⦋l⦌) v) := fun q l v =>
    sumDifferential_sumOf (K := (cotensorComplex ⦋q⦌).obj K) (op ⦋l⦌) m v
  have hfs : ∀ (q l : ℕ) (v : (cotensorObj (K.X m) ⦋q⦌).obj (op ⦋l + 1⦌)),
      faceSum (sumModule ((cotensorComplex ⦋q⦌).obj K)) l
          (sumOf ((cotensorComplex ⦋q⦌).obj K) _ m v) =
        sumOf ((cotensorComplex ⦋q⦌).obj K) _ m (faceSum (cotensorObj (K.X m) ⦋q⦌) l v) :=
    fun q l v => faceSum_sumOf ((cotensorComplex ⦋q⦌).obj K) l m v
  cases l with
  | zero =>
    cases q with
    | zero =>
      simp only [totalMap_of_zero, sumDifferential_totalOf_zero, columnsEquiv_totalOf, mul_zero,
        pow_zero, one_smul, columnTotal_of_zero, columnMap, hdiff]
    | succ q =>
      simp only [totalMap_of_zero, sumDifferential_totalOf_succ, map_add, map_zsmul,
        columnsEquiv_totalOf, zero_mul, pow_zero, one_smul, columnTotal_of_succ, columnMap, hdiff,
        hface]
  | succ l =>
    cases q with
    | zero =>
      simp only [totalMap_of_succ, sumDifferential_totalOf_zero, faceSum_totalOf, map_add,
        map_zsmul, columnsEquiv_totalOf, mul_zero, pow_zero, one_smul, columnTotal_of_zero,
        columnMap, hdiff, hfs]
    | succ q =>
      simp only [totalMap_of_succ, sumDifferential_totalOf_succ, faceSum_totalOf, map_add,
        map_zsmul, columnsEquiv_totalOf, smul_add, smul_smul, columnTotal_of_succ, columnMap,
        hdiff, hfs, hface]
      have hs : ((-1 : ℤ) ^ (l * (q + 1))) =
          (-1) ^ ((l + 1) * (q + 1)) * (-1) ^ (q + 1) := by
        rw [← pow_add, show (l + 1) * (q + 1) + (q + 1) = l * (q + 1) + 2 * (q + 1) by ring,
          pow_add, pow_mul (-1 : ℤ) 2]
        simp
      rw [hs]
      match_scalars <;> ring

theorem sumHom_toCotensorTotal (l : ℕ) (n : ℤ) (y : (K.X n).obj (op ⦋l⦌)) :
    (sumHom (toCotensorTotalApp K)).app (op ⦋l⦌) (sumOf K _ n y) =
      totalOf K _ 0 n ((constantsApp (K.X n) ⦋0⦌).app _ y) :=
  (sumHom_sumOf (toCotensorTotalApp K) _ n y).trans (sumOf_bidegreeInclusion _ 0 n n (by simp) _)

/-- **A complex maps to the total complex of its cotensors by a total quasi-isomorphism.** -/
theorem totalQuasiIsos_toCotensorTotal (K : ModuleComplex A) :
    totalQuasiIsos A ((toCotensorTotal A).app K) := by
  have h := IsHomologyEquiv.comp (DW := columnTotal (columnMap K) (columnFace K))
    (G' := DirectSum.of (Column K) 0) (totalHom_sumHom_totalMap (constantsComplex ⦋0⦌ K))
    (fun x => (columnTotal_of_zero (columnMap K) (columnFace K) x).symm)
    (totalQuasiIsos_constants ⦋0⦌ K) (isHomologyEquiv_column_zero K)
  refine IsHomologyEquiv.of_square (F := AddMonoidHom.id _)
    (F' := (columnsEquiv K).symm.toAddMonoidHom) Function.bijective_id
    (columnsEquiv K).symm.bijective (fun _ => rfl) (fun x => ?_) (fun x => ?_) h
  · refine (columnsEquiv K).symm_apply_eq.2 ?_
    exact ((columnsEquiv_totalMap _).trans
      (congrArg _ ((columnsEquiv K).apply_symm_apply x))).symm
  · refine ((columnsEquiv K).symm_apply_eq.2 ?_).symm
    classical
    refine DFunLike.congr_fun (f := (DirectSum.of (Column K) 0).comp
        (totalHom _ (sumHom (constantsComplex ⦋0⦌ K))))
      (g := (columnsEquiv K).toAddMonoidHom.comp (totalHom _ (sumHom (toCotensorTotalApp K))))
      (DirectSum.addHom_ext' fun l => DirectSum.addHom_ext fun n y => ?_) x
    change DirectSum.of (Column K) 0 (totalHom _ _ (DirectSum.of _ l (sumOf K _ n y))) =
      columnsEquiv K (totalHom _ _ (DirectSum.of _ l (sumOf K _ n y)))
    rw [totalHom, DirectSum.map_of, totalHom, DirectSum.map_of, LinearMap.toAddMonoidHom_coe,
      LinearMap.toAddMonoidHom_coe]
    erw [sumHom_toCotensorTotal, sumHom_sumOf, columnsEquiv_totalOf]
    simp
    rfl

end Columns

section Constant

/-- The operators of the total complex are bijective on homology. -/
theorem isHomologyEquiv_cotensorTotal_map (K : ModuleComplex A) {p p' : SimplexCategoryᵒᵖ}
    (θ : p ⟶ p') :
    IsHomologyEquiv ((sumDifferential (cotensorTotalObj K)).app p).hom.toAddMonoidHom
      ((sumDifferential (cotensorTotalObj K)).app p').hom.toAddMonoidHom
      ((sumModule (cotensorTotalObj K)).presheaf.map θ).hom := by
  classical
  let P : (cotensorComplex p.unop).obj K ⟶ (cotensorComplex p'.unop).obj K :=
    (NatTrans.mapHomologicalComplex (cotensorPre θ.unop) _).app K
  have hP : totalQuasiIsos A P := by
    refine totalQuasiIsos_of_comp (totalQuasiIsos_constants p.unop K) ?_
    rw [show constantsComplex p.unop K ≫ P = constantsComplex p'.unop K from
      HomologicalComplex.hom_ext _ _ fun n =>
        congrArg (fun ζ => NatTrans.app ζ (K.X n)) (constants_comp_cotensorPre (A := A) θ.unop)]
    exact totalQuasiIsos_constants p'.unop K
  refine IsHomologyEquiv.of_square (F := (totalLevelEquiv K p).symm.toAddMonoidHom)
    (F' := (totalLevelEquiv K p').symm.toAddMonoidHom) (totalLevelEquiv K p).symm.bijective
    (totalLevelEquiv K p').symm.bijective (fun x => ?_) (fun x => ?_) (fun x => ?_) hP
  · refine (totalLevelEquiv K p).symm_apply_eq.2 ?_
    exact ((totalLevelEquiv_sumDifferential p _).trans
      (congrArg _ ((totalLevelEquiv K p).apply_symm_apply x))).symm
  · refine (totalLevelEquiv K p').symm_apply_eq.2 ?_
    exact ((totalLevelEquiv_sumDifferential p' _).trans
      (congrArg _ ((totalLevelEquiv K p').apply_symm_apply x))).symm
  · refine ((totalLevelEquiv K p').symm_apply_eq.2 ?_).symm
    obtain ⟨y, rfl⟩ := (totalLevelEquiv K p).surjective x
    simp only [AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
    refine DFunLike.congr_fun (total_addHom_ext
      (φ := (totalHom _ (sumHom P)).comp (totalLevelEquiv K p).toAddMonoidHom)
      (ψ := (totalLevelEquiv K p').toAddMonoidHom.comp
        ((sumModule (cotensorTotalObj K)).presheaf.map θ).hom) fun q m v => ?_) y
    change totalHom _ _ (totalLevelEquiv K p (totalOf K p q m v)) =
      totalLevelEquiv K p' ((sumModule (cotensorTotalObj K)).map θ (totalOf K p q m v))
    rw [totalOf_map, totalLevelEquiv_totalOf]
    refine Eq.trans ?_ (totalLevelEquiv_totalOf p' q m _).symm
    refine (DirectSum.map_of _ q _).trans ?_
    refine congrArg (DirectSum.of _ q) ((sumHom_sumOf P (op ⦋q⦌) m _).trans ?_)
    exact congrArg _ (cotensor_ext (K.X m) p'.unop fun _ _ _ => rfl)

/-- The totalization of a complex whose operators are bijective on homology is its level zero up
to homology. -/
theorem isHomologyEquiv_level_zero (M : ModuleComplex A)
    (hM : ∀ (p p' : SimplexCategoryᵒᵖ) (θ : p ⟶ p'),
      IsHomologyEquiv ((sumDifferential M).app p).hom.toAddMonoidHom
        ((sumDifferential M).app p').hom.toAddMonoidHom ((sumModule M).presheaf.map θ).hom) :
    IsHomologyEquiv ((sumDifferential M).app (op ⦋0⦌)).hom.toAddMonoidHom
      (totalMap _ (sumDifferential M))
      (DirectSum.of (fun l : ℕ => (sumModule M).obj (op ⦋l⦌)) 0) := by
  let d : ∀ l : ℕ, (sumModule M).obj (op ⦋l⦌) →+ (sumModule M).obj (op ⦋l⦌) :=
    fun l => ((sumDifferential M).app (op ⦋l⦌)).hom.toAddMonoidHom
  have e : totalMap _ (sumDifferential M) = columnTotal d (faceSum (sumModule M)) :=
    AddMonoidHom.ext fun x => DFinsupp.ext fun l =>
      (totalMap_apply _ _ x l).trans (columnTotal_apply d _ x l).symm
  rw [e]
  refine isHomologyEquiv_zero_column d _ (fun l x => ?_) (fun l x => ?_)
    (fun l x => faceSum_faceSum _ l x) fun i => ?_
  · exact congrArg (fun φ : sumModule M ⟶ sumModule M => φ.app (op ⦋l⦌) x)
      (sumDifferential_comp_self M)
  · exact (app_faceSum _ (sumDifferential M) l x).symm
  · let c (l : ℕ) : op ⦋0⦌ ⟶ op ⦋l⦌ := (SimplexCategory.const ⦋l⦌ ⦋0⦌ 0).op
    have hc : ∀ (l : ℕ) (x : (sumModule M).obj (op ⦋0⦌)),
        ((sumModule M).presheaf.map (c l)).hom (d 0 x) =
          d l (((sumModule M).presheaf.map (c l)).hom x) := fun l x =>
      (PresheafOfModules.naturality_apply (sumDifferential M) (c l) x).symm
    refine IsHomologyEquiv.of_comp (DV := d (2 * i + 1 + 1)) (DW := d (2 * i + 1))
      (G' := faceSum (sumModule M) (2 * i + 1))
      (G := ((sumModule M).presheaf.map (c (2 * i + 1 + 1))).hom) (hc (2 * i + 1 + 1))
      (fun x : (sumModule M).obj (op ⦋2 * i + 1 + 1⦌) =>
        (app_faceSum _ (sumDifferential M) _ x).symm) (hM _ _ (c (2 * i + 1 + 1))) ?_
    refine Eq.mpr (congrArg (IsHomologyEquiv (d 0) (d (2 * i + 1))) ?_) (hM _ _ (c (2 * i + 1)))
    refine AddMonoidHom.ext fun x => ?_
    refine (faceSum_apply (sumModule M) (2 * i + 1) _).trans ?_
    refine (Finset.sum_congr rfl fun j _ => congrArg _ ?_).trans
      (Eq.trans (Finset.sum_smul (R := ℤ) (f := fun j : Fin (2 * i + 1 + 2) => (-1 : ℤ) ^ (j : ℕ))
        (x := ((sumModule M).presheaf.map (c (2 * i + 1))).hom x)).symm ?_)
    · exact ((ConcreteCategory.congr_hom ((sumModule M).presheaf.map_comp (c _) _) x).symm.trans
        (congrArg (fun θ => ((sumModule M).presheaf.map θ).hom x)
          (congrArg Quiver.Hom.op (Subsingleton.elim _ _))))
    · rw [sum_neg_one_pow_of_odd ⟨i, rfl⟩, one_smul]
      rfl

/-- **The replacement of a replacement is a quasi-isomorphism.** -/
theorem quasiIso_toCotensorTotal_cotensorTotal (K : ModuleComplex A) :
    QuasiIso ((toCotensorTotal A).app ((cotensorTotal A).obj K)) := by
  classical
  let M := cotensorTotalObj K
  change QuasiIso (toCotensorTotalApp M)
  refine quasiIso_of_forall_isHomologyEquiv _ fun p => ?_
  let v : ⦋0⦌ ⟶ p.unop := SimplexCategory.const ⦋0⦌ p.unop 0
  let e := totalHom _ (sumHom (vertexEvalComplex v M))
  let g := (totalLevelEquiv M p).toAddMonoidHom.comp
    ((sumHom (toCotensorTotalApp M)).app p).hom.toAddMonoidHom
  have hg : ∀ x, g ((sumDifferential M).app p x) =
      totalMap _ (sumDifferential ((cotensorComplex p.unop).obj M)) (g x) := fun x =>
    (congrArg (totalLevelEquiv M p) (congrArg (fun φ : sumModule M ⟶ _ => φ.app p x)
      (sumDifferential_comp_sumHom (toCotensorTotalApp M)))).trans
        (totalLevelEquiv_sumDifferential p _)
  have h : IsHomologyEquiv ((sumDifferential M).app p).hom.toAddMonoidHom
      (totalMap _ (sumDifferential M)) (e.comp g) := by
    have h' := IsHomologyEquiv.comp (DW := totalMap _ (sumDifferential M))
      (G := ((sumModule M).presheaf.map v.op).hom)
      (G' := DirectSum.of (fun l : ℕ => (sumModule M).obj (op ⦋l⦌)) 0)
      (DU := ((sumDifferential M).app p).hom.toAddMonoidHom)
      (DV := ((sumDifferential M).app (op ⦋0⦌)).hom.toAddMonoidHom)
      (fun x => (PresheafOfModules.naturality_apply (sumDifferential M) v.op x).symm)
      (fun x => (totalMap_of_zero (sumModule M) (sumDifferential M) x).symm)
      (isHomologyEquiv_cotensorTotal_map K v.op)
      (isHomologyEquiv_level_zero M fun _ _ θ => isHomologyEquiv_cotensorTotal_map K θ)
    convert h' using 1
    refine DirectSum.addHom_ext fun n y => ?_
    change e (totalLevelEquiv M p ((sumHom (toCotensorTotalApp M)).app p (sumOf M p n y))) =
      DirectSum.of _ 0 ((sumModule M).map v.op (sumOf M p n y))
    have hc : (sumHom (toCotensorTotalApp M)).app p (sumOf M p n y) =
        totalOf M p 0 n ((constantsApp (M.X n) ⦋0⦌).app p y) :=
      (sumHom_sumOf (toCotensorTotalApp M) p n y).trans
        (sumOf_bidegreeInclusion p 0 n n (by simp) _)
    rw [hc, totalLevelEquiv_totalOf, sumModule_map_sumOf]
    refine (DirectSum.map_of _ 0 _).trans (congrArg (DirectSum.of _ 0) ?_)
    refine (sumHom_sumOf (vertexEvalComplex v M) (op ⦋0⦌) n _).trans (congrArg _ ?_)
    exact congrArg (fun γ => (M.X n).map γ y) (congrArg Quiver.Hom.op
      ((congrArg (· ≫ v) (Subsingleton.elim _ (𝟙 _))).trans (Category.id_comp v)))
  have hg' : IsHomologyEquiv ((sumDifferential M).app p).hom.toAddMonoidHom
      (totalMap _ (sumDifferential ((cotensorComplex p.unop).obj M))) g :=
    IsHomologyEquiv.of_comp_right hg (totalHom_sumHom_totalMap (vertexEvalComplex v M))
      (totalQuasiIsos_vertexEval v M) h
  refine IsHomologyEquiv.of_square (F := AddMonoidHom.id _)
    (F' := (totalLevelEquiv M p).symm.toAddMonoidHom) Function.bijective_id
    (totalLevelEquiv M p).symm.bijective (fun _ => rfl) (fun x => ?_) (fun x => ?_) hg'
  · refine (totalLevelEquiv M p).symm_apply_eq.2 ?_
    exact ((totalLevelEquiv_sumDifferential p _).trans
      (congrArg _ ((totalLevelEquiv M p).apply_symm_apply x))).symm
  · exact ((totalLevelEquiv M p).symm_apply_apply _).symm

end Constant

end SimplicialDifferential
