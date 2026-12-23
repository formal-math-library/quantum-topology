import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.GeneralLinear.MatrixArrows
import Canon.Lemmas.DerivedGeometry.DGModule.ModuleNerve
import Canon.Lemmas.InfinityCat.CoCartesianInvertibleBase
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.CoherentInverse
import Canon.Lemmas.InfinityCat.Operators.Pointwise

/-!
# Free modules in the family of modules, and their coCartesian edges

The coherent nerve of free modules of rank `ι` is the part of the family of modules with free
modules as vertices, over the set with one element.  An edge of it is coCartesian in the family
exactly when its matrix on homology in degree zero is invertible.

## Main definitions and results

* `DerivedGeometry.Frame.toFamily k ι`, with `mono_toFamily` and `exists_comp_toFamily_eq`.
* `DerivedGeometry.Frame.exists_homotopy`: maps with one algebra part and homologous matrices.
* `DerivedGeometry.Frame.isCoCartesianEdge_toFamily_iff`: the coCartesian edges.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  SSet InfinityCat

noncomputable section

namespace DerivedGeometry.Frame

/-- A simplicial functor takes the edge of a map to the edge of its image. -/
theorem mapOfEnriched_edge {C D : Type (u + 1)} [Category.{u} C] [SimplicialCategory C]
    [Category.{u} D] [SimplicialCategory D] (G : EnrichedFunctor SSet.{u} C D) {X Y : C}
    (f : X ⟶ Y) :
    (CoherentNerve.mapOfEnriched G).app (op ⦋1⦌)
        ((CoherentNerve.ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
      (CoherentNerve.ofNerve D).app (op ⦋1⦌)
        (ComposableArrows.mk₁ ((CoherentNerve.underlying G).map f)) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app
    (CoherentNerve.ofNerve_comp_mapOfEnriched (G := G)) (op ⦋1⦌))
    (ComposableArrows.mk₁ f)).trans (congrArg ((CoherentNerve.ofNerve D).app (op ⦋1⦌))
      (show (nerveMap (CoherentNerve.underlying G)).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
          ComposableArrows.mk₁ ((CoherentNerve.underlying G).map f) from
        ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm))

variable {k : Type u} [CommRing k] {ι : Type u}

variable (k ι) in
/-- The free modules of rank `ι`, in the family of modules. -/
abbrev toFamily : SimplicialNerve (frameModules k ι).Obj ⟶ moduleFamily k :=
  CoherentNerve.mapOfEnriched (inclusion k ι)

/-- The inclusion is injective on simplices. -/
theorem toFamily_injective (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((toFamily k ι).app d) :=
  CoherentNerve.comp_injective (G := inclusion k ι)
    (fun _ _ h => congrArg SemifreeTuple.alg h)
    (fun _ _ _ _ _ h => Subtype.ext (congrArg (fun z => z.1) h))

instance mono_toFamily : Mono (toFamily k ι) := by
  rw [NatTrans.mono_iff_mono_app]
  intro d
  rw [mono_iff_injective]
  exact toFamily_injective d

/-- Free modules have one position, and their maps keep it. -/
theorem toFamily_toNFin :
    toFamily k ι ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1) := by
  ext d T
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
  refine Eq.trans ?_ (Category.id_comp _ |>.trans (Category.comp_id _)).symm
  change (moduleTuplesToFinPtd k).map ((CoherentNerve.underlying
    (show EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))))
      (moduleTuples k).Obj from (toFamily k ι).app d T)).map
    (CoherentNerve.edgePath _ _
      (show ULift.up.{u} i ≤ ULift.up j from ULift.up_le.mpr (leOfHom f)))) = _
  rw [CoherentNerve.underlying_map]
  exact ((((show EnrichedFunctor SSet.{u}
    (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))))
    (frameModules k ι).Obj from T).map ⟨⟨i⟩⟩ ⟨⟨j⟩⟩).app (op ⦋0⦌)
      (homEquiv' _ _ (CoherentNerve.edgePath _ _
        (show ULift.up.{u} i ≤ ULift.up j from ULift.up_le.mpr (leOfHom f))))).2).2 (op ⦋0⦌) _

/-- The algebra of a free module in the family. -/
theorem toFamily_toAlgebra :
    toFamily k ι ≫ moduleFamilyToAlgebra k = CoherentNerve.mapOfEnriched (toAlgebras k ι) :=
  rfl

/-- A simplex of the family with free modules as vertices, over the set with one element, is a
simplex of free modules. -/
theorem exists_toFamily_eq {d : SimplexCategoryᵒᵖ} (x : (moduleFamily k).obj d)
    (hv : ∀ l : Fin (d.unop.len + 1), ∃ v, (toFamily k ι).app (op ⦋0⦌) v =
      (moduleFamily k).map (SimplexCategory.const ⦋0⦌ d.unop l).op x)
    (hN : (moduleFamilyToNFin k).app d x = (SSet.const (NFin.pt.{u + 1} 1)).app d x) :
    ∃ T, (toFamily k ι).app d T = x := by
  let S : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))))
    (moduleTuples k).Obj := x
  have hex : ∀ a, ∃ R, S.obj ⟨a⟩ = frameTuple ι R := fun a => by
    obtain ⟨v, hv⟩ := hv a.down
    refine ⟨(show EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 1)))
      (frameModules k ι).Obj from v).obj ⟨⟨0⟩⟩, ?_⟩
    exact (congrArg (fun F : (moduleFamily k) _⦋0⦌ => (show EnrichedFunctor SSet.{u}
      (SimplicialThickening (ULift.{u} (Fin 1))) (moduleTuples k).Obj from F).obj ⟨⟨0⟩⟩) hv).symm
  choose R hR using hex
  refine CoherentNerve.exists_comp_eq (G := inclusion k ι)
    (fun _ _ _ _ _ h => Subtype.ext (congrArg (fun z => z.1) h)) S R hR fun a b e s => ?_
  have key : ∀ {X Y : (moduleTuples k).Obj} (hX : X = frameTuple ι (R a))
      (hY : Y = frameTuple ι (R b)) (z : (sHom X Y).obj e),
      (∀ n θ, HEq (z.1.app n θ).indexHom (𝟙 (FinPtd.of.{u} 1))) →
      ∃ w, ((inclusion k ι).map (R a) (R b)).app e w = CoherentNerve.sCast hX hY z := by
    intro X Y hX hY z hz
    subst hX hY
    exact ⟨⟨z.1, z.2, fun n θ => eq_of_heq (hz n θ)⟩, Subtype.ext rfl⟩
  refine key (hR a) (hR b) _ fun n θ => ?_
  rw [indexHom_eq_edgePath S a b s n θ]
  refine (heq_of_eq (Functor.congr_hom hN
    (homOfLE (show a.down ≤ b.down from (s.obj 0).left_le b (s.obj 0).right)))).trans ?_
  have key' : ∀ {X Y : FinPtd.{u + 1}} (hX : X = FinPtd.of 1) (hY : FinPtd.of 1 = Y),
      HEq (eqToHom hX ≫ 𝟙 (FinPtd.of.{u + 1} 1) ≫ eqToHom hY) (𝟙 (FinPtd.of.{u} 1)) := by
    intro X Y hX hY
    subst hX hY
    simp only [eqToHom_refl, Category.id_comp]
    exact HEq.rfl
  exact key' _ _

/-- A map to the family with free modules as vertices, over the set with one element, factors
through free modules. -/
theorem exists_comp_toFamily_eq {K : SSet.{u + 1}} (F : K ⟶ moduleFamily k)
    (hv : ∀ z : K _⦋0⦌, ∃ v, (toFamily k ι).app _ v = F.app _ z)
    (hN : F ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1)) :
    ∃ G, G ≫ toFamily k ι = F := by
  have h : ∀ (d : SimplexCategoryᵒᵖ) (z : K.obj d), ∃ T, (toFamily k ι).app d T = F.app d z :=
    fun d z => exists_toFamily_eq (F.app d z)
      (fun l => (hv (K.map (SimplexCategory.const ⦋0⦌ d.unop l).op z)).imp fun v hv =>
        hv.trans (NatTrans.naturality_apply F _ z))
      (congrArg (fun φ : K ⟶ NFin.{u + 1} => φ.app d z) hN)
  choose G hG using h
  exact ⟨{ app := fun d => ↾(G d)
           naturality := fun d d' θ => by
             ext z
             refine toFamily_injective d' ?_
             exact (hG d' _).trans ((NatTrans.naturality_apply F θ z).trans
               ((congrArg ((moduleFamily k).map θ) (hG d z).symm).trans
                 (NatTrans.naturality_apply (toFamily k ι) θ (G d z)).symm)) },
    NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ (hG d))⟩

/-- The map of algebras under a map of free modules. -/
abbrev algebraMor {R S : (frameModules k ι).Obj} (f : R ⟶ S) :
    @Quiver.Hom (semifreeAlgebras k).Obj _ R S :=
  (CoherentNerve.underlying (toAlgebras k ι)).map f

/-- The map of free modules of a map of algebras. -/
abbrev freeMor {R S : (frameModules k ι).Obj}
    (a : @Quiver.Hom (semifreeAlgebras k).Obj _ R S) : R ⟶ S :=
  (CoherentNerve.underlying (functor k ι)).map a

/-- The map of algebras of a composite. -/
theorem algebraMor_comp {R S T : (frameModules k ι).Obj} (f : R ⟶ S)
    (g : S ⟶ T) : algebraMor (f ≫ g) = algebraMor f ≫ algebraMor g :=
  (CoherentNerve.underlying (toAlgebras k ι)).map_comp f g

/-- The map of algebras of an identity. -/
theorem algebraMor_id (R : (frameModules k ι).Obj) :
    algebraMor (𝟙 R) = 𝟙 _ :=
  (CoherentNerve.underlying (toAlgebras k ι)).map_id R

/-- The map of algebras of a free map is the map. -/
theorem algebraMor_freeMor {R S : (frameModules k ι).Obj}
    (a : @Quiver.Hom (semifreeAlgebras k).Obj _ R S) :
    algebraMor (freeMor (ι := ι) a) = a := by
  refine (CoherentNerve.underlying_comp_map (functor k ι) (toAlgebras k ι) a).symm.trans ?_
  exact (CoherentNerve.underlying_map ((functor k ι).comp SSet (toAlgebras k ι)) a).trans
    ((Equiv.symm_apply_eq _).2 (Subtype.ext rfl))

/-- The matrix of a free map is the identity. -/
theorem simplexMatrix_freeMor [DecidableEq ι] {R S : (frameModules k ι).Obj}
    (a : @Quiver.Hom (semifreeAlgebras k).Obj _ R S) :
    simplexMatrix (homEquiv' R S (freeMor (ι := ι) a)) = 1 := by
  have e : homEquiv' R S (freeMor (ι := ι) a) =
      ((functor k ι).map R S).app (op ⦋0⦌) (homEquiv' _ _ a) :=
    (congrArg (homEquiv' R S) (CoherentNerve.underlying_map (functor k ι) a)).trans
      ((homEquiv' R S).apply_symm_apply _)
  rw [e]
  exact matrix_freeLevel (R := R) (S := S) _

section Homotopy

variable [Algebra ℚ k] {R S : (frameModules k ι).Obj}

/-- Homologous cycles are the ends of a simplex of cycles of dimension one. -/
theorem exists_cycle_edge {S : CommDGAlgCat.{u} k} {a b : (cycleAlgebra S) _⦋0⦌}
    (h : CommDGAlgCat.toZeroHomology _ a = CommDGAlgCat.toZeroHomology _ b) :
    ∃ x : (cycleAlgebra S) _⦋1⦌, (cycleAlgebra S).δ 1 x = a ∧ (cycleAlgebra S).δ 0 x = b := by
  obtain ⟨y, hy, hd⟩ := (CommDGAlgCat.toZeroHomology_eq_iff (A := (tensorForms S).obj _)).1 h.symm
  let y' : (cycleBounding S).Y _⦋0⦌ := (⟨y, hy⟩ : (formsAlg S (op ⦋0⦌)).deg 1)
  obtain ⟨z, hz⟩ := (cycleBounding S).fill (m := 0) ![y', 0] trivial
  have hd' : (cycleBounding S).dX _ y' = b - a := Subtype.ext hd
  have e₁ : (cycleAlgebra S).δ 1 ((cycleBounding S).dX _ z) = 0 :=
    ((cycleBounding S).dX_map _ z).trans
      ((congrArg ((cycleBounding S).dX _) (hz 1)).trans (map_zero _))
  have e₀ : (cycleAlgebra S).δ 0 ((cycleBounding S).dX _ z) = b - a :=
    ((cycleBounding S).dX_map _ z).trans ((congrArg ((cycleBounding S).dX _) (hz 0)).trans hd')
  have f₁ : (cycleAlgebra S).δ 1 ((cycleAlgebra S).σ 0 a) = a := by
    rw [← Fin.succ_zero_eq_one]
    exact δ_σ_succ (A := additiveGroups (cycleAlgebra S)) (0 : Fin 1) a
  have f₀ : (cycleAlgebra S).δ 0 ((cycleAlgebra S).σ 0 a) = a :=
    δ_σ_castSucc (A := additiveGroups (cycleAlgebra S)) (0 : Fin 1) a
  refine ⟨(cycleAlgebra S).σ 0 a + (cycleBounding S).dX _ z, ?_, ?_⟩
  · rw [map_add, f₁, e₁, add_zero]
  · rw [map_add, f₀, e₀, add_sub_cancel]

variable [Fintype ι] [DecidableEq ι]

omit [Algebra ℚ k] [Fintype ι] [DecidableEq ι] in
/-- Maps over one map of algebras have one algebra part. -/
theorem algebraMapPart_eq_of_map_eq {f f' : R ⟶ S}
    (h : (CoherentNerve.underlying (toAlgebras k ι)).map f =
      (CoherentNerve.underlying (toAlgebras k ι)).map f') :
    algebraMapPart (homEquiv' R S f) = algebraMapPart (homEquiv' R S f') := by
  rw [CoherentNerve.underlying_map, CoherentNerve.underlying_map] at h
  exact congrArg (mapsUnderFormsEquiv R.1 S.1 _) ((homEquiv' _ _).symm.injective h)

omit [DecidableEq ι] in
/-- **Maps of free modules with one map of algebras and homologous matrices are joined by an
edge.** -/
theorem exists_homotopy {f f' : R ⟶ S}
    (hA : algebraMor f = algebraMor f')
    (hM : classMatrix (homEquiv' R S f) = classMatrix (homEquiv' R S f')) :
    ∃ ε : (sHom R S) _⦋1⦌, (sHom R S).δ 1 ε = homEquiv' R S f ∧
      (sHom R S).δ 0 ε = homEquiv' R S f' := by
  choose x hx₁ hx₀ using fun i j =>
    exists_cycle_edge (congrFun (congrFun hM i) j)
  let c := algebraMapPart (homEquiv' R S f)
  obtain ⟨F, hF, hX⟩ := exists_simplex (ι := ι) (R := R) (S := S) (d := op ⦋1⦌)
    ((mapsUnderFormsEquiv R.1 S.1 (op ⦋1⦌)).symm
      (c ≫ (tensorForms S.1).map (SimplexCategory.σ 0).op)) (Matrix.of x)
  have hF' : algebraMapPart F = c ≫ (tensorForms S.1).map (SimplexCategory.σ 0).op :=
    (congrArg (mapsUnderFormsEquiv R.1 S.1 (op ⦋1⦌)) (Subtype.ext hF)).trans
      (Equiv.apply_symm_apply _ _)
  have hA' : ∀ l : Fin 2, algebraMapPart ((sHom R S).δ l F) = c := fun l => by
    refine (mapsUnderFormsEquiv_map (R := R.1) (S := S.1) (SimplexCategory.δ l).op
      ⟨(algebraPart (frameTuple ι R) (frameTuple ι S)).app _ F.1, F.2.1⟩).trans ?_
    refine (congrArg (· ≫ (tensorForms S.1).map (SimplexCategory.δ l).op) hF').trans ?_
    refine (Category.assoc _ _ _).trans ((congrArg (c ≫ ·) ?_).trans (Category.comp_id c))
    rw [← (tensorForms S.1).map_comp, ← op_comp,
      show SimplexCategory.δ l ≫ SimplexCategory.σ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id,
      (tensorForms S.1).map_id]
  refine ⟨F, ext_algebraMapPart (hA' 1) (Matrix.ext fun i j => ?_),
    ext_algebraMapPart ((hA' 0).trans (algebraMapPart_eq_of_map_eq hA))
      (Matrix.ext fun i j => ?_)⟩
  · exact (congrArg (fun M => M i j) (simplexMatrix_map F (SimplexCategory.δ 1).op)).trans
      ((congrArg (fun M : Matrix ι ι (levelCycles S (op ⦋1⦌)) =>
        (cycleAlgebra S.1).δ 1 (M i j)) hX).trans (hx₁ i j))
  · exact (congrArg (fun M => M i j) (simplexMatrix_map F (SimplexCategory.δ 0).op)).trans
      ((congrArg (fun M : Matrix ι ι (levelCycles S (op ⦋1⦌)) =>
        (cycleAlgebra S.1).δ 0 (M i j)) hX).trans (hx₀ i j))

end Homotopy

variable [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- A map that keeps the algebra and has a given matrix. -/
theorem exists_vertical (S : (frameModules k ι).Obj)
    (M : Matrix ι ι (levelCycles S (op ⦋0⦌))) :
    ∃ v : S ⟶ S, algebraMor v = 𝟙 _ ∧
      simplexMatrix (homEquiv' S S v) = M := by
  obtain ⟨F, hA, hM⟩ := exists_simplex (ι := ι) (R := S) (S := S) (d := op ⦋0⦌)
    ⟨(algebraPart (frameTuple ι S) (frameTuple ι S)).app _ (homEquiv' S S (𝟙 S)).1,
      (homEquiv' S S (𝟙 S)).2.1⟩ M
  refine ⟨(homEquiv' S S).symm F, ?_,
    (congrArg simplexMatrix ((homEquiv' S S).apply_symm_apply F)).trans hM⟩
  refine Eq.trans ?_ ((CoherentNerve.underlying (toAlgebras k ι)).map_id S)
  refine (CoherentNerve.underlying_map (toAlgebras k ι) _).trans
    (Eq.trans ?_ (CoherentNerve.underlying_map (toAlgebras k ι) _).symm)
  refine congrArg (homEquiv' _ _).symm ?_
  exact (congrArg (((toAlgebras k ι).map S S).app _)
    ((homEquiv' S S).apply_symm_apply F)).trans (Subtype.ext hA)

/-- Every map is the free module of its map of algebras followed by a map that keeps the
algebra. -/
theorem exists_eq_comp_vertical {R S : (frameModules k ι).Obj} (f : R ⟶ S) :
    ∃ v : S ⟶ S, algebraMor v = 𝟙 _ ∧
      classMatrix (homEquiv' S S v) = classMatrix (homEquiv' R S f) ∧
      f = freeMor (algebraMor f) ≫ v := by
  obtain ⟨v, hA, hM⟩ := exists_vertical S (simplexMatrix (homEquiv' R S f))
  refine ⟨v, hA, congrArg (fun M => M.map (CommDGAlgCat.toZeroHomology _)) hM, ?_⟩
  refine (homEquiv' R S).injective (ext_algebraMapPart ?_ ?_).symm
  · exact algebraMapPart_eq_of_map_eq ((algebraMor_comp _ v).trans
      ((congrArg₂ (· ≫ ·) (algebraMor_freeMor _) hA).trans (Category.comp_id _)))
  · refine (simplexMatrix_sComp (homEquiv' R S (freeMor (algebraMor f))) (homEquiv' S S v)
      (homEquiv' R S (freeMor (algebraMor f) ≫ v))
      (congrArg Subtype.val (CoherentNerve.homEquiv'_comp _ v))).trans ?_
    rw [simplexMatrix_freeMor, Matrix.map_one _ (map_zero _) (map_one _), mul_one, hM]

variable [Algebra ℚ k]

/-- A map that keeps the algebra and has invertible matrix is an invertible edge. -/
theorem isInvertibleEdge_vertical {S : (frameModules k ι).Obj} (v : S ⟶ S)
    (hA : algebraMor v = 𝟙 _)
    (hu : IsUnit (classMatrix (homEquiv' S S v))) :
    (SimplicialNerve (frameModules k ι).Obj).IsInvertibleEdge
      ((CoherentNerve.ofNerve (frameModules k ι).Obj).app (op ⦋1⦌) (ComposableArrows.mk₁ v)) := by
  obtain ⟨U, hU⟩ := hu
  choose M hMN using fun i j => Ideal.Quotient.mk_surjective
    (I := CommDGAlgCat.zeroBoundaries ((tensorForms S.1).obj (op ⦋0⦌)))
    ((U⁻¹ : (Matrix ι ι ((semifreeZeroHomology k).obj S))ˣ).val i j)
  obtain ⟨w, hwA, hwM⟩ := exists_vertical S (Matrix.of M)
  have hw : classMatrix (homEquiv' S S w) = (U⁻¹).val := by
    refine (congrArg (fun N => N.map (CommDGAlgCat.toZeroHomology _)) hwM).trans ?_
    exact Matrix.ext fun i j => hMN i j
  have hid : classMatrix (homEquiv' S S (𝟙 S)) = 1 :=
    congrArg MatrixAlgebra.Hom.entries ((zeroHomology k ι).map_id S)
  have hc : ∀ a b : S ⟶ S, algebraMor b = 𝟙 _ →
      classMatrix (homEquiv' S S (a ≫ b)) =
        classMatrix (homEquiv' S S b) * classMatrix (homEquiv' S S a) := fun a b hb => by
    have h := congrArg MatrixAlgebra.Hom.entries ((zeroHomology k ι).map_comp a b)
    let A : Matrix ι ι ((zeroHomology k ι).obj S).base := classMatrix (homEquiv' S S b)
    refine h.trans (congrArg (A * ·) ?_)
    have hb' : algebraClass b = 𝟙 _ :=
      (congrArg (semifreeZeroHomology k).map hb).trans ((semifreeZeroHomology k).map_id _)
    exact Matrix.ext fun i j => congrArg (fun φ => φ.hom (classMatrix (homEquiv' S S a) i j)) hb'
  obtain ⟨s, hs₁, hs₀⟩ := exists_homotopy (f := 𝟙 S) (f' := v ≫ w)
    ((algebraMor_id S).trans ((algebraMor_comp v w).trans
        ((congrArg₂ (· ≫ ·) hA hwA).trans (Category.comp_id _))).symm)
    (by rw [hid, hc v w hwA, hw, ← hU, Units.inv_mul])
  obtain ⟨t, ht₁, ht₀⟩ := exists_homotopy (f := 𝟙 S) (f' := w ≫ v)
    ((algebraMor_id S).trans ((algebraMor_comp w v).trans
        ((congrArg₂ (· ≫ ·) hwA hA).trans (Category.comp_id _))).symm)
    (by rw [hid, hc w v hA, hw, ← hU, Units.mul_inv])
  obtain ⟨e, he, ⟨I⟩⟩ := CoherentNerve.exists_invStruct_of_homotopies v w s hs₁ hs₀ t ht₁ ht₀
  rw [← he]
  exact ⟨I.ofEq rfl⟩

omit [Fintype ι] [DecidableEq ι] in
/-- The free modules form a quasicategory. -/
instance quasicategory_frames : Quasicategory (SimplicialNerve (frameModules k ι).Obj) :=
  CoherentNerve.quasicategory_simplicialNerve

omit [Algebra ℚ k] [Fintype ι] [DecidableEq ι] in
/-- The algebras of the edge of a map. -/
theorem toAlgebras_edge {R S : (frameModules k ι).Obj} (w : R ⟶ S) :
    (CoherentNerve.mapOfEnriched (toAlgebras k ι)).app (op ⦋1⦌)
        ((CoherentNerve.ofNerve (frameModules k ι).Obj).app (op ⦋1⦌) (ComposableArrows.mk₁ w)) =
      (CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (algebraMor w)) :=
  mapOfEnriched_edge (toAlgebras k ι) w

omit [Algebra ℚ k] [Fintype ι] [DecidableEq ι] in
/-- The edge of a free map is free. -/
theorem functor_edge {R S : (frameModules k ι).Obj}
    (a : @Quiver.Hom (semifreeAlgebras k).Obj _ R S) :
    (CoherentNerve.mapOfEnriched (functor k ι)).app (op ⦋1⦌)
        ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌) (ComposableArrows.mk₁ a)) =
      (CoherentNerve.ofNerve (frameModules k ι).Obj).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (freeMor (ι := ι) a)) :=
  mapOfEnriched_edge (functor k ι) a

omit [Algebra ℚ k] [Fintype ι] [DecidableEq ι] in
/-- The edge of a map that keeps the algebra lies over a degenerate edge. -/
theorem proj_toFamily_vertical {S : (frameModules k ι).Obj} (v : S ⟶ S)
    (hA : algebraMor v = 𝟙 _) :
    (moduleFamilyProj k).app _ ((toFamily k ι).app _
        ((CoherentNerve.ofNerve (frameModules k ι).Obj).app (op ⦋1⦌) (ComposableArrows.mk₁ v))) =
      (DGAlgebra k ⊗ NFin.{u + 1}).σ 0 ((moduleFamilyProj k).app _ ((toFamily k ι).app _
        ((CoherentNerve.ofNerve (frameModules k ι).Obj).app _ (nerveEquiv.symm S)))) := by
  let N := CoherentNerve.ofNerve (frameModules k ι).Obj
  refine Eq.trans ?_ (SSet.σ_naturality_apply (N ≫ toFamily k ι ≫ moduleFamilyProj k) 0
    (nerveEquiv.symm S))
  refine Prod.ext ?_ ?_
  · refine (toAlgebras_edge v).trans ((congrArg (fun w => (CoherentNerve.ofNerve
      (semifreeAlgebras k).Obj).app (op ⦋1⦌) (ComposableArrows.mk₁ w))
      (hA.trans (algebraMor_id S).symm)).trans ((toAlgebras_edge (𝟙 S)).symm.trans ?_))
    exact congrArg (fun z : (nerve (frameModules k ι).Obj) _⦋1⦌ =>
      (CoherentNerve.mapOfEnriched (toAlgebras k ι)).app (op ⦋1⦌) (N.app (op ⦋1⦌) z))
      (nerve.σ_zero_nerveEquiv_symm S).symm
  · have h := fun z : (nerve (frameModules k ι).Obj) _⦋1⦌ => ConcreteCategory.congr_hom
      (NatTrans.congr_app (toFamily_toNFin (k := k) (ι := ι)) (op ⦋1⦌)) (N.app (op ⦋1⦌) z)
    exact (h (ComposableArrows.mk₁ v)).trans
      (h ((nerve (frameModules k ι).Obj).σ 0 (nerveEquiv.symm S))).symm

/-- The matrix of a map, read on its edge. -/
theorem toMatrices_edge {R S : (frameModules k ι).Obj} (f : R ⟶ S) :
    (toMatrices k ι).app _ ((CoherentNerve.ofNerve (frameModules k ι).Obj).app (op ⦋1⦌)
      (ComposableArrows.mk₁ f)) = ComposableArrows.mk₁ ((zeroHomology k ι).map f) :=
  (CoherentNerve.toNerveApp_ofOrderFunctor isConstantOnEdges_zeroHomology 1
    (ComposableArrows.mk₁ f)).trans (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- In a triangle of free modules with the identity as composite and an edge that keeps the algebra
as first face, that edge has invertible matrix. -/
theorem isUnit_classMatrix_of_triangle {S : (frameModules k ι).Obj} (v : S ⟶ S)
    (hA : algebraClass v = 𝟙 _)
    (T : (SimplicialNerve (frameModules k ι).Obj) _⦋2⦌)
    (h₂ : (SimplicialNerve (frameModules k ι).Obj).δ 2 T =
      (CoherentNerve.ofNerve (frameModules k ι).Obj).app (op ⦋1⦌) (ComposableArrows.mk₁ v))
    (h₁ : (SimplicialNerve (frameModules k ι).Obj).δ 1 T =
      (CoherentNerve.ofNerve (frameModules k ι).Obj).app (op ⦋1⦌) (ComposableArrows.mk₁ (𝟙 S))) :
    IsUnit (classMatrix (homEquiv' S S v)) := by
  have e₂ := ((SSet.δ_naturality_apply (toMatrices k ι) 2 T).symm.trans
    (congrArg ((toMatrices k ι).app _) h₂)).trans (toMatrices_edge v)
  have e₁ := ((SSet.δ_naturality_apply (toMatrices k ι) 1 T).symm.trans
    (congrArg ((toMatrices k ι).app _) h₁)).trans (toMatrices_edge (𝟙 S))
  revert e₂ e₁
  generalize (toMatrices k ι).app _ T = C
  intro e₂ e₁
  obtain ⟨A, B, D, p, q, rfl⟩ := ComposableArrows.mk₂_surjective C
  rw [nerve.δ₂_mk₂_eq] at e₂
  rw [nerve.δ₁_mk₂_eq, (zeroHomology k ι).map_id] at e₁
  obtain rfl : A = (zeroHomology k ι).obj S := congrArg (fun X => X.obj 0) e₂
  obtain rfl : B = (zeroHomology k ι).obj S := congrArg (fun X => X.obj 1) e₂
  obtain rfl : D = (zeroHomology k ι).obj S := congrArg (fun X => X.obj 1) e₁
  have hp : p = (zeroHomology k ι).map v := mk₁_injective e₂
  have hpq : p ≫ q = 𝟙 _ := mk₁_injective e₁
  subst hp
  have hq : q.base = 𝟙 _ := by
    have h := congrArg MatrixAlgebra.Hom.base hpq
    change algebraClass v ≫ q.base = 𝟙 _ at h
    rw [hA] at h
    exact (Category.id_comp _).symm.trans h
  have h := congrArg MatrixAlgebra.Hom.entries hpq
  let M : Matrix ι ι ((zeroHomology k ι).obj S).base := classMatrix (homEquiv' S S v)
  change q.entries * M.map q.base.hom = 1 at h
  rw [hq] at h
  exact IsUnit.of_mul_eq_one_right _ (h : q.entries * M = 1)

/-- **An edge of free modules is coCartesian in the family exactly when its matrix in homology is
invertible.** -/
theorem isCoCartesianEdge_toFamily_iff {R S : (frameModules k ι).Obj} (f : R ⟶ S) :
    IsCoCartesianEdge (moduleFamilyProj k) ((toFamily k ι).app _
        ((CoherentNerve.ofNerve (frameModules k ι).Obj).app (op ⦋1⦌) (ComposableArrows.mk₁ f))) ↔
      IsUnit (classMatrix (homEquiv' R S f)) := by
  have hq := innerFibration_moduleFamilyProj k
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1}) := quasicategory_tensorObj _ _
  let N := CoherentNerve.ofNerve (frameModules k ι).Obj
  obtain ⟨v, hA, hM, hf⟩ := exists_eq_comp_vertical f
  let g : R ⟶ S := freeMor (algebraMor f)
  let x : (nerve (frameModules k ι).Obj) _⦋2⦌ := ComposableArrows.mk₂ g v
  let τ := (toFamily k ι).app (op ⦋2⦌) (N.app (op ⦋2⦌) x)
  have hτ : ∀ (j : Fin 3) (y : (nerve (frameModules k ι).Obj) _⦋1⦌),
      (nerve (frameModules k ι).Obj).δ j x = y →
      (moduleFamily k).δ j τ = (toFamily k ι).app (op ⦋1⦌) (N.app (op ⦋1⦌) y) := fun j y hy =>
    (SSet.δ_naturality_apply (N ≫ toFamily k ι) j _).symm.trans (congrArg _ hy)
  have hg : IsCoCartesianEdge (moduleFamilyProj k) ((moduleFamily k).δ 2 τ) := by
    rw [hτ 2 _ (nerve.δ₂_mk₂_eq g v), ← functor_edge]
    exact isCoCartesianEdge_freeSection (k := k) (fun _ : ι => (0 : ℤ))
      ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (algebraMor f)))
  have hfe : (moduleFamily k).δ 1 τ = (toFamily k ι).app (op ⦋1⦌) (N.app (op ⦋1⦌)
      (ComposableArrows.mk₁ f)) :=
    hτ 1 _ ((nerve.δ₁_mk₂_eq g v).trans (congrArg (fun w => ComposableArrows.mk₁ w) hf.symm))
  have hv : (moduleFamily k).δ 0 τ = (toFamily k ι).app (op ⦋1⦌) (N.app (op ⦋1⦌)
      (ComposableArrows.mk₁ v)) :=
    hτ 0 _ (nerve.δ₀_mk₂_eq g v)
  rw [← hfe, ← hM]
  refine ⟨fun hc => ?_, fun hu => ?_⟩
  · have hvc := IsCoCartesianEdge.second_of_triangle hq τ hg hc
    rw [hv] at hvc
    let e₀ := (toFamily k ι).app _ (N.app (op ⦋0⦌) (nerveEquiv.symm S))
    have hsrc : (moduleFamily k).δ 1 ((toFamily k ι).app _
        (N.app (op ⦋1⦌) (ComposableArrows.mk₁ v))) = e₀ :=
      (SSet.δ_naturality_apply (N ≫ toFamily k ι) 1 _).symm.trans
        (congrArg ((N ≫ toFamily k ι).app _) (ComposableArrows.ext₀ rfl))
    obtain ⟨σ, hσ₂, hσ₁, hσ⟩ := hvc.exists_two_simplex ((moduleFamily k).σ 0 e₀)
      ((δ_comp_σ_succ_apply 0 e₀).trans hsrc.symm)
      ((DGAlgebra k ⊗ NFin.{u + 1}).σ 0 ((DGAlgebra k ⊗ NFin.{u + 1}).σ 0
        ((moduleFamilyProj k).app _ e₀)))
      (by
        rw [proj_toFamily_vertical v hA]
        exact (δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := 0) (by decide) _).trans
          (congrArg _ (δ_comp_σ_succ_apply 0 _)))
      (by
        rw [σ_naturality_apply]
        exact δ_comp_σ_succ_apply 0 _)
    have hvert : ∀ l : Fin 3, ∃ z, (toFamily k ι).app (op ⦋0⦌) z =
        (moduleFamily k).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ l).op σ := fun l => by
      have key : ∀ (j : Fin 3) (m : Fin 2), (moduleFamily k).δ j σ ∈
            Set.range ((toFamily k ι).app (op ⦋1⦌)) →
          ∃ z, (toFamily k ι).app (op ⦋0⦌) z =
            (moduleFamily k).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ (j.succAbove m)).op σ := by
        rintro j m ⟨y, hy⟩
        refine ⟨(SimplicialNerve _).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ m).op y, ?_⟩
        refine (NatTrans.naturality_apply (toFamily k ι) _ y).trans ((congrArg _ hy).trans ?_)
        exact (Functor.map_comp_apply _ _ _ _).symm.trans (congrArg
          (fun φ => (moduleFamily k).map φ.op σ) (SimplexCategory.const_comp ⦋0⦌ _ m))
      have m₂ : (moduleFamily k).δ 2 σ ∈ Set.range ((toFamily k ι).app (op ⦋1⦌)) :=
        ⟨_, hσ₂.symm⟩
      have m₁ : (moduleFamily k).δ 1 σ ∈ Set.range ((toFamily k ι).app (op ⦋1⦌)) :=
        ⟨_, (SSet.σ_naturality_apply (N ≫ toFamily k ι) 0 (nerveEquiv.symm S)).trans hσ₁.symm⟩
      fin_cases l
      · exact key 2 0 m₂
      · exact key 2 1 m₂
      · exact key 1 1 m₁
    have hN : (moduleFamilyToNFin k).app _ σ =
        (SSet.const (NFin.pt.{u + 1} 1) : moduleFamily k ⟶ NFin.{u + 1}).app _ σ := by
      refine (congrArg Prod.snd hσ).trans ?_
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app
        (toFamily_toNFin (k := k) (ι := ι)) (op ⦋0⦌)) (N.app (op ⦋0⦌) (nerveEquiv.symm S))
      exact (congrArg (fun z => NFin.{u + 1}.σ 0 (NFin.{u + 1}.σ 0 z)) h).trans rfl
    obtain ⟨T, rfl⟩ := exists_toFamily_eq (ι := ι) σ hvert hN
    refine isUnit_classMatrix_of_triangle v ?_ T (toFamily_injective _ ?_) (toFamily_injective _ ?_)
    · exact (congrArg (semifreeZeroHomology k).map hA).trans
        ((semifreeZeroHomology k).map_id _)
    · exact (SSet.δ_naturality_apply (toFamily k ι) 2 T).trans hσ₂
    · refine (SSet.δ_naturality_apply (toFamily k ι) 1 T).trans (hσ₁.trans ?_)
      rw [← nerve.σ_zero_nerveEquiv_symm]
      exact (SSet.σ_naturality_apply (N ≫ toFamily k ι) 0 (nerveEquiv.symm S)).symm
  · refine IsCoCartesianEdge.long_of_triangle hq τ hg ?_
    rw [hv]
    exact isCoCartesianEdge_of_isInvertibleEdge hq (SSet.Edge.mk' _)
      (LocalizationExistence.isInvertibleEdge_app (toFamily k ι) (isInvertibleEdge_vertical v hA hu))

end DerivedGeometry.Frame

end
