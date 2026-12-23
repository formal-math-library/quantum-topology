import Canon.DerivedGeometry.DG.ModuleObjects
import Canon.InfinityCat.AugmentedCechNerve
import Canon.Lemmas.DerivedGeometry.AnimatedDG.ConservativeEquivalence
import Canon.Lemmas.DerivedGeometry.Cells.ExtensionFibration
import Canon.Lemmas.DerivedGeometry.Cells.Factorization
import Canon.Lemmas.DerivedGeometry.ClosedSupport.CellBaseChange
import Canon.Lemmas.DerivedGeometry.FlatDescent.CellCopowers
import Canon.Lemmas.InfinityCat.CoherentSliceNerve
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.LeftFibrationInvertible

/-!
# Čech conerves of maps of semifree algebras

Let `R` be a semifree algebra and `E` a cell extension of it.  The copowers of `E.total` under
`R`, restricted to the augmented simplex category, are an augmented Čech conerve of every map
`φ : R ⟶ S` that factors as the inclusion in `E.total` followed by a map bijective on homology.
As every map of semifree algebras factors in this way, it has a Čech conerve starting at `R`.

## Main definitions and results

* `DerivedGeometry.conerveFunctor`: the copowers, as a functor on finite sets into semifree
  algebras.
* `DerivedGeometry.conerveModel`: the augmented cosimplicial object of `DGAlgebra k`.
* `DerivedGeometry.isAugmentedCechConerve_conerveModel`: it is a Čech conerve.
* `DerivedGeometry.exists_conerve`: every map of semifree algebras has a Čech conerve.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory HomotopicalAlgebra CoherentNerve
  SSet.modelCategoryQuillen InfinityCat DirectSum

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A semifree algebra is connective. -/
theorem eq_zero_of_isSemifree_of_neg {R : CommDGAlgCat.{u} k} (hR : IsSemifree R) (m : ℤ)
    (hm : m < 0) (a : R.obj.carrier) (ha : a ∈ R.obj.deg m) : a = 0 :=
  (FreeGenerators.nonempty_of_isSemifree hR).some.eq_zero_of_neg hm ha

open CommDGAlgCat in
/-- A map surjective in each degree in whose kernel every cycle bounds is bijective on
homology. -/
theorem isHomologyBijective_of_acyclic_kernel {A B : CommDGAlgCat.{u} k} (f : A ⟶ B)
    (hsurj : ∀ m, ∀ c ∈ B.obj.deg m, ∃ p ∈ A.obj.deg m, f.hom.toAlgHom p = c)
    (hker : ∀ m, ∀ p ∈ A.obj.deg m, f.hom.toAlgHom p = 0 → A.obj.d p = 0 →
      ∃ w ∈ A.obj.deg (m + 1), f.hom.toAlgHom w = 0 ∧ A.obj.d w = p) :
    IsHomologyBijective f := by
  classical
  have surj : ∀ m y, y ∈ B.obj.deg m → B.obj.d y = 0 →
      ∃ a, A.obj.d a = 0 ∧ f.hom.toAlgHom a = y := fun m y hy hdy => by
    obtain ⟨p, hp, rfl⟩ := hsurj m y hy
    obtain ⟨w, -, hw₀, hw⟩ := hker (m - 1) (A.obj.d p) (A.obj.d_mem hp)
      (by rw [f.hom.map_d, hdy]) (A.obj.d_d p)
    exact ⟨p - w, by rw [map_sub, hw, sub_self], by rw [map_sub, hw₀, sub_zero]⟩
  have inj : ∀ m a, a ∈ A.obj.deg m → A.obj.d a = 0 →
      (∃ b ∈ B.obj.deg (m + 1), B.obj.d b = f.hom.toAlgHom a) → ∃ c, A.obj.d c = a := by
    rintro m a ha hda ⟨b, hb, hdb⟩
    obtain ⟨c, hc, rfl⟩ := hsurj (m + 1) b hb
    obtain ⟨w, -, -, hw⟩ := hker m (a - A.obj.d c)
      (sub_mem ha (add_sub_cancel_right m 1 ▸ A.obj.d_mem hc))
      (by rw [map_sub, f.hom.map_d, hdb, sub_self]) (by rw [map_sub, hda, A.obj.d_d, sub_zero])
    exact ⟨w + c, by rw [map_add, hw, sub_add_cancel]⟩
  refine ⟨fun y hy => ?_, fun a ha ⟨b, hb⟩ => ?_⟩
  · choose a hda e using fun i => surj i (decompose B.obj.deg y i : B.obj.carrier)
      (decompose B.obj.deg y i).2 (by rw [d_decompose, hy, decompose_zero]; rfl)
    refine ⟨∑ i ∈ (decompose B.obj.deg y).support, a i, 0, ?_, ?_⟩
    · rw [map_sum]
      exact Finset.sum_eq_zero fun i _ => hda i
    · rw [map_zero, add_zero, map_sum]
      exact (Finset.sum_congr rfl fun i _ => e i).trans (sum_support_decompose B.obj.deg y)
  · choose c e using fun i => inj i (decompose A.obj.deg a i : A.obj.carrier)
      (decompose A.obj.deg a i).2 (by rw [d_decompose, ha, decompose_zero]; rfl)
      ⟨(decompose B.obj.deg b (i + 1) : B.obj.carrier), (decompose B.obj.deg b (i + 1)).2, by
        rw [d_decompose, hb, map_decompose, add_sub_cancel_right]⟩
    refine ⟨∑ i ∈ (decompose A.obj.deg a).support, c i, ?_⟩
    rw [map_sum]
    exact (Finset.sum_congr rfl fun i _ => e i).trans (sum_support_decompose A.obj.deg a)

/-- A right inverse undoes its map, on elements. -/
theorem apply_apply_of_comp_eq_id {A B : CommDGAlgCat.{u} k} (f : A ⟶ B) (g : B ⟶ A)
    (h : f ≫ g = 𝟙 A) (x : A.obj.carrier) : g.hom.toAlgHom (f.hom.toAlgHom x) = x :=
  congrArg (fun F : A ⟶ A => F.hom.toAlgHom x) h

variable [Algebra ℚ k] {R S : (semifreeAlgebras k).Obj} (E : CellExtension R.1)

/-- The copowers, in the simplicial category of semifree algebras. -/
def conerveFunctor : FintypeCat.Skeleton.{u + 1} ⥤ (semifreeAlgebras k).Obj where
  obj a := ⟨E.copower a.len, CellExtension.isSemifree_copower R.2 a.len⟩
  map α := homOfMap (E.copowerFunctor.map α)
  map_id a := (congrArg homOfMap (E.copowerFunctor.map_id a)).trans homOfMap_id
  map_comp α β := (congrArg homOfMap (E.copowerFunctor.map_comp α β)).trans (homOfMap_comp _ _)

/-- The structure maps of the copowers. -/
def conerveFamily : (Functor.const FintypeCat.Skeleton.{u + 1}).obj R ⟶ conerveFunctor E where
  app a := homOfMap (Y := (conerveFunctor E).obj a) (E.copowerBase a.len)
  naturality a b α := by
    refine (Category.id_comp _).trans ?_
    exact (congrArg homOfMap (E.copowerBase_copowerMap _)).symm.trans (homOfMap_comp _ _)

omit [Algebra ℚ k] in
/-- Composition with a map of algebras, on the underlying maps. -/
theorem mapsUnderFormsEquiv_constSimplex_sComp {X Y : (semifreeAlgebras k).Obj} (f : X.1 ⟶ Y.1)
    (Z : (semifreeAlgebras k).Obj) (d : SimplexCategoryᵒᵖ) (y : (sHom Y Z).obj d) :
    mapsUnderFormsEquiv X.1 Z.1 d (sComp (constSimplex (homOfMap f) d) y) =
      f ≫ mapsUnderFormsEquiv Y.1 Z.1 d y :=
  underlyingMap_sPrecomp f Z d y

/-- The mapping spaces out of the copowers are fibre products. -/
theorem existsUnique_sHom_conerveFunctor (n : ℕ) (Z : (semifreeAlgebras k).Obj)
    (d : SimplexCategoryᵒᵖ) (z : (sHom R Z).obj d)
    (w : ULift.{u + 1} (Fin n) →
      (sHom ((conerveFunctor E).obj (FintypeCat.Skeleton.mk 1)) Z).obj d)
    (hw : ∀ i, sComp (constSimplex ((conerveFamily E).app
      (FintypeCat.Skeleton.mk 1)) d) (w i) = z) :
    ∃! x : (sHom ((conerveFunctor E).obj (FintypeCat.Skeleton.mk n)) Z).obj d,
      sComp (constSimplex ((conerveFamily E).app (FintypeCat.Skeleton.mk n)) d) x
          = z ∧
        ∀ i, sComp (constSimplex ((conerveFunctor E).map (point n i)) d) x = w i := by
  let g := mapsUnderFormsEquiv R.1 Z.1 d z
  let v : ULift.{u + 1} (Fin n) → (E.copower 1 ⟶ (tensorForms Z.1).obj d) :=
    fun i => mapsUnderFormsEquiv (E.copower 1) Z.1 d (w i)
  have hv : ∀ i, E.copowerBase 1 ≫ v i = g := fun i =>
    (mapsUnderFormsEquiv_constSimplex_sComp (X := R)
      (Y := (conerveFunctor E).obj (FintypeCat.Skeleton.mk 1))
      (E.copowerBase 1) Z d (w i)).symm.trans
      (congrArg (mapsUnderFormsEquiv R.1 Z.1 d) (hw i))
  obtain ⟨h, ⟨hb, hp⟩, hu⟩ := E.existsUnique_copower n g
    (fun i => E.copowerPoint 1 0 ≫ v ⟨i⟩) fun i => by
      rw [← Category.assoc, E.incl_copowerPoint]
      exact hv _
  let pt (i : ULift.{u + 1} (Fin n)) : E.copower 1 ⟶ E.copower n := E.copowerMap fun _ => i.down
  have hpt : ∀ (i : ULift.{u + 1} (Fin n)) (h' : E.copower n ⟶ (tensorForms Z.1).obj d),
      E.copowerBase n ≫ h' = g →
      (E.copowerPoint n i.down ≫ h' = E.copowerPoint 1 0 ≫ v i ↔
        pt i ≫ h' = v i) := fun i h' hb' => by
    constructor
    · intro e
      refine E.copower_hom_ext ?_ fun j => ?_
      · rw [← Category.assoc]
        exact ((congrArg (· ≫ h') (E.copowerBase_copowerMap _)).trans hb').trans (hv i).symm
      · obtain rfl : j = 0 := Subsingleton.elim j 0
        rw [← Category.assoc]
        exact (congrArg (· ≫ h') (E.copowerPoint_copowerMap _ _)).trans e
    · intro e
      rw [← e, ← Category.assoc]
      exact (congrArg (· ≫ h') (E.copowerPoint_copowerMap (fun _ => i.down) 0)).symm
  let e := mapsUnderFormsEquiv (E.copower n) Z.1 d
  refine ⟨e.symm h, ⟨?_, fun i => ?_⟩, fun x hx => ?_⟩
  · refine (mapsUnderFormsEquiv R.1 Z.1 d).injective ?_
    refine (mapsUnderFormsEquiv_constSimplex_sComp (X := R)
      (Y := (conerveFunctor E).obj (FintypeCat.Skeleton.mk n)) (E.copowerBase n) Z d _).trans ?_
    exact (congrArg (_ ≫ ·) (e.apply_symm_apply h)).trans hb
  · refine (mapsUnderFormsEquiv (E.copower 1) Z.1 d).injective ?_
    refine (mapsUnderFormsEquiv_constSimplex_sComp (X := (conerveFunctor E).obj (FintypeCat.Skeleton.mk 1))
      (Y := (conerveFunctor E).obj (FintypeCat.Skeleton.mk n)) (E.copowerFunctor.map (point n i))
      Z d _).trans ?_
    exact (congrArg (_ ≫ ·) (e.apply_symm_apply h)).trans ((hpt i h hb).1 (hp i.down))
  · refine e.injective ((hu (e x) ⟨?_, fun i => ?_⟩).trans (e.apply_symm_apply h).symm)
    · exact (mapsUnderFormsEquiv_constSimplex_sComp (X := R)
        (Y := (conerveFunctor E).obj (FintypeCat.Skeleton.mk n)) (E.copowerBase n) Z d x).symm.trans
        (congrArg (mapsUnderFormsEquiv R.1 Z.1 d) hx.1)
    · refine (hpt ⟨i⟩ (e x) ?_).2 ?_
      · exact (mapsUnderFormsEquiv_constSimplex_sComp (X := R)
          (Y := (conerveFunctor E).obj (FintypeCat.Skeleton.mk n))
          (E.copowerBase n) Z d x).symm.trans
          (congrArg (mapsUnderFormsEquiv R.1 Z.1 d) hx.1)
      · exact (mapsUnderFormsEquiv_constSimplex_sComp (X := (conerveFunctor E).obj (FintypeCat.Skeleton.mk 1))
          (Y := (conerveFunctor E).obj (FintypeCat.Skeleton.mk n))
          (E.copowerFunctor.map (point n ⟨i⟩)) Z d x).symm.trans
          (congrArg (mapsUnderFormsEquiv (E.copower 1) Z.1 d) (hx.2 ⟨i⟩))

/-- Precomposition with the map to the first copower is a Kan fibration. -/
theorem fibration_sPrecomp_conerveFamily (Z : (semifreeAlgebras k).Obj) :
    Fibration (sPrecomp
      ((conerveFamily E).app (FintypeCat.Skeleton.mk 1)) Z) := by
  have e : sPrecomp ((conerveFamily E).app (FintypeCat.Skeleton.mk 1)) Z =
      mapsPrecomp Z.1 (E.copowerBase 1) :=
    sPrecomp_homOfMap (X := R) (Y := (conerveFunctor E).obj (FintypeCat.Skeleton.mk 1))
      (E.copowerBase 1) Z
  have h : Fibration (mapsPrecomp Z.1 (E.copowerBase 1)) := by
    rw [show E.copowerBase 1 = (E.push (E.copowerBase 0)).incl from Category.id_comp _]
    exact CellExtension.fibration_mapsPrecomp_incl _ (eq_zero_of_isSemifree_of_neg R.2) Z.1
  exact e.symm ▸ h

/-- The augmented cosimplicial object given by the copowers. -/
def conerveModel : nerve (AsSmall.{u + 1} AugmentedSimplexCategory) ⟶ DGAlgebra k :=
  nerveFunctor (AsSmall.down ⋙ augmentedSimplexToFin ⋙ conerveFunctor E)

/-- The model starts at `R`. -/
theorem conerveModel_star :
    (conerveModel E).app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj WithInitial.star)) =
      algebraVertex R :=
  congrArg (fun c => (CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋0⦌) c)
    (ComposableArrows.ext₀ rfl)

/-- **The copowers are a Čech conerve** of every map that factors as the inclusion followed by a
map bijective on homology. -/
theorem isAugmentedCechConerve_conerveModel (φ : R.1 ⟶ S.1) (p : E.copower 1 ⟶ S.1)
    (hp : IsHomologyBijective p) (hφ : E.copowerBase 1 ≫ p = φ) :
    IsAugmentedCechConerve (algebraEdge φ) (conerveModel E) := by
  have : ∀ X Y : (semifreeAlgebras k).Obj, SSet.KanComplex (sHom X Y) :=
    fun X Y => kanComplex_mapsUnderForms Y.1 X.2
  have : ∀ Z, Fibration (sPrecomp
      ((conerveFamily E).app (FintypeCat.Skeleton.mk 1)) Z) := fibration_sPrecomp_conerveFamily E
  have : SSet.Quasicategory (SimplicialNerve (semifreeAlgebras k).Obj) :=
    quasicategory_dgAlgebra k
  let F := toUnderSlice (conerveFamily E)
  let one : (semifreeAlgebras k).Obj := (conerveFunctor E).obj (FintypeCat.Skeleton.mk 1)
  let P : AsSmall.{u + 1} (Fin 2) ⥤ (semifreeAlgebras k).Obj :=
    AsSmall.down ⋙ ComposableArrows.mk₁ (homOfMap (X := one) p)
  have hηS : homOfMap (E.copowerBase 1) ≫ homOfMap (X := one) p = homOfMap φ :=
    (homOfMap_comp _ _).symm.trans (congrArg homOfMap hφ)
  let ηP : (Functor.const _).obj R ⟶ P :=
    { app := fun a => match a with
        | ⟨0⟩ => homOfMap (Y := one) (E.copowerBase 1)
        | ⟨1⟩ => homOfMap φ
      naturality := fun a b g => by
        match a, b with
        | ⟨0⟩, ⟨0⟩ =>
          refine (Category.id_comp _).trans ((Category.comp_id _).symm.trans ?_)
          exact congrArg (_ ≫ ·) (P.map_id _).symm
        | ⟨0⟩, ⟨1⟩ => exact (Category.id_comp _).trans hηS.symm
        | ⟨1⟩, ⟨1⟩ =>
          refine (Category.id_comp _).trans ((Category.comp_id _).symm.trans ?_)
          exact congrArg (_ ≫ ·) (P.map_id _).symm
        | ⟨1⟩, ⟨0⟩ =>
          exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom g.down) (by decide) }
  let W := toUnderSlice ηP
  let ν : SSet.Edge (X := nerve (AsSmall.{u + 1} (Fin 2))) (nerveEquiv.symm ⟨0⟩)
      (nerveEquiv.symm ⟨1⟩) := nerve.edgeMk (AsSmall.up.map (homOfLE (Fin.zero_le 1)))
  let f := ν.map W
  have hq := altSlice.leftFibrations_forget
    (SSet.const (vertexOf R) : (Δ[0] : SSet.{u + 1}) ⟶
      SimplicialNerve (semifreeAlgebras k).Obj)
  have : SSet.Quasicategory (underSlice R) := by
    have := hq.innerFibration
    exact SSet.quasicategory_of_innerFibration (altSlice.forget
      (SSet.const (vertexOf R) : (Δ[0] : SSet.{u + 1}) ⟶
        SimplicialNerve (semifreeAlgebras k).Obj))
  have hW : W ≫ altSlice.forget _ = nerveFunctor P :=
    altSlice.lift_forget' _ _ _ _
  have hf : IsInvertibleEdge f := by
    refine (isInvertibleEdge_iff_isIso_class _).2 ((SSet.isInvertibleEdge_iff_isIso_homMk _).1
      (hq.isInvertibleEdge_of_map ?_))
    refine ((SSet.isInvertibleEdge_iff_isIso_homMk _).2 ((isInvertibleEdge_iff_isIso_class _).1
      (isInvertibleEdge_of_edge_eq (f' := f.map (altSlice.forget _)) ?_
        (IsHomologyBijective.isInvertibleEdge (X := one) hp))) :)
    refine Eq.trans ?_ (congrArg (fun η : nerve (AsSmall.{u + 1} (Fin 2)) ⟶
      SimplicialNerve (semifreeAlgebras k).Obj => η.app (op ⦋1⦌) ν.edge) hW).symm
    exact congrArg (fun c => (CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌) c)
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  let c := altSlice.edgeVertex (vertexOf R)
    (morphismEdge (homOfMap φ))
  have h₁ : W.app (op ⦋0⦌) (nerveEquiv.symm ⟨1⟩) = c := toUnderSlice_app_vertex _ _
  have h₀ : W.app (op ⦋0⦌) (nerveEquiv.symm ⟨0⟩) =
      F.app (op ⦋0⦌) (nerveEquiv.symm (FintypeCat.Skeleton.mk 1)) := by
    refine (toUnderSlice_app_vertex ηP ⟨0⟩).trans (Eq.trans ?_
      (toUnderSlice_app_vertex (conerveFamily E) (FintypeCat.Skeleton.mk 1)).symm)
    rfl
  obtain ⟨g, -, ⟨s⟩, -⟩ := id hf
  have hg : IsInvertibleEdge g := by
    have := (isInvertibleEdge_iff_isIso_class f).1 hf
    refine (isInvertibleEdge_iff_isIso_class g).2 ?_
    have hs := (SSet.Truncated.HomotopyCategory.homMk_comp_homMk s.toTruncated).trans
      (SSet.Truncated.HomotopyCategory.homMk_id _)
    rw [IsIso.eq_inv_of_hom_inv_id hs]
    infer_instance
  refine ⟨altSlice.oppositePower F, ?_, ?_⟩
  · have hc := altSlice.toOverOp_edgeVertex (vertexOf R)
      (morphismEdge (homOfMap φ))
    exact hc ▸ altSlice.isPowerFunctor_oppositePower F c (g.ofEq h₁ h₀)
      (isInvertibleEdge_of_edge_eq (f := g) (f' := g.ofEq h₁ h₀) rfl hg)
      fun n => isColimitCocone_toUnderSlice (conerveFamily E) n
        (existsUnique_sHom_conerveFunctor E n)
  · have hF : F ≫ altSlice.forget _ = nerveFunctor (conerveFunctor E) :=
      altSlice.lift_forget' _ _ _ _
    have e : augmentedSimplicialPower (altSlice.oppositePower F) ≫ altSliceOver.forget _ =
        oppositeAugmentedObject (conerveModel E) := by
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
          (altSlice.toOverOp_forget _)).trans ((SSet.opFunctor.map_comp _ _).symm.trans
            (congrArg SSet.opFunctor.map hF))))))).trans ?_)
      rfl
    exact e ▸ areNaturallyEquivalent_refl _

omit R S E in
/-- Every map of semifree algebras factors through the first copower of a cell extension followed
by a map bijective on homology. -/
theorem exists_copower_factorization {A B : CommDGAlgCat.{u} k} (hA : IsSemifree A)
    (hB : IsSemifree B) (φ : A ⟶ B) :
    ∃ (E : CellExtension A) (p : E.copower 1 ⟶ B), IsHomologyBijective p ∧
      E.copowerBase 1 ≫ p = φ := by
  obtain ⟨E, q, hq, hsurj, hker⟩ := CellExtension.exists_factorization φ
    (eq_zero_of_isSemifree_of_neg hA) (eq_zero_of_isSemifree_of_neg hB)
  obtain ⟨h, ⟨hb, hpt⟩, -⟩ := E.existsUnique_copower 1 φ (fun _ => q) fun _ => hq
  have happ (x : E.total.obj.carrier) :
      h.hom.toAlgHom ((E.copowerPoint 1 0).hom.toAlgHom x) = q.hom.toAlgHom x :=
    congrArg (fun F : E.total ⟶ B => F.hom.toAlgHom x) (hpt 0)
  have hback (x : (E.copower 1).obj.carrier) :
      (E.copowerPoint 1 0).hom.toAlgHom (E.copowerOneDesc.hom.toAlgHom x) = x :=
    apply_apply_of_comp_eq_id _ _ E.copowerOneDesc_copowerPoint x
  refine ⟨E, h, isHomologyBijective_of_acyclic_kernel h (fun m c hc => ?_)
    (fun m x hx hx₀ hdx => ?_), hb⟩
  · obtain ⟨x, hx, rfl⟩ := hsurj m c hc
    exact ⟨_, (E.copowerPoint 1 0).hom.map_mem hx, happ x⟩
  · obtain ⟨w, hw, hw₀, hdw⟩ := hker m _ (E.copowerOneDesc.hom.map_mem hx)
      ((happ _).symm.trans ((congrArg h.hom.toAlgHom (hback x)).trans hx₀))
      (by rw [← E.copowerOneDesc.hom.map_d, hdx, map_zero])
    exact ⟨_, (E.copowerPoint 1 0).hom.map_mem hw, (happ w).trans hw₀,
      ((E.copowerPoint 1 0).hom.map_d w).symm.trans
        ((congrArg (E.copowerPoint 1 0).hom.toAlgHom hdw).trans (hback x))⟩

/-- **Čech conerves exist.** -/
theorem exists_conerve {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (φ : R.1 ⟶ S.1) :
    ∃ X : nerve (AsSmall.{u + 1} AugmentedSimplexCategory) ⟶ DGAlgebra k,
      IsAugmentedCechConerve (algebraEdge φ) X ∧
        X.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj WithInitial.star)) = algebraVertex R :=
  let ⟨E, p, hp, hφ⟩ := exists_copower_factorization R.2 S.2 φ
  ⟨conerveModel E, isAugmentedCechConerve_conerveModel E φ p hp hφ, conerveModel_star E⟩

end DerivedGeometry
