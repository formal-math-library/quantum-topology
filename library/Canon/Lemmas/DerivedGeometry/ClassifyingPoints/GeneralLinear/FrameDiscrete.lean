import Canon.Lemmas.DerivedGeometry.AnimatedDG.Conservative
import Canon.Lemmas.DerivedGeometry.AnimatedDG.HomotopyClasses
import Canon.Lemmas.DerivedGeometry.Cells.PolynomialExtension
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.GeneralLinear.DiscreteFrames
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.GeneralLinear.FrameLoops
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Localisation.Acyclic
import Canon.Lemmas.InfinityCat.LeftFibrationInvertible
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.Slice
import Canon.Lemmas.InfinityCat.SolutionSet.UnderObjectsEdge
import Canon.Lemmas.InfinityCat.StronglyInitialInvariant

/-!
# Universal matrices over an ordinary algebra

Let `α : A ⟶ C` be a map of ordinary algebras with an invertible matrix `M` over `C`, universal
among such.  Then the free module over the resolution of `C`, with the arrow given by `α` and `M`,
is a universal arrow for the section of free modules at the resolution of `A`: in the families of
single modules the automorphisms of the free module over `A` are corepresented by `C`.

## Main definitions and results

* `DerivedGeometry.MatrixAlgebra.Hom.IsUniversal`: universality of a matrix.
* `DerivedGeometry.Frame.isStronglyInitial_of_isUniversal`: among the objects under a free module.
* `DerivedGeometry.Frame.isUniversalArrow_of_isUniversal`: in the families of single modules.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  SSet InfinityCat
open CommDGAlgCat (zeroCycles zeroHomologyMap)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- **A map of connective dg algebras without homology in other degrees that is bijective in degree
zero is bijective on homology.** -/
theorem isHomologyBijective_of_degree_zero {A B : CommDGAlgCat.{u} k} (f : A ⟶ B)
    (hA : ∀ q : ℤ, q ≠ 0 → ∀ x ∈ A.obj.deg q, A.obj.d x = 0 → ∃ w, A.obj.d w = x)
    (hB : ∀ q : ℤ, q ≠ 0 → ∀ x ∈ B.obj.deg q, B.obj.d x = 0 → ∃ w, B.obj.d w = x)
    (h₀ : Function.Bijective (zeroHomologyMap f)) : IsHomologyBijective f := by
  classical
  have hcomp : ∀ {T : CommDGAlgCat.{u} k} {y : T.obj.carrier}, T.obj.d y = 0 → ∀ i,
      T.obj.d (DirectSum.decompose T.obj.deg y i : T.obj.carrier) = 0 := fun hy i => by
    rw [CommDGAlgCat.d_decompose, hy, DirectSum.decompose_zero]
    rfl
  refine ⟨fun y hy => ?_, fun a ha ⟨b, hb⟩ => ?_⟩
  · have key : ∀ i, ∃ a b, A.obj.d a = 0 ∧
        f.hom.toAlgHom a + B.obj.d b = (DirectSum.decompose B.obj.deg y i : B.obj.carrier) := by
      intro i
      by_cases hi : i = 0
      · subst hi
        obtain ⟨q, hq⟩ := h₀.2 (CommDGAlgCat.toZeroHomology B
          ⟨_, (DirectSum.decompose B.obj.deg y 0).2, hcomp hy 0⟩)
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
        obtain ⟨b, -, hb⟩ := CommDGAlgCat.toZeroHomology_eq_iff.1
          (hq.symm.trans (CommDGAlgCat.zeroHomologyMap_toZeroHomology f a))
        exact ⟨a.1, b, a.2.2, (congrArg (f.hom.toAlgHom a.1 + ·) hb).trans (add_sub_cancel _ _)⟩
      · obtain ⟨w, hw⟩ := hB i hi _ (DirectSum.decompose B.obj.deg y i).2 (hcomp hy i)
        exact ⟨0, w, map_zero _, by rw [map_zero, zero_add, hw]⟩
    choose a b ha he using key
    refine ⟨∑ i ∈ (DirectSum.decompose B.obj.deg y).support, a i,
      ∑ i ∈ (DirectSum.decompose B.obj.deg y).support, b i, ?_, ?_⟩
    · rw [map_sum]
      exact Finset.sum_eq_zero fun i _ => ha i
    · rw [map_sum, map_sum, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => he i]
      exact DirectSum.sum_support_decompose B.obj.deg y
  · have key : ∀ i, ∃ c, A.obj.d c = (DirectSum.decompose A.obj.deg a i : A.obj.carrier) := by
      intro i
      by_cases hi : i = 0
      · subst hi
        let a₀ : zeroCycles A := ⟨_, (DirectSum.decompose A.obj.deg a 0).2, hcomp ha 0⟩
        have hz : zeroHomologyMap f (CommDGAlgCat.toZeroHomology A a₀) = 0 := by
          rw [CommDGAlgCat.zeroHomologyMap_toZeroHomology, ← map_zero (CommDGAlgCat.toZeroHomology B),
            CommDGAlgCat.toZeroHomology_eq_iff]
          refine ⟨(DirectSum.decompose B.obj.deg b 1).1, (DirectSum.decompose B.obj.deg b 1).2, ?_⟩
          rw [CommDGAlgCat.d_decompose, hb, sub_self]
          exact (CommDGAlgCat.map_decompose f a 0).symm.trans (sub_zero _).symm
        obtain ⟨c, -, hc⟩ := CommDGAlgCat.toZeroHomology_eq_iff.1
          ((h₀.1 (hz.trans (map_zero _).symm)).trans (map_zero (CommDGAlgCat.toZeroHomology A)).symm)
        exact ⟨c, hc.trans (sub_zero _)⟩
      · exact hA i hi _ (DirectSum.decompose A.obj.deg a i).2 (hcomp ha i)
    choose c hc using key
    refine ⟨∑ i ∈ (DirectSum.decompose A.obj.deg a).support, c i, ?_⟩
    rw [map_sum, Finset.sum_congr rfl fun i _ => hc i]
    exact DirectSum.sum_support_decompose A.obj.deg a

variable [Algebra ℚ k]

/-- The resolution of an ordinary algebra has no homology in other degrees. -/
theorem exists_d_eq_resolvedObj (A : CommAlgCat.{u} k) {q : ℤ} (hq : q ≠ 0)
    {x : (resolvedObj k A).1.obj.carrier} (hx : x ∈ (resolvedObj k A).1.obj.deg q)
    (hd : (resolvedObj k A).1.obj.d x = 0) : ∃ w, (resolvedObj k A).1.obj.d w = x := by
  obtain ⟨w, -, hw⟩ := resolutionProj_exists_primitive _ x
    (CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hq
      ((resolutionProj ((degreeZeroAlgebras k).obj A)).hom.map_mem hx)) hd
  exact ⟨w, hw⟩

variable {ι : Type u}

/-- An edge of semifree algebras without homology in other degrees that is invertible on homology in
degree zero is invertible. -/
theorem isInvertibleEdge_of_isIso_edgeMap {T S : (semifreeAlgebras k).Obj}
    (hT : ∀ q : ℤ, q ≠ 0 → ∀ x ∈ T.1.obj.deg q, T.1.obj.d x = 0 → ∃ w, T.1.obj.d w = x)
    (hS : ∀ q : ℤ, q ≠ 0 → ∀ x ∈ S.1.obj.deg q, S.1.obj.d x = 0 → ∃ w, S.1.obj.d w = x)
    {u v : (DGAlgebra k) _⦋0⦌} (ε : SSet.Edge u v) (hu : u = dgVertex T) (hv : v = dgVertex S)
    (h : IsIso (edgeMap (dgAlgebraPiZero k) ε)) : InfinityCat.IsInvertibleEdge ε := by
  subst hu hv
  obtain ⟨φ, rfl⟩ := exists_edgeOfHom_eq ε
  obtain ⟨f, rfl⟩ := exists_homOfMap_eq φ
  refine (isHomologyBijective_of_degree_zero f hT hS ?_).isInvertibleEdge
  have hε : edgeOfHom T S (homOfMap f) = dgEdge f := SSet.Edge.ext rfl
  rw [hε, edgeMap_dgEdge, isIso_comp_left_iff, isIso_comp_right_iff] at h
  have := isIso_constantsClass T
  have := isIso_constantsClass S
  have hi : IsIso (CommAlgCat.ofHom (zeroHomologyMap f)) := by
    have : IsIso (CommAlgCat.ofHom (zeroHomologyMap f) ≫ constantsClass S) := by
      rw [← constantsClass_naturality]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (constantsClass S)
  exact ConcreteCategory.bijective_of_isIso (CommAlgCat.ofHom (zeroHomologyMap f))

/-- The localised algebra of variables over a resolution has no homology in other degrees. -/
theorem exists_d_eq_localised_polynomialObj (A : CommAlgCat.{u} k) {q : ℤ} (hq : q ≠ 0)
    (a : (Frame.polynomialObj ι (resolvedObj k A)).1.zeroCycles)
    {x : (Localisation.obj (Frame.polynomialObj ι (resolvedObj k A)) a).1.obj.carrier}
    (hx : x ∈ (Localisation.obj (Frame.polynomialObj ι (resolvedObj k A)) a).1.obj.deg q)
    (hd : (Localisation.obj (Frame.polynomialObj ι (resolvedObj k A)) a).1.obj.d x = 0) :
    ∃ w, (Localisation.obj (Frame.polynomialObj ι (resolvedObj k A)) a).1.obj.d w = x := by
  let P := Frame.polynomialObj ι (resolvedObj k A)
  obtain hn | hn := lt_or_gt_of_ne hq
  · obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree (Localisation.obj P a).2
    exact ⟨0, by rw [map_zero, G.eq_zero_of_neg hn hx]⟩
  · have hA : ∀ z ∈ P.1.obj.deg q, P.1.obj.d z = 0 → ∃ w ∈ P.1.obj.deg (q + 1), P.1.obj.d w = z := by
      intro z hz hdz
      let p := CellExtension.toPolynomial (ι × ι) (resolutionProj ((degreeZeroAlgebras k).obj A))
      obtain ⟨v, -, hv⟩ := CellExtension.toPolynomial_exists_primitive (σ := ι × ι)
        (q := resolutionProj ((degreeZeroAlgebras k).obj A))
        (resolutionProj_exists_primitive _) z
        (CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hn.ne' (p.hom.map_mem hz)) hdz
      refine ⟨(DirectSum.decompose P.1.obj.deg v (q + 1)).1, Submodule.coe_mem _, ?_⟩
      refine (CommDGAlgCat.d_decompose (A := P.1) v (q + 1)).trans ?_
      rw [add_sub_cancel_right, show P.1.obj.d v = z from hv]
      exact DirectSum.decompose_of_mem_same _ hz
    obtain ⟨w, -, hw⟩ := Localisation.exists_d_eq_algebra a hA hx hd
    exact ⟨w, hw⟩

namespace MatrixAlgebra

variable [Fintype ι] [DecidableEq ι] {X Y : MatrixAlgebra k ι}

/-- A map of algebras with an invertible matrix that is universal among such out of its source. -/
def Hom.IsUniversal (g : X ⟶ Y) : Prop :=
  IsUnit g.entries ∧ ∀ (B : CommAlgCat.{u} k) (β : X.base ⟶ B) (N : Matrix ι ι B), IsUnit N →
    ∃! h : Y.base ⟶ B, g.base ≫ h = β ∧ g.entries.map h.hom = N

/-- A map of algebras with a matrix whose values and entries detect the maps out of its target. -/
def Hom.DetectsMaps (g : X ⟶ Y) : Prop :=
  ∀ (B : CommAlgCat.{u} k) (h h' : Y.base ⟶ B),
    g.base ≫ h = g.base ≫ h' → g.entries.map h.hom = g.entries.map h'.hom → h = h'

variable {X' Y' : MatrixAlgebra k ι} {ψ₀ : X ⟶ X'} {ψ : Y ⟶ Y'} {g : X ⟶ Y} {g' : X' ⟶ Y'}

omit [Algebra ℚ k] in
/-- The base of a commutative square of maps with matrices. -/
theorem base_square (sq : ψ₀ ≫ g' = g ≫ ψ) : ψ₀.base ≫ g'.base = g.base ≫ ψ.base :=
  congrArg Hom.base sq

omit [Algebra ℚ k] in
/-- The matrices of a square with unit matrices at the sides. -/
theorem entries_square (h₀ : ψ₀.entries = 1) (h : ψ.entries = 1) (sq : ψ₀ ≫ g' = g ≫ ψ) :
    g'.entries = g.entries.map ψ.base.hom := by
  have e := congrArg Hom.entries sq
  change g'.entries * ψ₀.entries.map g'.base.hom = ψ.entries * g.entries.map ψ.base.hom at e
  rwa [h₀, h, Matrix.map_one _ (map_zero _) (map_one _), mul_one, one_mul] at e

omit [Algebra ℚ k] in
/-- Detection passes along an epimorphism with unit matrix. -/
theorem Hom.DetectsMaps.of_square (hg : Hom.DetectsMaps g) (h₀ : ψ₀.entries = 1)
    (h : ψ.entries = 1) [Epi ψ.base] (sq : ψ₀ ≫ g' = g ≫ ψ) : Hom.DetectsMaps g' := by
  intro B u u' hb hM
  refine (cancel_epi ψ.base).1 (hg B _ _ ?_ ?_)
  · rw [← reassoc_of% (base_square sq), ← reassoc_of% (base_square sq), hb]
  · rw [entries_square h₀ h sq, Matrix.map_map, Matrix.map_map] at hM
    exact hM

omit [Algebra ℚ k] in
/-- A map from a detecting map with invertible matrix to a universal one is invertible. -/
theorem isIso_base_of_isUniversal (hg : Hom.DetectsMaps g) (hu : IsUnit g.entries)
    (hg' : Hom.IsUniversal g') [IsIso ψ₀.base] (h₀ : ψ₀.entries = 1) (h : ψ.entries = 1)
    (sq : ψ₀ ≫ g' = g ≫ ψ) : IsIso ψ.base := by
  obtain ⟨v, ⟨hv, hvM⟩, -⟩ := hg'.2 Y.base (inv ψ₀.base ≫ g.base) g.entries hu
  refine ⟨v, hg _ _ _ ?_ ?_, (hg'.2 Y'.base g'.base g'.entries hg'.1).unique ?_ ?_⟩
  · rw [← reassoc_of% (base_square sq), hv, IsIso.hom_inv_id_assoc, Category.comp_id]
  · rw [CommAlgCat.hom_comp, AlgHom.coe_comp, ← Matrix.map_map, ← entries_square h₀ h sq, hvM]
    exact (Matrix.map_id _).symm
  · refine ⟨?_, ?_⟩
    · rw [reassoc_of% hv, ← base_square sq, IsIso.inv_hom_id_assoc]
    · rw [CommAlgCat.hom_comp, AlgHom.coe_comp, ← Matrix.map_map, hvM, ← entries_square h₀ h sq]
  · exact ⟨Category.comp_id _, Matrix.map_id _⟩

omit [Algebra ℚ k] in
/-- In a cylinder with constant start, an object that receives an epimorphism from one that detects
maps has isomorphisms of algebras to the universal ones. -/
theorem isIso_base_edgeHom {Z : SSet.{u + 1}} (H : Z ⊗ Δ[1] ⟶ nerve (MatrixAlgebra k ι))
    {a : (nerve (MatrixAlgebra k ι)) _⦋0⦌} (h₀ : ι₀ ≫ H = SSet.const a)
    (hfree : ∀ {v v' : Z _⦋0⦌} (e : SSet.Edge v v'),
      (edgeHom.{u + 1, u} (ι₁ ≫ H) e).entries = 1)
    {y z x : Z _⦋0⦌} (e : SSet.Edge y z) (ε : SSet.Edge z x)
    (hy : Hom.DetectsMaps (componentHom.{u + 1, u} H y))
    [Epi (edgeHom.{u + 1, u} (ι₁ ≫ H) e).base]
    (hz : IsUnit (componentHom.{u + 1, u} H z).entries)
    (hx : Hom.IsUniversal (componentHom.{u + 1, u} H x)) :
    IsIso (edgeHom.{u + 1, u} (ι₁ ≫ H) ε).base := by
  have he := componentHom_naturality.{u + 1, u} H e
  have hε := componentHom_naturality.{u + 1, u} H ε
  have hcz := Hom.DetectsMaps.of_square hy (edgeHom_start h₀ e).2 (hfree e) he
  have := (edgeHom_start h₀ ε).1
  exact isIso_base_of_isUniversal hcz hz hx (edgeHom_start h₀ ε).2 (hfree ε) hε

end MatrixAlgebra

namespace Frame

variable [Fintype ι] [DecidableEq ι]

/-- **The matrix of variables over an ordinary algebra detects maps to ordinary algebras.** -/
theorem detectsMaps_universalHom (A : CommAlgCat.{u} k)
    (η : frameObj ι (resolvedObj k A) ⟶ (functor k ι).obj (polynomialObj ι (resolvedObj k A)))
    (hη : CoherentNerve.IsUniversalHom (functor k ι) η) :
    MatrixAlgebra.Hom.DetectsMaps ((zeroHomology k ι).map η) := by
  intro B h h' hb hM
  let P : (semifreeAlgebras k).Obj := polynomialObj ι (resolvedObj k A)
  let C : (resolvedFrames k ι).Obj := A
  let D : (resolvedFrames k ι).Obj := B
  have := isIso_resolvedZeroClass (k := k) B
  obtain ⟨g, hg⟩ := exists_hom_resolvedObj P (C := B) (h ≫ inv (resolvedZeroClass B))
  obtain ⟨g', hg'⟩ := exists_hom_resolvedObj P (C := B) (h' ≫ inv (resolvedZeroClass B))
  let F : (P ⟶ resolvedObj k B) → (sHom C D) _⦋0⦌ := fun v =>
    homEquiv' (frameObj ι (resolvedObj k A)) (frameObj ι (resolvedObj k B))
      (η ≫ freeMor (ι := ι) v)
  have hmap : ∀ (v : P ⟶ resolvedObj k B) (w : (zeroHomology k ι).obj ((functor k ι).obj P) ⟶ _),
      w = ⟨(semifreeZeroHomology k).map v, 1⟩ →
      (resolvedMatrices k ι).map ((homEquiv' C D).symm (F v)) =
        (zeroHomology k ι).map η ≫ w := fun v w hw => by
    refine (resolvedMatrices_map (F v)).trans ((congrArg (zeroHomology k ι).map
      (Equiv.symm_apply_apply _ _)).trans (((zeroHomology k ι).map_comp η _).trans
        (congrArg ((zeroHomology k ι).map η ≫ ·) (Eq.trans ?_ hw.symm))))
    refine MatrixAlgebra.Hom.ext (congrArg (semifreeZeroHomology k).map (algebraMor_freeMor v)) ?_
    exact (congrArg (fun M => Matrix.map M _) (simplexMatrix_freeMor v)).trans
      (Matrix.map_one _ (map_zero _) (map_one _))
  obtain ⟨ε, h₁, h₀⟩ := exists_resolved_edge C D ((homEquiv' C D).symm (F g))
    ((homEquiv' C D).symm (F g')) (by
      rw [hmap g _ rfl, hmap g' _ rfl]
      refine MatrixAlgebra.Hom.ext ?_ ?_
      · show algebraClass η ≫ (semifreeZeroHomology k).map g =
          algebraClass η ≫ (semifreeZeroHomology k).map g'
        exact (congrArg (algebraClass η ≫ ·) hg).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ inv (resolvedZeroClass B)) hb).trans
            ((Category.assoc _ _ _).trans (congrArg (algebraClass η ≫ ·) hg'.symm))))
      · show 1 * (classMatrix _).map ((semifreeZeroHomology k).map g).hom =
          1 * (classMatrix _).map ((semifreeZeroHomology k).map g').hom
        refine congrArg (1 * ·) ((congrArg (fun q => Matrix.map _ (CommAlgCat.Hom.hom q)) hg).trans ?_)
        refine Eq.trans ?_ (congrArg (fun q => Matrix.map _ (CommAlgCat.Hom.hom q)) hg').symm
        exact (Matrix.ext fun i j => congrArg (inv (resolvedZeroClass B)).hom
          (congrFun (congrFun hM i) j)))
  rw [Equiv.apply_symm_apply] at h₁ h₀
  have hval : ∀ v, (universalComp η (resolvedObj k B)).app _ (homEquiv' P _ v) = F v := fun v => by
    refine Eq.trans ?_ (Subtype.ext (congrArg Subtype.val
      (CoherentNerve.homEquiv'_comp η (freeMor (ι := ι) v))).symm)
    refine congrArg₂ CoherentNerve.sComp (CoherentNerve.constSimplex_zero η) ?_
    exact ((congrArg (homEquiv' _ _) (CoherentNerve.underlying_map (functor k ι) v)).trans
      ((homEquiv' _ _).apply_symm_apply _)).symm
  have := isIso_universalComp η hη (resolvedObj k B)
  obtain ⟨ε', hε'⟩ := ((ConcreteCategory.bijective_of_isIso
    ((universalComp η (resolvedObj k B)).app (op ⦋1⦌))).2 ε)
  have hinj := (ConcreteCategory.bijective_of_isIso
    ((universalComp η (resolvedObj k B)).app (op ⦋0⦌))).1
  have e₁ : (sHom P (resolvedObj k B)).δ 1 ε' = homEquiv' P _ g := hinj
    ((SSet.δ_naturality_apply (universalComp η (resolvedObj k B)) 1 ε').trans
      ((congrArg _ hε').trans (h₁.trans (hval g).symm)))
  have e₀ : (sHom P (resolvedObj k B)).δ 0 ε' = homEquiv' P _ g' := hinj
    ((SSet.δ_naturality_apply (universalComp η (resolvedObj k B)) 0 ε').trans
      ((congrArg _ hε').trans (h₀.trans (hval g').symm)))
  have e := isConstantOnEdges_semifreeZeroHomology (X := P) (Y := resolvedObj k B) ε'
  rw [e₁, e₀, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hg, hg'] at e
  exact (cancel_mono (inv (resolvedZeroClass B))).1 e

/-- The arrow of the object of an edge is the edge. -/
theorem homotopy_app_ofEdge {C D : SSet.{u + 1}} {G : D ⟶ C} {c : C _⦋0⦌} {d : D _⦋0⦌}
    (e : SSet.Edge c (G.app _ d)) :
    (underObjects.homotopy (𝟙 (underObjects G c))).app _
      ((underObjects G c).σ 0 (underObjects.ofEdge e), SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1}))) =
        e.edge := by
  have h := underObjects.homotopy_const_ofEdge e (Δ[0] : SSet.{u + 1})
  rw [← Category.comp_id (SSet.const _ : (Δ[0] : SSet.{u + 1}) ⟶ _), underObjects.homotopy_comp]
    at h
  refine Eq.trans ?_ ((ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋1⦌))
    (((Δ[0] : SSet.{u + 1}).σ 0 (stdSimplex.obj₀Equiv.symm 0),
      SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1}))) :
        ((Δ[0] : SSet.{u + 1}) ⊗ Δ[1] : SSet.{u + 1}) _⦋1⦌)).trans ?_)
  · refine congrArg (fun w => (underObjects.homotopy (𝟙 (underObjects G c))).app _ (w, _)) ?_
    exact (const_app_one _ ((Δ[0] : SSet.{u + 1}).σ 0 (stdSimplex.obj₀Equiv.symm 0))).symm
  · exact (congrArg ((SSet.yonedaEquiv.symm e.edge).app _) rfl).trans
      (SSet.yonedaEquiv.apply_symm_apply e.edge)

/-- A map of cylinders on the arrow at a vertex. -/
theorem app_cylinderArrow {U W M : SSet.{u + 1}} {φ : U ⟶ W} {K : W ⊗ Δ[1] ⟶ M}
    {L : U ⊗ Δ[1] ⟶ M} (h : φ ▷ Δ[1] ≫ K = L) (v : U _⦋0⦌) :
    K.app _ (W.σ 0 (φ.app _ v), SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1}))) =
      L.app _ (U.σ 0 v, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1}))) :=
  (congrArg (fun w => K.app _ (w, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1}))))
    (SSet.σ_naturality_apply φ 0 v).symm).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋1⦌))
        ((U.σ 0 v, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1}))) : (U ⊗ Δ[1] : SSet.{u + 1}) _⦋1⦌))

/-- The component at an object, from its arrow. -/
theorem componentHom_frameArrow {R : (frameModules k ι).Obj}
    {Q : ∀ {A B : MatrixAlgebra k ι}, (A ⟶ B) → Prop} {X Y : (frameModules k ι).Obj}
    (f : X ⟶ Y) (x : (framesUnder R) _⦋0⦌)
    (hx : frameArrow R x = (CoherentNerve.ofNerve _).app (op ⦋1⦌) (ComposableArrows.mk₁ f))
    (h : Q ((zeroHomology k ι).map f)) :
    Q (componentHom.{u + 1, u}
      (underObjects.homotopy (𝟙 (framesUnder R)) ≫ toMatrices k ι) x) :=
  componentHom_induction.{u + 1, u} (P := @Q) _ x
    (ComposableArrows.mk₁ ((zeroHomology k ι).map f))
    ((congrArg ((toMatrices k ι).app (op ⦋1⦌)) hx).trans (toMatrices_edge f)) h

/-- **A universal matrix gives a strongly initial object.** -/
theorem isStronglyInitial_of_isUniversal {A C : CommAlgCat.{u} k}
    (x : (framesUnder (frameObj ι (resolvedObj k A))) _⦋0⦌)
    (hb : (underObjects.base _ _).app _ x = dgVertex (resolvedObj k C))
    (hx : MatrixAlgebra.Hom.IsUniversal (componentHom.{u + 1, u}
      (underObjects.homotopy (𝟙 (framesUnder (frameObj ι (resolvedObj k A)))) ≫ toMatrices k ι) x)) :
    ∃ hxV, IsStronglyInitial (X := (InfinityCat.fullSubcomplex
      (framesUnder (frameObj ι (resolvedObj k A)))
      (coCartesianArrows (frameObj ι (resolvedObj k A))) : SSet.{u + 1})) ⟨x, hxV⟩ := by
  let R : (frameModules k ι).Obj := frameObj ι (resolvedObj k A)
  let W := framesUnder R
  let V := InfinityCat.fullSubcomplex W (coCartesianArrows R)
  let H := underObjects.homotopy (𝟙 W) ≫ toMatrices k ι
  let p : W ⟶ DGAlgebra k := underObjects.base _ _
  let π := dgAlgebraPiZero k
  have hxV : x ∈ V.obj (op ⦋0⦌) :=
    (vertex_mem_fullSubcomplex_iff _).2 ((mem_coCartesianArrows_iff R x).2 hx.1)
  refine ⟨hxV, ?_⟩
  obtain ⟨η, e₀, a, z, hzV, e, hη, hedge, hzb, hepi, hz⟩ :=
    exists_isStronglyInitial_coCartesianArrows R
  obtain ⟨hH₀, hH₁⟩ := underObjects.homotopy_ends (𝟙 W)
  have hstart : ι₀ ≫ H = SSet.const _ := (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ toMatrices k ι) hH₀).trans (const_comp _ _))
  have hend : ι₁ ≫ H = (p ≫ CoherentNerve.mapOfEnriched (functor k ι)) ≫ toMatrices k ι :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ toMatrices k ι)
      (hH₁.trans (congrArg (· ≫ CoherentNerve.mapOfEnriched (functor k ι)) (Category.id_comp _))))
  have hfree : ∀ {v v' : W _⦋0⦌} (ε : SSet.Edge v v'),
      (edgeHom.{u + 1, u} (ι₁ ≫ H) ε).entries = 1 := fun ε => by
    rw [hend]
    exact entries_edgeHom_free p ε
  have hforget : (ι₁ ≫ H) ≫ nerveMap (MatrixAlgebra.forget k ι) = p ≫ π := by
    rw [hend]
    exact (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
      (congrArg (p ≫ ·) (functor_comp_toMatrices_forget k ι)))
  have hmap : ∀ (Q : ∀ {A B : CommAlgCat.{u} k}, (A ⟶ B) → Prop) {v v' : W _⦋0⦌}
      (ε : SSet.Edge v v'), Q (pointMap π p ε) ↔ Q (edgeHom.{u + 1, u} (ι₁ ≫ H) ε).base := by
    intro Q v v' ε
    have key : ∀ (φ : W ⟶ nerve (CommAlgCat.{u} k)),
        (ι₁ ≫ H) ≫ nerveMap (MatrixAlgebra.forget k ι) = φ →
        (Q (nerve.homEquiv (ε.map φ)) ↔ Q (edgeHom.{u + 1, u} (ι₁ ≫ H) ε).base) := by
      rintro φ rfl
      exact iff_of_eq (congrArg (fun f => Q f)
        (HigherCat.homEquiv_map_nerveMap (MatrixAlgebra.forget k ι) (ε.map (ι₁ ≫ H))))
    exact key _ hforget
  have : Epi (edgeHom.{u + 1, u} (ι₁ ≫ H) e).base := (hmap (fun f => Epi f) e).1 hepi
  have hy : MatrixAlgebra.Hom.DetectsMaps
      (componentHom.{u + 1, u} H (underObjects.ofEdge e₀)) :=
    componentHom_frameArrow (Q := fun {A B} f => MatrixAlgebra.Hom.DetectsMaps f) η _
      ((homotopy_app_ofEdge e₀).trans hedge) (detectsMaps_universalHom A η hη)
  obtain ⟨ε⟩ := hz.nonempty_edge ⟨x, hxV⟩
  let ε' : SSet.Edge z x := ε.map V.ι
  have hiso : IsIso (pointMap π p ε') := (hmap (fun f => IsIso f) ε').2
    (MatrixAlgebra.isIso_base_edgeHom H hstart hfree e ε' hy
      ((mem_coCartesianArrows_iff R z).1 ((vertex_mem_fullSubcomplex_iff _).1 hzV)) hx)
  have hinv : InfinityCat.IsInvertibleEdge (ε'.map p) :=
    isInvertibleEdge_of_isIso_edgeMap
      (fun q hq v hv hd => exists_d_eq_localised_polynomialObj A hq a hv hd)
      (fun q hq v hv hd => exists_d_eq_resolvedObj C hq hv hd) _ hzb hb hiso
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory (SimplicialNerve (semifreeAlgebras k).Obj) := quasicategory_dgAlgebra k
  have : Quasicategory W := underObjects.quasicategory _ _
  have : Quasicategory (V : SSet.{u + 1}) := quasicategory_fullSubcomplex _
  obtain ⟨J⟩ := hinv.nonempty_invStruct
  have hW := isInvertibleEdge_mk'_of_isInvertibleEdge
    ((underObjects.leftFibrations_base _ _).isInvertibleEdge_of_map (e := ε'.edge) ⟨J.ofEq rfl⟩)
  obtain ⟨I⟩ := (isInvertibleEdge_fullSubcomplex ε.edge hW).nonempty_invStruct
  exact hz.of_invStruct (e := ε) (I.ofEq rfl)

/-- **A universal matrix over an ordinary algebra gives a universal arrow of free families.** -/
theorem isUniversalArrow_of_isUniversal {A C : CommAlgCat.{u} k}
    (f : frameObj ι (resolvedObj k A) ⟶ frameObj ι (resolvedObj k C))
    (hf : MatrixAlgebra.Hom.IsUniversal ((zeroHomology k ι).map f))
    (e : SSet.Edge (freeVertex (frameObj ι (resolvedObj k A)))
      ((freeFamilies k ι).app _ (dgVertex (resolvedObj k C))))
    (he : (moduleValue k).app _ e.edge = (toFamily k ι).app _
      ((CoherentNerve.ofNerve _).app (op ⦋1⦌) (ComposableArrows.mk₁ f))) :
    IsUniversalArrow (freeFamilies k ι) e := by
  let R : (frameModules k ι).Obj := frameObj ι (resolvedObj k A)
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  obtain ⟨φ, hφ, hbase, hhom⟩ := exists_underObjects_iso R
  let v := underObjects.ofEdge e
  let x := (φ ≫ (InfinityCat.fullSubcomplex (framesUnder R) (coCartesianArrows R)).ι).app _ v
  have harrow : frameArrow R x =
      (CoherentNerve.ofNerve _).app (op ⦋1⦌) (ComposableArrows.mk₁ f) := by
    refine toFamily_injective _ (Eq.trans ?_ he)
    exact (app_cylinderArrow hhom v).trans
      (congrArg ((moduleValue k).app (op ⦋1⦌)) (homotopy_app_ofEdge e))
  have hb : (underObjects.base _ _).app _ x = dgVertex (resolvedObj k C) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hbase (op ⦋0⦌)) v).trans
      (underObjects.base_ofEdge e)
  obtain ⟨hxV, hx⟩ := isStronglyInitial_of_isUniversal x hb
    (componentHom_frameArrow (Q := fun {A B} g => MatrixAlgebra.Hom.IsUniversal g) f x harrow hf)
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1}) := quasicategory_tensorObj _ _
  have := (leftFibrations_markedFamiliesProj (isCoCartesianFibration_moduleFamilyProj k)
    (singlePosition k) Δ[0]).innerFibration
  have : Quasicategory (singleModuleFamilies k) :=
    quasicategory_of_innerFibration (markedFamiliesProj _ _ _)
  exact underObjects.isUniversalArrow_of_isStronglyInitial
    ((InfinityCat.isStronglyInitial_app_iff_of_isIso φ v).1 hx)

end Frame

end DerivedGeometry

end
