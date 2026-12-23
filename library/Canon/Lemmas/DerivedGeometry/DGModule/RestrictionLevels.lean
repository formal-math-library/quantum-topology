import Canon.DerivedGeometry.DG.ModuleObjects
import Canon.Lemmas.DerivedGeometry.AnimatedDG.KernelFilling
import Canon.Lemmas.DerivedGeometry.DG.TupleElements
import Canon.Lemmas.DerivedGeometry.DGModule.Basic
import Canon.Lemmas.DerivedGeometry.DGModule.FacelessForms

/-!
# Acyclic surjections over a map of algebras, on all levels of forms

Let `φ : R → S` be a map of semifree algebras and `q` a semilinear surjection with acyclic kernel
from a semifree `R`-module to a semifree `S`-module, extended to all levels of forms.  On every
level the extension is surjective, a simplex below with compatible lifts of its faces lifts with
these faces, and the elements of the kernel that vanish on the boundary form an acyclic complex.

## Main definitions and results

* `DerivedGeometry.IsLevelwiseMap`: an extension of a semilinear map to all levels.
* `DerivedGeometry.IsLevelwiseMap.exists_preimage`: surjectivity in every degree.
* `DerivedGeometry.IsLevelwiseMap.exists_preimage_faces`: lifts with given faces.
* `DerivedGeometry.IsLevelwiseMap.exists_faceless_primitive`: acyclicity relative to the boundary.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialObject DirectSum

namespace DerivedGeometry

section Faces

variable {A : SimplicialObject AddCommGrpCat.{u}}

/-- If all faces but the first vanish, the first has no faces. -/
theorem hasNoFaces_face_zero {n : ℕ} {y : A _⦋n + 1⦌} (h : ∀ j, j ≠ 0 → A.δ j y = 0) :
    HasNoFaces (A.δ 0 y) := by
  cases n with
  | zero => trivial
  | succ m =>
    intro i
    refine (isSphere_faces y 0 i (Fin.zero_le i)).symm.trans ?_
    exact (congrArg (A.δ _) (h i.succ (Fin.succ_ne_zero i))).trans (map_zero _)

/-- An element without faces and zeros are the faces of a simplex below. -/
theorem isSphere_update {n : ℕ} {v : A _⦋n⦌} (hv : HasNoFaces v) :
    IsSphere (Function.update 0 0 v : Fin (n + 2) → A _⦋n⦌) := by
  cases n with
  | zero => trivial
  | succ m =>
    have h : ∀ (s : Fin (m + 3)) (r : Fin (m + 2)),
        A.δ r ((Function.update 0 0 v : Fin (m + 3) → A _⦋m + 1⦌) s) = 0 := by
      intro s r
      rcases eq_or_ne s 0 with rfl | hs
      · rw [Function.update_self]; exact hv r
      · rw [Function.update_of_ne hs]; exact map_zero _
    intro i j _
    rw [h, h]

end Faces

variable {k : Type u} [CommRing k]

/-- The extension of a map of algebras to a level, on the algebras of the levels of tuples. -/
noncomputable abbrev levelScalarMap {X Y : SemifreeTuple k} (φ : X.alg.1 ⟶ Y.alg.1)
    (d : SimplexCategoryᵒᵖ) :
    (X.level d).alg.obj.carrier →ₐ[k] (Y.level d).alg.obj.carrier :=
  (formsMap φ d).hom.toAlgHom

/-- The forms in the algebra of a level. -/
noncomputable abbrev levelForms (X : SemifreeTuple k) (d : SimplexCategoryᵒᵖ) :
    ((polynomialForms k).obj d).obj.carrier →ₐ[k] (X.level d).alg.obj.carrier :=
  ((formsIncl X.alg.1).app d).hom.toAlgHom

/-- A map of algebras fixes the forms. -/
theorem levelScalarMap_levelForms {X Y : SemifreeTuple k} (φ : X.alg.1 ⟶ Y.alg.1)
    (d : SimplexCategoryᵒᵖ) (t : ((polynomialForms k).obj d).obj.carrier) :
    levelScalarMap φ d (levelForms X d t) = levelForms Y d t :=
  congrArg (fun g : (polynomialForms k).obj d ⟶ (tensorForms Y.alg.1).obj d => g.hom.toAlgHom t)
    (formsIncl_formsMap φ d)

open SemifreeTuple

variable {X Y : SemifreeTuple k} {a : Fin X.index.card} {b : Fin Y.index.card}

/-- A semilinear map on all levels of forms that extends a map `q` of semifree modules and is
compatible with the restrictions. -/
structure IsLevelwiseMap (φ : X.alg.1 ⟶ Y.alg.1)
    (q : (X.obj a).toDGModule.carrier →+ (Y.obj b).toDGModule.carrier)
    (Q : ∀ d, ((X.level d).obj a).carrier →+ ((Y.level d).obj b).carrier) : Prop where
  /-- Degrees are kept. -/
  mem : ∀ d {l : ℤ} {u : ((X.level d).obj a).carrier},
    u ∈ ((X.level d).obj a).deg l → Q d u ∈ ((Y.level d).obj b).deg l
  /-- It is semilinear over the extension of the map of algebras. -/
  smul : ∀ d (r : (X.level d).alg.obj.carrier) u, Q d (r • u) = levelScalarMap φ d r • Q d u
  /-- It commutes with the differentials. -/
  comm_d : ∀ d u, Q d (((X.level d).obj a).d u) = ((Y.level d).obj b).d (Q d u)
  /-- It commutes with the restrictions. -/
  comm_restrict : ∀ {d d'} (f : d ⟶ d') u, Q d' (X.restrict f a u) = Y.restrict f b (Q d u)
  /-- It extends `q`. -/
  constants : ∀ d x, Q d ((X.obj a).toBaseChange ((constIncl X.alg.1).app d).hom x) =
    (Y.obj b).toBaseChange ((constIncl Y.alg.1).app d).hom (q x)

namespace IsLevelwiseMap

variable {φ : X.alg.1 ⟶ Y.alg.1} {q : (X.obj a).toDGModule.carrier →+ (Y.obj b).toDGModule.carrier}
  {Q : ∀ d, ((X.level d).obj a).carrier →+ ((Y.level d).obj b).carrier}
  (hQ : IsLevelwiseMap φ q Q)

include hQ

/-- The extension commutes with taking homogeneous parts. -/
theorem map_component (d : SimplexCategoryᵒᵖ) (l : ℤ) (u : ((X.level d).obj a).carrier) :
    Q d (((X.level d).obj a).component l u) = ((Y.level d).obj b).component l (Q d u) := by
  induction u using DGModule.induction_on with
  | h₀ => simp only [map_zero]
  | hadd y z hy hz => simp only [map_add, hy, hz]
  | hmem m y hy =>
    rcases eq_or_ne m l with rfl | h
    · rw [DGModule.component_of_mem hy, DGModule.component_of_mem (hQ.mem d hy)]
    · rw [DGModule.component_of_mem_ne hy h, DGModule.component_of_mem_ne (hQ.mem d hy) h, map_zero]

/-- The extension is surjective on every level. -/
theorem surjective (hq : Function.Surjective q) (n : ℕ) :
    Function.Surjective (Q (op ⦋n⦌)) := by
  classical
  intro w
  let d : SimplexCategoryᵒᵖ := op ⦋n⦌
  let B := (Y.level d).alg.obj
  let inclR := levelForms X d
  let inclS := levelForms Y d
  let cS : Y.alg.1.obj.carrier →ₐ[k] B.carrier := ((constIncl Y.alg.1).app d).hom.toAlgHom
  have hincl : ∀ t, levelScalarMap φ d (inclR t) = inclS t := levelScalarMap_levelForms φ d
  let w' : (Y.obj b).basis →₀ B.carrier := w
  suffices h : ∀ i (c : B.carrier), ∃ v, Q d v =
      (Finsupp.single i c : (Y.obj b).basis →₀ B.carrier) by
    choose v hv using h
    refine ⟨∑ i ∈ w'.support, v i (w' i), (map_sum (Q d) _ _).trans ?_⟩
    exact (Finset.sum_congr rfl fun i _ => hv i (w' i)).trans w'.sum_single
  intro i c
  -- constants on the right of forms
  have hgen : ∀ (s : Y.alg.1.obj.carrier) (t : ((polynomialForms k).obj d).obj.carrier),
      ∃ v, Q d v = (Finsupp.single i (inclS t * cS s) : (Y.obj b).basis →₀ B.carrier) := by
    intro s t
    obtain ⟨x, hx⟩ := hq (Finsupp.single i s : (Y.obj b).basis →₀ Y.alg.1.obj.carrier)
    let u₀ : ((X.level d).obj a).carrier :=
      (X.obj a).toBaseChange ((constIncl X.alg.1).app d).hom x
    refine ⟨inclR t • u₀, (hQ.smul d _ _).trans ?_⟩
    refine (congrArg₂ (fun (r : B.carrier) (u : ((Y.level d).obj b).carrier) => r • u) (hincl t)
      ((hQ.constants d x).trans (congrArg _ hx))).trans ?_
    refine Eq.trans ?_ (Finsupp.smul_single (inclS t) i (cS s))
    exact congrArg (inclS t • ·) (Finsupp.mapRange_single (hf := map_zero cS))
  obtain ⟨z, rfl⟩ := (formsCoefficients Y.alg.1 n).symm.surjective c
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, (map_zero (Q d)).trans (by rw [map_zero]; exact (Finsupp.single_zero i).symm)⟩
  | add z z' h h' =>
    obtain ⟨v, hv⟩ := h
    obtain ⟨v', hv'⟩ := h'
    exact ⟨v + v', by rw [map_add, hv, hv', map_add]; exact (Finsupp.single_add i _ _).symm⟩
  | tmul s t =>
    induction s using DirectSum.Decomposition.inductionOn Y.alg.1.obj.deg with
    | zero => exact ⟨0, (map_zero (Q d)).trans (by rw [TensorProduct.zero_tmul, map_zero]; exact (Finsupp.single_zero i).symm)⟩
    | add s s' h h' =>
      obtain ⟨v, hv⟩ := h
      obtain ⟨v', hv'⟩ := h'
      exact ⟨v + v', by
        rw [map_add, hv, hv', TensorProduct.add_tmul, map_add]
        exact (Finsupp.single_add i _ _).symm⟩
    | @homogeneous p s =>
      let P : CommDGAlgCat.{u} k := (polynomialForms k).obj d
      let t' : P.obj.carrier := t
      suffices H : ∀ t' : P.obj.carrier,
          ∃ v, Q d v = (Finsupp.single i (CommDGAlgCat.tm (A := Y.alg.1) (B := P) s.1 t') :
            (Y.obj b).basis →₀ B.carrier) from H t'
      intro t'
      induction t' using DirectSum.Decomposition.inductionOn P.obj.deg with
      | zero => exact ⟨0, (map_zero (Q d)).trans (by rw [CommDGAlgCat.tm_zero]; exact (Finsupp.single_zero i).symm)⟩
      | add t t' h h' =>
        obtain ⟨v, hv⟩ := h
        obtain ⟨v', hv'⟩ := h'
        exact ⟨v + v', by rw [map_add, hv, hv', CommDGAlgCat.tm_add]; exact (Finsupp.single_add i _ _).symm⟩
      | @homogeneous r t =>
        obtain ⟨v, hv⟩ := hgen s.1 t.1
        refine ⟨((r * p).negOnePow : ℤ) • v, (map_zsmul (Q d) _ _).trans ?_⟩
        rw [hv]
        refine (Finsupp.smul_single _ i _).trans (congrArg (Finsupp.single i) ?_)
        change ((r * p).negOnePow : ℤ) • (CommDGAlgCat.tm (A := Y.alg.1) (B := P) 1 t.1 *
          CommDGAlgCat.tm (A := Y.alg.1) (B := P) s.1 1) = _
        rw [CommDGAlgCat.tm_mul _ _ t.2 s.2, one_mul, mul_one, smul_smul, ← Units.val_mul,
          Int.units_mul_self, Units.val_one, one_smul]

/-- The extension is surjective in every degree. -/
theorem exists_preimage (hq : Function.Surjective q) (n : ℕ) {l : ℤ}
    {w : ((Y.level (op ⦋n⦌)).obj b).carrier} (hw : w ∈ ((Y.level (op ⦋n⦌)).obj b).deg l) :
    ∃ v ∈ ((X.level (op ⦋n⦌)).obj a).deg l, Q (op ⦋n⦌) v = w := by
  obtain ⟨v, rfl⟩ := hQ.surjective hq n w
  exact ⟨_, DGModule.component_mem _ l v,
    (hQ.map_component _ l v).trans (DGModule.component_of_mem hw)⟩

/-- The extension in one degree, as a map of simplicial abelian groups. -/
noncomputable def degreeMap (l : ℤ) : X.degreePart a l ⟶ Y.degreePart b l where
  app d := AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun x => ⟨Q d x.1, hQ.mem d x.2⟩)
    fun x y => Subtype.ext (map_add (Q d) x.1 y.1))
  naturality _ _ f :=
    AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => Subtype.ext (hQ.comm_restrict f x.1))

/-- The extension in one degree is surjective on every level. -/
theorem degreeMap_surjective (hq : Function.Surjective q) (n : ℕ) (l : ℤ) :
    Function.Surjective ((hQ.degreeMap l).app (op ⦋n⦌)) := fun w => by
  obtain ⟨v, hv, h⟩ := hQ.exists_preimage hq n w.2
  exact ⟨⟨v, hv⟩, Subtype.ext h⟩

/-- An element below with compatible lifts of its faces lifts with these faces. -/
theorem exists_preimage_faces (hq : Function.Surjective q) {n : ℕ} {l : ℤ}
    {x : Fin (n + 2) → X.degreePart a l _⦋n⦌} (hx : IsSphere x)
    {w : Y.degreePart b l _⦋n + 1⦌}
    (hw : ∀ j, (hQ.degreeMap l).app _ (x j) = (Y.degreePart b l).δ j w) :
    ∃ y, (hQ.degreeMap l).app _ y = w ∧ ∀ j, (X.degreePart a l).δ j y = x j :=
  (X.degreeWeights a l).exists_preimage_faces_eq (fun m i u hu => Subtype.ext (by
    refine (hQ.smul (op ⦋m⦌) (X.coordinate m i) u.1).trans ?_
    exact (congrArg (_ • ·) (congrArg Subtype.val hu)).trans (smul_zero _)))
    (hQ.degreeMap_surjective hq _ l) hx hw

/-- The kernel on a point is acyclic. -/
theorem exists_primitive_zero (hker : ∀ (l : ℤ), ∀ x ∈ (X.obj a).toDGModule.deg l,
      q x = 0 → (X.obj a).toDGModule.d x = 0 →
        ∃ y ∈ (X.obj a).toDGModule.deg (l + 1), q y = 0 ∧ (X.obj a).toDGModule.d y = x)
    {l : ℤ} {x : ((X.level (op ⦋0⦌)).obj a).carrier}
    (hx : x ∈ ((X.level (op ⦋0⦌)).obj a).deg l) (hqx : Q _ x = 0)
    (hdx : ((X.level (op ⦋0⦌)).obj a).d x = 0) :
    ∃ y ∈ ((X.level (op ⦋0⦌)).obj a).deg (l + 1), Q _ y = 0 ∧
      ((X.level (op ⦋0⦌)).obj a).d y = x := by
  let χ : X.alg.1.obj ⟶ (X.level (op ⦋0⦌)).alg.obj := ((constIncl X.alg.1).app (op ⦋0⦌)).hom
  let χY : Y.alg.1.obj ⟶ (Y.level (op ⦋0⦌)).alg.obj := ((constIncl Y.alg.1).app (op ⦋0⦌)).hom
  have hφ := DGModule.constIncl_zero_bijective (R := X.alg.1)
  have hψ := DGModule.constIncl_zero_bijective (R := Y.alg.1)
  let c : (X.obj a).basis →₀ ((tensorForms X.alg.1).obj (op ⦋0⦌)).obj.carrier := x
  choose g hg using fun r => (show ∃ s, χ.toAlgHom s = r from hφ.2 r)
  have hg0 : g 0 = 0 := hφ.1 ((hg 0).trans (map_zero _).symm)
  let z : (X.obj a).basis →₀ X.alg.1.obj.carrier := c.mapRange g hg0
  have hz : (X.obj a).toBaseChange χ z = x := Finsupp.ext fun i => hg (c i)
  have hzl : z ∈ (X.obj a).degSubgroup l := fun i => by
    have h1 : χ.toAlgHom (g (c i)) ∈ _ := (hg (c i)).symm ▸ hx i
    have h2 : χ.toAlgHom ↑(decompose X.alg.1.obj.deg (g (c i)) (l - (X.obj a).degree i)) =
        χ.toAlgHom (g (c i)) :=
      (CommDGAlgCat.map_decompose ((constIncl X.alg.1).app (op ⦋0⦌)) _ _).trans
        (decompose_of_mem_same _ h1)
    show g (c i) ∈ X.alg.1.obj.deg _
    rw [← hφ.1 h2]
    exact Subtype.property _
  have hinjY : Function.Injective ((Y.obj b).toBaseChange χY) :=
    Finsupp.mapRange_injective _ (map_zero _) hψ.1
  have hqz : q z = 0 := hinjY
    (((hQ.constants _ z).symm.trans ((congrArg (Q _) hz).trans hqx)).trans (map_zero _).symm)
  have hinjX : Function.Injective ((X.obj a).toBaseChange χ) :=
    Finsupp.mapRange_injective _ (map_zero _) hφ.1
  have hdz : (X.obj a).toDGModule.d z = 0 := hinjX
    (((X.obj a).toBaseChange_d χ z).trans ((congrArg _ hz).trans (hdx.trans (map_zero _).symm)))
  obtain ⟨y, hy, hqy, hdy⟩ := hker l z hzl hqz hdz
  refine ⟨(X.obj a).toBaseChange χ y, (X.obj a).toBaseChange_mem χ hy, ?_,
    ((X.obj a).toBaseChange_d χ y).symm.trans ((congrArg _ hdy).trans hz)⟩
  exact (hQ.constants _ y).trans ((congrArg _ hqy).trans (map_zero _))

variable [Algebra ℚ k]

/-- The elements killed by the extension and by every face form an acyclic complex. -/
theorem exists_faceless_primitive (hq : Function.Surjective q)
    (hker : ∀ (l : ℤ), ∀ x ∈ (X.obj a).toDGModule.deg l,
      q x = 0 → (X.obj a).toDGModule.d x = 0 →
        ∃ y ∈ (X.obj a).toDGModule.deg (l + 1), q y = 0 ∧ (X.obj a).toDGModule.d y = x)
    (n : ℕ) {l : ℤ} {x : X.degreePart a l _⦋n⦌} (hx : HasNoFaces x) (hqx : Q _ x.1 = 0)
    (hdx : ((X.level (op ⦋n⦌)).obj a).d x.1 = 0) :
    ∃ y : X.degreePart a (l + 1) _⦋n⦌, HasNoFaces y ∧ Q _ y.1 = 0 ∧
      ((X.level (op ⦋n⦌)).obj a).d y.1 = x.1 := by
  induction n generalizing l with
  | zero =>
    obtain ⟨y, hy, hqy, hdy⟩ := hQ.exists_primitive_zero hker x.2 hqx hdx
    exact ⟨⟨y, hy⟩, trivial, hqy, hdy⟩
  | succ n ih =>
    -- a primitive with vanishing faces away from the face `0`, corrected into the kernel
    have horn : ∀ (Z : SemifreeTuple k) (c : Fin Z.index.card) {m : ℤ}
        {w : ((Z.level (op ⦋n + 1⦌)).obj c).carrier}, w ∈ ((Z.level (op ⦋n + 1⦌)).obj c).deg m →
        (∀ j, j ≠ 0 → Z.restrict (SimplexCategory.δ j).op c w = 0) →
        ((Z.level (op ⦋n + 1⦌)).obj c).d w = 0 →
        ∃ y ∈ ((Z.level (op ⦋n + 1⦌)).obj c).deg (m + 1),
          (∀ j, j ≠ 0 → Z.restrict (SimplexCategory.δ j).op c y = 0) ∧
            ((Z.level (op ⦋n + 1⦌)).obj c).d y = w := by
      intro Z c m w hw hw₀ hdw
      obtain ⟨y, hy, hy₀, hdy⟩ := (Z.levelModule (op ⦋n + 1⦌) c).exists_kernel_primitive
        (fun j : {j : Fin (n + 2) // j ≠ 0} =>
          ((tensorForms Z.alg.1).map (SimplexCategory.δ j.1).op).hom)
        (fun p e he he₀ hde => by
          obtain ⟨e', h₁, h₂, h₃⟩ :=
            exists_horn_primitive Z.alg.1 0 he (fun j hj => he₀ ⟨j, hj⟩) hde
          exact ⟨e', h₁, fun j => h₂ j.1 j.2, h₃⟩)
        (x := w) (n := m + 1) (by rw [add_sub_cancel_right]; exact hw)
        (fun i j => congrArg (fun u : (Z.levelModule (op ⦋n⦌) c).basis →₀
          ((tensorForms Z.alg.1).obj (op ⦋n⦌)).obj.carrier => u i) (hw₀ j.1 j.2))
        hdw
      exact ⟨y, hy, fun j hj => Finsupp.ext fun i => hy₀ i ⟨j, hj⟩, hdy⟩
    obtain ⟨y₁, hy₁, hy₁₀, hdy₁⟩ := horn X a x.2 (fun j _ => congrArg Subtype.val (hx j)) hdx
    obtain ⟨z, hz, hz₀, hdz⟩ := horn Y b (hQ.mem _ hy₁)
      (fun j hj => by rw [← hQ.comm_restrict, hy₁₀ j hj, map_zero])
      (by rw [← hQ.comm_d, hdy₁, hqx])
    obtain ⟨z', hz', hz'₀⟩ := exists_preimage_horn (hQ.degreeMap (l + 1 + 1)) 0
      (hQ.degreeMap_surjective hq _ _) (w := ⟨z, hz⟩) (fun j hj => Subtype.ext (hz₀ j hj))
    let y₂ : X.degreePart a (l + 1) _⦋n + 1⦌ := ⟨y₁ - ((X.level (op ⦋n + 1⦌)).obj a).d z'.1,
      sub_mem hy₁ (by simpa using ((X.level (op ⦋n + 1⦌)).obj a).d_mem z'.2)⟩
    have hqy₂ : Q _ y₂.1 = 0 := by
      rw [map_sub, hQ.comm_d, show Q _ z'.1 = z from congrArg Subtype.val hz', hdz, sub_self]
    have hy₂₀ : ∀ j, j ≠ 0 → X.restrict (SimplexCategory.δ j).op a y₂.1 = 0 := fun j hj => by
      rw [map_sub, X.restrict_d, show X.restrict (SimplexCategory.δ j).op a z'.1 = 0 from
        congrArg Subtype.val (hz'₀ j hj), map_zero, hy₁₀ j hj, sub_zero]
    have hdy₂ : ((X.level (op ⦋n + 1⦌)).obj a).d y₂.1 = x.1 := by
      rw [map_sub, ((X.level (op ⦋n + 1⦌)).obj a).d_d, sub_zero, hdy₁]
    -- its face `0` is a cycle of the kernel without faces
    obtain ⟨v, hv, hqv, hdv⟩ := ih (x := (X.degreePart a (l + 1)).δ 0 y₂)
      (hasNoFaces_face_zero (A := X.degreePart a (l + 1)) fun j hj => Subtype.ext (hy₂₀ j hj))
      (by
        show Q _ (X.restrict (SimplexCategory.δ 0).op a y₂.1) = 0
        rw [hQ.comm_restrict, hqy₂, map_zero])
      (by
        show ((X.level (op ⦋n⦌)).obj a).d (X.restrict (SimplexCategory.δ 0).op a y₂.1) = 0
        rw [← X.restrict_d, hdy₂]
        exact congrArg Subtype.val (hx 0))
    -- extend the primitive of the face
    let u : Fin (n + 2) → X.degreePart a (l + 1 + 1) _⦋n⦌ := Function.update 0 0 v
    obtain ⟨V, hqV, hV⟩ := hQ.exists_preimage_faces hq
      (x := u) (isSphere_update hv)
      (w := 0) (fun j => by
        simp only [u]
        rw [map_zero]
        rcases eq_or_ne j 0 with rfl | hj
        · rw [Function.update_self]; exact Subtype.ext hqv
        · rw [Function.update_of_ne hj]; exact map_zero _)
    refine ⟨y₂ - ⟨((X.level (op ⦋n + 1⦌)).obj a).d V.1,
      by simpa using ((X.level (op ⦋n + 1⦌)).obj a).d_mem V.2⟩, fun j => Subtype.ext ?_, ?_, ?_⟩
    · show X.restrict (SimplexCategory.δ j).op a (y₂.1 - ((X.level (op ⦋n + 1⦌)).obj a).d V.1) = 0
      rw [map_sub, X.restrict_d, show X.restrict (SimplexCategory.δ j).op a V.1 =
        (u j).1 from congrArg Subtype.val (hV j)]
      simp only [u]
      rcases eq_or_ne j 0 with rfl | hj
      · rw [Function.update_self, hdv]; exact sub_self _
      · rw [Function.update_of_ne hj, hy₂₀ j hj]
        exact (sub_eq_zero.2 (map_zero _).symm)
    · show Q _ (y₂.1 - ((X.level (op ⦋n + 1⦌)).obj a).d V.1) = 0
      rw [map_sub, hqy₂, hQ.comm_d, show Q _ V.1 = 0 from congrArg Subtype.val hqV, map_zero,
        sub_zero]
    · show ((X.level (op ⦋n + 1⦌)).obj a).d (y₂.1 - ((X.level (op ⦋n + 1⦌)).obj a).d V.1) = x.1
      rw [map_sub, ((X.level (op ⦋n + 1⦌)).obj a).d_d, sub_zero, hdy₂]

end IsLevelwiseMap

end DerivedGeometry
