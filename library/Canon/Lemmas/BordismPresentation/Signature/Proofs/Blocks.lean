/-
The blocks of the space of a closed surface in the category of a modular object.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Rules.StandardHandlebody
import Canon.Lemmas.BordismPresentation.Signature.Proofs.Blocks.Dagger

/-!
# Blocks of the space of a closed surface

Let `D` be the data of a modular object made of cells `K` of a modular category, with the trace
on the category a multiple `ρ⁻¹` of that of the ribbon structure.  The space of morphisms from
the unit to the value of the standard surface of genus `g` at the unit is the direct sum over the
colourings of `Hom(𝟙, p₁ ⊗ p₁ᘁ ⊗ ⋯)`.  In these blocks the twists of the tubes, of the loops and
of the joining tubes have the matrices of a seam, a longitude and a joining curve, and the cells
of the handlebody have the vector and the form of the handlebody.

## Main results

* `SignatureTheory.bijective_rowBlock`: the decomposition.
* `SignatureTheory.isBlockOperator_rightTube`, `isBlockOperator_dehnTwistA`,
  `isBlockOperator_joinTube`: the twists.
* `SignatureTheory.isBlockVector_fillCell`, `isBlockForm_drainCell`: the handlebody.
-/

universe w v u

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.SignatureTheory

open FinSemisimpleLinCat DeligneSymMonBicat ModularObjectOfCategory TensorCat MappingClass
  LinearTrace

open ReshetikhinTuraev.ExtendedTheory (pairWord pairsMap joinMap seamMatrix longitudeMatrix
  joinMatrix handleVec handleForm IsBlockOperator IsBlockVector IsBlockForm)

variable {k : Type w} [Field k] {V : DeligneSymMonBicat.{w, v, u} k}
  {A : FinSemisimpleLinCat.{w, v, u} k} [MonoidalCategory A.carrier] [BraidedCategory A.carrier]
  [RightRigidCategory A.carrier] (K : V.BraidedCells A) (θ : 𝟭 A.carrier ≅ 𝟭 A.carrier)
  {Δ : A ⟶ V.monoidal.tensorObj A A} {cap : A ⟶ V.monoidal.tensorUnit.unit}
  (adjm : K.m.functor ⊣ Δ.functor) (adje : K.e.functor ⊣ cap.functor)
  (tA : LinearTrace k A.carrier) (t₂ : LinearTrace k (V.monoidal.tensorObj A A).carrier)
  (t₁ : LinearTrace k V.monoidal.tensorUnit.unit.carrier)

/-- The value of the unit 1-cell at the unit line. -/
abbrev base : A.carrier :=
  K.e.functor.obj V.unitObj

/-- The space of the standard surface of genus `g`. -/
abbrev surfaceSpace (g : ℕ) : Type v :=
  V.unitObj ⟶ cap.functor.obj ((row K θ adjm adje tA t₂ t₁ g).functor.obj (base K))

/-- The component of a cell between two standard surfaces. -/
abbrev surfaceApp {g g' : ℕ}
    (η : surface (data K θ adjm adje tA t₂ t₁) g ⟶ surface (data K θ adjm adje tA t₂ t₁) g') :
    cap.functor.obj ((row K θ adjm adje tA t₂ t₁ g).functor.obj (base K)) ⟶
      cap.functor.obj ((row K θ adjm adje tA t₂ t₁ g').functor.obj (base K)) :=
  NatTrans.app (show (K.e ≫ row K θ adjm adje tA t₂ t₁ g ≫ cap :
      V.monoidal.tensorUnit.unit ⟶ V.monoidal.tensorUnit.unit) ⟶
    K.e ≫ row K θ adjm adje tA t₂ t₁ g' ≫ cap from η) V.unitObj

/-- The operator of a cell on the space of a standard surface. -/
abbrev surfaceOp {g : ℕ}
    (η : surface (data K θ adjm adje tA t₂ t₁) g ⟶ surface (data K θ adjm adje tA t₂ t₁) g) :
    surfaceSpace K θ adjm adje tA t₂ t₁ g →ₗ[k] surfaceSpace K θ adjm adje tA t₂ t₁ g :=
  Linear.rightComp k V.unitObj (surfaceApp K θ adjm adje tA t₂ t₁ η)

/-- The vector of the handlebody. -/
abbrev fillVec (g : ℕ) : surfaceSpace K θ adjm adje tA t₂ t₁ g :=
  NatTrans.app (show (𝟙 _ : V.monoidal.tensorUnit.unit ⟶ V.monoidal.tensorUnit.unit) ⟶
    K.e ≫ row K θ adjm adje tA t₂ t₁ g ≫ cap from
      fillCell (data K θ adjm adje tA t₂ t₁) g) V.unitObj

/-- The component of the cells which empty the surface. -/
abbrev drainApp (g : ℕ) :
    cap.functor.obj ((row K θ adjm adje tA t₂ t₁ g).functor.obj (base K)) ⟶ V.unitObj :=
  NatTrans.app (show (K.e ≫ row K θ adjm adje tA t₂ t₁ g ≫ cap :
      V.monoidal.tensorUnit.unit ⟶ V.monoidal.tensorUnit.unit) ⟶ 𝟙 _ from
    drainCell (data K θ adjm adje tA t₂ t₁) g) V.unitObj

omit [RightRigidCategory A.carrier] in
/-- The component of a twist of a row inside the surface. -/
theorem surfaceApp_surfaceHom {g : ℕ} (a : Aut (tower (data K θ adjm adje tA t₂ t₁) g)) :
    surfaceApp K θ adjm adje tA t₂ t₁ (surfaceHom (data K θ adjm adje tA t₂ t₁) g a).hom =
      cap.functor.map (rowApp K θ adjm adje tA t₂ t₁ a.hom (base K)) :=
  rfl

omit [RightRigidCategory A.carrier] in
/-- The component of a handle inserted at the start. -/
theorem surfaceApp_genus (g : ℕ) :
    surfaceApp K θ adjm adje tA t₂ t₁ (StandardHandle.genus (data K θ adjm adje tA t₂ t₁) g) =
      cap.functor.map ((row K θ adjm adje tA t₂ t₁ g).functor.map
        ((counitDagger t₂ tA adjm).app (base K))) := by
  let R := row K θ adjm adje tA t₂ t₁ g
  change cap.functor.map (𝟙 (R.functor.obj (base K)) ≫
    R.functor.map ((counitDagger t₂ tA adjm).app (base K))) = _
  rw [Category.id_comp]

omit [RightRigidCategory A.carrier] in
/-- The component of a handle removed at the start. -/
theorem surfaceApp_lower (g : ℕ) :
    surfaceApp K θ adjm adje tA t₂ t₁ (StandardHandle.lower (data K θ adjm adje tA t₂ t₁) g) =
      cap.functor.map ((row K θ adjm adje tA t₂ t₁ g).functor.map
        (adjm.counit.app (base K))) := by
  let R := row K θ adjm adje tA t₂ t₁ g
  change cap.functor.map (R.functor.map (adjm.counit.app (base K)) ≫
    𝟙 (R.functor.obj (base K))) = _
  exact congrArg _ (Category.comp_id _)

variable [MonoidalPreadditive A.carrier] [MonoidalLinear k A.carrier] {ι : Type*}
  (o : ι → A.carrier)

/-- The morphism into a row which a block vector gives. -/
def blockRaw {g : ℕ} (i : Fin g → ι) (u : 𝟙_ A.carrier ⟶ tensorWord (pairWord o i)) :
    base K ⟶ (row K θ adjm adje tA t₂ t₁ g).functor.obj (base K) :=
  K.ν.inv ≫ u ≫ (λ_ _).inv ≫ K.ν.hom ▷ tensorWord (pairWord o i) ≫
    towerIn K θ adjm adje tA t₂ t₁ o i (base K)

/-- The block of a colouring in the space of the surface. -/
def rowBlock {g : ℕ} (i : Fin g → ι) :
    (𝟙_ A.carrier ⟶ tensorWord (pairWord o i)) →ₗ[k] surfaceSpace K θ adjm adje tA t₂ t₁ g where
  toFun u := adje.homEquiv _ _ (blockRaw K θ adjm adje tA t₂ t₁ o i u)
  map_add' u u' := by simp [Adjunction.homEquiv_unit, blockRaw]
  map_smul' c u := by simp [Adjunction.homEquiv_unit, blockRaw]

omit [MonoidalPreadditive A.carrier] [MonoidalLinear k A.carrier] in
/-- A block vector followed by a map of the row which acts on the summands. -/
theorem rowBlock_comp {g g' : ℕ} (i : Fin g → ι) {κ : Type*} [Fintype κ]
    (a : (row K θ adjm adje tA t₂ t₁ g).functor.obj (base K) ⟶
      (row K θ adjm adje tA t₂ t₁ g').functor.obj (base K))
    (j : κ → Fin g' → ι) (c : κ → k)
    (f : ∀ q, tensorWord (pairWord o i) ⟶ tensorWord (pairWord o (j q)))
    (h : towerIn K θ adjm adje tA t₂ t₁ o i (base K) ≫ a =
      ∑ q, c q • (base K ◁ f q ≫ towerIn K θ adjm adje tA t₂ t₁ o (j q) (base K)))
    (u : 𝟙_ A.carrier ⟶ tensorWord (pairWord o i)) :
    rowBlock K θ adjm adje tA t₂ t₁ o i u ≫ cap.functor.map a =
      ∑ q, c q • rowBlock K θ adjm adje tA t₂ t₁ o (j q) (u ≫ f q) := by
  change adje.homEquiv _ _ _ ≫ cap.functor.map a = ∑ q, c q • adje.homEquiv _ _ _
  rw [← adje.homEquiv_naturality_right]
  have hraw : blockRaw K θ adjm adje tA t₂ t₁ o i u ≫ a =
      ∑ q, c q • blockRaw K θ adjm adje tA t₂ t₁ o (j q) (u ≫ f q) := by
    simp only [blockRaw, Category.assoc, h, Preadditive.comp_sum, Linear.comp_smul]
    refine Finset.sum_congr rfl fun q _ => congrArg (c q • ·) ?_
    rw [← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]
  rw [hraw]
  simp [Adjunction.homEquiv_unit, Functor.map_sum, Preadditive.comp_sum]

/-- A sum of modules with projections onto them which are orthogonal and exhaust it. -/
theorem bijective_toModule_of_proj {R κ : Type*} [CommRing R] [Fintype κ] [DecidableEq κ]
    {M : κ → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] {N : Type*} [AddCommGroup N]
    [Module R N] (f : ∀ i, M i →ₗ[R] N) (p : ∀ i, N →ₗ[R] M i) (hid : ∀ i u, p i (f i u) = u)
    (hne : ∀ i l, l ≠ i → ∀ u, p l (f i u) = 0) (htot : ∀ w, ∑ i, f i (p i w) = w) :
    Function.Bijective (DirectSum.toModule R κ N f) := by
  refine ⟨fun x y hxy => DFinsupp.ext fun l => ?_, fun w => ?_⟩
  · have hl : ∀ z, p l (DirectSum.toModule R κ N f z) = z l := fun z => by
      induction z using DirectSum.induction_on with
      | zero => simp
      | of i u =>
        rw [← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
        by_cases h : i = l
        · subst h
          rw [hid, DirectSum.lof_eq_of, DirectSum.of_eq_same]
        · rw [hne i l (Ne.symm h), DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)]
      | add a b ha hb => rw [map_add, map_add, ha, hb, DirectSum.add_apply]
    rw [← hl x, ← hl y, hxy]
  · exact ⟨∑ i, DirectSum.lof R κ M i (p i w), by simp only [map_sum, DirectSum.toModule_lof, htot]⟩

variable [IsAlgClosed k] [IsMultifusion k A.carrier] [Fintype (TensorCat.SimpleClass A.carrier)]
  [DecidableEq (TensorCat.SimpleClass A.carrier)]

/-- The blocks over the simple objects. -/
abbrev simpleBlock {g : ℕ} (i : Fin g → TensorCat.SimpleClass A.carrier) :=
  rowBlock K θ adjm adje tA t₂ t₁ (fun p => p.out) i

/-- **The space of a surface is the sum of its blocks.** -/
theorem bijective_rowBlock (g : ℕ) :
    Function.Bijective (DirectSum.toModule k (Fin g → TensorCat.SimpleClass A.carrier)
      (surfaceSpace K θ adjm adje tA t₂ t₁ g) (simpleBlock K θ adjm adje tA t₂ t₁)) := by
  obtain ⟨π, hid, hne, htot⟩ := exists_towerProj K θ adjm adje tA t₂ t₁ g (base K)
  let W := fun i : Fin g → TensorCat.SimpleClass A.carrier =>
    tensorWord (pairWord (fun p => p.out) i)
  let sym : surfaceSpace K θ adjm adje tA t₂ t₁ g →ₗ[k]
      (base K ⟶ (row K θ adjm adje tA t₂ t₁ g).functor.obj (base K)) :=
    (Linear.rightComp k (base K) (adje.counit.app _)).comp (K.e.functor.mapLinearMap k)
  let F : ∀ i, (base K ⟶ (row K θ adjm adje tA t₂ t₁ g).functor.obj (base K)) →ₗ[k]
      (𝟙_ A.carrier ⟶ W i) := fun i =>
    (Linear.leftComp k (W i) K.ν.hom).comp
      (Linear.rightComp k (base K) (π i ≫ K.ν.inv ▷ W i ≫ (λ_ (W i)).hom))
  have hsym : ∀ w, sym w = (adje.homEquiv _ _).symm w := fun w =>
    (adje.homEquiv_counit _ _ _).symm
  have hsb : ∀ i u, sym (simpleBlock K θ adjm adje tA t₂ t₁ i u) =
      blockRaw K θ adjm adje tA t₂ t₁ (fun p => p.out) i u := fun i u =>
    (hsym _).trans (Equiv.symm_apply_apply _ _)
  refine bijective_toModule_of_proj _ (fun i => (F i).comp sym) (fun i u => ?_)
    (fun i l hl u => ?_) fun w => ?_
  · rw [LinearMap.comp_apply, hsb]
    simp only [F, LinearMap.comp_apply, Linear.leftComp_apply, Linear.rightComp_apply, blockRaw,
      Category.assoc]
    rw [reassoc_of% (hid i), hom_inv_whiskerRight_assoc]
    simp [W]
  · rw [LinearMap.comp_apply, hsb]
    simp only [F, LinearMap.comp_apply, Linear.leftComp_apply, Linear.rightComp_apply, blockRaw,
      Category.assoc]
    rw [reassoc_of% (hne l i (Ne.symm hl))]
    simp
  · refine (adje.homEquiv _ _).symm.injective ?_
    rw [← hsym, ← hsym, map_sum]
    simp only [LinearMap.comp_apply, hsb]
    refine Eq.trans ?_ (Category.comp_id (sym w))
    rw [← htot, Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [F, blockRaw, W]

omit [DecidableEq (TensorCat.SimpleClass A.carrier)] in
/-- The seam of the torus `n + 1`. -/
theorem isBlockOperator_rightTube (hθ : TensorCat.IsRibbon θ) {g : ℕ} (n : Fin g) :
    IsBlockOperator (simpleBlock K θ adjm adje tA t₂ t₁)
      (surfaceOp K θ adjm adje tA t₂ t₁ (surfaceHom (data K θ adjm adje tA t₂ t₁) g
        (torusAt (data K θ adjm adje tA t₂ t₁) g (n + 1)
          (rightTube (data K θ adjm adje tA t₂ t₁)))).hom)
      (seamMatrix (fun p : TensorCat.SimpleClass A.carrier => p.out) k θ n) := by
  refine ⟨1, one_ne_zero, fun i u => ?_⟩
  have hsc : ∀ r : TensorCat.SimpleClass A.carrier,
      θ.hom.app ((r.out)ᘁ : A.carrier) = twistScalar k θ r.out • 𝟙 _ := fun r =>
    twist_app_dual θ hθ r
  have hh : ∀ Y : A.carrier, handleIn K θ adjm Y (i n).out ≫
      handleApp K θ adjm adje tA t₂ t₁ (rightTube (data K θ adjm adje tA t₂ t₁)) Y =
        ∑ _q : Unit, twistScalar k θ (i n).out •
          (Y ◁ 𝟙 ((i n).out ⊗ (((i n).out)ᘁ : A.carrier)) ≫ handleIn K θ adjm Y (i n).out) := by
    intro Y
    let fl : 𝟙 (V.monoidal.tensorObj A A) ⟶ 𝟙 (V.monoidal.tensorObj A A) :=
      pairCell V (𝟙 (𝟙 A)) (twistCell θ).hom
    have happ : handleApp K θ adjm adje tA t₂ t₁ (rightTube (data K θ adjm adje tA t₂ t₁)) Y =
        K.m.functor.map (NatTrans.app fl (Δ.functor.obj Y)) := by
      let M : A.carrier := K.m.functor.obj (Δ.functor.obj Y)
      change 𝟙 M ≫ K.m.functor.map (NatTrans.app fl (Δ.functor.obj Y)) ≫ 𝟙 M = _
      exact (Category.id_comp _).trans (Category.comp_id _)
    have hn : comulIn K θ adjm Y (i n).out ≫ NatTrans.app fl (Δ.functor.obj Y) =
        twistScalar k θ (i n).out • comulIn K θ adjm Y (i n).out := by
      have h := NatTrans.naturality fl (comulIn K θ adjm Y (i n).out)
      refine h.trans ?_
      have hp : NatTrans.app fl (V.box.pure (Y ⊗ (i n).out) (((i n).out)ᘁ : A.carrier)) =
          twistScalar k θ (i n).out • 𝟙 _ := by
        refine (app_pairCell_pure _ _ _ _).trans ?_
        change V.box.pureHom (𝟙 _) (θ.hom.app _) = _
        rw [hsc, ← V.pureHom_smul_swap]
        obtain ⟨e, he⟩ := (V.box.isDeligneProduct A A).exists_homEquiv (Y ⊗ (i n).out)
          (Y ⊗ (i n).out) (((i n).out)ᘁ : A.carrier) (((i n).out)ᘁ : A.carrier)
        refine (he _ _).symm.trans ?_
        rw [← TensorProduct.smul_tmul', map_smul, he]
        exact congrArg _ (V.box.pureHom_id _ _)
      rw [hp]
      exact (Linear.smul_comp _ _ _ _ _ _).trans (congrArg (_ • ·) (Category.id_comp _))
    rw [happ]
    simp only [handleIn, Category.assoc]
    rw [← K.m.functor.map_comp, hn, Functor.map_smul]
    simp
  have h := towerIn_torusAt K θ adjm adje tA t₂ t₁ (fun p => p.out)
    (rightTube (data K θ adjm adje tA t₂ t₁)) i n (fun _ : Unit => i)
    (fun _ => twistScalar k θ (i n).out) (fun _ _ => 𝟙 _) (fun _ _ _ => ⟨rfl, rfl⟩) hh (base K)
  have h' := rowBlock_comp K θ adjm adje tA t₂ t₁ (fun p => p.out) i _ _ _ _ h u
  rw [Linear.rightComp_apply, surfaceApp_surfaceHom]
  refine h'.trans ?_
  rw [one_smul,
    Finset.sum_eq_single i (fun l _ hl => by simp [seamMatrix, Ne.symm hl]) (by simp)]
  simp [pairsMap_id, seamMatrix]

omit [RightRigidCategory A.carrier] [MonoidalPreadditive A.carrier]
  [MonoidalLinear k A.carrier] [IsAlgClosed k] [IsMultifusion k A.carrier]
  [Fintype (TensorCat.SimpleClass A.carrier)] [DecidableEq (TensorCat.SimpleClass A.carrier)] in
/-- The components of II in two tori. -/
theorem pairApp_joinTube (hR : (data K θ adjm adje tA t₂ t₁).IsRibbon) (Y : A.carrier) :
    pairApp K θ adjm adje tA t₂ t₁ (joinTube (data K θ adjm adje tA t₂ t₁) hR) Y =
      K.m.functor.map (middleApp K θ adjm adje tA t₂ t₁
        (data K θ adjm adje tA t₂ t₁).dehnTwistII (Δ.functor.obj Y)) := by
  let M : A.carrier := K.m.functor.obj (Δ.functor.obj (K.m.functor.obj (Δ.functor.obj Y)))
  change 𝟙 M ≫ (𝟙 M ≫ K.m.functor.map (middleApp K θ adjm adje tA t₂ t₁
    (data K θ adjm adje tA t₂ t₁).dehnTwistII (Δ.functor.obj Y)) ≫ 𝟙 M) ≫ 𝟙 M = _
  simp only [Category.id_comp]
  exact (Category.comp_id _).trans (Category.comp_id _)

omit [MonoidalPreadditive A.carrier] [MonoidalLinear k A.carrier] [IsAlgClosed k]
  [IsMultifusion k A.carrier] [DecidableEq (TensorCat.SimpleClass A.carrier)] in
/-- The curve joining the tori `n + 1` and `n + 2`. -/
theorem isBlockOperator_joinTube (hθ : TensorCat.IsRibbon θ)
    (hR : (data K θ adjm adje tA t₂ t₁).IsRibbon) {g : ℕ} (n : ℕ) (hn : n + 1 < g) :
    IsBlockOperator (simpleBlock K θ adjm adje tA t₂ t₁)
      (surfaceOp K θ adjm adje tA t₂ t₁ (surfaceHom (data K θ adjm adje tA t₂ t₁) g
        (joinAt (data K θ adjm adje tA t₂ t₁) g (n + 1)
          (joinTube (data K θ adjm adje tA t₂ t₁) hR))).hom)
      (joinMatrix (fun p : TensorCat.SimpleClass A.carrier => p.out) θ n hn) := by
  refine ⟨1, one_ne_zero, fun i u => ?_⟩
  have h := towerIn_joinAt K θ adjm adje tA t₂ t₁ (fun p => p.out) hθ.1
    (joinTube (data K θ adjm adje tA t₂ t₁) hR) (fun Y a b => by
      rw [pairApp_joinTube]
      exact handlePair_middle K θ adjm adje tA t₂ t₁ hR θ Y a.out b.out) i n hn (base K)
  have h' := rowBlock_comp K θ adjm adje tA t₂ t₁ (fun p => p.out) i
    (κ := Unit) _ (fun _ => i) (fun _ => (1 : k))
    (fun _ => joinMap (fun p : TensorCat.SimpleClass A.carrier => p.out) θ i n hn)
    (h.trans (by simp)) u
  rw [Linear.rightComp_apply, surfaceApp_surfaceHom]
  refine h'.trans ?_
  rw [one_smul,
    Finset.sum_eq_single i (fun l _ hl => by simp [joinMatrix, Ne.symm hl]) (by simp)]
  simp [joinMatrix]

variable [Simple (𝟙_ A.carrier)] {ρ : k}

omit [MonoidalPreadditive A.carrier] [MonoidalLinear k A.carrier] [IsAlgClosed k]
  [IsMultifusion k A.carrier] [Fintype (TensorCat.SimpleClass A.carrier)]
  [DecidableEq (TensorCat.SimpleClass A.carrier)] in
/-- The trace is the scalar of the ribbon trace, divided by `ρ`. -/
theorem tr_eq_endScalar (hρ : ρ ≠ 0)
    (htA : ∀ (x : A.carrier) (f : x ⟶ x), ribbonTrace θ f = (ρ * tA.tr x f) • 𝟙 (𝟙_ A.carrier))
    (x : A.carrier) (f : x ⟶ x) : tA.tr x f = ρ⁻¹ * endScalar k (ribbonTrace θ f) := by
  rw [htA, endScalar_smul_id k (id_nonzero _), inv_mul_cancel_left₀ hρ]

omit [MonoidalPreadditive A.carrier] [MonoidalLinear k A.carrier] [IsAlgClosed k]
  [IsMultifusion k A.carrier] [Fintype (TensorCat.SimpleClass A.carrier)]
  [DecidableEq (TensorCat.SimpleClass A.carrier)] in
/-- The trace of the identity of a dual is the dimension divided by `ρ`. -/
theorem tr_id_dual (hθ : TensorCat.IsRibbon θ) (hρ : ρ ≠ 0)
    (htA : ∀ (x : A.carrier) (f : x ⟶ x), ribbonTrace θ f = (ρ * tA.tr x f) • 𝟙 (𝟙_ A.carrier))
    (x : A.carrier) : tA.tr (xᘁ : A.carrier) (𝟙 _) = ρ⁻¹ * ribbonScalarDim k θ x := by
  rw [tr_eq_endScalar θ tA hρ htA]
  exact congrArg (fun t => ρ⁻¹ * endScalar k t) (ribbonDim_rightDual hθ x)

/-- The longitude of the torus `n + 1`. -/
theorem isBlockOperator_dehnTwistA (hθ : TensorCat.IsRibbon θ)
    (hR : (data K θ adjm adje tA t₂ t₁).IsRibbon)
    (ht₂ : ∀ {x y : A.carrier} (f : x ⟶ x) (g : y ⟶ y),
      t₂.tr (V.box.pure x y) (V.box.pureHom f g) = tA.tr x f * tA.tr y g)
    (hρ : ρ ≠ 0)
    (htA : ∀ (x : A.carrier) (f : x ⟶ x), ribbonTrace θ f = (ρ * tA.tr x f) • 𝟙 (𝟙_ A.carrier))
    {b : Aut (torus (data K θ adjm adje tA t₂ t₁))}
    (hb : b.hom = (data K θ adjm adje tA t₂ t₁).dehnTwistA) {g : ℕ} (n : Fin g) :
    IsBlockOperator (simpleBlock K θ adjm adje tA t₂ t₁)
      (surfaceOp K θ adjm adje tA t₂ t₁ (surfaceHom (data K θ adjm adje tA t₂ t₁) g
        (torusAt (data K θ adjm adje tA t₂ t₁) g (n + 1) b)).hom)
      (longitudeMatrix (fun p : TensorCat.SimpleClass A.carrier => p.out) k θ n) := by
  refine ⟨ρ⁻¹, inv_ne_zero hρ, fun i u => ?_⟩
  let o : TensorCat.SimpleClass A.carrier → A.carrier := fun p => p.out
  let j := fun q : TensorCat.SimpleClass A.carrier => Function.update i n q
  let f : ∀ q l, o (i l) ⊗ ((o (i l))ᘁ : A.carrier) ⟶ o (j q l) ⊗ ((o (j q l))ᘁ : A.carrier) :=
    fun q l => if hl : l = n then loopMap θ (o (i l)) (o (j q l))
      else eqToHom (congrArg (fun a => o a ⊗ ((o a)ᘁ : A.carrier))
        (Function.update_of_ne hl q i).symm)
  let c := fun q : TensorCat.SimpleClass A.carrier =>
    ρ⁻¹ * (ribbonScalarDim k θ q.out *
      (twistScalar k θ (i n).out * twistScalar k θ q.out)⁻¹)
  have hfn : ∀ q Y, Y ◁ loopMap θ (i n).out q.out ≫ handleIn K θ adjm Y q.out =
      Y ◁ f q n ≫ handleIn K θ adjm Y (o (j q n)) := fun q Y => by
    have hq : j q n = q := Function.update_self n q i
    simp only [f, dif_pos, o]
    rw [hq]
  have hh : ∀ Y : A.carrier,
      handleIn K θ adjm Y (o (i n)) ≫ handleApp K θ adjm adje tA t₂ t₁ b Y =
        ∑ q, c q • (Y ◁ f q n ≫ handleIn K θ adjm Y (o (j q n))) := fun Y => by
    have happ : handleApp K θ adjm adje tA t₂ t₁ b Y =
        NatTrans.app (show (Δ ≫ K.m : A ⟶ A) ⟶ Δ ≫ K.m from
          (data K θ adjm adje tA t₂ t₁).dehnTwistA) Y := by
      rw [← hb]
    rw [happ]
    refine (handleIn_dehnTwistA K θ adjm adje tA t₂ t₁ hR hθ ht₂
      (fun φ => ρ⁻¹ * endScalar k φ) (tr_eq_endScalar θ tA hρ htA) Y (i n)).trans
        (Finset.sum_congr rfl fun q _ => ?_)
    rw [tr_id_dual θ tA hθ hρ htA, hfn, mul_assoc]
  have h := towerIn_torusAt K θ adjm adje tA t₂ t₁ o b i n j c f
    (fun q l hl => ⟨(Function.update_of_ne hl q i).symm, by simp [f, hl]⟩) hh (base K)
  have h' := rowBlock_comp K θ adjm adje tA t₂ t₁ o i _ _ _ _ h u
  rw [Linear.rightComp_apply, surfaceApp_surfaceHom]
  refine h'.trans ?_
  rw [Finset.smul_sum]
  refine Finset.sum_of_injOn j (fun q _ q' _ hq => ?_) (fun _ _ => Finset.mem_univ _)
    (fun l _ hl => ?_) fun q _ => ?_
  · simpa [j] using congrFun hq n
  · have hne : ¬ ∀ m, m ≠ n → i m = l m := fun hm => hl ⟨l n, Finset.mem_univ _, by
      funext m
      by_cases hm' : m = n
      · subst hm'; simp [j]
      · simp [j, Function.update_of_ne hm', hm m hm']⟩
    simp [longitudeMatrix, dif_neg hne]
  · have hm : ∀ m, m ≠ n → i m = j q m := fun m hm => (Function.update_of_ne hm q i).symm
    rw [longitudeMatrix, dif_pos hm]
    simp only [Linear.comp_smul, map_smul, smul_smul, j, Function.update_self, c]
    rfl

omit [DecidableEq (TensorCat.SimpleClass A.carrier)] in
/-- **The vector of the handlebody.** -/
theorem isBlockVector_fillCell (hθ : TensorCat.IsRibbon θ)
    (ht₂ : ∀ {x y : A.carrier} (f : x ⟶ x) (g : y ⟶ y),
      t₂.tr (V.box.pure x y) (V.box.pureHom f g) = tA.tr x f * tA.tr y g)
    (hρ : ρ ≠ 0)
    (htA : ∀ (x : A.carrier) (f : x ⟶ x), ribbonTrace θ f = (ρ * tA.tr x f) • 𝟙 (𝟙_ A.carrier))
    (g : ℕ) :
    IsBlockVector (simpleBlock K θ adjm adje tA t₂ t₁) (fillVec K θ adjm adje tA t₂ t₁ g)
      (handleVec (fun p : TensorCat.SimpleClass A.carrier => p.out) k θ) := by
  refine ⟨ρ⁻¹ ^ g, pow_ne_zero _ (inv_ne_zero hρ), ?_⟩
  induction g with
  | zero =>
    rw [Fintype.sum_unique, pow_zero, one_smul]
    have h : fillVec K θ adjm adje tA t₂ t₁ 0 = adje.unit.app V.unitObj := by
      change adje.unit.app V.unitObj ≫ 𝟙 (cap.functor.obj (base K)) = _
      exact Category.comp_id _
    refine h.trans ?_
    rw [← adje.homEquiv_id]
    refine congrArg (adje.homEquiv _ _) (Eq.symm ?_)
    change K.ν.inv ≫ 𝟙 _ ≫ (λ_ _).inv ≫ K.ν.hom ▷ 𝟙_ A.carrier ≫ (ρ_ (base K)).hom = _
    rw [rightUnitor_naturality, ← unitors_equal]
    simp
  | succ g ih =>
    let o : TensorCat.SimpleClass A.carrier → A.carrier := fun p => p.out
    let ins := fun (q : TensorCat.SimpleClass A.carrier)
        (i : Fin g → TensorCat.SimpleClass A.carrier) =>
      ((λ_ (tensorWord (pairWord o i))).inv ≫ η_ (o q) ((o q)ᘁ : A.carrier) ▷ _ ≫ (α_ _ _ _).hom :
        tensorWord (pairWord o i) ⟶ tensorWord (pairWord o (Fin.cons q i)))
    let grow : (row K θ adjm adje tA t₂ t₁ g).functor.obj (base K) ⟶
        (row K θ adjm adje tA t₂ t₁ (g + 1)).functor.obj (base K) :=
      (row K θ adjm adje tA t₂ t₁ g).functor.map ((counitDagger t₂ tA adjm).app (base K))
    have hstep : ∀ i, towerIn K θ adjm adje tA t₂ t₁ o i (base K) ≫ grow =
        ∑ q, (ρ⁻¹ * ribbonScalarDim k θ q.out) • (base K ◁ ins q i ≫
          towerIn K θ adjm adje tA t₂ t₁ o (Fin.cons q i) (base K)) := fun i => by
      show towerIn K θ adjm adje tA t₂ t₁ o i (base K) ≫
        (row K θ adjm adje tA t₂ t₁ g).functor.map ((counitDagger t₂ tA adjm).app (base K)) = _
      rw [counitDagger_eq K θ adjm tA t₂ hθ.1 ht₂ (fun φ => ρ⁻¹ * endScalar k φ)
        (tr_eq_endScalar θ tA hρ htA)]
      simp only [Functor.map_sum, Functor.map_smul, Preadditive.comp_sum, Linear.comp_smul,
        tr_id_dual θ tA hθ hρ htA]
      refine Finset.sum_congr rfl fun q _ => congrArg (_ • ·) ?_
      have hgen : ∀ {E D : Type u} [Category.{v} E] [Category.{v} D] (R : E ⥤ D) {P Q : D}
          {U U' Z : E} {t : P ⟶ R.obj U} {f₁ : U ⟶ U'} {h₁ : U' ⟶ Z} {a : P ⟶ Q}
          {t' : Q ⟶ R.obj U'}, a ≫ t' = t ≫ R.map f₁ →
          t ≫ R.map (f₁ ≫ h₁) = a ≫ t' ≫ R.map h₁ := by
        intro E D _ _ R P Q U U' Z t f₁ h₁ a t' e
        rw [R.map_comp, reassoc_of% e]
      refine ((congrArg (fun t => _ ≫ (row K θ adjm adje tA t₂ t₁ g).functor.map t)
        (Category.assoc _ _ _).symm).trans (hgen _ (towerIn_natural K θ adjm adje tA t₂ t₁ o i
          ((ρ_ (base K)).inv ≫ base K ◁ η_ (o q) ((o q)ᘁ : A.carrier))))).trans ?_
      have hins : ∀ {a b R : A.carrier} (e : 𝟙_ A.carrier ⟶ a ⊗ b),
          base K ◁ ((λ_ R).inv ≫ e ▷ R ≫ (α_ a b R).hom) ≫
              base K ◁ (α_ a b R).inv ≫ (α_ (base K) (a ⊗ b) R).inv =
            ((ρ_ (base K)).inv ≫ base K ◁ e) ▷ R := fun e => by monoidal
      refine (congrArg (· ≫ _) (hins _).symm).trans ?_
      have hcons : towerIn K θ adjm adje tA t₂ t₁ o (Fin.cons q i) (base K) =
          (base K ◁ (α_ (o q) ((o q)ᘁ : A.carrier) (tensorWord (pairWord o i))).inv ≫
            (α_ (base K) (o q ⊗ ((o q)ᘁ : A.carrier)) (tensorWord (pairWord o i))).inv) ≫
          towerIn K θ adjm adje tA t₂ t₁ o i (base K ⊗ (o q ⊗ ((o q)ᘁ : A.carrier))) ≫
            (row K θ adjm adje tA t₂ t₁ g).functor.map (handleIn K θ adjm (base K) (o q)) := rfl
      have hassoc : ∀ {W₀ W₁ W₂ W₃ W₄ W₅ : A.carrier} (a : W₀ ⟶ W₁) (b : W₁ ⟶ W₂) (c : W₂ ⟶ W₃)
          (d : W₃ ⟶ W₄) (e : W₄ ⟶ W₅), (a ≫ b ≫ c) ≫ d ≫ e = a ≫ (b ≫ c) ≫ d ≫ e :=
        fun _ _ _ _ _ => by simp
      exact (hassoc _ _ _ _ _).trans (congrArg (base K ◁ ins q i ≫ ·) hcons.symm)
    have hfill₀ : fillVec K θ adjm adje tA t₂ t₁ (g + 1) = fillVec K θ adjm adje tA t₂ t₁ g ≫
        surfaceApp K θ adjm adje tA t₂ t₁
          (StandardHandle.genus (data K θ adjm adje tA t₂ t₁) g) := rfl
    have hfill : fillVec K θ adjm adje tA t₂ t₁ (g + 1) =
        fillVec K θ adjm adje tA t₂ t₁ g ≫ cap.functor.map grow :=
      hfill₀.trans (by rw [surfaceApp_genus]; rfl)
    have hb : ∀ i (u : 𝟙_ A.carrier ⟶ tensorWord (pairWord o i)),
        simpleBlock K θ adjm adje tA t₂ t₁ i u ≫ cap.functor.map grow =
          ∑ q, (ρ⁻¹ * ribbonScalarDim k θ q.out) •
            simpleBlock K θ adjm adje tA t₂ t₁ (Fin.cons q i) (u ≫ ins q i) := fun i u =>
      rowBlock_comp K θ adjm adje tA t₂ t₁ o i grow _ _ _ (hstep i) u
    have hins : ∀ q i, handleVec o k θ i ≫ ins q i =
        (λ_ (𝟙_ A.carrier)).inv ≫ (η_ (o q) ((o q)ᘁ : A.carrier) ⊗ₘ handleVec o k θ i) ≫
          (α_ _ _ _).hom := fun q i => by
      have hgen : ∀ {a b R : A.carrier} (e : 𝟙_ A.carrier ⟶ a ⊗ b) (v : 𝟙_ A.carrier ⟶ R),
          v ≫ (λ_ R).inv ≫ e ▷ R ≫ (α_ a b R).hom =
            (λ_ (𝟙_ A.carrier)).inv ≫ (e ⊗ₘ v) ≫ (α_ a b R).hom := fun e v => by
        rw [MonoidalCategory.tensorHom_def', Category.assoc, ← leftUnitor_inv_naturality_assoc]
      exact hgen _ _
    rw [hfill, ih, Linear.smul_comp, Preadditive.sum_comp]
    conv_rhs => rw [← (Fin.consEquiv fun _ => TensorCat.SimpleClass A.carrier).sum_comp,
      Fintype.sum_prod_type, Finset.sum_comm, Finset.smul_sum]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hb, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hcons : handleVec o k θ (Fin.cons q i) =
        ribbonScalarDim k θ q.out • (handleVec o k θ i ≫ ins q i) :=
      congrArg (ribbonScalarDim k θ q.out • ·) (hins q i).symm
    show _ = ρ⁻¹ ^ (g + 1) • simpleBlock K θ adjm adje tA t₂ t₁ (Fin.cons q i)
      (handleVec o k θ (Fin.cons q i))
    rw [hcons, map_smul, smul_smul, smul_smul, pow_succ]
    exact congrArg (· • _) (mul_assoc _ _ _).symm

omit [MonoidalPreadditive A.carrier] [MonoidalLinear k A.carrier]
  [Fintype (TensorCat.SimpleClass A.carrier)] [DecidableEq (TensorCat.SimpleClass A.carrier)] in
/-- **The form of the handlebody.** -/
theorem isBlockForm_drainCell
    (hρ : ρ ≠ 0)
    (htA : ∀ (x : A.carrier) (f : x ⟶ x), ribbonTrace θ f = (ρ * tA.tr x f) • 𝟙 (𝟙_ A.carrier))
    (hθ : TensorCat.IsRibbon θ)
    (ht₁ : ∀ a : k, t₁.tr V.unitObj (a • 𝟙 V.unitObj) = a) (g : ℕ)
    (form : surfaceSpace K θ adjm adje tA t₂ t₁ g →ₗ[k] k)
    (hform : ∀ w, w ≫ drainApp K θ adjm adje tA t₂ t₁ g = form w • 𝟙 V.unitObj) :
    IsBlockForm (simpleBlock K θ adjm adje tA t₂ t₁) form
      (handleForm (fun p : TensorCat.SimpleClass A.carrier => p.out) θ) := by
  refine ⟨ρ⁻¹, inv_ne_zero hρ, fun i u => ?_⟩
  have key : ∀ (g : ℕ) (i : Fin g → TensorCat.SimpleClass A.carrier) u,
      simpleBlock K θ adjm adje tA t₂ t₁ i u ≫ drainApp K θ adjm adje tA t₂ t₁ g =
        (ρ⁻¹ * endScalar k (u ≫ handleForm
          (fun p : TensorCat.SimpleClass A.carrier => p.out) θ i)) • 𝟙 V.unitObj := by
    intro g
    induction g with
    | zero =>
      intro i u
      obtain ⟨a, ha⟩ := V.exists_eq_smul (simpleBlock K θ adjm adje tA t₂ t₁ i u ≫
        drainApp K θ adjm adje tA t₂ t₁ 0)
      rw [ha]
      refine congrArg (· • _) ?_
      rw [← ht₁ a, ← ha]
      let u' : 𝟙_ A.carrier ⟶ 𝟙_ A.carrier := u
      let raw : base K ⟶ base K := blockRaw K θ adjm adje tA t₂ t₁ (fun p => p.out) i u
      let w : V.unitObj ⟶ cap.functor.obj (base K) := simpleBlock K θ adjm adje tA t₂ t₁ i u
      have hw : (adje.homEquiv _ _).symm w = raw := Equiv.symm_apply_apply _ _
      have hd : t₁.tr V.unitObj (w ≫ 𝟙 _ ≫ unitDaggerApp t₁ tA adje V.unitObj) =
          tA.tr (base K) raw := by
        rw [Category.id_comp, tr_comp_unitDaggerApp, ← adje.homEquiv_counit, hw]
      refine hd.trans ?_
      have hraw : raw = K.ν.inv ≫ u' ≫ K.ν.hom := by
        have h1 : (λ_ (𝟙_ A.carrier)).inv ≫ K.ν.hom ▷ 𝟙_ A.carrier ≫ (ρ_ (base K)).hom =
            K.ν.hom := by
          rw [rightUnitor_naturality, ← unitors_equal, Iso.inv_hom_id_assoc]
        exact congrArg (fun t => K.ν.inv ≫ u' ≫ t) h1
      rw [hraw, tA.comm, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      show tA.tr _ u' = ρ⁻¹ * endScalar k (u' ≫ 𝟙 (𝟙_ A.carrier))
      rw [Category.comp_id]
      obtain ⟨c, hc⟩ :=
        IsLocallyFinite.exists_eq_smul_id_of_simple k (𝟙_ A.carrier) inferInstance u'
      have h1 : ribbonTrace θ (𝟙 (𝟙_ A.carrier)) = 𝟙 (𝟙_ A.carrier) :=
        ribbonDim_unit θ hθ.1.app_unit
      have h2 : tA.tr _ (𝟙 (𝟙_ A.carrier)) = ρ⁻¹ := by
        rw [tr_eq_endScalar θ tA hρ htA, h1, ← one_smul k (𝟙 (𝟙_ A.carrier)),
          endScalar_smul_id k (id_nonzero _), mul_one]
      show tA.tr _ u' = ρ⁻¹ * endScalar k u'
      rw [hc, map_smul, h2, endScalar_smul_id k (id_nonzero _), smul_eq_mul, mul_comm]
    | succ g ih =>
      intro i u
      let o : TensorCat.SimpleClass A.carrier → A.carrier := fun p => p.out
      let i' : Fin g → TensorCat.SimpleClass A.carrier := fun l => i l.succ
      let close : tensorWord (pairWord o i) ⟶ tensorWord (pairWord o i') :=
        (α_ (o (i 0)) ((o (i 0))ᘁ : A.carrier) (tensorWord (pairWord o i'))).inv ≫
          rightEval θ (o (i 0)) ▷ _ ≫ (λ_ _).hom
      let shrink : (row K θ adjm adje tA t₂ t₁ (g + 1)).functor.obj (base K) ⟶
          (row K θ adjm adje tA t₂ t₁ g).functor.obj (base K) :=
        (row K θ adjm adje tA t₂ t₁ g).functor.map (adjm.counit.app (base K))
      have hstep : towerIn K θ adjm adje tA t₂ t₁ o i (base K) ≫ shrink =
          ∑ _q : Unit, (1 : k) • (base K ◁ close ≫
            towerIn K θ adjm adje tA t₂ t₁ o i' (base K)) := by
        rw [Fintype.sum_unique, one_smul]
        have hgen : ∀ {E D : Type u} [Category.{v} E] [Category.{v} D] (R : E ⥤ D) {P Q Q' : D}
            {U U' Z : E} {a : P ⟶ Q} {t : Q ⟶ R.obj U} {h₁ : U ⟶ U'} {h₂ : U' ⟶ Z} {f : U ⟶ Z}
            {a' : Q ⟶ Q'} {t' : Q' ⟶ R.obj Z}, h₁ ≫ h₂ = f → a' ≫ t' = t ≫ R.map f →
            (a ≫ t ≫ R.map h₁) ≫ R.map h₂ = (a ≫ a') ≫ t' := by
          intro E D _ _ R P Q Q' U U' Z a t h₁ h₂ f a' t' e₁ e₂
          simp only [Category.assoc, ← R.map_comp, e₁, e₂]
        refine (hgen _ (handleIn_counit K θ adjm (base K) (o (i 0)))
          (towerIn_natural K θ adjm adje tA t₂ t₁ o i' _)).trans ?_
        refine congrArg (fun t => t ≫ _) ?_
        have hclose : ∀ {a b R : A.carrier} (e : a ⊗ b ⟶ 𝟙_ A.carrier),
            (base K ◁ (α_ a b R).inv ≫ (α_ (base K) (a ⊗ b) R).inv) ≫
                (base K ◁ e ≫ (ρ_ (base K)).hom) ▷ R =
              base K ◁ ((α_ a b R).inv ≫ e ▷ R ≫ (λ_ R).hom) := fun e => by monoidal
        exact hclose _
      have hb : simpleBlock K θ adjm adje tA t₂ t₁ i u ≫ cap.functor.map shrink =
          simpleBlock K θ adjm adje tA t₂ t₁ i' (u ≫ close) :=
        (rowBlock_comp K θ adjm adje tA t₂ t₁ o i shrink _ _ _ hstep u).trans (by simp; rfl)
      have hdr : drainApp K θ adjm adje tA t₂ t₁ (g + 1) =
          cap.functor.map shrink ≫ drainApp K θ adjm adje tA t₂ t₁ g := by
        have h0 : drainApp K θ adjm adje tA t₂ t₁ (g + 1) =
            surfaceApp K θ adjm adje tA t₂ t₁
              (StandardHandle.lower (data K θ adjm adje tA t₂ t₁) g) ≫
              drainApp K θ adjm adje tA t₂ t₁ g := rfl
        exact h0.trans (congrArg (· ≫ _) (surfaceApp_lower K θ adjm adje tA t₂ t₁ g))
      have hform' : ∀ {a b R : A.carrier} (e : a ⊗ b ⟶ 𝟙_ A.carrier) (F : R ⟶ 𝟙_ A.carrier),
          ((α_ a b R).inv ≫ e ▷ R ≫ (λ_ R).hom) ≫ F =
            (α_ a b R).inv ≫ (e ⊗ₘ F) ≫ (λ_ (𝟙_ A.carrier)).hom := fun e F => by
        rw [MonoidalCategory.tensorHom_def]
        simp
      have hf : close ≫ handleForm o θ i' = handleForm o θ i := hform' _ _
      rw [hdr, reassoc_of% hb, ih i' (u ≫ close)]
      refine congrArg (fun t => (ρ⁻¹ * endScalar k t) • 𝟙 V.unitObj) ?_
      exact (Category.assoc _ _ _).trans (congrArg (u ≫ ·) hf)
  have h := (hform _).symm.trans (key g i u)
  have := congrArg (t₁.tr V.unitObj) h
  rwa [ht₁, ht₁] at this

end BordismPresentation.SignatureTheory
