import Canon.AlgebraicTopology.OrthogonalSpace.BoxProduct

universe u

open CategoryTheory Limits Matrix CoordLinearIsometryCat

namespace OrthogonalSpace.BoxProductSanity

/-- The unique embedding `ℝ⁰ → ℝⁿ`. -/
def zeroEmb (n : CoordLinearIsometryCat) : (⟨0⟩ : CoordLinearIsometryCat) ⟶ n :=
  ⟨0, Matrix.ext fun i => i.elim0⟩

/-- The trivial representation of the trivial group on `ℂ¹`. -/
def trivRep : Unit →* unitaryGroup (Fin 1) ℂ := 1

/-- The trivial representation of the trivial group on `ℂ⁰`. -/
def zeroRep : Unit →* unitaryGroup (Fin 0) ℂ := 1

/-- The constant orthogonal space at a space `T`. -/
def constOS (T : TopCat.{u}) : OrthogonalSpace.{u} :=
  ⟨(Functor.const _).obj T, fun _ _ => continuous_snd⟩

/-- The constant morphism `X → T` at a point `t`. -/
def constHom (X : OrthogonalSpace.{u}) {T : TopCat.{u}} (t : T) : X ⟶ constOS T :=
  ⟨{ app _ := TopCat.ofHom (ContinuousMap.const _ t), naturality _ _ _ := rfl }⟩

/-- `spc(X, Y)` carries the Kelleyfication of the topology induced from `∏ₙ map(X(ℝⁿ), Y(ℝⁿ))`. -/
theorem mappingSpace_eq (X Y : OrthogonalSpace.{u}) : mappingSpace X Y =
    @TopCat.of (X ⟶ Y) (@TopologicalSpace.compactlyGenerated.{u} (X ⟶ Y)
      (TopologicalSpace.induced (fun (f : X ⟶ Y) (n : ℕ) => (f.hom.app ⟨n⟩).hom) inferInstance)) :=
  rfl

/-- Evaluation `spc(X, Y) → map(X(ℝⁿ), Y(ℝⁿ))`, `f ↦ f(ℝⁿ)`, is continuous. -/
theorem mappingSpace_continuous_eval (X Y : OrthogonalSpace.{u}) (n : ℕ) :
    Continuous fun f : mappingSpace X Y => (((f : X ⟶ Y)).hom.app ⟨n⟩).hom := by
  let _ : TopologicalSpace (X ⟶ Y) :=
    TopologicalSpace.induced (fun (f : X ⟶ Y) (n : ℕ) => (f.hom.app ⟨n⟩).hom) inferInstance
  exact continuous_from_compactlyGenerated (fun f : X ⟶ Y => (f.hom.app ⟨n⟩).hom) fun _ g =>
    (continuous_apply n).comp (continuous_induced_dom.comp g.continuous)

/-- A bimorphism `(1, 1) → Z` is determined by its value at `(ℝ⁰, ℝ⁰)`: naturality along the
embeddings `ℝ⁰ → ℝⁿ`, `ℝ⁰ → ℝᵐ` fixes every other component. -/
theorem bimorphism_point_ext (Z : OrthogonalSpace.{u}) (b b' : Bimorphism point point Z)
    (h : b.app ⟨0⟩ ⟨0⟩ (PUnit.unit, PUnit.unit) = b'.app ⟨0⟩ ⟨0⟩ (PUnit.unit, PUnit.unit)) :
    b = b' := by
  ext n m ⟨⟨⟩, ⟨⟩⟩
  exact (b.naturality (zeroEmb n) (zeroEmb m) PUnit.unit PUnit.unit).trans
    ((congrArg (fun z => (Z.obj.map (sumMap (zeroEmb n) (zeroEmb m))).hom z) h).trans
      (b'.naturality (zeroEmb n) (zeroEmb m) PUnit.unit PUnit.unit).symm)

/-- Morphisms out of a box product agreeing on the universal bimorphism are equal. -/
theorem boxProduct_hom_ext {X Y Z : OrthogonalSpace.{u}} (P : BoxProduct X Y) (f f' : P.obj ⟶ Z)
    (h : P.bimorphism.postcomp f = P.bimorphism.postcomp f') : f = f' :=
  (P.isUniversal Z).1 h

/-- `f ⊠ g` exists and is unique: the choice in `BoxProduct.map` is determined. -/
theorem boxProduct_map_existsUnique {X X' Y Y' : OrthogonalSpace.{u}} (P : BoxProduct X Y)
    (P' : BoxProduct X' Y') (f : X ⟶ X') (g : Y ⟶ Y') :
    ∃! h : P.obj ⟶ P'.obj, P.bimorphism.postcomp h = P'.bimorphism.precomp f g :=
  (P.isUniversal P'.obj).existsUnique _

/-- `(f ⊠ g)(i(x, y)) = i'(f x, g y)`. -/
theorem boxProduct_map_apply {X X' Y Y' : OrthogonalSpace.{u}} (P : BoxProduct X Y)
    (P' : BoxProduct X' Y') (f : X ⟶ X') (g : Y ⟶ Y') (n m : CoordLinearIsometryCat)
    (x : X.obj.obj n) (y : Y.obj.obj m) :
    ((P.map P' f g).hom.app _).hom (P.bimorphism.app n m (x, y)) =
      P'.bimorphism.app n m ((f.hom.app n).hom x, (g.hom.app m).hom y) :=
  congrArg (fun b : Bimorphism _ _ _ => b.app n m (x, y))
    ((P.isUniversal P'.obj).2 (P'.bimorphism.precomp f g)).choose_spec

/-- The unit `1` is a point at every level (nonempty). -/
theorem point_obj_nonempty (n : CoordLinearIsometryCat) : Nonempty (point.{u}.obj.obj n) :=
  ⟨PUnit.unit⟩

/-- `ρ_{X,Y}` exists and is unique: the choice in `BoxProduct.toProd` is determined. -/
theorem toProd_existsUnique {X Y : OrthogonalSpace.{u}} (P : BoxProduct X Y) :
    ∃! h : P.obj ⟶ prod X Y, P.bimorphism.postcomp h = prodBimorphism X Y :=
  (P.isUniversal _).existsUnique _

/-- `ρ(i(x, y)) = (X(i₁) x, Y(i₂) y)`. -/
theorem toProd_apply {X Y : OrthogonalSpace.{u}} (P : BoxProduct X Y) (n m : CoordLinearIsometryCat)
    (x : X.obj.obj n) (y : Y.obj.obj m) :
    ((P.toProd.hom.app _).hom (P.bimorphism.app n m (x, y))) =
      ((X.obj.map (inl n m)).hom x, (Y.obj.map (inr n m)).hom y) :=
  congrArg (fun b : Bimorphism _ _ _ => b.app n m (x, y))
    ((P.isUniversal (prod X Y)).2 (prodBimorphism X Y)).choose_spec

/-- On `B ⊠ X` the pushout product restricts to `B ⊠ g`. -/
theorem pushoutProduct_inl [HasPushouts OrthogonalSpace.{u}]
    (P : ∀ X Y : OrthogonalSpace.{u}, BoxProduct X Y) {A B X Y : OrthogonalSpace.{u}} (f : A ⟶ B)
    (g : X ⟶ Y) : pushout.inl _ _ ≫ pushoutProduct P f g = (P B X).map (P B Y) (𝟙 B) g :=
  pushout.inl_desc _ _ _

/-- `(sh Z)(ℝ³) = Z(ℝ⁶)`. -/
theorem doubleShift_obj_three (Z : OrthogonalSpace.{u}) :
    (doubleShift.obj Z).obj.obj ⟨3⟩ = Z.obj.obj ⟨6⟩ :=
  rfl

/-- `(sh Z)(φ) = Z(φ ⊕ φ)`. -/
theorem doubleShift_map {n k : CoordLinearIsometryCat} (Z : OrthogonalSpace.{u}) (A : n ⟶ k) :
    (doubleShift.obj Z).obj.map A = Z.obj.map (sumMap A A) :=
  rfl

/-- There is no `ℂ`-linear isometric embedding `ℂ¹ → ℂ⁰`. -/
theorem complexLinearIsometries_one_zero_isEmpty : IsEmpty (ComplexLinearIsometries 1 0) :=
  ⟨fun A => by simpa [Matrix.mul_apply] using congrFun (congrFun A.2 0) 0⟩

/-- The complexification of the identity of `ℝⁿ` is the identity of `ℂⁿ`. -/
theorem complexify_id (n : CoordLinearIsometryCat) : (complexify (𝟙 n)).1 = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

/-- `L^{1,0}_C` is a point at every level: `L_C(0, V_C)/1` is a single point. -/
theorem complexSemifree_zero_subsingleton (n : CoordLinearIsometryCat) :
    Subsingleton ((complexSemifree zeroRep).obj.obj n) :=
  ⟨fun p q => _root_.Quotient.inductionOn₂ p q fun _ _ =>
    congrArg (_root_.Quotient.mk _) (Subtype.ext (Matrix.ext fun _ j => j.elim0))⟩

/-- `L^{1,ℂ}_C(ℝ⁰)` is empty: no isometric embedding `ℂ¹ → ℂ⁰`. -/
theorem complexSemifree_triv_zero_isEmpty :
    IsEmpty ((complexSemifree trivRep).obj.obj ⟨0⟩) :=
  ⟨fun p => _root_.Quotient.inductionOn p fun A => complexLinearIsometries_one_zero_isEmpty.false A⟩

/-- `ζ` exists and is unique: the choice in `zeta` is determined. -/
theorem zeta_existsUnique (P : BoxProduct (complexSemifree trivRep) (complexSemifree trivRep)) :
    ∃! h : P.obj ⟶ complexSemifree (blockRep trivRep trivRep),
      P.bimorphism.postcomp h = zetaBimorphism trivRep trivRep :=
  (P.isUniversal _).existsUnique _

/-- A bimorphism out of a pair of complex semifree orthogonal spaces: `ζ`'s bimorphism. -/
theorem bimorphism_nonempty :
    Nonempty (Bimorphism (complexSemifree trivRep) (complexSemifree trivRep)
      (complexSemifree (blockRep trivRep trivRep))) :=
  ⟨zetaBimorphism trivRep trivRep⟩

section UnitsAndSymmetry

open Matrix

theorem one_submatrix_mul {k n j : ℕ} (e : Fin k → Fin n) (M : Matrix (Fin n) (Fin j) ℝ) :
    (1 : Matrix (Fin n) (Fin n) ℝ).submatrix e id * M = M.submatrix e id := by
  ext i l; simp [Matrix.mul_apply, Matrix.one_apply]

theorem mul_one_submatrix {k n j : ℕ} (e : Fin k ≃ Fin n) (M : Matrix (Fin j) (Fin k) ℝ) :
    M * (1 : Matrix (Fin n) (Fin n) ℝ).submatrix e id = M.submatrix id e.symm := by
  ext i l
  simp only [Matrix.mul_apply, submatrix_apply, id_eq, Matrix.one_apply]
  rw [← e.symm.sum_comp]
  simp

theorem ofEquiv_comp {n k j : ℕ} (e : Fin k ≃ Fin n) (e' : Fin j ≃ Fin k) :
    ofEquiv e ≫ ofEquiv e' = ofEquiv (e'.trans e) :=
  Subtype.ext (one_submatrix_mul _ _)

theorem ofEquiv_refl (n : ℕ) : ofEquiv (Equiv.refl (Fin n)) = 𝟙 _ :=
  Subtype.ext (by ext i j; simp [ofEquiv]; rfl)

theorem finAddFlip_trans (n m : ℕ) :
    (finAddFlip : Fin (n + m) ≃ Fin (m + n)).trans finAddFlip = Equiv.refl _ := by
  ext i; refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;> simp

@[simp] theorem finAddFlip_symm_castAdd {n m : ℕ} (c : Fin m) :
    (finAddFlip : Fin (n + m) ≃ Fin (m + n)).symm (Fin.castAdd n c) = Fin.natAdd n c := by
  rw [Equiv.symm_apply_eq]; simp

@[simp] theorem finAddFlip_symm_natAdd {n m : ℕ} (c : Fin n) :
    (finAddFlip : Fin (n + m) ≃ Fin (m + n)).symm (Fin.natAdd m c) = Fin.castAdd m c := by
  rw [Equiv.symm_apply_eq]; simp

theorem sumMap_flip {n n' m m' : CoordLinearIsometryCat} (A : n ⟶ n') (B : m ⟶ m') :
    sumMap B A ≫ ofEquiv finAddFlip = ofEquiv finAddFlip ≫ sumMap A B := by
  apply Subtype.ext
  show (1 : Matrix _ _ ℝ).submatrix _ id * _ = _ * (1 : Matrix _ _ ℝ).submatrix _ id
  rw [one_submatrix_mul, mul_one_submatrix]
  ext i j
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;>
    refine Fin.addCases (fun c => ?_) (fun d => ?_) j <;> simp [sumMap]

theorem map_map (Z : _root_.OrthogonalSpace.{u}) {a b c : CoordLinearIsometryCat} (f : a ⟶ b)
    (g : b ⟶ c) (z : Z.obj.obj a) :
    (Z.obj.map g).hom ((Z.obj.map f).hom z) = (Z.obj.map (f ≫ g)).hom z := by
  rw [Z.obj.map_comp]; rfl

theorem map_app {Z Z' : _root_.OrthogonalSpace.{u}} (h : Z ⟶ Z') {a b : CoordLinearIsometryCat}
    (f : a ⟶ b) (z : Z.obj.obj a) :
    (h.hom.app b).hom ((Z.obj.map f).hom z) = (Z'.obj.map f).hom ((h.hom.app a).hom z) :=
  congrArg (fun g => TopCat.Hom.hom g z) (h.hom.naturality f)

/-- The swapped bimorphism `(x, y) ↦ Z(τ) b(y, x)` of `b : (Y, X) → Z`. -/
def swapBimorphism {X Y Z : _root_.OrthogonalSpace.{u}}
    (b : _root_.OrthogonalSpace.Bimorphism Y X Z) : _root_.OrthogonalSpace.Bimorphism X Y Z where
  app n m := (Z.obj.map (ofEquiv finAddFlip)).hom.comp ((b.app m n).comp
    ⟨Prod.swap, continuous_swap⟩)
  naturality {n n' m m'} A B x y := by
    change (Z.obj.map (ofEquiv finAddFlip)).hom (b.app m' n' ((Y.obj.map B).hom y,
      (X.obj.map A).hom x)) = (Z.obj.map (sumMap A B)).hom ((Z.obj.map (ofEquiv finAddFlip)).hom
        (b.app m n (y, x)))
    rw [b.naturality, map_map, map_map, sumMap_flip]

theorem swapBimorphism_postcomp {X Y Z Z' : _root_.OrthogonalSpace.{u}}
    (b : _root_.OrthogonalSpace.Bimorphism Y X Z) (f : Z ⟶ Z') :
    (swapBimorphism b).postcomp f = swapBimorphism (b.postcomp f) := by
  ext n m ⟨x, y⟩
  exact map_app f _ _

theorem swapBimorphism_swapBimorphism {X Y Z : _root_.OrthogonalSpace.{u}}
    (b : _root_.OrthogonalSpace.Bimorphism X Y Z) : swapBimorphism (swapBimorphism b) = b := by
  ext n m ⟨x, y⟩
  change (Z.obj.map _).hom ((Z.obj.map _).hom _) = _
  rw [map_map, ofEquiv_comp, finAddFlip_trans, ofEquiv_refl, Z.obj.map_id]
  rfl

theorem postcomp_id {X Y Z : _root_.OrthogonalSpace.{u}}
    (b : _root_.OrthogonalSpace.Bimorphism X Y Z) : b.postcomp (𝟙 Z) = b := rfl

theorem postcomp_comp {X Y Z Z' Z'' : _root_.OrthogonalSpace.{u}}
    (b : _root_.OrthogonalSpace.Bimorphism X Y Z) (f : Z ⟶ Z') (g : Z' ⟶ Z'') :
    b.postcomp (f ≫ g) = (b.postcomp f).postcomp g := rfl

/-- The morphism out of a box product representing a bimorphism. -/
noncomputable def desc {X Y Z : _root_.OrthogonalSpace.{u}}
    (P : _root_.OrthogonalSpace.BoxProduct X Y)
    (b : _root_.OrthogonalSpace.Bimorphism X Y Z) : P.obj ⟶ Z :=
  ((P.isUniversal Z).2 b).choose

theorem desc_spec {X Y Z : _root_.OrthogonalSpace.{u}} (P : _root_.OrthogonalSpace.BoxProduct X Y)
    (b : _root_.OrthogonalSpace.Bimorphism X Y Z) : P.bimorphism.postcomp (desc P b) = b :=
  ((P.isUniversal Z).2 b).choose_spec

/-- The symmetry isomorphism `X ⊠ Y ≅ Y ⊠ X` of any two chosen box products. -/
noncomputable def braidingIso {X Y : _root_.OrthogonalSpace.{u}}
    (P : _root_.OrthogonalSpace.BoxProduct X Y)
    (Q : _root_.OrthogonalSpace.BoxProduct Y X) : P.obj ≅ Q.obj where
  hom := desc P (swapBimorphism Q.bimorphism)
  inv := desc Q (swapBimorphism P.bimorphism)
  hom_inv_id := (P.isUniversal _).1 <| by
    dsimp only
    rw [postcomp_comp, desc_spec, swapBimorphism_postcomp, desc_spec, swapBimorphism_swapBimorphism,
      postcomp_id]
  inv_hom_id := (Q.isUniversal _).1 <| by
    dsimp only
    rw [postcomp_comp, desc_spec, swapBimorphism_postcomp, desc_spec, swapBimorphism_swapBimorphism,
      postcomp_id]

theorem comp_val {a b c : CoordLinearIsometryCat} (f : a ⟶ b) (g : b ⟶ c) :
    (f ≫ g).1 = g.1 * f.1 := rfl

theorem id_val (a : CoordLinearIsometryCat) : (𝟙 a : a ⟶ a).1 = 1 := rfl

/-- `ℝ⁰ ⊕ ℝᵐ = ℝᵐ`, the coordinate identification `ℝ^{0+m} → ℝᵐ`. -/
def zeroAdd (m : CoordLinearIsometryCat) : (⟨0 + m.dim⟩ : CoordLinearIsometryCat) ⟶ m :=
  ofEquiv (finCongr (Nat.zero_add m.dim).symm)

/-- `ℝⁿ ⊕ ℝ⁰ = ℝⁿ`, the coordinate identification `ℝ^{n+0} → ℝⁿ`. -/
def addZero (n : CoordLinearIsometryCat) : (⟨n.dim + 0⟩ : CoordLinearIsometryCat) ⟶ n :=
  ofEquiv (finCongr (Nat.add_zero n.dim).symm)

theorem finSumFinEquiv_symm_cast_zero_add {m : ℕ} (h : m = 0 + m) (d : Fin m) :
    finSumFinEquiv.symm (Fin.cast h d) = Sum.inr d := by
  rw [show Fin.cast h d = Fin.natAdd 0 d from Fin.ext (Nat.zero_add _).symm]
  exact finSumFinEquiv_symm_apply_natAdd d

theorem finSumFinEquiv_symm_add_zero {n : ℕ} (d : Fin n) :
    (finSumFinEquiv.symm d : Fin n ⊕ Fin 0) = Sum.inl d :=
  finSumFinEquiv_symm_apply_castAdd d

theorem inr_natural {n n' m m' : CoordLinearIsometryCat} (A : n ⟶ n') (B : m ⟶ m') :
    B ≫ inr n' m' = inr n m ≫ sumMap A B := by
  apply Subtype.ext
  rw [comp_val, comp_val]
  ext i j
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;>
    simp [inr, sumMap, Matrix.mul_apply, Fin.sum_univ_add, Matrix.one_apply]

theorem inl_natural {n n' m m' : CoordLinearIsometryCat} (A : n ⟶ n') (B : m ⟶ m') :
    A ≫ inl n' m' = inl n m ≫ sumMap A B := by
  apply Subtype.ext
  rw [comp_val, comp_val]
  ext i j
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;>
    simp [inl, sumMap, Matrix.mul_apply, Fin.sum_univ_add, Matrix.one_apply]

theorem sumMap_zeroAdd {m m' : CoordLinearIsometryCat} (A : m ⟶ m') :
    sumMap (𝟙 (⟨0⟩ : CoordLinearIsometryCat)) A ≫ zeroAdd m' = zeroAdd m ≫ A := by
  apply Subtype.ext
  rw [comp_val, comp_val]
  ext i j
  refine Fin.addCases (fun a => a.elim0) (fun b => ?_) j
  simp [zeroAdd, ofEquiv, sumMap, Matrix.mul_apply, Matrix.one_apply, id_val,
    finSumFinEquiv_symm_cast_zero_add]

theorem zeroAdd_inr (n m : CoordLinearIsometryCat) :
    zeroAdd m ≫ inr n m =
      sumMap (OrthogonalSpace.BoxProductSanity.zeroEmb n) (𝟙 m) := by
  apply Subtype.ext
  rw [comp_val]
  ext i j
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;>
    refine Fin.addCases (fun c => c.elim0) (fun d => ?_) j <;>
    simp [zeroAdd, ofEquiv, sumMap, inr, Matrix.mul_apply, Matrix.one_apply, id_val,
      finSumFinEquiv_symm_cast_zero_add,
      OrthogonalSpace.BoxProductSanity.zeroEmb]

theorem inr_zeroAdd (m : CoordLinearIsometryCat) : inr ⟨0⟩ m ≫ zeroAdd m = 𝟙 m := by
  apply Subtype.ext
  rw [comp_val]
  simp only [zeroAdd, ofEquiv, inr]
  rw [one_submatrix_mul]
  ext i j
  simp [Matrix.one_apply, id_val, finSumFinEquiv_symm_cast_zero_add]

theorem sumMap_addZero {n n' : CoordLinearIsometryCat} (A : n ⟶ n') :
    sumMap A (𝟙 (⟨0⟩ : CoordLinearIsometryCat)) ≫ addZero n' = addZero n ≫ A := by
  apply Subtype.ext
  rw [comp_val, comp_val]
  ext i j
  refine Fin.addCases (fun b => ?_) (fun a => a.elim0) j
  simp [addZero, ofEquiv, sumMap, Matrix.mul_apply, Matrix.one_apply, id_val,
    finSumFinEquiv_symm_add_zero]

theorem addZero_inl (n m : CoordLinearIsometryCat) :
    addZero n ≫ inl n m =
      sumMap (𝟙 n) (OrthogonalSpace.BoxProductSanity.zeroEmb m) := by
  apply Subtype.ext
  rw [comp_val]
  ext i j
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;>
    refine Fin.addCases (fun d => ?_) (fun c => c.elim0) j <;>
    simp [addZero, ofEquiv, sumMap, inl, Matrix.mul_apply, Matrix.one_apply, id_val,
      finSumFinEquiv_symm_add_zero,
      OrthogonalSpace.BoxProductSanity.zeroEmb]

theorem inl_addZero (n : CoordLinearIsometryCat) : inl n ⟨0⟩ ≫ addZero n = 𝟙 n := by
  apply Subtype.ext
  rw [comp_val]
  simp only [addZero, ofEquiv, inl]
  rw [one_submatrix_mul]
  ext i j
  simp [Matrix.one_apply, id_val, finSumFinEquiv_symm_add_zero]

theorem desc_apply {X Y Z : _root_.OrthogonalSpace.{u}} (P : _root_.OrthogonalSpace.BoxProduct X Y)
    (b : _root_.OrthogonalSpace.Bimorphism X Y Z) (n m : CoordLinearIsometryCat) (x : X.obj.obj n)
    (y : Y.obj.obj m) :
    ((desc P b).hom.app _).hom (P.bimorphism.app n m (x, y)) = b.app n m (x, y) :=
  congrArg (fun c : _root_.OrthogonalSpace.Bimorphism X Y Z => c.app n m (x, y)) (desc_spec P b)

/-- The bimorphism `(1, Y) → Y`, `(∗, y) ↦ Y(i₂) y`. -/
def unitLBimorphism (Y : _root_.OrthogonalSpace.{u}) :
    _root_.OrthogonalSpace.Bimorphism _root_.OrthogonalSpace.point Y Y where
  app n m := ⟨fun p => (Y.obj.map (inr n m)).hom p.2,
    (Y.obj.map (inr n m)).hom.continuous.comp continuous_snd⟩
  naturality {n n' m m'} A B x y := by
    change (Y.obj.map (inr n' m')).hom ((Y.obj.map B).hom y) =
      (Y.obj.map (sumMap A B)).hom ((Y.obj.map (inr n m)).hom y)
    rw [map_map, map_map, inr_natural A B]

/-- `Y → 1 ⊠ Y`, `y ↦ (1 ⊠ Y)(ℝ^{0+m} = ℝᵐ) i(∗, y)`. -/
def unitLInv {Y : _root_.OrthogonalSpace.{u}}
    (P : _root_.OrthogonalSpace.BoxProduct _root_.OrthogonalSpace.point Y) : Y ⟶ P.obj :=
  ObjectProperty.homMk
    { app m := TopCat.ofHom ⟨fun y => (P.obj.obj.map (zeroAdd m)).hom
          (P.bimorphism.app ⟨0⟩ m (PUnit.unit, y)),
        (P.obj.obj.map (zeroAdd m)).hom.continuous.comp
          ((P.bimorphism.app ⟨0⟩ m).continuous.comp (continuous_const.prodMk continuous_id))⟩
      naturality m m' A := TopCat.ext fun y => by
        change (P.obj.obj.map (zeroAdd m')).hom (P.bimorphism.app ⟨0⟩ m' (PUnit.unit,
          (Y.obj.map A).hom y)) = (P.obj.obj.map A).hom ((P.obj.obj.map (zeroAdd m)).hom
            (P.bimorphism.app ⟨0⟩ m (PUnit.unit, y)))
        rw [show P.bimorphism.app ⟨0⟩ m' (PUnit.unit, (Y.obj.map A).hom y) = _ from
          P.bimorphism.naturality (𝟙 _) A PUnit.unit y, map_map, map_map, sumMap_zeroAdd] }

/-- The left unit isomorphism `1 ⊠ Y ≅ Y` of any chosen box product. -/
noncomputable def leftUnitorIso {Y : _root_.OrthogonalSpace.{u}}
    (P : _root_.OrthogonalSpace.BoxProduct _root_.OrthogonalSpace.point Y) : P.obj ≅ Y where
  hom := desc P (unitLBimorphism Y)
  inv := unitLInv P
  hom_inv_id := (P.isUniversal _).1 <| by
    dsimp only
    rw [postcomp_comp, desc_spec, postcomp_id]
    ext n m ⟨⟨⟩, y⟩
    change ((unitLInv P).hom.app _).hom ((Y.obj.map (inr n m)).hom y) = _
    rw [map_app]
    change (P.obj.obj.map (inr n m)).hom ((P.obj.obj.map (zeroAdd m)).hom
      (P.bimorphism.app ⟨0⟩ m (PUnit.unit, y))) = _
    rw [map_map, zeroAdd_inr]
    refine (P.bimorphism.naturality (OrthogonalSpace.BoxProductSanity.zeroEmb n) (𝟙 m) _
      y).symm.trans ?_
    exact congrArg (fun y => P.bimorphism.app n m (PUnit.unit, y))
      (congrArg (fun g => TopCat.Hom.hom g y) (Y.obj.map_id m))
  inv_hom_id := by
    ext m y
    change ((desc P (unitLBimorphism Y)).hom.app m).hom ((P.obj.obj.map (zeroAdd m)).hom
      (P.bimorphism.app ⟨0⟩ m (PUnit.unit, y))) = y
    rw [map_app]
    refine (congrArg (Y.obj.map (zeroAdd m)).hom
      (desc_apply P (unitLBimorphism Y) ⟨0⟩ m PUnit.unit y)).trans ?_
    change (Y.obj.map (zeroAdd m)).hom ((Y.obj.map (inr ⟨0⟩ m)).hom y) = y
    rw [map_map, inr_zeroAdd, Y.obj.map_id]
    rfl

/-- The bimorphism `(X, 1) → X`, `(x, ∗) ↦ X(i₁) x`. -/
def unitRBimorphism (X : _root_.OrthogonalSpace.{u}) :
    _root_.OrthogonalSpace.Bimorphism X _root_.OrthogonalSpace.point X where
  app n m := ⟨fun p => (X.obj.map (inl n m)).hom p.1,
    (X.obj.map (inl n m)).hom.continuous.comp continuous_fst⟩
  naturality {n n' m m'} A B x y := by
    change (X.obj.map (inl n' m')).hom ((X.obj.map A).hom x) =
      (X.obj.map (sumMap A B)).hom ((X.obj.map (inl n m)).hom x)
    rw [map_map, map_map, inl_natural A B]

/-- `X → X ⊠ 1`, `x ↦ (X ⊠ 1)(ℝ^{n+0} = ℝⁿ) i(x, ∗)`. -/
def unitRInv {X : _root_.OrthogonalSpace.{u}}
    (P : _root_.OrthogonalSpace.BoxProduct X _root_.OrthogonalSpace.point) : X ⟶ P.obj :=
  ObjectProperty.homMk
    { app n := TopCat.ofHom ⟨fun x => (P.obj.obj.map (addZero n)).hom
          (P.bimorphism.app n ⟨0⟩ (x, PUnit.unit)),
        (P.obj.obj.map (addZero n)).hom.continuous.comp
          ((P.bimorphism.app n ⟨0⟩).continuous.comp (continuous_id.prodMk continuous_const))⟩
      naturality n n' A := TopCat.ext fun x => by
        change (P.obj.obj.map (addZero n')).hom (P.bimorphism.app n' ⟨0⟩
          ((X.obj.map A).hom x, PUnit.unit)) = (P.obj.obj.map A).hom
            ((P.obj.obj.map (addZero n)).hom (P.bimorphism.app n ⟨0⟩ (x, PUnit.unit)))
        rw [show P.bimorphism.app n' ⟨0⟩ ((X.obj.map A).hom x, PUnit.unit) = _ from
          P.bimorphism.naturality A (𝟙 _) x PUnit.unit, map_map, map_map, sumMap_addZero] }

/-- The right unit isomorphism `X ⊠ 1 ≅ X` of any chosen box product. -/
noncomputable def rightUnitorIso {X : _root_.OrthogonalSpace.{u}}
    (P : _root_.OrthogonalSpace.BoxProduct X _root_.OrthogonalSpace.point) : P.obj ≅ X where
  hom := desc P (unitRBimorphism X)
  inv := unitRInv P
  hom_inv_id := (P.isUniversal _).1 <| by
    dsimp only
    rw [postcomp_comp, desc_spec, postcomp_id]
    ext n m ⟨x, ⟨⟩⟩
    change ((unitRInv P).hom.app _).hom ((X.obj.map (inl n m)).hom x) = _
    rw [map_app]
    change (P.obj.obj.map (inl n m)).hom ((P.obj.obj.map (addZero n)).hom
      (P.bimorphism.app n ⟨0⟩ (x, PUnit.unit))) = _
    rw [map_map, addZero_inl]
    refine (P.bimorphism.naturality (𝟙 n) (OrthogonalSpace.BoxProductSanity.zeroEmb m) x
      _).symm.trans ?_
    exact congrArg (fun x => P.bimorphism.app n m (x, PUnit.unit))
      (congrArg (fun g => TopCat.Hom.hom g x) (X.obj.map_id n))
  inv_hom_id := by
    ext n x
    change ((desc P (unitRBimorphism X)).hom.app n).hom ((P.obj.obj.map (addZero n)).hom
      (P.bimorphism.app n ⟨0⟩ (x, PUnit.unit))) = x
    rw [map_app]
    refine (congrArg (X.obj.map (addZero n)).hom
      (desc_apply P (unitRBimorphism X) n ⟨0⟩ x PUnit.unit)).trans ?_
    change (X.obj.map (addZero n)).hom ((X.obj.map (inl n ⟨0⟩)).hom x) = x
    rw [map_map, inl_addZero, X.obj.map_id]
    rfl

theorem braidingIso_spec {X Y : _root_.OrthogonalSpace.{u}}
    (P : _root_.OrthogonalSpace.BoxProduct X Y)
    (Q : _root_.OrthogonalSpace.BoxProduct Y X) (n m : CoordLinearIsometryCat) (x : X.obj.obj n)
    (y : Y.obj.obj m) : ((braidingIso P Q).hom.hom.app _).hom (P.bimorphism.app n m (x, y)) =
      (Q.obj.obj.map (ofEquiv finAddFlip)).hom (Q.bimorphism.app m n (y, x)) :=
  desc_apply P _ n m x y

theorem leftUnitorIso_spec {Y : _root_.OrthogonalSpace.{u}}
    (P : _root_.OrthogonalSpace.BoxProduct _root_.OrthogonalSpace.point Y)
    (n m : CoordLinearIsometryCat) (y : Y.obj.obj m) :
    ((leftUnitorIso P).hom.hom.app _).hom (P.bimorphism.app n m (PUnit.unit, y)) =
      (Y.obj.map (inr n m)).hom y :=
  desc_apply P _ n m PUnit.unit y

theorem rightUnitorIso_spec {X : _root_.OrthogonalSpace.{u}}
    (P : _root_.OrthogonalSpace.BoxProduct X _root_.OrthogonalSpace.point)
    (n m : CoordLinearIsometryCat) (x : X.obj.obj n) :
    ((rightUnitorIso P).hom.hom.app _).hom (P.bimorphism.app n m (x, PUnit.unit)) =
      (X.obj.map (inl n m)).hom x :=
  desc_apply P _ n m x PUnit.unit

end UnitsAndSymmetry

/-- The unit `1` is terminal: there is exactly one morphism `X → 1`. -/
theorem point_hom_unique (X : OrthogonalSpace.{u}) :
    Subsingleton (X ⟶ point) ∧ Nonempty (X ⟶ point) :=
  ⟨⟨fun f g => by ext n x; rfl⟩,
    ⟨(constHom X (T := TopCat.of PUnit.{u + 1}) PUnit.unit : X ⟶ point)⟩⟩

/-- `spc(X, 1)` is a point. -/
theorem mappingSpace_point (X : OrthogonalSpace.{u}) :
    Subsingleton (mappingSpace X point) ∧ Nonempty (mappingSpace X point) :=
  point_hom_unique X

/-- If every level of `E` is empty, so is every level of any box product `X ⊠ E`. -/
theorem boxProduct_empty {X E : OrthogonalSpace.{u}} (hE : ∀ n, IsEmpty (E.obj.obj n))
    (P : BoxProduct X E) (n : CoordLinearIsometryCat) : IsEmpty (P.obj.obj.obj n) := by
  refine ⟨fun p => ?_⟩
  have h : constHom P.obj (T := TopCat.of (ULift.{u} Bool)) (ULift.up true) =
      constHom P.obj (ULift.up false) :=
    (P.isUniversal _).1 (Bimorphism.ext (funext fun a => funext fun b =>
      ContinuousMap.ext fun q => (hE b).elim q.2))
  have h' : true = false := congrArg (fun f => ((f.hom.app n).hom p).down) h
  exact Bool.noConfusion h'

/-- Two box products of `X` and `Y` are isomorphic by a unique isomorphism matching the universal
bimorphisms. -/
theorem boxProduct_uniqueIso {X Y : OrthogonalSpace.{u}} (P Q : BoxProduct X Y) :
    ∃! e : P.obj ≅ Q.obj, P.bimorphism.postcomp e.hom = Q.bimorphism :=
  ⟨⟨desc P Q.bimorphism, desc Q P.bimorphism,
    (P.isUniversal _).1 (by dsimp only; rw [postcomp_comp, desc_spec, desc_spec, postcomp_id]),
    (Q.isUniversal _).1 (by dsimp only; rw [postcomp_comp, desc_spec, desc_spec, postcomp_id])⟩,
    desc_spec P _, fun e he => Iso.ext ((P.isUniversal _).1 (he.trans (desc_spec P _).symm))⟩

/-- `(f' ⊠ g')(f ⊠ g) = (f' f) ⊠ (g' g)`. -/
theorem boxProduct_map_comp {X X' X'' Y Y' Y'' : OrthogonalSpace.{u}} (P : BoxProduct X Y)
    (P' : BoxProduct X' Y') (P'' : BoxProduct X'' Y'') (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y')
    (g' : Y' ⟶ Y'') : P.map P' f g ≫ P'.map P'' f' g' = P.map P'' (f ≫ f') (g ≫ g') :=
  (P.isUniversal _).1 <| Bimorphism.ext <| funext fun n => funext fun m =>
    ContinuousMap.ext fun ⟨x, y⟩ => by
      change ((P'.map P'' f' g').hom.app _).hom (((P.map P' f g).hom.app _).hom
        (P.bimorphism.app n m (x, y))) = ((P.map P'' (f ≫ f') (g ≫ g')).hom.app _).hom
          (P.bimorphism.app n m (x, y))
      rw [boxProduct_map_apply, boxProduct_map_apply, boxProduct_map_apply]
      rfl

/-- `1 ⊠ 1 = 1`. -/
theorem boxProduct_map_id {X Y : OrthogonalSpace.{u}} (P : BoxProduct X Y) :
    P.map P (𝟙 X) (𝟙 Y) = 𝟙 P.obj :=
  (P.isUniversal _).1 <| Bimorphism.ext <| funext fun n => funext fun m =>
    ContinuousMap.ext fun ⟨x, y⟩ => boxProduct_map_apply P P _ _ n m x y

/-- The unit isomorphism `1 ⊠ Y ≅ Y`: it sends `i(∗, y)` to `Y(i₂) y`. -/
theorem boxProduct_exists_leftUnitor {Y : OrthogonalSpace.{u}} (P : BoxProduct point Y) :
    ∃ e : P.obj ≅ Y, ∀ (n m : CoordLinearIsometryCat) (y : Y.obj.obj m),
      (e.hom.hom.app _).hom (P.bimorphism.app n m (PUnit.unit, y)) = (Y.obj.map (inr n m)).hom y :=
  ⟨leftUnitorIso P, leftUnitorIso_spec P⟩

/-- The unit isomorphism `X ⊠ 1 ≅ X`: it sends `i(x, ∗)` to `X(i₁) x`. -/
theorem boxProduct_exists_rightUnitor {X : OrthogonalSpace.{u}} (P : BoxProduct X point) :
    ∃ e : P.obj ≅ X, ∀ (n m : CoordLinearIsometryCat) (x : X.obj.obj n),
      (e.hom.hom.app _).hom (P.bimorphism.app n m (x, PUnit.unit)) = (X.obj.map (inl n m)).hom x :=
  ⟨rightUnitorIso P, rightUnitorIso_spec P⟩

/-- The symmetry `X ⊠ Y ≅ Y ⊠ X`: it sends `i(x, y)` to the flip `ℝᵐ ⊕ ℝⁿ ≅ ℝⁿ ⊕ ℝᵐ` of
`i(y, x)`. -/
theorem boxProduct_exists_braiding {X Y : OrthogonalSpace.{u}} (P : BoxProduct X Y)
    (Q : BoxProduct Y X) : ∃ e : P.obj ≅ Q.obj, ∀ (n m : CoordLinearIsometryCat)
      (x : X.obj.obj n) (y : Y.obj.obj m), (e.hom.hom.app _).hom (P.bimorphism.app n m (x, y)) =
        (Q.obj.obj.map (ofEquiv finAddFlip)).hom (Q.bimorphism.app m n (y, x)) :=
  ⟨braidingIso P Q, braidingIso_spec P Q⟩

/-- The symmetry `ℝ¹ ⊕ ℝ¹ ≅ ℝ¹ ⊕ ℝ¹` is the coordinate swap. -/
theorem ofEquiv_finAddFlip :
    (ofEquiv (finAddFlip : Fin (1 + 1) ≃ Fin (1 + 1))).1 = !![0, 1; 1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- `φ ⊕ ψ` for `φ = 1 : ℝ¹ → ℝ¹` and `ψ : ℝ⁰ → ℝ¹` is the embedding `ℝ¹ → ℝ²` on the first
coordinate. -/
theorem sumMap_id_zeroEmb :
    (sumMap (𝟙 (⟨1⟩ : CoordLinearIsometryCat)) (zeroEmb ⟨1⟩)).1 = !![1; 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- `i₁ : ℝ¹ → ℝ¹ ⊕ ℝ¹` is `v ↦ (v, 0)`. -/
theorem inl_one_one : (inl ⟨1⟩ ⟨1⟩).1 = !![1; 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- `i₂ : ℝ¹ → ℝ¹ ⊕ ℝ¹` is `w ↦ (0, w)`. -/
theorem inr_one_one : (inr ⟨1⟩ ⟨1⟩).1 = !![0; 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- The diagonal sends `ℝ³` to `ℝ⁶`. -/
theorem diagSum_obj_three : diagSum.obj ⟨3⟩ = ⟨6⟩ :=
  rfl

/-- `1 × 1 = 1`. -/
theorem prodMap_id (X Y : OrthogonalSpace.{u}) : prodMap (𝟙 X) (𝟙 Y) = 𝟙 (prod X Y) :=
  rfl

/-- The components of `X(i₁) × Y(i₂)`. -/
theorem prodBimorphism_app (X Y : OrthogonalSpace.{u}) (n m : CoordLinearIsometryCat)
    (x : X.obj.obj n) (y : Y.obj.obj m) :
    (prodBimorphism X Y).app n m (x, y) = ((X.obj.map (inl n m)).hom x, (Y.obj.map (inr n m)).hom y) :=
  rfl

/-- `ρ` is natural in `X` and `Y`: `ρ_{X',Y'} (f ⊠ g) = (f × g) ρ_{X,Y}`. -/
theorem toProd_natural {X X' Y Y' : OrthogonalSpace.{u}} (P : BoxProduct X Y)
    (P' : BoxProduct X' Y') (f : X ⟶ X') (g : Y ⟶ Y') :
    P.map P' f g ≫ P'.toProd = P.toProd ≫ prodMap f g :=
  (P.isUniversal _).1 <| Bimorphism.ext <| funext fun n => funext fun m =>
    ContinuousMap.ext fun ⟨x, y⟩ => by
      change (P'.toProd.hom.app _).hom (((P.map P' f g).hom.app _).hom
        (P.bimorphism.app n m (x, y))) = ((prodMap f g).hom.app _).hom
          ((P.toProd.hom.app _).hom (P.bimorphism.app n m (x, y)))
      rw [boxProduct_map_apply, toProd_apply, toProd_apply]
      exact Prod.ext (map_app f _ _).symm (map_app g _ _).symm

/-- Degenerate case `Y = 1`: the first component of `ρ` on `X ⊠ 1` is the right unit isomorphism
on the universal bimorphism. -/
theorem toProd_point_fst {X : OrthogonalSpace.{u}} (P : BoxProduct X point)
    (n m : CoordLinearIsometryCat) (x : X.obj.obj n) :
    ((P.toProd.hom.app _).hom (P.bimorphism.app n m (x, PUnit.unit))).1 =
      ((rightUnitorIso P).hom.hom.app _).hom (P.bimorphism.app n m (x, PUnit.unit)) :=
  (congrArg Prod.fst (toProd_apply P n m x _)).trans (rightUnitorIso_spec P n m x).symm

/-- On `A ⊠ Y` the pushout product restricts to `f ⊠ Y`. -/
theorem pushoutProduct_inr [HasPushouts OrthogonalSpace.{u}]
    (P : ∀ X Y : OrthogonalSpace.{u}, BoxProduct X Y) {A B X Y : OrthogonalSpace.{u}} (f : A ⟶ B)
    (g : X ⟶ Y) : pushout.inr _ _ ≫ pushoutProduct P f g = (P A Y).map (P B Y) f (𝟙 Y) :=
  pushout.inr_desc _ _ _

/-- Degenerate case: if `f` is an isomorphism, so is `f □ g`. -/
theorem pushoutProduct_isIso [HasPushouts OrthogonalSpace.{u}]
    (P : ∀ X Y : OrthogonalSpace.{u}, BoxProduct X Y) {A B X Y : OrthogonalSpace.{u}} (f : A ⟶ B)
    (g : X ⟶ Y) [IsIso f] : IsIso (pushoutProduct P f g) := by
  have hiso : ∀ Z : OrthogonalSpace.{u}, IsIso ((P A Z).map (P B Z) f (𝟙 Z)) := fun Z =>
    ⟨(P B Z).map (P A Z) (inv f) (𝟙 Z), by
      rw [boxProduct_map_comp, IsIso.hom_inv_id, Category.id_comp, boxProduct_map_id], by
      rw [boxProduct_map_comp, IsIso.inv_hom_id, Category.id_comp, boxProduct_map_id]⟩
  have : IsIso (pushout.inr _ _ ≫ pushoutProduct P f g) := by
    rw [pushoutProduct_inr]; exact hiso Y
  exact IsIso.of_isIso_comp_left (pushout.inr _ _) _

/-- Dimension zero: `(sh Z)(ℝ⁰) = Z(ℝ⁰)`. -/
theorem doubleShift_obj_zero (Z : OrthogonalSpace.{u}) :
    (doubleShift.obj Z).obj.obj ⟨0⟩ = Z.obj.obj ⟨0⟩ :=
  rfl

/-- The realification of `i ∈ ℂ¹` is `(0, 1) ∈ ℝ²`. -/
theorem realifyEquiv_I : realifyEquiv 1 ![Complex.I] = ![0, 1] := by
  ext i; fin_cases i <;> rfl

/-- Multiplication by `i` on `ℂ¹` is the rotation `[[0, -1], [1, 0]]` of `ℝ²`. -/
theorem realifyMatrix_I : realifyMatrix !![Complex.I] = !![0, -1; 1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [realifyMatrix, show finSumFinEquiv.symm (0 : Fin (1 + 1)) = Sum.inl 0 from rfl,
      show finSumFinEquiv.symm (1 : Fin (1 + 1)) = Sum.inr 0 from rfl]

/-- `σ(i) ∈ O(2)` for the unitary `i ∈ U(1)` is the rotation by `π/2`. -/
theorem realUnitary_I (h : !![Complex.I] ∈ unitaryGroup (Fin 1) ℂ) :
    (realUnitary 1 ⟨!![Complex.I], h⟩).1 = !![0, -1; 1, 0] :=
  realifyMatrix_I

/-- `j_{ℂ}(w) = (w/√2, −iw/√2)`. -/
theorem realificationEmbedding_one : (realificationEmbedding 1).1 =
    !![(((√2)⁻¹ : ℝ) : ℂ); -(Complex.I * ((√2)⁻¹ : ℝ))] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [realificationEmbedding, show finSumFinEquiv.symm (0 : Fin (1 + 1)) = Sum.inl 0 from rfl,
      show finSumFinEquiv.symm (1 : Fin (1 + 1)) = Sum.inr 0 from rfl]

/-- `f_{G,ℂ}` corepresents the class `[j_ℂ]`, and `j_ℂ = (1/√2, −i/√2)`. -/
theorem complexComparison_homEquiv {G : Type} [Group G] [TopologicalSpace G]
    (τ : G →* unitaryGroup (Fin 1) ℂ) (hσ : Continuous ((realUnitary 1).comp τ))
    {L : OrthogonalSpace.{0}} (e : (evalRep ((realUnitary 1).comp τ) hσ ⋙
      GSpaceCat.fixedPoints Set.univ ⋙ forget TopCat).CorepresentableBy L) :
    (Functor.CorepresentableBy.homEquiv e (complexComparison τ hσ e)).1 =
      _root_.Quotient.mk _ (realificationEmbedding 1) ∧ (realificationEmbedding 1).1 =
        !![(((√2)⁻¹ : ℝ) : ℂ); -(Complex.I * ((√2)⁻¹ : ℝ))] :=
  ⟨congrArg Subtype.val ((Functor.CorepresentableBy.homEquiv e).apply_symm_apply _),
    realificationEmbedding_one⟩

/-- `ζ(i(x, y)) = (x, y) ↦ (φ ⊕ ψ)(G × K)`. -/
theorem zeta_apply {G K : Type} [Group G] [Group K] {k l : ℕ} (τ : G →* unitaryGroup (Fin k) ℂ)
    (υ : K →* unitaryGroup (Fin l) ℂ) (P : BoxProduct (complexSemifree τ) (complexSemifree υ))
    (n m : CoordLinearIsometryCat) (x : (complexSemifree τ).obj.obj n)
    (y : (complexSemifree υ).obj.obj m) :
    ((zeta τ υ P).hom.app _).hom (P.bimorphism.app n m (x, y)) =
      ComplexStiefel.sumOrbits τ υ n.dim m.dim (x, y) :=
  congrArg (fun b : Bimorphism _ _ _ => b.app n m (x, y))
    ((P.isUniversal _).2 (zetaBimorphism τ υ)).choose_spec

/-- The block sum of two trivial representations is trivial. -/
theorem blockRep_triv : blockRep trivRep trivRep = 1 :=
  MonoidHom.ext fun _ => Subtype.ext (show (fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 1).submatrix
    _ _ = 1 by rw [fromBlocks_one, submatrix_one_equiv])

/-- `1 ⊕ 1 = 1` in `L_C(ℂ², ℂ²)`. -/
theorem sum_one_one : (ComplexStiefel.sum trivRep trivRep (n := 1) (m := 1) ⟨1, by simp⟩
    ⟨1, by simp⟩).1 = 1 :=
  show (fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 1).submatrix _ _ = 1 by
    rw [fromBlocks_one, submatrix_one_equiv]

/-- `(φG, ψK) ↦ (φ ⊕ ψ)(G × K)` on representatives. -/
theorem sumOrbits_mk : ComplexStiefel.sumOrbits trivRep trivRep 1 1
    (_root_.Quotient.mk _ ⟨1, by simp⟩, _root_.Quotient.mk _ ⟨1, by simp⟩) =
      _root_.Quotient.mk _ (ComplexStiefel.sum trivRep trivRep ⟨1, by simp⟩ ⟨1, by simp⟩) :=
  rfl

end OrthogonalSpace.BoxProductSanity
