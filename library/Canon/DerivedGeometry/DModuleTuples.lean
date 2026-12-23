import Canon.DerivedGeometry.DModulePullback
import Canon.DerivedGeometry.DerivedQCohTensor
import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings

/-!
# The category of operators of complexes of D-modules

Complexes of left D-modules whose underlying complexes of `O`-modules are K-flat complexes of
quasi-coherent sheaves form a category of operators over schemes and pointed finite sets: a map
is a map of the underlying tuples whose multilinear maps commute with the connections by the
Leibniz rule.  Its coCartesian maps are inverse images and tensor products over `O` with the
induced action of differential operators.

## Main definitions

* `DerivedGeometry.isKFlatDModuleComplex X`: complexes of D-modules with K-flat underlying
  complex of quasi-coherent sheaves.
* `DerivedGeometry.IsHorizontalMultilinear`: multilinear maps that commute with the connections.
* `DerivedGeometry.DModuleTuple P`: the category of operators, with `DModuleTuple.forget`,
  `DModuleTuple.proj` and `DModuleTuple.single`.
-/

universe u

noncomputable section

namespace DerivedGeometry

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme (GradedSection ComplexMultilinearMap KFlatTuple isKFlatQuasicoherent)

variable {k : Type u} [CommRing k]

section Multilinear

variable {X Y Z : Over (Spec (CommRingCat.of k))}

instance forgetAction_additive (X : Over (Spec (CommRingCat.of k))) : (forgetAction X).Additive :=
  SheafOfModules.instAdditiveRestrictScalars _


/-- The underlying complex of `O_X`-modules of a complex of sheaves of D-modules. -/
@[reducible] def forgetActionComplex (X : Over (Spec (CommRingCat.of k))) :
    CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ ⥤
      CochainComplex X.left.Modules ℤ :=
  (forgetAction X).mapHomologicalComplex (ComplexShape.up ℤ)

/-- The complexes of sheaves of left D-modules whose underlying complexes of `O`-modules are
K-flat complexes of quasi-coherent sheaves.

See more: standard textbooks -/
def isKFlatDModuleComplex (X : Over (Spec (CommRingCat.of k))) :
    ObjectProperty (CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ) :=
  fun K => isKFlatQuasicoherent X.left ((forgetActionComplex X).obj K)

variable {W : Over (Spec (CommRingCat.of k))}
  (Q : SheafOfModules.{u} (differentialOperatorSheaf W))

theorem operatorSMul_zero {U : W.left.Opens} (v : differentialOperatorsOn W U) :
    operatorSMul Q v 0 = 0 :=
  smul_zero (M := (differentialOperatorSheaf W).obj.obj (op U)) _

theorem operatorSMul_zsmul {U : W.left.Opens} (v : differentialOperatorsOn W U) (z : ℤ)
    (m : DSections Q U) : operatorSMul Q v (z • m) = z • operatorSMul Q v m :=
  smul_comm _ z m

theorem functionSMul_zero {U : W.left.Opens} (a : Γ(W.left, U)) : functionSMul Q a 0 = 0 :=
  operatorSMul_zero Q _

theorem functionSMul_zsmul {U : W.left.Opens} (a : Γ(W.left, U)) (z : ℤ) (m : DSections Q U) :
    functionSMul Q a (z • m) = z • functionSMul Q a m :=
  operatorSMul_zsmul Q _ z m

/-- The underlying K-flat complex of quasi-coherent sheaves, as a functor. -/
@[reducible] def underlyingKFlat (X : Over (Spec (CommRingCat.of k))) :
    (isKFlatDModuleComplex X).FullSubcategory ⥤ (isKFlatQuasicoherent X.left).FullSubcategory where
  obj K := ⟨(forgetActionComplex X).obj K.obj, K.property⟩
  map φ := ObjectProperty.homMk ((forgetActionComplex X).map φ.hom)
  map_id K := ObjectProperty.hom_ext _ ((forgetActionComplex X).map_id K.obj)
  map_comp φ ψ := ObjectProperty.hom_ext _ ((forgetActionComplex X).map_comp φ.hom ψ.hom)

variable {f : Y ⟶ X} {ι : Type} [Fintype ι] [LinearOrder ι]
  {K : ι → CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ}
  {L : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf Y)) ℤ}

/-- A multilinear map of complexes of D-modules over `f : Y ⟶ X` is *horizontal* if a vector
field `v` on `Y` differentiates a value `φ (x)` by the Leibniz rule: whenever `∑ dc ⊗ m`
represents the covariant derivative of each argument `x a`, the derivative of `φ (x)` along `v`
is the sum over the arguments of `v (f^♯ c) • φ (x with m in the place of x a)`.

See more: standard textbooks
Convention: a multilinear map represents a map out of the tensor product over `O`, which carries the product connection; derivatives are compared where they are expressed through differentials of functions. -/
def IsHorizontalMultilinear
    (φ : ComplexMultilinearMap f.left (fun a => (forgetActionComplex X).obj (K a))
      ((forgetActionComplex Y).obj L)) : Prop :=
  ∀ (U : X.left.Opens) (x : ∀ a, GradedSection ((forgetActionComplex X).obj (K a)) U) (n : ℤ)
    (r : ι → ℕ) (c : ∀ a, Fin (r a) → Γ(X.left, U))
    (m : ∀ a, Fin (r a) → Γ(((forgetActionComplex X).obj (K a)).X (x a).1, U)),
    (∀ a, RepresentsDerivative ((K a).X (x a).1) U (x a).2 (c a) (m a)) →
      ∀ (U' : Y.left.Opens) (h : U' ≤ f.left ⁻¹ᵁ U) (v : differentialOperatorsOn Y U'),
        IsVectorField v →
          operatorSMul (L.X n) v (restrictDSection (L.X n) h (φ.app U x n)) =
            ∑ a, ∑ i, functionSMul (L.X n)
              (v.1 ⟨U', le_rfl⟩ (restrictSections Y h ((f.left.app U).hom (c a i))))
              (restrictDSection (L.X n) h (φ.app U (Function.update x a ⟨(x a).1, m a i⟩) n))

/-- A map of complexes of D-modules is horizontal as a multilinear map in one variable. -/
theorem isHorizontalMultilinear_ofHom [Unique ι]
    {L' : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ}
    (φ : K default ⟶ L') :
    IsHorizontalMultilinear (f := 𝟙 X) (L := L')
      (ComplexMultilinearMap.ofHom (K := fun a => (forgetActionComplex X).obj (K a))
        ((forgetActionComplex X).map φ)) := by
  intro U x n r c m hx U' h v hv
  rw [Fintype.sum_unique]
  change operatorSMul _ v (restrictDSection _ h
      ((DModuleMap.ofHom (φ.f n)).app U ((x default).component n))) =
    ∑ i, functionSMul _ _ (restrictDSection _ h ((DModuleMap.ofHom (φ.f n)).app U
      ((Function.update x default ⟨(x default).1, m default i⟩ default).component n)))
  simp only [Function.update_self]
  by_cases hn : (x default).1 = n
  · subst hn
    simp only [GradedSection.component_self]
    exact (DModuleMap.ofHom (φ.f (x default).1)).app_derivative U (x default).2 (c default)
      (m default) (hx default) U' h v hv
  · simp only [GradedSection.component_of_ne _ hn,
      fun i => GradedSection.component_of_ne
        (⟨(x default).1, m default i⟩ : GradedSection ((forgetActionComplex X).obj (K default)) U)
        hn]
    refine ((congrArg (operatorSMul _ v) ((congrArg _ (map_zero _)).trans (map_zero _))).trans
      (operatorSMul_zero _ v)).trans ?_
    exact (Finset.sum_eq_zero fun i _ => (congrArg (functionSMul _ _)
      ((congrArg _ (map_zero _)).trans (map_zero _))).trans (functionSMul_zero _ _)).symm

/-- The identity is horizontal. -/
theorem isHorizontalMultilinear_ofUnique [Unique ι] :
    IsHorizontalMultilinear (f := 𝟙 X) (L := K default)
      (ComplexMultilinearMap.ofUnique fun a => (forgetActionComplex X).obj (K a)) := by
  intro U x n r c m hx U' h v hv
  rw [Fintype.sum_unique]
  change operatorSMul _ v (restrictDSection _ h ((x default).component n)) =
    ∑ i, functionSMul _ _ (restrictDSection _ h
      ((Function.update x default ⟨(x default).1, m default i⟩ default).component n))
  simp only [Function.update_self]
  by_cases hn : (x default).1 = n
  · subst hn
    simp only [GradedSection.component_self]
    exact hx default U' h v hv
  · simp only [GradedSection.component_of_ne _ hn,
      fun i => GradedSection.component_of_ne
        (⟨(x default).1, m default i⟩ : GradedSection ((forgetActionComplex X).obj (K default)) U)
        hn]
    refine ((congrArg (operatorSMul _ v) (map_zero _)).trans (operatorSMul_zero _ v)).trans ?_
    exact (Finset.sum_eq_zero fun i _ =>
      (congrArg (functionSMul _ _) (map_zero _)).trans (functionSMul_zero _ _)).symm

variable {g : Z ⟶ Y} {κ : Type} [Fintype κ] [LinearOrder κ]
  {σ : κ → Type} [∀ j, Fintype (σ j)] [∀ j, LinearOrder (σ j)]
  {M : κ → CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf Y)) ℤ}
  {N : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf Z)) ℤ}

/-- Composites of horizontal multilinear maps are horizontal. -/
theorem isHorizontalMultilinear_comp (e : (Σ j, σ j) ≃ ι)
    (he : ∀ j, StrictMono fun a => e ⟨j, a⟩)
    (φ : ∀ j, ComplexMultilinearMap f.left
      (fun a : σ j => (forgetActionComplex X).obj (K (e ⟨j, a⟩)))
      ((forgetActionComplex Y).obj (M j)))
    (ψ : ComplexMultilinearMap g.left (fun j => (forgetActionComplex Y).obj (M j))
      ((forgetActionComplex Z).obj N))
    (hφ : ∀ j, IsHorizontalMultilinear (K := fun a : σ j => K (e ⟨j, a⟩)) (φ j))
    (hψ : IsHorizontalMultilinear ψ) :
    IsHorizontalMultilinear (f := g ≫ f)
      (ComplexMultilinearMap.comp (K := fun a => (forgetActionComplex X).obj (K a)) e he φ ψ) := by
  intro U x n r c m hx U' h v hv
  let y := ComplexMultilinearMap.innerValues (K := fun a => (forgetActionComplex X).obj (K a)) e φ U x
  let ε := (ComplexMultilinearMap.koszulExponent (fun i => (e.symm i).1) fun i => (x i).1).negOnePow
  -- the arguments of the block `j` and the degree of its value
  let B (j : κ) := fun a : σ j => x (e ⟨j, a⟩)
  let R (j : κ) := (Σ a : σ j, Fin (r (e ⟨j, a⟩)))
  let q (j : κ) := Fintype.equivFin (R j)
  let c' (j : κ) (p : Fin (Fintype.card (R j))) :=
    (f.left.app U).hom (c (e ⟨j, ((q j).symm p).1⟩) ((q j).symm p).2)
  let m' (j : κ) (p : Fin (Fintype.card (R j))) :
      Γ(((forgetActionComplex Y).obj (M j)).X (y j).1, f.left ⁻¹ᵁ U) :=
    (φ j).app U (Function.update (B j) ((q j).symm p).1
      ⟨(x (e ⟨j, ((q j).symm p).1⟩)).1, m _ ((q j).symm p).2⟩) (y j).1
  have hy : ∀ j, RepresentsDerivative ((M j).X (y j).1) (f.left ⁻¹ᵁ U) (y j).2 (c' j) (m' j) := by
    intro j V hV w hw
    refine (hφ j U (B j) (y j).1 (fun a => r (e ⟨j, a⟩)) (fun a => c (e ⟨j, a⟩))
      (fun a => m (e ⟨j, a⟩)) (fun a => hx _) V hV w hw).trans ?_
    rw [← Fintype.sum_sigma' fun (a : σ j) (i : Fin (r (e ⟨j, a⟩))) => functionSMul
      ((M j).X (y j).1) (w.1 ⟨V, le_rfl⟩ (restrictSections Y hV ((f.left.app U).hom (c _ i))))
      (restrictDSection _ hV ((φ j).app U (Function.update (B j) a ⟨(B j a).1, m _ i⟩) (y j).1))]
    exact ((q j).symm.sum_comp _).symm
  have main := hψ (f.left ⁻¹ᵁ U) y n (fun j => Fintype.card (R j)) c' m' hy U' h v hv
  have upd : ∀ (j : κ) (a : σ j) (z : Γ(((forgetActionComplex X).obj (K (e ⟨j, a⟩))).X
      (x (e ⟨j, a⟩)).1, U)),
      ComplexMultilinearMap.compApp (K := fun a => (forgetActionComplex X).obj (K a)) e φ ψ U
          (Function.update x (e ⟨j, a⟩) ⟨(x (e ⟨j, a⟩)).1, z⟩) n =
        ε • ψ.app (f.left ⁻¹ᵁ U) (Function.update y j ⟨(y j).1,
          (φ j).app U (Function.update (B j) a ⟨(B j a).1, z⟩) (y j).1⟩) n := by
    intro j a z
    unfold ComplexMultilinearMap.compApp
    rw [ComplexMultilinearMap.innerValues_update]
    refine congrArg₂ (fun (t : ℤˣ) y' => t • ψ.app (f.left ⁻¹ᵁ U) y' n)
      (congrArg (fun d => (ComplexMultilinearMap.koszulExponent _ d).negOnePow) (funext fun i => ?_))
      (congrArg (Function.update y j) (ComplexMultilinearMap.out_eq _ _ _ ?_))
    · rcases eq_or_ne i (e ⟨j, a⟩) with rfl | hi
      · simp
      · simp [hi]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rcases eq_or_ne b a with rfl | hb
      · simp
      · simp [hb]
  calc operatorSMul (N.X n) v (restrictDSection (N.X n) h (ε • ψ.app (f.left ⁻¹ᵁ U) y n))
      = ε • operatorSMul (N.X n) v (restrictDSection (N.X n) h (ψ.app (f.left ⁻¹ᵁ U) y n)) := by
        rw [Units.smul_def, Units.smul_def]
        exact (congrArg _ (map_zsmul _ _ _)).trans (operatorSMul_zsmul _ v _ _)
    _ = _ := by
        refine (congrArg (ε • ·) main).trans (Finset.smul_sum.trans ?_)
        refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_)
          ((Fintype.sum_sigma _).symm.trans (e.sum_comp _))
        refine Finset.smul_sum.trans (Eq.trans (Finset.sum_congr rfl fun p _ => ?_)
          (((q j).symm.sum_comp _).trans (Fintype.sum_sigma'
            fun (a : σ j) (i : Fin (r (e ⟨j, a⟩))) => functionSMul (N.X n)
              (v.1 ⟨U', le_rfl⟩ (restrictSections Z h (((g ≫ f).left.app U).hom (c _ i))))
              (restrictDSection (N.X n) h ((ComplexMultilinearMap.comp
                (K := fun a => (forgetActionComplex X).obj (K a)) e he φ ψ).app U
                (Function.update x (e ⟨j, a⟩) ⟨(x (e ⟨j, a⟩)).1, m _ i⟩) n)))))
        refine Eq.trans ?_ (congrArg (fun z => functionSMul (N.X n) _ (restrictDSection (N.X n) h z))
          (upd j _ _)).symm
        rw [Units.smul_def, Units.smul_def]
        exact (functionSMul_zsmul _ _ _ _).symm.trans
          (congrArg (functionSMul _ _) (map_zsmul _ _ _).symm)

end Multilinear

variable (P : ObjectProperty (Over (Spec (CommRingCat.of k))))

/-- An object of the category of operators of complexes of D-modules: a scheme over `k` with
the property `P` and a finite tuple of complexes of left D-modules on it with K-flat underlying
complexes of quasi-coherent sheaves.  A morphism is a morphism of the underlying tuples all
whose multilinear maps are horizontal.

See more: standard textbooks
Convention: complexes are indexed cohomologically; the objects are resolved ones, so coCartesian morphisms give derived inverse images and derived tensor products. -/
structure DModuleTuple : Type (u + 1) where
  /-- The scheme. -/
  base : P.FullSubcategory
  /-- The length of the tuple. -/
  arity : ℕ
  /-- The complexes of the tuple. -/
  complex : Fin arity → (isKFlatDModuleComplex base.obj).FullSubcategory

namespace DModuleTuple

variable {P}

/-- The underlying tuple of complexes of quasi-coherent sheaves. -/
@[reducible] def toKFlatTuple (A : DModuleTuple P) : KFlatTuple P :=
  ⟨A.base, A.arity, fun i => (underlyingKFlat A.base.obj).obj (A.complex i)⟩

/-- The condition on a map of underlying tuples to be a map of tuples of D-modules. -/
def IsHorizontal {A B : DModuleTuple P} (F : A.toKFlatTuple ⟶ B.toKFlatTuple) : Prop :=
  ∀ j, IsHorizontalMultilinear
    (K := fun i : {i : Fin A.arity // F.index i = some j} => (A.complex i.1).obj)
    (L := (B.complex j).obj) (F.map j)

instance : Category.{u} (DModuleTuple P) where
  Hom A B := {F : A.toKFlatTuple ⟶ B.toKFlatTuple // IsHorizontal F}
  id A := ⟨𝟙 A.toKFlatTuple, fun j =>
    letI := KFlatTuple.uniqueFiber j
    isHorizontalMultilinear_ofUnique
      (K := fun i : {i : Fin A.arity // some i = some j} => (A.complex i.1).obj)⟩
  comp {A B _} F G := ⟨F.1 ≫ G.1, fun l => isHorizontalMultilinear_comp
    (K := fun i : {i : Fin A.arity // (F.1.index i).bind G.1.index = some l} => (A.complex i.1).obj)
    (M := fun j : {j : Fin B.arity // G.1.index j = some l} => (B.complex j.1).obj)
    (KFlatTuple.fiberEquiv F.1.index G.1.index l) (fun _ _ _ h => h) _ _ (fun j => F.2 j.1) (G.2 l)⟩
  id_comp F := Subtype.ext (Category.id_comp F.1)
  comp_id F := Subtype.ext (Category.comp_id F.1)
  assoc F G H := Subtype.ext (Category.assoc F.1 G.1 H.1)

/-- The functor forgetting the action of differential operators.

See more: standard textbooks -/
def forget : DModuleTuple P ⥤ KFlatTuple P where
  obj A := A.toKFlatTuple
  map F := F.1

/-- The projection of a tuple to its scheme, in the opposite category, and its length.

See more: standard textbooks -/
def proj : DModuleTuple P ⥤ P.FullSubcategoryᵒᵖ × InfinityCat.FinPtd.{u + 1} :=
  forget ⋙ KFlatTuple.proj

variable (P) in
/-- The quasi-isomorphisms in the fibres: maps whose underlying maps of tuples are such.

See more: standard textbooks -/
def quasiIso : MorphismProperty (DModuleTuple P) :=
  (KFlatTuple.quasiIso P).inverseImage forget

/-- A complex of D-modules on `X`, as a tuple of length one. -/
@[reducible] def singleObj (X : P.FullSubcategory) (K : (isKFlatDModuleComplex X.obj).FullSubcategory) :
    DModuleTuple P :=
  ⟨X, 1, fun _ => K⟩

/-- A map of complexes of D-modules on `X` is a horizontal map of tuples of length one. -/
theorem isHorizontal_ofHoms (X : P.FullSubcategory)
    {K L : (isKFlatDModuleComplex X.obj).FullSubcategory} (φ : K ⟶ L) :
    IsHorizontal (A := singleObj X K) (B := singleObj X L)
      (KFlatTuple.ofHoms fun _ : Fin 1 => (underlyingKFlat X.obj).map φ) :=
  fun j =>
    letI := KFlatTuple.uniqueFiber j
    isHorizontalMultilinear_ofHom
      (K := fun _ : {i : Fin 1 // some i = some j} => K.obj) φ.hom

/-- A map of complexes of D-modules on `X`, as a map of tuples of length one. -/
def singleMap (X : P.FullSubcategory) {K L : (isKFlatDModuleComplex X.obj).FullSubcategory}
    (φ : K ⟶ L) : singleObj X K ⟶ singleObj X L :=
  ⟨_, isHorizontal_ofHoms X φ⟩

theorem singleMap_id (X : P.FullSubcategory)
    (K : (isKFlatDModuleComplex X.obj).FullSubcategory) :
    singleMap X (𝟙 K) = 𝟙 (singleObj X K) := by
  refine Subtype.ext ?_
  show KFlatTuple.ofHoms (fun _ : Fin 1 => (underlyingKFlat X.obj).map (𝟙 K)) = _
  rw [(underlyingKFlat X.obj).map_id]
  exact (KFlatTuple.single X).map_id ((underlyingKFlat X.obj).obj K)

theorem singleMap_comp (X : P.FullSubcategory)
    {K L M : (isKFlatDModuleComplex X.obj).FullSubcategory} (φ : K ⟶ L) (ψ : L ⟶ M) :
    singleMap X (φ ≫ ψ) = singleMap X φ ≫ singleMap X ψ := by
  refine Subtype.ext ?_
  show KFlatTuple.ofHoms (fun _ : Fin 1 => (underlyingKFlat X.obj).map (φ ≫ ψ)) = _
  rw [(underlyingKFlat X.obj).map_comp]
  exact KFlatTuple.ofHoms_comp (fun _ : Fin 1 => (underlyingKFlat X.obj).map φ)
    fun _ => (underlyingKFlat X.obj).map ψ

/-- A complex of D-modules on `X` as a tuple of length one, as a functor.

See more: standard textbooks -/
def single (X : P.FullSubcategory) :
    (isKFlatDModuleComplex X.obj).FullSubcategory ⥤ DModuleTuple P where
  obj := singleObj X
  map := singleMap X
  map_id := singleMap_id X
  map_comp := singleMap_comp X

end DModuleTuple

end DerivedGeometry
