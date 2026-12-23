import Canon.AlgebraicGeometry.Brauer.Azumaya
import Canon.Lemmas.ComplementaryLemmas.ConnectingCocycle
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.Algebra.Azumaya.Matrix
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.MatrixAlgebra
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

universe u

open CategoryTheory Opposite TopologicalSpace TopCat.Presheaf
open scoped MatrixGroups TensorProduct

noncomputable section

namespace AlgebraicGeometry.Scheme

/-- Families of functions indexed by a type `κ` glue uniquely, coordinatewise. -/
theorem existsUnique_gluing_pi (X : Scheme.{u}) {κ : Type} {ι : Type u} (U : ι → X.Opens)
    (sf : ∀ i, κ → Γ(X, U i))
    (h : ∀ i j k, X.presheaf.map (Opens.infLELeft (U i) (U j)).op (sf i k) =
      X.presheaf.map (Opens.infLERight (U i) (U j)).op (sf j k)) :
    ∃! s : κ → Γ(X, iSup U), ∀ i k, X.presheaf.map (Opens.leSupr U i).op (s k) = sf i k := by
  have hk := fun k => X.sheaf.existsUnique_gluing U (fun i => sf i k) fun i j => h i j k
  choose s hs hu using hk
  exact ⟨s, fun i k => hs k i, fun t ht => funext fun k => hu k (t k) fun i => ht i k⟩

/-- A ring map commutes with scalar matrices. -/
theorem map_algebraMap_matrix (n : Type) [Fintype n] [DecidableEq n] {R S : Type*} [CommRing R]
    [CommRing S] (φ : R →+* S) (c : R) :
    (algebraMap R (Matrix n n R) c).map φ = algebraMap S (Matrix n n S) (φ c) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.algebraMap_matrix_apply]
  split_ifs <;> simp

/-- The Kronecker isomorphism `M_m(R) ⊗_R M_n(R) ≅ M_{m × n}(R)`. -/
def kroneckerEquiv (m n : Type) [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (R : Type*) [CommRing R] :
    Matrix m m R ⊗[R] Matrix n n R ≃ₐ[R] Matrix (m × n) (m × n) R :=
  (Matrix.kroneckerTMulAlgEquiv m n R R R R).trans
    (AlgEquiv.mapMatrix (Algebra.TensorProduct.lid R R))

/-- The Kronecker isomorphism is `a ⊗ b ↦ a ⊗ₖ b` entrywise. -/
theorem kroneckerEquiv_tmul_apply (m n : Type) [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] {R : Type*} [CommRing R] (a : Matrix m m R) (b : Matrix n n R)
    (i j : m × n) : kroneckerEquiv m n R (a ⊗ₜ b) i j = a i.1 j.1 * b i.2 j.2 := by
  simp [kroneckerEquiv, Matrix.kroneckerTMulAlgEquiv, Matrix.kroneckerTMul,
    Matrix.kroneckerMapBilinear,
    smul_eq_mul, mul_comm]

/-- The Kronecker isomorphism commutes with entrywise ring maps. -/
theorem kroneckerEquiv_map (m n : Type) [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a : Matrix m m R) (b : Matrix n n R) :
    (kroneckerEquiv m n R (a ⊗ₜ b)).map φ = kroneckerEquiv m n S (a.map φ ⊗ₜ b.map φ) := by
  ext i j
  simp only [Matrix.map_apply, kroneckerEquiv_tmul_apply, map_mul]

/-- The entry `(0, 0)` separates `E₀₁ E₁₀` from `E₁₀ E₀₁` over a nontrivial ring. -/
theorem single_mul_single_ne {R : Type*} [CommRing R] [Nontrivial R] :
    (Matrix.single 0 1 1 * Matrix.single 1 0 1 : Matrix (Fin 2) (Fin 2) R) ≠
      Matrix.single 1 0 1 * Matrix.single 0 1 1 := fun h => by
  have h00 := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply, Matrix.single_apply] at h00

/-- `Γ(Spec ℤ, ⊤)` is a nontrivial ring. -/
theorem nontrivial_specInt_top : Nontrivial Γ(Spec (CommRingCat.of ℤ), ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of ℤ)).commRingCatIsoToRingEquiv.symm.injective.nontrivial

/-- The structure sheaf `𝒪_X` as a sheaf of `𝒪_X`-modules (Mathlib's
`SheafOfModules.unit`). -/
def unitModule (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

/-- The zero `𝒪_X`-algebra: every ring of sections is the zero ring `PUnit`. -/
def zeroAlgebra (X : Scheme.{u}) : X.OAlgebra where
  sheaf := ⟨((Functor.const X.Opensᵒᵖ).obj (RingCat.of PUnit.{u + 1}) :
      TopCat.Presheaf RingCat.{u} X.toTopCat), by
    change TopCat.Presheaf.IsSheaf (X := X.toTopCat) _
    rw [isSheaf_iff_isSheafUniqueGluing]
    exact fun _ _ _ _ => ⟨PUnit.unit, fun _ => rfl, fun _ _ => rfl⟩⟩
  structureMap := ⟨{
    app := fun _ => RingCat.ofHom
      { toFun := fun _ => PUnit.unit
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    naturality := fun _ _ _ => rfl }⟩
  central _ _ _ := rfl

variable (X : Scheme.{u}) (n : Type) [Fintype n] [DecidableEq n]

/-- The presheaf of matrix rings `U ↦ M_n(Γ(U, 𝒪_X))`. -/
def matrixPresheaf : TopCat.Presheaf RingCat.{u} X.toTopCat where
  obj U := RingCat.of (Matrix n n (X.presheaf.obj U))
  map f := RingCat.ofHom (X.presheaf.map f).hom.mapMatrix
  map_id U := by
    ext1
    ext M i j
    simp
  map_comp f g := by
    ext1
    ext M i j
    simp

/-- `U ↦ M_n(Γ(U, 𝒪_X))` is a sheaf: matrices glue entrywise. -/
theorem matrixPresheaf_isSheaf : (matrixPresheaf X n).IsSheaf := by
  rw [isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hsf
  obtain ⟨s, hs, hu⟩ := existsUnique_gluing_pi X U (κ := n × n) (fun i k => sf i k.1 k.2)
    fun i j k => congrFun (congrFun (hsf i j) k.1) k.2
  refine ⟨Matrix.of fun a b => s (a, b), fun i => ?_, fun t ht => ?_⟩
  · exact Matrix.ext fun a b => hs i (a, b)
  · exact Matrix.ext fun a b => congrFun (hu (fun k => t k.1 k.2) fun i k =>
      congrFun (congrFun (ht i) k.1) k.2) (a, b)

/-- The matrix algebra `M_n(𝒪_X)` as an `𝒪_X`-algebra: scalar matrices are central. -/
def matrixAlgebra : X.OAlgebra where
  sheaf := ⟨matrixPresheaf X n, matrixPresheaf_isSheaf X n⟩
  structureMap := ⟨{
    app := fun U => RingCat.ofHom (algebraMap (X.presheaf.obj U) (Matrix n n (X.presheaf.obj U)))
    naturality := fun U V f => by
      ext1
      ext c
      exact (map_algebraMap_matrix n (X.presheaf.map f).hom c).symm }⟩
  central U c a := Algebra.commutes (R := Γ(X, U)) (A := Matrix n n Γ(X, U)) c a

/-- The free presheaf of `𝒪_X`-modules `U ↦ Γ(U, 𝒪_X)^n`. -/
def coordPresheaf : _root_.PresheafOfModules.{u} X.ringCatSheaf.obj where
  obj U := ModuleCat.of (X.ringCatSheaf.obj.obj U) (n → X.ringCatSheaf.obj.obj U)
  map {U V} f := ModuleCat.ofHom
      (Y := (ModuleCat.restrictScalars (X.ringCatSheaf.obj.map f).hom).obj
        (ModuleCat.of (X.ringCatSheaf.obj.obj V) (n → X.ringCatSheaf.obj.obj V)))
    { toFun := fun x k => X.presheaf.map f (x k)
      map_add' := fun x y => funext fun k => map_add _ _ _
      map_smul' := fun c x => funext fun k => map_mul _ _ _ }

/-- The free `𝒪_X`-module `𝒪_X^n`: sections glue coordinatewise. -/
def coordModule : X.Modules where
  val := coordPresheaf X n
  isSheaf := by
    change TopCat.Presheaf.IsSheaf (X := X.toTopCat) (coordPresheaf X n).presheaf
    rw [isSheaf_iff_isSheafUniqueGluing]
    intro ι U sf hsf
    obtain ⟨s, hs, hu⟩ := existsUnique_gluing_pi X U (κ := n) sf fun i j k => congrFun (hsf i j) k
    exact ⟨s, fun i => funext fun k => hs i k, fun t ht => hu t fun i k => congrFun (ht i) k⟩

/-- `M_n(𝒪_X) = End_{𝒪_X}(𝒪_X^n)`: a matrix acts on column vectors of functions, and on every open
this is Mathlib's `Matrix.toLinAlgEquiv'`. -/
def matrixEndomorphismAction : (matrixAlgebra X n).EndomorphismAction (coordModule X n) where
  act U :=
    { toRingHom := (Matrix.toLinAlgEquiv' : Matrix n n Γ(X, U) ≃ₐ[Γ(X, U)] _).toRingHom
      commutes' := fun c => (Matrix.toLinAlgEquiv' : Matrix n n Γ(X, U) ≃ₐ[Γ(X, U)] _).commutes c }
  act_res _ a x := funext fun k => RingHom.map_mulVec _ a x k
  bijective U := (Matrix.toLinAlgEquiv' : Matrix n n Γ(X, U) ≃ₐ[Γ(X, U)] _).bijective

/-- The sections of `M_n(𝒪_X)` over `U` are the matrix algebra `M_n(Γ(U, 𝒪_X))`. -/
def matrixSectionsEquiv (U : X.Opens) :
    (matrixAlgebra X n).sections U ≃ₐ[Γ(X, U)] Matrix n n Γ(X, U) :=
  AlgEquiv.ofRingEquiv (f := (RingEquiv.refl (Matrix n n Γ(X, U)) :
    (matrixAlgebra X n).sections U ≃+* Matrix n n Γ(X, U))) fun _ => rfl

/-- The Kronecker isomorphism `M_m(Γ(U)) ⊗ M_n(Γ(U)) ≅ M_{m × n}(Γ(U))` on sections. -/
def kroneckerSectionsEquiv (m : Type) [Fintype m] [DecidableEq m] (U : X.Opens) :
    (matrixAlgebra X m).sections U ⊗[Γ(X, U)] (matrixAlgebra X n).sections U ≃ₐ[Γ(X, U)]
      (matrixAlgebra X (m × n)).sections U :=
  (Algebra.TensorProduct.congr (matrixSectionsEquiv X m U) (matrixSectionsEquiv X n U)).trans
    ((kroneckerEquiv m n Γ(X, U)).trans (matrixSectionsEquiv X (m × n) U).symm)

/-- On sections, the Kronecker isomorphism sends `a ⊗ b` to the Kronecker product of the matrices
`a` and `b`. -/
theorem kroneckerSectionsEquiv_tmul (m : Type) [Fintype m] [DecidableEq m] (U : X.Opens)
    (a : (matrixAlgebra X m).sections U) (b : (matrixAlgebra X n).sections U) :
    kroneckerSectionsEquiv X n m U (a ⊗ₜ b) =
      kroneckerEquiv m n Γ(X, U) ((show Matrix m m Γ(X, U) from a) ⊗ₜ
        (show Matrix n n Γ(X, U) from b)) := by
  simp only [kroneckerSectionsEquiv, AlgEquiv.trans_apply, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul]
  rfl

/-- `M_m(𝒪_X) ⊗_{𝒪_X} M_n(𝒪_X) = M_{m × n}(𝒪_X)`, by the Kronecker product on every open. -/
def kroneckerTensorStructure (m : Type) [Fintype m] [DecidableEq m] :
    (matrixAlgebra X m).TensorStructure (matrixAlgebra X n) (matrixAlgebra X (m × n)) where
  inl U := (kroneckerSectionsEquiv X n m U).toAlgHom.comp Algebra.TensorProduct.includeLeft
  inr U := (kroneckerSectionsEquiv X n m U).toAlgHom.comp Algebra.TensorProduct.includeRight
  commute U a b := by
    refine Commute.map ?_ (kroneckerSectionsEquiv X n m U)
    show (a ⊗ₜ[Γ(X, U)] (1 : (matrixAlgebra X n).sections U)) * (1 ⊗ₜ b) = (1 ⊗ₜ b) * (a ⊗ₜ 1)
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  inl_res {U V} h a := by
    change (matrixAlgebra X (m × n)).res h (kroneckerSectionsEquiv X n m U (a ⊗ₜ 1)) =
      kroneckerSectionsEquiv X n m V ((matrixAlgebra X m).res h a ⊗ₜ 1)
    rw [kroneckerSectionsEquiv_tmul, kroneckerSectionsEquiv_tmul]
    exact (kroneckerEquiv_map m n _ _ _).trans (congrArg (kroneckerEquiv m n Γ(X, V))
      (congrArg (_ ⊗ₜ ·) (Matrix.map_one _ (map_zero _) (map_one _))))
  inr_res {U V} h b := by
    change (matrixAlgebra X (m × n)).res h (kroneckerSectionsEquiv X n m U (1 ⊗ₜ b)) =
      kroneckerSectionsEquiv X n m V (1 ⊗ₜ (matrixAlgebra X n).res h b)
    rw [kroneckerSectionsEquiv_tmul, kroneckerSectionsEquiv_tmul]
    exact (kroneckerEquiv_map m n _ _ _).trans (congrArg (kroneckerEquiv m n Γ(X, V))
      (congrArg (· ⊗ₜ _) (Matrix.map_one _ (map_zero _) (map_one _))))
  bijective U := by
    have h : Algebra.TensorProduct.lift
        ((kroneckerSectionsEquiv X n m U).toAlgHom.comp Algebra.TensorProduct.includeLeft)
        ((kroneckerSectionsEquiv X n m U).toAlgHom.comp Algebra.TensorProduct.includeRight)
        (fun a b => by
          refine Commute.map ?_ (kroneckerSectionsEquiv X n m U)
          show (a ⊗ₜ[Γ(X, U)] (1 : (matrixAlgebra X n).sections U)) * (1 ⊗ₜ b) =
            (1 ⊗ₜ b) * (a ⊗ₜ 1)
          simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]) =
        (kroneckerSectionsEquiv X n m U).toAlgHom :=
      Algebra.TensorProduct.ext' fun a b => (Algebra.TensorProduct.lift_tmul _ _ _ a b).trans <| by
        simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
          Algebra.TensorProduct.includeRight_apply, AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe,
          ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [h]
    exact (kroneckerSectionsEquiv X n m U).bijective

namespace OAlgebra

variable {X}

/-- `𝒪_X ⊗_{𝒪_X} 𝒜 = 𝒜` for every `𝒪_X`-algebra `𝒜`, by `c ⊗ a ↦ c · a`. -/
def unitTensor (A : X.OAlgebra) : (unit X).TensorStructure A A where
  inl U :=
    { toRingHom := (A.structureMap.hom.app (op U)).hom
      commutes' := fun _ => rfl }
  inr U := AlgHom.id _ _
  commute U a b := A.central U a b
  inl_res h a := (ConcreteCategory.congr_hom (A.structureMap.hom.naturality (homOfLE h).op) a).symm
  inr_res _ _ := rfl
  bijective U := by
    have h : Algebra.TensorProduct.lift (Algebra.ofId Γ(X, U) (A.sections U))
        (AlgHom.id Γ(X, U) (A.sections U)) (fun a b => Algebra.commutes a b) =
        (Algebra.TensorProduct.lid Γ(X, U) (A.sections U)).toAlgHom :=
      Algebra.TensorProduct.ext' fun a b =>
        (Algebra.TensorProduct.lift_tmul _ _ _ a b).trans (Algebra.smul_def a b).symm
    exact h ▸ (Algebra.TensorProduct.lid Γ(X, U) (A.sections U)).bijective

/-- `𝒜 ⊗_{𝒪_X} 𝒪_X = 𝒜` for every `𝒪_X`-algebra `𝒜`, by `a ⊗ c ↦ c · a`. -/
def tensorUnit (A : X.OAlgebra) : A.TensorStructure (unit X) A where
  inl U := AlgHom.id _ _
  inr U :=
    { toRingHom := (A.structureMap.hom.app (op U)).hom
      commutes' := fun _ => rfl }
  commute U a b := (A.central U b a).symm
  inl_res _ _ := rfl
  inr_res h b := (ConcreteCategory.congr_hom (A.structureMap.hom.naturality (homOfLE h).op) b).symm
  bijective U := by
    have h : Algebra.TensorProduct.lift (AlgHom.id Γ(X, U) (A.sections U))
        (Algebra.ofId Γ(X, U) (A.sections U)) (fun a b => (Algebra.commutes b a).symm) =
        (Algebra.TensorProduct.rid Γ(X, U) Γ(X, U) (A.sections U)).toAlgHom :=
      Algebra.TensorProduct.ext' fun a b =>
        (Algebra.TensorProduct.lift_tmul _ _ _ a b).trans
          ((Algebra.commutes b a).symm.trans (Algebra.smul_def b a).symm)
    exact h ▸ (Algebra.TensorProduct.rid Γ(X, U) Γ(X, U) (A.sections U)).bijective

/-- `𝒪_Xᵒᵖ = 𝒪_X`: the structure sheaf is commutative. -/
def unitOpStructure (X : Scheme.{u}) : (unit X).OpStructure (unit X) where
  iso U := AlgEquiv.toOpposite Γ(X, U) Γ(X, U)
  iso_res _ _ := rfl

end OAlgebra

/-- The `2 × 2` matrix algebra `M_2(𝒪_{Spec ℤ})` as an `𝒪_{Spec ℤ}`-algebra. -/
def m2Alg : (Spec (CommRingCat.of ℤ)).OAlgebra := matrixAlgebra _ (Fin 2)

/-- The sections of `M_2(𝒪_{Spec ℤ})` over `U` are the `2 × 2` matrices over `Γ(U, 𝒪)`. -/
theorem m2Alg_sections (U : (Spec (CommRingCat.of ℤ)).Opens) :
    m2Alg.sections U = Matrix (Fin 2) (Fin 2) Γ(Spec (CommRingCat.of ℤ), U) := rfl

/-- The restriction maps of `M_n(𝒪_X)` are entrywise restriction of functions. -/
theorem matrixAlgebra_res_apply {U V : X.Opens} (h : V ≤ U) (a : Matrix n n Γ(X, U)) :
    (matrixAlgebra X n).res h a = a.map (X.presheaf.map (homOfLE h).op) := rfl

/-- `M_n(𝒪_X)ᵒᵖ = M_n(𝒪_X)`: on every open, the transpose `M ↦ Mᵀ` is a `Γ(U, 𝒪_X)`-algebra
isomorphism `M_n(Γ(U, 𝒪_X)) ≅ M_n(Γ(U, 𝒪_X))ᵐᵒᵖ`, and transposing commutes with entrywise
restriction. -/
def matrixTransposeOpStructure : (matrixAlgebra X n).OpStructure (matrixAlgebra X n) where
  iso U := AlgEquiv.ofRingEquiv (f := (Matrix.transposeRingEquiv n Γ(X, U) :
      (matrixAlgebra X n).sections U ≃+* ((matrixAlgebra X n).sections U)ᵐᵒᵖ))
    fun c => (Matrix.transposeAlgEquiv (R := Γ(X, U)) (m := n) (α := Γ(X, U))).commutes c
  iso_res _ _ := rfl

/-- `M_2(𝒪_{Spec ℤ})ᵒᵖ = M_2(𝒪_{Spec ℤ})` through the transpose: a noncommutative `𝒪`-algebra
identified with its opposite. -/
def m2OpStructure : m2Alg.OpStructure m2Alg := matrixTransposeOpStructure _ _

/-- Some `𝒪_X`-algebra is not commutative: `E₀₁ E₁₀ ≠ E₁₀ E₀₁` in `M_2(𝒪_{Spec ℤ})`, built here
with its central structure map. -/
theorem exists_noncomm_oAlgebra :
    ∃ (A : (Spec (CommRingCat.of ℤ)).OAlgebra) (a b : A.sections ⊤), a * b ≠ b * a :=
  have := nontrivial_specInt_top
  ⟨{ sheaf := ⟨matrixPresheaf _ (Fin 2), matrixPresheaf_isSheaf _ _⟩
     structureMap := ⟨{
       app := fun U => RingCat.ofHom (algebraMap ((Spec (CommRingCat.of ℤ)).presheaf.obj U)
         (Matrix (Fin 2) (Fin 2) ((Spec (CommRingCat.of ℤ)).presheaf.obj U)))
       naturality := fun U V f => by
         ext1
         ext c
         exact (map_algebraMap_matrix (Fin 2)
           ((Spec (CommRingCat.of ℤ)).presheaf.map f).hom c).symm }⟩
     central := fun U c a => Algebra.commutes (R := Γ(Spec (CommRingCat.of ℤ), U))
       (A := Matrix (Fin 2) (Fin 2) Γ(Spec (CommRingCat.of ℤ), U)) c a },
    Matrix.single 0 1 1, Matrix.single 1 0 1, single_mul_single_ne⟩

namespace OAlgebra

/-- The structure map of `𝒪_X` as an `𝒪_X`-algebra is the identity. -/
theorem unit_algebraMap_apply (X : Scheme.{u}) (U : X.Opens) (c : Γ(X, U)) :
    algebraMap Γ(X, U) ((unit X).sections U) c = c := rfl

/-- `𝒪_X` is quasi-coherent: on `D(f) ⊆ U` affine, `Γ(D(f), 𝒪_X) = Γ(U, 𝒪_X)_f`. -/
theorem isQuasicoherent_unit (X : Scheme.{u}) : (unit X).IsQuasicoherent := by
  intro U f
  have hU := U.2.isLocalization_basicOpen f
  refine ⟨IsLocalization.map_units (M := Submonoid.powers f) Γ(X, X.basicOpen f)
    ⟨f, Submonoid.mem_powers f⟩, fun (y : Γ(X, X.basicOpen f)) => ?_, fun a ha => ?_⟩
  · obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj (Submonoid.powers f) y
    obtain ⟨n, hn⟩ := s.2
    dsimp only at h hn
    refine ⟨a, n, ?_⟩
    show algebraMap Γ(X, U) Γ(X, X.basicOpen f) a =
      algebraMap Γ(X, U) Γ(X, X.basicOpen f) (f ^ n) * y
    rw [hn, mul_comm, ← h]
  · change algebraMap Γ(X, U) Γ(X, X.basicOpen f) a = 0 at ha
    obtain ⟨⟨m, n, rfl⟩, hma⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers f) _ a).1 ha
    exact ⟨n, hma⟩

/-- `𝒪_X` is an Azumaya algebra on every scheme `X` (the class of `𝒪_X` is the unit of `BrAz X`). -/
theorem isAzumaya_unit (X : Scheme.{u}) : (unit X).IsAzumaya :=
  ⟨isQuasicoherent_unit X, fun U =>
    _root_.IsAzumaya.of_AlgEquiv Γ(X, U) Γ(X, U) ((unit X).sections U)
    (AlgEquiv.ofRingEquiv (f := (RingEquiv.refl Γ(X, U) : Γ(X, U) ≃+* (unit X).sections U))
      fun _ => rfl)⟩

end OAlgebra

/-- `M_n(𝒪_X)` is quasi-coherent: on `D(f) ⊆ U` affine, `M_n(Γ(D(f))) = M_n(Γ(U))_f` entrywise. -/
theorem isQuasicoherent_matrixAlgebra : (matrixAlgebra X n).IsQuasicoherent := by
  intro U f
  have hU := U.2.isLocalization_basicOpen f
  refine ⟨?_, fun y => ?_, fun a ha => ?_⟩
  · change IsUnit ((algebraMap Γ(X, U) (Matrix n n Γ(X, U)) f).map
      (algebraMap Γ(X, U) Γ(X, X.basicOpen f)))
    rw [map_algebraMap_matrix]
    exact (IsLocalization.map_units (M := Submonoid.powers f) Γ(X, X.basicOpen f)
      ⟨f, Submonoid.mem_powers f⟩).map _
  · obtain ⟨y, rfl⟩ : ∃ y' : Matrix n n Γ(X, X.basicOpen f), y' = y := ⟨y, rfl⟩
    obtain ⟨⟨_, m, rfl⟩, hb⟩ := IsLocalization.exist_integer_multiples_of_finite
      (Submonoid.powers f) fun p : n × n => (y : Matrix n n Γ(X, X.basicOpen f)) p.1 p.2
    have hb' : ∀ p : n × n, ∃ c : Γ(X, U), algebraMap Γ(X, U) Γ(X, X.basicOpen f) c =
        (f ^ m) • (y : Matrix n n Γ(X, X.basicOpen f)) p.1 p.2 := hb
    choose c hc using hb'
    refine ⟨Matrix.of fun i j => c (i, j), m, ?_⟩
    change (Matrix.of fun i j => c (i, j)).map (algebraMap Γ(X, U) Γ(X, X.basicOpen f)) =
      (algebraMap Γ(X, U) (Matrix n n Γ(X, U)) (f ^ m)).map
        (algebraMap Γ(X, U) Γ(X, X.basicOpen f)) * (y : Matrix n n Γ(X, X.basicOpen f))
    rw [map_algebraMap_matrix, ← Algebra.smul_def]
    ext i j
    rw [Matrix.map_apply, Matrix.of_apply, hc (i, j), Matrix.smul_apply, Algebra.smul_def,
      smul_eq_mul]
  · obtain ⟨a, rfl⟩ : ∃ a' : Matrix n n Γ(X, U), a' = a := ⟨a, rfl⟩
    change a.map (algebraMap Γ(X, U) Γ(X, X.basicOpen f)) = 0 at ha
    have hz : ∀ p : n × n, ∃ k : ℕ, f ^ k * a p.1 p.2 = 0 := fun p => by
      have := congrFun (congrFun ha p.1) p.2
      simp only [Matrix.map_apply, Matrix.zero_apply] at this
      obtain ⟨⟨_, k, rfl⟩, hk⟩ :=
        (IsLocalization.map_eq_zero_iff (Submonoid.powers f) _ (a p.1 p.2)).1 this
      exact ⟨k, hk⟩
    choose k hk using hz
    refine ⟨∑ p, k p, ?_⟩
    change algebraMap Γ(X, U) (Matrix n n Γ(X, U)) (f ^ ∑ p, k p) * a = 0
    rw [← Algebra.smul_def]
    ext i j
    rw [Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
      ← Finset.add_sum_erase _ k (Finset.mem_univ (i, j)), pow_add, mul_comm (f ^ k (i, j)),
      mul_assoc, hk (i, j), mul_zero]

/-- `M_n(𝒪_X)` is an Azumaya algebra for `n` nonempty. -/
theorem isAzumaya_matrixAlgebra [Nonempty n] : (matrixAlgebra X n).IsAzumaya :=
  ⟨isQuasicoherent_matrixAlgebra X n, fun U =>
    have : _root_.IsAzumaya Γ(X, U) (Matrix n n Γ(X, U)) := IsAzumaya.matrix _ _
    _root_.IsAzumaya.of_AlgEquiv Γ(X, U) (Matrix n n Γ(X, U)) ((matrixAlgebra X n).sections U)
      (AlgEquiv.ofRingEquiv (f := (RingEquiv.refl (Matrix n n Γ(X, U)) :
        Matrix n n Γ(X, U) ≃+* (matrixAlgebra X n).sections U)) fun _ => rfl)⟩

/-- `M_2(𝒪_{Spec ℤ})` is an Azumaya algebra. -/
theorem isAzumaya_m2Alg : m2Alg.IsAzumaya := isAzumaya_matrixAlgebra _ _

/-- Non-instance: an Azumaya algebra has nonzero sections on every affine open `U` with
`Γ(U, 𝒪_X) ≠ 0` (`𝒜_x ≠ 0`); in particular a zero algebra is not Azumaya. -/
theorem OAlgebra.nontrivial_sections_of_isAzumaya {A : X.OAlgebra} (hA : A.IsAzumaya)
    (U : X.affineOpens) [Nontrivial Γ(X, U)] : Nontrivial (A.sections U) :=
  have := hA.2 U
  (FaithfulSMul.algebraMap_injective Γ(X, U) (A.sections U)).nontrivial

/-- Test, the direction Mathlib supports: over `Spec k`, the global sections of an Azumaya
algebra form a central `Γ(Spec k, 𝒪)`-algebra (`Γ(Spec k, 𝒪) ≅ k`). -/
theorem OAlgebra.isCentral_sections_top_of_isAzumaya (k : Type u) [Field k]
    {A : (Spec (CommRingCat.of k)).OAlgebra} (hA : A.IsAzumaya) :
    Algebra.IsCentral Γ(Spec (CommRingCat.of k), ⊤) (A.sections ⊤) := by
  let _ : Field Γ(Spec (CommRingCat.of k), ⊤) := IsField.toField <|
    MulEquiv.isField (Field.toIsField k)
      (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.toMulEquiv
  haveI := hA.2 ⟨⊤, isAffineOpen_top _⟩
  haveI : Module.Free Γ(Spec (CommRingCat.of k), ⊤) (A.sections ⊤) :=
    Module.Free.of_divisionRing _ _
  exact Algebra.IsCentral.instIsAzumaya

/-- `M_2(𝒪_{Spec ℤ}) = End_{𝒪}(𝒪_{Spec ℤ}^2)`, the endomorphism algebra of the free module of
rank `2`. -/
def m2End : m2Alg.EndomorphismAction (coordModule (Spec (CommRingCat.of ℤ)) (Fin 2)) :=
  matrixEndomorphismAction _ _

/-- `𝒪_X = End_{𝒪_X}(𝒪_X)`: `Γ(U, 𝒪_X)` acting on itself by multiplication is the whole
endomorphism ring of the free module of rank one. -/
theorem OAlgebra.nonempty_endomorphismAction_unit (X : Scheme.{u}) :
    Nonempty ((OAlgebra.unit X).EndomorphismAction (unitModule X)) :=
  ⟨{ act := fun U => Algebra.ofId Γ(X, U) (Module.End Γ(X, U) Γ(unitModule X, U))
     act_res := fun h a x => by
       simp only
       exact Modules.map_smul _ _ _ _
     bijective := fun U => by
       change Function.Bijective (Algebra.ofId Γ(X, U) (Module.End Γ(X, U) Γ(X, U)))
       refine ⟨fun a b hab => ?_, fun φ => ⟨φ 1, LinearMap.ext fun x => ?_⟩⟩
       · simpa using LinearMap.congr_fun hab 1
       · rw [Algebra.ofId_apply, Module.algebraMap_end_apply, smul_eq_mul, mul_comm,
           ← smul_eq_mul, ← φ.map_smul, smul_eq_mul, mul_one] }⟩

/-- `𝒪_{Spec ℤ} = End(𝒪_{Spec ℤ})`. -/
theorem nonempty_endomorphismAction_specInt :
    Nonempty ((OAlgebra.unit (Spec (CommRingCat.of ℤ))).EndomorphismAction
      (unitModule (Spec (CommRingCat.of ℤ)))) :=
  OAlgebra.nonempty_endomorphismAction_unit _

/-- Second instance: `M_2(𝒪_{Spec ℤ})` acts on `𝒪²` as its endomorphism algebra. -/
theorem nonempty_endomorphismAction_m2 :
    Nonempty (m2Alg.EndomorphismAction (coordModule (Spec (CommRingCat.of ℤ)) (Fin 2))) :=
  ⟨m2End⟩

/-- Non-instance: the commutative `𝒪_{Spec ℤ}` is not `End(𝒪²)`, which is not commutative. -/
theorem isEmpty_endomorphismAction_unit_coordModule :
    IsEmpty ((OAlgebra.unit (Spec (CommRingCat.of ℤ))).EndomorphismAction
      (coordModule (Spec (CommRingCat.of ℤ)) (Fin 2))) := by
  refine ⟨fun φ => ?_⟩
  have := nontrivial_specInt_top
  let R := Γ(Spec (CommRingCat.of ℤ), ⊤)
  let e : Matrix (Fin 2) (Fin 2) R ≃ₐ[R] Module.End R (Fin 2 → R) := Matrix.toLinAlgEquiv'
  have hs := (φ.bijective ⟨⊤, isAffineOpen_top _⟩).2
  obtain ⟨a, ha⟩ := hs (e (Matrix.single 0 1 1))
  obtain ⟨b, hb⟩ := hs (e (Matrix.single 1 0 1))
  refine single_mul_single_ne (R := R) (e.injective ?_)
  rw [map_mul, map_mul, ← ha, ← hb]
  exact ((map_mul _ a b).symm.trans (congrArg _ (mul_comm (G := R) a b))).trans (map_mul _ b a)

/-- The genuine tensor product `M_2(𝒪) ⊗_{𝒪} M_2(𝒪) = M_4(𝒪)` on `Spec ℤ` (Kronecker product). -/
def m2Tensor : m2Alg.TensorStructure m2Alg (matrixAlgebra _ (Fin 2 × Fin 2)) :=
  kroneckerTensorStructure _ (Fin 2) (Fin 2)

/-- `𝒪_X ⊗_{𝒪_X} 𝒪_X = 𝒪_X`, by multiplication `Γ(U) ⊗_{Γ(U)} Γ(U) ≅ Γ(U)` (built here). -/
theorem OAlgebra.nonempty_tensorStructure_unit (X : Scheme.{u}) :
    Nonempty ((unit X).TensorStructure (unit X) (unit X)) :=
  ⟨{ inl := fun U =>
      { toRingHom := ((unit X).structureMap.hom.app (op U)).hom
        commutes' := fun _ => rfl }
     inr := fun U => AlgHom.id _ _
     commute := fun U a b => (unit X).central U a b
     inl_res := fun h a =>
       (ConcreteCategory.congr_hom ((unit X).structureMap.hom.naturality (homOfLE h).op) a).symm
     inr_res := fun _ _ => rfl
     bijective := fun U => by
       have h : Algebra.TensorProduct.lift (Algebra.ofId Γ(X, U) ((unit X).sections U))
           (AlgHom.id Γ(X, U) ((unit X).sections U)) (fun a b => Algebra.commutes a b) =
           (Algebra.TensorProduct.lid Γ(X, U) ((unit X).sections U)).toAlgHom :=
         Algebra.TensorProduct.ext' fun a b =>
           (Algebra.TensorProduct.lift_tmul _ _ _ a b).trans (Algebra.smul_def a b).symm
       exact h ▸ (Algebra.TensorProduct.lid Γ(X, U) ((unit X).sections U)).bijective }⟩

/-- `𝒪_{Spec ℤ} ⊗ 𝒪_{Spec ℤ} = 𝒪_{Spec ℤ}`. -/
theorem nonempty_tensorStructure_specInt :
    Nonempty ((OAlgebra.unit (Spec (CommRingCat.of ℤ))).TensorStructure
      (OAlgebra.unit _) (OAlgebra.unit _)) :=
  OAlgebra.nonempty_tensorStructure_unit _

/-- A module with zero sections over an affine open with nonzero functions is not locally free of
positive rank (its rank there is `0`). -/
theorem Modules.not_isLocallyFreeOfPosRank_of_subsingleton {X : Scheme.{u}} (E : X.Modules)
    (U : X.affineOpens) [Nontrivial Γ(X, U)] [Subsingleton Γ(E, U)] :
    ¬ E.IsLocallyFreeOfPosRank := by
  rintro ⟨h, -⟩
  obtain ⟨-, -, hf⟩ := h U
  exact zero_ne_one (hf.eq_of_smul_eq_smul (m₁ := (0 : Γ(X, U))) (m₂ := 1)
    fun _ => Subsingleton.elim _ _)

/-- `𝒪_X` is locally free of rank one: quasi-coherent (it is `free PUnit`) with free sections. -/
theorem Modules.isLocallyFreeOfPosRank_unitModule (X : Scheme.{u}) :
    (unitModule X).IsLocallyFreeOfPosRank := by
  refine ⟨fun U => ?_, ?_⟩
  · change Module.Finite Γ(X, U) Γ(X, U) ∧ Module.Projective Γ(X, U) Γ(X, U) ∧
      FaithfulSMul Γ(X, U) Γ(X, U)
    exact ⟨inferInstance, inferInstance, inferInstance⟩
  · exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
      (Limits.coproductUniqueIso fun _ : PUnit.{u + 1} => SheafOfModules.unit X.ringCatSheaf)
      (by
        change SheafOfModules.IsQuasicoherent (SheafOfModules.free (R := X.ringCatSheaf) PUnit)
        infer_instance)

/-- Similarity is symmetric. -/
theorem OAlgebra.Similar.symm {X : Scheme.{u}} {A A' : X.OAlgebra} (h : A.Similar A') :
    A'.Similar A := by
  obtain ⟨E, E', B, B', C, hE, hE', hB, hB', hC, hC'⟩ := h
  exact ⟨E', E, B', B, C, hE', hE, hB', hB, hC', hC⟩

/-- Reflexivity at `𝒪_X`: `𝒪_X ∼ 𝒪_X` (with `E = E' = 𝒪_X`). -/
theorem OAlgebra.similar_unit (X : Scheme.{u}) : (unit X).Similar (unit X) :=
  ⟨unitModule X, unitModule X, unit X, unit X, unit X,
    Modules.isLocallyFreeOfPosRank_unitModule X, Modules.isLocallyFreeOfPosRank_unitModule X,
    nonempty_endomorphismAction_unit X, nonempty_endomorphismAction_unit X,
    ⟨(unit X).unitTensor⟩, ⟨(unit X).unitTensor⟩⟩

/-- Non-instance: on `Spec ℤ` the zero algebra is not similar to `𝒪`. A common `𝒞` would be
`0 ⊗ End(E) = 0` and `𝒪 ⊗ End(E') ≅ End(E')`, which is nonzero because `E'(X)` is faithful
over `Γ(X, 𝒪) ≠ 0`. -/
theorem OAlgebra.not_similar_zeroAlgebra_unit :
    ¬ (zeroAlgebra (Spec (CommRingCat.of ℤ))).Similar (unit _) := by
  rintro ⟨E, E', B, B', C, -, hE', -, ⟨φ'⟩, ⟨t⟩, ⟨t'⟩⟩
  have hΓ := nontrivial_specInt_top
  let U : (Spec (CommRingCat.of ℤ)).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  have h0 : Subsingleton ((zeroAlgebra (Spec (CommRingCat.of ℤ))).sections ⊤) :=
    inferInstanceAs (Subsingleton PUnit)
  have hC : Subsingleton (C.sections ⊤) := subsingleton_of_zero_eq_one <| by
    rw [← map_zero (t.inl ⊤), ← map_one (t.inl ⊤),
      Subsingleton.elim (0 : (zeroAlgebra _).sections ⊤) 1]
  have hE'U : Nontrivial Γ(E', ⊤) := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact @Modules.not_isLocallyFreeOfPosRank_of_subsingleton _ E' U hΓ h hE'
  have hB' : Nontrivial (B'.sections ⊤) := (φ'.bijective U).2.nontrivial
  have hT : Nontrivial ((unit (Spec (CommRingCat.of ℤ))).sections ⊤ ⊗[Γ(Spec (CommRingCat.of ℤ), ⊤)]
      B'.sections ⊤) :=
    (Algebra.TensorProduct.lid Γ(Spec (CommRingCat.of ℤ), ⊤)
      (B'.sections ⊤)).symm.injective.nontrivial
  have hCn : Nontrivial (C.sections ⊤) := (t'.bijective U).1.nontrivial
  exact false_of_nontrivial_of_subsingleton (C.sections ⊤)

/-- `𝒜 ⊗ 𝒪_X ≅ 𝒞` gives `𝒞 ∼ 𝒜`. -/
theorem OAlgebra.similar_of_tensorStructure_unit {X : Scheme.{u}} {A C : X.OAlgebra}
    (t : A.TensorStructure (unit X) C) : C.Similar A :=
  ⟨unitModule X, unitModule X, unit X, unit X, C,
    Modules.isLocallyFreeOfPosRank_unitModule X, Modules.isLocallyFreeOfPosRank_unitModule X,
    nonempty_endomorphismAction_unit X, nonempty_endomorphismAction_unit X,
    ⟨C.tensorUnit⟩, ⟨t⟩⟩

/-- `𝒪_X` is the cyclic algebra of degree `1` over the trivial `X → X` (`σ = 1`, `x = 1`,
`a = 1`). -/
def OAlgebra.unitCyclicStructure (X : Scheme.{u}) :
    (unit X).CyclicStructure (𝟙 X) 1 (Category.comp_id _) 1 (one_pow 1) 1 where
  emb U := RingHom.id Γ(X, U)
  emb_app _ _ := rfl
  emb_res _ _ := rfl
  x := 1
  x_mul U ℓ := by
    simp only [map_one, one_mul, mul_one]
    change ℓ = (X.presheaf.map (𝟙 (op U))).hom ℓ
    simp only [CategoryTheory.Functor.map_id]
    rfl
  x_pow := by simp
  bijective U := Function.bijective_iff_has_inverse.2 ⟨fun c _ => c,
    fun ℓ => funext fun i => by fin_cases i; simp; rfl, fun c => by simp; rfl⟩

/-- `𝒪_{Spec ℤ}` as a cyclic algebra of degree `1` (a degenerate instance). -/
def cyclicStructureSpecInt :
    (OAlgebra.unit (Spec (CommRingCat.of ℤ))).CyclicStructure (𝟙 (Spec (CommRingCat.of ℤ))) 1
      (Category.comp_id _) 1 (one_pow 1) 1 :=
  OAlgebra.unitCyclicStructure _

/-- Non-instance: `𝒪_{Spec ℤ}` is not a cyclic algebra of degree `2` over the trivial `X → X`
(`σ = 1`, `a = 1`): `(ℓ₀, ℓ₁) ↦ ℓ₀ + ℓ₁ x` kills `(-x, 1)`, as `𝒪` has rank one, not two. -/
theorem OAlgebra.isEmpty_cyclicStructure_unit_two :
    IsEmpty ((unit (Spec (CommRingCat.of ℤ))).CyclicStructure (𝟙 (Spec (CommRingCat.of ℤ))) 1
      (Category.comp_id _) 2 (one_pow 2) 1) := by
  refine ⟨fun s => ?_⟩
  have : Nontrivial Γ(Spec (CommRingCat.of ℤ), (𝟙 (Spec (CommRingCat.of ℤ))) ⁻¹ᵁ ⊤) :=
    nontrivial_specInt_top
  let U : (Spec (CommRingCat.of ℤ)).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  let z : (unit (Spec (CommRingCat.of ℤ))).sections ⊤ := (unit _).res le_top s.x
  obtain ⟨w, hw⟩ : ∃ w : Γ(Spec (CommRingCat.of ℤ), (𝟙 (Spec (CommRingCat.of ℤ))) ⁻¹ᵁ ⊤),
      s.emb ⊤ w = z := ⟨z, s.emb_app ⊤ z⟩
  have key : (∑ i, s.emb ⊤ ((![-w, 1] : Fin 2 → Γ(Spec (CommRingCat.of ℤ),
      (𝟙 (Spec (CommRingCat.of ℤ))) ⁻¹ᵁ ⊤)) i) * z ^ (i : ℕ)) = 0 := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, map_one,
      pow_zero, pow_one, mul_one, one_mul, Fin.val_zero, Fin.val_one, hw, neg_add_cancel]
  have key0 : (∑ i, s.emb ⊤ ((0 : Fin 2 → Γ(Spec (CommRingCat.of ℤ),
      (𝟙 (Spec (CommRingCat.of ℤ))) ⁻¹ᵁ ⊤)) i) * z ^ (i : ℕ)) = 0 := by
    simp only [Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero]
  have h0 : (![-w, 1] : Fin 2 → Γ(Spec (CommRingCat.of ℤ),
      (𝟙 (Spec (CommRingCat.of ℤ))) ⁻¹ᵁ ⊤)) = 0 :=
    (s.bijective U).1 (a₁ := ![-w, 1]) (a₂ := 0) (key.trans key0.symm)
  have h1 := congrFun h0 1
  simp only [Matrix.cons_val_one, Pi.zero_apply] at h1
  exact one_ne_zero h1

/-- The zero algebra map into a subsingleton algebra. -/
def toZeroAlgHom (R S T : Type*) [CommSemiring R] [Semiring S] [Semiring T] [Algebra R S]
    [Algebra R T] [Subsingleton T] : S →ₐ[R] T where
  toFun _ := 0
  map_one' := Subsingleton.elim _ _
  map_mul' _ _ := Subsingleton.elim _ _
  map_zero' := rfl
  map_add' _ _ := Subsingleton.elim _ _
  commutes' _ := Subsingleton.elim _ _

/-- On the empty scheme any `𝒞` is `𝒜 ⊗ ℬ`: all sections are zero. -/
theorem OAlgebra.nonempty_tensorStructure_of_isEmpty {X : Scheme.{u}} [IsEmpty X]
    (A B C : X.OAlgebra) : Nonempty (A.TensorStructure B C) := by
  have hs : ∀ (D : X.OAlgebra) (U : X.Opens), Subsingleton (D.sections U) :=
    fun D U => Module.subsingleton Γ(X, U) _
  refine ⟨⟨fun U => toZeroAlgHom _ _ _, fun U => toZeroAlgHom _ _ _,
    fun _ _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _,
    fun _ _ => Subsingleton.elim _ _, fun U => ?_⟩⟩
  have := Module.subsingleton Γ(X, U) (A.sections U ⊗[Γ(X, U)] B.sections U)
  exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩

/-- `BrAz X` is inhabited, by the class of `𝒪_X`. -/
theorem azumayaBrauerGroup_nonempty (X : Scheme.{u}) : Nonempty X.AzumayaBrauerGroup :=
  ⟨Quot.mk _ ⟨OAlgebra.unit X, OAlgebra.isAzumaya_unit X⟩⟩

/-- `Spec ℤ` carries a noncommutative `𝒪`-algebra, `M_2(𝒪)`. -/
theorem nonempty_oAlgebra_specInt : Nonempty (Spec (CommRingCat.of ℤ)).OAlgebra := ⟨m2Alg⟩

namespace AzumayaBrauerGroup

/-- `[𝒪_X]` is the identity class. -/
theorem isOne_unit (X : Scheme.{u}) :
    IsOne (Quot.mk _ ⟨OAlgebra.unit X, OAlgebra.isAzumaya_unit X⟩ : X.AzumayaBrauerGroup) :=
  ⟨_, rfl, rfl⟩

/-- `[𝒪_X] · x = x`. -/
theorem isMul_one_left {X : Scheme.{u}} (x : X.AzumayaBrauerGroup) :
    IsMul (Quot.mk _ ⟨OAlgebra.unit X, OAlgebra.isAzumaya_unit X⟩) x x := by
  obtain ⟨A, rfl⟩ := Quot.exists_rep x
  exact ⟨_, A, A, rfl, rfl, rfl, ⟨A.1.unitTensor⟩⟩

/-- `x · [𝒪_X] = x`. -/
theorem isMul_one_right {X : Scheme.{u}} (x : X.AzumayaBrauerGroup) :
    IsMul x (Quot.mk _ ⟨OAlgebra.unit X, OAlgebra.isAzumaya_unit X⟩) x := by
  obtain ⟨A, rfl⟩ := Quot.exists_rep x
  exact ⟨A, _, A, rfl, rfl, rfl, ⟨A.1.tensorUnit⟩⟩

theorem mk_eq_of_tensorStructure_unit {X : Scheme.{u}} {A C : X.OAlgebra} (hA : A.IsAzumaya)
    (hC : C.IsAzumaya) (t : A.TensorStructure (OAlgebra.unit X) C) :
    (Quot.mk _ ⟨C, hC⟩ : X.AzumayaBrauerGroup) = Quot.mk _ ⟨A, hA⟩ :=
  Quot.sound (OAlgebra.similar_of_tensorStructure_unit t)

/-- `[𝒪_X]⁻¹ = [𝒪_X]`: `𝒪_X` is its own opposite. -/
theorem isInv_one (X : Scheme.{u}) :
    IsInv (Quot.mk _ ⟨OAlgebra.unit X, OAlgebra.isAzumaya_unit X⟩ : X.AzumayaBrauerGroup)
      (Quot.mk _ ⟨OAlgebra.unit X, OAlgebra.isAzumaya_unit X⟩) :=
  ⟨_, _, rfl, rfl, ⟨OAlgebra.unitOpStructure X⟩⟩

/-- `[M_2(𝒪)]⁻¹ = [M_2(𝒪)]` on `Spec ℤ`: the transpose identifies `M_2(𝒪)` with its opposite. -/
theorem isInv_m2 :
    IsInv (Quot.mk _ ⟨m2Alg, isAzumaya_m2Alg⟩ : (Spec (CommRingCat.of ℤ)).AzumayaBrauerGroup)
      (Quot.mk _ ⟨m2Alg, isAzumaya_m2Alg⟩) :=
  ⟨_, _, rfl, rfl, ⟨m2OpStructure⟩⟩

/-- `[M_2(𝒪)] · [M_2(𝒪)] = [M_4(𝒪)]` on `Spec ℤ`, through the Kronecker model. -/
theorem isMul_m2_m2_m4 :
    IsMul (Quot.mk _ ⟨m2Alg, isAzumaya_m2Alg⟩ : (Spec (CommRingCat.of ℤ)).AzumayaBrauerGroup)
      (Quot.mk _ ⟨m2Alg, isAzumaya_m2Alg⟩)
      (Quot.mk _ ⟨matrixAlgebra _ (Fin 2 × Fin 2), isAzumaya_matrixAlgebra _ _⟩) :=
  ⟨_, _, _, rfl, rfl, rfl, ⟨m2Tensor⟩⟩

/-- `BrAz ∅` is a single point. -/
theorem subsingleton_of_isEmpty {X : Scheme.{u}} [IsEmpty X] :
    Subsingleton X.AzumayaBrauerGroup := by
  have key : ∀ y : X.AzumayaBrauerGroup,
      y = Quot.mk _ ⟨OAlgebra.unit X, OAlgebra.isAzumaya_unit X⟩ := fun y => by
    obtain ⟨A, rfl⟩ := Quot.exists_rep y
    exact Quot.sound ⟨unitModule X, unitModule X, OAlgebra.unit X, OAlgebra.unit X, A.1,
      Modules.isLocallyFreeOfPosRank_unitModule X, Modules.isLocallyFreeOfPosRank_unitModule X,
      OAlgebra.nonempty_endomorphismAction_unit X, OAlgebra.nonempty_endomorphismAction_unit X,
      ⟨A.1.tensorUnit⟩, OAlgebra.nonempty_tensorStructure_of_isEmpty _ _ _⟩
  exact ⟨fun a b => (key a).trans (key b).symm⟩

end AzumayaBrauerGroup

end AlgebraicGeometry.Scheme

namespace groupCohomology

/-- `ℂ/ℝ` is a Galois extension. -/
theorem isGalois_real_complex : IsGalois ℝ ℂ :=
  have : Algebra.IsQuadraticExtension ℝ ℂ := ⟨Complex.finrank_real_complex⟩
  inferInstance

attribute [local instance] isGalois_real_complex

/-- An `ℝ`-algebra automorphism of `ℂ` is the identity or complex conjugation. -/
theorem complex_algEquiv_eq_one_or_conjAe (σ : ℂ ≃ₐ[ℝ] ℂ) : σ = 1 ∨ σ = Complex.conjAe :=
  (Complex.real_algHom_eq_id_or_conj σ.toAlgHom).imp
    (fun h => AlgEquiv.ext fun z => AlgHom.congr_fun h z)
    (fun h => AlgEquiv.ext fun z => AlgHom.congr_fun h z)

/-- Complex conjugation is not the identity. -/
theorem conjAe_ne_one : Complex.conjAe ≠ 1 := fun h => by
  have := congrArg (fun σ : ℂ ≃ₐ[ℝ] ℂ => (σ Complex.I).im) h
  norm_num at this

/-- Complex conjugation is an involution. -/
theorem conjAe_mul_conjAe : Complex.conjAe * Complex.conjAe = 1 :=
  AlgEquiv.ext fun z => Complex.conj_conj z

/-- The matrix `J = !![0, -1; 1, 0]` in `GL_2(ℂ)`, with inverse `-J`. -/
def quatJ : GL (Fin 2) ℂ :=
  ⟨!![0, -1; 1, 0], !![0, 1; -1, 0], by simp [Matrix.one_fin_two],
    by simp [Matrix.one_fin_two]⟩

/-- The identity automorphism fixes every invertible matrix. -/
theorem map_one_algEquiv {k K : Type*} [Field k] [Field K] [Algebra k K] (r : ℕ)
    (g : GL (Fin r) K) :
    Matrix.GeneralLinearGroup.map (1 : K ≃ₐ[k] K).toRingEquiv.toRingHom g = g :=
  Matrix.GeneralLinearGroup.ext fun i j => by simp [Matrix.GeneralLinearGroup.map_apply]

/-- `J` has real entries, so complex conjugation fixes it. -/
theorem map_conjAe_quatJ :
    Matrix.GeneralLinearGroup.map Complex.conjAe.toRingEquiv.toRingHom quatJ = quatJ :=
  Matrix.GeneralLinearGroup.ext fun i j => by
    fin_cases i <;> fin_cases j <;> simp [quatJ, Matrix.GeneralLinearGroup.map_apply]

/-- The trivial `PGL_r`-cochain has the trivial connecting `2`-cochain (lift `f̃ = 1`). -/
theorem isPGLConnectingCocycle_one (k K : Type*) [Field k] [Field K]
    [Algebra k K] [IsGalois k K] (r : ℕ) [NeZero r] :
    IsPGLConnectingCocycle (k := k) (K := K) r 1 1 :=
  ⟨1, IsLocallyConstant.const 1, fun σ => by simp, fun σ τ => by simp⟩

open Classical in
/-- Test (Hamilton's quaternions): over `Gal(ℂ/ℝ)` the `PGL_2`-cochain `σ ↦ [J]` for `σ ≠ 1`,
`J = !![0, -1; 1, 0]`, has connecting cochain `c(σ, σ) = J σ(J) = J² = -1` for `σ` complex
conjugation and `c = 1` elsewhere, through the lift `f̃(σ) = J`. -/
theorem isPGLConnectingCocycle_quaternion :
    IsPGLConnectingCocycle (k := ℝ) (K := ℂ) 2
      (fun σ => if σ = 1 then 1 else Matrix.ProjGenLinGroup.mk quatJ)
      (fun p => if p.1 ≠ 1 ∧ p.2 ≠ 1 then -1 else 1) := by
  refine ⟨fun σ => if σ = 1 then 1 else quatJ, IsLocallyConstant.of_discrete _, fun σ => ?_,
    fun σ τ => ?_⟩
  · dsimp only
    split_ifs <;> simp
  · rcases complex_algEquiv_eq_one_or_conjAe σ with rfl | rfl <;>
      rcases complex_algEquiv_eq_one_or_conjAe τ with rfl | rfl
    · simp only [map_one_algEquiv]
      simp
    · simp only [map_one_algEquiv]
      simp [conjAe_ne_one]
    · simp [conjAe_ne_one]
    · simp only [conjAe_ne_one, conjAe_mul_conjAe, map_conjAe_quatJ, if_true, if_false,
        ne_eq, not_false_eq_true, and_self, inv_one, mul_one]
      refine Matrix.GeneralLinearGroup.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp [quatJ, Matrix.mul_apply, Fin.sum_univ_two]

open Classical in
/-- Non-instance (the σ-twist): the same `PGL_2`-cochain `σ ↦ [J]` over `Gal(ℂ/ℝ)` does not have the
trivial connecting cochain. A lift has `f̃(1) = 1` and `f̃(σ) = λJ`, so
`c(σ, σ) = λJ · σ(λJ) = -|λ|² ≠ 1`; without the twist `λ = i` would give `1`. -/
theorem not_isPGLConnectingCocycle_quaternion_one :
    ¬ IsPGLConnectingCocycle (k := ℝ) (K := ℂ) 2
      (fun σ => if σ = 1 then 1 else Matrix.ProjGenLinGroup.mk quatJ) 1 := by
  rintro ⟨g, -, hg, hc⟩
  have h1 : g 1 = 1 := by
    have := hc 1 1
    simp only [mul_one, map_one_algEquiv, mul_inv_cancel_right, Pi.one_apply, map_one] at this
    exact this.symm
  obtain ⟨u, hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.1
    ((hg Complex.conjAe).trans (if_neg conjAe_ne_one)).symm
  have h := hc Complex.conjAe Complex.conjAe
  rw [conjAe_mul_conjAe, h1, inv_one, mul_one, ← hu, Pi.one_apply, map_one] at h
  have h00 := congrArg (fun M : GL (Fin 2) ℂ => ((M : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re) h
  simp [quatJ, Matrix.mul_apply, Fin.sum_univ_two] at h00
  nlinarith [Complex.normSq_nonneg (u : ℂ), Complex.normSq_apply (u : ℂ)]

/-! ### Continuity, and the map on cohomology -/

section Continuous

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsGalois k K] {r : ℕ} [NeZero r]
  {f : (K ≃ₐ[k] K) → PGL(r, K)} {c c' : (K ≃ₐ[k] K) × (K ≃ₐ[k] K) → Kˣ}

/-- Both cochains are continuous. Catches a lift that is not asked to be continuous. -/
theorem isLocallyConstant_of_isPGLConnectingCocycle (h : IsPGLConnectingCocycle r f c) :
    IsLocallyConstant f ∧ IsLocallyConstant c := by
  obtain ⟨g, hg, hf, hc⟩ := h
  obtain rfl : (fun σ => Matrix.ProjGenLinGroup.mk (g σ)) = f := funext hf
  exact ⟨hg.comp _, ComplementaryLemmas.ConnectingCocycle.isLocallyConstant_of_lift hg hc⟩

/-- `f` is a 1-cocycle: `f(στ) = f(σ) σ(f(τ))`, where `σ` acts on `f(τ)` through a matrix `B`. -/
theorem map_mul_of_isPGLConnectingCocycle (h : IsPGLConnectingCocycle r f c) (σ τ : K ≃ₐ[k] K)
    (B : GL (Fin r) K) (hB : Matrix.ProjGenLinGroup.mk B = f τ) :
    f (σ * τ) = f σ * Matrix.ProjGenLinGroup.mk
      (Matrix.GeneralLinearGroup.map σ.toRingEquiv.toRingHom B) := by
  obtain ⟨g, -, hf, hc⟩ := h
  obtain ⟨u, rfl⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.1 ((hf τ).trans hB.symm)
  have h1 := congrArg Matrix.ProjGenLinGroup.mk (hc σ τ)
  rw [Matrix.ProjGenLinGroup.mk_scalar, map_mul, map_mul, map_inv, hf, hf,
    eq_comm, mul_inv_eq_one] at h1
  rw [map_mul, map_mul, ComplementaryLemmas.ConnectingCocycle.map_scalar,
    Matrix.ProjGenLinGroup.mk_scalar, mul_one, h1]

/-- `c` is a 2-cocycle: `c(σ, τ) c(στ, ρ) = σ(c(τ, ρ)) c(σ, τρ)`. -/
theorem mul_mul_of_isPGLConnectingCocycle (h : IsPGLConnectingCocycle r f c) (σ τ ρ : K ≃ₐ[k] K) :
    c (σ, τ) * c (σ * τ, ρ) = Units.map (σ : K →* K) (c (τ, ρ)) * c (σ, τ * ρ) := by
  obtain ⟨g, -, -, hc⟩ := h
  exact ComplementaryLemmas.ConnectingCocycle.cocycle_rule hc σ τ ρ

/-- Every continuous 1-cocycle `f` has a connecting 2-cocycle. -/
theorem exists_isPGLConnectingCocycle (hf : IsLocallyConstant f)
    (hmul : ∀ (σ τ : K ≃ₐ[k] K) (B : GL (Fin r) K), Matrix.ProjGenLinGroup.mk B = f τ →
      f (σ * τ) = f σ * Matrix.ProjGenLinGroup.mk
        (Matrix.GeneralLinearGroup.map σ.toRingEquiv.toRingHom B)) :
    ∃ c, IsPGLConnectingCocycle r f c := by
  obtain ⟨g, hg, hgf⟩ := ComplementaryLemmas.ConnectingCocycle.exists_isLocallyConstant_lift hf
  obtain ⟨c, hc⟩ := ComplementaryLemmas.ConnectingCocycle.exists_of_isCocycle (g := g) fun σ τ => by
    rw [map_mul, hgf, hgf, hmul σ τ (g τ) (hgf τ)]
  exact ⟨c, g, hg, hgf, hc⟩

/-- The class of `c` in `H²` is determined by `f`: two connecting cocycles of `f` differ by the
coboundary of a continuous cochain. -/
theorem exists_coboundary_of_isPGLConnectingCocycle (h : IsPGLConnectingCocycle r f c)
    (h' : IsPGLConnectingCocycle r f c') :
    ∃ u : (K ≃ₐ[k] K) → Kˣ, IsLocallyConstant u ∧
      ∀ σ τ, c' (σ, τ) = c (σ, τ) * (u σ * Units.map (σ : K →* K) (u τ) * (u (σ * τ))⁻¹) := by
  obtain ⟨g, hg, hf, hc⟩ := h
  obtain ⟨g', hg', hf', hc'⟩ := h'
  obtain ⟨u, hu, hcu⟩ := ComplementaryLemmas.ConnectingCocycle.exists_coboundary_of_lifts
    (fun σ => (hf σ).trans (hf' σ).symm) hc hc'
  exact ⟨u, hu hg hg', hcu⟩

/-- The class of `c` only depends on the class of `f` in `H¹`: the cohomologous cocycle
`σ ↦ A⁻¹ f(σ) σ(A)` has the same connecting cocycle. -/
theorem isPGLConnectingCocycle_conj (h : IsPGLConnectingCocycle r f c) (A : GL (Fin r) K) :
    IsPGLConnectingCocycle r (fun σ => (Matrix.ProjGenLinGroup.mk A)⁻¹ * f σ *
      Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map σ.toRingEquiv.toRingHom A)) c := by
  obtain ⟨g, hg, hf, hc⟩ := h
  refine ⟨fun σ => A⁻¹ * g σ * Matrix.GeneralLinearGroup.map σ.toRingEquiv.toRingHom A, ?_,
    fun σ => by simp [hf], fun σ τ => ?_⟩
  · exact ((IsLocallyConstant.const A⁻¹).mul hg).mul
      (ComplementaryLemmas.ConnectingCocycle.isLocallyConstant_map A)
  · have hs := ComplementaryLemmas.ConnectingCocycle.scalar_mul_comm (c (σ, τ)) A
    beta_reduce
    rw [ComplementaryLemmas.ConnectingCocycle.map_mul_apply, map_mul, map_mul, map_inv]
    calc Matrix.GeneralLinearGroup.scalar (Fin r) (c (σ, τ))
        = A⁻¹ * (A * Matrix.GeneralLinearGroup.scalar (Fin r) (c (σ, τ))) := by group
      _ = A⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin r) (c (σ, τ)) * A := by
        rw [← hs, mul_assoc]
      _ = _ := by rw [hc]; group

end Continuous

end groupCohomology

