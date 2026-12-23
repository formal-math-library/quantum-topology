/-
Khovanov's topological field theory and the bigraded Khovanov homology over a commutative ring.
-/
import Canon.BarNatan.Bracket
import Canon.BarNatan.KhovanovHomology
import Canon.Lemmas.BarNatan.KhovanovDetect

/-!
# Khovanov homology over a commutative ring

Khovanov's topological field theory `BarNatan.khovanovTQFT` on `Cob³/l(∅)` takes a cobordism to
a homomorphism of free abelian groups, a matrix of integers.  Reading these matrices in a
commutative ring `R` gives the field theory over `R`, with values in graded `R`-modules, and
with it the Khovanov complex and the bigraded Khovanov homology of an oriented link diagram
over `R`.

## Main definitions and results

* `BarNatan.khovanovTQFTOver R`: the field theory over `R`, with values in graded `R`-modules;
  with the degrees forgotten it is additive.
* `BarNatan.khovanovTQFTOver_int`: over the integers it is `khovanovTQFT`.
* `BarNatan.khovanovHomologyPartOver R D lo so i j`: the Khovanov homology `H^{i,j}(D)` over
  `R`, a submodule of the homology in degree `i` of the Khovanov complex of `D` over `R`.
* `BarNatan.Cob3l.map_mem_part_over_of_mem_homogeneous`: a homogeneous morphism of degree
  `d` raises the degrees by `d`.
-/

open CategoryTheory

namespace BarNatan

variable (R : Type) [CommRing R]

/-- The matrix over `R` of a morphism of `Cob³/l(∅)`: its entry at the states `S` and `S'` is the
coefficient of `S'` in the image of the basis vector of `S` under `BarNatan.khovanovTQFT`, an
integer, read in `R`. -/
noncomputable def Cob3l.khovanovMatrixOver {X Y : Cob3l 0} (f : X ⟶ Y) :
    Matrix (Finset X.smoothing.Loop) (Finset Y.smoothing.Loop) R :=
  Matrix.of fun S S' =>
    ((((khovanovTQFT ⋙ GradedModuleCatB.forget).map f).hom
      (Pi.single S 1 : Finset X.smoothing.Loop → ℤ) S' : ℤ) : R)

/-- The entries of the matrix over `R` are the integer matrix entries, read in `R`. -/
theorem Cob3l.khovanovMatrixOver_apply {O O' : Smoothing 0} (f : Cob3l.of O ⟶ Cob3l.of O')
    (S : Finset O.Loop) (S' : Finset O'.Loop) :
    Cob3l.khovanovMatrixOver R f S S' = (Cob3l.khovanovCoeff f S S' : R) :=
  rfl

/-- The coefficient of a state in the image of a combination of states under a homomorphism of
free abelian groups on states, in terms of the images of the basis vectors. -/
theorem Cob3l.apply_eq_sum_single {α β : Type} [Fintype α] [DecidableEq α]
    (L : (α → ℤ) →ₗ[ℤ] (β → ℤ)) (w : α → ℤ) (b : β) :
    L w b = ∑ a, w a * L (Pi.single a 1) b := by
  rw [LinearMap.pi_apply_eq_sum_univ L w, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Pi.smul_apply, smul_eq_mul]
  refine congrArg (fun v : α → ℤ => w a * L v b) ?_
  funext c
  rw [Pi.single_apply]
  exact if_congr eq_comm rfl rfl

/-- The matrix over `R` of an identity is the identity matrix. -/
theorem Cob3l.khovanovMatrixOver_id (X : Cob3l 0) :
    Cob3l.khovanovMatrixOver R (𝟙 X) = 1 := by
  ext S S'
  have h : ((khovanovTQFT ⋙ GradedModuleCatB.forget).map (𝟙 X)).hom
      (Pi.single S 1 : Finset X.smoothing.Loop → ℤ) S' =
      (Pi.single S 1 : Finset X.smoothing.Loop → ℤ) S' := by
    rw [CategoryTheory.Functor.map_id]
    rfl
  change ((((khovanovTQFT ⋙ GradedModuleCatB.forget).map (𝟙 X)).hom
      (Pi.single S 1 : Finset X.smoothing.Loop → ℤ) S' : ℤ) : R) = _
  rw [h, Matrix.one_apply, Pi.single_apply]
  split_ifs with h1 h2 h2
  · exact Int.cast_one
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · exact Int.cast_zero

/-- The matrices over `R` are functorial. -/
theorem Cob3l.khovanovMatrixOver_comp {X Y Z : Cob3l 0} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Cob3l.khovanovMatrixOver R (f ≫ g) =
      Cob3l.khovanovMatrixOver R f * Cob3l.khovanovMatrixOver R g := by
  ext S S''
  have h : ((khovanovTQFT ⋙ GradedModuleCatB.forget).map (f ≫ g)).hom
      (Pi.single S 1 : Finset X.smoothing.Loop → ℤ) S'' =
      ∑ S', ((khovanovTQFT ⋙ GradedModuleCatB.forget).map f).hom
          (Pi.single S 1 : Finset X.smoothing.Loop → ℤ) S' *
        ((khovanovTQFT ⋙ GradedModuleCatB.forget).map g).hom
          (Pi.single S' 1 : Finset Y.smoothing.Loop → ℤ) S'' := by
    rw [CategoryTheory.Functor.map_comp]
    exact Cob3l.apply_eq_sum_single
      ((khovanovTQFT ⋙ GradedModuleCatB.forget).map g).hom _ S''
  change ((((khovanovTQFT ⋙ GradedModuleCatB.forget).map (f ≫ g)).hom
      (Pi.single S 1 : Finset X.smoothing.Loop → ℤ) S'' : ℤ) : R) = _
  rw [h, Int.cast_sum, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun S' _ => Int.cast_mul _ _

/-- The matrix over `R` of a sum is the sum of the matrices. -/
theorem Cob3l.khovanovMatrixOver_add {X Y : Cob3l 0} (f g : X ⟶ Y) :
    Cob3l.khovanovMatrixOver R (f + g) =
      Cob3l.khovanovMatrixOver R f + Cob3l.khovanovMatrixOver R g := by
  ext S S'
  have h : ((khovanovTQFT ⋙ GradedModuleCatB.forget).map (f + g)).hom
      (Pi.single S 1 : Finset X.smoothing.Loop → ℤ) S' =
      ((khovanovTQFT ⋙ GradedModuleCatB.forget).map f).hom
          (Pi.single S 1 : Finset X.smoothing.Loop → ℤ) S' +
        ((khovanovTQFT ⋙ GradedModuleCatB.forget).map g).hom
          (Pi.single S 1 : Finset X.smoothing.Loop → ℤ) S' := by
    rw [Functor.map_add]
    rfl
  change ((((khovanovTQFT ⋙ GradedModuleCatB.forget).map (f + g)).hom
      (Pi.single S 1 : Finset X.smoothing.Loop → ℤ) S' : ℤ) : R) = _
  rw [h, Int.cast_add]
  rfl

/-! ### The grading -/

/-- The part of degree `j` of the free `R`-module on the states of a smoothing: the combinations
of the states `S` with `n - 2 |S| = j`, where `n` is the number of loops. -/
def Smoothing.statePartOver (O : Smoothing 0) (j : ℤ) : Submodule R (Finset O.Loop → R) where
  carrier := {v | ∀ S, v S ≠ 0 → O.stateDegree S = j}
  add_mem' := by
    intro v w hv hw S hS
    by_cases h : v S = 0
    · exact hw S (by simpa [h] using hS)
    · exact hv S h
  zero_mem' := fun S hS => absurd rfl hS
  smul_mem' := by
    intro n v hv S hS
    exact hv S fun h => hS (by simp [h])

/-- The free `R`-module on the states of a smoothing is the direct sum of its parts. -/
theorem Smoothing.isInternal_statePartOver (O : Smoothing 0) :
    DirectSum.IsInternal (O.statePartOver R) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun j => ?_) ?_
  · rw [Submodule.disjoint_def]
    intro v hv hv'
    have hle : ⨆ (k : ℤ) (_ : k ≠ j), O.statePartOver R k ≤
        { carrier := {w | ∀ S, w S ≠ 0 → O.stateDegree S ≠ j}
          add_mem' := by
            intro v w hv hw S hS
            by_cases h : v S = 0
            · exact hw S (by simpa [h] using hS)
            · exact hv S h
          zero_mem' := fun S hS => absurd rfl hS
          smul_mem' := by
            intro n v hv S hS
            exact hv S fun h => hS (by simp [h]) } :=
      iSup₂_le fun k hk w hw S hS => (hw S hS).trans_ne hk
    funext S
    by_contra hS
    exact hle hv' S hS (hv S hS)
  · rw [eq_top_iff]
    intro v _
    rw [← Finset.univ_sum_single v]
    refine Submodule.sum_mem _ fun S _ => Submodule.mem_iSup_of_mem (O.stateDegree S) ?_
    intro S' hS'
    by_cases h : S' = S
    · rw [h]
    · exact absurd (Pi.single_eq_of_ne h _) hS'

/-- **Khovanov's topological field theory over a commutative ring `R`**, a functor from
`Cob³/l(∅)` to graded `R`-modules.  A collection of `n` loops is sent to the `n`-th tensor power
over `R` of the free graded module on `v₊` of degree `1` and `v₋` of degree `-1`: the free
`R`-module on the states, the state `S` of the loops that carry `v₋` in degree `n - 2 |S|`.  A
cobordism acts by the matrix of integers that `BarNatan.khovanovTQFT` gives it, read in `R`. -/
noncomputable def khovanovTQFTOver :
    Cob3l 0 ⥤ InducedCategory (ModuleCat.{0} R) (GradedModuleCatB.carrier (R := R)) where
  obj X := GradedModuleCatB.mk (ModuleCat.of R (Finset X.smoothing.Loop → R))
    (X.smoothing.statePartOver R) (X.smoothing.isInternal_statePartOver R)
  map f := InducedCategory.homMk
    (ModuleCat.ofHom (Matrix.vecMulLinear (Cob3l.khovanovMatrixOver R f)))
  map_id X := InducedCategory.hom_ext
    ((congrArg (fun M => ModuleCat.ofHom (Matrix.vecMulLinear M))
      (Cob3l.khovanovMatrixOver_id R X)).trans
      (ModuleCat.hom_ext (LinearMap.ext fun v => Matrix.vecMul_one v)))
  map_comp f g := InducedCategory.hom_ext
    ((congrArg (fun M => ModuleCat.ofHom (Matrix.vecMulLinear M))
      (Cob3l.khovanovMatrixOver_comp R f g)).trans
      (ModuleCat.hom_ext (LinearMap.ext fun v => (Matrix.vecMul_vecMul v _ _).symm)))

/-- Khovanov's topological field theory over `R` with the degrees forgotten is additive. -/
instance khovanovTQFTOver_forget_additive :
    (khovanovTQFTOver R ⋙ inducedFunctor GradedModuleCatB.carrier).Additive where
  map_add {_ _ f g} :=
    (congrArg (fun M => ModuleCat.ofHom (Matrix.vecMulLinear M))
      (Cob3l.khovanovMatrixOver_add R f g)).trans
      (ModuleCat.hom_ext (LinearMap.ext fun v => Matrix.vecMul_add _ _ v))

/-- **The homomorphism of a morphism over `R`**, in terms of its integer matrix entries: the
coefficient of a state of the target in the image of a combination of states is the sum of the
coefficients of the combination, multiplied by the matrix entries read in `R`. -/
theorem Cob3l.khovanovTQFTOver_map_apply {O O' : Smoothing 0}
    (f : Cob3l.of O ⟶ Cob3l.of O') (w : Finset O.Loop → R) (S' : Finset O'.Loop) :
    ((khovanovTQFTOver R ⋙ GradedModuleCatB.forget).map f).hom w S' =
      ∑ S, w S * (Cob3l.khovanovCoeff f S S' : R) :=
  rfl

/-- A cobordism acts over `R` by its matrix of `Cobordism.khovanovEntry`, read in `R`. -/
theorem Cob3l.khovanovTQFTOver_map_homMk {O O' : Smoothing 0} (C : Cobordism O O')
    (w : Finset O.Loop → R) (S' : Finset O'.Loop) :
    ((khovanovTQFTOver R ⋙ GradedModuleCatB.forget).map (Cob3l.homMk C)).hom w S' =
      ∑ S, w S * (C.khovanovEntry S S' : R) := by
  rw [Cob3l.khovanovTQFTOver_map_apply]
  exact Finset.sum_congr rfl fun S _ => by rw [Cob3l.khovanovCoeff_homMk]

/-- **A homogeneous morphism raises the degrees over `R`.**  The homomorphism that Khovanov's
topological field theory over `R` makes of a homogeneous morphism of degree `d` of `Cob3l 0`
takes the part of degree `q` of the module of the source into the part of degree `q + d` of the
module of the target. -/
theorem Cob3l.map_mem_part_over_of_mem_homogeneous {O O' : Smoothing 0} {d : ℤ}
    {f : Cob3l.of O ⟶ Cob3l.of O'} (hf : f ∈ Cob3l.homogeneous O O' d) (q : ℤ)
    (w : Finset O.Loop → R) (hw : w ∈ ((khovanovTQFTOver R).obj (Cob3l.of O)).part q) :
    ((khovanovTQFTOver R ⋙ GradedModuleCatB.forget).map f).hom w ∈
      ((khovanovTQFTOver R).obj (Cob3l.of O')).part (q + d) := by
  intro S' hS'
  have hS'' : ∑ S, w S * (Cob3l.khovanovCoeff f S S' : R) ≠ 0 := hS'
  obtain ⟨S, -, hS⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS''
  have h1 : O.stateDegree S = q := hw S (left_ne_zero_of_mul hS)
  have h2 := Cob3l.stateDegree_eq_of_khovanovCoeff_ne_zero hf
    (S := S) (S' := S') fun h => right_ne_zero_of_mul hS (by rw [h, Int.cast_zero])
  exact h2.trans (congrArg (· + d) h1)

/-- **Over the integers, Khovanov's topological field theory over a ring is Khovanov's
topological field theory** `BarNatan.khovanovTQFT`. -/
theorem khovanovTQFTOver_int : khovanovTQFTOver ℤ = khovanovTQFT := by
  refine CategoryTheory.Functor.ext (fun X => rfl) fun X Y f => ?_
  have key : (khovanovTQFTOver ℤ).map f = khovanovTQFT.map f := by
    refine InducedCategory.hom_ext (ModuleCat.hom_ext (LinearMap.ext fun w => funext fun S' => ?_))
    refine ((Cob3l.apply_eq_sum_single
      ((khovanovTQFT ⋙ GradedModuleCatB.forget).map f).hom w S').trans ?_).symm
    exact Finset.sum_congr rfl fun S _ => congrArg (w S * ·) (Int.cast_id).symm
  exact key.trans ((Category.id_comp _).symm.trans
    (congrArg (𝟙 _ ≫ ·) (Category.comp_id _).symm))

/-! ### The Khovanov complex and the bigraded homology over `R` -/

/-- The complex of `R`-modules that Khovanov's topological field theory over `R` makes of a
formal complex `Ω` over `Cob³/l(∅)`; for the formal Khovanov complex of a link diagram `D`, the
Khovanov complex `C(D)` over `R`. -/
noncomputable def tqftComplexOver (Ω : Kom (Mat_ (Cob3l 0))) :
    CochainComplex (ModuleCat.{0} R) ℤ :=
  ((Mat_.lift (khovanovTQFTOver R ⋙ GradedModuleCatB.forget)).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj Ω.obj

/-- The chains of the complex over `R` of `Ω` in degree `i` that are homogeneous of degree `q`:
each component, in the graded module of a summand of the chain object of `Ω`, lies in the part
of degree `q`. -/
noncomputable def homogeneousChainsOver (Ω : Kom (Mat_ (Cob3l 0))) (i q : ℤ) :
    Submodule R ((tqftComplexOver R Ω).X i) :=
  ⨅ p : (Ω.obj.X i).ι, Submodule.comap
    (Limits.biproduct.π
      (fun p => (khovanovTQFTOver R ⋙ GradedModuleCatB.forget).obj ((Ω.obj.X i).X p)) p).hom
    (((khovanovTQFTOver R).obj ((Ω.obj.X i).X p)).part q)

/-- The classes, in the homology in degree `i` of the complex over `R` of `Ω`, of the cycles that
are homogeneous of degree `q`. -/
noncomputable def homologyPartOver (Ω : Kom (Mat_ (Cob3l 0))) (i q : ℤ) :
    Submodule R
      ((homology (khovanovTQFTOver R ⋙ inducedFunctor GradedModuleCatB.carrier) i).obj ⟨Ω⟩) :=
  ((homogeneousChainsOver R Ω i q).comap ((tqftComplexOver R Ω).iCycles i).hom).map
    ((tqftComplexOver R Ω).homologyπ i).hom

/-- **The Khovanov homology `H^{i,j}(D)` over a commutative ring `R`** of an oriented link
diagram `D`, a submodule of the homology in degree `i` of the Khovanov complex `C(D)` over `R`:
the classes of the cycles of degree `j`.  The chain module of `C(D)` in homological degree `i`
is the direct sum of the graded modules of the smoothings of height `i + n₋`, with all degrees
raised by `i + n₊ - n₋`, where `n₊` and `n₋` count the positive and the negative crossings of
`D`.  Over the integers this is `BarNatan.khovanovHomologyPart`. -/
noncomputable def khovanovHomologyPartOver (D : OrientedTangleDiagram [])
    (lo : LinearOrder D.Crossing) (so : LinearOrder D.State) (i j : ℤ) :
    Submodule R ((homology (khovanovTQFTOver R ⋙ inducedFunctor GradedModuleCatB.carrier) i).obj
      ⟨(toKob 0).obj (khovanovBracket D lo so)⟩) :=
  homologyPartOver R ((toKob 0).obj (khovanovBracket D lo so)) i
    (j - (i + D.numPositive - D.numNegative))

end BarNatan
