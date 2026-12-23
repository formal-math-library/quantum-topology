/-
The local algebra of a vertex algebra exists.
-/
import Canon.RepresentationTheory.GeometricLanglands.KacMoody.FreeField.Heisenberg
import Mathlib.Topology.Algebra.UniformRing

/-!
# Every vertex algebra has a local algebra

A local-algebra structure for a vertex algebra `A` on a complete algebra `U` is a family of modes in
`U` that satisfy the relations of `VertexAlgebra.LocalAlgebra`. Here an initial one is built. The
free algebra on the symbols `a_(n)` maps to every `U`, and gets the coarsest uniform structure for
which all these maps are uniformly continuous. Its completion is complete and separated, has a base
of open left ideals, and satisfies each relation that holds in every `U`.

* `ComplementaryLemmas.LocalAlgebra.exists_isInitial`: every vertex algebra has an initial local algebra.
-/

noncomputable section

universe u v

open Filter Topology UniformSpace VertexOperator

namespace ComplementaryLemmas.LocalAlgebra

variable {R : Type u} {V : Type v} [CommRing R] [AddCommGroup V] [Module R V]

/-- A local-algebra structure for `A`, together with the complete algebra that carries it. -/
structure Model (A : VertexAlgebra R V) : Type (max u v + 1) where
  /-- The complete algebra. -/
  carrier : Type (max u v)
  [ring : Ring carrier]
  [algebra : Algebra R carrier]
  [uniformSpace : UniformSpace carrier]
  [isUniformAddGroup : IsUniformAddGroup carrier]
  [isTopologicalRing : IsTopologicalRing carrier]
  [isLinearTopology : IsLinearTopology carrier carrier]
  [completeSpace : CompleteSpace carrier]
  [t2Space : T2Space carrier]
  /-- The modes. -/
  str : A.LocalAlgebra carrier

attribute [local instance] Model.ring Model.algebra Model.uniformSpace Model.isUniformAddGroup
  Model.isTopologicalRing Model.isLinearTopology Model.completeSpace Model.t2Space

/-- The free algebra on the symbols `a_(n)`, for `a` in the vertex algebra and `n` an integer. -/
def Symbols (_A : VertexAlgebra R V) : Type (max u v) :=
  FreeAlgebra R (V × ℤ)

variable (A : VertexAlgebra R V)

instance : Ring (Symbols A) :=
  inferInstanceAs (Ring (FreeAlgebra R (V × ℤ)))

instance : Algebra R (Symbols A) :=
  inferInstanceAs (Algebra R (FreeAlgebra R (V × ℤ)))

variable {A}

/-- The symbol `a_(n)`. -/
def symbol (a : V) (n : ℤ) : Symbols A :=
  FreeAlgebra.ι R (a, n)

/-- The map from the free algebra that sends each symbol to the mode that it stands for. -/
def Model.eval (M : Model A) : Symbols A →ₐ[R] M.carrier :=
  FreeAlgebra.lift R fun x => M.str.mode x.1 x.2

/-- A symbol goes to its mode. -/
theorem Model.eval_symbol (M : Model A) (a : V) (n : ℤ) :
    M.eval (symbol a n) = M.str.mode a n :=
  FreeAlgebra.lift_ι_apply _ _

/-- The coarsest uniform structure on the free algebra for which all maps to local algebras are
uniformly continuous. -/
instance : UniformSpace (Symbols A) :=
  ⨅ M : Model A, UniformSpace.comap M.eval inferInstance

instance : IsUniformAddGroup (Symbols A) :=
  isUniformAddGroup_iInf fun M => IsUniformAddGroup.comap M.eval

/-- The neighbourhoods of an element are given by those of its values in all local algebras. -/
theorem nhds_symbols (x : Symbols A) :
    𝓝 x = ⨅ M : Model A, Filter.comap M.eval (𝓝 (M.eval x)) := by
  refine (congrArg (fun t => @nhds _ t x) UniformSpace.toTopologicalSpace_iInf).trans ?_
  rw [nhds_iInf]
  exact iInf_congr fun M => nhds_induced _ _

/-- A family converges when all its values in local algebras converge. -/
theorem tendsto_symbols {ι : Type*} {l : Filter ι} {f : ι → Symbols A} {x : Symbols A} :
    Tendsto f l (𝓝 x) ↔ ∀ M : Model A, Tendsto (fun i => M.eval (f i)) l (𝓝 (M.eval x)) := by
  simp only [nhds_symbols, tendsto_iInf, tendsto_comap_iff, Function.comp_def]

/-- The maps to local algebras are continuous. -/
theorem Model.continuous_eval (M : Model A) : Continuous M.eval :=
  continuous_iff_continuousAt.2 fun _ => tendsto_symbols.1 tendsto_id M

instance : IsTopologicalRing (Symbols A) where
  continuous_mul := continuous_iff_continuousAt.2 fun p => tendsto_symbols.2 fun M => by
    simp only [map_mul]
    exact ((M.continuous_eval.tendsto _).comp (continuous_fst.tendsto p)).mul
      ((M.continuous_eval.tendsto _).comp (continuous_snd.tendsto p))

instance : UniformContinuousConstSMul R (Symbols A) :=
  have : ContinuousConstSMul R (Symbols A) :=
    ⟨fun r => by simpa only [Algebra.smul_def] using continuous_const_mul (algebraMap R _ r)⟩
  uniformContinuousConstSMul_of_continuousConstSMul _ _

instance : IsLinearTopology (Symbols A) (Symbols A) := by
  have h := HasBasis.iInf' fun M : Model A =>
    (IsLinearTopology.hasBasis_submodule M.carrier (M := M.carrier)).comap M.eval
  refine .mk_of_hasBasis _ (s := fun I : Set (Model A) × ∀ M : Model A, Ideal M.carrier =>
    ⨅ M ∈ I.1, Ideal.comap M.eval (I.2 M))
    (p := fun I => I.1.Finite ∧ ∀ M ∈ I.1, (I.2 M : Set M.carrier) ∈ 𝓝 (0 : M.carrier)) ?_
  rw [nhds_symbols]
  simp only [map_zero]
  convert h using 2
  simp

variable (A) in
/-- The completed algebra of the symbols `a_(n)`. -/
abbrev Completed : Type (max u v) :=
  Completion (Symbols A)

/-- Elements of the free algebra with the same values in all local algebras agree in the completed
algebra. -/
theorem coe_eq_coe {x y : Symbols A} (h : ∀ M : Model A, M.eval x = M.eval y) :
    (x : Completed A) = y := by
  refine (Completion.isDenseInducing_coe.isInducing.inseparable_iff.2 ?_).eq
  simp only [Inseparable, nhds_symbols, h]

/-- A left ideal of the free algebra gives one of the completed algebra, the closure of its
image. -/
def closureIdeal (I : Ideal (Symbols A)) : Ideal (Completed A) where
  __ := (I.toAddSubgroup.map (Completion.toCompl (α := Symbols A))).topologicalClosure
  smul_mem' x y hy := by
    refine map_mem_closure₂ continuous_mul (Completion.denseRange_coe x) hy ?_
    rintro _ ⟨a, rfl⟩ _ ⟨b, hb, rfl⟩
    exact ⟨a * b, I.mul_mem_left a hb, Completion.coe_mul a b⟩

instance : IsLinearTopology (Completed A) (Completed A) := by
  have h := (IsLinearTopology.hasBasis_submodule (Symbols A)
    (M := Symbols A)).hasBasis_of_isDenseInducing Completion.isDenseInducing_coe
  exact .mk_of_hasBasis _ (s := closureIdeal) (p := _) h

/-- A series of the free algebra has a sum in the completed algebra if it has one in all local
algebras. -/
theorem hasSum_coe {f : ℕ → Symbols A} {x : Symbols A}
    (h : ∀ M : Model A, HasSum (fun j => M.eval (f j)) (M.eval x)) :
    HasSum (fun j => (f j : Completed A)) x := by
  have h' : HasSum f x := tendsto_symbols.2 fun M => by
    simpa only [HasSum, map_sum] using h M
  exact h'.map (Completion.toCompl (α := Symbols A)) (Completion.continuous_coe _)

/-- The modes of the completed algebra. -/
def modes : V →ₗ[R] ℤ → Completed A where
  toFun a n := (symbol a n : Symbols A)
  map_add' a b := funext fun n => by
    rw [Pi.add_apply, ← Completion.coe_add]
    exact coe_eq_coe fun M => by simp [Model.eval_symbol]
  map_smul' r a := funext fun n => by
    rw [Pi.smul_apply, RingHom.id_apply, ← Completion.coe_smul]
    exact coe_eq_coe fun M => by simp [Model.eval_symbol]

/-- The modes are the images of the symbols. -/
theorem modes_apply (a : V) (n : ℤ) : modes a n = ((symbol a n : Symbols A) : Completed A) :=
  rfl

/-- For two elements of a vertex algebra only finitely many products `a_(j) b` with `j` at least zero
do not vanish. -/
theorem exists_ncoeff_eq_zero (a b : V) : ∃ N : ℕ, ∀ j : ℕ, N ≤ j → ((A.Y a)[[j]]) b = 0 := by
  refine ⟨(-(HahnSeries.order ((HahnModule.of R).symm (A.Y a b)))).toNat, fun j hj => ?_⟩
  apply ncoeff_eq_zero_of_lt_order
  omega

/-- The modes generate the image of the free algebra. -/
theorem coe_mem_adjoin_modes (x : Symbols A) :
    (x : Completed A) ∈ Algebra.adjoin R (⋃ a, Set.range (modes (A := A) a)) := by
  induction x using FreeAlgebra.induction with
  | grade0 r => exact Subalgebra.algebraMap_mem _ r
  | grade1 x => exact Algebra.subset_adjoin (Set.mem_iUnion.2 ⟨x.1, x.2, rfl⟩)
  | mul x y hx hy => exact (Completion.coe_mul (α := Symbols A) x y) ▸ mul_mem hx hy
  | add x y hx hy => exact (Completion.coe_add (α := Symbols A) x y) ▸ add_mem hx hy

/-- The local-algebra structure on the completed algebra. -/
def localAlgebra : A.LocalAlgebra (Completed A) where
  mode := modes
  tendsto_mode a := by
    have h : Tendsto (symbol a : ℤ → Symbols A) atTop (𝓝 0) := tendsto_symbols.2 fun M => by
      simpa only [Model.eval_symbol, map_zero] using M.str.tendsto_mode a
    exact ((Completion.continuous_coe _).tendsto 0).comp h
  mode_vacuum n := by
    have h : ((symbol A.vacuum n : Symbols A) : Completed A) =
        ((if n = -1 then 1 else 0 : Symbols A) : Completed A) := coe_eq_coe fun M => by
      rw [Model.eval_symbol, M.str.mode_vacuum]
      split_ifs <;> simp
    rw [modes_apply, h]
    split_ifs <;> rfl
  mode_translation a n := by
    rw [modes_apply, modes_apply, ← Completion.coe_smul]
    exact coe_eq_coe fun M => by simp [Model.eval_symbol, M.str.mode_translation]
  lie_mode a b m n := by
    obtain ⟨N, hN⟩ := exists_ncoeff_eq_zero (A := A) a b
    have h (U : Type (max u v)) [AddCommGroup U] [Module R U] (f : V →ₗ[R] ℤ → U) :
        ∑ᶠ j : ℕ, Ring.choose m j • f (((A.Y a)[[j]]) b) (m + n - j) =
          ∑ j ∈ Finset.range N, Ring.choose m j • f (((A.Y a)[[j]]) b) (m + n - j) := by
      refine finsum_eq_sum_of_support_subset _ fun j hj => ?_
      rw [Finset.coe_range, Set.mem_Iio]
      by_contra hN'
      exact hj (by simp [hN j (not_lt.1 hN')])
    rw [h]
    simp only [modes_apply]
    have h' : ((symbol a m * symbol b n - symbol b n * symbol a m : Symbols A) : Completed A) =
        ((∑ j ∈ Finset.range N, Ring.choose m j • symbol (((A.Y a)[[j]]) b) (m + n - j) :
          Symbols A) : Completed A) := coe_eq_coe fun M => by
      simp only [map_sub, map_mul, map_sum, map_zsmul, Model.eval_symbol, M.str.lie_mode, h]
    rw [Completion.coe_sub, Completion.coe_mul, Completion.coe_mul] at h'
    rw [h']
    exact (map_sum (Completion.toCompl (α := Symbols A)) _ _).trans
      (Finset.sum_congr rfl fun j _ => map_zsmul (Completion.toCompl (α := Symbols A)) _ _)
  mode_normalOrder a b n := by
    have h := hasSum_coe (A := A) (f := fun j : ℕ => symbol a (-1 - j) * symbol b (n + j) +
      symbol b (n - 1 - j) * symbol a j) (x := symbol (((A.Y a)[[-1]]) b) n) fun M => by
        simpa only [map_add, map_mul, Model.eval_symbol] using M.str.mode_normalOrder a b n
    simpa only [modes_apply, Completion.coe_add, Completion.coe_mul] using h
  dense := (Completion.denseRange_coe (α := Symbols A)).mono <|
    Set.range_subset_iff.2 coe_mem_adjoin_modes

/-- The image in a local algebra of an element of the completed algebra, as a continuous map of
algebras. -/
def Model.map (M : Model A) : Completed A →A[R] M.carrier where
  __ := Completion.extensionHom M.eval.toRingHom M.continuous_eval
  commutes' r := (Completion.extensionHom_coe M.eval.toRingHom M.continuous_eval _).trans
    (M.eval.commutes r)
  cont := Completion.continuous_extension

/-- The map to a local algebra keeps the modes. -/
theorem Model.map_modes (M : Model A) (a : V) (n : ℤ) : M.map (modes a n) = M.str.mode a n :=
  (Completion.extensionHom_coe M.eval.toRingHom M.continuous_eval _).trans (M.eval_symbol a n)

/-- The completed algebra is the initial local algebra. -/
theorem isInitial_localAlgebra : (localAlgebra (A := A)).IsInitial := by
  intro U' _ _ _ _ _ _ _ _ L'
  refine ⟨Model.map ⟨U', L'⟩, Model.map_modes ⟨U', L'⟩, fun g hg => ?_⟩
  refine ContinuousAlgHom.ext_on localAlgebra.dense fun x hx => ?_
  obtain ⟨a, n, rfl⟩ := Set.mem_iUnion.1 hx
  exact (hg a n).trans (Model.map_modes ⟨U', L'⟩ a n).symm

variable (A) in
/-- Every vertex algebra has an initial local algebra. -/
theorem exists_isInitial : ∃ (U : Type (max u v)) (_ : Ring U) (_ : Algebra R U)
    (_ : UniformSpace U) (_ : IsUniformAddGroup U) (_ : IsTopologicalRing U)
    (_ : IsLinearTopology U U) (_ : CompleteSpace U) (_ : T2Space U) (L : A.LocalAlgebra U),
    L.IsInitial :=
  ⟨Completed A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, localAlgebra, isInitial_localAlgebra⟩

end ComplementaryLemmas.LocalAlgebra
