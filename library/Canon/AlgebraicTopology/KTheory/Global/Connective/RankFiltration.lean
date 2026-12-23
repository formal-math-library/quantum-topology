import Canon.AlgebraicTopology.KTheory.Global.Connective
import Canon.AlgebraicTopology.KTheory.Global.Connective.Subspectrum
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# The rank filtration of `ku`

A point of `ku` has rank at most `m` when its subspaces have total dimension at most `m`. These
points form subspectra, the ranks multiply under the product, and the points of rank at most one
form an ultra-commutative ring spectrum over which every step of the filtration is a module.
-/

open CategoryTheory
open scoped OnePoint Matrix

noncomputable section

namespace GlobalKTheory

/-- The total dimension of a configuration: the dimension of the sum of its orthogonal members. -/
def totalDim {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] {A : Type*} {a₀ : A}
    (E : OrthogonalConfiguration U A a₀) : ℕ :=
  Module.finrank ℂ ↥(⨆ a, E.space a)

/-- An orthogonal matrix does not raise the total dimension. -/
theorem totalDim_levelAct_le {n : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ) (E : Level n) :
    totalDim (levelAct A E) ≤ totalDim E := by
  have := E.finiteDimensional_iSup
  have := Module.Finite.map (⨆ a, E.space a) (Fock.act A.1).toLinearMap
  refine (Submodule.finrank_mono (t := (⨆ a, E.space a).map (Fock.act A.1).toLinearMap)
    (iSup_le fun b => Submodule.map_mono (le_iSup E.space (pullLabel A b)))).trans ?_
  exact Submodule.finrank_map_le _ _

/-- The dimension of a product of subspaces is at most the product of the dimensions. -/
theorem finrank_subspaceProduct_le {n m k : ℕ} (h : n + m = k) (S : Submodule ℂ (Fock n))
    (T : Submodule ℂ (Fock m)) [FiniteDimensional ℂ S] [FiniteDimensional ℂ T] :
    Module.finrank ℂ ↥(subspaceProduct h S T) ≤ Module.finrank ℂ S * Module.finrank ℂ T := by
  classical
  set b := Module.finBasis ℂ S
  set c := Module.finBasis ℂ T
  set v : Fin (Module.finrank ℂ S) × Fin (Module.finrank ℂ T) → Fock k :=
    fun x => Fock.mulMap h (b x.1 : Fock n) (c x.2 : Fock m)
  have hle : subspaceProduct h S T ≤ Submodule.span ℂ (Set.range v) := fun z hz => by
    refine subspaceProduct_induction h (C := fun z => z ∈ Submodule.span ℂ (Set.range v))
      (fun x hx y hy => ?_) (fun u w hu hw => Submodule.add_mem _ hu hw) hz
    have hx' := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
    have hy' := congrArg Subtype.val (c.sum_repr ⟨y, hy⟩)
    simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul] at hx' hy'
    rw [← hx', ← hy']
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(j, i), rfl⟩))
  have := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  refine (Submodule.finrank_mono hle).trans ((finrank_range_le_card v).trans_eq ?_)
  simp

/-- The total dimension is submultiplicative. -/
theorem totalDim_levelMul_le {n m k : ℕ} (h : n + m = k) (E : Level n) (F : Level m) :
    totalDim (levelMul h E F) ≤ totalDim E * totalDim F := by
  have := E.finiteDimensional_iSup
  have := F.finiteDimensional_iSup
  have := finiteDimensional_subspaceProduct h E.finiteDimensional_iSup F.finiteDimensional_iSup
  refine (Submodule.finrank_mono (t := subspaceProduct h (⨆ a, E.space a) (⨆ b, F.space b))
    (iSup_le fun b => ?_)).trans (finrank_subspaceProduct_le h _ _)
  exact mul_le_mul' (Submodule.map_mono (le_iSup E.space _))
    (Submodule.map_mono (le_iSup F.space _))

/-- A unit point has total dimension at most one. -/
theorem totalDim_unitPoint_le {n : ℕ} (v : OnePoint (Fin n → ℝ)) :
    totalDim (unitPoint n v) ≤ 1 := by
  classical
  refine (Submodule.finrank_mono (t := ℂ ∙ (1 : Fock n)) (iSup_le fun a => ?_)).trans
    (finrank_span_singleton (fun h => one_ne_zero (α := MvPolynomial (Fin n) ℂ) h)).le
  show (if _ then _ else _) ≤ _
  split_ifs
  exacts [le_rfl, bot_le]

/-- The empty configuration has total dimension zero. -/
theorem totalDim_levelBase (n : ℕ) : totalDim (levelBase n) = 0 := by
  show Module.finrank ℂ ↥(⨆ _a : OnePoint (Fin n → ℝ), (⊥ : Submodule ℂ (Fock n))) = 0
  rw [iSup_bot, finrank_bot]

/-- A piece of bounded degree has bounded rank. -/
theorem totalDim_le_of_mem_stage {n i : ℕ} {E : Level n}
    (hE : E ∈ Config.stage ∞ (Fock.degreeLE n) i) :
    totalDim E ≤ Module.finrank ℂ (Fock.degreeLE n i) := by
  obtain ⟨p, rfl⟩ := hE
  refine Submodule.finrank_mono (iSup_le fun a => ?_)
  by_cases ha : a = ∞
  · subst ha
    exact (OrthogonalConfiguration.space_basepoint (Config.Param.point ∞ p)).le.trans bot_le
  · exact (Config.space_mk' p.1 p.config ha).le.trans (iSup₂_le fun l _ => p.config_le _)

/-- A piece of bounded degree, as configurations of bounded rank. -/
def stageToRank {n i : ℕ} (E : Config.stage (K := OnePoint (Fin n → ℝ)) ∞ (Fock.degreeLE n) i) :
    {E : Level n // totalDim E ≤ Module.finrank ℂ (Fock.degreeLE n i)} :=
  ⟨E.1, totalDim_le_of_mem_stage E.2⟩

/-- A set whose traces on the configurations of each bounded rank are open is open. -/
theorem isOpen_of_rank {n : ℕ} (s : Set (Level n))
    (hs : ∀ m, IsOpen ((Subtype.val : {E : Level n // totalDim E ≤ m} → Level n) ⁻¹' s)) :
    IsOpen s :=
  (isCompactColimit_level n).isOpen_of s fun _ =>
    (hs _).preimage (continuous_subtype_val.subtype_mk fun E => (stageToRank E).2)

/-- The rank filtration `ku[1] ⊆ ku[2] ⊆ ⋯` of `ku`: the `m`-th subspectrum consists, at each
level, of the configurations whose subspaces have total dimension at most `m`, with the subspace
topology; the sequence is nested and its union is `ku`.

A last part of the construction is `kuRankOneInclusion`.

Convention: this is the filtration of `ku` by orthogonal subspectra, one part of the source's construction; its index runs over all natural numbers, the zeroth term being the trivial subspectrum of empty configurations; the other parts are `koRankFiltration`, `kuRankPairings`, `kuRankOne`, `kuRankModule`.

See more: schwede-global-homotopy-theory p.672
See more: schwede-global-homotopy-theory p.673
See more: schwede-global-homotopy-theory p.672 -/
def kuRankFiltration : OrthogonalSpectrum.ExhaustiveFiltration ku.toSpectrum where
  level m n := {E : Level n | totalDim E ≤ m}
  base_mem m n := (totalDim_levelBase n).trans_le (Nat.zero_le m)
  act_mem _ _ A E hE := (totalDim_levelAct_le A E).trans hE
  σ_mem m n p k h E v hE := by
    refine (totalDim_levelMul_le h E (unitPoint p v)).trans ?_
    simpa using Nat.mul_le_mul hE (totalDim_unitPoint_le v)
  monotone _ _ _ h _ hE := le_trans hE h
  exhaustive _ E := ⟨totalDim E, Nat.le_refl (totalDim E)⟩
  isOpen_of _ s hs := isOpen_of_rank s hs

/-- The ranks multiply under the product of `ku`. -/
theorem μ_mem_kuRankFiltration (a b n m k : ℕ) (h : n + m = k) (x y)
    (hx : x ∈ kuRankFiltration.level a n) (hy : y ∈ kuRankFiltration.level b m) :
    ku.obj.μ n m k h x y ∈ kuRankFiltration.level (a * b) k :=
  show totalDim (levelMul h x y) ≤ a * b from
    (totalDim_levelMul_le h x y).trans (Nat.mul_le_mul hx hy)

/-- A pairing with values in `ku[1 * m]` read in `ku[m]`. -/
theorem μ_mem_kuRankFiltration_one (m n p k : ℕ) (h : n + p = k) (x y)
    (hx : x ∈ kuRankFiltration.level 1 n) (hy : y ∈ kuRankFiltration.level m p) :
    ku.obj.μ n p k h x y ∈ kuRankFiltration.level m k := by
  simpa only [one_mul] using μ_mem_kuRankFiltration 1 m n p k h x y hx hy

/-- The unit of `ku` has rank at most one. -/
theorem ι_mem_kuRankFiltration : ku.obj.ι ∈ kuRankFiltration.level 1 0 :=
  show totalDim (unitPoint 0 ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))) ≤ 1 from
    totalDim_unitPoint_le _

/-- What is asked of a family of pairings `ku[a] ∧ ku[b] → ku[a * b]`: that it restricts the
multiplication of `ku`, is associative, and has the unit of `ku` as a two-sided unit. -/
def IsRankPairings (P : ∀ a b : ℕ, OrthogonalSpectrum.Bimorphism (kuRankFiltration.stage a)
    (kuRankFiltration.stage b) (kuRankFiltration.stage (a * b))) : Prop :=
  (∀ a b n m k h x y, ((P a b).map n m k h x y).1 = ku.obj.μ n m k h x.1 y.1) ∧
  (∀ a b c n m p k l (h₁ : n + m = k) (h₂ : k + p = l) (h₃ : n + (m + p) = l) x y z,
    ((P (a * b) c).map k p l h₂ ((P a b).map n m k h₁ x y) z).1 =
      ((P a (b * c)).map n (m + p) l h₃ x ((P b c).map m p (m + p) rfl y z)).1) ∧
  ∀ a n x, ((P 1 a).map 0 n n (Nat.zero_add n) ⟨ku.obj.ι, ι_mem_kuRankFiltration⟩ x).1 = x.1 ∧
    ((P a 1).map n 0 n (Nat.add_zero n) x ⟨ku.obj.ι, ι_mem_kuRankFiltration⟩).1 = x.1

/-- The pairings `ku[a] ∧ ku[b] → ku[a * b]`: each is the restriction of the multiplication of
`ku`; they are associative, and the unit of `ku`, which lies in `ku[1]`, is a two-sided unit.

Convention: the source's construction has several parts; this declaration is the pairings. A map out of a smash product is given, as everywhere in the library, as a bimorphism; the equations are read in `ku`, where `ku[(a * b) * c]`, `ku[a * (b * c)]`, `ku[1 * a]` and `ku[a]` all include.

See more: schwede-global-homotopy-theory p.672 -/
def kuRankPairings :
    { P : ∀ a b : ℕ, OrthogonalSpectrum.Bimorphism (kuRankFiltration.stage a)
        (kuRankFiltration.stage b) (kuRankFiltration.stage (a * b)) // IsRankPairings P } :=
  ⟨fun a b => ku.pairing (μ_mem_kuRankFiltration a b), fun _ _ _ _ _ _ _ _ => rfl,
    fun _ _ _ n m p k l h₁ h₂ _ x y z => ku.obj.μ_assoc n m p k l h₁ h₂ x.1 y.1 z.1,
    fun _ n x => ku.obj.μ_unit n x.1⟩

/-- `ku[1]` as an ultra-commutative ring spectrum: the configurations of total dimension at most
one, with the multiplication and the unit of `ku`.

Convention: the source's construction has several parts; this declaration is the ultra-commutative ring structure on `ku[1]`, whose product is the pairing at `a = b = 1`.

See more: schwede-global-homotopy-theory p.672 -/
def kuRankOne : UltraCommutativeRingSpectrum.{0} :=
  ku.sub (kuRankFiltration.level 1) (kuRankFiltration.base_mem 1)
    (fun m v => by
      show totalDim (levelMul (Nat.zero_add m)
        (unitPoint 0 ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))) (unitPoint m v)) ≤ 1
      rw [levelMul_unit_left]
      exact totalDim_unitPoint_le v)
    ι_mem_kuRankFiltration (kuRankFiltration.act_mem 1)
    (μ_mem_kuRankFiltration_one 1)

/-- What is asked of an action `ku[1] ∧ ku[m] → ku[m]`: that it restricts the multiplication of
`ku` and is associative and unital for the ring `ku[1]`. -/
def IsRankAction (m : ℕ) (α : OrthogonalSpectrum.Bimorphism kuRankOne.toSpectrum
    (kuRankFiltration.stage m) (kuRankFiltration.stage m)) : Prop :=
  (∀ n p k h r x, (α.map n p k h r x).1 = ku.obj.μ n p k h r.1 x.1) ∧
  (∀ n n' p k l (h₁ : n + n' = k) (h₂ : k + p = l) (h₃ : n + (n' + p) = l) r r' x,
    α.map k p l h₂ (kuRankOne.obj.μ n n' k h₁ r r') x =
      α.map n (n' + p) l h₃ r (α.map n' p (n' + p) rfl r' x)) ∧
  ∀ n x, α.map 0 n n (Nat.zero_add n) kuRankOne.obj.ι x = x

/-- The structure of a `ku[1]`-module on `ku[m]`: the pairing `ku[1] ∧ ku[m] → ku[m]` given by the
multiplication of `ku`, associative and unital for the ring `ku[1]`.

Convention: the source's construction has several parts; this declaration is the module structure, recorded as an action bimorphism with its two laws.

See more: schwede-global-homotopy-theory p.672 -/
def kuRankModule (m : ℕ) :
    { α : OrthogonalSpectrum.Bimorphism kuRankOne.toSpectrum (kuRankFiltration.stage m)
        (kuRankFiltration.stage m) // IsRankAction m α } :=
  ⟨ku.pairing (F := kuRankFiltration) (a := 1) (μ_mem_kuRankFiltration_one m),
    fun _ _ _ _ _ _ => rfl,
    fun n n' p k l h₁ h₂ _ r r' x => Subtype.ext (ku.obj.μ_assoc n n' p k l h₁ h₂ r.1 r'.1 x.1),
    fun n x => Subtype.ext (ku.obj.μ_unit n x.1).1⟩

/-- The inclusion `ku[1] → ku` as a morphism of ultra-commutative ring spectra: at each level it
is the inclusion of the configurations of total dimension at most one.

Convention: the source's construction has several parts; this declaration is the multiplicative inclusion.

See more: schwede-global-homotopy-theory p.672 -/
def kuRankOneInclusion : kuRankOne ⟶ ku :=
  ObjectProperty.homMk
    { f := fun _ => Subtype.val
      continuous_f := fun _ => continuous_subtype_val
      f_base := fun _ => rfl
      f_act := fun _ _ _ => rfl
      f_σ := fun _ _ _ _ _ _ => rfl
      f_μ := fun _ _ _ _ _ _ => rfl
      f_ι := rfl }

end GlobalKTheory
