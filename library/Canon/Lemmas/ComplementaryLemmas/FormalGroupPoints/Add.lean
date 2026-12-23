import Canon.RingTheory.FormalGroup.OneDimensional

/-!
# Addition of topologically nilpotent elements under a formal group law

For a formal group law `F` over `A` and a complete Hausdorff linearly topologised `A`-algebra `B`,
`x +_F y = F(x, y)` (`FormalGroup.evalAdd`) is associative with neutral element `0` on the
topologically nilpotent elements of `B`, commutative when `F` is, and compatible with continuous
homomorphisms of `A`-algebras.
-/

noncomputable section

open MvPowerSeries

open scoped MvPowerSeries.WithPiTopology

namespace ComplementaryLemmas.FormalGroup

variable {A B C : Type*} [CommRing A] [CommRing B] [Algebra A B] [UniformSpace B]
  [CommRing C] [Algebra A C] [UniformSpace C]

/-- A finite tuple of topologically nilpotent elements may be put into a power series. -/
theorem hasEval_of_forall {σ : Type*} [Finite σ] {a : σ → B}
    (ha : ∀ i, IsTopologicallyNilpotent (a i)) : HasEval a :=
  ⟨ha, by rw [Filter.cofinite_eq_bot]; exact Filter.tendsto_bot⟩

/-- The pair of two topologically nilpotent elements may be put into a power series. -/
theorem hasEval_pair {x y : B} (hx : IsTopologicallyNilpotent x) (hy : IsTopologicallyNilpotent y) :
    HasEval ![x, y] :=
  hasEval_of_forall fun i => by fin_cases i <;> assumption

variable [IsUniformAddGroup B] [IsTopologicalRing B] [IsLinearTopology B B] [CompleteSpace B]
  [T2Space B] [IsUniformAddGroup C] [IsTopologicalRing C] [IsLinearTopology C C] [CompleteSpace C]
  [T2Space C]

/-- Evaluating a series with coefficients mapped to `B` is evaluating along `A → B`, for the
discrete topology on `A`. -/
theorem eval₂_map_algebraMap {σ : Type*} [UniformSpace A] [DiscreteUniformity A] {a : σ → B}
    (ha : HasEval a) (f : MvPowerSeries σ A) :
    eval₂ (RingHom.id B) a (f.map (algebraMap A B)) = eval₂ (algebraMap A B) a f := by
  rw [eval₂_eq_tsum continuous_id ha, eval₂_eq_tsum (continuous_of_discreteTopology) ha]
  simp

/-- `x +_F y` is the value of `F` along `A → B`, for the discrete topology on `A`. -/
theorem evalAdd_eq [UniformSpace A] [DiscreteUniformity A] (F : FormalGroup A) {x y : B}
    (hx : IsTopologicallyNilpotent x) (hy : IsTopologicallyNilpotent y) :
    F.evalAdd x y = eval₂ (algebraMap A B) ![x, y] F.toPowerSeries :=
  eval₂_map_algebraMap (hasEval_pair hx hy) _

/-- A series without constant term has topologically nilpotent values. -/
theorem isTopologicallyNilpotent_eval₂ {σ : Type*} [UniformSpace A] [DiscreteUniformity A]
    {a : σ → B} (ha : HasEval a) {f : MvPowerSeries σ A} (hf : f.constantCoeff = 0) :
    IsTopologicallyNilpotent (eval₂ (algebraMap A B) a f) := by
  have hc := continuous_eval₂ (φ := algebraMap A B) continuous_of_discreteTopology ha
  rw [← coe_eval₂Hom continuous_of_discreteTopology ha] at hc ⊢
  exact IsTopologicallyNilpotent.map hc
    (WithPiTopology.isTopologicallyNilpotent_of_constantCoeff_zero hf)

variable (F : FormalGroup A)

/-- The value at `a` of `F(f, g)` is the sum under `F` of the values of `f` and `g`. -/
theorem eval₂_subst_pair {σ : Type*} [Finite σ] [UniformSpace A] [DiscreteUniformity A]
    {a : σ → B} (ha : HasEval a) {f g : MvPowerSeries σ A} (hf : f.constantCoeff = 0)
    (hg : g.constantCoeff = 0) :
    eval₂ (algebraMap A B) a (F.toPowerSeries.subst ![f, g]) =
      F.evalAdd (eval₂ (algebraMap A B) a f) (eval₂ (algebraMap A B) a g) := by
  have h : HasSubst ![f, g] :=
    hasSubst_of_constantCoeff_zero fun i => by fin_cases i <;> assumption
  rw [eval₂_subst h ha, evalAdd_eq F (isTopologicallyNilpotent_eval₂ ha hf)
    (isTopologicallyNilpotent_eval₂ ha hg)]
  congr 1
  funext i
  fin_cases i <;> rfl

variable {x y z : B}

/-- The sum of two topologically nilpotent elements is topologically nilpotent. -/
theorem isTopologicallyNilpotent_evalAdd (hx : IsTopologicallyNilpotent x)
    (hy : IsTopologicallyNilpotent y) : IsTopologicallyNilpotent (F.evalAdd x y) := by
  let _ : UniformSpace A := ⊥
  have : DiscreteUniformity A := ⟨rfl⟩
  rw [evalAdd_eq F hx hy]
  exact isTopologicallyNilpotent_eval₂ (hasEval_pair hx hy) F.zero_constantCoeff

/-- `x +_F 0 = x`. -/
theorem evalAdd_zero (hx : IsTopologicallyNilpotent x) : F.evalAdd x 0 = x := by
  let _ : UniformSpace A := ⊥
  have : DiscreteUniformity A := ⟨rfl⟩
  have h : HasEval fun _ : Unit => x := hasEval_of_forall fun _ => hx
  have e := congrArg (eval₂ (algebraMap A B) fun _ : Unit => x)
    (F.add_zero (PowerSeries.HasSubst.X ()))
  rwa [eval₂_subst_pair F h (constantCoeff_X ()) (map_zero _), eval₂_X, ← coe_eval₂Hom
    continuous_of_discreteTopology h, map_zero] at e

/-- `0 +_F x = x`. -/
theorem zero_evalAdd (hx : IsTopologicallyNilpotent x) : F.evalAdd 0 x = x := by
  let _ : UniformSpace A := ⊥
  have : DiscreteUniformity A := ⟨rfl⟩
  have h : HasEval fun _ : Unit => x := hasEval_of_forall fun _ => hx
  have e := congrArg (eval₂ (algebraMap A B) fun _ : Unit => x)
    (F.zero_add (PowerSeries.HasSubst.X ()))
  rwa [eval₂_subst_pair F h (map_zero _) (constantCoeff_X ()), eval₂_X, ← coe_eval₂Hom
    continuous_of_discreteTopology h, map_zero] at e

/-- Addition is associative on topologically nilpotent elements. -/
theorem evalAdd_assoc (hx : IsTopologicallyNilpotent x) (hy : IsTopologicallyNilpotent y)
    (hz : IsTopologicallyNilpotent z) :
    F.evalAdd (F.evalAdd x y) z = F.evalAdd x (F.evalAdd y z) := by
  let _ : UniformSpace A := ⊥
  have : DiscreteUniformity A := ⟨rfl⟩
  have h : HasEval ![x, y, z] := hasEval_of_forall fun i => by fin_cases i <;> assumption
  have e := congrArg (eval₂ (algebraMap A B) ![x, y, z]) F.assoc
  have hc (i j : Fin 3) : constantCoeff
      (F.toPowerSeries.subst ![(X i : MvPowerSeries (Fin 3) A), X j]) = 0 :=
    constantCoeff_subst_eq_zero HasSubst.X_X
      (fun k => by fin_cases k <;> exact constantCoeff_X _) F.zero_constantCoeff
  rwa [eval₂_subst_pair F h (hc 0 1) (constantCoeff_X _), eval₂_subst_pair F h (constantCoeff_X _)
    (hc 1 2), eval₂_subst_pair F h (constantCoeff_X _) (constantCoeff_X _),
    eval₂_subst_pair F h (constantCoeff_X _) (constantCoeff_X _), eval₂_X, eval₂_X, eval₂_X] at e

/-- Addition under a commutative law is commutative on topologically nilpotent elements. -/
theorem evalAdd_comm [F.IsComm] (hx : IsTopologicallyNilpotent x)
    (hy : IsTopologicallyNilpotent y) : F.evalAdd x y = F.evalAdd y x := by
  let _ : UniformSpace A := ⊥
  have : DiscreteUniformity A := ⟨rfl⟩
  have h := hasEval_pair hx hy
  have e := congrArg (eval₂ (algebraMap A B) ![x, y])
    (F.comm' (PowerSeries.HasSubst.X (0 : Fin 2)) (PowerSeries.HasSubst.X 1))
  rwa [eval₂_subst_pair F h (constantCoeff_X _) (constantCoeff_X _),
    eval₂_subst_pair F h (constantCoeff_X _) (constantCoeff_X _), eval₂_X, eval₂_X] at e

/-- Continuous homomorphisms of `A`-algebras respect addition under `F`. -/
theorem map_evalAdd (φ : B →ₐ[A] C) (hφ : Continuous φ) (hx : IsTopologicallyNilpotent x)
    (hy : IsTopologicallyNilpotent y) : φ (F.evalAdd x y) = F.evalAdd (φ x) (φ y) := by
  let _ : UniformSpace A := ⊥
  have : DiscreteUniformity A := ⟨rfl⟩
  rw [evalAdd_eq F hx hy, evalAdd_eq F (hx.map (φ := φ) hφ) (hy.map (φ := φ) hφ)]
  refine (congrFun (comp_eval₂ (φ := algebraMap A B) continuous_of_discreteTopology
    (hasEval_pair hx hy) (ε := φ.toRingHom) hφ) F.toPowerSeries).trans ?_
  congr 1
  · exact φ.comp_algebraMap
  · funext i
    fin_cases i <;> rfl

end ComplementaryLemmas.FormalGroup
