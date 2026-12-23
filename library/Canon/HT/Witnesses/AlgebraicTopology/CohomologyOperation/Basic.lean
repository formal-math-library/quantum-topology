import Canon.AlgebraicTopology.CohomologyOperation.Basic
import Mathlib.Data.ZMod.Basic

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite SSet.SymmetricSpectrum

namespace HT.Witnesses.AlgebraicTopology.CohomologyOperation.Basic

section

variable {A B : Type u} [AddCommGroup A] [AddCommGroup B]

/-- The coefficient change `A[K] → B[K]`, `Σ aᵢ xᵢ ↦ Σ φ(aᵢ) xᵢ`. -/
noncomputable def coeffMap (φ : A →+ B) (K : Type u) (k₀ : K) :
    ReducedLinearization A K k₀ →+ ReducedLinearization B K k₀ :=
  QuotientAddGroup.map _ _ (Finsupp.mapRange.addMonoidHom φ) (by
    rintro _ ⟨a, rfl⟩
    exact ⟨φ a, by
      rw [Finsupp.singleAddHom_apply, Finsupp.mapRange.addMonoidHom_apply,
        Finsupp.singleAddHom_apply, Finsupp.mapRange_single]⟩)

/-- The coefficient change commutes with `mapOf`. -/
theorem coeffMap_mapOf (φ : A →+ B) {K L : Type u} {k₀ : K} {l₀ : L} (f : K → L)
    (hf : f k₀ = l₀) (y : ReducedLinearization A K k₀) :
    coeffMap φ L l₀ (ReducedLinearization.mapOf A f hf y) =
      ReducedLinearization.mapOf B f hf (coeffMap φ K k₀ y) := by
  obtain ⟨F, rfl⟩ := QuotientAddGroup.mk_surjective y
  exact congrArg QuotientAddGroup.mk
    (Finsupp.mapDomain_mapRange f F φ φ.map_zero φ.map_add).symm

/-- The levelwise map `A[Sⁿ] → B[Sⁿ]` of Eilenberg–MacLane spectra. -/
noncomputable def levelMap (φ : A →+ B) (n : ℕ) :
    (eilenbergMacLane A).X n ⟶ (eilenbergMacLane B).X n where
  app k := TypeCat.ofHom (coeffMap φ _ _)
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun y => by
    obtain ⟨F, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact congrArg QuotientAddGroup.mk
      (Finsupp.mapDomain_mapRange _ F φ φ.map_zero φ.map_add).symm

theorem levelMap_base (φ : A →+ B) (n : ℕ) :
    (eilenbergMacLane A).base n ≫ levelMap φ n = (eilenbergMacLane B).base n :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
    congrArg QuotientAddGroup.mk (Finsupp.mapRange_zero (f := φ) (hf := φ.map_zero)))

theorem levelMap_σ (φ : A →+ B) (n : ℕ) :
    (eilenbergMacLane A).σ n ≫ levelMap φ (n + 1) =
      (levelMap φ n ▷ Δ[1]) ≫ (eilenbergMacLane B).σ n :=
  NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨y, t⟩ => by
    obtain ⟨F, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact congrArg QuotientAddGroup.mk
      (Finsupp.mapDomain_mapRange _ F φ φ.map_zero φ.map_add).symm)

/-- The degree-`0` map `HA → HB` induced by `φ : A →+ B`, `fₙ = A[Sⁿ] → B[Sⁿ]`
(up to `0 + n = n`). -/
noncomputable def coeffGradedHom (φ : A →+ B) :
    (eilenbergMacLane A).GradedHom (eilenbergMacLane B) 0 := by
  have hb : ∀ m k (h : m = k), (eilenbergMacLane B).base m ≫
      eqToHom (congrArg (eilenbergMacLane B).X h) = (eilenbergMacLane B).base k := by
    intro m k h; subst h; simp only [eqToHom_refl, Category.comp_id]
  have hσ : ∀ m k (h : m = k), (eilenbergMacLane B).σ m ≫
      eqToHom (congrArg (eilenbergMacLane B).X (congrArg (· + 1) h)) =
      (eqToHom (congrArg (eilenbergMacLane B).X h) ▷ Δ[1]) ≫ (eilenbergMacLane B).σ k := by
    intro m k h; subst h
    simp only [eqToHom_refl, Category.comp_id, id_whiskerRight, Category.id_comp]
  exact
    { app n := levelMap φ n ≫ eqToHom (congrArg (eilenbergMacLane B).X (zero_add n).symm)
      base n := by
        rw [reassoc_of% (levelMap_base φ n)]
        exact hb _ _ (zero_add n).symm
      σ n := by
        rw [reassoc_of% (levelMap_σ φ n), comp_whiskerRight, Category.assoc,
          ← hσ n (0 + n) (zero_add n).symm] }

end

/-- The reduction map `Hℤ → H(ℤ/2)` of Eilenberg–MacLane spectra, a degree-`0` map: levelwise
`ℤ[Sⁿ] → 𝔽₂[Sⁿ]`, `Σ aᵢ vᵢ ↦ Σ (aᵢ mod 2) vᵢ`, induced by `ℤ → ℤ/2`.
See more: Schwede, Symmetric spectra, Example 1.14 and §10.
Not the basepoint map: `reductionModTwoGradedHom_app_zero_ne_zero`. -/
noncomputable def reductionModTwoGradedHom :
    (eilenbergMacLane ℤ).GradedHom (eilenbergMacLane (ZMod 2)) 0 :=
  coeffGradedHom (Int.castAddHom (ZMod 2))

/-- The stable cohomology operation ⸢reduction mod `2`⸣, `H̃ⁿ(−; ℤ) → H̃ⁿ(−; ℤ/2)`, of type
`(ℤ, ℤ/2)` and degree `0`: the evaluation of the reduction map `Hℤ → H(ℤ/2)`,
`[g] ↦ [ρₙ ∘ g]`.
See more: Schwede, Symmetric spectra, Definition 10.5 and §10.
Non-zero: `reductionModTwoStableOperation_τ_zero_ne_zero`. -/
noncomputable def reductionModTwoStableOperation :
    PointedSSet.StableCohomologyOperation ℤ (ZMod 2) 0 :=
  reductionModTwoGradedHom.evaluation

/-- The reduction map on generators: `a · v ∈ ℤ[Sⁿ]` goes to `(a mod 2) · v ∈ 𝔽₂[Sⁿ]`. -/
theorem levelMap_of (n : ℕ) (k : SimplexCategoryᵒᵖ) (a : ℤ)
    (v : (sphereSpectrum.{0}.X n).obj k) :
    (levelMap (Int.castAddHom (ZMod 2)) n).app k (ReducedLinearization.of ℤ
        ((sphereSpectrum.{0}.X n).obj k) ((sphereSpectrum.{0}.base n).app k PUnit.unit) a v) =
      ReducedLinearization.of (ZMod 2) ((sphereSpectrum.{0}.X n).obj k)
        ((sphereSpectrum.{0}.base n).app k PUnit.unit) (a : ZMod 2) v :=
  congrArg QuotientAddGroup.mk
    (Finsupp.mapRange_single (hf := map_zero (Int.castAddHom (ZMod 2))))

/-- `1 · v ≠ 0` in `𝔽₂[K]` for `v` not the basepoint. -/
theorem of_one_ne_zero {K : Type u} {k₀ v : K} (hv : v ≠ k₀) :
    ReducedLinearization.of (ZMod 2) K k₀ 1 v ≠ 0 := by
  intro h
  obtain ⟨a, ha⟩ := (QuotientAddGroup.eq_zero_iff _).1 h
  have h1 := congrArg (fun F : K →₀ ZMod 2 => F v) ha
  rw [Finsupp.singleAddHom_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hv] at h1
  exact zero_ne_one h1

/-- The non-base `0`-simplex of `S⁰`, the empty interior tuple. -/
def sphereZeroPt : (sphereSpectrum.{0}.X 0).obj (op ⦋0⦌) :=
  some ⟨Fin.elim0, fun i => i.elim0⟩

/-- The generator `1 · v ∈ ℤ[S⁰]₀` at the non-base vertex `v` of `S⁰`. -/
noncomputable def intGenerator : ((eilenbergMacLane ℤ).X 0).obj (op ⦋0⦌) :=
  ReducedLinearization.of ℤ _ ((sphereSpectrum.{0}.base 0).app _ PUnit.unit) 1 sphereZeroPt

/-- The reduction map is not the basepoint map: at level `0` it sends the generator
`1 · v ∈ ℤ[S⁰]` to `1 · v ≠ 0` in `𝔽₂[S⁰]`. -/
theorem reductionModTwoGradedHom_app_zero_ne_zero :
    (reductionModTwoGradedHom.app 0).app (op ⦋0⦌) intGenerator ≠ 0 := by
  have h := levelMap_of 0 (op ⦋0⦌) 1 sphereZeroPt
  change (levelMap (Int.castAddHom (ZMod 2)) 0).app (op ⦋0⦌) intGenerator ≠ 0
  rw [intGenerator, h]
  exact of_one_ne_zero (Option.some_ne_none _)

/-- `S⁰` is discrete: every simplicial operator acts on `Option (OpenCube 0 k)` by
keeping `none` and the unique non-base simplex. -/
theorem sphereZero_map {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k')
    (s : (sphereSpectrum.{0}.X 0).obj k) :
    (sphereSpectrum.{0}.X 0).map θ s =
      s.map fun _ => (⟨Fin.elim0, fun i => i.elim0⟩ : SSet.OpenCube.{0} 0 k') := by
  cases s with
  | none => rfl
  | some v =>
    change SSet.OpenCube.normalize.{0} (n := 0) (k := k')
      (fun i => (Δ[1] : SSet.{0}).map θ (v.1 i)) = _
    rw [SSet.OpenCube.normalize, dif_pos fun i : Fin 0 => i.elim0]
    exact congrArg Option.some (Subtype.ext (funext fun i : Fin 0 => i.elim0))

/-- In `B[S⁰]` the two faces of a `1`-simplex agree. -/
theorem emZero_δ_eq {B : Type} [AddCommGroup B] (y : ((eilenbergMacLane B).X 0) _⦋1⦌) :
    ((eilenbergMacLane B).X 0).δ 1 y = ((eilenbergMacLane B).X 0).δ 0 y := by
  obtain ⟨F, rfl⟩ := QuotientAddGroup.mk_surjective y
  exact congrArg QuotientAddGroup.mk (congrArg (Finsupp.mapDomain · F) (funext fun s =>
    (sphereZero_map _ s).trans (sphereZero_map _ s).symm))

/-- The value of a vertex `g : L × Δ[0] → B[S⁰]` of a mapping space at `(x, ∗)`. -/
def evalVertex {B : Type} [AddCommGroup B] (f : Arrow SSet.{0}) (x : f.right _⦋0⦌)
    (g : (SSet.relMappingSpace f ((eilenbergMacLane B).pointedLevel 0)) _⦋0⦌) :
    ((eilenbergMacLane B).X 0) _⦋0⦌ :=
  g.1.app _ (x, SSet.stdSimplex.const 0 0 _)

/-- `evalVertex` is constant along edges, since `B[S⁰]` is discrete. -/
theorem evalVertex_edge {B : Type} [AddCommGroup B] (f : Arrow SSet.{0}) (x : f.right _⦋0⦌)
    {g₀ g₁ : (SSet.relMappingSpace f ((eilenbergMacLane B).pointedLevel 0)) _⦋0⦌}
    (e : SSet.Edge g₀ g₁) : evalVertex f x g₀ = evalVertex f x g₁ := by
  refine (congrArg (evalVertex f x) e.src_eq.symm).trans
    (Eq.trans ?_ (congrArg (evalVertex f x) e.tgt_eq))
  have key : ∀ i : Fin 2, e.edge.1.app _ (x, (SSet.stdSimplex.map (SimplexCategory.δ i)).app _
      (SSet.stdSimplex.const 0 0 (op ⦋0⦌))) = ((eilenbergMacLane B).X 0).δ i
        (e.edge.1.app _ (f.right.σ 0 x, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) := by
    intro i
    refine Eq.trans (congrArg (e.edge.1.app _) ?_) (NatTrans.naturality_apply e.edge.1 _ _)
    refine Prod.ext ?_ ?_
    · fin_cases i
      · exact (SSet.δ_comp_σ_self_apply (0 : Fin 1) x).symm
      · exact (SSet.δ_comp_σ_succ_apply (0 : Fin 1) x).symm
    · ext j : 1
      fin_cases j
      rfl
  exact (key 1).trans ((emZero_δ_eq _).trans (key 0).symm)

/-- `H̃⁰(−; B) → B[S⁰]₀`, `[g] ↦ g(x, ∗)`, well defined on components. -/
noncomputable def evalClass {B : Type} [AddCommGroup B] (f : Arrow SSet.{0}) (x : f.right _⦋0⦌) :
    SSet.π₀ (SSet.relMappingSpace f ((eilenbergMacLane B).pointedLevel 0)) →
      ((eilenbergMacLane B).X 0) _⦋0⦌ :=
  SSet.π₀.lift (evalVertex f x) fun _ _ e => evalVertex_edge f x e

/-- The based simplicial set `ℤ[S⁰]`, level `0` of `Hℤ`. -/
noncomputable abbrev intLevelZero : PointedSSet.{0} := (eilenbergMacLane ℤ).pointedLevel 0

/-- The tautological class `ι ∈ H̃⁰(ℤ[S⁰]; ℤ)`, represented by the projection
`ℤ[S⁰] × Δ[0] → ℤ[S⁰]`. -/
noncomputable def tautologicalVertex :
    (SSet.relMappingSpace (Arrow.mk intLevelZero.hom)
      ((eilenbergMacLane ℤ).pointedLevel 0)) _⦋0⦌ :=
  ⟨CartesianMonoidalCategory.fst _ _, by
    change intLevelZero.hom ▷ _ ≫ CartesianMonoidalCategory.fst _ _ =
      CartesianMonoidalCategory.toUnit _ ≫ intLevelZero.hom
    rw [CartesianMonoidalCategory.whiskerRight_fst,
      CartesianMonoidalCategory.toUnit_unique (CartesianMonoidalCategory.fst _ _)
        (CartesianMonoidalCategory.toUnit _)]⟩

/-- Reduction mod `2` is a non-zero stable operation: it sends the tautological class
`ι ∈ H̃⁰(ℤ[S⁰]; ℤ)` to a non-zero class of `H̃⁰(ℤ[S⁰]; ℤ/2)` (its value at the generator
`1 · v` is `1 · v ≠ 0`). -/
theorem reductionModTwoStableOperation_τ_zero_ne_zero :
    (reductionModTwoStableOperation.τ 0).app (op intLevelZero)
      (SSet.π₀.mk tautologicalVertex) ≠ 0 := by
  intro h
  have h1 := congrArg (evalClass (B := ZMod 2) (Arrow.mk intLevelZero.hom) intGenerator) h
  change (reductionModTwoGradedHom.app 0).app (op ⦋0⦌) intGenerator =
    ((eilenbergMacLane (ZMod 2)).base 0).app _ PUnit.unit at h1
  exact reductionModTwoGradedHom_app_zero_ne_zero h1

end HT.Witnesses.AlgebraicTopology.CohomologyOperation.Basic
