import Canon.AlgebraicTopology.Spectrum.Global.Equivalence
import Canon.Models.StiefelSuspension

open CategoryTheory OnePoint OrthogonalGSpectrum
open scoped Matrix

universe u

local notation "O(" n ")" => Matrix.orthogonalGroup (Fin n) ℝ
local notation "𝕊" n:max => OnePoint (Fin n → ℝ)

namespace OrthogonalSpectrum.EquivalenceSanity

/-- The cyclic group `C₂`, discrete. -/
def C2 : Type := Multiplicative (ZMod 2)

instance : Group C2 := inferInstanceAs (Group (Multiplicative (ZMod 2)))

instance : Finite C2 := inferInstanceAs (Finite (Multiplicative (ZMod 2)))

instance : TopologicalSpace C2 := ⊥

instance : DiscreteTopology C2 := ⟨rfl⟩

/-- `C₂` with the indiscrete topology. -/
def IndiscreteC2 : Type := Multiplicative (ZMod 2)

instance : Group IndiscreteC2 := inferInstanceAs (Group (Multiplicative (ZMod 2)))

instance : DecidableEq IndiscreteC2 := inferInstanceAs (DecidableEq (Multiplicative (ZMod 2)))

instance : TopologicalSpace IndiscreteC2 := ⊤

/-- The generator of `C₂`. -/
def IndiscreteC2.gen : IndiscreteC2 := Multiplicative.ofAdd (1 : ZMod 2)

/-- The discrete groups of order at most two (a global family, not multiplicative). -/
def atMostTwo : ∀ (K : Type) [Group K] [TopologicalSpace K], Prop :=
  fun K _ _ => Finite K ∧ DiscreteTopology K ∧ Nat.card K ≤ 2

/-- A finite discrete group is a (zero-dimensional) compact Lie group. -/
theorem isCompactLieGroup_of_finite (K : Type u) [Group K] [TopologicalSpace K] [Finite K]
    [DiscreteTopology K] : IsCompactLieGroup K := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 0)) K := ChartedSpace.ofDiscreteTopology
  refine ⟨inferInstance, 0, ‹_›, ?_⟩
  exact
    { toIsManifold := IsManifold.of_discreteTopology _
      contMDiff_mul := contMDiff_of_discreteTopology
      contMDiff_inv := contMDiff_of_discreteTopology }

/-- `C₂` has two elements. -/
theorem card_c2 : Nat.card C2 = 2 :=
  (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 2)

/-- Based `G`-maps `S⁰ → E(V)` are the `G`-fixed points of `E(V)`: `f ↦ f(0)`. -/
noncomputable def sphereZeroHomEquiv {G : Type} [Group G] {n : ℕ} (ρ : G →* O(n))
    (E : OrthogonalSpectrum.{u}) :
    (repSphere.{u} (1 : G →* O(0)) ⟶ (levelGSpace ρ).obj E) ≃
      {x : E.X n // ∀ g, E.act n (ρ g) x = x} where
  toFun φ := ⟨φ.right.hom (ULift.up ((0 : Fin 0 → ℝ) : 𝕊 0)), fun g =>
    (ConcreteCategory.congr_hom (φ.right.comm g) (ULift.up ((0 : Fin 0 → ℝ) : 𝕊 0))).symm.trans
      (congrArg (fun w => φ.right.hom w)
        (ULift.ext _ _ (congrArg OnePoint.some (Subsingleton.elim _ _))))⟩
  invFun x := Under.homMk
    { hom := TopCat.ofHom ⟨fun w => Option.elim w.down (E.base n) fun _ => x.1,
        continuous_of_discreteTopology⟩
      comm := fun g => TopCat.ext fun w => by
        rcases w with ⟨_ | v⟩
        · exact (E.act_base n (ρ g)).symm
        · exact (x.2 g).symm }
    (Action.Hom.ext (TopCat.ext fun _ => rfl))
  left_inv φ := by
    refine Under.UnderMorphism.ext (Action.Hom.ext (TopCat.ext fun w => ?_))
    rcases w with ⟨_ | v⟩
    · exact (ConcreteCategory.congr_hom (congrArg Action.Hom.hom (Under.w φ)) ⟨⟩).symm
    · exact congrArg (fun w => φ.right.hom w)
        (ULift.ext _ _ (congrArg OnePoint.some (Subsingleton.elim _ _)))
  right_inv _ := rfl

/-- `A · [φ] = [Aφ]` on `L(V, ℝⁿ)/G`. -/
def embOrbitsAct {G : Type} [Group G] {k : ℕ} (ρ : G →* O(k)) (n : ℕ) (A : O(n)) :
    embOrbits ρ n → embOrbits ρ n :=
  Quot.map (fun M => ⟨(A : Matrix (Fin n) (Fin n) ℝ) * M.1, by
      have hA : (A : Matrix (Fin n) (Fin n) ℝ)ᴴ * A = 1 := Matrix.UnitaryGroup.star_mul_self A
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ M.1, hA,
        Matrix.one_mul, M.2]⟩)
    fun _ _ ⟨g, hg⟩ => ⟨g, (congrArg (_ * ·) hg).trans (Matrix.mul_assoc _ _ _).symm⟩

/-- The matrix of `ι ∘ φ`, `ι : ℝⁿ → ℝⁿ × ℝᵖ = ℝˡ` the inclusion of the first coordinates. -/
def inclMatrix {k n p l : ℕ} (h : n + p = l) (M : Matrix (Fin n) (Fin k) ℝ) :
    Matrix (Fin l) (Fin k) ℝ :=
  Matrix.of fun r j => Fin.append (fun i => M i j) (fun _ => 0) (Fin.cast h.symm r)

theorem inclMatrix_castAdd {k n p l : ℕ} (h : n + p = l) (M : Matrix (Fin n) (Fin k) ℝ)
    (i : Fin n) (j : Fin k) : inclMatrix h M (Fin.cast h (Fin.castAdd p i)) j = M i j := by
  simp only [inclMatrix, Matrix.of_apply, Fin.cast_cast, Fin.cast_eq_self, Fin.append_left]

theorem inclMatrix_natAdd {k n p l : ℕ} (h : n + p = l) (M : Matrix (Fin n) (Fin k) ℝ)
    (i : Fin p) (j : Fin k) : inclMatrix h M (Fin.cast h (Fin.natAdd n i)) j = 0 := by
  simp only [inclMatrix, Matrix.of_apply, Fin.cast_cast, Fin.cast_eq_self, Fin.append_right]

theorem inclMatrix_conjTranspose_mul {k n p l : ℕ} (h : n + p = l)
    (M : Matrix (Fin n) (Fin k) ℝ) : (inclMatrix h M)ᴴ * inclMatrix h M = Mᴴ * M := by
  subst h
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_add, inclMatrix,
    Matrix.of_apply, Fin.cast_eq_self, Fin.append_left, Fin.append_right, star_zero, zero_mul,
    Finset.sum_const_zero, add_zero]

theorem inclMatrix_mul {k n p l : ℕ} (h : n + p = l) (M : Matrix (Fin n) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin k) ℝ) : inclMatrix h (M * B) = inclMatrix h M * B := by
  subst h
  ext r j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) r
  · simp only [inclMatrix, Matrix.of_apply, Fin.cast_eq_self, Fin.append_left, Matrix.mul_apply]
  · simp only [inclMatrix, Matrix.of_apply, Fin.cast_eq_self, Fin.append_right,
      Matrix.mul_apply, zero_mul, Finset.sum_const_zero]

/-- `[φ] ↦ [ι ∘ φ]` on `L(V, -)/G` along `ι : ℝⁿ → ℝˡ`. -/
def embOrbitsIncl {G : Type} [Group G] {k : ℕ} (ρ : G →* O(k)) {n p l : ℕ} (h : n + p = l) :
    embOrbits ρ n → embOrbits ρ l :=
  Quot.map (fun M => ⟨inclMatrix h M.1, by rw [inclMatrix_conjTranspose_mul, M.2]⟩)
    fun _ _ ⟨g, hg⟩ => ⟨g, (congrArg (inclMatrix h) hg).trans (inclMatrix_mul h _ _)⟩

/-- `Fin` is a global family. -/
theorem isGlobalFamily_finite : IsGlobalFamily GlobalFamily.finite.{u} where
  isCompactLieGroup K _ _ h := by
    obtain ⟨_, _⟩ := h
    exact isCompactLieGroup_of_finite K
  nonempty := ⟨PUnit, inferInstance, inferInstance, inferInstance, inferInstance⟩
  of_continuousMulEquiv K L _ _ _ _ e h := by
    obtain ⟨_, _⟩ := h
    exact ⟨Finite.of_equiv K e.toHomeomorph.toEquiv,
      e.symm.toHomeomorph.isEmbedding.discreteTopology⟩
  subgroup K _ _ h H _ := by
    obtain ⟨_, _⟩ := h
    exact ⟨inferInstance, inferInstance⟩
  quotient K _ _ h N _ _ := by
    obtain ⟨_, _⟩ := h
    exact ⟨Finite.of_surjective _ QuotientGroup.mk_surjective,
      discreteTopology_iff_isOpen_singleton.2 fun x => isOpen_discrete _⟩

/-- The discrete group `C₂` belongs to `Fin`. -/
theorem finite_c2 : GlobalFamily.finite C2 :=
  ⟨inferInstance, inferInstance⟩

/-- The indiscrete `C₂` (finite, not a compact Lie group) does not belong to `Fin`. -/
theorem not_finite_indiscreteC2 : ¬ GlobalFamily.finite IndiscreteC2 := by
  rintro ⟨-, hd⟩
  rcases (TopologicalSpace.isOpen_top_iff _).1 (isOpen_discrete ({1} : Set IndiscreteC2)) with
    h | h
  · exact Set.singleton_ne_empty _ h
  · have hg : IndiscreteC2.gen ∈ ({1} : Set IndiscreteC2) := h ▸ Set.mem_univ _
    exact absurd (Set.mem_singleton_iff.1 hg) (by decide)

/-- `E × F` for `E = F = Fin` contains `C₂ × C₂`. -/
theorem prod_finite_c2 : GlobalFamily.prod GlobalFamily.finite GlobalFamily.finite (C2 × C2) :=
  ⟨C2, C2, inferInstance, inferInstance, inferInstance, inferInstance, finite_c2, finite_c2, ⊤,
    isClosed_discrete _, (⊤ : Subgroup (C2 × C2)).subtype, continuous_of_discreteTopology,
    fun x => ⟨⟨x, Subgroup.mem_top x⟩, rfl⟩, fun _ _ => isOpen_discrete _, isClosed_discrete _⟩

/-- `Fin` is multiplicative: `Fin × Fin = Fin`. -/
theorem isMultiplicative_finite : GlobalFamily.IsMultiplicative GlobalFamily.finite.{u} := by
  intro H _ _
  constructor
  · rintro ⟨G, K, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, S, -, f, -, hs, ho, -⟩
    refine ⟨Finite.of_surjective f hs, discreteTopology_iff_isOpen_singleton.2 fun h => ?_⟩
    obtain ⟨x, rfl⟩ := hs h
    simpa only [Set.image_singleton] using ho {x} (isOpen_discrete _)
  · rintro ⟨_, _⟩
    exact ⟨H, H, inferInstance, inferInstance, inferInstance, inferInstance,
      ⟨‹Finite H›, ‹DiscreteTopology H›⟩, ⟨‹Finite H›, ‹DiscreteTopology H›⟩, ⊤,
      isClosed_discrete _, (MonoidHom.fst H H).comp (⊤ : Subgroup (H × H)).subtype,
      continuous_of_discreteTopology, fun h => ⟨⟨(h, h), Subgroup.mem_top _⟩, rfl⟩,
      fun _ _ => isOpen_discrete _, isClosed_discrete _⟩

/-- The discrete groups of order at most two are not multiplicative: `C₂ × C₂` lies in their
square but has order four. -/
theorem not_isMultiplicative_atMostTwo : ¬ GlobalFamily.IsMultiplicative atMostTwo := by
  intro h
  have hmem : GlobalFamily.prod atMostTwo atMostTwo (C2 × C2) :=
    ⟨C2, C2, inferInstance, inferInstance, inferInstance, inferInstance,
      ⟨inferInstance, inferInstance, card_c2.le⟩, ⟨inferInstance, inferInstance, card_c2.le⟩, ⊤,
      isClosed_discrete _, (⊤ : Subgroup (C2 × C2)).subtype, continuous_of_discreteTopology,
      fun x => ⟨⟨x, Subgroup.mem_top x⟩, rfl⟩, fun _ _ => isOpen_discrete _, isClosed_discrete _⟩
  obtain ⟨-, -, hc⟩ := (h (C2 × C2)).1 hmem
  rw [Nat.card_prod, card_c2] at hc
  omega

section Equivalences

variable (π : ∀ (K : Type u) [Group K] [TopologicalSpace K], ℤ →
    OrthogonalSpectrum.{u} ⥤ AddCommGrpCat.{u})

/-- Every global equivalence is an `F`-equivalence, for every global family `F`. -/
theorem globalEquivalence_le_globalFEquivalence
    {F : ∀ (K : Type u) [Group K] [TopologicalSpace K], Prop} (hF : IsGlobalFamily F) :
    globalEquivalence π ≤ globalFEquivalence F π := by
  intro X Y f h K _ _ hK k
  exact h K (hF.isCompactLieGroup K hK) k

/-- A morphism inducing isomorphisms on `π_k^K` for all compact Lie groups `K` is a global
equivalence. -/
theorem globalEquivalence_of_isIso {X Y : OrthogonalSpectrum.{u}} (f : X ⟶ Y)
    (h : ∀ (K : Type u) [Group K] [TopologicalSpace K], IsCompactLieGroup K →
      ∀ k : ℤ, IsIso ((π K k).map f)) :
    globalEquivalence π f :=
  h

/-- A global equivalence is a non-equivariant `π_*`-isomorphism (`G = e`). -/
theorem isIso_trivialGroup_of_globalEquivalence {X Y : OrthogonalSpectrum.{u}} {f : X ⟶ Y}
    (h : globalEquivalence π f) (k : ℤ) : IsIso ((π PUnit k).map f) :=
  h PUnit (isCompactLieGroup_of_finite PUnit) k

/-- For the family of trivial groups, an `F`-equivalence is a non-equivariant
`π_*`-isomorphism. -/
theorem isIso_of_trivialFamily {X Y : OrthogonalSpectrum.{u}} {f : X ⟶ Y}
    (h : globalFEquivalence (fun (K : Type u) _ _ => Subsingleton K) π f) (k : ℤ) :
    IsIso ((π PUnit k).map f) :=
  h PUnit inferInstance k

/-- `GH` is a localization of orthogonal spectra at the global equivalences. -/
theorem globalStableHomotopyCategory_isLocalization :
    (MorphismProperty.Q (globalEquivalence π) :
      OrthogonalSpectrum.{u} ⥤ GlobalStableHomotopyCategory π).IsLocalization
        (globalEquivalence π) :=
  inferInstance

/-- Global equivalences become isomorphisms in `GH`. -/
theorem isIso_Q_map {X Y : OrthogonalSpectrum.{u}} (f : X ⟶ Y) (hf : globalEquivalence π f) :
    IsIso ((MorphismProperty.Q (globalEquivalence π) :
      OrthogonalSpectrum.{u} ⥤ GlobalStableHomotopyCategory π).map f) :=
  (globalEquivalence π).Q_inverts f hf

end Equivalences

section Inflation

variable {G : Type} [Group G] [TopologicalSpace G] {U : Type} [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] (ρU : G →* (U ≃ₗᵢ[ℝ] U))

/-- In `X_G` every `g ∈ G` acts by the identity. -/
theorem trivialAction_ρ (X : OrthogonalSpectrum.{u}) (g : G) :
    ((trivialAction G).obj X).obj.ρ g = 𝟙 X :=
  rfl

/-- On `X_G(V)`, `G` acts only through `V`: the diagonal action is `X`'s own `O(n)`-action at
`ρ g`. -/
theorem trivialAction_diagonalAct (X : OrthogonalSpectrum.{u}) {n : ℕ} (ρ : G →* O(n)) (g : G)
    (x : X.X n) :
    ((trivialAction G).obj X).diagonalAct ρ g x = X.act n (ρ g) x :=
  rfl

/-- At the trivial representation `1 : G →* O(n)`, the `G`-maps `Sⁿ → X_G(ℝⁿ)` are exactly the
based continuous maps `Sⁿ → X(ℝⁿ)`. -/
theorem nonempty_gMap_one_equiv (X : OrthogonalSpectrum.{u}) (n : ℕ) :
    Nonempty (GMap ((trivialAction G).obj X) (1 : G →* O(n)) ≃
      {f : 𝕊 n → X.X n // Continuous f ∧ f ∞ = X.base n}) :=
  ⟨{ toFun := fun f => ⟨f.toFun, f.continuous_toFun, f.map_infty⟩
     invFun := fun f => ⟨f.1, f.2.1, f.2.2, fun g u => by
       change f.1 (OnePoint.map ((1 : O(n)) : Matrix (Fin n) (Fin n) ℝ).mulVec u) =
         X.act n 1 (f.1 u)
       rw [X.act_one]
       induction u using OnePoint.rec with
       | infty => rfl
       | coe v => simp only [OnePoint.map_some, OneMemClass.coe_one, Matrix.one_mulVec]⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }⟩

/-- Inflation along the identity is the identity. -/
theorem inflation_id (X : OrthogonalSpectrum.{u})
    (x : stableHomotopyGroupZero U ρU ((trivialAction G).obj X)) :
    inflation ρU ρU (ContinuousMonoidHom.id G) (fun g => ⟨g, rfl⟩) LinearIsometry.id
      (fun _ _ => rfl) X x = x := by
  induction x using Quot.ind
  rfl

/-- `inflation` is the existing `stablePullback` (Construction 3.3.4) on `X_G`. -/
theorem inflation_eq_stablePullback {K : Type} [Group K] [TopologicalSpace K] {UK : Type}
    [NormedAddCommGroup UK] [InnerProductSpace ℝ UK] (ρK : K →* (UK ≃ₗᵢ[ℝ] UK)) (α : K →ₜ* G)
    (hα : Function.Surjective α) (j : U →ₗᵢ[ℝ] UK) (hj : ∀ k x, j (ρU (α k) x) = ρK k (j x))
    (X : OrthogonalSpectrum.{u}) (x : stableHomotopyGroupZero U ρU ((trivialAction G).obj X)) :
    inflation ρK ρU α hα j hj X x = stablePullback α.toMonoidHom α.continuous j hj _ x :=
  rfl

/-- Functoriality: `(α ∘ β)^* = β^* ∘ α^*`, with the composed embedding `j' ∘ j`. -/
theorem inflation_comp {L K : Type} [Group L] [TopologicalSpace L] [Group K] [TopologicalSpace K]
    {UL UK : Type} [NormedAddCommGroup UL] [InnerProductSpace ℝ UL] [NormedAddCommGroup UK]
    [InnerProductSpace ℝ UK] (ρL : L →* (UL ≃ₗᵢ[ℝ] UL)) (ρK : K →* (UK ≃ₗᵢ[ℝ] UK))
    (α : K →ₜ* G) (hα : Function.Surjective α) (β : L →ₜ* K) (hβ : Function.Surjective β)
    (j : U →ₗᵢ[ℝ] UK) (hj : ∀ k x, j (ρU (α k) x) = ρK k (j x))
    (j' : UK →ₗᵢ[ℝ] UL) (hj' : ∀ l x, j' (ρK (β l) x) = ρL l (j' x))
    (X : OrthogonalSpectrum.{u}) (x : stableHomotopyGroupZero U ρU ((trivialAction G).obj X)) :
    inflation ρL ρU (α.comp β) (hα.comp hβ) (j'.comp j)
        (fun l x => (congrArg j' (hj (β l) x)).trans (hj' l (j x))) X x =
      inflation ρL ρK β hβ j' hj' X (inflation ρK ρU α hα j hj X x) := by
  induction x using Quot.ind
  rfl

/-- Inflation `p_G^* : π₀^e(X) → π₀^G(X)` along `p_G : G → e` sends the class of a map `f`
representing an element of `π₀^e(X)` to the class of the same map, `V` with the trivial
`G`-action. -/
theorem inflation_toTrivial (X : OrthogonalSpectrum.{u})
    (F : Frame U (1 : PUnit →* (U ≃ₗᵢ[ℝ] U))) (f : GMap ((trivialAction PUnit).obj X) F.ρ) :
    inflation (1 : G →* (U ≃ₗᵢ[ℝ] U)) 1 (1 : G →ₜ* PUnit) (fun _ => ⟨1, rfl⟩) LinearIsometry.id
        (fun _ _ => rfl) X (Quot.mk _ ⟨F, f⟩) =
      (Quot.mk _ ⟨⟨F.n, F.v, F.orthonormal, F.ρ.comp (1 : G →ₜ* PUnit).toMonoidHom,
        fun _ y => F.frame_equivariant 1 y⟩,
        ⟨f.toFun, f.continuous_toFun, f.map_infty, fun _ u => f.equivariant 1 u⟩⟩ :
        stableHomotopyGroupZero U 1 ((trivialAction G).obj X)) :=
  rfl

end Inflation

section Tautological

variable {G : Type} [Group G] [TopologicalSpace G] {U : Type} [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] (ρU : G →* (U ≃ₗᵢ[ℝ] U))
  {Y : ℕ → Type u} [∀ n, TopologicalSpace (Y n)] {actY : ∀ n, O(n) → Y n → Y n}
  {σY : ∀ n p l, n + p = l → Y n → Y l}

/-- In `Σ^∞_+ Y`, `v ∧ y` is not the basepoint for `v ≠ ∞`. -/
theorem pt_coe_ne_base (S : SuspensionSpectrum Y actY σY) (n : ℕ) (v : Fin n → ℝ) (y : Y n) :
    S.pt n (v : 𝕊 n) y ≠ S.spectrum.base n := by
  intro h
  have hinj := (S.bijective n).1
  exact Option.some_ne_none _ (@hinj (Option.some (v, y)) Option.none h)

/-- `σ_G⟨y⟩` is the class of `v ↦ v ∧ y`. -/
theorem stabilization_eq (S : SuspensionSpectrum Y actY σY) (F : Frame U ρU) (y : Y F.n)
    (hy : ∀ g, actY F.n (F.ρ g) y = y) (f : GMap ((trivialAction G).obj S.spectrum) F.ρ)
    (hf : f.toFun = fun w => S.pt F.n w y) :
    SuspensionSpectrum.stabilization ρU S F y hy =
      (Quot.mk _ ⟨F, f⟩ : stableHomotopyGroupZero U ρU ((trivialAction G).obj S.spectrum)) := by
  cases f
  dsimp only at hf
  subst hf
  rfl

/-- `σ_G⟨y⟩` depends only on the path component of `y` in the `G`-fixed points: the ends of a
path of `G`-fixed points have the same stabilization. -/
theorem stabilization_eq_of_path (S : SuspensionSpectrum Y actY σY) (F : Frame U ρU)
    (γ : C(unitInterval, Y F.n)) (hγ : ∀ t g, actY F.n (F.ρ g) (γ t) = γ t) :
    SuspensionSpectrum.stabilization ρU S F (γ 0) (hγ 0) =
      SuspensionSpectrum.stabilization ρU S F (γ 1) (hγ 1) := by
  unfold SuspensionSpectrum.stabilization
  exact Quot.sound (.homotopy F _ _ ⟨fun p => S.pt F.n p.2 (γ p.1),
    (S.continuous_pt F.n).comp (continuous_snd.prodMk (γ.continuous.comp continuous_fst)),
    fun t => S.pt_infty F.n (γ t), fun t g u => by
      change _ = S.spectrum.act F.n (F.ρ g) (S.pt F.n u (γ t))
      rw [S.act_pt, hγ], fun _ => rfl, fun _ => rfl⟩)

/-- `e_{G,V}` is the class of `v ↦ v ∧ (Id_V · G)`. -/
theorem stableTautologicalClass_eq (F : Frame U ρU) (S : SemifreeSuspension.{u} F.ρ)
    (f : GMap ((trivialAction G).obj S.spectrum) F.ρ)
    (hf : f.toFun = fun w => S.pt F.n w (Quot.mk _ ⟨1, by simp⟩)) :
    stableTautologicalClass ρU F S =
      (Quot.mk _ ⟨F, f⟩ : stableHomotopyGroupZero U ρU ((trivialAction G).obj S.spectrum)) := by
  cases f
  dsimp only at hf
  subst hf
  rfl

/-- `e_{G,V}` is also the class of `v ↦ v ∧ (ρ(g₀) · G)`, since `ρ(g₀) · G = Id_V · G`. -/
theorem stableTautologicalClass_eq_of_mem (F : Frame U ρU) (S : SemifreeSuspension.{u} F.ρ)
    (g₀ : G) (f : GMap ((trivialAction G).obj S.spectrum) F.ρ)
    (hf : f.toFun = fun w => S.pt F.n w (Quot.mk _ ⟨(F.ρ g₀ : Matrix (Fin F.n) (Fin F.n) ℝ),
      Matrix.UnitaryGroup.star_mul_self (F.ρ g₀)⟩)) :
    stableTautologicalClass ρU F S =
      (Quot.mk _ ⟨F, f⟩ : stableHomotopyGroupZero U ρU ((trivialAction G).obj S.spectrum)) :=
  stableTautologicalClass_eq ρU F S f (hf.trans (funext fun w => congrArg (S.pt F.n w)
    ((Quot.sound ⟨g₀, (one_mul _).symm⟩ : (Quot.mk _ ⟨1, by simp⟩ : embOrbits F.ρ F.n) =
      Quot.mk _ ⟨(F.ρ g₀ : Matrix (Fin F.n) (Fin F.n) ℝ),
        Matrix.UnitaryGroup.star_mul_self (F.ρ g₀)⟩)).symm))

/-- `Σ^∞_+ L_{G,V}` (`SemifreeSuspension`) as `Σ^∞_+ Y` for `Y(ℝⁿ) = L(V, ℝⁿ)/G`, with
`A · [φ] = [Aφ]` and `σY [φ] = [ιφ]`. -/
def _root_.OrthogonalSpectrum.SemifreeSuspension.toSuspensionSpectrum {k : ℕ} {ρ : G →* O(k)}
    (S : SemifreeSuspension.{u} ρ) :
    SuspensionSpectrum (fun n => ULift.{u} (embOrbits ρ n))
      (fun n A y => ULift.up (embOrbitsAct ρ n A y.down))
      (fun _ _ _ h y => ULift.up (embOrbitsIncl ρ h y.down)) where
  spectrum := S.spectrum
  pt n w y := S.pt n w y.down
  continuous_pt n := (S.continuous_pt n).comp (continuous_fst.prodMk
    (continuous_uliftDown.comp continuous_snd))
  pt_infty n y := S.pt_infty n y.down
  bijective n := by
    have := (S.bijective n).comp
      (Equiv.optionCongr (Equiv.prodCongr (Equiv.refl _) Equiv.ulift)).bijective
    convert this using 1
    funext q
    rcases q with _ | _ <;> rfl
  isQuotientMap n := by
    have := (S.isQuotientMap n).comp (Homeomorph.prodCongr (Homeomorph.refl _)
      (Homeomorph.sumCongr Homeomorph.ulift (Homeomorph.refl _))).isQuotientMap
    convert this using 1
    funext q
    rcases q with ⟨w, _ | _⟩ <;> rfl
  act_pt n A w y := by
    rcases y with ⟨c⟩
    induction c using Quot.ind with
    | mk M => exact S.act_pt n A w M _ rfl
  σ_pt n p l h w v y := by
    rcases y with ⟨c⟩
    induction c using Quot.ind with
    | mk M => exact S.σ_pt n p l h w v M _ (inclMatrix_castAdd h M.1) (inclMatrix_natAdd h M.1)

/-- `e_{G,V} = σ_G(u_{G,V})` on generators: the stable tautological class is the stabilization,
in `Σ^∞_+ L_{G,V}`, of the `G`-fixed class `[Id_V] ∈ L(V, V)/G`. -/
theorem stableTautologicalClass_eq_stabilization (F : Frame U ρU)
    (S : SemifreeSuspension.{u} F.ρ) :
    stableTautologicalClass ρU F S = S.toSuspensionSpectrum.stabilization ρU F
      (ULift.up (Quot.mk _ ⟨1, by simp only [Matrix.conjTranspose_one, Matrix.mul_one]⟩))
      (fun g => congrArg ULift.up (Quot.sound ⟨g, (mul_one _).trans (one_mul _).symm⟩).symm) :=
  rfl

end Tautological

end OrthogonalSpectrum.EquivalenceSanity

namespace OrthogonalSpectrum.EquivalenceSanity

open StiefelSuspension

/-- `Σ^∞_+ L_{G,V}` as a suspension spectrum `Σ^∞_+ Y` of the orthogonal space `Y = L_{G,V}`,
`Y(ℝⁿ) = L(V, ℝⁿ)/G`, for every representation `ρ : G →* O(k)`: level `n` is
`Sⁿ ∧ (L(V, ℝⁿ)/G)₊ = (ℝⁿ × L(V, ℝⁿ)/G)⁺`, `pt n w [φ] = w ∧ [φ]`, `A · [φ] = [A φ]` and
`σY [φ] = [ι φ]` (Schwede, Global homotopy theory, (4.1.10)). -/
noncomputable def stiefelSuspensionSpectrum {G : Type} [Group G] {k : ℕ} (ρ : G →* O(k)) :
    SuspensionSpectrum.{0} (EmbOrbits ρ) (fun _ A => actE ρ A) (fun _ _ _ h => inclE ρ h) where
  spectrum := suspensionSpectrum ρ
  pt := ptLev ρ
  continuous_pt := continuous_ptLev ρ
  pt_infty _ _ := rfl
  bijective n := bijective_ptLev ρ n
  isQuotientMap n := isQuotientMap_ptLev ρ n
  act_pt n A w y := by
    induction w using OnePoint.rec with
    | infty => rfl
    | coe a => rfl
  σ_pt _ _ _ _ _ _ _ := rfl

/-- `Σ^∞_+ B_gl C₂ = Σ^∞_+ L_{O(1),ℝ}` for the sign representation `V = ℝ` of `G = O(1) = {±1}`:
level `n` is `Sⁿ ∧ (L(ℝ, ℝⁿ)/O(1))₊ = Sⁿ ∧ ℝP^{n-1}₊`, with `O(n)` acting diagonally and the
structure maps concatenation on `ℝⁿ` and `[φ] ↦ [ι φ]` on lines. Not degenerate: level `1` has
the point `0 ∧ [Id_ℝ]` besides the base, and the point map is a bijection onto the
non-base points of every level.
Catalogue: ht-con-stabilization-map-from-the-equivariant-homotopy-set-of-an-or. -/
noncomputable def signSuspensionSpectrum :
    SuspensionSpectrum.{0} (EmbOrbits (MonoidHom.id O(1)))
      (fun _ A => actE (MonoidHom.id O(1)) A) (fun _ _ _ h => inclE (MonoidHom.id O(1)) h) :=
  stiefelSuspensionSpectrum (MonoidHom.id O(1))

end OrthogonalSpectrum.EquivalenceSanity
