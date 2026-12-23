import Canon.AlgebraicTopology.Spectrum.Orthogonal.SemifreeLevel
import Canon.AlgebraicTopology.Spectrum.Orthogonal.Diagram

open CategoryTheory Topology
open scoped OnePoint

universe u

noncomputable section

namespace OrthogonalEmbeddingSpace

section Level

variable {V W W' W'' : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W'] [InnerProductSpace ℝ W']
  [NormedAddCommGroup W''] [InnerProductSpace ℝ W'']

/-- The right action of `O(V)` on `O(V, W)` commutes with composition in `O`:
`f ∘ (x · g) = (f ∘ x) · g`.
See more: Schwede, Global homotopy theory, Construction 3.1.1 (pdf p. 247).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem precomp_comp (g : V ≃ₗᵢ[ℝ] V) (x : OrthogonalEmbeddingSpace V W)
    (f : OrthogonalEmbeddingSpace W W') : (precomp g x).comp f = precomp g (x.comp f) := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe p =>
    induction f using OnePoint.rec with
    | infty => rfl
    | coe q => exact congrArg OnePoint.some (Subtype.ext (Prod.ext
        (ContinuousLinearMap.ext fun _ => rfl) rfl))

/-- `Id_W ∘ x = x` in `O` (Schwede's identity `(0, Id_W)`).
See more: Schwede, Global homotopy theory, Construction 3.1.1 (pdf p. 247).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem comp_id' (x : OrthogonalEmbeddingSpace V W) : x.comp (id W) = x := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe p => exact congrArg OnePoint.some (Subtype.ext (Prod.ext
      (ContinuousLinearMap.ext fun _ => rfl) (add_zero _)))

/-- `x ∘ Id_V = x` in `O`.
See more: Schwede, Global homotopy theory, Construction 3.1.1 (pdf p. 247).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem id_comp' (x : OrthogonalEmbeddingSpace V W) : (id V).comp x = x := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe p => exact congrArg OnePoint.some (Subtype.ext (Prod.ext
      (ContinuousLinearMap.ext fun _ => rfl)
      ((congrArg (· + _) (map_zero _)).trans (zero_add _))))

/-- Composition in `O` is associative.
See more: Schwede, Global homotopy theory, Construction 3.1.1 (pdf p. 247).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem comp_assoc' (x : OrthogonalEmbeddingSpace V W) (f : OrthogonalEmbeddingSpace W W')
    (f' : OrthogonalEmbeddingSpace W' W'') : (x.comp f).comp f' = x.comp (f.comp f') := by
  induction x using OnePoint.rec <;> induction f using OnePoint.rec <;>
    induction f' using OnePoint.rec
  case coe.coe.coe p q r =>
    refine congrArg OnePoint.some (Subtype.ext (Prod.ext rfl ?_))
    exact (congrArg (· + _) (map_add _ _ _)).trans (add_assoc _ _ _)
  all_goals rfl

/-- The action of `O` on the levels of `F_{G,V} = O(V, −) ∧_G S⁰`:
`O(V, W)/G × O(W, W') → O(V, W')/G`, `[x] ↦ [f ∘ x]` (in `O`'s diagrammatic order `x.comp f`);
well defined because `f ∘ (x · g) = (f ∘ x) · g`. The class of `∞` goes to the class of `∞`, and
so does everything when `f = ∞`. Continuity is not claimed here.
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf pp. 378-379).
See more: Schwede, Global homotopy theory, Construction 3.1.1 (pdf p. 247).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
def SemifreeLevel.act {G : Type*} [Group G] {ρ : G →* (V ≃ₗᵢ[ℝ] V)} (x : SemifreeLevel W ρ)
    (f : OrthogonalEmbeddingSpace W W') : SemifreeLevel W' ρ :=
  Quot.map (fun y => y.comp f) (fun y _ ⟨g, hg⟩ => ⟨g, by rw [hg]; exact precomp_comp _ y f⟩) x

variable {G : Type*} [Group G] {ρ : G →* (V ≃ₗᵢ[ℝ] V)}

/-- The action fixes the base point: acting by any `f : O(W, W')` on the base point of the level
at `W` gives the base point of the level at `W'`.
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf pp. 378-379).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem SemifreeLevel.act_base (f : OrthogonalEmbeddingSpace W W') :
    (SemifreeLevel.base W ρ).act f = SemifreeLevel.base W' ρ :=
  rfl

/-- The base point `∞` of `O(W, W')` acts as the constant map to the base point.
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf pp. 378-379).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem SemifreeLevel.act_infty (x : SemifreeLevel W ρ) :
    x.act (∞ : OrthogonalEmbeddingSpace W W') = SemifreeLevel.base W' ρ := by
  obtain ⟨y⟩ := x
  induction y using OnePoint.rec <;> rfl

/-- The identity of `W` acts as the identity of `O(V, W)/G`.
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf pp. 378-379).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem SemifreeLevel.act_id (x : SemifreeLevel W ρ) : x.act (id W) = x := by
  obtain ⟨y⟩ := x
  exact congrArg (Quot.mk _) (comp_id' y)

/-- The action is associative: `[x] ↦ [f ∘ x] ↦ [f' ∘ f ∘ x]`.
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf pp. 378-379).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem SemifreeLevel.act_comp (x : SemifreeLevel W ρ) (f : OrthogonalEmbeddingSpace W W')
    (f' : OrthogonalEmbeddingSpace W' W'') : (x.act f).act f' = x.act (f.comp f') := by
  obtain ⟨y⟩ := x
  exact congrArg (Quot.mk _) (comp_assoc' y f f')

variable (ρ) in
/-- The generator of `F_{G,V} = O(V, −) ∧_G S⁰` in level `V`: the class of `Id_V = (0, Id_V)` in
`O(V, V)/G`, the image of the non-base point of `S⁰` under `Id ∧ − : S⁰ → O(V, V) ∧_G S⁰`.
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf p. 379).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
def SemifreeLevel.unit : SemifreeLevel V ρ :=
  Quot.mk _ (id V)

/-- Every point of `O(V, W)/G` comes from the generator: `[x] = x ∘ [Id_V]`.
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf p. 379).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem SemifreeLevel.unit_act (x : OrthogonalEmbeddingSpace V W) :
    (SemifreeLevel.unit ρ).act x = Quot.mk _ x :=
  congrArg (Quot.mk _) (id_comp' x)

end Level

/-- An isometry `g` of `V`, as the point `(0, g)` of `O(V, V)` (the functor `I → O`),
composed before `x` is the right action `x · g`.
See more: Schwede, Global homotopy theory, Construction 3.1.1 (pdf p. 247).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem isometry_comp {V W : LinearIsometryEquivCat.{u}} (g : V ⟶ V)
    (x : OrthogonalEmbeddingSpace V.carrier W.carrier) :
    (LinearIsometryEquivCat.toOrthogonalEmbeddingCat.map g :
      OrthogonalEmbeddingSpace V.carrier V.carrier).comp x = precomp g x := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe p => exact congrArg OnePoint.some (Subtype.ext (Prod.ext
      (ContinuousLinearMap.ext fun _ => rfl)
      ((congrArg (· + _) (map_zero _)).trans (zero_add _))))

/-- The map `f♭(W) : O(V, W) ∧_G S⁰ = O(V, W)/G → X(W)`, `[x] ↦ act(a, x)`, of a coordinate-free
orthogonal spectrum `X` and a `G`-fixed point `a` of `X(V)` (a based `G`-map `S⁰ → X(V)`, the
`G`-action on `X(V)` through `ρ` and `I → O`): the composite
`O(V, W) ∧_G S⁰ → O(V, W) ∧_G X(V) → X(W)` of the print at `A = S⁰`. Well defined because `a` is
fixed. Continuity is not claimed here.
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf p. 379).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
def SemifreeLevel.lift (X : CoordinateFreeOrthogonalSpectrum.{u}) {V W : LinearIsometryEquivCat.{u}}
    {G : Type*} [Group G] {ρ : G →* (V.carrier ≃ₗᵢ[ℝ] V.carrier)} (a : X.X V)
    (ha : ∀ g, X.act V V a
      (LinearIsometryEquivCat.toOrthogonalEmbeddingCat.map (show V ⟶ V from ρ g)) = a) :
    SemifreeLevel W.carrier ρ → X.X W :=
  Quot.lift (fun x => X.act V W a x) fun x y ⟨g, hg⟩ => by
    have h := X.act_comp V V W a
      (LinearIsometryEquivCat.toOrthogonalEmbeddingCat.map (show V ⟶ V from ρ g))
      x
    rw [ha g] at h
    rw [h, hg]
    exact congrArg (fun z => X.act V W a z)
      (isometry_comp (show V ⟶ V from ρ g) x)

section Lift

variable (X : CoordinateFreeOrthogonalSpectrum.{u}) {V W W' : LinearIsometryEquivCat.{u}}
  {G : Type*} [Group G] {ρ : G →* (V.carrier ≃ₗᵢ[ℝ] V.carrier)} (a : X.X V)
  (ha : ∀ g, X.act V V a
    (LinearIsometryEquivCat.toOrthogonalEmbeddingCat.map (show V ⟶ V from ρ g)) = a)

/-- The composite `S⁰ → O(V, V) ∧_G S⁰ = (F_{G,V}S⁰)(V) → X(V)` is the given map: `f♭` sends
the generator `[Id_V]` to `a`.
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf p. 379).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem SemifreeLevel.lift_unit : SemifreeLevel.lift X (W := V) a ha (SemifreeLevel.unit ρ) = a :=
  X.act_id V a

/-- `f♭` commutes with the actions of `O`: `f♭(W')([f ∘ x]) = act(f♭(W)[x], f)`, so the maps
`f♭(W)` are the levels of a morphism of orthogonal spectra.
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf p. 379).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem SemifreeLevel.lift_act (x : SemifreeLevel W.carrier ρ)
    (f : OrthogonalEmbeddingSpace W.carrier W'.carrier) :
    SemifreeLevel.lift X a ha (x.act f) =
      X.act W W' (SemifreeLevel.lift X a ha x) f := by
  obtain ⟨y⟩ := x
  exact (X.act_comp V W W' a y f).symm

end Lift

section Continuity

/-- A map `OnePoint A × OnePoint B → OnePoint C` extending a proper `f`, `∞` absorbing,
is continuous.
See more: Schwede, Global homotopy theory, Construction 3.1.1 (pdf p. 247).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem continuous_prod_of_proper {A B C : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace C] {F : OnePoint A × OnePoint B → OnePoint C}
    {f : A × B → C} (hf : Continuous f)
    (hF : ∀ (x : A) (y : B), F ((x : OnePoint A), (y : OnePoint B)) = f (x, y))
    (hF₁ : ∀ y, F (∞, y) = ∞) (hF₂ : ∀ x, F (x, ∞) = ∞)
    (hK : ∀ K : Set C, IsCompact K → ∃ K₁ : Set A, ∃ K₂ : Set B, IsClosed K₁ ∧ IsCompact K₁ ∧
      IsClosed K₂ ∧ IsCompact K₂ ∧ ∀ x y, f (x, y) ∈ K → x ∈ K₁ ∧ y ∈ K₂) :
    Continuous F := by
  rw [continuous_iff_continuousAt]
  rintro ⟨a, b⟩
  induction a using OnePoint.rec with
  | infty =>
    rw [ContinuousAt, hF₁, OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
    rintro s ⟨-, hs⟩
    obtain ⟨K₁, K₂, hK₁c, hK₁k, -, -, hK⟩ := hK s hs
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      (OnePoint.hasBasis_nhds_infty.mem_of_mem ⟨hK₁c, hK₁k⟩)]
    rintro ⟨a', b'⟩ ha
    induction a' using OnePoint.rec with
    | infty => exact Or.inr (hF₁ b')
    | coe x =>
      induction b' using OnePoint.rec with
      | infty => exact Or.inr (hF₂ _)
      | coe y =>
        refine Or.inl ⟨f (x, y), fun h => ?_, (hF x y).symm⟩
        rcases ha with ⟨x', hx', hxx⟩ | ha
        · exact hx' (by rw [OnePoint.coe_injective hxx]; exact (hK x y h).1)
        · exact OnePoint.coe_ne_infty x ha
  | coe x =>
    induction b using OnePoint.rec with
    | infty =>
      rw [ContinuousAt, hF₂, OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
      rintro s ⟨-, hs⟩
      obtain ⟨K₁, K₂, -, -, hK₂c, hK₂k, hK⟩ := hK s hs
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (OnePoint.hasBasis_nhds_infty.mem_of_mem ⟨hK₂c, hK₂k⟩)]
      rintro ⟨a', b'⟩ hb
      induction a' using OnePoint.rec with
      | infty => exact Or.inr (hF₁ b')
      | coe x' =>
        induction b' using OnePoint.rec with
        | infty => exact Or.inr (hF₂ _)
        | coe y =>
          refine Or.inl ⟨f (x', y), fun h => ?_, (hF x' y).symm⟩
          rcases hb with ⟨y', hy', hyy⟩ | hb
          · exact hy' (by rw [OnePoint.coe_injective hyy]; exact (hK x' y h).2)
          · exact OnePoint.coe_ne_infty y hb
    | coe y =>
      have hc : ContinuousAt (F ∘ Prod.map ((↑) : A → OnePoint A) ((↑) : B → OnePoint B))
          (x, y) := by
        have : F ∘ Prod.map ((↑) : A → OnePoint A) ((↑) : B → OnePoint B) = (↑) ∘ f :=
          funext fun p => hF p.1 p.2
        rw [this]
        exact (OnePoint.continuous_coe.comp hf).continuousAt
      exact ((OnePoint.isOpenEmbedding_coe.prodMap
        OnePoint.isOpenEmbedding_coe).continuousAt_iff).mp hc

/-- `ξ(A, B)` is closed in `(A →L[ℝ] B) × B`.
See more: Schwede, Global homotopy theory, Construction 3.1.1 (pdf p. 246).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem isClosed_bundle (A B : Type u) [NormedAddCommGroup A]
    [InnerProductSpace ℝ A] [NormedAddCommGroup B] [InnerProductSpace ℝ B] :
    IsClosed {p : (A →L[ℝ] B) × B | (∀ v, ‖p.1 v‖ = ‖v‖) ∧ ∀ v, inner ℝ (p.1 v) p.2 = 0} := by
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine (isClosed_iInter fun v => isClosed_eq ?_ continuous_const).inter
    (isClosed_iInter fun v => isClosed_eq ?_ continuous_const)
  · exact ((ContinuousLinearMap.apply ℝ B v).continuous.comp continuous_fst).norm
  · exact ((ContinuousLinearMap.apply ℝ B v).continuous.comp continuous_fst).inner continuous_snd

/-- The parts `‖w‖ ≤ R` of `ξ(A, B)` are closed and compact.
See more: Schwede, Global homotopy theory, Construction 3.1.1 (pdf p. 246).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem isClosed_isCompact_bundle (A B : Type u)
    [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A] [NormedAddCommGroup B]
    [InnerProductSpace ℝ B] [FiniteDimensional ℝ B] (R : ℝ) :
    IsClosed {p : OrthogonalComplementBundle A B | ‖p.1.2‖ ≤ R} ∧
      IsCompact {p : OrthogonalComplementBundle A B | ‖p.1.2‖ ≤ R} := by
  have hc : IsClosed {p : OrthogonalComplementBundle A B | ‖p.1.2‖ ≤ R} :=
    isClosed_le (continuous_snd.comp continuous_subtype_val).norm continuous_const
  refine ⟨hc, ?_⟩
  rw [Subtype.isCompact_iff]
  refine (isCompact_closedBall (0 : (A →L[ℝ] B) × B) (max 1 R)).of_isClosed_subset
    (((isClosed_bundle A B).isClosedEmbedding_subtypeVal).isClosedMap _ hc) ?_
  rintro _ ⟨p, hp, rfl⟩
  rw [mem_closedBall_zero_iff, norm_prod_le_iff]
  exact ⟨(ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      rw [p.2.1 v, one_mul]).trans (le_max_left _ _), hp.trans (le_max_right _ _)⟩

/-- For `(φ, w) ∈ ξ(A, B)`: `‖φ x + w‖ ≥ ‖x‖` and `‖φ x + w‖ ≥ ‖w‖`.
See more: Schwede, Global homotopy theory, Construction 3.1.1 (pdf p. 246).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem norm_le_norm_apply_add {A B : Type u}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A] [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    (p : OrthogonalComplementBundle A B) (x : A) :
    ‖x‖ ≤ ‖p.1.1 x + p.1.2‖ ∧ ‖p.1.2‖ ≤ ‖p.1.1 x + p.1.2‖ := by
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_real (p.2.2 x)
  rw [p.2.1 x] at h
  have h1 := norm_nonneg x
  have h2 := norm_nonneg p.1.2
  have h3 := norm_nonneg (p.1.1 x + p.1.2)
  constructor <;> nlinarith

/-- For `(φ, v) ∈ ξ(A, B)` and `(ψ, w) ∈ ξ(B, C)`: `ψ v + w ⊥ ψ φ(A)`.
See more: Schwede, Global homotopy theory, Construction 3.1.1 (pdf p. 247).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem inner_comp_bundle {A B C : Type u}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A] [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [NormedAddCommGroup C] [InnerProductSpace ℝ C] (p : OrthogonalComplementBundle A B)
    (q : OrthogonalComplementBundle B C) (u : A) :
    inner ℝ ((q.1.1.comp p.1.1) u) (q.1.1 p.1.2 + q.1.2) = 0 := by
  have hq : ∀ a b, inner ℝ (q.1.1 a) (q.1.1 b) = inner ℝ a b :=
    (⟨q.1.1.toLinearMap, q.2.1⟩ : B →ₗᵢ[ℝ] C).inner_map_map
  simp only [ContinuousLinearMap.comp_apply, inner_add_right, hq, p.2.2, q.2.2, add_zero]

/-- Composition `O(A, B) × O(B, C) → O(A, C)` is continuous.
See more: Schwede, Global homotopy theory, Construction 3.1.1 (pdf p. 247).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem continuous_comp' (A B C : Type u)
    [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A] [NormedAddCommGroup B]
    [InnerProductSpace ℝ B] [FiniteDimensional ℝ B] [NormedAddCommGroup C] [InnerProductSpace ℝ C]
    [FiniteDimensional ℝ C] :
    Continuous fun p : OrthogonalEmbeddingSpace A B × OrthogonalEmbeddingSpace B C =>
      p.1.comp p.2 := by
  have hcont : Continuous fun r : OrthogonalComplementBundle A B ×
      OrthogonalComplementBundle B C => (r.2.1.1.comp r.1.1.1, r.2.1.1 r.1.1.2 + r.2.1.2) := by
    have h₁ := continuous_subtype_val.comp (continuous_fst : Continuous
      fun r : OrthogonalComplementBundle A B × OrthogonalComplementBundle B C => r.1)
    have h₂ := continuous_subtype_val.comp (continuous_snd : Continuous
      fun r : OrthogonalComplementBundle A B × OrthogonalComplementBundle B C => r.2)
    exact ((continuous_fst.comp h₂).clm_comp (continuous_fst.comp h₁)).prodMk
      (((continuous_fst.comp h₂).clm_apply (continuous_snd.comp h₁)).add (continuous_snd.comp h₂))
  refine continuous_prod_of_proper (f := fun r : OrthogonalComplementBundle A B ×
      OrthogonalComplementBundle B C =>
    (⟨(r.2.1.1.comp r.1.1.1, r.2.1.1 r.1.1.2 + r.2.1.2), fun u => (r.2.2.1 _).trans (r.1.2.1 u),
      inner_comp_bundle r.1 r.2⟩ : OrthogonalComplementBundle A C))
    (hcont.subtype_mk _) (fun _ _ => rfl)
    (fun y => by cases y <;> rfl) (fun x => by cases x <;> rfl) fun K hK => ?_
  obtain ⟨R, hR⟩ :=
    (hK.image (continuous_snd.comp continuous_subtype_val)).isBounded.subset_closedBall 0
  refine ⟨_, _, (isClosed_isCompact_bundle A B R).1, (isClosed_isCompact_bundle A B R).2,
    (isClosed_isCompact_bundle B C R).1, (isClosed_isCompact_bundle B C R).2, fun p q h => ?_⟩
  have hR' : ‖q.1.1 p.1.2 + q.1.2‖ ≤ R := mem_closedBall_zero_iff.1 (hR ⟨_, h, rfl⟩)
  exact ⟨(norm_le_norm_apply_add q p.1.2).1.trans hR', (norm_le_norm_apply_add q p.1.2).2.trans hR'⟩

/-- `O(A, B)` is locally compact (`ξ(A, B)` is closed in a finite-dimensional space).
See more: Schwede, Global homotopy theory, Construction 3.1.1 (pdf p. 246).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem locallyCompactSpace' (A B : Type u)
    [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A] [NormedAddCommGroup B]
    [InnerProductSpace ℝ B] [FiniteDimensional ℝ B] :
    LocallyCompactSpace (OrthogonalEmbeddingSpace A B) :=
  have : LocallyCompactSpace (OrthogonalComplementBundle A B) :=
    (isClosed_bundle A B).locallyCompactSpace
  inferInstanceAs (LocallyCompactSpace (OnePoint _))

/-- The action `O(V, W)/G × O(W, W') → O(V, W')/G` is continuous (composition in `O` is, and
`O(W, W')` is locally compact, so the quotient map times it is a quotient map).
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf pp. 378-379).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem SemifreeLevel.continuous_act {V W W' : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [NormedAddCommGroup W'] [InnerProductSpace ℝ W']
    [FiniteDimensional ℝ W'] {G : Type*} [Group G] {ρ : G →* (V ≃ₗᵢ[ℝ] V)} :
    Continuous fun p : SemifreeLevel W ρ × OrthogonalEmbeddingSpace W W' => p.1.act p.2 := by
  have := locallyCompactSpace' W W'
  refine isQuotientMap_quot_mk.continuous_lift_prod_left
    (g := fun p : SemifreeLevel W ρ × OrthogonalEmbeddingSpace W W' => p.1.act p.2) ?_
  exact continuous_quot_mk.comp (continuous_comp' V W W')

end Continuity

/-- The semifree orthogonal spectrum `F_{G,V} = F_{G,V} S⁰ = O(V, −) ∧_G S⁰` with pinned levels,
as a coordinate-free orthogonal spectrum: level `W` is `O(V, W)/G`, based at the class of `∞`,
and `O(W, W')` acts by `[x] ↦ [f ∘ x]`. `G` is any group and `ρ` need not be continuous (the
print: `G` compact Lie, `V` a `G`-representation). Not claimed: that it is
`OrthogonalSpectrum.semifreeSpectrum`, or left adjoint to evaluation at `V`.
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf pp. 378-379).
See more: Schwede, Global homotopy theory, Definition 3.1.3 (pdf p. 247).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
def semifreeLevelSpectrum {V : LinearIsometryEquivCat.{u}} {G : Type*} [Group G]
    (ρ : G →* (V.carrier ≃ₗᵢ[ℝ] V.carrier)) : CoordinateFreeOrthogonalSpectrum.{u} where
  X W := SemifreeLevel W.carrier ρ
  base W := SemifreeLevel.base W.carrier ρ
  act _ _ x f := x.act f
  continuous_act _ _ := SemifreeLevel.continuous_act
  act_base _ _ f := SemifreeLevel.act_base f
  act_infty _ _ x := SemifreeLevel.act_infty x
  act_id _ x := SemifreeLevel.act_id x
  act_comp _ _ _ x f g := SemifreeLevel.act_comp x f g

/-- The morphism `f♭ : F_{G,V} S⁰ → X` of a `G`-fixed point `a` of `X(V)` (a based `G`-map
`S⁰ → X(V)`): in level `W` the map `SemifreeLevel.lift`, `[x] ↦ act(a, x)`.
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf p. 379).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
def SemifreeLevel.liftHom (X : CoordinateFreeOrthogonalSpectrum.{u})
    {V : LinearIsometryEquivCat.{u}} {G : Type*} [Group G]
    {ρ : G →* (V.carrier ≃ₗᵢ[ℝ] V.carrier)} (a : X.X V)
    (ha : ∀ g, X.act V V a
      (LinearIsometryEquivCat.toOrthogonalEmbeddingCat.map (show V ⟶ V from ρ g)) = a) :
    CoordinateFreeOrthogonalSpectrum.Hom (semifreeLevelSpectrum ρ) X where
  f W := SemifreeLevel.lift X (W := W) a ha
  continuous_f W := continuous_quot_lift _ ((X.continuous_act V W).comp
    (continuous_const.prodMk continuous_id))
  f_base W := X.act_infty V W a
  f_act _ _ x g := SemifreeLevel.lift_act X a ha x g

end OrthogonalEmbeddingSpace
