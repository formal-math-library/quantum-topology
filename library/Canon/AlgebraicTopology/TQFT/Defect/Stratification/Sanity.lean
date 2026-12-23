import Canon.AlgebraicTopology.TQFT.Defect.Stratification
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.NumberTheory.Real.Irrational

universe u v

namespace CategoryTheory

open MonoidalCategory

section Rigid

variable {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞]

/-- A rigid pairing `ε : Y ⊗ X ⟶ 𝟙` (`ExactPairing X Y`) exhibits `X` as a weak left dual of `Y`. -/
theorem isWeakLeftDual_evaluation (X Y : 𝒞) [ExactPairing X Y] : IsWeakLeftDual (ε_ X Y) := by
  intro D
  have h : (fun f : D ⟶ X => Y ◁ f ≫ ε_ X Y) =
      ⇑(((Iso.refl D).homCongr (ρ_ X).symm).trans (tensorLeftHomEquiv D X Y (𝟙_ 𝒞)).symm) := by
    funext f
    change _ = Y ◁ (𝟙 D ≫ f ≫ (ρ_ X).inv) ≫ (α_ _ _ _).inv ≫ ε_ X Y ▷ _ ≫ (λ_ _).hom
    monoidal
  rw [h]
  exact Equiv.bijective _

/-- A rigid pairing `ε : Y ⊗ X ⟶ 𝟙` (`ExactPairing X Y`) exhibits `Y` as a weak right dual of
`X`. -/
theorem isWeakRightDual_evaluation (X Y : 𝒞) [ExactPairing X Y] : IsWeakRightDual (ε_ X Y) := by
  intro D
  have h : (fun f : D ⟶ Y => f ▷ X ≫ ε_ X Y) =
      ⇑(((Iso.refl D).homCongr (λ_ Y).symm).trans (tensorRightHomEquiv D X Y (𝟙_ 𝒞)).symm) := by
    funext f
    change _ = (𝟙 D ≫ f ≫ (λ_ Y).inv) ▷ X ≫ (α_ _ _ _).hom ≫ _ ◁ ε_ X Y ≫ (ρ_ _).hom
    monoidal
  rw [h]
  exact Equiv.bijective _

end Rigid

section Types

/-- The unique pairing `Bool ⊗ PUnit ⟶ 𝟙` in `Type`. -/
def boolUnitPairing : (Bool : Type) ⊗ (PUnit.{1} : Type) ⟶ 𝟙_ Type := ↾fun _ => PUnit.unit

/-- The unique pairing `PUnit ⊗ Bool ⟶ 𝟙` in `Type`. -/
def unitBoolPairing : (PUnit.{1} : Type) ⊗ (Bool : Type) ⟶ 𝟙_ Type := ↾fun _ => PUnit.unit

/-- The unique pairing `Bool ⊗ PEmpty ⟶ 𝟙` in `Type`. -/
def boolEmptyPairing : (Bool : Type) ⊗ (PEmpty.{1} : Type) ⟶ 𝟙_ Type := ↾fun _ => PUnit.unit

/-- In `Type`, `Bool × PUnit → PUnit` exhibits the terminal `PUnit` as a weak left dual of
`Bool`. -/
theorem isWeakLeftDual_boolUnitPairing : IsWeakLeftDual boolUnitPairing := by
  intro D
  refine ⟨fun f g _ => ConcreteCategory.hom_ext _ _ fun _ => Subsingleton.elim (α := PUnit.{1}) _ _,
    fun g => ⟨↾fun _ => PUnit.unit,
      ConcreteCategory.hom_ext _ _ fun _ => Subsingleton.elim (α := PUnit.{1}) _ _⟩⟩

/-- In `Type`, `Bool × PEmpty → PUnit` does not exhibit `PEmpty` as a weak left dual of `Bool`:
no map `PUnit → PEmpty` gives the pairing `Bool × PUnit → PUnit`. -/
theorem not_isWeakLeftDual_boolEmptyPairing : ¬ IsWeakLeftDual boolEmptyPairing := by
  intro h
  obtain ⟨f, -⟩ := (h PUnit.{1}).2 (↾fun _ => PUnit.unit)
  exact (f PUnit.unit).elim

/-- In `Type`, `Bool × PUnit → PUnit` does not exhibit `Bool` as a weak right dual of `PUnit`:
the two points `PUnit → Bool` give the same pairing. -/
theorem not_isWeakRightDual_boolUnitPairing : ¬ IsWeakRightDual boolUnitPairing := by
  intro h
  have h1 := (h PUnit.{1}).1 (a₁ := ↾fun _ => true) (a₂ := ↾fun _ => false)
    (ConcreteCategory.hom_ext _ _ fun _ => Subsingleton.elim (α := PUnit.{1}) _ _)
  have h2 := ConcreteCategory.congr_hom h1 PUnit.unit
  simp at h2

/-- In `Type`, `PUnit × Bool → PUnit` exhibits the terminal `PUnit` as a weak right dual of
`Bool`. -/
theorem isWeakRightDual_unitBoolPairing : IsWeakRightDual unitBoolPairing := by
  intro D
  refine ⟨fun f g _ => ConcreteCategory.hom_ext _ _ fun _ => Subsingleton.elim (α := PUnit.{1}) _ _,
    fun g => ⟨↾fun _ => PUnit.unit,
      ConcreteCategory.hom_ext _ _ fun _ => Subsingleton.elim (α := PUnit.{1}) _ _⟩⟩

end Types

section ModuleCat

open scoped TensorProduct

/-- Test (Lurie, Higher Algebra, Remark 5.2.5.7): in `ModuleCat κ`, `μ : V ⊗ W ⟶ κ` exhibits
`W` as a weak left dual of `V` iff `w ↦ μ(- ⊗ w)` is a bijection `W → Hom_κ(V, κ)`, for every `V`
(infinite-dimensional included). -/
theorem isWeakLeftDual_iff_bijective_moduleCat {κ : Type u} [Field κ] {V W : ModuleCat.{u} κ}
    (μ : V ⊗ W ⟶ 𝟙_ (ModuleCat κ)) :
    IsWeakLeftDual μ ↔ Function.Bijective fun w : W =>
      (μ.hom : V ⊗[κ] W →ₗ[κ] κ) ∘ₗ (TensorProduct.mk κ V W).flip w := by
  set Φ : W →ₗ[κ] V →ₗ[κ] κ := (TensorProduct.curry μ.hom).flip
  have hΦ : (fun w : W => (μ.hom : V ⊗[κ] W →ₗ[κ] κ) ∘ₗ (TensorProduct.mk κ V W).flip w) = Φ := by
    funext w; ext v; rfl
  have key : ∀ (Y' : ModuleCat.{u} κ) (f : Y' ⟶ W) (v : V) (y : Y'),
      (V ◁ f ≫ μ).hom (v ⊗ₜ y) = Φ (f.hom y) v := fun _ _ _ _ => rfl
  rw [hΦ]
  constructor
  · intro h
    refine ⟨fun w₁ w₂ hw => ?_, fun φ => ?_⟩
    · have h1 := (h (𝟙_ (ModuleCat κ))).1
        (a₁ := ModuleCat.ofHom (LinearMap.toSpanSingleton κ W w₁))
        (a₂ := ModuleCat.ofHom (LinearMap.toSpanSingleton κ W w₂))
        (ModuleCat.MonoidalCategory.tensor_ext fun v r => by
          rw [key, key]
          change Φ (r • w₁) v = Φ (r • w₂) v
          rw [map_smul, map_smul, hw])
      have h2 := congrArg (fun g => g.hom (1 : κ)) h1
      change (1 : κ) • w₁ = (1 : κ) • w₂ at h2
      simpa using h2
    · obtain ⟨f, hf⟩ := (h (𝟙_ (ModuleCat κ))).2 ((ρ_ V).hom ≫ ModuleCat.ofHom φ)
      refine ⟨f.hom (1 : κ), LinearMap.ext fun v => ?_⟩
      have h2 := congrArg (fun g => g.hom (v ⊗ₜ (1 : κ))) hf
      simp only at h2
      rw [key] at h2
      rw [h2]
      simp [ModuleCat.MonoidalCategory.rightUnitor_hom_apply]
  · intro hb Y'
    refine ⟨fun f₁ f₂ hf => ?_, fun g => ?_⟩
    · ext y
      apply hb.1
      ext v
      rw [← key, ← key]
      exact congrArg (fun g : V ⊗ Y' ⟶ 𝟙_ _ => g.hom (v ⊗ₜ y)) hf
    · let e := LinearEquiv.ofBijective Φ hb
      refine ⟨ModuleCat.ofHom (e.symm.toLinearMap ∘ₗ (TensorProduct.curry g.hom).flip),
        ModuleCat.MonoidalCategory.tensor_ext fun v y => ?_⟩
      rw [key]
      change e (e.symm _) v = _
      rw [e.apply_symm_apply]
      rfl

/-- The evaluation pairing `V ⊗ Hom_κ(V, κ) ⟶ κ`, `v ⊗ φ ↦ φ v`, in `ModuleCat κ`. -/
noncomputable def evaluationPairing {κ : Type u} [Field κ] (V : ModuleCat.{u} κ) :
    V ⊗ ModuleCat.of κ (Module.Dual κ V) ⟶ 𝟙_ (ModuleCat κ) :=
  ModuleCat.ofHom (TensorProduct.lift (Module.Dual.eval κ V))

/-- The evaluation pairing exhibits `Hom_κ(V, κ)` as a weak left dual of any `V`. -/
theorem isWeakLeftDual_evaluationPairing {κ : Type u} [Field κ] (V : ModuleCat.{u} κ) :
    IsWeakLeftDual (evaluationPairing V) := by
  rw [isWeakLeftDual_iff_bijective_moduleCat]
  have : (fun w : Module.Dual κ V => (evaluationPairing V).hom ∘ₗ
      (TensorProduct.mk κ V (Module.Dual κ V)).flip w) = id := by
    funext w; ext v; rfl
  rw [this]
  exact Function.bijective_id

/-- Test, infinite-dimensional instance: for `ι` infinite, the evaluation pairing of
`V = ι →₀ κ` with `Hom_κ(V, κ)` is a weak left duality (`V` has no rigid dual). -/
theorem isWeakLeftDual_evaluationPairing_finsupp {κ : Type u} [Field κ] (ι : Type u)
    [Infinite ι] : IsWeakLeftDual (evaluationPairing (ModuleCat.of κ (ι →₀ κ))) :=
  isWeakLeftDual_evaluationPairing _

end ModuleCat

end CategoryTheory

section Manifolds

open Set Topology Manifold
open scoped Manifold ContDiff

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)

/-- The open unit ball of `ℝᵏ`, `k ≥ 1`, is not closed. -/
theorem not_isClosed_unitBall (k : ℕ) (hk : k ≠ 0) : ¬ IsClosed (Metric.ball (0 : 𝔼 k) 1) := by
  intro hc
  have hu := (show IsClopen (Metric.ball (0 : 𝔼 k) 1) from ⟨hc, Metric.isOpen_ball⟩).eq_univ
    ⟨0, Metric.mem_ball_self one_pos⟩
  have hv : EuclideanSpace.single (⟨0, Nat.pos_of_ne_zero hk⟩ : Fin k) (2 : ℝ) ∈
      Metric.ball (0 : 𝔼 k) 1 := hu ▸ mem_univ _
  norm_num [mem_ball_zero_iff] at hv

namespace Manifold.IsDiffeomorphicToOpenBall

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} {k : ℕ} {S : Set M}

/-- A set diffeomorphic to an open ball of positive dimension is not compact. -/
theorem not_isCompact (h : IsDiffeomorphicToOpenBall I k S) (hk : k ≠ 0) : ¬ IsCompact S := by
  obtain ⟨U, rfl, ⟨e⟩⟩ := h
  intro hc
  have : CompactSpace U := isCompact_iff_compactSpace.mp hc
  have := e.toHomeomorph.symm.compactSpace
  exact not_isClosed_unitBall k hk (isCompact_iff_compactSpace.mpr this).isClosed

/-- A set diffeomorphic to an open ball is nonempty. -/
theorem nonempty (h : IsDiffeomorphicToOpenBall I k S) : S.Nonempty := by
  obtain ⟨U, rfl, ⟨e⟩⟩ := h
  exact ⟨(e ⟨0, Metric.mem_ball_self one_pos⟩ : U).1, (e ⟨0, Metric.mem_ball_self one_pos⟩).2⟩

end Manifold.IsDiffeomorphicToOpenBall


/-- A knot (a smooth embedding `S¹ → M`) in a Hausdorff `3`-manifold is a defect. -/
theorem Manifold.Defect.exists_of_knot {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (𝔼 3) M] [IsManifold (𝓡 3) ∞ M] (k : Circle → M)
    (hk : IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ k) :
    ∃ D : Manifold.Defect 3 1 M, range D.emb = range k :=
  ⟨⟨Circle, k, hk, (isCompact_range hk.isEmbedding.continuous).isClosed⟩, rfl⟩

/-- Degenerate case: `M ⊂ M` is a defect of `M` (`d = n`). -/
theorem Manifold.Defect.exists_self (n : ℕ) (M : Type u) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (𝔼 n) M] [IsManifold (𝓡 n) ∞ M] :
    ∃ D : Manifold.Defect n n M, range D.emb = univ :=
  ⟨⟨M, id, IsSmoothEmbedding.id, range_id ▸ isClosed_univ⟩, range_id⟩

/-- Non-instance: the open unit interval of `ℝ` is not the image of a defect (not closed). -/
theorem Manifold.Defect.range_ne_unitBall (D : Manifold.Defect 1 1 (𝔼 1)) :
    range D.emb ≠ Metric.ball 0 1 := fun h =>
  not_isClosed_unitBall 1 one_ne_zero (h ▸ D.isClosed_range)

/-- The inclusion `W → M` of a defect is a proper map (a closed embedding). -/
theorem Manifold.Defect.isProperMap_emb {n d : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (𝔼 n) M] [IsManifold (𝓡 n) ∞ M] (D : Manifold.Defect n d M) : IsProperMap D.emb :=
  (IsClosedEmbedding.mk D.isSmoothEmbedding.isEmbedding D.isClosed_range).isProperMap

/-- Conversely, a smooth embedding `f : W → M` that is a proper map is the inclusion of a defect
(its image is closed). -/
theorem Manifold.Defect.exists_of_isProperMap {n d : ℕ} {M W : Type u} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (𝔼 n) M] [IsManifold (𝓡 n) ∞ M] [TopologicalSpace W]
    [ChartedSpace (𝔼 d) W] [IsManifold (𝓡 d) ∞ W]
    (f : W → M) (hf : IsSmoothEmbedding (𝓡 d) (𝓡 n) ∞ f) (hp : IsProperMap f) :
    ∃ D : Manifold.Defect n d M, range D.emb = range f :=
  ⟨⟨W, f, hf, hp.isClosedMap.isClosed_range⟩, rfl⟩

/-- Two defects of `M` with the same image have diffeomorphic submanifolds, compatibly with the
inclusions: `D₂.emb ∘ e = D₁.emb`. -/
theorem Manifold.Defect.exists_diffeomorph_of_range_eq {n d : ℕ} {M : Type u} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (𝔼 n) M] [IsManifold (𝓡 n) ∞ M] (D₁ D₂ : Manifold.Defect n d M)
    (h : range D₁.emb = range D₂.emb) :
    ∃ e : Diffeomorph (𝓡 d) (𝓡 d) D₁.W D₂.W ∞, ∀ w, D₂.emb (e w) = D₁.emb w := by
  set e : D₁.W ≃ₜ D₂.W := (D₁.isSmoothEmbedding.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr h)).trans D₂.isSmoothEmbedding.isEmbedding.toHomeomorph.symm
  have he : ∀ w, D₂.emb (e w) = D₁.emb w := fun w =>
    congrArg Subtype.val (D₂.isSmoothEmbedding.isEmbedding.toHomeomorph.apply_symm_apply
      ⟨D₁.emb w, h ▸ mem_range_self w⟩)
  have he' : ∀ w, D₁.emb (e.symm w) = D₂.emb w := fun w => by
    rw [← he (e.symm w), e.apply_symm_apply]
  refine ⟨{ toEquiv := e.toEquiv, contMDiff_toFun := ?_, contMDiff_invFun := ?_ }, he⟩
  · refine (ContMDiff.iff_comp_isImmersion D₂.isSmoothEmbedding.isImmersion).2
      ⟨e.continuous, ?_⟩
    have : D₂.emb ∘ e.toEquiv = D₁.emb := funext he
    rw [this]
    exact D₁.isSmoothEmbedding.contMDiff
  · refine (ContMDiff.iff_comp_isImmersion D₁.isSmoothEmbedding.isImmersion).2
      ⟨e.symm.continuous, ?_⟩
    have : D₁.emb ∘ e.toEquiv.symm = D₂.emb := funext he'
    rw [this]
    exact D₂.isSmoothEmbedding.contMDiff

/-- A curve at constant time `t` is horizontal. -/
theorem ChernSimons.isHorizontalContour_const_time {C : Type u} {S : Type v} (c : C → S) (t : ℝ) :
    ChernSimons.IsHorizontalContour fun s => (c s, t) :=
  ⟨t, by rintro _ ⟨s, rfl⟩; rfl⟩

/-- A vertical line `s ↦ (p, s)` is not horizontal. -/
theorem ChernSimons.not_isHorizontalContour_vertical {S : Type v} (p : S) :
    ¬ ChernSimons.IsHorizontalContour fun s : ℝ => (p, s) := by
  rintro ⟨t, ht⟩
  have h1 := ht (mem_range_self (t + 1))
  simp [ChernSimons.equalTimeSurface] at h1

/-- A contour visiting the times `0` and `1` is not horizontal. -/
theorem ChernSimons.not_isHorizontalContour_two_times {S : Type v} (p : S) :
    ¬ ChernSimons.IsHorizontalContour fun b : Bool => (p, if b then (1 : ℝ) else 0) := by
  rintro ⟨t, ht⟩
  have h0 : (0 : ℝ) = t := by simpa [ChernSimons.equalTimeSurface] using ht (mem_range_self false)
  have h1 : (1 : ℝ) = t := by simpa [ChernSimons.equalTimeSurface] using ht (mem_range_self true)
  linarith

end Manifolds

namespace PosetStratification

variable {A : Type u} [PartialOrder A] {X : Type v} [TopologicalSpace X]

/-- Strata with distinct indices are disjoint. -/
theorem disjoint_stratum (s : PosetStratification A X) {α β : A} (h : α ≠ β) :
    Disjoint (s.stratum α) (s.stratum β) :=
  Set.disjoint_left.mpr fun _ hα hβ => h ((Set.mem_singleton_iff.mp hα).symm.trans hβ)

/-- The strata cover `X`. -/
theorem iUnion_stratum (s : PosetStratification A X) : ⋃ α, s.stratum α = Set.univ :=
  Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨s.index x, rfl⟩

/-- The points whose index lies in an upper set form an open set. -/
theorem isOpen_index_preimage (s : PosetStratification A X) {U : Set A} (hU : IsUpperSet U) :
    IsOpen (s.index ⁻¹' U) :=
  s.continuous_index.isOpen_preimage _ (Topology.IsUpperSet.isOpen_iff_isUpperSet.2 hU)

/-- The closure of a stratum lies in the union of the strata of smaller or equal index. -/
theorem closure_stratum_subset (s : PosetStratification A X) (α : A) :
    closure (s.stratum α) ⊆ ⋃ β ≤ α, s.stratum β := by
  have h : IsClosed {x | s.index x ≤ α} :=
    ⟨s.isOpen_index_preimage (isLowerSet_Iic α).compl⟩
  have h' : s.stratum α ⊆ {x | s.index x ≤ α} := fun _ hx => (Set.mem_singleton_iff.1 hx).le
  exact fun x hx => Set.mem_iUnion₂.2 ⟨s.index x, closure_minimal h' h hx, rfl⟩

/-- The rationals are not the lower of two strata of the line: they are not closed. -/
theorem stratum_zero_ne_range_ratCast (s : PosetStratification (Fin 2) ℝ) :
    s.stratum 0 ≠ Set.range ((↑) : ℚ → ℝ) := by
  intro h
  have hc := s.closure_stratum_subset 0
  rw [h, Rat.denseRange_cast.closure_range] at hc
  obtain ⟨β, hβ, hx⟩ := Set.mem_iUnion₂.1 (hc (Set.mem_univ √2))
  rw [Fin.le_zero_iff.1 hβ, h] at hx
  exact irrational_sqrt_two hx

/-- A point is not the upper of two strata of the line: it is not open. -/
theorem stratum_one_ne_singleton (s : PosetStratification (Fin 2) ℝ) (x : ℝ) :
    s.stratum 1 ≠ {x} := by
  intro h
  refine not_isOpen_singleton x (h ▸ s.isOpen_index_preimage (U := {1}) fun a b hab ha => ?_)
  exact Fin.eq_one_of_ne_zero b fun hb => by simp_all

/-- The real line stratified over the poset `Fin 2 = {0 < 1}` by the origin and its
complement: `{0}` is the stratum `0`, `ℝ ∖ {0}` the stratum `1` (the cone on two points, the
closed point the lower stratum). -/
noncomputable def realOriginStratification : PosetStratification (Fin 2) ℝ where
  index x := if x = 0 then 0 else 1
  continuous_index := continuous_def.2 fun U hU => by
    have hU' : IsUpperSet U := Topology.IsUpperSet.isOpen_iff_isUpperSet.1 hU
    by_cases h0 : (0 : Fin 2) ∈ U
    · convert isOpen_univ
      exact Set.eq_univ_of_forall fun x => hU' (Fin.zero_le _) h0
    · by_cases h1 : (1 : Fin 2) ∈ U
      · convert isOpen_compl_singleton (x := (0 : ℝ))
        ext x
        by_cases hx : x = 0 <;> simp [hx]
        · exact h0
        · exact h1
      · convert isOpen_empty
        ext x
        by_cases hx : x = 0 <;> simp [hx]
        · exact h0
        · exact h1

/-- The strata of `realOriginStratification` are `{0}` and `ℝ ∖ {0}`, both nonempty. -/
theorem realOriginStratification_stratum :
    realOriginStratification.stratum 0 = {0} ∧ realOriginStratification.stratum 1 = {0}ᶜ := by
  constructor <;> ext x <;> by_cases hx : x = 0 <;>
    simp [stratum, realOriginStratification, hx]

/-- Degenerate case: over the one-point poset the only stratum is `X`. -/
theorem stratum_punit (X : Type v) [TopologicalSpace X] :
    (⟨fun _ => PUnit.unit, continuous_const⟩ : PosetStratification PUnit.{1} X).stratum
      PUnit.unit = Set.univ :=
  Set.eq_univ_of_forall fun _ => rfl

end PosetStratification

section DefectWitness

open Set Topology Manifold
open scoped Manifold ContDiff

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)

noncomputable section

namespace Manifold.Defect.CoordPlane

/-- `ℝᵈ × ℝᵏ ≅ ℝᵈ⁺ᵏ`, concatenating coordinates. -/
def concatEquiv (d k : ℕ) : (𝔼 d × 𝔼 k) ≃L[ℝ] 𝔼 (d + k) :=
  (((EuclideanSpace.equiv (Fin d) ℝ).toLinearEquiv.prodCongr
      (EuclideanSpace.equiv (Fin k) ℝ).toLinearEquiv).trans
    ((LinearEquiv.sumArrowLequivProdArrow (Fin d) (Fin k) ℝ ℝ).symm.trans
      ((LinearEquiv.funCongrLeft ℝ ℝ finSumFinEquiv.symm).trans
        (EuclideanSpace.equiv (Fin (d + k)) ℝ).symm.toLinearEquiv))).toContinuousLinearEquiv

/-- The coordinate plane `ℝᵈ ⊂ ℝᵈ⁺ᵏ`, `v ↦ (v, 0)`. -/
def coordInclusion (d k : ℕ) (v : 𝔼 d) : 𝔼 (d + k) := concatEquiv d k (v, 0)

/-- The coordinate inclusion is a smooth immersion, with complement `ℝᵏ`. -/
theorem isImmersion_coordInclusion (d k : ℕ) :
    IsImmersion (𝓡 d) (𝓡 (d + k)) ∞ (coordInclusion d k) := by
  refine ⟨𝔼 k, inferInstance, inferInstance, fun x => ?_⟩
  refine IsImmersionAtOfComplement.mk_of_continuousAt
    ((concatEquiv d k).continuous.comp (Continuous.prodMk_left 0)).continuousAt
    (concatEquiv d k) (chartAt (𝔼 d) x) (chartAt (𝔼 (d + k)) (coordInclusion d k x))
    (mem_chart_source _ x) (mem_chart_source _ _)
    (IsManifold.chart_mem_maximalAtlas x) (IsManifold.chart_mem_maximalAtlas _) ?_
  intro y _
  simp [coordInclusion, chartAt_self_eq]

/-- The coordinate inclusion is a topological embedding. -/
theorem isEmbedding_coordInclusion (d k : ℕ) : IsEmbedding (coordInclusion d k) :=
  (concatEquiv d k).toHomeomorph.isEmbedding.comp (isEmbedding_prodMkLeft 0)

/-- The coordinate plane `ℝᵈ × {0}` is closed in `ℝᵈ⁺ᵏ`. -/
theorem isClosed_range_coordInclusion (d k : ℕ) : IsClosed (range (coordInclusion d k)) := by
  have h : range (coordInclusion d k) = concatEquiv d k '' (univ ×ˢ {0}) := by
    ext z
    simp [coordInclusion, eq_comm]
  rw [h]
  exact (concatEquiv d k).toHomeomorph.isClosedMap _ (isClosed_univ.prod isClosed_singleton)

/-- The coordinate `d`-plane as a defect of `ℝᵈ⁺ᵏ`. -/
def coordPlaneDefect (d k : ℕ) : Manifold.Defect (d + k) d (𝔼 (d + k)) where
  W := 𝔼 d
  emb := coordInclusion d k
  isSmoothEmbedding := ⟨isImmersion_coordInclusion d k, isEmbedding_coordInclusion d k⟩
  isClosed_range := isClosed_range_coordInclusion d k

end Manifold.Defect.CoordPlane

open Manifold.Defect.CoordPlane in
/-- The straight line `ℝ ⊂ ℝ³`, `t ↦ (t, 0, 0)`, as a `1`-dimensional defect of the
`3`-manifold `ℝ³`: a properly embedded (non-compact) unknot, the smallest example of a
`1`-dimensional defect in a `3`-manifold; a proper, positive-codimension submanifold, not
`∅ ⊂ M` nor `M ⊂ M`.
Catalogue: qt-def-defect. -/
def Manifold.Defect.lineDefect_prepWitness : Manifold.Defect 3 1 (𝔼 3) := coordPlaneDefect 1 2

open Manifold.Defect.CoordPlane in
/-- The line is a proper subset of `ℝ³`: the point `(0, 0, 1)` is off it.
Catalogue: qt-def-defect. -/
theorem Manifold.Defect.range_lineDefect_prepWitness_ne_univ :
    range Manifold.Defect.lineDefect_prepWitness.emb ≠ univ := by
  intro h
  obtain ⟨v, hv⟩ := h.symm ▸ mem_univ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  have := congrArg (fun z : 𝔼 3 => z 2) hv
  have h2 : finSumFinEquiv.symm (2 : Fin (1 + 2)) = Sum.inr 1 := rfl
  simp [h2, Manifold.Defect.lineDefect_prepWitness, coordPlaneDefect, coordInclusion,
    concatEquiv] at this

/-- Inside the printed domain, non-compact `W`: the line `ℝ ⊂ ℝ³` is a proper embedding, and its
inclusion is not a homeomorphism onto `ℝ³`. -/
theorem Manifold.Defect.isProperMap_lineDefect_prepWitness :
    IsProperMap Manifold.Defect.lineDefect_prepWitness.emb ∧
      ¬ Function.Surjective Manifold.Defect.lineDefect_prepWitness.emb :=
  ⟨Manifold.Defect.isProperMap_emb _, fun hs =>
    Manifold.Defect.range_lineDefect_prepWitness_ne_univ hs.range_eq⟩

end

end DefectWitness

