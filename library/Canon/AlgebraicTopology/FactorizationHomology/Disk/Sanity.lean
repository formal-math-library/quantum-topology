import Canon.AlgebraicTopology.FactorizationHomology.Disk
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Canon.AlgebraicTopology.FactorizationHomology.Marked

open CategoryTheory MonoidalCategory Topology TopologicalSpace unitInterval

noncomputable section

/-- Euclidean `n`-space `ℝⁿ`. -/
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

namespace DiskSanity

variable {X B : Type*} [TopologicalSpace X] [TopologicalSpace B]

/-- `ℝⁿ` is a finite disjoint union of copies of `ℝⁿ` (one copy). -/
theorem isDiskUnion_euclidean (n : ℕ) : TopMfld.IsDiskUnion (TopMfld.euclidean n) :=
  ⟨1, ⟨(Homeomorph.uniqueProd (Fin 1) (𝔼 n)).symm⟩⟩

/-- `∅` (zero copies) and `ℝⁿ ⊔ ℝⁿ` are objects of `Disk_n`. -/
theorem isDiskUnion_empty_and_sum (n : ℕ) :
    TopMfld.IsDiskUnion (TopMfld.empty n) ∧
      TopMfld.IsDiskUnion (TopMfld.euclidean n ⊗ TopMfld.euclidean n) :=
  ⟨ObjectProperty.prop_unit _,
    ObjectProperty.prop_tensor (isDiskUnion_euclidean n) (isDiskUnion_euclidean n)⟩

/-- An embedding isotopic to a homeomorphism is an isotopy equivalence. -/
theorem isotopyEquivalence_of_joined_iso {n : ℕ} {M N : TopMfld n} (f : M ⟶ N) (φ : M ≅ N)
    (h : Joined f φ.hom) : TopMfld.isotopyEquivalence f := by
  refine ⟨φ.inv, ?_, ?_⟩
  · have := h.map (f := fun g : M ⟶ N ↦ g ≫ φ.inv)
      (((ContinuousMap.continuous_postcomp φ.inv.1).comp continuous_subtype_val).subtype_mk _)
    simpa using this
  · have := h.map (f := fun g : M ⟶ N ↦ φ.inv ≫ g)
      (((ContinuousMap.continuous_precomp φ.inv.1).comp continuous_subtype_val).subtype_mk _)
    simpa using this

/-- `inl : ℝⁿ ↪ ℝⁿ ⊔ ℝⁿ` is not an isotopy equivalence: an isotopy from `𝟙` to `inl ∘ g` would
move `inr 0` from the second copy into the first. For `n ≥ 1` an embedding back exists, so this
uses the isotopy clauses. -/
theorem not_isotopyEquivalence_inl (n : ℕ) :
    ¬ TopMfld.isotopyEquivalence
      (TopMfld.homMk Sum.inl IsOpenEmbedding.inl :
        TopMfld.euclidean n ⟶ TopMfld.euclidean n ⊗ TopMfld.euclidean n) := by
  rintro ⟨g, -, ⟨γ⟩⟩
  have hL : Continuous (Sum.isLeft : (𝔼 n) ⊕ (𝔼 n) → Bool) :=
    continuous_sum_dom.2 ⟨continuous_const, continuous_const⟩
  have hc : Continuous fun t : I ↦ Sum.isLeft ((γ t).1 (Sum.inr 0 : (𝔼 n) ⊕ (𝔼 n))) :=
    hL.comp ((continuous_eval_const _).comp (continuous_subtype_val.comp γ.continuous))
  have h := PreconnectedSpace.constant inferInstance hc (x := 0) (y := 1)
  have e0 : Sum.isLeft ((γ 0).1 (Sum.inr 0 : (𝔼 n) ⊕ (𝔼 n))) = true := by
    rw [γ.source]; rfl
  have e1 : Sum.isLeft ((γ 1).1 (Sum.inr 0 : (𝔼 n) ⊕ (𝔼 n))) = false := by
    rw [γ.target]; rfl
  exact Bool.false_ne_true (e1.symm.trans (h.symm.trans e0))

/-- `(M, id)` is an object of `Disk_{n/M}` exactly when `M` is a finite disjoint union of `ℝⁿ`. -/
theorem exists_over_self_iff {n : ℕ} (M : TopMfld n) :
    (∃ Y : TopDisk.Over M, Y.left.obj = M) ↔ TopMfld.IsDiskUnion M :=
  ⟨fun ⟨Y, h⟩ ↦ h ▸ Y.left.property, fun h ↦
    ⟨CostructuredArrow.mk (S := TopMfld.IsDiskUnion.ι)
      (Y := (⟨M, h⟩ : TopMfld.IsDiskUnion.FullSubcategory)) (𝟙 M), rfl⟩⟩

/-- A compact nonempty manifold of positive dimension (e.g. one homeomorphic to the circle) is not
a finite disjoint union of `ℝⁿ`: its image under the projection to `ℝⁿ` would be all of `ℝⁿ`. -/
theorem not_isDiskUnion_of_compact {n : ℕ} (hn : 0 < n) (M : TopMfld n) [CompactSpace M]
    [Nonempty M] : ¬ TopMfld.IsDiskUnion M := by
  rintro ⟨k, ⟨e⟩⟩
  obtain ⟨x⟩ := ‹Nonempty M›
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have himg : (Prod.snd ∘ e) '' Set.univ = Set.univ := by
    refine Set.eq_univ_of_forall fun v ↦ ⟨e.symm ((e x).1, v), trivial, by simp⟩
  have hK := (isCompact_univ (X := M)).image (continuous_snd.comp e.continuous)
  rw [himg] at hK
  exact noncompact_univ (𝔼 n) hK

/-- Every object of `Disk_{n/∅}` is the empty disk union. -/
theorem isEmpty_of_over_empty {n : ℕ} (Y : TopDisk.Over (TopMfld.empty n)) :
    IsEmpty Y.left.obj :=
  ⟨fun x ↦ Empty.elim (Y.hom x)⟩

/-- The half-space `ℝ_{≥0} × ℝᵏ⁻¹`, covered by itself, as a manifold with boundary. -/
def halfSpace (k : ℕ) [NeZero k] : TopMfldBd k where
  carrier := EuclideanHalfSpace k
  isFinitaryManifoldWithBoundary := ⟨by unfold EuclideanHalfSpace; infer_instance, Unit,
    inferInstance, fun _ ↦ ⊤, iSup_const,
    fun S _ _ ↦ by
      rw [show S.inf (fun _ ↦ ⊤) = ⊤ from eq_top_iff.2 (Finset.le_inf fun _ _ ↦ le_rfl)]
      exact Or.inr ⟨Homeomorph.Set.univ _⟩⟩

/-- The empty map `∅ → ℝ_{≥0} × ℝᵏ⁻¹`. -/
def emptyMap (n k : ℕ) [NeZero k] : C(TopMfld.empty n, halfSpace k) :=
  ⟨fun x : Empty ↦ x.elim, continuous_of_discreteTopology (α := Empty)⟩

/-- In `Disk_f` the target disk may be a half-space: for `f : ∅ → ℝ_{≥0} × ℝᵏ⁻¹` there is an
object whose `U` is the whole half-space. -/
theorem exists_diskOverMap_halfSpace (n k : ℕ) [NeZero k] :
    ∃ Y : TopMfld.DiskOverMap (TopMfld.empty n) (halfSpace k) (emptyMap n k),
      (Y.target : Set (halfSpace k)) = Set.univ :=
  ⟨{ source := CostructuredArrow.mk (S := TopMfld.IsDiskUnion.ι)
        (Y := (⟨TopMfld.empty n, ObjectProperty.prop_unit _⟩ :
          TopMfld.IsDiskUnion.FullSubcategory)) (𝟙 (TopMfld.empty n))
     target := ⊤
     target_isDiskUnion := ⟨0, 1, ⟨(Homeomorph.Set.univ _).trans <|
        (Homeomorph.uniqueProd (Fin 1) _).symm.trans
          (Homeomorph.emptySum (Fin 1 × EuclideanHalfSpace k) (Fin 0 × 𝔼 k)).symm⟩⟩
     isotopy := ContinuousMap.const _ (𝟙 (TopMfld.empty n))
     isotopy_zero := rfl
     isotopy_one := fun x ↦ Empty.elim x }, Opens.coe_top⟩

/-- In `Disk_f` the target `U ⊆ N` may be empty (zero disks and zero half-spaces): for
`f : ∅ → ℝ_{≥0} × ℝᵏ⁻¹` there is an object with `U = ∅`. -/
theorem exists_diskOverMap_empty_target (n k : ℕ) [NeZero k] :
    ∃ Y : TopMfld.DiskOverMap (TopMfld.empty n) (halfSpace k) (emptyMap n k),
      (Y.target : Set (halfSpace k)) = ∅ := by
  have : IsEmpty (⊥ : Opens (halfSpace k)) := ⟨fun ⟨y, hy⟩ ↦ by
    have h : y ∈ ((⊥ : Opens (halfSpace k)) : Set (halfSpace k)) := hy
    rw [Opens.coe_bot] at h
    simp at h⟩
  exact ⟨{ source := CostructuredArrow.mk (S := TopMfld.IsDiskUnion.ι)
              (Y := (⟨TopMfld.empty n, ObjectProperty.prop_unit _⟩ :
                TopMfld.IsDiskUnion.FullSubcategory))
              (𝟙 (TopMfld.empty n))
           target := ⊥
           target_isDiskUnion := ⟨0, 0, ⟨Homeomorph.empty⟩⟩
           isotopy := ContinuousMap.const _ (𝟙 (TopMfld.empty n))
           isotopy_zero := rfl
           isotopy_one := fun x ↦ Empty.elim x }, Opens.coe_bot⟩

/-- In `Disk_f` an empty target `U = ∅` forces `V = ∅`: the isotopy `β` ends in `f⁻¹U`. -/
theorem isEmpty_source_of_target_eq_empty {n k : ℕ} [NeZero k] {M : TopMfld n} {N : TopMfldBd k}
    {f : C(M, N)} (Y : TopMfld.DiskOverMap M N f) (h : (Y.target : Set N) = ∅) :
    IsEmpty Y.source.left.obj :=
  ⟨fun x ↦ by
    have hx : f (Y.isotopy 1 x) ∈ (Y.target : Set N) := Y.isotopy_one x
    rw [h] at hx
    exact hx⟩

/-- The based set `⟨m⟩ = Fin m ⊔ {*}`. -/
abbrev finPointed (m : ℕ) : Pointed := Pointed.of (none : Option (Fin m))

/-- The inclusion `⟨1⟩ → ⟨2⟩`, `1 ↦ 1`. -/
def inclOneTwo : finPointed 1 ⟶ finPointed 2 := Pointed.Hom.mk (Option.map Fin.castSucc) rfl

/-- The collapse `ρ : ⟨2⟩ → ⟨1⟩`, `1 ↦ 1`, `2 ↦ *`. -/
def rhoTwoOne : finPointed 2 ⟶ finPointed 1 :=
  Pointed.Hom.mk (fun x ↦ x.bind fun i ↦ if i = 0 then some 0 else none) rfl

/-- The inclusion `⟨1⟩ → ⟨2⟩` is active but not inert (`2` has no preimage). -/
theorem active_inclOneTwo_not_inert :
    Pointed.active inclOneTwo ∧ ¬ Pointed.inert inclOneTwo := by
  refine ⟨Set.ext fun x ↦ ?_, fun h ↦ ?_⟩
  · cases x <;> simp [inclOneTwo]
  · obtain ⟨x, hx, -⟩ := h (some 1) (by simp)
    revert hx
    rcases x with _ | i
    · decide
    · fin_cases i; decide

/-- The collapse `ρ : ⟨2⟩ → ⟨1⟩` is inert but not active (`2 ↦ *`). -/
theorem inert_rhoTwoOne_not_active :
    Pointed.inert rhoTwoOne ∧ ¬ Pointed.active rhoTwoOne := by
  refine ⟨fun y hy ↦ ?_, fun h ↦ ?_⟩
  · rcases y with _ | i
    · exact absurd rfl hy
    · fin_cases i
      refine ⟨some 0, by decide, fun x hx ↦ ?_⟩
      revert hx
      rcases x with _ | j
      · decide
      · fin_cases j <;> decide
  · have : (some 1 : Option (Fin 2)) ∈ Pointed.Hom.toFun rhoTwoOne ⁻¹' {(finPointed 1).point} :=
      show Pointed.Hom.toFun rhoTwoOne (some 1) = none by decide
    rw [h] at this
    simp at this

/-- Over the constant functor `p : Fin 2 ⥤ Pointed` at `⟨1⟩`, the morphism `0 ⟶ 1` has inert
image `𝟙 ⟨1⟩` but is not inert over `p`: it is not `p`-coCartesian, since a coCartesian lift of
an isomorphism is an isomorphism. -/
theorem inert_map_not_inertOver :
    let p := (Functor.const (Fin 2)).obj (finPointed 1)
    let φ : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)
    Pointed.inert (p.map φ) ∧ ¬ Pointed.inertOver p φ := by
  intro p φ
  refine ⟨fun y _ ↦ ⟨y, rfl, fun _ hx ↦ hx⟩, fun ⟨_, hc⟩ ↦ ?_⟩
  have := hc
  have : IsIso (p.map φ) := inferInstanceAs (IsIso (𝟙 _))
  have := Functor.IsStronglyCocartesian.isIso_of_base_isIso p (p.map φ) φ
  exact absurd (leOfHom (inv φ)) (by decide)

/-- Identities are inert over every `p : O ⥤ Pointed`. -/
theorem inertOver_id {O : Type*} [Category O] (p : O ⥤ Pointed) (a : O) :
    Pointed.inertOver p (𝟙 a) := by
  refine ⟨?_, inferInstance⟩
  rw [p.map_id]
  exact fun y _ ↦ ⟨y, rfl, fun _ hx ↦ hx⟩

section Inhabitants

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The open embedding of `E` onto the open unit ball around `c`. -/
def ballEmb (c : E) (x : E) : E := (Homeomorph.unitBall x : E) + c

/-- `ballEmb c` is an open embedding. -/
theorem isOpenEmbedding_ballEmb (c : E) : IsOpenEmbedding (ballEmb c) :=
  (Homeomorph.addRight c).isOpenEmbedding.comp
    (Metric.isOpen_ball.isOpenEmbedding_subtypeVal.comp Homeomorph.unitBall.isOpenEmbedding)

/-- `ballEmb c` lands in the unit ball around `c`. -/
theorem ballEmb_mem_ball (c : E) (x : E) : ballEmb c x ∈ Metric.ball c 1 := by
  rw [Metric.mem_ball, dist_eq_norm, ballEmb, add_sub_cancel_right]
  exact mem_ball_zero_iff.1 (Homeomorph.unitBall x).2

/-- Two disjoint balls, `E ⊔ E → E`: the first copy onto the unit ball around `0`, the
second onto the unit ball around `c`. -/
def twoBallsEmb (c : E) : E ⊕ E → E := Sum.elim (ballEmb 0) (ballEmb c)

/-- For `‖c‖ ≥ 2` the two balls are disjoint, so `twoBallsEmb c` is an open embedding. -/
theorem isOpenEmbedding_twoBallsEmb (c : E) (hc : 2 ≤ ‖c‖) :
    IsOpenEmbedding (twoBallsEmb c) := by
  have h0 := isOpenEmbedding_ballEmb (0 : E)
  have hc' := isOpenEmbedding_ballEmb c
  have hd : Disjoint (Metric.ball (0 : E) 1) (Metric.ball c 1) :=
    Metric.ball_disjoint_ball (by rw [dist_zero_left]; linarith)
  refine .of_continuous_injective_isOpenMap (h0.continuous.sumElim hc'.continuous)
    (h0.injective.sumElim hc'.injective fun a b hab ↦ ?_)
    (isOpenMap_sum.2 ⟨h0.isOpenMap, hc'.isOpenMap⟩)
  exact Set.disjoint_left.1 hd (ballEmb_mem_ball 0 a) (hab ▸ ballEmb_mem_ball c b)

/-- The vector `(2, 0) ∈ ℝ²`. -/
def twoE : 𝔼 2 := EuclideanSpace.single 0 2

/-- `‖(2, 0)‖ = 2`. -/
theorem two_le_norm_twoE : 2 ≤ ‖twoE‖ := by
  rw [twoE, EuclideanSpace.single, PiLp.norm_single]; simp

/-- `(‖x‖, 0)` lies in the half-space `ℝ_{≥0} × ℝ`. -/
theorem radial_nonneg (x : 𝔼 2) : 0 ≤ (‖x‖ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 := by
  simp

/-- `x ↦ ‖x‖ • e₀` is continuous. -/
theorem continuous_radial :
    Continuous fun x : 𝔼 2 ↦ ‖x‖ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) :=
  continuous_norm.smul continuous_const

/-- The radial map `ℝ² → ℝ_{≥0} × ℝ`, `x ↦ (‖x‖, 0)`. -/
def radialMap : C(TopMfld.euclidean 2, halfSpace 2) :=
  ⟨fun x ↦ ⟨‖x‖ • EuclideanSpace.single 0 1, radial_nonneg x⟩,
    continuous_radial.subtype_mk radial_nonneg⟩

end Inhabitants

section BdDiscAgreement

open Manifold
open scoped ContDiff

/-- `BdDisc n` agrees with `Disk^∂_n` as the source defines it: it is a full subcategory of
`Mfld^∂_n` (here oriented and smooth), whose objects are exactly the manifolds that are finite
disjoint unions of open pieces each diffeomorphic to `ℝⁿ` or to the half-space `ℝ_{≥0} × ℝⁿ⁻¹`;
and `BdDisc.euclidean n`, `BdDisc.halfSpace n` are `ℝⁿ` and the half-space themselves.
Catalogue: qt-def-disk-category-with-boundary-disk-n. -/
theorem bdDisc_mathlib_agreement (n : ℕ) [NeZero n] :
    (∀ M : OrientedMfldBd n, (∃ X : BdDisc n, X.obj = M) ↔
      ∃ (k : ℕ) (V : Fin k → Opens M.carrier), Pairwise (fun i j ↦ Disjoint (V i) (V j)) ∧
        iSup V = ⊤ ∧ ∀ i, Nonempty (V i ≃ₘ^∞⟮𝓡∂ n, 𝓘(ℝ, 𝔼 n)⟯ 𝔼 n) ∨
          Nonempty (V i ≃ₘ^∞⟮𝓡∂ n, 𝓡∂ n⟯ EuclideanHalfSpace n)) ∧
    (OrientedMfldBd.IsDiscUnion (n := n)).ι.Full ∧
    (OrientedMfldBd.IsDiscUnion (n := n)).ι.Faithful ∧
    (BdDisc.euclidean n).obj = OrientedMfldBd.euclidean n ∧
    (BdDisc.halfSpace n).obj = OrientedMfldBd.halfSpace n := by
  refine ⟨fun M ↦ ⟨?_, fun h ↦ ⟨⟨M, h⟩, rfl⟩⟩, inferInstance, inferInstance, rfl, rfl⟩
  rintro ⟨X, rfl⟩
  exact X.property

end BdDiscAgreement

end DiskSanity
