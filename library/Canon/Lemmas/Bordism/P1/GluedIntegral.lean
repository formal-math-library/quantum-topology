/-
The Pontryagin integral of tangent data on a gluing along a piece.
-/
import Canon.Lemmas.Bordism.P1.InteriorPush
import Canon.Lemmas.Bordism.P1.PieceIntegral
import Canon.Lemmas.BordismPresentation.Signature.PieceGluing.SidePair
import Canon.Lemmas.Manifold.InteriorInfinite

/-!
# The Pontryagin integral over a piece gluing

Tangent data on the interior of a piece gluing, pulled back to the whole of it along a small
squeezing of the collar, have the sum of the Pontryagin integrals of the two pieces, when the
Pontryagin forms of these vanish near their boundaries.

## Main definitions

* `BordismB.Bounding.HasPushedIntegral`: the Pontryagin integral of data on the interior.

## Main results

* `BordismB.IsPieceGluing.hasPushedIntegral`.
-/

open scoped Manifold ContDiff Topology
open Filter Set Function Manifold

noncomputable section

namespace Manifold

section Form

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A smooth form which vanishes on a set vanishes on its closure. -/
theorem IsSmoothForm.eq_zero_of_mem_closure {k : ℕ}
    {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F} (hη : IsSmoothForm I η) {S : Set M}
    (h : ∀ y ∈ S, η y = 0) {x : M} (hx : x ∈ closure S) : η x = 0 := by
  have hs : (extChartAt I x).source ∈ 𝓝 x := extChartAt_source_mem_nhds x
  have hc : ContinuousAt (fun y => formInChartB I x η (extChartAt I x y)) x :=
    ((hη x).continuousOn.comp (continuousOn_extChartAt x)
      (extChartAt I x).mapsTo).continuousAt hs
  have h0 : ∀ y' y : M, y' = y → η y = 0 → η y' = 0 := by
    rintro y' y rfl hy
    exact hy
  have h1 : ∃ᶠ y in 𝓝 x, formInChartB I x η (extChartAt I x y) = 0 := by
    refine ((mem_closure_iff_frequently.1 hx).and_eventually hs).mono fun y hy => ?_
    rw [formInChartB, h0 _ y ((extChartAt I x).left_inv hy.2) (h y hy.1)]
    rfl
  have h2 : formInChartB I x η (extChartAt I x x) = 0 := by
    by_contra hne
    exact h1 (hc.eventually_ne hne)
  ext v
  rw [← formInChart_self x η v, h2]
  rfl

variable [FiniteDimensional ℝ F] {D : TangentData J N F} {D' : TangentData I M F} {f : M → N}
  {x : M}

/-- The form of data which are pulled back near a point is there the pull-back of the form. -/
theorem TangentData.pullback_form_eq_of_pullsBack (hf : MDifferentiableAt I J f x)
    (h : ∀ᶠ y in 𝓝 x, PullsBack I J D.toPair f y (D'.toPair y)) :
    pullback I J f D.form x = D'.form x := by
  have h1 : D.projector ∘ f =ᶠ[𝓝 x] D'.projector := h.mono fun y hy => by
    have h2 : (D.incl (f y)).comp (show E →L[ℝ] E' from mfderiv I J f y) = D'.incl y := hy.1
    have h3 : (show E →L[ℝ] E' from mfderiv I J f y).comp (D'.proj y) = D.proj (f y) := hy.2
    show (D.incl (f y)).comp (D.proj (f y)) = (D'.incl y).comp (D'.proj y)
    rw [← h2, ← h3]
    rfl
  have h2 := mfderiv_comp x ((D.contMDiff_projector (f x)).mdifferentiableAt (by simp)) hf
  rw [h1.mfderiv_eq] at h2
  ext v
  show -(1 / (8 * Real.pi ^ 2)) * idemForm (clmTrace F) (D.projector (f x))
      (fun i => mfderiv J 𝓘(ℝ, F →L[ℝ] F) D.projector (f x) (mfderiv I J f x (v i))) =
    -(1 / (8 * Real.pi ^ 2)) * idemForm (clmTrace F) (D'.projector x)
      (fun i => mfderiv I 𝓘(ℝ, F →L[ℝ] F) D'.projector x (v i))
  rw [← h1.self_of_nhds, h2]
  rfl

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H'' Q] [IsManifold K ∞ Q]
  {p : Q → (E'' →L[ℝ] F) × (F →L[ℝ] E'')} {T : M → Q} {j : N → Q} {a : N}

omit [IsManifold K ∞ Q] in
/-- Let two data be pulled back from one family of pairs.  Where the form of the second vanishes,
that of the first vanishes too. -/
theorem TangentData.form_eq_zero_of_pullsBack (hT : ContMDiff I K ∞ T)
    (hp : ∀ y, PullsBack I K p T y (D'.toPair y)) (hj : IsLocalDiffeomorphAt J K ∞ j a)
    (hpj : ∀ᶠ b in 𝓝 a, PullsBack J K p j b (D.toPair b)) (hx : T x = j a) (h0 : D.form a = 0) :
    D'.form x = 0 := by
  obtain ⟨Φ, ha, hΦ⟩ := hj
  have hxt : T x ∈ Φ.target := by
    rw [hx, hΦ ha]
    exact Φ.map_source ha
  have hgx : Φ.symm (T x) = a := by
    rw [hx, hΦ ha]
    exact Φ.left_inv ha
  have hg : ∀ y, T y ∈ Φ.target → ContMDiffAt I J ∞ (Φ.symm ∘ T) y := fun y hy =>
    (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hy)).comp y hT.contMDiffAt
  have h1 : ∀ᶠ y in 𝓝 x, PullsBack I J D.toPair (Φ.symm ∘ T) y (D'.toPair y) := by
    have h2 := (hg x hxt).continuousAt.eventually (p := fun b => PullsBack J K p j b (D.toPair b))
      (by rwa [show (Φ.symm ∘ T) x = a from hgx])
    filter_upwards [h2, hT.continuous.continuousAt.eventually (Φ.open_target.mem_nhds hxt)]
      with y hy hyt
    have hys : Φ.symm (T y) ∈ Φ.source := Φ.map_target hyt
    have hl : IsLocalDiffeomorphAt J K ∞ j (Φ.symm (T y)) := ⟨Φ, hys, hΦ⟩
    have he : T =ᶠ[𝓝 y] j ∘ (Φ.symm ∘ T) := by
      filter_upwards [hT.continuous.continuousAt.eventually (Φ.open_target.mem_nhds hyt)] with z hz
      exact ((hΦ (Φ.map_target hz)).trans (Φ.right_inv hz)).symm
    exact ((hp y).congr he).of_comp hy ((hg y hyt).mdifferentiableAt (by simp))
      (hl.mdifferentiableAt (by simp)) (isInvertible_mfderiv hl).injective
  rw [← pullback_form_eq_of_pullsBack ((hg x hxt).mdifferentiableAt (by simp)) h1]
  ext v
  show D.form (Φ.symm (T x)) _ = 0
  rw [hgx, h0]
  rfl

end Form

end Manifold

namespace BordismB.Bounding

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type} [TopologicalSpace P] [CompactSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {o : Manifold.Orientation I P} (Z : Bounding I P o)
  {A : Type*} [TopologicalSpace A] [ChartedSpace (ModelProd (EuclideanHalfSpace 1) H) A]
  [IsManifold ((𝓡∂ 1).prod I) ∞ A] {j : A → Z.carrier} {N : Set A}

omit [IsManifold ((𝓡∂ 1).prod I) ∞ A] in
/-- Only points near the boundary come near the boundary under a map which is a local diffeomorphism
at the interior points. -/
theorem exists_height_forall_mem [CompactSpace A] (hj : Continuous j)
    (hjl : ∀ a ∉ ((𝓡∂ 1).prod I).boundary A,
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ j a)
    (hN : IsOpen N) (hb : ((𝓡∂ 1).prod I).boundary A ⊆ N) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z, halfLineCoord z.1 < δ → ∀ a, j a = Z.collar z → a ∈ N := by
  obtain ⟨δ, hδ, h⟩ := BordismPresentation.Signature.exists_height_of_eventually
    (Q := fun z => Z.collar z ∉ j '' Nᶜ) fun v => by
      have h1 : Z.collar (halfLineMk 0, v) ∉ j '' Nᶜ := by
        rintro ⟨a, ha, hav⟩
        have ha' : a ∉ ((𝓡∂ 1).prod I).boundary A := fun h => ha (hb h)
        refine ha' (((hjl a ha').isBoundaryPoint_iff (by simp)).2 ?_)
        show j a ∈ ((𝓡∂ 1).prod I).boundary Z.carrier
        rw [hav, Z.boundary_eq]
        exact ⟨_, halfLineCoord_mk_of_nonneg le_rfl, rfl⟩
      exact Z.isLocalDiffeomorph_collar.contMDiff.continuous.continuousAt.eventually
        ((hN.isClosed_compl.isCompact.image hj).isClosed.isOpen_compl.mem_nhds h1)
  exact ⟨δ, hδ, fun z hz a ha => not_not.1 fun haN => h z hz ⟨a, haN, ha⟩⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {p : Z.carrier → (EuclideanSpace ℝ (Fin 1) × E →L[ℝ] V) × (V →L[ℝ] EuclideanSpace ℝ (Fin 1) × E)}

/-- Let data on `Z` be pulled back from a family of pairs along a squeezing of the collar up to the
height `R`, and data on `A` along `j`.  If both forms vanish near the boundary, they correspond. -/
theorem pullback_form_eq_of_collarTwist {DA : TangentData ((𝓡∂ 1).prod I) A V}
    {D : TangentData ((𝓡∂ 1).prod I) Z.carrier V} {φ : ℝ → ℝ} {R : ℝ} (hφ : ∀ t, R ≤ t → φ t = t)
    (hj : Continuous j) (hpA : ∀ a ∉ ((𝓡∂ 1).prod I).boundary A,
      PullsBack ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) p j a (DA.toPair a))
    (hD : ∀ x, PullsBack ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) p (collarTwist Z.collar φ) x (D.toPair x))
    (h0 : ∀ q, halfLineCoord q.1 ≤ R → D.form (Z.collar q) = 0)
    (hA0 : ∀ q, halfLineCoord q.1 ≤ R → ∀ a, j a = Z.collar q → DA.form a = 0)
    {a : A} (ha : a ∉ ((𝓡∂ 1).prod I).boundary A)
    (hja : IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ j a) :
    pullback ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) j D.form a = DA.form a := by
  by_cases hR : j a ∈ Z.collar '' {q | halfLineCoord q.1 ≤ R}
  · obtain ⟨q, hq, hqa⟩ := hR
    rw [hA0 q hq a hqa.symm]
    ext v
    rw [pullback_apply, ← hqa, h0 q hq]
    rfl
  · refine TangentData.pullback_form_eq_of_pullsBack (hja.mdifferentiableAt (by simp)) ?_
    have hc := (isClosed_image_halfLineCoord_le
      Z.isLocalDiffeomorph_collar.contMDiff.continuous R).isOpen_compl
    filter_upwards [hj.continuousAt.eventually (hc.mem_nhds hR),
      (ModelWithCorners.isClosed_boundary (by simp : (∞ : ℕ∞ω) ≠ 0)).isOpen_compl.mem_nhds ha]
      with b hb hb'
    refine (hpA b hb').congr_value (pullsBack_id_iff.1 ((hD (j b)).congr ?_)).symm
    filter_upwards [hc.mem_nhds hb] with z hz
    exact collarTwist_of_notMem_image Z.injective_collar hφ hz

/-- The number `c` is the Pontryagin integral of the local tangent data `p` on the interior of a
bounding manifold: of all the data on the manifold which are pulled back from `p` along a small
squeezing of the collar; and the form of these vanishes near the boundary. -/
def HasPushedIntegral [MeasurableSpace (EuclideanSpace ℝ (Fin 1) × E)]
    [BorelSpace (EuclideanSpace ℝ (Fin 1) × E)]
    (p : Z.carrier → (EuclideanSpace ℝ (Fin 1) × E →L[ℝ] V) ×
      (V →L[ℝ] EuclideanSpace ℝ (Fin 1) × E)) (c : ℝ) : Prop :=
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (δ : ℝ) (φ : ℝ → ℝ) (D : TangentData ((𝓡∂ 1).prod I) Z.carrier V),
    0 < δ → δ < δ₀ → ContDiff ℝ ∞ φ → (∀ t, 0 < deriv φ t) → (∀ t, t ≤ δ → φ t = t + δ) →
    (∀ t, 4 * δ ≤ t → φ t = t) →
    (∀ x, PullsBack ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) p (collarTwist Z.collar φ) x (D.toPair x)) →
    (∀ q, halfLineCoord q.1 ≤ 4 * δ → D.form (Z.collar q) = 0) ∧
      integral ((𝓡∂ 1).prod I) Z.orientation D.form = c

end BordismB.Bounding

namespace BordismB.IsPieceGluing

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {PA : Type} [TopologicalSpace PA] [ChartedSpace H PA] [IsManifold I ∞ PA]
  {oA : Manifold.Orientation I PA}
  {PB : Type} [TopologicalSpace PB] [ChartedSpace H PB] [IsManifold I ∞ PB]
  {oB : Manifold.Orientation I PB}
  {P : Type} [TopologicalSpace P] [CompactSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {o : Manifold.Orientation I P}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {F : Type} [TopologicalSpace F] [ChartedSpace H' F] [IsManifold J ∞ F]
  {A : Bounding I PA oA} {B : Bounding I PB oB} {Z : Bounding I P o} {e : F → PA} {e' : F → PB}
  {j : A.carrier → Z.carrier} {j' : B.carrier → Z.carrier}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace (EuclideanSpace ℝ (Fin 1) × E)] [BorelSpace (EuclideanSpace ℝ (Fin 1) × E)]

/-- **The Pontryagin integral over a gluing along a piece** of data which come from data on the two
pieces with forms which vanish near the boundaries. -/
theorem hasPushedIntegral
    (hj : IsPieceGluing ((𝓡∂ 1).prod I) J (A.collar ∘ Prod.map id e) (B.collar ∘ Prod.map id e')
      A.orientation B.orientation Z.orientation j j')
    (DA : TangentData ((𝓡∂ 1).prod I) A.carrier V) (DB : TangentData ((𝓡∂ 1).prod I) B.carrier V)
    {p : Z.carrier → (EuclideanSpace ℝ (Fin 1) × E →L[ℝ] V) ×
      (V →L[ℝ] EuclideanSpace ℝ (Fin 1) × E)}
    (hpA : ∀ a ∉ ((𝓡∂ 1).prod I).boundary A.carrier,
      PullsBack ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) p j a (DA.toPair a))
    (hpB : ∀ b ∉ ((𝓡∂ 1).prod I).boundary B.carrier,
      PullsBack ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) p j' b (DB.toPair b))
    {ε : ℝ} (hε : 0 < ε) (hA0 : ∀ q, halfLineCoord q.1 < ε → DA.form (A.collar q) = 0)
    (hB0 : ∀ q, halfLineCoord q.1 < ε → DB.form (B.collar q) = 0) :
    Z.HasPushedIntegral p (integral ((𝓡∂ 1).prod I) A.orientation DA.form +
      integral ((𝓡∂ 1).prod I) B.orientation DB.form) := by
  obtain ⟨⟨hjc, hjc'⟩, -, ⟨hcov, -⟩, hjl, hjl', -⟩ := id hj
  have hA : ∀ a ∉ ((𝓡∂ 1).prod I).boundary A.carrier,
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ j a := fun a ha =>
    (hjl a fun ⟨q, hq, hqa⟩ => ha (A.boundary_eq ▸ ⟨_, hq, hqa⟩)).1
  have hB : ∀ b ∉ ((𝓡∂ 1).prod I).boundary B.carrier,
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ j' b := fun b hb =>
    (hjl' b fun ⟨q, hq, hqb⟩ => hb (B.boundary_eq ▸ ⟨_, hq, hqb⟩)).1
  have hNA : IsOpen (A.collar '' {q | halfLineCoord q.1 < ε}) :=
    A.isLocalDiffeomorph_collar.isLocalHomeomorph.isOpenMap _
      (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const)
  have hNB : IsOpen (B.collar '' {q | halfLineCoord q.1 < ε}) :=
    B.isLocalDiffeomorph_collar.isLocalHomeomorph.isOpenMap _
      (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const)
  have hbA : ((𝓡∂ 1).prod I).boundary A.carrier ⊆ A.collar '' {q | halfLineCoord q.1 < ε} := by
    rw [A.boundary_eq]
    exact image_mono fun q hq => (show halfLineCoord q.1 = 0 from hq).trans_lt hε
  have hbB : ((𝓡∂ 1).prod I).boundary B.carrier ⊆ B.collar '' {q | halfLineCoord q.1 < ε} := by
    rw [B.boundary_eq]
    exact image_mono fun q hq => (show halfLineCoord q.1 = 0 from hq).trans_lt hε
  have hA0' : ∀ a ∈ A.collar '' {q | halfLineCoord q.1 < ε}, DA.form a = 0 := by
    rintro _ ⟨q, hq, rfl⟩
    exact hA0 q hq
  have hB0' : ∀ b ∈ B.collar '' {q | halfLineCoord q.1 < ε}, DB.form b = 0 := by
    rintro _ ⟨q, hq, rfl⟩
    exact hB0 q hq
  obtain ⟨δA, hδA, hfA⟩ := Z.exists_height_forall_mem hjc hA hNA hbA
  obtain ⟨δB, hδB, hfB⟩ := Z.exists_height_forall_mem hjc' hB hNB hbB
  refine ⟨min δA δB / 5, by positivity, fun δ φ D hδ hδ0 hφ hφ' hφ0 hφ1 hD => ?_⟩
  have h5A : 5 * δ < δA := by linarith [min_le_left δA δB]
  have h5B : 5 * δ < δB := by linarith [min_le_right δA δB]
  have hmono : StrictMono φ := strictMono_of_deriv_pos hφ'
  have hφn : ∀ t, 0 ≤ t → 0 ≤ φ t := fun t ht => by
    have h := hmono.monotone ht
    rw [hφ0 0 hδ.le] at h
    linarith
  set T := collarTwist Z.collar φ
  have hT : ContMDiff ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ T :=
    contMDiff_collarTwist Z.isLocalDiffeomorph_collar Z.injective_collar hφ hφn hφ1
  have hTl : ∀ x, ((𝓡∂ 1).prod I).IsInteriorPoint x →
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ T x := fun x hx => by
    refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) hx
      (Eventually.of_forall fun y => hT y) ?_
    let L : EuclideanSpace ℝ (Fin 1) × E →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) × E :=
      (mfderiv ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) T x).toLinearMap
    have hL : Injective L := injective_mfderiv_collarTwist Z.isLocalDiffeomorph_collar
      Z.injective_collar hφ hφn hφ1 (fun t => (hφ' t).ne') x
    have hLs : Surjective L := LinearMap.surjective_of_injective hL
    exact ⟨hL, hLs⟩
  -- the points which arrive off the seam and the boundary are dense
  set O : Set Z.carrier := j '' (((𝓡∂ 1).prod I).boundary A.carrier)ᶜ ∪
    j' '' (((𝓡∂ 1).prod I).boundary B.carrier)ᶜ
  have hO : ∀ x, x ∈ closure O := fun x => by
    rcases hcov.ge (mem_univ x) with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · refine closure_mono subset_union_left (image_closure_subset_closure_image hjc ⟨a, ?_, rfl⟩)
      rw [ModelWithCorners.compl_boundary]
      exact ModelWithCorners.dense_interior _ a
    · refine closure_mono subset_union_right (image_closure_subset_closure_image hjc' ⟨b, ?_, rfl⟩)
      rw [ModelWithCorners.compl_boundary]
      exact ModelWithCorners.dense_interior _ b
  have hTO : ∀ x, x ∈ closure (T ⁻¹' O) := by
    have h1 : ((𝓡∂ 1).prod I).interior Z.carrier ⊆ closure (T ⁻¹' O) := fun x hx => by
      obtain ⟨Φ, hxΦ, hΦ⟩ := hTl x hx
      have hmap : Filter.map T (𝓝 x) = 𝓝 (T x) := by
        rw [map_congr (eventuallyEq_of_mem (Φ.open_source.mem_nhds hxΦ) hΦ), hΦ hxΦ]
        exact Φ.toOpenPartialHomeomorph.map_nhds_eq hxΦ
      refine mem_closure_iff_frequently.2 ?_
      have h2 := mem_closure_iff_frequently.1 (hO (T x))
      rwa [← hmap, frequently_map] at h2
    exact fun x => closure_minimal h1 isClosed_closure (ModelWithCorners.dense_interior _ x)
  -- the form vanishes in the collar
  have hzero : ∀ q, halfLineCoord q.1 < 5 * δ → D.form (Z.collar q) = 0 := fun q hq => by
    have hR : IsOpen (Z.collar '' {q | halfLineCoord q.1 < 5 * δ}) :=
      Z.isLocalDiffeomorph_collar.isLocalHomeomorph.isOpenMap _
        (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const)
    refine D.isSmoothForm_form.eq_zero_of_mem_closure
      (S := Z.collar '' {q | halfLineCoord q.1 < 5 * δ} ∩ T ⁻¹' O) ?_
      (hR.inter_closure ⟨⟨q, hq, rfl⟩, hTO _⟩)
    rintro _ ⟨⟨r, hr, rfl⟩, hrO⟩
    have hTr : T (Z.collar r) = Z.collar (halfLineMap φ r.1, r.2) :=
      collarTwist_apply Z.injective_collar φ r
    have hr' : halfLineCoord (halfLineMap φ r.1) < 5 * δ := by
      rw [halfLineCoord_map (hφn _ (halfLineCoord_nonneg r.1)), ← hφ1 (5 * δ) (by linarith)]
      exact hmono hr
    rcases hrO with ⟨a, ha, hra⟩ | ⟨b, hb, hrb⟩
    · refine TangentData.form_eq_zero_of_pullsBack hT hD (hA a ha) ?_ hra.symm
        (hA0' a (hfA _ (hr'.trans h5A) a (hra.trans hTr)))
      exact eventually_of_mem ((ModelWithCorners.isClosed_boundary
        (by simp : (∞ : ℕ∞ω) ≠ 0)).isOpen_compl.mem_nhds ha) hpA
    · refine TangentData.form_eq_zero_of_pullsBack hT hD (hB b hb) ?_ hrb.symm
        (hB0' b (hfB _ (hr'.trans h5B) b (hrb.trans hTr)))
      exact eventually_of_mem ((ModelWithCorners.isClosed_boundary
        (by simp : (∞ : ℕ∞ω) ≠ 0)).isOpen_compl.mem_nhds hb) hpB
  refine ⟨fun q hq => hzero q (by linarith), integral_eq_add hj D.isSmoothForm_form
    (fun a ha => Z.pullback_form_eq_of_collarTwist hφ1 hjc hpA hD
      (fun q hq => hzero q (by linarith))
      (fun q hq a ha => hA0' a (hfA q (by linarith) a ha)) ha (hA a ha))
    (fun b hb => Z.pullback_form_eq_of_collarTwist hφ1 hjc' hpB hD
      (fun q hq => hzero q (by linarith))
      (fun q hq b hb => hB0' b (hfB q (by linarith) b hb)) hb (hB b hb))
    (fun a ha => eventually_of_mem (hNA.mem_nhds (hbA ha)) hA0')
    fun b hb => eventually_of_mem (hNB.mem_nhds (hbB hb)) hB0'⟩

end BordismB.IsPieceGluing

end
