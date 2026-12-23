/-
The graph of a function below a regular level as the lower cell of a bordism.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.StandardImage
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.BordismCells
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.CellPath
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.SeamBand
import Canon.Lemmas.Bordism.Higher.DegenerateArrow
import Canon.Lemmas.FusionFieldTheory.Closed.LevelCollar
import Canon.Lemmas.FusionFieldTheory.Closed.LevelFlow
import Canon.Lemmas.FusionFieldTheory.Closed.LevelImage
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# The part below a regular level of space as a lower cell

Let a bordism out of the empty surface lie in space, preserving orientation, onto the points below
a regular level zero of a function. Then for all small radii the graph of the function over one
step, from below all those points to the level zero, has the class of the lower cell of the
bordism, up to an isomorphism at the source and the morphism of a path at the target; the path
carries the end of the bordism as it lies in space to the embedded surface. It is the path of a
band over the surface, which at the start is the end moved by the flow across the level and at the
finish is the embedded surface times the line.

## Main results

* `FusionFieldTheory.Handles.Tower.exists_eq_outEnd`: the level is the end.
* `FusionFieldTheory.Handles.Tower.exists_isBand_endFace`: the end of a path at a seam is a band.
* `FusionFieldTheory.Handles.Tower.exists_loopedHom_comp_lowerCell`: **the comparison.**
-/

open Bundle Module Set Function Topology CategoryTheory Opposite Simplicial HigherBord HigherCat
  BordismB HigherCat.NUpleSimplicialSpace
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory.Handles.Tower

variable {L : ClosedOrientedManifold 2} {W : BordismB (ClosedOrientedManifold.empty 2) L}
  {T : EuclideanSpace ℝ (Fin 3) → ℝ}

/-- **The level is the end.** When a bordism out of the empty surface lies in space onto the points
below a regular level, every point of the level is a point of its end. -/
theorem exists_eq_outEnd (hreg : ∀ x, T x = 0 → fderiv ℝ T x ≠ 0)
    {Φ : W.carrier → EuclideanSpace ℝ (Fin 3)} (hΦ : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ Φ)
    (hd : ∀ w, Bijective (mfderiv (𝓡∂ 3) (𝓡 3) Φ w)) (hrange : range Φ = {x | T x ≤ 0})
    {x : EuclideanSpace ℝ (Fin 3)} (hx : T x = 0) : ∃ y, Φ (W.outEnd y) = x := by
  obtain ⟨w, rfl⟩ : x ∈ range Φ := hrange ▸ (le_of_eq hx : T x ≤ 0)
  by_contra hne
  push Not at hne
  have hint : (𝓡∂ 3).IsInteriorPoint w := by
    refine ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint w).2 fun hb => ?_
    have hb' : w ∈ (𝓡∂ 3).boundary W.carrier := hb
    rw [W.boundary_eq] at hb'
    rcases hb' with ⟨p, -, -⟩ | ⟨⟨c, y⟩, hc, rfl⟩
    · exact isEmptyElim (p.2 : (ClosedOrientedManifold.empty 2).carrier)
    · obtain rfl : c = Manifold.halfLineMk 0 := Manifold.halfLine_ext
        (hc.trans (Manifold.halfLineCoord_mk_of_nonneg le_rfl).symm)
      exact hne y rfl
  obtain ⟨e, hwe, he⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) hint
    (Filter.Eventually.of_forall hΦ) (hd w)
  have hmax : IsLocalMax T (Φ w) := by
    rw [he hwe]
    refine Filter.mem_of_superset (e.open_target.mem_nhds (e.toPartialEquiv.map_source hwe))
      fun z hz => ?_
    change T z ≤ T (e.toPartialEquiv w)
    rw [show T (e.toPartialEquiv w) = 0 from (congrArg T (he hwe)).symm.trans hx]
    exact hrange.le ⟨_, (he (e.toPartialEquiv.map_target hz)).trans
      (e.toPartialEquiv.right_inv hz)⟩
  exact hreg _ hx hmax.fderiv_eq_zero

/-- Where a flow raises a function at unit speed the function is regular. -/
theorem fderiv_ne_zero_of_flow (hT : ContDiff ℝ ∞ T)
    {Θ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hΘ : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => Θ p.1 p.2) (hΘ0 : ∀ z, Θ 0 z = z)
    {δ : ℝ} (hΘT : ∀ s z, abs (T z) < δ → abs (T z + s) < δ → T (Θ s z) = T z + s)
    {z : EuclideanSpace ℝ (Fin 3)} (hz : abs (T z) < δ) : fderiv ℝ T z ≠ 0 := by
  intro h
  have h1 : HasDerivAt (fun s => Θ s z) (deriv (fun s => Θ s z) 0) 0 :=
    ((hΘ.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) _).hasDerivAt
  have h2 := ((hT.differentiable (by simp) (Θ 0 z)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1)
  rw [hΘ0 z, h] at h2
  have h3 : HasDerivAt (fun s : ℝ => T z + s) 0 0 := by
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt (continuous_abs.comp (continuous_const.add continuous_id))
      continuous_const).mem_nhds (show abs (T z + 0) < δ by rwa [add_zero])] with s hs
    exact (hΘT s z hz hs).symm
  exact zero_ne_one (h3.unique ((hasDerivAt_id' (0 : ℝ)).const_add (T z)))

variable {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup 3) Q] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E]
  {pr : Q → X} {φ : Q → OrthonormalFrameB 3 E}
  {r : ℕ} {e : L.carrier → (Fin r → ℝ) × (Fin 2 → ℝ)}
  {g : L.carrier → X} {A : ∀ y, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E (g y)}
  {x : (closedCells 2 (n := 1) (oriented E)).Obj}

omit [TopologicalSpace Q] in
/-- **The end of a path at a seam as a band.** A family of embeddings with frames whose points
round the middle interval of an end of its intervals lie on the middle two thirds of a collar of a
surface, where the height is the coordinate of the collar scaled by the blend of `c` and `1`, has
at that end the support of the middle and is there a band, for intervals that blend from the
radius `ε ≤ c / 4` to the radius `1 / 2`. -/
theorem exists_isBand_endFace {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    {oM : Manifold.Orientation (𝓡∂ 3) M} {b : ℝ × L.carrier → M}
    (hb : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ b) (hbi : Function.Injective b)
    (hbo : ∀ (p : ℝ × L.carrier) (B : Basis (Fin 2) ℝ (TangentSpace (𝓡 2) p.2)),
      (B.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
        L.orientation.toFun p.2 →
      ∃ v : Basis (Fin 3) ℝ (TangentSpace (𝓡∂ 3) (b p)),
        (v.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = oM.toFun (b p) ∧
        v 0 = mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) b p ((0 : ℝ), B 0) ∧
        v 1 = mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) b p ((0 : ℝ), B 1) ∧
        v 2 = mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) b p
          ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))))
    {f : M → ℝ} (hfb : ∀ p : ℝ × L.carrier, abs p.1 ≤ 1 → f (b p) = p.1)
    (hfo : ∀ m, abs (f m) < 1 → ∃ p : ℝ × L.carrier, abs p.1 < 1 ∧ b p = m)
    {R : ℕ} {J : (Fin 1 → ℝ) → M → (Fin R → ℝ) × (Fin 3 → ℝ)}
    (hJ : ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡∂ 3)) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) ∞
      (fun p : (Fin 1 → ℝ) × M => J p.1 p.2))
    (hJi : ∀ τ, Function.Injective (J τ))
    (hJd : ∀ τ m, Function.Injective (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) (J τ) m))
    (hJb : Bornology.IsBounded (range fun p : (Fin 1 → ℝ) × M => (J p.1 p.2).1))
    {γ : (((oriented E).obj (1 : ℕ)).obj (op (seamLevel ⦋1⦌))) _⦋1⦌}
    (hsupp : GraphInf.support (EuclideanSpace ℝ (Fin 3)) E (γ.1.2 0) =
      (fun p => (familyPoint J p).toInf) '' {p | (familyPoint J p).2 ∈ boxFamily γ.1.1})
    {gF : (Fin 1 → ℝ) × M → X} {AF : ∀ q, EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] E (gF q)}
    (hF : IsFamilyFrames φ oM γ.1.1 (γ.1.2 0) J gF AF)
    (hside : ∀ τ m, ∀ i : Fin 3, (i : ℕ) < 2 → (γ.1.1 i).b 0 (timePoint τ) < (J τ m).2 i ∧
      (J τ m).2 i < (γ.1.1 i).a (Fin.last _) (timePoint τ)) {k : Fin 2}
    (hmid : ∀ τ m, (γ.1.1 2).a k (timePoint τ) ≤ (J τ m).2 2 →
      (J τ m).2 2 ≤ (γ.1.1 2).b k (timePoint τ) → abs (f m) < 2 / 3)
    {c ε : ℝ} (hε : 0 < ε) (hεc : 4 * ε ≤ c)
    (hband : ∀ τ m, abs (f m) < 2 / 3 → (J τ m).2 2 =
      ((1 - Real.smoothTransition (τ 0)) * c + Real.smoothTransition (τ 0)) * f m)
    (ha : ∀ τ, (γ.1.1 2).a k (timePoint τ) =
      -((1 - Real.smoothTransition (τ 0)) * ε + Real.smoothTransition (τ 0) * (1 / 2)))
    (hb' : ∀ τ, (γ.1.1 2).b k (timePoint τ) =
      (1 - Real.smoothTransition (τ 0)) * ε + Real.smoothTransition (τ 0) * (1 / 2))
    {γ' : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋1⦌}
    (hγ' : γ' = (((oriented E).obj (1 : ℕ)).map (loopIndexMap 2 (endIndex k)).op).app (op ⦋1⦌) γ) :
    GraphInf.support (EuclideanSpace ℝ (Fin 3)) E (γ'.1.2 0) =
      (fun p => (familyPoint (fun τ p => J τ (b p)) p).toInf) ''
        {p | abs p.2.1 < 2 / 3 ∧
          (familyPoint (fun τ p => J τ (b p)) p).2 ∈ boxFamily γ'.1.1} ∧
    ∃ (J' : (Fin 1 → ℝ) → L.carrier × ℝ → (Fin R → ℝ) × (Fin 3 → ℝ))
      (g' : (Fin 1 → ℝ) × (L.carrier × ℝ) → X)
      (A' : ∀ p, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g' p)),
      IsBand φ L.orientation γ'.1.1 J' g' A' ∧ γ'.1.2 0 = bandGraph J' g' A' ∧
      ∀ (y : L.carrier) (v : ℝ), v ∈ Icc (0 : ℝ) 1 →
        (∃ u : ℝ, abs u < 2 / 3 ∧ c * u = ε * (2 * v - 1) ∧
          J' (fun _ => 0) (y, v) = J (fun _ => 0) (b (u, y))) ∧
        J' (fun _ => 1) (y, v) = J (fun _ => 1) (b (v - 1 / 2, y)) := by
  subst hγ'
  let γ' : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋1⦌ :=
    (((oriented E).obj (1 : ℕ)).map (loopIndexMap 2 (endIndex k)).op).app (op ⦋1⦌) γ
  have hincl : ∀ z : (Fin 3 → ℝ) × ExtSimplex 1, z ∈ boxFamily γ'.1.1 → z ∈ boxFamily γ.1.1 :=
    fun z hz i => ⟨((γ.1.1 i).a_mono _ _ (Fin.zero_le _) _).trans_lt (hz i).1,
      (hz i).2.trans_le ((γ.1.1 i).b_mono _ _ (Fin.le_last _) _)⟩
  have hsupp' : GraphInf.support (EuclideanSpace ℝ (Fin 3)) E (γ'.1.2 0) =
      (fun p => (familyPoint (fun τ p => J τ (b p)) p).toInf) ''
        {p | abs p.2.1 < 2 / 3 ∧
          (familyPoint (fun τ p => J τ (b p)) p).2 ∈ boxFamily γ'.1.1} := by
    ext z
    constructor
    · rintro ⟨w, ⟨hw, hwb⟩, rfl⟩
      obtain ⟨⟨τ, m⟩, -, hm⟩ := hsupp.le ⟨w, hw, rfl⟩
      have hwb' : (familyPoint J (τ, m)).2 ∈ boxFamily γ'.1.1 :=
        mem_of_eq_of_mem (congrArg (fun v : TotalInf 3 1 => v.2) hm)
          (show w.1.1.2 ∈ boxFamily γ'.1.1 from hwb)
      have hf : abs (f m) < 2 / 3 := hmid τ m (hwb' 2).1.le (hwb' 2).2.le
      obtain ⟨⟨u, y⟩, hu, rfl⟩ := hfo m (hf.trans (by norm_num))
      refine ⟨(τ, u, y), ⟨?_, hwb'⟩, hm⟩
      rw [hfb (u, y) hu.le] at hf
      exact hf
    · rintro ⟨⟨τ, p⟩, ⟨-, hp⟩, rfl⟩
      obtain ⟨w, hw, hwz⟩ := hsupp.ge ⟨(τ, b p), hincl _ hp, rfl⟩
      refine ⟨w, ⟨hw, ?_⟩, hwz⟩
      show w.1.1.2 ∈ boxFamily γ'.1.1
      exact mem_of_eq_of_mem (congrArg (fun v : TotalInf 3 1 => v.2) hwz) hp
  have hc : 0 < c := by linarith
  obtain ⟨J', g', A', hJ', hJ'G, hJ'e⟩ := exists_isBand_collar (o := L.orientation)
    hb hbi hbo hJ hJi hJd hJb (σ := γ')
    ⟨hF.1, hF.2.1, fun τ m hm v => ⟨hF.2.2 τ m (hincl _ hm) v, hm⟩⟩
    (h := fun τ => (1 - Real.smoothTransition (τ 0)) * ε + Real.smoothTransition (τ 0) * (1 / 2))
    (k := fun τ => (1 - Real.smoothTransition (τ 0)) * c + Real.smoothTransition (τ 0))
    (((contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_apply ℝ ℝ 0))).mul
      contDiff_const).add (Real.smoothTransition.contDiff.comp (contDiff_apply ℝ ℝ 0)))
    (fun τ u y hu => by
      have hf : f (b (u, y)) = u := hfb (u, y) (hu.le.trans (by norm_num))
      rw [hband τ _ (by rwa [hf]), hf])
    ha hb'
    (fun τ => by
      nlinarith [Real.smoothTransition.nonneg (τ 0), Real.smoothTransition.le_one (τ 0)])
    (fun τ m i hi => by
      fin_cases i <;> first
        | exact hside τ m _ hi
        | exact absurd hi (by simp))
    hsupp'
  refine ⟨hsupp', J', g', A', hJ', hJ'G, fun y v hv => ⟨⟨ε / c * (2 * v - 1), ?_, ?_, ?_⟩, ?_⟩⟩
  · have habs : abs (2 * v - 1) ≤ 1 := abs_le.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩
    rw [abs_mul, abs_of_pos (div_pos hε hc)]
    refine lt_of_le_of_lt (mul_le_of_le_one_right (div_pos hε hc).le habs) ?_
    rw [div_lt_iff₀ hc]
    linarith
  · rw [← mul_assoc, mul_div_cancel₀ _ hc.ne']
  · rw [hJ'e _ (y, v) hv]
    simp only [Real.smoothTransition.zero, sub_zero, one_mul, zero_mul, add_zero]
  · rw [hJ'e _ (y, v) hv]
    simp only [Real.smoothTransition.one, sub_self, zero_mul, zero_add, one_mul, div_one]
    rw [show 1 / 2 * (2 * v - 1) = v - 1 / 2 by ring]

/-- **The comparison.** See the module's doc. -/
theorem exists_loopedHom_comp_lowerCell
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
      Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr φ)
    {a : hoCat.mk (unitObject (oriented E) (seamUnit E 0)) ⟶ hoCat.mk x}
    (ha : IsLowerCell φ e g A (Hom.mk W) a)
    (hT : ContDiff ℝ ∞ T) {η : ℝ} (hη : 0 < η) (hK : IsCompact {z | T z ≤ η})
    (hside : ∀ z, T z ≤ η → |z 0| < 2 ∧ |z 1| < 2) (hreg : ∀ z, T z = 0 → fderiv ℝ T z ≠ 0)
    {Φ : W.carrier → EuclideanSpace ℝ (Fin 3)} (hΦ : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ Φ)
    (hΦi : Function.Injective Φ) (hΦd : ∀ w, Bijective (mfderiv (𝓡∂ 3) (𝓡 3) Φ w))
    (hΦo : ∀ w, W.orientation.PreservesAt (Manifold.Orientation.euclidean 3) Φ w)
    (hrange : range Φ = {z | T z ≤ 0}) (hend : ∀ y, T (Φ (W.outEnd y)) = 0)
    (ef : C(EuclideanSpace ℝ (Fin 3), OrthonormalFrameB 3 E))
    (he : ∀ z, ∃ y : PositiveFrame φ, ∀ i,
      (⟨(ef z).proj, (ef z).basis i⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E) =
        ⟨y.proj, y.vec i⟩) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {s ε : ℝ} (hε : 0 < ε), ε ≤ ρ → s + ε < -ε →
      (∀ z, T z ≤ η → s + ε < T z) →
      ∀ {P : EuclideanSpace ℝ (Fin 3) → Prop} (e₁ : C(Subtype P, OrthonormalFrameB 3 E)),
      (∀ z, P z ↔ s - ε < T z ∧ T z < ε) → (∀ z h, e₁ ⟨z, h⟩ = ef z) →
      ∀ {hts : Monotone ![s, 0]}
        {q : (((oriented E).obj (1 : ℕ)).obj (op (seamLevel ⦋1⦌))) _⦋0⦌},
      q.1.1 = chainIntervals ![s, 0] hts hε → q.1.2 0 = heightGraph T e₁ →
      ∀ (h : closedCells.HasUnitFaces 2 (n := 1) (oriented E)
          ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) q)
        {x₀ y₀ : (closedCells 2 (n := 1) (oriented E)).Obj}
        (hs : edgeSource (closedCells 2 (n := 1) (oriented E)).zeroSlice
          (loopedCell (oriented E) ⦋1⦌ q h) = (closedCells 2 (n := 1) (oriented E)).objZero x₀)
        (ht : edgeTarget (closedCells 2 (n := 1) (oriented E)).zeroSlice
          (loopedCell (oriented E) ⦋1⦌ q h) = (closedCells 2 (n := 1) (oriented E)).objZero y₀),
      ∃ (α : hoCat.mk x₀ ⟶ hoCat.mk (unitObject (oriented E) (seamUnit E 0)))
        (β : Δ[1] ⟶ (closedCells 2 (n := 1) (oriented E)).obj (op (zeroIndex 1)))
        (hβ₀ : intervalVertex 0 ≫ β = SSet.const y₀) (hβ₁ : intervalVertex 1 ≫ β = SSet.const x)
        (R : ℕ) (K : (Fin 1 → ℝ) → ℝ × L.carrier → (Fin R → ℝ) × (Fin 3 → ℝ))
        (γ : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋1⦌) (c : ℝ)
        (Θ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
        IsIso α ∧ loopedHom q h hs ht ≫ pathHom β hβ₀ hβ₁ = α ≫ a ∧
        β ≫ closedCells.toCell 2 (n := 1) (oriented E) (zeroIndex 1) =
          SSet.yonedaEquiv.symm γ ∧
        (∀ hu, β = familyLift 2 (n := 1) (oriented E) (zeroIndex 1) (SSet.yonedaEquiv.symm γ) hu) ∧
        ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2)))
          𝓘(ℝ, (Fin R → ℝ) × (Fin 3 → ℝ)) ∞
          (fun p : (Fin 1 → ℝ) × (ℝ × L.carrier) => K p.1 p.2) ∧
        (∀ τ, Function.Injective (K τ)) ∧
        GraphInf.support (EuclideanSpace ℝ (Fin 3)) E (γ.1.2 0) =
          (fun p => (familyPoint K p).toInf) ''
            {p | abs p.2.1 < 2 / 3 ∧ (familyPoint K p).2 ∈ boxFamily γ.1.1} ∧
        (∀ z, Θ 0 z = z) ∧
        (∀ (u : ℝ) y, abs u < 2 / 3 → extendZeroProd R 3 (K (fun _ => 0) (u, y)) =
          extendZeroProd 1 3 (levelCoords T (Θ (c * u) (Φ (W.outEnd y))))) ∧
        (∀ (u : ℝ) y, abs u ≤ 3 / 4 →
          extendZeroProd R 3 (K (fun _ => 1) (u, y)) =
            extendZeroProd r 3 (withHeight r (e y, u))) ∧
        (∃ δ : ℝ, c < δ ∧ δ < η ∧
          ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => Θ p.1 p.2) ∧
          (∀ u v z, Θ (u + v) z = Θ u (Θ v z)) ∧
          (∀ u z, abs (T z) < δ → abs (T z + u) < δ → T (Θ u z) = T z + u) ∧
          ∀ z, abs (T z) < δ → fderiv ℝ T z ≠ 0) ∧ 4 * ε ≤ c ∧
        ∃ (J : (Fin 1 → ℝ) → L.carrier × ℝ → (Fin R → ℝ) × (Fin 3 → ℝ))
          (g' : (Fin 1 → ℝ) × (L.carrier × ℝ) → X)
          (A' : ∀ p, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g' p)),
          IsBand φ L.orientation γ.1.1 J g' A' ∧ γ.1.2 0 = bandGraph J g' A' ∧
          ∀ (y : L.carrier) (v : ℝ), v ∈ Icc (0 : ℝ) 1 →
            extendZeroProd R 3 (J (fun _ => 0) (y, v)) = extendZeroProd 1 3
              (levelCoords T (Θ (ε * (2 * v - 1)) (Φ (W.outEnd y)))) ∧
            extendZeroProd R 3 (J (fun _ => 1) (y, v)) =
              extendZeroProd r 3 (withHeight r (e y, v - 1 / 2)) := by
  classical
  obtain ⟨W', D, a₁, a₂, R', j, σ, t, h', hs', ht', hW', hA, hr₁, hσ, ⟨htI, htG⟩, rfl⟩ := ha
  obtain ⟨⟨hj, hji, hjd⟩, hjc, ⟨-, hσM⟩, hσp, ⟨hjb, hjo, hje, -⟩, -⟩ := hσ
  obtain ⟨ψ, hψo, -, ⟨δψ, hδψ, hψc⟩⟩ := BordismB.Hom.mk_eq_mk_iff.1 hW'
  let Φ' : W'.carrier → EuclideanSpace ℝ (Fin 3) := Φ ∘ ψ
  have hψe : ∀ y, ψ (W'.outEnd y) = W.outEnd y := fun y =>
    hψc (Manifold.halfLineMk 0, y) (lt_of_eq_of_lt (Manifold.halfLineCoord_mk_of_nonneg le_rfl) hδψ)
  have hend' : ∀ y, T (Φ' (W'.outEnd y)) = 0 := fun y => by
    show T (Φ (ψ (W'.outEnd y))) = 0
    rw [hψe]
    exact hend y
  have hrange' : range Φ' = {z | T z ≤ 0} := (ψ.surjective.range_comp Φ).trans hrange
  have hΦ's : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ Φ' := hΦ.comp ψ.contMDiff
  have hΦ'd : ∀ w, Bijective (mfderiv (𝓡∂ 3) (𝓡 3) Φ' w) := fun w => by
    rw [show mfderiv (𝓡∂ 3) (𝓡 3) Φ' w = _ from mfderiv_comp w (hΦ.mdifferentiableAt (by simp))
      (ψ.contMDiff.mdifferentiableAt (by simp))]
    exact (hΦd _).comp ((ψ.isLocalDiffeomorph w).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hΦ'o : ∀ w, W'.orientation.PreservesAt (Manifold.Orientation.euclidean 3) Φ' w :=
    fun w => (hΦo _).comp (hψo w) (hΦ.mdifferentiableAt (by simp))
      (ψ.contMDiff.mdifferentiableAt (by simp))
  -- the flow and the image
  obtain ⟨δ, Θ, hδ, hδη, hΘ, hΘ0, hΘadd, hΘT⟩ := exists_levelFlow hT (c := 0) hη
    (hK.of_isClosed_subset (isClosed_Icc.preimage hT.continuous)
      fun z hz => (zero_add η ▸ hz.2 : T z ≤ η))
    hreg
  simp only [sub_zero] at hΘT
  obtain ⟨χ, c, hc, hcδ, hχs, hχi, hχr, hχd, hχo, hχc⟩ :=
    exists_adapted_immersion hΦ's (hΦi.comp ψ.injective) hΦ'd hΦ'o hT hδ hΘ hΘ0 hΘadd hΘT hend'
      fun z hz => hrange'.ge hz.2
  have hχe : ∀ y, χ (W'.outEnd y) = Φ (W.outEnd y) := fun y => by
    refine (hχc (Manifold.halfLineMk 0, y) ?_).trans ?_
    · rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl]
      exact zero_le_one
    · rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl, mul_zero, neg_zero, hΘ0]
      exact congrArg Φ (hψe y)
  have hχend : ∀ y, T (χ (W'.outEnd y)) = 0 := fun y => by rw [hχe]; exact hend y
  have hχrange : range χ = {z | T z ≤ 0} := hχr.trans hrange'
  obtain ⟨Ψ, hΨ, hΨi, -, hΨb, hΨs, hband, hlow⟩ := exists_levelImage hA (f := fun m => (j m).2 2)
    hr₁ hjb hjo hχs hχi hχrange hχd hχo hc hcδ
    (fun p hp => (hχc p hp).trans (congrArg (Θ _) ((congrArg Φ (hψe p.2)).trans (hχe p.2).symm)))
    hT hΘ hΘ0 hΘadd hΘT hχend fun z hz => exists_eq_outEnd hreg hχs hχd hχrange hz
  have hcη : c ≤ η := (hcδ.trans hδη).le
  refine ⟨min (c / 4) (1 / 4), lt_min (by positivity) (by norm_num),
    fun {s ε} hε hερ hs0 hbelow {P} e₁ hP he₁ {hts q} hqI hqG h {x₀ y₀} hs ht => ?_⟩
  obtain ⟨R, J, U, γ, hav, hγ₀, hγ₁, -, -, hsupp, ⟨-, hKU, h1R, hR'R⟩, ⟨hJ, hJi⟩, hmid, hJ0,
      hJ1, hJband, hJd, hJbdd, hJside, hγI, gF, AF, hF⟩ :=
    exists_seamPath hφ D.orientation hj hji hjd hjc
      (fun m hm => by
        obtain ⟨p, hp, rfl⟩ := hjo m (hm.trans (by norm_num))
        exact exists_mfderiv_height_ne_zero hA.isLocalDiffeomorph_bicollar hj hjb hp)
      hσM hσp htI htG hT hc hε (hερ.trans (min_le_right _ _)) (hερ.trans (min_le_left _ _)) hs0
      (fun z hz => hbelow z (hz.trans hcη))
      (hK.of_isClosed_subset (isClosed_le hT.continuous continuous_const)
        fun z hz => (le_trans hz hcη : T z ≤ η))
      (fun z hz => hside z (hz.trans hcη)) hΨ hΨi hΨs hband hlow ef he e₁ hP he₁ hqI hqG
  -- the square
  have hσ₀ : intervalVertex 0 ≫ SSet.yonedaEquiv.symm γ = SSet.const q := by
    rw [← hγ₀, intervalVertex, ← SSet.stdSimplex.δ_one_eq_const,
      SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  have hσ₁ : intervalVertex 1 ≫ SSet.yonedaEquiv.symm γ =
      SSet.const (seamFace (SimplexCategory.δ (2 : Fin 3)) t) := by
    rw [← hγ₁, intervalVertex, ← SSet.stdSimplex.δ_zero_eq_const,
      SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  have hu := AvoidsIntervals.hasUnitFaceFamily (k := 2) (m := 1)
    (K := (consFunctor 0).obj (⦋1⦌, zeroIndex 0)) hav
  obtain ⟨α, β, hα₀, hα₁, hβ₀, hβ₁, -, hβc, -, hβl, hsq⟩ :=
    exists_loopedHom_comp_pathHom (oriented E) (SSet.yonedaEquiv.symm γ) hσ₀ hσ₁ hu h h'
      (objZero_injective _ (hs.symm.trans (loopedCell_end (oriented E) 0 q h)))
      (objZero_injective _ (ht.symm.trans (loopedCell_end (oriented E) 1 q h)))
      (objZero_injective _ (hs'.symm.trans (loopedCell_end (oriented E) 0 _ h')))
      (objZero_injective _ (ht'.symm.trans (loopedCell_end (oriented E) 1 _ h'))) hs ht hs' ht'
  have hiso := isIso_pathHom (X := closedCells 2 (n := 1) (oriented E)) α hα₀ hα₁
  let b := bicollar W' W'.reverse a₁ a₂
  let γ' : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋1⦌ :=
    (((oriented E).obj (1 : ℕ)).map (loopIndexMap 2 (endIndex 1)).op).app (op ⦋1⦌) γ
  have hγ' : SSet.yonedaEquiv.symm γ ≫ ((oriented E).obj (1 : ℕ)).map
      (loopIndexMap 2 (endIndex 1)).op = SSet.yonedaEquiv.symm γ' :=
    SSet.yonedaEquiv.injective (by
      simp only [SSet.yonedaEquiv_comp, γ']
      erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply])
  have hK0 : ∀ (u : ℝ) y, abs u < 2 / 3 → extendZeroProd R 3 (J (fun _ => 0) (b (u, y))) =
      extendZeroProd 1 3 (levelCoords T (Θ (c * u) (Φ (W.outEnd y)))) := fun u y hu => by
    have hf : (j (b (u, y))).2 2 = u := hjb (u, y) (hu.le.trans (by norm_num))
    rw [hJ0 _ (hKU (show (j (b (u, y))).2 2 ≤ 2 / 3 by rw [hf]; exact (le_abs_self u).trans hu.le)),
      extendZeroProd_padProd h1R,
      show Ψ (b (u, y)) = _ from hΨb (u, y) (by linarith [(abs_lt.1 hu).1]), hχe]
  have hK1 : ∀ (u : ℝ) y, abs u ≤ 3 / 4 → extendZeroProd R 3 (J (fun _ => 1) (b (u, y))) =
      extendZeroProd r 3 (withHeight r (e y, u)) := fun u y hu => by
    rw [congrFun hJ1, extendZeroProd_padProd hR'R]
    exact hje (u, y) hu
  have hεc : 4 * ε ≤ c := by linarith [hερ.trans (min_le_left _ _)]
  -- the band
  obtain ⟨hsupp', J', g', A', hJ', hJ'G, hJ'e⟩ := exists_isBand_endFace (L := L)
    hA.isLocalDiffeomorph_bicollar hA.injective_bicollar (exists_positive_basis_bicollar hA)
    (f := fun m => (j m).2 2) hjb hjo hJ hJi hJd hJbdd hsupp hF hJside (k := (1 : Fin 2)) hmid hε
    hεc hJband
    (fun τ => by
      rw [hγI]
      show (1 - Real.smoothTransition (τ 0)) * (0 - ε) +
        Real.smoothTransition (τ 0) * (-(1 / 2)) = _
      ring)
    (fun τ => by
      rw [hγI]
      show (1 - Real.smoothTransition (τ 0)) * (0 + ε) +
        Real.smoothTransition (τ 0) * (1 / 2) = _
      rw [zero_add])
    (γ' := γ') rfl
  refine ⟨pathHom α hα₀ hα₁, β, hβ₀, hβ₁, R, fun τ p => J τ (b p), γ', c, Θ, hiso, hsq,
    hβc.trans hγ', eq_familyLift_of_eq hγ' hβl,
    hJ.comp (contMDiff_fst.prodMk (hA.isLocalDiffeomorph_bicollar.contMDiff.comp contMDiff_snd)),
    fun τ => (hJi τ).comp hA.injective_bicollar, hsupp', hΘ0, hK0, hK1,
    ⟨δ, hcδ, hδη, hΘ, hΘadd, hΘT, fun z => fderiv_ne_zero_of_flow hT hΘ hΘ0 hΘT⟩, hεc,
    J', g', A', hJ', hJ'G, fun y v hv => ?_⟩
  obtain ⟨⟨u, hu, hcu, h0⟩, h1⟩ := hJ'e y v hv
  refine ⟨?_, ?_⟩
  · rw [h0, ← hcu]
    exact hK0 u y hu
  · rw [h1]
    exact hK1 _ y (abs_le.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩)

end FusionFieldTheory.Handles.Tower
