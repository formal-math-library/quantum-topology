/-
The invariant of U(N) of a plumbed manifold as an invariant of its modular category.
-/
import Canon.Lemmas.ChernSimons.UnitaryCategory.KirbySum
import Canon.Lemmas.Kirby.PositiveCores.Reorient
import Canon.Lemmas.ReshetikhinTuraev.ChainedLink
import Canon.ReshetikhinTuraev.Refined

/-!
# The invariant of `U(N)` of plumbed manifolds

In a modular category whose simple objects are the colours of `U(N)` at level `k`, the
Reshetikhin–Turaev evaluation of a plumbing link in the Kirby colour is the surgery sum of `U(N)`.
So `ChernSimons.unitaryPlumbingValue` is the spin invariant of this category at even level and its
invariant at odd level.

## Main results

* `ReshetikhinTuraev.gradedKirbySum_of_isFramedClosure`: the evaluation of a closed braid.
* `ChernSimons.isGradedEvaluation_iff_eq_unitaryKirbySum`: the evaluation of a plumbing link.
* `ChernSimons.isStabilisedSpinValue_unitaryPlumbingValue`: even level.
* `ChernSimons.isStabilisedValue_unitaryPlumbingValue`: odd level.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits TensorCat
open scoped Manifold ContDiff ComplexConjugate

universe w v u

namespace ReshetikhinTuraev

open braidClosureValue

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}
  [Fintype (SimpleClass C)] [HasBiproduct fun a : SimpleClass C => a.out]

open Classical in
/-- The evaluation of a closed braid in colours of given degrees, as a sum over the colourings of
the framed link. -/
theorem gradedKirbySum_of_isFramedClosure {G : Type*} (deg : SimpleClass C → G) {m : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {d : Fin m → G} {n : ℕ} {w : List (Fin (n - 1) × Bool)} {e : Fin m → Component w}
    (h : Braid.IsFramedClosure w L e) {d' : Component w → G} (hd : ∀ i, d' (e i) = d i) :
    gradedKirbySum k θ (fun a : SimpleClass C => a.out) deg w d' =
      ∑ f : Fin m → SimpleClass C, if ∀ i, deg (f i) = d i then
        (∏ i, ribbonScalarDim k θ (f i).out) * endScalar k
          (colouredTrace θ (fun a : SimpleClass C => a.out) w (f ∘ h.equiv.symm)) else 0 := by
  refine (Fintype.sum_equiv (Equiv.arrowCongr h.equiv (Equiv.refl _)) _ _ fun f => ?_).symm
  refine if_congr (h.equiv.forall_congr fun i => ?_) (congrArg (· * _) ?_) rfl
  · have he : d' (h.equiv i) = d i := hd i
    simp [he]
  · exact Fintype.prod_equiv h.equiv _ _ fun i => by simp

end ReshetikhinTuraev

namespace ChernSimons

open FurtherTheory.UnitaryPlumbing ReshetikhinTuraev ReshetikhinTuraev.braidClosureValue

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {N k : ℕ}
  {e : SimpleClass C ≃ ⋃ t, unitaryColours N k t}
  (hdim : ∀ c, ribbonScalarDim ℂ θ c.out = unitaryDimension N k (e c).1)
  (htwist : ∀ c, twistScalar ℂ θ c.out = unitaryTwist N k (e c).1)
  (hS : ∀ c d, sMatrix ℂ θ c d = conj (unitarySMatrix N k (e c).1 (e d).1 /
    unitarySMatrix N k (weylVector N) (weylVector N)))
  (h : IsPremodular ℂ θ) {m : ℕ} {Γ : Plumbing.Graph m}
  {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

include hdim htwist hS h

open Classical in
/-- **The surgery sum of `U(N)` is the evaluation of the plumbing link**, its components oriented so
that neighbours have linking number `1`, in the parts of the Kirby colour of the degrees `c`. -/
theorem isGradedEvaluation_iff_eq_unitaryKirbySum (hN : 0 < N)
    (hL : Plumbing.IsChainedLink Γ.graph L)
    (hlk : ∀ i j, Γ.graph.Adj i j → L.sphereLinkingNumber i j = 1) {G : Type*}
    {deg : SimpleClass C → G} {d : Fin m → G} {c : Fin m → ℤ}
    (hdeg : ∀ i a, deg a = d i ↔ (e a).1 ∈ unitaryColours N k (c i)) {F : ℂ} :
    IsGradedEvaluation ℂ θ deg ⟨L, Γ.weight⟩ d F ↔
      F = unitaryKirbySum N k Γ fun i => unitaryColours N k (c i) := by
  have hF : IsFusion ℂ C := h.1
  have := hF.monoidalPreadditiveB
  have := hF.monoidalLinear
  have := SimpleClass.finite_of_isFiniteAbelian ℂ C
  have := Fintype.ofFinite (SimpleClass C)
  have := IsLocallyFinite.hasFiniteBiproducts ℂ C
  have key : ∀ {n : ℕ} {w : List (Fin (n - 1) × Bool)} {e' : Fin m → Component w}
      (_ : Braid.IsFramedClosure w ⟨L, Γ.weight⟩ e') {d' : Component w → G}
      (_ : ∀ i, d' (e' i) = d i),
      gradedKirbySum ℂ θ (fun a : SimpleClass C => a.out) deg w d' =
        unitaryKirbySum N k Γ fun i => unitaryColours N k (c i) :=
    fun {n w e'} hw {d'} hd' => by
      rw [gradedKirbySum_of_isFramedClosure deg hw hd',
        ← sum_eq_unitaryKirbySum hdim hS h htwist hL.1.isAcyclic (fun i a => (hdeg i _).trans
          ((dual_mem_unitaryColours_iff hdim hS h hN).trans (hdeg i a).symm))
          (fun _ => Set.subset_iUnion _ _) hdeg]
      refine Finset.sum_congr rfl fun f _ => if_congr Iff.rfl (congrArg _ ?_) rfl
      exact endScalar_colouredTrace_of_isChainedLink (fun a : SimpleClass C => a.out) h.2
        hF.unit_end (fun a => IsLocallyFinite.bijective_algebraMap_end ℂ a.out)
        (fun a => ribbonScalarDim_ne_zero ℂ θ a.out) hw hL hlk f
  constructor
  · rintro ⟨n, w, e', d', hw, hd', _, _, rfl⟩
    convert key hw hd'
  · rintro rfl
    obtain ⟨n, w, e', hw⟩ := Knot.IntFramedLink.exists_isFramedClosure ⟨L, Γ.weight⟩
    have hd' : ∀ i, (d ∘ hw.equiv.symm) (e' i) = d i := fun i =>
      congrArg d (hw.equiv.symm_apply_apply i)
    exact ⟨n, w, e', _, hw, hd', inferInstance, inferInstance, (key hw hd').symm⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {T : Knot.Tube L}
  {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} (hp : Γ.IsPlumbingPresentation T o φ)
  (hΓ : Γ.graph.IsAcyclic) (hdet : Γ.linkingMatrix.det ≠ 0) {c : Fin m → ℤ}
  (hc : ∀ v, Γ.linkingMatrix.mulVec c v ≡ Γ.weight v [ZMOD 2])

omit hdim htwist hS h in
include hp in
/-- Neighbours have linking number `1` in a plumbing presentation. -/
theorem sphereLinkingNumber_of_isPlumbingPresentation {i j : Fin m} (hij : Γ.graph.Adj i j) :
    L.sphereLinkingNumber i j = 1 := by
  have h := congrFun (congrFun hp.2.1 i) j
  rwa [Knot.Link.linkingMatrix, Plumbing.Graph.linkingMatrix, Matrix.of_apply, Matrix.of_apply,
    if_neg hij.ne, if_neg hij.ne, if_pos hij] at h

include hp

/-- **The invariant of `U(N)` at even level** of a plumbed manifold is its spin invariant. -/
theorem isStabilisedSpinValue_unitaryPlumbingValue [ConnectedSpace M] (hN : 0 < N)
    {deg : SimpleClass C → ℤˣ} (hdeg : ∀ a t, (e a).1 ∈ unitaryColours N k t → deg a = (-1) ^ t)
    {p₀ : Manifold.OrientedFrameBundle o} {σ : Manifold.SpinStructureB o p₀}
    (hσ : ∀ i, Manifold.GeneralisedSpinStructure.IsMeridianValue (c := (-1 : ℤˣ)) σ φ T i
      ((-1) ^ c i)) :
    IsStabilisedSpinValue ℂ θ deg σ (unitaryPlumbingValue N k Γ hΓ hdet c hc) := by
  refine ⟨m, ⟨L, Γ.weight⟩, T, φ, fun i => (-1) ^ c i, _, hp.2.2.isSurgeryExterior hp.1.2, hσ,
    (isGradedEvaluation_iff_eq_unitaryKirbySum hdim htwist hS h hN hp.1.1
      (fun i j => sphereLinkingNumber_of_isPlumbingPresentation hp)
      fun i a => ⟨fun ha => ?_, hdeg a (c i)⟩).2 rfl, ?_⟩
  · obtain ⟨t, ht⟩ := Set.mem_iUnion.1 (e a).2
    have hev : Even (t - c i) := (Int.negOnePow_eq_iff _ _).1 ((hdeg a t ht).symm.trans ha)
    exact unitaryColours_congr
      ((Int.modEq_iff_dvd.2 (even_iff_two_dvd.1 hev)).symm.mul_left _) ▸ ht
  · rw [stabilisedEvaluation, gaussSum_eq_unitaryKirbySum hdim h htwist,
      gaussSum_eq_unitaryKirbySum hdim h htwist, hp.2.1]
    rfl

/-- **The invariant of `U(N)` at odd level** of a plumbed manifold is its invariant. -/
theorem isStabilisedValue_unitaryPlumbingValue (hN : 0 < N) (hk : Odd k) :
    IsStabilisedValue ℂ θ o (unitaryPlumbingValue N k Γ hΓ hdet c hc) := by
  obtain ⟨hf, ⟨i, hi⟩, hg, ho⟩ :
    Kirby.IsSurgeryExterior ⟨L, Γ.weight⟩ T M o φ := hp.2.2.isSurgeryExterior hp.1.2
  refine ⟨m, ⟨L, Γ.weight⟩, _, ⟨inferInstance, T, hf, i, φ, hi, hg, ho⟩,
    (isGradedEvaluation_iff_eq_unitaryKirbySum hdim htwist hS h hN hp.1.1
      (fun i j => sphereLinkingNumber_of_isPlumbingPresentation hp)
      fun i a => iff_of_true rfl ((unitaryColours_eq_iUnion hk (c i)).symm.subset (e a).2)).2 rfl,
    ?_⟩
  rw [stabilisedEvaluation, gaussSum_eq_unitaryKirbySum hdim h htwist,
    gaussSum_eq_unitaryKirbySum hdim h htwist, hp.2.1]
  rfl

end ChernSimons

end
