/-
The square of a minus differential is one scalar when it splits along translates of both families.
-/
import Canon.Lemmas.FloerAnalysis.HAT.Generators
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.MINUS.Degeneration.ChainIndex
import Canon.Lemmas.Manifold.MovePoints
import Mathlib.Algebra.CharP.Two

/-!
# The square of the minus differential is a scalar

Let a bilinear map commute with three differentials whose squares are diagonal.  Where an entry of
the map is non-zero the two scalars at the arguments add up to the one at the value.  For a
triangle map with a fixed generator of a translate of one family this writes the scalar `u x` of
a diagram as a constant plus a polynomial whose monomials come from domains of the translated
diagram.  A monomial common to both comes from a function without a jump along the translated
family.  Without jumps along either family a domain is a multiple of the surface, which is the
domain of no loop of index two when there are at least two basepoints.  So with exponents at
points in every region the scalar is the same at all generators: this replaces the count of
boundary degenerations.

## Main definitions

* `FloerAnalysis.Link.SplitsAlong`: a scalar split along a translate.

## Main results

* `FloerAnalysis.Link.add_eq_of_bilinear`: the scalars add along a bilinear chain map.
* `FloerAnalysis.Link.eq_on_of_two_comparisons`: no jumps, one value.
* `FloerAnalysis.Link.eq_of_splitsAlong`: the scalar is the same at all generators.
-/

open Set Filter HeegaardFloer
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis.Link

/-- **The scalars add along a bilinear chain map**, along each non-zero entry. -/
theorem add_eq_of_bilinear {R : Type*} [CommRing R] [_root_.IsDomain R] [CharP R 2] {G G' G'' : Type*}
    {δ : (G →₀ R) →ₗ[R] G →₀ R} {δ' : (G' →₀ R) →ₗ[R] G' →₀ R} {δ'' : (G'' →₀ R) →ₗ[R] G'' →₀ R}
    (F : (G →₀ R) →ₗ[R] (G' →₀ R) →ₗ[R] G'' →₀ R)
    (hF : ∀ a b, δ'' (F a b) = F (δ a) b + F a (δ' b)) {u : G → R} {q : R} {u'' : G'' → R}
    {x : G} {θ : G'} (hx : δ (δ (Finsupp.single x 1)) = Finsupp.single x (u x))
    (hθ : δ' (δ' (Finsupp.single θ 1)) = Finsupp.single θ q)
    (hv : ∀ v, δ'' (δ'' (Finsupp.single v 1)) = Finsupp.single v (u'' v))
    {v : G''} (hne : F (Finsupp.single x 1) (Finsupp.single θ 1) v ≠ 0) :
    u x + q = u'' v := by
  have hdiag : ∀ S : G'' →₀ R, δ'' (δ'' S) v = S v * u'' v := by
    classical
    intro S
    induction S using Finsupp.induction_linear with
    | zero => simp
    | add S T hS hT => simp [map_add, hS, hT, add_mul]
    | single w r =>
      rw [← Finsupp.smul_single_one, map_smul, map_smul, hv, Finsupp.smul_apply,
        Finsupp.smul_apply, Finsupp.single_apply, Finsupp.single_apply]
      split_ifs with h
      · simp [h]
      · simp
  have h2 : ∀ S : G'' →₀ R, S + S = 0 := fun S => by
    rw [← two_smul R S, CharTwo.two_eq_zero, zero_smul]
  have key : δ'' (δ'' (F (Finsupp.single x 1) (Finsupp.single θ 1))) =
      (u x + q) • F (Finsupp.single x 1) (Finsupp.single θ 1) := by
    rw [hF, map_add, hF, hF, hx, hθ,
      show ∀ a b c : G'' →₀ R, (a + b) + (b + c) = a + c from fun a b c => by
        rw [add_assoc, ← add_assoc b, h2, zero_add]]
    rw [← Finsupp.smul_single_one x (u x), ← Finsupp.smul_single_one θ q, map_smul, map_smul,
      LinearMap.smul_apply, ← add_smul]
  have h := congrArg (fun S : G'' →₀ R => S v) key
  simp only [hdiag, Finsupp.smul_apply, smul_eq_mul] at h
  exact (mul_left_cancel₀ hne (h.trans (mul_comm _ _))).symm

/-- A function with one value on each component of the complement of a set. -/
def IsRegionwise {X : Type*} [TopologicalSpace X] (A : Set X) (f : X → ℤ) : Prop :=
  ∀ p ∈ Aᶜ, ∀ z ∈ connectedComponentIn Aᶜ p, f z = f p

section Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {A B C C' : Set S} {W : Set S}
  {f g g' : S → ℤ}

/-- Near a point off `A ∪ C` a function has one value off `A ∪ B` if it agrees on points in every
region of `A ∪ B ∪ C` with a function that is regionwise for `A ∪ C`. -/
theorem exists_value_near (hA : IsClosed A) (hC : IsClosed C) (hf : IsRegionwise (A ∪ B) f)
    (hd : Dense C ᶜ) (hg : IsRegionwise (A ∪ C) g)
    (hW : ∀ p ∈ (A ∪ B ∪ C)ᶜ, ∃ w ∈ W, w ∈ connectedComponentIn (A ∪ B ∪ C)ᶜ p)
    (he : EqOn f g W) (hB : IsClosed B) {p : S} (hp : p ∈ (A ∪ C)ᶜ) :
    ∀ᶠ z in 𝓝 p, z ∈ (A ∪ B)ᶜ → f z = g p := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  filter_upwards [((hA.union hC).isOpen_compl.connectedComponentIn).mem_nhds
    (mem_connectedComponentIn hp)] with z hz hzo
  -- a nearby point off the third set
  obtain ⟨y, ⟨hy₁, hy₂⟩, hyC⟩ : (connectedComponentIn (A ∪ B)ᶜ z ∩
      connectedComponentIn (A ∪ C)ᶜ p ∩ Cᶜ).Nonempty :=
    hd.inter_open_nonempty _
      ((hA.union hB).isOpen_compl.connectedComponentIn.inter
        (hA.union hC).isOpen_compl.connectedComponentIn) ⟨z, mem_connectedComponentIn hzo, hz⟩
  have hy : y ∈ (A ∪ B ∪ C)ᶜ := fun h =>
    h.elim (connectedComponentIn_subset _ _ hy₁) hyC
  obtain ⟨w, hw, hwy⟩ := hW y hy
  have h₁ : w ∈ connectedComponentIn (A ∪ B)ᶜ y :=
    connectedComponentIn_mono y (compl_subset_compl.2 subset_union_left) hwy
  have h₂ : w ∈ connectedComponentIn (A ∪ C)ᶜ y :=
    connectedComponentIn_mono y
      (compl_subset_compl.2 (union_subset_union_left C subset_union_left)) hwy
  rw [← hf z hzo y hy₁, ← hf y (connectedComponentIn_subset _ _ hy₁) w h₁, he hw,
    hg y (connectedComponentIn_subset _ _ hy₂) w h₂, hg p hp y hy₂]

/-- **No jumps, one value.**  Let a regionwise function of two sets agree, at points in every
region of the three, with regionwise functions of each of them and a translate of the other.
Then it takes one value off the two sets, on a connected surface, when the sets meet finitely. -/
theorem eq_on_of_two_comparisons [IsManifold 𝓘(ℝ, ℂ) ∞ S] [T2Space S] [PreconnectedSpace S]
    (hA : IsClosed A) (hB : IsClosed B) (hC : IsClosed C) (hC' : IsClosed C')
    (hd : Dense (A ∪ B)ᶜ) (hdC : Dense Cᶜ) (hdC' : Dense C'ᶜ)
    (hAB : (A ∩ B).Finite) (hBC : (B ∩ C).Finite) (hAC' : (A ∩ C').Finite)
    (hf : IsRegionwise (A ∪ B) f) (hg : IsRegionwise (A ∪ C) g)
    (hg' : IsRegionwise (B ∪ C') g')
    (hW : ∀ p ∈ (A ∪ B ∪ C)ᶜ, ∃ w ∈ W, w ∈ connectedComponentIn (A ∪ B ∪ C)ᶜ p)
    (hW' : ∀ p ∈ (B ∪ A ∪ C')ᶜ, ∃ w ∈ W, w ∈ connectedComponentIn (B ∪ A ∪ C')ᶜ p)
    (he : EqOn f g W) (he' : EqOn f g' W) {p q : S} (hp : p ∈ (A ∪ B)ᶜ) (hq : q ∈ (A ∪ B)ᶜ) :
    f p = f q := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  set X : Set S := A ∩ B ∪ (B ∩ C) ∪ A ∩ C' with hX
  have hnear : ∀ r ∈ Xᶜ, ∃ c, ∀ᶠ z in 𝓝 r, z ∈ (A ∪ B)ᶜ → f z = c := by
    intro r hr
    simp only [hX, mem_compl_iff, mem_union, mem_inter_iff, not_or, not_and] at hr
    obtain ⟨⟨hab, hbc⟩, hac'⟩ := hr
    by_cases hrA : r ∈ A
    · have hro : r ∈ (B ∪ C')ᶜ := fun h => h.elim (hab hrA) (hac' hrA)
      have h := exists_value_near (A := B) (B := A) (C := C') (f := f) hB hC'
        (by rwa [IsRegionwise, union_comm]) hdC' hg' hW' he' hA hro
      rw [union_comm B A] at h
      exact ⟨_, h⟩
    by_cases hrB : r ∈ B
    · have hro : r ∈ (A ∪ C)ᶜ := fun h => h.elim hrA (hbc hrB)
      exact ⟨_, exists_value_near hA hC hf hdC hg hW he hB hro⟩
    have hro : r ∈ (A ∪ B)ᶜ := fun h => h.elim hrA hrB
    refine ⟨f r, ?_⟩
    filter_upwards [(hA.union hB).isOpen_compl.connectedComponentIn.mem_nhds
      (mem_connectedComponentIn hro)] with z hz _
    exact hf r hro z hz
  choose! c hc using hnear
  have hXf : X.Finite := (hAB.union hBC).union hAC'
  have hconn : IsPreconnected Xᶜ := by
    rw [compl_eq_univ_sdiff]
    exact Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ))
      (by rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; exact_mod_cast one_lt_two)
      isOpen_univ isPreconnected_univ (fun x _ => BoundarylessManifold.isInteriorPoint) hXf
  have hval : ∀ r ∈ Xᶜ, ∀ᶠ y in 𝓝 r, y ∈ Xᶜ → c y = c r := by
    intro r hr
    filter_upwards [eventually_eventually_nhds.2 (hc r hr)] with y hy hyX
    obtain ⟨z, ⟨h₁, h₂⟩, hzo⟩ := mem_closure_iff_nhds.1 (hd y) _ (inter_mem hy (hc y hyX))
      |>.imp fun z hz => (⟨⟨hz.1.1 hz.2, hz.1.2 hz.2⟩, hz.2⟩ :
        (f z = c r ∧ f z = c y) ∧ z ∈ (A ∪ B)ᶜ)
    exact h₂.symm.trans h₁
  have hcont : ContinuousOn c Xᶜ := fun r hr => by
    refine tendsto_nhds_of_eventually_eq (f := c) ?_
    exact eventually_nhdsWithin_iff.2 (hval r hr)
  have hsub : (A ∪ B)ᶜ ⊆ Xᶜ := compl_subset_compl.2
    (union_subset (union_subset (fun _ h => .inl h.1) fun _ h => .inr h.1) fun _ h => .inl h.1)
  have hfc : ∀ r ∈ (A ∪ B)ᶜ, f r = c r := fun r hr => (hc r (hsub hr)).self_of_nhds hr
  rw [hfc p hp, hfc q hq]
  exact hconn.constant hcont (hsub hp) (hsub hq)

end Surface

section Scalar

variable {l : ℕ}

/-- The scalar is a constant plus a polynomial each monomial of which gives, at the points `W`,
the values of a function regionwise for `A ∪ C`. -/
def SplitsAlong {G X : Type*} [TopologicalSpace X] (A C : Set X) (W : Fin l → X)
    (u : G → MvPolynomial (Fin l) (ZMod 2)) : Prop :=
  ∃ (q : MvPolynomial (Fin l) (ZMod 2)) (v : G → MvPolynomial (Fin l) (ZMod 2)),
    (∀ x, u x = q + v x) ∧
      ∀ x, ∀ e ∈ (v x).support, ∃ g : X → ℤ, IsRegionwise (A ∪ C) g ∧ ∀ i, g (W i) = (e i : ℤ)

variable (D : PointedDiagram)

/-- The domain of a class has one value on every region. -/
theorem isRegionwise_of_isDomain {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    {f : D.Surface → ℤ} (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f) :
    IsRegionwise (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper) f :=
  fun _ hp _ hz => hf.eq_of_mem_connectedComponentIn (fun k => (D.isClosed_circles k).1)
    (fun k => (D.isClosed_circles k).2) hp hz

/-- **The scalar is the same at all generators.**  On a diagram with at least two basepoints let
every monomial of `u x` give the multiplicities at `W` of a loop of index two at `x`, let `u`
split along a translate `C` of the upper family and along a translate `C'` of the lower family,
and let `W` meet every region of the two triples.  Then `u` takes one value. -/
theorem eq_of_splitsAlong (hk : 2 ≤ D.k) {W : Fin l → D.Surface}
    (hWoff : ∀ i, W i ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    {u : D.Generator → MvPolynomial (Fin l) (ZMod 2)}
    (hu : ∀ x, ∀ e ∈ (u x).support,
      ∃ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 x.1,
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 2 ∧
        ∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (W i) φ (e i))
    {C C' : Set D.Surface} (hC : IsClosed C) (hC' : IsClosed C') (hdC : Dense Cᶜ)
    (hdC' : Dense C'ᶜ) (hBC : (Manifold3.circleSet D.upper ∩ C).Finite)
    (hAC' : (Manifold3.circleSet D.lower ∩ C').Finite)
    (hsC : SplitsAlong (Manifold3.circleSet D.lower) C W u)
    (hsC' : SplitsAlong (Manifold3.circleSet D.upper) C' W u)
    (hW : ∀ p ∈ (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ C)ᶜ, ∃ i,
      W i ∈ connectedComponentIn
        (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ C)ᶜ p)
    (hW' : ∀ p ∈ (Manifold3.circleSet D.upper ∪ Manifold3.circleSet D.lower ∪ C')ᶜ, ∃ i,
      W i ∈ connectedComponentIn
        (Manifold3.circleSet D.upper ∪ Manifold3.circleSet D.lower ∪ C')ᶜ p)
    (x y : D.Generator) : u x = u y := by
  obtain ⟨q, v, hv, hvs⟩ := hsC
  obtain ⟨q', v', hv', hvs'⟩ := hsC'
  by_contra hne
  obtain ⟨e, he⟩ : ∃ e, MvPolynomial.coeff e (u x) ≠ MvPolynomial.coeff e (u y) := by
    by_contra! h
    exact hne (MvPolynomial.ext _ _ h)
  -- the monomial occurs in the three families of polynomials
  have hocc : ∀ {w : D.Generator → MvPolynomial (Fin l) (ZMod 2)}
      {r : MvPolynomial (Fin l) (ZMod 2)}, (∀ z, u z = r + w z) → ∃ z, e ∈ (w z).support :=
    fun {w r} h => by
      by_contra! h'
      simp only [MvPolynomial.notMem_support_iff] at h'
      exact he (by rw [h x, h y, MvPolynomial.coeff_add, MvPolynomial.coeff_add, h' x, h' y])
  obtain ⟨z₀, hz₀⟩ := hocc (w := u) (r := 0) fun z => (zero_add _).symm
  obtain ⟨z₁, hz₁⟩ := hocc hv
  obtain ⟨z₂, hz₂⟩ := hocc hv'
  obtain ⟨φ, hμ, hφ⟩ := hu z₀ e hz₀
  obtain ⟨g, hg, hge⟩ := hvs z₁ e hz₁
  obtain ⟨g', hg', hge'⟩ := hvs' z₂ e hz₂
  obtain ⟨f, hf⟩ := exists_isDomain φ
  have hfe : ∀ i, f (W i) = (e i : ℤ) := fun i => ((hf _ (hWoff i) _).1 (hφ i)).symm
  have hd : Dense (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper)ᶜ := by
    rw [compl_union]
    exact (dense_compl_iUnion_range D.isCurveFamily_lower).inter_of_isOpen_left
      (dense_compl_iUnion_range D.isCurveFamily_upper)
      (isClosed_iUnion_of_finite fun k => (D.isClosed_circles k).1).isOpen_compl
  have : ConnectedSpace D.Surface := D.isOfType.connectedSpace
  have hconst : ∀ {p r : D.Surface},
      p ∈ (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper)ᶜ →
      r ∈ (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper)ᶜ → f p = f r :=
    fun hp hr => eq_on_of_two_comparisons (W := range W)
    (isClosed_iUnion_of_finite fun k => (D.isClosed_circles k).1)
    (isClosed_iUnion_of_finite fun k => (D.isClosed_circles k).2) hC hC' hd hdC hdC'
    (finite_curves_inter D.isCurveFamily_lower D.isCurveFamily_upper D.crosses) hBC hAC' (isRegionwise_of_isDomain D hf) hg hg'
    (fun p hp => (hW p hp).elim fun i hi => ⟨_, mem_range_self i, hi⟩)
    (fun p hp => (hW' p hp).elim fun i hi => ⟨_, mem_range_self i, hi⟩)
    (by rintro _ ⟨i, rfl⟩; rw [hfe, hge]) (by rintro _ ⟨i, rfl⟩; rw [hfe, hge']) hp hr
  obtain ⟨p₀, hp₀⟩ := hd.nonempty
  have h2 := D.index_eq_sum_add_of_chain (l := 0) (p := fun _ => z₀) hμ rfl rfl
    (ψ := fun i => i.elim0) (ν := fun i => i.elim0) (fun i => i.elim0) (K := f p₀)
    fun r hr => ⟨fun i => i.elim0, fun i => i.elim0, by
      simpa using (hf r hr _).2 (hconst hp₀ hr)⟩
  simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add] at h2
  have hk' : (2 : ℤ) ≤ (D.k : ℤ) := by exact_mod_cast hk
  rcases lt_trichotomy (f p₀) 0 with h | h | h <;> nlinarith

end Scalar

end FloerAnalysis.Link
