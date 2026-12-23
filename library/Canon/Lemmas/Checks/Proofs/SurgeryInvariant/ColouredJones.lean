/-
The sum of Reshetikhin and Turaev of a framed link as a coloured Jones polynomial.
-/
import Canon.Bridge.Proofs.KnotPolynomial.FramedLinkFunction
import Canon.Bridge.Proofs.WRT.Values
import Canon.Lemmas.ComplementaryLemmas.FramedDiagramInertia
import Canon.Lemmas.WRT.KnotSurgeryTools
import Canon.Lemmas.WRT.LinkSumUnique

/-!
# The invariant of Reshetikhin and Turaev through the coloured Jones polynomial

The sum `WRT.IsLinkSum` of a framed link of the 3-sphere is computed on a diagram, with the Kauffman
bracket and the Kirby colour.  It is the coloured Jones polynomial of the framed link in space with
the colour `Ω_r = ∑_{i=0}^{r-2} [i+1] V_i` of the representation ring on every component, evaluated
at the root of unity (habiro-unified-wrt p. 37).  The number `WRT.diagramInvariant` of a diagram is
the quotient (11.2) of these sums.

## Main results

* `Checks.SurgeryInvariant.isLinkSum_iff_eq_sum`: the sum over the colours.
* `Checks.SurgeryInvariant.isLinkSum_iff`: `I_ζ(L) = ev_ζ J_L(Ω_r, …, Ω_r)`.
* `Checks.SurgeryInvariant.diagramInvariant_eq`: `τ_ζ(L) = I_ζ(L) / (I_ζ(U₊)^σ₊ I_ζ(U₋)^σ₋)`.
-/

noncomputable section

open LaurentPolynomial Metric
open scoped Manifold

namespace Checks.SurgeryInvariant

variable {n : ℕ}

section Sum

variable (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n)

/-- A sum over the functions to `Fin N` is a sum over the functions with values below `N`. -/
theorem sum_pi_fin {M : Type*} [AddCommMonoid M] (N : ℕ) (f : (Fin n → ℕ) → M) :
    ∑ c : Fin n → Fin N, f (fun i => c i) =
      ∑ c ∈ Fintype.piFinset fun _ : Fin n => Finset.range N, f c := by
  refine Finset.sum_bij (fun c _ i => (c i : ℕ)) (fun c _ => by simp) (fun c _ d _ h => ?_)
    (fun c hc => ⟨fun i => ⟨c i, ?_⟩, Finset.mem_univ _, rfl⟩) fun _ _ => rfl
  · exact funext fun i => Fin.ext (congrFun h i)
  · simpa using (Fintype.mem_piFinset.1 hc) i

/-- The coloured Jones polynomial with one linear combination of the `V_i` on every component. -/
theorem multilinearExtension_sum {B : Type*} [CommRing B] [Algebra ℤ[T;T⁻¹] B] {S : Subring B}
    {R : Type*} [Ring R] [Algebra S R] {V : ℕ → R} (hV : QuantumSl2.IsRepresentationRing S V)
    (q : ℕ → S) (N : ℕ) :
    (ColoredJones.multilinearExtension hV K fun _ => ∑ i ∈ Finset.range N, q i • V i) =
      ∑ c : Fin n → Fin N, (∏ i, (q (c i) : B)) *
        algebraMap ℤ[T;T⁻¹] B (ColoredJones.linkFunction K fun i => (c i : ℕ) + 1) := by
  classical
  have hb (i : ℕ) : V i = Module.Basis.mk hV.linearIndependent hV.span_range.ge i :=
    (Module.Basis.mk_apply _ _ i).symm
  have hr (k : ℕ) : (Module.Basis.mk hV.linearIndependent hV.span_range.ge).repr
      (∑ i ∈ Finset.range N, q i • V i) k = if k < N then q k else 0 := by
    simp_rw [hb, map_sum, map_smul, Module.Basis.repr_self, Finsupp.finsetSum_apply,
      Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply]
    simp
  rw [ColoredJones.multilinearExtension, sum_pi_fin N fun c => (∏ i, (q (c i) : B)) *
        algebraMap ℤ[T;T⁻¹] B (ColoredJones.linkFunction K fun i => c i + 1)]
  refine (Finset.sum_subset (Fintype.piFinset_subset _ (fun _ => Finset.range N) fun _ k hk => ?_)
    fun c _ hc => ?_).trans (Finset.sum_congr rfl fun c hc => ?_)
  · by_contra h
    simp_all
  · rw [Fintype.mem_piFinset] at hc
    obtain ⟨i, hi⟩ := not_forall.1 hc
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [Finsupp.notMem_support_iff.1 hi]; rfl),
      zero_mul]
  · refine congrArg (· * _) (Finset.prod_congr rfl fun i _ => ?_)
    rw [hr, if_pos (by simpa using Fintype.mem_piFinset.1 hc i)]

/-- The Kirby coloured Jones polynomial of a diagram is the sum of the coloured Jones functions of
its framed link, at `T = A⁻¹`. -/
theorem kirbyJones_eq_sum_linkFunction {D : Canon.LinkDiagram}
    (hD : D.RepresentsFramed K.toPeriodOneFramed) (r : ℕ) :
    D.kirbyJones r = ∑ c : Fin n → Fin (r - 1), (∏ i, Canon.bracketQInt ((c i : ℕ) + 1)) *
      invert (ColoredJones.linkFunction K fun i => (c i : ℕ) + 1) := by
  classical
  obtain ⟨κ, hlk, h⟩ : ∃ κ : D.Component ≃ Fin n,
      (∀ x y, D.doubledLinkingMatrix x y = 2 * K.toPeriodOneFramed.linkingMatrix (κ x) (κ y)) ∧
      ∀ c : Fin n → ℤ, Canon.Skein.SpaceBracket.evalAt (isUnit_T (R := ℤ) 1).unit
        (D.coloredBracket (c ∘ κ)) = Canon.Skein.SpaceBracket.threadValue
          (isUnit_T (R := ℤ) 1).unit K.toPeriodOneFramed.toFramedLink
          fun i : Fin n => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (c i) :=
    hD.exists_evalAt_coloredBracket_eq (isUnit_T (R := ℤ) 1).unit
  have hs : ∀ x, D.selfWrithe x = K.toPeriodOneFramed.framingNumber (κ x) := fun x => by
    refine mul_left_cancel₀ (two_ne_zero (α := ℤ)) ?_
    rw [← D.doubledLinkingMatrix_self, hlk]
    exact congrArg (2 * ·) (dif_pos rfl)
  rw [Canon.LinkDiagram.kirbyJones]
  refine Fintype.sum_equiv (κ.arrowCongr (Equiv.refl _)) _ _ fun c => congrArg₂ (· * ·) ?_ ?_
  · exact Fintype.prod_equiv κ _ _ fun x => by simp
  · let m : Fin n → ℕ := fun i => c (κ.symm i)
    have h1 := K.invert_linkFunction_eq_threadValue m
    have h2 := (Canon.evalAt_variable _).symm.trans (h fun i => (m i : ℤ))
    refine Eq.trans ?_ h1.symm
    rw [Canon.LinkDiagram.framedColoredJones]
    refine congrArg₂ (fun a b => C a * b) ?_ (Eq.trans (congrArg _ (funext fun x => ?_)) h2)
    · refine Fintype.prod_equiv κ _ _ fun x => ?_
      simp [m, hs]
    · simp [m]

end Sum

variable {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- **The sum `I_ζ(L)` through the coloured Jones polynomials.**  Let the framed link `L` of the
3-sphere come from the framed link `K` of space.  For `ζ^{1/4} = a` its only sum of level `r ≥ 2` is
the value at `a` of the sum of the coloured Jones polynomials of `K` with the dimensions
`1, …, r - 1` on the components, each with the product of the quantum integers of the dimensions as
coefficient.  The variable `T` of the coloured Jones polynomial is `q^{-1/4}`, and `A = -a` is that
of the Kauffman bracket. -/
theorem isLinkSum_iff_eq_sum {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n}
    (hL : L.toLink.IsotopicB K.toLink.toSphere)
    (hf : ∀ i, (K.component i).IsSelfLinkingNumber (L.framing i)) {r : ℕ} (hr : 2 ≤ r) (a : ℂˣ)
    {s : ℂ} :
    WRT.IsLinkSum r (-a) L s ↔ s = eval₂ (Int.castRingHom ℂ) a⁻¹ (∑ c : Fin n → Fin (r - 1),
      (∏ i, QuantumGroup.qInt ColoredJones.v ((c i + 1 : ℕ) : ℤ)) *
        ColoredJones.linkFunction K fun i => (c i : ℕ) + 1) := by
  have he (p : ℤ[T;T⁻¹]) :
      eval₂ (Int.castRingHom ℂ) a⁻¹ p = Canon.bracketEval a (invert p) := by
    induction p using LaurentPolynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | C_mul_T m b => simp [Canon.bracketEval]
  have hi (i : ℕ) : invert (QuantumGroup.qInt ColoredJones.v ((i + 1 : ℕ) : ℤ)) =
      Canon.bracketQInt ((i : ℤ) + 1) := by
    rw [ColoredJones.invert_qInt, Canon.bracketQInt, QuantumGroup.otherQInt_eq]
    push_cast
    congr 2
    exact Units.ext rfl
  obtain ⟨D, hD⟩ := K.toPeriodOneFramed.exists_representsFramed
  rw [he, map_sum]
  simp only [map_mul, map_prod, hi]
  rw [← kirbyJones_eq_sum_linkFunction K hD]
  exact (WRT.isLinkSum_and_isLinkValue_iff a hr (F := K.toPeriodOneFramed) (e := Equiv.refl _)
    ((Knot.Link.ofPeriodOne_toPeriodOne K.toLink).symm ▸ hL)
    (fun i => (K.component i).isSelfLinkingNumber_iff_framingNumber.1 (hf i)) hD).1 s

/-- **The sum `I_ζ(L) = ev_ζ J_L(Ω_r, …, Ω_r)`** (habiro-unified-wrt p. 37).  Let the framed link
`L` of the 3-sphere come from the framed link `K` of space.  For `ζ^{1/4} = a` its only sum of level
`r ≥ 2` is the value at `a` of the coloured Jones polynomial of `K` with `Ω_r = ∑_{i<r-1} [i+1] V_i`
on every component, `V_i` being the basis of the representation ring. -/
theorem isLinkSum_iff {S : Subring ℤ[T;T⁻¹]} {R : Type*} [Ring R] [Algebra S R] {V : ℕ → R}
    (hV : QuantumSl2.IsRepresentationRing S V) {q : ℕ → S}
    (hq : ∀ i, (q i : ℤ[T;T⁻¹]) = QuantumGroup.qInt ColoredJones.v ((i + 1 : ℕ) : ℤ))
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n} (hL : L.toLink.IsotopicB K.toLink.toSphere)
    (hf : ∀ i, (K.component i).IsSelfLinkingNumber (L.framing i)) {r : ℕ} (hr : 2 ≤ r) (a : ℂˣ)
    {s : ℂ} :
    WRT.IsLinkSum r (-a) L s ↔ s = eval₂ (Int.castRingHom ℂ) a⁻¹
      (ColoredJones.multilinearExtension hV K fun _ => ∑ i ∈ Finset.range (r - 1), q i • V i) := by
  rw [isLinkSum_iff_eq_sum hL hf hr, multilinearExtension_sum]
  simp only [hq, Algebra.algebraMap_self, RingHom.id_apply]

/-- The coloured bracket of the circle with framing `p` is the sum of every unknot with framing
`p`. -/
theorem colouredStabilizer_eq {p : ℤ}
    {U : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hU : U.toLink.IsotopicB (Knot.unlink 1).toSphere) (hp : U.framing 0 = p) {r : ℕ} {A : ℂˣ}
    {u : ℂ} (hu : WRT.IsLinkSum r A U u) :
    WRT.colouredStabilizer A (Finset.range (r - 1)) p = u := by
  refine (WRT.colouredSum_roundCircle A _ LinkPoly.roundCircleOrientation p).symm.trans
    ((WRT.isLinkSum_of_isFramedDiagramOfSphere
      (Diagram.PD.isFramedDiagramOfSphere_unknot p LinkPoly.roundCircleOrientation) hu.two_le).eq
      (hu.of_isotopic hU.symm (funext fun i => ?_)))
  rw [Subsingleton.elim i 0, hp]

/-- **Formula (11.2) of habiro-unified-wrt p. 37.**  On every diagram of a framed link `L` the
invariant `τ_ζ` is the quotient of the sum `I_ζ(L)` by the powers of the sums of the unknots `U` and
`U'` with framing `1` and `-1` whose exponents are the numbers of positive and of negative
eigenvalues of the linking matrix of `L`. -/
theorem diagramInvariant_eq {P : Diagram.PD} {o : P.Orientation} {f : P.Component → ℤ}
    (hP : P.IsFramedDiagramOfSphere o f L)
    {U U' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hU : U.toLink.IsotopicB (Knot.unlink 1).toSphere) (h : U.framing 0 = 1)
    (hU' : U'.toLink.IsotopicB (Knot.unlink 1).toSphere) (h' : U'.framing 0 = -1)
    {r : ℕ} {A : ℂˣ} {s u u' : ℂ} (hs : WRT.IsLinkSum r A L s) (hu : WRT.IsLinkSum r A U u)
    (hu' : WRT.IsLinkSum r A U' u') :
    WRT.diagramInvariant A r P o f =
      s / (u ^ ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia *
        u' ^ ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia) := by
  have hr := hs.two_le
  obtain ⟨hp, hn⟩ := ComplementaryLemmas.FramedDiagramInertia.inertia_framedLinkingMatrix hP
  rw [WRT.diagramInvariant_of_ne_one _ (by omega), hp, hn, colouredStabilizer_eq hU h hu,
    colouredStabilizer_eq hU' h' hu', (WRT.isLinkSum_of_isFramedDiagramOfSphere hP hr).eq hs]

end Checks.SurgeryInvariant
