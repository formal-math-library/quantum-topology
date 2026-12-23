import Canon.AlgebraicGeometry.Perverse.SingularSupport.Analytic
import Canon.Lemmas.ComplementaryLemmas.CotangentVector.Fiber
import Canon.Lemmas.ComplementaryLemmas.CotangentVector.Irreducible
import Canon.Lemmas.ComplementaryLemmas.SingularSupport.SupportStalk

/-!
# The singular support of a sheaf on the complex points of a scheme

The singular support of a complex of sheaves on the complex points of a scheme is invariant under
isomorphisms and shifts, and behaves as expected in triangles. It contains the zero covectors at all
points at which the complex has cohomology; in particular it is empty only for the zero complex.

## Main results

* `ComplementaryLemmas.AllSheaves.singSupp_eq_of_iso`, `ComplementaryLemmas.AllSheaves.singSupp_shift`,
  `ComplementaryLemmas.AllSheaves.singSupp_subset_union`.
* `ComplementaryLemmas.AllSheaves.zero_mem_singSupp`: zero covectors in the singular support.
* `ComplementaryLemmas.AllSheaves.singSupp_eq_empty_iff`: complexes with empty singular support.
* `ComplementaryLemmas.AllSheaves.singSupp_skyscraper`: the singular support of a skyscraper sheaf.
-/

universe w

open AlgebraicGeometry CategoryTheory Limits MicrolocalSheaf Pretriangulated TopologicalSpace
open scoped Topology

noncomputable section

namespace ComplementaryLemmas

variable {X : Over (Spec (.of ℂ))}

/-- An open condition on the values of functions defines an open set of complex points. -/
theorem isOpen_evalTuple_mem {U : X.left.Opens} {n : ℕ} (a : Fin n → Γ(X.left, U))
    {O : Set (Fin n → ℂ)} (hO : IsOpen O) :
    IsOpen {x : Scheme.ComplexPoints (R := ℂ) X.left X.hom |
      ∃ hx : ⊤ ≤ x.1 ⁻¹ᵁ U, evalTuple a x hx ∈ O} := by
  classical
  let D : Set (Scheme.ComplexPoints (R := ℂ) X.left X.hom) := {x | ⊤ ≤ x.1 ⁻¹ᵁ U}
  let g (x : Scheme.ComplexPoints (R := ℂ) X.left X.hom) : Fin n → ℂ :=
    if hx : ⊤ ≤ x.1 ⁻¹ᵁ U then evalTuple a x hx else 0
  have hgx (x : Scheme.ComplexPoints (R := ℂ) X.left X.hom) (hx : ⊤ ≤ x.1 ⁻¹ᵁ U) :
      g x = evalTuple a x hx := dif_pos hx
  have hS (S : Set (Fin n → ℂ)) : {x : Scheme.ComplexPoints (R := ℂ) X.left X.hom |
      ∃ hx : ⊤ ≤ x.1 ⁻¹ᵁ U, evalTuple a x hx ∈ S} = D ∩ g ⁻¹' S :=
    Set.ext fun x => ⟨fun ⟨h, h'⟩ => ⟨h, by rwa [Set.mem_preimage, hgx x h]⟩,
      fun ⟨h, h'⟩ => ⟨h, by rwa [Set.mem_preimage, hgx x h] at h'⟩⟩
  have hD : IsOpen D := by
    refine isOpen_generateFrom_of_mem ⟨U, 0, Set.univ, isOpen_univ, ?_⟩
    simp [D]
  have hg : ContinuousOn g D := by
    refine continuousOn_pi.2 fun i => (continuousOn_open_iff hD).2 fun V hV => ?_
    refine isOpen_generateFrom_of_mem ⟨U, a i, V, hV, ?_⟩
    exact (hS {z | z i ∈ V}).symm
  rw [hS O]
  exact hg.isOpen_inter_preimage hD hO

/-- The complex points of a scheme are closed. -/
theorem RationalPoint.isClosed_toComplexPoint (y : RationalPoint X) :
    IsClosed {y.toComplexPoint} := by
  let U : X.left.Opens := ⟨{y.image}ᶜ, y.isClosed_singleton_image.isOpen_compl⟩
  refine ⟨isOpen_generateFrom_of_mem ⟨U, 0, Set.univ, isOpen_univ, Set.ext fun p => ?_⟩⟩
  let x : RationalPoint X := Over.homMk p.1 (p.2.trans (Spec.map_id _))
  have hp : p = y.toComplexPoint ↔ x.image = y.image :=
    ⟨fun h => congrArg (fun q : Scheme.ComplexPoints (R := ℂ) X.left X.hom =>
      q.1 (IsLocalRing.closedPoint ℂ)) h,
      fun h => Subtype.ext (congrArg (·.left) (RationalPoint.image_injective h))⟩
  refine hp.not.trans ⟨fun h => ⟨fun t _ => ?_, trivial⟩, fun ⟨h, _⟩ => h trivial⟩
  rw [Subsingleton.elim t (IsLocalRing.closedPoint ℂ)]
  exact h

namespace AllSheaves

variable {e : Type} [Field e] [HasDerivedCategory.{w}
  (TopCat.Sheaf (ModuleCat.{0} e) (TopCat.of (Scheme.ComplexPoints (R := ℂ) X.left X.hom)))]

/-- The singular support is monotone in the set of failing test data. -/
theorem singSupp_subset_of_imp {F G : Scheme.AllSheaves.{w} e X.left X.hom}
    (h : ∀ Ω x, SupportStalkVanishes Ω x G → SupportStalkVanishes Ω x F) :
    singSupp F ⊆ singSupp G := by
  rintro v ⟨U, hv, n, a, c, hc, H⟩
  refine ⟨U, hv, n, a, c, hc, fun W hW ε hε => ?_⟩
  obtain ⟨x, hxW, hx, φ, Ω, h1, h2, h3, h4, h5⟩ := H W hW ε hε
  exact ⟨x, hxW, hx, φ, Ω, h1, h2, h3, h4, fun h6 => h5 (h _ _ h6)⟩

/-- Isomorphic complexes of sheaves have the same singular support. -/
theorem singSupp_eq_of_iso {F G : Scheme.AllSheaves.{w} e X.left X.hom} (i : F ≅ G) :
    singSupp F = singSupp G :=
  (singSupp_subset_of_imp fun _ _ => .of_iso i.symm).antisymm
    (singSupp_subset_of_imp fun _ _ => .of_iso i)

/-- The singular support is invariant under shifts. -/
theorem singSupp_shift (F : Scheme.AllSheaves.{w} e X.left X.hom) (n : ℤ) :
    singSupp (F⟦n⟧) = singSupp F :=
  (singSupp_subset_of_imp fun _ _ => (supportStalkVanishes_shift_iff F n).2).antisymm
    (singSupp_subset_of_imp fun _ _ => (supportStalkVanishes_shift_iff F n).1)

/-- Outside the singular support, test data near a cotangent vector detect nothing. -/
theorem exists_supportStalkVanishes {F : Scheme.AllSheaves.{w} e X.left X.hom}
    {v : CotangentVector X} (h : v ∉ singSupp F) {U : X.left.Opens} (hv : v.point.image ∈ U) {n : ℕ}
    (a : Fin n → Γ(X.left, U)) (c : Fin n → ℂ)
    (hc : v.covector = ∑ i, c i • differentialAt (a i) v.point hv) :
    ∃ W ∈ 𝓝 v.point.toComplexPoint, ∃ ε > 0, ∀ x ∈ W, ∀ (hx : ⊤ ≤ x.1 ⁻¹ᵁ U)
      (φ : (Fin n → ℂ) → ℝ)
      (Ω : Opens (TopCat.of (Scheme.ComplexPoints (R := ℂ) X.left X.hom))),
      ContDiffAt ℝ 1 φ (evalTuple a x hx) → φ (evalTuple a x hx) = 0 →
      (∀ z, |fderiv ℝ φ (evalTuple a x hx) z - (∑ i, c i * z i).re| ≤ ε * ‖z‖) →
      (Ω : Set (Scheme.ComplexPoints (R := ℂ) X.left X.hom)) =ᶠ[𝓝 x]
        {x' | ∃ hx' : ⊤ ≤ x'.1 ⁻¹ᵁ U, φ (evalTuple a x' hx') < 0} →
      SupportStalkVanishes Ω x F := by
  by_contra hcon
  push Not at hcon
  exact h ⟨U, hv, n, a, c, hc, hcon⟩

/-- The singular support of the middle term of a triangle is contained in the union of the
others. -/
theorem singSupp_subset_union (T : Triangle (Scheme.AllSheaves.{w} e X.left X.hom))
    (hT : T ∈ distTriang _) : singSupp T.obj₂ ⊆ singSupp T.obj₁ ∪ singSupp T.obj₃ := by
  rintro v ⟨U, hv, n, a, c, hc, H⟩
  by_contra hn
  rw [Set.mem_union, not_or] at hn
  obtain ⟨W₁, hW₁, ε₁, hε₁, h₁⟩ := exists_supportStalkVanishes hn.1 hv a c hc
  obtain ⟨W₃, hW₃, ε₃, hε₃, h₃⟩ := exists_supportStalkVanishes hn.2 hv a c hc
  obtain ⟨x, hxW, hx, φ, Ω, hφ, hφ0, hd, hΩ, h⟩ :=
    H _ (Filter.inter_mem hW₁ hW₃) (min ε₁ ε₃) (lt_min hε₁ hε₃)
  exact h (SupportStalkVanishes.obj₂ hT
    (h₁ x hxW.1 hx φ Ω hφ hφ0 (fun z => (hd z).trans (by gcongr; exact min_le_left _ _)) hΩ)
    (h₃ x hxW.2 hx φ Ω hφ hφ0 (fun z => (hd z).trans (by gcongr; exact min_le_right _ _)) hΩ))

/-- The zero complex has empty singular support. -/
theorem singSupp_eq_empty_of_isZero {F : Scheme.AllSheaves.{w} e X.left X.hom} (hF : IsZero F) :
    singSupp F = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro v ⟨_, _, _, _, _, _, H⟩
  obtain ⟨x, -, -, -, Ω, -, -, -, -, h⟩ := H _ Filter.univ_mem 1 one_pos
  exact h (supportStalkVanishes_of_isZero hF)

/-- The zero covector at a point at which a complex has a nonzero stalk of cohomology belongs to the
singular support. -/
theorem zero_mem_singSupp {F : Scheme.AllSheaves.{w} e X.left X.hom} {y : RationalPoint X} {n : ℤ}
    (h : ¬ IsZero (((DerivedCategory.homologyFunctor _ n).obj F).presheaf.stalk y.toComplexPoint)) :
    (⟨y, 0⟩ : CotangentVector X) ∈ singSupp F :=
  ⟨⊤, trivial, 0, Fin.elim0, 0, by simp, fun W hW ε hε => ⟨y.toComplexPoint, mem_of_mem_nhds hW,
    fun _ _ => trivial, 0, ⊥, contDiffAt_const, rfl, fun z => by simp; positivity,
    .of_eq (Set.ext fun _ => ⟨False.elim, fun ⟨_, h0⟩ => lt_irrefl _ h0⟩),
    fun hF => h ((supportStalkVanishes_bot_iff F _).1 hF n)⟩⟩

/-- A complex is zero exactly if its singular support is empty. -/
theorem singSupp_eq_empty_iff {F : Scheme.AllSheaves.{w} e X.left X.hom} :
    singSupp F = ∅ ↔ IsZero F := by
  refine ⟨fun h => (isZero_iff_stalk F).2 fun x n => by_contra fun hx => ?_,
    singSupp_eq_empty_of_isZero⟩
  let y : RationalPoint X := Over.homMk x.1 (x.2.trans (Spec.map_id _))
  exact (h.subset (zero_mem_singSupp (y := y) (n := n) hx)).elim

/-- Where the cohomology of a complex of sheaves vanishes, its singular support is empty. -/
theorem notMem_singSupp_of_isZero_stalk {F : Scheme.AllSheaves.{w} e X.left X.hom}
    {U : Opens (TopCat.of (Scheme.ComplexPoints (R := ℂ) X.left X.hom))}
    (h : ∀ x ∈ U, ∀ n, IsZero (((DerivedCategory.homologyFunctor _ n).obj F).presheaf.stalk x))
    {v : CotangentVector X} (hv : v.point.toComplexPoint ∈ U) : v ∉ singSupp F := by
  rintro ⟨_, _, _, _, _, _, H⟩
  obtain ⟨x, hx, _, _, Ω, _, _, _, _, h'⟩ := H U (U.2.mem_nhds hv) 1 one_pos
  exact h' (supportStalkVanishes_of_isZero_stalk h hx Ω)

attribute [local instance] sectionAlgebra in
open scoped Classical in
/-- The singular support of a skyscraper sheaf consists of all cotangent vectors at its point. -/
theorem singSupp_skyscraper [LocallyOfFiniteType X.hom] (y : RationalPoint X) {M : ModuleCat.{0} e}
    (hM : ¬ IsZero M) : singSupp ((DerivedCategory.singleFunctor _ 0).obj
      (skyscraperSheaf y.toComplexPoint M) : Scheme.AllSheaves.{w} e X.left X.hom) =
        {v | v.point = y} := by
  refine Set.Subset.antisymm (fun v hv => by_contra fun hy => ?_) ?_
  · refine notMem_singSupp_of_isZero_stalk (U := ⟨_, y.isClosed_toComplexPoint.isOpen_compl⟩)
      (fun x hx n => isZero_stalk_skyscraper (fun h => hx ?_) M n) ?_ hv
    · exact h.mem_closed y.isClosed_toComplexPoint rfl
    · exact fun h => hy (Over.OverMorphism.ext (congrArg Subtype.val h))
  · rintro ⟨y, ξ⟩ rfl
    obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset (x := y.image) (U := ⊤) trivial
    obtain ⟨n, a, ha⟩ := CotangentVector.exists_generators hU
    obtain ⟨c, hc⟩ := CotangentVector.exists_eq_sum_differentialAt_of_isAffineOpen hU
      (CotangentVector.span_D_eq_top ha) y hyU ξ
    refine ⟨U, hyU, n, a, c, hc, fun W hW ε hε => ?_⟩
    have hy : ⊤ ≤ y.toComplexPoint.1 ⁻¹ᵁ U := fun t _ => by
      rwa [Subsingleton.elim t (IsLocalRing.closedPoint ℂ)]
    let L : (Fin n → ℂ) →L[ℝ] ℝ := Complex.reCLM.comp
      ((∑ i, c i • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) i).restrictScalars ℝ)
    have hL (z : Fin n → ℂ) : L z = (∑ i, c i * z i).re := by simp [L]
    let w := evalTuple a y.toComplexPoint hy
    have hφ : HasFDerivAt (fun z => L (z - w)) L w :=
      L.hasFDerivAt.comp w ((hasFDerivAt_id w).sub_const w)
    refine ⟨y.toComplexPoint, mem_of_mem_nhds hW, hy, fun z => L (z - w),
      ⟨_, isOpen_evalTuple_mem a (O := {z | L (z - w) < 0})
        (isOpen_lt (L.continuous.comp (continuous_id.sub continuous_const)) continuous_const)⟩,
      (L.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt, by simp [w], fun z => ?_, .rfl,
      not_supportStalkVanishes_skyscraper hM fun ⟨_, h⟩ => by simp [w] at h⟩
    rw [hφ.fderiv, hL, sub_self, abs_zero]
    positivity

end AllSheaves

end ComplementaryLemmas
