import Canon.AlgebraicGeometry.Perverse.SingularSupport.Betti
import Canon.AlgebraicGeometry.Stack.Artin.Sanity
import Canon.Lemmas.ComplementaryLemmas.CotangentVector.Conormal
import Canon.Lemmas.ComplementaryLemmas.CotangentVector.Immersion
import Canon.Lemmas.ComplementaryLemmas.CotangentVector.Irreducible
import Canon.Lemmas.ComplementaryLemmas.CotangentVector.Unramified
import Canon.Lemmas.ComplementaryLemmas.CotangentVector.ZeroSection
import Canon.Lemmas.ComplementaryLemmas.DiagramSheaf.Constant
import Canon.Lemmas.ComplementaryLemmas.DiagramSheaf.Derived
import Canon.Lemmas.ComplementaryLemmas.PairGroupoid
import Canon.Lemmas.ComplementaryLemmas.SingularSupport.AllSheaves
import Canon.Lemmas.ComplementaryLemmas.SingularSupport.ConstantSheaf

universe w v u

open CategoryTheory Limits ZeroObject AlgebraicGeometry

noncomputable section

namespace SingularSupportBettiSanity

universe w'

open ComplementaryLemmas Opposite MicrolocalSheafTheory

section Cotangent

open MonoidalCategory

variable {k : Type u} [Field k] {X Z : Over (Spec (.of k))}

/-- `∅ ⊆ T*X` is conical Lagrangian (the empty union of conormals).
Catalogue: rt-def-conical-lagrangian-subset-cotangent-space-algebraic-stack. -/
theorem isConicalLagrangian_empty : IsConicalLagrangian (∅ : Set (CotangentVector X)) :=
  ⟨fun _ h => h.elim, PEmpty, fun j => j.elim, fun j => j.elim, locallyFinite_of_finite _,
    fun j => j.elim, by simp⟩

/-- `∅ ⊆ T*[U/R]` is a conical Lagrangian of every algebraic stack: it is Lagrangian on the atlas
and descends. Catalogue: rt-def-conical-lagrangian-subset-cotangent-space-algebraic-stack. -/
theorem isConicalLagrangianStack_empty (𝒳 : ArtinStack (Spec (.of k))) :
    IsConicalLagrangianStack 𝒳 ∅ :=
  ⟨isConicalLagrangian_empty, by simp [codiffImage]⟩

/-- The differential of a function on `X` that vanishes on `Z` is conormal to `Z`.
Catalogue: rt-def-conical-lagrangian-subset-cotangent-space-algebraic-stack. -/
theorem differential_mem_conormal (i : Z ⟶ X) (g : Γ(X.left, ⊤)) (hg : i.left.appTop g = 0)
    (z : RationalPoint Z) : CotangentVector.differential g (z ≫ i) ∈ conormal i := by
  refine ⟨⟨z, differentialAt g (z ≫ i) trivial⟩,
    (codifferential_differentialAt i g z trivial).trans ?_, rfl⟩
  change differentialAt (U := ⊤) (i.left.appTop g) z trivial = 0
  rw [hg]
  exact differentialAt_zero (U := ⊤) z trivial

/-- The conormal of `Z` lies over `Z`.
Catalogue: rt-def-conical-lagrangian-subset-cotangent-space-algebraic-stack. -/
theorem image_mem_range_of_mem_conormal {i : Z ⟶ X} {v : CotangentVector X}
    (hv : v ∈ conormal i) : v.point.image ∈ Set.range i.left := by
  obtain ⟨w, -, rfl⟩ := hv
  exact ⟨w.point.image, rfl⟩

/-- On a quasi-compact scheme, in particular on one of finite type, a conical Lagrangian subset is a
finite union of closures of conormals.
Catalogue: rt-def-betti-sheaves-singular-support-shv-b. -/
theorem isConicalLagrangian_iff_of_compactSpace [CompactSpace X.left]
    {Λ : Set (CotangentVector X)} : IsConicalLagrangian Λ ↔
      IsConical Λ ∧ ∃ (n : ℕ) (Z : Fin n → Over (Spec (.of k))) (i : ∀ j, Z j ⟶ X),
        (∀ j, IsImmersion (i j).left ∧ Smooth (Z j).hom) ∧ Λ = ⋃ j, closure (conormal (i j)) := by
  constructor
  · rintro ⟨hc, ι, Z, i, hf, hi, rfl⟩
    have : Finite {j | (Set.range (i j).left).Nonempty} := hf.finite_nonempty_of_compact
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin {j | (Set.range (i j).left).Nonempty}
    refine ⟨hc, n, fun j => Z (e.symm j), fun j => i (e.symm j), fun j => hi _,
      subset_antisymm (fun v hv => ?_) (Set.iUnion_subset fun j =>
        Set.subset_iUnion (fun j => closure (conormal (i j))) (e.symm j).1)⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hv
    obtain ⟨w, hw⟩ := closure_nonempty_iff.1 ⟨v, hj⟩
    have hne : (Set.range (i j).left).Nonempty := ⟨_, image_mem_range_of_mem_conormal hw⟩
    refine Set.mem_iUnion.2 ⟨e ⟨j, hne⟩, ?_⟩
    change v ∈ closure (conormal (i (e.symm (e ⟨j, hne⟩)).1))
    rwa [e.symm_apply_apply]
  · rintro ⟨hc, n, Z, i, hi, rfl⟩
    exact ⟨hc, ULift (Fin n), fun j => Z j.down, fun j => i j.down, locallyFinite_of_finite _,
      fun j => hi _, (Equiv.ulift.surjective.iUnion_comp fun j => closure (conormal (i j))).symm⟩

/-- The conormal of `X` in itself is the zero section.
Catalogue: rt-def-conical-lagrangian-subset-cotangent-space-algebraic-stack. -/
theorem conormal_id : conormal (𝟙 X) = CotangentVector.zeroSection X := by
  have : IsOpenImmersion (𝟙 X : X ⟶ X).left := inferInstanceAs (IsOpenImmersion (𝟙 X.left))
  refine subset_antisymm ?_ fun v hv => ?_
  · rintro _ ⟨w, hw, rfl⟩
    exact (injective_iff_map_eq_zero _).1 (codifferential_bijective (𝟙 X) w.point).1 _ hw
  · obtain ⟨y, ξ⟩ := v
    obtain rfl : ξ = 0 := hv
    exact ⟨⟨y, 0⟩, map_zero (codifferential (𝟙 X) y),
      congrArg (fun y => (⟨y, 0⟩ : CotangentVector X)) (Category.comp_id y)⟩

/-- The zero section of a smooth scheme is conical Lagrangian.
Catalogue: rt-def-betti-sheaves-singular-support-shv-b. -/
theorem isConicalLagrangian_zeroSection [Smooth X.hom] :
    IsConicalLagrangian (CotangentVector.zeroSection X) :=
  ⟨fun v (hv : v.covector = 0) c _ => show c • v.covector = 0 by rw [hv, smul_zero], PUnit,
    fun _ => X, fun _ => 𝟙 X, locallyFinite_of_finite _,
    fun _ => ⟨inferInstanceAs (IsImmersion (𝟙 X.left)), inferInstance⟩, by
      rw [Set.iUnion_const, conormal_id, CotangentVector.isClosed_zeroSection.closure_eq]⟩

/-- The conormal of a rational point consists of all cotangent vectors at it.
Catalogue: rt-def-conical-lagrangian-subset-cotangent-space-algebraic-stack. -/
theorem conormal_rationalPoint (x : RationalPoint X) :
    conormal x = {v : CotangentVector X | v.point = x} :=
  CotangentVector.conormal_rationalPoint x

/-- The cotangent vectors at the rational points of a locally finite family form a conical
Lagrangian subset. The family may be infinite, for example one point on each of infinitely many
components.
Catalogue: rt-def-conical-lagrangian-subset-cotangent-space-algebraic-stack. -/
theorem isConicalLagrangian_iUnion_fiber {α : Type u} (x : α → RationalPoint X)
    (hx : LocallyFinite fun a => Set.range (x a).left) :
    IsConicalLagrangian {v : CotangentVector X | ∃ a, v.point = x a} := by
  refine ⟨fun v hv c _ => hv, α, fun _ => 𝟙_ _, x, hx, fun a => ⟨(x a).isImmersion, ?_⟩, ?_⟩
  · exact inferInstanceAs (Smooth (𝟙 (Spec (.of k))))
  · simp_rw [conormal_rationalPoint, (CotangentVector.isClosed_fiber _).closure_eq]
    ext v
    simp

/-- The cotangent vectors at a rational point form a conical Lagrangian subset.
Catalogue: rt-def-betti-sheaves-singular-support-shv-b. -/
theorem isConicalLagrangian_fiber (x : RationalPoint X) :
    IsConicalLagrangian {v : CotangentVector X | v.point = x} := by
  simpa using isConicalLagrangian_iUnion_fiber (fun _ : PUnit => x) (locallyFinite_of_finite _)

/-- A single nonzero cotangent vector is not conical, so it is not conical Lagrangian.
Catalogue: rt-def-betti-sheaves-singular-support-shv-b. -/
theorem not_isConicalLagrangian_singleton {v : CotangentVector X} (hv : v.covector ≠ 0) {c : k}
    (hc : c ≠ 0) (hc' : c ≠ 1) : ¬ IsConicalLagrangian {v} := fun h => by
  have e : (⟨v.point, c • v.covector⟩ : CotangentVector X) = v := h.1 v rfl c hc
  have e' : c • v.covector = v.covector := eq_of_heq (CotangentVector.mk.inj e).2
  exact hv ((smul_eq_zero.1 ((sub_smul c 1 _).trans (by rw [e', one_smul, sub_self]))).resolve_left
    (sub_ne_zero.2 hc'))

/-- A conical Lagrangian subset of the cotangent bundle of an integral smooth scheme is contained in
the zero section over a nonempty open subset.
Catalogue: rt-def-betti-sheaves-singular-support-shv-b. -/
theorem exists_open_of_isConicalLagrangian [IsIntegral X.left] [Smooth X.hom]
    {Λ : Set (CotangentVector X)} (hΛ : IsConicalLagrangian Λ) :
    ∃ U : X.left.Opens, (U : Set X.left).Nonempty ∧
      ∀ v ∈ Λ, v.point.image ∈ U → v.covector = 0 := by
  obtain ⟨-, ι, Z, i, hf, hi, rfl⟩ := hΛ
  have (j : ι) := (hi j).1
  choose U hU h using fun j => CotangentVector.exists_open_closure_conormal (i j)
  obtain ⟨W, hW, hfin⟩ := hf (genericPoint X.left)
  obtain ⟨V, hVW, hV, hgV⟩ := mem_nhds_iff.1 hW
  refine ⟨⟨V ∩ ⋂ j ∈ {j | (Set.range (i j).left ∩ W).Nonempty}, U j,
      hV.inter (hfin.isOpen_biInter fun j _ => (U j).2)⟩, ⟨genericPoint X.left, hgV,
    Set.mem_iInter₂.2 fun j _ => ((genericPoint_spec X.left).mem_open_set_iff (U j).2).2 ?_⟩,
    fun v hv hvU => ?_⟩
  · simpa using hU j
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hv
    let := RationalPoint.zariskiTopology X
    obtain ⟨w, hwV, hw⟩ := mem_closure_iff.1 hj {w | w.point.image ∈ V}
      (hV.preimage (continuous_induced_dom.comp CotangentVector.continuous_point)) hvU.1
    exact h j v hj (Set.mem_iInter₂.1 hvU.2 j
      ⟨_, image_mem_range_of_mem_conormal hw, hVW hwV⟩)

attribute [local instance] sectionAlgebra in
/-- The cotangent bundle of the affine line over an infinite field is not Lagrangian in itself.
Catalogue: rt-def-betti-sheaves-singular-support-shv-b. -/
theorem not_isConicalLagrangian_univ [Infinite k] :
    ¬ IsConicalLagrangian (Set.univ : Set (CotangentVector (Over.mk (Spec.map
      (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 1) k))))))) := by
  intro h
  set Y := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 1) k))))
  have : IsAffine Y.left := inferInstanceAs (IsAffine (Spec (.of (MvPolynomial (Fin 1) k))))
  have : IsIntegral Y.left := inferInstanceAs (IsIntegral (Spec (.of (MvPolynomial (Fin 1) k))))
  have : Algebra.Smooth k (MvPolynomial (Fin 1) k) := ⟨inferInstance, inferInstance⟩
  have : Smooth Y.hom := (HasRingHomProperty.Spec_iff (P := @Smooth)).2
    (RingHom.smooth_algebraMap.2 this)
  let e : MvPolynomial (Fin 1) k ≃ₐ[k] Γ(Y.left, ⊤) := CotangentVector.AffineSpace.sectionsEquiv _
  obtain ⟨U, hU, h⟩ := exists_open_of_isConicalLagrangian h
  obtain ⟨_, hyU, y, rfl⟩ := (CotangentVector.AffineSpace.denseRange_image e).inter_open_nonempty
    U U.2 hU
  refine one_ne_zero (α := k) (congrFun (CotangentVector.AffineSpace.eq_zero_of_sum_eq_zero e y
    (c := fun _ => 1) ?_) 0)
  exact h ⟨y, _⟩ trivial hyU

/-- For a scheme regarded as a stack (the trivial groupoid `X ⇉ X`), conical Lagrangians of the
stack are the conical Lagrangians of `T*X`.
Catalogue: rt-def-conical-lagrangian-subset-cotangent-space-algebraic-stack. -/
theorem isConicalLagrangianStack_ofScheme_iff (N : Set (CotangentVector X)) :
    IsConicalLagrangianStack (ArtinSanity.ofScheme X.hom) N ↔ IsConicalLagrangian N :=
  ⟨And.left, fun h => ⟨h, rfl⟩⟩

/-- Let `U` be smooth and unramified over `k`, for example two points. A subset of `T*U = U` that
descends to the stack `[U/(U × U)]`, a point, contains with one rational point all of them.
Catalogue: rt-def-conical-lagrangian-subset-cotangent-space-algebraic-stack. -/
theorem mem_of_isConicalLagrangianStack_cech [Smooth X.hom] [FormallyUnramified X.hom]
    {N : Set (CotangentVector X)} (hN : IsConicalLagrangianStack (pairGroupoid X.hom) N)
    {a b : RationalPoint X} (ha : ⟨a, 0⟩ ∈ N) : ⟨b, 0⟩ ∈ N := by
  let 𝒳 := pairGroupoid X.hom
  let r : RationalPoint (ArtinStack.arrows 𝒳) := Over.homMk
    (pullback.lift b.left a.left ((Over.w b).trans (Over.w a).symm))
    ((pullback.lift_snd_assoc _ _ _ _).trans (Over.w a))
  have hr : (r ≫ ArtinStack.source 𝒳 : RationalPoint X) = a :=
    Over.OverMorphism.ext (pullback.lift_snd _ _ _)
  have hr' : (r ≫ ArtinStack.target 𝒳 : RationalPoint X) = b :=
    Over.OverMorphism.ext (pullback.lift_fst _ _ _)
  have h : (⟨r, 0⟩ : CotangentVector (ArtinStack.arrows 𝒳)) ∈
      codiffImage (ArtinStack.source 𝒳) N :=
    ⟨⟨r, 0⟩, by
      change (⟨(r ≫ ArtinStack.source 𝒳 : RationalPoint X), 0⟩ : CotangentVector X) ∈ N
      rwa [hr], CotangentVector.ext rfl (heq_of_eq (map_zero _))⟩
  obtain ⟨⟨r', ξ⟩, hw, e⟩ := hN.2 ▸ h
  obtain rfl : r' = r := congrArg CotangentVector.point e
  have := CotangentSpace.instSubsingleton (Y := X) (r ≫ ArtinStack.target 𝒳)
  obtain rfl : ξ = 0 := this.elim ξ 0
  have hw' : (⟨(r ≫ ArtinStack.target 𝒳 : RationalPoint X), 0⟩ : CotangentVector X) ∈ N := hw
  rwa [hr'] at hw'

end Cotangent

section SingularSupport

variable {e : Type} [Field e] {X : Over (Spec (.of ℂ))}
  [HasDerivedCategory.{w}
    (TopCat.Sheaf (ModuleCat.{0} e) (TopCat.of (Scheme.ComplexPoints (R := ℂ) X.left X.hom)))]

variable (Λ : {Λ : Set (CotangentVector X) // IsConicalLagrangian Λ})
  {F : Scheme.AllSheaves.{w} e X.left X.hom}

/-- `SHV^B_Λ(X)` is closed under shifts. Catalogue: rt-def-betti-sheaves-singular-support-shv-b. -/
theorem withSingSupp_shift (hF : BettiSheafTheory.withSingSupp e Λ F) (n : ℤ) :
    BettiSheafTheory.withSingSupp e Λ (F⟦n⟧) :=
  (AllSheaves.singSupp_shift F n).le.trans hF

/-- `SHV^B_Λ(X)` is closed under extensions: in a distinguished triangle `A → B → C → A[1]` with
`A`, `C` in it, so is `B` (with shifts: a triangulated subcategory).
Catalogue: rt-def-betti-sheaves-singular-support-shv-b. -/
theorem withSingSupp_of_distinguished
    (T : Pretriangulated.Triangle (Scheme.AllSheaves.{w} e X.left X.hom))
    (hT : T ∈ Pretriangulated.distinguishedTriangles)
    (h₁ : BettiSheafTheory.withSingSupp e Λ T.obj₁)
    (h₃ : BettiSheafTheory.withSingSupp e Λ T.obj₃) :
    BettiSheafTheory.withSingSupp e Λ T.obj₂ :=
  (AllSheaves.singSupp_subset_union T hT).trans (Set.union_subset h₁ h₃)

/-- `SHV^B_Λ(X)` contains the zero objects.
Catalogue: rt-def-betti-sheaves-singular-support-shv-b. -/
theorem withSingSupp_of_isZero (hF : IsZero F) : BettiSheafTheory.withSingSupp e Λ F :=
  (AllSheaves.singSupp_eq_empty_of_isZero hF).subset.trans (Set.empty_subset _)

/-- `SHV^B_∅(X)` is exactly the zero objects.
Catalogue: rt-def-betti-sheaves-singular-support-shv-b. -/
theorem withSingSupp_empty_iff :
    BettiSheafTheory.withSingSupp e ⟨∅, isConicalLagrangian_empty⟩ F ↔ IsZero F :=
  Set.subset_empty_iff.trans AllSheaves.singSupp_eq_empty_iff

open scoped Classical in
/-- The skyscraper sheaf at `y` belongs to `SHV^B_Λ(X)` exactly if `Λ` contains all cotangent
vectors at `y`.
Catalogue: rt-def-betti-sheaves-singular-support-shv-b. -/
theorem withSingSupp_skyscraper_iff [LocallyOfFiniteType X.hom] (y : RationalPoint X)
    {M : ModuleCat.{0} e} (hM : ¬ IsZero M) : BettiSheafTheory.withSingSupp e Λ
      ((DerivedCategory.singleFunctor _ 0).obj (skyscraperSheaf y.toComplexPoint M) :
        Scheme.AllSheaves.{w} e X.left X.hom) ↔ ∀ v : CotangentVector X, v.point = y → v ∈ Λ.1 := by
  rw [BettiSheafTheory.withSingSupp, AllSheaves.singSupp_skyscraper y hM]
  exact Iff.rfl

open scoped Classical in
/-- For the fibre `Λ` of the cotangent bundle over `x`, the category `SHV^B_Λ(X)` contains the
skyscraper sheaf at `x` and not those at other points.
Catalogue: rt-def-betti-sheaves-singular-support-shv-b. -/
theorem withSingSupp_fiber_skyscraper_iff [LocallyOfFiniteType X.hom] (x y : RationalPoint X)
    {M : ModuleCat.{0} e} (hM : ¬ IsZero M) :
    BettiSheafTheory.withSingSupp e ⟨_, isConicalLagrangian_fiber x⟩
      ((DerivedCategory.singleFunctor _ 0).obj (skyscraperSheaf y.toComplexPoint M) :
        Scheme.AllSheaves.{w} e X.left X.hom) ↔ y = x :=
  (withSingSupp_skyscraper_iff _ y hM).trans
    ⟨fun h => h ⟨y, 0⟩ rfl, fun h _ hv => hv.trans h⟩

attribute [local instance] sectionAlgebra in
open AffineScheme MicrolocalSheaf in
open scoped Manifold in
/-- Embed an affine scheme `X` in `ℂⁿ` by generators `aᵢ` of its functions. Then `SHV^B_Λ(X)`
consists of the sheaves whose direct image in `ℂⁿ` has its micro-support over `Λ`: where the real
part of `∑ cᵢ dzᵢ` at `a(y)` belongs to the micro-support, `∑ cᵢ daᵢ(y)` belongs to `Λ`.
Catalogue: rt-def-betti-sheaves-singular-support-shv-b. -/
theorem withSingSupp_iff_microSupport [IsAffine X.left] {n : ℕ} {a : Fin n → Γ(X.left, ⊤)}
    (ha : Algebra.adjoin ℂ (Set.range a) = ⊤)
    [HasDerivedCategory.{w'} (TopCat.Sheaf (ModuleCat.{0} e) (TopCat.of (Fin n → ℂ)))] :
    BettiSheafTheory.withSingSupp e Λ F ↔ ∀ (y : RationalPoint X) (c : Fin n → ℂ),
      (⟨globalTuple a y.toComplexPoint, realCovector c⟩ :
        Manifold.CotangentBundle 𝓘(ℝ, Fin n → ℂ) (Fin n → ℂ)) ∈ microSupport 𝓘(ℝ, Fin n → ℂ)
          ((derivedClosedPushforward e (i := affineMap a)
            (isClosedEmbedding_affineMap ha)).obj F) →
      ⟨y, ∑ i, c i • differentialAt (a i) y trivial⟩ ∈ Λ.1 := by
  refine ⟨fun h y c hc => h ((AllSheaves.mem_singSupp_iff_mem_microSupport ha).2 hc), ?_⟩
  rintro h ⟨y, ξ⟩ hv
  obtain ⟨c, rfl⟩ := CotangentVector.exists_eq_sum_differentialAt
    (CotangentVector.span_D_eq_top ha) y ξ
  exact h y c ((AllSheaves.mem_singSupp_iff_mem_microSupport ha).1 hv)

end SingularSupport

/-- Affine space `𝔸ⁿ` over `ℂ`. -/
abbrev affineSpace (n : ℕ) : Over (Spec (.of ℂ)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin n) ℂ))))

/-- A constant sheaf on `𝔸ⁿ`, not zero, belongs to `SHV^B_Λ(𝔸ⁿ)` exactly if `Λ` contains the zero
section. Catalogue: rt-def-betti-sheaves-singular-support-shv-b. -/
theorem withSingSupp_constantSheaf_iff {e : Type} [Field e]
    [∀ X : TopCat.{0}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{0} e) X)] {n : ℕ}
    (Λ : {Λ : Set (CotangentVector (affineSpace n)) // IsConicalLagrangian Λ})
    (M : ModuleCat.{0} e) [Nontrivial M] : BettiSheafTheory.withSingSupp e Λ
      ((DerivedCategory.singleFunctor _ 0).obj ((constantSheaf _ (ModuleCat.{0} e)).obj M) :
        Scheme.AllSheaves.{w} e (affineSpace n).left (affineSpace n).hom) ↔
      CotangentVector.zeroSection (affineSpace n) ⊆ Λ.1 := by
  have : IsAffine (affineSpace n).left :=
    inferInstanceAs (IsAffine (Spec (.of (MvPolynomial (Fin n) ℂ))))
  rw [BettiSheafTheory.withSingSupp, AllSheaves.singSupp_constantSheaf
    (CotangentVector.AffineSpace.sectionsEquiv (MvPolynomial (Fin n) ℂ))]

section Stack

open BettiSheafTheory TopCat.Sheaf.Microlocal

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

variable {e : Type} [Field e] {𝒳 : ArtinStack (Spec (.of ℂ))}
  [HasDerivedCategory.{w} (DiagramSheaf (ComplexStackPoint.nerveSpace 𝒳) e)]
  [HasDerivedCategory.{w'} (TopCat.Sheaf (ModuleCat.{0} e)
    (TopCat.of (Scheme.ComplexPoints (R := ℂ) (ArtinStack.atlas 𝒳).left (ArtinStack.atlas 𝒳).hom)))]

/-- The stalks of the cohomology sheaves of the pullback to the atlas. -/
theorem isZero_stalk_toAtlas_iff (F : StackSheaves.{w} e 𝒳) (n : ℤ)
    (x : TopCat.of (Scheme.ComplexPoints (R := ℂ) (ArtinStack.atlas 𝒳).left
      (ArtinStack.atlas 𝒳).hom)) :
    IsZero ((moduleStalk e x).obj ((DerivedCategory.homologyFunctor _ n).obj
      (StackSheaves.toAtlas.{w, w'}.obj F))) ↔
    IsZero ((moduleStalk e (ComplexStackPoint.atlasToNerve 𝒳 x)).obj
      ((DiagramSheaf.restrict _ e (op (.mk 0))).obj
        ((DerivedCategory.homologyFunctor _ n).obj F.obj))) :=
  (DiagramSheaf.derivedStalkIso (ComplexStackPoint.atlasToNerve 𝒳) F.obj n x).isZero_iff

/-- The pullback of sheaves to the atlas of a stack detects zero objects.
Catalogue: rt-def-betti-sheaves-prescribed-singular-support-algebraic-stack. -/
theorem isZero_of_isZero_toAtlas {F : StackSheaves.{w} e 𝒳}
    (hF : IsZero (StackSheaves.toAtlas.{w, w'}.obj F)) : IsZero F := by
  refine IsZero.of_full_of_faithful_of_isZero (ObjectProperty.ι _) F ?_
  refine LanglandsSatake.isZero_of_isZero_homology fun n => (F.property n).isZero_of_vertices ?_
  intro x
  have hx : ComplexStackPoint.atlasToNerve 𝒳 (x.obj 0).point = x := ComposableArrows.ext₀ rfl
  rw [← hx]
  exact (isZero_stalk_toAtlas_iff F n _).1
    ((moduleStalk e _).map_isZero ((DerivedCategory.homologyFunctor _ n).map_isZero hF))

/-- Gluing: the cohomology sheaves of an object of `Shv^all([U/R])` have isomorphic stalks at the
source and at the target of an arrow `r ∈ R(ℂ)`.
Catalogue: rt-def-betti-sheaves-prescribed-singular-support-algebraic-stack. -/
theorem isZero_stalk_source_iff (F : StackSheaves.{w} e 𝒳) (n : ℤ)
    (r : Scheme.ComplexPoints (R := ℂ) 𝒳.arr (𝒳.src ≫ 𝒳.toBase)) :
    IsZero ((moduleStalk e (Scheme.complexPointsMap 𝒳.src rfl r)).obj
      ((DerivedCategory.homologyFunctor _ n).obj (StackSheaves.toAtlas.{w, w'}.obj F))) ↔
    IsZero ((moduleStalk e (Scheme.complexPointsMap 𝒳.tgt 𝒳.src_toBase.symm r)).obj
      ((DerivedCategory.homologyFunctor _ n).obj (StackSheaves.toAtlas.{w, w'}.obj F))) := by
  let f : (⟨Scheme.complexPointsMap 𝒳.src rfl r⟩ : ComplexStackPoint 𝒳) ⟶
    ⟨Scheme.complexPointsMap 𝒳.tgt 𝒳.src_toBase.symm r⟩ := ⟨r, rfl, rfl⟩
  let s : (ComplexStackPoint.nerveSpace 𝒳).obj (op (.mk 1)) := ComposableArrows.mk₁ f
  have h (i : Fin 2) := ((F.property n).stalkIso (SimplexCategory.const (.mk 0) (.mk 1) i).op s)
  have h₀ : (ComplexStackPoint.nerveSpace 𝒳).map (SimplexCategory.const (.mk 0) (.mk 1) 0).op s =
      ComplexStackPoint.atlasToNerve 𝒳 (Scheme.complexPointsMap 𝒳.src rfl r) :=
    ComposableArrows.ext₀ rfl
  have h₁ : (ComplexStackPoint.nerveSpace 𝒳).map (SimplexCategory.const (.mk 0) (.mk 1) 1).op s =
      ComplexStackPoint.atlasToNerve 𝒳 (Scheme.complexPointsMap 𝒳.tgt 𝒳.src_toBase.symm r) :=
    ComposableArrows.ext₀ rfl
  rw [isZero_stalk_toAtlas_iff, isZero_stalk_toAtlas_iff, ← h₀, ← h₁]
  exact ((h 0).trans (h 1).symm).isZero_iff

/-- A sheaf on the atlas whose stalk is zero at the target but not at the source of an arrow does
not come from the stack.
Catalogue: rt-def-betti-sheaves-prescribed-singular-support-algebraic-stack. -/
theorem isEmpty_toAtlas_iso_single (F : StackSheaves.{w} e 𝒳)
    (r : Scheme.ComplexPoints (R := ℂ) 𝒳.arr (𝒳.src ≫ 𝒳.toBase))
    (G : TopCat.Sheaf (ModuleCat.{0} e) (TopCat.of (Scheme.ComplexPoints (R := ℂ)
      (ArtinStack.atlas 𝒳).left (ArtinStack.atlas 𝒳).hom)))
    (h : ¬ IsZero ((moduleStalk e (Scheme.complexPointsMap 𝒳.src rfl r)).obj G))
    (h' : IsZero ((moduleStalk e (Scheme.complexPointsMap 𝒳.tgt 𝒳.src_toBase.symm r)).obj G)) :
    IsEmpty (StackSheaves.toAtlas.{w, w'}.obj F ≅ (DerivedCategory.singleFunctor _ 0).obj G) := by
  refine ⟨fun φ => h ?_⟩
  have i := (DerivedCategory.homologyFunctor _ 0).mapIso φ ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app G
  exact ((moduleStalk e _).mapIso i).isZero_iff.1 ((isZero_stalk_source_iff F 0 r).2
    (((moduleStalk e _).mapIso i).isZero_iff.2 h'))

/-- `Shv^all_N(Y)` contains the zero objects.
Catalogue: rt-def-betti-sheaves-prescribed-singular-support-algebraic-stack. -/
theorem stack_withSingSupp_of_isZero (N : {N : Set (CotangentVector (ArtinStack.atlas 𝒳)) //
    IsConicalLagrangianStack 𝒳 N}) {F : StackSheaves.{w} e 𝒳} (hF : IsZero F) :
    StackSheaves.withSingSupp.{w, w'} N F :=
  (AllSheaves.singSupp_eq_empty_of_isZero (DiagramSheaf.isZero_inverseImage
    (ComplexStackPoint.atlasToNerve 𝒳) ((ObjectProperty.ι _).map_isZero hF))).subset.trans
      (Set.empty_subset _)

/-- `Shv^all_∅(Y)` is exactly the zero objects.
Catalogue: rt-def-betti-sheaves-prescribed-singular-support-algebraic-stack. -/
theorem stack_withSingSupp_empty_iff (F : StackSheaves.{w} e 𝒳) :
    StackSheaves.withSingSupp.{w, w'} ⟨∅, isConicalLagrangianStack_empty 𝒳⟩ F ↔ IsZero F :=
  ⟨fun hF => isZero_of_isZero_toAtlas
    (AllSheaves.singSupp_eq_empty_iff.1 (Set.subset_empty_iff.1 hF)),
    stack_withSingSupp_of_isZero _⟩

omit [HasDerivedCategory.{w'} (TopCat.Sheaf (ModuleCat.{0} e)
  (TopCat.of (Scheme.ComplexPoints (R := ℂ) (ArtinStack.atlas 𝒳).left (ArtinStack.atlas 𝒳).hom)))]

variable (e 𝒳) in
/-- The constant sheaf on an algebraic stack.
Catalogue: rt-def-betti-sheaves-prescribed-singular-support-algebraic-stack. -/
def constantSheaf : StackSheaves.{w} e 𝒳 where
  obj := (DerivedCategory.singleFunctor _ 0).obj
    (DiagramSheaf.constant (ComplexStackPoint.nerveSpace 𝒳) (ModuleCat.of e e))
  property n := by
    by_cases hn : n = 0
    · subst hn
      exact (DiagramSheaf.isCartesian_constant _ _).of_iso
        ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app _).symm
    · refine DiagramSheaf.isCartesian_of_isZero ?_
      rcases lt_or_gt_of_ne hn with h | h
      · exact DerivedCategory.isZero_of_isGE _ 0 n h
      · exact DerivedCategory.isZero_of_isLE _ 0 n h

/-- The constant sheaf on an algebraic stack is not zero if the stack has a complex point.
Catalogue: rt-def-betti-sheaves-prescribed-singular-support-algebraic-stack. -/
theorem not_isZero_constantSheaf (x : ComplexStackPoint 𝒳) : ¬ IsZero (constantSheaf.{w} e 𝒳) := by
  intro h
  have h₁ := ((DerivedCategory.homologyFunctor _ 0).map_isZero
    ((ObjectProperty.ι _).map_isZero h)).of_iso
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app _).symm
  let y : (ComplexStackPoint.nerveSpace 𝒳).obj (op (.mk 0)) := ComposableArrows.mk₀ x
  have h₂ := (moduleStalk e y).map_isZero ((DiagramSheaf.restrict _ e _).map_isZero h₁)
  have := DiagramSheaf.isIso_toStalkConstant (ComplexStackPoint.nerveSpace 𝒳) (ModuleCat.of e e) y
  have h₃ : IsZero (ModuleCat.of e e) := h₂.of_iso (@asIso _ _ _ _ _ this)
  exact one_ne_zero (α := e) ((ModuleCat.subsingleton_of_isZero h₃).elim _ _)

end Stack

end SingularSupportBettiSanity
