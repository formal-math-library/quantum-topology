import Canon.AlgebraicGeometry.Curve.Correspondence
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

universe u

open CategoryTheory Order MonoidalCategory MonObj

namespace AlgebraicGeometry

section Correspondence

variable {k : Type u} [Field k] {X X' : Scheme.{u}} [X.Over (Spec (.of k))]
  [X'.Over (Spec (.of k))]

/-- Every point `P` of `X` lies under a point of `Y`: the many-valued map `T` is defined at `P`. -/
theorem Correspondence.exists_α_eq (T : Correspondence k X X') (x : X) : ∃ y, T.α y = x :=
  T.α.surjective x

/-- The fibre `α⁻¹(P)` is finite: `T(P)` is a finite set of points. -/
theorem Correspondence.finite_α_preimage (T : Correspondence k X X') (x : X) :
    (T.α ⁻¹' {x}).Finite :=
  T.α.finite_preimage_singleton x

/-- There is no correspondence out of the empty scheme: `Y` is integral, hence nonempty. -/
theorem Correspondence.isEmpty_of_isEmpty [IsEmpty X] : IsEmpty (Correspondence k X X') :=
  ⟨fun T ↦ isEmptyElim (T.α (Classical.arbitrary T.Y))⟩

/-- The graph of `f` has legs `α = 𝟙` and `β = f`: its first leg followed by `f` is its second. -/
theorem Correspondence.ofHom_α_comp [IsIntegral X] (f : X ⟶ X') [f.IsOver (Spec (.of k))]
    [IsFinite f] [Surjective f] : (ofHom (k := k) f).α ≫ f = (ofHom (k := k) f).β :=
  Category.id_comp f

/-- The identity is unramified: each point has multiplicity one in its own fibre. -/
theorem Scheme.Hom.ramificationIdx_id (X : Scheme.{u}) (x : X) :
    (𝟙 X : X ⟶ X).ramificationIdx x = 1 := by
  have key (R : Type u) [CommRing R] [IsLocalRing R] (I : Ideal R)
      (hI : I = IsLocalRing.maximalIdeal R) : (Module.length R (R ⧸ I)).toNat = 1 := by
    subst hI
    have : IsSimpleModule R (R ⧸ IsLocalRing.maximalIdeal R) :=
      isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp inferInstance)
    rw [Module.length_eq_one_iff.mpr this]
    rfl
  refine key _ _ ?_
  rw [Scheme.Hom.stalkMap_id]
  exact Ideal.map_id _

/-- Pulling a cycle back along the identity returns it. -/
theorem Scheme.Hom.pullbackCycle_id (X : Scheme.{u}) (D : AlgebraicCycle X ℤ) :
    (𝟙 X : X ⟶ X).pullbackCycle D = D := by
  ext x
  change ((𝟙 X : X ⟶ X).ramificationIdx x : ℤ) * D ((𝟙 X : X ⟶ X) x) = D x
  rw [Scheme.Hom.ramificationIdx_id, Nat.cast_one, _root_.one_mul]
  rfl

/-- The graph of `f` acts on cycles as the pushforward `f_*`: `P ↦ f(P)`. -/
theorem Correspondence.ofHom_divisorMap [IsIntegral X] (f : X ⟶ X') [f.IsOver (Spec (.of k))]
    [IsFinite f] [Surjective f] (D : AlgebraicCycle X ℤ) :
    (ofHom (k := k) f).divisorMap D = AlgebraicCycle.map f coheight coheight D := by
  change AlgebraicCycle.map f coheight coheight ((𝟙 X : X ⟶ X).pullbackCycle D) = _
  rw [Scheme.Hom.pullbackCycle_id]

/-- The graph of the identity (the diagonal) acts as the identity on cycles. -/
theorem Correspondence.ofHom_id_divisorMap [IsIntegral X] (D : AlgebraicCycle X ℤ) :
    (ofHom (k := k) (𝟙 X)).divisorMap D = D := by
  rw [ofHom_divisorMap]
  exact AlgebraicCycle.map_id _ _

/-- The transpose of the graph of `f` acts on cycles as the pullback `f^*`. -/
theorem Correspondence.transpose_ofHom_divisorMap [IsIntegral X] (f : X ⟶ X')
    [f.IsOver (Spec (.of k))] [IsFinite f] [Surjective f] (D : AlgebraicCycle X' ℤ) :
    (ofHom (k := k) f).transpose.divisorMap D = f.pullbackCycle D := by
  change AlgebraicCycle.map (𝟙 X) coheight coheight (f.pullbackCycle D) = _
  exact AlgebraicCycle.map_id _ _

/-- Transposing twice gives back the correspondence. -/
theorem Correspondence.transpose_transpose (T : Correspondence k X X') :
    T.transpose.transpose = T :=
  rfl

/-- `T_* D` is supported on the points `β(Q)` with `D(α(Q)) ≠ 0`. -/
theorem Correspondence.exists_of_divisorMap_ne_zero (T : Correspondence k X X')
    (D : AlgebraicCycle X ℤ) (x' : X') (h : T.divisorMap D x' ≠ 0) :
    ∃ y, T.β y = x' ∧ D (T.α y) ≠ 0 := by
  simp only [Correspondence.divisorMap, AlgebraicCycle.map,
    Function.locallyFinsupp.map_apply] at h
  obtain ⟨y, hy, hne⟩ := exists_ne_zero_of_finsum_mem_ne_zero h
  have h2 : (T.α.ramificationIdx y : ℤ) * D (T.α y) ≠ 0 := left_ne_zero_of_mul hne
  exact ⟨y, hy, right_ne_zero_of_mul h2⟩

end Correspondence

section Jacobian

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- Principal divisors are supported in codimension one. -/
theorem Scheme.principalDivisors_le_divisors (X : Scheme.{u}) [IsIntegral X]
    [IsLocallyNoetherian X] : X.principalDivisors ≤ X.divisors := by
  refine (AddSubgroup.closure_le _).mpr ?_
  rintro D ⟨f, -, hf⟩
  show ∀ x, D x ≠ 0 → coheight x = 1
  intro x hx
  by_contra h
  exact hx ((hf x).trans (Scheme.ord_eq_zero_of_coheight_neq_one h f))

/-- The class in `J(X)` of a degree-zero principal divisor is zero. -/
theorem Scheme.PicZero.mk_eq_zero [CompactSpace X] [IsIntegral X] [IsLocallyNoetherian X]
    (D : Scheme.degreeZeroDivisors k X) (hD : (D : AlgebraicCycle X ℤ) ∈ X.principalDivisors) :
    (QuotientAddGroup.mk D : Scheme.PicZero k X) = 0 :=
  (QuotientAddGroup.eq_zero_iff D).mpr (AddSubgroup.mem_addSubgroupOf.mpr hD)

open scoped Classical in
/-- On `Spec k` the cycle `n · [pt]` has degree `n`: the point has residue degree one. -/
theorem Scheme.degree_single_spec (x : Spec (.of k)) (n : ℤ) :
    Scheme.degree k (Spec (.of k)) (Function.locallyFinsuppWithin.single x n) = n := by
  simp only [degree, CategoryTheory.over_def, Hom.residueDegree_id, Nat.cast_one, _root_.mul_one,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk, Function.locallyFinsuppWithin.single_apply]
  rw [finsum_eq_single _ x (fun z hz ↦ by simp only [hz, ↓reduceIte])]
  simp only [↓reduceIte]

/-- In dimension zero `J(Spec k)` is trivial: `Spec k` has no point of codimension one. -/
theorem Scheme.subsingleton_picZero_spec : Subsingleton (Scheme.PicZero k (Spec (.of k))) := by
  have h (D : Scheme.degreeZeroDivisors k (Spec (.of k))) : D = 0 := by
    refine Subtype.ext ?_
    ext x
    by_contra hx
    have := (AddSubgroup.mem_inf.mp D.2).1 x hx
    rw [coheight_eq_zero.mpr fun y _ ↦ (Subsingleton.elim y x).le] at this
    exact zero_ne_one this
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective b
  rw [h a, h b]

variable [CompactSpace X] [IsIntegral X] [IsLocallyNoetherian X]

/-- The diagonal (graph of the identity) defines the identity endomorphism of `J(X)`. -/
theorem Correspondence.isInducedEndo_ofHom_id : (ofHom (k := k) (𝟙 X)).IsInducedEndo 1 := by
  intro D h
  change (QuotientAddGroup.mk D : Scheme.PicZero k X) = QuotientAddGroup.mk ⟨_, h⟩
  congr 1
  exact Subtype.ext (ofHom_id_divisorMap _).symm

/-- The graph of `f : X → X` defines on `J(X)` the map `[D] ↦ [f_* D]`. -/
theorem Correspondence.isInducedEndo_ofHom_iff (f : X ⟶ X) [f.IsOver (Spec (.of k))]
    [IsFinite f] [Surjective f] (φ : AddMonoid.End (Scheme.PicZero k X)) :
    (ofHom (k := k) f).IsInducedEndo φ ↔ ∀ (D : Scheme.degreeZeroDivisors k X)
      (h : AlgebraicCycle.map f coheight coheight (D : AlgebraicCycle X ℤ) ∈
        Scheme.degreeZeroDivisors k X),
      φ (QuotientAddGroup.mk D) = QuotientAddGroup.mk ⟨_, h⟩ := by
  unfold Correspondence.IsInducedEndo
  refine forall_congr' fun D ↦ ?_
  rw [ofHom_divisorMap]

/-- The endomorphism of `J(X)` defined by a correspondence lies in `A(X)`. -/
theorem Correspondence.mem_ringOfCorrespondences (T : Correspondence k X X)
    {φ : AddMonoid.End (Scheme.PicZero k X)} (h : T.IsInducedEndo φ) :
    φ ∈ Scheme.ringOfCorrespondences k X :=
  Subring.subset_closure ⟨T, h⟩

end Jacobian

end AlgebraicGeometry

section SourceRows

open CategoryTheory Order Polynomial

namespace AlgebraicGeometry.CorrespondenceRows

/-- The affine line `𝔸¹_k = Spec k[t]`. -/
noncomputable abbrev affineLine (k : Type u) [Field k] : Scheme.{u} := Spec (.of k[X])

/-- `𝔸¹_k` is a `k`-scheme through `k → k[t]`. -/
noncomputable instance instOverAffineLine (k : Type u) [Field k] :
    (affineLine k).Over (Spec (.of k)) :=
  ⟨Spec.map (CommRingCat.ofHom (algebraMap k k[X]))⟩

/-- The ring map `k[t] → k[t]`, `t ↦ t²`. -/
noncomputable abbrev squareRingHom (k : Type u) [Field k] : k[X] →+* k[X] := (expand k 2).toRingHom

theorem squareRingHom_isIntegral (k : Type u) [Field k] : (squareRingHom k).IsIntegral := by
  have hX : (squareRingHom k).IsIntegralElem X := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C X, monic_X_pow_sub_C _ two_ne_zero, ?_⟩
    simp [squareRingHom, expand_X]
  intro p
  induction p using Polynomial.induction_on with
  | C a =>
    have h : squareRingHom k (C a) = C a := expand_C 2 a
    exact h ▸ RingHom.isIntegralElem_map (squareRingHom k)
  | add p q hp hq => exact RingHom.IsIntegralElem.add _ hp hq
  | monomial n a hp =>
    rw [pow_succ, ← _root_.mul_assoc]
    exact RingHom.IsIntegralElem.mul _ hp hX

theorem squareRingHom_finite (k : Type u) [Field k] : (squareRingHom k).Finite := by
  refine RingHom.finite_iff_isIntegral_and_finiteType.mpr ⟨squareRingHom_isIntegral k, ?_⟩
  refine RingHom.FiniteType.of_comp_finiteType (f := algebraMap k k[X]) ?_
  have h : (squareRingHom k).comp (algebraMap k k[X]) = algebraMap k k[X] :=
    (expand k 2).comp_algebraMap
  rw [h]
  exact RingHom.finiteType_algebraMap.mpr inferInstance

/-- The squaring map `𝔸¹ → 𝔸¹`, `t ↦ t²`, a finite surjective `k`-morphism of degree `2`. -/
noncomputable def square (k : Type u) [Field k] : affineLine k ⟶ affineLine k :=
  Spec.map (CommRingCat.ofHom (squareRingHom k))

instance instIsOverSquare (k : Type u) [Field k] : (square k).IsOver (Spec (.of k)) := by
  constructor
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  congr 1
  ext1
  exact (expand k 2).comp_algebraMap

instance instIsFiniteSquare (k : Type u) [Field k] : IsFinite (square k) :=
  (IsFinite.SpecMap_iff _).mpr (squareRingHom_finite k)

instance instSurjectiveSquare (k : Type u) [Field k] : Surjective (square k) := by
  rw [surjective_iff]
  exact (squareRingHom_isIntegral k).comap_surjective (expand_injective two_pos)

/-- The graph `𝔸¹ ← Γ → 𝔸¹` of the squaring morphism `t ↦ t²` of the affine line over an
algebraically closed field `k`, with `Γ` identified with `𝔸¹` by the first projection (legs `𝟙`,
`square`). It is an instance, on the curve `𝔸¹`, of the correspondence attached to a morphism
in Milne (§10, p. 105); the source's curves are projective, `𝔸¹` is not. -/
noncomputable def graphSquare {k : Type u} [Field k] [IsAlgClosed k] :
    Correspondence k (affineLine k) (affineLine k) :=
  Correspondence.ofHom (square k)

/-- The transpose `𝔸¹ ← 𝔸¹ → 𝔸¹` (legs `square`, `𝟙`) of the graph of the squaring
endomorphism: the many-valued map `P ↦ {Q : Q² = P}`, two values with multiplicity. -/
noncomputable def squareRoots {k : Type u} [Field k] [IsAlgClosed k] :
    Correspondence k (affineLine k) (affineLine k) :=
  (graphSquare (k := k)).transpose

/-- The squaring morphism is not the identity of `𝔸¹`: it sends `t` to `t²`. -/
theorem square_ne_id (k : Type u) [Field k] : square k ≠ 𝟙 (affineLine k) := by
  intro h
  change Spec.map _ = _ at h
  have h2 : CommRingCat.ofHom (squareRingHom k) = 𝟙 (CommRingCat.of k[X]) :=
    Spec.map_injective (h.trans (Spec.map_id _).symm)
  have h3 := congrArg
    (fun φ : CommRingCat.of k[X] ⟶ CommRingCat.of k[X] ↦ (φ.hom Polynomial.X).natDegree) h2
  simp [squareRingHom, expand_X] at h3

/-- `squareRoots` is nondegenerate: its first leg `α = (t ↦ t²)` is not the identity, so it is not
of the form `Correspondence.ofHom g` (whose first leg is `𝟙`). -/
theorem squareRoots_α_ne_id {k : Type u} [Field k] [IsAlgClosed k] :
    (squareRoots (k := k)).α ≠ 𝟙 (affineLine k) :=
  square_ne_id k

/-- The graph of the squaring morphism acts on cycles as the pushforward along it. -/
theorem divisorMap_graphSquare {k : Type u} [Field k] [IsAlgClosed k] :
    ∀ D : AlgebraicCycle (affineLine k) ℤ,
      (graphSquare (k := k)).divisorMap D = AlgebraicCycle.map (square k) coheight coheight D :=
  fun D ↦ Correspondence.ofHom_divisorMap (square k) D

/-- The transpose of the graph of the squaring morphism acts on cycles as the pullback along it. -/
theorem divisorMap_squareRoots {k : Type u} [Field k] [IsAlgClosed k] :
    ∀ D : AlgebraicCycle (affineLine k) ℤ,
      (squareRoots (k := k)).divisorMap D = (square k).pullbackCycle D :=
  fun D ↦ Correspondence.transpose_ofHom_divisorMap (square k) D

/-- `T_*` is additive (Milne §10, p. 105: a map `Div(X) → Div(X')`). -/
theorem divisorMap_add {k : Type u} [Field k] {X X' : Scheme.{u}} [X.Over (Spec (.of k))]
    [X'.Over (Spec (.of k))] (T : Correspondence k X X') (D E : AlgebraicCycle X ℤ) :
    T.divisorMap (D + E) = T.divisorMap D + T.divisorMap E := by
  ext x'
  simp only [Correspondence.divisorMap, AlgebraicCycle.map, Function.locallyFinsupp.map_apply,
    Function.locallyFinsuppWithin.coe_add, Pi.add_apply]
  rw [← finsum_mem_add_distrib (T.β.finite_preimage_singleton x')]
  refine finsum_mem_congr rfl fun y _ ↦ ?_
  rw [← add_mul]
  congr 1
  change (T.α.ramificationIdx y : ℤ) * (D + E) (T.α y) =
    (T.α.ramificationIdx y : ℤ) * D (T.α y) + (T.α.ramificationIdx y : ℤ) * E (T.α y)
  rw [Function.locallyFinsuppWithin.coe_add, Pi.add_apply, _root_.mul_add]

/-- Guard for `Scheme.Hom.ramificationIdx`: where the fibre length is finite, the truncation
`ENat.toNat` is not reached and the index is that length. -/
theorem ramificationIdx_natCast_of_ne_top {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X)
    (h : Module.length (X.presheaf.stalk x) (X.presheaf.stalk x ⧸
      (IsLocalRing.maximalIdeal (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom) ≠ ⊤) :
    (f.ramificationIdx x : ℕ∞) = Module.length (X.presheaf.stalk x) (X.presheaf.stalk x ⧸
      (IsLocalRing.maximalIdeal (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom) :=
  ENat.natCast_toNat h

/-- The fallback of `Scheme.Hom.ramificationIdx`, recorded: an infinite fibre length gives `0`. -/
theorem ramificationIdx_eq_zero_of_length_eq_top {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X)
    (h : Module.length (X.presheaf.stalk x) (X.presheaf.stalk x ⧸
      (IsLocalRing.maximalIdeal (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom) = ⊤) :
    f.ramificationIdx x = 0 := by
  rw [Scheme.Hom.ramificationIdx, h]
  rfl

/-- Guard for `Scheme.Hom.pullbackCycle`: where the fibre length is a finite `n`, the
coefficient of `f^* D` at `x` is `n · D(f x)`. -/
theorem pullbackCycle_apply_of_length_eq {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f]
    (D : AlgebraicCycle Y ℤ) (x : X) (n : ℕ)
    (h : Module.length (X.presheaf.stalk x) (X.presheaf.stalk x ⧸
      (IsLocalRing.maximalIdeal (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom) = n) :
    f.pullbackCycle D x = n * D (f x) := by
  have he : f.ramificationIdx x = n := by
    rw [Scheme.Hom.ramificationIdx, h]
    rfl
  change (f.ramificationIdx x : ℤ) * D (f x) = _
  rw [he]

/-- Guard for `Scheme.degree`: on a quasi-compact scheme the summand of the `finsum` has finite
support, so the `finsum` never takes its fallback value `0`. -/
theorem degree_summand_support_finite (k : Type u) [Field k] (X : Scheme.{u})
    [X.Over (Spec (.of k))] [CompactSpace X] (D : AlgebraicCycle X ℤ) :
    (Function.support fun x ↦ D x * ((X ↘ Spec (.of k)).residueDegree x : ℤ)).Finite :=
  (D.locallyFiniteSupport.finite_inter_support_of_isCompact isCompact_univ).subset
    fun x hx ↦ ⟨Set.mem_univ x, left_ne_zero_of_mul hx⟩

/-- `T_*` is Mathlib's `AlgebraicCycle.map` along `β`, codimension-weighted, after `α^*`. -/
theorem divisorMap_eq_map {k : Type u} [Field k] {X X' : Scheme.{u}} [X.Over (Spec (.of k))]
    [X'.Over (Spec (.of k))] (T : Correspondence k X X') (D : AlgebraicCycle X ℤ) :
    T.divisorMap D = AlgebraicCycle.map T.β coheight coheight (T.α.pullbackCycle D) :=
  rfl

/-- `e_x(f)` is Mathlib's `Module.length` of the fibre ring at `x`, truncated to `ℕ`. -/
theorem ramificationIdx_eq_length_toNat {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) :
    f.ramificationIdx x = (Module.length (X.presheaf.stalk x) (X.presheaf.stalk x ⧸
      (IsLocalRing.maximalIdeal (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom)).toNat :=
  rfl

/-- The diagonal of the affine line `𝔸¹_ℚ` defines the identity of `J(𝔸¹_ℚ)`: `IsInducedEndo`
holds at a closed curve. -/
theorem isInducedEndo_diag_affineLine :
    (Correspondence.ofHom (k := ℚ) (𝟙 (affineLine ℚ))).IsInducedEndo 1 :=
  Correspondence.isInducedEndo_ofHom_id

/-- The identity of `J(𝔸¹_ℚ)` lies in `A(𝔸¹_ℚ)`, through `mem_ringOfCorrespondences` applied at
the diagonal. -/
theorem one_mem_ringOfCorrespondences_affineLine :
    (1 : AddMonoid.End (Scheme.PicZero ℚ (affineLine ℚ))) ∈
      Scheme.ringOfCorrespondences ℚ (affineLine ℚ) :=
  Correspondence.mem_ringOfCorrespondences _ isInducedEndo_diag_affineLine

/-- `PicZero.mk_eq_zero` applied at the closed curve `𝔸¹_ℚ` and the principal divisor `0`. -/
theorem picZero_mk_zero_affineLine :
    (QuotientAddGroup.mk (0 : Scheme.degreeZeroDivisors ℚ (affineLine ℚ)) :
      Scheme.PicZero ℚ (affineLine ℚ)) = 0 :=
  Scheme.PicZero.mk_eq_zero 0 (zero_mem _)

/-- Uniqueness of the endomorphism of `J(X)` defined by a correspondence `T : X ← Y → X`: where
`T_*` maps `Div⁰(X)` into itself, two endomorphisms that `T` induces agree, since the classes
`[D]`, `D ∈ Div⁰(X)`, exhaust `J(X)`. This is only the uniqueness half of Milne's statement
that a correspondence induces an endomorphism of the Jacobian (§10, p. 105); the existence half
(`T_*` preserves `Div⁰` and principal divisors) is not proved here. -/
theorem isInducedEndo_unique {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [CompactSpace X] [IsIntegral X] [IsLocallyNoetherian X] (T : Correspondence k X X)
    (hT : ∀ D : Scheme.degreeZeroDivisors k X,
      T.divisorMap D ∈ Scheme.degreeZeroDivisors k X)
    {φ ψ : AddMonoid.End (Scheme.PicZero k X)} (hφ : T.IsInducedEndo φ)
    (hψ : T.IsInducedEndo ψ) : φ = ψ := by
  refine DFunLike.ext φ ψ fun x ↦ ?_
  obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact (hφ D (hT D)).trans (hψ D (hT D)).symm

/-- The graph `𝔸¹ ← Γ → 𝔸¹` of the squaring morphism `t ↦ t²` over the algebraic closure of `ℚ`,
with every parameter concrete. This is an example of a correspondence following Milne (§10,
p. 105), here on the affine curve `𝔸¹` (the source's curves are projective). -/
noncomputable def graphSquareAlgClosureRat :
    Correspondence (AlgebraicClosure ℚ) (affineLine (AlgebraicClosure ℚ))
      (affineLine (AlgebraicClosure ℚ)) :=
  graphSquare

/-- The graph of `t ↦ t²` over `ℚ̄` is not the diagonal: its second leg is not the identity. -/
theorem graphSquareAlgClosureRat_β_ne_id :
    graphSquareAlgClosureRat.β ≠ 𝟙 (affineLine (AlgebraicClosure ℚ)) :=
  square_ne_id (AlgebraicClosure ℚ)

/-- Milne's multiplicity is the usual ramification index: if `t` generates the maximal ideal of
`O_{Y,f(x)}` (a uniformiser `t_P` at `P = f(x)`, which exists at every point of a nonsingular
curve), then `e_x(f)` is the order of vanishing `ord_x(f^* t) = length O_{X,x}/(f^* t)` of the
pulled-back uniformiser in `O_{X,x}` (Mathlib's `Ring.ord`), read in `ℕ` (on nonsingular curves
with `f` finite surjective that order is finite, so the truncation `ENat.toNat` loses nothing). -/
theorem ramificationIdx_eq_ord_toNat {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X)
    (t : Y.presheaf.stalk (f x))
    (ht : IsLocalRing.maximalIdeal (Y.presheaf.stalk (f x)) = Ideal.span {t}) :
    f.ramificationIdx x = (Ring.ord (X.presheaf.stalk x) ((f.stalkMap x).hom t)).toNat := by
  unfold Scheme.Hom.ramificationIdx Ring.ord
  rw [ht, Ideal.map_span, Set.image_singleton]

/-- Milne's graph of a morphism with its projections (§10, p. 105), every parameter concrete:
over `ℚ̄` the graph of `t ↦ t²` on `𝔸¹` acts on cycles as the pushforward along `t ↦ t²` (the
first leg is `𝟙`, so each point has exactly one preimage). -/
theorem divisorMap_graphSquareAlgClosureRat :
    ∀ D : AlgebraicCycle (affineLine (AlgebraicClosure ℚ)) ℤ,
      graphSquareAlgClosureRat.divisorMap D =
        AlgebraicCycle.map (square (AlgebraicClosure ℚ)) coheight coheight D :=
  fun D ↦ divisorMap_graphSquare D

/-- The graph of the identity of `Spec k` (the diagonal), with its defining equation. -/
noncomputable def graphDiagSpec (k : Type u) [Field k] :
    {T : Correspondence k (Spec (.of k)) (Spec (.of k)) //
      T = Correspondence.ofHom (k := k) (𝟙 (Spec (.of k)))} :=
  ⟨_, rfl⟩

/-- The scheme `Y = X = Spec k` of `graphDiagSpec k` has no point of codimension one: it is not a
curve. -/
theorem graphDiagSpec_not_curve (k : Type u) [Field k] :
    ¬ ∃ y : (graphDiagSpec k).1.Y, coheight y = 1 := by
  show ¬ ∃ y : Spec (.of k), coheight y = 1
  rintro ⟨y, hy⟩
  rw [coheight_eq_zero.mpr fun z _ ↦ (Subsingleton.elim z y).le] at hy
  exact zero_ne_one hy

/-- The transpose of the diagonal of `Spec k`, with its defining equation. -/
noncomputable def transposeDiagSpec (k : Type u) [Field k] :
    {T : Correspondence k (Spec (.of k)) (Spec (.of k)) //
      T = (Correspondence.ofHom (k := k) (𝟙 (Spec (.of k)))).transpose} :=
  ⟨_, rfl⟩

/-- The scheme `Y = X' = Spec k` of `transposeDiagSpec k` has no point of codimension one: it is
not a curve. -/
theorem transposeDiagSpec_not_curve (k : Type u) [Field k] :
    ¬ ∃ y : (transposeDiagSpec k).1.Y, coheight y = 1 := by
  show ¬ ∃ y : Spec (.of k), coheight y = 1
  rintro ⟨y, hy⟩
  rw [coheight_eq_zero.mpr fun z _ ↦ (Subsingleton.elim z y).le] at hy
  exact zero_ne_one hy

/-- The diagonal of `Spec k` with its divisor map: it acts as the identity on cycles. -/
noncomputable def diagSpecDivisorMap (k : Type u) [Field k] :
    {T : Correspondence k (Spec (.of k)) (Spec (.of k)) // ∀ D, T.divisorMap D = D} :=
  ⟨Correspondence.ofHom (k := k) (𝟙 (Spec (.of k))),
    fun D ↦ Correspondence.ofHom_id_divisorMap D⟩

/-- The scheme `Y = X = Spec k` of `diagSpecDivisorMap k` has no point of codimension one: it is
not a curve. -/
theorem diagSpecDivisorMap_not_curve (k : Type u) [Field k] :
    ¬ ∃ y : (diagSpecDivisorMap k).1.Y, coheight y = 1 := by
  show ¬ ∃ y : Spec (.of k), coheight y = 1
  rintro ⟨y, hy⟩
  rw [coheight_eq_zero.mpr fun z _ ↦ (Subsingleton.elim z y).le] at hy
  exact zero_ne_one hy

end AlgebraicGeometry.CorrespondenceRows

end SourceRows
