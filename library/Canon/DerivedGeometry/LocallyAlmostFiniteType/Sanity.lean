import Canon.DerivedGeometry.LocallyAlmostFiniteType
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.DiscreteGroups
import Canon.Lemmas.DerivedGeometry.Laft.DeRham
import Canon.Lemmas.DerivedGeometry.Laft.FibreProduct
import Canon.Lemmas.DerivedGeometry.Laft.FunctorDeRham
import Canon.Lemmas.DerivedGeometry.Laft.GermPrestack
import Canon.Lemmas.DerivedGeometry.Laft.OrdinaryColimits
import Canon.Lemmas.DerivedGeometry.Laft.RationalExamples
import Canon.Lemmas.DerivedGeometry.Laft.UniquePoints
import Canon.Lemmas.DerivedGeometry.ReducedPoints.DiscreteColimit
import Canon.Lemmas.FurtherNotions.AffineLine.SpecLaft
import Canon.Lemmas.FurtherNotions.DerivedAlgebras.EtaleSpec

/-!
# Checks of truncated algebras, Postnikov towers and laft prestacks

Discrete algebras are truncated in every degree.  The square-zero algebras of cocycles have one
class in each degree up to their bound, so they separate the degrees of truncation and form a
Postnikov tower under the algebra without bound; constant, collapsed and shifted diagrams under
the same algebra are no Postnikov towers.

The prestack with all algebras is laft.  For a ring `R` the prestack of algebras whose components
receive `R` is convergent; for `R = ℚ` over `ℤ` it does not preserve filtered colimits, so it is
not laft.  The prestack of germs of homotopy preserves them and is not convergent, so it is not
laft either.

An affine prestack `Spec A` preserves filtered colimits of `0`-truncated algebras exactly when
`π₀ A` is of finite presentation.  So `Spec ℚ` is not laft over `ℤ`.  The affine line `Spec k[x]` is
laft over every ring `k`, spectra of étale algebras are laft over any `ℚ`-algebra, and so is the
de Rham prestack of `Spec A` when `π₀ A` is of finite presentation.  The prestack `A ↦ F(π₀ A)` of a
functor `F` is laft exactly when `F` preserves filtered colimits, for instance when `F` consists of
the points of a scheme locally of finite presentation.  Fibre products keep both conditions.
-/

namespace DerivedGeometry.LocallyAlmostFiniteTypeSanity

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
  animatedAlgebras CocycleAlgebra

noncomputable section

variable {k : Type u} [CommRing k]

/-! ### Truncated algebras -/

/-- An `n`-truncated algebra is `m`-truncated for every larger `m`. -/
theorem isTruncated_mono {n m : ℕ} (h : n ≤ m) {A : (animatedAlgebras k) _⦋0⦌}
    (hA : IsTruncated n A) : IsTruncated m A := fun i hi => hA i (lt_of_le_of_lt h hi)

/-- Discrete algebras are truncated in every degree. -/
theorem isTruncated_discrete (n : ℕ) (B : CommAlgCat.{u} k) :
    IsTruncated n ((ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ B :
      (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌)) := fun m hm => by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := m) (by omega)
  exact DiscreteValues.subsingleton_homotopyGroup l
    (m := op ⦋0⦌) (ComposableArrows.mk₀ B) (0 : Fin 1)

/-- The `0`-truncated algebras are those with homotopy discrete values. -/
theorem isTruncated_zero_iff_values (A : (animatedAlgebras k) _⦋0⦌) :
    IsTruncated 0 A ↔ (animatedAlgebras.ι k).app _ A ∈ discreteVertices k :=
  ReducedPoints.isTruncated_iff_mem_discreteVertices A

/-- The cocycle algebra with bound `b`, as an animated algebra. -/
abbrev cocycleVertex (b : ℕ∞) : (animatedAlgebras F₂) _⦋0⦌ :=
  simplicialSimplex (m := op ⦋0⦌) (ComposableArrows.mk₀ (algebra b))

/-- The cocycle algebra with bound `b` is `n`-truncated exactly when `b ≤ n`. -/
theorem isTruncated_cocycleVertex_iff (b : ℕ∞) (n : ℕ) :
    IsTruncated n (cocycleVertex b) ↔ b ≤ n := by
  refine ⟨fun h => ?_, fun h m hm => subsingleton_homotopyGroup (b := b) _ _ rfl
    (lt_of_le_of_lt h (Nat.cast_lt.2 hm))⟩
  by_contra hb
  exact not_subsingleton_homotopyGroup (b := b) _ _ rfl (Nat.succ_pos n)
    (Order.add_one_le_of_lt (lt_of_not_ge hb)) (h (n + 1) n.lt_succ_self)

/-- The cocycle algebra with bound one is `1`-truncated. -/
theorem isTruncated_one_cocycleVertex : IsTruncated 1 (cocycleVertex 1) :=
  (isTruncated_cocycleVertex_iff 1 1).2 le_rfl

/-- The cocycle algebra with bound one is not `0`-truncated. -/
theorem not_isTruncated_zero_cocycleVertex : ¬IsTruncated 0 (cocycleVertex 1) := fun h =>
  one_ne_zero (le_antisymm ((isTruncated_cocycleVertex_iff 1 0).1 h) zero_le_one)

/-- The cocycle algebra without bound is truncated in no degree. -/
theorem not_isTruncated_total (n : ℕ) : ¬IsTruncated n (cocycleVertex ⊤) := fun h =>
  absurd ((isTruncated_cocycleVertex_iff ⊤ n).1 h) (by simp)

/-! ### Postnikov towers -/

/-- The cocycle algebras form a Postnikov tower. -/
theorem isPostnikovTower_tower : IsPostnikovTower CocycleAlgebra.tower := fun n =>
  ⟨fun _ hi => subsingleton_towerOf_target Nat.mono_cast n (Nat.cast_lt.2 hi),
    fun _ hi => bijective_towerOf_edge Nat.mono_cast n (Nat.cast_le.2 hi)⟩

/-- The maps of the constant diagram are bijective in all degrees. -/
theorem bijective_constantTower (n i : ℕ) : Function.Bijective (homotopyGroupMap i
    ((towerOf (f := fun _ => ⊤) monotone_const).app _ (towerEdge n))
      (Fin.zero_le (1 : Fin 2))) :=
  bijective_towerOf_edge monotone_const n le_top

/-- The identity of the algebra without bound is no truncation. -/
theorem not_isTruncationEdge_constant (n : ℕ) :
    ¬IsTruncationEdge n ((towerOf (f := fun _ => ⊤) monotone_const).app _ (towerEdge n)) :=
  fun h => not_subsingleton_towerOf_target monotone_const n (Nat.succ_pos n) le_top
    (h.1 (n + 1) n.lt_succ_self)

/-- A constant diagram at an algebra that is not truncated is no Postnikov tower. -/
theorem not_isPostnikovTower_constant :
    ¬IsPostnikovTower (towerOf (f := fun _ => ⊤) monotone_const) := fun h =>
  not_isTruncationEdge_constant 0 (h 0)

/-- The projection to the bound `0` is not the `1`-truncation, though it is the `0`-truncation. -/
theorem not_isPostnikovTower_collapsed :
    ¬IsPostnikovTower (towerOf (f := fun _ => 0) monotone_const) := fun h =>
  not_bijective_towerOf_edge (f := fun _ => 0) monotone_const 1 le_rfl (by simp)
    ((h 1).2 1 le_rfl)

/-- The bounds `0, 0, 1, 2, …` grow. -/
theorem monotone_shifted : Monotone fun n : ℕ => ((n - 1 : ℕ) : ℕ∞) := fun _ _ h =>
  Nat.cast_le.2 (by omega)

/-- The tower shifted by one degree is no Postnikov tower. -/
theorem not_isPostnikovTower_shifted : ¬IsPostnikovTower (towerOf monotone_shifted) := fun h =>
  not_bijective_towerOf_edge monotone_shifted 1 le_rfl (by simp) ((h 1).2 1 le_rfl)

/-! ### Prestacks under a ring -/

/-- The prestack of algebras whose components receive a ring is convergent. -/
theorem underPrestack_isConvergent (R : CommAlgCat.{u} k) :
    Prestack.IsConvergent (underPrestack R) := fun T hT => by
  refine (underPrestack.isEquivalence_overSHomPrecomp_iff R _).2 fun h v => ?_
  obtain ⟨⟨c⟩, rfl⟩ : ∃ c : AsSmall.{u + 1} (WithInitial ℕᵒᵖ), v = ComposableArrows.mk₀ c :=
    ⟨_, ComposableArrows.ext₀ rfl⟩
  have stage : ∀ m : ℕᵒᵖ, T.app (op ⦋0⦌) (ComposableArrows.mk₀ (AsSmall.up.obj (WithInitial.of m)) :
      towerShape.{u} _⦋0⦌) ∈ underVertices R := fun m => by
    refine Eq.subst (motive := fun A => A ∈ underVertices R) ?_
      (h (ComposableArrows.mk₀ (AsSmall.up.obj m)))
    exact congrArg (T.app _) (ComposableArrows.ext₀ rfl)
  cases c with
  | of m => exact stage m
  | star =>
    obtain ⟨f⟩ : (animatedAlgebras k).δ 0 (T.app _ (towerEdge 0)) ∈ underVertices R := by
      refine Eq.subst (motive := fun A => A ∈ underVertices R) ?_ (stage (op 0))
      refine Eq.trans ?_ (SSet.δ_naturality_apply T 0 (towerEdge 0))
      exact congrArg (T.app _) (ComposableArrows.ext₀ rfl)
    obtain ⟨g⟩ := nonempty_hom_of_bijective _ ((hT 0).2 0 le_rfl)
    refine Eq.subst (motive := fun A => A ∈ underVertices R) ?_
      (⟨f ≫ g⟩ : (animatedAlgebras k).δ 1 (T.app _ (towerEdge 0)) ∈ underVertices R)
    refine (SSet.δ_naturality_apply T 1 (towerEdge 0)).symm.trans ?_
    exact congrArg (T.app _) (ComposableArrows.ext₀ rfl)

/-- A reduced algebra whose subalgebras of finite type do not receive it gives a prestack that
does not preserve filtered colimits. -/
theorem underPrestack_not_preserves (A : CommAlgCat.{u} k) [IsReduced A]
    (hA : ∀ S : ReducedPoints.FGSubalgebra A, IsEmpty (A ⟶ (ReducedPoints.diagram A).obj S)) :
    ¬Prestack.PreservesFilteredColimitsOfTruncated 0 (underPrestack A) := fun hY => by
  obtain ⟨h, x, hh, he⟩ := ReducedPoints.exists_isColimitCocone_truncated A
  have hw := hY (ReducedPoints.FGSubalgebra A) h x hh
  let H := h ≫ (truncated (k := k) 0).ι
  have heq : ∀ w, H.app (op ⦋0⦌) w =
      (ReducedPoints.subMap A ▷ Δ[1] ≫ ReducedPoints.indexCocone A).app (op ⦋0⦌) w := fun w =>
    congrArg (fun φ : (nerve (ReducedPoints.SubIndex A) : SSet.{u + 1}) ⊗ Δ[1] ⟶
      animatedAlgebras k => φ.app (op ⦋0⦌) w) he
  have hend : ∀ v, H.app (op ⦋0⦌) ((SSet.ι₁ : nerve (ReducedPoints.SubIndex A) ⟶ _).app _ v) =
      ReducedPoints.discreteAlgebra A := fun v => by
    have e := congrArg (fun φ => φ.app (op ⦋0⦌) v) (SSet.ι₁_comp_assoc
      (ReducedPoints.subMap A) (ReducedPoints.indexCocone A))
    rw [ReducedPoints.ι₁_indexCocone] at e
    refine (heq _).trans (e.trans ?_)
    exact SSet.const_app_vertex (ReducedPoints.discreteAlgebra A)
      ((ReducedPoints.subMap A).app (op ⦋0⦌) v)
  have hstart : ∀ v, H.app (op ⦋0⦌) ((SSet.ι₀ : nerve (ReducedPoints.SubIndex A) ⟶ _).app _ v) =
      ReducedPoints.discreteAlgebra
        ((ReducedPoints.diagram A).obj (AsSmall.down.obj (nerveEquiv v))) := fun v => by
    have e := congrArg (fun φ => φ.app (op ⦋0⦌) v) (SSet.ι₀_comp_assoc
      (ReducedPoints.subMap A) (ReducedPoints.indexCocone A))
    rw [ReducedPoints.indexCocone, InfinityCat.ι₀_nerveCocone_assoc] at e
    refine (heq _).trans (e.trans ?_)
    exact congrArg ((ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  have : IsEmpty ((fibreProduct (underPrestack A).proj (ι₀ ≫ H) : SSet.{u + 1}) _⦋0⦌) := by
    refine ⟨fun p => ?_⟩
    obtain ⟨⟨⟨y, hy⟩, v⟩, hp⟩ := p
    have hm := (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 hy
    rw [show y = _ from hp.trans (hstart v)] at hm
    obtain ⟨f⟩ := (discrete_mem_underVertices_iff _ _).1 hm
    exact (hA _).false f
  let v : (nerve (ReducedPoints.SubIndex A) : SSet.{u + 1}) _⦋0⦌ :=
    nerveEquiv.symm (AsSmall.up.obj ⟨⊥, Subalgebra.fg_bot⟩)
  refine SSet.not_isWeakEquivalence_of_isEmpty (Prestack.pointsAtStart (underPrestack A) H)
    ⟨(⟨ReducedPoints.discreteAlgebra A, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2
      ((discrete_mem_underVertices_iff A A).2 ⟨𝟙 _⟩)⟩, (SSet.ι₁ : _ ⟶ _).app _ v),
      (hend v).symm⟩ hw

/-- Over `ℤ` the prestack under `ℚ` does not preserve filtered colimits. -/
theorem underPrestack_rationals_not_preserves :
    ¬Prestack.PreservesFilteredColimitsOfTruncated 0
      (underPrestack RationalExamples.rationals) :=
  have : IsReduced RationalExamples.rationals := inferInstanceAs (IsReduced ℚ)
  underPrestack_not_preserves _ fun S => RationalExamples.isEmpty_hom_of_fg S.1 S.2

/-- Over `ℤ` the prestack under `ℚ` is convergent and not laft. -/
theorem underPrestack_rationals_not_laft :
    ¬Prestack.IsLocallyAlmostOfFiniteType (underPrestack RationalExamples.rationals) := fun h =>
  underPrestack_rationals_not_preserves (h.2 0)

/-- Every algebra has exactly one point in the prestack under the ground ring. -/
theorem existsUnique_point (A : (animatedAlgebras k) _⦋0⦌) :
    ∃! y : (underPrestack (CommAlgCat.of k k)).points _⦋0⦌,
      (underPrestack (CommAlgCat.of k k)).proj.app _ y = A :=
  ⟨⟨A, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2
    ⟨CommAlgCat.ofHom (Algebra.ofId k _)⟩⟩, rfl, fun _ hy => Subtype.ext hy⟩

/-- The prestack with all algebras is strictly discrete. -/
theorem isDiscrete_point :
    IsDiscreteLeftFibration (underPrestack (CommAlgCat.of k k)).obj.hom := fun _ σ _ hx =>
  ⟨⟨σ, fun _ => ⟨CommAlgCat.ofHom (Algebra.ofId k _)⟩⟩,
    ⟨rfl, Subtype.ext hx.symm⟩, fun _ ht => Subtype.ext ht.1⟩

/-- The prestack with all algebras is locally almost of finite type. -/
theorem point_isLocallyAlmostOfFiniteType :
    Prestack.IsLocallyAlmostOfFiniteType (underPrestack (CommAlgCat.of k k)) :=
  ⟨underPrestack_isConvergent _, fun _ _ _ _ h _ _ =>
    IsDiscreteLeftFibration.isWeakEquivalence_start (isDiscrete_point (k := k))
      (h ≫ (truncated _).ι) (fun _ => existsUnique_point _) _⟩

/-! ### Germs -/

/-- The prestack of germs preserves filtered colimits of truncated algebras. -/
theorem germPrestack_preserves (n : ℕ) :
    Prestack.PreservesFilteredColimitsOfTruncated n (germPrestack k) := fun _ _ _ h _ _ =>
  IsDiscreteLeftFibration.isWeakEquivalence_start (germPrestack.isDiscrete k)
    (h ≫ (truncated n).ι) (fun v => germPrestack.existsUnique_fibre _
      ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 (h.app _ v).2)) _

/-- The prestack of germs is not convergent. -/
theorem germPrestack_not_isConvergent : ¬Prestack.IsConvergent (germPrestack F₂) := fun h =>
  germPrestack.not_isLocalAlong_tower (h CocycleAlgebra.tower isPostnikovTower_tower)

/-- The prestack of germs is not laft. -/
theorem germPrestack_not_laft : ¬Prestack.IsLocallyAlmostOfFiniteType (germPrestack F₂) :=
  fun h => germPrestack_not_isConvergent h.1

/-! ### Affine prestacks -/

/-- An affine prestack preserves filtered colimits of `0`-truncated algebras exactly when `π₀` of
its algebra is of finite presentation. -/
theorem preserves_spec_iff (A : (animatedAlgebras k) _⦋0⦌) :
    Prestack.PreservesFilteredColimitsOfTruncated 0 (Prestack.Spec A) ↔
      Algebra.FinitePresentation k ((piZeroChain A).obj (0 : Fin 1)) :=
  Prestack.preservesFilteredColimitsOfTruncated_spec_iff A

/-- **The affine line**: the spectrum of the polynomials in one variable is laft, over every
ring. -/
theorem spec_polynomials_isLocallyAlmostOfFiniteType :
    Prestack.IsLocallyAlmostOfFiniteType
      (Prestack.Spec (ofAlgebra (k := k) (MvPolynomial (Fin 1) k))) :=
  FurtherNotions.isLocallyAlmostOfFiniteType_spec_polynomials k

/-- The spectrum of an étale algebra is laft. -/
theorem spec_isLocallyAlmostOfFiniteType [Algebra ℚ k] (R : Type u) [CommRing R] [Algebra k R]
    [Algebra.Etale k R] :
    Prestack.IsLocallyAlmostOfFiniteType (Prestack.Spec (ofAlgebra (k := k) R)) :=
  FurtherNotions.DerivedAlgebras.isLocallyAlmostOfFiniteType_spec_etale R

/-- The spectrum of an algebra that is not of finite presentation is not laft. -/
theorem spec_not_isLocallyAlmostOfFiniteType (R : Type u) [CommRing R] [Algebra k R]
    (hR : ¬Algebra.FinitePresentation k R) :
    ¬Prestack.IsLocallyAlmostOfFiniteType (Prestack.Spec (ofAlgebra (k := k) R)) := fun h => by
  have := (preserves_spec_iff _).1 (h.2 0)
  obtain ⟨i⟩ := DiscreteValues.nonempty_piZero_ofAlgebra (k := k) R
  exact hR (Algebra.FinitePresentation.equiv (CommAlgCat.algEquivOfIso i))

/-- The spectrum of the rational numbers is not laft over the integers. -/
theorem spec_rationals_not_laft :
    ¬Prestack.IsLocallyAlmostOfFiniteType (Prestack.Spec (ofAlgebra (k := ℤ) ℚ)) :=
  spec_not_isLocallyAlmostOfFiniteType ℚ fun _ =>
    (RationalExamples.isEmpty_hom_of_fg ⊤ Algebra.FiniteType.out).false
      (CommAlgCat.ofHom Subalgebra.topEquiv.symm.toAlgHom)

/-- De Rham prestacks are laft if the points of the prestack on ordinary algebras preserve filtered
colimits. -/
theorem deRham_isLocallyAlmostOfFiniteType {Y : Prestack k}
    (hY : Prestack.PreservesFilteredColimitsOfTruncated 0 Y) :
    Prestack.IsLocallyAlmostOfFiniteType (Prestack.deRham Y) :=
  Prestack.isLocallyAlmostOfFiniteType_deRham hY

/-- The de Rham prestack of the affine line is laft. -/
theorem deRham_line_isLocallyAlmostOfFiniteType :
    Prestack.IsLocallyAlmostOfFiniteType
      (Prestack.deRham (Prestack.Spec (ofAlgebra (k := k) (Polynomial k)))) :=
  deRham_isLocallyAlmostOfFiniteType ((preserves_spec_iff _).2
    (have ⟨i⟩ := DiscreteValues.nonempty_piZero_ofAlgebra (k := k) (Polynomial k)
    Algebra.FinitePresentation.equiv (CommAlgCat.algEquivOfIso i).symm))

/-! ### Functors on ordinary algebras -/

/-- The prestack `A ↦ F(π₀ A)` is laft exactly when `F` preserves filtered colimits. -/
theorem functorPrestack_isLocallyAlmostOfFiniteType_iff (F : CommAlgCat.{u} k ⥤ Type u) :
    Prestack.IsLocallyAlmostOfFiniteType (functorPrestack F) ↔
      Limits.PreservesFilteredColimits F :=
  FurtherNotions.DerivedAlgebras.isLocallyAlmostOfFiniteType_functorPrestack_iff F

/-- The points of a scheme locally of finite presentation over the components form a laft
prestack. -/
theorem schemePoints_isLocallyAlmostOfFiniteType
    (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k)))
    [AlgebraicGeometry.LocallyOfFinitePresentation X.hom] :
    Prestack.IsLocallyAlmostOfFiniteType
      (functorPrestack ((AlgebraicGeometry.Scheme.schemePoints (CommRingCat.of k)).obj X)) :=
  (functorPrestack_isLocallyAlmostOfFiniteType_iff _).2 (preservesFilteredColimits_schemePoints X)

/-- The prestack `A ↦ Hom(R, π₀ A)` is laft exactly when `R` is of finite presentation. -/
theorem coyoneda_isLocallyAlmostOfFiniteType_iff (R : CommAlgCat.{u} k) :
    Prestack.IsLocallyAlmostOfFiniteType (functorPrestack (coyoneda.obj (op R))) ↔
      Algebra.FinitePresentation k R :=
  FurtherNotions.DerivedAlgebras.isLocallyAlmostOfFiniteType_coyoneda_iff R

/-! ### Fibre products -/

variable {X U V : Prestack k} (f : X ⟶ V) (g : U ⟶ V)

/-- Fibre products preserve the filtered colimits that their factors preserve. -/
theorem preserves_fibreProduct {n : ℕ} (hX : Prestack.PreservesFilteredColimitsOfTruncated n X)
    (hU : Prestack.PreservesFilteredColimitsOfTruncated n U)
    (hV : Prestack.PreservesFilteredColimitsOfTruncated n V) :
    Prestack.PreservesFilteredColimitsOfTruncated n (Prestack.fibreProduct f g) :=
  Prestack.preservesFilteredColimitsOfTruncated_fibreProduct f g hX hU hV

/-- Fibre products of laft prestacks are laft. -/
theorem fibreProduct_isLocallyAlmostOfFiniteType (hX : Prestack.IsLocallyAlmostOfFiniteType X)
    (hU : Prestack.IsLocallyAlmostOfFiniteType U) (hV : Prestack.IsLocallyAlmostOfFiniteType V) :
    Prestack.IsLocallyAlmostOfFiniteType (Prestack.fibreProduct f g) :=
  Prestack.isLocallyAlmostOfFiniteType_fibreProduct f g hX hU hV

end

end DerivedGeometry.LocallyAlmostFiniteTypeSanity
