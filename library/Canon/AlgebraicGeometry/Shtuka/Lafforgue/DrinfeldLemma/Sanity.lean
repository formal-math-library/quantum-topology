import Canon.AlgebraicGeometry.Shtuka.Lafforgue.DrinfeldLemma
import Mathlib.Algebra.Module.Lattice
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.RepresentationTheory.Submodule
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Ultra.Basic

universe u v w

open CategoryTheory Limits Opposite MonoidalCategory

namespace AlgebraicGeometry.Chtouca.Sanity

/-- `ℤ_[3]` as a `ℤ_[3]`-submodule of `ℚ_[3]`. -/
noncomputable abbrev padicIntSubmodule : Submodule ℤ_[3] ℚ_[3] :=
  LinearMap.range (Algebra.linearMap ℤ_[3] ℚ_[3])

/-- `ℤ_[3]` is the closed unit ball of `ℚ_[3]`. -/
theorem coe_padicIntSubmodule : (padicIntSubmodule : Set ℚ_[3]) = Metric.closedBall 0 1 := by
  ext x
  simp only [LinearMap.coe_range, Set.mem_range, Algebra.linearMap_apply,
    Metric.mem_closedBall, dist_zero_right]
  exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun h => ⟨⟨x, h⟩, rfl⟩⟩

instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- `ℤ_[p]` is the closed unit ball of `ℚ_[p]`. -/
theorem range_algebraMap_padicInt {p : ℕ} [Fact p.Prime] :
    Set.range (algebraMap ℤ_[p] ℚ_[p]) = Metric.closedBall 0 1 := by
  ext x
  simp only [Set.mem_range, Metric.mem_closedBall, dist_zero_right]
  exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun h => ⟨⟨x, h⟩, rfl⟩⟩

/-- A `ℤ_[p]`-submodule is stable under `p ^ k` acting through `ℚ_[p]`. -/
theorem smul_pow_mem {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]
    [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V] {M : Submodule ℤ_[p] V} (k : ℕ) {w : V}
    (hw : w ∈ M) : ((p : ℚ_[p]) ^ k) • w ∈ M := by
  have := M.smul_mem ((p : ℤ_[p]) ^ k) hw
  rwa [← algebraMap_smul ℚ_[p], map_pow, map_natCast] at this

/-- `ℚ_7` is a coefficient field for `q = 2`, in the source's regime (`7 ∤ 2`) and with `q` not a
square in `ℚ`: `√2 ∈ ℤ_7` by Hensel's lemma from `3² = 9 ≡ 2 mod 7`, `2 · 3 ≢ 0 mod 7`.
Catalogue: nt-not-coefficient-field-e. -/
theorem isCoefficientField_seven_two : FunctionField.IsCoefficientField 7 2 ℚ_[7] where
  finiteDimensional := inferInstance
  exists_sq_eq := by
    have h7 : ‖((7 : ℕ) : ℤ_[7])‖ = (7 : ℝ)⁻¹ := PadicInt.norm_p
    have h6 : ‖((6 : ℕ) : ℤ_[7])‖ = 1 := PadicInt.norm_natCast_eq_one_iff.2 (by decide)
    have hF : Polynomial.aeval (3 : ℤ_[7]) (Polynomial.X ^ 2 - 2 : Polynomial ℤ) =
        ((7 : ℕ) : ℤ_[7]) := by
      simp only [map_sub, map_pow, Polynomial.aeval_X, map_ofNat]
      norm_num
    have hF' : Polynomial.aeval (3 : ℤ_[7])
        (Polynomial.derivative (Polynomial.X ^ 2 - 2 : Polynomial ℤ)) = ((6 : ℕ) : ℤ_[7]) := by
      simp only [Polynomial.derivative_sub, Polynomial.derivative_X_pow,
        Polynomial.derivative_ofNat, sub_zero, map_mul, map_pow, Polynomial.aeval_X, map_natCast]
      norm_num
    obtain ⟨z, hz, -⟩ := hensels_lemma (p := 7) (F := (Polynomial.X ^ 2 - 2 : Polynomial ℤ))
      (a := 3) (by rw [hF, hF', h7, h6]; norm_num)
    refine ⟨z, ?_⟩
    have := congrArg ((↑) : ℤ_[7] → ℚ_[7]) hz
    simp only [map_sub, map_pow, Polynomial.aeval_X, map_ofNat] at this
    push_cast at this
    exact_mod_cast sub_eq_zero.1 this

/-- `ℚ_3` is a coefficient field for `q = 9`: `3 ^ 2 = 9`.
Catalogue: nt-not-coefficient-field-e. -/
theorem isCoefficientField_three_nine : FunctionField.IsCoefficientField 3 9 ℚ_[3] where
  finiteDimensional := inferInstance
  exists_sq_eq := ⟨3, by norm_num⟩

/-- `ℚ_3` is not a coefficient field for `q = 3`: `√3 ∉ ℚ_3`, since `v_3(s²)` is even.
Catalogue: nt-not-coefficient-field-e. -/
theorem not_isCoefficientField_three_three : ¬ FunctionField.IsCoefficientField 3 3 ℚ_[3] := by
  rintro ⟨-, s, hs⟩
  have h := congrArg Padic.valuation hs
  rw [Padic.valuation_pow, Padic.valuation_p] at h
  omega

/-- `ℤ_3 ⊆ ℚ_3` is a lattice: the closed unit ball is compact and open.
Catalogue: nt-def-lattice-p-adic-vector-space. -/
theorem isCompactOpen_padicInt : padicIntSubmodule.IsCompactOpen := by
  unfold Submodule.IsCompactOpen
  rw [coe_padicIntSubmodule]
  exact ⟨isCompact_closedBall 0 1, IsUltrametricDist.isOpen_closedBall (0 : ℚ_[3]) one_ne_zero⟩

/-- `ℚ_3` itself is not a lattice in `ℚ_3`: it is not compact.
Catalogue: nt-def-lattice-p-adic-vector-space. -/
theorem not_isCompactOpen_top : ¬ (⊤ : Submodule ℤ_[3] ℚ_[3]).IsCompactOpen := fun h =>
  noncompact_univ ℚ_[3] (by simpa using h.1)

/-- `0` is not a lattice in `ℚ_3`: it is not open.
Catalogue: nt-def-lattice-p-adic-vector-space. -/
theorem not_isCompactOpen_bot : ¬ (⊥ : Submodule ℤ_[3] ℚ_[3]).IsCompactOpen := fun h =>
  not_isOpen_singleton (0 : ℚ_[3]) (by simpa using h.2)

section Lattice

variable {p : ℕ} [Fact p.Prime] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℚ_[p] V]
  [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]

/-- The `ℤ_p`-span of a `ℚ_p`-basis of `V` is a lattice: in the coordinates of the basis it is
`ℤ_p^ι`, compact and open.
Catalogue: nt-def-lattice-p-adic-vector-space. -/
theorem isCompactOpen_span_basis [FiniteDimensional ℚ_[p] V] {ι : Type*} [Finite ι]
    (b : Module.Basis ι ℚ_[p] V) : (Submodule.span ℤ_[p] (Set.range b)).IsCompactOpen := by
  have := Fintype.ofFinite ι
  let e := b.equivFun.toContinuousLinearEquiv
  have hs : (Submodule.span ℤ_[p] (Set.range b) : Set V) =
      e ⁻¹' Set.univ.pi fun _ => Metric.closedBall 0 1 := by
    ext v
    simp only [SetLike.mem_coe, b.mem_span_iff_repr_mem ℤ_[p], range_algebraMap_padicInt,
      Set.mem_preimage, Set.mem_univ_pi]
    rfl
  rw [Submodule.IsCompactOpen, hs]
  exact ⟨e.toHomeomorph.isCompact_preimage.2
      (isCompact_univ_pi fun _ => isCompact_closedBall 0 1),
    (isOpen_set_pi Set.finite_univ fun _ _ =>
      IsUltrametricDist.isOpen_closedBall 0 one_ne_zero).preimage e.continuous⟩

/-- For `V` finite-dimensional over `ℚ_p`, a `ℤ_p`-submodule is compact open iff it is a lattice
in Mathlib's sense: finitely generated and spanning `V` over `ℚ_p`.
Catalogue: nt-def-lattice-p-adic-vector-space. -/
theorem isCompactOpen_iff_isLattice [FiniteDimensional ℚ_[p] V] (M : Submodule ℤ_[p] V) :
    M.IsCompactOpen ↔ M.IsLattice ℚ_[p] := by
  have htend (v : V) :
      Filter.Tendsto (fun n : ℕ => ((p : ℚ_[p]) ^ n) • v) Filter.atTop (nhds 0) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p))).smul_const v
  have hp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  constructor
  · rintro ⟨hc, ho⟩
    let b := Module.finBasis ℚ_[p] V
    let L := Submodule.span ℤ_[p] (Set.range b)
    have hL : L.IsCompactOpen := isCompactOpen_span_basis b
    obtain ⟨N, hN⟩ := hc.elim_directed_cover
      (fun n : ℕ => (fun v : V => ((p : ℚ_[p]) ^ n) • v) ⁻¹' (L : Set V))
      (fun n => hL.2.preimage (continuous_const_smul _))
      (fun v _ => Set.mem_iUnion.2 ((htend v).eventually (hL.2.mem_nhds L.zero_mem)).exists)
      (Monotone.directed_le fun m n hmn v (hv : _ • v ∈ L) => by
        show _ • v ∈ L
        rw [← Nat.sub_add_cancel hmn, pow_add, mul_smul]
        exact smul_pow_mem _ hv)
    let g : V →ₗ[ℤ_[p]] V := ((p : ℚ_[p]) ^ N)⁻¹ • LinearMap.id
    refine ⟨(((Submodule.fg_span (Set.finite_range b)).map g)).of_le fun v hv =>
      ⟨_, hN hv, ?_⟩, ?_⟩
    · simp only [g, LinearMap.smul_apply, LinearMap.id_apply, smul_smul]
      rw [inv_mul_cancel₀ (pow_ne_zero _ hp), one_smul]
    · rw [eq_top_iff]
      intro v _
      obtain ⟨n, hn⟩ := ((htend v).eventually (ho.mem_nhds M.zero_mem)).exists
      rw [← one_smul ℚ_[p] v, ← inv_mul_cancel₀ (pow_ne_zero n hp), mul_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span hn)
  · rintro ⟨⟨s, rfl⟩, hspan⟩
    refine ⟨?_, ?_⟩
    · rw [← Subtype.range_coe (s := (s : Set V)), ← Fintype.range_linearCombination,
        LinearMap.coe_range]
      refine isCompact_range (continuous_finsetSum _ fun i _ => ?_)
      simp_rw [← algebraMap_smul ℚ_[p] (_ : ℤ_[p]) (_ : V), PadicInt.algebraMap_apply]
      exact ((continuous_subtype_val.comp (continuous_apply i))).smul continuous_const
    · obtain ⟨t, htM, ht, hli⟩ :=
        exists_linearIndependent ℚ_[p] (Submodule.span ℤ_[p] (s : Set V) : Set V)
      have : Finite t := hli.finite
      let bb := Module.Basis.mk hli (by rw [Subtype.range_coe, ht, hspan])
      refine Submodule.isOpen_mono ?_ (isCompactOpen_span_basis bb).2
      rw [Submodule.span_le, Module.Basis.coe_mk, Subtype.range_coe]
      exact htM

end Lattice

section IndStalk

variable {A G : Type*} [CommRing A] [Monoid G] {C : Type*} [Category C]
  (fib : C ⥤ Rep.{w} A G) {J : Type w} [SmallCategory J] [IsFiltered J]

/-- If the inductive system has a largest index `j`, its stalk is the stalk of `F_j`.
Catalogue: nt-not-conventions-for-a-constructible-sheaves-and-stalks-of-induct. -/
theorem indStalk_of_isTerminal {j : J} (hj : IsTerminal j) (F : J ⥤ C) :
    Nonempty (fib.indStalk F ≅ fib.obj (F.obj j)) :=
  ⟨colimit.isoColimitCocone ⟨_, colimitOfDiagramTerminal hj (F ⋙ fib)⟩⟩

/-- The underlying `A`-module of the stalk of `lim_μ F_μ` is the colimit of the modules `(F_μ)_x̄`.
Catalogue: nt-not-conventions-for-a-constructible-sheaves-and-stalks-of-induct. -/
theorem indStalk_forget₂ (F : J ⥤ C) :
    Nonempty ((forget₂ (Rep.{w} A G) (ModuleCat.{w} A)).obj (fib.indStalk F) ≅
      colimit ((F ⋙ fib) ⋙ forget₂ (Rep.{w} A G) (ModuleCat.{w} A))) :=
  ⟨preservesColimitIso (forget₂ _ _) (F ⋙ fib)⟩

end IndStalk

/-- The system `0 → ℤ` (trivial action, indices `0 ≤ 1`) has stalk `ℤ`, not `0`.
Catalogue: nt-not-conventions-for-a-constructible-sheaves-and-stalks-of-induct. -/
theorem indStalk_zero_to_int :
    Nonempty ((𝟭 (Rep.{0} ℤ Unit)).indStalk
      (ComposableArrows.mk₁ (0 : Rep.trivial ℤ Unit PUnit ⟶ Rep.trivial ℤ Unit ℤ)) ≅
        Rep.trivial ℤ Unit ℤ) :=
  indStalk_of_isTerminal (𝟭 _) isTerminalTop (ComposableArrows.mk₁ _)

/-- The one-object site with one point and one affinoid. -/
def trivialPerfdData : Perfectoid.PerfdData.{0, 0, 0} (Discrete PUnit.{1}) where
  space := (Functor.const _).obj (TopCat.of PUnit)
  ring := (Functor.const _).obj (CommRingCat.of PUnit)
  IsAffinoid _ := True
  openImmersion := ⊤
  isOpenEmbedding _ _ := Topology.IsOpenEmbedding.id
  compactSpace _ := inferInstanceAs (CompactSpace PUnit)
  exists_point {X _ _} _ _ x _ _ := ⟨X, x, 𝟙 X, eqToHom (Subsingleton.elim _ _),
    Subsingleton.elim _ _, rfl, rfl⟩

section Point

variable {C : Type u} [Category.{v} C] (P : Perfectoid.PerfdData.{u, v, w} C)

/-- `∗` is the constant presheaf with value a point.
Catalogue: nt-not-the-point-v-sheaf. -/
theorem point_obj : P.point.obj = (Functor.const Cᵒᵖ).obj PUnit := rfl

/-- `∗` takes every `S` to a single point.
Catalogue: nt-not-the-point-v-sheaf. -/
theorem nonempty_unique_point_obj (S : Cᵒᵖ) : Nonempty (Unique (P.point.obj.obj S)) :=
  ⟨inferInstanceAs (Unique PUnit)⟩

/-- `∗` is the terminal v-sheaf.
Catalogue: nt-not-the-point-v-sheaf. -/
theorem nonempty_isTerminal_point : Nonempty (IsTerminal P.point) :=
  ⟨IsTerminal.isTerminalOfObj (sheafToPresheaf P.vTopology (Type v)) P.point
    (Functor.isTerminalConst Cᵒᵖ Types.isTerminalPUnit)⟩

end Point

/-- On the one-object site, `∗(pt) = PUnit`.
Catalogue: nt-not-the-point-v-sheaf. -/
theorem point_obj_trivial : trivialPerfdData.point.obj.obj (op ⟨PUnit.unit⟩) = PUnit := rfl

section PartialFrobenius

open FunctionField

variable {Fq : Type*} [Field Fq] [Fintype Fq] {p : ℕ} {F L I : Type*} [Field F] [Algebra Fq F]
  [Field L] [Algebra Fq L] [ExpChar L p] [PerfectRing L p] {ι : I → F →ₐ[Fq] L}
  {A V : Type*} [CommRing A] [AddCommGroup V] [Module A V]
  (ρ : Representation A (partialFrobeniusWeilGroup Fq p ι) V)

/-- Stability by the partial Frobenius morphisms is invariance under every element of `FWeil`.
Catalogue: nt-def-submodule-stable-under-the-partial-frobenius-morphisms. -/
theorem isPartialFrobeniusStable_iff (M : Submodule A V) :
    IsPartialFrobeniusStable ρ M ↔ M ∈ ρ.invtSubmodule := by
  unfold IsPartialFrobeniusStable
  simp only [Representation.mem_invtSubmodule, Module.End.mem_invtSubmodule]
  refine ⟨fun h ε => by rw [← Submodule.map_le_iff_le_comap, h ε], fun h ε => ?_⟩
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 (h ε)) fun x hx => ⟨ρ ε⁻¹ x, h ε⁻¹ hx, ?_⟩
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

/-- `0` is stable by the partial Frobenius morphisms.
Catalogue: nt-def-submodule-stable-under-the-partial-frobenius-morphisms. -/
theorem isPartialFrobeniusStable_bot : IsPartialFrobeniusStable ρ ⊥ :=
  (isPartialFrobeniusStable_iff ρ ⊥).2 (Representation.invtSubmodule.bot_mem ρ)

variable [Algebra.Transcendental Fq F] {P E : Type*} [Group P] [AddCommGroup E] [Module A E]
  {σ : Representation A P E}
  {q : ((i : I) → Field.weilGroup Fq (ι i).fieldRange (algebraicClosure (ι i).fieldRange L)) →* P}

/-- A geometric description of `M̃` makes `M̃` stable by the partial Frobenius morphisms.
Catalogue: nt-con-geometric-description-of-the-i-action-on-m-via-a-lisse-sheaf. -/
theorem LisseDescription.isPartialFrobeniusStable {M : Submodule A V}
    (D : LisseDescription ρ M σ q) : IsPartialFrobeniusStable ρ M := by
  rw [isPartialFrobeniusStable_iff, Representation.mem_invtSubmodule]
  intro ε
  rw [Module.End.mem_invtSubmodule, ← D.range_eq]
  intro x hx
  obtain ⟨y, rfl⟩ := LinearMap.mem_range.1 hx
  exact LinearMap.mem_range.2 ⟨_, (D.map_apply ε y).symm⟩

/-- `ι_1` identifies `E|_{η^I}` with `M̃`.
Catalogue: nt-con-geometric-description-of-the-i-action-on-m-via-a-lisse-sheaf. -/
theorem LisseDescription.nonempty_linearEquiv {M : Submodule A V}
    (D : LisseDescription ρ M σ q) : Nonempty (E ≃ₗ[A] M) :=
  ⟨(LinearEquiv.ofInjective D.toLinearMap D.injective).trans (LinearEquiv.ofEq _ _ D.range_eq)⟩

/-- `M̃ = 0` has the geometric description by `E = 0`.
Catalogue: nt-con-geometric-description-of-the-i-action-on-m-via-a-lisse-sheaf. -/
theorem nonempty_lisseDescription_bot
    (q' : ((i : I) → Field.weilGroup Fq (ι i).fieldRange
      (algebraicClosure (ι i).fieldRange L)) →* P) :
    Nonempty (LisseDescription ρ ⊥ (Representation.trivial A P PUnit.{1}) q') :=
  ⟨{ toLinearMap := 0
     injective := fun _ _ _ => Subsingleton.elim _ _
     range_eq := LinearMap.range_zero
     map_apply := fun _ _ => by simp }⟩

end PartialFrobenius

section TwoLegs

noncomputable section

open FunctionField

/-- The function field `F = F_2(t)`. -/
abbrev F2t : Type := RatFunc (ZMod 2)

/-- `L = F̄`. -/
abbrev F2tBar : Type := AlgebraicClosure F2t

instance : Algebra.Transcendental (ZMod 2) F2t :=
  ⟨RatFunc.X, by
    rw [← RatFunc.algebraMap_X, transcendental_algebraMap_iff
      (IsFractionRing.injective (Polynomial (ZMod 2)) F2t)]
    exact Polynomial.transcendental_X (ZMod 2)⟩

instance : ExpChar F2tBar 2 := ExpChar.prime Nat.prime_two

instance : PerfectRing F2tBar 2 := PerfectField.toPerfectRing 2

/-- Two legs `ι_0 = ι_1 : F → F̄`, so that `I = Fin 2` and `(8.3)` is not injective. -/
def twoLegs : Fin 2 → F2t →ₐ[ZMod 2] F2tBar := fun _ => IsScalarTower.toAlgHom _ _ _

instance (i : Fin 2) : IsAlgClosed (algebraicClosure (twoLegs i).fieldRange F2tBar) :=
  IsAlgClosure.isAlgClosed (R := (twoLegs i).fieldRange)
    (K := algebraicClosure (twoLegs i).fieldRange F2tBar)

instance (i : Fin 2) : IsAlgClosed
    (algebraicClosure (ZMod 2) (algebraicClosure (twoLegs i).fieldRange F2tBar)) :=
  IsAlgClosure.isAlgClosed (R := ZMod 2)
    (K := algebraicClosure (ZMod 2) (algebraicClosure (twoLegs i).fieldRange F2tBar))

/-- The unramified character `σ : ℤ → ℚ_7^×`, `n ↦ 2^n`, on `E|_{η^I} = ℚ_7`. -/
def twoChar : Representation ℚ_[7] (Multiplicative ℤ) ℚ_[7] :=
  (Algebra.lsmul ℚ_[7] ℚ_[7] ℚ_[7]).toMonoidHom.comp
    ((Units.coeHom ℚ_[7]).comp (zpowersHom ℚ_[7]ˣ (Units.mk0 2 two_ne_zero)))

/-- The degree `ν` of the `i`-th leg, `Weil(η, η̄)^{Fin 2} → ℤ`. -/
def legDeg (i : Fin 2) : ((j : Fin 2) → Field.weilGroup (ZMod 2) (twoLegs j).fieldRange
    (algebraicClosure (twoLegs j).fieldRange F2tBar)) →* Multiplicative ℤ :=
  (Field.weilArithDegree (ZMod 2) (twoLegs i).fieldRange
    (algebraicClosure (twoLegs i).fieldRange F2tBar)).comp (Pi.evalMonoidHom _ i)

/-- `q : Weil(η, η̄)^{Fin 2} → P = ℤ`, the total degree `ν_0 + ν_1`. -/
def totalDeg : ((j : Fin 2) → Field.weilGroup (ZMod 2) (twoLegs j).fieldRange
    (algebraicClosure (twoLegs j).fieldRange F2tBar)) →* Multiplicative ℤ :=
  legDeg 0 * legDeg 1

/-- The stalk `V = ℚ_7 × ℚ_7`: `FWeil` acts on the first factor by `σ ∘ q ∘ (8.3)` and on the
second by `σ ∘ ν_0 ∘ (8.3)`, which does not factor through `q`. -/
def twoLegStalk :
    Representation ℚ_[7] (partialFrobeniusWeilGroup (ZMod 2) 2 twoLegs) (ℚ_[7] × ℚ_[7]) :=
  Representation.prod
    (twoChar.comp (totalDeg.comp
      (partialFrobeniusWeilGroup.restrictToWeilGroup (ZMod 2) 2 twoLegs)))
    (twoChar.comp ((legDeg 0).comp
      (partialFrobeniusWeilGroup.restrictToWeilGroup (ZMod 2) 2 twoLegs)))

/-- The geometric description of the proper submodule `M̃ = ℚ_7 × 0 ⊊ V` at two legs:
`ι_1 = inl`, and `FWeil` acts on `M̃` through `σ ∘ q ∘ (8.3)`.
Catalogue: nt-con-geometric-description-of-the-i-action-on-m-via-a-lisse-sheaf. -/
def lisseDescription_twoLegs :
    LisseDescription twoLegStalk (LinearMap.range (LinearMap.inl ℚ_[7] ℚ_[7] ℚ_[7])) twoChar
      totalDeg where
  toLinearMap := LinearMap.inl ℚ_[7] ℚ_[7] ℚ_[7]
  injective := LinearMap.inl_injective
  range_eq := rfl
  map_apply ε x := by
    simp only [twoLegStalk, LinearMap.coe_inl, Representation.prod_apply_apply,
      MonoidHom.coe_comp, Function.comp_apply, map_zero]

end

end TwoLegs

/-- For `Fq = F = L = 𝔽_2`, `I = ∅` (so `FWeil` is trivial), every submodule of the trivial
representation on `𝔽_2` is stable.
Catalogue: nt-def-submodule-stable-under-the-partial-frobenius-morphisms. -/
theorem isPartialFrobeniusStable_zmod_two (M : Submodule (ZMod 2) (ZMod 2)) :
    FunctionField.IsPartialFrobeniusStable
      (Representation.trivial (ZMod 2)
        (FunctionField.partialFrobeniusWeilGroup (ZMod 2) 2
          (Empty.elim : Empty → ZMod 2 →ₐ[ZMod 2] ZMod 2)) (ZMod 2)) M := fun ε => by
  rw [Representation.trivial, MonoidHom.one_apply, Module.End.one_eq_id, Submodule.map_id]

/-- `H_{∅,1} = C_c(pt, ℚ)`, constant in `W`. -/
noncomputable abbrev trH : FDRep ℚ Unit ⥤ ModuleCat.{0} ℚ :=
  (Functor.const _).obj (ModuleCat.of ℚ (Unit →₀ ℚ))

/-- `W ↦ ℚ`. -/
noncomputable abbrev trW : FDRep ℚ Unit ⥤ ModuleCat.{0} ℚ :=
  (Functor.const _).obj (ModuleCat.of ℚ ℚ)

/-- `f = 2`. -/
abbrev trF : Unit → ℚ := fun _ => 2

/-- One point with automorphism group of order `2`: `vol = 1/2`. -/
abbrev trVol : Unit → ℚ := fun _ => 1 / 2

/-- The trace `h ↦ Σ f h vol`, constant in `W`, is a trace morphism.
Catalogue: nt-con-trace-morphism-i-w-f-e-from-the-limit-cohomology-sheaf-to-w. -/
theorem nonempty_traceMorphism_const :
    Nonempty (TraceMorphism trH trW (𝟭 _) trF trVol (Iso.refl _) (Iso.refl _)) :=
  ⟨{ trace := (Functor.const _).map (ModuleCat.ofHom (Finsupp.linearCombination ℚ (trF * trVol)))
     unit_eq := by simp }⟩

/-- `∫ f δ_x = f(x)/|Aut x| = 2/2 = 1`: the groupoid volume is not forgotten.
Catalogue: nt-con-trace-morphism-i-w-f-e-from-the-limit-cohomology-sheaf-to-w. -/
theorem traceMorphism_single
    (T : TraceMorphism trH trW (𝟭 _) trF trVol (Iso.refl _) (Iso.refl _)) :
    (T.trace.app (𝟙_ (FDRep ℚ Unit))).hom (Finsupp.single () 1) = (1 : ℚ) := by
  have h := congrArg (fun φ => ModuleCat.Hom.hom φ (Finsupp.single () 1)) T.unit_eq
  simp only [Iso.refl_inv, Iso.refl_hom, Category.comp_id, Functor.id_map,
    ModuleCat.hom_ofHom, Finsupp.linearCombination_single, Pi.mul_apply, one_smul, trF,
    trVol] at h
  exact h.trans (by norm_num)

end AlgebraicGeometry.Chtouca.Sanity
