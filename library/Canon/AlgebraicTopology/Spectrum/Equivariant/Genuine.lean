import Canon.AlgebraicTopology.Spectrum.Tate.Basic
import Canon.AlgebraicTopology.Spectrum.Orthogonal.Basic
import Canon.AlgebraicTopology.Spectrum.ChangeOfUniverse.Equivariant
import Canon.AlgebraicTopology.Spectrum.Diagram.StableEquivalence
import Canon.AlgebraicTopology.Spectrum.Equivariant.RegularLevel
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.RootsOfUnity.Basic

/-!
# Genuine equivariant spectra

The ∞-category of genuine `G`-spectra of a finite group `G` is a localization of the nerve of the
category of orthogonal `G`-spectra.  The file also has the limit of these ∞-categories over the
groups of roots of unity, the version for the circle and its finite subgroups, the universe of the
circle, and the functors from genuine `G`-spectra to Borel `G`-spectra and to fixed points.
-/

universe u v

open CategoryTheory

noncomputable section

namespace SSet

open MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial in
/-- Two maps `F` and `F'` of simplicial sets are *naturally equivalent*: they are isomorphic objects
of the homotopy category of the simplicial set of maps from `C` to `D`. -/
def NatEquiv {C D : SSet.{u}} (F F' : C ⟶ D) : Prop :=
  Nonempty (hoObj (yonedaEquiv (curry (fst C Δ[0] ≫ F))) ≅
    hoObj (yonedaEquiv (curry (fst C Δ[0] ≫ F'))))

/-- A localization of the nerve of the category `C` at the morphisms in `W`, as a quasicategory. -/
structure NerveLocalization (C : Type u) [Category.{v} C] (W : MorphismProperty C) where
  /-- The quasicategory. -/
  obj : SSet.{max u v}
  quasicategory : obj.Quasicategory
  /-- The localization map. -/
  loc : nerve C ⟶ obj
  isLocalization : IsLocalizationAt (fun e => W (e : ComposableArrows C 1).hom) loc

end SSet

namespace OrthogonalSpectrum

section SpaceAt
variable (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The relation that glues the value of the orthogonal spectrum `X` at the inner product space `V`
from its level `n` and from the orthonormal families of `n` vectors of `V`, with a base point added
to the latter. -/
inductive SpaceAtRel (X : OrthogonalSpectrum.{u}) (n : ℕ) :
    ({v : Fin n → V // Orthonormal ℝ v} ⊕ Unit) × X.X n →
      ({v : Fin n → V // Orthonormal ℝ v} ⊕ Unit) × X.X n → Prop
  /-- The pairs with a base point in one of the two places form one point. -/
  | collapse (p q : ({v : Fin n → V // Orthonormal ℝ v} ⊕ Unit) × X.X n) :
      (p.1 = .inr () ∨ p.2 = X.base n) → (q.1 = .inr () ∨ q.2 = X.base n) → SpaceAtRel X n p q
  /-- An orthogonal matrix moves from the family to the point of the level. -/
  | balance (v w : {v : Fin n → V // Orthonormal ℝ v}) (A : Matrix.orthogonalGroup (Fin n) ℝ)
      (x : X.X n) : (w : Fin n → V) = (fun j => ∑ i, (A : Matrix (Fin n) (Fin n) ℝ) i j • v.1 i) →
      SpaceAtRel X n (.inl w, x) (.inl v, X.act n A x)

/-- The value `X(V)` of the orthogonal spectrum `X` at a finite-dimensional inner product space `V`:
an orthonormal basis of `V` with a point of the level `dim V`, up to the action of the orthogonal
group. -/
def spaceAt (X : OrthogonalSpectrum.{u}) [FiniteDimensional ℝ V] : Type u :=
  Quot (SpaceAtRel V X (Module.finrank ℝ V))

instance (X : OrthogonalSpectrum.{u}) [FiniteDimensional ℝ V] : TopologicalSpace (X.spaceAt V) :=
  instTopologicalSpaceQuot

/-- The base point of `X(V)`. -/
def spaceAtBase (X : OrthogonalSpectrum.{u}) [FiniteDimensional ℝ V] : X.spaceAt V :=
  Quot.mk _ (.inr (), X.base _)

/-- The action of `g` on the value `X(V)` of a `G`-spectrum at a representation `V`: it acts on the
vectors and on the point of the level at once. -/
def GSpectrum.spaceAtAct {G : Type*} [Monoid G] (X : GSpectrum.{u} G) [FiniteDimensional ℝ V]
    (ρ : G →* (V ≃ₗᵢ[ℝ] V)) (g : G) : X.V.spaceAt V → X.V.spaceAt V :=
  Quot.map (fun p => (p.1.map (fun v => ⟨ρ g ∘ v.1, v.2.comp_linearIsometryEquiv (ρ g)⟩) id,
      (X.ρ g).f _ p.2)) (by
    rintro _ _ (⟨p, q, hp, hq⟩ | ⟨v, w, A, x, h⟩)
    · refine .collapse _ _ (hp.imp ?_ ?_) (hq.imp ?_ ?_) <;> intro e <;> dsimp only <;> rw [e]
      exacts [rfl, (X.ρ g).f_base _, rfl, (X.ρ g).f_base _]
    · dsimp only [Sum.map_inl]
      rw [(X.ρ g).f_act]
      exact .balance _ _ A _ (funext fun j => by
        simp only [h, Function.comp_apply, map_sum, map_smul]))

end SpaceAt

/-- The *stable equivalences* of orthogonal spectra: the maps `f : X ⟶ Y` such that composition with
`f` is a bijection from the maps `Y ⟶ E` to the maps `X ⟶ E` in the localization at the levelwise
weak homotopy equivalences, for every `E` whose adjoint structure maps are weak homotopy
equivalences. -/
def stableEquivalences : MorphismProperty OrthogonalSpectrum.{u} := fun X Y f =>
  ∀ E : OrthogonalSpectrum.{u}, (∀ n m, (E.adjointStructureMap n m).IsWeakHomotopyEquiv) →
    Function.Bijective fun g : MatrixGroupSpectrum.levelWeakHomotopyEquivalences.Q.obj Y ⟶
        MatrixGroupSpectrum.levelWeakHomotopyEquivalences.Q.obj E =>
      MatrixGroupSpectrum.levelWeakHomotopyEquivalences.Q.map f ≫ g

instance stableEquivalences_containsIdentities : stableEquivalences.{u}.ContainsIdentities :=
  ⟨fun _ _ _ => by
    simp only [CategoryTheory.Functor.map_id, Category.id_comp]
    exact Function.bijective_id⟩

instance stableEquivalences_respectsIso : stableEquivalences.{u}.RespectsIso :=
  MorphismProperty.RespectsIso.mk _ (fun e _ hf E hE => by
      simp only [CategoryTheory.Functor.map_comp, Category.assoc]
      exact ((isIso_iff_coyoneda_map_bijective _).1 inferInstance _).comp (hf E hE))
    (fun e _ hf E hE => by
      simp only [CategoryTheory.Functor.map_comp, Category.assoc]
      exact (hf E hE).comp ((isIso_iff_coyoneda_map_bijective _).1 inferInstance _))

/-- The geometric fixed points `Φ^H` under a subgroup `H ⊆ G` of a finite group: the fixed points
of the underlying `H`-spectrum, whose level `n` is `X(ℝⁿ ⊗ ρ_H)^H` in the coordinates of the
standard basis (`OrthogonalSpectrum.levelSpace`). -/
def geometricFixedPointsAt {G : Type*} [Group G] (H : Subgroup G) [Finite H] :
    GSpectrum.{u} G ⥤ OrthogonalSpectrum.{u} :=
  Action.res _ H.subtype ⋙ fixedPointFunctor H

/-- The equivalences of orthogonal `G`-spectra, for a finite group `G`: the maps `f` such that for
every subgroup `H ⊆ G` the map `Φ^H f` of geometric fixed points, at level `n` the map
`X(ℝⁿ ⊗ ρ_H)^H → Y(ℝⁿ ⊗ ρ_H)^H`, is a stable equivalence of orthogonal spectra. For spectra in the
lowest universe these are the maps `f` for which `π_k (Φ^H f)` is bijective for every subgroup `H`
and every integer `k`, the isomorphisms on all stable homotopy groups:
`OrthogonalSpectrum.genuineEquivalences_iff_bijective_naiveMap`.

See more: standard textbooks
See more: nikolaus-scholze-tc p.38
Convention: stable equivalences of orthogonal spectra are the maps inducing bijections `[-, E]` in the level homotopy category for every Ω-spectrum `E`; their agreement with the π_*-isomorphisms is not proved here. -/
def genuineEquivalences (G : Type*) [Group G] [Finite G] : MorphismProperty (GSpectrum.{u} G) :=
  fun _ _ f => ∀ H : Subgroup G, stableEquivalences ((geometricFixedPointsAt H).map f)

/-- The ∞-category `GSp` of genuine `G`-spectra, for a finite group `G`: a localization of the
nerve of orthogonal `G`-spectra at the maps that all geometric fixed point functors `Φ^H`,
`H ⊆ G`, send to stable equivalences (`OrthogonalSpectrum.genuineEquivalences`).

See more: nikolaus-scholze-tc p.38
See more: nikolaus-scholze-tc p.38
Convention: a localization is given by its universal property; the symmetric monoidal structure is no part of the notion. -/
abbrev GenuineSpectra (G : Type*) [Group G] [Finite G] :=
  SSet.NerveLocalization (GSpectrum.{u} G) (genuineEquivalences.{u} G)

/-- The group of the complex `p ^ n`-th roots of unity. -/
abbrev pruferLevel (p n : ℕ) : Subgroup ℂˣ := rootsOfUnity (p ^ n) ℂ

instance pruferLevel.instFinite (p n : ℕ) [Fact p.Prime] : Finite (pruferLevel p n) :=
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  inferInstance

/-- The restriction of the action on a spectrum from the `p ^ (n + 1)`-th to the `p ^ n`-th roots of
unity. -/
def pruferRes (p n : ℕ) : GSpectrum.{u} (pruferLevel p (n + 1)) ⥤ GSpectrum.{u} (pruferLevel p n) :=
  Action.res _ (Subgroup.inclusion (rootsOfUnity_le_of_dvd (pow_dvd_pow p (by omega))))

/-- The limit of the ∞-categories of genuine spectra of the groups of `p ^ n`-th roots of unity
along the restriction functors, for chosen localizations in which these functors are isofibrations.
-/
structure PruferGenuineSpectra (p : ℕ) [Fact p.Prime] where
  /-- The ∞-category of genuine spectra of the group of `p ^ n`-th roots of unity. -/
  level (n : ℕ) : GenuineSpectra.{u} (pruferLevel p n)
  /-- The restriction functor. -/
  forget (n : ℕ) : (level (n + 1)).obj ⟶ (level n).obj
  forget_loc (n : ℕ) : SSet.NatEquiv ((level (n + 1)).loc ≫ forget n)
    (nerveMap (pruferRes p n) ≫ (level n).loc)
  forget_isIsofibration (n : ℕ) : SSet.IsIsofibration (forget n)
  /-- The limit. -/
  obj : SSet.{u + 1}
  /-- The projections of the limit. -/
  proj (n : ℕ) : obj ⟶ (level n).obj
  proj_forget (n : ℕ) : proj (n + 1) ≫ forget n = proj n
  isLimit (T : SSet.{u + 1}) (f : ∀ n, T ⟶ (level n).obj) :
    (∀ n, f (n + 1) ≫ forget n = f n) → ∃! h : T ⟶ obj, ∀ n, h ≫ proj n = f n

/-- The circle acts continuously on an orthogonal spectrum: on every level the action is continuous
in the element of the circle and the point together. -/
def IsContinuousAction : ObjectProperty (GSpectrum.{u} Circle) := fun X =>
  ∀ n, Continuous fun p : Circle × X.V.X n => (X.ρ p.1).f n p.2

/-- The category of orthogonal spectra with a continuous action of the circle. -/
abbrev CircleSpectrum := (IsContinuousAction.{u}).FullSubcategory

/-- The maps of spectra with an action of the circle that are equivalences of `H`-spectra in the
sense of `genuineEquivalences` for every finite subgroup `H` of the circle. -/
def fEquivalence : MorphismProperty CircleSpectrum.{u} :=
  fun _ _ f => ∀ (H : Subgroup Circle) (_ : Finite H),
    genuineEquivalences H ((Action.res _ H.subtype).map f.hom)

/-- A localization of the nerve of `CircleSpectrum` at the maps `fEquivalence`. -/
abbrev CircleGenuineSpectra :=
  SSet.NerveLocalization CircleSpectrum.{u} fEquivalence.{u}

section CircleUniverse

open scoped ENNReal

/-- The square-summable complex families indexed by `ℤ × ℕ` that have finite support. -/
def circleUniverseSubmodule : Submodule ℂ (lp (fun _ : ℤ × ℕ => ℂ) 2) where
  carrier := {f | (Function.support (f : ∀ _ : ℤ × ℕ, ℂ)).Finite}
  add_mem' {f g} hf hg := by
    simp only [Set.mem_ofPred_eq, lp.coeFn_add] at hf hg ⊢
    exact (hf.union hg).subset (Function.support_add _ _)
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, lp.coeFn_zero, Function.support_zero, Set.finite_empty]
  smul_mem' c f hf := by
    simp only [Set.mem_ofPred_eq, lp.coeFn_smul] at hf ⊢
    exact hf.subset (Function.support_const_smul_subset c _)

/-- The space of the complex families indexed by `ℤ × ℕ` with finite support, with the norm of the
square-summable families. -/
abbrev CircleUniverse : Type := circleUniverseSubmodule

instance : InnerProductSpace ℝ CircleUniverse :=
  Submodule.innerProductSpace (circleUniverseSubmodule.restrictScalars ℝ)

instance : CoeFun CircleUniverse fun _ => ℤ × ℕ → ℂ :=
  ⟨fun f => ((f : lp (fun _ : ℤ × ℕ => ℂ) 2) : ∀ _ : ℤ × ℕ, ℂ)⟩

theorem CircleUniverse.finite_support (f : CircleUniverse) : (Function.support f).Finite :=
  f.2

theorem CircleUniverse.ext {f g : CircleUniverse} (h : ∀ ki, f ki = g ki) : f = g :=
  Subtype.ext (lp.ext (funext h))

/-- The element with the entries `g`. -/
def CircleUniverse.mk (g : ℤ × ℕ → ℂ) (hg : (Function.support g).Finite) : CircleUniverse :=
  ⟨⟨g, memℓp_gen (summable_of_hasFiniteSupport (hg.subset fun ki h => by
    by_contra h'
    apply h
    change ‖g ki‖ ^ _ = 0
    rw [Function.notMem_support.1 h', norm_zero, ENNReal.toReal_ofNat,
      Real.zero_rpow two_ne_zero]))⟩, hg⟩

/-- The element with the entry `c` at `ki` and `0` elsewhere. -/
def CircleUniverse.single (ki : ℤ × ℕ) (c : ℂ) : CircleUniverse :=
  .mk (Pi.single ki c) ((Set.finite_singleton ki).subset Pi.support_single_subset)

/-- The action of the element `z` of the circle: it multiplies the entry at `(k, i)` with `z ^ k`.
-/
def circleUniverseAct (z : Circle) (f : CircleUniverse) : CircleUniverse :=
  .mk (fun ki => ((z ^ ki.1 : Circle) : ℂ) * f ki)
    (f.finite_support.subset fun _ h => right_ne_zero_of_mul h)

/-- The action of `z` as a linear isometry. -/
def circleUniverseActEquiv (z : Circle) : CircleUniverse ≃ₗᵢ[ℝ] CircleUniverse where
  toFun := circleUniverseAct z
  invFun := circleUniverseAct z⁻¹
  map_add' _ _ := CircleUniverse.ext fun _ => mul_add _ _ _
  map_smul' r f := CircleUniverse.ext fun ki => by
    change ((z ^ ki.1 : Circle) : ℂ) * (r • f ki) = r • (((z ^ ki.1 : Circle) : ℂ) * f ki)
    exact mul_smul_comm _ _ _
  left_inv f := CircleUniverse.ext fun ki => by
    change ((z⁻¹ ^ ki.1 : Circle) : ℂ) * (((z ^ ki.1 : Circle) : ℂ) * f ki) = f ki
    rw [← mul_assoc, ← Circle.coe_mul, inv_zpow, inv_mul_cancel, Circle.coe_one, one_mul]
  right_inv f := CircleUniverse.ext fun ki => by
    change ((z ^ ki.1 : Circle) : ℂ) * (((z⁻¹ ^ ki.1 : Circle) : ℂ) * f ki) = f ki
    rw [← mul_assoc, ← Circle.coe_mul, inv_zpow, mul_inv_cancel, Circle.coe_one, one_mul]
  norm_map' f := by
    change ‖(circleUniverseAct z f : lp (fun _ : ℤ × ℕ => ℂ) 2)‖ =
      ‖(f : lp (fun _ : ℤ × ℕ => ℂ) 2)‖
    rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
    congr 1
    refine tsum_congr fun ki => ?_
    change ‖((z ^ ki.1 : Circle) : ℂ) * f ki‖ ^ _ = ‖f ki‖ ^ _
    rw [norm_mul, Circle.norm_coe, one_mul]

/-- The elements whose entries vanish outside of `F`. -/
def circleUniverseCoord (F : Set (ℤ × ℕ)) : Submodule ℝ CircleUniverse where
  carrier := {f | ∀ ki ∉ F, f ki = 0}
  add_mem' {f g} hf hg ki hk := by
    change f ki + g ki = 0
    rw [hf ki hk, hg ki hk, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' r f hf ki hk := by
    change r • f ki = 0
    rw [hf ki hk, smul_zero]

/-- The shift by `N` of the second index: the entry at `(k, i)` is the entry of `f` at `(k, i - N)`,
and `0` for `i < N`. -/
def circleUniverseShift (N : ℕ) (f : CircleUniverse) : CircleUniverse :=
  .mk (fun ki => if N ≤ ki.2 then f (ki.1, ki.2 - N) else 0)
    ((f.finite_support.image fun ki : ℤ × ℕ => (ki.1, ki.2 + N)).subset fun ki h => by
      by_cases hN : N ≤ ki.2
      · refine (Set.mem_image _ _ _).2 ⟨(ki.1, ki.2 - N), ?_, Prod.ext rfl (Nat.sub_add_cancel hN)⟩
        simpa only [Function.mem_support, if_pos hN] using h
      · exact absurd (if_neg hN) h)

/-- The shift of the second index as a linear isometry. -/
def circleUniverseShiftₗᵢ (N : ℕ) : CircleUniverse →ₗᵢ[ℝ] CircleUniverse where
  toFun := circleUniverseShift N
  map_add' f g := CircleUniverse.ext fun ki => by
    change (if N ≤ ki.2 then f _ + g _ else 0) = (if N ≤ ki.2 then f _ else 0) +
      (if N ≤ ki.2 then g _ else 0)
    split_ifs <;> simp only [add_zero]
  map_smul' r f := CircleUniverse.ext fun ki => by
    change (if N ≤ ki.2 then r • f _ else 0) = r • (if N ≤ ki.2 then f _ else 0)
    split_ifs <;> simp only [smul_zero]
  norm_map' f := by
    change ‖(circleUniverseShift N f : lp (fun _ : ℤ × ℕ => ℂ) 2)‖ =
      ‖(f : lp (fun _ : ℤ × ℕ => ℂ) 2)‖
    rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
    have hinj : Function.Injective fun ki : ℤ × ℕ => (ki.1, ki.2 + N) := fun a b h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (Nat.add_right_cancel h.2)
    refine congrArg (· ^ _) ((hinj.tsum_eq (f := fun ki =>
      ‖circleUniverseShift N f ki‖ ^ (2 : ℝ≥0∞).toReal) fun ki h => ?_).symm.trans
        (tsum_congr fun ki => ?_))
    · by_cases hN : N ≤ ki.2
      · exact ⟨(ki.1, ki.2 - N), Prod.ext rfl (Nat.sub_add_cancel hN)⟩
      · refine absurd ?_ h
        change ‖if N ≤ ki.2 then f _ else 0‖ ^ _ = 0
        rw [if_neg hN, norm_zero, ENNReal.toReal_ofNat, Real.zero_rpow two_ne_zero]
    · change ‖if N ≤ ki.2 + N then f (ki.1, ki.2 + N - N) else 0‖ ^ _ = _
      rw [if_pos (Nat.le_add_left _ _), Nat.add_sub_cancel]

/-- The space `CircleUniverse` with the action of the circle, as a universe. -/
def circleUniverse : CoordinateFree.GUniverse Circle CircleUniverse where
  act :=
    { toFun := circleUniverseActEquiv
      map_one' := LinearIsometryEquiv.ext fun f => show circleUniverseAct 1 f = f from
        CircleUniverse.ext fun ki => by
        change ((1 ^ ki.1 : Circle) : ℂ) * f ki = f ki
        rw [one_zpow, Circle.coe_one, one_mul]
      map_mul' z w := LinearIsometryEquiv.ext fun f =>
        show circleUniverseAct (z * w) f = circleUniverseAct z (circleUniverseAct w f) from
        CircleUniverse.ext fun ki => by
        change (((z * w) ^ ki.1 : Circle) : ℂ) * f ki =
          ((z ^ ki.1 : Circle) : ℂ) * (((w ^ ki.1 : Circle) : ℂ) * f ki)
        rw [mul_zpow, Circle.coe_mul, mul_assoc] }
  continuous_act f := by
    have eq_sum (z : Circle) : circleUniverseAct z f = ∑ ki ∈ f.finite_support.toFinset,
        (((z ^ ki.1 : Circle) : ℂ) * f ki) • CircleUniverse.single ki 1 := by
      let c (kj : ℤ × ℕ) : CircleUniverse →+ ℂ :=
        { toFun g := g kj
          map_zero' := rfl
          map_add' _ _ := rfl }
      refine CircleUniverse.ext fun kj => (?_ : _ = c kj _)
      rw [map_sum]
      change _ = ∑ ki ∈ _, (((z ^ ki.1 : Circle) : ℂ) * f ki) *
        (Pi.single ki (1 : ℂ) : ℤ × ℕ → ℂ) kj
      simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Set.Finite.mem_toFinset, Function.mem_support, ne_eq, ite_not]
      change ((z ^ kj.1 : Circle) : ℂ) * f kj = _
      split_ifs with h
      · rw [h, mul_zero]
      · rfl
    have h (ki : ℤ × ℕ) : Continuous fun z : Circle =>
        (((z ^ ki.1 : Circle) : ℂ) * f ki) • CircleUniverse.single ki 1 :=
      ((continuous_subtype_val.comp (continuous_zpow (G := Circle) ki.1)).mul
        continuous_const).smul continuous_const
    exact (continuous_finsetSum _ fun ki _ => h ki).congr fun z => (eq_sum z).symm
  isUniverse := by
    let e : CircleUniverse ≃ₗ[ℝ] (ℤ × ℕ →₀ ℂ) :=
      { toFun f := Finsupp.ofSupportFinite f f.finite_support
        invFun g := .mk g g.hasFiniteSupport
        map_add' _ _ := Finsupp.ext fun _ => rfl
        map_smul' _ _ := Finsupp.ext fun _ => rfl
        left_inv _ := CircleUniverse.ext fun _ => rfl
        right_inv _ := Finsupp.ext fun _ => rfl }
    have rank : Module.rank ℝ CircleUniverse = Cardinal.aleph0 := by
      rw [e.rank_eq, rank_finsupp, ← Module.finrank_eq_rank, Complex.finrank_real_complex,
        Cardinal.mk_prod, Cardinal.mk_int, Cardinal.mk_nat]
      simp only [Cardinal.lift_aleph0, Cardinal.aleph0_mul_aleph0, Cardinal.lift_natCast]
      exact Cardinal.aleph0_mul_nat two_ne_zero
    exact ⟨rank⟩
  exists_invariant_le W hW := by
    have exists_le (W : Submodule ℝ CircleUniverse) (hW : FiniteDimensional ℝ W) :
        ∃ F : Finset (ℤ × ℕ), W ≤ circleUniverseCoord F := by
      obtain ⟨s, hs⟩ := (Submodule.fg_iff_finiteDimensional W).2 hW
      refine ⟨s.biUnion fun f => f.finite_support.toFinset, ?_⟩
      rw [← hs, Submodule.span_le]
      intro f hf ki hki
      by_contra h
      exact hki (Finset.mem_biUnion.2 ⟨f, hf, (Set.Finite.mem_toFinset _).2 h⟩)
    have finiteDimensional (F : Finset (ℤ × ℕ)) : FiniteDimensional ℝ (circleUniverseCoord F) := by
      let r : circleUniverseCoord F →ₗ[ℝ] (F → ℂ) :=
        { toFun f i := f.1 i
          map_add' _ _ := rfl
          map_smul' _ _ := rfl }
      refine Module.Finite.of_injective r fun f g h =>
        Subtype.ext (CircleUniverse.ext fun ki => ?_)
      by_cases hk : ki ∈ F
      · exact congrFun h ⟨ki, hk⟩
      · rw [f.2 ki hk, g.2 ki hk]
    obtain ⟨F, hF⟩ := exists_le W hW
    refine ⟨_, finiteDimensional F, fun z f hf ki hk => ?_, hF⟩
    change ((z ^ ki.1 : Circle) : ℂ) * f ki = 0
    rw [hf ki hk, mul_zero]
  exists_fixed := by
    refine ⟨CircleUniverse.single (0, 0) 1, fun h => ?_, fun z => CircleUniverse.ext fun ki => ?_⟩
    · have h' := congrArg (fun f : CircleUniverse => f (0, 0)) h
      change (Pi.single ((0 : ℤ), (0 : ℕ)) (1 : ℂ) : ℤ × ℕ → ℂ) (0, 0) = 0 at h'
      exact one_ne_zero (h'.symm.trans (Pi.single_eq_same _ _) |>.symm)
    · change ((z ^ ki.1 : Circle) : ℂ) *
          (Pi.single ((0 : ℤ), (0 : ℕ)) (1 : ℂ) : ℤ × ℕ → ℂ) ki =
        (Pi.single ((0 : ℤ), (0 : ℕ)) (1 : ℂ) : ℤ × ℕ → ℂ) ki
      by_cases h : ki = (0, 0)
      · rw [h, zpow_zero, Circle.coe_one, one_mul]
      · rw [Pi.single_eq_of_ne h, mul_zero]
  exists_copy V W _ hW _ := by
    have exists_le (W : Submodule ℝ CircleUniverse) (hW : FiniteDimensional ℝ W) :
        ∃ F : Finset (ℤ × ℕ), W ≤ circleUniverseCoord F := by
      obtain ⟨s, hs⟩ := (Submodule.fg_iff_finiteDimensional W).2 hW
      refine ⟨s.biUnion fun f => f.finite_support.toFinset, ?_⟩
      rw [← hs, Submodule.span_le]
      intro f hf ki hki
      by_contra h
      exact hki (Finset.mem_biUnion.2 ⟨f, hf, (Set.Finite.mem_toFinset _).2 h⟩)
    obtain ⟨F, hF⟩ := exists_le W hW
    let N := F.sup Prod.snd + 1
    refine ⟨(circleUniverseShiftₗᵢ N).comp V.subtypeₗᵢ, fun z v v' h => ?_, fun v => ?_⟩
    · refine CircleUniverse.ext fun ki => ?_
      change circleUniverseShift N v' ki = ((z ^ ki.1 : Circle) : ℂ) * circleUniverseShift N v ki
      rw [h]
      change (if N ≤ ki.2 then ((z ^ ki.1 : Circle) : ℂ) * v.1 (ki.1, ki.2 - N) else 0) =
        ((z ^ ki.1 : Circle) : ℂ) * (if N ≤ ki.2 then v.1 (ki.1, ki.2 - N) else 0)
      split_ifs <;> simp only [mul_zero]
    · refine (Submodule.mem_orthogonal _ _).2 fun w hw => ?_
      change inner ℝ (w : lp (fun _ : ℤ × ℕ => ℂ) 2) (circleUniverseShift N v) = 0
      rw [lp.inner_eq_tsum]
      refine (tsum_congr fun ki => ?_).trans tsum_zero
      by_cases hN : N ≤ ki.2
      · have hk : ki ∉ F := fun hk => by
          have := Finset.le_sup (f := Prod.snd) hk
          omega
        change inner ℝ (w ki) _ = 0
        rw [hF hw ki hk, inner_zero_left]
      · change inner ℝ _ (if N ≤ ki.2 then v.1 (ki.1, ki.2 - N) else 0) = 0
        rw [if_neg hN, inner_zero_right]

/-- The elements whose entry at `(k, i)` vanishes unless `n` divides `k`. -/
def circleUniverseFixed (n : ℕ+) : Submodule ℂ CircleUniverse where
  carrier := {f | ∀ ki : ℤ × ℕ, ¬ ((n : ℕ) : ℤ) ∣ ki.1 → f ki = 0}
  add_mem' {f g} hf hg ki hk := by
    change f ki + g ki = 0
    rw [hf ki hk, hg ki hk, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' c f hf ki hk := by
    change c • f ki = 0
    rw [hf ki hk, smul_zero]

/-- The element whose entry at `(n k, i)` is the entry of `g` at `(k, i)`, and `0` at the indices
with a first part that `n` does not divide. -/
def circleUniverseSpread (n : ℕ+) (g : CircleUniverse) : CircleUniverse :=
  .mk (fun ki => if ((n : ℕ) : ℤ) ∣ ki.1 then g (ki.1 / (n : ℕ), ki.2) else 0)
    ((g.finite_support.image fun ki : ℤ × ℕ => (((n : ℕ) : ℤ) * ki.1, ki.2)).subset
      fun ki h => by
        by_cases hk : ((n : ℕ) : ℤ) ∣ ki.1
        · have hd := hk
          obtain ⟨q, hq⟩ := hk
          refine (Set.mem_image _ _ _).2 ⟨(q, ki.2), ?_, Prod.ext hq.symm rfl⟩
          have h' : g (ki.1 / (n : ℕ), ki.2) ≠ 0 := by
            simpa only [Function.mem_support, if_pos hd] using h
          rwa [hq, Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr n.ne_zero)] at h'
        · exact absurd (if_neg hk) h)

/-- The entries at the indices `(n k, i)` identify `circleUniverseFixed n` with the whole space. -/
def circleUniverseFixedIso (n : ℕ+) : circleUniverseFixed n ≃ₗ[ℂ] CircleUniverse where
  toFun f := .mk (fun ki => f.1 (((n : ℕ) : ℤ) * ki.1, ki.2))
    (Set.Finite.preimage (f := fun ki : ℤ × ℕ => (((n : ℕ) : ℤ) * ki.1, ki.2))
      (fun a _ b _ h => by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (mul_left_cancel₀ (Int.natCast_ne_zero.mpr n.ne_zero) h.1) h.2)
      f.1.finite_support)
  map_add' _ _ := CircleUniverse.ext fun _ => rfl
  map_smul' _ _ := CircleUniverse.ext fun _ => rfl
  invFun g := ⟨circleUniverseSpread n g, fun _ hk => if_neg hk⟩
  left_inv f := Subtype.ext <| CircleUniverse.ext fun ki => by
    change (if _ then _ else 0) = f.1 ki
    by_cases h : ((n : ℕ) : ℤ) ∣ ki.1
    · obtain ⟨q, hq⟩ := h
      rw [if_pos ⟨q, hq⟩, hq, Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr n.ne_zero)]
      exact congrArg f.1 (Prod.ext hq.symm rfl)
    · rw [if_neg h, f.2 ki h]
  right_inv g := CircleUniverse.ext fun ki => by
    change (if _ then _ else 0) = g ki
    rw [if_pos (dvd_mul_right _ _), Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr n.ne_zero)]

end CircleUniverse

/-- The maps of orthogonal `G`-spectra that are stable equivalences if the action is forgotten. -/
def underlyingEquivalence (G : Type*) [Group G] : MorphismProperty (GSpectrum.{u} G) :=
  fun _ _ f => stableEquivalences ((Action.forget _ G).map f)

/-- A functor from the ∞-category `L` of genuine `G`-spectra to a localization of the orthogonal
`G`-spectra at the maps `underlyingEquivalence`; on orthogonal `G`-spectra it is the localization
map. -/
structure ForgetToBorel {G : Type*} [Group G] [Finite G] (L : GenuineSpectra.{u} G) where
  /-- The localization at the maps `underlyingEquivalence`. -/
  borel : SSet.NerveLocalization (GSpectrum.{u} G) (underlyingEquivalence G)
  /-- The functor. -/
  toFun : L.obj ⟶ borel.obj
  toFun_loc : SSet.NatEquiv (L.loc ≫ toFun) borel.loc

/-- The functor that sends an orthogonal `G`-spectrum to its fixed points under the subgroup `H`,
level by level. -/
def fixedPoints {G : Type*} [Group G] (H : Subgroup G) :
    GSpectrum.{u} G ⥤ OrthogonalSpectrum.{u} where
  obj X :=
    { X := fun n => {x : X.V.X n // ∀ h ∈ H, (X.ρ h).f n x = x}
      base := fun n => ⟨X.V.base n, fun h _ => (X.ρ h).f_base n⟩
      act := fun n A x => ⟨X.V.act n A x, fun h hh => by rw [(X.ρ h).f_act, x.2 h hh]⟩
      σ := fun n m k e x w => ⟨X.V.σ n m k e x w, fun h hh => by rw [(X.ρ h).f_σ, x.2 h hh]⟩
      act_one := fun n x => Subtype.ext (X.V.act_one n x)
      act_mul := fun n A B x => Subtype.ext (X.V.act_mul n A B x)
      act_base := fun n A => Subtype.ext (X.V.act_base n A)
      continuous_act := fun n => ((X.V.continuous_act n).comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      continuous_σ := fun n m k e => ((X.V.continuous_σ n m k e).comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).subtype_mk _
      σ_base := fun n m k e w => Subtype.ext (X.V.σ_base n m k e w)
      σ_infty := fun n m k e x => Subtype.ext (X.V.σ_infty n m k e x)
      σ_zero := fun n x => Subtype.ext (X.V.σ_zero n x)
      σ_assoc := fun n m p k l h₁ h₂ x a b => Subtype.ext (X.V.σ_assoc n m p k l h₁ h₂ x a b)
      σ_equivariant := fun n m k e A B C hC x w =>
        Subtype.ext (X.V.σ_equivariant n m k e A B C hC x w) }
  map {X Y} φ := ⟨fun n x => ⟨φ.hom.f n x.1, fun h hh => by
      have e := congrArg (fun ψ : X.V ⟶ Y.V => ψ.f n x.1) (φ.comm h)
      change φ.hom.f n ((X.ρ h).f n x.1) = (Y.ρ h).f n (φ.hom.f n x.1) at e
      rw [← e, x.2 h hh]⟩,
    fun n => ((φ.hom.continuous_f n).comp continuous_subtype_val).subtype_mk _,
    fun n => Subtype.ext (φ.hom.f_base n), fun n A x => Subtype.ext (φ.hom.f_act n A x.1),
    fun n m k e x w => Subtype.ext (φ.hom.f_σ n m k e x.1 w)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A functor from the ∞-category `L` of genuine `G`-spectra to the ∞-category `Sp` of spectra that
is given on the orthogonal `G`-spectra with the property `IsOmega` by their fixed points under `H`.
Every orthogonal `G`-spectrum has an equivalence to one with this property, and between these the
fixed points preserve equivalences. -/
structure GenuineFixedPoints {G : Type u} [Group G] [Finite G]
    (L : GenuineSpectra.{u} G) (Sp : SSet.NerveLocalization OrthogonalSpectrum.{u} stableEquivalences)
    (IsOmega : ObjectProperty (GSpectrum.{u} G)) (H : Subgroup G) where
  exists_equivalence_isOmega (X : GSpectrum.{u} G) :
    ∃ (Y : GSpectrum.{u} G) (f : X ⟶ Y), IsOmega Y ∧ genuineEquivalences G f
  fixedPoints_equivalence {X Y : GSpectrum.{u} G} (f : X ⟶ Y) :
    IsOmega X → IsOmega Y → genuineEquivalences G f → stableEquivalences ((fixedPoints H).map f)
  /-- The functor. -/
  toFun : L.obj ⟶ Sp.obj
  toFun_loc : SSet.NatEquiv (nerveMap IsOmega.ι ≫ L.loc ≫ toFun)
    (nerveMap (IsOmega.ι ⋙ fixedPoints H) ≫ Sp.loc)

end OrthogonalSpectrum
