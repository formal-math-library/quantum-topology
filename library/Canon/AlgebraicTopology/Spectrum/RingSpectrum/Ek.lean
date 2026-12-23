import Canon.AlgebraicTopology.Quasicategory.Algebra.LeftModule
import Canon.AlgebraicTopology.Quasicategory.Operad.Algebra
import Canon.AlgebraicTopology.Quasicategory.Operad.ModuleCategory
import Canon.AlgebraicTopology.Quasicategory.Presentable.TensorProduct
import Canon.AlgebraicTopology.Quasicategory.Stable
import Canon.AlgebraicTopology.Quasicategory.Stable.Spectrum
import Canon.AlgebraicTopology.Spectrum.RingSpectrum.Stabilization
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex.MulStruct
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# `E_k`-ring spectra

A tower of little cubes ∞-operads has levels `E_0 ⟶ E_1 ⟶ E_2 ⟶ ⋯`, and the commutative ∞-operad is
its level `∞`. The `E_k`-ring spectra are the algebras over the level `k` in the ∞-category of
spectra with the smash product. The file also defines their underlying spectra and their left and
right modules.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial

noncomputable section

namespace SSet

/-- A *tower of little cubes ∞-operads* `E_0 ⟶ E_1 ⟶ E_2 ⟶ ⋯`. The level `k` is an ∞-operad which
is equivalent, over the nerve of pointed finite sets, to the ∞-operad of little `k`-cubes, and these
equivalences carry the maps of the tower to the stabilisation maps, the products with the interval
`(-1, 1)`. Each level has exactly one vertex over `⟨1⟩`.

The level `1` comes with a trivial fibration to the associative ∞-operad, which sends a family of
intervals to its order from left to right, and with a section of this fibration.

See more: lurie-ha p.762
See more: lurie-ha p.759
Convention: the levels are models of the operads of little cubes, given with equivalences to them, and not these operads themselves. -/
structure LittleCubesTower where
  /-- The ∞-operad `E_k` of the level `k`. -/
  operad : ℕ → SSet.{u}
  /-- The structure map of `E_k` to the nerve of pointed finite sets. -/
  proj : ∀ k, operad k ⟶ finPointedNerve.{u}
  isInfinityOperad : ∀ k, IsInfinityOperad (proj k)
  /-- The only vertex of `E_k` over `⟨1⟩`. -/
  colour : ∀ k, (operad k) _⦋0⦌
  colour_over : ∀ k, (proj k).app _ (colour k) = finStarVertex 1
  colour_unique : ∀ k x, (proj k).app _ x = finStarVertex 1 → x = colour k
  /-- The operations of `E_0` have at most one input. -/
  operad_zero_arity : ∀ e, IsMultimorphism (proj 0) e →
    (proj 0).app _ ((operad 0).δ 1 e) = finStarVertex 0 ∨
      (proj 0).app _ ((operad 0).δ 1 e) = finStarVertex 1
  /-- The map `E_{k'} ⟶ E_k` of the tower, for `k' ≤ k`. -/
  incl : ∀ {k' k : ℕ}, k' ≤ k → (operad k' ⟶ operad k)
  incl_proj : ∀ {k' k : ℕ} (h : k' ≤ k), incl h ≫ proj k = proj k'
  incl_inert : ∀ {k' k : ℕ} (h : k' ≤ k) e, IsInertOver (proj k') e →
    IsInertOver (proj k) ((incl h).app _ e)
  incl_refl : ∀ k, incl (le_refl k) = 𝟙 _
  incl_trans : ∀ {k'' k' k : ℕ} (h₁ : k'' ≤ k') (h₂ : k' ≤ k),
    incl h₁ ≫ incl h₂ = incl (h₁.trans h₂)
  /-- The map from `E_k` to the ∞-operad of little `k`-cubes. -/
  toCubes : ∀ k, operad k ⟶ uliftFunctor.{u, 0}.obj (InfinityCat.LittleCubesOperad k)
  /-- The map to the little cubes lies over the nerve of pointed finite sets. -/
  toCubes_proj : ∀ k (e : (operad k) _⦋1⦌) {m n : ℕ} (f : InfinityCat.CubeFam.Hom k m n),
    (toCubes k).app _ e = ULift.up (InfinityCat.LittleCubesOperad.edge f) →
    (proj k).app _ e = finStarEdge (FinPointed.ofPartial f.index)
  isCategoricalEquivalence_toCubes : ∀ k, IsCategoricalEquivalence (toCubes k)
  /-- The map `E_k ⟶ E_{k+1}` of the tower is the stabilisation map of the little cubes. -/
  incl_toCubes : ∀ k, incl (Nat.le_succ k) ≫ toCubes (k + 1) =
    toCubes k ≫ ComplementaryLemmas.LittleCubes.stabilization k
  /-- The map from `E_1` to the associative ∞-operad. -/
  toAss : operad 1 ⟶ assNerve.{u}
  toAss_proj : toAss ≫ assProj = proj 1
  toAss_trivialFibration : trivialFibrations toAss
  /-- The map to the associative ∞-operad lists the intervals in one interval from left to right. -/
  toAss_order : ∀ (e : (operad 1) _⦋1⦌) {m n : ℕ} (f : InfinityCat.CubeFam.Hom 1 m n),
    (toCubes 1).app _ e = ULift.up (InfinityCat.LittleCubesOperad.edge f) →
    ∃ α : Ass.Hom m n, toAss.app _ e = assEdge α ∧ ∀ i i' j c c', f.1 i = Sum.inr ⟨j, c⟩ →
      f.1 i' = Sum.inr ⟨j, c'⟩ → c.shift 0 < c'.shift 0 → [i, i'].Sublist (α.fibre j)
  /-- A section of the trivial fibration from `E_1` to the associative ∞-operad. -/
  assSection : assNerve.{u} ⟶ operad 1
  assSection_toAss : assSection ≫ toAss = 𝟙 _
  assSection_proj : assSection ≫ proj 1 = assProj
  assSection_inert : ∀ e, IsInertOver assProj e → IsInertOver (proj 1) (assSection.app _ e)

/-- The ∞-operad `E_k` for `0 ≤ k ≤ ∞`: the level `k` of the tower if `k` is finite, and the nerve
of pointed finite sets for `k = ∞`. -/
def LittleCubesTower.ekOperad (T : LittleCubesTower.{u}) (k : ℕ∞) : SSet.{u} :=
  @ENat.recTopCoe (fun _ => SSet.{u}) finPointedNerve.{u} T.operad k

/-- The structure map of `E_k` to the nerve of pointed finite sets, for `0 ≤ k ≤ ∞`. -/
def LittleCubesTower.ekProj (T : LittleCubesTower) (k : ℕ∞) : T.ekOperad k ⟶ finPointedNerve.{u} :=
  @ENat.recTopCoe (fun k => T.ekOperad k ⟶ finPointedNerve.{u}) (𝟙 _) T.proj k

/-- The maps from `E_{k'}` to `E_k` over the nerve of pointed finite sets that preserve inert edges.
-/
abbrev LittleCubesTower.OperadMap (T : LittleCubesTower.{u}) (k' k : ℕ∞) : Type u :=
  {g : T.ekOperad k' ⟶ T.ekOperad k // g ≫ T.ekProj k = T.ekProj k' ∧
    ∀ e, IsInertOver (T.ekProj k') e → IsInertOver (T.ekProj k) (g.app _ e)}

/-- The map from `E_{k'}` to `E_k` for `k' ≤ k`: the map of the tower if `k` is finite, and the
structure map of `E_{k'}` for `k = ∞`. -/
def LittleCubesTower.ekMap (T : LittleCubesTower) {k' k : ℕ∞} (h : k' ≤ k) : T.OperadMap k' k :=
  @ENat.recTopCoe (fun k => ∀ k' : ℕ∞, k' ≤ k → T.OperadMap k' k)
    (fun k' _ => ⟨T.ekProj k', Category.comp_id _, fun _ he =>
      ⟨he.1, (show IsCocartesianEdge (𝟙 finPointedNerve.{u}) _ from fun _ _ τ _ sq =>
        ⟨⟨{ l := τ
            fac_left := by simpa only [Category.comp_id] using sq.w.symm
            fac_right := by simp only [Category.comp_id] }⟩⟩)⟩⟩)
    (fun n k' => @ENat.recTopCoe (fun k' => k' ≤ n → T.OperadMap k' n)
      (fun h => (ENat.natCast_ne_top n (top_le_iff.1 h)).elim)
      (fun m h => ⟨T.incl (ENat.natCast_le_natCast.1 h), T.incl_proj _, T.incl_inert _⟩) k') k k' h

/-- Spectra with a smash product: a stable symmetric monoidal ∞-category whose underlying ∞-category
is equivalent to that of spectra, whose tensor product preserves small colimits in each variable,
and whose unit goes to the sphere spectrum. -/
structure SmashProductSpectra where
  /-- The total space of the symmetric monoidal ∞-category. -/
  tensorCat : SSet.{u + 1}
  /-- The map of the total space to the nerve of pointed finite sets. -/
  proj : tensorCat ⟶ finPointedNerve.{u + 1}
  isStablySymmetricMonoidal : IsStablySymmetricMonoidal proj
  /-- The equivalence from the underlying ∞-category to the ∞-category of spectra. -/
  toSpectra : underlyingCategory proj ⟶ infinityCategoryOfSpectra.{u}
  isCategoricalEquivalence : IsCategoricalEquivalence toSpectra
  preservesColimitsSeparately :
    ∃ F : TensorFunctor proj, PreservesSmallColimitsSeparately.{u} F.tensor
  [quasicategory_spaces : infinityCategoryOfSpaces.{u}.Quasicategory]
  [quasicategory_pointedSpaces : infinityCategoryOfPointedSpaces.{u}.Quasicategory]
  [quasicategory_spectra : infinityCategoryOfSpectra.{u}.Quasicategory]
  /-- The functor `+ : S ⟶ S_*`. -/
  pointedPlus : (⟨infinityCategoryOfSpaces.{u}, quasicategory_spaces⟩ : QCat.{u + 1}) ⟶
    ⟨infinityCategoryOfPointedSpaces, quasicategory_pointedSpaces⟩
  /-- `+` is left adjoint to forgetting the point. -/
  pointedObjects : Bicategory.Adjunction pointedPlus
    (ObjectProperty.homMk (pointedObjectCategory.forget infinityCategoryOfSpaces.{u}))
  /-- The suspension spectrum functor and its right adjoint, the evaluation at `(0, 0)`. -/
  suspensionSpectrum : SuspensionSpectrumAdjunction infinityCategoryOfPointedSpaces.{u} 0
  /-- The space that serves as the point. -/
  pt : infinityCategoryOfSpaces.{u} _⦋0⦌
  isHomTerminal_pt : IsHomTerminal _ pt
  unit_sphere : ∃ (x : (underlyingCategory proj) _⦋0⦌) (e : tensorCat _⦋1⦌),
    proj.app _ (tensorCat.δ 1 e) = finStarVertex 0 ∧
      tensorCat.δ 0 e = (pullback.fst proj (const (X := Δ[0]) (finStarVertex 1))).app _ x ∧
      IsCocartesianEdge proj e ∧
      VertexIso _ (toSpectra.app _ x)
        (sphereSpectrum pointedObjects suspensionSpectrum isHomTerminal_pt)

/-- Restriction along a map `g` from `A'` to `A` over `S` that preserves marked edges, from the maps
`A ⟶ C` over `S` that preserve marked edges to the maps `A' ⟶ C` of this kind. -/
def edgePreservingFunctors.restrict {A A' C S : SSet.{u}} {f : A ⟶ S} {f' : A' ⟶ S}
    {IA : A _⦋1⦌ → Prop} {IA' : A' _⦋1⦌ → Prop} {IC : C _⦋1⦌ → Prop} (q : C ⟶ S) (g : A' ⟶ A)
    (hg : g ≫ f = f') (hi : ∀ e, IA' e → IA (g.app _ e)) :
    (edgePreservingFunctors f q IA IC : SSet.{u}) ⟶
      (edgePreservingFunctors f' q IA' IC : SSet.{u}) :=
  let r : relativeFunctorSpace f q ⟶ relativeFunctorSpace f' q :=
      pullback.lift (pullback.fst _ _ ≫ (pre g).app C) (pullback.snd _ _) (by
        have key : curry (fst A Δ[0] ≫ f) ≫ (pre g).app S = curry (fst A' Δ[0] ≫ f') :=
          uncurry_injective (by rw [uncurry_pre_app, uncurry_curry, uncurry_curry,
            whiskerRight_fst_assoc, hg])
        rw [Category.assoc, ← (pre g).naturality q, ← Category.assoc, pullback.condition,
          Category.assoc, const_comp, ← yonedaEquiv_comp, key])
  Subcomplex.lift ((edgePreservingFunctors f q IA IC).ι ≫ r) (by
    refine le_sSup ?_
    simp only [Set.mem_ofPred_eq]
    rintro _ ⟨v, rfl⟩ e he
    have hv := v.2
    simp only [edgePreservingFunctors, Subcomplex.largestWith,
      Subfunctor.sSup_obj, Set.sSup_eq_sUnion, Set.mem_sUnion] at hv
    obtain ⟨_, ⟨B, hB, rfl⟩, hvB⟩ := hv
    have hhom : relativeFunctorSpace.toHom (r.app _ v.1) = g ≫ relativeFunctorSpace.toHom v.1 := by
      have hy : ∀ {X Y : SSet.{u}} (F : X ⟶ Y) (x : X _⦋0⦌),
          yonedaEquiv.symm (F.app _ x) = yonedaEquiv.symm x ≫ F := fun F x => by
        rw [Equiv.symm_apply_eq, yonedaEquiv_comp, Equiv.apply_symm_apply]
      simp only [relativeFunctorSpace.toHom, r, homOfVertex, hy, Category.assoc, pullback.lift_fst]
      rw [← Category.assoc (yonedaEquiv.symm _) (pullback.fst _ _), uncurry_pre_app,
        ← Category.assoc, show lift (𝟙 A') (stdSimplex.isTerminalObj₀.from A') ≫ g ▷ Δ[0] =
          g ≫ lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A) from
          CartesianMonoidalCategory.hom_ext _ _ (by
            simp only [lift_whiskerRight, Category.id_comp, lift_fst, comp_lift,
              Category.comp_id, IsTerminal.comp_from])
            (stdSimplex.isTerminalObj₀.hom_ext _ _),
        Category.assoc]
    change IC ((relativeFunctorSpace.toHom (r.app _ v.1)).app _ e)
    rw [hhom]
    exact hB _ hvB _ (hi e he))

variable (T : LittleCubesTower.{u + 1}) (Sp : SmashProductSpectra.{u})

/-- The ∞-category of `E_k`-ring spectra: the algebras over `E_k` in spectra with the smash product.
-/
abbrev ekRings (k : ℕ∞) : SSet.{u + 1} :=
  operadAlgebras (T.ekProj k) Sp.proj

/-- The functor that views an `E_k`-ring spectrum as an `E_{k'}`-ring spectrum, for `k' ≤ k`. -/
def ekRings.forget {k' k : ℕ∞} (h : k' ≤ k) : ekRings T Sp k ⟶ ekRings T Sp k' :=
  edgePreservingFunctors.restrict Sp.proj (T.ekMap h).1 (T.ekMap h).2.1 (T.ekMap h).2.2

/-- The functor that views an algebra over `E_1` as an associative algebra, by restriction along the
section of the map from `E_1` to the associative ∞-operad. -/
def LittleCubesTower.assocAlgebra {C : SSet.{u + 1}} (q : C ⟶ finPointedNerve.{u + 1}) :
    (operadAlgebras (T.proj 1) q : SSet.{u + 1}) ⟶ (operadAlgebras assProj q : SSet.{u + 1}) :=
  edgePreservingFunctors.restrict q T.assSection T.assSection_proj T.assSection_inert

/-- The ∞-category of left modules over the `E_1`-algebra `A`, viewed as an associative algebra. -/
abbrev LittleCubesTower.leftModules {C : SSet.{u + 1}} (q : C ⟶ finPointedNerve.{u + 1})
    (A : (operadAlgebras (T.proj 1) q : SSet.{u + 1}) _⦋0⦌) : SSet.{u + 1} :=
  fiber ((operadAlgebras lmProj q).ι ≫ pullback.fst _ _ ≫ (pre assToLM).app C)
    (yonedaEquiv (curry (fst assNerve.{u + 1} Δ[0] ≫
      relativeFunctorSpace.toHom ((T.assocAlgebra q).app _ A).1)))

/-- The space `K 0` has no homotopy in positive degrees, and each of `K 1`, `K 2`, … has at most one
path component. -/
def IsDiscreteLevels (K : ℤ → SSet.{u}) : Prop :=
  (∀ (n : ℕ) (x : (K 0) _⦋0⦌) (f : SSet.PtSimplex (K 0) (n + 1) x),
    Nonempty (SSet.PtSimplex.RelStruct f .const 0)) ∧ ∀ m : ℕ, Subsingleton (π₀ (K (m + 1)))

/-- The spectrum that underlies an `E_k`-ring spectrum: its value at the only vertex of `E_k` over
`⟨1⟩`. -/
def ekRings.underlyingSpectrum {k : ℕ∞} (R : (ekRings T Sp k) _⦋0⦌) :
    infinityCategoryOfSpectra.{u} _⦋0⦌ :=
  yonedaEquiv (pullback.lift (yonedaEquiv.symm ((relativeFunctorSpace.toHom R.1).app _
      (@ENat.recTopCoe (fun k => (T.ekOperad k) _⦋0⦌) (finStarVertex 1) T.colour k)))
    (𝟙 Δ[0]) (by
      have hc := congrArg (fun φ => yonedaEquiv.symm R.1 ≫ φ) (pullback.condition
        (f := (ihom (T.ekOperad k)).map Sp.proj) (g := const (X := Δ[0])
          (yonedaEquiv (curry (fst (T.ekOperad k) Δ[0] ≫ T.ekProj k)))))
      simp only [← Category.assoc, SSet.yonedaEquiv_symm_comp, comp_const] at hc
      have hR : relativeFunctorSpace.toHom R.1 ≫ Sp.proj = T.ekProj k := by
        rw [relativeFunctorSpace.toHom, homOfVertex, Category.assoc, ← uncurry_natural_right,
          SSet.yonedaEquiv_symm_comp, hc, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply,
          uncurry_curry, lift_fst_assoc, Category.id_comp]
      rw [Category.id_comp, ← yonedaEquiv_symm_comp, Category.assoc, hR, yonedaEquiv_symm_comp,
        ← SSet.yonedaEquiv_symm_zero]
      congr 1
      clear hc hR
      induction k using ENat.recTopCoe
      · rfl
      · exact T.colour_over _) ≫ Sp.toSpectra)

/-- The homotopy groups of the underlying spectrum vanish outside degree `0`, in terms of its
levels. -/
def ekRings.IsDiscrete {k : ℕ∞} (R : (ekRings T Sp k) _⦋0⦌) : Prop :=
  IsDiscreteLevels fun i => ((show kanComplexNerve.{u} _⦋0⦌ from
    (stabilizationEval infinityCategoryOfPointedSpaces.{u} i ≫
      pointedObjectCategory.forget infinityCategoryOfSpaces.{u}).app _
        (ekRings.underlyingSpectrum T Sp R)).obj ⟨⟨0⟩⟩).obj

/-- The ∞-category of right modules over the `E_1`-algebra `A`, viewed as an associative algebra. -/
abbrev LittleCubesTower.rightModules {C : SSet.{u + 1}} (q : C ⟶ finPointedNerve.{u + 1})
    (A : (operadAlgebras (T.proj 1) q : SSet.{u + 1}) _⦋0⦌) : SSet.{u + 1} :=
  operadRightModules (𝟙 finPointedNerve.{u + 1}) (lmToAss ≫ T.assSection ≫ T.proj 1) q
    (relativeFunctorSpace.toHom ((T.assocAlgebra q).app _ A).1)

/-- The ∞-category of modules over the `E_∞`-ring spectrum `A`. -/
abbrev ekRings.modules (A : (ekRings T Sp ⊤) _⦋0⦌) : SSet.{u + 1} :=
  operadModules (𝟙 finPointedNerve.{u + 1}) (finStarVertex 1) Sp.proj
    (relativeFunctorSpace.toHom A.1)

end SSet
