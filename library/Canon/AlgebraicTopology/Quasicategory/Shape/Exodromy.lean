import Canon.AlgebraicTopology.FactorizationHomology.Sheaf
import Canon.AlgebraicTopology.Quasicategory.Shape.Singular
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.SetTheory.Ordinal.Rank
import Mathlib.Topology.Order.UpperLowerSetTopology

universe u v

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
  Topology Enriched.FunctorCategory
open Topology.WithUpperSet (toUpperSet ofUpperSet)

noncomputable section

namespace AlexandrovStratified

variable {A : Type v} [PartialOrder A] {X : Type u} [TopologicalSpace X]

/-- The rank of an `A`-stratified space, `A` with the ascending chain condition: the supremum of
`rk(a)` over the nonempty strata `X_a`, where `rk(a) = sup {rk(b) + 1 | b > a}` is the least
ordinal not of the form `rk(b)` with `b > a`. The empty space has rank `0`.
See more: Lurie, Higher Algebra, Remark A.5.17.
Catalogue: ht-def-rank-function-on-an-acc-poset-and-rank-of-a-stratified-space. -/
def rank [WellFoundedGT A] (s : C(X, WithUpperSet A)) : Ordinal.{v} :=
  ⨆ a : {a : A // ∃ x, ofUpperSet (s x) = a}, IsWellFounded.rank (α := A) (· > ·) a.1

/-- The open cone `C(Y) = * ⊔ Y × (0, ∞)`, with cone point `apex`.
See more: Lurie, Higher Algebra, Definition A.5.3.
Catalogue: ht-con-open-cone. -/
inductive OpenCone (Y : Type u) : Type u
  | apex : OpenCone Y
  | mk : Y × Set.Ioi (0 : ℝ) → OpenCone Y

/-- The topology of `C(Y)`: `U` is open iff `U ∩ Y × (0, ∞)` is open and, if `* ∈ U`,
`Y × (0, ε) ⊆ U` for some `ε > 0`.
See more: Lurie, Higher Algebra, Definition A.5.3.
Catalogue: ht-con-open-cone. -/
instance (Y : Type u) [TopologicalSpace Y] : TopologicalSpace (OpenCone Y) where
  IsOpen U := IsOpen (OpenCone.mk ⁻¹' U) ∧
    (.apex ∈ U → ∃ ε > (0 : ℝ), ∀ p : Y × Set.Ioi (0 : ℝ), (p.2 : ℝ) < ε → .mk p ∈ U)
  isOpen_univ := ⟨isOpen_univ, fun _ => ⟨1, one_pos, fun _ _ => trivial⟩⟩
  isOpen_inter U V hU hV := ⟨hU.1.inter hV.1, fun h => by
    obtain ⟨ε, hε, hU'⟩ := hU.2 h.1
    obtain ⟨δ, hδ, hV'⟩ := hV.2 h.2
    exact ⟨min ε δ, lt_min hε hδ, fun p hp =>
      ⟨hU' p (hp.trans_le (min_le_left _ _)), hV' p (hp.trans_le (min_le_right _ _))⟩⟩⟩
  isOpen_sUnion S hS := ⟨by rw [Set.preimage_sUnion]; exact isOpen_biUnion fun U hU => (hS U hU).1,
    fun ⟨U, hU, h⟩ => ((hS U hU).2 h).imp fun _ ⟨hε, h'⟩ => ⟨hε, fun p hp => ⟨U, hU, h' p hp⟩⟩⟩

/-- The stratification of `C(Y)` by `B^◁ = WithBot B` induced by `t : Y → B`: `*` lies in the new
least stratum `⊥` and `(y, r)` in the stratum of `y`.
See more: Lurie, Higher Algebra, Definition A.5.3.
Catalogue: ht-con-open-cone. -/
def OpenCone.strat {B : Type v} [PartialOrder B] {Y : Type u} [TopologicalSpace Y]
    (t : C(Y, WithUpperSet B)) : C(OpenCone Y, WithUpperSet (WithBot B)) where
  toFun
    | .apex => toUpperSet ⊥
    | .mk p => toUpperSet ((ofUpperSet (t p.1) : B) : WithBot B)
  continuous_toFun := continuous_def.2 fun V hV =>
    ⟨hV.preimage ((WithUpperSet.map ⟨((↑) : B → WithBot B), WithBot.coe_mono⟩).continuous.comp
      (t.continuous.comp continuous_fst)), fun h => ⟨1, one_pos, fun _ _ =>
        (show IsUpperSet V from hV) (WithUpperSet.toUpperSet_le_iff.2 bot_le) h⟩⟩

/-- The inclusion `A_{≥a} = (A_{>a})^◁ → A`, sending the cone stratum `⊥` to `a`.
See more: Lurie, Higher Algebra, Definition A.5.5.
Catalogue: ht-def-conically-stratified-space. -/
def coneIndex (a : A) : WithBot {b // a < b} →o A where
  toFun b := Option.elim b a Subtype.val
  monotone' := by
    rintro (_ | b) (_ | c) h
    exacts [le_rfl, c.2.le, absurd h (WithBot.not_coe_le_bot _), (WithBot.coe_le_coe.1 h : b ≤ c)]

/-- `X` is conically stratified at `x ∈ X_a`: there are an `A_{>a}`-stratified space `Y`, a
space `Z` and an open embedding `f : Z × C(Y) → X`, compatible with the stratifications over
`A`, whose image contains `x`, `Z × C(Y)` being stratified through `C(Y) → A_{≥a} ⊆ A`.
See more: Lurie, Higher Algebra, Definition A.5.5.
Catalogue: ht-def-conically-stratified-space. -/
def IsConicalAt (s : C(X, WithUpperSet A)) (x : X) : Prop :=
  ∃ (Y Z : Type u) (_ : TopologicalSpace Y) (_ : TopologicalSpace Z)
    (t : C(Y, WithUpperSet {b // ofUpperSet (s x) < b})) (f : Z × OpenCone Y → X),
    IsOpenEmbedding f ∧ x ∈ Set.range f ∧
      ∀ p, ofUpperSet (s (f p)) = coneIndex (ofUpperSet (s x)) (ofUpperSet (OpenCone.strat t p.2))

/-- `X` is conically stratified: it is conically stratified at every point.
See more: Lurie, Higher Algebra, Definition A.5.5.
Catalogue: ht-def-conically-stratified-space. -/
def IsConical (s : C(X, WithUpperSet A)) : Prop := ∀ x, IsConicalAt s x

end AlexandrovStratified

namespace TopCat.Presheaf

variable {X : TopCat.{u}} {A : Type v} [PartialOrder A]

/-- A sheaf of spaces `G` on `X` is locally constant: each point has an open neighbourhood `U`
with `G|_U ≃ π^* K`, `K` Kan, through a span `π^* K ← P → G|_U` of objectwise weak equivalences.
See more: Lurie, Higher Algebra, Definition A.5.2.
Catalogue: ht-def-constructible-sheaf-2. -/
def IsLocallyConstantSheaf (G : X.Presheaf SSet.{u}) : Prop :=
  IsHomotopySheaf G ∧ ∀ x : X, ∃ (U : Opens X) (_ : x ∈ U) (K : SSet.{u}) (_ : SSet.KanComplex K)
    (c : ConstantSheaf ((Opens.toTopCat X).obj U) K)
    (P : ((Opens.toTopCat X).obj U).Presheaf SSet.{u}) (p : P ⟶ c.sheaf)
    (q : P ⟶ U.isOpenEmbedding.isOpenMap.functor.op ⋙ G),
    ∀ V, SSet.IsWeakEquivalence (p.app V) ∧ SSet.IsWeakEquivalence (q.app V)

/-- The inclusion `i_a : X_a → X` of the stratum `X_a` of an `A`-stratification.
See more: Lurie, Higher Algebra, Definition A.5.2.
Catalogue: ht-def-constructible-sheaf-2. -/
def stratumInclusion (s : C(X, WithUpperSet A)) (a : A) :
    TopCat.of {x : X // ofUpperSet (s x) = a} ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- A sheaf `F ∈ Shv(X)` is `A`-constructible: for each `a ∈ A`, `F|X_a = i_a^* F` is a locally
constant sheaf `G` on `X_a`. Here `G ≃ i_a^* F` is witnessed by `ε : F' → i_{a*} G`, where
`F' → F` is a projectively cofibrant replacement (an objectwise trivial fibration), with every
`Map(G, H) → Map(F', i_{a*} H)` a weak equivalence.
See more: Lurie, Higher Algebra, Definition A.5.2.
Catalogue: ht-def-constructible-sheaf-2. -/
def IsConstructible (s : C(X, WithUpperSet A)) (F : X.Presheaf SSet.{u}) : Prop :=
  IsHomotopySheaf F ∧ ∀ a : A,
    ∃ (G : (TopCat.of {x : X // ofUpperSet (s x) = a}).Presheaf SSet.{u})
      (_ : IsLocallyConstantSheaf G) (F' : X.Presheaf SSet.{u}) (q : F' ⟶ F)
      (_ : IsProjectivelyCofibrant F')
      (_ : ∀ U, (MorphismProperty.monomorphisms SSet.{u}).rlp (q.app U))
      (ε : F' ⟶ (pushforward SSet.{u} (stratumInclusion s a)).obj G),
      ∀ H, IsHomotopySheaf H → SSet.IsWeakEquivalence
        (precompEnrichedHom SSet.{u} G H (Opens.map (stratumInclusion s a)).op ≫ (λ_ _).inv ≫
          homEquiv SSet.{u} ε ▷ _ ≫ enrichedComp SSet.{u} _ _ _)

end TopCat.Presheaf

namespace TopCat

variable (X : TopCat.{u})

/-- `ψ : S → Shv(X)`, `K ↦ Ψ_X(Sing(X) × K → Sing(X))`, i.e. `U ↦ θ(U, Sing(X) × K)`, which is
`Map(Sing(U), K)`; here `θ = SSet.overHom` and `Sing(U) → Sing(X)` is `TopCat.singOver X U`. It is
defined for every simplicial set `K`; Lurie's `ψ` is its restriction to Kan complexes.
See more: Lurie, Higher Algebra, Example A.4.18.
Catalogue: ht-con-the-functor-s-shv-x-sending-k-to-u-map-sing-u-k-and-the-loca. -/
def singularShapeSheaf : SSet.{u} ⥤ X.Presheaf SSet.{u} :=
  Over.star (toSSet.obj X) ⋙ SSet.overHom.flip ⋙ (Functor.whiskeringLeft _ _ _).obj (singOver X).op

/-- The unit `id_S → π_* ∘ ψ` of `ψ`, `π_*` being evaluation at `X`: the map
`K → ψ(K)(X) = Map(Sing(X), K)` sends `k ∈ K_n` to the constant map `Δⁿ × Sing(X) → Δⁿ → K`, as a
map over `Sing(X)` into `Sing(X) × K`.
See more: Lurie, Higher Algebra, Example A.4.18.
Catalogue: ht-con-the-functor-s-shv-x-sending-k-to-u-map-sing-u-k-and-the-loca. -/
def singularShapeUnit : 𝟭 SSet.{u} ⟶ singularShapeSheaf X ⋙ (evaluation _ _).obj (op ⊤) where
  app K :=
    { app n := ↾fun k => (Over.forgetAdjStar (toSSet.obj X)).homEquiv _ K
        (fst _ _ ≫ SSet.yonedaEquiv.symm k)
      naturality m n f := by
        ext k
        change (Over.forgetAdjStar _).homEquiv _ K (fst _ _ ≫ SSet.yonedaEquiv.symm (K.map f k)) =
          (SSet.overTensorMap (SSet.stdSimplex.map f.unop)).app _ ≫
            (Over.forgetAdjStar _).homEquiv _ K (fst _ _ ≫ SSet.yonedaEquiv.symm k)
        rw [← Adjunction.homEquiv_naturality_left]
        congr 1
        exact (congrArg (fst _ _ ≫ ·) (SSet.yonedaEquiv_symm_naturality_left f.unop k)).symm.trans
          (whiskerRight_fst_assoc _ _ _).symm }
  naturality K L g := by
    refine NatTrans.ext (funext fun n => ?_)
    ext k
    dsimp [singularShapeSheaf, SSet.overHom]
    refine Eq.trans ?_ (Adjunction.homEquiv_naturality_right _ _ _)
    exact congrArg _ ((congrArg (fst _ _ ≫ ·) (SSet.yonedaEquiv_symm_comp k g).symm).trans
      (Category.assoc _ _ _).symm)

end TopCat

/-- The last vertex `max {i | tᵢ ≠ 0}` of the support of a point `t` of `|Δⁿ|`.
See more: Lurie, Higher Algebra, Remark A.6.3.
Catalogue: ht-con-canonical-map-from-the-nerve-of-a-poset-to-its-singular-comp. -/
def stdSimplex.lastSupportVertex {n : ℕ} (t : stdSimplex ℝ (Fin (n + 1))) : Fin (n + 1) :=
  (Finset.univ.filter fun i => t.1 i ≠ 0).max' (by
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := t.1)
      (by rw [t.2.2]; exact one_ne_zero)
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩)

namespace SSet

open _root_.stdSimplex (lastSupportVertex)

variable (A : Type u) [PartialOrder A]

/-- The canonical map `N(A) → Sing(A)`, `A` with the topology of upward-closed sets: the simplex
`a₀ ≤ ⋯ ≤ aₙ` goes to `σ : |Δⁿ| → A`, `σ(t₀, …, tᵢ, 0, …, 0) = aᵢ` whenever `tᵢ > 0`.
See more: Lurie, Higher Algebra, Remark A.6.3.
Catalogue: ht-con-canonical-map-from-the-nerve-of-a-poset-to-its-singular-comp. -/
def nerveToSingWithUpperSet : nerve A ⟶ TopCat.toSSet.obj (TopCat.of (WithUpperSet A)) where
  app n := ↾fun (a : ComposableArrows A n.unop.len) => (TopCat.toSSetObjEquiv _ n).symm
    (⟨fun t => toUpperSet (a.obj (lastSupportVertex t)), continuous_def.2 fun V hV => by
      have hV' : IsUpperSet V := hV
      have e : (fun t => toUpperSet (a.obj (lastSupportVertex t))) ⁻¹' V =
          ⋃ j : {j // toUpperSet (a.obj j) ∈ V}, {t : _root_.stdSimplex ℝ _ | t.1 j.1 ≠ 0} := by
        ext t
        simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq]
        exact ⟨fun h => ⟨⟨_, h⟩, (Finset.mem_filter.1 (Finset.max'_mem _ _ :
            lastSupportVertex t ∈ Finset.univ.filter fun i => t.1 i ≠ 0)).2⟩,
          fun ⟨j, hj⟩ => hV' (Functor.monotone a (Finset.le_max'
            (Finset.univ.filter fun i => t.1 i ≠ 0) j.1
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩))) j.2⟩
      rw [e]
      exact isOpen_iUnion fun j =>
        isOpen_ne.preimage ((continuous_apply j.1).comp continuous_subtype_val)⟩ :
      C(_root_.stdSimplex ℝ (Fin (n.unop.len + 1)), WithUpperSet A))
  naturality m n g := ConcreteCategory.hom_ext _ _ fun a => by
    have key (t : _root_.stdSimplex ℝ (Fin (n.unop.len + 1))) :
        lastSupportVertex (_root_.stdSimplex.map g.unop.toOrderHom t) =
          g.unop.toOrderHom (lastSupportVertex t) := by
      have hs : ∀ j, (_root_.stdSimplex.map g.unop.toOrderHom t).1 j =
          ∑ k ∈ Finset.univ.filter (g.unop.toOrderHom · = j), t.1 k := fun j => by
        show FunOnFinite.linearMap ℝ ℝ g.unop.toOrderHom t.1 j = _
        rw [FunOnFinite.linearMap_apply_apply]
      have hl := (Finset.mem_filter.1 (Finset.max'_mem _ _ :
        lastSupportVertex t ∈ Finset.univ.filter fun i => t.1 i ≠ 0)).2
      refine le_antisymm (Finset.max'_le _ _ _ fun j hj => ?_) (Finset.le_max' _ _ ?_)
      · obtain ⟨k, hk, hk0⟩ := Finset.exists_ne_zero_of_sum_ne_zero
          ((hs j).symm.trans_ne (Finset.mem_filter.1 hj).2)
        rw [← (Finset.mem_filter.1 hk).2]
        exact g.unop.toOrderHom.monotone (Finset.le_max' (Finset.univ.filter fun i => t.1 i ≠ 0) k
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, hk0⟩))
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hs _).trans_ne (Finset.sum_pos'
          (s := Finset.univ.filter (g.unop.toOrderHom · = g.unop.toOrderHom (lastSupportVertex t)))
          (fun k _ => t.2.1 k) ⟨lastSupportVertex t, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩,
            lt_of_le_of_ne (t.2.1 _) (Ne.symm hl)⟩).ne'⟩
    apply (TopCat.toSSetObjEquiv _ n).injective
    ext t
    exact congrArg (fun i => toUpperSet (a.obj i)) (key t).symm

end SSet
