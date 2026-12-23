import Canon.AlgebraicTopology.Spectrum.Equivariant.HomotopyGroups
import Canon.Lemmas.Brouwer.OnePoint
import Canon.Lemmas.Spectrum.LoopMapBijective
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Module.Span
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Dimension.RankNullity

noncomputable section

open CategoryTheory Topology
open OnePoint unitInterval

namespace CoordinateFree
namespace GPrespectrum

universe w u v v'

variable {G : Type w} [Group G] [TopologicalSpace G]
variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
variable {𝒰 : GUniverse G U}
variable {A : Type v'} [TopologicalSpace A]
variable {X : GPrespectrum.{w, u, v} 𝒰}
variable {Z : GPrespectrum.{w, u, v'} 𝒰}
variable {H : Subgroup G} {T : 𝒰.indexingSet}
variable {B : Set A} {a : G → A → A}

/-- Two representatives are homotopic exactly when their underlying maps are joined by a homotopy
whose every stage is based, sends `B` to the base point and is `H`-equivariant. -/
theorem StableRep.homot_iff_nonempty_homotopyWith
    {L : 𝒰.indexingSet} (φ ψ : X.StableRep H T B a L) :
    φ.Homot ψ ↔
      Nonempty (ContinuousMap.HomotopyWith φ.toFun ψ.toFun fun m =>
        (∀ s, m (∞, s) = X.base L) ∧
          (∀ ξ, ∀ s ∈ B, m (ξ, s) = X.base L) ∧
          ∀ γ ∈ H, ∀ (ξ η : ↥(L.1 ⊓ T.1ᗮ)) s, (η : U) = 𝒰.act γ ξ →
            m (.some η, a γ s) = X.act L γ (m (.some ξ, s))) := by
  constructor
  · rintro ⟨K, h₀, h₁, hpt, hsub, hequi⟩
    -- the end stage is only prescribed at finite points; at `∞` both sides are the base point
    have h₁' : ∀ z, K (1, z) = ψ.toFun z := by
      rintro ⟨ξ, s⟩
      induction ξ using OnePoint.rec with
      | infty => exact (hpt 1 s).trans (ψ.map_infty s).symm
      | coe η => exact h₁ η s
    exact ⟨⟨⟨K, h₀, h₁'⟩, fun t => ⟨hpt t, hsub t, hequi t⟩⟩⟩
  · rintro ⟨K⟩
    have stage := K.prop'
    exact ⟨K.toContinuousMap, K.map_zero_left, fun ξ s => K.map_one_left _,
      fun t s => (stage t).1 s, fun t ξ s hs => (stage t).2.1 ξ s hs,
      fun t γ hγ ξ η s hη => (stage t).2.2 γ hγ ξ η s hη⟩

/-- If two representatives at the same level are homotopic, the second stabilises to the first. -/
theorem StableRep.Homot.stabilizes
    {L : 𝒰.indexingSet} {φ ψ : X.StableRep H T B a L} (hφψ : φ.Homot ψ) :
    ψ.Stabilizes φ := by
  obtain ⟨K, h₀, h₁, hpt, hsub, hequi⟩ := hφψ
  refine ⟨le_rfl, K, h₀, ?_, hpt, hsub, hequi⟩
  intro ξ s η ζ hξ
  -- `ζ` lies in `L ∩ Lᗮ`, hence vanishes
  have key : inner ℝ (ζ : U) (ζ : U) = 0 :=
    Submodule.inner_right_of_mem_orthogonal ζ.2.1 ζ.2.2
  have hζ : (ζ : U) = 0 := (inner_self_eq_zero (𝕜 := ℝ)).1 key
  have hξη : (ξ : U) = η := by rw [hξ, hζ, add_zero]
  have e₁ : ζ = 0 := Subtype.ext hζ
  have e₂ : ξ = η := Subtype.ext hξη
  subst e₁
  subst e₂
  exact (h₁ _ s).trans (X.structureMap_self L _).symm

/-- The homotopy relation between representatives at a fixed level is symmetric. -/
theorem StableRep.Homot.symm
    {L : 𝒰.indexingSet} {φ ψ : X.StableRep H T B a L} (hφψ : φ.Homot ψ) :
    ψ.Homot φ := by
  obtain ⟨K⟩ := (StableRep.homot_iff_nonempty_homotopyWith φ ψ).1 hφψ
  exact (StableRep.homot_iff_nonempty_homotopyWith ψ φ).2 ⟨K.symm⟩

/-- The homotopy relation between representatives at a fixed level is transitive. -/
theorem StableRep.Homot.trans
    {L : 𝒰.indexingSet} {φ ψ χ : X.StableRep H T B a L}
    (hφψ : φ.Homot ψ) (hψχ : ψ.Homot χ) :
    φ.Homot χ := by
  obtain ⟨K⟩ := (StableRep.homot_iff_nonempty_homotopyWith φ ψ).1 hφψ
  obtain ⟨K'⟩ := (StableRep.homot_iff_nonempty_homotopyWith ψ χ).1 hψχ
  exact (StableRep.homot_iff_nonempty_homotopyWith φ χ).2 ⟨K.trans K'⟩

/-- Equality of stable classes, made explicit: `φ` and `φ'` define the same class precisely when
they become homotopic after stabilising both to some indexing space containing their levels. So
the stable classes form the colimit of the homotopy classes of representatives over the indexing
spaces. -/
theorem StableRep.cls_eq_cls_iff
    {L L' : 𝒰.indexingSet}
    (φ : X.StableRep H T B a L) (φ' : X.StableRep H T B a L') :
    φ.cls = φ'.cls ↔
      ∃ (M : 𝒰.indexingSet) (i : L.1 ≤ M.1) (i' : L'.1 ≤ M.1),
        (φ.stab i).Homot (φ'.stab i') := by
  constructor
  · intro e
    -- being homotopic at a common level contains the equivalence relation that is generated
    have joined : ∀ p q : Σ M, X.StableRep H T B a M,
        Relation.EqvGen (fun k k' : Σ M, X.StableRep H T B a M => k.2.Stabilizes k'.2) p q →
        ∃ (M : 𝒰.indexingSet) (i : p.1.1 ≤ M.1) (i' : q.1.1 ≤ M.1),
          (p.2.stab i).Homot (q.2.stab i') := by
      intro p q hpq
      induction hpq with
      | refl p =>
        refine ⟨p.1, le_rfl, le_rfl, ?_⟩
        exact StableRep.Homot.refl _
      | rel p q hs =>
        obtain ⟨i, hom⟩ := hs.homot
        refine ⟨q.1, i, le_rfl, ?_⟩
        rw [StableRep.stab_self]
        exact hom.symm
      | symm p q _ ih =>
        obtain ⟨M, i, i', hom⟩ := ih
        exact ⟨M, i', i, hom.symm⟩
      | trans p q r _ _ ihpq ihqr =>
        obtain ⟨M₁, ip, iq, hom₁⟩ := ihpq
        obtain ⟨M₂, iq', ir, hom₂⟩ := ihqr
        have j₁ : M₁.1 ≤ (indexSup M₁ M₂).1 := le_sup_left
        have j₂ : M₂.1 ≤ (indexSup M₁ M₂).1 := le_sup_right
        have l₁ := StableRep.stab_homot j₁ hom₁
        have l₂ := StableRep.stab_homot j₂ hom₂
        rw [StableRep.stab_stab, StableRep.stab_stab] at l₁ l₂
        exact ⟨indexSup M₁ M₂, ip.trans j₁, ir.trans j₂, l₁.trans l₂⟩
    exact joined ⟨L, φ⟩ ⟨L', φ'⟩ (Quot.eqvGen_exact e)
  · rintro ⟨M, i, i', hom⟩
    exact (φ.cls_stab i).symm.trans (hom.cls_eq.trans (φ'.cls_stab i'))

variable (X H T B a) in
/-- For a level `L ⊇ T`, the representative `S^{L-T} ∧ A → X_L` that is constant at the
base point.
See more: Schwede, Global homotopy theory, p. 240, prose (in the proof of Proposition 3.1.25).
Catalogue: ht-def-equivariant-stable-homotopy-classes-of-maps-indexed-by-a-spa. -/
def StableRep.const
    (L : 𝒰.indexingSet) (hL : T.1 ≤ L.1) :
    X.StableRep H T B a L where
  le := hL
  toFun := .const _ (X.base L)
  map_infty _ := rfl
  map_base _ _ _ := rfl
  map_act γ _ _ _ _ _ := (X.act_base L γ).symm

/-- The sum `L + M` of two indexing spaces in `s(U)` is again in `s(U)`.
See more: Schwede, Global homotopy theory, p. 240, prose (in the proof of Proposition 3.1.25).
Catalogue: ht-def-equivariant-stable-homotopy-classes-of-maps-indexed-by-a-spa. -/
def supIndex (L M : 𝒰.indexingSet) :
    𝒰.indexingSet :=
  ⟨L.1 ⊔ M.1,
    by have := L.2.1; have := M.2.1; infer_instance,
    fun γ x hx => by
      obtain ⟨l, hl, m, hm, rfl⟩ := Submodule.mem_sup.1 hx
      rw [map_add]
      exact Submodule.add_mem_sup (L.2.2 γ l hl) (M.2.2 γ m hm)⟩

/-- For levels `L ⊆ M`, the constant representatives at `L` and at `M` have the same class, since
levels are identified in the colimit.
See more: Schwede, Global homotopy theory, p. 240, prose (in the proof of Proposition 3.1.25).
Catalogue: ht-def-equivariant-stable-homotopy-classes-of-maps-indexed-by-a-spa. -/
theorem StableRep.const_cls_eq
    {L M : 𝒰.indexingSet} (hL : T.1 ≤ L.1) (hLM : L.1 ≤ M.1) :
    (StableRep.const X H T B a L hL).cls =
      (StableRep.const X H T B a M (hL.trans hLM)).cls := by
  refine Quot.sound ⟨hLM, .const _ (X.base M), fun _ => rfl, ?_, fun _ _ => rfl,
    fun _ _ _ _ => rfl, ?_⟩
  · exact fun _ _ _ _ _ => (X.structureMap_base L M hLM _).symm
  · exact fun _ γ _ _ _ _ _ => (X.act_base M γ).symm

/-- Constant representatives are preserved by stabilisation. -/
theorem StableRep.stab_const
    {L M : 𝒰.indexingSet} (hL : T.1 ≤ L.1) (hLM : L.1 ≤ M.1) :
    (StableRep.const X H T B a L hL).stab hLM =
      StableRep.const X H T B a M (hL.trans hLM) := by
  refine StableRep.ext (ContinuousMap.ext ?_)
  rintro ⟨ξ, s⟩
  induction ξ using OnePoint.rec with
  | infty => exact ((StableRep.const X H T B a L hL).stab hLM).map_infty s
  | coe ξ =>
    set d := stabSplit hL hLM ξ
    have hd : (ξ : U) = d.1 + d.2 := (congrArg Subtype.val (stabJoin_split hL hLM ξ)).symm
    rw [StableRep.stab_apply hLM _ ξ d.1 d.2 hd]
    exact X.structureMap_base L M hLM _

/-- Description of the stable classes as a colimit over the indexing spaces: the classes of two
representatives coincide if and only if the representatives become homotopic once stabilised to a
suitable common indexing space. -/
theorem StableClasses.cls_eq_cls_iff
    {L L' : 𝒰.indexingSet}
    (φ : X.StableRep H T B a L) (φ' : X.StableRep H T B a L') :
    (φ.cls : X.StableClasses H T B a) = φ'.cls ↔
      ∃ (M : 𝒰.indexingSet) (i : L.1 ≤ M.1) (i' : L'.1 ≤ M.1),
        (φ.stab i).Homot (φ'.stab i') :=
  StableRep.cls_eq_cls_iff φ φ'

/-- The class of a representative is that of the constant maps if and only if the representative
becomes homotopic to the constant one after some stabilisation. -/
theorem StableClasses.cls_eq_const_iff
    {L L' : 𝒰.indexingSet}
    (φ : X.StableRep H T B a L) (hL' : T.1 ≤ L'.1) :
    (φ.cls : X.StableClasses H T B a) = (StableRep.const X H T B a L' hL').cls ↔
      ∃ (M : 𝒰.indexingSet) (i : L.1 ≤ M.1),
        (φ.stab i).Homot (StableRep.const X H T B a M (φ.le.trans i)) := by
  constructor
  · intro e
    obtain ⟨M, i, i', hom⟩ := (StableRep.cls_eq_cls_iff _ _).1 e
    rw [StableRep.stab_const] at hom
    exact ⟨M, i, hom⟩
  · rintro ⟨M, i, hom⟩
    -- compare the constant classes at `M` and `L'` through the level `M + L'`
    have j : M.1 ≤ (supIndex M L').1 := le_sup_left
    have j' : L'.1 ≤ (supIndex M L').1 := le_sup_right
    have c₁ := StableRep.const_cls_eq (X := X) (H := H) (B := B) (a := a) (φ.le.trans i) j
    have c₂ := StableRep.const_cls_eq (X := X) (H := H) (B := B) (a := a) hL' j'
    exact (φ.cls_stab i).symm.trans (hom.cls_eq.trans (c₁.trans c₂.symm))

/-- When all the spaces `X_W` are points, `π^H(A/B; sh_T X)` has no two distinct elements.
See more: Schwede, Global homotopy theory, p. 240, prose (in the proof of Proposition 3.1.25).
Catalogue: ht-def-equivariant-stable-homotopy-classes-of-maps-indexed-by-a-spa. -/
theorem StableClasses.subsingleton
    (pts : ∀ L, Subsingleton (X.space L)) : Subsingleton (X.StableClasses H T B a) := by
  have step : ∀ (L M : 𝒰.indexingSet) (φ : X.StableRep H T B a L) (ψ : X.StableRep H T B a M),
      L.1 ≤ M.1 → φ.cls = ψ.cls := by
    intro L M φ ψ i
    have eq' : ∀ x y : X.space M, x = y := fun x y => @Subsingleton.elim _ (pts M) x y
    exact Quot.sound ⟨i, .const _ (X.base M), fun _ => eq' _ _, fun _ _ _ _ _ => eq' _ _,
      fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => eq' _ _⟩
  refine ⟨fun c₁ c₂ => ?_⟩
  induction c₁ using Quot.ind with
  | mk p =>
    induction c₂ using Quot.ind with
    | mk q =>
      have j : p.1.1 ≤ (supIndex p.1 q.1).1 := le_sup_left
      have j' : q.1.1 ≤ (supIndex p.1 q.1).1 := le_sup_right
      have mid : X.StableRep H T B a (supIndex p.1 q.1) :=
        StableRep.const X H T B a (supIndex p.1 q.1) (p.2.le.trans j)
      exact (step _ _ p.2 mid j).trans (step _ _ q.2 mid j').symm

/-- For the trivial `G`-spectrum, the `A`-graded group `π^G(A; *)` has no two distinct elements.
See more: Schwede, Global homotopy theory, p. 240, prose (in the proof of Proposition 3.1.25).
Catalogue: ht-def-equivariant-stable-homotopy-classes-of-maps-indexed-by-a-spa. -/
theorem indexedClasses_subsingleton
    (pts : ∀ L, Subsingleton (X.space L)) (s₀ : A) : Subsingleton (X.indexedClasses s₀ a) :=
  StableClasses.subsingleton pts

/-- Maps of `G`-prespectra act on classes by postcomposition, `f_*[g] = [f_W ∘ g]`; in particular
the identity map induces the identity.
See more: Schwede, Global homotopy theory, p. 240, prose (in the proof of Proposition 3.1.25).
Catalogue: ht-def-equivariant-stable-homotopy-classes-of-maps-indexed-by-a-spa. -/
theorem StableClasses.map_id
    (κ : X.StableClasses H T B a) :
    StableClasses.map (𝟙 X) κ = κ := by
  induction κ using Quot.ind
  rfl

/-- Composites act on classes as composites: `(p ≫ q)_* = q_* ∘ p_*`.
See more: Schwede, Global homotopy theory, p. 240, prose (in the proof of Proposition 3.1.25).
Catalogue: ht-def-equivariant-stable-homotopy-classes-of-maps-indexed-by-a-spa. -/
theorem StableClasses.map_comp
    {X₁ X₂ : GPrespectrum.{w, u, v} 𝒰} (p : X ⟶ X₁) (q : X₁ ⟶ X₂)
    (κ : X.StableClasses H T B a) :
    StableClasses.map (p ≫ q) κ =
      StableClasses.map q (StableClasses.map p κ) := by
  induction κ using Quot.ind
  rfl

/-- The sphere `S⁰ = OnePoint (Fin 0 → ℝ)` carries the discrete topology: each of its two points
is open.
See more: Schwede, Global homotopy theory, p. 240, prose (in the proof of Proposition 3.1.25).
Catalogue: ht-def-equivariant-stable-homotopy-classes-of-maps-indexed-by-a-spa. -/
instance : DiscreteTopology (OnePoint (Fin 0 → ℝ)) := by
  refine discreteTopology_iff_isOpen_singleton.2 fun z => ?_
  induction z using OnePoint.rec with
  | infty =>
    refine (OnePoint.isOpen_iff_of_mem (Set.mem_singleton _)).2 ⟨?_, ?_⟩
    · exact isClosed_compl_iff.2 (isOpen_discrete _)
    · exact (Set.toFinite _).isCompact
  | coe x =>
    have hx := OnePoint.isOpen_image_coe.2 (isOpen_discrete ({x} : Set (Fin 0 → ℝ)))
    rwa [Set.image_singleton] at hx

/-- The map on `P × S⁰` that is `φ` on the copy of `P` over the finite point of `S⁰` and
constant at `q₀` on the copy over `∞`.
See more: Schwede, Global homotopy theory, p. 240, prose (in the proof of Proposition 3.1.25).
Catalogue: ht-def-equivariant-stable-homotopy-classes-of-maps-indexed-by-a-spa. -/
def sZeroExt {P Q : Type*}
    [TopologicalSpace P] [TopologicalSpace Q] (φ : C(P, Q)) (q₀ : Q) :
    C(P × OnePoint (Fin 0 → ℝ), Q) :=
  ⟨fun z => z.2.elim q₀ fun _ => φ z.1, continuous_prod_of_discrete_right.2 fun t => by
    induction t using OnePoint.rec with
    | infty => exact continuous_const
    | coe _ => exact φ.continuous⟩

/-- Turns a representative `S^L ∧ S⁰ → X_L` of `π^G(S⁰; X)` into one on the frame
`(0, 0)`, by restricting to the finite point of `S⁰`.
See more: Schwede, Global homotopy theory, p. 240, prose (in the proof of Proposition 3.1.25).
Catalogue: ht-def-equivariant-stable-homotopy-classes-of-maps-indexed-by-a-spa. -/
def StableRep.sZeroFwd
    {L : 𝒰.indexingSet}
    (φ : X.StableRep ⊤ botIndex {(∞ : OnePoint (Fin 0 → ℝ))} (fun _ z => z) L) :
    X.StableRep ⊤ botIndex
      {x : Fin 0 → OnePoint ℝ | ∃ j, x j = ∞} (fun _ x => x) L where
  le := φ.le
  toFun := φ.toFun.comp ⟨fun z => (z.1, ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))), by fun_prop⟩
  map_infty _ := φ.map_infty _
  map_base _ _ := by
    rintro ⟨i, -⟩
    exact i.elim0
  map_act γ hγ ξ η _ hη := φ.map_act γ hγ ξ η ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)) hη

/-- Turns a representative on the frame `(0, 0)` back into one of `π^G(S⁰; X)`, by sending
the base point of `S⁰` to the base point of `X_L`.
See more: Schwede, Global homotopy theory, p. 240, prose (in the proof of Proposition 3.1.25).
Catalogue: ht-def-equivariant-stable-homotopy-classes-of-maps-indexed-by-a-spa. -/
def StableRep.sZeroBwd
    {L : 𝒰.indexingSet}
    (φ : X.StableRep ⊤ botIndex
      {x : Fin 0 → OnePoint ℝ | ∃ j, x j = ∞} (fun _ x => x) L) :
    X.StableRep ⊤ botIndex {(∞ : OnePoint (Fin 0 → ℝ))} (fun _ z => z) L where
  le := φ.le
  toFun := sZeroExt
    (φ.toFun.comp ⟨fun ξ => (ξ, Fin.elim0), continuous_id.prodMk continuous_const⟩) (X.base L)
  map_infty z := by
    induction z using OnePoint.rec with
    | infty => rfl
    | coe _ => exact φ.map_infty _
  map_base ξ z hz := by
    obtain rfl := Set.mem_singleton_iff.1 hz
    rfl
  map_act γ hγ ξ η z hη := by
    induction z using OnePoint.rec with
    | infty => exact (X.act_base L γ).symm
    | coe _ => exact φ.map_act γ hγ ξ η _ hη

/-- Evaluating at the non-base point `0` of `S⁰` is a bijection `π^G(S⁰; X) ≃ π^G_0(X)`,
that is, `[f] ↦ [f(-, 0)]`.
See more: Schwede, Global homotopy theory, p. 240, prose (in the proof of Proposition 3.1.25).
Catalogue: ht-def-equivariant-stable-homotopy-classes-of-maps-indexed-by-a-spa. -/
def sZeroEquiv :
    X.indexedClasses (∞ : OnePoint (Fin 0 → ℝ)) (fun _ z => z) ≃
      X.homotopyGroup ⊤ botIndex 0 := by
  refine ⟨Quot.map (fun ρ => ⟨ρ.1, ρ.2.sZeroFwd⟩) ?_,
    Quot.map (fun ρ => ⟨ρ.1, ρ.2.sZeroBwd⟩) ?_, fun κ => ?_, fun κ => ?_⟩
  · -- restrict the homotopy to the point `0` of `S⁰`
    rintro ρ ρ' ⟨i, K, h₀, h₁, hpt, -, hequi⟩
    refine ⟨i, K.comp ⟨fun y => (y.1, (y.2.1, ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)))),
      by fun_prop⟩, fun _ => h₀ _, fun ξ _ => h₁ ξ _, fun t _ => hpt t _, ?_, ?_⟩
    · exact fun _ _ _ ⟨j, _⟩ => j.elim0
    · exact fun t γ hγ ξ η _ hη => hequi t γ hγ ξ η _ hη
  · -- extend the homotopy by the base point over `∞ ∈ S⁰`
    rintro ρ ρ' ⟨i, K, h₀, h₁, hpt, -, hequi⟩
    refine ⟨i, (sZeroExt (K.comp ⟨fun y => (y.1, (y.2, Fin.elim0)),
        continuous_fst.prodMk (continuous_snd.prodMk continuous_const)⟩) (X.base ρ'.1)).comp
        ⟨fun y => ((y.1, y.2.1), y.2.2),
          (continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd⟩,
      fun ⟨ξ, z⟩ => ?_, fun ξ z η ζ hξ => ?_, fun t z => ?_, fun t ξ z hz => ?_,
      fun t γ hγ ξ η z hη => ?_⟩
    · induction z using OnePoint.rec with
      | infty => rfl
      | coe _ => exact h₀ _
    · induction z using OnePoint.rec with
      | infty => exact (X.structureMap_base ρ.1 ρ'.1 i _).symm
      | coe _ => exact h₁ ξ _ η ζ hξ
    · induction z using OnePoint.rec with
      | infty => rfl
      | coe _ => exact hpt t _
    · obtain rfl := Set.mem_singleton_iff.1 hz
      rfl
    · induction z using OnePoint.rec with
      | infty => exact (X.act_base ρ'.1 γ).symm
      | coe _ => exact hequi t γ hγ ξ η _ hη
  · induction κ using Quot.ind with
    | mk ρ =>
      obtain ⟨L, φ⟩ := ρ
      have back : φ.sZeroFwd.sZeroBwd = φ := by
        refine StableRep.ext (ContinuousMap.ext ?_)
        rintro ⟨ξ, z⟩
        induction z using OnePoint.rec with
        | infty => exact (φ.map_base ξ ∞ rfl).symm
        | coe y =>
          have hy : y = 0 := Subsingleton.elim _ _
          subst hy
          rfl
      exact congrArg StableRep.cls back
  · induction κ using Quot.ind with
    | mk ρ =>
      obtain ⟨L, φ⟩ := ρ
      have back : φ.sZeroBwd.sZeroFwd = φ := by
        refine StableRep.ext (ContinuousMap.ext ?_)
        rintro ⟨ξ, y⟩
        have hy : y = Fin.elim0 := Subsingleton.elim _ _
        subst hy
        rfl
      exact congrArg StableRep.cls back

/-- `π^G(S⁰; X) ≅ π^G_0(X)`: since `S⁰ = pt₊`, classes out of `S⁰` correspond to classes
on the frame `(0, 0)` through `[f] ↦ [f(-, 0)]`.
See more: Schwede, Global homotopy theory, p. 240, prose (in the proof of Proposition 3.1.25).
Catalogue: ht-def-equivariant-stable-homotopy-classes-of-maps-indexed-by-a-spa. -/
theorem indexedClasses_sZero_equiv : Nonempty
    (X.indexedClasses (∞ : OnePoint (Fin 0 → ℝ)) (fun _ z => z) ≃
      X.homotopyGroup ⊤ botIndex 0) :=
  ⟨sZeroEquiv⟩

section Naturality

variable {E E₁ E₂ : Type*} [TopologicalSpace E₁] [TopologicalSpace E₂]
variable {B₁ : Set E₁} {b₁ : G → E₁ → E₁}
variable {B₂ : Set E₂} {b₂ : G → E₂ → E₂}

/-- Stabilising a representative commutes with pulling it back along a map of pairs.
See more: Schwede, Global homotopy theory, p. 240, prose (in the proof of Proposition 3.1.25).
Catalogue: ht-def-equivariant-stable-homotopy-classes-of-maps-indexed-by-a-spa. -/
theorem StableRep.comap_stab
    (p : C(E₁, A)) (hp : ∀ x ∈ B₁, p x ∈ B)
    (hpa : ∀ γ ∈ H, ∀ x, p (b₁ γ x) = a γ (p x))
    {L M : 𝒰.indexingSet} (i : L.1 ≤ M.1) (φ : X.StableRep H T B a L) :
    (φ.stab i).comap p hp hpa = (φ.comap p hp hpa).stab i := by
  refine StableRep.ext (ContinuousMap.ext ?_)
  rintro ⟨ξ, s⟩
  induction ξ using OnePoint.rec <;> rfl

/-- The identity of `(A, B)` pulls every class back to itself. -/
theorem StableClasses.comap_id
    (κ : X.StableClasses H T B a) :
    StableClasses.comap (B' := B) (a := a) (a' := a)
      (ContinuousMap.id A) (fun _ hs => hs) (fun _ _ _ => rfl) κ = κ := by
  induction κ using Quot.ind
  rfl

/-- Pulling back along `p` and then along `q` is pulling back along `p ∘ q`. -/
theorem StableClasses.comap_comp
    (p : C(E₁, A)) (q : C(E₂, E₁))
    (hp : ∀ x ∈ B₁, p x ∈ B) (hq : ∀ x ∈ B₂, q x ∈ B₁)
    (hpa : ∀ γ ∈ H, ∀ x, p (b₁ γ x) = a γ (p x))
    (hqa : ∀ γ ∈ H, ∀ x, q (b₂ γ x) = b₁ γ (q x))
    (κ : X.StableClasses H T B a) :
    StableClasses.comap q hq hqa (StableClasses.comap p hp hpa κ) =
      StableClasses.comap (p.comp q) (fun x hx => hp _ (hq x hx))
        (fun γ hγ x => (congrArg p (hqa γ hγ x)).trans (hpa γ hγ (q x))) κ := by
  induction κ using Quot.ind
  rfl

/-- Stabilising a representative commutes with composing it with a map of `G`-prespectra. -/
theorem StableRep.map_stab
    {X' : GPrespectrum.{w, u, v} 𝒰} (p : X ⟶ X')
    {L M : 𝒰.indexingSet} (i : L.1 ≤ M.1) (φ : X.StableRep H T B a L) :
    (φ.stab i).map p = (φ.map p).stab i := by
  refine StableRep.ext (ContinuousMap.ext ?_)
  rintro ⟨ξ, s⟩
  induction ξ using OnePoint.rec with
  | infty => exact (((φ.stab i).map p).map_infty s).trans (((φ.map p).stab i).map_infty s).symm
  | coe _ => exact p.toHom.map_structureMap L M i _

end Naturality

/-- A `G`-spectrum all of whose spaces are points is `G`-stably contractible.
See more: Schwede, Global homotopy theory, §3.5, unnumbered, p. 338, prose.
Catalogue: ht-def-g-stably-contractible-orthogonal-g-spectrum. -/
theorem isStablyContractible_of_subsingleton
    (pts : ∀ L, Subsingleton (X.space L)) : X.IsStablyContractible :=
  fun _ _ _ _ _ => StableClasses.subsingleton pts

/-- `G`-stable contractibility passes to retracts: if `s ≫ r = 𝟙 P` and `Q` is `G`-stably
contractible, so is `P`, because `π^H_k(P)` is then a retract of `π^H_k(Q)`.
See more: Schwede, Global homotopy theory, §3.5, unnumbered, p. 338, prose.
Catalogue: ht-def-g-stably-contractible-orthogonal-g-spectrum. -/
theorem IsStablyContractible.of_retract
    {P Q : GPrespectrum.{w, u, v} 𝒰} (s : P ⟶ Q) (r : Q ⟶ P)
    (hsr : s ≫ r = 𝟙 P) (hQ : Q.IsStablyContractible) :
    P.IsStablyContractible := by
  intro K hK S hS k
  refine ⟨fun κ κ' => ?_⟩
  have hκ := StableClasses.map_comp s r κ
  have hκ' := StableClasses.map_comp s r κ'
  rw [hsr, StableClasses.map_id] at hκ hκ'
  -- the two classes already agree in `Q`
  have mid : StableClasses.map s κ = StableClasses.map s κ' :=
    @Subsingleton.elim _ (hQ K hK S hS k) _ _
  exact hκ.trans ((congrArg (StableClasses.map r) mid).trans hκ'.symm)

open Classical in
/-- The structure map of `zeroBond` from level `L` to level `M`: it is the identity if `L = M` and
the constant map to the base point if not. -/
def zeroBondMap
    (L M : 𝒰.indexingSet) :
    C(ULift.{v} Bool × OnePoint ↥(M.1 ⊓ L.1ᗮ), ULift.{v} Bool) where
  toFun z := if L.1 = M.1 then z.2.elim ⟨false⟩ (fun _ => z.1) else ⟨false⟩
  continuous_toFun := by
    by_cases e : L.1 = M.1
    · -- for `L = M` the source is a finite discrete space
      have pt : Subsingleton ↥(M.1 ⊓ L.1ᗮ) := by
        rw [e, Submodule.inf_orthogonal_eq_bot]
        infer_instance
      have fin : Finite ↥(M.1 ⊓ L.1ᗮ) := Finite.of_subsingleton
      have fin' : Finite (OnePoint ↥(M.1 ⊓ L.1ᗮ)) := inferInstanceAs (Finite (Option _))
      refine continuous_of_discreteTopology
    · simp only [if_neg e]
      exact continuous_const

variable (𝒰) in
/-- The prespectrum with `S⁰` at every level, on which `G` acts trivially and whose bonding maps
between different levels are null. -/
def zeroBond :
    GPrespectrum.{w, u, v} 𝒰 where
  space _ := ULift.{v} Bool
  base _ := ⟨false⟩
  structureMap L M _ := zeroBondMap L M
  structureMap_base L M _ ζ := by
    simp only [ContinuousMap.coe_mk, zeroBondMap]
    induction ζ using OnePoint.rec <;> split_ifs <;> rfl
  structureMap_infty L M _ z := by
    simp only [ContinuousMap.coe_mk, zeroBondMap]
    split_ifs <;> rfl
  structureMap_self L z := by simp [zeroBondMap]
  structureMap_trans L M N hLM hMN z ξ η := by
    simp only [OnePoint.elim_some, ContinuousMap.coe_mk, zeroBondMap]
    by_cases e : L.1 = M.1
    · rw [if_pos e, e]
    · have e' : ¬ L.1 = N.1 := fun q => e (hLM.antisymm (hMN.trans_eq q.symm))
      rw [if_neg e, if_neg e']
      split_ifs <;> rfl
  act _ _ z := z
  continuous_act _ := continuous_snd
  act_one _ _ := rfl
  act_mul _ _ _ _ := rfl
  act_base _ _ := rfl
  structureMap_act _ _ _ _ _ _ _ _ := rfl

/-- No indexing space is maximal: the universe contains a nonzero fixed vector orthogonal to any
given one, and adjoining its span gives a strictly larger indexing space. -/
theorem exists_indexingSet_lt
    (L : 𝒰.indexingSet) : ∃ M : 𝒰.indexingSet, L.1 < M.1 := by
  obtain ⟨y, yfix, yout⟩ : ∃ y : U, (∀ γ, 𝒰.act γ y = y) ∧ y ∉ L.1 := by
    obtain ⟨p, hp, pfix⟩ := 𝒰.exists_fixed
    have line : ∀ γ, ∀ x ∈ (ℝ ∙ p), 𝒰.act γ x ∈ (ℝ ∙ p) := by
      intro γ x hx
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx
      rw [_root_.map_smul, pfix]
      exact hx
    obtain ⟨f, hf, perp⟩ := 𝒰.exists_copy (ℝ ∙ p) L.1 inferInstance L.2.1 line
    have mem : p ∈ (ℝ ∙ p) := Submodule.mem_span_singleton_self p
    refine ⟨f ⟨p, mem⟩, fun γ => (hf γ ⟨p, mem⟩ ⟨p, mem⟩ (pfix γ).symm).symm, fun h => hp ?_⟩
    have hn : ‖(⟨p, mem⟩ : ↥(ℝ ∙ p))‖ = 0 :=
      (f.norm_map _).symm.trans (norm_eq_zero.2 (inner_self_eq_zero.1 (perp ⟨p, mem⟩ _ h)))
    exact norm_eq_zero.1 hn
  have stable : ∀ γ, ∀ x ∈ L.1 ⊔ (ℝ ∙ y), 𝒰.act γ x ∈ L.1 ⊔ (ℝ ∙ y) := by
    intro γ x hx
    obtain ⟨l, hl, m, hm, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hm
    rw [map_add, _root_.map_smul, yfix]
    exact Submodule.add_mem_sup (L.2.2 γ l hl) hm
  have := L.2.1
  refine ⟨⟨L.1 ⊔ (ℝ ∙ y), inferInstance, stable⟩, left_lt_sup.2 fun h => yout ?_⟩
  exact h (Submodule.mem_span_singleton_self y)

/-- The prespectrum `zeroBond` is `G`-stably contractible although none of its spaces is a point:
a null bond kills each class as soon as it is moved to a larger level. -/
theorem zeroBond_isStablyContractible : (zeroBond.{w, u, v} 𝒰).IsStablyContractible ∧
    ∀ L, Nontrivial ((zeroBond.{w, u, v} 𝒰).space L) := by
  constructor
  swap
  · exact fun _ => inferInstanceAs (Nontrivial (ULift.{v} Bool))
  intro K _ S _ k
  -- a representative below `M` has the class of the constant one at `M`
  have dies : ∀ {L M : 𝒰.indexingSet} (φ : (zeroBond.{w, u, v} 𝒰).StableRep K S
      {x : Fin k → OnePoint ℝ | ∃ j, x j = ∞} (fun _ x => x) L) (hlt : L.1 < M.1),
      φ.cls = (StableRep.const _ K S _ _ M (φ.le.trans hlt.le)).cls := by
    intro L M φ hlt
    refine Quot.sound ⟨hlt.le, .const _ ⟨false⟩, fun _ => rfl, ?_, fun _ _ => rfl,
      fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩
    exact fun _ _ _ _ _ => (if_neg hlt.ne).symm
  refine ⟨fun κ κ' => ?_⟩
  induction κ using Quot.ind with
  | mk ρ =>
    induction κ' using Quot.ind with
    | mk ρ' =>
      obtain ⟨M, hM⟩ := exists_indexingSet_lt (supIndex ρ.1 ρ'.1)
      have lt₁ : ρ.1.1 < M.1 := le_sup_left.trans_lt hM
      have lt₂ : ρ'.1.1 < M.1 := le_sup_right.trans_lt hM
      exact (dies ρ.2 lt₁).trans (dies ρ'.2 lt₂).symm

section GroupLaw

end GroupLaw

end CoordinateFree.GPrespectrum


open CategoryTheory Topology
open OnePoint unitInterval
open CoordinateFree CoordinateFree.GPrespectrum

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Equivariant.HomotopyGroups

universe w₁ u₁

section Smash

variable {X Y Z : Type*}
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Extends `m : X × Y → Z` to a map `OnePoint X × OnePoint Y → OnePoint Z` whose value is `∞` as
soon as one of the two coordinates is `∞`. -/
def smashExt
    (m : X × Y → Z) (z : OnePoint X × OnePoint Y) : OnePoint Z :=
  z.1.elim ∞ fun x => z.2.elim ∞ fun y => (m (x, y) : OnePoint Z)

omit [TopologicalSpace Z] [TopologicalSpace Y] [TopologicalSpace X] in
/-- If the first coordinate is `∞`, then `smashExt` takes the value `∞`. -/
@[simp]
theorem smashExt_infty_left
    (m : X × Y → Z) (t : OnePoint Y) : smashExt m (∞, t) = ∞ :=
  rfl

omit [TopologicalSpace Z] [TopologicalSpace Y] [TopologicalSpace X] in
/-- If the second coordinate is `∞` and the first is finite, `smashExt` takes the value `∞`. -/
@[simp]
theorem smashExt_infty_right
    (m : X × Y → Z) (s : X) : smashExt m (.some s, ∞) = ∞ :=
  rfl

omit [TopologicalSpace Z] [TopologicalSpace Y] [TopologicalSpace X] in
/-- On pairs of finite points `smashExt m` restricts to `m`. -/
@[simp]
theorem smashExt_coe
    (m : X × Y → Z) (s : X) (t : Y) :
    smashExt m (.some s, .some t) = .some (m (s, t)) :=
  rfl

/-- Let `m` be continuous, and suppose that the preimage of each closed compact set is contained in
a product of two closed compact sets. Then `smashExt m` is continuous. -/
theorem continuous_smashExt
    {m : X × Y → Z} (hm : Continuous m)
    (proper : ∀ D : Set Z, IsClosed D → IsCompact D →
      ∃ (A : Set X) (B : Set Y), IsClosed A ∧ IsCompact A ∧
        IsClosed B ∧ IsCompact B ∧ m ⁻¹' D ⊆ A ×ˢ B) :
    Continuous (smashExt m) := by
  -- a neighbourhood of `∞` is hit as soon as one coordinate is close to `∞`
  have box : ∀ V : Set (OnePoint Z), IsOpen V → ∞ ∈ V →
      ∃ (O : Set (OnePoint X)) (P : Set (OnePoint Y)), IsOpen O ∧ IsOpen P ∧ ∞ ∈ O ∧ ∞ ∈ P ∧
        ∀ s t, s ∈ O ∨ t ∈ P → smashExt m (s, t) ∈ V := by
    intro V hV top
    obtain ⟨D, ⟨closed, compact⟩, sub⟩ := hasBasis_nhds_infty.mem_iff.1 (hV.mem_nhds top)
    obtain ⟨A, B, clA, cpA, clB, cpB, cover⟩ := proper D closed compact
    refine ⟨(OnePoint.some '' A)ᶜ, (OnePoint.some '' B)ᶜ, isOpen_compl_image_coe.2 ⟨clA, cpA⟩,
      isOpen_compl_image_coe.2 ⟨clB, cpB⟩, infty_notMem_image_coe, infty_notMem_image_coe, ?_⟩
    intro ξ ζ far
    induction ξ using OnePoint.rec with
    | infty => exact top
    | coe x =>
      induction ζ using OnePoint.rec with
      | infty => exact top
      | coe y =>
        refine sub (Or.inl ⟨m (x, y), fun bad => ?_, rfl⟩)
        have both := cover bad
        rcases far with far | far
        · exact far ⟨x, both.1, rfl⟩
        · exact far ⟨y, both.2, rfl⟩
  refine continuous_def.2 fun V hV => isOpen_iff_mem_nhds.2 ?_
  rintro ⟨ξ, ζ⟩ mem
  induction ξ using OnePoint.rec with
  | infty =>
    obtain ⟨O, P, hO, -, inO, -, into⟩ := box V hV mem
    exact Filter.mem_of_superset (prod_mem_nhds (hO.mem_nhds inO) Filter.univ_mem)
      fun z hz => into z.1 z.2 (Or.inl hz.1)
  | coe x =>
    induction ζ using OnePoint.rec with
    | infty =>
      obtain ⟨O, P, -, hP, -, inP, into⟩ := box V hV mem
      exact Filter.mem_of_superset (prod_mem_nhds Filter.univ_mem (hP.mem_nhds inP))
        fun z hz => into z.1 z.2 (Or.inr hz.2)
    | coe y =>
      have near : m ⁻¹' (OnePoint.some ⁻¹' V) ∈ 𝓝 (x, y) :=
        ((hV.preimage continuous_coe).preimage hm).mem_nhds mem
      rw [nhds_prod_eq, nhds_coe_eq, nhds_coe_eq, Filter.prod_map_map_eq, ← nhds_prod_eq]
      exact Filter.mem_map.2 (Filter.mem_of_superset near fun _ h => h)

end Smash

section Sphere

variable {G : Type w₁} [Group G]
variable [TopologicalSpace G] {U : Type u₁}
variable [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- Each of two orthogonal vectors is at most as long as their sum. -/
theorem norm_le_of_inner_eq_zero
    {p q : U} (orth : inner ℝ p q = 0) : ‖p‖ ≤ ‖p + q‖ ∧ ‖q‖ ≤ ‖p + q‖ := by
  have pyth := norm_add_sq_eq_norm_sq_add_norm_sq_real orth
  have pos := norm_nonneg (p + q)
  constructor
  · refine (mul_self_le_mul_self_iff (norm_nonneg p) pos).2 ?_
    rw [pyth]
    exact le_add_of_nonneg_right (mul_self_nonneg _)
  · refine (mul_self_le_mul_self_iff (norm_nonneg q) pos).2 ?_
    rw [pyth]
    exact le_add_of_nonneg_left (mul_self_nonneg _)

/-- For `P ⊆ Q`, the map `P × (Q - P) → Q` that adds the two components. -/
def sumMap
    (P Q : Submodule ℝ U) (hPQ : P ≤ Q) :
    ↥P × ↥(Q ⊓ Pᗮ) → ↥Q :=
  fun x => ⟨x.1 + x.2, add_mem (hPQ x.1.2) x.2.2.1⟩

/-- The addition map `sumMap` is continuous. -/
theorem continuous_sumMap
    (P Q : Submodule ℝ U) (hPQ : P ≤ Q) : Continuous (sumMap P Q hPQ) := by
  refine Continuous.subtype_mk ?_ _
  refine Continuous.add ?_ ?_
  · exact continuous_subtype_val.comp continuous_fst
  · exact continuous_subtype_val.comp continuous_snd

/-- A compact set has its preimage under `sumMap` inside a product of two closed balls. -/
theorem sumMap_proper
    (P Q : Submodule ℝ U) [FiniteDimensional ℝ Q] (hPQ : P ≤ Q)
    (D : Set ↥Q) (hD : IsCompact D) :
    ∃ (A : Set ↥P) (B : Set ↥(Q ⊓ Pᗮ)), IsClosed A ∧ IsCompact A ∧
      IsClosed B ∧ IsCompact B ∧ sumMap P Q hPQ ⁻¹' D ⊆ A ×ˢ B := by
  have finP : FiniteDimensional ℝ P := Submodule.finiteDimensional_of_le hPQ
  have finC : FiniteDimensional ℝ ↥(Q ⊓ Pᗮ) := Submodule.finiteDimensional_inf_left _ _
  obtain ⟨R, bound⟩ := hD.isBounded.subset_closedBall 0
  refine ⟨Metric.closedBall 0 R, Metric.closedBall 0 R, Metric.isClosed_closedBall,
    isCompact_closedBall 0 R, Metric.isClosed_closedBall, isCompact_closedBall 0 R,
    fun z hz => ?_⟩
  have inBall := mem_closedBall_zero_iff.1 (bound hz)
  have total : ‖(z.1 : U) + (z.2 : U)‖ ≤ R := inBall
  have parts :=
    norm_le_of_inner_eq_zero (Submodule.inner_right_of_mem_orthogonal z.1.2 z.2.2.2)
  have left : ‖(z.1 : U)‖ ≤ R := parts.1.trans total
  have right : ‖(z.2 : U)‖ ≤ R := parts.2.trans total
  exact Set.mem_prod.2 ⟨mem_closedBall_zero_iff.2 left, mem_closedBall_zero_iff.2 right⟩

/-- The structure map `i_{P,Q} : S^P ∧ S^{Q-P} → S^Q` of the sphere, given by addition
`(x, a) ↦ x + a`. -/
def sphereStructureMap
    (P Q : Submodule ℝ U) [FiniteDimensional ℝ Q] (hPQ : P ≤ Q) :
    C(OnePoint ↥P × OnePoint ↥(Q ⊓ Pᗮ), OnePoint ↥Q) where
  toFun := smashExt (sumMap P Q hPQ)
  continuous_toFun := continuous_smashExt (continuous_sumMap P Q hPQ)
    fun D _ hD => sumMap_proper P Q hPQ D hD

variable (𝒰 : GUniverse G U)

/-- The homeomorphism of an indexing space `L` of `𝒰` given by the action of `γ`. -/
def actHomeo
    (L : 𝒰.indexingSet) (γ : G) :
    ↥L.1 ≃ₜ ↥L.1 where
  toFun x := ⟨𝒰.act γ x, L.2.2 γ x x.2⟩
  invFun x := ⟨𝒰.act γ⁻¹ x, L.2.2 γ⁻¹ x x.2⟩
  left_inv x := Subtype.ext <| by
    have cancel : 𝒰.act γ⁻¹ * 𝒰.act γ = 1 := by
      rw [← map_mul, inv_mul_cancel, map_one]
    exact DFunLike.congr_fun cancel (x : U)
  right_inv x := Subtype.ext <| by
    have cancel : 𝒰.act γ * 𝒰.act γ⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel, map_one]
    exact DFunLike.congr_fun cancel (x : U)
  continuous_toFun :=
    ((𝒰.act γ).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((𝒰.act γ⁻¹).continuous.comp continuous_subtype_val).subtype_mk _

variable [DiscreteTopology G]

/-- The sphere as a `G`-prespectrum over a `G`-universe: its space at `V` is `S^V`, with the action
of `G` induced from `U`, and its structure maps are `i_{V,W}(x, a) = x + a`. -/
def sphereGPrespectrum :
    GPrespectrum.{w₁, u₁, u₁} 𝒰 where
  space L := OnePoint ↥L.1
  base _ := ∞
  structureMap L M hLM :=
    have := M.2.1
    sphereStructureMap L.1 M.1 hLM
  structureMap_base _ _ _ _ := rfl
  structureMap_infty _ _ _ ζ := by induction ζ using OnePoint.rec <;> rfl
  structureMap_self L ζ := by
    induction ζ using OnePoint.rec with
    | infty => rfl
    | coe x => exact congrArg OnePoint.some (Subtype.ext (add_zero (x : U)))
  structureMap_trans _ _ _ _ _ ζ p q := by
    induction ζ using OnePoint.rec with
    | infty => rfl
    | coe x => exact congrArg OnePoint.some (Subtype.ext (add_assoc (x : U) p q))
  act L γ := (actHomeo 𝒰 L γ).onePointCongr
  continuous_act L := continuous_prod_of_discrete_left.2 fun γ =>
    (actHomeo 𝒰 L γ).onePointCongr.continuous
  act_one L ζ := by
    induction ζ using OnePoint.rec with
    | infty => rfl
    | coe x =>
      have unit : 𝒰.act 1 = 1 := map_one 𝒰.act
      exact congrArg OnePoint.some (Subtype.ext (DFunLike.congr_fun unit (x : U)))
  act_mul L γ δ ζ := by
    induction ζ using OnePoint.rec with
    | infty => rfl
    | coe x =>
      have prod : 𝒰.act (γ * δ) = 𝒰.act γ * 𝒰.act δ := map_mul 𝒰.act γ δ
      exact congrArg OnePoint.some (Subtype.ext (DFunLike.congr_fun prod (x : U)))
  act_base _ _ := rfl
  structureMap_act L M hLM γ ζ p q hq := by
    induction ζ using OnePoint.rec with
    | infty => rfl
    | coe x =>
      have move : 𝒰.act γ (x : U) + (q : U) = 𝒰.act γ ((x : U) + (p : U)) := by
        rw [map_add, hq]
      exact congrArg OnePoint.some (Subtype.ext move)

/-- If every group element multiplies `e` by a scalar, the span `ℝ e` is an indexing space. -/
def lineIndex
    (e : U) (scales : ∀ γ, ∃ r : ℝ, 𝒰.act γ e = r • e) :
    𝒰.indexingSet :=
  ⟨ℝ ∙ e, inferInstance, fun γ x hx => by
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx
    obtain ⟨k, hk⟩ := scales γ
    exact Submodule.mem_span_singleton.2 ⟨r * k, by rw [_root_.map_smul, hk, mul_smul]⟩⟩

/-- The action of `G` on `S^T` is trivial when `T = ℝ e` is spanned by a fixed vector. -/
theorem sphere_act_line
    {e : U} (fixed : ∀ γ, 𝒰.act γ e = e) (γ : G) (ζ : OnePoint (ℝ ∙ e)) :
    (sphereGPrespectrum 𝒰).act
      (lineIndex 𝒰 e fun δ => ⟨1, by rw [fixed, one_smul]⟩) γ ζ = ζ := by
  induction ζ using OnePoint.rec with
  | infty => rfl
  | coe x =>
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 x.2
    have still : 𝒰.act γ (x : U) = (x : U) := by
      rw [← hr, _root_.map_smul, fixed]
    exact congrArg OnePoint.some (Subtype.ext still)

/-- A nonzero vector `e` identifies `S¹` with `S^{ℝ e}` through `s ↦ s e`. -/
def lineSphere
    {e : U} (he : e ≠ 0) :
    OnePoint ℝ ≃ₜ OnePoint (ℝ ∙ e) :=
  (ContinuousLinearEquiv.toSpanNonzeroSingleton ℝ e he).toHomeomorph.onePointCongr

/-- For a fixed nonzero vector `e` and `T = ℝ e ⊆ M`, the map `S^{M-T} ∧ S¹ → S^M`,
`(p, s) ↦ s e + p`. It is the structure map `S^T ∧ S^{M-T} → S^M`, viewed as a representative of
`π^G_{1 - dim T}(S)` on the frame `(T, 1)`. -/
def unitRepGen
    {e : U} (fixed : ∀ γ, 𝒰.act γ e = e) (he : e ≠ 0)
    (M : 𝒰.indexingSet)
    (hle : (lineIndex 𝒰 e fun δ => ⟨1, by rw [fixed, one_smul]⟩).1 ≤ M.1) :
    (sphereGPrespectrum 𝒰).StableRep ⊤
      (lineIndex 𝒰 e fun δ => ⟨1, by rw [fixed, one_smul]⟩)
      {c : Fin 1 → OnePoint ℝ | ∃ i, c i = ∞} (fun _ c => c) M where
  le := hle
  toFun := ((sphereGPrespectrum 𝒰).structureMap _ M hle).comp
    ⟨fun z => (lineSphere he (z.2 0), z.1),
      ((lineSphere he).continuous.comp <| (continuous_apply 0).comp continuous_snd).prodMk
        continuous_fst⟩
  map_infty _ := (sphereGPrespectrum 𝒰).structureMap_infty _ _ _ _
  map_base p c := by
    rintro ⟨i, hi⟩
    obtain rfl : i = 0 := Subsingleton.elim i 0
    change (sphereGPrespectrum 𝒰).structureMap _ M hle (lineSphere he (c 0), p) = _
    rw [hi]
    exact (sphereGPrespectrum 𝒰).structureMap_base _ M hle p
  map_act γ _ p q c hq := by
    have still := congrArg
      (fun s => (sphereGPrespectrum 𝒰).structureMap _ M hle (s, .some q))
      (sphere_act_line 𝒰 fixed γ (lineSphere he (c 0)))
    have equi :=
      (sphereGPrespectrum 𝒰).structureMap_act _ M hle γ (lineSphere he (c 0)) p q hq
    change (sphereGPrespectrum 𝒰).structureMap _ M hle (lineSphere he (c 0), .some q) =
      (sphereGPrespectrum 𝒰).act M γ
        ((sphereGPrespectrum 𝒰).structureMap _ M hle (lineSphere he (c 0), .some p))
    exact still.symm.trans equi

/-- For the frame `T = 0` the sphere coordinate runs over `M - 0`; this is the homeomorphism of
`M - 0` with `M` given by inclusion. -/
def botCoord
    (M : 𝒰.indexingSet) :
    ↥(M.1 ⊓ (botIndex (𝒰 := 𝒰)).1ᗮ) ≃ₜ ↥M.1 where
  toFun x := ⟨x, x.2.1⟩
  invFun x := ⟨x, x.2, fun z hz => by
    rw [(Submodule.mem_bot ℝ).1 hz, inner_zero_left]⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := Continuous.subtype_mk continuous_subtype_val _
  continuous_invFun := Continuous.subtype_mk continuous_subtype_val _

/-- The unit of `π_0^G` of the sphere `G`-prespectrum, represented at the level `M` by the identity
of `S^M` in the frame `(T, n) = (0, 0)`. -/
def sphereUnit
    (M : 𝒰.indexingSet) :
    (sphereGPrespectrum 𝒰).StableRep ⊤ botIndex
      {c : Fin 0 → OnePoint ℝ | ∃ j, c j = ∞} (fun _ c => c) M where
  le := bot_le
  toFun :=
    (⟨_, (botCoord 𝒰 M).onePointCongr.continuous⟩ : C(_, _)).comp ⟨Prod.fst, continuous_fst⟩
  map_infty _ := rfl
  map_base _ _ hc := hc.elim fun i _ => i.elim0
  map_act _ _ _ _ _ moved :=
    congrArg OnePoint.some (Subtype.ext moved)

/-- On finite points `sphereUnit` is the identity of `M`. -/
theorem sphereUnit_apply
    (M : 𝒰.indexingSet) (x : ↥(M.1 ⊓ (botIndex (𝒰 := 𝒰)).1ᗮ))
    (c : Fin 0 → OnePoint ℝ) :
    (sphereUnit 𝒰 M).toFun (.some x, c) = .some ⟨x, x.2.1⟩ :=
  rfl

/-- Stabilising the identity of `S^L` to a larger level `M` yields the identity of `S^M`. -/
theorem sphereUnit_stab
    {L M : 𝒰.indexingSet} (hLM : L.1 ≤ M.1) :
    (sphereUnit 𝒰 L).stab hLM = sphereUnit 𝒰 M := by
  refine StableRep.ext (ContinuousMap.ext ?_)
  rintro ⟨ξ, c⟩
  induction ξ using OnePoint.rec with
  | infty =>
    exact (((sphereUnit 𝒰 L).stab hLM).map_infty c).trans ((sphereUnit 𝒰 M).map_infty c).symm
  | coe x =>
    set w := stabSplit (sphereUnit 𝒰 L).le hLM x
    have joined := congrArg Subtype.val (stabJoin_split (sphereUnit 𝒰 L).le hLM x)
    have hx : (x : U) = w.1 + w.2 := joined.symm
    rw [StableRep.stab_apply hLM _ x w.1 w.2 hx]
    exact congrArg OnePoint.some (Subtype.ext hx.symm)

/-- Since the sphere `S^M` is not contractible, its identity is not homotopic to the constant
representative, whatever the level `M`. -/
theorem sphereUnit_not_homot_const
    (M : 𝒰.indexingSet) :
    ¬ (sphereUnit 𝒰 M).Homot
      (StableRep.const (sphereGPrespectrum 𝒰) ⊤ botIndex
        {c : Fin 0 → OnePoint ℝ | ∃ j, c j = ∞} (fun _ c => c) M bot_le) := by
  rintro ⟨K, start, stop, based, -, -⟩
  have := M.2.1
  have final : ∀ (ξ : OnePoint ↥(M.1 ⊓ (botIndex (𝒰 := 𝒰)).1ᗮ)) (c : Fin 0 → OnePoint ℝ),
      K (1, (ξ, c)) = ∞ := by
    intro ξ c
    induction ξ using OnePoint.rec with
    | infty => exact based 1 c
    | coe x => exact stop x c
  -- transported along `botCoord`, the homotopy would contract `S^M`
  refine Brouwer.not_nullhomotopic_id_onePoint ↥M.1 ⟨∞, ⟨?_⟩⟩
  exact
    { toContinuousMap := K.comp
        ⟨fun w : I × OnePoint ↥M.1 =>
            (w.1, ((botCoord 𝒰 M).onePointCongr.symm w.2, fun i => i.elim0)),
          continuous_fst.prodMk <|
            ((botCoord 𝒰 M).onePointCongr.symm.continuous.comp continuous_snd).prodMk
              continuous_const⟩
      map_zero_left := fun w =>
        (start _).trans ((botCoord 𝒰 M).onePointCongr.apply_symm_apply w)
      map_one_left := fun _ => final _ _ }

/-- The group `π_0^G` of the sphere `G`-prespectrum (frame `H = G`, `T = 0`, `n = 0`) is not
trivial: the class of the identity of `S^L` differs from that of the constant map at `M`. -/
theorem sphereUnit_cls_ne_const_cls
    (L M : 𝒰.indexingSet) :
    ((sphereUnit 𝒰 L).cls :
      (sphereGPrespectrum 𝒰).homotopyGroup ⊤ botIndex 0) ≠
    (StableRep.const (sphereGPrespectrum 𝒰) ⊤ botIndex
      {c : Fin 0 → OnePoint ℝ | ∃ j, c j = ∞} (fun _ c => c) M bot_le).cls := by
  intro same
  obtain ⟨N, hN, null⟩ := (StableClasses.cls_eq_const_iff _ _).1 same
  rw [sphereUnit_stab] at null
  exact sphereUnit_not_homot_const 𝒰 N null

/-- On any `G`-universe the sphere `G`-prespectrum fails to be `G`-stably contractible: the
identity and the constant map give two distinct elements of its group `π_0^G`. -/
theorem sphereGPrespectrum_not_isStablyContractible : ¬
    (sphereGPrespectrum 𝒰).IsStablyContractible := by
  intro contr
  have whole : IsClosed ((⊤ : Subgroup G) : Set G) := by
    rw [Subgroup.coe_top]
    exact isClosed_univ
  have triv := contr ⊤ whole botIndex
    (fun γ _ x hx => by rw [(Submodule.mem_bot ℝ).1 hx, map_zero]) 0
  exact sphereUnit_cls_ne_const_cls 𝒰 botIndex botIndex (triv.elim _ _)

/-- The representative in the frame `T = L`, `H = 1` sending the finite point to a given point
`p` of `L`. -/
def pointRep
    (L : 𝒰.indexingSet) (p : ↥L.1) :
    (sphereGPrespectrum 𝒰).StableRep ⊥ L
      (∅ : Set PUnit.{1}) (fun _ s => s) L :=
  haveI point : Subsingleton ↥(L.1 ⊓ L.1ᗮ) := by
    rw [Submodule.inf_orthogonal_eq_bot]
    infer_instance
  haveI small : Finite ↥(L.1 ⊓ L.1ᗮ) := Finite.of_subsingleton
  haveI small' : Finite (OnePoint ↥(L.1 ⊓ L.1ᗮ)) := inferInstanceAs (Finite (Option _))
  { le := le_rfl, toFun := ⟨fun z =>
      z.1.elim ((sphereGPrespectrum 𝒰).base L) fun _ => .some p, continuous_of_discreteTopology⟩,
    map_infty := fun _ => rfl, map_base := fun _ _ hs => hs.elim,
    map_act := fun γ hγ ξ η s _ => by
      obtain rfl : γ = 1 := Subgroup.mem_bot.1 hγ
      exact ((sphereGPrespectrum 𝒰).act_one L _).symm }

/-- A nonzero point `p` and the point `0` have different representatives. -/
theorem pointRep_ne
    (L : 𝒰.indexingSet) {p : ↥L.1} (hp : p ≠ 0) :
    pointRep 𝒰 L p ≠ pointRep 𝒰 L 0 := by
  intro same
  refine hp (OnePoint.coe_injective ?_)
  exact DFunLike.congr_fun (congrArg StableRep.toFun same)
    ((.some 0 : OnePoint ↥(L.1 ⊓ L.1ᗮ)), PUnit.unit)

/-- Contracting `p` to `0` along the straight segment is a homotopy of representatives. -/
theorem pointRep_homot
    (L : 𝒰.indexingSet) (p : ↥L.1) :
    (pointRep 𝒰 L p).Homot
      (pointRep 𝒰 L 0) := by
  have shrink : Continuous fun w : I × (OnePoint ↥(L.1 ⊓ L.1ᗮ) × PUnit.{1}) =>
      (pointRep 𝒰 L ((1 - (w.1 : ℝ)) • p)).toFun w.2 := by
    have point : Subsingleton ↥(L.1 ⊓ L.1ᗮ) := by
      rw [Submodule.inf_orthogonal_eq_bot]
      infer_instance
    have small : Finite ↥(L.1 ⊓ L.1ᗮ) := Finite.of_subsingleton
    have small' : Finite (OnePoint ↥(L.1 ⊓ L.1ᗮ)) :=
      show Finite (Option ↥(L.1 ⊓ L.1ᗮ)) from inferInstance
    refine continuous_prod_of_discrete_right.2 ?_
    rintro ⟨ξ, s⟩
    induction ξ using OnePoint.rec with
    | infty => exact continuous_const
    | coe x =>
      have factor : Continuous fun t : I => 1 - (t : ℝ) :=
        continuous_const.sub continuous_subtype_val
      have segment : Continuous fun t : I => (1 - (t : ℝ)) • p :=
        factor.smul continuous_const
      have lifted := (OnePoint.continuous_coe (X := ↥L.1)).comp segment
      exact lifted
  refine ⟨⟨fun w => (pointRep 𝒰 L ((1 - (w.1 : ℝ)) • p)).toFun w.2, shrink⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro w
    have start : (1 - ((0 : I) : ℝ)) • p = p := by
      simp only [Set.Icc.coe_zero, sub_zero, one_smul]
    exact congrArg (fun q => (pointRep 𝒰 L q).toFun w) start
  · intro x s
    have stop : (1 - ((1 : I) : ℝ)) • p = 0 := by
      simp only [Set.Icc.coe_one, sub_self, zero_smul]
    exact congrArg (fun q => (pointRep 𝒰 L q).toFun (.some x, s)) stop
  · exact fun _ _ => rfl
  · exact fun _ _ _ hs => hs.elim
  · exact fun t γ hγ ξ η s hη =>
      (pointRep 𝒰 L ((1 - (t : ℝ)) • p)).map_act γ hγ ξ η s hη

end Sphere

section Sign

/-- The space `ℝ^∞`, realised inside `ℓ²(ℕ)` as the linear span of the standard basis vectors
`eₙ`. -/
abbrev realInfty :
    Submodule ℝ (lp (fun _ : ℕ => ℝ) 2) :=
  Submodule.span ℝ <| Set.range fun k : ℕ => lp.single 2 k (1 : ℝ)

/-- In `ℓ²(ℕ)` the standard basis vectors `eₙ` form an orthonormal family. -/
theorem orthonormal_single :
    Orthonormal ℝ fun k : ℕ => lp.single 2 k (1 : ℝ) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [lp.inner_single_left]
  rw [lp.single_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, one_pow, id_eq, norm_one, RCLike.ofReal_real_eq_id,
      inner_self_eq_norm_sq_to_K, Pi.single_eq_same]
  · simp only [ne_eq, hij, not_false_eq_true, Pi.single_eq_of_ne, RCLike.inner_apply, conj_trivial,
      mul_one, ↓reduceIte]

/-- The dimension of `ℝ^∞` is countably infinite. -/
theorem isUniverse_realInfty :
    IsUniverse realInfty := by
  have free := orthonormal_single.linearIndependent
  have size := (Cardinal.mk_range_eq _ free.injective).trans Cardinal.mk_nat
  exact ⟨(rank_span free).trans size⟩

/-- Given a finite-dimensional subspace `S` of a universe, any finite-dimensional inner-product
space has an isometric embedding into the universe with image orthogonal to `S`. -/
theorem exists_isometry_orthogonal
    {E : Type u₁} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [IsUniverse E]
    (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (S : Submodule ℝ E) [FiniteDimensional ℝ S] :
    ∃ j : F →ₗᵢ[ℝ] E, ∀ x, j x ∈ Sᗮ := by
  have complete : CompleteSpace S := FiniteDimensional.complete ℝ S
  have compl : IsCompl S Sᗮ := Submodule.isCompl_orthogonal S
  have total := Submodule.rank_sup_add_rank_inf_eq S Sᗮ
  rw [compl.sup_eq_top, compl.inf_eq_bot, rank_top, rank_bot, add_zero,
    IsUniverse.rank_eq_aleph0 (U := E)] at total
  -- The complement of `S` is infinite-dimensional, so it has room for a copy of `F`.
  have room : (Module.finrank ℝ F : Cardinal) ≤ Module.rank ℝ Sᗮ := by
    refine not_lt.1 fun tight => ?_
    have bounded := Cardinal.add_lt_aleph0 (Module.rank_lt_aleph0 ℝ S)
      (tight.trans Cardinal.natCast_lt_aleph0)
    exact bounded.ne total.symm
  obtain ⟨b, card, free⟩ := le_rank_iff_exists_linearIndependent_finset.1 room
  have dims : Module.finrank ℝ (Submodule.span ℝ (b : Set Sᗮ)) = Module.finrank ℝ F := by
    rw [finrank_span_finset_eq_card free, card]
  let frame := (stdOrthonormalBasis ℝ (Submodule.span ℝ (b : Set Sᗮ))).reindex (finCongr dims)
  let e : F ≃ₗᵢ[ℝ] Submodule.span ℝ (b : Set Sᗮ) :=
    (stdOrthonormalBasis ℝ F).repr.trans frame.repr.symm
  refine ⟨Sᗮ.subtypeₗᵢ.comp
    ((Submodule.span ℝ (b : Set Sᗮ)).subtypeₗᵢ.comp e.toLinearIsometry), fun x => ?_⟩
  exact ((e x : Submodule.span ℝ (b : Set Sᗮ)) : Sᗮ).2

variable {Q : Type u₁}

/-- A point of `Q ⊕ Q` is determined by its two coordinates. -/
theorem dbl_ext
    {p q : WithLp 2 (Q × Q)} (hfst : p.fst = q.fst) (hsnd : p.snd = q.snd) :
    p = q := by
  refine (WithLp.ext_iff 2).2 ?_
  exact Prod.ext hfst hsnd

variable [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]

/-- The reflection `(x, y) ↦ (x, -y)` of `Q ⊕ Q`. -/
def flipSnd :
    WithLp 2 (Q × Q) ≃ₗᵢ[ℝ] WithLp 2 (Q × Q) where
  toFun p := WithLp.toLp 2 (p.fst, -p.snd)
  invFun p := WithLp.toLp 2 (p.fst, -p.snd)
  map_add' p q := dbl_ext rfl (neg_add _ _)
  map_smul' c p := dbl_ext rfl (smul_neg c _).symm
  left_inv p := dbl_ext rfl (neg_neg _)
  right_inv p := dbl_ext rfl (neg_neg _)
  norm_map' p := by
    simp only [norm_neg, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.prod_norm_eq_of_L2,
      AddHom.coe_mk, LinearMap.coe_mk, LinearEquiv.coe_mk]

/-- `ℤˣ` acting on `Q ⊕ Q`, with the first summand fixed and the second multiplied by the
sign. -/
def signAct :
    ℤˣ →* (WithLp 2 (Q × Q) ≃ₗᵢ[ℝ] WithLp 2 (Q × Q)) where
  toFun ε := if (ε : ℤ) = 1 then 1 else flipSnd
  map_one' := if_pos rfl
  map_mul' ε δ := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or δ with rfl | rfl <;>
      refine LinearIsometryEquiv.ext fun p => dbl_ext ?_ ?_ <;>
      simp only [flipSnd, one_mul, mul_one, mul_neg, neg_neg, Units.val_neg, Units.val_one,
        Int.reduceNeg, ↓reduceIte, reduceCtorEq, id_eq, Function.comp_apply,
        LinearIsometryEquiv.coe_one, LinearIsometryEquiv.coe_mk, LinearIsometryEquiv.coe_mul,
        AddHom.coe_mk, LinearMap.coe_mk, LinearEquiv.coe_mk, WithLp.toLp_snd, WithLp.toLp_fst]

/-- The first coordinate of a point of `Q ⊕ Q^σ` is unchanged by `ℤˣ`. -/
theorem signAct_fst
    (ε : ℤˣ) (p : WithLp 2 (Q × Q)) :
    (signAct ε p).fst = p.fst := by
  obtain rfl | rfl := Int.units_eq_one_or ε <;>
    simp only [signAct, flipSnd, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_eq_one,
      ↓reduceIte, neg_units_ne_self, id_eq, LinearIsometryEquiv.coe_mk,
      LinearIsometryEquiv.coe_one, AddHom.coe_mk, LinearMap.coe_mk, LinearEquiv.coe_mk,
      WithLp.toLp_fst]

/-- The second coordinate of a point of `Q ⊕ Q^σ` is multiplied by `ε` under `ε ∈ ℤˣ`. -/
theorem signAct_snd
    (ε : ℤˣ) (p : WithLp 2 (Q × Q)) :
    (signAct ε p).snd = ((ε : ℤ) : ℝ) • p.snd := by
  obtain rfl | rfl := Int.units_eq_one_or ε <;>
    simp only [signAct, flipSnd, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_eq_one,
      ↓reduceIte, neg_units_ne_self, id_eq, LinearIsometryEquiv.coe_mk,
      LinearIsometryEquiv.coe_one, AddHom.coe_mk, LinearMap.coe_mk, LinearEquiv.coe_mk,
      WithLp.toLp_snd, Units.val_one, Units.val_neg, Int.reduceNeg, Int.cast_one, Int.cast_neg,
      one_smul, neg_smul]

/-- When a finite group acts, each finite-dimensional subspace is contained in an invariant
finite-dimensional subspace, namely the sum of all its translates. -/
theorem exists_invariant_le_of_finite
    {Γ : Type*} [Group Γ] [Finite Γ]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (α : Γ →* (E ≃ₗᵢ[ℝ] E)) (S : Submodule ℝ E) (hS : FiniteDimensional ℝ S) :
    ∃ T : Submodule ℝ E,
      FiniteDimensional ℝ T ∧ (∀ γ, ∀ x ∈ T, α γ x ∈ T) ∧ S ≤ T := by
  refine ⟨⨆ γ, S.map (α γ).toLinearEquiv.toLinearMap, inferInstance, fun γ x hx => ?_, ?_⟩
  · refine Submodule.iSup_induction _ (motive := fun x => α γ x ∈ _) hx ?_ ?_ ?_
    · rintro δ _ ⟨y, hy, rfl⟩
      exact Submodule.mem_iSup_of_mem (γ * δ) ⟨y, hy, by
        simp only [Function.comp_apply, map_mul, LinearIsometryEquiv.coe_mul,
          LinearIsometryEquiv.coe_toLinearEquiv, LinearEquiv.coe_coe]⟩
    · simp only [Submodule.zero_mem, map_zero]
    · intro y z hy hz
      rw [map_add]
      exact add_mem hy hz
  · exact fun y hy => Submodule.mem_iSup_of_mem 1 ⟨y, hy, by
      simp only [id_eq, map_one, LinearIsometryEquiv.coe_one,
        LinearIsometryEquiv.coe_toLinearEquiv, LinearEquiv.coe_coe]⟩

/-- If `Q` is of countably infinite dimension, then so is `Q ⊕ Q`. -/
theorem isUniverse_dbl
    [IsUniverse Q] :
    IsUniverse (WithLp 2 (Q × Q)) := by
  refine ⟨(WithLp.linearEquiv 2 ℝ (Q × Q)).rank_eq.trans ?_⟩
  rw [rank_prod', IsUniverse.rank_eq_aleph0, Cardinal.aleph0_add_aleph0]

/-- For a universe `Q` containing a nonzero vector `e`, the `ℤˣ`-universe `Q ⊕ Q^σ`, whose first
summand carries the trivial action and whose second carries the sign action. -/
def signUniverse
    [IsUniverse Q] (e : Q) (he : e ≠ 0) :
    GUniverse ℤˣ (WithLp 2 (Q × Q)) where
  act := signAct
  continuous_act := fun _ => continuous_of_discreteTopology
  isUniverse := isUniverse_dbl
  exists_invariant_le S hS := exists_invariant_le_of_finite signAct S hS
  exists_fixed := by
    refine ⟨WithLp.toLp 2 (e, 0), fun vanish => he (congrArg WithLp.fst vanish), fun ε => ?_⟩
    refine dbl_ext (signAct_fst ε _) ?_
    rw [signAct_snd]
    simp only [smul_zero, WithLp.toLp_snd]
  exists_copy S T hS hT _ := by
    -- Embed the two coordinate projections of `S` separately, away from those of `T`.
    let S₁ := S.map (WithLp.fstₗ 2 ℝ Q Q)
    let S₂ := S.map (WithLp.sndₗ 2 ℝ Q Q)
    let T₁ := T.map (WithLp.fstₗ 2 ℝ Q Q)
    let T₂ := T.map (WithLp.sndₗ 2 ℝ Q Q)
    obtain ⟨f₁, hf₁⟩ := exists_isometry_orthogonal S₁ T₁
    obtain ⟨f₂, hf₂⟩ := exists_isometry_orthogonal S₂ T₂
    let r₁ : S →ₗ[ℝ] S₁ := (WithLp.fstₗ 2 ℝ Q Q).restrict fun x hx => Submodule.mem_map_of_mem hx
    let r₂ : S →ₗ[ℝ] S₂ := (WithLp.sndₗ 2 ℝ Q Q).restrict fun x hx => Submodule.mem_map_of_mem hx
    let F : S →ₗ[ℝ] WithLp 2 (Q × Q) := (WithLp.linearEquiv 2 ℝ (Q × Q)).symm.toLinearMap ∘ₗ
      (f₁.toLinearMap ∘ₗ r₁).prod (f₂.toLinearMap ∘ₗ r₂)
    have hF₁ : ∀ x, (F x).fst = f₁ (r₁ x) := fun _ => rfl
    have hF₂ : ∀ x, (F x).snd = f₂ (r₂ x) := fun _ => rfl
    refine ⟨⟨F, fun x => ?_⟩, fun ε x x' moved => dbl_ext ?_ ?_, fun x => ?_⟩
    · change ‖F x‖ = ‖(x : WithLp 2 (Q × Q))‖
      rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2, hF₁, hF₂,
        f₁.norm_map, f₂.norm_map]
      rfl
    · have first := congrArg WithLp.fst moved
      rw [signAct_fst] at first
      change (F x').fst = (signAct ε (F x)).fst
      rw [signAct_fst, hF₁, hF₁]
      congr 1
      exact Subtype.ext first
    · have second := congrArg WithLp.snd moved
      rw [signAct_snd] at second
      change (F x').snd = (signAct ε (F x)).snd
      rw [signAct_snd, hF₂, hF₂, ← _root_.map_smul]
      congr 1
      exact Subtype.ext second
    · rw [Submodule.mem_orthogonal]
      intro y hy
      have perp₁ : inner ℝ y.fst (f₁ (r₁ x)) = 0 :=
        Submodule.inner_right_of_mem_orthogonal (Submodule.mem_map_of_mem hy) (hf₁ _)
      have perp₂ : inner ℝ y.snd (f₂ (r₂ x)) = 0 :=
        Submodule.inner_right_of_mem_orthogonal (Submodule.mem_map_of_mem hy) (hf₂ _)
      change inner ℝ y (F x) = 0
      rw [WithLp.prod_inner_apply]
      change inner ℝ y.fst (F x).fst + inner ℝ y.snd (F x).snd = 0
      rw [hF₁, hF₂, perp₁, perp₂, add_zero]

end Sign

section Models

/-- The vector `e₀`, first in the standard basis of `ℝ^∞`. -/
def basisZero :
    ↥realInfty :=
  ⟨lp.single 2 0 1,
    Submodule.subset_span (Set.mem_range_self 0)⟩

/-- The vector `e₀` is nonzero. -/
theorem basisZero_ne_zero : basisZero ≠ 0 := by
  intro vanish
  exact orthonormal_single.ne_zero 0 (congrArg Subtype.val vanish)

/-- The `ℤˣ`-universe `ℝ^∞ ⊕ (ℝ^∞)^σ`, on which `-1` acts as `(x, y) ↦ (x, -y)`: it contains the
trivial and the sign representation countably many times each. -/
def signRealUniverse :
    GUniverse ℤˣ (WithLp 2 (↥realInfty × ↥realInfty)) :=
  haveI dims := isUniverse_realInfty; signUniverse basisZero basisZero_ne_zero

/-- The `ℤˣ`-prespectrum of spheres `V ↦ S^V`, for `V` an indexing space of
`ℝ^∞ ⊕ (ℝ^∞)^σ`. -/
abbrev signSphere :
    GPrespectrum.{0, 0, 0} signRealUniverse := sphereGPrespectrum signRealUniverse

/-- The unit vector `(e₀, 0)`, in the trivial summand. -/
def trivVec :
    WithLp 2 (↥realInfty × ↥realInfty) :=
  WithLp.toLp 2 (basisZero, 0)

/-- The unit vector `(0, e₀)`, in the sign summand. -/
def signVec :
    WithLp 2 (↥realInfty × ↥realInfty) :=
  WithLp.toLp 2 (0, basisZero)

/-- The vector `v₀ = (e₀, 0)` is fixed by `C₂`. -/
theorem trivVec_fixed (ε : ℤˣ) : signRealUniverse.act ε trivVec = trivVec := by
  refine dbl_ext (signAct_fst ε _) ?_
  change (signAct ε trivVec).snd = _
  rw [signAct_snd]
  simp only [trivVec, WithLp.toLp_snd, smul_zero]

/-- The vector `v₀` is nonzero. -/
theorem trivVec_ne_zero : trivVec ≠ 0 := by
  intro vanish
  exact basisZero_ne_zero (congrArg WithLp.fst vanish)

/-- An element `ε` of `C₂` multiplies `(0, e₀)` by the scalar `ε`. -/
theorem signVec_act (ε : ℤˣ) : signRealUniverse.act ε signVec = ((ε : ℤ) : ℝ) • signVec := by
  refine dbl_ext ?_ ?_
  · change (signAct ε signVec).fst = _
    rw [signAct_fst]
    simp only [signVec, WithLp.toLp_fst, WithLp.smul_fst, smul_zero]
  · change (signAct ε signVec).snd = _
    rw [signAct_snd]
    rfl

/-- The line `T = ℝ (e₀, 0)`, on which the action is trivial. -/
abbrev trivLine :
    signRealUniverse.indexingSet :=
  lineIndex signRealUniverse trivVec fun ε => ⟨1, by rw [trivVec_fixed, one_smul]⟩

/-- The line `σ = ℝ (0, e₀)`, on which `C₂` acts by the sign. -/
abbrev signLine :
    signRealUniverse.indexingSet :=
  lineIndex signRealUniverse signVec fun ε => ⟨_, signVec_act ε⟩

/-- The regular representation `1 + σ` of `C₂`, as the level `W = T ⊕ σ`. -/
abbrev regLevel :
    signRealUniverse.indexingSet :=
  supIndex trivLine signLine

/-- The unit `-1 : ℤˣ`, read as a real number, is `-1`. -/
theorem negOne_val :
    (((-1 : ℤˣ) : ℤ) : ℝ) = -1 := by
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]

set_option synthInstance.maxHeartbeats 200000 in
/-- Only the zero vector equals its own negative. -/
theorem eq_zero_of_neg_eq
    {p : WithLp 2 (↥realInfty × ↥realInfty)} (hp : -p = p) :
    p = 0 := by
  have twice : (2 : ℝ) • p = 0 :=
    calc (2 : ℝ) • p = p + p := two_smul ℝ p
      _ = -p + p := by rw [hp]
      _ = 0 := neg_add_cancel p
  exact (smul_eq_zero.1 twice).resolve_left two_ne_zero

/-- `(0, e₀) ≠ 0`. -/
theorem signVec_ne_zero :
    signVec ≠ 0 :=
  fun vanish => basisZero_ne_zero (congrArg WithLp.snd vanish)

/-- The trivial vector `v₀` lies outside the sign line. -/
theorem trivVec_not_mem_signLine :
    trivVec ∉ signLine.1 := by
  intro inside
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 inside
  have first := congrArg WithLp.fst hr
  rw [WithLp.smul_fst] at first
  exact basisZero_ne_zero (first.symm.trans (smul_zero r))

/-- For `β` in `(1 + σ) ⊖ ℝ v₀`, the vector `r v₀ + β` belongs to `1 + σ`. -/
theorem mem_regLevel
    (r : ℝ) (β : ↥(regLevel.1 ⊓ trivLine.1ᗮ)) :
    r • trivVec + (β : WithLp 2 (↥realInfty × ↥realInfty)) ∈ regLevel.1 := by
  have onLine : r • trivVec ∈ trivLine.1 :=
    Submodule.smul_mem _ r (Submodule.mem_span_singleton_self trivVec)
  exact add_mem (Submodule.mem_sup_left onLine) (Submodule.mem_inf.1 β.2).1

/-- When `β ⟂ v₀`, both `r` and `β` can be recovered from `r v₀ + β`. -/
theorem join_inj
    {r r' : ℝ} {β β' : ↥(regLevel.1 ⊓ trivLine.1ᗮ)}
    (same : r • trivVec + (β : WithLp 2 (↥realInfty × ↥realInfty)) = r' • trivVec + β') :
    r = r' ∧ β = β' := by
  have gap : r • trivVec - r' • trivVec = (β' : WithLp 2 (↥realInfty × ↥realInfty)) - β :=
    sub_eq_sub_iff_add_eq_add.2 (same.trans (add_comm _ _))
  have onLine : r • trivVec - r' • trivVec ∈ trivLine.1 := by
    refine sub_mem ?_ ?_
    · exact Submodule.smul_mem _ r (Submodule.mem_span_singleton_self trivVec)
    · exact Submodule.smul_mem _ r' (Submodule.mem_span_singleton_self trivVec)
  have perp : r • trivVec - r' • trivVec ∈ trivLine.1ᗮ := by
    rw [gap]
    exact sub_mem (Submodule.mem_inf.1 β'.2).2 (Submodule.mem_inf.1 β.2).2
  have null : r • trivVec - r' • trivVec = 0 :=
    Submodule.disjoint_def.1 (Submodule.orthogonal_disjoint trivLine.1) _ onLine perp
  constructor
  · rw [← sub_smul] at null
    exact sub_eq_zero.1 ((smul_eq_zero.1 null).resolve_right trivVec_ne_zero)
  · exact Subtype.ext (sub_eq_zero.1 (gap.symm.trans null)).symm

/-- The sign action of `C₂` on the cube `(S¹)ⁿ`: each coordinate `t` goes to `ε t`. -/
def signCube
    (n : ℕ) (ε : ℤˣ) (z : Fin n → OnePoint ℝ) :
    Fin n → OnePoint ℝ :=
  fun j => OnePoint.map (fun x : ℝ => ((ε : ℤ) : ℝ) * x) (z j)

/-- `signCube` at `1 ∈ C₂` is the identity. -/
theorem signCube_one
    (n : ℕ) (z : Fin n → OnePoint ℝ) :
    signCube n 1 z = z := by
  refine funext fun j => ?_
  change OnePoint.map _ (z j) = z j
  induction z j using OnePoint.rec with
  | infty => rfl
  | coe x => exact congrArg OnePoint.some (by simp)

/-- Under `signCube`, `-1` takes the diagonal point `(r, …, r)` to `(-r, …, -r)`. -/
theorem signCube_neg_one
    (n : ℕ) (r : ℝ) :
    signCube n (-1) (fun _ => .some r) = fun _ => .some (-r) := by
  have flipped : (((-1 : ℤˣ) : ℤ) : ℝ) * r = -r :=
    (congrArg (· * r) negOne_val).trans (neg_one_mul r)
  exact funext fun _ => congrArg OnePoint.some flipped

/-- At finite points of `S^{1+σ}` the action of `C₂` is the one on the universe. -/
theorem signSphere_act_coe
    (ε : ℤˣ) (x : ↥regLevel.1) :
    signSphere.act regLevel ε (.some x) =
      .some ⟨signRealUniverse.act ε x, regLevel.2.2 ε x x.2⟩ :=
  rfl

/-- `(0, e₀) ⟂ (e₀, 0)`. -/
theorem signVec_inner_trivVec :
    inner ℝ signVec trivVec = 0 := by
  simp only [signVec, trivVec, WithLp.prod_inner_apply,
    inner_zero_left, inner_zero_right, add_zero]

/-- `(0, e₀)`, regarded as an element of the complement `(1 + σ) ⊖ ℝ v₀`. -/
def signPt :
    ↥(regLevel.1 ⊓ trivLine.1ᗮ) :=
  ⟨signVec, Submodule.mem_inf.2
    ⟨Submodule.mem_sup_right (Submodule.mem_span_singleton_self signVec),
      Submodule.mem_orthogonal_singleton_iff_inner_right.2
        ((real_inner_comm signVec trivVec).trans signVec_inner_trivVec)⟩⟩

/-- `(0, e₀)`, regarded as an element of `1 + σ`. -/
def signVecReg :
    ↥regLevel.1 :=
  ⟨signVec, signPt.2.1⟩

/-- The element `-1` of `C₂` negates `(0, e₀)`. -/
theorem signVec_act_neg_one :
    signRealUniverse.act (-1) signVec = -signVec := by
  rw [signVec_act, negOne_val, neg_one_smul]

/-- The sign vector differs from its negative. -/
theorem neg_signVec_ne :
    -signVec ≠ signVec :=
  fun same => signVec_ne_zero (eq_zero_of_neg_eq same)

/-- The point `signPt` differs from its negative. -/
theorem neg_signPt_ne :
    -signPt ≠ signPt :=
  fun same => neg_signVec_ne (congrArg Subtype.val same)

/-- The map `S^σ × (S¹)¹ → S^{1+σ}` with constant value the finite point `0`. -/
def constZero :
    C(OnePoint ↥(regLevel.1 ⊓ trivLine.1ᗮ) × (Fin 1 → OnePoint ℝ),
      signSphere.space regLevel) :=
  ContinuousMap.const _ (.some 0)

/-- Remark: the clause `map_infty` can fail, away from the witness: `constZero` takes
`{∞} × S¹` to a finite point, which is not the basepoint. -/
theorem constZero_not_map_infty :
    ¬ ∀ z, constZero (∞, z) = signSphere.base regLevel := by
  intro based
  exact OnePoint.coe_ne_infty _ (based fun _ => ∞)

/-- The map `(b, t) ↦ t v₀ + b`, the homeomorphism `S^{V⊥} ∧ S¹ → S^V` of Schwede, *Global
homotopy theory*, p. 233, in the case `V = 1 + σ`, `v₀ = (e₀, 0)`, `V⊥ = σ`. The source states it
on p. 233 for any unit vector fixed by the group; here the group is `G = C₂` and `V` sits inside
`ℝ^∞ ⊕ (ℝ^∞)^σ`. We regard it as a representative of `π^{C₂}(S¹; sh_T S)` at the level `W = V` of
the frame `(T, 1)` with `T = ℝ v₀`: thus `W - T = σ`, and `A = (S¹)¹` carries the trivial action
of `C₂` and has its basepoint `∞` collapsed. -/
def unitRep :
    signSphere.StableRep ⊤ trivLine {z : Fin 1 → OnePoint ℝ | ∃ i, z i = ∞}
      (fun _ z => z) regLevel :=
  unitRepGen signRealUniverse trivVec_fixed trivVec_ne_zero
    regLevel le_sup_left

/-- Value row: at finite points, `unitRep` sends `(β, r)` to `r v₀ + β`. -/
theorem unitRep_apply
    (r : ℝ) (β : ↥(regLevel.1 ⊓ trivLine.1ᗮ)) :
    unitRep.toFun (.some β, fun _ => .some r) =
      .some ⟨r • trivVec + β, mem_regLevel r β⟩ :=
  rfl

/-- Every point of `S^σ × S¹` is either finite or on the wedge, and in the latter case `unitRep`
takes it to the basepoint. -/
theorem unitRep_cases
    (p : OnePoint ↥(regLevel.1 ⊓ trivLine.1ᗮ) × (Fin 1 → OnePoint ℝ)) :
    ((p.1 = ∞ ∨ p.2 0 = ∞) ∧ unitRep.toFun p = ∞) ∨
      ∃ β r, p = (.some β, fun _ => .some r) := by
  obtain ⟨q, z⟩ := p
  by_cases hq : q = ∞
  · subst hq
    exact Or.inl ⟨Or.inl rfl, unitRep.map_infty z⟩
  by_cases hz : z 0 = ∞
  · exact Or.inl ⟨Or.inr hz, unitRep.map_base q z ⟨0, hz⟩⟩
  obtain ⟨β, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hq
  obtain ⟨r, hr⟩ := OnePoint.ne_infty_iff_exists.1 hz
  have diag : z = fun _ => OnePoint.some r :=
    funext fun j => (congrArg z (Fin.fin_one_eq_zero j)).trans hr.symm
  exact Or.inr ⟨β, r, Prod.ext rfl diag⟩

/-- The wedge `S^σ ∨ S¹` goes to the basepoint under `unitRep`. -/
theorem unitRep_wedge
    (p : OnePoint ↥(regLevel.1 ⊓ trivLine.1ᗮ) × (Fin 1 → OnePoint ℝ))
    (hp : p.1 = ∞ ∨ p.2 0 = ∞) :
    unitRep.toFun p = ∞ := by
  rcases unitRep_cases p with ⟨-, done⟩ | ⟨β, r, rfl⟩
  · exact done
  · rcases hp with bad | bad
    · exact absurd bad (OnePoint.coe_ne_infty β)
    · exact absurd bad (OnePoint.coe_ne_infty r)

/-- The value of `unitRep` at a finite point is finite. -/
theorem unitRep_ne_infty
    (β : ↥(regLevel.1 ⊓ trivLine.1ᗮ)) (r : ℝ) :
    unitRep.toFun (.some β, fun _ => .some r) ≠ ∞ := by
  intro bad
  exact OnePoint.coe_ne_infty _ bad

/-- Two finite points with the same value under `unitRep` coincide. -/
theorem unitRep_coe_eq_iff
    (β β' : ↥(regLevel.1 ⊓ trivLine.1ᗮ)) (r r' : ℝ) :
    unitRep.toFun (.some β, fun _ => .some r) =
        unitRep.toFun (.some β', fun _ => .some r') ↔
      β = β' ∧ r = r' := by
  refine ⟨fun same => ?_, fun ⟨hβ, hr⟩ => by rw [hβ, hr]⟩
  have values := (unitRep_apply r β).symm.trans (same.trans (unitRep_apply r' β'))
  obtain ⟨hr, hβ⟩ := join_inj (congrArg Subtype.val (OnePoint.coe_injective values))
  exact ⟨hβ, hr⟩

/-- The only identifications made by `unitRep` are those among points of the wedge
`S^σ ∨ S¹`. -/
theorem unitRep_eq_iff
    (p p' : OnePoint ↥(regLevel.1 ⊓ trivLine.1ᗮ) × (Fin 1 → OnePoint ℝ)) :
    unitRep.toFun p = unitRep.toFun p' ↔
      p = p' ∨ ((p.1 = ∞ ∨ p.2 0 = ∞) ∧ (p'.1 = ∞ ∨ p'.2 0 = ∞)) := by
  refine ⟨fun same => ?_, ?_⟩
  · rcases unitRep_cases p with ⟨hp, ep⟩ | ⟨β, r, rfl⟩ <;>
      rcases unitRep_cases p' with ⟨hp', ep'⟩ | ⟨β', r', rfl⟩
    · exact Or.inr ⟨hp, hp'⟩
    · exact absurd (same.symm.trans ep) (unitRep_ne_infty β' r')
    · exact absurd (same.trans ep') (unitRep_ne_infty β r)
    · obtain ⟨hβ, hr⟩ := (unitRep_coe_eq_iff β β' r r').1 same
      exact Or.inl (by rw [hβ, hr])
  · rintro (rfl | ⟨hp, hp'⟩)
    · rfl
    · exact (unitRep_wedge p hp).trans (unitRep_wedge p' hp').symm

/-- For `b = (0, e₀) ∈ σ`, on which `C₂` acts by the sign, applying `-1` to the value of `unitRep`
at `b` gives its value at `-b`, which is a different point. -/
theorem unitRep_act_signPt
    (r : ℝ) :
    signSphere.act regLevel (-1) (unitRep.toFun (.some signPt, fun _ => .some r)) =
        unitRep.toFun (.some (-signPt), fun _ => .some r) ∧
      unitRep.toFun (.some (-signPt), fun _ => .some r) ≠
        unitRep.toFun (.some signPt, fun _ => .some r) := by
  refine ⟨Eq.symm ?_, fun same => neg_signPt_ne ?_⟩
  · exact unitRep.map_act (-1) (Subgroup.mem_top _) signPt (-signPt)
      (fun _ => .some r) signVec_act_neg_one.symm
  · exact ((unitRep_coe_eq_iff _ _ r r).1 same).1

/-- The clause `map_base` has content at `unitRep`: if `B` were all of `A = (S¹)¹` and not just
`{∞}`, then `unitRep` would fail to take `B` to the basepoint. -/
theorem unitRep_not_map_base_univ :
    ¬ ∀ q, ∀ z ∈ (Set.univ : Set (Fin 1 → OnePoint ℝ)),
      unitRep.toFun (q, z) = signSphere.base regLevel := by
  intro based
  exact unitRep_ne_infty 0 1 (based (.some 0) (fun _ => .some 1) (Set.mem_univ _))

/-- Competitor for `map_base`: the map of `unitRep` underlies no representative for which the whole
of `A = (S¹)¹` is collapsed, that is `B = A`. -/
theorem not_stableRep_univ :
    ¬ ∃ ψ : signSphere.StableRep ⊤ trivLine (Set.univ : Set (Fin 1 → OnePoint ℝ))
        (fun _ z => z) regLevel,
      ψ.toFun = unitRep.toFun := by
  rintro ⟨ψ, hψ⟩
  exact unitRep_not_map_base_univ fun q z hz =>
    (DFunLike.congr_fun hψ (q, z)).symm.trans (ψ.map_base q z hz)

/-- The clause `map_act` has content at `unitRep`: equivariance fails once the trivial action of
`C₂` on `A = (S¹)¹` is replaced by the sign action `signCube 1`. -/
theorem unitRep_not_map_act_signCube :
    ¬ ∀ ε ∈ (⊤ : Subgroup ℤˣ),
      ∀ (ξ η : ↥(regLevel.1 ⊓ trivLine.1ᗮ)) z,
        (η : WithLp 2 (↥realInfty × ↥realInfty)) = signRealUniverse.act ε ξ →
          unitRep.toFun (.some η, signCube 1 ε z) =
            signSphere.act regLevel ε (unitRep.toFun (.some ξ, z)) := by
  intro equi
  have still : (0 : ↥(regLevel.1 ⊓ trivLine.1ᗮ)).val =
      signRealUniverse.act (-1) (0 : ↥(regLevel.1 ⊓ trivLine.1ᗮ)).val := by
    rw [ZeroMemClass.coe_zero, map_zero (signRealUniverse.act (-1))]
  -- the two equivariance laws together would identify the values at `-1` and at `1`
  have fixes := unitRep.map_act (-1) (Subgroup.mem_top _) 0 0 (fun _ => .some 1) still
  have moves := equi (-1) (Subgroup.mem_top _) 0 0 (fun _ => .some 1) still
  have clash : unitRep.toFun (.some 0, fun _ => .some (-1)) =
      unitRep.toFun (.some 0, fun _ => .some 1) :=
    (congrArg (fun z => unitRep.toFun (.some 0, z)) (signCube_neg_one 1 1)).symm.trans
      (moves.trans fixes.symm)
  have signs : (-1 : ℝ) = 1 := ((unitRep_coe_eq_iff 0 0 (-1) 1).1 clash).2
  exact absurd signs (by norm_num)

/-- Competitor for `map_act`: the map of `unitRep` underlies no representative for which `C₂` acts
on `A = (S¹)¹` by the sign, through `signCube 1`. -/
theorem not_stableRep_signCube :
    ¬ ∃ ψ : signSphere.StableRep ⊤ trivLine {z : Fin 1 → OnePoint ℝ | ∃ i, z i = ∞}
        (signCube 1) regLevel,
      ψ.toFun = unitRep.toFun := by
  rintro ⟨ψ, hψ⟩
  refine unitRep_not_map_act_signCube fun ε hε ξ η z hη => ?_
  rw [← hψ]
  exact ψ.map_act ε hε ξ η z hη

section Generic

end Generic

/-- `ℤˣ`-stable contractibility fails for the sphere `ℤˣ`-prespectrum on `ℝ^∞ ⊕ (ℝ^∞)^σ`. -/
theorem signSphere_not_isStablyContractible :
    ¬ signSphere.IsStablyContractible :=
  fun contr => sphereGPrespectrum_not_isStablyContractible signRealUniverse contr

/-- Stable contractibility of a `G`-prespectrum does not force its levels to be contractible:
there is an example in which every space is discrete with two points. -/
theorem exists_isStablyContractible_nontrivial :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (𝒱 : GUniverse ℤˣ E) (D : GPrespectrum.{0, 0, 0} 𝒱),
      D.IsStablyContractible ∧
        ∀ V, DiscreteTopology (D.space V) ∧ Nontrivial (D.space V) :=
  ⟨_, _, _, signRealUniverse, zeroBond signRealUniverse,
    zeroBond_isStablyContractible.1,
    fun S => ⟨inferInstanceAs (DiscreteTopology (ULift Bool)),
      zeroBond_isStablyContractible.2 S⟩⟩

/-- The pushforward of a representative along a map of `G`-prespectra need not be the null map. -/
theorem exists_map_ne_base : ∃ (E : Type) (_ : NormedAddCommGroup E)
    (_ : InnerProductSpace ℝ E) (𝒱 : GUniverse ℤˣ E)
    (D D' : GPrespectrum.{0, 0, 0} 𝒱) (f : D ⟶ D') (L : 𝒱.indexingSet)
    (φ : D.StableRep ⊤ botIndex {z : Fin 0 → OnePoint ℝ | ∃ i, z i = ∞} (fun _ z => z) L)
    (p : OnePoint ↥(L.1 ⊓ (botIndex (𝒰 := 𝒱)).1ᗮ) × (Fin 0 → OnePoint ℝ)),
    (φ.map f).toFun p ≠ D'.base L := by
  refine ⟨_, _, _, _, signSphere, signSphere, 𝟙 _, regLevel, sphereUnit _ _,
    (.some 0, Fin.elim0), ?_⟩
  exact OnePoint.coe_ne_infty _

/-- On stable classes, a map of `G`-prespectra can have a value different from the class of the
null map. -/
theorem exists_map_cls_ne : ∃ (E : Type) (_ : NormedAddCommGroup E)
    (_ : InnerProductSpace ℝ E) (𝒱 : GUniverse ℤˣ E)
    (D D' : GPrespectrum.{0, 0, 0} 𝒱) (f : D ⟶ D') (L : 𝒱.indexingSet)
    (φ : D.StableRep ⊤ botIndex {z : Fin 0 → OnePoint ℝ | ∃ i, z i = ∞} (fun _ z => z) L)
    (ψ : D'.StableRep ⊤ botIndex {z : Fin 0 → OnePoint ℝ | ∃ i, z i = ∞} (fun _ z => z) L),
    (∀ p, ψ.toFun p = D'.base L) ∧ StableClasses.map f φ.cls ≠ ψ.cls := by
  refine ⟨_, _, _, _, signSphere, signSphere, 𝟙 _, regLevel, sphereUnit _ _,
    StableRep.const _ _ _ _ _ _ bot_le, fun _ => rfl, ?_⟩
  rw [StableClasses.map_id]
  exact sphereUnit_cls_ne_const_cls _ _ _

/-- Stabilising a representative to a larger level can produce a map which is not null. -/
theorem exists_stab_ne_base : ∃ (E : Type) (_ : NormedAddCommGroup E)
    (_ : InnerProductSpace ℝ E) (𝒱 : GUniverse ℤˣ E)
    (D : GPrespectrum.{0, 0, 0} 𝒱) (L M : 𝒱.indexingSet) (i : L.1 ≤ M.1)
    (φ : D.StableRep ⊤ botIndex {z : Fin 0 → OnePoint ℝ | ∃ j, z j = ∞} (fun _ z => z) L)
    (p : OnePoint ↥(M.1 ⊓ (botIndex (𝒰 := 𝒱)).1ᗮ) × (Fin 0 → OnePoint ℝ)),
    (φ.stab i).toFun p ≠ D.base M := by
  refine ⟨_, _, _, _, signSphere, botIndex, regLevel, bot_le, sphereUnit _ _,
    (.some 0, Fin.elim0), fun bad => ?_⟩
  have grow := sphereUnit_stab signRealUniverse (L := botIndex) (M := regLevel) bot_le
  exact OnePoint.coe_ne_infty _
    ((DFunLike.congr_fun (congrArg StableRep.toFun grow) _).symm.trans bad)

/-- Pulling a class back along an equivariant map of pairs need not give the class of the null
map. -/
theorem exists_comap_cls_ne : ∃ (E : Type) (_ : NormedAddCommGroup E)
    (_ : InnerProductSpace ℝ E) (𝒱 : GUniverse ℤˣ E)
    (D : GPrespectrum.{0, 0, 0} 𝒱) (k : C(Fin 0 → OnePoint ℝ, Fin 0 → OnePoint ℝ))
    (pair : ∀ z ∈ {z : Fin 0 → OnePoint ℝ | ∃ i, z i = ∞},
      k z ∈ {z : Fin 0 → OnePoint ℝ | ∃ i, z i = ∞})
    (equi : ∀ γ ∈ (⊤ : Subgroup ℤˣ), ∀ z,
      k ((fun _ s => s) γ z) = (fun _ s => s) γ (k z))
    (L : 𝒱.indexingSet)
    (φ ψ : D.StableRep ⊤ botIndex {z : Fin 0 → OnePoint ℝ | ∃ i, z i = ∞} (fun _ z => z) L),
    (∀ p, ψ.toFun p = D.base L) ∧ StableClasses.comap k pair equi φ.cls ≠ ψ.cls := by
  refine ⟨_, _, _, _, signSphere, .id _, fun _ hz => hz, fun _ _ _ => rfl, regLevel,
    sphereUnit _ _, StableRep.const _ _ _ _ _ _ bot_le, fun _ => rfl, ?_⟩
  exact sphereUnit_cls_ne_const_cls _ _ _

/-- Homotopic representatives need not be equal. -/
theorem exists_homotopicTo_ne : ∃ (E : Type) (_ : NormedAddCommGroup E)
    (_ : InnerProductSpace ℝ E) (𝒱 : GUniverse ℤˣ E)
    (D : GPrespectrum.{0, 0, 0} 𝒱) (L : 𝒱.indexingSet)
    (φ ψ : D.StableRep ⊥ L (∅ : Set PUnit.{1}) (fun _ s => s) L),
    φ ≠ ψ ∧ φ.HomotopicTo fun ξ s m => m = ψ.toFun (.some ξ, s) := by
  refine ⟨_, _, _, signRealUniverse, _, regLevel,
    pointRep signRealUniverse regLevel ⟨signPt.1, signPt.2.1⟩,
    pointRep signRealUniverse regLevel 0, ?_, pointRep_homot _ _ _⟩
  exact pointRep_ne _ _ fun same => signVec_ne_zero (congrArg Subtype.val same)

/-- Stabilisation as a relation only sees homotopy classes: a representative stabilises to
whatever is homotopic to its stabilisation, so two different representatives at the same level can
be related by it. -/
theorem exists_stabilizes_ne : ∃ (E : Type) (_ : NormedAddCommGroup E)
    (_ : InnerProductSpace ℝ E) (𝒱 : GUniverse ℤˣ E)
    (D : GPrespectrum.{0, 0, 0} 𝒱) (L : 𝒱.indexingSet)
    (φ ψ : D.StableRep ⊥ L (∅ : Set PUnit.{1}) (fun _ s => s) L),
    φ ≠ ψ ∧ φ.Stabilizes ψ := by
  refine ⟨_, _, _, signRealUniverse, _, regLevel, pointRep signRealUniverse regLevel 0,
    pointRep signRealUniverse regLevel ⟨signPt.1, signPt.2.1⟩,
    ?_, (pointRep_homot _ _ _).stabilizes⟩
  refine Ne.symm ?_
  exact pointRep_ne _ _ fun same => signVec_ne_zero (congrArg Subtype.val same)

/-- A class can survive passage to a strictly larger level: there is a representative stabilising
to one there which is not null homotopic, since the sphere of the new coordinates is carried
along. -/
theorem exists_stabilizes_lt_not_null : ∃ (E : Type) (_ : NormedAddCommGroup E)
    (_ : InnerProductSpace ℝ E) (𝒱 : GUniverse ℤˣ E)
    (D : GPrespectrum.{0, 0, 0} 𝒱) (L M : 𝒱.indexingSet)
    (φ : D.StableRep ⊤ botIndex {z : Fin 0 → OnePoint ℝ | ∃ i, z i = ∞} (fun _ z => z) L)
    (ψ : D.StableRep ⊤ botIndex {z : Fin 0 → OnePoint ℝ | ∃ i, z i = ∞} (fun _ z => z) M),
    T1Space (D.space M) ∧ L.1 < M.1 ∧ φ.Stabilizes ψ ∧
      ¬ ψ.HomotopicTo fun _ _ m => m = D.base M := by
  obtain ⟨M, hM⟩ := exists_indexingSet_lt (𝒰 := signRealUniverse) regLevel
  have grow := sphereUnit_stab signRealUniverse (L := regLevel) (M := M) hM.le
  refine ⟨_, _, _, signRealUniverse, signSphere, regLevel, M, sphereUnit _ _, sphereUnit _ M,
    ?_, hM, ?_, ?_⟩
  · exact inferInstanceAs (T1Space (OnePoint ↥M.1))
  · rw [← grow]
    apply StableRep.stabilizes_stab
  · exact sphereUnit_not_homot_const _ M

/-- Pushing an injective representative forward along the identity returns it unchanged: each point
of the sphere has the value it had before. -/
theorem exists_map_id_eq_injective : ∃ (E : Type) (_ : NormedAddCommGroup E)
    (_ : InnerProductSpace ℝ E) (𝒱 : GUniverse ℤˣ E)
    (D : GPrespectrum.{0, 0, 0} 𝒱) (L : 𝒱.indexingSet)
    (φ : D.StableRep ⊤ botIndex {z : Fin 0 → OnePoint ℝ | ∃ i, z i = ∞} (fun _ z => z) L)
    (β : ↥(L.1 ⊓ (botIndex (𝒰 := 𝒱)).1ᗮ)),
    β ≠ 0 ∧
      Function.Injective (fun ξ : ↥(L.1 ⊓ (botIndex (𝒰 := 𝒱)).1ᗮ) =>
        φ.toFun (.some ξ, Fin.elim0)) ∧
      φ.map (𝟙 D) = φ := by
  refine ⟨_, _, _, signRealUniverse, signSphere, regLevel, sphereUnit _ _,
    (botCoord _ regLevel).symm ⟨signVec, signPt.2.1⟩, ?_, ?_, rfl⟩
  · exact fun same => signVec_ne_zero (congrArg Subtype.val same)
  · intro ξ η same
    exact Subtype.ext (congrArg Subtype.val (OnePoint.coe_injective same) :)

/-- An injective representative is unchanged by stabilisation to its own level: each point of the
sphere has the value it had before. -/
theorem exists_stab_self_injective : ∃ (E : Type) (_ : NormedAddCommGroup E)
    (_ : InnerProductSpace ℝ E) (𝒱 : GUniverse ℤˣ E)
    (D : GPrespectrum.{0, 0, 0} 𝒱) (L : 𝒱.indexingSet)
    (φ : D.StableRep ⊤ botIndex {z : Fin 0 → OnePoint ℝ | ∃ i, z i = ∞} (fun _ z => z) L)
    (β : ↥(L.1 ⊓ (botIndex (𝒰 := 𝒱)).1ᗮ)),
    β ≠ 0 ∧
      Function.Injective (fun ξ : ↥(L.1 ⊓ (botIndex (𝒰 := 𝒱)).1ᗮ) =>
        φ.toFun (.some ξ, Fin.elim0)) ∧
      φ.stab le_rfl = φ := by
  refine ⟨_, _, _, signRealUniverse, signSphere, regLevel, sphereUnit _ _,
    (botCoord _ regLevel).symm ⟨signVec, signPt.2.1⟩, ?_, ?_, StableRep.stab_self _⟩
  · exact fun same => signVec_ne_zero (congrArg Subtype.val same)
  · intro ξ η same
    exact Subtype.ext (congrArg Subtype.val (OnePoint.coe_injective same) :)

/-- Two representatives living at different levels can define the same class in the colimit. -/
theorem exists_cls_eq_ne_level : ∃ (E : Type) (_ : NormedAddCommGroup E)
    (_ : InnerProductSpace ℝ E) (𝒱 : GUniverse ℤˣ E)
    (D : GPrespectrum.{0, 0, 0} 𝒱) (L M : 𝒱.indexingSet)
    (φ : D.StableRep ⊤ botIndex {z : Fin 0 → OnePoint ℝ | ∃ i, z i = ∞} (fun _ z => z) L)
    (ψ : D.StableRep ⊤ botIndex {z : Fin 0 → OnePoint ℝ | ∃ i, z i = ∞} (fun _ z => z) M),
    L ≠ M ∧ φ.cls = ψ.cls := by
  refine ⟨_, _, _, signRealUniverse, signSphere, botIndex, regLevel, sphereUnit _ _,
    sphereUnit _ _, fun same => ?_, ?_⟩
  · have inBot : signVec ∈ (botIndex (𝒰 := signRealUniverse)).1 := same ▸ signPt.2.1
    exact signVec_ne_zero ((Submodule.mem_bot ℝ).1 inBot)
  · rw [← sphereUnit_stab signRealUniverse (L := botIndex) (M := regLevel) bot_le]
    exact (StableRep.cls_stab _ _).symm

/-- A map satisfying the other clauses of a representative can fail to be equivariant. -/
theorem exists_based_not_stableRep : ∃ (E : Type) (_ : NormedAddCommGroup E)
    (_ : InnerProductSpace ℝ E) (𝒱 : GUniverse ℤˣ E)
    (D : GPrespectrum.{0, 0, 0} 𝒱) (S L : 𝒱.indexingSet) (C : Set (Fin 1 → OnePoint ℝ))
    (c : ℤˣ → (Fin 1 → OnePoint ℝ) → Fin 1 → OnePoint ℝ)
    (m : C(OnePoint ↥(L.1 ⊓ S.1ᗮ) × (Fin 1 → OnePoint ℝ), D.space L)),
    S.1 ≤ L.1 ∧ (∀ z, c 1 z = z) ∧ (∀ z, m (∞, z) = D.base L) ∧
      (∀ q, ∀ z ∈ C, m (q, z) = D.base L) ∧
        ¬ ∃ φ : D.StableRep ⊤ S C c L, φ.toFun = m := by
  refine ⟨_, _, _, _, signSphere, trivLine, regLevel, {z | ∃ i, z i = ∞}, signCube 1,
    unitRep.toFun, unitRep.le, signCube_one 1, unitRep.map_infty, unitRep.map_base, ?_⟩
  exact not_stableRep_signCube

/-- A based equivariant map need not be trivial on `B`, so this clause of a representative is a
genuine condition. -/
theorem exists_equivariant_not_stableRep : ∃ (E : Type) (_ : NormedAddCommGroup E)
    (_ : InnerProductSpace ℝ E) (𝒱 : GUniverse ℤˣ E)
    (D : GPrespectrum.{0, 0, 0} 𝒱) (S L : 𝒱.indexingSet) (C : Set (Fin 1 → OnePoint ℝ))
    (m : C(OnePoint ↥(L.1 ⊓ S.1ᗮ) × (Fin 1 → OnePoint ℝ), D.space L)),
    S.1 ≤ L.1 ∧ (∀ z, m (∞, z) = D.base L) ∧
      (∀ γ : ℤˣ, ∀ (ξ η : ↥(L.1 ⊓ S.1ᗮ)) (z : Fin 1 → OnePoint ℝ),
        η.1 = 𝒱.act γ ξ.1 → m (.some η, z) = D.act L γ (m (.some ξ, z))) ∧
        ¬ ∃ φ : D.StableRep ⊤ S C (fun _ z => z) L, φ.toFun = m := by
  refine ⟨_, _, _, _, signSphere, trivLine, regLevel, Set.univ, unitRep.toFun, unitRep.le,
    unitRep.map_infty, ?_, not_stableRep_univ⟩
  exact fun γ => unitRep.map_act γ (Subgroup.mem_top γ)

/-- `G`-stable contractibility is a proper condition: some `ℤˣ`-prespectrum on a `ℤˣ`-universe
fails it. -/
theorem exists_not_isStablyContractible : ∃ (E : Type) (_ : NormedAddCommGroup E)
    (_ : InnerProductSpace ℝ E) (𝒱 : GUniverse ℤˣ E)
    (D : GPrespectrum.{0, 0, 0} 𝒱), ¬ D.IsStablyContractible :=
  ⟨_, _, _, signRealUniverse, signSphere, signSphere_not_isStablyContractible⟩

end Models

end Equivariant.HomotopyGroups
end HT.Witnesses.AlgebraicTopology.Spectrum

namespace CoordinateFree
namespace GPrespectrum

universe w u v

variable {G : Type w} [Group G] [TopologicalSpace G]
variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
variable {𝒰 : GUniverse G U}

/-- For each `m`, a `G`-universe contains an indexing space of dimension `m` on which `G` acts
trivially; this follows from `exists_fixed` and `exists_copy`. Hence every value of `dim T` occurs
among the frames `(T, n)` of `IsStablyContractible`.
This definition is the library's own and has no printed source.
Catalogue: ht-def-g-stably-contractible-orthogonal-g-spectrum. -/
theorem exists_fixed_index
    (m : ℕ) :
    ∃ S : 𝒰.indexingSet,
      (∀ γ, ∀ x ∈ S.1, 𝒰.act γ x = x) ∧ Module.finrank ℝ S.1 = m := by
  induction m with
  | zero =>
    have still : ∀ γ, ∀ x ∈ (⊥ : Submodule ℝ U), 𝒰.act γ x = x := by
      intro γ x hx
      rw [(Submodule.mem_bot ℝ).1 hx]
      exact map_zero (𝒰.act γ)
    exact ⟨⟨⊥, inferInstance, fun γ x hx => by rw [still γ x hx]; exact hx⟩,
      still, finrank_bot ℝ U⟩
  | succ m ih =>
    obtain ⟨S, fixS, dimS⟩ := ih
    have finS := S.2.1
    -- the new direction: a nonzero fixed vector in the complement of `S`
    obtain ⟨e, he₀, he, heS⟩ : ∃ e : U, e ≠ 0 ∧ (∀ γ, 𝒰.act γ e = e) ∧ e ∈ S.1ᗮ := by
      obtain ⟨b, hb, fixb⟩ := 𝒰.exists_fixed
      have selfb : b ∈ ℝ ∙ b := Submodule.mem_span_singleton_self b
      have stable : ∀ γ, ∀ x ∈ ℝ ∙ b, 𝒰.act γ x ∈ ℝ ∙ b := by
        intro γ x hx
        rcases Submodule.mem_span_singleton.1 hx with ⟨r, rfl⟩
        rw [_root_.map_smul, fixb]
        exact Submodule.smul_mem _ r selfb
      obtain ⟨j, equi, perp⟩ := 𝒰.exists_copy (ℝ ∙ b) S.1 inferInstance finS stable
      have fixj : ∀ γ, 𝒰.act γ (j ⟨b, selfb⟩) = j ⟨b, selfb⟩ :=
        fun γ => (equi γ _ _ (fixb γ).symm).symm
      have nonzero : j ⟨b, selfb⟩ ≠ 0 := by
        intro vanish
        have atZero : (⟨b, selfb⟩ : ↥(ℝ ∙ b)) = 0 :=
          j.injective (vanish.trans (map_zero j).symm)
        exact hb (congrArg Subtype.val atZero)
      exact ⟨j ⟨b, selfb⟩, nonzero, fixj, perp _⟩
    have ortho : (ℝ ∙ e) ⟂ S.1 :=
      Submodule.isOrtho_iff_le.2 ((Submodule.span_singleton_le_iff_mem _ _).2 heS)
    have meet : S.1 ⊓ (ℝ ∙ e) = ⊥ := disjoint_iff.1 ortho.symm.disjoint
    have fixSum : ∀ γ, ∀ x ∈ S.1 ⊔ (ℝ ∙ e), 𝒰.act γ x = x := by
      intro γ x hx
      rcases Submodule.mem_sup.1 hx with ⟨s, hs, l, hl, rfl⟩
      rcases Submodule.mem_span_singleton.1 hl with ⟨r, rfl⟩
      calc 𝒰.act γ (s + r • e) = 𝒰.act γ s + r • 𝒰.act γ e := by
            rw [map_add, _root_.map_smul]
        _ = s + r • e := by rw [fixS γ s hs, he γ]
    have dimSum := Submodule.finrank_sup_add_finrank_inf_eq S.1 (ℝ ∙ e)
    rw [meet, finrank_bot, add_zero, dimS, finrank_span_singleton he₀] at dimSum
    exact ⟨⟨S.1 ⊔ (ℝ ∙ e), inferInstance, fun γ x hx => by rw [fixSum γ x hx]; exact hx⟩,
      fixSum, dimSum⟩

/-- Any integer `z` can be written as `n - dim T` with `(T, n)` a frame whose `T` is `G`-trivial, so
no integer degree is missed by the frames of `IsStablyContractible`.
This statement is the library's own and has no printed source.
Catalogue: ht-def-g-stably-contractible-orthogonal-g-spectrum. -/
theorem exists_trivial_frame
    (z : ℤ) :
    ∃ (S : 𝒰.indexingSet) (n : ℕ),
      (∀ γ, ∀ x ∈ S.1, 𝒰.act γ x = x) ∧ (n : ℤ) - Module.finrank ℝ S.1 = z := by
  obtain ⟨S, fixS, dimS⟩ := exists_fixed_index (𝒰 := 𝒰) (-z).toNat
  refine ⟨S, z.toNat, fixS, ?_⟩
  rw [dimS]
  omega


section GroupLaw

universe w₂ u₂ v₂ v₂'

variable {G : Type w₂} [Group G] [TopologicalSpace G]
variable {U : Type u₂} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
variable {𝒰 : GUniverse G U}
variable {A : Type v₂'} [TopologicalSpace A]
variable {X Y : GPrespectrum.{w₂, u₂, v₂} 𝒰}
variable {H : Subgroup G} {T : 𝒰.indexingSet}
variable {B : Set A} {a : G → A → A}

/-- Pushing forward along a map of `G`-prespectra takes the pinch sum of two representatives on a
cube to the pinch sum of their images. -/
theorem StableRep.map_addAtA (F : X ⟶ Y) {k : ℕ}
    {V : 𝒰.indexingSet} (f₁ f₂ : X.CRep H T B a (k + 1) V) :
    (addAtA f₁ f₂).map F = addAtA (f₁.map F) (f₂.map F) := by
  refine StableRep.ext (ContinuousMap.ext ?_)
  rintro ⟨ξ, z, b⟩
  obtain ⟨t, ht⟩ := circleQuot_surjective (z (Fin.last k))
  change F.toHom.map V ((addAtA f₁ f₂).toFun (ξ, (z, b))) =
    (addAtA _ _).toFun (ξ, (z, b))
  rw [pinchAt_apply _ _ _ _ _ t ht, pinchAt_apply _ _ _ _ _ t ht,
    Path.trans_apply, Path.trans_apply]
  split_ifs <;> rfl

/-- On the classes over a cube, the function induced by a map of `G`-prespectra preserves sums. -/
theorem StableClasses.map_add_cube (F : X ⟶ Y) {n : ℕ}
    (c₁ c₂ : X.cubeClasses H T B a (n + 1)) :
    StableClasses.map F (c₁ + c₂) =
      StableClasses.map F c₁ + StableClasses.map F c₂ := by
  obtain ⟨⟨V₁, f₁⟩, rfl⟩ := Quot.exists_rep c₁
  obtain ⟨⟨V₂, f₂⟩, rfl⟩ := Quot.exists_rep c₂
  have i₁ : V₁.1 ≤ (indexSup V₁ V₂).1 := le_sup_left
  have i₂ : V₂.1 ≤ (indexSup V₁ V₂).1 := le_sup_right
  have pushed := StableRep.map_addAtA F (f₁.stab i₁) (f₂.stab i₂)
  rw [StableRep.map_stab, StableRep.map_stab] at pushed
  change StableClasses.map F (f₁.cls + f₂.cls) = (f₁.map F).cls + (f₂.map F).cls
  rw [cls_add_clsA, cls_add_clsA]
  exact congrArg StableRep.cls pushed

/-- Maps of `G`-prespectra are compatible with absorbing a circle coordinate into the indexing
space. -/
theorem StableClasses.lineJoin_map (F : X ⟶ Y) {T₁ : 𝒰.indexingSet}
    {A₁ : Type*} [TopologicalSpace A₁] {B₁ : Set A₁} {a₁ : G → A₁ → A₁}
    (D : LineData T T₁) (E : ConsData B a B₁ a₁) (c : X.StableClasses H T₁ B₁ a₁) :
    StableClasses.lineJoin D E (StableClasses.map F c) =
      StableClasses.map F (StableClasses.lineJoin D E c) := by
  obtain ⟨f, rfl⟩ := Quot.exists_rep c
  refine congrArg StableRep.cls (StableRep.ext (ContinuousMap.ext ?_))
  rintro ⟨pt, b⟩
  induction pt using OnePoint.rec with
  | coe ξ => rfl
  | infty => exact (F.toHom.map_base _).symm

/-- Abelian group laws can be chosen on the stable classes of all prespectra at once so that each
map of `G`-prespectra induces a homomorphism. In other words, `π^G(A; -)` takes values in abelian
groups, functorially. -/
theorem StableClasses.exists_natural_addCommGroup :
    ∃ law : ∀ D : GPrespectrum.{w₂, u₂, v₂} 𝒰, AddCommGroup (D.StableClasses H T B a),
      ∀ (D₁ D₂ : GPrespectrum.{w₂, u₂, v₂} 𝒰) (F : D₁ ⟶ D₂)
        (c d : D₁.StableClasses H T B a),
        StableClasses.map F (letI := law D₁; c + d) =
          (letI := law D₂; StableClasses.map F c + StableClasses.map F d) := by
  refine ⟨fun D => StableClasses.addCommGroup D H T B a, ?_⟩
  intro D₁ D₂ F x y
  let e₁ := chainEquiv D₁ H T B a
  let e₂ := chainEquiv D₂ H T B a
  have square : ∀ c, e₂ (StableClasses.map F c) = StableClasses.map F (e₁ c) := by
    intro c
    show StableClasses.lineJoin _ _ (StableClasses.lineJoin _ _ (StableClasses.map F c)) = _
    rw [StableClasses.lineJoin_map F, StableClasses.lineJoin_map F]
    rfl
  have square' : ∀ c, e₂.symm (StableClasses.map F (e₁ c)) = StableClasses.map F c :=
    fun c => e₂.symm_apply_eq.2 (square c).symm
  obtain ⟨c, rfl⟩ := e₁.surjective x
  obtain ⟨d, rfl⟩ := e₁.surjective y
  show StableClasses.map F (e₁ (e₁.symm (e₁ c) + e₁.symm (e₁ d))) =
    e₂ (e₂.symm (StableClasses.map F (e₁ c)) + e₂.symm (StableClasses.map F (e₁ d)))
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, square', square', ← square]
  exact congrArg e₂ (StableClasses.map_add_cube (n := 1) F c d)

end GroupLaw

section IntegerDegrees

universe w₃ u₃ v₃ v₃'

variable {G : Type w₃} [Group G] [TopologicalSpace G]
variable {U : Type u₃} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
variable {𝒰 : GUniverse G U}
variable {A : Type v₃'} [TopologicalSpace A]
variable {X : GPrespectrum.{w₃, u₃, v₃} 𝒰}
variable {H : Subgroup G} {S T T' : 𝒰.indexingSet}
variable {B : Set A} {a : G → A → A} {Φ : U ≃ₗᵢ[ℝ] U}

/-- The isometry `Ψ` is `K`-equivariant, preserves `P`, fixes the orthogonal complement of `P`
pointwise, and takes the subspace `Q` of `P` onto the subspace `Q'` of `P`. -/
structure IsRotation (K : Subgroup G) (P Q Q' : 𝒰.indexingSet)
    (Ψ : U ≃ₗᵢ[ℝ] U) : Prop where
  le : Q.1 ≤ P.1
  le' : Q'.1 ≤ P.1
  fix : ∀ x ∈ P.1ᗮ, Ψ x = x
  mem : ∀ x ∈ P.1, Ψ x ∈ P.1
  mem_symm : ∀ x ∈ P.1, Ψ.symm x ∈ P.1
  maps : ∀ x ∈ Q.1, Ψ x ∈ Q'.1
  maps_symm : ∀ x ∈ Q'.1, Ψ.symm x ∈ Q.1
  comm : ∀ γ ∈ K, ∀ x, Ψ (𝒰.act γ x) = 𝒰.act γ (Ψ x)

/-- If `Φ` rotates `T` to `T'`, then `Φ⁻¹` rotates `T'` to `T`. -/
theorem IsRotation.symm (ρ : IsRotation H S T T' Φ) :
    IsRotation H S T' T Φ.symm where
  le := ρ.le'
  le' := ρ.le
  fix x hx := Φ.injective (by rw [Φ.apply_symm_apply, ρ.fix x hx])
  mem := ρ.mem_symm
  mem_symm := ρ.mem
  maps := ρ.maps_symm
  maps_symm := ρ.maps
  comm γ hγ x := by
    apply Φ.injective
    rw [Φ.apply_symm_apply, ρ.comm γ hγ, Φ.apply_symm_apply]

theorem IsRotation.apply_mem (ρ : IsRotation H S T T' Φ)
    {V : 𝒰.indexingSet} (i : S.1 ≤ V.1) {x : U} (hx : x ∈ V.1) :
    Φ x ∈ V.1 := by
  have finS := S.2.1
  have inS := S.1.starProjection_apply_mem x
  have still := ρ.fix _ (S.1.sub_starProjection_mem_orthogonal x)
  rw [map_sub, sub_eq_iff_eq_add] at still
  rw [still]
  exact V.1.add_mem (V.1.sub_mem hx (i inS)) (i (ρ.mem _ inS))

theorem IsRotation.apply_orthogonal (ρ : IsRotation H S T T' Φ)
    {x : U} (hx : x ∈ T.1ᗮ) :
    Φ x ∈ T'.1ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro t ht
  calc inner ℝ t (Φ x) = inner ℝ (Φ (Φ.symm t)) (Φ x) := by rw [Φ.apply_symm_apply]
    _ = inner ℝ (Φ.symm t) x := Φ.inner_map_map _ _
    _ = 0 := Submodule.inner_right_of_mem_orthogonal (ρ.maps_symm t ht) hx

/-- A rotation restricts to a homeomorphism from the complement of `T` in `V` to that of `T'`, and
so matches up the sphere coordinates. -/
def IsRotation.coord (ρ : IsRotation H S T T' Φ)
    {V : 𝒰.indexingSet} (i : S.1 ≤ V.1) : ↥(V.1 ⊓ T.1ᗮ) ≃ₜ ↥(V.1 ⊓ T'.1ᗮ) where
  toFun ξ := ⟨Φ ξ, ρ.apply_mem i ξ.2.1, ρ.apply_orthogonal ξ.2.2⟩
  invFun ξ := ⟨Φ.symm ξ, ρ.symm.apply_mem i ξ.2.1, ρ.symm.apply_orthogonal ξ.2.2⟩
  left_inv ξ := Subtype.ext (Φ.symm_apply_apply ξ.1)
  right_inv ξ := Subtype.ext (Φ.apply_symm_apply ξ.1)
  continuous_toFun := Φ.continuous.comp continuous_subtype_val |>.subtype_mk _
  continuous_invFun := Φ.symm.continuous.comp continuous_subtype_val |>.subtype_mk _

/-- Precomposition with a rotation turns a representative for `T'` into one for `T`. -/
def IsRotation.rep (ρ : IsRotation H S T T' Φ)
    {V : 𝒰.indexingSet} (i : S.1 ≤ V.1) (f : X.StableRep H T' B a V) :
    X.StableRep H T B a V where
  le := ρ.le.trans i
  toFun := f.toFun.comp
    ⟨fun x => ((ρ.coord i).onePointCongr x.1, x.2),
      ((ρ.coord i).onePointCongr.continuous.comp continuous_fst).prodMk continuous_snd⟩
  map_infty b := f.map_infty b
  map_base _ b hb := f.map_base _ b hb
  map_act γ hγ ξ η b hη :=
    f.map_act γ hγ (ρ.coord i ξ) (ρ.coord i η) b
      (show Φ η = 𝒰.act γ (Φ ξ) by rw [hη, ρ.comm γ hγ])

theorem IsRotation.rep_symm (ρ : IsRotation H S T T' Φ)
    {V : 𝒰.indexingSet} (i : S.1 ≤ V.1) (f : X.StableRep H T B a V) :
    ρ.rep i (ρ.symm.rep i f) = f := by
  refine StableRep.ext (ContinuousMap.ext ?_)
  rintro ⟨pt, b⟩
  induction pt using OnePoint.rec with
  | infty => rfl
  | coe ξ =>
    exact congrArg (fun η => f.toFun (.some η, b)) (Subtype.ext (Φ.symm_apply_apply _))

theorem IsRotation.rep_stab (ρ : IsRotation H S T T' Φ)
    {V W : 𝒰.indexingSet} (i : S.1 ≤ V.1) (j : V.1 ≤ W.1)
    (f : X.StableRep H T' B a V) :
    (ρ.rep i f).stab j = ρ.rep (i.trans j) (f.stab j) := by
  refine StableRep.ext (ContinuousMap.ext ?_)
  rintro ⟨pt, b⟩
  induction pt using OnePoint.rec with
  | infty => exact (StableRep.map_infty _ b).trans (StableRep.map_infty _ b).symm
  | coe ξ =>
    set parts := stabSplit (ρ.rep i f).le j ξ
    have split : (ξ : U) = parts.1 + parts.2 :=
      (congrArg Subtype.val (stabJoin_split (ρ.rep i f).le j ξ)).symm
    have turned : Φ ξ = Φ parts.1 + parts.2 := by
      rw [split, map_add, ρ.fix _ (Submodule.orthogonal_le i parts.2.2.2)]
    rw [StableRep.stab_apply j _ ξ parts.1 parts.2 split]
    show _ = (f.stab j).toFun (.some (ρ.coord (i.trans j) ξ), b)
    rw [StableRep.stab_apply j _ (ρ.coord (i.trans j) ξ) (ρ.coord i parts.1) parts.2 turned]
    rfl

theorem IsRotation.rep_homot (ρ : IsRotation H S T T' Φ)
    {V : 𝒰.indexingSet} (i : S.1 ≤ V.1) {f₁ f₂ : X.StableRep H T' B a V}
    (hom : f₁.Homot f₂) :
    (ρ.rep i f₁).Homot (ρ.rep i f₂) := by
  obtain ⟨K, start, finish, atInfty, onB, equi⟩ := hom
  refine ⟨K.comp ⟨fun x => (x.1, ((ρ.coord i).onePointCongr x.2.1, x.2.2)),
      continuous_fst.prodMk
        (((ρ.coord i).onePointCongr.continuous.comp (continuous_fst.comp continuous_snd)).prodMk
          (continuous_snd.comp continuous_snd))⟩,
    fun x => start _, fun ξ b => finish _ b, fun t b => atInfty t b,
    fun t ξ b hb => onB t _ b hb,
    fun t γ hγ ξ η b hη => equi t γ hγ (ρ.coord i ξ) (ρ.coord i η) b ?_⟩
  show Φ η = 𝒰.act γ (Φ ξ)
  rw [hη, ρ.comm γ hγ]

/-- If a rotation takes `T` to `T'` and the group of the frame `T'` is trivial, so is that of
`T`. -/
theorem IsRotation.subsingleton (ρ : IsRotation H S T T' Φ)
    (triv : Subsingleton (X.StableClasses H T' B a)) :
    Subsingleton (X.StableClasses H T B a) := by
  refine ⟨fun c₁ c₂ => ?_⟩
  obtain ⟨⟨V₁, f₁⟩, rfl⟩ := Quot.exists_rep c₁
  obtain ⟨⟨V₂, f₂⟩, rfl⟩ := Quot.exists_rep c₂
  let M := supIndex (supIndex V₁ V₂) S
  have i : S.1 ≤ M.1 := le_sup_right
  have i₁ : V₁.1 ≤ M.1 := le_sup_left.trans' le_sup_left
  have i₂ : V₂.1 ≤ M.1 := le_sup_left.trans' le_sup_right
  -- it is enough to compare representatives at the level `M`, which contains `S`
  have same : ∀ g₁ g₂ : X.StableRep H T B a M, g₁.cls = g₂.cls := by
    intro g₁ g₂
    obtain ⟨N, j₁, j₂, hom⟩ := (StableRep.cls_eq_cls_iff _ _).1
      (triv.elim (ρ.symm.rep i g₁).cls (ρ.symm.rep i g₂).cls)
    have back := ρ.rep_homot (i.trans j₁) hom
    rw [← ρ.rep_stab i j₁, ← ρ.rep_stab i j₂, ρ.rep_symm, ρ.rep_symm] at back
    exact (g₁.cls_stab j₁).symm.trans (back.cls_eq.trans (g₂.cls_stab j₂))
  change f₁.cls = f₂.cls
  exact (f₁.cls_stab i₁).symm.trans ((same _ _).trans (f₂.cls_stab i₂))

/-- The linear endomorphism of `U` that acts by `θ` on `K` and fixes `Kᗮ` pointwise. -/
def blockMap (K : Submodule ℝ U) [K.HasOrthogonalProjection]
    (θ : ↥K ≃ₗᵢ[ℝ] ↥K) : U →ₗ[ℝ] U :=
  K.subtype.comp
      (θ.toLinearEquiv.toLinearMap.comp K.orthogonalProjectionOnto.toLinearMap) +
    (LinearMap.id - K.starProjection.toLinearMap)

theorem blockMap_apply (K : Submodule ℝ U) [K.HasOrthogonalProjection]
    (θ : ↥K ≃ₗᵢ[ℝ] ↥K) (v : U) :
    blockMap K θ v = θ (K.orthogonalProjectionOnto v) + (v - K.starProjection v) :=
  rfl

theorem blockMap_apply_add (K : Submodule ℝ U) [K.HasOrthogonalProjection]
    (θ : ↥K ≃ₗᵢ[ℝ] ↥K) (k : ↥K) {v : U} (hv : v ∈ Kᗮ) :
    blockMap K θ (k + v) = θ k + v := by
  have inU : K.starProjection ((k : U) + v) = k :=
    Submodule.eq_starProjection_of_mem_orthogonal' k.2 hv rfl
  have inK : K.orthogonalProjectionOnto ((k : U) + v) = k := Subtype.ext inU
  rw [blockMap_apply, inK, inU, add_sub_cancel_left]

theorem blockMap_symm (K : Submodule ℝ U) [K.HasOrthogonalProjection]
    (θ : ↥K ≃ₗᵢ[ℝ] ↥K) (v : U) :
    blockMap K θ.symm (blockMap K θ v) = v := by
  rw [blockMap_apply K θ,
    blockMap_apply_add K θ.symm _ (K.sub_starProjection_mem_orthogonal v),
    θ.symm_apply_apply]
  exact add_sub_cancel _ _

/-- The extension of an isometry `θ` of `K` to an isometry of `U` by the identity on `Kᗮ`. -/
def blockEquiv (K : Submodule ℝ U) [K.HasOrthogonalProjection]
    (θ : ↥K ≃ₗᵢ[ℝ] ↥K) : U ≃ₗᵢ[ℝ] U where
  toLinearEquiv :=
    LinearEquiv.ofLinearMap (blockMap K θ) (blockMap K θ.symm)
      (LinearMap.ext fun x => blockMap_symm K θ.symm x) (LinearMap.ext (blockMap_symm K θ))
  norm_map' x := by
    have off := K.sub_starProjection_mem_orthogonal x
    have whole : (K.orthogonalProjectionOnto x : U) + (x - K.starProjection x) = x :=
      add_sub_cancel _ _
    have isom : ‖((θ (K.orthogonalProjectionOnto x) : ↥K) : U)‖ =
        ‖(K.orthogonalProjectionOnto x : U)‖ := θ.norm_map _
    have pyth := norm_add_sq_eq_norm_sq_add_norm_sq_real
      (Submodule.inner_right_of_mem_orthogonal (K.orthogonalProjectionOnto x).2 off)
    have pyth' := norm_add_sq_eq_norm_sq_add_norm_sq_real
      (Submodule.inner_right_of_mem_orthogonal (θ (K.orthogonalProjectionOnto x)).2 off)
    rw [isom, ← pyth, whole] at pyth'
    exact (mul_self_inj (norm_nonneg _) (norm_nonneg _)).1 pyth'

-- A rotation between two frames of equal dimension on which `H` acts trivially: match them by an
-- isometry, extend it to their sum, and let it fix everything orthogonal to the sum.
theorem exists_isRotation
    (fixT : ∀ γ ∈ H, ∀ x ∈ T.1, 𝒰.act γ x = x) (fixT' : ∀ γ ∈ H, ∀ x ∈ T'.1, 𝒰.act γ x = x)
    (dims : Module.finrank ℝ T.1 = Module.finrank ℝ T'.1) :
    ∃ P Ψ, IsRotation H P T T' Ψ := by
  let P := supIndex T T'
  have finT := T.2.1
  have finT' := T'.2.1
  have finP : FiniteDimensional ℝ ↥P.1 := P.2.1
  have inP : T.1 ≤ P.1 := le_sup_left
  have inP' : T'.1 ≤ P.1 := le_sup_right
  -- the action of `H` on the sum is trivial too
  have fixP : ∀ γ ∈ H, ∀ x ∈ P.1, 𝒰.act γ x = x := by
    intro γ hγ x hx
    obtain ⟨p, hp, p', hp', rfl⟩ := Submodule.mem_sup.1 hx
    rw [map_add, fixT γ hγ p hp, fixT' γ hγ p' hp']
  let ε : ↥T.1 ≃ₗᵢ[ℝ] ↥T'.1 :=
    (stdOrthonormalBasis ℝ T.1).equiv
      (stdOrthonormalBasis ℝ T'.1) (finCongr dims)
  let J : ↥(T.1.comap P.1.subtype) →ₗᵢ[ℝ] ↥P.1 :=
    { toFun := fun p => ⟨ε ⟨(p.1 : U), p.2⟩, inP' (ε ⟨(p.1 : U), p.2⟩).2⟩
      map_add' := fun p q => Subtype.ext <| by
        exact congrArg (fun y : ↥T'.1 => (y : U))
          (map_add ε ⟨(p.1 : U), p.2⟩ ⟨(q.1 : U), q.2⟩)
      map_smul' := fun r p => Subtype.ext <| by
        exact congrArg (fun y : ↥T'.1 => (y : U))
          (ε.toLinearEquiv.map_smul r ⟨(p.1 : U), p.2⟩)
      norm_map' := fun p => ε.norm_map ⟨(p.1 : U), p.2⟩ }
  let θ : ↥P.1 ≃ₗᵢ[ℝ] ↥P.1 := J.extend.toLinearIsometryEquiv rfl
  have onT : ∀ (x : U) (hx : x ∈ T.1), ((θ ⟨x, inP hx⟩ : ↥P.1) : U) = ε ⟨x, hx⟩ := by
    intro x hx
    exact congrArg Subtype.val (J.extend_apply ⟨⟨x, inP hx⟩, hx⟩)
  let Ψ := blockEquiv P.1 θ
  have onSum : ∀ (p : ↥P.1) (o : U), o ∈ P.1ᗮ → Ψ ((p : U) + o) = ((θ p : ↥P.1) : U) + o :=
    fun p _ ho => blockMap_apply_add P.1 θ p ho
  have onP : ∀ p : ↥P.1, Ψ p = θ p := by
    intro p
    have atZero := onSum p 0 (Submodule.zero_mem _)
    rwa [add_zero, add_zero] at atZero
  have onP' : ∀ p : ↥P.1, Ψ.symm p = θ.symm p := by
    intro p
    refine (Ψ.symm_apply_eq).2 ?_
    rw [onP, θ.apply_symm_apply]
  refine ⟨P, Ψ, inP, inP', fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_,
    fun x hx => ?_, fun γ hγ x => ?_⟩
  · have atZero := onSum 0 x hx
    rw [map_zero θ, Submodule.coe_zero, zero_add] at atZero
    exact atZero
  · rw [onP ⟨x, hx⟩]
    exact (θ ⟨x, hx⟩).2
  · rw [onP' ⟨x, hx⟩]
    exact (θ.symm ⟨x, hx⟩).2
  · rw [onP ⟨x, inP hx⟩, onT x hx]
    exact (ε ⟨x, hx⟩).2
  · obtain ⟨⟨p, hp⟩, hit⟩ := ε.surjective ⟨x, hx⟩
    have sent : Ψ p = x :=
      (onP ⟨p, inP hp⟩).trans ((onT p hp).trans (congrArg Subtype.val hit))
    rw [(Ψ.symm_apply_eq).2 sent.symm]
    exact hp
  · obtain ⟨p, hp, o, ho, rfl⟩ := P.1.exists_add_mem_mem_orthogonal x
    rw [map_add (𝒰.act γ), fixP γ hγ p hp, onSum ⟨p, hp⟩ _ (act_mem_orthogonal γ ho),
      onSum ⟨p, hp⟩ o ho, map_add (𝒰.act γ), fixP γ hγ _ (θ ⟨p, hp⟩).2]

-- Removing a point disconnects the line, hence also the complement, which is homeomorphic to it;
-- this forces the complement to have dimension one.
theorem LineData.finrank_eq (D : LineData T T') : Module.finrank ℝ T'.1 =
    Module.finrank ℝ T.1 + 1 := by
  have finT := T.2.1
  have finV := D.V.2.1
  have ntV : Nontrivial ↥D.V.1 := D.e.toEquiv.nontrivial
  have atLeast : 0 < Module.finrank ℝ D.V.1 := Module.finrank_pos
  have atMost : Module.finrank ℝ D.V.1 ≤ 1 := by
    refine not_lt.1 fun big => ?_
    have away : ∀ r : ℝ, r ≠ 0 → D.e.symm r ∈ ({D.e.symm 0}ᶜ : Set ↥D.V.1) :=
      fun r hr same => hr (D.e.symm.injective same)
    have conn := (isConnected_compl_singleton_of_one_lt_rank
      (Module.lt_rank_of_lt_finrank big) (D.e.symm 0)).image D.e D.e.continuous.continuousOn
    have mid : (0 : ℝ) ∈ Set.Icc (-1) 1 := by norm_num
    obtain ⟨p, off, zero⟩ := conn.isPreconnected.ordConnected.out
      ⟨D.e.symm (-1), away (-1) (by norm_num), D.e.apply_symm_apply _⟩
      ⟨D.e.symm 1, away 1 one_ne_zero, D.e.apply_symm_apply _⟩ mid
    exact off (D.e.injective (zero.trans (D.e.apply_symm_apply 0).symm))
  have total := Submodule.finrank_sup_add_finrank_inf_eq T.1 D.V.1
  rw [disjoint_iff.1 D.hTV.disjoint, finrank_bot, add_zero, ← D.hT] at total
  omega

variable (X H) in
/-- Raising both `dim T` and the degree `m` by `k` does not change the group. -/
theorem exists_frame_add (still : ∀ γ, ∀ x ∈ T.1, 𝒰.act γ x = x)
    (m k : ℕ) : ∃ R : 𝒰.indexingSet,
      (∀ γ, ∀ x ∈ R.1, 𝒰.act γ x = x) ∧ Module.finrank ℝ R.1 = Module.finrank ℝ T.1 + k ∧
        Nonempty (X.homotopyGroup H R (m + k) ≃ X.homotopyGroup H T m) := by
  induction k with
  | zero => exact ⟨T, still, rfl, ⟨Equiv.refl _⟩⟩
  | succ l prev =>
    obtain ⟨R, stillR, dimR, ⟨F⟩⟩ := prev
    obtain ⟨⟨R', D⟩⟩ := nonempty_lineData R
    refine ⟨R', fun γ x hx => ?_, by rw [D.finrank_eq, dimR, add_assoc],
      ⟨(lineEquiv D (consFin (m + l))).trans F⟩⟩
    rw [D.hT] at hx
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 hx
    rw [map_add, stillR γ p hp, D.fix γ q hq]

/-- The definition agrees with the source's condition on the integer-graded groups: a degree
`n ≥ 0` is computed at the zero frame, and a degree `-p < 0` at a copy of `ℝ^p` on which the group
acts trivially. -/
theorem isStablyContractible_iff_integer_degrees
    (Y : GPrespectrum.{w₃, u₃, v₃} 𝒰) : Y.IsStablyContractible ↔
      ∀ K : Subgroup G, IsClosed (K : Set G) →
        (∀ n : ℕ, Subsingleton (Y.homotopyGroup K botIndex n)) ∧
          ∀ (p : ℕ) (R : 𝒰.indexingSet), (∀ γ, ∀ x ∈ R.1, 𝒰.act γ x = x) →
            Module.finrank ℝ R.1 = p + 1 → Subsingleton (Y.homotopyGroup K R 0) := by
  have stillBot : ∀ γ, ∀ x ∈ (botIndex : 𝒰.indexingSet).1, 𝒰.act γ x = x := fun γ x hx => by
    rw [(Submodule.mem_bot ℝ).1 hx, map_zero]
  have dimBot : Module.finrank ℝ (botIndex : 𝒰.indexingSet).1 = 0 := finrank_bot ℝ U
  refine ⟨fun contr K hK => ⟨fun n => contr K hK botIndex (fun γ _ => stillBot γ) n,
    fun _ R stillR _ => contr K hK R (fun γ _ => stillR γ) 0⟩, fun graded K hK P stillP n => ?_⟩
  -- trivial frames of the same dimension give the same answer
  have transfer : ∀ R : 𝒰.indexingSet, (∀ γ, ∀ x ∈ R.1, 𝒰.act γ x = x) →
      Module.finrank ℝ R.1 = Module.finrank ℝ P.1 →
      Subsingleton (Y.homotopyGroup K R n) → Subsingleton (Y.homotopyGroup K P n) := by
    intro R stillR dimR triv
    obtain ⟨_, _, ρ⟩ := exists_isRotation stillP (fun γ _ => stillR γ) dimR.symm
    exact ρ.subsingleton triv
  rcases lt_or_ge n (Module.finrank ℝ P.1) with below | above
  · -- the degree is negative
    obtain ⟨Q, stillQ, dimQ⟩ := exists_fixed_index (𝒰 := 𝒰) (Module.finrank ℝ P.1 - n)
    have triv := (graded K hK).2 (Module.finrank ℝ P.1 - n - 1) Q stillQ (by omega)
    obtain ⟨R, stillR, dimR, ⟨F⟩⟩ := exists_frame_add Y K stillQ 0 n
    rw [Nat.zero_add] at F
    exact transfer R stillR (by omega) F.subsingleton
  · -- the degree is at least zero
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' above
    have triv := (graded K hK).1 l
    obtain ⟨R, stillR, dimR, ⟨F⟩⟩ :=
      exists_frame_add Y K (T := botIndex) stillBot l (Module.finrank ℝ P.1)
    exact transfer R stillR (by rw [dimR, dimBot, zero_add]) F.subsingleton

open HT.Witnesses.AlgebraicTopology.Spectrum.Equivariant.HomotopyGroups

/-- Every degree `-p ≤ 0` carries a real condition: for instance, the `p`-fold loops of the sphere
have a non-trivial group in degree `-p`. -/
theorem exists_negative_degree_not_subsingleton
    [DiscreteTopology G] (𝒱 : GUniverse G U) (p : ℕ) :
    ∃ (Y : GPrespectrum.{w₃, u₃, u₃} 𝒱) (R : 𝒱.indexingSet),
      (∀ γ, ∀ x ∈ R.1, 𝒱.act γ x = x) ∧ Module.finrank ℝ R.1 = p ∧
        ¬ Subsingleton (Y.homotopyGroup ⊤ R 0) ∧ ¬ Y.IsStablyContractible := by
  suffices main : ∃ (Y : GPrespectrum.{w₃, u₃, u₃} 𝒱) (R : 𝒱.indexingSet),
      (∀ γ, ∀ x ∈ R.1, 𝒱.act γ x = x) ∧ Module.finrank ℝ R.1 = p ∧
        ¬ Subsingleton (Y.homotopyGroup ⊤ R 0) by
    obtain ⟨Y, R, stillR, dimR, big⟩ := main
    refine ⟨Y, R, stillR, dimR, big, fun contr => big ?_⟩
    have closed : IsClosed ((⊤ : Subgroup G) : Set G) := by
      rw [Subgroup.coe_top]
      exact isClosed_univ
    exact contr ⊤ closed R (fun γ _ => stillR γ) 0
  induction p with
  | zero =>
    refine ⟨sphereGPrespectrum 𝒱, botIndex, fun γ x hx => ?_, finrank_bot ℝ U, fun triv => ?_⟩
    · rw [(Submodule.mem_bot ℝ).1 hx, map_zero]
    · exact sphereUnit_cls_ne_const_cls 𝒱 botIndex botIndex (triv.elim _ _)
  | succ l prev =>
    obtain ⟨Y, Q, stillQ, dimQ, big⟩ := prev
    obtain ⟨R, stillR, dimR, ⟨F⟩⟩ := exists_frame_add Y ⊤ stillQ 0 1
    refine ⟨Y.loop, R, stillR, by rw [dimR, dimQ], fun triv => big ?_⟩
    have bij : Function.Bijective (loopMap Y ⊤ R 0) := loopMap_bijective Y ⊤ R 0
    have trivR : Subsingleton (Y.homotopyGroup ⊤ R (0 + 1)) := bij.2.subsingleton
    exact F.symm.subsingleton

end IntegerDegrees

end CoordinateFree.GPrespectrum

end
end
