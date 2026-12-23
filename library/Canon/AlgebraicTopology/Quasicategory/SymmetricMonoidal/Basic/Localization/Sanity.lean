import Canon.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Basic.Localization
import Canon.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Basic.Localization.Widening.FurtherChecks
import Canon.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Basic.Sanity
import Canon.Lemmas.FoundationalLemmas.Joyal.Isofibration
import Canon.Lemmas.FoundationalLemmas.LocalizationExistence
import Canon.Lemmas.FoundationalLemmas.LocalizationFibre.Detection
import Canon.Lemmas.FoundationalLemmas.LocalizationFibre.Monoid
import Canon.Lemmas.FoundationalLemmas.LocalizationFibre.OverZero
import Canon.Lemmas.FoundationalLemmas.LocalizationFibre.Products
import Canon.Lemmas.FoundationalLemmas.LocalizationFibre.Sphere
import Canon.Lemmas.FoundationalLemmas.LocalizationFibre.SplitMonoLocalization
import Canon.Lemmas.FoundationalLemmas.LocalizationFibre.Universal
import Canon.Lemmas.FoundationalLemmas.MaxOrder.Localization
import Canon.Lemmas.FoundationalLemmas.MaxOrder.StrictProduct
import Canon.Lemmas.InfinityCat.ArrowCollapse
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.SectionLocalization
import Canon.Models.NatOrderTensor

/-!
# Symmetric monoidal Dwyer–Kan localizations: examples and properties

Localizations exist and are unique up to equivalence over `N(Fin∗)`; their structure maps are the
categorical fibrations; `i` inverts `W`, every family of weak equivalences and nothing over a map
that is not an isomorphism, is essentially surjective and has the universal property over
`N(Fin∗)`.

For the maximum order on `ℕ`, with `W` the inequalities that keep positivity, an edge over `⟨n⟩`
is inverted exactly when all its members lie in `W`, `i` is symmetric monoidal and the underlying
category is the localization at `W`. A monoid, a strict class of inequalities, self maps and a
two-sphere separate `W^⊗` and the universal property from weaker conditions.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite SSet HomotopicalAlgebra

noncomputable section

namespace SymmetricMonoidalBasicSanity

/-- `C^⊗ ⟶ C[W⁻¹]^⊗` inverts every edge over `id_⟨0⟩` (these lie in `W^⊗`, not in
`W`). -/
theorem loc_inverts_zero {O : SSet.{u}} {p : O ⟶ finPointedNerve.{u}}
    {W : (underlyingCategory p) _⦋1⦌ → Prop} (L : SymmetricMonoidalLocalization p W)
    (e : O _⦋1⦌)
    (he : p.app _ e = finStarEdge (𝟙 (FinPointed.of 0))) :
    L.total.IsInvertibleEdge (L.loc.app _ e) :=
  L.isLocalization.1 e (isTensorWeakEquivalence_zero p W e he)

/-- The structure map `C[W⁻¹]^⊗ ⟶ N(Fin∗)` is an inner fibration. -/
theorem localization_innerFibration {O : SSet.{u}} {p : O ⟶ finPointedNerve.{u}}
    {W : (underlyingCategory p) _⦋1⦌ → Prop} (L : SymmetricMonoidalLocalization p W) :
    innerFibrations L.proj :=
  L.isIsofibration.1

/-- The edge `id_⟨n⟩` of `N(Fin∗)` is the degenerate edge at `⟨n⟩`. -/
theorem finStarEdge_id (n : ℕ) :
    finStarEdge.{u} (𝟙 (FinPointed.of n)) = finPointedNerve.σ 0 (finStarVertex n) :=
  ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl (by simp; rfl))

/-- For the unit, every edge of `W^⊗` is degenerate, so any map sends it to an
invertible edge. -/
theorem isInvertibleEdge_of_isTensorWeakEquivalence_id {E : SSet.{u}}
    {W : (underlyingCategory (𝟙 finPointedNerve.{u})) _⦋1⦌ → Prop}
    (G : finPointedNerve.{u} ⟶ E)
    {e : finPointedNerve.{u} _⦋1⦌} (he : IsTensorWeakEquivalence (𝟙 _) W e) :
    E.IsInvertibleEdge (G.app _ e) := by
  obtain ⟨n, hn, -⟩ := he
  rw [NatTrans.id_app, types_id_apply, finStarEdge_id] at hn
  rw [hn]
  change E.IsInvertibleEdge (G.app _ (finPointedNerve.map (SimplexCategory.σ 0).op _))
  rw [NatTrans.naturality_apply]
  exact ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩

/-- The degenerate case (every edge of `W^⊗` is degenerate, nothing is inverted): the identity
`N(Fin∗) ⟶ N(Fin∗)` is `C[W⁻¹]^⊗` for the unit, for any `W`. -/
def idLocalization (W : (underlyingCategory (𝟙 finPointedNerve.{u})) _⦋1⦌ → Prop) :
    SymmetricMonoidalLocalization (𝟙 finPointedNerve.{u}) W where
  total := finPointedNerve
  proj := 𝟙 _
  loc := 𝟙 _
  loc_proj := Category.id_comp _
  isIsofibration := ⟨MorphismProperty.id_mem _ _, fun _ e he hi => ⟨e, he, rfl, hi⟩⟩
  isLocalization := by
    refine ⟨fun _ he => isInvertibleEdge_of_isTensorWeakEquivalence_id (𝟙 _) he,
      fun E _ => ?_⟩
    simp only [MonoidalClosed.pre_id, NatTrans.id_app, CategoryTheory.Functor.map_id,
      Cat.Hom.id_toFunctor]
    exact ⟨inferInstance, inferInstance, fun G => ⟨fun _ _ he =>
      isInvertibleEdge_of_isTensorWeakEquivalence_id _ he,
        fun _ => Functor.obj_mem_essImage (𝟭 _) (SSet.hoObj G)⟩⟩

/-- A `C[W⁻¹]^⊗` in the module's rendering exists exactly when there are a quasi-category `T`,
an isofibration `q : T ⟶ N(Fin∗)` and a map `i : C^⊗ ⟶ T` with `i ≫ q = p` and
`IsLocalizationAt (IsTensorWeakEquivalence p W) i`; this holds for every `p`.
The clauses on `q` and `i` are the structure's own fields; the quasi-category clause is
derived from them.
The source assumes `C^⊗` symmetric monoidal and states the ∞-category clause; the universal
property behind `IsLocalizationAt` is `loc_universal_property` below.
See more: Nikolaus–Scholze, On topological cyclic homology, Definition A.4, p. 133. -/
theorem nonempty_symmetricMonoidalLocalization_iff {O : SSet.{u}}
    (p : O ⟶ finPointedNerve.{u}) (W : (underlyingCategory p) _⦋1⦌ → Prop) :
    Nonempty (SymmetricMonoidalLocalization p W) ↔
      ∃ (T : SSet.{u}) (_ : T.Quasicategory) (q : T ⟶ finPointedNerve.{u}) (i : O ⟶ T),
        i ≫ q = p ∧ IsIsofibration q ∧ IsLocalizationAt (IsTensorWeakEquivalence p W) i := by
  constructor
  · rintro ⟨L⟩
    exact ⟨L.total, L.quasicategory_total, L.proj, L.loc, L.loc_proj, L.isIsofibration,
      L.isLocalization⟩
  · rintro ⟨T, -, q, i, h₁, h₂, h₃⟩
    exact ⟨⟨T, q, i, h₁, h₂, h₃⟩⟩

/-- The empty simplicial subset of `N(Fin∗)` has no simplices. -/
theorem bot_finPointedNerve_isEmpty {n : SimplexCategoryᵒᵖ}
    (x : (⊥ : finPointedNerve.{u}.Subcomplex).toSSet.obj n) : False := by
  simpa using x.2

/-- The empty map `∅ ⟶ N(Fin∗)` is not a symmetric monoidal ∞-category: it has no vertex over
`⟨0⟩`, whereas an ∞-operad has one lying over `⟨0⟩` for the empty family of colours.
See more: Nikolaus–Scholze, On topological cyclic homology, Definition A.1, p. 132. -/
theorem not_isSymmetricMonoidalInfinityCategory_bot :
    ¬ IsSymmetricMonoidalInfinityCategory (⊥ : finPointedNerve.{u}.Subcomplex).ι := by
  rintro ⟨-, -, -, -, h⟩
  obtain ⟨x, -⟩ := h 0 Fin.elim0 (fun i => i.elim0)
  exact bot_finPointedNerve_isEmpty x

/-- Outside the source's setting: the empty map `∅ ⟶ N(Fin∗)`, which is not symmetric monoidal,
is its own `C[W⁻¹]^⊗` for every `W`, with `i` the identity. -/
def botLocalization
    (W : (underlyingCategory (⊥ : finPointedNerve.{u}.Subcomplex).ι) _⦋1⦌ → Prop) :
    SymmetricMonoidalLocalization (⊥ : finPointedNerve.{u}.Subcomplex).ι W where
  total := (⊥ : finPointedNerve.{u}.Subcomplex).toSSet
  proj := (⊥ : finPointedNerve.{u}.Subcomplex).ι
  loc := 𝟙 _
  loc_proj := Category.id_comp _
  isIsofibration := by
    refine ⟨fun _ _ f hf => ?_, fun x => (bot_finPointedNerve_isEmpty x).elim⟩
    cases hf with
    | intro i _ _ =>
      exact ⟨fun {a _} _ =>
        (bot_finPointedNerve_isEmpty (a.app _ (horn.const _ i 0 (op ⦋0⦌)))).elim⟩
  isLocalization := by
    refine ⟨fun e => (bot_finPointedNerve_isEmpty e).elim, fun E _ => ?_⟩
    simp only [MonoidalClosed.pre_id, NatTrans.id_app, CategoryTheory.Functor.map_id,
      Cat.Hom.id_toFunctor]
    exact ⟨inferInstance, inferInstance, fun G => ⟨fun _ e => (bot_finPointedNerve_isEmpty e).elim,
        fun _ => Functor.obj_mem_essImage (𝟭 _) (SSet.hoObj G)⟩⟩

/-- Some `p : O ⟶ N(Fin∗)` that is not a symmetric monoidal ∞-category has a `C[W⁻¹]^⊗` for
every `W`, so the structure is wider than the source's setting. The witness is the empty map. -/
theorem exists_symmetricMonoidalLocalization_not_symmetricMonoidal :
    ∃ (O : SSet.{u}) (p : O ⟶ finPointedNerve.{u}), ¬ IsSymmetricMonoidalInfinityCategory p ∧
      ∀ W : (underlyingCategory p) _⦋1⦌ → Prop, Nonempty (SymmetricMonoidalLocalization p W) :=
  ⟨_, (⊥ : finPointedNerve.{u}.Subcomplex).ι, not_isSymmetricMonoidalInfinityCategory_bot,
    fun W => ⟨botLocalization W⟩⟩


/-- The walking arrow over `⟨0⟩` has the point as localization: its edge `0 ⟶ 1`, which has no
inverse, becomes invertible. -/
theorem exists_localization_inverts_arrow
    (W : (underlyingCategory (const (finStarVertex.{0} 0) :
      nerve (Fin 2) ⟶ finPointedNerve.{0})) _⦋1⦌ → Prop) :
    ¬ (nerve (Fin 2)).IsInvertibleEdge (ComposableArrows.mk₁ (homOfLE (Fin.zero_le (1 : Fin 2)))) ∧
      ∃ L : SymmetricMonoidalLocalization _ W, L.total = nerve (Fin 1) ∧
        ∀ e, L.total.IsInvertibleEdge (L.loc.app _ e) := by
  refine ⟨fun ⟨I⟩ => ?_, ?_⟩
  · have hle : I.inv.edge.obj 0 ≤ I.inv.edge.obj 1 := leOfHom I.inv.edge.hom
    have hs : I.inv.edge.obj 0 = (1 : Fin 2) := congrArg (fun v => v.obj 0) I.inv.src_eq
    have ht : I.inv.edge.obj 1 = (0 : Fin 2) := congrArg (fun v => v.obj 0) I.inv.tgt_eq
    rw [hs, ht] at hle
    exact absurd hle (show ¬ (1 : Fin 2) ≤ 0 by decide)
  · have hS : IsTensorWeakEquivalence (const (finStarVertex.{0} 0) :
        nerve (Fin 2) ⟶ finPointedNerve.{0}) W = fun _ => True := funext fun e => eq_true
      (isTensorWeakEquivalence_zero _ W e
        (FoundationalLemmas.LocalizationFibre.eq_of_obj_zero _ _ (fun _ => rfl)
        fun i => by fin_cases i <;> rfl))
    have h := isLocalizationAt_collapse
    exact ⟨{ total := nerve (Fin 1), proj := const (finStarVertex 0), loc := arrowToPoint
             loc_proj := rfl
             isIsofibration := FoundationalLemmas.LocalizationFibre.isIsofibration_zero _
             isLocalization := hS ▸ h }, rfl, fun e => h.1 e trivial⟩

/-- An object of `C^⊗` over `⟨n⟩` gives an object of `C[W⁻¹]^⊗` over `⟨n⟩`. -/
theorem exists_vertex_over {O : SSet.{u}} {p : O ⟶ finPointedNerve.{u}}
    {W : (underlyingCategory p) _⦋1⦌ → Prop} (L : SymmetricMonoidalLocalization p W)
    (v : O _⦋0⦌) (n : ℕ) (hv : p.app _ v = finStarVertex n) :
    ∃ w : L.total _⦋0⦌, L.proj.app _ w = finStarVertex n := by
  exact ⟨L.loc.app _ v, (congrArg (fun φ => φ.app _ v) L.loc_proj).trans hv⟩

/-- An invertible based map out of `⟨n⟩` lifts to an invertible edge of `C[W⁻¹]^⊗`, as soon
as `C^⊗` has an object over `⟨n⟩`. -/
theorem exists_edge_over_iso {O : SSet.{u}} {p : O ⟶ finPointedNerve.{u}}
    {W : (underlyingCategory p) _⦋1⦌ → Prop} (L : SymmetricMonoidalLocalization p W)
    (v : O _⦋0⦌) (n : ℕ) (hv : p.app _ v = finStarVertex n)
    (f : FinPointed.of n ≅ FinPointed.of n) :
    ∃ e : L.total _⦋1⦌, L.proj.app _ e = finStarEdge f.hom ∧ L.total.IsInvertibleEdge e := by
  obtain ⟨w, hw⟩ := exists_vertex_over L v n hv
  have hid : ∀ y : finPointedNerve.{u} _⦋0⦌, (Edge.id y).edge.down.hom = 𝟙 _ :=
    fun y => y.down.map_id _
  obtain ⟨e, -, he, hi⟩ := L.isIsofibration.2 w (finStarEdge f.hom) (by
    rw [hw]
    exact ULift.ext _ _ (ComposableArrows.ext₀ rfl))
    ⟨{ inv := Edge.mk (finStarEdge f.inv) (ULift.ext _ _ (ComposableArrows.ext₀ rfl))
          (ULift.ext _ _ (ComposableArrows.ext₀ rfl))
       homInvId := Edge.CompStruct.mk (ULift.up (ComposableArrows.mk₂ f.hom f.inv))
         (ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl (by simp; rfl)))
         (ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl (by simp; rfl)))
         (ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl (by
           refine f.hom_inv_id.trans ?_
           rw [hid]
           simp
           rfl)))
       invHomId := Edge.CompStruct.mk (ULift.up (ComposableArrows.mk₂ f.inv f.hom))
         (ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl (by simp; rfl)))
         (ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl (by simp; rfl)))
         (ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl (by
           refine f.inv_hom_id.trans ?_
           rw [hid]
           simp
           rfl))) }⟩
  exact ⟨e, he, hi⟩

/-- The edge of an isomorphism in the nerve of a small category is invertible. -/
theorem isInvertibleEdge_mk₁_of_isIso {C : Type} [Category.{0} C] {a b : C} (f : a ⟶ b)
    [IsIso f] :
    (SSet.uliftFunctor.{0}.obj (nerve C)).IsInvertibleEdge (ULift.up (ComposableArrows.mk₁ f)) :=
  InfinityCat.LocalizationExistence.isInvertibleEdge_app
    ({ app := fun _ => ↾ULift.up } : nerve C ⟶ SSet.uliftFunctor.{0}.obj (nerve C))
    (isInvertibleEdge_nerve_mk₁ f)

open NatGammaTensor in
/-- In the symmetric monoidal category `(ℕ, +)^⊗` every edge over an isomorphism of `Fin∗` is
invertible. -/
theorem isInvertibleEdge_of_natProj_isIso (e : natTotal _⦋1⦌)
    (h : IsIso (natProj.app _ e).down.hom) : natTotal.IsInvertibleEdge e := by
  obtain ⟨e⟩ := e
  obtain ⟨x, y, φ, rfl⟩ := ComposableArrows.mk₁_surjective e
  have : IsIso φ.1 := h
  have : IsIso φ :=
    ⟨⟨⟨inv φ.1, by
      have hy : natGamma.map φ.1 x.2 = y.2 := φ.2
      calc natGamma.map (inv φ.1) y.2
          = natGamma.map (inv φ.1) (natGamma.map φ.1 x.2) :=
            congrArg (fun t => natGamma.map (inv φ.1) t) hy.symm
        _ = natGamma.map (φ.1 ≫ inv φ.1) x.2 :=
            (CategoryTheory.Functor.map_comp_apply natGamma φ.1 (inv φ.1) x.2).symm
        _ = natGamma.map (𝟙 x.1) x.2 :=
            congrArg (fun g => natGamma.map g x.2) (IsIso.hom_inv_id φ.1)
        _ = x.2 := by rw [CategoryTheory.Functor.map_id]; rfl⟩,
      CategoryOfElements.ext _ _ _ (IsIso.hom_inv_id φ.1),
      CategoryOfElements.ext _ _ _ (IsIso.inv_hom_id φ.1)⟩⟩
  exact isInvertibleEdge_mk₁_of_isIso φ

open NatGammaTensor in
/-- A localization of the source's kind: the symmetric monoidal category `(ℕ, +)^⊗`, which is not
the unit, is its own localization at every `W`, because the weak equivalences of a discrete
category are already invertible. -/
theorem exists_localization_natProj (W : (underlyingCategory natProj) _⦋1⦌ → Prop) :
    IsSymmetricMonoidalInfinityCategory natProj ∧
      ∃ L : SymmetricMonoidalLocalization natProj W, L.total = natTotal ∧ L.proj ≍ natProj := by
  have hW : ∀ e, IsTensorWeakEquivalence natProj W e → natTotal.IsInvertibleEdge e := by
    rintro e ⟨n, hn, -⟩
    refine isInvertibleEdge_of_natProj_isIso e ?_
    rw [hn]
    exact (inferInstance : IsIso (𝟙 (FinPointed.of n)))
  refine ⟨isSymmetricMonoidal_natProj, ⟨{
    total := natTotal
    proj := natProj
    loc := 𝟙 _
    loc_proj := Category.id_comp _
    isIsofibration := ?_
    isLocalization := ?_ }, rfl, HEq.rfl⟩⟩
  · refine ⟨isSymmetricMonoidal_natProj.1.1, fun x e he hi => ?_⟩
    have h0 : (x.down.obj 0).1 = e.down.obj 0 :=
      congrArg (fun v : finPointedNerve.{0} _⦋0⦌ => (v.down.obj 0 : FinPointed)) he.symm
    refine ⟨ULift.up (liftSimplex e.down _ h0),
      ULift.ext _ _ (ComposableArrows.ext₀ (liftSimplex_obj_zero e.down _ h0)),
      ULift.ext _ _ (liftSimplex_π _ _ h0), isInvertibleEdge_of_natProj_isIso _ ?_⟩
    rw [show natProj.app _ (ULift.up (liftSimplex e.down _ h0)) = e from
      ULift.ext _ _ (liftSimplex_π _ _ h0)]
    exact isIso_of_isInvertibleEdge_finPointedNerve e hi
  · refine ⟨hW, fun E _ => ?_⟩
    simp only [MonoidalClosed.pre_id, NatTrans.id_app, CategoryTheory.Functor.map_id,
      Cat.Hom.id_toFunctor]
    refine ⟨inferInstance, inferInstance, fun G => ⟨fun _ e he => ?_,
      fun _ => Functor.obj_mem_essImage (𝟭 _) (SSet.hoObj G)⟩⟩
    obtain ⟨I⟩ := hW e he
    exact ⟨(I.map (homOfVertex G)).ofEq rfl⟩

/-! ### The universal property -/

/-- The universal property of the Dwyer–Kan localization: for every quasi-category `E`, composition
with `C^⊗ ⟶ C[W⁻¹]^⊗` is an equivalence of quasi-categories from `Fun(C[W⁻¹]^⊗, E)` to the full
subcategory of `Fun(C^⊗, E)` on the functors that invert every edge of `W^⊗`. -/
theorem loc_universal_property {O : SSet.{u}} {p : O ⟶ finPointedNerve.{u}}
    (hp : IsSymmetricMonoidalInfinityCategory p) {W : (underlyingCategory p) _⦋1⦌ → Prop}
    (L : SymmetricMonoidalLocalization p W) (E : SSet.{u}) [Quasicategory E] :
    ∃ P : (ihom L.total).obj E ⟶ (fullSubcomplex ((ihom O).obj E)
        {G | ∀ e, IsTensorWeakEquivalence p W e →
          E.IsInvertibleEdge ((homOfVertex G).app _ e)} : SSet.{u}),
      P ≫ (fullSubcomplex _ _).ι = (pre L.loc).app E ∧ InfinityCat.IsEquivalence P := by
  have := quasicategory_of_innerFibrations_finPointedNerve p hp.2.1
  have := L.quasicategory_total
  exact InfinityCat.exists_isEquivalence_restriction L.isLocalization

/-! ### `W^⊗` and the localization for the ordered natural numbers under addition -/

section NatOrder

open NatOrderTensor

/-- The morphism over `id_⟨n⟩` from a family to a larger one. -/
def leHom {n : ℕ} {a b : Fin n → ℕ} (h : a ≤ b) :
    (⟨FinPointed.of n, a⟩ : NatOrderTensor.Family) ⟶ ⟨FinPointed.of n, b⟩ :=
  ⟨𝟙 _, (NatGammaTensor.push_id _ _).le.trans h⟩

/-- In `(ℕ, ≤, +)^⊗` a morphism `(a₁, …, aₙ) ≤ (b₁, …, bₙ)` over `id_⟨n⟩` lies in `W^⊗` exactly
when all of its `n` components `aᵢ ≤ bᵢ` lie in `W`. -/
theorem isTensorWeakEquivalence_le_iff (W : (underlyingCategory leProj) _⦋1⦌ → Prop) {n : ℕ}
    {a b : Fin n → ℕ} (h : a ≤ b) :
    IsTensorWeakEquivalence leProj W (leEdge (leHom h)) ↔ ∀ i, ∃ w, W w ∧
      (underlyingι leProj).app _ w = leEdge (leHom (show (fun _ : Fin 1 => a i) ≤ fun _ => b i
        from fun _ => h i)) := by
  have htarget : ∀ {m : ℕ} (v : Fin m → ℕ) (i : Fin m) {c : leTotal _⦋1⦌},
      IsCocartesianEdge leProj c → leProj.app _ c = finStarEdge (FinPointed.proj m i) →
      c.down.obj 0 = ⟨FinPointed.of m, v⟩ → c.down.obj 1 = single (v i) := by
    intro m v i c hc hc' h0
    obtain ⟨a', b', f, hf, rfl⟩ := exists_leEdge_eq _ c hc'
    obtain rfl : a' = v := eq_of_heq (NatOrderTensor.Family.mk.inj h0).2
    have hb : b' = NatGammaTensor.push (FinPointed.proj m i) a' := hf ▸ (isCocartesianEdge_leEdge_iff f).1 hc
    exact congrArg (NatOrderTensor.Family.mk _) (hb.trans (funext fun k => push_proj_apply i a' k))
  have hthin : ∀ {m : ℕ} {v v' : Fin m → ℕ} (hv : v ≤ v') {e : leTotal _⦋1⦌},
      e.down.obj 0 = ⟨FinPointed.of m, v⟩ → e.down.obj 1 = ⟨FinPointed.of m, v'⟩ →
      leProj.app _ e = finStarEdge (𝟙 (FinPointed.of m)) → e = leEdge (leHom hv) := by
    intro m v v' hv e h0 h1 he
    obtain ⟨a', b', f, hf, rfl⟩ := exists_leEdge_eq _ e he
    obtain rfl : a' = v := eq_of_heq (NatOrderTensor.Family.mk.inj h0).2
    obtain rfl : b' = v' := eq_of_heq (NatOrderTensor.Family.mk.inj h1).2
    rw [show f = leHom hv from Subtype.ext hf]
  constructor
  · rintro ⟨m, hm, hall⟩ i
    obtain rfl : n = m := congrArg (fun z : finPointedNerve.{0} _⦋1⦌ => (z.down.obj 0 : ℕ))
      ((leProj_leEdge (leHom h)).symm.trans hm)
    obtain ⟨c, c', w, σ, σ', hc, hc', hcp, hcp', hw, hσ2, hσ0, hσ2', hσ0', hσ1⟩ := hall i
    have v0 : ∀ (τ : leTotal _⦋2⦌), (leTotal.δ 2 τ).down.obj 0 = τ.down.obj 0 ∧
        (leTotal.δ 2 τ).down.obj 1 = τ.down.obj 1 ∧ (leTotal.δ 0 τ).down.obj 0 = τ.down.obj 1 ∧
        (leTotal.δ 0 τ).down.obj 1 = τ.down.obj 2 ∧ (leTotal.δ 1 τ).down.obj 0 = τ.down.obj 0 ∧
        (leTotal.δ 1 τ).down.obj 1 = τ.down.obj 2 := fun τ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := v0 σ
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := v0 σ'
    rw [hσ2] at p1 p2
    rw [hσ0] at p3 p4
    rw [hσ2'] at q1 q2
    rw [hσ0'] at q3 q4
    have hcc : c.down.obj 0 = ⟨FinPointed.of n, a⟩ := by
      rw [q1, ← q5, ← hσ1, p5, ← p1]; rfl
    have ht := htarget a i hc hcp hcc
    have ht' := htarget b i hc' hcp' (by rw [p3, ← p2]; rfl)
    refine ⟨w, hw, hthin _ ?_ ?_ ?_⟩
    · rw [q3, ← q2]; exact ht
    · rw [q4, ← q6, ← hσ1, p6, ← p4]; exact ht'
    · have hι := congrArg (fun φ => φ.app _ w) (underlyingι_comp leProj)
      exact hι.trans (ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl (by simp; rfl)))
  · intro hall
    refine ⟨n, leProj_leEdge _, fun i => ?_⟩
    obtain ⟨w, hw, hw'⟩ := hall i
    let g := leHom (show (fun _ : Fin 1 => a i) ≤ fun _ => b i from fun _ => h i)
    refine ⟨leEdge (toMember a i), leEdge (toMember b i), w,
      ULift.up (ComposableArrows.mk₂ (leHom h) (toMember b i)),
      ULift.up (ComposableArrows.mk₂ (toMember a i) g),
      (isCocartesianEdge_leEdge_iff _).2 (funext fun k => (push_proj_apply i a k).symm),
      (isCocartesianEdge_leEdge_iff _).2 (funext fun k => (push_proj_apply i b k).symm),
      leProj_leEdge _, leProj_leEdge _, hw, congrArg ULift.up (nerve.δ₂_mk₂_eq _ _),
      congrArg ULift.up (nerve.δ₀_mk₂_eq _ _), congrArg ULift.up (nerve.δ₂_mk₂_eq _ _), ?_, ?_⟩
    · rw [hw']
      exact congrArg ULift.up (nerve.δ₀_mk₂_eq (toMember a i) g)
    · refine congrArg ULift.up ((nerve.δ₁_mk₂_eq (leHom h) (toMember b i)).trans
        (Eq.trans ?_ (nerve.δ₁_mk₂_eq (toMember a i) g).symm))
      exact congrArg ComposableArrows.mk₁ (Subtype.ext
        ((Category.id_comp _).trans (Category.comp_id _).symm))

/-- A morphism of `(ℕ, ≤, +)^⊗` over `id_⟨n⟩` is in `W^⊗` for the class `W` of all edges, and for
`n ≥ 1` not for the empty class. -/
theorem isTensorWeakEquivalence_le_top_and_bot {n : ℕ} {a b : Fin n → ℕ} (h : a ≤ b) :
    IsTensorWeakEquivalence leProj (fun _ => True) (leEdge (leHom h)) ∧
      (0 < n → ¬ IsTensorWeakEquivalence leProj (fun _ => False) (leEdge (leHom h))) := by
  refine ⟨(isTensorWeakEquivalence_le_iff _ h).2 fun i => ?_, fun hn hW => ?_⟩
  · let g := leHom (show (fun _ : Fin 1 => a i) ≤ fun _ => b i from fun _ => h i)
    have hg : SSet.yonedaEquiv.symm (leEdge g) ≫ leProj = const (finStarVertex 1) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact (leProj_leEdge g).trans (ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl (by simp; rfl)))
    obtain ⟨l, hl, -⟩ := existsUnique_comp_underlyingι leProj _ hg
    refine ⟨SSet.yonedaEquiv l, trivial, ?_⟩
    rw [← SSet.yonedaEquiv_comp, hl, Equiv.apply_symm_apply]
  · obtain ⟨w, hw, -⟩ := (isTensorWeakEquivalence_le_iff _ h).1 hW ⟨0, hn⟩
    exact hw

/-- The edge `0 ≤ 1` of the underlying category of `(ℕ, ≤, +)^⊗`. -/
def zeroLeOne : leTotal _⦋1⦌ :=
  leEdge (leHom (show (fun _ : Fin 1 => 0) ≤ fun _ => 1 from fun _ => Nat.zero_le 1))

/-- The edge `0 ≤ 1` has no inverse in `(ℕ, ≤, +)^⊗`. -/
theorem not_isInvertibleEdge_zeroLeOne : ¬ leTotal.IsInvertibleEdge zeroLeOne := by
  rintro ⟨I⟩
  have hiso := isIso_of_isInvertibleEdge_finPointedNerve (leProj.app _ I.inv.edge)
    ⟨(({ inv := _, homInvId := I.invHomId, invHomId := I.homInvId } :
      I.inv.InvStruct).map leProj).ofEq rfl⟩
  revert hiso
  obtain ⟨⟨e⟩, hs, ht⟩ := I.inv
  obtain ⟨x, y, φ, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain rfl : x = ⟨FinPointed.of 1, fun _ => 1⟩ :=
    congrArg (fun v : leTotal _⦋0⦌ => v.down.obj 0) hs
  obtain rfl : y = ⟨FinPointed.of 1, fun _ => 0⟩ :=
    congrArg (fun v : leTotal _⦋0⦌ => v.down.obj 0) ht
  intro hiso
  have h := φ.2 0
  simp only [NatGammaTensor.push] at h
  have hu : ∀ v : Option (Fin 1), v ≠ none → v = some 0 := by decide
  have : IsIso φ.1 := hiso
  by_cases hφ : φ.1.hom.toFun (some 0) = none
  · have h1 := congrArg (fun f => f.hom.toFun (some 0)) (IsIso.hom_inv_id φ.1)
    change (inv φ.1).hom.toFun (φ.1.hom.toFun (some 0)) = some 0 at h1
    rw [hφ, (inv φ.1).hom.map_point] at h1
    exact Option.some_ne_none _ h1.symm
  · have := hu _ hφ
    simp [this] at h

/-- The map `(ℕ, ≤, +)^⊗ ⟶ N(Fin∗)` is a categorical fibration. -/
theorem isIsofibration_leProj : IsIsofibration leProj := by
  refine ⟨isSymmetricMonoidal_leProj.2.1, fun x e he hi => ?_⟩
  obtain ⟨x⟩ := x
  obtain ⟨⟨X, v⟩, rfl⟩ := ComposableArrows.mk₀_surjective x
  have := isIso_of_isInvertibleEdge_finPointedNerve e hi
  obtain ⟨e⟩ := e
  obtain ⟨X', Y, φ, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain rfl : X' = X := congrArg (fun z : finPointedNerve.{0} _⦋0⦌ => z.down.obj 0) he
  have : IsIso φ := this
  let f : (⟨X', v⟩ : NatOrderTensor.Family) ⟶ ⟨Y, NatGammaTensor.push φ v⟩ := ⟨φ, le_rfl⟩
  have : IsIso f := ⟨⟨⟨inv φ, by
    rw [← NatGammaTensor.push_comp, IsIso.hom_inv_id, NatGammaTensor.push_id]⟩,
      Subtype.ext (IsIso.hom_inv_id φ), Subtype.ext (IsIso.inv_hom_id φ)⟩⟩
  exact ⟨leEdge f, ULift.ext _ _ (ComposableArrows.ext₀ rfl), leProj_leEdge f,
    isInvertibleEdge_mk₁_of_isIso f⟩

/-- With no weak equivalences nothing changes: `(ℕ, ≤, +)^⊗` is its own localization, in which
`0 ≤ 1` still has no inverse. -/
theorem exists_localization_le_bot :
    ∃ L : SymmetricMonoidalLocalization leProj (fun _ => False),
      ¬ L.total.IsInvertibleEdge (L.loc.app _ zeroLeOne) := by
  have hW : ∀ e, IsTensorWeakEquivalence leProj (fun _ => False) e →
      leTotal.IsInvertibleEdge e := by
    rintro e ⟨n, hn, hall⟩
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · obtain ⟨a, b, f, hf, rfl⟩ := exists_leEdge_eq _ e hn
      obtain rfl : a = b := funext fun i => i.elim0
      have : f = 𝟙 _ := Subtype.ext hf
      subst this
      exact isInvertibleEdge_mk₁_of_isIso _
    · obtain ⟨_, _, w, _, _, _, _, _, _, hw, -⟩ := hall ⟨0, hpos⟩
      exact hw.elim
  refine ⟨{
    total := leTotal
    proj := leProj
    loc := 𝟙 _
    loc_proj := Category.id_comp _
    isIsofibration := isIsofibration_leProj
    isLocalization := ⟨hW, fun E _ => ?_⟩ }, not_isInvertibleEdge_zeroLeOne⟩
  simp only [MonoidalClosed.pre_id, NatTrans.id_app, CategoryTheory.Functor.map_id,
    Cat.Hom.id_toFunctor]
  refine ⟨inferInstance, inferInstance, fun G => ⟨fun _ e he => ?_,
    fun _ => Functor.obj_mem_essImage (𝟭 _) (SSet.hoObj G)⟩⟩
  obtain ⟨I⟩ := hW e he
  exact ⟨(I.map (homOfVertex G)).ofEq rfl⟩

/-- The zero families, a section of `(ℕ, ≤, +)^⊗ ⟶ N(Fin∗)`. -/
def zeroFamilies : FinPointed ⥤ NatOrderTensor.Family where
  obj X := ⟨X, fun _ => 0⟩
  map f := ⟨f, fun j => by simp [NatGammaTensor.push]⟩

/-- A localization with a nontrivial `W` in a symmetric monoidal category: inverting all edges
of `(ℕ, ≤, +)` leaves the point, `N(Fin∗)`, and the edge `0 ≤ 1`, which had no inverse, is
inverted. -/
theorem exists_localization_le_top :
    IsSymmetricMonoidalInfinityCategory leProj ∧ ¬ leTotal.IsInvertibleEdge zeroLeOne ∧
      ∃ L : SymmetricMonoidalLocalization leProj (fun _ => True),
        L.total = finPointedNerve.{0} ∧
          L.total.IsInvertibleEdge (L.loc.app _ zeroLeOne) := by
  refine ⟨isSymmetricMonoidal_leProj, not_isInvertibleEdge_zeroLeOne, ?_⟩
  have : Quasicategory leTotal :=
    quasicategory_of_innerFibrations_finPointedNerve leProj isSymmetricMonoidal_leProj.2.1
  let α : forget ⋙ zeroFamilies ⟶ 𝟭 NatOrderTensor.Family :=
    { app := fun x => ⟨𝟙 _, (NatGammaTensor.push_id _ _).le.trans fun _ => Nat.zero_le _⟩
      naturality := fun _ _ f => Subtype.ext
        ((Category.comp_id f.1).trans (Category.id_comp f.1).symm) }
  have h := isLocalizationAt_tensorWeakEquivalence_of_section forget zeroFamilies rfl α
    (fun _ => True) fun x => (isTensorWeakEquivalence_le_top_and_bot
      (a := fun _ => 0) (b := x.val) fun _ => Nat.zero_le _).1
  exact ⟨{
    total := finPointedNerve
    proj := 𝟙 _
    loc := leProj
    loc_proj := Category.comp_id _
    isIsofibration := ⟨MorphismProperty.id_mem _ _,
      fun _ e he hi => ⟨e, he, rfl, hi⟩⟩
    isLocalization := h }, rfl, h.1 _ (isTensorWeakEquivalence_le_top_and_bot _).1⟩

end NatOrder

/-- Over `⟨1⟩` the walking arrow is its own localization at no weak equivalences: the class `W`
decides which edges of the fibres are inverted. -/
theorem exists_localization_arrow_one :
    ∃ L : SymmetricMonoidalLocalization
        (SSet.uliftFunctor.{0}.map (nerveMap ((Functor.const (Fin 2)).obj (FinPointed.of 1))) :
          SSet.uliftFunctor.{0}.obj (nerve (Fin 2)) ⟶ finPointedNerve.{0}) (fun _ => False),
      ¬ L.total.IsInvertibleEdge
        (L.loc.app _ (ULift.up (ComposableArrows.mk₁ (homOfLE (Fin.zero_le (1 : Fin 2)))))) := by
  set p := (SSet.uliftFunctor.{0}.map (nerveMap ((Functor.const (Fin 2)).obj (FinPointed.of 1))) :
    SSet.uliftFunctor.{0}.obj (nerve (Fin 2)) ⟶ finPointedNerve.{0}) with hp
  have hvert : ∀ x, p.app _ x = finStarVertex 1 := fun x => ULift.ext _ _ (ComposableArrows.ext₀ rfl)
  have hin : innerFibrations p := by
    rw [show p = QT.Witnesses.AlgebraicTopology.Quasicategory.Operad.Algebra.NerveTools.down _ ≫
        (nerveMap ((Functor.const (Fin 2)).obj (FinPointed.of 1)) ≫
          QT.Witnesses.AlgebraicTopology.Quasicategory.Operad.Algebra.NerveTools.up _) by
      ext k x; rfl]
    exact QT.Witnesses.AlgebraicTopology.Quasicategory.Operad.Algebra.innerFibrations_down_comp
      (QT.Witnesses.AlgebraicTopology.Quasicategory.Operad.Algebra.NerveTools.innerFibrations_nerveMap _)
  have hiso : IsIsofibration p := by
    refine ⟨hin, fun x e he hi => ⟨(Edge.id x).edge, (Edge.id x).src_eq, ?_,
      ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩⟩⟩
    obtain ⟨e⟩ := e
    obtain ⟨X, Y, φ, rfl⟩ := ComposableArrows.mk₁_surjective e
    have := isIso_of_isInvertibleEdge_finPointedNerve _ hi
    have : IsIso φ := this
    obtain rfl : X = FinPointed.of 1 :=
      congrArg (fun z : finPointedNerve.{0} _⦋0⦌ => z.down.obj 0) (he.trans (hvert x))
    have hY : Y = FinPointed.of 1 := by
      have h := Fintype.card_congr (Equiv.ofBijective φ.hom.toFun
        (Function.bijective_iff_has_inverse.2 ⟨(inv φ).hom.toFun,
          fun v => congrArg (fun f => f.hom.toFun v) (IsIso.hom_inv_id φ),
          fun v => congrArg (fun f => f.hom.toFun v) (IsIso.inv_hom_id φ)⟩))
      change Fintype.card (Option (Fin 1)) = Fintype.card (Option (Fin Y)) at h
      simp at h
      exact congrArg FinPointed.of h
    subst hY
    have hφ : φ = 𝟙 _ := by
      refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun v => ?_))
      have hu : ∀ v : Option (Fin 1), v = none ∨ v = some 0 := by decide
      rcases hu v with rfl | rfl
      · exact φ.hom.map_point
      · rcases hu (φ.hom.toFun (some 0)) with h | h
        · have h1 := congrArg (fun f => f.hom.toFun (some 0)) (IsIso.hom_inv_id φ)
          change (inv φ).hom.toFun (φ.hom.toFun (some 0)) = some 0 at h1
          rw [h, (inv φ).hom.map_point] at h1
          exact absurd h1.symm (Option.some_ne_none _)
        · exact h
    subst hφ
    exact (ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl (by simp; rfl)))
  have hW : ∀ e, ¬ IsTensorWeakEquivalence p (fun _ => False) e := by
    rintro e ⟨n, hn, hall⟩
    obtain rfl : n = 1 :=
      (congrArg (fun z : finPointedNerve.{0} _⦋1⦌ => (z.down.obj 0 : ℕ)) hn).symm
    obtain ⟨_, _, w, _, _, _, _, _, _, hw, -⟩ := hall 0
    exact hw
  refine ⟨{
    total := _
    proj := p
    loc := 𝟙 _
    loc_proj := Category.id_comp _
    isIsofibration := hiso
    isLocalization := ⟨fun e he => (hW e he).elim, fun E _ => ?_⟩ }, ?_⟩
  · simp only [MonoidalClosed.pre_id, NatTrans.id_app, CategoryTheory.Functor.map_id,
      Cat.Hom.id_toFunctor]
    exact ⟨inferInstance, inferInstance, fun G => ⟨fun _ e he => (hW e he).elim,
      fun _ => Functor.obj_mem_essImage (𝟭 _) (SSet.hoObj G)⟩⟩
  · rintro ⟨I⟩
    have hle := leOfHom I.inv.edge.down.hom
    have hs : I.inv.edge.down.obj 0 = (1 : Fin 2) := congrArg (fun v => v.down.obj 0) I.inv.src_eq
    have ht : I.inv.edge.down.obj 1 = (0 : Fin 2) := congrArg (fun v => v.down.obj 0) I.inv.tgt_eq
    rw [show I.inv.edge.down.left = (1 : Fin 2) from hs,
      show I.inv.edge.down.right = (0 : Fin 2) from ht] at hle
    exact absurd hle (show ¬ (1 : Fin 2) ≤ 0 by decide)

/-! ### Existence and uniqueness -/

/-- Every symmetric monoidal ∞-category, and indeed every map to `N(Fin∗)`, has a Dwyer–Kan
localization at every class of edges of its underlying ∞-category. -/
theorem exists_localization {O : SSet.{u}} (p : O ⟶ finPointedNerve.{u})
    (W : (underlyingCategory p) _⦋1⦌ → Prop) : Nonempty (SymmetricMonoidalLocalization p W) :=
  FoundationalLemmas.nonempty_symmetricMonoidalLocalization p W

/-- The choice is harmless: two localizations are equivalent over `N(Fin∗)` and, up to natural
equivalence, under `C^⊗`. -/
theorem localization_unique {O : SSet.{u}} {p : O ⟶ finPointedNerve.{u}}
    {W : (underlyingCategory p) _⦋1⦌ → Prop} (L L' : SymmetricMonoidalLocalization p W) :
    ∃ T : L.total ⟶ L'.total, InfinityCat.IsEquivalence T ∧ T ≫ L'.proj = L.proj ∧
      NatEquiv (L.loc ≫ T) L'.loc :=
  FoundationalLemmas.exists_isEquivalence_over_of_symmetricMonoidalLocalizations L L'

/-- The monoid of natural numbers, a category that is not thin, over `⟨1⟩` with `W` its identity:
the generator has the end points of an edge of `W` but is not one, and no localization inverts
it. -/
theorem localization_natLoop :
    Nonempty (SymmetricMonoidalLocalization FoundationalLemmas.LocalizationFibre.natLoopProj
        FoundationalLemmas.LocalizationFibre.IdentityClass) ∧
      ∀ L : SymmetricMonoidalLocalization FoundationalLemmas.LocalizationFibre.natLoopProj
          FoundationalLemmas.LocalizationFibre.IdentityClass,
        ¬ L.total.IsInvertibleEdge (L.loc.app _
          (FoundationalLemmas.LocalizationFibre.loopEdge (Multiplicative.ofAdd 1))) :=
  ⟨FoundationalLemmas.nonempty_symmetricMonoidalLocalization _ _,
    FoundationalLemmas.LocalizationFibre.not_isInvertibleEdge_loc_generator⟩

/-- The boundary of the tetrahedron over `⟨0⟩` does not localize to a point, although a point has
the universal property against nerves of categories: `C[W⁻¹]^⊗` is an ∞-categorical
localization. -/
theorem localization_sphere
    (W : (underlyingCategory (SSet.const (finStarVertex.{0} 0) :
      (∂Δ[3] : SSet.{0}) ⟶ finPointedNerve.{0})) _⦋1⦌ → Prop) :
    Nonempty (SymmetricMonoidalLocalization _ W) ∧
      ∀ L : SymmetricMonoidalLocalization _ W, IsEmpty (L.total ≅ Δ[0]) :=
  ⟨FoundationalLemmas.nonempty_symmetricMonoidalLocalization _ W,
    FoundationalLemmas.LocalizationFibre.isEmpty_total_iso_point⟩

/-- `i` inverts the weak equivalences of the underlying ∞-category. -/
theorem loc_inverts_weakEquivalence {O : SSet.{u}} {p : O ⟶ finPointedNerve.{u}}
    {W : (underlyingCategory p) _⦋1⦌ → Prop} (hp : IsSymmetricMonoidalInfinityCategory p)
    (L : SymmetricMonoidalLocalization p W) {w : (underlyingCategory p) _⦋1⦌} (hw : W w) :
    L.total.IsInvertibleEdge (L.loc.app _ ((underlyingι p).app _ w)) :=
  FoundationalLemmas.LocalizationFibre.isInvertibleEdge_loc_underlyingι hp L hw

/-- The ends of the edge `w` of the underlying ∞-category are the `i`-th components of the ends of
`e`: coCartesian edges over `ρⁱ` join them. -/
def IsComponentAt {O : SSet.{u}} (p : O ⟶ finPointedNerve.{u}) {n : ℕ} (e : O _⦋1⦌) (i : Fin n)
    (w : (underlyingCategory p) _⦋1⦌) : Prop :=
  ∀ j : Fin 2, ∃ c : O _⦋1⦌, IsCocartesianEdge p c ∧
    p.app _ c = finStarEdge (FinPointed.proj n i) ∧
    O.δ 1 c = O.δ j e ∧ O.δ 0 c = O.δ j ((underlyingι p).app _ w)

/-- The products of weak equivalences are inverted: for every family of `n` weak equivalences
`i` inverts an edge whose ends have the ends of the family as components. -/
theorem loc_inverts_family {O : SSet.{u}} {p : O ⟶ finPointedNerve.{u}}
    {W : (underlyingCategory p) _⦋1⦌ → Prop} (hp : IsSymmetricMonoidalInfinityCategory p)
    (L : SymmetricMonoidalLocalization p W) {n : ℕ}
    (w : Fin n → (underlyingCategory p) _⦋1⦌) (hw : ∀ i, W (w i)) :
    ∃ e : O _⦋1⦌, L.total.IsInvertibleEdge (L.loc.app _ e) ∧ ∀ i, IsComponentAt p e i (w i) :=
  let ⟨e, he, h⟩ :=
    FoundationalLemmas.LocalizationFibre.exists_isTensorWeakEquivalence_of_family hp w hw
  ⟨e, L.isLocalization.1 e he, h⟩

/-- `i` inverts only edges over isomorphisms of `Fin∗`. -/
theorem loc_isIso_of_inverted {O : SSet.{u}} {p : O ⟶ finPointedNerve.{u}}
    {W : (underlyingCategory p) _⦋1⦌ → Prop} (L : SymmetricMonoidalLocalization p W)
    {e : O _⦋1⦌} (he : L.total.IsInvertibleEdge (L.loc.app _ e)) : IsIso (p.app _ e).down.hom :=
  FoundationalLemmas.LocalizationFibre.isIso_of_isInvertibleEdge_loc L he

/-- `i` is essentially surjective: a localization has no objects but those of `C^⊗`. -/
theorem loc_essentiallySurjective {O : SSet.{u}} {p : O ⟶ finPointedNerve.{u}}
    {W : (underlyingCategory p) _⦋1⦌ → Prop} (L : SymmetricMonoidalLocalization p W)
    (x : L.total _⦋0⦌) : ∃ v, L.total.VertexIso (L.loc.app _ v) x :=
  FoundationalLemmas.LocalizationFibre.exists_vertexIso_loc L x

/-- A functor over `N(Fin∗)` that inverts `W^⊗` extends along `i` to a functor over `N(Fin∗)`. -/
theorem loc_extension_over {O : SSet.{u}} {p : O ⟶ finPointedNerve.{u}}
    {W : (underlyingCategory p) _⦋1⦌ → Prop} (L : SymmetricMonoidalLocalization p W)
    {D : SSet.{u}} {q : D ⟶ finPointedNerve.{u}} (hq : IsIsofibration q) (F : O ⟶ D)
    (hF : F ≫ q = p)
    (hW : ∀ e, IsTensorWeakEquivalence p W e → D.IsInvertibleEdge (F.app _ e)) :
    ∃ G : L.total ⟶ D, G ≫ q = L.proj ∧ NatEquiv (L.loc ≫ G) F :=
  FoundationalLemmas.LocalizationFibre.exists_extension_over L hq F hF hW

/-- When the weak equivalences are already invertible, `C[W⁻¹]^⊗` is `C^⊗`. -/
theorem loc_isEquivalence_of_invertible {O : SSet.{u}} {p : O ⟶ finPointedNerve.{u}}
    {W : (underlyingCategory p) _⦋1⦌ → Prop} (hp : IsSymmetricMonoidalInfinityCategory p)
    (hW : ∀ w, W w → (underlyingCategory p).IsInvertibleEdge w)
    (L : SymmetricMonoidalLocalization p W) : InfinityCat.IsEquivalence L.loc :=
  FoundationalLemmas.LocalizationFibre.isEquivalence_loc_of_isInvertibleEdge hp hW L

/-- The self maps of `ℕ` over `⟨1⟩`, with `W` the identities: the successor has a left inverse, so
it would lie in `W^⊗` if the projection at the target were any edge over `ρ¹` instead of a
coCartesian one, and it is not inverted. -/
theorem localization_selfMap :
    ∃ L : SymmetricMonoidalLocalization FoundationalLemmas.LocalizationFibre.selfMapProj
        FoundationalLemmas.LocalizationFibre.IsDegenerateEdge,
      ¬ L.total.IsInvertibleEdge
        (L.loc.app _ FoundationalLemmas.LocalizationFibre.succEdge) :=
  FoundationalLemmas.LocalizationFibre.exists_localization_selfMap

open SSet.modelCategoryJoyal in
/-- `C[W⁻¹]^⊗ ⟶ N(Fin∗)` is a categorical fibration: a fibration of the Joyal model structure. -/
theorem localization_categoricalFibration {O : SSet.{u}} {p : O ⟶ finPointedNerve.{u}}
    {W : (underlyingCategory p) _⦋1⦌ → Prop} (L : SymmetricMonoidalLocalization p W) :
    fibrations SSet.{u} L.proj :=
  (FoundationalLemmas.Joyal.fibrations_iff_isIsofibration_finPointedNerve L.proj).2 L.isIsofibration

open SSet.modelCategoryJoyal in
/-- Conversely a categorical fibration under which `C^⊗` maps by a Dwyer–Kan localization at
`W^⊗` is a `C[W⁻¹]^⊗`. -/
theorem exists_localization_of_categoricalFibration {O T : SSet.{u}} {p : O ⟶ finPointedNerve.{u}}
    {W : (underlyingCategory p) _⦋1⦌ → Prop} (q : T ⟶ finPointedNerve.{u}) (i : O ⟶ T)
    (hi : i ≫ q = p) (hq : fibrations SSet.{u} q)
    (hloc : IsLocalizationAt (IsTensorWeakEquivalence p W) i) :
    ∃ L : SymmetricMonoidalLocalization p W, L.total = T :=
  ⟨⟨T, q, i, hi, (FoundationalLemmas.Joyal.fibrations_iff_isIsofibration_finPointedNerve q).1 hq,
    hloc⟩, rfl⟩

/-! ### The natural numbers under the maximum, with the inequalities that keep positivity

`C = (ℕ, ≤, max)` and `W` is the class of the `a ≤ b` with both or neither positive, which the
tensor product preserves. -/

section MaxOrder

open FoundationalLemmas.MaxOrder

/-- A localization of the favourable kind: it is again symmetric monoidal, over `⟨2⟩` it inverts
`(1, 1) ≤ (2, 3)`, both members of which lie in `W`, and not `(0, 1) ≤ (1, 1)`, only one of
which does, and its underlying category is the localization of `C` at `W`. -/
theorem exists_localization_proper :
    IsSymmetricMonoidalInfinityCategory (proj ℕ) ∧
      ∃ L : SymmetricMonoidalLocalization (proj ℕ) SameSupport,
        IsSymmetricMonoidalInfinityCategory L.proj ∧
        L.total.IsInvertibleEdge (L.loc.app _ (edge (idHom
          (show (![1, 1] : Fin 2 → ℕ) ≤ ![2, 3] from fun i => by fin_cases i <;> simp)))) ∧
        ¬ L.total.IsInvertibleEdge (L.loc.app _ (edge (idHom
          (show (![0, 1] : Fin 2 → ℕ) ≤ ![1, 1] from fun i => by fin_cases i <;> simp)))) ∧
        IsLocalizationAt SameSupport
          (FoundationalLemmas.underlyingMap L.loc L.loc_proj) :=
  ⟨isSymmetricMonoidal_proj ℕ, supportLocalization, isSymmetricMonoidal_proj Bool,
    (isInvertibleEdge_loc_idHom_iff _).2 fun i => by fin_cases i <;> simp,
    fun h => by simpa using (isInvertibleEdge_loc_idHom_iff _).1 h 0,
    isLocalizationAt_underlyingMap_support⟩

/-- In every localization a morphism of families over `id_⟨n⟩` is inverted exactly when each of
its members lies in `W`. -/
theorem inverted_iff_each_member (L : SymmetricMonoidalLocalization (proj ℕ) SameSupport) {n : ℕ}
    {a b : Fin n → ℕ} (h : a ≤ b) :
    L.total.IsInvertibleEdge (L.loc.app _ (edge (idHom h))) ↔ ∀ i, (0 < a i ↔ 0 < b i) :=
  FoundationalLemmas.LocalizationFibre.isInvertibleEdge_loc_sameSupport_iff L h

/-- As `W` is preserved by the tensor product, every localization is a coCartesian fibration
whose fibre over `⟨1⟩` is the localization of `C` at `W`. -/
theorem localization_favourable (L : SymmetricMonoidalLocalization (proj ℕ) SameSupport) :
    IsCocartesianFibration L.proj ∧ IsLocalizationAt SameSupport
      (FoundationalLemmas.underlyingMap L.loc L.loc_proj) :=
  ⟨FoundationalLemmas.LocalizationFibre.isCocartesianFibration_proj
      (fun d _ f => FoundationalLemmas.LocalizationFibre.exists_isStronglyCocartesian_forget d f)
      FoundationalLemmas.LocalizationFibre.isStableVertical_sameSupport L,
    FoundationalLemmas.LocalizationFibre.isLocalizationAt_underlyingMap_sameSupport L⟩

/-- Truth values under disjunction, with `W` the one inequality `false ≤ true`: one member in `W`
and one identity do not make a product of edges of `W`, and `(false, true) ≤ (true, true)` is
inverted by no localization. -/
theorem localization_rises :
    Nonempty (SymmetricMonoidalLocalization (proj Bool) Rises) ∧
      ∀ L : SymmetricMonoidalLocalization (proj Bool) Rises,
        ¬ L.total.IsInvertibleEdge (L.loc.app _ (edge (idHom
          (show (![false, true] : Fin 2 → Bool) ≤ ![true, true] from
            fun i => by fin_cases i <;> simp)))) :=
  ⟨FoundationalLemmas.nonempty_symmetricMonoidalLocalization _ _, not_isInvertibleEdge_loc_rises⟩

/-- `i` is symmetric monoidal (Nikolaus–Scholze, Proposition A.5 (ii)): as `W` is preserved by
the tensor product, it carries every coCartesian edge of `(ℕ, ≤, max)^⊗` to a coCartesian edge. -/
theorem loc_isCocartesianEdge (L : SymmetricMonoidalLocalization (proj ℕ) SameSupport)
    (e : (total ℕ) _⦋1⦌) (he : IsCocartesianEdge (proj ℕ) e) :
    IsCocartesianEdge L.proj (L.loc.app _ e) := by
  obtain ⟨e⟩ := e
  obtain ⟨x, y, φ, rfl⟩ := ComposableArrows.mk₁_surjective e
  have hy : y.val = push φ.1 x.val := (isCocartesianEdge_edge_iff φ).1 he
  have : (forget ℕ).IsStronglyCocartesian ((forget ℕ).map φ) φ :=
    { toIsHomLift := IsHomLift.map (forget ℕ) φ
      universal_property' := fun {c} g ψ hψ => by
        have hg : φ.1 ≫ g = ψ.1 := IsHomLift.eq_of_isHomLift (forget ℕ) _ ψ
        have hle := (push_le_iff g y.val c.val).1 fun k => Finset.sup_le fun j hj => by
          rw [hy]
          refine Finset.sup_le fun i hi => ψ.2 i k ?_
          rw [← hg]
          exact (congrArg g.hom.toFun (Finset.mem_filter.1 hi).2).trans (Finset.mem_filter.1 hj).2
        exact ⟨⟨g, hle⟩, ⟨IsHomLift.map (forget ℕ) (⟨g, hle⟩ : y ⟶ c), Subtype.ext hg⟩,
          fun χ ⟨hχ, _⟩ => Subtype.ext (IsHomLift.eq_of_isHomLift (forget ℕ) g χ).symm⟩ }
  exact FoundationalLemmas.LocalizationFibre.isCocartesianEdge_loc
    (fun d _ f => FoundationalLemmas.LocalizationFibre.exists_isStronglyCocartesian_forget d f)
    FoundationalLemmas.LocalizationFibre.isStableVertical_sameSupport L φ this

end MaxOrder

end SymmetricMonoidalBasicSanity
