import Canon.AlgebraicTopology.Spectrum.Equivariant.HomotopyGroups.Basic
import Canon.AlgebraicTopology.Spectrum.Equivariant.Genuine
import Canon.Topology.Constructions.SmashProduct
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Pairings, suspension, loops and the group structure of stable homotopy classes

For `G`-prespectra on a `G`-universe this file defines pairings `X ∧ K → Z`, the suspension and the
loop prespectrum with their isomorphisms of homotopy groups, the maps `ε_V` and `ψ^V` of Schwede,
*Global homotopy theory*, Section 3.1, and the abelian group structure on the stable classes
`π^H(A/B; sh_T X)`.

The classes of `S¹ ∧ A/B` are added by pinching the circle.  For a general `A/B` the circle is that
of a fixed line: `T' = T ⊕ ℝ` gives a bijection between the classes of `S¹ ∧ A/B` over `T'` and
those of `A/B` over `T`.

Main definitions:

* `CoordinateFree.GPrespectrum.Pairing`: pairings of a prespectrum with a based `G`-space;
* `CoordinateFree.GPrespectrum.suspensionMap`: the suspension isomorphism;
* `CoordinateFree.GPrespectrum.loopMap`: the loop isomorphism;
* `CoordinateFree.GPrespectrum.LineData`: the splitting off of a fixed line;
* `CoordinateFree.GPrespectrum.StableClasses.addCommGroup`: the group structure.
-/

universe w u v v'

open CategoryTheory OnePoint Topology unitInterval

noncomputable section

namespace CoordinateFree.GPrespectrum

variable {G : Type w} [Group G] [TopologicalSpace G] {U : Type u} [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] {𝒰 : GUniverse G U} {A : Type v'} [TopologicalSpace A]

variable {X : GPrespectrum.{w, u, v} 𝒰} {H : Subgroup G} {T : 𝒰.indexingSet} {B : Set A}
  {a : G → A → A}

/-- A pairing `X ∧ K → Z` of a `G`-prespectrum with a based `G`-space `(K, k₀)`: level maps `X W × K
→ Z W` that are based in each variable, equivariant for the diagonal action, and commute with the
structure maps. -/
structure Pairing (X : GPrespectrum.{w, u, v} 𝒰) (Z : GPrespectrum.{w, u, v'} 𝒰) {K : Type*}
    [TopologicalSpace K] (k₀ : K) (b : G → K → K) where
  map : ∀ W, C(X.space W × K, Z.space W)
  map_base : ∀ W s, map W (X.base W, s) = Z.base W
  map_infty : ∀ W x, map W (x, k₀) = Z.base W
  map_act : ∀ W g x s, map W (X.act W g x, b g s) = Z.act W g (map W (x, s))
  map_structureMap : ∀ V W h x r s,
    map W (X.structureMap V W h (x, r), s) = Z.structureMap V W h (map V (x, s), r)

variable {Z : GPrespectrum.{w, u, v'} 𝒰} {K : Type*} [TopologicalSpace K] {k₀ : K} {b : G → K → K}

/-- A pairing exhibits `Z` as the smash product `X ∧ K`: each level map is a quotient map that
collapses the wedge and identifies nothing else. -/
def Pairing.IsSmash (P : X.Pairing Z k₀ b) : Prop :=
  ∀ W, IsQuotientMap (P.map W) ∧ ∀ p q, P.map W p = P.map W q ↔
    p = q ∨ ((p.1 = X.base W ∨ p.2 = k₀) ∧ (q.1 = X.base W ∨ q.2 = k₀))

/-- A pairing `Y ∧ K → X` exhibits `Y` as the mapping prespectrum of `K` and `X`: its adjoints `Y W
→ map_*(K, X W)` are homeomorphisms. -/
def Pairing.IsLoop {Y : GPrespectrum.{w, u, v'} 𝒰} (P : Y.Pairing X k₀ b) : Prop :=
  ∀ W, IsHomeomorph fun y : Y.space W =>
    (⟨(P.map W).curry y, P.map_infty W y⟩ : ContinuousMap.BasedMap k₀ (X.base W))

variable {n : ℕ}

/-- For level maps `m_W : X_W × S¹ → Z_W` based in both variables and equivariant, the
representative `(p, y) ↦ m_W(f(p, y̌), y_i)`, `y̌` being `y` without its coordinate `i`. -/
def levelSuspRep (m : ∀ W, C(X.space W × OnePoint ℝ, Z.space W))
    (hbase : ∀ W s, m W (X.base W, s) = Z.base W) (hinfty : ∀ W x, m W (x, ∞) = Z.base W)
    (hact : ∀ W g x s, m W (X.act W g x, s) = Z.act W g (m W (x, s))) (i : Fin (n + 1))
    {W : 𝒰.indexingSet} (f : X.StableRep H T {y : Fin n → OnePoint ℝ | ∃ j, y j = ∞}
      (fun _ y => y) W) :
    Z.StableRep H T {y : Fin (n + 1) → OnePoint ℝ | ∃ j, y j = ∞} (fun _ y => y) W where
  le := f.le
  toFun := (m W).comp ⟨fun x => (f.toFun (x.1, i.removeNth x.2), x.2 i), by
    unfold Fin.removeNth; fun_prop⟩
  map_infty y := by
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, f.map_infty, hbase]
  map_base p y := by
    rintro ⟨j, hj⟩
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    by_cases hji : j = i
    · rw [← hji, hj, hinfty]
    · obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq hji
      rw [f.map_base p _ ⟨z, hj⟩, hbase]
  map_act g hg p q y hq := by
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    rw [f.map_act g hg p q _ hq]; exact hact W g _ _

/-- The map `π(X) → π(Z)` on classes that such level maps, commuting with the structure maps,
induce. -/
def levelClassMap (m : ∀ W, C(X.space W × OnePoint ℝ, Z.space W))
    (hbase : ∀ W s, m W (X.base W, s) = Z.base W) (hinfty : ∀ W x, m W (x, ∞) = Z.base W)
    (hact : ∀ W g x s, m W (X.act W g x, s) = Z.act W g (m W (x, s)))
    (hσ : ∀ V W h x r s,
      m W (X.structureMap V W h (x, r), s) = Z.structureMap V W h (m V (x, s), r))
    (H : Subgroup G) (T : 𝒰.indexingSet) (n : ℕ)
    (i : Fin (n + 1)) : X.homotopyGroup H T n → Z.homotopyGroup H T (n + 1) :=
  Quot.map (fun f => ⟨f.1, levelSuspRep m hbase hinfty hact i f.2⟩)
      fun f f' ⟨h, F, h0, h1, hi, hb, ha⟩ =>
    ⟨h, (m f'.1).comp ⟨fun x => (F (x.1, (x.2.1, i.removeNth x.2.2)), x.2.2 i), by
      unfold Fin.removeNth; fun_prop⟩, fun x => by
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, h0]; rfl, fun p y q r hpqr => by
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
      rw [h1 p _ q r hpqr]; exact hσ _ _ _ _ _ _, fun t y => by
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, hi, hbase], fun t p y => by
      rintro ⟨j, hj⟩
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
      by_cases hji : j = i
      · rw [← hji, hj, hinfty]
      · obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq hji
        rw [hb t p _ ⟨z, hj⟩, hbase], fun t g hg p q y hq => by
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
      rw [ha t g hg p q _ hq]; exact hact _ g _ _⟩

/-- The representative `(p, y) ↦ P(f(p, y̌), y_i)` of a pairing with the circle. -/
def Pairing.suspRep (P : X.Pairing Z (∞ : OnePoint ℝ) fun _ s => s) (i : Fin (n + 1))
    {W : 𝒰.indexingSet} (f : X.StableRep H T {y : Fin n → OnePoint ℝ | ∃ j, y j = ∞}
      (fun _ y => y) W) :
    Z.StableRep H T {y : Fin (n + 1) → OnePoint ℝ | ∃ j, y j = ∞} (fun _ y => y) W :=
  levelSuspRep P.map P.map_base P.map_infty P.map_act i f

/-- The map of stable classes that a pairing with the circle induces, the new circle coordinate at
the place `i`. -/
def Pairing.classMap (P : X.Pairing Z (∞ : OnePoint ℝ) fun _ s => s) (H T) (n : ℕ)
    (i : Fin (n + 1)) : X.homotopyGroup H T n → Z.homotopyGroup H T (n + 1) :=
  levelClassMap P.map P.map_base P.map_infty P.map_act P.map_structureMap H T n i

variable (X) in
/-- The level map `X_W × S¹ → X_W ∧ S¹`. -/
def suspMk (W : 𝒰.indexingSet) :
    C(X.space W × OnePoint ℝ, SmashProduct (X.base W) (∞ : OnePoint ℝ)) :=
  ⟨fun q => SmashProduct.mk _ _ q.1 q.2, continuous_quot_mk⟩

theorem suspMk_isQuotientMap (W : 𝒰.indexingSet) : IsQuotientMap (suspMk X W) :=
  isQuotientMap_quot_mk

theorem suspMk_wedge {W : 𝒰.indexingSet} {q : X.space W × OnePoint ℝ}
    (hq : q.1 = X.base W ∨ q.2 = ∞) : suspMk X W q = suspMk X W (X.base W, ∞) :=
  Quot.sound ⟨hq, Or.inl rfl⟩

theorem suspMk_eq_iff (W : 𝒰.indexingSet) (p q : X.space W × OnePoint ℝ) :
    suspMk X W p = suspMk X W q ↔
      p = q ∨ ((p.1 = X.base W ∨ p.2 = ∞) ∧ (q.1 = X.base W ∨ q.2 = ∞)) := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨x, y⟩ := p
    obtain ⟨x', y'⟩ := q
    have hr := Quot.eqvGen_exact (h : Quot.mk _ (x, y) = Quot.mk _ (x', y'))
    clear h
    generalize (x, y) = u, (x', y') = u' at hr ⊢
    induction hr with
    | rel x y h => exact .inr h
    | refl x => exact .inl rfl
    | symm x y _ ih => exact ih.imp Eq.symm And.symm
    | trans x y z _ _ ih ih' =>
      rcases ih with rfl | h
      · exact ih'
      · rcases ih' with rfl | h'
        · exact .inr h
        · exact .inr ⟨h.1, h'.2⟩
  · rintro (rfl | h)
    · rfl
    · exact Quot.sound h

variable (X) in
/-- The structure map `(X_V ∧ S¹) ∧ S^{W-V} → X_W ∧ S¹`, `((x ∧ s), r) ↦ σ(x, r) ∧ s`. -/
def suspStructure (V W : 𝒰.indexingSet) (h : V.1 ≤ W.1) :
    C(SmashProduct (X.base V) (∞ : OnePoint ℝ) × OnePoint ↥(W.1 ⊓ V.1ᗮ),
      SmashProduct (X.base W) (∞ : OnePoint ℝ)) where
  toFun p := Quot.lift (fun q => suspMk X W (X.structureMap V W h (q.1, p.2), q.2))
    (fun q q' hq => (suspMk_eq_iff W _ _).2 (.inr
      ⟨hq.1.imp_left fun e => by rw [e, X.structureMap_base],
        hq.2.imp_left fun e => by rw [e, X.structureMap_base]⟩)) p.1
  continuous_toFun := by
    have := W.2.1
    have : FiniteDimensional ℝ ↥(W.1 ⊓ V.1ᗮ) := Submodule.finiteDimensional_inf_left _ _
    exact (suspMk_isQuotientMap V).continuous_lift_prod_left ((suspMk X W).continuous.comp
      (((X.structureMap V W h).continuous.comp
        (continuous_fst.fst.prodMk continuous_snd)).prodMk continuous_fst.snd))

variable (X) in
/-- The action on `X_W ∧ S¹` through `X_W`. -/
def suspAct (W : 𝒰.indexingSet) (g : G) :
    SmashProduct (X.base W) (∞ : OnePoint ℝ) → SmashProduct (X.base W) (∞ : OnePoint ℝ) :=
  Quot.lift (fun q => suspMk X W (X.act W g q.1, q.2))
    fun q q' hq => (suspMk_eq_iff W _ _).2 (.inr
      ⟨hq.1.imp_left fun e => by rw [e, X.act_base],
        hq.2.imp_left fun e => by rw [e, X.act_base]⟩)

section Suspension

variable [LocallyCompactSpace G]

variable (X) in
/-- The suspension `X ∧ S¹` of a `G`-prespectrum, level by level, with `G` acting trivially on
`S¹`: `G` is locally compact, so that it acts continuously on the quotients `X_W ∧ S¹`. -/
def suspension : GPrespectrum.{w, u, v} 𝒰 where
  space W := SmashProduct (X.base W) (∞ : OnePoint ℝ)
  base W := suspMk X W (X.base W, ∞)
  structureMap := suspStructure X
  structureMap_base V W h r := suspMk_wedge (.inl (X.structureMap_base V W h r))
  structureMap_infty V W h z := by
    induction z using Quot.ind with
    | mk q => exact suspMk_wedge (.inl (X.structureMap_infty V W h q.1))
  structureMap_self V z := by
    induction z using Quot.ind with
    | mk q => exact congrArg (fun x => suspMk X V (x, q.2)) (X.structureMap_self V q.1)
  structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ z a b := by
    induction z using Quot.ind with
    | mk q =>
      exact congrArg (fun x => suspMk X V₃ (x, q.2))
        (X.structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ q.1 a b)
  act := suspAct X
  continuous_act W := (suspMk_isQuotientMap W).continuous_lift_prod_right
    ((suspMk X W).continuous.comp (((X.continuous_act W).comp
      (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.snd))
  act_one W z := by
    induction z using Quot.ind with
    | mk q => exact congrArg (fun x => suspMk X W (x, q.2)) (X.act_one W q.1)
  act_mul W g k z := by
    induction z using Quot.ind with
    | mk q => exact congrArg (fun x => suspMk X W (x, q.2)) (X.act_mul W g k q.1)
  act_base W g := suspMk_wedge (.inl (X.act_base W g))
  structureMap_act V W h g z a b hb := by
    induction z using Quot.ind with
    | mk q => exact congrArg (fun x => suspMk X W (x, q.2)) (X.structureMap_act V W h g q.1 a b hb)

variable (X) in
/-- The pairing `X ∧ S¹ → X ∧ S¹`, `(x, s) ↦ x ∧ s`. -/
def suspPair : X.Pairing X.suspension (∞ : OnePoint ℝ) fun _ s => s where
  map := suspMk X
  map_base _ _ := suspMk_wedge (.inl rfl)
  map_infty _ _ := suspMk_wedge (.inr rfl)
  map_act _ _ _ _ := rfl
  map_structureMap _ _ _ _ _ _ := rfl

/-- The suspension isomorphism `- ∧ S¹ : π_k^H(X) → π_{k+1}^H(X ∧ S¹)`: the class of a map
`f : S^{W-T} ∧ S^n → X(W)` goes to the class of `f ∧ S¹ : S^{W-T} ∧ S^{n+1} → X(W) ∧ S¹`, the new
circle coordinate last.

See more: schwede-global-homotopy-theory p.262
See more: schwede-global-homotopy-theory p.262
Convention: stated for `G`-prespectra on any `G`-universe, `G` any locally compact group, and any subgroup `H`, `H = ⊤` being the source's case; `k = n - dim T` for an indexing space `T` fixed by `H`, so `k` runs over every integer. -/
def suspensionMap (X : GPrespectrum.{w, u, v} 𝒰) (H : Subgroup G) (T : 𝒰.indexingSet) (n : ℕ) :
    X.homotopyGroup H T n → X.suspension.homotopyGroup H T (n + 1) :=
  levelClassMap (suspMk X) (fun _ _ => suspMk_wedge (.inl rfl))
    (fun _ _ => suspMk_wedge (.inr rfl)) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) H T n
    (Fin.last n)

end Suspension

variable (X) in
/-- The structure maps of `ΩX`, uncurried. -/
def loopStructureFun (V W : 𝒰.indexingSet) (h : V.1 ≤ W.1) :
    C((ContinuousMap.BasedMap (∞ : OnePoint ℝ) (X.base V) × OnePoint ↥(W.1 ⊓ V.1ᗮ)) ×
      OnePoint ℝ, X.space W) :=
  ⟨fun q => X.structureMap V W h (q.1.1.1 q.2, q.1.2), (X.structureMap V W h).continuous.comp
    (((continuous_subtype_val.comp continuous_fst.fst).eval continuous_snd).prodMk
      continuous_fst.snd)⟩

variable (X) in
/-- The structure maps of `ΩX`: those of `X`, applied to each value of a loop. -/
def loopStructureMap (V W : 𝒰.indexingSet) (h : V.1 ≤ W.1) :
    C(ContinuousMap.BasedMap (∞ : OnePoint ℝ) (X.base V) × OnePoint ↥(W.1 ⊓ V.1ᗮ),
      ContinuousMap.BasedMap (∞ : OnePoint ℝ) (X.base W)) :=
  ⟨fun p => ⟨(loopStructureFun X V W h).curry p,
      (congrArg (fun z => X.structureMap V W h (z, p.2)) p.1.2).trans
        (X.structureMap_base V W h p.2)⟩,
    (loopStructureFun X V W h).curry.continuous.subtype_mk _⟩

variable (X) in
/-- The action of `G` on `ΩX`, uncurried. -/
def loopActFun (V : 𝒰.indexingSet) :
    C((G × ContinuousMap.BasedMap (∞ : OnePoint ℝ) (X.base V)) × OnePoint ℝ, X.space V) :=
  ⟨fun q => X.act V q.1.1 (q.1.2.1 q.2), (X.continuous_act V).comp (continuous_fst.fst.prodMk
    ((continuous_subtype_val.comp continuous_fst.snd).eval continuous_snd))⟩

variable (X) in
/-- The action of `G` on `ΩX`: that of `X`, applied to each value of a loop. -/
def loopAct (V : 𝒰.indexingSet) (g : G)
    (f : ContinuousMap.BasedMap (∞ : OnePoint ℝ) (X.base V)) :
    ContinuousMap.BasedMap (∞ : OnePoint ℝ) (X.base V) :=
  ⟨(loopActFun X V).curry (g, f), (congrArg (X.act V g) f.2).trans (X.act_base V g)⟩

variable (X) in
/-- The prespectrum of the based loop spaces `Ω(X W)`. -/
def loopPrespectrum : Prespectrum.{u, v} 𝒰.indexingSet where
  space W := ContinuousMap.BasedMap (∞ : OnePoint ℝ) (X.base W)
  base W := ⟨.const _ (X.base W), rfl⟩
  structureMap := loopStructureMap X
  structureMap_base V W h a := Subtype.ext (ContinuousMap.ext fun _ => X.structureMap_base V W h a)
  structureMap_infty V W h _ :=
    Subtype.ext (ContinuousMap.ext fun _ => X.structureMap_infty V W h _)
  structureMap_self V _ := Subtype.ext (ContinuousMap.ext fun _ => X.structureMap_self V _)
  structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ _ a b :=
    Subtype.ext (ContinuousMap.ext fun _ => X.structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ _ a b)

variable (X) in
/-- The loop `G`-prespectrum `ΩX`, level by level, with `G` acting trivially on the circle. -/
def loop : GPrespectrum.{w, u, v} 𝒰 where
  toPrespectrum := loopPrespectrum X
  act := loopAct X
  continuous_act V := (loopActFun X V).curry.continuous.subtype_mk _
  act_one V _ := Subtype.ext (ContinuousMap.ext fun _ => X.act_one V _)
  act_mul V g h _ := Subtype.ext (ContinuousMap.ext fun _ => X.act_mul V g h _)
  act_base V g := Subtype.ext (ContinuousMap.ext fun _ => X.act_base V g)
  structureMap_act V W h g f a b hb :=
    Subtype.ext (ContinuousMap.ext fun s => X.structureMap_act V W h g (f.1 s) a b hb)

variable (X) in
/-- The evaluation `(ΩX)_W × S¹ → X_W`, `(ω, s) ↦ ω(s)`. -/
def loopEvalMap (W : 𝒰.indexingSet) : C(X.loop.space W × OnePoint ℝ, X.space W) :=
  ⟨fun p => p.1.1 p.2, (continuous_subtype_val.comp continuous_fst).eval continuous_snd⟩

variable (X) in
/-- The evaluation `ΩX ∧ S¹ → X` as a pairing. -/
def loopEval : X.loop.Pairing X (∞ : OnePoint ℝ) fun _ s => s where
  map := loopEvalMap X
  map_base _ _ := rfl
  map_infty _ f := f.2
  map_act _ _ _ _ := rfl
  map_structureMap _ _ _ _ _ _ := rfl

variable (X) in
theorem loopEval_isLoop : (loopEval X).IsLoop := fun W => by
  have e : (fun y : X.loop.space W =>
      (⟨((loopEval X).map W).curry y, (loopEval X).map_infty W y⟩ :
        ContinuousMap.BasedMap (∞ : OnePoint ℝ) (X.base W))) = id := rfl
  rw [e]
  exact IsHomeomorph.id

/-- The loop isomorphism `α : π_k^H(ΩX) → π_{k+1}^H(X)`: the class of a map
`f : S^{W-T} ∧ S^n → (ΩX)(W)` goes to the class of its adjoint
`f♭ : S^{W-T} ∧ S^{n+1} → X(W)`, `f♭(p, (y, s)) = f(p, y)(s)`, the loop coordinate last.

See more: schwede-global-homotopy-theory p.262
See more: schwede-global-homotopy-theory p.262
Convention: stated for `G`-prespectra on any `G`-universe and any subgroup `H`, `H = ⊤` being the source's case; `k = n - dim T` for an indexing space `T` fixed by `H`, so `k` runs over every integer. -/
def loopMap (X : GPrespectrum.{w, u, v} 𝒰) (H : Subgroup G) (T : 𝒰.indexingSet) (n : ℕ) :
    X.loop.homotopyGroup H T n → X.homotopyGroup H T (n + 1) :=
  levelClassMap (loopEvalMap X) (fun _ _ => rfl) (fun _ f => f.2) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ => rfl) H T n (Fin.last n)

/-- The action of `G` on the sphere `S^V` of an indexing space. -/
def sphereAct (V : 𝒰.indexingSet) (g : G) : OnePoint ↥V.1 → OnePoint ↥V.1 :=
  OnePoint.map fun v => ⟨𝒰.act g v, V.2.2 g v v.2⟩

/-- The map `v ↦ -v` of the sphere `S^V`. -/
def sphereNeg (V : 𝒰.indexingSet) : C(OnePoint ↥V.1, OnePoint ↥V.1) :=
  ⟨OnePoint.map Neg.neg, (Homeomorph.neg ↥V.1).onePointCongr.continuous⟩

variable {V : 𝒰.indexingSet} {P : X.Pairing Z (∞ : OnePoint ↥V.1) (sphereAct V)}

/-- The self-map of `Z W = X W ∧ S^V` that is `-1` on `S^V`. -/
def Pairing.negLevel (hP : P.IsSmash) (W : 𝒰.indexingSet) : C(Z.space W, Z.space W) :=
  (hP W).1.lift ((P.map W).comp (.prodMap (.id _) (sphereNeg V))) fun ⦃p q⦄ hpq => by
    have wedge : ∀ x s, (x = X.base W ∨ s = ∞) → P.map W (x, sphereNeg V s) = Z.base W := by
      rintro x s (rfl | rfl)
      · exact P.map_base W _
      · exact P.map_infty W x
    rcases ((hP W).2 p q).1 hpq with rfl | ⟨hp, hq⟩
    · rfl
    · exact (wedge p.1 p.2 hp).trans (wedge q.1 q.2 hq).symm

theorem Pairing.negLevel_map (hP : P.IsSmash) (W : 𝒰.indexingSet) (x : X.space W)
    (s : OnePoint ↥V.1) : P.negLevel hP W (P.map W (x, s)) = P.map W (x, sphereNeg V s) := by
  show ((P.negLevel hP W).comp (P.map W)) (x, s) = _
  exact DFunLike.congr_fun ((hP W).1.lift_comp ((P.map W).comp (.prodMap (.id _) (sphereNeg V)))
    _) (x, s)

/-- The self-map `X ∧ (-1)` of `Z = X ∧ S^V`. -/
def Pairing.negMap (hP : P.IsSmash) : Z ⟶ Z where
  toHom :=
    { map := P.negLevel hP
      map_base := fun W => by
        have := P.negLevel_map hP W (X.base W) ∞
        rwa [P.map_base, P.map_base] at this
      map_structureMap := fun V₁ W h p => by
        obtain ⟨⟨x, s⟩, hx⟩ := (hP V₁).1.surjective p.1
        obtain ⟨z, r⟩ := p
        subst hx
        rw [← P.map_structureMap, P.negLevel_map, P.map_structureMap, P.negLevel_map] }
  map_act := fun W g z => by
    obtain ⟨⟨x, s⟩, rfl⟩ := (hP W).1.surjective z
    have hs : sphereNeg V (sphereAct V g s) = sphereAct V g (sphereNeg V s) := by
      induction s using OnePoint.rec with
      | infty => rfl
      | coe v => exact congrArg OnePoint.some (Subtype.ext (map_neg (𝒰.act g) (v : U)).symm)
    rw [← P.map_act, P.negLevel_map, hs, P.map_act, P.negLevel_map]

/-- The map `ε_V` of stable classes that `X ∧ (-1)` induces on `X ∧ S^V`. -/
def epsilon (P : X.Pairing Z (∞ : OnePoint ↥V.1) (sphereAct V)) (hP : P.IsSmash) (H T) (n : ℕ) :
    Z.homotopyGroup H T n → Z.homotopyGroup H T n :=
  StableClasses.map (P.negMap hP)

/-- For `T' = T ⊕ V` and `T' ≤ W`, the orthogonal decomposition `W - T → (W - T') × V`. -/
def psiSplit {T' W : 𝒰.indexingSet} (hT : T'.1 = T.1 ⊔ V.1) (hTV : T.1 ⟂ V.1) (hW : T'.1 ≤ W.1) :
    C(↥(W.1 ⊓ T.1ᗮ), ↥(W.1 ⊓ T'.1ᗮ) × ↥V.1) :=
  haveI := V.2.1
  have hVW : V.1 ≤ W.1 := (hT ▸ le_sup_right : V.1 ≤ T'.1).trans hW
  ⟨fun p => (⟨(p : U) - V.1.starProjection p,
      W.1.sub_mem p.2.1 (hVW (V.1.starProjection_apply_mem _)), by
        rw [hT, ← Submodule.inf_orthogonal]
        exact ⟨T.1ᗮ.sub_mem p.2.2 (hTV.symm (V.1.starProjection_apply_mem _)),
          V.1.sub_starProjection_mem_orthogonal _⟩⟩,
     ⟨V.1.starProjection p, V.1.starProjection_apply_mem _⟩),
   ((continuous_subtype_val.sub (V.1.starProjection.continuous.comp
      continuous_subtype_val)).subtype_mk _).prodMk
    ((V.1.starProjection.continuous.comp continuous_subtype_val).subtype_mk _)⟩

/-- For `T' = T ⊕ V` and `T' ≤ W`, addition `(W - T') × V → W - T`. -/
def psiJoin {T' W : 𝒰.indexingSet} (hT : T'.1 = T.1 ⊔ V.1) (hTV : T.1 ⟂ V.1) (hW : T'.1 ≤ W.1) :
    C(↥(W.1 ⊓ T'.1ᗮ) × ↥V.1, ↥(W.1 ⊓ T.1ᗮ)) :=
  have hVW : V.1 ≤ W.1 := (hT ▸ le_sup_right : V.1 ≤ T'.1).trans hW
  have hTT : T.1 ≤ T'.1 := hT ▸ le_sup_left
  ⟨fun x => ⟨(x.1 : U) + x.2, W.1.add_mem x.1.2.1 (hVW x.2.2),
    T.1ᗮ.add_mem (Submodule.orthogonal_le hTT x.1.2.2) (hTV.symm x.2.2)⟩,
   ((continuous_subtype_val.comp continuous_fst).add
     (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩

theorem psiJoin_split {T' W : 𝒰.indexingSet} (hT : T'.1 = T.1 ⊔ V.1) (hTV : T.1 ⟂ V.1)
    (hW : T'.1 ≤ W.1) (p : ↥(W.1 ⊓ T.1ᗮ)) : psiJoin hT hTV hW (psiSplit hT hTV hW p) = p :=
  Subtype.ext (sub_add_cancel _ _)

theorem psiSplit_eq {T' W : 𝒰.indexingSet} (hT : T'.1 = T.1 ⊔ V.1) (hTV : T.1 ⟂ V.1)
    (hW : T'.1 ≤ W.1) (p : ↥(W.1 ⊓ T.1ᗮ)) (q : ↥(W.1 ⊓ T'.1ᗮ)) (r : ↥V.1)
    (h : (p : U) = q + r) :
    psiSplit hT hTV hW p = (q, r) := by
  have := V.2.1
  have hr : (r : U) = V.1.starProjection p :=
    (Submodule.eq_starProjection_of_mem_orthogonal' r.2
      (Submodule.orthogonal_le (hT ▸ le_sup_right : V.1 ≤ T'.1) q.2.2)
      (h.trans (add_comm _ _))).symm
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext hr.symm)
  show (p : U) - V.1.starProjection p = q
  rw [← hr, h, add_sub_cancel_right]

theorem psiSplit_act {T' W : 𝒰.indexingSet} (hT : T'.1 = T.1 ⊔ V.1) (hTV : T.1 ⟂ V.1)
    (hW : T'.1 ≤ W.1) (g : G) (p q : ↥(W.1 ⊓ T.1ᗮ)) (hq : (q : U) = 𝒰.act g p) :
    ((psiSplit hT hTV hW q).1 : U) = 𝒰.act g (psiSplit hT hTV hW p).1 ∧
      ((psiSplit hT hTV hW q).2 : U) = 𝒰.act g (psiSplit hT hTV hW p).2 := by
  set x := psiSplit hT hTV hW p
  have e := psiSplit_eq hT hTV hW q
    ⟨𝒰.act g x.1, W.2.2 g _ x.1.2.1, act_mem_orthogonal (T := T') g x.1.2.2⟩
    ⟨𝒰.act g x.2, V.2.2 g _ x.2.2⟩ (by
      rw [hq, ← congrArg Subtype.val (psiJoin_split hT hTV hW p)]
      exact map_add (𝒰.act g) _ _)
  rw [e]; exact ⟨rfl, rfl⟩

/-- The representative `(q + r, y) ↦ P(f(q, y), r)`, for `q ∈ W - T'` and `r ∈ V`. -/
def Pairing.psiRep {A : Type*} [TopologicalSpace A] {B : Set A} {a : G → A → A}
    (P : X.Pairing Z (∞ : OnePoint ↥V.1) (sphereAct V))
    {T' : 𝒰.indexingSet} (hT : T'.1 = T.1 ⊔ V.1) (hTV : T.1 ⟂ V.1) {W : 𝒰.indexingSet}
    (f : X.StableRep H T' B a W) : Z.StableRep H T B a W where
  le := (hT ▸ le_sup_left : T.1 ≤ T'.1).trans f.le
  toFun := onePointSplitExt (psiSplit hT hTV f.le)
      (Function.LeftInverse.isClosedEmbedding (psiJoin_split hT hTV f.le)
        (psiJoin hT hTV f.le).continuous (psiSplit hT hTV f.le).continuous)
    (Z.base W) ((P.map W).comp ⟨fun x => (f.toFun (x.1, x.2.1), x.2.2), by fun_prop⟩)
    (fun y r => by
      show P.map W (f.toFun (∞, y), r) = _
      rw [f.map_infty, P.map_base])
    (fun _ _ => P.map_infty W _)
  map_infty _ := rfl
  map_base p y hy := by
    induction p using OnePoint.rec with
    | infty => rfl
    | coe p =>
      show P.map W (f.toFun (_, y), _) = _
      rw [f.map_base _ y hy, P.map_base]
  map_act g hg p q y hq := by
    obtain ⟨h₁, h₂⟩ := psiSplit_act hT hTV f.le g p q hq
    show P.map W (f.toFun (_, a g y), _) = Z.act W g (P.map W (f.toFun (_, y), _))
    rw [f.map_act g hg _ _ y h₁, ← P.map_act]
    exact congrArg (fun s => P.map W (_, s)) (congrArg OnePoint.some (Subtype.ext h₂))

/-- The map `ψ^V : π_k^H(sh_V X) → π_k^H(X ∧ S^V)`: a representative over `T' = T ⊕ V` goes to the
representative over `T` that reads the coordinate in `V` on the sphere `S^V`. -/
def psi (P : X.Pairing Z (∞ : OnePoint ↥V.1) (sphereAct V)) (_hP : P.IsSmash) (H)
    (T T' : 𝒰.indexingSet) (hT : T'.1 = T.1 ⊔ V.1) (hTV : T.1 ⟂ V.1) (n : ℕ) :
    X.homotopyGroup H T' n → Z.homotopyGroup H T n :=
  Quot.map (fun f => ⟨f.1, P.psiRep hT hTV f.2⟩) fun f f' ⟨h, F, h0, h1, hi, hb, ha⟩ =>
    ⟨h, (onePointSplitExt (psiSplit hT hTV f'.2.le)
      (Function.LeftInverse.isClosedEmbedding (psiJoin_split hT hTV f'.2.le)
        (psiJoin hT hTV f'.2.le).continuous (psiSplit hT hTV f'.2.le).continuous) (Z.base f'.1)
      ((P.map f'.1).comp ⟨fun x => (F (x.2.1.1, (x.1, x.2.1.2)), x.2.2), by fun_prop⟩)
      (fun y r => by show P.map _ (F (y.1, (∞, y.2)), r) = _; rw [hi, P.map_base])
      (fun _ _ => P.map_infty _ _)).comp ⟨fun x => (x.2.1, (x.1, x.2.2)), by fun_prop⟩,
    fun ⟨p, y⟩ => by
      induction p using OnePoint.rec with
      | infty => rfl
      | coe p =>
        show P.map _ (F (0, (_, y)), _) = P.map _ (f'.2.toFun (_, y), _)
        rw [h0],
    fun p y q r hpqr => by
      set x := psiSplit hT hTV f.2.le q
      have hx : (q : U) = x.1 + x.2 := congrArg Subtype.val (psiJoin_split hT hTV f.2.le q).symm
      have e := psiSplit_eq hT hTV f'.2.le p
        ⟨x.1 + r, f'.1.1.add_mem (h x.1.2.1) r.2.1,
          T'.1ᗮ.add_mem x.1.2.2 (Submodule.orthogonal_le f.2.le r.2.2)⟩ x.2
        (by rw [hpqr, hx]; exact add_right_comm _ _ _)
      show P.map _ (F (1, (.some (psiSplit hT hTV f'.2.le p).1, y)),
        .some (psiSplit hT hTV f'.2.le p).2) = Z.structureMap _ _ h (P.map _ (f.2.toFun
          (.some x.1, y), .some x.2), .some r)
      rw [e, h1 _ y x.1 r rfl, P.map_structureMap],
    fun _ _ => rfl,
    fun t p y hy => by
      induction p using OnePoint.rec with
      | infty => rfl
      | coe p =>
        show P.map _ (F (t, (_, y)), _) = _
        rw [hb t _ y hy, P.map_base],
    fun t g hg p q y hq => by
      obtain ⟨h₁, h₂⟩ := psiSplit_act hT hTV f'.2.le g p q hq
      show P.map _ (F (t, (_, y)), _) = Z.act _ g (P.map _ (F (t, (_, y)), _))
      rw [ha t g hg _ _ y h₁, ← P.map_act]
      exact congrArg (fun s => P.map _ (_, s)) (congrArg OnePoint.some (Subtype.ext h₂))⟩

open Set


/-- The collapse of a space onto the one-point compactification of a subset. -/
def collapse {Y : Type*} [TopologicalSpace Y] (O : Set Y) [DecidablePred (· ∈ O)] (y : Y) :
    OnePoint O :=
  if h : y ∈ O then .some ⟨y, h⟩ else ∞

theorem continuous_collapse {Y : Type*} [TopologicalSpace Y] [T2Space Y] {O : Set Y}
    [DecidablePred (· ∈ O)] (hO : IsOpen O) : Continuous (collapse O) := by
  rw [continuous_def]
  intro s hs
  by_cases h : ∞ ∈ s
  · obtain ⟨hK, -⟩ := (OnePoint.isOpen_iff_of_mem' h).1 hs
    have e : collapse O ⁻¹' s = ((↑) '' ((↑) ⁻¹' s : Set O)ᶜ : Set Y)ᶜ := by
      ext y
      simp only [mem_preimage, mem_compl_iff, mem_image, not_exists, not_and, collapse]
      constructor
      · rintro hy ⟨z, hz⟩ hzs rfl
        rw [dif_pos hz] at hy; exact hzs hy
      · intro hy
        split_ifs with hyO
        · by_contra hn; exact hy ⟨y, hyO⟩ hn rfl
        · exact h
    rw [e]
    exact (hK.image continuous_subtype_val).isClosed.isOpen_compl
  · have ho := (OnePoint.isOpen_iff_of_notMem h).1 hs
    have e : collapse O ⁻¹' s = (↑) '' ((↑) ⁻¹' s : Set O) := by
      ext y
      simp only [mem_preimage, mem_image, collapse]
      constructor
      · intro hy
        split_ifs at hy with hyO
        · exact ⟨⟨y, hyO⟩, hy, rfl⟩
        · exact (h hy).elim
      · rintro ⟨z, hz, rfl⟩
        rw [dif_pos z.2]; exact hz
    rw [e]
    exact hO.isOpenMap_subtype_val _ ho

/-- The circle as the one-point compactification of `(-1, 1)`. -/
def iooHomeo : OnePoint (Ioo (-1 : ℝ) 1) ≃ₜ OnePoint ℝ :=
  (orderIsoIooNegOneOne ℝ).symm.toHomeomorph.onePointCongr

theorem iooHomeo_infty : iooHomeo ∞ = ∞ := rfl

theorem iooHomeo_some (x : Ioo (-1 : ℝ) 1) :
    iooHomeo (.some x) = .some ((orderIsoIooNegOneOne ℝ).symm x) := rfl

/-- The quotient map `I → S¹ = ℝ ∪ {∞}`, increasing on `(0, 1)`, that sends both ends to `∞`. -/
def circleQuot : C(I, OnePoint ℝ) :=
  ⟨fun t => iooHomeo (collapse (Ioo (-1 : ℝ) 1) (2 * (t : ℝ) - 1)),
    iooHomeo.continuous.comp ((continuous_collapse isOpen_Ioo).comp (by fun_prop))⟩

theorem circleQuot_eq_infty_iff (t : I) : circleQuot t = ∞ ↔ (t : ℝ) = 0 ∨ (t : ℝ) = 1 := by
  have ht := t.2
  simp only [circleQuot, ContinuousMap.coe_mk, collapse]
  split_ifs with h
  · rw [iooHomeo_some]
    simp only [OnePoint.coe_ne_infty, false_iff, not_or]
    simp only [mem_Ioo] at h
    constructor <;> intro h' <;> rw [h'] at h <;> linarith [h.1, h.2]
  · rw [iooHomeo_infty]
    simp only [true_iff]
    simp only [mem_Ioo, not_and_or, not_lt] at h
    rcases h with h | h
    · left; linarith [ht.1]
    · right; linarith [ht.2]

theorem circleQuot_zero : circleQuot 0 = ∞ := (circleQuot_eq_infty_iff 0).2 (Or.inl rfl)

theorem circleQuot_one : circleQuot 1 = ∞ := (circleQuot_eq_infty_iff 1).2 (Or.inr rfl)

theorem circleQuot_fibre {s t : I} (h : circleQuot s = circleQuot t) :
    s = t ∨ circleQuot s = ∞ := by
  by_cases hs : circleQuot s = ∞
  · exact Or.inr hs
  left
  have ht : circleQuot t ≠ ∞ := h ▸ hs
  simp only [circleQuot, ContinuousMap.coe_mk, collapse] at h hs ht
  split_ifs at h hs ht with h₁ h₂
  · have := iooHomeo.injective h
    simp only [OnePoint.some_eq_iff, Subtype.mk.injEq] at this
    exact Subtype.ext (by linarith)
  all_goals first
    | exact absurd iooHomeo_infty hs
    | exact absurd iooHomeo_infty ht

theorem circleQuot_surjective : Function.Surjective circleQuot := by
  intro z
  induction z using OnePoint.rec with
  | infty => exact ⟨0, circleQuot_zero⟩
  | coe x =>
    set e := orderIsoIooNegOneOne ℝ x
    have he := e.2
    refine ⟨⟨((e : ℝ) + 1) / 2, Set.mem_Icc.2 ⟨by linarith [he.1], by linarith [he.2]⟩⟩, ?_⟩
    simp only [circleQuot, ContinuousMap.coe_mk, collapse]
    have hm : 2 * (((e : ℝ) + 1) / 2) - 1 ∈ Ioo (-1 : ℝ) 1 := by
      rw [show 2 * (((e : ℝ) + 1) / 2) - 1 = e by ring]; exact he
    rw [dif_pos hm]
    rw [iooHomeo_some]
    congr 1
    rw [OrderIso.symm_apply_eq]
    exact Subtype.ext (by simp only [e]; ring)

instance instFiniteDimensionalSphereCoord {W T : 𝒰.indexingSet} :
    FiniteDimensional ℝ ↥(W.1 ⊓ T.1ᗮ) :=
  have := W.2.1; Submodule.finiteDimensional_inf_left _ _

variable (X H T) in
/-- The space of based `H`-equivariant maps `S^{W-T} → X W`. -/
abbrev MapSpace (W : 𝒰.indexingSet) :=
  {φ : C(OnePoint ↥(W.1 ⊓ T.1ᗮ), X.space W) // φ ∞ = X.base W ∧ ∀ g ∈ H,
    ∀ (p q : ↥(W.1 ⊓ T.1ᗮ)), (q : U) = 𝒰.act g p → φ (.some q) = X.act W g (φ (.some p))}

variable (X H T) in
/-- The constant map at the base point. -/
def mapBase (W : 𝒰.indexingSet) : MapSpace X H T W :=
  ⟨.const _ (X.base W), rfl, fun g _ _ _ _ => (X.act_base W g).symm⟩

/-- The quotient map `Iᵐ → (S¹)ᵐ`. -/
def cubeQuot (m : ℕ) : C(I^(Fin m), Fin m → OnePoint ℝ) :=
  ⟨fun t i => circleQuot (t i), continuous_pi fun i => circleQuot.continuous.comp
    (continuous_apply i)⟩

theorem cubeQuot_infty {m : ℕ} (t : I^(Fin m)) :
    (∃ i, cubeQuot m t i = ∞) ↔ t ∈ Cube.boundary (Fin m) := by
  simp only [cubeQuot, ContinuousMap.coe_mk, circleQuot_eq_infty_iff, Cube.boundary,
    Set.mem_ofPred_eq, Set.Icc.coe_eq_zero, Set.Icc.coe_eq_one]

theorem cubeQuot_fibre {m : ℕ} {t t' : I^(Fin m)} (h : cubeQuot m t = cubeQuot m t') :
    t = t' ∨ (t ∈ Cube.boundary (Fin m) ∧ t' ∈ Cube.boundary (Fin m)) := by
  by_cases hall : ∀ i, t i = t' i
  · exact Or.inl (funext hall)
  push Not at hall
  obtain ⟨i, hi⟩ := hall
  have hq := congrFun h i
  rcases circleQuot_fibre hq with e | e
  · exact (hi e).elim
  · exact Or.inr ⟨(cubeQuot_infty t).1 ⟨i, e⟩, (cubeQuot_infty t').1 ⟨i, hq ▸ e⟩⟩

theorem cubeQuot_surjective (m : ℕ) : Function.Surjective (cubeQuot m) := fun y =>
  ⟨fun i => (circleQuot_surjective (y i)).choose,
    funext fun i => (circleQuot_surjective (y i)).choose_spec⟩

/-- The quotient map `Y × Iᵐ → Y × (S¹)ᵐ`. -/
def prodQuot (m : ℕ) (Y : Type*) [TopologicalSpace Y] :
    C(Y × I^(Fin m), Y × (Fin m → OnePoint ℝ)) :=
  (ContinuousMap.id Y).prodMap (cubeQuot m)

theorem isQuotientMap_prodQuot (m : ℕ) (Y : Type*) [TopologicalSpace Y] [CompactSpace Y]
    [T2Space Y] : IsQuotientMap (prodQuot m Y) :=
  IsQuotientMap.of_surjective_continuous
    (by exact Function.Surjective.prodMap Function.surjective_id (cubeQuot_surjective m))
    (prodQuot m Y).continuous

variable {m : ℕ}

/-- The representatives with `A/B = Sᵐ`. -/
abbrev SRep (X : GPrespectrum.{w, u, v} 𝒰) (H T) (m : ℕ) (W : 𝒰.indexingSet) :=
  X.StableRep H T {y : Fin m → OnePoint ℝ | ∃ i, y i = ∞} (fun _ y => y) W

/-- A representative with `A/B = Sᵐ` as a map from the cube to the maps `S^{W-T} → X W`. -/
def StableRep.curryLoop {W : 𝒰.indexingSet} (f : X.SRep H T m W) :
    C(Fin m → I, C(OnePoint ↥(W.1 ⊓ T.1ᗮ), X.space W)) :=
  (f.toFun.comp ⟨fun x : (Fin m → I) × OnePoint ↥(W.1 ⊓ T.1ᗮ) => (x.2, cubeQuot m x.1),
    by fun_prop⟩).curry

/-- A representative with `A/B = Sᵐ` as an `m`-dimensional loop of based equivariant maps. -/
def StableRep.toGenLoop {W : 𝒰.indexingSet} (f : X.SRep H T m W) :
    GenLoop (Fin m) (MapSpace X H T W) (mapBase X H T W) :=
  ⟨⟨fun t => ⟨f.curryLoop t, f.map_infty _, fun g hg p q hq => f.map_act g hg p q _ hq⟩,
    f.curryLoop.continuous.subtype_mk _⟩,
   fun t ht => Subtype.ext (ContinuousMap.ext fun p => by
      obtain ⟨i, hi⟩ := (cubeQuot_infty t).2 ht
      exact f.map_base p _ ⟨i, hi⟩)⟩

theorem StableRep.toGenLoop_apply {W : 𝒰.indexingSet} (f : X.SRep H T m W) (t p) :
    (f.toGenLoop t).1 p = f.toFun (p, cubeQuot m t) := rfl

/-- The evaluation of an `m`-dimensional loop of maps. -/
def genLoopEval {W : 𝒰.indexingSet} (γ : GenLoop (Fin m) (MapSpace X H T W) (mapBase X H T W)) :
    C(OnePoint ↥(W.1 ⊓ T.1ᗮ) × (Fin m → I), X.space W) :=
  ⟨fun x => (γ x.2).1 x.1, continuous_eval.comp (((continuous_subtype_val.comp
    (γ : C(Fin m → I, MapSpace X H T W)).continuous).comp continuous_snd).prodMk
      continuous_fst)⟩

theorem genLoopEval_factors {W : 𝒰.indexingSet}
    (γ : GenLoop (Fin m) (MapSpace X H T W) (mapBase X H T W)) :
    Function.FactorsThrough (genLoopEval γ) (prodQuot m (OnePoint ↥(W.1 ⊓ T.1ᗮ))) := by
  rintro ⟨p, t⟩ ⟨p', t'⟩ h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  simp only [prodQuot, ContinuousMap.prodMap_apply] at h1 h2
  subst h1
  rcases cubeQuot_fibre h2 with rfl | ⟨ht, ht'⟩
  · rfl
  · show (γ t).1 p = (γ t').1 p
    rw [GenLoop.boundary γ t ht, GenLoop.boundary γ t' ht']

/-- An `m`-dimensional loop of maps as a map on `S^{W-T} × (S¹)ᵐ`. -/
def fromGenLoopFun {W : 𝒰.indexingSet} (γ : GenLoop (Fin m) (MapSpace X H T W) (mapBase X H T W)) :
    C(OnePoint ↥(W.1 ⊓ T.1ᗮ) × (Fin m → OnePoint ℝ), X.space W) :=
  (isQuotientMap_prodQuot m _).lift (genLoopEval γ) (genLoopEval_factors γ)

theorem fromGenLoopFun_apply {W : 𝒰.indexingSet}
    (γ : GenLoop (Fin m) (MapSpace X H T W) (mapBase X H T W)) (p : OnePoint ↥(W.1 ⊓ T.1ᗮ))
    (t : Fin m → I) : fromGenLoopFun γ (p, cubeQuot m t) = (γ t).1 p :=
  ContinuousMap.congr_fun ((isQuotientMap_prodQuot m _).lift_comp (genLoopEval γ)
    (genLoopEval_factors γ)) (p, t)

/-- An `m`-dimensional loop of based equivariant maps as a representative with `A/B = Sᵐ`. -/
def fromGenLoop {W : 𝒰.indexingSet} (hTW : T.1 ≤ W.1)
    (γ : GenLoop (Fin m) (MapSpace X H T W) (mapBase X H T W)) : X.SRep H T m W where
  le := hTW
  toFun := fromGenLoopFun γ
  map_infty y := by
    obtain ⟨t, rfl⟩ := cubeQuot_surjective m y
    rw [fromGenLoopFun_apply]; exact (γ t).2.1
  map_base p y := by
    rintro ⟨i, hi⟩
    obtain ⟨t, rfl⟩ := cubeQuot_surjective m y
    rw [fromGenLoopFun_apply, GenLoop.boundary γ t ((cubeQuot_infty t).1 ⟨i, hi⟩)]; rfl
  map_act g hg p q y hq := by
    obtain ⟨t, rfl⟩ := cubeQuot_surjective m y
    rw [fromGenLoopFun_apply, fromGenLoopFun_apply]; exact (γ t).2.2 g hg p q hq

theorem toGenLoop_fromGenLoop {W : 𝒰.indexingSet} (hTW : T.1 ≤ W.1)
    (γ : GenLoop (Fin m) (MapSpace X H T W) (mapBase X H T W)) :
    (fromGenLoop hTW γ).toGenLoop = γ :=
  GenLoop.ext _ _ fun t => Subtype.ext (ContinuousMap.ext fun p => fromGenLoopFun_apply γ p t)

theorem fromGenLoop_toGenLoop {W : 𝒰.indexingSet} (f : X.SRep H T m W) :
    fromGenLoop f.le f.toGenLoop = f :=
  StableRep.ext (ContinuousMap.ext fun ⟨p, y⟩ => by
    obtain ⟨t, rfl⟩ := cubeQuot_surjective m y
    exact fromGenLoopFun_apply _ p t)


theorem StableRep.toGenLoop_homotopic {W : 𝒰.indexingSet} {f₁ f₂ : X.SRep H T m W}
    (hf : f₁.Homot f₂) : GenLoop.Homotopic f₁.toGenLoop f₂.toGenLoop := by
  obtain ⟨F, h0, h1, hi, hb, ha⟩ := hf
  let c : C(I × (Fin m → I), C(OnePoint ↥(W.1 ⊓ T.1ᗮ), X.space W)) :=
    (F.comp ⟨fun x : (I × (Fin m → I)) × OnePoint ↥(W.1 ⊓ T.1ᗮ) =>
      (x.1.1, (x.2, cubeQuot m x.1.2)), by fun_prop⟩).curry
  exact ⟨{ toFun := fun x => ⟨c x, hi x.1 _, fun g hg p q hq => ha x.1 g hg p q _ hq⟩
           continuous_toFun := c.continuous.subtype_mk _
           map_zero_left := fun t => Subtype.ext (ContinuousMap.ext fun p => h0 _)
           map_one_left := fun t => Subtype.ext (ContinuousMap.ext fun p => by
             induction p using OnePoint.rec with
             | infty => exact (hi 1 _).trans (f₂.map_infty _).symm
             | coe p => exact h1 p _)
           prop' := fun s t ht => by
             obtain ⟨i, hi'⟩ := (cubeQuot_infty t).2 ht
             exact Subtype.ext (ContinuousMap.ext fun p =>
               (hb s p _ ⟨i, hi'⟩).trans (f₁.map_base p _ ⟨i, hi'⟩).symm) }⟩

theorem descend_factors {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (c : C(Y × (Fin m → I), Z)) (z₀ : Z)
    (hc : ∀ y t, t ∈ Cube.boundary (Fin m) → c (y, t) = z₀) :
    Function.FactorsThrough c (prodQuot m Y) := by
  rintro ⟨p, t⟩ ⟨p', t'⟩ h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  simp only [prodQuot, ContinuousMap.prodMap_apply] at h1 h2
  subst h1
  rcases cubeQuot_fibre h2 with rfl | ⟨ht, ht'⟩
  · rfl
  · exact (hc p t ht).trans (hc p t' ht').symm

/-- A map on `Y × Iᵐ` that is constant on the boundary of the cube, as a map on `Y × (S¹)ᵐ`. -/
def descend {Y Z : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [TopologicalSpace Z]
    (c : C(Y × (Fin m → I), Z)) (z₀ : Z)
    (hc : ∀ y t, t ∈ Cube.boundary (Fin m) → c (y, t) = z₀) :
    C(Y × (Fin m → OnePoint ℝ), Z) :=
  (isQuotientMap_prodQuot m Y).lift c (descend_factors c z₀ hc)

theorem descend_apply {Y Z : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [TopologicalSpace Z] (c : C(Y × (Fin m → I), Z)) (z₀ : Z)
    (hc : ∀ y t, t ∈ Cube.boundary (Fin m) → c (y, t) = z₀) (y : Y) (t : Fin m → I) :
    descend c z₀ hc (y, cubeQuot m t) = c (y, t) :=
  ContinuousMap.congr_fun ((isQuotientMap_prodQuot m Y).lift_comp c
    (descend_factors c z₀ hc)) (y, t)

theorem StableRep.homot_of_homotopic {W : 𝒰.indexingSet} {f₁ f₂ : X.SRep H T m W}
    (hK : GenLoop.Homotopic f₁.toGenLoop f₂.toGenLoop) : f₁.Homot f₂ := by
  obtain ⟨K⟩ := hK
  let c : C((I × OnePoint ↥(W.1 ⊓ T.1ᗮ)) × (Fin m → I), X.space W) :=
    ⟨fun x => (K (x.1.1, x.2)).1 x.1.2, continuous_eval.comp ((continuous_subtype_val.comp
      (K.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))).prodMk
        (continuous_snd.comp continuous_fst))⟩
  have hc : ∀ y t, t ∈ Cube.boundary (Fin m) → c (y, t) = X.base W := fun y t ht => by
    show (K (y.1, t)).1 y.2 = _
    rw [K.eq_fst y.1 ht]
    exact congrArg (fun φ : MapSpace X H T W => φ.1 y.2) (GenLoop.boundary f₁.toGenLoop t ht)
  refine ⟨(descend c (X.base W) hc).comp ⟨fun x => ((x.1, x.2.1), x.2.2), by fun_prop⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨p, y⟩
    obtain ⟨t, rfl⟩ := cubeQuot_surjective m y
    show descend c _ hc ((0, p), cubeQuot m t) = _
    rw [descend_apply]
    show (K (0, t)).1 p = _
    rw [K.apply_zero]; rfl
  · intro p y
    obtain ⟨t, rfl⟩ := cubeQuot_surjective m y
    show descend c _ hc ((1, _), cubeQuot m t) = _
    rw [descend_apply]
    show (K (1, t)).1 _ = _
    rw [K.apply_one]; rfl
  · intro s y
    obtain ⟨t, rfl⟩ := cubeQuot_surjective m y
    show descend c _ hc ((s, ∞), cubeQuot m t) = _
    rw [descend_apply]; exact (K (s, t)).2.1
  · rintro s p y ⟨i, hi⟩
    obtain ⟨t, rfl⟩ := cubeQuot_surjective m y
    show descend c _ hc ((s, p), cubeQuot m t) = _
    rw [descend_apply]; exact hc (s, p) t ((cubeQuot_infty t).1 ⟨i, hi⟩)
  · intro s g hg p q y hq
    obtain ⟨t, rfl⟩ := cubeQuot_surjective m y
    show descend c _ hc ((s, _), cubeQuot m t) = X.act W g (descend c _ hc ((s, _), cubeQuot m t))
    rw [descend_apply, descend_apply]; exact (K (s, t)).2.2 g hg p q hq


theorem transAt_apply {N Y : Type*} [TopologicalSpace Y] [DecidableEq N] {y : Y} (i : N)
    (f g : GenLoop N Y y) (t : N → I) : GenLoop.transAt i f g t =
      if (t i : ℝ) ≤ 1 / 2
      then f (Function.update t i <| Set.projIcc 0 1 zero_le_one (2 * t i))
      else g (Function.update t i <| Set.projIcc 0 1 zero_le_one (2 * t i - 1)) := rfl

theorem symmAt_apply {N Y : Type*} [TopologicalSpace Y] [DecidableEq N] {y : Y} (i : N)
    (f : GenLoop N Y y) (t : N → I) :
    GenLoop.symmAt i f t = f fun j => if j = i then σ (t i) else t j := rfl

/-- The pinch sum of two representatives with `A/B = S^{n+1}`, in the last circle coordinate. -/
def addAt {W : 𝒰.indexingSet} (f g : X.SRep H T (n + 1) W) : X.SRep H T (n + 1) W :=
  fromGenLoop f.le (GenLoop.transAt (Fin.last n) f.toGenLoop g.toGenLoop)

/-- The representative with its last circle coordinate reversed. -/
def negAt {W : 𝒰.indexingSet} (f : X.SRep H T (n + 1) W) : X.SRep H T (n + 1) W :=
  fromGenLoop f.le (GenLoop.symmAt (Fin.last n) f.toGenLoop)

/-- The constant representative with `A/B = Sᵐ`. -/
def constRep {W : 𝒰.indexingSet} (hTW : T.1 ≤ W.1) : X.SRep H T m W :=
  fromGenLoop hTW GenLoop.const

theorem stab_addAt {V W : 𝒰.indexingSet} (h : V.1 ≤ W.1) (f g : X.SRep H T (n + 1) V) :
    (addAt f g).stab h = addAt (f.stab h) (g.stab h) :=
  StableRep.ext (ContinuousMap.ext fun ⟨p, y⟩ => by
    obtain ⟨t, rfl⟩ := cubeQuot_surjective _ y
    induction p using OnePoint.rec with
    | infty => exact (StableRep.map_infty _ _).trans (StableRep.map_infty _ _).symm
    | coe p =>
      set x := stabSplit f.le h p
      have hp : (p : U) = x.1 + x.2 := (congrArg Subtype.val (stabJoin_split f.le h p)).symm
      rw [StableRep.stab_apply h _ p x.1 x.2 hp]
      show X.structureMap V W h (fromGenLoopFun _ (_, cubeQuot _ t), _) =
        fromGenLoopFun _ (_, cubeQuot _ t)
      rw [fromGenLoopFun_apply, fromGenLoopFun_apply, transAt_apply, transAt_apply]
      split_ifs <;> exact (StableRep.stab_apply h _ p x.1 x.2 hp _).symm)

theorem stab_negAt {V W : 𝒰.indexingSet} (h : V.1 ≤ W.1) (f : X.SRep H T (n + 1) V) :
    (negAt f).stab h = negAt (f.stab h) :=
  StableRep.ext (ContinuousMap.ext fun ⟨p, y⟩ => by
    obtain ⟨t, rfl⟩ := cubeQuot_surjective _ y
    induction p using OnePoint.rec with
    | infty => exact (StableRep.map_infty _ _).trans (StableRep.map_infty _ _).symm
    | coe p =>
      set x := stabSplit f.le h p
      have hp : (p : U) = x.1 + x.2 := (congrArg Subtype.val (stabJoin_split f.le h p)).symm
      rw [StableRep.stab_apply h _ p x.1 x.2 hp]
      show X.structureMap V W h (fromGenLoopFun _ (_, cubeQuot _ t), _) =
        fromGenLoopFun _ (_, cubeQuot _ t)
      rw [fromGenLoopFun_apply, fromGenLoopFun_apply, symmAt_apply, symmAt_apply]
      exact (StableRep.stab_apply h _ p x.1 x.2 hp _).symm)

theorem stab_constRep {V W : 𝒰.indexingSet} (h : V.1 ≤ W.1) (hTV : T.1 ≤ V.1) :
    (constRep (X := X) (H := H) (m := m) hTV).stab h = constRep (hTV.trans h) :=
  StableRep.ext (ContinuousMap.ext fun ⟨p, y⟩ => by
    obtain ⟨t, rfl⟩ := cubeQuot_surjective _ y
    induction p using OnePoint.rec with
    | infty => exact (StableRep.map_infty _ _).trans (StableRep.map_infty _ _).symm
    | coe p =>
      set x := stabSplit hTV h p
      have hp : (p : U) = x.1 + x.2 := (congrArg Subtype.val (stabJoin_split hTV h p)).symm
      rw [StableRep.stab_apply h _ p x.1 x.2 hp]
      show X.structureMap V W h (fromGenLoopFun _ (_, cubeQuot _ t), _) =
        fromGenLoopFun _ (_, cubeQuot _ t)
      rw [fromGenLoopFun_apply, fromGenLoopFun_apply]
      exact X.structureMap_base _ _ _ _)

/-- The class of a representative in the `m`-th homotopy group of the space of based equivariant
maps `S^{W-T} → X W`. -/
def hmk {W : 𝒰.indexingSet} (f : X.SRep H T m W) :
    HomotopyGroup (Fin m) (MapSpace X H T W) (mapBase X H T W) :=
  ⟦f.toGenLoop⟧

theorem hmk_fromGenLoop {W : 𝒰.indexingSet} (hTW : T.1 ≤ W.1)
    (γ : GenLoop (Fin m) (MapSpace X H T W) (mapBase X H T W)) :
    hmk (fromGenLoop hTW γ) =
      (Quotient.mk _ γ : HomotopyGroup (Fin m) (MapSpace X H T W) (mapBase X H T W)) :=
  congrArg _ (toGenLoop_fromGenLoop hTW γ)

/-- The map from the `m`-th homotopy group of the space of maps at one level to the stable classes.
-/
def levelClass {W : 𝒰.indexingSet} (hTW : T.1 ≤ W.1) :
    HomotopyGroup (Fin m) (MapSpace X H T W) (mapBase X H T W) → X.homotopyGroup H T m :=
  Quotient.lift (fun γ => (fromGenLoop hTW γ).cls) fun γ δ h =>
    (StableRep.homot_of_homotopic (f₁ := fromGenLoop hTW γ) (f₂ := fromGenLoop hTW δ) (by
      rw [toGenLoop_fromGenLoop, toGenLoop_fromGenLoop]; exact h)).cls_eq

theorem levelClass_mk {W : 𝒰.indexingSet} (f : X.SRep H T m W) (hTW : T.1 ≤ W.1) :
    levelClass hTW (hmk f) = f.cls :=
  congrArg StableRep.cls (fromGenLoop_toGenLoop f)

theorem mk_eq_of_homot {W : 𝒰.indexingSet} {f₁ f₂ : X.SRep H T m W} (h : f₁.Homot f₂) :
    hmk f₁ = hmk f₂ :=
  Quotient.sound (StableRep.toGenLoop_homotopic h)

theorem cls_addAt {W : 𝒰.indexingSet} (f g : X.SRep H T (n + 1) W) :
    (addAt f g).cls = levelClass f.le (hmk g * hmk f) := by
  rw [show hmk g * hmk f = ⟦GenLoop.transAt (Fin.last n) f.toGenLoop g.toGenLoop⟧ from
    HomotopyGroup.mul_spec]
  rfl

theorem cls_negAt {W : 𝒰.indexingSet} (f : X.SRep H T (n + 1) W) :
    (negAt f).cls = levelClass f.le (hmk f)⁻¹ := by
  rw [show (hmk f)⁻¹ = ⟦GenLoop.symmAt (Fin.last n) f.toGenLoop⟧ from HomotopyGroup.inv_spec]
  rfl

/-- The sum of the classes of two representatives of `π^H(S^{n+1}; sh_T X)`: the class of the pinch
sum at a common level. -/
def addRep {V V' : 𝒰.indexingSet} (f : X.SRep H T (n + 1) V) (g : X.SRep H T (n + 1) V') :
    X.homotopyGroup H T (n + 1) :=
  (addAt (f.stab (W := indexSup V V') le_sup_left)
    (g.stab (W := indexSup V V') le_sup_right)).cls

theorem addAt_cls_congr {W : 𝒰.indexingSet} {f₁ f₂ g₁ g₂ : X.SRep H T (n + 1) W}
    (hf : f₁.Homot f₂) (hg : g₁.Homot g₂) : (addAt f₁ g₁).cls = (addAt f₂ g₂).cls := by
  rw [cls_addAt, cls_addAt, mk_eq_of_homot hf, mk_eq_of_homot hg]

theorem cls_addAt_stab {V V' W : 𝒰.indexingSet} (f : X.SRep H T (n + 1) V)
    (g : X.SRep H T (n + 1) V') (hV : V.1 ≤ W.1) (hV' : V'.1 ≤ W.1) :
    (addAt (f.stab hV) (g.stab hV')).cls = addRep f g := by
  have h0 : (indexSup V V').1 ≤ W.1 := sup_le hV hV'
  rw [← StableRep.stab_stab (W := indexSup V V') le_sup_left h0 f,
    ← StableRep.stab_stab (W := indexSup V V') le_sup_right h0 g, ← stab_addAt,
    StableRep.cls_stab]
  rfl

theorem addRep_congr_left {V V₁ V' : 𝒰.indexingSet} {f : X.SRep H T (n + 1) V}
    {f' : X.SRep H T (n + 1) V₁} (hs : f.Stabilizes f') (g : X.SRep H T (n + 1) V') :
    addRep f g = addRep f' g := by
  obtain ⟨h, hf⟩ := hs.homot
  have hW : V₁.1 ≤ (indexSup V₁ V').1 := le_sup_left
  have e := StableRep.stab_homot hW hf
  rw [StableRep.stab_stab] at e
  exact ((addAt_cls_congr e (StableRep.Homot.refl _)).trans (cls_addAt_stab f g _ _)).symm

theorem addRep_congr_right {V V' V₁ : 𝒰.indexingSet} (f : X.SRep H T (n + 1) V)
    {g : X.SRep H T (n + 1) V'} {g' : X.SRep H T (n + 1) V₁} (hs : g.Stabilizes g') :
    addRep f g = addRep f g' := by
  obtain ⟨h, hg⟩ := hs.homot
  have hW : V₁.1 ≤ (indexSup V V₁).1 := le_sup_right
  have e := StableRep.stab_homot hW hg
  rw [StableRep.stab_stab] at e
  exact ((addAt_cls_congr (StableRep.Homot.refl _) e).trans (cls_addAt_stab f g _ _)).symm

theorem negAt_cls_congr {V V₁ : 𝒰.indexingSet} {f : X.SRep H T (n + 1) V}
    {f' : X.SRep H T (n + 1) V₁} (hs : f.Stabilizes f') : (negAt f).cls = (negAt f').cls := by
  obtain ⟨h, hf⟩ := hs.homot
  rw [cls_negAt f', mk_eq_of_homot hf, ← cls_negAt, ← stab_negAt, StableRep.cls_stab]

instance instAddHomotopyGroup : Add (X.homotopyGroup H T (n + 1)) :=
  ⟨Quot.lift (fun f => Quot.lift (fun g => addRep f.2 g.2) fun _ _ hs => addRep_congr_right _ hs)
    fun _ _ hs => funext (Quot.ind fun g => addRep_congr_left hs g.2)⟩

instance instZeroHomotopyGroup : Zero (X.homotopyGroup H T (n + 1)) :=
  ⟨(constRep (X := X) (H := H) (m := n + 1) (W := T) le_rfl).cls⟩

instance instNegHomotopyGroup : Neg (X.homotopyGroup H T (n + 1)) :=
  ⟨Quot.lift (fun f => (negAt f.2).cls) fun _ _ hs => negAt_cls_congr hs⟩

theorem cls_add_cls {V V' : 𝒰.indexingSet} (f : X.SRep H T (n + 1) V)
    (g : X.SRep H T (n + 1) V') : f.cls + g.cls = addRep f g := rfl

theorem add_levelClass {W : 𝒰.indexingSet} (hTW : T.1 ≤ W.1)
    (ξ η : HomotopyGroup (Fin (n + 1)) (MapSpace X H T W) (mapBase X H T W)) :
    levelClass hTW ξ + levelClass hTW η = levelClass hTW (η * ξ) := by
  induction ξ using Quotient.inductionOn with | h γ => ?_
  induction η using Quotient.inductionOn with | h δ => ?_
  rw [← hmk_fromGenLoop hTW γ, ← hmk_fromGenLoop hTW δ, levelClass_mk, levelClass_mk,
    cls_add_cls,
    ← cls_addAt_stab _ _ le_rfl le_rfl, StableRep.stab_self, StableRep.stab_self, cls_addAt]

theorem neg_levelClass {W : 𝒰.indexingSet} (hTW : T.1 ≤ W.1)
    (ξ : HomotopyGroup (Fin (n + 1)) (MapSpace X H T W) (mapBase X H T W)) :
    -levelClass hTW ξ = levelClass hTW ξ⁻¹ := by
  induction ξ using Quotient.inductionOn with | h γ => ?_
  rw [← hmk_fromGenLoop hTW γ, levelClass_mk]
  exact cls_negAt _

theorem zero_levelClass {W : 𝒰.indexingSet} (hTW : T.1 ≤ W.1) :
    (0 : X.homotopyGroup H T (n + 1)) = levelClass hTW 1 := by
  show (constRep (X := X) (H := H) (m := n + 1) (W := T) le_rfl).cls = _
  rw [← StableRep.cls_stab hTW, stab_constRep]
  rfl

theorem cls_eq_levelClass {V W : 𝒰.indexingSet} (f : X.SRep H T m V) (h : V.1 ≤ W.1) :
    f.cls = levelClass (f.le.trans h) (hmk (f.stab h)) := by
  rw [levelClass_mk, StableRep.cls_stab]

instance instAddGroupHomotopyGroup : AddGroup (X.homotopyGroup H T (n + 1)) :=
  AddGroup.ofLeftAxioms
    (fun x y z => by
      induction x using Quot.ind with | mk f => ?_
      induction y using Quot.ind with | mk g => ?_
      induction z using Quot.ind with | mk k => ?_
      obtain ⟨V, f⟩ := f; obtain ⟨V', g⟩ := g; obtain ⟨V'', k⟩ := k
      let W := indexSup (indexSup V V') V''
      have hV : V.1 ≤ W.1 := le_sup_left.trans le_sup_left
      have hV' : V'.1 ≤ W.1 := le_sup_right.trans le_sup_left
      have hV'' : V''.1 ≤ W.1 := le_sup_right
      show f.cls + g.cls + k.cls = f.cls + (g.cls + k.cls)
      rw [cls_eq_levelClass f hV, cls_eq_levelClass g hV', cls_eq_levelClass k hV'',
        add_levelClass, add_levelClass, add_levelClass, add_levelClass, mul_assoc])
    (fun x => by
      induction x using Quot.ind with | mk f => ?_
      obtain ⟨V, f⟩ := f
      show 0 + f.cls = f.cls
      rw [← levelClass_mk f f.le, zero_levelClass f.le, add_levelClass, mul_one])
    (fun x => by
      induction x using Quot.ind with | mk f => ?_
      obtain ⟨V, f⟩ := f
      show -f.cls + f.cls = 0
      rw [← levelClass_mk f f.le, neg_levelClass, add_levelClass, mul_inv_cancel,
        zero_levelClass f.le])

instance instAddCommGroupHomotopyGroup :
    AddCommGroup (X.homotopyGroup H T (n + 2)) :=
  { (inferInstance : AddGroup (X.homotopyGroup H T (n + 1 + 1))) with
    add_comm := fun x y => by
      induction x using Quot.ind with | mk f => ?_
      induction y using Quot.ind with | mk g => ?_
      obtain ⟨V, f⟩ := f; obtain ⟨V', g⟩ := g
      show f.cls + g.cls = g.cls + f.cls
      rw [cls_eq_levelClass f (W := indexSup V V') le_sup_left,
        cls_eq_levelClass g (W := indexSup V V') le_sup_right, add_levelClass, add_levelClass,
        mul_comm] }

open Filter


/-- The quotient map `S^Q × S^R → S^{Q × R}` of one-point compactifications. -/
def onePointProd (Q R : Type*) [TopologicalSpace Q] [T2Space Q] [TopologicalSpace R]
    [T2Space R] : C(OnePoint Q × OnePoint R, OnePoint (Q × R)) where
  toFun x := x.1.elim ∞ fun q => x.2.elim ∞ fun r => .some (q, r)
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    rintro ⟨x, y⟩
    induction x using OnePoint.rec with
    | infty =>
      show Tendsto _ _ (𝓝 ∞)
      rw [OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
      rintro K ⟨-, hK⟩
      have hC : IsCompact (Prod.fst '' K) := hK.image continuous_fst
      filter_upwards [prod_mem_nhds (OnePoint.hasBasis_nhds_infty.mem_of_mem
        ⟨hC.isClosed, hC⟩) univ_mem] with xy hxy
      obtain ⟨x, y⟩ := xy
      obtain ⟨hx, -⟩ := hxy
      induction x using OnePoint.rec with
      | infty => exact Or.inr rfl
      | coe q =>
        induction y using OnePoint.rec with
        | infty => exact Or.inr rfl
        | coe r =>
          refine Or.inl ⟨(q, r), fun h => ?_, rfl⟩
          obtain ⟨q', hq', e⟩ | e := hx
          · obtain rfl := OnePoint.coe_injective e
            exact hq' ⟨_, h, rfl⟩
          · exact OnePoint.coe_ne_infty q e
    | coe q =>
      induction y using OnePoint.rec with
      | infty =>
        show Tendsto _ _ (𝓝 ∞)
        rw [OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
        rintro K ⟨-, hK⟩
        have hC : IsCompact (Prod.snd '' K) := hK.image continuous_snd
        filter_upwards [prod_mem_nhds univ_mem (OnePoint.hasBasis_nhds_infty.mem_of_mem
          ⟨hC.isClosed, hC⟩)] with xy hxy
        obtain ⟨x, y⟩ := xy
        obtain ⟨-, hy⟩ := hxy
        induction x using OnePoint.rec with
        | infty => exact Or.inr rfl
        | coe q =>
          induction y using OnePoint.rec with
          | infty => exact Or.inr rfl
          | coe r =>
            refine Or.inl ⟨(q, r), fun h => ?_, rfl⟩
            obtain ⟨r', hr', e⟩ | e := hy
            · obtain rfl := OnePoint.coe_injective e
              exact hr' ⟨_, h, rfl⟩
            · exact OnePoint.coe_ne_infty r e
      | coe r =>
        have ho : IsOpenEmbedding (Prod.map ((↑) : Q → OnePoint Q) ((↑) : R → OnePoint R)) :=
          OnePoint.isOpenEmbedding_coe.prodMap OnePoint.isOpenEmbedding_coe
        exact (ho.continuousAt_iff (x := (q, r))).1
          (OnePoint.continuous_coe (X := Q × R)).continuousAt

variable (B) in
/-- The subset of `(S¹)ᵐ × A` that is collapsed in `Sᵐ ∧ A/B`. -/
def cubeSet (m : ℕ) : Set ((Fin m → OnePoint ℝ) × A) :=
  {y | (∃ i, y.1 i = ∞) ∨ y.2 ∈ B}

variable (a) in
/-- The action on `(S¹)ᵐ × A` through `A`. -/
def cubeAct (m : ℕ) (g : G) (y : (Fin m → OnePoint ℝ) × A) : (Fin m → OnePoint ℝ) × A :=
  (y.1, a g y.2)

/-- The representatives of `π^H(Sᵐ ∧ A/B; sh_T X)` at the level `W`. -/
abbrev CRep (X : GPrespectrum.{w, u, v} 𝒰) (H T) (B : Set A) (a) (m : ℕ) (W : 𝒰.indexingSet) :=
  X.StableRep H T (cubeSet B m) (cubeAct a m) W

variable (X H T B a) in
/-- The stable classes `π^H(Sᵐ ∧ A/B; sh_T X)`. -/
abbrev cubeClasses (m : ℕ) : Type _ :=
  X.StableClasses H T (cubeSet B m) (cubeAct a m)

section PinchLaw


/-- The quotient map that puts a time `t ∈ I` at the `i`-th circle coordinate. -/
def pinchQuot (P Y : Type*) [TopologicalSpace P] [TopologicalSpace Y] (i : Fin m) :
    C(I × (P × ((Fin m → OnePoint ℝ) × Y)), P × ((Fin m → OnePoint ℝ) × Y)) :=
  ⟨fun x => (x.2.1, (Function.update x.2.2.1 i (circleQuot x.1), x.2.2.2)),
    continuous_snd.fst.prodMk ((continuous_snd.snd.fst.update i
      (circleQuot.continuous.comp continuous_fst)).prodMk continuous_snd.snd.snd)⟩

theorem isQuotientMap_pinchQuot (P Y : Type*) [TopologicalSpace P] [TopologicalSpace Y]
    (i : Fin m) : IsQuotientMap (pinchQuot P Y i) := by
  have h₁ : IsQuotientMap (Prod.map circleQuot (id : P × ((Fin m → OnePoint ℝ) × Y) → _)) :=
    (circleQuot.continuous.isProperMap.prodMap isProperMap_id).isClosedMap.isQuotientMap
      (circleQuot.continuous.prodMap continuous_id)
      (circleQuot_surjective.prodMap Function.surjective_id)
  have h₂ : IsQuotientMap fun x : OnePoint ℝ × (P × ((Fin m → OnePoint ℝ) × Y)) =>
      (x.2.1, (Function.update x.2.2.1 i x.1, x.2.2.2)) :=
    IsQuotientMap.of_inverse (f := fun z : P × ((Fin m → OnePoint ℝ) × Y) => (z.2.1 i, z))
      (((continuous_apply i).comp continuous_snd.fst).prodMk continuous_id)
      (continuous_snd.fst.prodMk ((Continuous.update (A := fun _ : Fin m => OnePoint ℝ)
        continuous_snd.snd.fst i continuous_fst).prodMk continuous_snd.snd.snd))
      fun z => by simp only [Function.update_eq_self]
  exact h₂.comp h₁

theorem loop_apply_of_circleQuot {Z : Type*} [TopologicalSpace Z] {b : Z} (γ : Path b b)
    {t : I} (h : circleQuot t = ∞) : γ t = b := by
  rcases (circleQuot_eq_infty_iff t).1 h with h | h
  · rw [show t = 0 from Subtype.ext h, γ.source]
  · rw [show t = 1 from Subtype.ext h, γ.target]

theorem descendAt_factors {P Y Z : Type*} [TopologicalSpace P] [TopologicalSpace Y]
    [TopologicalSpace Z] (i : Fin m) {b : Z} (γ : P × ((Fin m → OnePoint ℝ) × Y) → Path b b)
    (hi : ∀ p c y s, γ (p, (Function.update c i s, y)) = γ (p, (c, y))) :
    Function.FactorsThrough (fun x : I × (P × ((Fin m → OnePoint ℝ) × Y)) => γ x.2 x.1)
      (pinchQuot P Y i) := by
  rintro ⟨t, p, c, y⟩ ⟨t', p', c', y'⟩ h
  simp only [pinchQuot, ContinuousMap.coe_mk, Prod.mk.injEq] at h
  obtain ⟨rfl, hc, rfl⟩ := h
  have hq : circleQuot t = circleQuot t' := by
    have := congrFun hc i
    rwa [Function.update_self, Function.update_self] at this
  have hcc : c' = Function.update c i (c' i) := by
    funext j
    by_cases hj : j = i
    · subst hj; rw [Function.update_self]
    · rw [Function.update_of_ne hj]
      have := (congrFun hc j).symm
      rwa [Function.update_of_ne hj, Function.update_of_ne hj] at this
  show γ (p, (c, y)) t = γ (p, (c', y)) t'
  rcases circleQuot_fibre hq with rfl | he
  · rw [hcc, hi]
  · exact (loop_apply_of_circleQuot _ he).trans (loop_apply_of_circleQuot _ (hq ▸ he)).symm

/-- A family of loops that does not depend on the `i`-th circle coordinate, as a map that reads the
time on this coordinate. -/
def descendAt {P Y Z : Type*} [TopologicalSpace P] [TopologicalSpace Y] [TopologicalSpace Z]
    (i : Fin m) {b : Z} (γ : P × ((Fin m → OnePoint ℝ) × Y) → Path b b)
    (hγ : Continuous fun x : (P × ((Fin m → OnePoint ℝ) × Y)) × I => γ x.1 x.2)
    (hi : ∀ p c y s, γ (p, (Function.update c i s, y)) = γ (p, (c, y))) :
    C(P × ((Fin m → OnePoint ℝ) × Y), Z) :=
  (isQuotientMap_pinchQuot P Y i).lift ⟨fun x => γ x.2 x.1, hγ.comp continuous_swap⟩
    (descendAt_factors i γ hi)

theorem descendAt_apply {P Y Z : Type*} [TopologicalSpace P] [TopologicalSpace Y]
    [TopologicalSpace Z] {i : Fin m} {b : Z} {γ : P × ((Fin m → OnePoint ℝ) × Y) → Path b b}
    {hγ : Continuous fun x : (P × ((Fin m → OnePoint ℝ) × Y)) × I => γ x.1 x.2}
    {hi : ∀ p c y s, γ (p, (Function.update c i s, y)) = γ (p, (c, y))} (p : P)
    (c : Fin m → OnePoint ℝ) (y : Y) (t : I) (ht : circleQuot t = c i) :
    descendAt i γ hγ hi (p, (c, y)) = γ (p, (c, y)) t := by
  have e := ContinuousMap.congr_fun ((isQuotientMap_pinchQuot P Y i).lift_comp
    ⟨fun x => γ x.2 x.1, hγ.comp continuous_swap⟩ (descendAt_factors i γ hi)) (t, (p, (c, y)))
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, pinchQuot, ht,
    Function.update_eq_self] at e
  exact e

variable (X H T B a) in
/-- The values at one time of the loops that the pinch sum joins: a map on `S^{W-T} × ((S¹)ᵐ × A)`
that does not depend on the `i`-th circle coordinate and is a based `H`-equivariant map in the
others, so a based `H`-map on `S^{W-T} ∧ S^{m-1} ∧ A/B`. -/
structure IsPinchFun (i : Fin m) (W : 𝒰.indexingSet)
    (h : OnePoint ↥(W.1 ⊓ T.1ᗮ) × ((Fin m → OnePoint ℝ) × A) → X.space W) : Prop where
  continuous : Continuous h
  update : ∀ p c y s, h (p, (Function.update c i s, y)) = h (p, (c, y))
  infty : ∀ w, h (∞, w) = X.base W
  base : ∀ p c y, ((∃ j, j ≠ i ∧ c j = ∞) ∨ y ∈ B) → h (p, (c, y)) = X.base W
  act : ∀ g ∈ H, ∀ (p q : ↥(W.1 ⊓ T.1ᗮ)) c y, (q : U) = 𝒰.act g p →
    h (.some q, (c, a g y)) = X.act W g (h (.some p, (c, y)))

/-- The loop that runs once through the `i`-th circle coordinate. -/
def loopOf (i : Fin m) {W : 𝒰.indexingSet}
    (φ : C(OnePoint ↥(W.1 ⊓ T.1ᗮ) × ((Fin m → OnePoint ℝ) × A), X.space W))
    (hφ : ∀ p c y, c i = ∞ → φ (p, (c, y)) = X.base W)
    (z : OnePoint ↥(W.1 ⊓ T.1ᗮ) × ((Fin m → OnePoint ℝ) × A)) :
    Path (X.base W) (X.base W) where
  toFun t := φ (z.1, (Function.update z.2.1 i (circleQuot t), z.2.2))
  continuous_toFun := φ.continuous.comp (continuous_const.prodMk
    ((continuous_const.update i circleQuot.continuous).prodMk continuous_const))
  source' := hφ _ _ _ (by rw [Function.update_self, circleQuot_zero])
  target' := hφ _ _ _ (by rw [Function.update_self, circleQuot_one])

theorem continuous_loopOf (i : Fin m) {W : 𝒰.indexingSet}
    (φ : C(OnePoint ↥(W.1 ⊓ T.1ᗮ) × ((Fin m → OnePoint ℝ) × A), X.space W))
    (hφ : ∀ p c y, c i = ∞ → φ (p, (c, y)) = X.base W) :
    Continuous fun x : _ × I => loopOf i φ hφ x.1 x.2 :=
  φ.continuous.comp (continuous_fst.fst.prodMk ((continuous_fst.snd.fst.update i
    (circleQuot.continuous.comp continuous_snd)).prodMk continuous_fst.snd.snd))

theorem isPinchFun_loopOf (i : Fin m) {W : 𝒰.indexingSet}
    (φ : C(OnePoint ↥(W.1 ⊓ T.1ᗮ) × ((Fin m → OnePoint ℝ) × A), X.space W))
    (hφ : ∀ p c y, c i = ∞ → φ (p, (c, y)) = X.base W) (hinf : ∀ w, φ (∞, w) = X.base W)
    (hb : ∀ p, ∀ w ∈ cubeSet B m, φ (p, w) = X.base W)
    (ha : ∀ g ∈ H, ∀ (p q : ↥(W.1 ⊓ T.1ᗮ)) w, (q : U) = 𝒰.act g p →
      φ (.some q, cubeAct a m g w) = X.act W g (φ (.some p, w))) (t : I) :
    IsPinchFun X H T B a i W fun z => loopOf i φ hφ z t where
  continuous := (continuous_loopOf i φ hφ).comp (continuous_id.prodMk continuous_const)
  update p c y s := by
    show φ (p, (Function.update (Function.update c i s) i _, y)) = _
    rw [Function.update_idem]; rfl
  infty _ := hinf _
  base p c y h := hb p _ (by
    rcases h with ⟨j, hj, hc⟩ | hy
    · exact Or.inl ⟨j, (Function.update_of_ne hj _ _).trans hc⟩
    · exact Or.inr hy)
  act g hg p q c y hq := ha g hg p q (_, y) hq

theorem IsPinchFun.const (i : Fin m) (W : 𝒰.indexingSet) :
    IsPinchFun X H T B a i W fun _ => X.base W where
  continuous := continuous_const
  update _ _ _ _ := rfl
  infty _ := rfl
  base _ _ _ _ := rfl
  act g _ _ _ _ _ _ := (X.act_base W g).symm

theorem IsPinchFun.trans {i : Fin m} {W : 𝒰.indexingSet}
    {γ γ' : OnePoint ↥(W.1 ⊓ T.1ᗮ) × ((Fin m → OnePoint ℝ) × A) → Path (X.base W) (X.base W)}
    (hγ : ∀ t, IsPinchFun X H T B a i W fun z => γ z t)
    (hγ' : ∀ t, IsPinchFun X H T B a i W fun z => γ' z t) (t : I) :
    IsPinchFun X H T B a i W fun z => (γ z).trans (γ' z) t := by
  by_cases h : (t : ℝ) ≤ 1 / 2
  · simp only [Path.trans_apply, h, dite_true]; exact hγ _
  · simp only [Path.trans_apply, h, dite_false]; exact hγ' _

variable (i : Fin m)

/-- The loops of a representative in its `i`-th circle coordinate. -/
def StableRep.loopAt {W : 𝒰.indexingSet} (f : X.CRep H T B a m W) :
    OnePoint ↥(W.1 ⊓ T.1ᗮ) × ((Fin m → OnePoint ℝ) × A) → Path (X.base W) (X.base W) :=
  loopOf i f.toFun fun p _ _ h => f.map_base p _ (Or.inl ⟨i, h⟩)

theorem StableRep.continuous_loopAt {W : 𝒰.indexingSet} (f : X.CRep H T B a m W) :
    Continuous fun x : _ × I => f.loopAt i x.1 x.2 :=
  continuous_loopOf i _ _

theorem StableRep.isPinchFun_loopAt {W : 𝒰.indexingSet} (f : X.CRep H T B a m W) (t : I) :
    IsPinchFun X H T B a i W fun z => f.loopAt i z t :=
  isPinchFun_loopOf i _ _ f.map_infty f.map_base f.map_act t

/-- The representative with given loops in the `i`-th circle coordinate. -/
def StableRep.ofLoops {W : 𝒰.indexingSet} (hTW : T.1 ≤ W.1)
    (γ : OnePoint ↥(W.1 ⊓ T.1ᗮ) × ((Fin m → OnePoint ℝ) × A) → Path (X.base W) (X.base W))
    (hγ : Continuous fun x : _ × I => γ x.1 x.2)
    (hp : ∀ t, IsPinchFun X H T B a i W fun z => γ z t) : X.CRep H T B a m W where
  le := hTW
  toFun := descendAt i γ hγ fun p c y s => Path.ext (funext fun t => (hp t).update p c y s)
  map_infty := by
    rintro ⟨c, y⟩
    obtain ⟨t, ht⟩ := circleQuot_surjective (c i)
    rw [descendAt_apply _ c y t ht]; exact (hp t).infty _
  map_base := by
    rintro p ⟨c, y⟩ h
    obtain ⟨t, ht⟩ := circleQuot_surjective (c i)
    rw [descendAt_apply p c y t ht]
    by_cases hci : c i = ∞
    · exact loop_apply_of_circleQuot _ (ht.trans hci)
    · refine (hp t).base p c y ?_
      rcases h with ⟨j, hj⟩ | hy
      · exact Or.inl ⟨j, fun e => hci (e ▸ hj), hj⟩
      · exact Or.inr hy
  map_act := by
    rintro g hg p q ⟨c, y⟩ hq
    obtain ⟨t, ht⟩ := circleQuot_surjective (c i)
    show descendAt i γ _ _ (_, (c, a g y)) = X.act W g (descendAt i γ _ _ (_, (c, y)))
    rw [descendAt_apply _ c _ t ht, descendAt_apply _ c _ t ht]
    exact (hp t).act g hg p q c y hq

section
variable {i} {W : 𝒰.indexingSet} {hTW : T.1 ≤ W.1}
  {γ : OnePoint ↥(W.1 ⊓ T.1ᗮ) × ((Fin m → OnePoint ℝ) × A) → Path (X.base W) (X.base W)}
  {hγ : Continuous fun x : _ × I => γ x.1 x.2} {hp : ∀ t, IsPinchFun X H T B a i W fun z => γ z t}

theorem StableRep.ofLoops_apply (p c y) (t : I) (ht : circleQuot t = c i) :
    (StableRep.ofLoops i hTW γ hγ hp).toFun (p, (c, y)) = γ (p, (c, y)) t :=
  descendAt_apply (hγ := hγ) (hi := fun p c y s => Path.ext (funext fun t => (hp t).update p c y s))
    p c y t ht

theorem StableRep.loopAt_ofLoops (z) : (StableRep.ofLoops i hTW γ hγ hp).loopAt i z = γ z :=
  Path.ext (funext fun t => (StableRep.ofLoops_apply (hTW := hTW) (hγ := hγ) (hp := hp) _ _ _ t
    (Function.update_self i (circleQuot t) z.2.1).symm).trans
    (by rw [(hp t).update]))

end

theorem StableRep.ofLoops_loopAt {W : 𝒰.indexingSet} (f : X.CRep H T B a m W) :
    StableRep.ofLoops i f.le (f.loopAt i) (f.continuous_loopAt i) (f.isPinchFun_loopAt i) = f :=
  StableRep.ext (ContinuousMap.ext fun ⟨p, c, y⟩ => by
    obtain ⟨t, ht⟩ := circleQuot_surjective (c i)
    rw [StableRep.ofLoops_apply p c y t ht]
    show f.toFun (p, (Function.update c i _, y)) = _
    rw [ht, Function.update_eq_self])

theorem StableRep.ofLoops_congr {W : 𝒰.indexingSet} (hTW : T.1 ≤ W.1)
    {γ γ' : OnePoint ↥(W.1 ⊓ T.1ᗮ) × ((Fin m → OnePoint ℝ) × A) → Path (X.base W) (X.base W)}
    (h : ∀ z, γ z = γ' z) (hγ : Continuous fun x : _ × I => γ x.1 x.2)
    (hp : ∀ t, IsPinchFun X H T B a i W fun z => γ z t)
    (hγ' : Continuous fun x : _ × I => γ' x.1 x.2)
    (hp' : ∀ t, IsPinchFun X H T B a i W fun z => γ' z t) :
    StableRep.ofLoops i hTW γ hγ hp = StableRep.ofLoops i hTW γ' hγ' hp' := by
  obtain rfl : γ = γ' := funext h
  rfl

theorem StableRep.homot_ofLoops {W : 𝒰.indexingSet} (hTW : T.1 ≤ W.1)
    (Γ : I × (OnePoint ↥(W.1 ⊓ T.1ᗮ) × ((Fin m → OnePoint ℝ) × A)) → Path (X.base W) (X.base W))
    (hΓ : Continuous fun x : _ × I => Γ x.1 x.2)
    (hpΓ : ∀ s t, IsPinchFun X H T B a i W fun z => Γ (s, z) t)
    {γ₀ γ₁ : OnePoint ↥(W.1 ⊓ T.1ᗮ) × ((Fin m → OnePoint ℝ) × A) → Path (X.base W) (X.base W)}
    (h₀ : ∀ z, Γ (0, z) = γ₀ z) (h₁ : ∀ z, Γ (1, z) = γ₁ z)
    (hγ₀ : Continuous fun x : _ × I => γ₀ x.1 x.2)
    (hp₀ : ∀ t, IsPinchFun X H T B a i W fun z => γ₀ z t)
    (hγ₁ : Continuous fun x : _ × I => γ₁ x.1 x.2)
    (hp₁ : ∀ t, IsPinchFun X H T B a i W fun z => γ₁ z t) :
    (StableRep.ofLoops i hTW γ₀ hγ₀ hp₀).Homot (StableRep.ofLoops i hTW γ₁ hγ₁ hp₁) := by
  obtain rfl := funext h₀
  obtain rfl := funext h₁
  let γF : (I × OnePoint ↥(W.1 ⊓ T.1ᗮ)) × ((Fin m → OnePoint ℝ) × A) →
      Path (X.base W) (X.base W) := fun x => Γ (x.1.1, (x.1.2, x.2))
  have hγF : Continuous fun x : _ × I => γF x.1 x.2 :=
    hΓ.comp (((continuous_fst.fst.fst).prodMk (continuous_fst.fst.snd.prodMk
      continuous_fst.snd)).prodMk continuous_snd)
  have hiF : ∀ p c y s, γF (p, (Function.update c i s, y)) = γF (p, (c, y)) :=
    fun p c y s => Path.ext (funext fun t => (hpΓ _ t).update _ _ _ _)
  let F := (descendAt i γF hγF hiF).comp
      (⟨fun x => ((x.1, x.2.1), x.2.2), by fun_prop⟩ :
        C(I × (OnePoint ↥(W.1 ⊓ T.1ᗮ) × ((Fin m → OnePoint ℝ) × A)), _))
  have hF : ∀ s p c y (t : I), circleQuot t = c i → F (s, (p, (c, y))) = Γ (s, (p, (c, y))) t :=
    fun s p c y t ht => descendAt_apply (γ := γF) (hγ := hγF) (hi := hiF) (s, p) c y t ht
  refine ⟨F, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨p, c, y⟩
    obtain ⟨t, ht⟩ := circleQuot_surjective (c i)
    rw [hF 0 p c y t ht, StableRep.ofLoops_apply p c y t ht]
  · rintro p ⟨c, y⟩
    obtain ⟨t, ht⟩ := circleQuot_surjective (c i)
    rw [hF 1 _ c y t ht, StableRep.ofLoops_apply _ c y t ht]
  · rintro s ⟨c, y⟩
    obtain ⟨t, ht⟩ := circleQuot_surjective (c i)
    rw [hF s _ c y t ht]; exact (hpΓ s t).infty _
  · rintro s p ⟨c, y⟩ h
    obtain ⟨t, ht⟩ := circleQuot_surjective (c i)
    rw [hF s p c y t ht]
    by_cases hci : c i = ∞
    · exact loop_apply_of_circleQuot _ (ht.trans hci)
    · refine (hpΓ s t).base p c y ?_
      rcases h with ⟨j, hj⟩ | hy
      · exact Or.inl ⟨j, fun e => hci (e ▸ hj), hj⟩
      · exact Or.inr hy
  · rintro s g hg p q ⟨c, y⟩ hq
    obtain ⟨t, ht⟩ := circleQuot_surjective (c i)
    show F (s, (_, (c, a g y))) = X.act W g (F (s, (_, (c, y))))
    rw [hF s _ c _ t ht, hF s _ c _ t ht]
    exact (hpΓ s t).act g hg p q c y hq

theorem StableRep.homot_of_reparam {W : 𝒰.indexingSet} (f k : X.CRep H T B a m W) (ρ : I → I)
    (hρ : Continuous ρ) (h0 : ρ 0 = 0) (h1 : ρ 1 = 1)
    (h : ∀ z, f.loopAt i z = (k.loopAt i z).reparam ρ hρ h0 h1) : f.Homot k := by
  have := StableRep.homot_ofLoops i f.le
    (fun x => (Path.Homotopy.reparam (k.loopAt i x.2) ρ hρ h0 h1).eval (σ x.1))
    ((k.continuous_loopAt i).comp (continuous_fst.snd.prodMk
      ((((continuous_subtype_val.comp (continuous_symm.comp (continuous_symm.comp
        continuous_fst.fst))).mul (continuous_subtype_val.comp continuous_snd)).add
          ((continuous_subtype_val.comp (continuous_symm.comp continuous_fst.fst)).mul
            (continuous_subtype_val.comp (hρ.comp continuous_snd)))).subtype_mk _)))
    (fun s t => k.isPinchFun_loopAt i ⟨σ (σ s) * t + σ s * ρ t, by
      have := s.2; have := t.2; have := (ρ t).2
      simp only [coe_symm_eq, mem_Icc] at *
      constructor <;> nlinarith⟩) (γ₀ := f.loopAt i) (γ₁ := k.loopAt i)
    (fun z => by rw [symm_zero, Path.Homotopy.eval_one, h])
    (fun z => by rw [symm_one, Path.Homotopy.eval_zero])
    (f.continuous_loopAt i) (f.isPinchFun_loopAt i) (k.continuous_loopAt i)
    (k.isPinchFun_loopAt i)
  rwa [StableRep.ofLoops_loopAt, StableRep.ofLoops_loopAt] at this

theorem StableRep.Homot.loops {W : 𝒰.indexingSet} {f₁ f₂ : X.CRep H T B a m W}
    (hf : f₁.Homot f₂) : ∃ Γ : I × (OnePoint ↥(W.1 ⊓ T.1ᗮ) × ((Fin m → OnePoint ℝ) × A)) →
      Path (X.base W) (X.base W), (Continuous fun x : _ × I => Γ x.1 x.2) ∧
      (∀ s t, IsPinchFun X H T B a i W fun z => Γ (s, z) t) ∧
      (∀ z, Γ (0, z) = f₁.loopAt i z) ∧ ∀ z, Γ (1, z) = f₂.loopAt i z := by
  obtain ⟨F, h0, h1, hi, hb, ha⟩ := hf
  let φ : I → C(OnePoint ↥(W.1 ⊓ T.1ᗮ) × ((Fin m → OnePoint ℝ) × A), X.space W) := fun s =>
    F.comp ⟨fun x => (s, x), by fun_prop⟩
  have hφ : ∀ s p c y, c i = ∞ → φ s (p, (c, y)) = X.base W :=
    fun s p c y h => hb s p _ (Or.inl ⟨i, h⟩)
  refine ⟨fun x => loopOf i (φ x.1) (hφ x.1) x.2, F.continuous.comp
    (continuous_fst.fst.prodMk (continuous_fst.snd.fst.prodMk ((continuous_fst.snd.snd.fst.update i
      (circleQuot.continuous.comp continuous_snd)).prodMk continuous_fst.snd.snd.snd))),
    fun s t => isPinchFun_loopOf (X := X) (H := H) (B := B) (a := a) i (φ s) (hφ s) (hi s)
      (hb s) (ha s) t,
    fun z => Path.ext (funext fun t => h0 _), fun z => Path.ext (funext fun t => ?_)⟩
  obtain ⟨p, w⟩ := z
  induction p using OnePoint.rec with
  | infty => exact (hi 1 _).trans (f₂.map_infty _).symm
  | coe p => exact h1 p _

/-- The pinch sum of two representatives in the `i`-th circle coordinate: `f` on the first half of
the circle and `g` on the second. -/
def pinchAt {W : 𝒰.indexingSet} (f g : X.CRep H T B a m W) : X.CRep H T B a m W :=
  StableRep.ofLoops i f.le (fun z => (f.loopAt i z).trans (g.loopAt i z))
    (Path.continuous_uncurry_iff.2 (Continuous.path_trans
      (Path.continuous_uncurry_iff.1 (f.continuous_loopAt i))
      (Path.continuous_uncurry_iff.1 (g.continuous_loopAt i))))
    (IsPinchFun.trans (f.isPinchFun_loopAt i) (g.isPinchFun_loopAt i))

/-- The representative with its `i`-th circle coordinate reversed. -/
def pinchNeg {W : 𝒰.indexingSet} (f : X.CRep H T B a m W) : X.CRep H T B a m W :=
  StableRep.ofLoops i f.le (fun z => (f.loopAt i z).symm)
    ((f.continuous_loopAt i).comp (continuous_fst.prodMk (continuous_symm.comp continuous_snd)))
    fun t => f.isPinchFun_loopAt i (σ t)

/-- The constant representative. -/
def constCube {W : 𝒰.indexingSet} (hTW : T.1 ≤ W.1) : X.CRep H T B a m W where
  le := hTW
  toFun := .const _ (X.base W)
  map_infty _ := rfl
  map_base _ _ _ := rfl
  map_act g _ _ _ _ _ := (X.act_base W g).symm

variable {i}

theorem pinchAt_apply {W : 𝒰.indexingSet} (f g : X.CRep H T B a m W) (p c y) (t : I)
    (ht : circleQuot t = c i) : (pinchAt i f g).toFun (p, (c, y)) =
      ((f.loopAt i (p, (c, y))).trans (g.loopAt i (p, (c, y)))) t :=
  StableRep.ofLoops_apply p c y t ht

theorem pinchNeg_apply {W : 𝒰.indexingSet} (f : X.CRep H T B a m W) (p c y) (t : I)
    (ht : circleQuot t = c i) :
    (pinchNeg i f).toFun (p, (c, y)) = (f.loopAt i (p, (c, y))).symm t :=
  StableRep.ofLoops_apply p c y t ht

theorem pinchAt_update {W : 𝒰.indexingSet} (f g : X.CRep H T B a m W) (p c y) (t : I) :
    (pinchAt i f g).toFun (p, (Function.update c i (circleQuot t), y)) =
      if h : (t : ℝ) ≤ 1 / 2 then
        f.toFun (p, (Function.update c i (circleQuot ⟨2 * t,
          (mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, h⟩⟩), y))
      else g.toFun (p, (Function.update c i (circleQuot ⟨2 * t - 1,
          two_mul_sub_one_mem_iff.2 ⟨(not_le.1 h).le, t.2.2⟩⟩), y)) := by
  rw [pinchAt_apply f g p _ y t (Function.update_self i (circleQuot t) c).symm, Path.trans_apply]
  split_ifs
  · show f.toFun (p, (Function.update (Function.update c i _) i _, y)) = _
    rw [Function.update_idem]
  · show g.toFun (p, (Function.update (Function.update c i _) i _, y)) = _
    rw [Function.update_idem]

theorem pinchAt_update₂ {j : Fin m} (hij : j ≠ i) {W : 𝒰.indexingSet} (f g : X.CRep H T B a m W)
    (p c y) (t : I) (v : OnePoint ℝ) :
    (pinchAt i f g).toFun (p, (Function.update (Function.update c i (circleQuot t)) j v, y)) =
      if h : (t : ℝ) ≤ 1 / 2 then
        f.toFun (p, (Function.update (Function.update c i (circleQuot ⟨2 * t,
          (mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, h⟩⟩)) j v, y))
      else g.toFun (p, (Function.update (Function.update c i (circleQuot ⟨2 * t - 1,
          two_mul_sub_one_mem_iff.2 ⟨(not_le.1 h).le, t.2.2⟩⟩)) j v, y)) := by
  rw [Function.update_comm hij.symm, pinchAt_update]
  split_ifs <;> rw [Function.update_comm hij]

theorem StableRep.loopAt_constCube {W : 𝒰.indexingSet} (hTW : T.1 ≤ W.1) (z) :
    (constCube (X := X) (H := H) (B := B) (a := a) (m := m) hTW).loopAt i z =
      Path.refl (X.base W) :=
  Path.ext rfl

theorem loopAt_pinchAt {W : 𝒰.indexingSet} (f g : X.CRep H T B a m W) (z) :
    (pinchAt i f g).loopAt i z = (f.loopAt i z).trans (g.loopAt i z) :=
  StableRep.loopAt_ofLoops z

theorem loopAt_pinchNeg {W : 𝒰.indexingSet} (f : X.CRep H T B a m W) (z) :
    (pinchNeg i f).loopAt i z = (f.loopAt i z).symm :=
  StableRep.loopAt_ofLoops z

theorem pinchAt_assoc {W : 𝒰.indexingSet} (f g k : X.CRep H T B a m W) :
    (pinchAt i (pinchAt i f g) k).Homot (pinchAt i f (pinchAt i g k)) :=
  StableRep.homot_of_reparam i _ _ _ _ _ _ fun z => by
    rw [loopAt_pinchAt, loopAt_pinchAt, loopAt_pinchAt, loopAt_pinchAt]
    exact Path.Homotopy.trans_assoc_reparam _ _ _

theorem pinchAt_const {W : 𝒰.indexingSet} (f : X.CRep H T B a m W) :
    (pinchAt i f (constCube f.le)).Homot f :=
  StableRep.homot_of_reparam i _ _ _ _ _ _ fun z => by
    rw [loopAt_pinchAt, StableRep.loopAt_constCube]
    exact Path.Homotopy.trans_refl_reparam _

theorem pinchAt_neg {W : 𝒰.indexingSet} (f : X.CRep H T B a m W) :
    (pinchAt i f (pinchNeg i f)).Homot (constCube f.le) := by
  have := StableRep.homot_ofLoops i f.le
    (fun x => (Path.Homotopy.reflTransSymm (f.loopAt i x.2)).eval (σ x.1))
    ((f.continuous_loopAt i).comp (continuous_fst.snd.prodMk
      ((Path.Homotopy.continuous_reflTransSymmAux.comp
        ((continuous_symm.comp continuous_fst.fst).prodMk continuous_snd)).subtype_mk _)))
    (fun s t => f.isPinchFun_loopAt i ⟨Path.Homotopy.reflTransSymmAux (σ s, t),
      Path.Homotopy.reflTransSymmAux_mem_I _⟩)
    (γ₀ := (pinchAt i f (pinchNeg i f)).loopAt i)
    (γ₁ := (constCube (X := X) (H := H) (B := B) (a := a) (m := m) f.le).loopAt i)
    (fun z => by rw [symm_zero, Path.Homotopy.eval_one, loopAt_pinchAt, loopAt_pinchNeg])
    (fun z => by rw [symm_one, Path.Homotopy.eval_zero, StableRep.loopAt_constCube])
    (StableRep.continuous_loopAt i _) (StableRep.isPinchFun_loopAt i _)
    (StableRep.continuous_loopAt i _) (StableRep.isPinchFun_loopAt i _)
  rwa [StableRep.ofLoops_loopAt, StableRep.ofLoops_loopAt] at this

theorem StableRep.Homot.pinchAt {W : 𝒰.indexingSet} {f₁ f₂ g₁ g₂ : X.CRep H T B a m W}
    (hf : f₁.Homot f₂) (hg : g₁.Homot g₂) : (pinchAt i f₁ g₁).Homot (pinchAt i f₂ g₂) := by
  obtain ⟨Γ, hΓ, hpΓ, hΓ0, hΓ1⟩ := hf.loops i
  obtain ⟨Δ, hΔ, hpΔ, hΔ0, hΔ1⟩ := hg.loops i
  exact StableRep.homot_ofLoops i f₁.le (fun x => (Γ x).trans (Δ x))
    (Path.continuous_uncurry_iff.2 (Continuous.path_trans (Path.continuous_uncurry_iff.1 hΓ)
      (Path.continuous_uncurry_iff.1 hΔ)))
    (fun s => IsPinchFun.trans (hpΓ s) (hpΔ s)) (fun z => by rw [hΓ0, hΔ0])
    (fun z => by rw [hΓ1, hΔ1]) _ _ _ _

theorem StableRep.Homot.pinchNeg {W : 𝒰.indexingSet} {f₁ f₂ : X.CRep H T B a m W}
    (hf : f₁.Homot f₂) : (pinchNeg i f₁).Homot (pinchNeg i f₂) := by
  obtain ⟨Γ, hΓ, hpΓ, hΓ0, hΓ1⟩ := hf.loops i
  exact StableRep.homot_ofLoops i f₁.le (fun x => (Γ x).symm)
    (hΓ.comp (continuous_fst.prodMk (continuous_symm.comp continuous_snd)))
    (fun s t => hpΓ s (σ t)) (fun z => by rw [hΓ0]) (fun z => by rw [hΓ1]) _ _ _ _


theorem stab_pinchAt {V W : 𝒰.indexingSet} (h : V.1 ≤ W.1) (f g : X.CRep H T B a m V) :
    (pinchAt i f g).stab h = pinchAt i (f.stab h) (g.stab h) :=
  StableRep.ext (ContinuousMap.ext fun ⟨p, c, y⟩ => by
    obtain ⟨t, ht⟩ := circleQuot_surjective (c i)
    induction p using OnePoint.rec with
    | infty => exact (StableRep.map_infty _ _).trans (StableRep.map_infty _ _).symm
    | coe p =>
      set x := stabSplit f.le h p
      have hp : (p : U) = x.1 + x.2 := (congrArg Subtype.val (stabJoin_split f.le h p)).symm
      rw [StableRep.stab_apply h _ p x.1 x.2 hp, pinchAt_apply _ _ _ c y t ht,
        pinchAt_apply _ _ _ c y t ht, Path.trans_apply, Path.trans_apply]
      split_ifs <;> exact (StableRep.stab_apply h _ p x.1 x.2 hp _).symm)

theorem stab_pinchNeg {V W : 𝒰.indexingSet} (h : V.1 ≤ W.1) (f : X.CRep H T B a m V) :
    (pinchNeg i f).stab h = pinchNeg i (f.stab h) :=
  StableRep.ext (ContinuousMap.ext fun ⟨p, c, y⟩ => by
    obtain ⟨t, ht⟩ := circleQuot_surjective (c i)
    induction p using OnePoint.rec with
    | infty => exact (StableRep.map_infty _ _).trans (StableRep.map_infty _ _).symm
    | coe p =>
      set x := stabSplit f.le h p
      have hp : (p : U) = x.1 + x.2 := (congrArg Subtype.val (stabJoin_split f.le h p)).symm
      rw [StableRep.stab_apply h _ p x.1 x.2 hp, pinchNeg_apply _ _ c y t ht,
        pinchNeg_apply _ _ c y t ht]
      exact (StableRep.stab_apply h _ p x.1 x.2 hp _).symm)

theorem stab_constCube {V W : 𝒰.indexingSet} (h : V.1 ≤ W.1) (hTV : T.1 ≤ V.1) :
    (constCube (X := X) (H := H) (B := B) (a := a) (m := m) hTV).stab h =
      constCube (hTV.trans h) :=
  StableRep.ext (ContinuousMap.ext fun ⟨p, w⟩ => by
    induction p using OnePoint.rec with
    | infty => exact (StableRep.map_infty _ _).trans (StableRep.map_infty _ _).symm
    | coe p =>
      set x := stabSplit hTV h p
      have hp : (p : U) = x.1 + x.2 := (congrArg Subtype.val (stabJoin_split hTV h p)).symm
      rw [StableRep.stab_apply h _ p x.1 x.2 hp]
      exact X.structureMap_base _ _ _ _)

variable (i) in
/-- The class of the pinch sum of two representatives at a common level. -/
def addRepAt {V V' : 𝒰.indexingSet} (f : X.CRep H T B a m V) (g : X.CRep H T B a m V') :
    X.cubeClasses H T B a m :=
  (pinchAt i (f.stab (W := indexSup V V') le_sup_left)
    (g.stab (W := indexSup V V') le_sup_right)).cls

theorem cls_pinchAt_stab {V V' W : 𝒰.indexingSet} (f : X.CRep H T B a m V)
    (g : X.CRep H T B a m V') (hV : V.1 ≤ W.1) (hV' : V'.1 ≤ W.1) :
    (pinchAt i (f.stab hV) (g.stab hV')).cls = addRepAt i f g := by
  have h0 : (indexSup V V').1 ≤ W.1 := sup_le hV hV'
  rw [← StableRep.stab_stab (W := indexSup V V') le_sup_left h0 f,
    ← StableRep.stab_stab (W := indexSup V V') le_sup_right h0 g, ← stab_pinchAt,
    StableRep.cls_stab]
  rfl

theorem addRepAt_congr_left {V V₁ V' : 𝒰.indexingSet} {f : X.CRep H T B a m V}
    {f' : X.CRep H T B a m V₁} (hs : f.Stabilizes f') (g : X.CRep H T B a m V') :
    addRepAt i f g = addRepAt i f' g := by
  obtain ⟨h, hf⟩ := hs.homot
  have hW : V₁.1 ≤ (indexSup V₁ V').1 := le_sup_left
  have e := StableRep.stab_homot hW hf
  rw [StableRep.stab_stab] at e
  exact ((e.pinchAt (StableRep.Homot.refl _)).cls_eq.trans (cls_pinchAt_stab f g _ _)).symm

theorem addRepAt_congr_right {V V' V₁ : 𝒰.indexingSet} (f : X.CRep H T B a m V)
    {g : X.CRep H T B a m V'} {g' : X.CRep H T B a m V₁} (hs : g.Stabilizes g') :
    addRepAt i f g = addRepAt i f g' := by
  obtain ⟨h, hg⟩ := hs.homot
  have hW : V₁.1 ≤ (indexSup V V₁).1 := le_sup_right
  have e := StableRep.stab_homot hW hg
  rw [StableRep.stab_stab] at e
  exact (((StableRep.Homot.refl _).pinchAt e).cls_eq.trans (cls_pinchAt_stab f g _ _)).symm

theorem pinchNeg_cls_congr {V V₁ : 𝒰.indexingSet} {f : X.CRep H T B a m V}
    {f' : X.CRep H T B a m V₁} (hs : f.Stabilizes f') :
    (pinchNeg i f).cls = (pinchNeg i f').cls := by
  obtain ⟨h, hf⟩ := hs.homot
  rw [← StableRep.cls_stab h (pinchNeg i f), stab_pinchNeg]
  exact hf.pinchNeg.cls_eq.symm

variable (i) in
/-- The sum of stable classes in the `i`-th circle coordinate. -/
def addAtCls : X.cubeClasses H T B a m → X.cubeClasses H T B a m → X.cubeClasses H T B a m :=
  Quot.lift (fun f => Quot.lift (fun g => addRepAt i f.2 g.2)
    fun _ _ hs => addRepAt_congr_right f.2 hs)
    fun _ _ hs => funext (Quot.ind fun g => addRepAt_congr_left hs g.2)

variable (i) in
/-- The inverse of a stable class for the sum in the `i`-th circle coordinate. -/
def negAtCls : X.cubeClasses H T B a m → X.cubeClasses H T B a m :=
  Quot.lift (fun f => (pinchNeg i f.2).cls) fun _ _ hs => pinchNeg_cls_congr hs

variable (X H T B a m) in
/-- The class of the constant representative. -/
def zeroCls : X.cubeClasses H T B a m :=
  (constCube (X := X) (H := H) (B := B) (a := a) (m := m) (W := T) le_rfl).cls

theorem addAtCls_cls {W : 𝒰.indexingSet} (f g : X.CRep H T B a m W) :
    addAtCls i f.cls g.cls = (pinchAt i f g).cls := by
  show addRepAt i f g = _
  rw [← cls_pinchAt_stab f g le_rfl le_rfl, StableRep.stab_self, StableRep.stab_self]

theorem zeroCls_eq {W : 𝒰.indexingSet} (hTW : T.1 ≤ W.1) :
    zeroCls X H T B a m = (constCube hTW).cls := by
  rw [zeroCls, ← StableRep.cls_stab hTW, stab_constCube]

variable (X H T B a) in
/-- The group structure on `π^H(Sᵐ ∧ A/B; sh_T X)` of the pinch sum in the `i`-th circle coordinate.
It is the step from `S¹ ∧ A/B` in the group structure `StableClasses.addCommGroup` of a general
`A/B`. -/
abbrev cubeAddGroupAt (i : Fin m) : AddGroup (X.cubeClasses H T B a m) :=
  letI : Add (X.cubeClasses H T B a m) := ⟨addAtCls i⟩
  letI : Neg (X.cubeClasses H T B a m) := ⟨negAtCls i⟩
  letI : Zero (X.cubeClasses H T B a m) := ⟨zeroCls X H T B a m⟩
  AddGroup.ofRightAxioms
    (fun x y z => by
      induction x using Quot.ind with | mk f => ?_
      induction y using Quot.ind with | mk g => ?_
      induction z using Quot.ind with | mk k => ?_
      obtain ⟨V, f⟩ := f; obtain ⟨V', g⟩ := g; obtain ⟨V'', k⟩ := k
      let W := indexSup (indexSup V V') V''
      have hV : V.1 ≤ W.1 := le_sup_left.trans le_sup_left
      have hV' : V'.1 ≤ W.1 := le_sup_right.trans le_sup_left
      have hV'' : V''.1 ≤ W.1 := le_sup_right
      show addAtCls i (addAtCls i f.cls g.cls) k.cls = addAtCls i f.cls (addAtCls i g.cls k.cls)
      rw [← f.cls_stab hV, ← g.cls_stab hV', ← k.cls_stab hV'', addAtCls_cls, addAtCls_cls,
        addAtCls_cls, addAtCls_cls]
      exact (pinchAt_assoc _ _ _).cls_eq)
    (fun x => by
      induction x using Quot.ind with | mk f => ?_
      obtain ⟨V, f⟩ := f
      show addAtCls i f.cls (zeroCls X H T B a m) = f.cls
      rw [zeroCls_eq f.le, addAtCls_cls]
      exact (pinchAt_const f).cls_eq)
    (fun x => by
      induction x using Quot.ind with | mk f => ?_
      obtain ⟨V, f⟩ := f
      show addAtCls i f.cls (negAtCls i f.cls) = zeroCls X H T B a m
      rw [show negAtCls i f.cls = (pinchNeg i f).cls from rfl, addAtCls_cls, zeroCls_eq f.le]
      exact (pinchAt_neg f).cls_eq)

theorem pinchAt_interchange {j : Fin m} (hij : j ≠ i) {W : 𝒰.indexingSet}
    (f g h k : X.CRep H T B a m W) :
    pinchAt i (pinchAt j f g) (pinchAt j h k) = pinchAt j (pinchAt i f h) (pinchAt i g k) :=
  StableRep.ext (ContinuousMap.ext fun ⟨p, c, y⟩ => by
    obtain ⟨s, hs⟩ := circleQuot_surjective (c i)
    obtain ⟨t, ht⟩ := circleQuot_surjective (c j)
    have hc : c = Function.update (Function.update c i (circleQuot s)) j (circleQuot t) := by
      rw [hs, ht, Function.update_eq_self, Function.update_eq_self]
    rw [hc]
    simp only [pinchAt_update₂ hij, pinchAt_update]
    split_ifs <;> rfl)

theorem addAtCls_interchange {j : Fin m} (hij : j ≠ i) {V₁ V₂ V₃ V₄ : 𝒰.indexingSet}
    (f₁ : X.CRep H T B a m V₁) (f₂ : X.CRep H T B a m V₂) (f₃ : X.CRep H T B a m V₃)
    (f₄ : X.CRep H T B a m V₄) :
    addAtCls i (addAtCls j f₁.cls f₂.cls) (addAtCls j f₃.cls f₄.cls) =
      addAtCls j (addAtCls i f₁.cls f₃.cls) (addAtCls i f₂.cls f₄.cls) := by
  let W := indexSup (indexSup V₁ V₂) (indexSup V₃ V₄)
  rw [← f₁.cls_stab (W := W) (le_sup_left.trans le_sup_left),
    ← f₂.cls_stab (W := W) (le_sup_right.trans le_sup_left),
    ← f₃.cls_stab (W := W) (le_sup_left.trans le_sup_right),
    ← f₄.cls_stab (W := W) (le_sup_right.trans le_sup_right)]
  simp only [addAtCls_cls]
  rw [pinchAt_interchange hij]

instance instAddGroupCubeClasses : AddGroup (X.cubeClasses H T B a (n + 1)) :=
  cubeAddGroupAt X H T B a (Fin.last n)

instance instAddCommGroupCubeClasses : AddCommGroup (X.cubeClasses H T B a (n + 2)) :=
  { (inferInstance : AddGroup (X.cubeClasses H T B a (n + 1 + 1))) with
    add_comm := fun x y => by
      have unital : ∀ i : Fin (n + 2), EckmannHilton.IsUnital (addAtCls (X := X) (H := H)
          (T := T) (B := B) (a := a) i) (zeroCls X H T B a (n + 2)) := fun i =>
        @EckmannHilton.AddZeroClass.IsUnital _ (cubeAddGroupAt X H T B a i).toAddZeroClass
      refine (EckmannHilton.mul_comm (unital 0) (unital (Fin.last (n + 1))) ?_).comm x y
      intro x₁ x₂ x₃ x₄
      induction x₁ using Quot.ind with | mk f₁ => ?_
      induction x₂ using Quot.ind with | mk f₂ => ?_
      induction x₃ using Quot.ind with | mk f₃ => ?_
      induction x₄ using Quot.ind with | mk f₄ => ?_
      exact addAtCls_interchange (Fin.last_pos).ne' f₁.2 f₂.2 f₃.2 f₄.2 }

/-- The pinch sum in the last circle coordinate. -/
abbrev addAtA {W : 𝒰.indexingSet} (f g : X.CRep H T B a (n + 1) W) : X.CRep H T B a (n + 1) W :=
  pinchAt (Fin.last n) f g

theorem cls_add_clsA {V V' : 𝒰.indexingSet} (f : X.CRep H T B a (n + 1) V)
    (g : X.CRep H T B a (n + 1) V') : f.cls + g.cls = addRepAt (Fin.last n) f g := rfl

end PinchLaw


variable (T) in
/-- A decomposition `T' = T ⊕ V` into orthogonal summands, with `V` a line fixed by `G`, and a
coordinate on the line. -/
structure LineData (T' : 𝒰.indexingSet) where
  V : 𝒰.indexingSet
  hT : T'.1 = T.1 ⊔ V.1
  hTV : T.1 ⟂ V.1
  e : ↥V.1 ≃ₜ ℝ
  fix : ∀ g, ∀ v ∈ V.1, 𝒰.act g v = v

variable (B a) in
/-- An identification of `A'/B'` with `S¹ ∧ A/B`, for the trivial action on the circle. -/
structure ConsData {A' : Type*} [TopologicalSpace A'] (B' : Set A') (a' : G → A' → A') where
  κ : OnePoint ℝ × A ≃ₜ A'
  mem_iff : ∀ s y, κ (s, y) ∈ B' ↔ s = ∞ ∨ y ∈ B
  act : ∀ g s y, κ (s, a g y) = a' g (κ (s, y))

variable {T' : 𝒰.indexingSet} {A' : Type*} [TopologicalSpace A'] {B' : Set A'}
  {a' : G → A' → A'}

/-- The orthogonal decomposition `(W - T') × V ≃ W - T` as a homeomorphism. -/
def psiHomeo {V W : 𝒰.indexingSet} (hT : T'.1 = T.1 ⊔ V.1) (hTV : T.1 ⟂ V.1)
    (hW : T'.1 ≤ W.1) : ↥(W.1 ⊓ T'.1ᗮ) × ↥V.1 ≃ₜ ↥(W.1 ⊓ T.1ᗮ) where
  toFun := psiJoin hT hTV hW
  invFun := psiSplit hT hTV hW
  left_inv x := psiSplit_eq hT hTV hW _ x.1 x.2 rfl
  right_inv := psiJoin_split hT hTV hW
  continuous_toFun := (psiJoin hT hTV hW).continuous
  continuous_invFun := (psiSplit hT hTV hW).continuous

/-- The quotient map `S^{W-T'} × S^V → S^{W-T}` for a line `V`. -/
def lineSmash (L : LineData T T') {W : 𝒰.indexingSet} (hW : T'.1 ≤ W.1) :
    C(OnePoint ↥(W.1 ⊓ T'.1ᗮ) × OnePoint ↥L.V.1, OnePoint ↥(W.1 ⊓ T.1ᗮ)) :=
  ContinuousMap.comp ⟨(psiHomeo L.hT L.hTV hW).onePointCongr,
    (psiHomeo L.hT L.hTV hW).onePointCongr.continuous⟩ (onePointProd _ _)

theorem lineSmash_infty_right (L : LineData T T') {W : 𝒰.indexingSet} (hW : T'.1 ≤ W.1)
    (x : OnePoint ↥(W.1 ⊓ T'.1ᗮ)) : lineSmash L hW (x, ∞) = ∞ := by
  induction x using OnePoint.rec <;> rfl

/-- The map `S^{W-T'} × A' → S^{W-T} × A` that reads the circle coordinate of `A' = S¹ ∧ A` on the
line. -/
def linePhi (L : LineData T T') (κ : ConsData B a B' a') {W : 𝒰.indexingSet}
    (hW : T'.1 ≤ W.1) : C(OnePoint ↥(W.1 ⊓ T'.1ᗮ) × A', OnePoint ↥(W.1 ⊓ T.1ᗮ) × A) :=
  ⟨fun x => (lineSmash L hW (x.1, L.e.symm.onePointCongr (κ.κ.symm x.2).1), (κ.κ.symm x.2).2),
    ((lineSmash L hW).continuous.comp (continuous_fst.prodMk (L.e.symm.onePointCongr.continuous.comp
      (continuous_fst.comp (κ.κ.symm.continuous.comp continuous_snd))))).prodMk
      (continuous_snd.comp (κ.κ.symm.continuous.comp continuous_snd))⟩

theorem linePhi_apply (L : LineData T T') (κ : ConsData B a B' a') {W : 𝒰.indexingSet}
    (hW : T'.1 ≤ W.1) (x) (s : OnePoint ℝ) (y : A) :
    linePhi L κ hW (x, κ.κ (s, y)) = (lineSmash L hW (x, L.e.symm.onePointCongr s), y) := by
  show (_, (κ.κ.symm (κ.κ (s, y))).2) = _
  rw [Homeomorph.symm_apply_apply]

theorem linePhi_infty (L : LineData T T') (κ : ConsData B a B' a') {W : 𝒰.indexingSet}
    (hW : T'.1 ≤ W.1) (x) (y : A) : linePhi L κ hW (x, κ.κ (∞, y)) = (∞, y) := by
  rw [linePhi_apply]; exact Prod.ext (lineSmash_infty_right L hW x) rfl

theorem linePhi_coe (L : LineData T T') (κ : ConsData B a B' a') {W : 𝒰.indexingSet}
    (hW : T'.1 ≤ W.1) (q) (r : ℝ) (y : A) :
    linePhi L κ hW (.some q, κ.κ (.some r, y)) =
      (.some (psiJoin L.hT L.hTV hW (q, L.e.symm r)), y) := by
  rw [linePhi_apply]; rfl

/-- A representative over `T' = T ⊕ V` with source `S¹ ∧ A/B`, as one over `T` with source `A/B`:
the circle coordinate is read on the line, `(q + r, y) ↦ g(q, (e r, y))`. -/
def StableRep.lineJoin (L : LineData T T') (κ : ConsData B a B' a')
    {W : 𝒰.indexingSet} (g : X.StableRep H T' B' a' W) : X.StableRep H T B a W where
  le := (L.hT ▸ le_sup_left : T.1 ≤ T'.1).trans g.le
  toFun := onePointSplitExt (psiSplit L.hT L.hTV g.le)
      (Function.LeftInverse.isClosedEmbedding (psiJoin_split L.hT L.hTV g.le)
        (psiJoin L.hT L.hTV g.le).continuous (psiSplit L.hT L.hTV g.le).continuous) (X.base W)
    (g.toFun.comp ⟨fun x => (x.1, κ.κ (L.e.onePointCongr x.2.2, x.2.1)),
      continuous_fst.prodMk (κ.κ.continuous.comp ((L.e.onePointCongr.continuous.comp
        (continuous_snd.comp continuous_snd)).prodMk (continuous_fst.comp continuous_snd)))⟩)
    (fun _ _ => g.map_infty _) (fun _ _ => g.map_base _ _ ((κ.mem_iff _ _).2 (Or.inl rfl)))
  map_infty _ := rfl
  map_base p y hy := by
    induction p using OnePoint.rec with
    | infty => rfl
    | coe p => exact g.map_base _ _ ((κ.mem_iff _ _).2 (Or.inr hy))
  map_act k hk p q y hq := by
    obtain ⟨h₁, h₂⟩ := psiSplit_act L.hT L.hTV g.le k p q hq
    have e₂ : (psiSplit L.hT L.hTV g.le q).2 = (psiSplit L.hT L.hTV g.le p).2 :=
      Subtype.ext (h₂.trans (L.fix k _ (psiSplit L.hT L.hTV g.le p).2.2))
    show g.toFun (_, κ.κ (L.e.onePointCongr (.some (psiSplit L.hT L.hTV g.le q).2), a k y)) =
      X.act W k (g.toFun (_, κ.κ (L.e.onePointCongr (.some (psiSplit L.hT L.hTV g.le p).2), y)))
    rw [e₂, κ.act]
    exact g.map_act k hk _ _ _ h₁

theorem StableRep.Stabilizes.lineJoin (L : LineData T T') (κ : ConsData B a B' a')
    {f f' : Σ W, X.StableRep H T' B' a' W} (hs : f.2.Stabilizes f'.2) :
    (f.2.lineJoin L κ).Stabilizes (f'.2.lineJoin L κ) :=
  match hs with
  | ⟨h, F, h0, h1, hi, hb, ha⟩ =>
    ⟨h, (onePointSplitExt (psiSplit L.hT L.hTV f'.2.le)
      (Function.LeftInverse.isClosedEmbedding (psiJoin_split L.hT L.hTV f'.2.le)
        (psiJoin L.hT L.hTV f'.2.le).continuous (psiSplit L.hT L.hTV f'.2.le).continuous)
      (X.base f'.1) (F.comp ⟨fun x => (x.2.1.1, (x.1, κ.κ (L.e.onePointCongr x.2.2, x.2.1.2))),
        (continuous_fst.comp (continuous_fst.comp continuous_snd)).prodMk
          (continuous_fst.prodMk (κ.κ.continuous.comp ((L.e.onePointCongr.continuous.comp
            (continuous_snd.comp continuous_snd)).prodMk
              (continuous_snd.comp (continuous_fst.comp continuous_snd)))))⟩)
      (fun _ _ => hi _ _) (fun _ _ => hb _ _ _ ((κ.mem_iff _ _).2 (Or.inl rfl)))).comp
        ⟨fun x => (x.2.1, (x.1, x.2.2)), by fun_prop⟩,
    fun ⟨p, y⟩ => by
      induction p using OnePoint.rec with
      | infty => rfl
      | coe p => exact h0 _,
    fun p y q r hpqr => by
      set x := psiSplit L.hT L.hTV f.2.le q
      have hx : (q : U) = x.1 + x.2 :=
        congrArg Subtype.val (psiJoin_split L.hT L.hTV f.2.le q).symm
      have e := psiSplit_eq L.hT L.hTV f'.2.le p
        ⟨x.1 + r, f'.1.1.add_mem (h x.1.2.1) r.2.1,
          T'.1ᗮ.add_mem x.1.2.2 (Submodule.orthogonal_le f.2.le r.2.2)⟩ x.2
        (by rw [hpqr, hx]; exact add_right_comm _ _ _)
      show F (1, (.some (psiSplit L.hT L.hTV f'.2.le p).1,
        κ.κ (L.e.onePointCongr (.some (psiSplit L.hT L.hTV f'.2.le p).2), y))) = _
      rw [e]
      exact h1 _ _ x.1 r rfl,
    fun _ _ => rfl,
    fun t p y hy => by
      induction p using OnePoint.rec with
      | infty => rfl
      | coe p => exact hb t _ _ ((κ.mem_iff _ _).2 (Or.inr hy)),
    fun t k hk p q y hq => by
      obtain ⟨h₁, h₂⟩ := psiSplit_act L.hT L.hTV f'.2.le k p q hq
      have e₂ : (psiSplit L.hT L.hTV f'.2.le q).2 = (psiSplit L.hT L.hTV f'.2.le p).2 :=
        Subtype.ext (h₂.trans (L.fix k _ (psiSplit L.hT L.hTV f'.2.le p).2.2))
      show F (t, (_, κ.κ (L.e.onePointCongr (.some (psiSplit L.hT L.hTV f'.2.le q).2),
        a k y))) = X.act _ k (F (t, (_, κ.κ (L.e.onePointCongr
          (.some (psiSplit L.hT L.hTV f'.2.le p).2), y))))
      rw [e₂, κ.act]
      exact ha t k hk _ _ _ h₁⟩

/-- The map `π^H(S¹ ∧ A/B; sh_{T'} X) → π^H(A/B; sh_T X)` that reads the circle coordinate on the
line. -/
def StableClasses.lineJoin (L : LineData T T') (κ : ConsData B a B' a') :
    X.StableClasses H T' B' a' → X.StableClasses H T B a :=
  Quot.map (fun f => ⟨f.1, f.2.lineJoin L κ⟩) fun _ _ hs => StableRep.Stabilizes.lineJoin L κ hs

/-- A representative over `T` with source `A/B`, at a level that contains the line, as one over `T'
= T ⊕ V` with source `S¹ ∧ A/B`. -/
def StableRep.lineSplit (L : LineData T T') (κ : ConsData B a B' a') {W : 𝒰.indexingSet}
    (hW : T'.1 ≤ W.1) (f : X.StableRep H T B a W) : X.StableRep H T' B' a' W where
  le := hW
  toFun := f.toFun.comp (linePhi L κ hW)
  map_infty _ := f.map_infty _
  map_base p z hz := by
    obtain ⟨⟨s, y⟩, rfl⟩ := κ.κ.surjective z
    rcases (κ.mem_iff s y).1 hz with rfl | hy
    · show f.toFun (linePhi L κ hW (p, κ.κ (∞, y))) = _
      rw [linePhi_infty]; exact f.map_infty y
    · show f.toFun (linePhi L κ hW (p, κ.κ (s, y))) = _
      rw [linePhi_apply]; exact f.map_base _ _ hy
  map_act k hk p q z hq := by
    obtain ⟨⟨s, y⟩, rfl⟩ := κ.κ.surjective z
    show f.toFun (linePhi L κ hW (.some q, a' k (κ.κ (s, y)))) =
      X.act W k (f.toFun (linePhi L κ hW (.some p, κ.κ (s, y))))
    rw [← κ.act]
    induction s using OnePoint.rec with
    | infty => rw [linePhi_infty, linePhi_infty, f.map_infty, f.map_infty, X.act_base]
    | coe r =>
      rw [linePhi_coe, linePhi_coe]
      refine f.map_act k hk _ _ _ ?_
      show (q : U) + (_ : ↥L.V.1) = 𝒰.act k ((p : U) + (_ : ↥L.V.1))
      rw [map_add, L.fix k _ (Subtype.prop _), hq]

theorem StableRep.Homot.lineSplit (L : LineData T T') (κ : ConsData B a B' a')
    {W : 𝒰.indexingSet} (hW : T'.1 ≤ W.1) {f₁ f₂ : X.StableRep H T B a W} (hf : f₁.Homot f₂) :
    (f₁.lineSplit L κ hW).Homot (f₂.lineSplit L κ hW) := by
  obtain ⟨F, h0, h1, hi, hb, ha⟩ := hf
  refine ⟨F.comp ((ContinuousMap.id _).prodMap (linePhi L κ hW)), fun _ => h0 _, ?_,
    fun t _ => hi t _, ?_, ?_⟩
  · intro p z
    obtain ⟨⟨s, y⟩, rfl⟩ := κ.κ.surjective z
    show F (1, linePhi L κ hW (.some p, κ.κ (s, y))) =
      f₂.toFun (linePhi L κ hW (.some p, κ.κ (s, y)))
    induction s using OnePoint.rec with
    | infty => rw [linePhi_infty, hi, f₂.map_infty]
    | coe r => rw [linePhi_coe]; exact h1 _ _
  · intro t p z hz
    obtain ⟨⟨s, y⟩, rfl⟩ := κ.κ.surjective z
    rcases (κ.mem_iff s y).1 hz with rfl | hy
    · show F (t, linePhi L κ hW (p, κ.κ (∞, y))) = _
      rw [linePhi_infty]; exact hi t y
    · show F (t, linePhi L κ hW (p, κ.κ (s, y))) = _
      rw [linePhi_apply]; exact hb t _ _ hy
  · intro t k hk p q z hq
    obtain ⟨⟨s, y⟩, rfl⟩ := κ.κ.surjective z
    show F (t, linePhi L κ hW (.some q, a' k (κ.κ (s, y)))) =
      X.act W k (F (t, linePhi L κ hW (.some p, κ.κ (s, y))))
    rw [← κ.act]
    induction s using OnePoint.rec with
    | infty => rw [linePhi_infty, linePhi_infty, hi, hi, X.act_base]
    | coe r =>
      rw [linePhi_coe, linePhi_coe]
      refine ha t k hk _ _ _ ?_
      show (q : U) + (_ : ↥L.V.1) = 𝒰.act k ((p : U) + (_ : ↥L.V.1))
      rw [map_add, L.fix k _ (Subtype.prop _), hq]

theorem StableRep.lineSplit_stab (L : LineData T T')
    (κ : ConsData B a B' a') {W W' : 𝒰.indexingSet} (hW : T'.1 ≤ W.1) (h : W.1 ≤ W'.1)
    (k : X.StableRep H T B a W) :
    (k.stab h).lineSplit L κ (hW.trans h) = (k.lineSplit L κ hW).stab h :=
  StableRep.ext (ContinuousMap.ext fun ⟨q, z⟩ => by
    obtain ⟨⟨s, y⟩, rfl⟩ := κ.κ.surjective z
    induction q using OnePoint.rec with
    | infty => exact (StableRep.map_infty _ _).trans (StableRep.map_infty _ _).symm
    | coe q =>
      set x := stabSplit hW h q
      have hq : (q : U) = x.1 + x.2 := (congrArg Subtype.val (stabJoin_split hW h q)).symm
      rw [StableRep.stab_apply h _ q x.1 x.2 hq]
      show (k.stab h).toFun (linePhi L κ _ (.some q, κ.κ (s, y))) =
        X.structureMap W W' h (k.toFun (linePhi L κ hW (.some x.1, κ.κ (s, y))), .some x.2)
      induction s using OnePoint.rec with
      | infty =>
        rw [linePhi_infty, linePhi_infty, StableRep.map_infty, k.map_infty,
          X.structureMap_base]
      | coe r =>
        rw [linePhi_coe, linePhi_coe]
        exact k.stab_apply h _ _ x.2 (by
          show (q : U) + L.e.symm r = ((x.1 : U) + L.e.symm r) + x.2
          rw [hq, add_right_comm]) y)

/-- The inverse of `StableClasses.lineJoin`. -/
def StableClasses.lineSplit (L : LineData T T')
    (κ : ConsData B a B' a') : X.StableClasses H T B a → X.StableClasses H T' B' a' :=
  Quot.lift (fun f => ((f.2.stab (W := indexSup f.1 T') le_sup_left).lineSplit L κ
    le_sup_right).cls) fun f f' hs => by
    obtain ⟨V, f⟩ := f; obtain ⟨V', f'⟩ := f'
    obtain ⟨h, hf⟩ := StableRep.Stabilizes.homot hs
    have key : ∀ {W W' : 𝒰.indexingSet} (hW : T'.1 ≤ W.1) (h : W.1 ≤ W'.1)
        (k : X.StableRep H T B a W),
        ((k.stab h).lineSplit L κ (hW.trans h)).cls = (k.lineSplit L κ hW).cls := by
      intro W W' hW h k
      rw [StableRep.lineSplit_stab, StableRep.cls_stab]
    have hVV : (indexSup V T').1 ≤ (indexSup V' T').1 := sup_le_sup_right h _
    have hl : V.1 ≤ (indexSup V T').1 := le_sup_left
    have hr : T'.1 ≤ (indexSup V T').1 := le_sup_right
    have hl' : V'.1 ≤ (indexSup V' T').1 := le_sup_left
    have hr' : T'.1 ≤ (indexSup V' T').1 := le_sup_right
    have e1 := key hr hVV (f.stab hl)
    rw [StableRep.stab_stab] at e1
    have e2 := ((StableRep.stab_homot hl' hf).lineSplit L κ hr').cls_eq
    rw [StableRep.stab_stab] at e2
    exact e1.symm.trans e2.symm

theorem StableClasses.lineSplit_cls (L : LineData T T')
    (κ : ConsData B a B' a') {W : 𝒰.indexingSet} (hW : T'.1 ≤ W.1)
    (f : X.StableRep H T B a W) :
    StableClasses.lineSplit L κ f.cls = (f.lineSplit L κ hW).cls := by
  exact (congrArg StableRep.cls (StableRep.lineSplit_stab L κ hW
    (le_sup_left : W.1 ≤ (indexSup W T').1) f)).trans (StableRep.cls_stab _ _)

theorem StableRep.lineJoin_lineSplit (L : LineData T T')
    (κ : ConsData B a B' a') {W : 𝒰.indexingSet} (hW : T'.1 ≤ W.1)
    (f : X.StableRep H T B a W) : (f.lineSplit L κ hW).lineJoin L κ = f :=
  StableRep.ext (ContinuousMap.ext fun ⟨p, y⟩ => by
    induction p using OnePoint.rec with
    | infty => exact (StableRep.map_infty _ _).trans (f.map_infty _).symm
    | coe p =>
      show f.toFun (linePhi L κ hW (.some (psiSplit L.hT L.hTV hW p).1,
        κ.κ (.some (L.e (psiSplit L.hT L.hTV hW p).2), y))) = _
      rw [linePhi_coe, Homeomorph.symm_apply_apply, Prod.mk.eta, psiJoin_split])

theorem StableRep.lineSplit_lineJoin (L : LineData T T')
    (κ : ConsData B a B' a') {W : 𝒰.indexingSet} (g : X.StableRep H T' B' a' W) :
    (g.lineJoin L κ).lineSplit L κ g.le = g :=
  StableRep.ext (ContinuousMap.ext fun ⟨q, z⟩ => by
    obtain ⟨⟨s, y⟩, rfl⟩ := κ.κ.surjective z
    induction q using OnePoint.rec with
    | infty => exact (StableRep.map_infty _ _).trans (g.map_infty _).symm
    | coe q =>
      show (g.lineJoin L κ).toFun (linePhi L κ g.le (.some q, κ.κ (s, y))) = _
      induction s using OnePoint.rec with
      | infty =>
        rw [linePhi_infty]
        exact (g.map_base _ _ ((κ.mem_iff _ _).2 (Or.inl rfl))).symm
      | coe r =>
        rw [linePhi_coe]
        show g.toFun (.some (psiSplit L.hT L.hTV g.le (psiJoin L.hT L.hTV g.le
          (q, L.e.symm r))).1, κ.κ (.some (L.e (psiSplit L.hT L.hTV g.le (psiJoin L.hT L.hTV
            g.le (q, L.e.symm r))).2), y)) = _
        rw [psiSplit_eq L.hT L.hTV g.le _ q (L.e.symm r) rfl, Homeomorph.apply_symm_apply])

/-- The bijection `π^H(S¹ ∧ A/B; sh_{T'} X) ≃ π^H(A/B; sh_T X)` of a fixed line `T' = T ⊕ V`. -/
def lineEquiv (L : LineData T T')
    (κ : ConsData B a B' a') : X.StableClasses H T' B' a' ≃ X.StableClasses H T B a where
  toFun := StableClasses.lineJoin L κ
  invFun := StableClasses.lineSplit L κ
  left_inv c := by
    induction c using Quot.ind with | mk g => ?_
    obtain ⟨W, g⟩ := g
    show StableClasses.lineSplit L κ (g.lineJoin L κ).cls = g.cls
    rw [StableClasses.lineSplit_cls L κ g.le, StableRep.lineSplit_lineJoin]
  right_inv c := by
    induction c using Quot.ind with | mk f => ?_
    obtain ⟨W, f⟩ := f
    show StableClasses.lineJoin L κ (StableClasses.lineSplit L κ f.cls) = f.cls
    have hl : W.1 ≤ (indexSup W T').1 := le_sup_left
    have hr : T'.1 ≤ (indexSup W T').1 := le_sup_right
    rw [← StableRep.cls_stab hl f, StableClasses.lineSplit_cls L κ hr]
    exact congrArg StableRep.cls (StableRep.lineJoin_lineSplit L κ _ _)

theorem nonempty_lineData (T : 𝒰.indexingSet) :
    Nonempty (Σ T' : 𝒰.indexingSet, LineData T T') := by
  obtain ⟨u, hu, hfix⟩ := 𝒰.exists_fixed
  obtain ⟨f, hf, hT⟩ := 𝒰.exists_copy (ℝ ∙ u) T.1 inferInstance T.2.1 (fun g v hv => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
    rw [map_smul, hfix]; exact hv)
  have hw : f ⟨u, Submodule.mem_span_singleton_self u⟩ ≠ 0 := by
    intro h
    have h2 := f.norm_map ⟨u, Submodule.mem_span_singleton_self u⟩
    rw [h, norm_zero, eq_comm, norm_eq_zero] at h2
    exact hu (congrArg Subtype.val h2)
  have hwfix : ∀ g, 𝒰.act g (f ⟨u, Submodule.mem_span_singleton_self u⟩) =
      f ⟨u, Submodule.mem_span_singleton_self u⟩ := fun g => (hf g _ _ (hfix g).symm).symm
  let V : 𝒰.indexingSet := ⟨ℝ ∙ f ⟨u, Submodule.mem_span_singleton_self u⟩, inferInstance,
    fun g v hv => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
      rw [map_smul, hwfix]; exact hv⟩
  exact ⟨⟨indexSup T V,
    { V := V
      hT := rfl
      hTV := (Submodule.isOrtho_iff_le.2 ((Submodule.span_singleton_le_iff_mem _ _).2
        (hT _))).symm
      e := (ContinuousLinearEquiv.toSpanNonzeroSingleton ℝ _ hw).symm.toHomeomorph
      fix := fun g v hv => by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
        rw [map_smul, hwfix] }⟩⟩

/-- A fixed line orthogonal to `T`. The group structures below do not depend on the choice. -/
def someLine (T : 𝒰.indexingSet) : Σ T' : 𝒰.indexingSet, LineData T T' :=
  Classical.choice (nonempty_lineData T)

variable (B a) in
/-- `(S¹)¹ × A` as `S¹ ∧ A/B`. -/
def consOne : ConsData B a (cubeSet B 1) (cubeAct a 1) where
  κ := (Homeomorph.funUnique (Fin 1) (OnePoint ℝ)).symm.prodCongr (Homeomorph.refl A)
  mem_iff s y := by
    show ((∃ _ : Fin 1, s = ∞) ∨ y ∈ B) ↔ _
    rw [exists_const]
  act _ _ _ := rfl

variable (B a) in
/-- `(S¹)^{m+1} × A` as `S¹ ∧ (Sᵐ ∧ A/B)`, the new coordinate first. -/
def consSucc (m : ℕ) :
    ConsData (cubeSet B m) (cubeAct a m) (cubeSet B (m + 1)) (cubeAct a (m + 1)) where
  κ :=
    { toFun := fun x => (Fin.cons x.1 x.2.1, x.2.2)
      invFun := fun z => (z.1 0, (Fin.tail z.1, z.2))
      left_inv := fun x => by simp only [Fin.cons_zero, Fin.tail_cons, Prod.mk.eta]
      right_inv := fun z => by simp only [Fin.cons_self_tail, Prod.mk.eta]
      continuous_toFun := ((Continuous.finCons (A := fun _ => OnePoint ℝ) continuous_fst
        (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd)
      continuous_invFun := ((continuous_apply 0).comp continuous_fst).prodMk
        ((continuous_pi fun _ => (continuous_apply _).comp continuous_fst).prodMk
          continuous_snd) }
  mem_iff s y := by
    obtain ⟨c, y⟩ := y
    show ((∃ i, (Fin.cons s c : Fin (m + 1) → OnePoint ℝ) i = ∞) ∨ y ∈ B) ↔
      s = ∞ ∨ ((∃ i, c i = ∞) ∨ y ∈ B)
    rw [Fin.exists_fin_succ]; simp only [Fin.cons_zero, Fin.cons_succ, or_assoc]
  act _ _ _ := rfl

/-- `(S¹)^{m+1}` as `S¹ ∧ Sᵐ`, the new coordinate first. -/
def consFin (m : ℕ) : ConsData {y : Fin m → OnePoint ℝ | ∃ i, y i = ∞} (fun (_ : G) y => y)
    {y : Fin (m + 1) → OnePoint ℝ | ∃ i, y i = ∞} (fun _ y => y) where
  κ :=
    { toFun := fun x => Fin.cons x.1 x.2
      invFun := fun z => (z 0, Fin.tail z)
      left_inv := fun x => by simp only [Fin.cons_zero, Fin.tail_cons, Prod.mk.eta]
      right_inv := fun z => by simp only [Fin.cons_self_tail]
      continuous_toFun :=
        Continuous.finCons (A := fun _ => OnePoint ℝ) continuous_fst continuous_snd
      continuous_invFun := (continuous_apply 0).prodMk
        (continuous_pi fun _ => continuous_apply _) }
  mem_iff s c := by
    show (∃ i, (Fin.cons s c : Fin (m + 1) → OnePoint ℝ) i = ∞) ↔ s = ∞ ∨ ∃ i, c i = ∞
    rw [Fin.exists_fin_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
  act _ _ _ := rfl

variable (X H T B a) in
/-- The stable classes of `A/B` as those of `S² ∧ A/B` over two further fixed lines. -/
def chainEquiv :
    X.cubeClasses H (someLine (someLine T).1).1 B a 2 ≃ X.StableClasses H T B a :=
  (lineEquiv (someLine (someLine T).1).2 (consSucc B a 1)).trans
    (lineEquiv (someLine T).2 (consOne B a))

variable (X H T B a) in
/-- The abelian group structure of `π^H(A/B; sh_T X)`: the circle of a fixed line is pinched, as for
`π_0`. A second fixed line makes it commutative. -/
abbrev StableClasses.addCommGroup :
    AddCommGroup (X.StableClasses H T B a) :=
  (chainEquiv X H T B a).symm.addCommGroup

instance instAddCommGroupIndexedClasses (a₀ : A) :
    AddCommGroup (X.indexedClasses a₀ a) :=
  StableClasses.addCommGroup X _ _ _ _

instance instAddCommGroupHomotopyGroupZero : AddCommGroup (X.homotopyGroup H T 0) :=
  StableClasses.addCommGroup X H T _ _

theorem StableRep.lineJoin_stab (L : LineData T T')
    (κ : ConsData B a B' a') {W W' : 𝒰.indexingSet} (h : W.1 ≤ W'.1)
    (f : X.StableRep H T' B' a' W) : (f.stab h).lineJoin L κ = (f.lineJoin L κ).stab h :=
  StableRep.ext (ContinuousMap.ext fun ⟨p, y⟩ => by
    induction p using OnePoint.rec with
    | infty => exact (StableRep.map_infty _ _).trans (StableRep.map_infty _ _).symm
    | coe p =>
      set x := psiSplit L.hT L.hTV (f.le.trans h) p
      set z := stabSplit f.le h x.1
      have hx : (p : U) = x.1 + x.2 :=
        congrArg Subtype.val (psiJoin_split L.hT L.hTV (f.le.trans h) p).symm
      have hz : (x.1 : U) = z.1 + z.2 := (congrArg Subtype.val (stabJoin_split f.le h x.1)).symm
      let p₁ : ↥(W.1 ⊓ T.1ᗮ) := psiJoin L.hT L.hTV f.le (z.1, x.2)
      rw [StableRep.stab_apply h _ p p₁ z.2 (by
        show (p : U) = (z.1 + x.2) + z.2
        rw [hx, hz, add_right_comm])]
      show (f.stab h).toFun (.some x.1, κ.κ (L.e.onePointCongr (.some x.2), y)) =
        X.structureMap W W' h (f.toFun (.some (psiSplit L.hT L.hTV f.le p₁).1,
          κ.κ (L.e.onePointCongr (.some (psiSplit L.hT L.hTV f.le p₁).2), y)), .some z.2)
      rw [StableRep.stab_apply h f x.1 z.1 z.2 hz, psiSplit_eq L.hT L.hTV f.le p₁ z.1 x.2 rfl])

theorem cubeQuot_cons (s : I) (t : Fin m → I) :
    cubeQuot (m + 1) (Fin.cons s t) = Fin.cons (circleQuot s) (cubeQuot m t) :=
  funext fun i => Fin.cases rfl (fun _ => rfl) i

theorem StableRep.lineJoin_apply (L : LineData T T') (κ : ConsData B a B' a')
    {W : 𝒰.indexingSet} (g : X.StableRep H T' B' a' W) (p : ↥(W.1 ⊓ T.1ᗮ)) (y : A) :
    (g.lineJoin L κ).toFun (.some p, y) = g.toFun (.some (psiSplit L.hT L.hTV g.le p).1,
      κ.κ (.some (L.e (psiSplit L.hT L.hTV g.le p).2), y)) := rfl

omit [Group G] [TopologicalSpace G] in
theorem consFin_apply (s : OnePoint ℝ) (c : Fin m → OnePoint ℝ) :
    (consFin (G := G) m).κ (s, c) = Fin.cons s c := rfl

theorem addAt_apply {W : 𝒰.indexingSet} (f g : X.SRep H T (n + 1) W) (p) (t : Fin (n + 1) → I) :
    (addAt f g).toFun (p, cubeQuot _ t) =
      (GenLoop.transAt (Fin.last n) f.toGenLoop g.toGenLoop t).1 p :=
  fromGenLoopFun_apply _ p t

theorem StableRep.lineJoin_addAt (L : LineData T T') {W : 𝒰.indexingSet}
    (f g : X.SRep H T' (n + 2) W) :
    (addAt f g).lineJoin L (consFin (n + 1)) =
      addAt (f.lineJoin L (consFin (n + 1))) (g.lineJoin L (consFin (n + 1))) :=
  StableRep.ext (ContinuousMap.ext fun ⟨p, c⟩ => by
    obtain ⟨t, rfl⟩ := cubeQuot_surjective _ c
    induction p using OnePoint.rec with
    | infty => exact (StableRep.map_infty _ _).trans (StableRep.map_infty _ _).symm
    | coe p =>
      obtain ⟨s, hs⟩ := circleQuot_surjective (.some (L.e (psiSplit L.hT L.hTV f.le p).2))
      rw [StableRep.lineJoin_apply, consFin_apply, ← hs, ← cubeQuot_cons, addAt_apply,
        addAt_apply, transAt_apply, transAt_apply, ← Fin.succ_last, Fin.cons_succ,
        ← Fin.cons_update, ← Fin.cons_update]
      split_ifs <;>
      · rw [StableRep.toGenLoop_apply, StableRep.toGenLoop_apply, StableRep.lineJoin_apply,
          consFin_apply, cubeQuot_cons, hs])

instance instAddCommGroupHomotopyGroupOne : AddCommGroup (X.homotopyGroup H T 1) :=
  { (inferInstance : AddGroup (X.homotopyGroup H T 1)) with
    add_comm := fun x y => by
      have lineJoin_add : ∀ (L : LineData T (someLine T).1) (x y : X.homotopyGroup H _ 2),
          StableClasses.lineJoin L (consFin 1) (x + y) =
            StableClasses.lineJoin L (consFin 1) x + StableClasses.lineJoin L (consFin 1) y := by
        intro L x y
        induction x using Quot.ind with | mk f => ?_
        induction y using Quot.ind with | mk g => ?_
        obtain ⟨V, f⟩ := f; obtain ⟨V', g⟩ := g
        show StableClasses.lineJoin L (consFin 1) (f.cls + g.cls) =
          (f.lineJoin L (consFin 1)).cls + (g.lineJoin L (consFin 1)).cls
        rw [cls_add_cls, cls_add_cls]
        have hl : V.1 ≤ (indexSup V V').1 := le_sup_left
        have hr : V'.1 ≤ (indexSup V V').1 := le_sup_right
        have e := StableRep.lineJoin_addAt L (f.stab hl) (g.stab hr)
        rw [StableRep.lineJoin_stab, StableRep.lineJoin_stab] at e
        exact congrArg StableRep.cls e
      obtain ⟨x', rfl⟩ := (lineEquiv (someLine T).2 (consFin 1)).surjective x
      obtain ⟨y', rfl⟩ := (lineEquiv (someLine T).2 (consFin 1)).surjective y
      show StableClasses.lineJoin _ _ x' + StableClasses.lineJoin _ _ y' =
        StableClasses.lineJoin _ _ y' + StableClasses.lineJoin _ _ x'
      rw [← lineJoin_add, ← lineJoin_add, add_comm x' y'] }

end CoordinateFree.GPrespectrum

namespace OrthogonalSpectrum

/-- The structure map `X_n ∧ S^m → X_k`, `k = n + m`. -/
def lambda (X : OrthogonalSpectrum.{u}) (n m k : ℕ) (h : n + m = k) :
    C(X.X n × OnePoint (Fin m → ℝ), X.X k) :=
  ⟨fun p => X.σ n m k h p.1 p.2, X.continuous_σ n m k h⟩

/-- The permutation of the coordinates of `ℝⁿ ⊕ ℝᵏ ⊕ ℝᵐ` that exchanges the last two summands. -/
def twistPerm (n k m : ℕ) : Equiv.Perm (Fin (n + (k + m))) :=
  (finCongr (by omega : n + (m + k) = n + (k + m))).symm.trans
    (finSumFinEquiv.symm.trans ((Equiv.sumCongr (.refl _) finAddFlip).trans finSumFinEquiv))

/-- The orthogonal matrix of a permutation. -/
def permOrth {N : ℕ} (π : Equiv.Perm (Fin N)) : Matrix.orthogonalGroup (Fin N) ℝ :=
  ⟨π.permMatrix ℝ, by rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_permMatrix,
    ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]⟩

/-- The action on `X_{n+(k+m)}` of the exchange of the last two summands. -/
def twist (X : OrthogonalSpectrum.{u}) (n k m : ℕ) : X.X (n + (k + m)) → X.X (n + (k + m)) :=
  X.act _ (permOrth (twistPerm n k m))

end OrthogonalSpectrum
