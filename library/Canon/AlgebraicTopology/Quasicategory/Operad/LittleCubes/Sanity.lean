import Canon.AlgebraicTopology.Quasicategory.Operad.EkModule.IntervalOrder
import Canon.AlgebraicTopology.Quasicategory.Operad.LittleCubes
import Canon.AlgebraicTopology.Quasicategory.Operad.LittleCubes.EnvelopeMonoidal
import Canon.InfinityCat.InfinityOperad
import Canon.InfinityCat.LittleCubesOperad
import Canon.Lemmas.FoundationalLemmas.LittleCubes.Examples
import Canon.Lemmas.FoundationalLemmas.LittleCubes.Operations
import Canon.Lemmas.FoundationalLemmas.LittleCubes.Quasicategory
import Canon.Lemmas.FoundationalLemmas.LittleCubes.Rectilinear
import Canon.Lemmas.FoundationalLemmas.LittleCubes.TensorOperad
import Canon.Lemmas.InfinityCat.LittleCubesOperad
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.Topology.Connected.PathConnected

/-!
# Tests of the category of little cubes

Values of composition and smash product, active and non-generic morphisms, the topology on
morphisms, the worked examples in dimension zero, one and at least two, the active morphisms as
open embeddings, as operations of the little cubes operad and as a symmetric monoidal category
under disjoint union, and agreement with the ∞-operad of little cubes.
-/

open CategoryTheory Simplicial Operad Operad.LittleCubesTensor

namespace Operad.LittleCubesTensor.Sanity

/-- The cube `[a, b]^k ⊆ [0, 1]^k`. -/
def cube (k : ℕ) (a b : ℝ) (h0 : 0 ≤ a) (h : a < b) (h1 : b ≤ 1) : LittleCube k :=
  ⟨fun _ ↦ a, fun _ ↦ b, fun _ ↦ h0, fun _ ↦ h, fun _ ↦ h1⟩

/-- The cube `[1/4, 3/4]^k`: the embedding `x ↦ x/2` of `(−1, 1)^k`. -/
noncomputable def halfCube (k : ℕ) : LittleCube k :=
    cube k (1/4) (3/4) (by norm_num) (by norm_num) (by norm_num)

/-- The morphism `⟨1⟩ → ⟨1⟩` of `tE⊗_k` with the single cube `c`. -/
def single {k : ℕ} (c : LittleCube k) : Hom k 1 1 :=
  ⟨fun _ ↦ some (0, c), fun a b _ _ _ hab _ _ ↦ (hab (Subsingleton.elim a b)).elim⟩

/-- In `tE⊗_0` (`2^0` a point) no morphism `⟨2⟩ → ⟨1⟩` sends both points to `1`
(HA Example 5.1.0.6). -/
theorem zero_two_to_one (f : Hom 0 2 1) : f.1 0 = none ∨ f.1 1 = none := by
  by_contra h
  rw [not_or] at h
  obtain ⟨⟨j, c⟩, hc⟩ := Option.ne_none_iff_exists'.1 h.1
  obtain ⟨⟨j', d⟩, hd⟩ := Option.ne_none_iff_exists'.1 h.2
  obtain rfl := Subsingleton.elim j j'
  have hx : (Fin.elim0 : Fin 0 → ℝ) ∈ c.openBox := Set.mem_univ_pi.2 fun i ↦ i.elim0
  have hy : (Fin.elim0 : Fin 0 → ℝ) ∈ d.openBox := Set.mem_univ_pi.2 fun i ↦ i.elim0
  exact Set.disjoint_left.1 (f.2 0 1 j c d (by decide) hc hd) hx hy

/-- A cube depends continuously on its corners as a morphism `⟨1⟩ → ⟨1⟩` of `tE⊗_k`. -/
theorem continuous_single (k : ℕ) : Continuous (single : LittleCube k → Hom k 1 1) := by
  refine continuous_induced_rng.2 (continuous_pi fun a ↦ ?_)
  show Continuous fun c : LittleCube k ↦
    (Sum.inl ((0 : Fin 1), c) : (Fin 1 × LittleCube k) ⊕ PUnit.{1})
  exact continuous_inl.comp (continuous_const.prodMk continuous_id)

/-- The hom-sets `X ⟶ Y` of `tE⊗_k`, for object variables `X Y`, carry the topology of
`Hom(⟨m⟩, ⟨n⟩)`: postcomposition with `𝟙 Y` is continuous. -/
theorem continuous_comp_id (k : ℕ) (X Y : LittleCubesTensor k) :
    Continuous fun f : X ⟶ Y ↦ f ≫ 𝟙 Y := by
  simp only [Category.comp_id]
  exact continuous_id

/-- The composite of `[0, 1/2]` and then `[1/2, 1]` is the embedding `g ∘ f`, the cube
`[1/2, 3/4]`. -/
theorem comp_single :
    (Hom.comp (single (cube 1 0 (1/2) le_rfl (by norm_num) (by norm_num)))
      (single (cube 1 (1/2) 1 (by norm_num) (by norm_num) le_rfl))).1 0 =
      some (0, cube 1 (1/2) (3/4) (by norm_num) (by norm_num) (by norm_num)) := by
  refine congrArg some (Prod.ext rfl ?_)
  ext i <;> norm_num [LittleCube.comp, cube]

/-- Composing a single-cube morphism with the identity of `⟨1⟩`, on either side, changes
nothing: the identity has the unit cube at every point and sends no point to the base point. -/
theorem comp_id_single {k : ℕ} (c : LittleCube k) :
    Hom.comp (single c) (Hom.id k 1) = single c ∧ Hom.comp (Hom.id k 1) (single c) = single c :=
  ⟨Hom.comp_id _, Hom.id_comp _⟩

/-- The stabilization of the morphism with the single cube `[1/4, 3/4]`. -/
noncomputable def stabHalf : Hom 2 1 1 :=
  (stabilization 1).map (X := (1 : ℕ)) (Y := (1 : ℕ)) (single (halfCube 1))

/-- Stabilization is May's `c × 1`: `[1/4, 3/4]` goes to `[1/4, 3/4] × [0, 1]`, the new
coordinate last. -/
theorem stabilization_single :
    Option.map (fun p ↦ (p.2.lo, p.2.hi))
      (stabHalf.1 0) =
      some (![1/4, 0], ![3/4, 1]) := by
  refine congrArg some (Prod.ext ?_ ?_) <;> funext i <;> fin_cases i <;>
    simp [LittleCube.stabilize, halfCube, cube, Fin.snoc]

/-- Degenerate case `k = 0`: the unique `0`-cube goes to the unit interval, so the single-cube
morphism `⟨1⟩ → ⟨1⟩` of `tE⊗_0` goes to the identity of `tE⊗_1`. -/
theorem stabilization_zero_single (c : LittleCube 0) :
    (stabilization 0).map (X := (1 : ℕ)) (Y := (1 : ℕ)) (single c) = Hom.id 1 1 := by
  refine Subtype.ext (funext fun a : Fin 1 ↦ ?_)
  obtain rfl := Subsingleton.elim a 0
  refine congrArg some (Prod.ext rfl ?_)
  ext i <;> cases i using Fin.lastCases with
  | last => simp only [LittleCube.stabilize, LittleCube.unit, Fin.snoc_last, Pi.zero_apply,
      Pi.one_apply]
  | cast i => exact i.elim0

/-- Stabilization does not preserve genericity: the new factor is the whole interval. -/
theorem stabilization_not_generic :
    ¬ stabHalf.IsGeneric := by
  intro h
  obtain ⟨j, c, hc, hsub, -⟩ := h 0
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hc)
  have hx : (![1/2, 0] : Fin 2 → ℝ) ∈ (halfCube 1).stabilize.closedBox := by
    refine Set.mem_univ_pi.2 fun i ↦ ?_
    fin_cases i <;> norm_num [LittleCube.stabilize, halfCube, cube, Fin.snoc]
  have := Set.mem_univ_pi.1 (hsub hx) 1
  simp [LittleCube.unit] at this

/-- The morphism `⟨1⟩ → ⟨0⟩` of `tE⊗_k`. -/
def toBase (k : ℕ) : Hom k 1 0 := ⟨fun _ ↦ none, fun _ _ _ _ _ _ h ↦ absurd h (by simp)⟩

/-- `⟨1⟩ → ⟨0⟩` is not active, so it is not a morphism of `Env(E_k)`. -/
theorem not_active_toBase (k : ℕ) :
    ¬ activeMorphisms k (X := (1 : ℕ)) (Y := (0 : ℕ)) (toBase k) := fun h ↦ h 0 rfl

/-- The morphism `⟨2⟩ → ⟨1⟩` of `tE⊗_1` that puts both points into the one output, with the
cubes `[0, 1/2]` and `[1/2, 1]`. -/
noncomputable def twoIntoOne : Hom 1 2 1 :=
  ⟨fun a ↦ some (0, if a = 0 then cube 1 0 (1/2) le_rfl (by norm_num) (by norm_num)
      else cube 1 (1/2) 1 (by norm_num) (by norm_num) le_rfl), by
    intro a b j c d hab ha hb
    obtain rfl := (Prod.mk.inj (Option.some.inj ha)).2
    obtain rfl := (Prod.mk.inj (Option.some.inj hb)).2
    refine Set.disjoint_left.2 fun x hx hy ↦ ?_
    have h1 := Set.mem_univ_pi.1 hx 0
    have h2 := Set.mem_univ_pi.1 hy 0
    fin_cases a <;> fin_cases b <;> simp [cube] at h1 h2 hab <;> linarith⟩

/-- Two cubes into one output: the morphism is active although its map of indices is not
injective (both points go to the output `0`), so the active morphisms are more than the
bijections of indices. -/
theorem active_twoIntoOne : activeMorphisms 1 (X := (2 : ℕ)) (Y := (1 : ℕ)) twoIntoOne :=
  fun _ ↦ Option.some_ne_none _

/-- Both points of `twoIntoOne` go to the same output. -/
theorem twoIntoOne_index (a : Fin 2) : (twoIntoOne.1 a).map Prod.fst = some 0 := rfl

/-- The empty embedding is active: a map from `⟨0⟩` sends no point to the base point, although
no point of its target is reached. -/
theorem active_empty (k : ℕ) :
    activeMorphisms k (X := (0 : ℕ)) (Y := (1 : ℕ))
      (⟨fun a ↦ a.elim0, fun a ↦ a.elim0⟩ : Hom k 0 1) :=
  fun a ↦ a.elim0

/-- `Env(E_0)` has no morphism `2^0 ⊔ 2^0 → 2^0` (HA Example 5.1.0.6). -/
theorem zero_not_active (f : Hom 0 2 1) : ¬ activeMorphisms 0 (X := (2 : ℕ)) (Y := (1 : ℕ)) f :=
  fun h ↦ (zero_two_to_one f).elim (h 0) (h 1)

/-- The hom-sets `X ⟶ Y` of `Env(E_k)`, for object variables `X Y`, are topologised so that the
inclusion `Env(E_k) → tE⊗_k` is continuous on hom-spaces. -/
theorem continuous_envelope_inclusion (k : ℕ) (X Y : Envelope k) :
    Continuous fun f : X ⟶ Y ↦ (wideSubcategoryInclusion (activeMorphisms k)).map f :=
  continuous_induced_dom

/-- Disjoint union `f ⊔ g` puts the second summand's point `1` in target slot `1`
(`Fin.natAdd`), keeping its cube. -/
theorem sum_second (c d : LittleCube 1) : ((single c).sum (single d)).1 1 = some (1, d) := rfl

/-- `Rect(2^k × ⟨1⟩°, 2^k)` element `x ↦ x/2`. -/
noncomputable def halfRect (k : ℕ) : (littleCubes k).ops 1 :=
  ⟨fun _ ↦ halfCube k, fun r s h ↦ (h (Subsingleton.elim r s)).elim⟩

/-- `x ↦ x/2` is generic (its closed cube `[−1/2, 1/2]^k` lies in the open cube). -/
theorem halfRect_isGeneric (k : ℕ) : IsGenericRect (halfRect k) := by
  refine ⟨fun _ x hx ↦ Set.mem_univ_pi.2 fun i ↦ ?_, fun r s h ↦ (h (Subsingleton.elim r s)).elim⟩
  have := Set.mem_univ_pi.1 hx i
  simp only [halfRect, halfCube, cube, Set.mem_Icc] at this
  simp only [LittleCube.unit, Set.mem_Ioo, Pi.zero_apply, Pi.one_apply]
  constructor <;> linarith [this.1, this.2]

/-- The identity embedding of `2^1` is not generic: its closure meets the boundary. -/
theorem unit_not_generic :
    ¬ IsGenericRect (⟨fun _ ↦ LittleCube.unit, fun r s h ↦ (h (Subsingleton.elim r s)).elim⟩ :
      (littleCubes 1).ops 1) := by
  intro h
  have hx : (fun _ ↦ 0 : Fin 1 → ℝ) ∈ (LittleCube.unit : LittleCube 1).closedBox :=
    Set.mem_univ_pi.2 fun i ↦ by simp [LittleCube.unit]
  have := Set.mem_univ_pi.1 (h.1 0 hx) 0
  simp [LittleCube.unit] at this

/-- The cubes `[1/4, 1/2]` and `[1/2, 3/4]`: disjoint interiors, touching closures. -/
noncomputable def abutRect : (littleCubes 1).ops 2 :=
  ⟨![cube 1 (1/4) (1/2) (by norm_num) (by norm_num) (by norm_num),
    cube 1 (1/2) (3/4) (by norm_num) (by norm_num) (by norm_num)], by
    have key : Disjoint (cube 1 (1/4) (1/2) (by norm_num) (by norm_num) (by norm_num)).openBox
        (cube 1 (1/2) (3/4) (by norm_num) (by norm_num) (by norm_num)).openBox :=
      Set.disjoint_left.2 fun x hx hy ↦ by
        have h1 := Set.mem_univ_pi.1 hx 0
        have h2 := Set.mem_univ_pi.1 hy 0
        simp only [cube, Set.mem_Ioo] at h1 h2
        linarith [h1.2, h2.1]
    intro r s h
    fin_cases r <;> fin_cases s
    · exact absurd rfl h
    · exact key
    · exact key.symm
    · exact absurd rfl h⟩

/-- Two abutting cubes are not generic: their closed cubes meet. -/
theorem abutRect_not_generic : ¬ IsGenericRect abutRect := by
  intro h
  have hx : ∀ r, (fun _ ↦ 1/2 : Fin 1 → ℝ) ∈ (abutRect.1 r).closedBox := fun r ↦
    Set.mem_univ_pi.2 fun i ↦ by fin_cases r <;> norm_num [abutRect, cube]
  exact Set.disjoint_left.1 (h.2 (by decide : (0 : Fin 2) ≠ 1)) (hx 0) (hx 1)

/-- The identity of `⟨1⟩` in `tE⊗_1` is not a generic active morphism. -/
theorem id_not_generic : ¬ (Hom.id 1 1).IsGeneric := by
  intro h
  obtain ⟨j, c, hc, hsub, -⟩ := h 0
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hc)
  have hx : (fun _ ↦ 0 : Fin 1 → ℝ) ∈ (LittleCube.unit : LittleCube 1).closedBox :=
    Set.mem_univ_pi.2 fun i ↦ by simp [LittleCube.unit]
  have := Set.mem_univ_pi.1 (hsub hx) 0
  simp [LittleCube.unit] at this

/-- The morphism with the single cube `x ↦ x/2` is a generic active morphism. -/
theorem single_half_generic (k : ℕ) : (single (halfCube k)).IsGeneric := fun a ↦
  ⟨0, halfCube k, rfl, (halfRect_isGeneric k).1 0,
    fun b _ hab _ ↦ (hab (Subsingleton.elim a b)).elim⟩

/-- `ρ(id, id) = id`. -/
theorem smash_id (k k' m m' : ℕ) :
    Hom.smash (Hom.id k m) (Hom.id k' m') = Hom.id (k + k') (m * m') := by
  refine Subtype.ext (funext fun a ↦ ?_)
  change some (finProdFinEquiv ((finProdFinEquiv.symm a).1, (finProdFinEquiv.symm a).2),
    LittleCube.unit.prod LittleCube.unit) = some (a, LittleCube.unit)
  rw [Prod.mk.eta, Equiv.apply_symm_apply]
  refine congrArg some (Prod.ext rfl ?_)
  ext i <;> cases i using Fin.addCases <;> simp [LittleCube.prod, LittleCube.unit]

/-- `ρ` covers the smash product: `(a, a')` goes to the base point when `a` does. -/
theorem smash_toBase (k k' m' : ℕ) (a : Fin (1 * m')) :
    (Hom.smash (toBase k) (Hom.id k' m')).1 a = none := rfl

end Operad.LittleCubesTensor.Sanity

namespace SimplicialColoredOperad.Sanity

/-- The commutative operad `Comm`: one operation of each arity, as a constant simplicial
operad. -/
def commOp : SimplicialColoredOperad.{0, 0} where
  Color := PUnit
  Mul _ := fun _ _ ↦ (Functor.const _).obj PUnit
  level _ :=
    { relabel := fun _ _ ↦ PUnit.unit
      id := fun _ ↦ PUnit.unit
      comp := fun _ _ ↦ PUnit.unit
      relabel_refl := fun _ ↦ rfl
      relabel_trans := fun _ _ _ ↦ rfl
      id_comp := fun _ ↦ rfl
      comp_id := fun _ ↦ rfl
      comp_assoc := fun _ _ _ ↦ rfl
      comp_relabel_outer := fun _ _ _ ↦ rfl
      comp_relabel_inner := fun _ _ _ ↦ rfl }
  map_relabel _ _ _ := rfl
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

instance : Unique commOp.Color := inferInstanceAs (Unique PUnit)

/-- The non-unital commutative operad: one operation of each positive arity, none of arity 0. -/
def commNuOp : SimplicialColoredOperad.{0, 0} where
  Color := PUnit
  Mul I := fun _ _ ↦ (Functor.const _).obj (PLift (Nonempty I))
  level _ :=
    { relabel := fun e φ ↦ ⟨(φ : PLift _).down.map e.symm⟩
      id := fun _ ↦ ⟨⟨PUnit.unit⟩⟩
      comp := fun φ ω ↦ ⟨(ω : PLift _).down.elim fun j ↦ (φ j : PLift _).down.elim fun i ↦ ⟨⟨j, i⟩⟩⟩
      relabel_refl := fun _ ↦ rfl
      relabel_trans := fun _ _ _ ↦ rfl
      id_comp := fun _ ↦ rfl
      comp_id := fun _ ↦ rfl
      comp_assoc := fun _ _ _ ↦ rfl
      comp_relabel_outer := fun _ _ _ ↦ rfl
      comp_relabel_inner := fun _ _ _ ↦ rfl }
  map_relabel _ _ _ := rfl
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

instance : Unique commNuOp.Color := inferInstanceAs (Unique PUnit)

/-- `Mul_{Comm}(∅, {0}) ≅ Δ⁰`. -/
noncomputable def commIota : commOp.Mul Empty (fun _ ↦ default) default ≅ Δ[0] :=
  Limits.IsTerminal.uniqueUpToIso (Limits.IsTerminal.ofUniqueHom
    (fun _ ↦ ⟨fun _ ↦ TypeCat.ofHom fun _ ↦ PUnit.unit, fun _ _ _ ↦ rfl⟩)
    fun _ _ ↦ NatTrans.ext (funext fun _ ↦ ConcreteCategory.ext_apply fun _ ↦ rfl))
    SSet.stdSimplex.isTerminalObj₀

/-- `Comm` is unital (HA's example is `Assoc`; `Comm` has the same single nullary operation). -/
theorem commOp_isUnital : commOp.IsUnital := ⟨commIota⟩

/-- The non-unital commutative operad is not unital: it has no nullary operation. -/
theorem not_commNuOp_isUnital : ¬ commNuOp.IsUnital := fun ⟨ι⟩ ↦
  (ι.inv.app (Opposite.op ⦋0⦌) (SSet.stdSimplex.const 0 0 _) : PLift (Nonempty Empty)).down.elim
    fun e ↦ e.elim

/-- `⟨2⟩ → ⟨2⟩`, both points to `1`, in `Comm⊗`, is active (though not surjective). -/
theorem activeMap_mem :
    (⟨![some 0, some 0], fun _ ↦ PUnit.unit⟩ : commOp.tensorMap 2 2 _⦋0⦌) ∈
      (commOp.activeMap 2 2).obj _ := fun a ↦ by fin_cases a <;> simp

/-- `⟨2⟩ → ⟨2⟩` sending the second point to the base point is not active. -/
theorem activeMap_not_mem :
    (⟨![some 0, none], fun _ ↦ PUnit.unit⟩ : commOp.tensorMap 2 2 _⦋0⦌) ∉
      (commOp.activeMap 2 2).obj _ := fun h ↦ h 1 rfl

/-- The active morphism `f : ⟨1⟩ → ⟨2⟩`, `1 ↦ 2`, of `Comm⊗`. -/
def fOne : (commOp.activeMap 1 2).toSSet _⦋0⦌ :=
  ⟨⟨![some 1], fun _ ↦ PUnit.unit⟩, fun a ↦ by fin_cases a; simp⟩

/-- `⟨2⟩ → ⟨2⟩`, `1 ↦ 2, 2 ↦ 1`, extends `fOne`. -/
def extGood : (commOp.activeMap 2 2).toSSet _⦋0⦌ :=
  ⟨⟨![some 1, some 0], fun _ ↦ PUnit.unit⟩, fun a ↦ by fin_cases a <;> simp⟩

/-- `⟨2⟩ → ⟨2⟩`, `1 ↦ 1, 2 ↦ 2`, does not extend `fOne`. -/
def extBad : (commOp.activeMap 2 2).toSSet _⦋0⦌ :=
  ⟨⟨![some 0, some 1], fun _ ↦ PUnit.unit⟩, fun a ↦ by fin_cases a <;> simp⟩

/-- A strict extension of `f` restricts to `f` on the first `m` points. -/
theorem extGood_mem : extGood ∈ (strictExt commIota fOne).obj _ := by
  refine ⟨𝟙 _, Sigma.ext ?_ (heq_of_eq (funext fun _ ↦ rfl))⟩
  funext a
  fin_cases a
  rfl

/-- A morphism restricting to something else on the first `m` points is not a strict extension. -/
theorem extBad_not_mem : extBad ∉ (strictExt commIota fOne).obj _ := by
  rintro ⟨g, hg⟩
  have := congrArg (fun z : commOp.tensorMap 1 2 _⦋0⦌ ↦ z.1 0) hg
  change some (1 : Fin 2) = some 0 at this
  exact absurd (Option.some.inj this) (by decide)

/-- The chain `⟨1⟩ → ⟨2⟩` in `Comm⊗` with `S = {0}`. -/
def chain : commOp.ExtChain 1 where
  obj := ![1, 2]
  hom i := Fin.cases fOne (fun j : Fin 0 ↦ j.elim0) i
  S := {0}
  nonempty := Finset.singleton_nonempty 0
  ne_univ := by decide
  downward_closed := by decide

/-- `ψ(0, 0) = ⟨m₀⟩`: the bottom row is the chain itself. -/
theorem psiObj_bottom : chain.psiObj 1 (0, 0) = 1 := by decide

/-- `ψ(0, 1) = ⟨m₀ + 1⟩` since `0 ∈ S`. -/
theorem psiObj_in_S : chain.psiObj 1 (0, 1) = 2 := by decide

/-- `ψ(1, 1) = ⟨m₁⟩` since `1 ∉ S`. -/
theorem psiObj_not_in_S : chain.psiObj 1 (1, 1) = 2 := by decide

end SimplicialColoredOperad.Sanity

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Operad.LittleCubes

end HT.Witnesses.AlgebraicTopology.Quasicategory.Operad.LittleCubes

namespace Operad.LittleCubesTensor.Sanity

/-- Composition of little cubes is jointly continuous in both cubes. -/
theorem continuous_littleCube_comp (k : ℕ) :
    Continuous fun p : LittleCube k × LittleCube k ↦ p.1.comp p.2 :=
  LittleCube.continuous_comp' k

/-- The composite of morphisms `⟨l⟩ → ⟨m⟩ → ⟨n⟩` of `tE⊗_k` depends jointly continuously on the
pair. -/
theorem continuous_hom_comp (k l m n : ℕ) :
    Continuous fun p : Hom k l m × Hom k m n ↦ p.1.comp p.2 :=
  Hom.continuous_comp k l m n

/-- Composition `(f, g) ↦ f ≫ g` in `tE⊗_k` is jointly continuous for the hom-topology, so
`tE⊗_k` is a topological category, as its docstrings say.
Catalogue: ht-def-operad-of-little-k-cubes. -/
theorem continuous_comp (k : ℕ) (X Y Z : LittleCubesTensor k) :
    Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) ↦ p.1 ≫ p.2 :=
  continuous_hom_comp k X Y Z

/-- Composition `(f, g) ↦ f ≫ g` in `Env(E_k)` is jointly continuous for the subspace
hom-topology, so `Env(E_k)` is a topological category, as its docstrings say.
Catalogue: ht-con-symmetric-monoidal-envelope. -/
theorem continuous_envelope_comp (k : ℕ) (X Y Z : Envelope k) :
    Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) ↦ p.1 ≫ p.2 := by
  have hhom : ∀ X Y : Envelope k, Continuous fun f : X ⟶ Y ↦ f.hom := fun _ _ ↦
    continuous_induced_dom
  refine continuous_induced_rng.2 (((continuous_comp k X.obj Y.obj Z.obj).comp
    ((hhom X Y).prodMap (hhom Y Z))).congr fun p ↦ ?_)
  rfl

end Operad.LittleCubesTensor.Sanity

namespace SimplicialColoredOperad.Sanity

/-- The subset `S` of a chain is a proper initial segment of `[n]` that is not empty: it holds
`0` and does not hold `n`. -/
theorem zero_mem_S_and_last_notMem_S {O : SimplicialColoredOperad} [Unique O.Color] {n : ℕ}
    (σ : O.ExtChain n) : (0 : Fin (n + 1)) ∈ σ.S ∧ Fin.last n ∉ σ.S := by
  refine ⟨?_, fun h ↦ σ.ne_univ (Finset.eq_univ_of_forall fun b ↦ ?_)⟩
  · obtain ⟨a, ha⟩ := σ.nonempty
    exact σ.downward_closed a ha 0 (Fin.zero_le a)
  · exact σ.downward_closed _ h b (Fin.le_last b)

/-- The morphisms of a chain are active, and an active morphism need not be surjective: in
`Comm⊗` there is a chain `⟨1⟩ → ⟨2⟩`. -/
theorem exists_extChain_one_two : ∃ σ : commOp.ExtChain 1, σ.obj = ![1, 2] :=
  ⟨chain, rfl⟩

end SimplicialColoredOperad.Sanity

namespace Operad.LittleCubesTensor.Sanity

open MonoidalCategory FoundationalLemmas FoundationalLemmas.LittleCubes

/-- The objects are the `⟨n⟩`, one for each natural number. -/
theorem obj_equiv_nat (k : ℕ) : Nonempty (LittleCubesTensor k ≃ ℕ) :=
  ⟨Equiv.refl ℕ⟩

/-- The space of morphisms `⟨m⟩ → ⟨n⟩` of `tE⊗_k` is the disjoint union over the maps `α` of
pointed sets of the products over `j` of the spaces, with the compact-open topology, of the open
embeddings `(-1, 1)^k × α⁻¹{j} → (-1, 1)^k` that are rectilinear on each component, a morphism
going to its map of indices and its embeddings. -/
theorem homSpace_presentation (k m n : ℕ) :
    ∃ e : (LittleCubesTensor k).str.Hom m n ≃ₜ Presentation k m n,
      ∀ f : Hom k m n, e f = ⟨LittleCubes.index f, toRect f⟩ :=
  ⟨presentationHomeomorph.symm, presentationHomeomorph_symm_apply⟩

/-- The operations of the operad of little cubes of side two and the rectilinear open embeddings
`(-1, 1)^k × {1, …, n} → (-1, 1)^k` correspond bijectively, an operation to the map it defines. -/
theorem existsUnique_rect_ops (k n : ℕ) :
    (∀ c : (rectilinearLittleCubes k).ops n, ∃! f : Rect k (Fin n),
      ∀ x s, (f.1 (x, s)).1 = rectilinearMap (c.1 s) x.1) ∧
    ∀ f : Rect k (Fin n), ∃! c : (rectilinearLittleCubes k).ops n,
      ∀ x s, (f.1 (x, s)).1 = rectilinearMap (c.1 s) x.1 := by
  refine ⟨fun c ↦ ?_, existsUnique_ops_of_rect⟩
  obtain ⟨f, hf⟩ := exists_rect_of_ops c
  exact ⟨f, hf, fun g hg ↦ Subtype.ext (ContinuousMap.ext fun p ↦
    Subtype.ext ((hg p.1 p.2).trans (hf p.1 p.2).symm))⟩

/-- Composition in the topological category composes the embeddings as maps of `(-1, 1)^k`,
first the embedding of the first morphism. -/
theorem str_comp_rect {k l m n : ℕ} (f : Hom k l m) (g : Hom k m n) (x : openCube k) {a : Fin l}
    {i : Fin m} {j : Fin n} (hf : LittleCubes.index f a = some i)
    (hg : LittleCubes.index g i = some j) :
    ∃ h : LittleCubes.index ((LittleCubesTensor k).str.comp l m n (f, g)) a = some j,
      (toRect ((LittleCubesTensor k).str.comp l m n (f, g)) j).1 (x, ⟨a, h⟩) =
        (toRect g j).1 ((toRect f i).1 (x, ⟨a, hf⟩), ⟨i, hg⟩) :=
  ⟨(index_comp f g a).trans (by rw [hf]; exact hg), toRect_comp f g x hf hg⟩

/-- The identity of the topological category is the identity map on every cube. -/
theorem str_id_rect (k n : ℕ) (x : openCube k) (a : Fin n) :
    ∃ h : LittleCubes.index ((LittleCubesTensor k).str.id n PUnit.unit) a = some a,
      (toRect ((LittleCubesTensor k).str.id n PUnit.unit) a).1 (x, ⟨a, h⟩) = x :=
  ⟨index_id a, toRect_id a x ⟨a, index_id a⟩⟩

/-- There is a morphism `⟨1⟩ → ⟨0⟩`: cubes may go to the base point. -/
theorem nonempty_to_base (k : ℕ) : Nonempty ((LittleCubesTensor k).str.Hom (1 : ℕ) (0 : ℕ)) :=
  ⟨toBase k⟩

/-- For `k = 0` a cube is a point, so of the four maps `⟨2⟩ → ⟨1⟩` of pointed sets the one that
sends both points to `1` carries no embedding and each of the other three carries exactly one. -/
theorem card_str_zero_two_to_one :
    Nat.card ((LittleCubesTensor 0).str.Hom (2 : ℕ) (1 : ℕ)) = 3 := by
  have : Subsingleton (LittleCube 0) :=
    ⟨fun c d ↦ LittleCube.ext (funext fun i ↦ i.elim0) (funext fun i ↦ i.elim0)⟩
  change Nat.card (Hom 0 2 1) = 3
  let e : Hom 0 2 1 ≃ {g : Fin 2 → Bool // ¬ (g 0 = true ∧ g 1 = true)} :=
    { toFun := fun f ↦ ⟨fun a ↦ (f.1 a).isSome, fun h ↦ (zero_two_to_one f).elim
        (fun h0 ↦ by simp [h0] at h) (fun h1 ↦ by simp [h1] at h)⟩
      invFun := fun g ↦ ⟨fun a ↦ if g.1 a then some (0, LittleCube.unit) else none,
        fun a b j c d hab ha hb ↦ absurd g.2 (by
          rw [not_not]
          fin_cases a <;> fin_cases b <;> simp_all)⟩
      left_inv := fun f ↦ Subtype.ext (funext fun a ↦ by
        rcases h : f.1 a with _ | ⟨j, c⟩
        · simp [h]
        · simp [h, Subsingleton.elim j 0, Subsingleton.elim c LittleCube.unit])
      right_inv := fun g ↦ Subtype.ext (funext fun a ↦ by
        change (if g.1 a then some ((0 : Fin 1), (LittleCube.unit : LittleCube 0)) else none).isSome
          = g.1 a
        cases g.1 a <;> rfl) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  decide

/-- In the space of morphisms `⟨1⟩ → ⟨1⟩` every cube is joined to the identity by a path: the
topology is that of the coefficients, not the discrete one. -/
theorem joined_single_id {k : ℕ} (c : LittleCube k) :
    Joined (X := (LittleCubesTensor k).str.Hom (1 : ℕ) (1 : ℕ)) (Hom.id k 1) (single c) := by
  have e : Hom.id k 1 = single (LittleCube.unit : LittleCube k) :=
    Subtype.ext (funext fun a ↦ by rw [Subsingleton.elim a 0]; rfl)
  have hc : Continuous fun e : InfinityCat.RectEmb k ↦ single (LittleCubes.toCorner e) :=
    (continuous_single k).comp (LittleCubes.cornerHomeo k).continuous
  obtain ⟨p⟩ := LittleCubes.joined_id (LittleCubes.ofCorner c)
  have hp := p.map hc
  rw [LittleCubes.toCorner_id, LittleCubes.toCorner_ofCorner] at hp
  rw [e]
  exact ⟨hp⟩

/-- The coherent nerve of `tE⊗_k`, over `N(Fin∗)`, is an ∞-operad, and it is the ∞-operad of
little cubes given by coefficients. -/
theorem nerve_isInfinityOperad (k : ℕ) :
    SSet.IsInfinityOperad (tensorProj k) ∧
        SSet.Quasicategory (topCoherentNerve (LittleCubesTensor k)) ∧
      Nonempty (InfinityCat.LittleCubesOperad k ≅ topCoherentNerve (LittleCubesTensor k)) :=
  ⟨isInfinityOperad_tensorProj k, quasicategory_littleCubesTensor k, ⟨nerveIso k⟩⟩

/-- The nerve of the previous test is taken for the enrichment in spaces that `LittleCubesTensor`
itself carries, and the composition of its underlying category is the one of that enrichment. -/
theorem enrichment_agrees (k : ℕ) :
    (inferInstance : EnrichedCategory TopCat.{0} (LittleCubesTensor k)) =
        (LittleCubesTensor k).str ∧
      ∀ {X Y Z : LittleCubesTensor k} (f : X ⟶ Y) (g : Y ⟶ Z),
        (LittleCubesTensor k).str.comp X Y Z (f, g) = f ≫ g :=
  ⟨rfl, fun _ _ ↦ rfl⟩

/-! ### The worked examples, the embeddings of an active morphism, and the operad -/

/-- For `k = 0` a morphism is the same thing as a map of pointed sets that is injective away from
the base point (HA Example 5.1.0.6). -/
theorem existsUnique_hom_zero {m n : ℕ} (α : Fin m → Option (Fin n)) :
    (∃! f : (LittleCubesTensor 0).str.Hom (m : ℕ) (n : ℕ), LittleCubes.index f = α) ↔
      ∀ a b j, α a = some j → α b = some j → a = b :=
  existsUnique_hom_index_zero α

/-- For `k ≥ 1` every map of pointed sets underlies a morphism. -/
theorem exists_hom_over (k : ℕ) {m n : ℕ} (α : Fin m → Option (Fin n)) :
    ∃ f : (LittleCubesTensor (k + 1)).str.Hom (m : ℕ) (n : ℕ), LittleCubes.index f = α :=
  exists_hom_index α

/-- For `k ≥ 2` two cubes over one point are exchanged along a path of morphisms. -/
theorem exists_joined_swap (k : ℕ) :
    ∃ f g : Hom (k + 2) 2 1, g.1 0 = f.1 1 ∧ g.1 1 = f.1 0 ∧ f ≠ g ∧
      Joined (X := (LittleCubesTensor (k + 2)).str.Hom (2 : ℕ) (1 : ℕ)) f g := by
  obtain ⟨f, g, -, h0, h1, hne, hj⟩ := joined_swap k
  exact ⟨f, g, h0, h1, hne, hj⟩

/-- For `k = 1` two intervals over one point cannot be exchanged along a path of morphisms: the
spaces of morphisms remember the order of the intervals (HA Example 5.1.0.7). -/
theorem exists_not_joined_swap_one :
    ∃ f g : Hom 1 2 1, g.1 0 = f.1 1 ∧ g.1 1 = f.1 0 ∧
      ¬ Joined (X := (LittleCubesTensor 1).str.Hom (2 : ℕ) (1 : ℕ)) f g := by
  obtain ⟨f, g, -, h0, h1, hj⟩ := exists_not_joined_swap
  exact ⟨f, g, h0, h1, hj⟩

/-- For `k = 1` the morphisms over a map of pointed sets fall into one path-connected piece for
each ordering of its fibres, every ordering occurring (HA Example 5.1.0.7). -/
theorem isPathConnected_orderings {m n : ℕ} :
    (∀ φ, ∃ f : Hom 1 m n, toAssMap f = φ) ∧
      (∀ φ, IsPathConnected (Set.ofPred fun f : Hom 1 m n ↦ toAssMap f = φ)) ∧
        IsLocallyConstant (toAssMap : Hom 1 m n → _) :=
  ⟨toAssMap_surjective, isPathConnected_toAssMap_fibre,
    (IsLocallyConstant.iff_eventually_eq _).2 eventually_toAssMap⟩

/-- Any two cubes with disjoint interiors, abutting ones included, are the cubes of a morphism
`⟨2⟩ → ⟨1⟩`. -/
theorem exists_hom_two_one {k : ℕ} (c d : LittleCube k) (h : Disjoint c.openBox d.openBox) :
    ∃ f : Hom k 2 1, f.1 0 = some (0, c) ∧ f.1 1 = some (0, d) :=
  exists_hom_of_disjoint c d h

/-- Cubes over one point may touch: an active morphism `⟨2⟩ → ⟨1⟩` of `tE⊗_1` has each of its
cubes, and every cube inside one of them, with closure in the open cube, and is not generic,
because the closures of its two cubes meet. -/
theorem exists_active_touching :
    ∃ f : Hom 1 2 1, activeMorphisms 1 (X := (2 : ℕ)) (Y := (1 : ℕ)) f ∧
      (∀ i : Hom 1 1 2, activeMorphisms 1 (X := (1 : ℕ)) (Y := (2 : ℕ)) i →
        (i.comp f).IsGeneric) ∧ ¬ f.IsGeneric := by
  obtain ⟨f, h0, h1⟩ := exists_hom_of_disjoint (abutRect.1 0) (abutRect.1 1)
    (abutRect.2 (show (0 : Fin 2) ≠ 1 by decide))
  have hf : ∀ a, f.1 a = some (0, abutRect.1 a) := fun a ↦ by fin_cases a <;> assumption
  refine ⟨f, fun a h ↦ by simp [hf a] at h, fun i hi a ↦ ?_, fun h ↦ abutRect_not_generic ?_⟩
  · obtain ⟨⟨b, d⟩, hd⟩ := Option.ne_none_iff_exists'.1 (hi a)
    refine ⟨0, (abutRect.1 b).comp d, ?_, fun x hx ↦ Set.mem_univ_pi.2 fun l ↦ ?_,
      fun a' _ hab _ ↦ (hab (Subsingleton.elim a a')).elim⟩
    · change Option.bind (Subtype.val (p := _) i a) _ = _
      rw [hd]
      simp [hf b]
    · have hl := Set.mem_univ_pi.1 hx l
      have h01 := d.zero_le_lo l
      have h02 := d.hi_le_one l
      have h03 := d.lo_lt_hi l
      fin_cases b <;>
        simp [abutRect, cube, LittleCube.comp, LittleCube.unit] at hl ⊢ <;>
        constructor <;> nlinarith [hl.1, hl.2]
  · refine ⟨fun r ↦ ?_, fun r s hrs ↦ ?_⟩
    · obtain ⟨j, c, hc, hsub, -⟩ := h r
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj ((hf r).symm.trans hc))
      exact hsub
    · obtain ⟨j, c, hc, -, hd⟩ := h r
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((hf r).symm.trans hc))
      exact hd s _ hrs (hf s)

/-- An active morphism is an open embedding of `m` cubes in `n` cubes that is rectilinear on
each component, its component index being the map of pointed sets. -/
theorem exists_openEmbedding_of_active {k m n : ℕ} {f : Hom k m n}
    (hf : activeMorphisms k (X := m) (Y := n) f) :
    ∃ (α : Fin m → Fin n) (hα : ∀ a, LittleCubes.index f a = some (α a))
      (F : C(openCube k × Fin m, openCube k × Fin n)), Topology.IsOpenEmbedding F ∧
        IsRectilinear (fun p ↦ (F p).1) ∧
        ∀ x a, F (x, a) = ((toRect f (α a)).1 (x, ⟨a, hα a⟩), α a) :=
  exists_isOpenEmbedding_of_active hf

/-- Every open embedding of `m` cubes in `n` cubes that is rectilinear on each component comes
from exactly one morphism, and that morphism is active. -/
theorem existsUnique_active_of_openEmbedding {k m n : ℕ}
    (F : C(openCube k × Fin m, openCube k × Fin n)) (hF : Topology.IsOpenEmbedding F)
    (α : Fin m → Fin n) (hα : ∀ x a, (F (x, a)).2 = α a)
    (hr : IsRectilinear fun p ↦ (F p).1) :
    ∃! f : Hom k m n, activeMorphisms k (X := m) (Y := n) f ∧
      ∃ hf : ∀ a, LittleCubes.index f a = some (α a),
        ∀ x a, F (x, a) = ((toRect f (α a)).1 (x, ⟨a, hf a⟩), α a) := by
  obtain ⟨f, ⟨hf, hF'⟩, huniq⟩ := existsUnique_of_isOpenEmbedding F hF α hα hr
  refine ⟨f, ⟨fun a h ↦ ?_, hf, hF'⟩, fun g hg ↦ huniq g hg.2⟩
  have := apply_eq_some f (hf a)
  simp_all

/-- The `m`-ary operations of the little cubes operad embed in the space of morphisms
`⟨m⟩ → ⟨1⟩`, and their image consists of the active morphisms. -/
theorem exists_isEmbedding_littleCubes (k m : ℕ) :
    ∃ e : (littleCubes k).ops m → Hom k m 1, Topology.IsEmbedding e ∧
      (∀ c a, (e c).1 a = some (0, c.1 a)) ∧
      ∀ f, f ∈ Set.range e ↔ activeMorphisms k (X := (m : ℕ)) (Y := (1 : ℕ)) f :=
  exists_isEmbedding_ops k m

/-- The active morphisms form a category that is symmetric monoidal under disjoint union: the
product of objects adds the numbers of cubes, the unit is the empty union, and the symmetry
exchanges the two blocks of cubes. -/
theorem symmetricMonoidal_activeMorphisms (k : ℕ) :
    Nonempty (SymmetricCategory (WideSubcategory (activeMorphisms k))) ∧
      (𝟙_ (WideSubcategory (activeMorphisms k))).obj = (0 : ℕ) ∧
      (∀ X Y : WideSubcategory (activeMorphisms k), (X ⊗ Y).obj = Nat.add X.obj Y.obj) ∧
      ∀ m n : ℕ, (β_ (⟨m⟩ : WideSubcategory (activeMorphisms k)) ⟨n⟩).hom.hom =
        Hom.ofEquiv (k := k) (finAddFlip (m := m) (n := n)) :=
  ⟨⟨inferInstance⟩, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- The product of two active morphisms is their disjoint union: the first block of cubes follows
the first morphism into the first block, the second follows the second into the shifted block,
and the product is continuous on the spaces of morphisms. -/
theorem tensor_activeMorphisms (k : ℕ) :
    (∀ (X₁ Y₁ X₂ Y₂ : WideSubcategory (activeMorphisms k)) (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂),
      (f ⊗ₘ g).hom = Hom.sum (k := k) f.hom g.hom) ∧
    (∀ {m n m' n' : ℕ} (f : Hom k m n) (g : Hom k m' n'),
      (∀ a, (f.sum g).1 (Fin.castAdd m' a) = (f.1 a).map fun p ↦ (Fin.castAdd n' p.1, p.2)) ∧
        ∀ a, (f.sum g).1 (Fin.natAdd m a) = (g.1 a).map fun p ↦ (Fin.natAdd n p.1, p.2)) ∧
    ∀ X₁ Y₁ X₂ Y₂ : WideSubcategory (activeMorphisms k),
      Continuous fun p : (X₁ ⟶ Y₁) × (X₂ ⟶ Y₂) ↦ p.1 ⊗ₘ p.2 :=
  ⟨fun _ _ _ _ _ _ ↦ rfl, fun f g ↦ ⟨Hom.val_sum_castAdd f g, Hom.val_sum_natAdd f g⟩,
    Envelope.continuous_tensorHom⟩

/-- The isomorphisms are the bijections of indices with the identity cube at every point. -/
theorem isIso_iff {k : ℕ} {m n : LittleCubesTensor k} (f : m ⟶ n) :
    IsIso f ↔ ∃ e : Fin m ≃ Fin n,
      ∀ a, Subtype.val (p := _) f a = some (e a, LittleCube.unit) :=
  isIso_iff_exists_equiv f

end Operad.LittleCubesTensor.Sanity
