import Canon.Bridge.Proofs.ShadowStateSum.Rows.Legs
import Canon.Bridge.Proofs.TensorCat.Fusion
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Contraction.Relist

/-!
# The vectors at the germs of a row

At each germ of a triangulated shadow there is a basis of its space indexed by the basis chosen
at the first end of its edge, in which a state gives the vector of the germ.  Relisted to the
legs at a step it is a basis of the bundle there, so all pairs of three strands on one edge have
one index.

## Main definitions

* `Canon.ShadowRow.germEdge`: the first end of the edge of a germ.
* `Canon.ShadowRow.legsEquiv`: the vectors on three legs as those of a bundle of three.
* `Canon.ShadowRow.stepBasis`: the basis at a step.

## Main results

* `Canon.ShadowRow.exists_germBasis`: the basis at a germ.
-/

noncomputable section

open CategoryTheory MonoidalCategory Geometry Geometry.SimplicialComplex Canon.GluingSpines

namespace Canon.ShadowRow

open TensorCat (negLeg legObj multiplicitySpace)

universe w v u

/-- A vertex of a singular edge has the same third points from both ends. -/
theorem range_side_swap {E : Type} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    {T : SimplicialComplex ℝ E} (F : T.GermFrame) {a b : E} (h : T.IsSingularEdge a b) :
    Set.range (F.side a b) ⊆ Set.range (F.side b a) := by
  rintro _ ⟨i, rfl⟩
  obtain ⟨h₁, h₂, h₃, hf⟩ := isOrderedFace_triple.1 (F.isOrderedFace_side h i)
  exact ((F.side_spec _ _ (isSingularEdge_swap h)).2 _).1
    (isOrderedFace_triple.2 ⟨h₁.symm, h₃, h₂, by rwa [Finset.insert_comm]⟩)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} (ε : T.RegionOrientation) (F : T.GermFrame)

open Classical in
/-- The first end of the edge of a germ. -/
def germEdge (g : Germ T) : FirstEnds F :=
  if h : F.isFirst g.1.1 g.1.2 then ⟨g.1, g.2, h⟩
  else ⟨(g.1.2, g.1.1), isSingularEdge_swap g.2,
    not_not.1 fun c => h ((F.isFirst_spec _ _ g.2).2 c)⟩

/-- The third points of a germ, listed as at a bundle between two steps. -/
def stepListing (g : Germ T) (j : ℕ) : Fin 3 → E :=
  F.side g.1.1 g.1.2 ∘ (stateAt ε F g.1.1 g.1.2 j).order

theorem bijective_stateAt_order (g : Germ T) {j : ℕ}
    (hj : j ≤ (germSteps ε F g.1.1 g.1.2).length) :
    Function.Bijective (stateAt ε F g.1.1 g.1.2 j).order := by
  classical
  exact bijective_stateFrom_order _ _ (bijective_edgeOrder F g) ⟨j, Nat.lt_succ_of_le hj⟩

theorem injective_stepListing (g : Germ T) {j : ℕ}
    (hj : j ≤ (germSteps ε F g.1.1 g.1.2).length) :
    Function.Injective (stepListing ε F g j) :=
  (F.side_spec _ _ g.2).1.comp (bijective_stateAt_order ε F g hj).1

theorem range_stepListing (g : Germ T) {j : ℕ}
    (hj : j ≤ (germSteps ε F g.1.1 g.1.2).length) :
    Set.range (stepListing ε F g j) = Set.range (F.side g.1.1 g.1.2) :=
  (bijective_stateAt_order ε F g hj).2.range_comp _

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C]

/-- The colour of a simple class as an object. -/
abbrev colourObj (a : SimpleClass C) : C := a.rep

variable (k) in
/-- The vectors on three legs as those of a bundle with their ends. -/
def legsEquiv {s : List (TangleEnd C)} {a b c : SimpleClass C × Bool}
    (h : s = [legEnd a, legEnd b, legEnd c]) :
    multiplicitySpace colourObj a b c ≃ₗ[k] (𝟙_ C ⟶ endsObject (fun Z : C => Z) s) :=
  Linear.homCongr k (Iso.refl _) ((legsThree colourObj a b c).symm ≪≫
    eqToIso (by subst h; rfl))

omit [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] [RibbonCategory C] in
theorem legsEquiv_apply {s : List (TangleEnd C)} {a b c : SimpleClass C × Bool}
    (h : s = [legEnd a, legEnd b, legEnd c]) (f : multiplicitySpace colourObj a b c) :
    legsEquiv k h f =
      f ≫ (legsThree colourObj a b c).inv ≫ eqToHom (by subst h; rfl) := by
  simp [legsEquiv, Linear.homCongr]
  rfl

variable [TensorCat.IsFusion k C] {r : SimpleClass C → k}
  (hθ : TensorCat.IsRibbon (twistIso : 𝟭 C ≅ 𝟭 C))
  (htw : ∀ a : SimpleClass C,
    (twistIso : 𝟭 C ≅ 𝟭 C).hom.app a.rep = r a ^ 2 • 𝟙 a.rep)
  (hr : ∀ a, r a ≠ 0)

/-- Relisting, as an equivalence. -/
def relistEquiv (leg : E → SimpleClass C × Bool) {p q : Fin 3 → E} (hp : Function.Injective p)
    (hq : Function.Injective q) (h : Set.range q = Set.range p) :
    multiplicitySpace colourObj (leg (p 0)) (leg (p 1)) (leg (p 2)) ≃ₗ[k]
      multiplicitySpace colourObj (leg (q 0)) (leg (q 1)) (leg (q 2)) where
  __ := (isLinearMap_relist colourObj k r leg p q).mk'
  invFun := relist k colourObj r leg q p
  left_inv f := (relist_relist hθ htw hr leg hp hq hp (fun i => h ▸ ⟨i, rfl⟩)
    (fun i => h.symm ▸ ⟨i, rfl⟩) f).trans (relist_self leg p f)
  right_inv f := (relist_relist hθ htw hr leg hq hp hq (fun i => h.symm ▸ ⟨i, rfl⟩)
    (fun i => h ▸ ⟨i, rfl⟩) f).trans (relist_self leg q f)

variable (k) in
/-- The index of the basis chosen at the first end of an edge. -/
abbrev EdgeIndex (col : Finset E → SimpleClass C) (e : FirstEnds F) : Type v :=
  Module.Free.ChooseBasisIndex k (germSpace colourObj ε F col e.1.1 e.1.2)

include hθ htw hr in
open Classical in
/-- **The basis at a germ**: a state gives its member at the first end of the edge. -/
theorem exists_germBasis (col : Finset E → SimpleClass C) (g : Germ T) :
    ∃ b : Module.Basis (EdgeIndex ε F k col (germEdge F g)) k
        (germSpace colourObj ε F col g.1.1 g.1.2),
      ∀ s, b (s (germEdge F g)) =
        germVector k twistIso colourObj r ε F col s g.1.1 g.1.2 := by
  have hfin := fun X Y : C => TensorCat.IsLocallyFinite.finite_hom (k := k) X Y
  obtain ⟨⟨v, x⟩, hg⟩ := g
  by_cases hf : F.isFirst v x
  · have e : germEdge F ⟨(v, x), hg⟩ = ⟨(v, x), hg, hf⟩ := dif_pos hf
    rw [e]
    refine ⟨Module.Free.chooseBasis k (germSpace colourObj ε F col v x), fun s => ?_⟩
    rw [germVector, dif_pos ⟨hg, hf⟩]
  have hg' : T.IsSingularEdge x v := isSingularEdge_swap hg
  have hf' : F.isFirst x v := not_not.1 fun c => hf ((F.isFirst_spec v x hg).2 c)
  have e : germEdge F ⟨(v, x), hg⟩ = ⟨(x, v), hg', hf'⟩ := dif_neg hf
  rw [e]
  let b₀ := Module.Free.chooseBasis k (germSpace colourObj ε F col x v)
  obtain ⟨b', ⟨hb₁, hb₂⟩, hδ⟩ :=
    TensorCat.Shadow.exists_dual_multiplicityPairing colourObj k twistIso b₀
  have hind : LinearIndependent k b' := by
    refine Fintype.linearIndependent_iff.2 fun c hc j => ?_
    have h := congrArg (TensorCat.multiplicityPairing k twistIso colourObj (b₀ j)) hc
    simp only [TensorCat.Shadow.multiplicityPairing_eq_pairForm, map_sum, map_smul, map_zero,
      smul_eq_mul] at h
    simp only [← TensorCat.Shadow.multiplicityPairing_eq_pairForm, fun i => (hδ i (b' i)).2 rfl j,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
    exact h
  let B := Module.Basis.mk hind fun f _ => by
    rw [← hb₂ f]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hleg : ∀ i, negLeg (germLeg ε col x v (F.side x v i)) =
      germLeg ε col v x (F.side x v i) :=
    fun i => (germLeg_swap ε col (F.isOrderedFace_side hg' i)).symm
  let p : Fin 3 → E := ![F.side x v 2, F.side x v 1, F.side x v 0]
  have hp : Function.Injective p := fun i j h => by
    have := (F.side_spec x v hg').1
    fin_cases i <;> fin_cases j <;> simp_all [p, this.eq_iff]
  have hrange : Set.range (F.side v x) = Set.range p := by
    have : Set.range p = Set.range (F.side x v) := Set.ext fun y =>
      ⟨fun ⟨i, hi⟩ => by fin_cases i <;> exact ⟨_, hi⟩, fun ⟨i, hi⟩ => by
        fin_cases i
        exacts [⟨2, hi⟩, ⟨1, hi⟩, ⟨0, hi⟩]⟩
    rw [this]
    exact (range_side_swap F hg).antisymm (range_side_swap F hg')
  let cast : multiplicitySpace colourObj _ _ _ ≃ₗ[k]
      multiplicitySpace colourObj (germLeg ε col v x (p 0)) (germLeg ε col v x (p 1))
        (germLeg ε col v x (p 2)) :=
    Linear.homCongr k (Iso.refl (𝟙_ C)) (eqToIso (congrArg₂ (fun A B => A ⊗ B)
      (congrArg (legObj colourObj) (hleg 2))
      (congrArg₂ (fun A B => A ⊗ B) (congrArg (legObj colourObj) (hleg 1))
        (congrArg (legObj colourObj) (hleg 0)))))
  refine ⟨(B.map cast).map
    (relistEquiv hθ htw hr (germLeg ε col v x) hp (F.side_spec v x hg).1 hrange), fun s => ?_⟩
  rw [germVector, dif_neg fun c => hf c.2, dif_pos ⟨hg', hf'⟩,
    dualGermVector_eq colourObj k twistIso b₀ _ (hδ _)]
  dsimp only
  erw [recast_eq colourObj _ (hleg 2) (hleg 1) (hleg 0)]
  simp only [Module.Basis.map_apply, B, Module.Basis.mk_apply]
  refine congrArg (relist k colourObj r (germLeg ε col v x) p (F.side v x)) ?_
  simp [cast, Linear.homCongr]
  rfl

/-- The basis at a germ. -/
def germBasis (col : Finset E → SimpleClass C) (g : Germ T) :
    Module.Basis (EdgeIndex ε F k col (germEdge F g)) k
      (germSpace colourObj ε F col g.1.1 g.1.2) :=
  (exists_germBasis ε F hθ htw hr col g).choose

open Classical in
theorem germBasis_apply (col : Finset E → SimpleClass C) (g : Germ T)
    (s : EdgeStates k colourObj ε F col) :
    germBasis ε F hθ htw hr col g (s (germEdge F g)) =
      germVector k twistIso colourObj r ε F col s g.1.1 g.1.2 :=
  (exists_germBasis ε F hθ htw hr col g).choose_spec s

/-- **The basis at a step**: that of the germ, in the listing there. -/
def stepBasis (col : Finset E → SimpleClass C) (g : Germ T) (j : ℕ)
    (hj : j ≤ (germSteps ε F g.1.1 g.1.2).length) :
    Module.Basis (EdgeIndex ε F k col (germEdge F g)) k
      (multiplicitySpace colourObj (germLeg ε col g.1.1 g.1.2 (stepListing ε F g j 0))
        (germLeg ε col g.1.1 g.1.2 (stepListing ε F g j 1))
        (germLeg ε col g.1.1 g.1.2 (stepListing ε F g j 2))) :=
  (germBasis ε F hθ htw hr col g).map
    (relistEquiv hθ htw hr _ (F.side_spec _ _ g.2).1 (injective_stepListing ε F g hj)
      (range_stepListing ε F g hj))

theorem stepBasis_apply (col : Finset E → SimpleClass C) (g : Germ T) (j : ℕ)
    (hj : j ≤ (germSteps ε F g.1.1 g.1.2).length) (i) :
    stepBasis ε F hθ htw hr col g j hj i =
      relist k colourObj r (germLeg ε col g.1.1 g.1.2) (F.side g.1.1 g.1.2)
        (stepListing ε F g j) (germBasis ε F hθ htw hr col g i) :=
  rfl

end Canon.ShadowRow

end
