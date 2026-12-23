import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.OpenCoverColimit
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.ColimitEdge

/-!
# Comparing two colimits over one index category

Two diagrams in an ordered set, one below the other, with colimits under a map to a quasicategory:
if the map inverts every inequality between corresponding values then it inverts the inequality
between the colimits.  For a family of open subsets covering a surface this compares the value at
an open subset with the value at the surface, member by member.

## Main results

* `SSet.isEquivalenceEdge_of_coneChain`
* `FactorizationHomology.Bridge.HasDiscDescent.isEquivalenceEdge_of_cover`

See more: Lurie, *Higher topos theory*, Section 1.2.13.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits TopologicalSpace
open CartesianMonoidalCategory (fst snd lift)

universe u w

noncomputable section

namespace SSet

variable {T : Type w} [Category.{w} T] {X : Type w} [Preorder X]

/-- The edge of an inequality in an ordered set. -/
abbrev elementEdge {a b : X} (h : a ≤ b) : Edge (elementVertex a) (elementVertex b) :=
  nerve.edgeMk (homOfLE h)

variable (f g : T ⥤ X) {x y : X} (hx : ∀ t, f.obj t ≤ x) (hy : ∀ t, g.obj t ≤ y)
  (hfg : ∀ t, f.obj t ≤ g.obj t) (hxy : x ≤ y)

/-- The square of two diagrams, one below the other, and the elements above them. -/
def coneChainSquare : (CategoryTheory.nerve T ⊗ Δ[1]) ⊗ Δ[1] ⟶ CategoryTheory.nerve X where
  app _ := ↾fun p ↦ Monotone.functor
    (f := fun i ↦ if (stdSimplex.objEquiv p.2).toOrderHom i = 0 then
      (if (stdSimplex.objEquiv p.1.2).toOrderHom i = 0 then f.obj (p.1.1.obj i) else x) else
      (if (stdSimplex.objEquiv p.1.2).toOrderHom i = 0 then g.obj (p.1.1.obj i) else y))
    fun i j h ↦ by
      have hi := (stdSimplex.objEquiv p.2).toOrderHom.monotone h
      have hj := (stdSimplex.objEquiv p.1.2).toOrderHom.monotone h
      have hf : f.obj (p.1.1.obj i) ≤ f.obj (p.1.1.obj j) :=
        (f.map (p.1.1.map (homOfLE h))).le
      have hg : g.obj (p.1.1.obj i) ≤ g.obj (p.1.1.obj j) :=
        (g.map (p.1.1.map (homOfLE h))).le
      beta_reduce
      generalize (stdSimplex.objEquiv p.2).toOrderHom i = a at hi ⊢
      generalize (stdSimplex.objEquiv p.2).toOrderHom j = a' at hi ⊢
      generalize (stdSimplex.objEquiv p.1.2).toOrderHom i = b at hj ⊢
      generalize (stdSimplex.objEquiv p.1.2).toOrderHom j = b' at hj ⊢
      fin_cases a <;> fin_cases a' <;> fin_cases b <;> fin_cases b' <;>
        first
          | exact absurd hi (by decide)
          | exact absurd hj (by decide)
          | exact hf
          | exact hg
          | exact le_rfl
          | exact hx _
          | exact hy _
          | exact hxy
          | exact (hfg _).trans hg
          | exact (hfg _).trans (hy _)
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ chain_ext fun _ ↦ rfl

include hfg in
/-- If a map to a quasicategory inverts the inequalities between the values of two diagrams with
colimits, it inverts the inequality between the colimits. -/
theorem isEquivalenceEdge_of_coneChain {Y : SSet.{w}} [Quasicategory Y]
    (Φ : CategoryTheory.nerve X ⟶ Y)
    (hf : IsColimitCylinder (coneChain f x hx ≫ Φ) (Φ.app _ (elementVertex x)))
    (hg : IsColimitCylinder (coneChain g y hy ≫ Φ) (Φ.app _ (elementVertex y)))
    (hinv : ∀ t, IsEquivalenceEdge_o ((elementEdge (hfg t)).map Φ)) :
    IsEquivalenceEdge_o ((elementEdge hxy).map Φ) := by
  let L : Homotopy (coneChain f x hx ≫ Φ) (coneChain g y hy ≫ Φ) :=
    Homotopy.ofCylinder (coneChainSquare (f := f) (g := g) hx hy hfg hxy ≫ Φ)
      (by rw [← Category.assoc]; congr 1)
      (by rw [← Category.assoc]; congr 1)
  refine hf.isEquivalenceEdge_of_start hg L (fun t ↦ ?_) _ ?_
  · refine isEquivalenceEdge_of_edge_eq (congrArg (Φ.app _) (chain_ext fun i ↦ ?_))
      (hinv (t.obj 0))
    fin_cases i <;> rfl
  · show ι₁ ▷ Δ[1] ≫ coneChainSquare (f := f) (g := g) hx hy hfg hxy ≫ Φ =
      snd _ _ ≫ yonedaEquiv.symm (Φ.app _ (elementEdge hxy).edge)
    rw [← yonedaEquiv_symm_comp, ← Category.assoc, ← Category.assoc]
    congr 1
    exact SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun p ↦ chain_ext fun i ↦ by
      show (if (stdSimplex.objEquiv p.2).toOrderHom i = 0 then x else y) =
        (ComposableArrows.mk₁ (homOfLE hxy)).obj ((stdSimplex.objEquiv p.2).toOrderHom i)
      generalize (stdSimplex.objEquiv p.2).toOrderHom i = a
      fin_cases a <;> rfl

end SSet

namespace FactorizationHomology.Bridge

open SSet

variable {s : Bool} {Y : SSet.{u + 1}} [Quasicategory Y]
  {G : (InfinityCat.underlying (Mfld2Op.{u} s).2 : SSet.{u + 1}) ⟶ Y}
  {M : Surface.{u} s} {P : Opens M → Prop} {pts : Set M}

/-- If a diagram of open subsets has the value at `a` as colimit and the traces on an open subset
`W₀` of `a` of its members are carried to invertible edges, the inclusion of `W₀` in `a` is. -/
theorem HasDiscDescent.isEquivalenceEdge_of_cover (h : HasDiscDescent G M P pts)
    {T : Type (u + 1)} [Category.{u + 1} T] (W : T → Opens M)
    (hW : ∀ {t t'}, (t ⟶ t') → W t ≤ W t') (a : M.OpensOver)
    (hle : ∀ t, ((ULift.up (W t) : ULift.{u + 1} (Opens M)) : M.OpensOver) ≤ a)
    (hcover : ∀ S : Set M, S.Finite → S ⊆ pts →
      (∀ x ∈ S, ∀ U : Opens M, a = (ULift.up U : ULift.{u + 1} (Opens M)) → x ∈ U) →
      ∃ t, S ⊆ W t)
    (hcontr : ∀ V : Opens M, P V → (∃ t, V ≤ W t) → Canon.IsWeakEquivalence (terminal.from
      (CategoryTheory.nerve (ObjectProperty.FullSubcategory fun t : T ↦ V ≤ W t))))
    (W₀ : Opens M) (hW₀ : ((ULift.up W₀ : ULift.{u + 1} (Opens M)) : M.OpensOver) ≤ a)
    (hinv : ∀ t, IsEquivalenceEdge_o ((elementEdge (X := M.OpensOver)
      (a := (ULift.up (W t ⊓ W₀) : ULift.{u + 1} (Opens M)))
      (b := (ULift.up (W t) : ULift.{u + 1} (Opens M)))
      (WithTop.coe_le_coe.2 (inf_le_left : W t ⊓ W₀ ≤ W t))).map (opensValues G M))) :
    IsEquivalenceEdge_o ((elementEdge hW₀).map (opensValues G M)) := by
  have h₁ : ∀ t, ((ULift.up (W t ⊓ W₀) : ULift.{u + 1} (Opens M)) : M.OpensOver) ≤
      (ULift.up (W t) : ULift.{u + 1} (Opens M)) := fun t ↦
    WithTop.coe_le_coe.2 (inf_le_left : W t ⊓ W₀ ≤ W t)
  have h₂ : ∀ t, ((ULift.up (W t ⊓ W₀) : ULift.{u + 1} (Opens M)) : M.OpensOver) ≤
      (ULift.up W₀ : ULift.{u + 1} (Opens M)) := fun t ↦
    WithTop.coe_le_coe.2 (inf_le_right : W t ⊓ W₀ ≤ W₀)
  refine isEquivalenceEdge_of_coneChain (T := T) _ _ h₂ hle h₁ hW₀
    (opensValues G M) (h.isColimitCylinder_cover (fun t ↦ W t ⊓ W₀)
      (fun b ↦ inf_le_inf_right _ (hW b)) _ h₂ (fun S hS hpts hmem ↦ ?_) fun V hV hex ↦ ?_)
    (h.isColimitCylinder_cover W hW a hle hcover hcontr) hinv
  · obtain ⟨t, ht⟩ := hcover S hS hpts fun x hx U e ↦
      ((WithTop.coe_le_coe (α := ULift.{u + 1} (Opens M)) (a := ULift.up U) (b := ULift.up W₀)).1
        (hW₀.trans e.le) : W₀ ≤ U) (hmem x hx W₀ rfl)
    exact ⟨t, fun x hx ↦ ⟨ht hx, hmem x hx W₀ rfl⟩⟩
  · obtain ⟨t₀, ht₀⟩ := hex
    have e : (fun t : T ↦ V ≤ W t ⊓ W₀) = fun t ↦ V ≤ W t := funext fun t ↦ propext
      ⟨fun hv ↦ hv.trans inf_le_left, fun hv ↦ le_inf hv (ht₀.trans inf_le_right)⟩
    rw [e]
    exact hcontr V hV ⟨t₀, ht₀.trans inf_le_left⟩

end FactorizationHomology.Bridge

end
