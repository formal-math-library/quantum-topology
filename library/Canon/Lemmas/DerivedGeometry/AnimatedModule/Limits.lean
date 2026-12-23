import Canon.DerivedGeometry.AnimatedModule
import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.ZeroPair
import Canon.Lemmas.FurtherTheory.AnimatedColimits.Limits
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement

/-!
# Limits of animated modules

Animated modules are the functors to spaces, on pairs of a polynomial algebra and a free module,
that preserve finite products.  So their small limits are formed value by value.  The algebra of an
animated module is given by some of these values, so passing to it preserves them.

## Main results

* `DerivedGeometry.exists_isFinalCone_animatedModules`: limits are formed value by value.
* `DerivedGeometry.hasSmallLimits_animatedModules`: animated modules have small limits.
* `DerivedGeometry.preservesSmallLimits_algebraAndValue`: the algebra and the values preserve them.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet InfinityCat
  InfinityCat.DiscreteDiagram FoundationalLemmas.SigmaInfinity

noncomputable section

namespace InfinityCat

/-- Classes of edges of a product compose if their components do. -/
theorem homotopyHom_comp_of_components {S C : SSet.{u}} [Quasicategory S] [Quasicategory C]
    {x y z : (S ⊗ C) _⦋0⦌} {a : Edge x y} {b : Edge y z} {c : Edge x z}
    (h₁ : homotopyHom (a.map (fst S C)) ≫ homotopyHom (b.map (fst S C)) =
      homotopyHom (c.map (fst S C)))
    (h₂ : homotopyHom (a.map (snd S C)) ≫ homotopyHom (b.map (snd S C)) =
      homotopyHom (c.map (snd S C))) : homotopyHom a ≫ homotopyHom b = homotopyHom c := by
  have := quasicategory_tensorObj S C
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff _ _ _).2 h₁
  obtain ⟨s'⟩ := (TwoCells.nonempty_compStruct_iff _ _ _).2 h₂
  exact (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨Edge.CompStruct.mk (X := S ⊗ C)
    (s.simplex, s'.simplex) (Prod.ext s.d₂ s'.d₂) (Prod.ext s.d₀ s'.d₀) (Prod.ext s.d₁ s'.d₁)⟩

/-- A cone of a product is final if its components are. -/
theorem IsFinalCone.of_components {L C S : SSet.{u}} {h : L ⊗ Δ[1] ⟶ S ⊗ C} {x : (S ⊗ C) _⦋0⦌}
    (h₁ : IsFinalCone (h ≫ fst S C) ((fst S C).app _ x))
    (h₂ : IsFinalCone (h ≫ snd S C) ((snd S C).app _ x)) : IsFinalCone h x := by
  intro n G e g₀ g₁ hG he
  obtain ⟨F, w, f, hw, f₀, f₁⟩ := h₁ n (G ≫ fst S C) (e ≫ fst S C)
    (by rw [← Category.assoc, g₀, Category.assoc]) (by simp only [← Category.assoc, g₁])
    (by rw [← Category.assoc, hG]) (congrArg ((fst S C).app _) he)
  obtain ⟨F', w', f', hw', f₀', f₁'⟩ := h₂ n (G ≫ snd S C) (e ≫ snd S C)
    (by rw [← Category.assoc, g₀, Category.assoc]) (by simp only [← Category.assoc, g₁])
    (by rw [← Category.assoc, hG]) (congrArg ((snd S C).app _) he)
  refine ⟨lift F F', lift w w', ?_, ?_, ?_, ?_⟩
  · rw [comp_lift, f, f', ← comp_lift, lift_fst_snd, Category.comp_id]
  · rw [comp_lift, hw, hw', ← comp_lift, lift_fst_snd, Category.comp_id]
  · rw [comp_lift, comp_lift, f₀, f₀']
  · rw [comp_lift, f₁, f₁', ← comp_lift, ← comp_lift, ← comp_lift, lift_fst_snd, Category.comp_id]

end InfinityCat

namespace DerivedGeometry

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

variable {k : Type u} [CommRing k]

/-- Small diagrams of animated modules have final cones, which are final value by value. -/
theorem exists_isFinalCone_animatedModules {L : SSet.{u + 1}} (hL : ∀ n, Small.{u} (L.obj n))
    (p : L ⟶ animatedModules k) :
    ∃ (c : L ⊗ Δ[1] ⟶ animatedModules k) (y : (animatedModules k) _⦋0⦌),
      ι₁ ≫ c = p ∧ ι₀ ≫ c = SSet.const y ∧ IsFinalCone c y ∧
        ∀ i, IsFinalCone ((c ≫ animatedModules.ι k) ≫ SSet.evalAt _ i)
          ((SSet.evalAt _ i).app _ ((animatedModules.ι k).app _ y)) := by
  have hC := fun {L : SSet.{u + 1}} (hL : ∀ n, Small.{u} (L.obj n)) =>
    FurtherTheory.AnimatedColimits.exists_isFinalCone_spaces hL
  obtain ⟨h, x, h₁, h₀, hh, hv⟩ := exists_isFinalCone_evalAt (p ≫ animatedModules.ι k) (hC hL)
  have hp : ∀ l, IsProductPreservingModule k (SSet.homOfVertex ((ι₁ ≫ h).app _ l)) := fun l => by
    rw [h₁]
    exact (vertex_mem_fullSubcomplex_iff _).1 (p.app _ l).2
  have hx : IsProductPreservingModule k (SSet.homOfVertex x) := by
    refine ⟨(takesToPoint_iff_isHomotopyProduct _ _).2 ?_, fun P Q =>
      (takesToProduct_iff_isHomotopyProduct _ _ _).2 (isHomotopyProduct_map_of_isFinalCone
        (hC fun _ => inferInstanceAs (Small.{u} (ULift.{u + 1} Bool))) h₀ hv
        (pairEdge (PolynomialModuleCat.inl P Q) (PolynomialModuleCat.inr P Q)) fun l =>
          (takesToProduct_iff_isHomotopyProduct _ _ _).1 ((hp l).2 P Q))⟩
    let e : ∀ s : PEmpty.{u + 2}, SSet.Edge (opVertex (⟨⟨0⟩, 0⟩ : PolynomialModuleCat k))
      (PEmpty.elim s) := fun s => s.elim
    exact (isHomotopyProduct_map_of_isFinalCone
      (hC fun _ => inferInstanceAs (Small.{u} PEmpty)) h₀ hv e fun l =>
        ((takesToPoint_iff_isHomotopyProduct _ _).1 (hp l).1).congr rfl (fun s => s.elim)
          fun s => s.elim).congr rfl (fun s => s.elim) fun s => s.elim
  have hi := SSet.isFullInclusion_infinityCat_fullSubcomplex
    {F : ((ihom (opIndex (PolynomialModuleCat k))).obj SSet.infinityCategoryOfSpaces.{u}) _⦋0⦌ |
      IsProductPreservingModule k (SSet.homOfVertex F)}
  obtain ⟨g, rfl, hg₁, hg₀⟩ := exists_lift_cone hi (i := animatedModules.ι k)
    (x := ⟨x, (vertex_mem_fullSubcomplex_iff x).2 hx⟩) h₁ h₀
  exact ⟨g, _, hg₁, hg₀, IsFinalCone.of_isFullInclusion hi (i := animatedModules.ι k) hh, hv⟩

/-- Animated modules have small limits. -/
theorem hasSmallLimits_animatedModules : HasSmallLimits.{u} (animatedModules k) :=
  hasSmallLimits_of_isFinalCone fun _ hL p => by
    obtain ⟨c, y, c₁, c₀, hc, -⟩ := exists_isFinalCone_animatedModules hL p
    exact ⟨c, y, c₁, c₀, hc⟩

variable (k) in
/-- The algebra of an animated module and its value at a pair keep small limits. -/
theorem preservesSmallLimits_algebraAndValue (i : (opIndex (PolynomialModuleCat k)) _⦋0⦌) :
    InfinityCat.PreservesSmallLimits.{u} (lift (animatedModules.toAlgebra k)
      (animatedModules.ι k ≫ SSet.evalAt SSet.infinityCategoryOfSpaces.{u} i)) := by
  have := quasicategory_tensorObj (animatedAlgebras k) SSet.infinityCategoryOfSpaces.{u}
  refine preservesSmallLimits_of_isFinalCone fun L hL p => ?_
  obtain ⟨c, y, c₁, c₀, hc, hv⟩ := exists_isFinalCone_animatedModules hL p
  refine ⟨c, y, c₁, c₀, hc, .of_components ?_ ?_⟩
  · rw [Category.assoc, lift_fst]
    refine IsFinalCone.of_isFullInclusion (SSet.isFullInclusion_infinityCat_fullSubcomplex _)
      (i := animatedAlgebras.ι k) (isFinalCone_of_evalAt fun R => ?_)
    have e : animatedModules.ι k ≫ SSet.evalAt _
        ((opIndexMap (PolynomialModuleCat.zeroModule k)).app _ R) =
          animatedModules.toAlgebra k ≫ animatedAlgebras.ι k ≫ SSet.evalAt _ R := by
      rw [← SSet.pre_app_comp_evalAt, ← Category.assoc, ← Cotangent.toAlgebra_ι, Category.assoc]
    exact cast (congrArg₂ IsFinalCone ((Category.assoc _ _ _).trans ((congrArg (c ≫ ·) e).trans
      (by simp only [Category.assoc]))) (congrArg (fun φ => φ.app _ y) e)) (hv _)
  · rw [Category.assoc, lift_snd, ← Category.assoc]
    exact hv i

end DerivedGeometry
