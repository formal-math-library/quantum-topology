/-
The vectors of the colourings of a filling are multilinear in the colours of the coupons.
-/
import Canon.DGGPR.Proofs.LawsHold.Support
import Canon.DGGPR.Proofs.Operations.Gluing
import Canon.Homfly.GraphBasis.Proofs.Spanning.CouponClosedValue
import Canon.Homfly.GraphBasis.Proofs.SpineVectors
import Canon.Lemmas.SkeinStructure.Interface.UniversalConstruction
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Multilinearity of the vectors of fillings

Gluing commutes with the change of the colour of a coupon.  So a functor of the universal
construction with the closed values gives vectors of fillings that are linear in the colour of
every coupon.

## Main results

* `SkeinStructure.GraphBasis.exists_isGluing_updateVertex`: gluing and the change of a colour.
* `SkeinStructure.GraphBasis.exists_multilinearMap_fillingVector`: the multilinear maps of a
  filling.
-/

open CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning RibbonGraphB Set Function TensorCat
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace SkeinStructure.GraphBasis

section Gluing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' S'' : DecoratedSurface C} {M : DecoratedCobordism S S'} {N : DecoratedCobordism S' S''}
  {X : DecoratedCobordism S S''}

/-- **Gluing commutes with the change of the colour of a coupon.** -/
theorem exists_isGluing_updateVertex (h : M.IsGluing N X) (v : Fin M.graph.diagram.graph.coupons) :
    ∃ (c : Fin X.graph.diagram.graph.coupons)
      (e : X.graph.diagram.graph.baseColour X.graph.diagram.colouring.ribbon c false =
        M.graph.diagram.graph.baseColour M.graph.diagram.colouring.ribbon v false)
      (e' : M.graph.diagram.graph.baseColour M.graph.diagram.colouring.ribbon v true =
        X.graph.diagram.graph.baseColour X.graph.diagram.colouring.ribbon c true),
      ∀ x, (updateVertex M v x).IsGluing N (updateVertex X c (eqToHom e ≫ x ≫ eqToHom e')) := by
  obtain ⟨j₁, j₂, hg, hsupp, hf₁, hf₂, hw⟩ := h
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare :=
    ⟨left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩
  have hneM : M.graph.nhd.Nonempty := ⟨_, plaque_mem_nhd M v h0⟩
  set w : unitSquare → M.toBordismB.carrier :=
    M.graph.chart hneM ∘ unitSquare.domRestrict (M.graph.diagram.plaque v)
  have hwM : (w, Arrow.mk (M.graph.diagram.colouring.coupon v)) ∈ M.graph.figure.2 :=
    (M.graph.mem_figure_snd_iff _).2
      ⟨hneM, _, mem_range_self v, rfl, IsSameCoupon.refl _⟩
  have hX : (j₁ ∘ w, Arrow.mk (M.graph.diagram.colouring.coupon v)) ∈ X.graph.figure.2 := by
    rw [hf₂]
    exact Or.inl ⟨_, hwM, rfl⟩
  obtain ⟨hneX, _, ⟨c, rfl⟩, hcol, hsame⟩ := (X.graph.mem_figure_snd_iff _).1 hX
  refine ⟨c, (congrArg (fun a : Arrow C => a.left) hcol).symm,
    congrArg (fun a : Arrow C => a.right) hcol, fun x => ?_⟩
  have hA : ∀ {P Q P' Q' : C} (h : P' = P) (h' : Q = Q') (f : P ⟶ Q),
      Arrow.mk (eqToHom h ≫ f ≫ eqToHom h') = Arrow.mk f := by
    intro P Q P' Q' h h' f
    subst h h'
    simp
  have hN : ∀ p ∈ (N.graph.figure.map j₂).2, ¬ IsSameCoupon (j₁ ∘ w) p.1 := by
    rintro _ ⟨p, -, rfl⟩ ⟨ρ, hρ, -⟩
    obtain ⟨y, hy, -⟩ := (hg.eq_iff _ _).1 (hρ ⟨_, h0⟩).symm
    exact M.graph.chart_ne_outEnd hneM (plaque_mem_nhd M v (ρ ⟨_, h0⟩).2) y hy
  refine ⟨j₁, j₂, hg, hsupp, ?_, ?_, hw⟩
  · rw [figure_updateVertex M v x hneM, figure_updateVertex X c _ hneX]
    exact hf₁
  · rw [figure_updateVertex M v x hneM, figure_updateVertex X c _ hneX, hA]
    show setSquareColour X.graph.figure.2 _ _ =
      (fun p => (j₁ ∘ p.1, p.2)) '' setSquareColour M.graph.figure.2 w _ ∪ _
    rw [setSquareColour_congr _ hsame, hf₂]
    have hinj := hg.injective_left
    have hsame' : ∀ u : unitSquare → M.toBordismB.carrier,
        IsSameCoupon (j₁ ∘ w) (j₁ ∘ u) ↔ IsSameCoupon w u := fun u =>
      ⟨fun ⟨ρ, hρ, hb⟩ => ⟨ρ, fun q => hinj (hρ q), hb⟩, fun h => h.comp_left _⟩
    refine Set.ext fun p => ⟨?_, ?_⟩
    · rintro (⟨⟨q, hq, rfl⟩ | hp, hn⟩ | ⟨hs, ha⟩)
      · exact Or.inl ⟨q, Or.inl ⟨hq, fun h => hn ((hsame' _).2 h)⟩, rfl⟩
      · exact Or.inr hp
      · obtain ⟨ρ, hρ, hb⟩ := hs
        exact Or.inl ⟨(w ∘ ρ, p.2), Or.inr ⟨⟨ρ, fun _ => rfl, hb⟩, ha⟩,
          Prod.ext (funext fun q => (hρ q).symm) rfl⟩
    · rintro (⟨q, ⟨hq, hn⟩ | ⟨hs, ha⟩, rfl⟩ | hp)
      · exact Or.inl ⟨Or.inl ⟨q, hq, rfl⟩, fun h => hn ((hsame' _).1 h)⟩
      · exact Or.inr ⟨hs.comp_left _, ha⟩
      · exact Or.inl ⟨Or.inr hp, hN p hp⟩

end Gluing

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}
  {obj : DecoratedSurface C → ModuleCat.{v} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {u : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty}
  (hfun : IsGraphFunctor obj map μ u)
  (huniv : ReshetikhinTuraev.IsUniversalConstruction k (fun X => u.inv.hom ((u.hom ≫ map X).hom (1 : k))) obj map u)
  (hval : ∀ X : Closed C, u.hom ≫ map X ≫ u.inv =
    closedValue k θ D X • 𝟙 (𝟙_ (ModuleCat.{v} k)))
  (hmod : IsModular k θ) (hS : ∀ X : C, Simple X → IsSimpleObject k X)
  (hD : D ^ 2 = premodularDim k θ) (huniq : HasUniqueInvariant k θ D)
  {S : DecoratedSurface C}

include hfun huniv hval hmod hS hD huniq

/-- The vector of a filling is linear in the colour of a coupon. -/
theorem isLinearMap_fillingVector_updateVertex
    (M : DecoratedCobordism DecoratedSurface.empty S) (v : Fin M.graph.diagram.graph.coupons) :
    IsLinearMap k fun x => fillingVector map u (updateVertex M v x) := by
  have key : ∀ N, ∃ g : CouponSpace M.graph.diagram v → k, IsLinearMap k g ∧
      ∀ x, (map N).hom (fillingVector map u (updateVertex M v x)) = g x • u.hom.hom 1 := by
    intro N
    obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isGluing M N
    obtain ⟨c, e, e', hc⟩ := exists_isGluing_updateVertex hX v
    obtain ⟨hadd, hsmul⟩ :=
      isLinearMap_closedValue_updateVertex (θ := θ) (D := D) hmod hS hD huniq X c
    refine ⟨fun x => closedValue k θ D (updateVertex X c (eqToHom e ≫ x ≫ eqToHom e')), ?_,
      fun x => ?_⟩
    · constructor <;> intros <;> simp [hadd, hsmul, Preadditive.add_comp, Preadditive.comp_add]
    have h1 : u.hom ≫ map (updateVertex X c (eqToHom e ≫ x ≫ eqToHom e')) =
        closedValue k θ D (updateVertex X c (eqToHom e ≫ x ≫ eqToHom e')) • u.hom := by
      have h2 := congrArg (· ≫ u.hom) (hval (updateVertex X c (eqToHom e ≫ x ≫ eqToHom e')))
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Linear.smul_comp,
        Category.id_comp] at h2
      exact h2
    rw [hfun.map_comp _ _ _ (hc x)] at h1
    exact congrArg (fun f : 𝟙_ (ModuleCat.{v} k) ⟶ obj DecoratedSurface.empty => f.hom (1 : k)) h1
  constructor
  · intro x y
    refine sub_eq_zero.1 (IsUniversalConstruction.separates huniv _ fun N => ?_)
    obtain ⟨g, hg, hgv⟩ := key N
    rw [map_sub, map_add, hgv, hgv, hgv, hg.map_add, add_smul, sub_self]
  · intro a x
    refine sub_eq_zero.1 (IsUniversalConstruction.separates huniv _ fun N => ?_)
    obtain ⟨g, hg, hgv⟩ := key N
    rw [map_sub, map_smul, hgv, hgv, hg.map_smul, smul_assoc, sub_self]

/-- **The vectors of the colourings of a filling are multilinear in the colours of the coupons.** -/
theorem exists_multilinearMap_fillingVector {ι : Type*} (V : ι → C)
    (M : DecoratedCobordism DecoratedSurface.empty S) (c : M.edgeColourings V) :
    ∃ Φ : MultilinearMap k (vertexSpace V M c) (obj S),
      ∀ f, Φ f = fillingVector map u (M.recolour ⟨fun r => V (c.1 r), f⟩
          (eq_of_mem_edgeColourings c.2)) := by
  refine ⟨{
    toFun := fun f => fillingVector map u (M.recolour ⟨fun r => V (c.1 r), f⟩
        (eq_of_mem_edgeColourings c.2))
    map_update_add' := ?_
    map_update_smul' := ?_ }, fun _ => rfl⟩
  all_goals
    intro inst f v
    obtain rfl : inst = instDecidableEqFin _ := Subsingleton.elim _ _
    have h := isLinearMap_fillingVector_updateVertex hfun huniv hval hmod hS hD huniq
      (M.recolour ⟨fun r => V (c.1 r), f⟩ (eq_of_mem_edgeColourings c.2)) v
  · exact fun x y => h.map_add x y
  · exact fun a x => h.map_smul a x

end SkeinStructure.GraphBasis

end
