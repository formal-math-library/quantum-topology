/-
Linear functors on modules over a commutative ring that preserve colimits are determined by their
value at the ring.
-/
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# The ring generates its modules

Every module is a quotient of a coproduct of copies of the ring, and the kernel again is. So, for
linear functors `G`, `G'` on modules over a commutative ring, the first preserving colimits, the
transformations `G ⟶ G'` are the morphisms between the values at the ring.

## Main results

* `FactorizationHomology.Bridge.natTrans_ext_of_app_ring`: a transformation is determined there.
* `FactorizationHomology.Bridge.exists_natTrans_app_ring`: every morphism there extends.
-/

universe u w

open CategoryTheory CategoryTheory.Limits

noncomputable section

namespace FactorizationHomology.Bridge

variable {k : Type u} [CommRing k]

/-- The morphism from the ring with a given value at `1`. -/
abbrev ringPoint (V : ModuleCat.{u} k) (x : V) : ModuleCat.of k k ⟶ V :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton k V x)

theorem ringPoint_comp {V W : ModuleCat.{u} k} (x : V) (φ : V ⟶ W) :
    ringPoint V x ≫ φ = ringPoint W (φ.hom x) := by
  ext
  simp

theorem ringPoint_hom_one {V : ModuleCat.{u} k} (φ : ModuleCat.of k k ⟶ V) :
    ringPoint V (φ.hom (1 : k)) = φ := by
  ext
  simp

/-- All elements at once, from the coproduct of as many copies of the ring. -/
def pointsCover (V : ModuleCat.{u} k) : (∐ fun _ : V => ModuleCat.of k k) ⟶ V :=
  Sigma.desc fun x => ringPoint V x

instance (V : ModuleCat.{u} k) : Epi (pointsCover V) :=
  (ModuleCat.epi_iff_surjective _).2 fun x => ⟨(Sigma.ι (fun _ : V => ModuleCat.of k k) x).hom
    (1 : k), by
      rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, pointsCover, Sigma.ι_desc]
      simp⟩

variable {D : Type w} [Category.{u} D]

/-- Morphisms out of the image of a module under a functor that preserves colimits agree when
they agree after the images of all points. -/
theorem hom_ext_of_ringPoint (G : ModuleCat.{u} k ⥤ D) [PreservesColimitsOfSize.{u, u} G]
    {V : ModuleCat.{u} k} {X : D} {f g : G.obj V ⟶ X}
    (h : ∀ x : V, G.map (ringPoint V x) ≫ f = G.map (ringPoint V x) ≫ g) : f = g := by
  have := preservesColimitsOfSize_shrink.{0, u, 0, u} G
  have := G.map_epi (pointsCover V)
  rw [← cancel_epi (G.map (pointsCover V))]
  refine Cofan.IsColimit.hom_ext (isColimitCofanMkObjOfIsColimit G _ _
    (coproductIsCoproduct fun _ : V => ModuleCat.of k k)) _ _ fun x => ?_
  change G.map (Sigma.ι _ x) ≫ G.map _ ≫ f = G.map (Sigma.ι _ x) ≫ G.map _ ≫ g
  rw [← G.map_comp_assoc, ← G.map_comp_assoc, pointsCover, Sigma.ι_desc]
  exact h x

/-- A transformation out of a functor that preserves colimits is determined at the ring. -/
theorem natTrans_ext_of_app_ring {G G' : ModuleCat.{u} k ⥤ D}
    [PreservesColimitsOfSize.{u, u} G] {α β : G ⟶ G'}
    (h : α.app (ModuleCat.of k k) = β.app (ModuleCat.of k k)) : α = β := by
  ext V
  refine hom_ext_of_ringPoint G fun x => ?_
  rw [α.naturality, β.naturality, h]

variable [Preadditive D] [Linear k D] (G G' : ModuleCat.{u} k ⥤ D) [G.Additive] [G.Linear k]
  [G'.Additive] [G'.Linear k] [PreservesColimitsOfSize.{u, u} G]

/-- A morphism between the values at the ring extends to one at every module. -/
theorem exists_app_ringPoint (f : G.obj (ModuleCat.of k k) ⟶ G'.obj (ModuleCat.of k k))
    (V : ModuleCat.{u} k) :
    ∃ a : G.obj V ⟶ G'.obj V, ∀ x : V, G.map (ringPoint V x) ≫ a = f ≫ G'.map (ringPoint V x) := by
  have := preservesColimitsOfSize_shrink.{0, u, 0, u} G
  let S : ModuleCat.{u} k := ∐ fun _ : V => ModuleCat.of k k
  let hS := isColimitCofanMkObjOfIsColimit G _ _
    (coproductIsCoproduct fun _ : V => ModuleCat.of k k)
  let g : G.obj S ⟶ G'.obj V := Cofan.IsColimit.desc hS fun x => f ≫ G'.map (ringPoint V x)
  have hι : ∀ x : V, G.map (Sigma.ι (fun _ : V => ModuleCat.of k k) x) ≫ g =
      f ≫ G'.map (ringPoint V x) := fun x => Cofan.IsColimit.fac hS _ x
  let φ : S ⟶ ModuleCat.of k (G.obj (ModuleCat.of k k) ⟶ G'.obj V) := ModuleCat.ofHom
    { toFun := fun y => G.map (ringPoint S y) ≫ g
      map_add' := fun y y' => by
        rw [show ringPoint S (y + y') = ringPoint S y + ringPoint S y' by ext; simp, G.map_add,
          Preadditive.add_comp]
      map_smul' := fun r y => by
        rw [show ringPoint S (r • y) = r • ringPoint S y by ext; simp, G.map_smul,
          Linear.smul_comp, RingHom.id_apply] }
  let ψ : S ⟶ ModuleCat.of k (G.obj (ModuleCat.of k k) ⟶ G'.obj V) := ModuleCat.ofHom
    { toFun := fun y => f ≫ G'.map (ringPoint V ((pointsCover V).hom y))
      map_add' := fun y y' => by
        rw [map_add, show ringPoint V ((pointsCover V).hom y + (pointsCover V).hom y') =
          ringPoint V ((pointsCover V).hom y) + ringPoint V ((pointsCover V).hom y') by
            ext; simp, G'.map_add, Preadditive.comp_add]
      map_smul' := fun r y => by
        rw [map_smul, show ringPoint V (r • (pointsCover V).hom y) =
          r • ringPoint V ((pointsCover V).hom y) by ext; simp, G'.map_smul, Linear.comp_smul,
          RingHom.id_apply] }
  have key : φ = ψ := Sigma.hom_ext _ _ fun x => by
    ext : 1
    refine LinearMap.ext_ring ?_
    change G.map (ringPoint S ((Sigma.ι (fun _ : V => ModuleCat.of k k) x).hom (1 : k))) ≫ g =
      f ≫ G'.map (ringPoint V ((pointsCover V).hom ((Sigma.ι (fun _ : V => ModuleCat.of k k) x).hom (1 : k))))
    rw [ringPoint_hom_one, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, pointsCover,
      Sigma.ι_desc, hι]
    congr 2
    simp
  have h0 : G.map (kernel.ι (pointsCover V)) ≫ g = 0 := by
    refine hom_ext_of_ringPoint G fun y => ?_
    rw [← G.map_comp_assoc, ringPoint_comp, comp_zero]
    refine (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom key) _).trans ?_
    change f ≫ G'.map (ringPoint V ((kernel.ι (pointsCover V) ≫ pointsCover V).hom y)) = 0
    rw [kernel.condition, ← ringPoint_comp, comp_zero, G'.map_zero, comp_zero]
  let hcok := Abelian.epiIsCokernelOfKernel (f := pointsCover V) _ (kernelIsKernel (pointsCover V))
  let hG := isColimitCoforkMapOfIsColimit' G _ hcok
  refine ⟨hG.desc (CokernelCofork.ofπ g h0), fun x => ?_⟩
  rw [show ringPoint V x = Sigma.ι (fun _ : V => ModuleCat.of k k) x ≫ pointsCover V by
    rw [pointsCover, Sigma.ι_desc], G.map_comp, Category.assoc]
  refine (congrArg (_ ≫ ·) (hG.fac _ WalkingParallelPair.one)).trans ((hι x).trans ?_)
  rw [pointsCover, Sigma.ι_desc]

/-- A morphism between the values at the ring extends to a transformation of the functors. -/
theorem exists_natTrans_app_ring (f : G.obj (ModuleCat.of k k) ⟶ G'.obj (ModuleCat.of k k)) :
    ∃ α : G ⟶ G', α.app (ModuleCat.of k k) = f := by
  choose a ha using exists_app_ringPoint G G' f
  refine ⟨{ app := a, naturality := fun V W φ => hom_ext_of_ringPoint G fun x => ?_ }, ?_⟩
  · rw [← G.map_comp_assoc, ringPoint_comp, ha, reassoc_of% (ha V x), ← G'.map_comp,
      ringPoint_comp]
  · have h := ha (ModuleCat.of k k) (1 : k)
    rwa [show ringPoint (ModuleCat.of k k) (1 : k) = 𝟙 _ by ext; simp, G.map_id, G'.map_id,
      Category.id_comp, Category.comp_id] at h

end FactorizationHomology.Bridge

end
