/-
The Turaev–Viro theory on the images of cylinders.
-/
import Canon.DefectTQFT.TuraevViroOrbifold.Proofs.CMP.Assembly
import Canon.Lemmas.DefectTQFT.TuraevViro.Proofs.Existence

/-!
# The Turaev–Viro theory on the images of cylinders

The state sum of a triangulated cylinder over a triangulated surface is a projection.  Its images,
on which bordisms act by their state sums, form a topological quantum field theory, and the
Turaev–Viro theories are the theories isomorphic to it.

## Main results

* `DefectTQFT.exists_range_stateSum_isTuraevViroTQFT`: the theory on the images of cylinders.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped TensorProduct

universe u v₁ u₁

noncomputable section

namespace DefectTQFT

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]
  {N : ℕ} {S : Fin N → {Y : C // IsSimpleObject k Y}}

/-- A theory that is isomorphic to a Turaev–Viro theory by a monoidal natural isomorphism is one. -/
theorem IsTuraevViroTQFT.of_iso {T T' : BordismB.TQFT 2 (ModuleCat.{u} k)}
    (hT : IsTuraevViroTQFT S T) (e : T ≅ T') : IsTuraevViroTQFT S T' := by
  obtain ⟨hC, hd, hS, ι, hinj, hrange, hmap, hunit, hmul⟩ := hT
  let := T.laxBraided
  let := T'.laxBraided
  let n : T'.toFunctor ⟶ T.toFunctor := e.inv.hom.hom
  have hn : NatTrans.IsMonoidal n := e.inv.hom.isMonoidal
  have hbij X : Function.Bijective (n.app X).hom :=
    (Iso.toLinearEquiv ⟨n.app X, e.hom.hom.hom.app X,
      congrArg (fun f : T' ⟶ T' => f.hom.hom.app X) e.inv_hom_id,
      congrArg (fun f : T ⟶ T => f.hom.hom.app X) e.hom_inv_id⟩).bijective
  refine ⟨hC, hd, hS, fun {X} τ => ι τ ∘ₗ (n.app X).hom, fun X τ => (hinj X τ).comp (hbij X).1,
    fun X τ W t hW => ?_, fun X Y W τ₁ τ₂ t y => ?_, fun τ c => ?_,
    fun X Y τ₁ τ₂ τ f₁ f₂ h a b c ha hb y z => ?_⟩
  · rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 (hbij X).2)]
    exact hrange X τ W t hW
  · refine Eq.trans ?_ (hmap X Y W τ₁ τ₂ t _)
    exact congrArg (fun g => ι τ₂ (g.hom y)) (n.naturality (BordismB.Hom.mk W))
  · refine Eq.trans ?_ (hunit τ c)
    exact congrArg (fun g => ι τ (g.hom (1 : k)) c) hn.unit
  · refine Eq.trans ?_ (hmul X Y τ₁ τ₂ τ f₁ f₂ h a b c ha hb _ _)
    exact congrArg (fun g => ι τ (g.hom (y ⊗ₜ[k] z)) c) (hn.tensor X Y)

/-- **The Turaev–Viro theory is the theory of the images of cylinders.**  Let `C` be a finite
semisimple spherical category of non-zero dimension over a field, with one object `S i` of each
simple class.  Every surface has a triangulation `τ X` with a triangulation `A X` of the
cylinder over it.  For each choice of these there is a theory whose space of `X` is the image of the
state sum of `A X`, on which every bordism acts by its state sum, whose unit is the function `1` and
whose products on disjoint unions are the products of functions, and the Turaev–Viro theories are
the theories isomorphic to it. -/
theorem exists_range_stateSum_isTuraevViroTQFT (hC : IsFiniteSemisimpleSpherical k C)
    (hS : ∀ Y : C, IsSimpleObject k Y → ∃! i, Nonempty (Y ≅ (S i : C)))
    (hd : IsAdditiveSpherical.categoryDim k C ≠ 0) :
    (∀ X : BordismB.ClosedOrientedManifold 2, ∃ τ : OrderedTriangulation X,
      Nonempty (BordismTriangulation (BordismB.cylinder X) τ τ)) ∧
    ∀ (τ : ∀ X : BordismB.ClosedOrientedManifold 2, OrderedTriangulation X)
      (A : ∀ X, BordismTriangulation (BordismB.cylinder X) (τ X) (τ X)),
      ∃ T : BordismB.TQFT 2 (ModuleCat.{u} k),
        (∀ T' : BordismB.TQFT 2 (ModuleCat.{u} k), IsTuraevViroTQFT S T' ↔ Nonempty (T ≅ T')) ∧
        ∃ e : ∀ X, T.obj X ≃ₗ[k] LinearMap.range (Matrix.mulVecLin ((A X).stateSum S)),
          (∀ (X Y : BordismB.ClosedOrientedManifold 2) (W : BordismB X Y)
            (t : BordismTriangulation W (τ X) (τ Y)) (y : T.obj X),
            (e Y ((T.map (BordismB.Hom.mk W)).hom y)).1 = (t.stateSum S).mulVec (e X y).1) ∧
          (e (𝟙_ _) ((@ε _ _ _ _ _ _ _ T.laxBraided.toLaxMonoidal).hom 1)).1 = 1 ∧
          ∀ (X Y : BordismB.ClosedOrientedManifold 2) f₁ f₂,
            (τ (X ⊗ Y)).IsSum (τ X) (τ Y) f₁ f₂ → ∀ (y : T.obj X) (z : T.obj Y) a b c,
              Restricts f₁ c a → Restricts f₂ c b →
                (e (X ⊗ Y) ((@μ _ _ _ _ _ _ _ T.laxBraided.toLaxMonoidal X Y).hom (y ⊗ₜ z))).1 c =
                  (e X y).1 a * (e Y z).1 b := by
  refine ⟨fun X => ?_, fun τ A => ?_⟩
  · obtain ⟨τ⟩ := nonempty_orderedTriangulation X
    exact ⟨τ, (exists_bordismTriangulation _ τ τ).nonempty⟩
  obtain ⟨T, hT⟩ := exists_isTuraevViroTQFT S hd hC hS
  refine ⟨T, fun T' => ⟨hT.nonempty_iso_of_isTuraevViroTQFT, fun ⟨e⟩ => hT.of_iso e⟩, ?_⟩
  obtain ⟨-, -, -, ι, hinj, hrange, hmap, hunit, hmul⟩ := hT
  exact ⟨fun X => (LinearEquiv.ofInjective (ι (τ X)) (hinj X (τ X))).trans
    (LinearEquiv.ofEq _ _ (hrange X (τ X) _ (A X) rfl)), fun X Y W t => hmap X Y W _ _ t,
    funext (hunit (τ _)), fun X Y f₁ f₂ h y z a b c ha hb => hmul X Y _ _ _ f₁ f₂ h a b c ha hb y z⟩

end DefectTQFT

end
