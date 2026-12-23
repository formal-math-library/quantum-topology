/-
Composites of bimodule categories read over the multiplication opposites.
-/
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.Reverse
import Canon.TensorCat.BalancedCategory

/-!
# Reversed composites

A balanced functor on `M × N` is a balanced functor on `N × M` for the reversed actions of the
multiplication opposite of the middle tensor category, and conversely.

* `BraidedDualizability.TensBridge.reverseBalanced`, `reverseBalancedFunctor`: the reversed
  balanced functors.
* `BraidedDualizability.TensBridge.nonempty_composite_reverse`: a composite `Q` of `M` and `N`
  reverses to a composite `reverse Q` of `reverse N` and `reverse M`.
-/

universe u

open CategoryTheory MonoidalCategory PrTensor TensorCat
open scoped MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

namespace BraidedDualizability.TensBridge

variable {k : Type u} [Field k] {A B C : TensCat k} {M : BimodCatB A B} {N : BimodCatB B C}
  {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]

/-- A balanced functor, read on the exchanged factors. -/
def reverseBalanced (F : BalancedFunctor k B.carrier M.carrier N.carrier L) :
    BalancedFunctor k B.mulOpposite.carrier (reverse N).carrier (reverse M).carrier L where
  functor := F.functor.flip
  isRightExactBilinear := ⟨F.isRightExactBilinear.2, F.isRightExactBilinear.1⟩
  balancing n (b : B.carrier) m := (F.balancing m b n).symm
  balancing_naturality {n n'} {b b' : B.carrier} {m m'} f (g : b ⟶ b') h := by
    change (F.functor.obj m).map (g ⊙ₗₘ f) ≫ (F.functor.map h).app (b' ⊙ₗ n') ≫
        (F.balancing m' b' n').inv =
      (F.balancing m b n).inv ≫ (F.functor.obj (m ⊙ᵣ b)).map f ≫
        (F.functor.map (h ⊙ᵣₘ g)).app n'
    rw [Iso.eq_inv_comp, NatTrans.naturality_assoc, ← cancel_mono (F.balancing m' b' n').hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, ← NatTrans.naturality]
    rw [reassoc_of% NatTrans.naturality (F.functor.map (h ⊙ᵣₘ g)) f, F.balancing_naturality h g f,
      NatTrans.naturality]
  pentagon n (b b' : B.carrier) m := by
    change (F.functor.obj m).map (αₗ b' b n).hom ≫ (F.balancing m b' (b ⊙ₗ n)).inv ≫
        (F.balancing (m ⊙ᵣ b') b n).inv =
      (F.balancing m (b' ⊗ b) n).inv ≫ (F.functor.map (αᵣ m b' b).hom).app n
    rw [Iso.eq_inv_comp, ← reassoc_of% F.pentagon m b' b n]
    simp
  triangle n m := by
    change (F.balancing m (𝟙_ B.carrier) n).inv ≫ (F.functor.map (ρᵣ m).hom).app n =
      (F.functor.obj m).map (λₗ n).hom
    rw [Iso.inv_comp_eq, F.triangle]

/-- A balanced transformation, read on the exchanged factors. -/
def reverseBalancedHom {F G : BalancedFunctor k B.carrier M.carrier N.carrier L} (τ : F ⟶ G) :
    reverseBalanced F ⟶ reverseBalanced G where
  natTrans :=
    { app := fun n =>
        { app := fun m => (τ.natTrans.app m).app n
          naturality := fun _ _ f => congrArg (fun t => t.app n) (τ.natTrans.naturality f) }
      naturality := fun _ _ g => NatTrans.ext (funext fun m => (τ.natTrans.app m).naturality g) }
  comm n (b : B.carrier) m := by
    change (F.balancing m b n).inv ≫ (τ.natTrans.app (m ⊙ᵣ b)).app n =
      (τ.natTrans.app m).app (b ⊙ₗ n) ≫ (G.balancing m b n).inv
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact (τ.comm m b n).symm

/-- Reversal as a functor of balanced functors. -/
def reverseBalancedFunctor :
    BalancedFunctor k B.carrier M.carrier N.carrier L ⥤
      BalancedFunctor k B.mulOpposite.carrier (reverse N).carrier (reverse M).carrier L where
  obj := reverseBalanced
  map := reverseBalancedHom

/-- A composite of bimodule categories reverses to one of the reversed bimodule categories. -/
theorem nonempty_composite_reverse {Q : BimodCatB A C} (c : BimodCatB.Composite M N Q) :
    Nonempty (BimodCatB.Composite (reverse N) (reverse M) (reverse Q)) := by
  obtain ⟨⟨sl, sr⟩, h₁, h₂, h₃, h₄, h₅⟩ := c.bimoduleStructure
  let F := c.functor
  let := reverseLeftAction C N.carrier
  let := reverseLeftAction C Q.carrier
  let := reverseRightAction A M.carrier
  let := reverseRightAction A Q.carrier
  let sl' : ∀ m : M.carrier, ((reverseBalanced F).functor.flip.obj m).LeftLinear
      C.mulOpposite.carrier := fun m =>
    letI := sr m
    let G := F.functor.obj m
    TensorCat.leftLinearOfLineator _
      (fun (c : C.carrier) n => Functor.RightLinear.μᵣIso G n c |>.symm)
      (fun {c c' : C.carrier} (f : c ⟶ c') n => δᵣ_naturality_right G n f)
      (fun (c : C.carrier) _ _ g => δᵣ_naturality_left G g c)
      (fun (c c' : C.carrier) n => δᵣ_associativity G n c' c)
      (fun n => δᵣ_unitality_hom G n)
  let sr' : ∀ n : N.carrier, ((reverseBalanced F).functor.obj n).RightLinear
      A.mulOpposite.carrier := fun n =>
    letI := sl n
    let G := F.functor.flip.obj n
    TensorCat.rightLinearOfLineator _
      (fun m (a : A.carrier) => Functor.LeftLinear.μₗIso G a m |>.symm)
      (fun m {a a' : A.carrier} (f : a ⟶ a') => δₗ_naturality_left G f m)
      (fun g (a : A.carrier) => δₗ_naturality_right G a g)
      (fun m (a a' : A.carrier) => δₗ_associativity G a' a m)
      (fun m => δₗ_unitality_hom G m)
  refine ⟨{ functor := reverseBalanced F
            bimoduleStructure := ⟨(sl', sr'), ?_⟩
            isRelativeDeligneKellyProduct := ?_ }⟩
  · refine ⟨fun (c : C.carrier) n {m m'} g => h₂ g n c,
      fun f m (a : A.carrier) => h₁ a m f, fun (c : C.carrier) n m (a : A.carrier) => ?_,
      fun (c : C.carrier) n (b : B.carrier) m => ?_,
      fun n (b : B.carrier) m (a : A.carrier) => ?_⟩
    · let := sl (n ⊙ᵣ c)
      let := sl n
      let := sr m
      let := sr (a ⊙ₗ m)
      change δᵣ (F.functor.obj (a ⊙ₗ m)) n c ≫ δₗ (F.functor.flip.obj n) a m ⊵ᵣ c =
        δₗ (F.functor.flip.obj (n ⊙ᵣ c)) a m ≫ a ⊴ₗ δᵣ (F.functor.obj m) n c ≫
          (BimoduleCategory.middleAssocIso a ((F.functor.obj m).obj n) c).inv
      rw [reassoc_of% h₃ a m n c, Iso.hom_inv_id, Category.comp_id]
    · let := sr m
      let := sr (m ⊙ᵣ b)
      change (F.balancing m b (n ⊙ᵣ c)).inv ≫ δᵣ (F.functor.obj (m ⊙ᵣ b)) n c =
        (F.functor.obj m).map (BimoduleCategory.middleAssocIso b n c).inv ≫
          δᵣ (F.functor.obj m) (b ⊙ₗ n) c ≫ (F.balancing m b n).inv ⊵ᵣ c
      rw [Iso.inv_comp_eq, reassoc_of% h₅ m b n c, ← MonoidalRightAction.comp_actionHomLeft,
        Iso.hom_inv_id, MonoidalRightAction.id_actionHomLeft, Category.comp_id]
    · let := sl n
      let := sl (b ⊙ₗ n)
      change (F.balancing (a ⊙ₗ m) b n).inv ≫
          (F.functor.map (BimoduleCategory.middleAssocIso a m b).hom).app n ≫
            δₗ (F.functor.flip.obj n) a (m ⊙ᵣ b) =
        δₗ (F.functor.flip.obj (b ⊙ₗ n)) a m ≫ a ⊴ₗ (F.balancing m b n).inv
      rw [Iso.inv_comp_eq, reassoc_of% h₄ a m b n, ← MonoidalLeftAction.actionHomRight_comp,
        Iso.hom_inv_id, MonoidalLeftAction.actionHomRight_id, Category.comp_id]
  · obtain ⟨hQ, hF, hequiv⟩ := c.isRelativeDeligneKellyProduct
    refine ⟨hQ, ⟨hF.2, hF.1⟩, fun L _ _ _ _ => ?_⟩
    have := hequiv L
    let R := reverseBalancedFunctor (M := M) (N := N) (L := L)
    let R' := reverseBalancedFunctor (M := reverse N) (N := reverse M) (L := L)
    exact
      { faithful := ⟨fun {G G'} θ θ' h => (postcompBalanced k L c.functor hF).map_injective
          (ObjectProperty.hom_ext _ (BalancedFunctor.Hom.ext (NatTrans.ext (funext fun m =>
            NatTrans.ext (funext fun n =>
              congrArg (fun t => (t.hom.natTrans.app n).app m) h)))))⟩
        full := ⟨fun {G G'} τ => by
          let σ : (postcompBalanced k L c.functor hF).obj G ⟶
              (postcompBalanced k L c.functor hF).obj G' := ObjectProperty.homMk (R'.map τ.hom)
          refine ⟨(postcompBalanced k L c.functor hF).preimage σ, ObjectProperty.hom_ext _
            (BalancedFunctor.Hom.ext (NatTrans.ext (funext fun n =>
              NatTrans.ext (funext fun m => ?_))))⟩
          exact congrArg (fun t => (t.hom.natTrans.app m).app n)
            ((postcompBalanced k L c.functor hF).map_preimage σ)⟩
        essSurj := ⟨fun Γ => by
          let Γ₀ : (cocontinuousBalanced k B.carrier M.carrier N.carrier L).FullSubcategory :=
            ⟨R'.obj Γ.obj, Γ.property.2, Γ.property.1⟩
          let e := (postcompBalanced k L c.functor hF).objObjPreimageIso Γ₀
          exact ⟨(postcompBalanced k L c.functor hF).objPreimage Γ₀, ⟨ObjectProperty.isoMk _
            (R.mapIso ((ObjectProperty.ι _).mapIso e))⟩⟩⟩ }

end BraidedDualizability.TensBridge
