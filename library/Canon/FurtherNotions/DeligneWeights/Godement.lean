/-
The canonical resolution of Godement.
-/
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Topology.Sheaves.Abelian

/-!
# The canonical resolution of Godement

Let `F` be a presheaf of rational vector spaces on a space `S`.  A family of germs of `F` on an open
set `V` is an element of the stalk of `F` at each point of `V`, without any condition.  Godement's
canonical resolution `F → C⁰ F → C¹ F → …` has as `Cⁿ F` the presheaf that arises when families of
germs are formed `n + 1` times.  Its differential is the alternating sum of the ways to put in one
more family of germs.

## Main definitions

* `FurtherNotions.Godement.germs S`: the families of germs, as a functor of the presheaf.
* `FurtherNotions.Godement.power n`: the families of germs, formed `n` times, so that `Cⁿ F` is the
  power `n + 1`.
* `FurtherNotions.Godement.differential n`: the differential, from the power `n` to the power `n + 1`.
* `FurtherNotions.Godement.along f φ n`: the powers of a map of presheaves over a continuous map.
-/

open CategoryTheory Opposite TopCat TopologicalSpace

noncomputable section

namespace FurtherNotions.Godement

variable {S T : TopCat.{0}}

/-- The presheaves of rational vector spaces on the space `S`. -/
abbrev Coefficients (S : TopCat.{0}) : Type 1 := S.Presheaf (ModuleCat.{0} ℚ)

variable (S) in
/-- The **families of germs** of a presheaf `F`: the sections over the open set `V` are all families
of elements of the stalks of `F` at the points of `V`. -/
def germs : Coefficients S ⥤ Coefficients S where
  obj F := {
    obj V := ModuleCat.of ℚ (∀ x : V.unop, F.stalk (x : S))
    map {V W} f := ModuleCat.ofHom (LinearMap.pi fun x : W.unop =>
      LinearMap.proj (R := ℚ) (φ := fun x : V.unop => F.stalk (x : S)) ⟨x.1, f.unop.le x.2⟩) }
  map {F F'} φ := { app V := ModuleCat.ofHom (LinearMap.pi fun x : V.unop =>
    ((Presheaf.stalkFunctor _ x.1).map φ).hom ∘ₗ
      LinearMap.proj (R := ℚ) (φ := fun x : V.unop => F.stalk (x : S)) x) }
  map_id F := by
    ext V s x
    exact congr($((Presheaf.stalkFunctor _ x.1).map_id F).hom (s x))
  map_comp φ ψ := by
    ext V s x
    exact congr($((Presheaf.stalkFunctor _ x.1).map_comp φ ψ).hom (s x))

variable (S) in
/-- A section gives the family of its germs. -/
def toGerms : 𝟭 _ ⟶ germs S where
  app F := {
    app V := ModuleCat.ofHom (LinearMap.pi fun x : V.unop => (F.germ V.unop x.1 x.2).hom)
    naturality V W f := by
      ext s : 2
      funext x
      exact congrArg (fun g => g.hom s) (F.germ_res f.unop x.1 x.2) }
  naturality F G φ := by
    ext V s : 3
    funext x
    exact (congrArg (fun g => g.hom s) (Presheaf.stalkFunctor_map_germ V x.1 x.2 φ)).symm

/-- The families of germs, formed `n` times. -/
def power : ℕ → (Coefficients S ⥤ Coefficients S)
  | 0 => 𝟭 _
  | n + 1 => power n ⋙ germs S

/-- The `n + 1` ways to put in one more family of germs: outside the others, or between two of them,
or inside. -/
def insertion : (n : ℕ) → Fin (n + 1) → (power (S := S) n ⟶ power (n + 1))
  | 0, _ => toGerms S
  | n + 1, j => Fin.cases (Functor.whiskerLeft (power (n + 1)) (toGerms S))
      (fun i => Functor.whiskerRight (insertion n i) (germs S)) j

/-- The **differential of the canonical resolution**, the alternating sum of these. -/
def differential (n : ℕ) : power (S := S) n ⟶ power (n + 1) :=
  ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) • insertion n j

/-- The pull-back of families of germs along a continuous map `f`: a germ at `f x` of the direct
image of `F` gives a germ of `F` at `x`. -/
def pushGerms (f : S ⟶ T) : Presheaf.pushforward (ModuleCat.{0} ℚ) f ⋙ germs T ⟶
    germs S ⋙ Presheaf.pushforward (ModuleCat.{0} ℚ) f where
  app F := {
    app V := ModuleCat.ofHom (LinearMap.pi fun x : (Opens.map f).obj V.unop =>
      (F.stalkPushforward _ f x.1).hom ∘ₗ LinearMap.proj (R := ℚ)
        (φ := fun y : V.unop => ((Presheaf.pushforward _ f).obj F).stalk y.1) ⟨f x.1, x.2⟩)
    naturality V W i := rfl }
  naturality F G φ := by
    ext V s : 3
    funext x
    have h : (Presheaf.stalkFunctor _ (f x.1)).map ((Presheaf.pushforward _ f).map φ) ≫
        G.stalkPushforward _ f x.1 =
          F.stalkPushforward _ f x.1 ≫ (Presheaf.stalkFunctor _ x.1).map φ := by
      refine Presheaf.stalk_hom_ext _ fun U hU => ?_
      exact (Presheaf.stalkFunctor_map_germ_assoc U (f x.1) hU
          ((Presheaf.pushforward _ f).map φ) (G.stalkPushforward _ f x.1)).trans
        ((congrArg (((Presheaf.pushforward _ f).map φ).app (op U) ≫ ·)
          (Presheaf.stalkPushforward_germ _ f G U x.1 hU)).trans
        ((Presheaf.stalkFunctor_map_germ ((Opens.map f).obj U) x.1 hU φ).symm.trans
          (Presheaf.stalkPushforward_germ_assoc _ f F U x.1 hU _).symm))
    exact congrArg (fun g => g.hom (s ⟨f x.1, x.2⟩)) h

/-- The pull-back along `f` for the families of germs, formed `n` times. -/
def push (f : S ⟶ T) : (n : ℕ) → (Presheaf.pushforward (ModuleCat.{0} ℚ) f ⋙ power n ⟶
    power n ⋙ Presheaf.pushforward (ModuleCat.{0} ℚ) f)
  | 0 => 𝟙 _
  | n + 1 => Functor.whiskerRight (push f n) (germs T) ≫ Functor.whiskerLeft (power n) (pushGerms f)

/-- A map `φ` over `f`, which takes the sections of `A` over `V` to sections of `B` over the
preimage of `V`, gives such a map of the families of germs, formed `n` times. -/
def along (f : S ⟶ T) {A : Coefficients T} {B : Coefficients S}
    (φ : A ⟶ (Presheaf.pushforward _ f).obj B) (n : ℕ) :
    (power n).obj A ⟶ (Presheaf.pushforward _ f).obj ((power n).obj B) :=
  (power n).map φ ≫ (push f n).app B

end FurtherNotions.Godement
