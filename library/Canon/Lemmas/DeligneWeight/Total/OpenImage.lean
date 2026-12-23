/-
Derived direct images from the open parts of log pairs.
-/
import Canon.Lemmas.DeligneWeight.Comparison.DirectImage
import Canon.Lemmas.DeligneWeight.Total.Truncation

/-!
# Derived direct images from the open parts of log pairs

A functor from log pairs to complexes with local conditions can be restricted to the open parts, the
complements of the divisors.  The derived direct images of the restrictions form another functor.
If the complexes are fine and their conditions concern only the points of the open parts, as for the
smooth forms off the divisors, the two functors are quasi-isomorphic.

## Main definitions

* `FurtherNotions.DeligneWeight.PairFunctor.openImage K`: the derived direct images.
* `FurtherNotions.DeligneWeight.ComponentPairFunctor.toOpenImage F`: the comparison.

## Main results

* `FurtherNotions.DeligneWeight.ComponentPairFunctor.isLocalQuasiIso_toOpenImage`
-/

noncomputable section

namespace FurtherNotions.DeligneWeight

universe u

attribute [local instance] Module.Grassmannian.classicalTopology

/-- A map of log pairs takes the open parts to each other. -/
theorem LogPair.Hom.mapsTo {P Q : LogPair} (g : P.Hom Q) :
    Set.MapsTo g.toFun P.divisorᶜ Q.divisorᶜ := fun _ hx h => hx (by rwa [← g.preimage_divisor])

/-- The **derived direct images of the restrictions to the open parts**, with their canonical
truncations. -/
def PairFunctor.openImage (K : PairFunctor.{u}) : PairFunctor.{u} where
  obj P := (((K.obj P).restrict P.divisorᶜ).directImage Subtype.val).truncate
  map g := (((K.map g).restrict g.mapsTo).directImage (j := Subtype.val) (j' := Subtype.val)
    (g := g.toFun) (g.continuous.restrict g.mapsTo) fun _ => rfl).truncate
  map_comp h g w := by
    funext b x
    exact K.map_comp h g (w b _)

namespace ComponentPairFunctor

variable (F : ComponentPairFunctor.{u})

/-- The products of the canonical truncations are the canonical truncations of the products. -/
abbrev truncateProduct (P : LogPair) :
    (F.truncate.product.obj P).Hom (F.product.obj P).truncate where
  f := .id _
  f_d _ := rfl
  f_mem h := ⟨fun c => (h c).1, fun hm c => (h c).2.1 hm, fun hm c => (h c).2.2 hm⟩

/-- The elements of the complexes as **constant Čech cochains on the open parts**. -/
def toOpenImage : F.truncate.product.Hom F.product.openImage where
  app P :=
    { f := ((F.product.obj P).restrict P.divisorᶜ).cechConst
      f_d a := (((F.product.obj P).restrict P.divisorᶜ).cechD_cechConst a).symm
      f_mem h := (LocalComplex.toDirectImage _ _).truncate.f_mem
        ((LocalComplex.toPushforward _ P.divisorᶜ).truncate.f_mem ((F.truncateProduct P).f_mem h)) }
  app_map g _ := by
    funext b x
    cases b with
    | zero => rfl
    | succ b => exact (map_zero (F.product.map g).f).symm

variable {F}

/-- **The direct images of fine complexes.**  If the complex of a log pair is fine on the open part
and its conditions concern only the points of this part, the comparison is a local
quasi-isomorphism. -/
theorem isLocalQuasiIso_toOpenImage {P : LogPair} (h : ∀ V, IsOpen V → ∀ n m a,
      a ∈ (F.product.obj P).P (V ∩ P.divisorᶜ) n m → a ∈ (F.product.obj P).P V n m)
    (hfine : ((F.product.obj P).restrict P.divisorᶜ).IsFineAlong Subtype.val) {k : ℤ}
    (hk : ∀ V n, n < k → ∀ a ∈ (F.product.obj P).P V n 0, a ∈ (F.product.obj P).P V n (-1))
    (m : ℤ) : (F.toOpenImage.app P).IsLocalQuasiIso m := by
  let K := F.product.obj P
  let φ : (F.truncate.product.obj P).Hom
      ((K.restrict P.divisorᶜ).pushforward Subtype.val).truncate :=
    { f := .id _
      f_d _ := rfl
      f_mem h := (K.toPushforward P.divisorᶜ).truncate.f_mem ((F.truncateProduct P).f_mem h) }
  have h1 : (F.truncateProduct P).IsLocalQuasiIso m := .of_inverse
    (ψ := { f := .id _
            f_d _ := rfl
            f_mem h := fun c => ⟨h.1 c, fun hm => h.2.1 hm c, fun hm => h.2.2 hm c⟩ })
    (fun _ => rfl) fun _ => rfl
  have h2 : φ.IsLocalQuasiIso m :=
    h1.comp ((LocalComplex.isLocalQuasiIso_toPushforward h 0).truncate m) fun _ => rfl
  exact h2.comp ((hfine.isLocalQuasiIso_toDirectImage fun V => hk _).truncate m) fun _ => rfl

end ComponentPairFunctor

end FurtherNotions.DeligneWeight
