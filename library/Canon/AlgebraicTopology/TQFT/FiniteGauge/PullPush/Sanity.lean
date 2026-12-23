import Canon.AlgebraicTopology.TQFT.FiniteGauge.PullPush

open CategoryTheory Limits MeasureTheory MulOpposite PrincipalBundle
open scoped ENNReal

universe u v

noncomputable section

namespace ClosedOrientedManifold.Cobordism

variable (G : Type v) [Group G] [TopologicalSpace G] [DiscreteTopology G] {n : ℕ}
  {Y₀ Y₁ : ClosedOrientedManifold.{u} n}

/-- Agreement: the legs of the correspondence of `W` are the two components of the 1-cell
`Bun_G(W)` of `Fam_n` (restriction along the incoming and the outgoing end). Catches a carrier that
forgets `W` (all pairs of boundary bundles) and legs restricting along the wrong end.
Catalogue: qt-def-correspondence-span-of-groupoids. -/
theorem bunCorrespondence_legs_eq_bunG (W : Cobordism Y₀ Y₁) :
    (W.bunCorrespondence G).fst = (W.bunG G).toBase ⋙ Comma.fst _ _ ∧
      (W.bunCorrespondence G).snd = (W.bunG G).toBase ⋙ Comma.snd _ _ :=
  ⟨rfl, rfl⟩

/-- Characterisation (orientation reversal): the correspondence of the dual bordism `W* : Y₁ → Y₀`
is that of `W` read backwards, its source leg being the target leg of `W` and conversely.
Catalogue: qt-def-correspondence-span-of-groupoids. -/
theorem bunCorrespondence_dual (W : Cobordism Y₀ Y₁) :
    (W.dual.bunCorrespondence G).fst = (W.bunCorrespondence G).snd ∧
      (W.dual.bunCorrespondence G).snd = (W.bunCorrespondence G).fst :=
  ⟨rfl, rfl⟩

end ClosedOrientedManifold.Cobordism

namespace CategoryTheory.Groupoid

namespace PullPushSanity

/-- A morphism of a groupoid as an isomorphism. -/
def homIso {G : Type u} [Groupoid.{v} G] {x y : G} (f : x ⟶ y) : x ≅ y :=
  ⟨f, Groupoid.inv f, Groupoid.comp_inv f, Groupoid.inv_comp f⟩

end PullPushSanity

/-- Degenerate case (the identity functor): pushing forward along `𝟭 G` is the identity. The
homotopy fibre over `y` has one class, with trivial automorphisms. Catches automorphisms taken in
the apex rather than in the fibre (which divides by `|Aut y|`), and the strict fibre.
Catalogue: qt-def-pull-push-pullback-pushforward-construction-on-groupoid-corr. -/
theorem pushforward_id {G : Type u} [Groupoid.{v} G]
    (φ : _root_.Quotient (isIsomorphicSetoid G) → ℂ) : pushforward (𝟭 G) φ = φ := by
  funext y
  let a : CostructuredArrow (𝟭 G) y.out := CostructuredArrow.mk (𝟙 y.out)
  have hiso (b : CostructuredArrow (𝟭 G) y.out) : Nonempty (b ≅ a) :=
    ⟨CostructuredArrow.isoMk (PullPushSanity.homIso b.hom : b.left ≅ a.left)
      (Category.comp_id b.hom)⟩
  let _ : Unique (_root_.Quotient (isIsomorphicSetoid (CostructuredArrow (𝟭 G) y.out))) :=
    { default := _root_.Quotient.mk _ a
      uniq := fun c => _root_.Quotient.inductionOn c fun b => _root_.Quotient.sound (hiso b) }
  have haut (b : CostructuredArrow (𝟭 G) y.out) : Nat.card (b ⟶ b) = 1 := by
    have : Nonempty (b ⟶ b) := ⟨𝟙 b⟩
    have : Subsingleton (b ⟶ b) := ⟨fun α β => by
      ext
      have hα := CostructuredArrow.w α
      have hβ := CostructuredArrow.w β
      simp only [Functor.id_map] at hα hβ
      have h := congrArg (· ≫ Groupoid.inv b.hom) (hα.trans hβ.symm)
      simpa only [Functor.id_obj, inv_eq_inv, Category.assoc, IsIso.hom_inv_id,
        Category.comp_id] using h⟩
    exact Nat.card_unique
  rw [pushforward, tsum_fintype, Fintype.sum_unique, haut, Nat.cast_one, inv_one, one_mul]
  let c := _root_.Quotient.out
    (default : _root_.Quotient (isIsomorphicSetoid (CostructuredArrow (𝟭 G) y.out)))
  exact congrArg φ ((_root_.Quotient.sound (s := isIsomorphicSetoid G)
    (⟨PullPushSanity.homIso c.hom⟩ : Nonempty (c.left ≅ y.out))).trans (_root_.Quotient.out_eq y))

/-- Test (groupoid cardinality of `BG`): pushing the constant function `1` forward along
`BG → pt` gives `1/|G|`. Catches the unweighted count of fibre classes (`1`) and weighting by
`|Aut|` instead of `1/|Aut|` (`|G|`).
Catalogue: qt-def-pull-push-pullback-pushforward-construction-on-groupoid-corr. -/
theorem pushforward_star_singleObj (G : Type) [Group G] [Fintype G] (y) :
    pushforward (Functor.star (SingleObj G)) (fun _ => 1) y = (Fintype.card G : ℂ)⁻¹ := by
  let t := Functor.star (SingleObj G)
  let a : CostructuredArrow t y.out := CostructuredArrow.mk (Y := SingleObj.star G) ⟨⟨rfl⟩⟩
  let _ : Unique (_root_.Quotient (isIsomorphicSetoid (CostructuredArrow t y.out))) :=
    { default := _root_.Quotient.mk _ a
      uniq := fun c => _root_.Quotient.inductionOn c fun b => _root_.Quotient.sound
        ⟨CostructuredArrow.isoMk (Iso.refl _ : b.left ≅ a.left) (Subsingleton.elim _ _)⟩ }
  have hcard (b : CostructuredArrow t y.out) : Nat.card (b ⟶ b) = Fintype.card G := by
    let e : (b ⟶ b) ≃ (b.left ⟶ b.left) :=
      { toFun := fun m => m.left
        invFun := fun α => CostructuredArrow.homMk α (Subsingleton.elim _ _)
        left_inv := fun m => CostructuredArrow.hom_ext _ _ rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e]
    change Nat.card G = Fintype.card G
    exact Nat.card_eq_fintype_card
  rw [pushforward, tsum_fintype, Fintype.sum_unique, hcard, mul_one]

namespace Correspondence

/-- Agreement: the pull-push `t_* ∘ s^*` of a correspondence is the library's pull-push
`Groupoid.pushPull` along its legs (Teleman's formula for finite gauge theory). Catches a
pull-push weighted by the automorphisms of the apex, and one that drops the weights.
Catalogue: qt-def-pull-push-pullback-pushforward-construction-on-groupoid-corr. -/
theorem pullPush_eq_pushPull {Y Z : Type u} [Groupoid.{v} Y] [Groupoid.{v} Z]
    (X : Correspondence.{u} Y Z) (f : _root_.Quotient (isIsomorphicSetoid Y) → ℂ) :
    X.pullPush f = Groupoid.pushPull X.fst X.snd f :=
  rfl

/-- Test (the cylinder): the pull-push of the identity correspondence `Y ← Y → Y` is the
identity. Catches weighting by the automorphisms of the apex (which divides by `|Aut y|`).
Catalogue: qt-def-pull-push-pullback-pushforward-construction-on-groupoid-corr. -/
theorem pullPush_id {Y : Type u} [Groupoid.{v} Y] (f : _root_.Quotient (isIsomorphicSetoid Y) → ℂ) :
    (Correspondence.id Y).pullPush f = f := by
  have h : (fun c => f (_root_.Quotient.lift (s := isIsomorphicSetoid Y)
      (fun x => _root_.Quotient.mk (isIsomorphicSetoid Y) ((𝟭 Y).obj x))
      (fun _ _ h => _root_.Quotient.sound ⟨(𝟭 Y).mapIso (Classical.choice h)⟩) c)) = f :=
    funext fun c => _root_.Quotient.inductionOn c fun _ => rfl
  exact (congrArg (pushforward (𝟭 Y)) h).trans (pushforward_id f)

/-- Characterisation (the kernel enters linearly): with the constant kernel `a`, the
pull-multiply-push is `a` times the pull-push. Catches a construction that ignores the kernel.
Catalogue: qt-con-dijkgraaf-witten-theory-with-discrete-torsion. -/
theorem pullMultiplyPush_const {Y Z : Type u} [Groupoid.{v} Y] [Groupoid.{v} Z]
    (X : Correspondence.{u} Y Z) (a : ℂ) (f : _root_.Quotient (isIsomorphicSetoid Y) → ℂ) (y) :
    X.pullMultiplyPush (fun _ => a) f y = a * X.pullPush f y := by
  simp only [pullMultiplyPush, pullPush, pushforward]
  rw [← tsum_mul_left]
  exact tsum_congr fun _ => by ring

/-- Test (the cylinder with a kernel): on the identity correspondence the pull-multiply-push
multiplies `f` by the kernel `k`. Catches a construction that ignores the kernel, and one that
divides by the automorphisms of the apex.
Catalogue: qt-con-dijkgraaf-witten-theory-with-discrete-torsion. -/
theorem pullMultiplyPush_id {Y : Type u} [Groupoid.{v} Y]
    (k f : _root_.Quotient (isIsomorphicSetoid Y) → ℂ) :
    (Correspondence.id Y).pullMultiplyPush k f = fun y => k y * f y := by
  have h : (fun c => k c * f (_root_.Quotient.lift (s := isIsomorphicSetoid Y)
      (fun x => _root_.Quotient.mk (isIsomorphicSetoid Y) ((𝟭 Y).obj x))
      (fun _ _ h => _root_.Quotient.sound ⟨(𝟭 Y).mapIso (Classical.choice h)⟩) c)) =
      fun y => k y * f y :=
    funext fun c => _root_.Quotient.inductionOn c fun _ => rfl
  exact (congrArg (pushforward (𝟭 Y)) h).trans (pushforward_id _)

/-- Characterisation (locality, trivial second factor): the composite of a kernel `k` with the
constant kernel `1` is `k` on the first factor of the fibre product. Catches kernels that add
instead of multiply, and kernels that read only the second factor.
Catalogue: qt-con-dijkgraaf-witten-theory-with-discrete-torsion. -/
theorem compKernel_one_right {Y Z V : Type u} [Groupoid.{v} Y] [Groupoid.{v} Z] [Groupoid.{v} V]
    {X : Correspondence.{u} Y Z} {X' : Correspondence.{u} Z V}
    (k : _root_.Quotient (isIsomorphicSetoid X.apex) → ℂ) (x : Comma X.snd X'.fst) :
    compKernel (X' := X') k (fun _ => 1) (_root_.Quotient.mk _ x) =
      k (_root_.Quotient.mk _ x.left) :=
  mul_one _

/-- Characterisation (locality, trivial first factor): the composite of the constant kernel `1`
with a kernel `k'` is `k'` on the second factor of the fibre product. Catches kernels that add
instead of multiply, and kernels that read only the first factor.
Catalogue: qt-con-dijkgraaf-witten-theory-with-discrete-torsion. -/
theorem compKernel_one_left {Y Z V : Type u} [Groupoid.{v} Y] [Groupoid.{v} Z] [Groupoid.{v} V]
    {X : Correspondence.{u} Y Z} {X' : Correspondence.{u} Z V}
    (k' : _root_.Quotient (isIsomorphicSetoid X'.apex) → ℂ) (x : Comma X.snd X'.fst) :
    compKernel (X := X) (fun _ => 1) k' (_root_.Quotient.mk _ x) =
      k' (_root_.Quotient.mk _ x.right) :=
  one_mul _

end Correspondence

end CategoryTheory.Groupoid

namespace PrincipalBundle.PullPushSanity

section Helpers

variable {F : Type v} [Group F] [TopologicalSpace F] {X : Type u} [TopologicalSpace X]

/-- An `F`-equivariant homeomorphism of total spaces over the base is an isomorphism of
principal bundles. -/
def isoOfHomeomorph {P Q : PrincipalBundle.{u} F X} (φ : P.E ≃ₜ Q.E)
    (hproj : ∀ p, Q.proj (φ p) = P.proj p) (hsmul : ∀ (g : Fᵐᵒᵖ) p, φ (g • p) = g • φ p) :
    P ≅ Q where
  hom := Hom.mk ⟨φ, φ.continuous⟩ hproj hsmul
  inv := Hom.mk ⟨φ.symm, φ.symm.continuous⟩
    (fun q => (hproj (φ.symm q)).symm.trans (congrArg Q.proj (φ.apply_symm_apply q)))
    (fun g q => φ.injective (by
      change φ (φ.symm (g • q)) = φ (g • φ.symm q)
      rw [hsmul, φ.apply_symm_apply, φ.apply_symm_apply]))
  hom_inv_id := Hom.ext (ContinuousMap.ext fun p => φ.symm_apply_apply p)
  inv_hom_id := Hom.ext (ContinuousMap.ext fun q => φ.apply_symm_apply q)

/-- Principal bundles over an empty base are all isomorphic (their total spaces are
empty). -/
def isoOfIsEmpty [IsEmpty X] (P Q : PrincipalBundle.{u} F X) : P ≅ Q :=
  haveI : IsEmpty P.E := ⟨fun p => isEmptyElim (P.proj p)⟩
  haveI : IsEmpty Q.E := ⟨fun q => isEmptyElim (Q.proj q)⟩
  isoOfHomeomorph (Homeomorph.empty) (fun p => isEmptyElim p) (fun _ p => isEmptyElim p)

/-- Over an empty base there is at most one map between two bundles. -/
instance subsingleton_hom_of_isEmpty [DiscreteTopology F] [IsEmpty X] (P Q : Bun F X) :
    Subsingleton (P ⟶ Q) :=
  ⟨fun _ _ => Core.hom_ext (Hom.ext (ContinuousMap.ext fun p => isEmptyElim (P.of.proj p)))⟩

variable (F X) in
/-- The principal bundle over an empty base with total space the base. -/
def ofIsEmpty [IsEmpty X] : PrincipalBundle.{u} F X :=
  letI : MulAction Fᵐᵒᵖ X :=
    { smul _ p := p
      one_smul _ := rfl
      mul_smul _ _ _ := rfl }
  haveI : ContinuousSMul Fᵐᵒᵖ X := ⟨continuous_snd⟩
  { E := X
    proj := id
    proj_smul := fun _ _ => rfl
    exists_trivialization := fun b => isEmptyElim b }

/-- Over an empty base, `BunF` has exactly one isomorphism class. -/
instance uniqueIsoClassesOfIsEmpty [DiscreteTopology F] [IsEmpty X] :
    Unique (_root_.Quotient (isIsomorphicSetoid (Bun F X))) where
  default := _root_.Quotient.mk _ ⟨ofIsEmpty F X⟩
  uniq c := _root_.Quotient.inductionOn c fun P =>
    _root_.Quotient.sound ⟨asIso (⟨isoOfIsEmpty P.of (ofIsEmpty F X)⟩ : P ⟶ ⟨ofIsEmpty F X⟩)⟩

end Helpers

end PrincipalBundle.PullPushSanity

namespace ClosedOrientedManifold.Cobordism

variable (G : Type v) [Group G] [TopologicalSpace G] [DiscreteTopology G] {n : ℕ}
  {Y₀ Y₁ : ClosedOrientedManifold.{u} n}

/-- Degenerate case (the empty bordism): when `W` is empty, the apex `Bun_G(∅)` of its
correspondence has exactly one isomorphism class, that of the empty bundle. Catches an apex that is
empty over the empty bordism, and an apex carrying extra data with several classes there.
Catalogue: qt-def-correspondence-span-of-groupoids. -/
theorem bunCorrespondence_apex_isoClasses_of_isEmpty (W : Cobordism Y₀ Y₁) [IsEmpty W.W] :
    Subsingleton (_root_.Quotient (isIsomorphicSetoid (W.bunCorrespondence G).apex)) ∧
      Nonempty (_root_.Quotient (isIsomorphicSetoid (W.bunCorrespondence G).apex)) :=
  ⟨inferInstanceAs (Subsingleton (_root_.Quotient (isIsomorphicSetoid (Bun G W.W)))),
    inferInstanceAs (Nonempty (_root_.Quotient (isIsomorphicSetoid (Bun G W.W))))⟩

end ClosedOrientedManifold.Cobordism

namespace FintypeCat.Skeleton

/-- Characterisation: the cardinal product is a product in `Φ`. Catches projections that are not
jointly a bijection `m n ≃ m × n` (for instance `i ↦ (i / n, i / m)`).
Catalogue: qt-def-cardinal-product-in. -/
theorem cardinalProdFan_isLimit (m n : Skeleton.{u}) : Nonempty (IsLimit (cardinalProdFan m n)) :=
  ⟨BinaryFan.IsLimit.mk _ (fun f g x => ⟨finBlockProdEquiv m.len n.len ((f x).down, (g x).down)⟩)
    (fun f g => funext fun x => by
      change (⟨((finBlockProdEquiv m.len n.len).symm
        (finBlockProdEquiv m.len n.len ((f x).down, (g x).down))).1⟩ : ULift (Fin m.len)) = f x
      rw [Equiv.symm_apply_apply])
    (fun f g => funext fun x => by
      change (⟨((finBlockProdEquiv m.len n.len).symm
        (finBlockProdEquiv m.len n.len ((f x).down, (g x).down))).2⟩ : ULift (Fin n.len)) = g x
      rw [Equiv.symm_apply_apply])
    (fun f g m' h₁ h₂ => funext fun x => ULift.ext _ _ <| by
      exact (Equiv.symm_apply_eq (finBlockProdEquiv m.len n.len)).1
        (Prod.ext (congrArg ULift.down (congrFun h₁ x)) (congrArg ULift.down (congrFun h₂ x))))⟩

/-- Agreement: the product bifunctor `prodFunctor` of `Φ` sends `(f, g)` to the map into
`cardinalProdFan m' n'` induced by its limit property from `fst ≫ f` and `snd ≫ g`. Catches a fan
read through another bijection `m × n ≃ m n` than `prodFunctor`'s (for instance
`finProdFinEquiv`), and projections swapped.
Catalogue: qt-def-cardinal-product-in. -/
theorem prodFunctor_map_eq_lift {m n m' n' : Skeleton.{u}} (f : m ⟶ m') (g : n ⟶ n') :
    prodFunctor.map ((f, g) : (m, n) ⟶ (m', n')) =
      (cardinalProdFan_isLimit m' n').some.lift
        (BinaryFan.mk ((cardinalProdFan m n).fst ≫ f) ((cardinalProdFan m n).snd ≫ g)) := by
  refine BinaryFan.IsLimit.hom_ext (cardinalProdFan_isLimit m' n').some ?_ ?_
  · refine Eq.trans ?_ ((cardinalProdFan_isLimit m' n').some.fac
      (BinaryFan.mk ((cardinalProdFan m n).fst ≫ f) ((cardinalProdFan m n).snd ≫ g))
      ⟨WalkingPair.left⟩).symm
    refine funext fun x => ?_
    change (⟨((finBlockProdEquiv m'.len n'.len).symm (finBlockProdEquiv m'.len n'.len
      (Prod.map _ _ ((finBlockProdEquiv m.len n.len).symm x.down)))).1⟩ : ULift (Fin m'.len)) = _
    rw [Equiv.symm_apply_apply]
    rfl
  · refine Eq.trans ?_ ((cardinalProdFan_isLimit m' n').some.fac
      (BinaryFan.mk ((cardinalProdFan m n).fst ≫ f) ((cardinalProdFan m n).snd ≫ g))
      ⟨WalkingPair.right⟩).symm
    refine funext fun x => ?_
    change (⟨((finBlockProdEquiv m'.len n'.len).symm (finBlockProdEquiv m'.len n'.len
      (Prod.map _ _ ((finBlockProdEquiv m.len n.len).symm x.down)))).2⟩ : ULift (Fin n'.len)) = _
    rw [Equiv.symm_apply_apply]
    rfl

/-- Characterisation (unit): the cardinal product of `1` and `n` is `n`.
Catalogue: qt-def-cardinal-product-in. -/
theorem cardinalProdFan_one_pt (n : Skeleton.{u}) : (cardinalProdFan (mk 1) n).pt = n :=
  Skeleton.ext _ _ (Nat.one_mul _)

/-- Test (the natural-number product): the cardinal product of `2` and `3` is `6`. Catches the
cardinal sum and the exponential.
Catalogue: qt-def-cardinal-product-in. -/
theorem cardinalProdFan_two_three : (cardinalProdFan (mk 2) (mk 3)).pt = (mk 6 : Skeleton.{u}) :=
  rfl

end FintypeCat.Skeleton
