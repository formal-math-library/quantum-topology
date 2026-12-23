import Canon.AlgebraicGeometry.Spectral.CartierDuality
import Canon.InfinityCat.NerveHomotopy
import Canon.Lemmas.ComplementaryLemmas.Spectral.UniqueMap
import Canon.Lemmas.InfinityCat.LocalizationProducts
import Canon.Lemmas.InfinityCat.MultilinearCurrying
import Canon.Lemmas.InfinityCat.PointwiseFinal
import Canon.Lemmas.InfinityCat.SpacesPointwiseProducts
import Canon.Lemmas.InfinityCat.Stable.IndOfRightExact
import Canon.Lemmas.InfinityCat.TerminalTransformation

/-!
# The zero group scheme is its own Cartier dual

The category of finite pointed sets contracts to its zero object, where a commutative monoid has the
trivial value. So there is a Cartier pairing of any two functors, the zero pairing, and it is the
only one with a functor whose values are trivial.

## Main results

* `ComplementaryLemmas.CartierDuality.nonempty_cartierPairing`: the zero pairing.
* `ComplementaryLemmas.CartierDuality.hasUniqueMap_tensor`: there is no other pairing with the zero group
  scheme.
* `ComplementaryLemmas.CartierDuality.isCartierDual_self`: the zero group scheme is its own Cartier dual.
-/

universe u w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat
open MapEdge (mapVertex cls)

noncomputable section

namespace ComplementaryLemmas

/-- A vertex is final when its constant map is final up to homotopy among the maps of the
quasicategory to itself. -/
theorem isStronglyFinal_of_isTerminal {X : SSet.{u}} [Quasicategory X] {z : X _⦋0⦌}
    (h : Limits.IsTerminal (Truncated.HomotopyCategory.mk
      (V := (truncation 2).obj (SimplicialCategory.sHom X X)) (mapVertex (SSet.const z)))) :
    IsStronglyFinal z := by
  obtain ⟨H, h₀, h₁, -⟩ := MapEdge.exists_cls_eq (f := 𝟙 X) (g := SSet.const z) (h.from _)
  refine isStronglyFinal_of_transformation H h₀ h₁ ?_
  let p : X ⟶ X := SSet.const z
  have h₀' : ι₀ ≫ p ▷ Δ[1] ≫ H = SSet.const z := by rw [ι₀_comp_assoc, h₀, Category.comp_id]
  have h₁' : ι₁ ≫ p ▷ Δ[1] ≫ H = SSet.const z := by rw [ι₁_comp_assoc, h₁, comp_const]
  have hiso : IsIso (cls _ h₀' h₁') := by
    rw [h.hom_ext (cls _ h₀' h₁') (𝟙 _)]
    infer_instance
  obtain ⟨I⟩ := SSet.nonempty_invStruct_of_isIso_homMk _
    (MapEdge.isIso_component_of_isIso_cls _ h₀' h₁' z)
  exact ⟨I.ofEq ((MapEdge.component_precomp_edge H h₀ h₁ p h₀' h₁' z).trans
    (congrArg (fun x => (MapEdge.component H h₀ h₁ x).edge) (SSet.const_app_vertex z z)))⟩

/-- The value of a commutative monoid at the trivial pointed set is final. -/
theorem isStronglyFinal_app_zero {X : SSet.{u}} [Quasicategory X]
    {M : nerve (AsSmall.{u} FinBasedSet.Skel) ⟶ X} (hM : IsSegalCommMonoid M) :
    IsStronglyFinal (M.app _ (finPointedVertex 0)) := by
  obtain ⟨l⟩ := hM 0 X
  have e : (curry (snd X X)).app _ (M.app _ (finPointedVertex 0)) =
      mapVertex (SSet.const (M.app _ (finPointedVertex 0))) := by
    generalize M.app _ (finPointedVertex 0) = z
    refine Functor.functorHom_ext fun {Y} f => ConcreteCategory.hom_ext _ _ fun _ => ?_
    exact congrArg (fun g => X.map g z)
      (Quiver.Hom.unop_inj (Subsingleton.elim (α := Y.unop ⟶ ⦋0⦌) _ _))
  refine isStronglyFinal_of_isTerminal ?_
  rw [← e]
  exact Limits.IsTerminal.ofUniqueHom (fun w => l.lift ⟨w, Discrete.natTrans fun i => i.as.elim0⟩)
    fun w m => l.hom_ext fun i => i.as.elim0

namespace CartierDuality

open AlgebraicGeometry.Spectral

section

variable {K L X : SSet.{u}}

/-- The value at `a` of the member at `v` of a family of maps. -/
theorem homOfVertex_curry_app_app (F : K ⊗ L ⟶ X) (v : L _⦋0⦌) (a : K _⦋0⦌) :
    (homOfVertex ((curry F).app _ v)).app _ a = F.app _ ((a, v) : (K ⊗ L : SSet.{u}) _⦋0⦌) := by
  rw [homOfVertex_app_eq, uncurry_curry]
  exact congrArg (fun t => F.app (op ⦋0⦌) ((a, t) : (K ⊗ L : SSet.{u}) _⦋0⦌))
    (SSet.const_app_vertex v a)

/-- The exterior product of two functors is their product followed by `μ`. -/
theorem homOfVertex_externalProduct (μ : X ⊗ X ⟶ X) (M : ((ihom K).obj X) _⦋0⦌)
    (N : ((ihom L).obj X) _⦋0⦌) : homOfVertex ((externalProduct K L μ).app _
      ((M, N) : ((ihom K).obj X ⊗ (ihom L).obj X : SSet.{u}) _⦋0⦌)) =
        (homOfVertex M ⊗ₘ homOfVertex N) ≫ μ := by
  refine (homOfVertex_app_eq (externalProduct K L μ)
    ((M, N) : ((ihom K).obj X ⊗ (ihom L).obj X : SSet.{u}) _⦋0⦌)).trans ?_
  rw [externalProduct, uncurry_curry, homOfVertex_eq_lift_ev, homOfVertex_eq_lift_ev]
  rfl

end

/-- The maps out of the trivial pointed set. -/
def fromZero : (Functor.const (AsSmall.{u} FinBasedSet.Skel)).obj
    (AsSmall.up.obj (show FinBasedSet.Skel from (0 : ℕ))) ⟶ 𝟭 _ where
  app m := AsSmall.up.map (Y := AsSmall.down.obj m)
    (InducedCategory.homMk (ObjectProperty.homMk ⟨fun _ => none, rfl⟩))
  naturality m n f := by
    refine congrArg AsSmall.up.map (?_ : _ = _ ≫ AsSmall.down.map f)
    refine InducedCategory.hom_ext (ObjectProperty.hom_ext _ (Pointed.Hom.ext (funext fun x => ?_)))
    exact (AsSmall.down.map f).hom.hom.map_point.symm

/-- The contraction of the first variable to the trivial pointed set. -/
def contraction : (finPointed.{u} ⊗ finPointed.{u}) ⊗ Δ[1] ⟶ finPointed.{u} ⊗ finPointed.{u} :=
  lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ nerveHomotopy fromZero) (fst _ _ ≫ snd _ _)

/-- The contraction starts at the pairs with trivial first member. -/
theorem ι₀_contraction :
    ι₀ ≫ contraction.{u} = lift (SSet.const (finPointedVertex 0)) (snd _ _) := by
  have h : (ι₀ : finPointed.{u} ⟶ _) ≫ nerveHomotopy fromZero = SSet.const (finPointedVertex 0) :=
    (ι₀_nerveHomotopy _).trans (nerveMap_const _)
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, contraction, lift_fst, lift_fst]
    exact (congrArg (fst finPointed.{u} finPointed.{u} ≫ ·) h).trans (comp_const _ _)
  · rw [Category.assoc, contraction, lift_snd, lift_snd]
    rfl

/-- The contraction ends at the identity. -/
theorem ι₁_contraction : ι₁ ≫ contraction.{u} = 𝟙 _ := by
  have h : (ι₁ : finPointed.{u} ⟶ _) ≫ nerveHomotopy fromZero = 𝟙 _ :=
    (ι₁_nerveHomotopy _).trans (by ext; rfl)
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, contraction, lift_fst, Category.id_comp]
    exact (congrArg (fst finPointed.{u} finPointed.{u} ≫ ·) h).trans (Category.comp_id _)
  · rw [Category.assoc, contraction, lift_snd, Category.id_comp]
    rfl

variable (C : AlgebrasOver.{w})

/-- The smash product with the trivial pointed set is trivial. -/
theorem finPointedSmash_zero (y : finPointed.{u} _⦋0⦌) :
    finPointedSmash.app _ (finPointedVertex 0, y) = finPointedVertex.{u} 0 :=
  nerveEquiv.injective (congrArg (AsSmall.up (C := FinBasedSet.Skel)).obj
    (Nat.zero_mul ((AsSmall.down (C := FinBasedSet.Skel)).obj (nerveEquiv y))))

/-- The values of `K(⟨m⟩ ∧ ⟨n⟩)` at `m = 0` are final. -/
theorem isStronglyFinal_onSmash (U : C.functors _⦋0⦌) (B : C.algebras _⦋0⦌)
    (k : (finPointed.{w + 1} ⊗ finPointed.{w + 1} : SSet.{w + 1}) _⦋0⦌) :
    IsStronglyFinal ((homOfVertex ((homOfVertex ((onSmash C).app _ U)).app _ B)).app _
      ((ι₀ ≫ contraction).app _ k)) := by
  have hU := (vertex_mem_fullSubcomplex_iff_pred _ _).1 ((homOfVertex U).app _ B).2
  refine (congrArg IsStronglyFinal ?_).mp (isStronglyFinal_app_zero hU.1)
  rw [ι₀_contraction, onSmash, homOfVertex_map]
  change _ = (homOfVertex (((pre finPointedSmash).app C.spaces).app (op ⦋0⦌)
    ((homOfVertex U).app _ B).1)).app _ _
  rw [homOfVertex_pre_app_vertex]
  refine congrArg ((homOfVertex ((homOfVertex U).app _ B).1).app (op ⦋0⦌)) ?_
  refine (finPointedSmash_zero k.2).symm.trans ?_
  exact congrArg (fun z => finPointedSmash.app _ (z, k.2))
    (SSet.const_app_vertex (finPointedVertex 0) k).symm

/-- The value of `G ⊗ H` at an algebra is the smash product of the values of `G` and `H`. -/
theorem homOfVertex_tensor_app (G H : C.functors _⦋0⦌) (B : C.algebras _⦋0⦌) :
    (homOfVertex (C.tensor.app _ (G, H))).app _ B =
      C.smash.app _ ((homOfVertex G).app _ B, (homOfVertex H).app _ B) :=
  (homOfVertex_curry_app_app _ _ B).trans (congrArg₂ (fun M N => C.smash.app (op ⦋0⦌) (M, N))
    (ev_app_vertex B G) (ev_app_vertex B H))

/-- The exterior product with a functor with final values inverts the contraction. -/
theorem isInvertibleEdge_tensor {G : C.functors _⦋0⦌}
    (hG : ∀ B m, IsStronglyFinal ((homOfVertex ((homOfVertex G).app _ B).1).app _ m))
    (H : C.functors _⦋0⦌) (B : C.algebras _⦋0⦌)
    (k : (finPointed.{w + 1} ⊗ finPointed.{w + 1} : SSet.{w + 1}) _⦋0⦌) :
    C.spaces.IsInvertibleEdge ((homOfVertex ((homOfVertex (C.tensor.app _ (G, H))).app _ B)).app _
      (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ contraction))) := by
  rw [homOfVertex_tensor_app]
  have e' : homOfVertex (C.smash.app _ ((homOfVertex G).app _ B, (homOfVertex H).app _ B)) =
      (homOfVertex ((homOfVertex G).app _ B).1 ⊗ₘ homOfVertex ((homOfVertex H).app _ B).1) ≫
        SpacesProduct.map := homOfVertex_externalProduct _ _ _
  rw [e']
  refine LocalizationExistence.isInvertibleEdge_app SpacesProduct.map ?_
  let z := SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ contraction)
  have hfin (i) : IsStronglyFinal (C.spaces.δ i ((homOfVertex ((homOfVertex G).app _ B).1).app _
      z.1)) := (congrArg IsStronglyFinal (δ_naturality_apply _ i z.1)).mp (hG B _)
  refine isInvertibleEdge_mk (a := (homOfVertex ((homOfVertex G).app _ B).1).app _ z.1)
    (b := (homOfVertex ((homOfVertex H).app _ B).1).app _ z.2) ?_
    (LocalizationExistence.isInvertibleEdge_app _ ?_)
  · obtain ⟨I⟩ := (IsStronglyFinal.isInvertibleEdge (hfin 1) (hfin 0)
      (Edge.mk' _)).nonempty_invStruct
    exact ⟨I⟩
  · exact (congrArg finPointed.{w + 1}.IsInvertibleEdge (InfinityCat.const_app_one (A := Δ[1]) k.2
      (SSet.yonedaEquiv (𝟙 Δ[1])))).mpr (isInvertibleEdge_σ k.2)

/-- **There is exactly one pairing with the zero group scheme.** -/
theorem hasUniqueMap_tensor {G : C.functors _⦋0⦌}
    (hG : ∀ B m, IsStronglyFinal ((homOfVertex ((homOfVertex G).app _ B).1).app _ m))
    (H : C.functors _⦋0⦌) (U : C.functors _⦋0⦌) :
    HasUniqueMap (C.tensor.app _ (G, H)) ((onSmash C).app _ U) :=
  .of_contraction contraction rfl ι₁_contraction (isInvertibleEdge_tensor C hG H)
    (isStronglyFinal_onSmash C U)

/-- **The zero pairing** of two functors. -/
theorem nonempty_cartierPairing (G H : C.functors _⦋0⦌) : Nonempty (C.CartierPairing G H) := by
  have hU := (vertex_mem_fullSubcomplex_iff_pred _ _).1 ((homOfVertex C.units).app _ C.base).2
  exact HasUniqueMap.nonempty_edge_of_contraction contraction rfl ι₁_contraction
    (isStronglyFinal_app_zero hU.1) _ (isStronglyFinal_onSmash C C.units)

/-- A functor with final values is final among the functors with a property. -/
theorem isStronglyFinal_of_app {K X : SSet.{u}} (P : ((ihom K).obj X) _⦋0⦌ → Prop)
    (x : (SSet.fullSubcomplex ((ihom K).obj X) P : SSet.{u}) _⦋0⦌)
    (hx : ∀ a, IsStronglyFinal ((homOfVertex x.1).app _ a)) : IsStronglyFinal x :=
  isStronglyFinal_fullSubcomplex_of_app {F | P F} x hx

/-- A functor with final values is final among the finite flat group schemes. -/
theorem isStronglyFinal_of_values {G : C.functors _⦋0⦌}
    (hG : ∀ B m, IsStronglyFinal ((homOfVertex ((homOfVertex G).app _ B).1).app _ m))
    (h : G ∈ C.finiteFlatGroupSchemes.obj _) :
    IsStronglyFinal (X := C.finiteFlatGroupSchemes) ⟨G, h⟩ :=
  isStronglyFinal_of_app C.IsFiniteFlatGroupScheme ⟨G, h⟩ fun B =>
    isStronglyFinal_of_app (fun F => IsSegalCommGroup (homOfVertex F)) _ (hG B)

/-- **The zero group scheme is its own Cartier dual.** -/
theorem isCartierDual_self {G : C.functors _⦋0⦌}
    (hG : ∀ B m, IsStronglyFinal ((homOfVertex ((homOfVertex G).app _ B).1).app _ m))
    (h : C.IsFiniteFlatGroupScheme G) : C.IsCartierDual G G := by
  obtain ⟨β⟩ := nonempty_cartierPairing C G G
  have hG' : G ∈ C.finiteFlatGroupSchemes.obj _ := (vertex_mem_fullSubcomplex_iff_pred _ _).2 h
  refine ⟨h, h, β, hG', ?_⟩
  have : Quasicategory (opFunctor.obj (biFunctors C)) := JoyalHorn.quasicategory_op
  have : Quasicategory (C.connective : SSet.{w + 1}) :=
    quasicategory_fullSubcomplex {F | IsSegalCommGroup (homOfVertex F)}
  have : Quasicategory (C.finiteFlatGroupSchemes : SSet.{w + 1}) :=
    quasicategory_fullSubcomplex {F | C.IsFiniteFlatGroupScheme F}
  have : Quasicategory (opFunctor.obj (C.finiteFlatGroupSchemes : SSet.{w + 1})) :=
    JoyalHorn.quasicategory_op
  refine HasUniqueMap.isUniversalArrow
    ((isStronglyFinal_iff_isStronglyInitial_op _).1 (isStronglyFinal_of_values C hG hG')) ?_ _
  intro y
  refine (congrArg (HasUniqueMap _) ?_).mp
    (hasUniqueMap_tensor C hG (opObjEquiv y).1 C.units).reverse
  exact congrArg (fun z => opObjEquiv.symm (C.tensor.app _ (z, (opObjEquiv y).1)))
    (SSet.const_app_vertex G (opObjEquiv y)).symm

end CartierDuality

end ComplementaryLemmas
