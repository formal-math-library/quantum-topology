/-
Families of monoidal products in the `Γ`-objects of commutative monoids.
-/
import Canon.Lemmas.HigherCat.ClosedCells
import Canon.Lemmas.HigherCat.ConstDiscreteObj
import Canon.Lemmas.HigherCat.ConstantPathsFibre
import Canon.Lemmas.HigherCat.DeloopGammaHoCat
import Canon.Lemmas.HigherCat.DeloopGammaMonoidal
import Canon.Lemmas.HigherCat.GammaMonoidComplete
import Canon.TensorCat.TC.Presentation

/-!
# Families of monoidal products in the `Γ`-objects of commutative monoids

The `Γ`-object of a commutative monoid that is constant in the simplicial directions has only
identity cells, so equal labels of an idempotent element form a family of monoidal products. In the
one with a single object the cells are elements and the product is the sum, so an element labels such
a family only up to identifications that it changes.

## Main results

* `AdditionalLemmas.ConformalNets.isSymmetricTensorFamily_gammaConst_const`: idempotent labels.
* `AdditionalLemmas.ConformalNets.isSymmetricTensorFamily_deloopGamma_const_iff`: one arrow as label.
* `AdditionalLemmas.ConformalNets.objMap_homSpaceArrow_idHom_eq`: identities in the space of arrows.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace TensorCat
open TensorCat.TCPresentation (homSpaceArrow)

universe w

namespace AdditionalLemmas.ConformalNets

/-- The identity arrow of an object, in the space of all arrows, is the degenerate arrow. -/
theorem objMap_homSpaceArrow_idHom_eq {n : ℕ} (X : NUpleSimplicialSpace.{w} (n + 1)) (x : X.Obj) :
    objMap (homSpaceArrow X x x) (X.idHom x) = X.idArrow x :=
  (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv (hoPullback.lift_fst _))

section Constant

variable {S : Type w} {n : ℕ}

/-- There is at most one arrow between two objects of a constant discrete space. -/
theorem subsingleton_homSpace_const_discrete
    (x y : (NUpleSimplicialSpace.const (n + 1) (discrete.obj S)).Obj) :
    Subsingleton ((NUpleSimplicialSpace.const (n + 1) (discrete.obj S)).homSpace x y).Obj := by
  have hZ : HasConstantPaths (discrete.obj S ⊗ discrete.obj S) :=
    (hasConstantPaths_discrete S).tensor (hasConstantPaths_discrete S)
  refine ⟨fun u v => hoPullback.fst_app_injective hZ _ _ ?_⟩
  have key : ∀ w' : ((NUpleSimplicialSpace.const (n + 1) (discrete.obj S)).homSpace x y).Obj,
      (hoPullback.fst _ _).app (op ⦋0⦌) w' = x := fun w' => by
    have h := congrArg (fun φ => φ.app (op ⦋0⦌) w') (hZ.hoPullback_condition
      ((lift ((NUpleSimplicialSpace.const (n + 1) (discrete.obj S)).curry.map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        ((NUpleSimplicialSpace.const (n + 1) (discrete.obj S)).curry.map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op (zeroIndex n)))
      ((lift ((NUpleSimplicialSpace.const (n + 1) (discrete.obj S)).objPoint x)
        ((NUpleSimplicialSpace.const (n + 1) (discrete.obj S)).objPoint y)).app
          (op (zeroIndex n))))
    exact congrArg Prod.fst h
  exact (key u).trans (key v).symm

/-- The homotopy category of a constant discrete space is thin. -/
theorem subsingleton_hom_hoCat_const_discrete
    (p q : hoCat (NUpleSimplicialSpace.const (n + 1) (discrete.obj S))) :
    Subsingleton (p ⟶ q) := by
  have key : ∀ {p q : hoCat (NUpleSimplicialSpace.const (n + 1) (discrete.obj S))} (f : p ⟶ q),
      ∃ h : p = q, f = eqToHom h := by
    intro p q f
    obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
    obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
    refine hoCat.hom_induction (X := NUpleSimplicialSpace.const (n + 1) (discrete.obj S))
      (P := fun {x y} g => ∃ h : hoCat.mk x = hoCat.mk y, g = eqToHom h) (fun x => ⟨rfl, rfl⟩)
      ?_ f
    rintro x y z g a ⟨h, rfl⟩
    obtain rfl : y = z := eq_of_homSpace_const_discrete a
    obtain rfl : a = _ := (subsingleton_homSpace_const_discrete y y).elim _ (idHom _ y)
    exact ⟨h, by rw [hoCat.homMk_idHom, Category.comp_id]⟩
  exact ⟨fun f g => by
    obtain ⟨h, rfl⟩ := key f
    obtain ⟨-, rfl⟩ := key g
    rfl⟩

variable {M : Type w} [AddCommMonoid M]

/-- **Equal labels of an idempotent element form a family of monoidal products** in the constant
`Γ`-object of a commutative monoid. -/
theorem isSymmetricTensorFamily_gammaConst_const {x : M} (hx : x + x = x) {T : Type*}
    {S : T → T → Type*} {B : Type*} (l r : B → T)
    (F G K : T → (((gammaConst (n + 1)).obj (AddCommMonCat.of M)).obj (1 : ℕ)).Obj)
    (hF : ∀ τ, F τ = fun _ => x) (hG : ∀ τ, G τ = fun _ => x) (hK : ∀ τ, K τ = fun _ => x)
    (Fm : ∀ {τ τ' : T}, S τ τ' →
      ((((gammaConst (n + 1)).obj (AddCommMonCat.of M)).obj (1 : ℕ)).homSpace (F τ) (F τ')).Obj)
    (Gm : ∀ {τ τ' : T}, S τ τ' →
      ((((gammaConst (n + 1)).obj (AddCommMonCat.of M)).obj (1 : ℕ)).homSpace (G τ) (G τ')).Obj)
    (Km : ∀ {τ τ' : T}, S τ τ' →
      ((((gammaConst (n + 1)).obj (AddCommMonCat.of M)).obj (1 : ℕ)).homSpace (K τ) (K τ')).Obj)
    (Fb : ∀ β : B,
      ((((gammaConst (n + 1)).obj (AddCommMonCat.of M)).obj (1 : ℕ)).homSpace
        (G (l β)) (F (r β))).Obj)
    (Gb : ∀ β : B,
      ((((gammaConst (n + 1)).obj (AddCommMonCat.of M)).obj (1 : ℕ)).homSpace
        (F (l β)) (G (r β))).Obj)
    (Kb : ∀ β : B,
      ((((gammaConst (n + 1)).obj (AddCommMonCat.of M)).obj (1 : ℕ)).homSpace
        (K (l β)) (K (r β))).Obj) :
    IsSymmetricTensorFamily ((gammaConst (n + 1)).obj (AddCommMonCat.of M)) l r F G K
      Fm Gm Km Fb Gb Kb := by
  let A := (gammaConst (n + 1)).obj (AddCommMonCat.of M)
  have hthin : ∀ p q : hoCat (A.obj (1 : ℕ)), Subsingleton (p ⟶ q) :=
    subsingleton_hom_hoCat_const_discrete (S := Fin 1 → M)
  let p : (A.obj (2 : ℕ)).Obj := fun _ => x
  have h₁ := gammaConst_map_segalMorphism (n := n + 1) 2 0 p (op (zeroIndex (n + 1))) (op ⦋0⦌)
  have h₂ := gammaConst_map_segalMorphism (n := n + 1) 2 1 p (op (zeroIndex (n + 1))) (op ⦋0⦌)
  have h₃ := (gammaConst_map_fold (n := n + 1) p (op (zeroIndex (n + 1))) (op ⦋0⦌)).trans
    (funext fun _ => hx)
  have hs : objMap (A.map swapMorphism) p = p := by
    change gammaPush (m := 2) (k := 2) swapMorphism.hom.toFun p = p
    funext j
    fin_cases j <;> simp [p, gammaPush, Fin.sum_univ_two, swapMorphism]
  exact ⟨(isSymmetricMonoidalComplete_gammaConst (n + 1) M).1, fun _ => hoCat.mk p,
    fun τ => eqToIso (congrArg hoCat.mk (h₁.trans (hF τ).symm)),
    fun τ => eqToIso (congrArg hoCat.mk (h₂.trans (hG τ).symm)),
    fun τ => eqToIso (congrArg hoCat.mk (h₃.trans (hK τ).symm)),
    fun _ => ⟨𝟙 _, (hthin _ _).elim _ _, (hthin _ _).elim _ _, (hthin _ _).elim _ _⟩,
    fun _ => ⟨eqToHom (congrArg hoCat.mk hs), (hthin _ _).elim _ _, (hthin _ _).elim _ _,
      (hthin _ _).elim _ _⟩⟩

end Constant

section Deloop

variable {M : Type w} [AddCommGroup M]

/-- **One arrow labels a family of monoidal products** without exchanges, in the `Γ`-object of a
commutative group with one object, exactly when identifications `c` of the products make up for it:
the product of the arrow with itself is its double. -/
theorem isSymmetricTensorFamily_deloopGamma_const_iff (x : M) {T : Type*} {S : T → T → Type*}
    {B : Type*} [IsEmpty B] {l r : B → T}
    {Fb Gb Kb : B → (((deloopGamma.obj (AddCommMonCat.of M)).obj (1 : ℕ)).homSpace
      (deloopGamma.point M 1) (deloopGamma.point M 1)).Obj} :
    IsSymmetricTensorFamily (n := 0) (deloopGamma.obj (AddCommMonCat.of M)) (S := S) l r
        (fun _ => deloopGamma.point M 1) (fun _ => deloopGamma.point M 1)
        (fun _ => deloopGamma.point M 1) (fun _ => deloopGamma.arrow M x)
        (fun _ => deloopGamma.arrow M x) (fun _ => deloopGamma.arrow M x) Fb Gb Kb ↔
      ∃ c : T → M, ∀ {τ τ' : T}, S τ τ' → x + x + c τ' = c τ + x := by
  have hfold : ∀ (y : Fin 2 → M) (j : Fin 1), gammaPush foldMorphism.hom.toFun y j = y 0 + y 1 :=
    fun y j => by
      obtain rfl : j = 0 := Subsingleton.elim _ _
      simp [gammaPush, Fin.sum_univ_two, foldMorphism]
  constructor
  · rintro ⟨-, t, a, b, c, h, -⟩
    refine ⟨fun τ => deloopGamma.hoTuple (c τ).hom 0 - deloopGamma.hoTuple (a τ).hom 0 -
      deloopGamma.hoTuple (b τ).hom 0, fun {τ τ'} s => ?_⟩
    obtain ⟨u, h₁, h₂, h₃⟩ := h s
    have e₁ := congrFun (congrArg deloopGamma.hoTuple h₁) 0
    have e₂ := congrFun (congrArg deloopGamma.hoTuple h₂) 0
    have e₃ := congrFun (congrArg deloopGamma.hoTuple h₃) 0
    simp only [deloopGamma.hoTuple_comp, deloopGamma.hoTuple_map, deloopGamma.hoTuple_homMk,
      deloopGamma.homEquiv_arrow, Pi.add_apply, gammaPush_segalMorphism, hfold] at e₁ e₂ e₃
    beta_reduce
    linear_combination (norm := module) e₃ - e₁ - e₂
  · rintro ⟨c, hc⟩
    let p := hoCat.mk (deloopGamma.point M 2)
    let q := hoCat.mk (deloopGamma.point M 1)
    obtain ⟨a, ha⟩ := deloopGamma.exists_iso_hoTuple_eq
      ((hoCat.map ((deloopGamma.obj (AddCommMonCat.of M)).map
        (SegalGamma.segalMorphism 2 0))).obj p) q 0
    obtain ⟨b, hb⟩ := deloopGamma.exists_iso_hoTuple_eq
      ((hoCat.map ((deloopGamma.obj (AddCommMonCat.of M)).map
        (SegalGamma.segalMorphism 2 1))).obj p) q 0
    choose d hd using fun z : M => deloopGamma.exists_iso_hoTuple_eq
      ((hoCat.map ((deloopGamma.obj (AddCommMonCat.of M)).map foldMorphism)).obj p) q fun _ => z
    obtain ⟨u, hu⟩ := deloopGamma.exists_hoTuple_eq p p fun _ => x
    refine ⟨isSymmetricMonoidal_deloopGamma M, fun _ => p, fun _ => a, fun _ => b,
      fun τ => d (c τ), fun {τ τ'} s => ⟨u, deloopGamma.hoTuple_injective (funext fun j => ?_),
        deloopGamma.hoTuple_injective (funext fun j => ?_),
        deloopGamma.hoTuple_injective (funext fun j => ?_)⟩, fun β => isEmptyElim β⟩
    · simp [deloopGamma.hoTuple_comp, deloopGamma.hoTuple_map, deloopGamma.hoTuple_homMk,
        deloopGamma.homEquiv_arrow, gammaPush_segalMorphism, hu, ha]
    · simp [deloopGamma.hoTuple_comp, deloopGamma.hoTuple_map, deloopGamma.hoTuple_homMk,
        deloopGamma.homEquiv_arrow, gammaPush_segalMorphism, hu, hb]
    · simp [deloopGamma.hoTuple_comp, deloopGamma.hoTuple_map, deloopGamma.hoTuple_homMk,
        deloopGamma.homEquiv_arrow, hfold, hu, hd, hc s]

end Deloop

end AdditionalLemmas.ConformalNets
