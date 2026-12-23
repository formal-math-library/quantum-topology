import Canon.Lemmas.HigherCat.ConstantPathsFibre
import Canon.Lemmas.HigherCat.ConstDiscreteObj
import Canon.Lemmas.HigherCat.GammaMonoidComplete
import Canon.Lemmas.HigherCat.HoCat
import Canon.Lemmas.HigherCat.LoopToRelNatural
import Canon.TensorCat.TC.Presentation

/-!
# Labels in a commutative monoid with only identities above its elements

A commutative monoid `M` gives a symmetric monoidal 3-category whose objects are the elements of
`M` and whose higher cells are identities, `HigherCat.gammaConst`. One element `a` and its
identities label the finite tensor categories and their cells so that the monoidal product is the
Deligne tensor product and the unit is the category of vector spaces, in the sense of
`TensorCat.IsDeligneMonoidal`, exactly when `a = 0`: an idempotent `a` that is not `0` would
satisfy all clauses but the one on the unit.

## Main results

* `ComplementaryLemmas.TCPresentation.isSymmetricTensorFamily_gammaConst`: an idempotent element and its
  identities form a family of monoidal products.
* `ComplementaryLemmas.TCPresentation.isDeligneMonoidal_gammaConst_iff_eq_zero`.
-/

namespace ComplementaryLemmas.TCPresentation

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace TensorCat
open TensorCat.TCPresentation (homSpaceArrow)

universe w

section ConstDiscrete

variable {S : Type w} {n : ℕ}

/-- In a constant uple space at a discrete simplicial set there is at most one arrow between two
objects. -/
theorem subsingleton_homSpace_const (x y : (const (n + 1) (discrete.obj S)).Obj) :
    Subsingleton ((const (n + 1) (discrete.obj S)).homSpace x y).Obj := by
  have hZ : HasConstantPaths (discrete.obj S ⊗ discrete.obj S) :=
    (hasConstantPaths_discrete S).tensor (hasConstantPaths_discrete S)
  refine ⟨fun u v => hoPullback.fst_app_injective hZ _ _ ?_⟩
  have key : ∀ u : ((const (n + 1) (discrete.obj S)).homSpace x y).Obj,
      (hoPullback.fst _ _).app (op ⦋0⦌) u = x := fun u =>
    congrArg Prod.fst (congrArg (fun φ => φ.app (op ⦋0⦌) u) (hZ.hoPullback_condition
      ((lift ((const (n + 1) (discrete.obj S)).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        ((const (n + 1) (discrete.obj S)).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app
          (op (zeroIndex n)))
      ((lift ((const (n + 1) (discrete.obj S)).objPoint x)
        ((const (n + 1) (discrete.obj S)).objPoint y)).app (op (zeroIndex n)))))
  exact (key u).trans (key v).symm

/-- The homotopy category of a constant uple space at a discrete simplicial set has at most one
morphism between two objects. -/
theorem subsingleton_hom_hoCat_const (p q : hoCat (const (n + 1) (discrete.obj S))) :
    Subsingleton (p ⟶ q) := by
  have key : ∀ {p q : hoCat (const (n + 1) (discrete.obj S))} (f : p ⟶ q),
      ∃ h : p = q, f = eqToHom h := by
    intro p q f
    obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
    obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
    refine hoCat.hom_induction (X := const (n + 1) (discrete.obj S))
      (P := fun {x y} g => ∃ h : hoCat.mk x = hoCat.mk y, g = eqToHom h) (fun x => ⟨rfl, rfl⟩)
      ?_ f
    rintro x y z g a ⟨h, rfl⟩
    obtain rfl : y = z := eq_of_homSpace_const_discrete a
    obtain rfl : a = _ := (subsingleton_homSpace_const y y).elim _ (idHom _ y)
    exact ⟨h, by rw [hoCat.homMk_idHom, Category.comp_id]⟩
  refine ⟨fun f g => ?_⟩
  obtain ⟨h, rfl⟩ := key f
  obtain ⟨-, rfl⟩ := key g
  rfl

end ConstDiscrete

variable {M : Type w} [AddCommMonoid M]

/-- In the `Γ`-object of a commutative monoid, constant in the multi-index, cells that are all
labelled by one idempotent element form a family of monoidal products. -/
theorem isSymmetricTensorFamily_gammaConst {n : ℕ} {x : M} (hx : x + x = x) {T : Type*}
    {S : T → T → Type*} {B : Type*} (l r : B → T)
    (F G K : T → (((gammaConst (n + 1)).obj (AddCommMonCat.of M)).obj (1 : ℕ)).Obj)
    (hF : ∀ τ, F τ = fun _ => x) (hG : ∀ τ, G τ = fun _ => x) (hK : ∀ τ, K τ = fun _ => x)
    (Fm : ∀ {τ τ' : T}, S τ τ' →
      ((((gammaConst (n + 1)).obj (AddCommMonCat.of M)).obj (1 : ℕ)).homSpace (F τ) (F τ')).Obj)
    (Gm : ∀ {τ τ' : T}, S τ τ' →
      ((((gammaConst (n + 1)).obj (AddCommMonCat.of M)).obj (1 : ℕ)).homSpace (G τ) (G τ')).Obj)
    (Km : ∀ {τ τ' : T}, S τ τ' →
      ((((gammaConst (n + 1)).obj (AddCommMonCat.of M)).obj (1 : ℕ)).homSpace (K τ) (K τ')).Obj)
    (Fb : ∀ β : B, ((((gammaConst (n + 1)).obj (AddCommMonCat.of M)).obj (1 : ℕ)).homSpace
      (G (l β)) (F (r β))).Obj)
    (Gb : ∀ β : B, ((((gammaConst (n + 1)).obj (AddCommMonCat.of M)).obj (1 : ℕ)).homSpace
      (F (l β)) (G (r β))).Obj)
    (Kb : ∀ β : B, ((((gammaConst (n + 1)).obj (AddCommMonCat.of M)).obj (1 : ℕ)).homSpace
      (K (l β)) (K (r β))).Obj) :
    IsSymmetricTensorFamily ((gammaConst (n + 1)).obj (AddCommMonCat.of M)) l r F G K
      Fm Gm Km Fb Gb Kb := by
  let A := (gammaConst (n + 1)).obj (AddCommMonCat.of M)
  have hthin : ∀ p q : hoCat (A.obj (1 : ℕ)), Subsingleton (p ⟶ q) :=
    subsingleton_hom_hoCat_const (S := Fin 1 → M)
  let p : (A.obj (2 : ℕ)).Obj := fun _ => x
  have h₁ := gammaConst_map_segalMorphism (n := n + 1) 2 0 p (op (zeroIndex (n + 1))) (op ⦋0⦌)
  have h₂ := gammaConst_map_segalMorphism (n := n + 1) 2 1 p (op (zeroIndex (n + 1))) (op ⦋0⦌)
  have h₃ := (gammaConst_map_fold (n := n + 1) p (op (zeroIndex (n + 1))) (op ⦋0⦌)).trans
    (funext fun _ => hx)
  have hs : objMap (A.map swapMorphism) p = p := by
    change gammaPush (m := 2) (k := 2) swapMorphism.hom.toFun p = p
    funext j
    fin_cases j <;> simp [gammaPush, Fin.sum_univ_two, swapMorphism, p]
  exact ⟨(isSymmetricMonoidalComplete_gammaConst (n + 1) M).1, fun _ => hoCat.mk p,
    fun τ => eqToIso (congrArg hoCat.mk (h₁.trans (hF τ).symm)),
    fun τ => eqToIso (congrArg hoCat.mk (h₂.trans (hG τ).symm)),
    fun τ => eqToIso (congrArg hoCat.mk (h₃.trans (hK τ).symm)),
    fun _ => ⟨𝟙 _, (hthin _ _).elim _ _, (hthin _ _).elim _ _, (hthin _ _).elim _ _⟩,
    fun _ => ⟨eqToHom (congrArg hoCat.mk hs), (hthin _ _).elim _ _, (hthin _ _).elim _ _,
      (hthin _ _).elim _ _⟩⟩

/-- The identity arrow of an object, in the space of all arrows, is the degenerate arrow. -/
theorem objMap_homSpaceArrow_idHom {n : ℕ} (X : NUpleSimplicialSpace.{w} (n + 1)) (x : X.Obj) :
    objMap (homSpaceArrow X x x) (X.idHom x) = X.idArrow x :=
  (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv (hoPullback.lift_fst _))

/-- Equal objects are equivalent. -/
theorem isEquivalentObj_of_eq {n : ℕ} (X : NUpleSimplicialSpace.{w} (n + 1)) {x y : X.Obj}
    (h : x = y) : IsEquivalentObj X x y := by
  subst h
  have h1 : ∃ t : (X.compSpace x x x).Obj,
      Quot.mk (IsEquivalentObj _) (objMap (X.compFirst x x x) t) = Quot.mk _ (X.idHom x) ∧
      Quot.mk (IsEquivalentObj _) (objMap (X.compSecond x x x) t) = Quot.mk _ (X.idHom x) ∧
      Quot.mk (IsEquivalentObj _) (objMap (X.compComposite x x x) t) = Quot.mk _ (X.idHom x) :=
    ⟨X.idComp x, congrArg _ (compFirst_idComp X x), congrArg _ (compSecond_idComp X x),
      congrArg _ (compComposite_idComp X x)⟩
  exact ⟨_, _, h1, h1⟩

/-- In the symmetric monoidal 3-category of a commutative monoid with only identities above its
elements, the element `a` and its identities label the finite tensor categories with their Deligne
tensor product and its unit exactly when `a = 0`. -/
theorem isDeligneMonoidal_gammaConst_iff_eq_zero (k : Type w) [Field k] [PerfectField k] (a : M) :
    let A := (gammaConst 3).obj (AddCommMonCat.of M)
    let x : (A.obj (1 : ℕ)).Obj := gammaConst.ofElement 3 _ a
    IsDeligneMonoidal (k := k) A (fun _ => x) (fun _ => (A.obj (1 : ℕ)).idHom x)
      (fun _ => (oneHom (A.obj (1 : ℕ)) x x).idHom ((A.obj (1 : ℕ)).idHom x))
      (fun _ => (twoHom (A.obj (1 : ℕ)) ((A.obj (1 : ℕ)).idHom x)
        ((A.obj (1 : ℕ)).idHom x)).idHom
        ((oneHom (A.obj (1 : ℕ)) x x).idHom ((A.obj (1 : ℕ)).idHom x))) ↔ a = 0 := by
  intro A x
  constructor
  · rintro ⟨-, ⟨-, e, h⟩, -⟩
    have e₀ := eq_of_isEquivalentObj_const_discrete (S := Fin 1 → M) h
    exact (congrFun ((gammaConst_map_fromZero e _ _).symm.trans e₀) 0).symm
  · rintro rfl
    refine ⟨(isSymmetricMonoidalComplete_gammaConst 3 M).1,
      ⟨(isSymmetricMonoidalComplete_gammaConst 3 M).1, Fin.elim0, ?_⟩,
      isSymmetricTensorFamily_gammaConst (n := 2) (add_zero 0) _ _ _ _ _ (fun _ => rfl)
        (fun _ => rfl) (fun _ => rfl) _ _ _ _ _ _, fun TC TD => ?_, fun E E' => ?_⟩
    · exact isEquivalentObj_of_eq _ (gammaConst_map_fromZero Fin.elim0 _ _)
    · refine isSymmetricTensorFamily_gammaConst (M := M) (n := 1) (x := 0) (add_zero 0) _ _ _ _ _
        ?_ ?_ ?_ _ _ _ _ _ _ <;> exact fun _ => objMap_homSpaceArrow_idHom _ x
    · refine isSymmetricTensorFamily_gammaConst (M := M) (n := 0) (x := 0) (add_zero 0) _ _ _ _ _
        ?_ ?_ ?_ _ _ _ _ _ _ <;> exact fun _ => ((congrArg (objMap _)
          (objMap_homSpaceArrow_idHom _ _)).trans (objMap_idArrow _ _)).trans
            (congrArg _ (objMap_homSpaceArrow_idHom _ x))

end ComplementaryLemmas.TCPresentation
