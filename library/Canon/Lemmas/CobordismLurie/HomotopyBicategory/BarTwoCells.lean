import Canon.Lemmas.HigherCat.BarHom
import Canon.Lemmas.HigherCat.LoopDelooping

/-!
# The 2-morphisms of a twofold bar construction

In the twofold bar construction of the natural numbers two different numbers give two different
components of arrows of the space of arrows.

## Main results

* `CobordismLurie.exists_two_cells_bar`.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace CobordismLurie

/-- The arrow under the image of a point of a space of arrows is the image of the arrow under
it. -/
theorem homSpaceMap_app_fst {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + 1)} (f : X ⟶ Y)
    (a b : X.Obj) (K : (Fin n → SimplexCategory)ᵒᵖ) (p : ((X.homSpace a b).obj K) _⦋0⦌) :
    ((hoPullbackFunctor.fst _ _ : Y.homSpace (objMap f a) (objMap f b) ⟶ Y.curry.obj (op ⦋1⦌)).app
        K).app (op ⦋0⦌) (((homSpaceMap f a b).app K).app (op ⦋0⦌) p) =
      (((curryMap f).app (op ⦋1⦌)).app K).app (op ⦋0⦌)
        (((hoPullbackFunctor.fst _ _ : X.homSpace a b ⟶ X.curry.obj (op ⦋1⦌)).app K).app (op ⦋0⦌)
          p) := by
  have h : homSpaceMap f a b ≫
      (hoPullbackFunctor.fst _ _ : Y.homSpace (objMap f a) (objMap f b) ⟶ Y.curry.obj (op ⦋1⦌)) =
      (hoPullbackFunctor.fst _ _ : X.homSpace a b ⟶ X.curry.obj (op ⦋1⦌)) ≫
        (curryMap f).app (op ⦋1⦌) := hoPullbackFunctor.map_fst _ _ _ _ _
  exact congrArg (fun t => (t.app K).app (op ⦋0⦌) p) h

/-- Two components in a discrete simplicial set are equal only for equal points. -/
theorem eq_of_π₀_mk_discrete_eq {S : Type u} {a b : (discrete.obj S) _⦋0⦌}
    (h : (SSet.π₀.mk a : SSet.π₀ (discrete.obj S)) = SSet.π₀.mk b) : a = b := by
  obtain ⟨e⟩ := (nonempty_edge_of_π₀_mk_eq _ h)
  exact e.src_eq.symm.trans e.tgt_eq

/-- An isomorphism of simplicial sets undoes its inverse on vertices. -/
theorem iso_app_inv_hom {S T : SSet.{u}} (e : S ≅ T) (p : T _⦋0⦌) :
    e.hom.app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) p) = p :=
  congrArg (fun t => t.app (op ⦋0⦌) p) e.inv_hom_id

/-- Points of a space of arrows with arrows in different components stay in different components
under an isomorphism. -/
theorem homSpaceMap_inv_ne {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + 1)} (e : X ≅ Y)
    (a b : Y.Obj) (K : (Fin n → SimplexCategory)ᵒᵖ) (p q : ((Y.homSpace a b).obj K) _⦋0⦌)
    (hpq : (SSet.π₀.mk (((hoPullbackFunctor.fst _ _ :
        Y.homSpace a b ⟶ Y.curry.obj (op ⦋1⦌)).app K).app (op ⦋0⦌) p) :
          SSet.π₀ ((Y.curry.obj (op ⦋1⦌)).obj K)) ≠
      SSet.π₀.mk (((hoPullbackFunctor.fst _ _ :
        Y.homSpace a b ⟶ Y.curry.obj (op ⦋1⦌)).app K).app (op ⦋0⦌) q)) :
    (SSet.π₀.mk (((homSpaceMap e.inv a b).app K).app (op ⦋0⦌) p) :
        SSet.π₀ ((X.homSpace (objMap e.inv a) (objMap e.inv b)).obj K)) ≠
      SSet.π₀.mk (((homSpaceMap e.inv a b).app K).app (op ⦋0⦌) q) := by
  intro h
  apply hpq
  let back : (X.homSpace (objMap e.inv a) (objMap e.inv b)).obj K ⟶
      (Y.curry.obj (op ⦋1⦌)).obj K :=
    (hoPullbackFunctor.fst _ _ : X.homSpace (objMap e.inv a) (objMap e.inv b) ⟶
      X.curry.obj (op ⦋1⦌)).app K ≫ ((curryMap e.hom).app (op ⦋1⦌)).app K
  have hc : curryMap e.inv ≫ curryMap e.hom = 𝟙 Y.curry := by
    ext k L m x
    exact congrArg (fun t : Y ⟶ Y => (t.app (op ((consFunctor n).obj (k.unop, L.unop)))).app m x)
      e.inv_hom_id
  have key : ∀ r, back.app (op ⦋0⦌) (((homSpaceMap e.inv a b).app K).app (op ⦋0⦌) r) =
      ((hoPullbackFunctor.fst _ _ : Y.homSpace a b ⟶ Y.curry.obj (op ⦋1⦌)).app K).app (op ⦋0⦌)
        r := fun r =>
    (congrArg (((curryMap e.hom).app (op ⦋1⦌)).app K |>.app (op ⦋0⦌))
      (homSpaceMap_app_fst e.inv a b K r)).trans
      (congrArg (fun t : Y.curry ⟶ Y.curry => ((t.app (op ⦋1⦌)).app K).app (op ⦋0⦌)
        (((hoPullbackFunctor.fst _ _ : Y.homSpace a b ⟶ Y.curry.obj (op ⦋1⦌)).app K).app (op ⦋0⦌)
          r)) hc)
  have h' := congrArg (SSet.mapπ₀ back) h
  rwa [SSet.mapπ₀_mk, SSet.mapπ₀_mk, key, key] at h'

variable {n : ℕ} (A : Type u) [AddCommMonoid A]

/-- Arrows of a bar construction with different labellings lie in different components. -/
theorem bar_fst_ne (x y : (bar (n + 1) A).Obj) (K : (Fin n → SimplexCategory)ᵒᵖ)
    {c d : ((bar n A).obj K) _⦋0⦌} (hcd : c ≠ d) :
    (SSet.π₀.mk ((hoPullback.fst (barEndsMap A K) (barEndsPoint A x y K)).app (op ⦋0⦌)
        ((barHomLevelIso A x y K).inv.app (op ⦋0⦌) c)) :
      SSet.π₀ (discrete.obj ((barSet (n + 1) A).obj (op ((consFunctor n).obj (⦋1⦌, K.unop)))))) ≠
    SSet.π₀.mk ((hoPullback.fst (barEndsMap A K) (barEndsPoint A x y K)).app (op ⦋0⦌)
        ((barHomLevelIso A x y K).inv.app (op ⦋0⦌) d)) := fun h =>
  hcd ((iso_app_inv_hom (barHomLevelIso A x y K) c).symm.trans
    ((barHomLevelIso_hom_app A x y K _).trans
      ((congrArg (barSet.suspEquiv A K.unop) (eq_of_π₀_mk_discrete_eq h)).trans
        ((barHomLevelIso_hom_app A x y K _).symm.trans
          (iso_app_inv_hom (barHomLevelIso A x y K) d)))))

/-- Two different labellings give two components of arrows over one 1-morphism. -/
theorem exists_two_cells_bar_of_ne (x : (bar (n + 2) A).Obj)
    (K : (Fin n → SimplexCategory)ᵒᵖ) {c d : (barSet n A).obj K} (hcd : c ≠ d) :
    ∃ W : ((bar (n + 2) A).homSpace x x).Obj, ∃ u v : SSet.π₀
      ((((bar (n + 2) A).homSpace x x).homSpace W W).obj K), u ≠ v :=
  let z : (bar (n + 1) A).Obj := barSet.zero A (zeroIndex (n + 1))
  ⟨objMap (barHomIso (n := n + 1) A x x).inv z, _, _,
    homSpaceMap_inv_ne (n := n) (X := (bar (n + 2) A).homSpace x x) (Y := bar (n + 1) A)
      (barHomIso (n := n + 1) A x x) z z K ((barHomLevelIso (n := n) A z z K).inv.app (op ⦋0⦌) c)
      ((barHomLevelIso (n := n) A z z K).inv.app (op ⦋0⦌) d) (bar_fst_ne (n := n) A z z K hcd)⟩

/-- Over some 1-morphism of the twofold bar construction of the natural numbers lie two different
components of arrows. -/
theorem exists_two_cells_bar (x : (bar (0 + 2) ℕ).Obj) :
    ∃ W : ((bar (0 + 2) ℕ).homSpace x x).Obj, ∃ u v : SSet.π₀
      ((((bar (0 + 2) ℕ).homSpace x x).homSpace W W).obj (op (zeroIndex 0))), u ≠ v := by
  have two : ∀ k : Fin 0 → SimplexCategory, k = (fun _ => ⦋1⦌) →
      ∃ a b : (barSet 0 ℕ).obj (op k), a ≠ b := by
    rintro _ rfl
    exact ⟨(barSet.cubeEquiv (k := 0) ℕ).symm 0, (barSet.cubeEquiv (k := 0) ℕ).symm 1,
      fun h => absurd ((barSet.cubeEquiv (k := 0) ℕ).symm.injective h) (by decide)⟩
  obtain ⟨a, b, hab⟩ := two (zeroIndex 0) (funext fun i => i.elim0)
  exact exists_two_cells_bar_of_ne (n := 0) ℕ x (op (zeroIndex 0)) (c := a) (d := b) hab

end CobordismLurie
