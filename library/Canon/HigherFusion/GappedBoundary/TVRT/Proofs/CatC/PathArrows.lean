/-
Edges with paths from their ends in the homotopy category.
-/
import Canon.FusionFieldTheory.Proofs.RotationSphere.PathMorphisms
import Canon.Lemmas.HigherCat.EdgeClass

/-!
# Edges with paths from their ends

An arrow of an (n+1)-uple simplicial space is an edge with paths of objects from its ends.  In the
homotopy category, without a Segal condition, its class is that of the edge between the morphisms of
the two paths, and an edge which moves in a family gives a commutative square.

## Main definitions

* `FurtherProofs.CatC.homWithPaths`: the class of an edge with paths.

## Main results

* `FurtherProofs.CatC.isIso_homOfPath`: the morphism of a path is invertible.
* `FurtherProofs.CatC.homOfPath_comp_homWithPaths`: the class in terms of the edge and the paths.
* `FurtherProofs.CatC.homOfPath_comp_homOfEdge`: the square of a moving edge.
-/

open CategoryTheory HigherCat Simplicial Opposite HigherCat.NUpleSimplicialSpace MonoidalCategory
  CartesianMonoidalCategory

universe u

noncomputable section

namespace FurtherProofs.CatC

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)} {x y z : X.Obj}

/-- The class of an edge with paths from its ends to two objects. -/
def homWithPaths (e : (X.zeroSlice _⦋1⦌) _⦋0⦌) (p q : Δ[1] ⟶ X.zeroSlice _⦋0⦌)
    (hp₀ : intervalVertex 0 ≫ p = SSet.const (edgeSource X.zeroSlice e))
    (hp₁ : intervalVertex 1 ≫ p = SSet.const (X.objZero x))
    (hq₀ : intervalVertex 0 ≫ q = SSet.const (edgeTarget X.zeroSlice e))
    (hq₁ : intervalVertex 1 ≫ q = SSet.const (X.objZero y)) : hoCat.mk x ⟶ hoCat.mk y :=
  hoCat.homMk (x := x) (y := y) (SSet.yonedaEquiv (mapSpace.pathPoint X.zeroSlice e p q hp₀ hp₁
    hq₀ hq₁) : (mapSpace X.zeroSlice (X.objZero x) (X.objZero y)) _⦋0⦌)

/-- Every morphism given by an arrow is the class of an edge with paths. -/
theorem exists_homWithPaths_eq (a : (X.homSpace x y).Obj) :
    ∃ (e : (X.zeroSlice _⦋1⦌) _⦋0⦌) (p q : Δ[1] ⟶ X.zeroSlice _⦋0⦌) (hp₀ : _) (hp₁ : _) (hq₀ : _)
      (hq₁ : _), hoCat.homMk a = homWithPaths (x := x) (y := y) e p q hp₀ hp₁ hq₀ hq₁ := by
  obtain ⟨e, p, q, hp₀, hp₁, hq₀, hq₁, h⟩ := mapSpace.exists_eq_pathPoint X.zeroSlice
    (x := X.objZero x) (y := X.objZero y) (SSet.yonedaEquiv.symm a)
  exact ⟨e, p, q, hp₀, hp₁, hq₀, hq₁, congrArg hoCat.homMk
    ((SSet.yonedaEquiv.apply_symm_apply a).symm.trans (congrArg SSet.yonedaEquiv h))⟩

/-- With constant paths the class is that of the edge. -/
theorem homWithPaths_const (e : (X.zeroSlice _⦋1⦌) _⦋0⦌)
    (hs : edgeSource X.zeroSlice e = X.objZero x) (ht : edgeTarget X.zeroSlice e = X.objZero y)
    (hp₀ hp₁ hq₀ hq₁) :
    homWithPaths (x := x) (y := y) e (SSet.const (X.objZero x)) (SSet.const (X.objZero y))
      hp₀ hp₁ hq₀ hq₁ = hoCat.homOfEdge e hs ht :=
  congrArg hoCat.homMk (mapSpace.yonedaEquiv_pathPoint_const X.zeroSlice e hs ht)

/-- A triangle with paths from its vertices composes the classes of its edges. -/
theorem homWithPaths_comp (t : (X.zeroSlice _⦋2⦌) _⦋0⦌) {a b c : (X.zeroSlice _⦋1⦌) _⦋0⦌}
    (ha : (X.zeroSlice.δ 2).app (op ⦋0⦌) t = a) (hb : (X.zeroSlice.δ 0).app (op ⦋0⦌) t = b)
    (hc : (X.zeroSlice.δ 1).app (op ⦋0⦌) t = c) {p q r : Δ[1] ⟶ X.zeroSlice _⦋0⦌}
    (hpa hp₁ hqa hq₁ hqb hrb hr₁ hpc hrc) :
    homWithPaths (x := x) (y := y) a p q hpa hp₁ hqa hq₁ ≫
        homWithPaths (x := y) (y := z) b q r hqb hq₁ hrb hr₁ =
      homWithPaths (x := x) (y := z) c p r hpc hp₁ hrc hr₁ := by
  subst ha hb hc
  let w := compSpace.pathPoint X.zeroSlice (x := X.objZero x) (y := X.objZero y)
    (z := X.objZero z) t p q r
    (hpa.trans (congrArg SSet.const (edgeSource_δ X.zeroSlice t 2))) hp₁
    (hqa.trans (congrArg SSet.const (edgeTarget_δ X.zeroSlice t 2))) hq₁
    (hrb.trans (congrArg SSet.const (edgeTarget_δ X.zeroSlice t 0))) hr₁
  have k := hoCat.homMk_comp (X := X) (x := x) (y := y) (z := z) (SSet.yonedaEquiv w)
  have c₁ : objMap (X.compFirst x y z) (SSet.yonedaEquiv w) = _ :=
    (SSet.yonedaEquiv_comp w _).symm.trans (congrArg SSet.yonedaEquiv
      (compSpace.pathPoint_first X.zeroSlice _ _ _ _ _ _ _ _ _ _))
  have c₂ : objMap (X.compSecond x y z) (SSet.yonedaEquiv w) = _ :=
    (SSet.yonedaEquiv_comp w _).symm.trans (congrArg SSet.yonedaEquiv
      (compSpace.pathPoint_second X.zeroSlice _ _ _ _ _ _ _ _ _ _))
  have c₃ : objMap (X.compComposite x y z) (SSet.yonedaEquiv w) = _ :=
    (SSet.yonedaEquiv_comp w _).symm.trans (congrArg SSet.yonedaEquiv
      (compSpace.pathPoint_composite X.zeroSlice _ _ _ _ _ _ _ _ _ _))
  rw [c₁, c₂, c₃] at k
  exact k

/-- A path of the ends of a moving edge slides the edge along. -/
theorem homWithPaths_of_moving (η : Δ[1] ⟶ X.zeroSlice _⦋1⦌) {e e' : (X.zeroSlice _⦋1⦌) _⦋0⦌}
    (h₀ : intervalVertex 0 ≫ η = SSet.const e) (h₁ : intervalVertex 1 ≫ η = SSet.const e')
    {p q : Δ[1] ⟶ X.zeroSlice _⦋0⦌}
    (hp : η ≫ X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op = p)
    (hq : η ≫ X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op = q)
    (hs : edgeSource X.zeroSlice e' = X.objZero x) (ht : edgeTarget X.zeroSlice e' = X.objZero y)
    (hp₀ hp₁ hq₀ hq₁) :
    homWithPaths (x := x) (y := y) e p q hp₀ hp₁ hq₀ hq₁ = hoCat.homOfEdge e' hs ht := by
  have hv : ∀ {r : Δ[1] ⟶ X.zeroSlice _⦋0⦌} {w : (X.zeroSlice _⦋0⦌) _⦋0⦌},
      intervalVertex 1 ≫ r = SSet.const w →
        SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) ≫ r = (SSet.const w : Δ[1] ⟶ _) := by
    intro r w h
    rw [← SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from Δ[1])
      (SSet.stdSimplex.obj₀Equiv.symm 1), Category.assoc]
    exact (congrArg (_ ≫ ·) h).trans (SSet.comp_const _ _)
  have w₀ : η ≫ lift (X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) =
      MonoidalClosed.curry (intervalMax ≫ lift p q) ≫ pathSpace.ev _ 0 := by
    rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, pathSpace.incl,
      reassoc_of% lift_const_zero_id_intervalMax, comp_lift, hp, hq]
  have w₁ : SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫
      (lift (SSet.const (X.objZero x)) (SSet.const (X.objZero y)) :
        Δ[0] ⟶ X.zeroSlice _⦋0⦌ ⊗ X.zeroSlice _⦋0⦌) =
      MonoidalClosed.curry (intervalMax ≫ lift p q) ≫ pathSpace.ev _ 1 := by
    rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, pathSpace.incl,
      reassoc_of% lift_const_one_id_intervalMax, comp_lift, comp_lift, hv hp₁, hv hq₁,
      SSet.comp_const, SSet.comp_const]
  let E : Δ[1] ⟶ mapSpace X.zeroSlice (X.objZero x) (X.objZero y) :=
    hoPullback.mk η (SSet.stdSimplex.isTerminalObj₀.from Δ[1])
      (MonoidalClosed.curry (intervalMax ≫ lift p q)) w₀ w₁
  rw [← homWithPaths_const e' hs ht ((SSet.comp_const _ _).trans (congrArg SSet.const hs.symm))
    (SSet.comp_const _ _) ((SSet.comp_const _ _).trans (congrArg SSet.const ht.symm))
    (SSet.comp_const _ _)]
  refine hoCat.homMk_eq_of_isEquivalentObj (isEquivalentObj_of_edge _ (edgeOfEndpoints E ?_ ?_))
  · refine (hoPullback.comp_mk _ _ _ _ _ _).trans (hoPullback.mk_congr _ _ h₀
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_)
    exact pathSpace.vertex_zero_comp_curry_intervalMax _
  · refine (hoPullback.comp_mk _ _ _ _ _ _).trans (hoPullback.mk_congr _ _ h₁
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_)
    refine (pathSpace.vertex_one_comp_curry_intervalMax _).trans ?_
    have h : intervalVertex 1 ≫ lift p q = (SSet.const (X.objZero x, X.objZero y) :
        Δ[0] ⟶ X.zeroSlice _⦋0⦌ ⊗ X.zeroSlice _⦋0⦌) := by
      rw [comp_lift, hp₁, hq₁]
      rfl
    exact (congrArg (· ≫ pathSpace.const _) h).trans (pathSpace.const_comp_const _)

/-- A face of a degenerate triangle. -/
private theorem δ_σ_of_eq (i : Fin 3) (j : Fin 2) {f : ⦋1⦌ ⟶ ⦋1⦌}
    (h : SimplexCategory.δ i ≫ SimplexCategory.σ j = f) (e : (X.zeroSlice _⦋1⦌) _⦋0⦌) :
    (X.zeroSlice.δ i).app (op ⦋0⦌) ((X.zeroSlice.σ j).app (op ⦋0⦌) e) =
      (X.zeroSlice.map f.op).app (op ⦋0⦌) e := by
  simp only [SimplicialObject.δ, SimplicialObject.σ, ← NatTrans.comp_app_apply,
    ← Functor.map_comp, ← op_comp, h]

/-- A whole face of a degenerate triangle. -/
private theorem δ_σ_eq_self (i : Fin 3) (j : Fin 2)
    (h : SimplexCategory.δ i ≫ SimplexCategory.σ j = 𝟙 ⦋1⦌) (e : (X.zeroSlice _⦋1⦌) _⦋0⦌) :
    (X.zeroSlice.δ i).app (op ⦋0⦌) ((X.zeroSlice.σ j).app (op ⦋0⦌) e) = e := by
  rw [δ_σ_of_eq i j h, op_id, X.zeroSlice.map_id]
  rfl

/-- A degenerate face of a degenerate triangle. -/
private theorem δ_σ_eq_σ (i : Fin 3) (j v : Fin 2)
    (h : SimplexCategory.δ i ≫ SimplexCategory.σ j =
      SimplexCategory.σ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (e : (X.zeroSlice _⦋1⦌) _⦋0⦌) :
    (X.zeroSlice.δ i).app (op ⦋0⦌) ((X.zeroSlice.σ j).app (op ⦋0⦌) e) =
      (X.zeroSlice.σ 0).app (op ⦋0⦌)
        ((X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app (op ⦋0⦌) e) := by
  rw [δ_σ_of_eq i j h, op_comp, X.zeroSlice.map_comp]
  rfl

/-- The morphism of a path followed by the class of an edge with paths. -/
theorem homOfPath_comp_homWithPaths (e : (X.zeroSlice _⦋1⦌) _⦋0⦌) {s t : X.Obj}
    (hs : edgeSource X.zeroSlice e = X.objZero s) (ht : edgeTarget X.zeroSlice e = X.objZero t)
    {p q : Δ[1] ⟶ X.zeroSlice _⦋0⦌} (hp : intervalVertex 0 ≫ p = SSet.const (X.objZero s))
    (hp₁ : intervalVertex 1 ≫ p = SSet.const (X.objZero x))
    (hq : intervalVertex 0 ≫ q = SSet.const (X.objZero t))
    (hq₁ : intervalVertex 1 ≫ q = SSet.const (X.objZero y)) (hp₀ hq₀) :
    hoCat.homOfPath p hp hp₁ ≫ homWithPaths (x := x) (y := y) e p q hp₀ hp₁ hq₀ hq₁ =
      hoCat.homOfEdge e hs ht ≫ hoCat.homOfPath q hq hq₁ := by
  have hc : ∀ (w : X.Obj) (j : Fin 2),
      intervalVertex j ≫ (SSet.const (X.objZero w) : Δ[1] ⟶ X.zeroSlice _⦋0⦌) =
        SSet.const (X.objZero w) := fun w j => SSet.comp_const _ _
  have s₀ : ∀ w : X.Obj, SSet.const (X.objZero w) = (SSet.const (edgeSource X.zeroSlice
      ((X.zeroSlice.σ 0).app (op ⦋0⦌) (X.objZero w))) : Δ[0] ⟶ X.zeroSlice _⦋0⦌) := fun w =>
    congrArg SSet.const (mapSpace.edgeSource_σ _ _).symm
  have t₀ : ∀ w : X.Obj, SSet.const (X.objZero w) = (SSet.const (edgeTarget X.zeroSlice
      ((X.zeroSlice.σ 0).app (op ⦋0⦌) (X.objZero w))) : Δ[0] ⟶ X.zeroSlice _⦋0⦌) := fun w =>
    congrArg SSet.const (mapSpace.edgeTarget_σ _ _).symm
  have hse := congrArg (SSet.const (X := Δ[0])) hs.symm
  have hte := congrArg (SSet.const (X := Δ[0])) ht.symm
  have k₀ := homWithPaths_comp (x := s) (y := x) (z := y) ((X.zeroSlice.σ 0).app (op ⦋0⦌) e)
    ((δ_σ_eq_σ 2 0 0 (by decide) e).trans (congrArg ((X.zeroSlice.σ 0).app (op ⦋0⦌)) hs))
    (δ_σ_eq_self 0 0 (by decide) e) (δ_σ_eq_self 1 0 (by decide) e)
    (p := SSet.const (X.objZero s)) (q := p) (r := q)
    ((hc s 0).trans (s₀ s)) (hc s 1) (hp.trans (t₀ s)) hp₁ hp₀ hq₀ hq₁ ((hc s 0).trans hse) hq₀
  have k₁ := homWithPaths_comp (x := s) (y := t) (z := y) ((X.zeroSlice.σ 1).app (op ⦋0⦌) e)
    (δ_σ_eq_self 2 1 (by decide) e)
    ((δ_σ_eq_σ 0 1 1 (by decide) e).trans (congrArg ((X.zeroSlice.σ 0).app (op ⦋0⦌)) ht))
    (δ_σ_eq_self 1 1 (by decide) e)
    (p := SSet.const (X.objZero s)) (q := SSet.const (X.objZero t)) (r := q)
    ((hc s 0).trans hse) (hc s 1) ((hc t 0).trans hte) (hc t 1) ((hc t 0).trans (s₀ t))
    (hq.trans (t₀ t)) hq₁ ((hc s 0).trans hse) hq₀
  rw [homWithPaths_const e hs ht] at k₁
  exact k₀.trans k₁.symm

/-- The class of an edge moving along a path, with that path at both ends. -/
private theorem homWithPaths_σ_self (q : Δ[1] ⟶ X.zeroSlice _⦋0⦌)
    (h₀ : intervalVertex 0 ≫ q = SSet.const (X.objZero x))
    (h₁ : intervalVertex 1 ≫ q = SSet.const (X.objZero y)) (hp hq) :
    homWithPaths (x := y) (y := y) ((X.zeroSlice.σ 0).app (op ⦋0⦌) (X.objZero x)) q q
      hp h₁ hq h₁ = 𝟙 _ := by
  refine (homWithPaths_of_moving (q ≫ X.zeroSlice.σ 0)
    (e' := (X.zeroSlice.σ 0).app (op ⦋0⦌) (X.objZero y)) ?_ ?_ ?_ ?_
    (mapSpace.edgeSource_σ _ _) (mapSpace.edgeTarget_σ _ _) _ _ _ _).trans
      (hoCat.homOfEdge_σ X y _ _ _)
  · rw [← Category.assoc, h₀, SSet.const_comp]
  · rw [← Category.assoc, h₁, SSet.const_comp]
  · rw [Category.assoc, σ_comp_map_const, Category.comp_id]
  · rw [Category.assoc, σ_comp_map_const, Category.comp_id]

/-- The morphism of a path is invertible. -/
theorem isIso_homOfPath (q : Δ[1] ⟶ X.zeroSlice _⦋0⦌)
    (h₀ : intervalVertex 0 ≫ q = SSet.const (X.objZero x))
    (h₁ : intervalVertex 1 ≫ q = SSet.const (X.objZero y)) : IsIso (hoCat.homOfPath q h₀ h₁) := by
  have hc : ∀ j : Fin 2, intervalVertex j ≫ (SSet.const (X.objZero x) : Δ[1] ⟶ X.zeroSlice _⦋0⦌) =
      SSet.const (X.objZero x) := fun j => SSet.comp_const _ _
  have hs : SSet.const (X.objZero x) = (SSet.const (edgeSource X.zeroSlice
      ((X.zeroSlice.σ 0).app (op ⦋0⦌) (X.objZero x))) : Δ[0] ⟶ X.zeroSlice _⦋0⦌) :=
    congrArg SSet.const (mapSpace.edgeSource_σ _ _).symm
  have ht : SSet.const (X.objZero x) = (SSet.const (edgeTarget X.zeroSlice
      ((X.zeroSlice.σ 0).app (op ⦋0⦌) (X.objZero x))) : Δ[0] ⟶ X.zeroSlice _⦋0⦌) :=
    congrArg SSet.const (mapSpace.edgeTarget_σ _ _).symm
  refine ⟨homWithPaths (x := y) (y := x) ((X.zeroSlice.σ 0).app (op ⦋0⦌) (X.objZero x)) q
    (SSet.const (X.objZero x)) (h₀.trans hs) h₁ ((hc 0).trans ht) (hc 1), ?_, ?_⟩
  · refine (homWithPaths_comp (x := x) (y := y) (z := x)
      ((X.zeroSlice.σ 0).app (op ⦋0⦌) ((X.zeroSlice.σ 0).app (op ⦋0⦌) (X.objZero x)))
      (δ_σ_σ _ 2) (δ_σ_σ _ 0) (δ_σ_σ _ 1) (p := SSet.const (X.objZero x)) (q := q)
      (r := SSet.const (X.objZero x)) ((hc 0).trans hs) (hc 1) (h₀.trans ht) h₁ (h₀.trans hs)
      ((hc 0).trans ht) (hc 1) ((hc 0).trans hs) ((hc 0).trans ht)).trans ?_
    exact (homWithPaths_const _ (mapSpace.edgeSource_σ _ _) (mapSpace.edgeTarget_σ _ _)
      _ _ _ _).trans (hoCat.homOfEdge_σ X x _ _ _)
  · exact (homWithPaths_comp (x := y) (y := x) (z := y)
      ((X.zeroSlice.σ 0).app (op ⦋0⦌) ((X.zeroSlice.σ 0).app (op ⦋0⦌) (X.objZero x)))
      (δ_σ_σ _ 2) (δ_σ_σ _ 0) (δ_σ_σ _ 1) (p := q) (q := SSet.const (X.objZero x))
      (r := q) (h₀.trans hs) h₁ ((hc 0).trans ht) (hc 1) ((hc 0).trans hs)
      (h₀.trans ht) h₁ (h₀.trans hs) (h₀.trans ht)).trans (homWithPaths_σ_self q h₀ h₁ _ _)

/-- An edge which moves in a family commutes with the morphisms of the paths of its ends. -/
theorem homOfPath_comp_homOfEdge (η : Δ[1] ⟶ X.zeroSlice _⦋1⦌) {e e' : (X.zeroSlice _⦋1⦌) _⦋0⦌}
    (h₀ : intervalVertex 0 ≫ η = SSet.const e) (h₁ : intervalVertex 1 ≫ η = SSet.const e')
    {p q : Δ[1] ⟶ X.zeroSlice _⦋0⦌}
    (hp : η ≫ X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op = p)
    (hq : η ≫ X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op = q) {s t : X.Obj}
    (hs : edgeSource X.zeroSlice e = X.objZero s) (ht : edgeTarget X.zeroSlice e = X.objZero t)
    (hs' : edgeSource X.zeroSlice e' = X.objZero x) (ht' : edgeTarget X.zeroSlice e' = X.objZero y)
    (hp₀ hp₁ hq₀ hq₁) :
    hoCat.homOfPath (x := s) (y := x) p hp₀ hp₁ ≫ hoCat.homOfEdge e' hs' ht' =
      hoCat.homOfEdge e hs ht ≫ hoCat.homOfPath (x := t) (y := y) q hq₀ hq₁ := by
  rw [← homOfPath_comp_homWithPaths e hs ht hp₀ hp₁ hq₀ hq₁
    (hp₀.trans (congrArg SSet.const hs.symm)) (hq₀.trans (congrArg SSet.const ht.symm)),
    homWithPaths_of_moving η h₀ h₁ hp hq hs' ht']

end FurtherProofs.CatC
