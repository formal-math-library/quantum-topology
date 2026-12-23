/-
Arrows with paths to their ends as arrows between legs.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.CutValue
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.PointLeg
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.PathHom
import Canon.HigherCat.HoCat.Witnesses.IsoEquivalent
import Canon.Lemmas.HigherCat.InvertibleArrow

/-!
# Arrows read between legs

An arrow whose ends lie on two legs, with paths on the legs to chosen points, is joined among the
arrows between the legs to the same arrow with the images of these paths.  So when an arrow `e` of
the 1-morphisms of a presentation has paths from its ends to the bimodule categories `M` and `N`
and is with them in the class of the bimodule functor `s`, every cut cell on the image of `e` with
ends over these paths has the label `s`.  The reading of a slice thus depends on the path alone,
so cells that share a slice are read with one identification of it.

## Main results

* `FusionFieldTheory.Handles.exists_path_legsArrow`: the paths on the legs can be traded.
* `FusionFieldTheory.Handles.toLegsHom_pathPoint`: arrows with paths between the legs.
* `FusionFieldTheory.Handles.nonempty_hoCat_iso_vertex`: **the reading of a cut cell.**
* `FusionFieldTheory.Handles.legsLabel_obj`: labels as such readings.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace FusionFieldTheory.Handles

open HigherCat HigherCat.NUpleSimplicialSpace TensorCat

section Paths

variable {n : ℕ} {W : NUpleSimplicialSpace.{0} (n + 1)}
  {F G : (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
  {f : F ⟶ W.curry _⦋0⦌} {g : G ⟶ W.curry _⦋0⦌} {K : Fin n → SimplexCategory}

/-- An arrow with its ends on the legs and constant paths is joined to the arrow with the images
of paths on the legs from these ends. -/
theorem exists_path_legsArrow (q : ((W.curry _⦋1⦌).obj (op K)) _⦋0⦌)
    {v v' : (F.obj (op K)) _⦋0⦌} {w w' : (G.obj (op K)) _⦋0⦌}
    (ρ : Δ[1] ⟶ F.obj (op K)) (σ : Δ[1] ⟶ G.obj (op K))
    (hρ₀ : intervalVertex 0 ≫ ρ = SSet.const v) (hρ₁ : intervalVertex 1 ≫ ρ = SSet.const v')
    (hσ₀ : intervalVertex 0 ≫ σ = SSet.const w) (hσ₁ : intervalVertex 1 ≫ σ = SSet.const w')
    (h : (W.ends.app (op K)).app (op ⦋0⦌) q = ((f ⊗ₘ g).app (op K)).app (op ⦋0⦌) (v, w))
    (hp₀ : intervalVertex 0 ≫ ρ ≫ f.app (op K) = SSet.const
      (((W.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op K)).app (op ⦋0⦌) q))
    (hp₁ : intervalVertex 1 ≫ ρ ≫ f.app (op K) =
      SSet.const ((f.app (op K)).app (op ⦋0⦌) v'))
    (hr₀ : intervalVertex 0 ≫ σ ≫ g.app (op K) = SSet.const
      (((W.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op K)).app (op ⦋0⦌) q))
    (hr₁ : intervalVertex 1 ≫ σ ≫ g.app (op K) =
      SSet.const ((g.app (op K)).app (op ⦋0⦌) w')) :
    ∃ γ : Δ[1] ⟶ (legsHom f g).obj (op K),
      intervalVertex 0 ≫ γ = SSet.const
        (hoPullback.vertex (f := W.ends.app (op K)) (g := (f ⊗ₘ g).app (op K)) q (v, w) h) ∧
      intervalVertex 1 ≫ γ = SSet.const (legsArrow (f := f) (g := g) q v' w'
        (ρ ≫ f.app (op K)) (σ ≫ g.app (op K)) hp₀ hp₁ hr₀ hr₁) := by
  let P : Δ[1] ⟶ (W.curry _⦋0⦌ ⊗ W.curry _⦋0⦌).obj (op K) :=
    lift (ρ ≫ f.app (op K)) (σ ≫ g.app (op K))
  have hP : lift ρ σ ≫ (f ⊗ₘ g).app (op K) = P := lift_map _ _ _ _
  have hP₀ : intervalVertex 0 ≫ P = SSet.const ((W.ends.app (op K)).app (op ⦋0⦌) q) := by
    refine (congrArg (intervalVertex 0 ≫ ·) hP.symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (f ⊗ₘ g).app (op K))
        ((comp_lift _ _ _).trans (congrArg₂ lift hρ₀ hσ₀))).trans ?_))
    exact (SSet.const_comp (X := Δ[0]) (v, w) ((f ⊗ₘ g).app (op K))).trans
      (congrArg SSet.const h.symm)
  have c₀ : (SSet.const q : Δ[1] ⟶ (W.curry _⦋1⦌).obj (op K)) ≫ W.ends.app (op K) =
      MonoidalClosed.curry (intervalMin ≫ P) ≫ pathSpace.ev _ 0 := by
    rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, pathSpace.incl,
      reassoc_of% lift_const_zero_id_intervalMin, SSet.const_comp,
      ← SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from Δ[1])
        (SSet.stdSimplex.obj₀Equiv.symm 0), Category.assoc, hP₀, SSet.comp_const]
  have c₁ : lift ρ σ ≫ (f ⊗ₘ g).app (op K) =
      MonoidalClosed.curry (intervalMin ≫ P) ≫ pathSpace.ev _ 1 := by
    rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, pathSpace.incl,
      reassoc_of% lift_const_one_id_intervalMin, hP]
  refine ⟨hoPullback.mk (f := W.ends.app (op K)) (g := (f ⊗ₘ g).app (op K)) (SSet.const q)
    (lift ρ σ) (MonoidalClosed.curry (intervalMin ≫ P)) c₀ c₁, ?_, ?_⟩
  · refine ((hoPullback.comp_mk _ _ _ _ _ _).trans ?_).trans
      ((SSet.yonedaEquiv.symm_apply_apply _).symm.trans (SSet.yonedaEquiv_symm_zero _))
    refine Eq.trans ?_ (hoPullback.lift_eq_mk _).symm
    refine hoPullback.mk_congr _ _ (SSet.comp_const _ _)
      ((comp_lift _ _ _).trans (congrArg₂ lift hρ₀ hσ₀)) ?_
    refine (pathSpace.vertex_zero_comp_curry_intervalMin P).trans ?_
    exact (congrArg (· ≫ pathSpace.const _) (hP₀.trans (SSet.const_comp q _).symm)).trans
      (Category.assoc _ _ _)
  · refine ((hoPullback.comp_mk _ _ _ _ _ _).trans ?_).trans
      ((SSet.yonedaEquiv.symm_apply_apply _).symm.trans (SSet.yonedaEquiv_symm_zero _))
    exact hoPullback.mk_congr _ _ (SSet.comp_const _ _)
      ((comp_lift _ _ _).trans (congrArg₂ lift hρ₁ hσ₁))
      (pathSpace.vertex_one_comp_curry_intervalMin P)

end Paths

section Arrows

variable {n : ℕ} {X W : NUpleSimplicialSpace.{0} (n + 1)} (Φ : X ⟶ W) {x y : X.Obj}
  {F G : (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
  {f : F ⟶ W.curry _⦋0⦌} {g : G ⟶ W.curry _⦋0⦌}
  {a : (Functor.const _).obj Δ[0] ⟶ F} {b : (Functor.const _).obj Δ[0] ⟶ G}
  (ha : a ≫ f = X.objPoint x ≫ (curryMap Φ).app (op ⦋0⦌))
  (hb : b ≫ g = X.objPoint y ≫ (curryMap Φ).app (op ⦋0⦌))

/-- The point of an arrow with paths between two objects, read between the legs, is the image of
the arrow with the images of the paths. -/
theorem toLegsHom_pathPoint (e : (X.zeroSlice _⦋1⦌) _⦋0⦌) (p q : Δ[1] ⟶ X.zeroSlice _⦋0⦌)
    (hp₀ : intervalVertex 0 ≫ p = SSet.const (edgeSource X.zeroSlice e))
    (hp₁ : intervalVertex 1 ≫ p = SSet.const (X.objZero x))
    (hq₀ : intervalVertex 0 ≫ q = SSet.const (edgeTarget X.zeroSlice e))
    (hq₁ : intervalVertex 1 ≫ q = SSet.const (X.objZero y))
    (hp₀' : intervalVertex 0 ≫ p ≫ ((curryMap Φ).app (op ⦋0⦌)).app (op (zeroIndex n)) =
      SSet.const (((W.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op (zeroIndex n))).app
        (op ⦋0⦌) ((((curryMap Φ).app (op ⦋1⦌)).app (op (zeroIndex n))).app (op ⦋0⦌) e)))
    (hp₁' : intervalVertex 1 ≫ p ≫ ((curryMap Φ).app (op ⦋0⦌)).app (op (zeroIndex n)) =
      SSet.const ((f.app (op (zeroIndex n))).app (op ⦋0⦌)
        ((a.app (op (zeroIndex n))).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0))))
    (hq₀' : intervalVertex 0 ≫ q ≫ ((curryMap Φ).app (op ⦋0⦌)).app (op (zeroIndex n)) =
      SSet.const (((W.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op (zeroIndex n))).app
        (op ⦋0⦌) ((((curryMap Φ).app (op ⦋1⦌)).app (op (zeroIndex n))).app (op ⦋0⦌) e)))
    (hq₁' : intervalVertex 1 ≫ q ≫ ((curryMap Φ).app (op ⦋0⦌)).app (op (zeroIndex n)) =
      SSet.const ((g.app (op (zeroIndex n))).app (op ⦋0⦌)
        ((b.app (op (zeroIndex n))).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)))) :
    objMap (toLegsHom Φ ha hb)
        (SSet.yonedaEquiv (mapSpace.pathPoint X.zeroSlice e p q hp₀ hp₁ hq₀ hq₁)) =
      legsArrow (f := f) (g := g)
        ((((curryMap Φ).app (op ⦋1⦌)).app (op (zeroIndex n))).app (op ⦋0⦌) e)
        ((a.app (op (zeroIndex n))).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0))
        ((b.app (op (zeroIndex n))).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0))
        (p ≫ ((curryMap Φ).app (op ⦋0⦌)).app (op (zeroIndex n)))
        (q ≫ ((curryMap Φ).app (op ⦋0⦌)).app (op (zeroIndex n))) hp₀' hp₁' hq₀' hq₁' := by
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  dsimp only [toLegsHom, hoPullbackFunctor.map]
  erw [hoPullback.mk_map]
  refine hoPullback.mk_congr _ _ (SSet.const_comp _ _) ?_ ?_
  · refine (Category.id_comp _).trans (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · exact ((SSet.yonedaEquiv.symm_apply_apply _).symm.trans (SSet.yonedaEquiv_symm_zero _)).trans
        ((congrArg SSet.const (congrArg ((a.app _).app (op ⦋0⦌))
          (SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)))).trans
            (lift_fst _ _).symm)
    · exact ((SSet.yonedaEquiv.symm_apply_apply _).symm.trans (SSet.yonedaEquiv_symm_zero _)).trans
        ((congrArg SSet.const (congrArg ((b.app _).app (op ⦋0⦌))
          (SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)))).trans
            (lift_snd _ _).symm)
  · exact (pathSpace.ofHom_map _ _).trans (congrArg pathSpace.ofHom (lift_map _ _ _ _))

/-- A cut cell on the image of an arrow `e` is joined to the image of `e` with the paths `p`, `q`
from its ends, when its ends have paths on the legs over `p` and `q` to the base points. -/
theorem exists_path_toLegsHom_pathPoint (e : (X.zeroSlice _⦋1⦌) _⦋0⦌)
    (p q : Δ[1] ⟶ X.zeroSlice _⦋0⦌)
    (hp₀ : intervalVertex 0 ≫ p = SSet.const (edgeSource X.zeroSlice e))
    (hp₁ : intervalVertex 1 ≫ p = SSet.const (X.objZero x))
    (hq₀ : intervalVertex 0 ≫ q = SSet.const (edgeTarget X.zeroSlice e))
    (hq₁ : intervalVertex 1 ≫ q = SSet.const (X.objZero y))
    {v : (F.obj (op (zeroIndex n))) _⦋0⦌} {w : (G.obj (op (zeroIndex n))) _⦋0⦌}
    (ρ : Δ[1] ⟶ F.obj (op (zeroIndex n))) (σ : Δ[1] ⟶ G.obj (op (zeroIndex n)))
    (hρ₀ : intervalVertex 0 ≫ ρ = SSet.const v)
    (hρ₁ : intervalVertex 1 ≫ ρ = SSet.const
      ((a.app (op (zeroIndex n))).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)))
    (hσ₀ : intervalVertex 0 ≫ σ = SSet.const w)
    (hσ₁ : intervalVertex 1 ≫ σ = SSet.const
      ((b.app (op (zeroIndex n))).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)))
    (hρ : ρ ≫ f.app (op (zeroIndex n)) = p ≫ ((curryMap Φ).app (op ⦋0⦌)).app (op (zeroIndex n)))
    (hσ : σ ≫ g.app (op (zeroIndex n)) = q ≫ ((curryMap Φ).app (op ⦋0⦌)).app (op (zeroIndex n)))
    (h : (W.ends.app (op (zeroIndex n))).app (op ⦋0⦌)
        ((((curryMap Φ).app (op ⦋1⦌)).app (op (zeroIndex n))).app (op ⦋0⦌) e) =
      ((f ⊗ₘ g).app (op (zeroIndex n))).app (op ⦋0⦌) (v, w)) :
    ∃ γ : Δ[1] ⟶ (legsHom f g).obj (op (zeroIndex n)),
      intervalVertex 0 ≫ γ = SSet.const (hoPullback.vertex (f := W.ends.app (op (zeroIndex n)))
        (g := (f ⊗ₘ g).app (op (zeroIndex n)))
        ((((curryMap Φ).app (op ⦋1⦌)).app (op (zeroIndex n))).app (op ⦋0⦌) e) (v, w) h) ∧
      intervalVertex 1 ≫ γ = SSet.const (objMap (toLegsHom Φ ha hb)
        (SSet.yonedaEquiv (mapSpace.pathPoint X.zeroSlice e p q hp₀ hp₁ hq₀ hq₁))) := by
  have hlg : ∀ {t : ((W.curry _⦋1⦌).obj (op (zeroIndex n))) _⦋0⦌} {v' w' : _}
      {P P' R R' : Δ[1] ⟶ (W.curry _⦋0⦌).obj (op (zeroIndex n))} (_ : P = P') (_ : R = R')
      (a₀ a₁ b₀ b₁) (a₀' a₁' b₀' b₁'),
      legsArrow (f := f) (g := g) t v' w' P R a₀ a₁ b₀ b₁ =
        legsArrow (f := f) (g := g) t v' w' P' R' a₀' a₁' b₀' b₁' := by
    intro t v' w' P P' R R' hPP hRR
    subst hPP hRR
    intros
    rfl
  have ev : ∀ {A B : SSet.{0}} {i : Fin 2} {r : Δ[1] ⟶ A} {z : A _⦋0⦌} (φ : A ⟶ B),
      intervalVertex i ≫ r = SSet.const z →
        intervalVertex i ≫ r ≫ φ = SSet.const (φ.app (op ⦋0⦌) z) :=
    fun φ hr => (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ φ) hr).trans (SSet.const_comp _ _))
  have e₀ := congrArg (fun t : _ × _ => t.1) h
  have e₁ := congrArg (fun t : _ × _ => t.2) h
  obtain ⟨γ, hγ₀, hγ₁⟩ := exists_path_legsArrow (f := f) (g := g) _ ρ σ hρ₀ hρ₁ hσ₀ hσ₁ h
    ((ev _ hρ₀).trans (congrArg SSet.const e₀.symm)) (ev _ hρ₁)
    ((ev _ hσ₀).trans (congrArg SSet.const e₁.symm)) (ev _ hσ₁)
  refine ⟨γ, hγ₀, hγ₁.trans (congrArg SSet.const (Eq.symm
    ((toLegsHom_pathPoint Φ ha hb e p q hp₀ hp₁ hq₀ hq₁ ?_ ?_ ?_ ?_).trans
      (hlg hρ.symm hσ.symm _ _ _ _ _ _ _ _))))⟩
  · exact (congrArg (intervalVertex 0 ≫ ·) hρ.symm).trans
      ((ev _ hρ₀).trans (congrArg SSet.const e₀.symm))
  · exact (congrArg (intervalVertex 1 ≫ ·) hρ.symm).trans (ev _ hρ₁)
  · exact (congrArg (intervalVertex 0 ≫ ·) hσ.symm).trans
      ((ev _ hσ₀).trans (congrArg SSet.const e₁.symm))
  · exact (congrArg (intervalVertex 1 ≫ ·) hσ.symm).trans (ev _ hσ₁)

end Arrows

section Iso

/-- Arrows with one class in a complete fold Segal space are isomorphic. -/
theorem nonempty_iso_of_homMk_eq {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 1 + 1)}
    (hX : IsCompleteNFoldSegal X) {x y : X.Obj} {a b : (X.homSpace x y).Obj}
    (h : hoCat.homMk a = hoCat.homMk b) :
    Nonempty (hoCat.mk (X := X.homSpace x y) a ≅ hoCat.mk b) := by
  have kX := (isCompleteNFoldSegal_homSpace hX x y).2.1
  have : SSet.KanComplex ((X.homSpace x y).obj (op (zeroIndex (n + 1)))) := kX (zeroIndex (n + 1))
  have hπ : (SSet.π₀.mk a : SSet.π₀ ((X.homSpace x y).obj (op (zeroIndex (n + 1))))) =
      SSet.π₀.mk b :=
    π₀_mk_eq_of_homMk_eq (n := n + 1) (p := x) (q := y) (a := a) (b := b) hX h
  obtain ⟨E⟩ := nonempty_edge_of_π₀_mk_eq _ hπ
  have := isIso_pathHom (X := X.homSpace x y) (SSet.yonedaEquiv.symm E.edge)
    (intervalVertex_zero_comp_edge E) (intervalVertex_one_comp_edge E)
  exact ⟨asIso (pathHom _ (intervalVertex_zero_comp_edge E) (intervalVertex_one_comp_edge E))⟩

/-- Objects joined by a path are isomorphic. -/
theorem nonempty_iso_of_path {n : ℕ} {Z : NUpleSimplicialSpace.{0} (n + 1)} {a b : Z.Obj}
    (γ : Δ[1] ⟶ Z.obj (op (zeroIndex (n + 1)))) (h₀ : intervalVertex 0 ≫ γ = SSet.const a)
    (h₁ : intervalVertex 1 ≫ γ = SSet.const b) : Nonempty (hoCat.mk a ≅ hoCat.mk b) :=
  have := isIso_pathHom γ h₀ h₁
  ⟨asIso (pathHom γ h₀ h₁)⟩

variable {n : ℕ} {X W : NUpleSimplicialSpace.{0} (n + 1 + 1)} (Φ : X ⟶ W) {x y : X.Obj}
  {F G : (Fin (n + 1) → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
  {f : F ⟶ W.curry _⦋0⦌} {g : G ⟶ W.curry _⦋0⦌}
  {a : (Functor.const _).obj Δ[0] ⟶ F} {b : (Functor.const _).obj Δ[0] ⟶ G}
  (ha : a ≫ f = X.objPoint x ≫ (curryMap Φ).app (op ⦋0⦌))
  (hb : b ≫ g = X.objPoint y ≫ (curryMap Φ).app (op ⦋0⦌))

/-- **The reading of a cut cell.** An arrow `c` between two objects, in the class of an arrow `e`
with paths `p`, `q` from its ends to them, is read between the legs as each cut cell on the image
of `e` whose ends have paths on the legs over `p` and `q` to the base points. -/
theorem nonempty_hoCat_iso_vertex (hX : IsCompleteNFoldSegal X) (c : (X.homSpace x y).Obj)
    (e : (X.zeroSlice _⦋1⦌) _⦋0⦌) (p q : Δ[1] ⟶ X.zeroSlice _⦋0⦌)
    (hp₀ : intervalVertex 0 ≫ p = SSet.const (edgeSource X.zeroSlice e))
    (hp₁ : intervalVertex 1 ≫ p = SSet.const (X.objZero x))
    (hq₀ : intervalVertex 0 ≫ q = SSet.const (edgeTarget X.zeroSlice e))
    (hq₁ : intervalVertex 1 ≫ q = SSet.const (X.objZero y))
    (c' : (X.homSpace x y).Obj)
    (hc' : c' = SSet.yonedaEquiv (mapSpace.pathPoint X.zeroSlice e p q hp₀ hp₁ hq₀ hq₁))
    (hc : hoCat.homMk c' = hoCat.homMk c)
    {v : (F.obj (op (zeroIndex (n + 1)))) _⦋0⦌} {w : (G.obj (op (zeroIndex (n + 1)))) _⦋0⦌}
    (ρ : Δ[1] ⟶ F.obj (op (zeroIndex (n + 1)))) (σ : Δ[1] ⟶ G.obj (op (zeroIndex (n + 1))))
    (hρ₀ : intervalVertex 0 ≫ ρ = SSet.const v)
    (hρ₁ : intervalVertex 1 ≫ ρ = SSet.const
      ((a.app (op (zeroIndex (n + 1)))).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)))
    (hσ₀ : intervalVertex 0 ≫ σ = SSet.const w)
    (hσ₁ : intervalVertex 1 ≫ σ = SSet.const
      ((b.app (op (zeroIndex (n + 1)))).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)))
    (hρ : ρ ≫ f.app (op (zeroIndex (n + 1))) =
      p ≫ ((curryMap Φ).app (op ⦋0⦌)).app (op (zeroIndex (n + 1))))
    (hσ : σ ≫ g.app (op (zeroIndex (n + 1))) =
      q ≫ ((curryMap Φ).app (op ⦋0⦌)).app (op (zeroIndex (n + 1))))
    (h : (W.ends.app (op (zeroIndex (n + 1)))).app (op ⦋0⦌)
        ((((curryMap Φ).app (op ⦋1⦌)).app (op (zeroIndex (n + 1)))).app (op ⦋0⦌) e) =
      ((f ⊗ₘ g).app (op (zeroIndex (n + 1)))).app (op ⦋0⦌) (v, w)) :
    Nonempty (hoCat.mk (objMap (toLegsHom Φ ha hb) c) ≅ hoCat.mk (X := legsHom f g)
      (hoPullback.vertex (f := W.ends.app (op (zeroIndex (n + 1))))
        (g := (f ⊗ₘ g).app (op (zeroIndex (n + 1))))
        ((((curryMap Φ).app (op ⦋1⦌)).app (op (zeroIndex (n + 1)))).app (op ⦋0⦌) e) (v, w) h)) := by
  obtain ⟨γ, hγ₀, hγ₁⟩ :=
    exists_path_toLegsHom_pathPoint Φ ha hb e p q hp₀ hp₁ hq₀ hq₁ ρ σ hρ₀ hρ₁ hσ₀ hσ₁ hρ hσ h
  replace hγ₁ := hγ₁.trans (congrArg SSet.const (congrArg (objMap _) hc'.symm))
  obtain ⟨i⟩ := nonempty_iso_of_homMk_eq hX hc
  obtain ⟨j⟩ := nonempty_iso_of_path γ hγ₀ hγ₁
  exact ⟨(hoCat.map (toLegsHom Φ ha hb)).mapIso i.symm ≪≫ j.symm⟩

end Iso

/-- The label of a bimodule functor between legs is the image of its arrow. -/
theorem legsLabel_obj {k : Type} [Field k] [PerfectField k]
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation k A)
    {C D : FinTensorCat.{0, 0, 1} k} {M N : FinBimodCat k C D} {W : NUpleSimplicialSpace.{0} 2}
    (Φ : oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D) ⟶ W)
    {F G : (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
    {f : F ⟶ W.curry _⦋0⦌} {g : G ⟶ W.curry _⦋0⦌}
    {a : (Functor.const _).obj Δ[0] ⟶ F} {b : (Functor.const _).obj Δ[0] ⟶ G}
    (ha : a ≫ f = (oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)).objPoint (P.one M) ≫
      (curryMap Φ).app (op ⦋0⦌))
    (hb : b ≫ g = (oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)).objPoint (P.one N) ≫
      (curryMap Φ).app (op ⦋0⦌)) (s : M ⟶ N) :
    (legsLabel P Φ ha hb).obj s = hoCat.mk (objMap (toLegsHom Φ ha hb) (P.two s)) :=
  rfl

end FusionFieldTheory.Handles
