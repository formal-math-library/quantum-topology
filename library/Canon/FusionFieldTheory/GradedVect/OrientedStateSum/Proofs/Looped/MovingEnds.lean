/-
Morphisms given by families of arrows whose ends are deformed to given objects.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.PathHom
import Canon.Lemmas.HigherCat.InvertibleArrow

/-!
# Families of arrows with ends deformed to objects

Let a space `C` parametrise arrows, let the sources be deformed to one object and the targets to a
family of objects.  Each point of `C` then gives a morphism of the homotopy category, and along a
path of `C` these morphisms differ by the morphism of the path of the objects at the targets.  No
Segal or fibrancy condition is needed: two families of arrows with paths, made by the maximum map
of the interval, give the equalities of components.

## Main definitions

* `FusionFieldTheory.movingEndsHom`: the morphism at a point.

## Main results

* `FusionFieldTheory.movingEndsHom_comp_pathHom`: **naturality along a path.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace

noncomputable section

namespace FusionFieldTheory

/-- A family of arrows with families of paths from their ends to two fixed objects joins the
arrows with their paths at the two ends of the interval. -/
theorem π₀_mk_pathPoint_eq {Y : SimplicialObject SSet.{0}} {x y : (Y _⦋0⦌) _⦋0⦌}
    {a b : (Y _⦋1⦌) _⦋0⦌} (A : Δ[1] ⟶ Y _⦋1⦌) (P R : Δ[1] ⊗ Δ[1] ⟶ Y _⦋0⦌)
    (hA₀ : intervalVertex 0 ≫ A = SSet.const a) (hA₁ : intervalVertex 1 ≫ A = SSet.const b)
    (hP₀ : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ P =
      A ≫ Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    (hP₁ : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ P = SSet.const x)
    (hR₀ : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ R =
      A ≫ Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
    (hR₁ : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ R = SSet.const y)
    {p r p' r' : Δ[1] ⟶ Y _⦋0⦌}
    (hp : lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ P = p)
    (hp' : lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ P = p')
    (hr : lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ R = r)
    (hr' : lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ R = r')
    (hp₀ : intervalVertex 0 ≫ p = SSet.const (edgeSource Y a))
    (hp₁ : intervalVertex 1 ≫ p = SSet.const x)
    (hr₀ : intervalVertex 0 ≫ r = SSet.const (edgeTarget Y a))
    (hr₁ : intervalVertex 1 ≫ r = SSet.const y)
    (hp₀' : intervalVertex 0 ≫ p' = SSet.const (edgeSource Y b))
    (hp₁' : intervalVertex 1 ≫ p' = SSet.const x)
    (hr₀' : intervalVertex 0 ≫ r' = SSet.const (edgeTarget Y b))
    (hr₁' : intervalVertex 1 ≫ r' = SSet.const y) :
    SSet.π₀.mk (SSet.yonedaEquiv (mapSpace.pathPoint Y a p r hp₀ hp₁ hr₀ hr₁)) =
      SSet.π₀.mk (SSet.yonedaEquiv (mapSpace.pathPoint Y b p' r' hp₀' hp₁' hr₀' hr₁')) := by
  let E : Δ[1] ⟶ mapSpace Y x y :=
    hoPullback.mk A (SSet.stdSimplex.isTerminalObj₀.from Δ[1])
      (MonoidalClosed.curry (lift P R))
      (by rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, pathSpace.incl, comp_lift,
        comp_lift, hP₀, hR₀])
      (by
        rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, pathSpace.incl, comp_lift, comp_lift,
          hP₁, hR₁]
        exact congrArg₂ lift (SSet.comp_const _ _) (SSet.comp_const _ _))
  have hcurry : ∀ (i : Fin 2) (M : Δ[1] ⊗ Δ[1] ⟶ Y _⦋0⦌ ⊗ Y _⦋0⦌),
      intervalVertex i ≫ MonoidalClosed.curry M = pathSpace.ofHom
        (lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ M) := fun i M => by
    rw [← MonoidalClosed.curry_natural_left, pathSpace.ofHom, whiskerLeft_intervalVertex,
      Category.assoc]
  refine SSet.π₀.sound (edgeOfEndpoints E ?_ ?_)
  · refine (hoPullback.comp_mk _ _ _ _ _ _).trans (hoPullback.mk_congr _ _ hA₀
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_)
    rw [hcurry, comp_lift, hp, hr]
  · refine (hoPullback.comp_mk _ _ _ _ _ _).trans (hoPullback.mk_congr _ _ hA₁
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_)
    rw [hcurry, comp_lift, hp', hr']

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 1)} {u : X.Obj}

/-- The map of the objects to the objects of the simplicial space of the levels. -/
abbrev objLevel (X : NUpleSimplicialSpace.{0} (n + 1)) :
    X.obj (op (zeroIndex (n + 1))) ⟶ X.zeroSlice _⦋0⦌ :=
  X.map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op

variable {C : SSet.{0}} (Ψ : C ⟶ X.zeroSlice _⦋1⦌) (Φ : C ⟶ X.obj (op (zeroIndex (n + 1))))
  (hs : C ⊗ Δ[1] ⟶ X.zeroSlice _⦋0⦌)
  (hs₀ : SSet.ι₀ ≫ hs = Ψ ≫ X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
  (hs₁ : SSet.ι₁ ≫ hs = SSet.const (X.objZero u))
  (ht : C ⊗ Δ[1] ⟶ X.zeroSlice _⦋0⦌)
  (ht₀ : SSet.ι₀ ≫ ht = Ψ ≫ X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
  (ht₁ : SSet.ι₁ ≫ ht = Φ ≫ objLevel X)

/-- The track of a homotopy at a point. -/
theorem intervalVertex_comp_track (x : C _⦋0⦌) (h : C ⊗ Δ[1] ⟶ X.zeroSlice _⦋0⦌) (i : Fin 2) :
    intervalVertex i ≫ lift (SSet.const x) (𝟙 Δ[1]) ≫ h =
      SSet.const ((lift (𝟙 C) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ h).app
        (op ⦋0⦌) x) := by
  rw [← SSet.const_comp, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ h) ?_
  ext : 1
  · simp [SSet.comp_const]
  · simp [SSet.comp_const, intervalVertex]

/-- The morphism at a point: its arrow, with the tracks of the two deformations. -/
def movingEndsHom (x : C _⦋0⦌) : hoCat.mk u ⟶ hoCat.mk (X := X) (Φ.app (op ⦋0⦌) x) :=
  hoCat.homMk (SSet.yonedaEquiv (mapSpace.pathPoint X.zeroSlice (Ψ.app (op ⦋0⦌) x)
    (lift (SSet.const x) (𝟙 Δ[1]) ≫ hs) (lift (SSet.const x) (𝟙 Δ[1]) ≫ ht)
    ((intervalVertex_comp_track x hs 0).trans
      (congrArg SSet.const (congrArg (fun f => f.app (op ⦋0⦌) x) hs₀)))
    ((intervalVertex_comp_track x hs 1).trans
      ((congrArg SSet.const (congrArg (fun f => f.app (op ⦋0⦌) x) hs₁)).trans
        (congrArg SSet.const (const_app_vertex _ _))))
    ((intervalVertex_comp_track x ht 0).trans
      (congrArg SSet.const (congrArg (fun f => f.app (op ⦋0⦌) x) ht₀)))
    ((intervalVertex_comp_track x ht 1).trans
      (congrArg SSet.const (congrArg (fun f => f.app (op ⦋0⦌) x) ht₁)))))

/-- **Naturality along a path.** Along a path of parameters the morphisms differ by the morphism
of the path of objects at the targets. -/
theorem movingEndsHom_comp_pathHom {x x' : C _⦋0⦌} (γ : Δ[1] ⟶ C)
    (h₀ : intervalVertex 0 ≫ γ = SSet.const x) (h₁ : intervalVertex 1 ≫ γ = SSet.const x') :
    movingEndsHom Ψ Φ hs hs₀ hs₁ ht ht₀ ht₁ x ≫
        pathHom (a := Φ.app (op ⦋0⦌) x) (b := Φ.app (op ⦋0⦌) x') (γ ≫ Φ)
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Φ) h₀).trans (SSet.const_comp _ _)))
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Φ) h₁).trans (SSet.const_comp _ _))) =
      movingEndsHom Ψ Φ hs hs₀ hs₁ ht ht₀ ht₁ x' := by
  -- the square of the targets, its four sides and its diagonal
  let Y := X.zeroSlice
  let a := Ψ.app (op ⦋0⦌) x
  let Q : Δ[1] ⊗ Δ[1] ⟶ Y _⦋0⦌ := γ ▷ Δ[1] ≫ ht
  let p : Δ[1] ⟶ Y _⦋0⦌ := lift (SSet.const x) (𝟙 Δ[1]) ≫ hs
  let p' : Δ[1] ⟶ Y _⦋0⦌ := lift (SSet.const x') (𝟙 Δ[1]) ≫ hs
  let q : Δ[1] ⟶ Y _⦋0⦌ := lift (SSet.const x) (𝟙 Δ[1]) ≫ ht
  let q' : Δ[1] ⟶ Y _⦋0⦌ := lift (SSet.const x') (𝟙 Δ[1]) ≫ ht
  let r : Δ[1] ⟶ Y _⦋0⦌ := lift (𝟙 Δ[1]) (𝟙 Δ[1]) ≫ Q
  let y : (Y _⦋0⦌) _⦋0⦌ := X.objZero (Φ.app (op ⦋0⦌) x)
  let y' : (Y _⦋0⦌) _⦋0⦌ := X.objZero (Φ.app (op ⦋0⦌) x')
  have ht₁' : ∀ {v : C _⦋0⦌}, intervalVertex 1 ≫ lift (SSet.const v) (𝟙 Δ[1]) ≫ ht =
      SSet.const (X.objZero (Φ.app (op ⦋0⦌) v)) := fun {v} =>
    (intervalVertex_comp_track v ht 1).trans
      (congrArg SSet.const (congrArg (fun f => f.app (op ⦋0⦌) v) ht₁))
  have hp₀ : intervalVertex 0 ≫ p = SSet.const (edgeSource Y a) :=
    (intervalVertex_comp_track x hs 0).trans
      (congrArg SSet.const (congrArg (fun f => f.app (op ⦋0⦌) x) hs₀))
  have hp₁ : intervalVertex 1 ≫ p = SSet.const (X.objZero u) :=
    (intervalVertex_comp_track x hs 1).trans
      ((congrArg SSet.const (congrArg (fun f => f.app (op ⦋0⦌) x) hs₁)).trans
        (congrArg SSet.const (const_app_vertex _ _)))
  have hq₀ : intervalVertex 0 ≫ q = SSet.const (edgeTarget Y a) :=
    (intervalVertex_comp_track x ht 0).trans
      (congrArg SSet.const (congrArg (fun f => f.app (op ⦋0⦌) x) ht₀))
  -- composites with constant maps and with the two projections
  have hc : ∀ {Z : SSet.{0}} (i : Fin 2) (f : Δ[1] ⟶ Z) (z : Z _⦋0⦌),
      intervalVertex i ≫ f = SSet.const z →
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) : Δ[1] ⟶ Δ[1]) ≫ f = SSet.const z :=
    fun i f z h => by
      rw [← SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from Δ[1])
        (SSet.stdSimplex.obj₀Equiv.symm i), Category.assoc, h, SSet.comp_const]
  have hQ : ∀ {K : SSet.{0}} (f g : K ⟶ Δ[1]), lift f g ≫ Q = lift (f ≫ γ) g ≫ ht := fun f g => by
    simp only [Q, ← Category.assoc]
    refine congrArg (· ≫ ht) ?_
    ext : 1 <;> simp
  have hsides : ∀ (i : Fin 2) {z : C _⦋0⦌}, intervalVertex i ≫ γ = SSet.const z →
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 Δ[1]) ≫ Q =
        lift (SSet.const z) (𝟙 Δ[1]) ≫ ht := fun i z h => by
    rw [hQ, hc i γ z h]
  have hι₀ : ∀ {K : SSet.{0}} (f : K ⟶ C),
      lift f (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) = f ≫ SSet.ι₀ := fun f => by
    ext : 1 <;> simp [SSet.comp_const]
  have hι₁ : ∀ {K : SSet.{0}} (f : K ⟶ C),
      lift f (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) = f ≫ SSet.ι₁ := fun f => by
    ext : 1 <;> simp [SSet.comp_const]
  have hQ1 : lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ Q =
      (γ ≫ Φ) ≫ objLevel X := by
    rw [hQ, Category.id_comp, hι₁, Category.assoc, ht₁, Category.assoc]
  have hQ0 : lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ Q =
      (γ ≫ Ψ) ≫ Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op := by
    rw [hQ, Category.id_comp, hι₀, Category.assoc, ht₀, Category.assoc]
  have hcl : ∀ {K : SSet.{0}} (f : K ⟶ Δ[1]) (z : C _⦋0⦌),
      f ≫ lift (SSet.const z) (𝟙 Δ[1]) ≫ ht = lift (SSet.const z) f ≫ ht := fun f z => by
    rw [← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id]
  have hQ11 : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) : Δ[1] ⟶ Δ[1])
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ Q = SSet.const y' := by
    rw [hQ, hc 1 γ x' h₁, ← hcl]
    exact hc 1 q' y' ht₁'
  have hdiag : ∀ (i : Fin 2) {z : C _⦋0⦌}, intervalVertex i ≫ γ = SSet.const z →
      intervalVertex i ≫ r = intervalVertex i ≫ lift (SSet.const z) (𝟙 Δ[1]) ≫ ht :=
    fun i z h => by
    rw [hcl, ← h, ← hQ]
    change intervalVertex i ≫ lift (𝟙 Δ[1]) (𝟙 Δ[1]) ≫ Q = _
    rw [← Category.assoc, comp_lift, Category.comp_id]
  have hr₀ : intervalVertex 0 ≫ r = SSet.const (edgeTarget Y a) := (hdiag 0 h₀).trans hq₀
  have hr₁ : intervalVertex 1 ≫ r = SSet.const y' := (hdiag 1 h₁).trans ht₁'
  -- the degenerate triangle at the arrow of `x` composes
  let T : (Y _⦋2⦌) _⦋0⦌ := (Y.σ 1).app (op ⦋0⦌) a
  have hT₂ : (Y.δ 2).app (op ⦋0⦌) T = a :=
    (congrArg (fun f => f.app (op ⦋0⦌) a) (Y.δ_comp_σ_succ (i := (1 : Fin 2)))).trans rfl
  have hT₁ : (Y.δ 1).app (op ⦋0⦌) T = a :=
    (congrArg (fun f => f.app (op ⦋0⦌) a) (Y.δ_comp_σ_self (i := (1 : Fin 2)))).trans rfl
  have hT₀ : (Y.δ 0).app (op ⦋0⦌) T = (Y.σ 0).app (op ⦋0⦌) (edgeTarget Y a) := by
    have e : SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) =
        SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 := by decide
    simp only [T, edgeTarget, SimplicialObject.δ, SimplicialObject.σ, ← NatTrans.comp_app_apply,
      ← Functor.map_comp, ← op_comp, e]
  have k := hoCat.homMk_comp (pathWitness T p q r
    (hp₀.trans (congrArg SSet.const
      ((congrArg (edgeSource Y) hT₂).symm.trans (edgeSource_δ Y T 2)))) hp₁
    (hq₀.trans (congrArg SSet.const
      ((congrArg (edgeTarget Y) hT₂).symm.trans (edgeTarget_δ Y T 2)))) ht₁'
    (hr₀.trans (congrArg SSet.const
      ((congrArg (edgeTarget Y) hT₁).symm.trans (edgeTarget_δ Y T 1)))) hr₁)
  rw [compFirst_pathWitness, compSecond_pathWitness, compComposite_pathWitness] at k
  refine Eq.trans (congrArg₂ (· ≫ ·) ?_ ?_) (k.trans ?_)
  · exact congrArg hoCat.homMk (congrArg SSet.yonedaEquiv
      (mapSpace.pathPoint_congr Y hT₂.symm _ _ _ _ _ _ _ _))
  · -- the path of the targets is the degenerate arrow with the two paths of the square
    refine hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq ?_)
    refine Eq.trans ?_ (congrArg (fun t => SSet.π₀.mk (SSet.yonedaEquiv t))
      (mapSpace.pathPoint_congr Y hT₀.symm q r
        (hq₀.trans (congrArg SSet.const (mapSpace.edgeSource_σ Y _).symm)) ht₁'
        (hr₀.trans (congrArg SSet.const (mapSpace.edgeTarget_σ Y _).symm)) hr₁ _ _))
    refine (π₀_mk_pathPoint_eq (q ≫ Y.σ 0) (intervalMax ≫ q) (lift (fst _ _) intervalMax ≫ Q)
      ?_ ?_ ?_ ?_ ?_ ?_ (p' := SSet.const y) (r' := (γ ≫ Φ) ≫ objLevel X) ?_ ?_ ?_ ?_
      _ _ _ _ _ _ _ _).symm
    · rw [← Category.assoc, hq₀, SSet.const_comp]
    · rw [← Category.assoc, ht₁', SSet.const_comp]
    · rw [reassoc_of% lift_const_zero_id_intervalMax, Category.assoc, σ_comp_map_const,
        Category.comp_id]
    · rw [reassoc_of% lift_const_one_id_intervalMax]
      exact hc 1 q y ht₁'
    · rw [← Category.assoc, comp_lift, lift_fst, lift_const_zero_id_intervalMax, hsides 0 h₀,
        Category.assoc, σ_comp_map_const, Category.comp_id]
    · rw [← Category.assoc, comp_lift, lift_fst, lift_const_one_id_intervalMax]
      exact hQ11
    · rw [reassoc_of% lift_id_const_zero_intervalMax]
    · rw [reassoc_of% lift_id_const_one_intervalMax]
      exact hc 1 q y ht₁'
    · rw [← Category.assoc, comp_lift, lift_fst, lift_id_const_zero_intervalMax]
    · rw [← Category.assoc, comp_lift, lift_fst, lift_id_const_one_intervalMax]
      exact hQ1
  · -- the family over the path
    refine hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq ?_)
    refine Eq.trans (congrArg (fun t => SSet.π₀.mk (SSet.yonedaEquiv t))
      (mapSpace.pathPoint_congr Y hT₁ p r _ hp₁ _ hr₁ hp₀ hr₀)) ?_
    refine π₀_mk_pathPoint_eq (γ ≫ Ψ) (lift (snd _ _ ≫ γ) (fst _ _) ≫ hs)
      (lift intervalMax (fst _ _) ≫ Q) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ _ _ _
    · rw [← Category.assoc, h₀, SSet.const_comp]
    · rw [← Category.assoc, h₁, SSet.const_comp]
    · rw [← Category.assoc, comp_lift, lift_fst, lift_snd_assoc, Category.id_comp, hι₀,
        Category.assoc, hs₀, Category.assoc]
    · rw [← Category.assoc, comp_lift, lift_fst, lift_snd_assoc, Category.id_comp,
        hι₁]
      exact (Category.assoc _ _ _).trans ((congrArg (γ ≫ ·) hs₁).trans (SSet.comp_const _ _))
    · rw [← Category.assoc, comp_lift, lift_fst, lift_const_zero_id_intervalMax, hQ0]
    · rw [← Category.assoc, comp_lift, lift_fst, lift_const_one_id_intervalMax]
      exact hQ11
    · rw [← Category.assoc, comp_lift, lift_fst, lift_snd_assoc, hc 0 γ x h₀]
    · rw [← Category.assoc, comp_lift, lift_fst, lift_snd_assoc, hc 1 γ x' h₁]
    · rw [← Category.assoc, comp_lift, lift_fst, lift_id_const_zero_intervalMax]
    · rw [← Category.assoc, comp_lift, lift_fst, lift_id_const_one_intervalMax, hsides 1 h₁]

end FusionFieldTheory
