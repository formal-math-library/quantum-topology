/-
Morphisms of the homotopy category given by paths of objects.
-/
import Canon.HigherCat.LoopAction
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.Lemmas.HigherCat.GroupNerveArrows
import Canon.Lemmas.HigherCat.HoCat
import Canon.Lemmas.HigherCat.KanEdge

/-!
# Paths of objects as morphisms

`hoCat.homOfPath` turns paths of objects into morphisms of the homotopy category. It is
functorial: the three sides of a triangle of objects give a composite, constant paths give
identities and maps of simplicial spaces carry the morphism of a path to that of the image path.
In a Kan space of objects the morphism of every path is invertible, as a horn filler gives it a
right inverse.

## Main results

* `FusionFieldTheory.RotationSphere.homOfPath_const_eq`: constant paths.
* `FusionFieldTheory.RotationSphere.homOfPath_triangle`: triangles of objects.
* `FusionFieldTheory.RotationSphere.isIso_homOfPath_of_kan`: invertibility.
* `FusionFieldTheory.RotationSphere.exists_map_homOfPath_eq`: images of paths.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace FusionFieldTheory.RotationSphere

open HigherCat HigherCat.NUpleSimplicialSpace

section Slide

variable (S : SimplicialObject SSet.{u}) (τ : Δ[2] ⟶ S _⦋0⦌) {x y z : (S _⦋0⦌) _⦋0⦌}
  {q r s : Δ[1] ⟶ S _⦋0⦌}

/-- Along a triangle of objects the degenerate arrow on the first vertex, with the sides out of
it as its paths, moves to the degenerate arrow on the second vertex. -/
theorem nonempty_edge_along_triangle (hq : SSet.stdSimplex.δ 2 ≫ τ = q)
    (hr : SSet.stdSimplex.δ 0 ≫ τ = r) (hs : SSet.stdSimplex.δ 1 ≫ τ = s)
    (hqs : intervalVertex 0 ≫ q = SSet.const (edgeSource S ((S.σ 0).app (op ⦋0⦌) x)))
    (hq₁ : intervalVertex 1 ≫ q = SSet.const y)
    (hst : intervalVertex 0 ≫ s = SSet.const (edgeTarget S ((S.σ 0).app (op ⦋0⦌) x)))
    (hs₁ : intervalVertex 1 ≫ s = SSet.const z)
    (hys : intervalVertex 0 ≫ (SSet.const y : Δ[1] ⟶ S _⦋0⦌) =
      SSet.const (edgeSource S ((S.σ 0).app (op ⦋0⦌) y)))
    (hy₁ : intervalVertex 1 ≫ (SSet.const y : Δ[1] ⟶ S _⦋0⦌) = SSet.const y)
    (hrt : intervalVertex 0 ≫ r = SSet.const (edgeTarget S ((S.σ 0).app (op ⦋0⦌) y)))
    (hr₁ : intervalVertex 1 ≫ r = SSet.const z) :
    Nonempty (SSet.Edge
      (SSet.yonedaEquiv (mapSpace.pathPoint S _ q s hqs hq₁ hst hs₁))
      (SSet.yonedaEquiv (mapSpace.pathPoint S _ (SSet.const y) r hys hy₁ hrt hr₁))) := by
  have hq₀ : intervalVertex 0 ≫ q = SSet.const x := by rw [hqs, mapSpace.edgeSource_σ]
  let H : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ S _⦋0⦌ ⊗ S _⦋0⦌ :=
    lift (intervalMax ≫ q) (squareToTriangle ≫ τ)
  have start : (q ≫ S.σ 0) ≫ lift (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) =
      MonoidalClosed.curry H ≫ pathSpace.ev _ 0 := by
    simp only [H, pathSpace.comp_ev, MonoidalClosed.uncurry_curry, pathSpace.incl, Category.assoc,
      comp_lift, σ_comp_map_const, Category.comp_id,
      reassoc_of% lift_const_zero_id_intervalMax,
      reassoc_of% lift_const_zero_id_squareToTriangle, hq]
  have last : intervalVertex 1 ≫ s = SSet.const (τ.app (op ⦋0⦌)
      (SSet.stdSimplex.obj₀Equiv.symm 2)) := by
    rw [← hs, ← SSet.const_comp, ← Category.assoc]
    congr 1
  have finish : SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫
      (lift (SSet.const y) (SSet.const z) : Δ[0] ⟶ S _⦋0⦌ ⊗ S _⦋0⦌) =
      MonoidalClosed.curry H ≫ pathSpace.ev _ 1 := by
    simp only [H, pathSpace.comp_ev, MonoidalClosed.uncurry_curry, pathSpace.incl, comp_lift,
      reassoc_of% lift_const_one_id_intervalMax,
      reassoc_of% lift_const_one_id_squareToTriangle, SSet.const_comp, SSet.comp_const]
    have ey := congrArg SSet.yonedaEquiv (hq₁.symm.trans (SSet.const_comp _ _))
    have ez := congrArg SSet.yonedaEquiv (hs₁.symm.trans last)
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at ey ez
    exact congrArg₂ (fun a b => lift (SSet.const a) (SSet.const b)) ey ez
  refine ⟨edgeOfEndpoints (hoPullback.mk (q ≫ S.σ 0) _ (MonoidalClosed.curry H) start finish)
    ((hoPullback.comp_mk _ _ _ _ _ _).trans (hoPullback.mk_congr _ _ ?_
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_))
    ((hoPullback.comp_mk _ _ _ _ _ _).trans (hoPullback.mk_congr _ _ ?_
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_))⟩
  · rw [← Category.assoc, hq₀, SSet.const_comp]
  · rw [← MonoidalClosed.curry_natural_left, pathSpace.ofHom, whiskerLeft_intervalVertex,
      Category.assoc]
    simp only [H]
    rw [comp_lift, reassoc_of% lift_id_const_zero_intervalMax,
      reassoc_of% lift_id_const_zero_squareToTriangle, hs]
  · rw [← Category.assoc, hq₁, SSet.const_comp]
  · rw [← MonoidalClosed.curry_natural_left, pathSpace.ofHom, whiskerLeft_intervalVertex,
      Category.assoc]
    simp only [H]
    rw [comp_lift, reassoc_of% lift_id_const_one_intervalMax,
      reassoc_of% lift_id_const_one_squareToTriangle, hr, SSet.const_comp]
    have ey := congrArg SSet.yonedaEquiv (hq₁.symm.trans (SSet.const_comp _ _))
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at ey
    exact congrArg (fun a => MonoidalClosed.curry (fst _ _ ≫ lift (SSet.const a) r)) ey.symm

end Slide

/-- A map of simplicial spaces carries the degenerate arrow with a path at its target to that
with the image path. -/
theorem pathPoint_map {S T : SimplicialObject SSet.{u}} (φ : S ⟶ T) {x y : (S _⦋0⦌) _⦋0⦌}
    {x' y' : (T _⦋0⦌) _⦋0⦌} (hx : (φ.app (op ⦋0⦌)).app (op ⦋0⦌) x = x')
    (hy : (φ.app (op ⦋0⦌)).app (op ⦋0⦌) y = y') (q : Δ[1] ⟶ S _⦋0⦌)
    (h₀ : intervalVertex 0 ≫ q = SSet.const x) (h₁ : intervalVertex 1 ≫ q = SSet.const y)
    (hf hg) :
    mapSpace.pathPoint S ((S.σ 0).app (op ⦋0⦌) x) (SSet.const x) q
        (by rw [SSet.comp_const, mapSpace.edgeSource_σ]) (SSet.comp_const _ _)
        (by rw [h₀, mapSpace.edgeTarget_σ]) h₁ ≫
        hoPullback.map (f' := lift (T.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
            (T.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
          (g' := lift (SSet.const x') (SSet.const y'))
          (φ.app (op ⦋1⦌)) (𝟙 Δ[0]) (φ.app (op ⦋0⦌) ⊗ₘ φ.app (op ⦋0⦌)) hf hg =
      mapSpace.pathPoint T ((T.σ 0).app (op ⦋0⦌) x') (SSet.const x') (q ≫ φ.app (op ⦋0⦌))
        (by rw [SSet.comp_const, mapSpace.edgeSource_σ]) (SSet.comp_const _ _)
        (by rw [mapSpace.edgeTarget_σ, ← Category.assoc, h₀, SSet.const_comp, hx])
        (by rw [← Category.assoc, h₁, SSet.const_comp, hy]) := by
  subst hx hy
  refine (hoPullback.mk_map _ _ _ _ _ _ _ _ _ _).trans
    (hoPullback.mk_congr _ _ ?_ (Category.comp_id _) ?_)
  · rw [SSet.const_comp, ← NatTrans.comp_app_apply, SimplicialObject.σ, φ.naturality,
      NatTrans.comp_app_apply]
    rfl
  · rw [pathSpace.ofHom_map, lift_map, SSet.const_comp]

section Morphism

variable {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + 1)} {x y z : X.Obj}

/-- A constant path gives the identity. -/
theorem homOfPath_const_eq
    (h₀ : intervalVertex 0 ≫ (SSet.const (X.objZero x) : Δ[1] ⟶ X.zeroSlice _⦋0⦌) =
      SSet.const (X.objZero x))
    (h₁ : intervalVertex 1 ≫ (SSet.const (X.objZero x) : Δ[1] ⟶ X.zeroSlice _⦋0⦌) =
      SSet.const (X.objZero x)) :
    hoCat.homOfPath (SSet.const (X.objZero x)) h₀ h₁ = 𝟙 (hoCat.mk x) := by
  rw [← hoCat.homMk_idHom x, X.idHom_eq_idPoint]
  exact congrArg hoCat.homMk (mapSpace.yonedaEquiv_pathPoint_const X.zeroSlice _
    (mapSpace.edgeSource_σ _ _) (mapSpace.edgeTarget_σ _ _))

/-- The morphisms of the sides of a triangle of objects compose. -/
theorem homOfPath_triangle (τ : Δ[2] ⟶ X.zeroSlice _⦋0⦌) {q r s : Δ[1] ⟶ X.zeroSlice _⦋0⦌}
    (hq : SSet.stdSimplex.δ 2 ≫ τ = q) (hr : SSet.stdSimplex.δ 0 ≫ τ = r)
    (hs : SSet.stdSimplex.δ 1 ≫ τ = s)
    (hq₀ : intervalVertex 0 ≫ q = SSet.const (X.objZero x))
    (hq₁ : intervalVertex 1 ≫ q = SSet.const (X.objZero y))
    (hr₀ : intervalVertex 0 ≫ r = SSet.const (X.objZero y))
    (hr₁ : intervalVertex 1 ≫ r = SSet.const (X.objZero z))
    (hs₀ : intervalVertex 0 ≫ s = SSet.const (X.objZero x))
    (hs₁ : intervalVertex 1 ≫ s = SSet.const (X.objZero z)) :
    hoCat.homOfPath q hq₀ hq₁ ≫ hoCat.homOfPath r hr₀ hr₁ = hoCat.homOfPath s hs₀ hs₁ := by
  have vertex : ∀ (S : SimplicialObject SSet.{u}) (a : (S _⦋0⦌) _⦋0⦌) (j : Fin 3),
      triangleVertex S ((S.σ 0).app (op ⦋0⦌) ((S.σ 0).app (op ⦋0⦌) a)) j = a := fun S a j => by
    have h : SimplexCategory.const ⦋0⦌ ⦋2⦌ j ≫ SimplexCategory.σ (0 : Fin 2) ≫
        SimplexCategory.σ (0 : Fin 1) = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
    simp only [triangleVertex, SimplicialObject.σ, ← NatTrans.comp_app_apply, ← Functor.map_comp,
      ← op_comp, h, op_id, S.map_id]
    rfl
  let w := compSpace.pathPoint X.zeroSlice _ (SSet.const (X.objZero x)) q s
    (by rw [SSet.comp_const, vertex]) (SSet.comp_const _ _) (by rw [hq₀, vertex]) hq₁
    (by rw [hs₀, vertex]) hs₁
  obtain ⟨e⟩ := nonempty_edge_along_triangle X.zeroSlice τ (x := X.objZero x) hq hr hs
    (by rw [hq₀, mapSpace.edgeSource_σ]) hq₁ (by rw [hs₀, mapSpace.edgeTarget_σ]) hs₁
    (by rw [SSet.comp_const, mapSpace.edgeSource_σ]) (SSet.comp_const _ _)
    (by rw [hr₀, mapSpace.edgeTarget_σ]) hr₁
  have h₁ := (SSet.yonedaEquiv_comp w _).symm.trans (congrArg SSet.yonedaEquiv
    ((compSpace.pathPoint_first X.zeroSlice _ _ _ _ _ _ _ _ _ _).trans
      (mapSpace.pathPoint_congr X.zeroSlice (δ_σ_σ (X.objZero x) 2) _ _ _ _ _ _
        (by rw [SSet.comp_const, mapSpace.edgeSource_σ]) (by rw [hq₀, mapSpace.edgeTarget_σ]))))
  have h₂ := (SSet.yonedaEquiv_comp w _).symm.trans (congrArg SSet.yonedaEquiv
    ((compSpace.pathPoint_second X.zeroSlice _ _ _ _ _ _ _ _ _ _).trans
      (mapSpace.pathPoint_congr X.zeroSlice (δ_σ_σ (X.objZero x) 0) _ _ _ _ _ _
        (by rw [hq₀, mapSpace.edgeSource_σ]) (by rw [hs₀, mapSpace.edgeTarget_σ]))))
  have h₃ := (SSet.yonedaEquiv_comp w _).symm.trans (congrArg SSet.yonedaEquiv
    ((compSpace.pathPoint_composite X.zeroSlice _ _ _ _ _ _ _ _ _ _).trans
      (mapSpace.pathPoint_congr X.zeroSlice (δ_σ_σ (X.objZero x) 1) _ _ _ _ _ _
        (by rw [SSet.comp_const, mapSpace.edgeSource_σ]) (by rw [hs₀, mapSpace.edgeTarget_σ]))))
  have k := hoCat.homMk_comp (X := X) (x := x) (y := y) (z := z) (SSet.yonedaEquiv w)
  have c₁ : objMap (X.compFirst x y z) (SSet.yonedaEquiv w) = _ := h₁
  have c₂ : objMap (X.compSecond x y z) (SSet.yonedaEquiv w) = _ := h₂
  have c₃ : objMap (X.compComposite x y z) (SSet.yonedaEquiv w) = _ := h₃
  rw [c₁, c₂, c₃, hoCat.homMk_eq_of_isEquivalentObj (isEquivalentObj_of_edge _ e)] at k
  exact k

/-- In a Kan space of objects the morphism of a path is invertible. -/
theorem isIso_homOfPath_of_kan [SSet.KanComplex (X.zeroSlice _⦋0⦌)]
    (q : Δ[1] ⟶ X.zeroSlice _⦋0⦌) (h₀ : intervalVertex 0 ≫ q = SSet.const (X.objZero x))
    (h₁ : intervalVertex 1 ≫ q = SSet.const (X.objZero y)) :
    IsIso (hoCat.homOfPath q h₀ h₁) := by
  have right : ∀ {x y : X.Obj} (q : Δ[1] ⟶ X.zeroSlice _⦋0⦌)
      (h₀ : intervalVertex 0 ≫ q = SSet.const (X.objZero x))
      (h₁ : intervalVertex 1 ≫ q = SSet.const (X.objZero y)),
      ∃ (r : Δ[1] ⟶ X.zeroSlice _⦋0⦌) (g₀ : intervalVertex 0 ≫ r = SSet.const (X.objZero y))
        (g₁ : intervalVertex 1 ≫ r = SSet.const (X.objZero x)),
        hoCat.homOfPath q h₀ h₁ ≫ hoCat.homOfPath r g₀ g₁ = 𝟙 _ := by
    intro x y q h₀ h₁
    let f : ∀ (j : Fin 3) (_ : j ≠ 0), Δ[1] ⟶ X.zeroSlice _⦋0⦌ :=
      fun j _ => if j = 2 then q else SSet.const (X.objZero x)
    have hf : SSet.horn.IsCompatible f := by
      rw [SSet.horn.isCompatible_iff]
      intro j k hj hk hjk
      fin_cases j <;> fin_cases k <;> simp at hj hk hjk
      have e : q.app (op ⦋0⦌) (SSet.stdSimplex.const 1 0 (op ⦋0⦌)) = X.objZero x := by
        have e := congrArg SSet.yonedaEquiv h₀
        rw [intervalVertex, SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at e
        exact e
      simp [f, SSet.stdSimplex.δ_one_eq_const, SSet.comp_const]
      exact (congrArg SSet.const e).symm
    obtain ⟨φ, hφ⟩ := hf.exists_lift_of_kanComplex
    have hq : SSet.stdSimplex.δ 2 ≫ φ = q := hφ 2 (by decide)
    have hs : SSet.stdSimplex.δ 1 ≫ φ = SSet.const (X.objZero x) := hφ 1 (by decide)
    have g₀ : intervalVertex 0 ≫ SSet.stdSimplex.δ 0 ≫ φ = SSet.const (X.objZero y) := by
      rw [← h₁, ← hq]
      simp only [intervalVertex, ← SSet.stdSimplex.δ_one_eq_const,
        ← SSet.stdSimplex.δ_zero_eq_const]
      exact ((reassoc_of% (SSet.stdSimplex.{u}.δ_comp_δ (n := 0) (i := 0) (j := 1)
        (by decide))) φ).symm
    have g₁ : intervalVertex 1 ≫ SSet.stdSimplex.δ 0 ≫ φ = SSet.const (X.objZero x) := by
      rw [← SSet.comp_const (intervalVertex 1) (X.objZero x), ← hs]
      simp only [intervalVertex, ← SSet.stdSimplex.δ_zero_eq_const]
      exact ((reassoc_of% (SSet.stdSimplex.{u}.δ_comp_δ (n := 0) (i := 0) (j := 0)
        (by decide))) φ).symm
    exact ⟨_, g₀, g₁, (homOfPath_triangle φ hq rfl hs h₀ h₁ g₀ g₁ (SSet.comp_const _ _)
      (SSet.comp_const _ _)).trans (homOfPath_const_eq _ _)⟩
  obtain ⟨r, g₀, g₁, hqr⟩ := right q h₀ h₁
  obtain ⟨q', g₀', g₁', hrq⟩ := right r g₀ g₁
  have e : hoCat.homOfPath q h₀ h₁ = hoCat.homOfPath q' g₀' g₁' := by
    rw [← Category.comp_id (hoCat.homOfPath q h₀ h₁), ← hrq, ← Category.assoc, hqr,
      Category.id_comp]
  exact ⟨_, hqr, e ▸ hrq⟩

/-- A map of simplicial spaces carries the morphism of a path to that of the image path. -/
theorem exists_map_homOfPath_eq (f : X ⟶ Y) (q : Δ[1] ⟶ X.zeroSlice _⦋0⦌)
    (h₀ : intervalVertex 0 ≫ q = SSet.const (X.objZero x))
    (h₁ : intervalVertex 1 ≫ q = SSet.const (X.objZero y)) :
    ∃ (g₀ : intervalVertex 0 ≫ q ≫ ((curryMap f).app (op ⦋0⦌)).app (op (zeroIndex n)) =
        SSet.const (Y.objZero (objMap f x)))
      (g₁ : intervalVertex 1 ≫ q ≫ ((curryMap f).app (op ⦋0⦌)).app (op (zeroIndex n)) =
        SSet.const (Y.objZero (objMap f y))),
      (hoCat.map f).map (hoCat.homOfPath q h₀ h₁) =
        hoCat.homOfPath (q ≫ ((curryMap f).app (op ⦋0⦌)).app (op (zeroIndex n))) g₀ g₁ := by
  let φ : X.zeroSlice ⟶ Y.zeroSlice :=
    Functor.whiskerRight (curryMap f) ((evaluation _ SSet.{u}).obj (op (zeroIndex n)))
  have image : ∀ w : X.Obj, (φ.app (op ⦋0⦌)).app (op ⦋0⦌) (X.objZero w) =
      Y.objZero (objMap f w) := fun w => congrArg (fun t => t.app (op ⦋0⦌) w)
    (f.naturality (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op)
  refine ⟨(Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₀).trans
      ((SSet.const_comp _ _).trans (congrArg SSet.const (image x)))),
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
      ((SSet.const_comp _ _).trans (congrArg SSet.const (image y)))), ?_⟩
  exact (hoCat.map_map_homMk f _).trans (congrArg hoCat.homMk
    ((SSet.yonedaEquiv_comp _ ((homSpaceMap f x y).app (op (zeroIndex n)))).symm.trans
      (congrArg SSet.yonedaEquiv (pathPoint_map φ (image x) (image y) q h₀ h₁
        (by ext : 1 <;> simp)
        (by rw [lift_map, SSet.const_comp, SSet.const_comp, image, image, Category.id_comp])))))

end Morphism

end FusionFieldTheory.RotationSphere
