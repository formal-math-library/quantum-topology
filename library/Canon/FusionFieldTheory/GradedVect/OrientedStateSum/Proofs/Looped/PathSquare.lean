/-
Squares of objects give commuting squares of the morphisms of their sides.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.MovingEnds
import Canon.Lemmas.HigherCat.InvertibleArrow
import Canon.Lemmas.InfinityCat.Boundary

/-!
# Squares of paths of objects

In the homotopy category of a multisimplicial space, without a Segal condition, the morphisms of
the sides of a square of objects commute: both ways round are the morphism of the diagonal.
So paths with the same ends in a space in which triangles fill give one morphism.

## Main results

* `FusionFieldTheory.pathHom_comp_pathHom_eq_diagonal`: one way round.
* `FusionFieldTheory.pathHom_comp_pathHom_of_square`: **the square commutes.**
* `FusionFieldTheory.pathHom_eq_of_eq_ends`: paths with the same ends where triangles fill.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace

noncomputable section

namespace FusionFieldTheory

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 1)} {a b c d : X.Obj}

/-- Equal maps of a point are maps to equal vertices. -/
theorem eq_of_const_eq {Z : SSet.{0}} {v w : Z _⦋0⦌}
    (h : (SSet.const v : Δ[0] ⟶ Z) = SSet.const w) : v = w :=
  (const_app_vertex v (SSet.stdSimplex.obj₀Equiv.symm 0)).symm.trans
    ((congrArg (fun f => f.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) h).trans
      (const_app_vertex w _))

/-- The morphisms of equal paths are equal. -/
theorem pathHom_congr {γ γ' : Δ[1] ⟶ X.obj (op (zeroIndex (n + 1)))} (h : γ = γ')
    (h₀ : intervalVertex 0 ≫ γ = SSet.const a) (h₁ : intervalVertex 1 ≫ γ = SSet.const b) :
    pathHom γ h₀ h₁ = pathHom γ' (h ▸ h₀) (h ▸ h₁) := by
  subst h
  rfl

/-- The first side followed by the last one is the diagonal. -/
theorem pathHom_comp_pathHom_eq_diagonal (S : Δ[1] ⊗ Δ[1] ⟶ X.obj (op (zeroIndex (n + 1))))
    {l t r : Δ[1] ⟶ X.obj (op (zeroIndex (n + 1)))}
    (hl : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ S = l)
    (ht : lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ S = t)
    (hr : lift (𝟙 Δ[1]) (𝟙 Δ[1]) ≫ S = r)
    (hl₀ : intervalVertex 0 ≫ l = SSet.const a) (hl₁ : intervalVertex 1 ≫ l = SSet.const c)
    (ht₀ : intervalVertex 0 ≫ t = SSet.const c) (ht₁ : intervalVertex 1 ≫ t = SSet.const d)
    (hr₀ : intervalVertex 0 ≫ r = SSet.const a) (hr₁ : intervalVertex 1 ≫ r = SSet.const d) :
    pathHom l hl₀ hl₁ ≫ pathHom t ht₀ ht₁ = pathHom r hr₀ hr₁ := by
  subst hl ht hr
  let Y := X.zeroSlice
  -- the degenerate arrow at the first corner, moved along the segments below the diagonal
  let hs : Δ[1] ⊗ Δ[1] ⟶ Y _⦋0⦌ := SSet.const (X.objZero a)
  let hT : Δ[1] ⊗ Δ[1] ⟶ Y _⦋0⦌ := lift intervalMin (snd _ _) ≫ S ≫ objLevel X
  let Ψ : Δ[1] ⟶ Y _⦋1⦌ := SSet.const ((Y.σ 0).app (op ⦋0⦌) (X.objZero a))
  let Φ : Δ[1] ⟶ X.obj (op (zeroIndex (n + 1))) :=
    lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ S
  have hfix : (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) : Δ[1] ⟶ Δ[1] ⊗ Δ[1]) ≫ S =
        SSet.const a := by
    have h := congrArg (fun f => SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ f) hl₀
    simp only [intervalVertex, ← Category.assoc, comp_lift, SSet.comp_const,
      Category.comp_id] at h
    exact h
  have hs₀ : SSet.ι₀ ≫ hs = Ψ ≫ Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op := by
    rw [SSet.comp_const, SSet.const_comp]
    exact congrArg SSet.const (mapSpace.edgeSource_σ Y _).symm
  have ht₀' : SSet.ι₀ ≫ hT = Ψ ≫ Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op := by
    rw [SSet.const_comp]
    refine Eq.trans ?_ (congrArg SSet.const (mapSpace.edgeTarget_σ Y _).symm)
    have h : SSet.ι₀ ≫ lift intervalMin (snd (Δ[1] : SSet.{0}) Δ[1]) =
        lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))
          (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) := by
      rw [comp_lift, SSet.ι₀_snd, show (SSet.ι₀ : (Δ[1] : SSet.{0}) ⟶ _) =
        lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) from rfl,
        lift_id_const_zero_intervalMin]
    simp only [hT, ← Category.assoc, h, hfix, SSet.const_comp]
    rfl
  have ht₁' : SSet.ι₁ ≫ hT = Φ ≫ objLevel X := by
    simp only [hT, Φ, ← Category.assoc]
    refine congrArg (· ≫ objLevel X) (congrArg (· ≫ S) ?_)
    rw [comp_lift, SSet.ι₁_snd, show (SSet.ι₁ : (Δ[1] : SSet.{0}) ⟶ _) =
        lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) from rfl,
        lift_id_const_one_intervalMin]
  have key := movingEndsHom_comp_pathHom (u := a) Ψ Φ hs hs₀ (SSet.comp_const _ _) hT ht₀' ht₁'
    (x := SSet.stdSimplex.obj₀Equiv.symm 0) (x' := SSet.stdSimplex.obj₀Equiv.symm 1) (𝟙 Δ[1])
    (Category.comp_id _) (Category.comp_id _)
  obtain rfl : Φ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) = c :=
    eq_of_const_eq ((SSet.const_comp _ Φ).symm.trans ht₀)
  obtain rfl : Φ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) = d :=
    eq_of_const_eq ((SSet.const_comp _ Φ).symm.trans ht₁)
  have hmk : ∀ {x y : (Y _⦋0⦌) _⦋0⦌} {e e' : (Y _⦋1⦌) _⦋0⦌} {p q p' q' : Δ[1] ⟶ Y _⦋0⦌},
      e = e' → p = p' → q = q' → ∀ (u₀ : intervalVertex 0 ≫ p = SSet.const (edgeSource Y e))
        (u₁ : intervalVertex 1 ≫ p = SSet.const x)
        (w₀ : intervalVertex 0 ≫ q = SSet.const (edgeTarget Y e))
        (w₁ : intervalVertex 1 ≫ q = SSet.const y)
        (u₀' : intervalVertex 0 ≫ p' = SSet.const (edgeSource Y e'))
        (u₁' : intervalVertex 1 ≫ p' = SSet.const x)
        (w₀' : intervalVertex 0 ≫ q' = SSet.const (edgeTarget Y e'))
        (w₁' : intervalVertex 1 ≫ q' = SSet.const y),
        mapSpace.pathPoint Y e p q u₀ u₁ w₀ w₁ = mapSpace.pathPoint Y e' p' q' u₀' u₁' w₀' w₁' := by
    intro x y e e' p q p' q' he hp hq
    subst he hp hq
    intros
    rfl
  have htrack : ∀ v : (Δ[1] : SSet.{0}) _⦋0⦌,
      lift (SSet.const v) (𝟙 Δ[1]) ≫ hT =
        (lift (lift (SSet.const v) (𝟙 Δ[1]) ≫ intervalMin) (𝟙 Δ[1]) ≫ S) ≫ objLevel X := fun v => by
    simp only [hT, ← Category.assoc, comp_lift, lift_snd]
  refine Eq.trans (congrArg₂ (· ≫ ·) ?_ ?_) (key.trans ?_)
  · refine congrArg hoCat.homMk (congrArg SSet.yonedaEquiv ?_)
    refine hmk (const_app_vertex _ _).symm (SSet.comp_const _ _).symm ?_ _ _ _ _ _ _ _ _
    rw [htrack, lift_const_zero_id_intervalMin]
  · exact pathHom_congr (Category.id_comp _).symm _ _
  · refine congrArg hoCat.homMk (congrArg SSet.yonedaEquiv ?_)
    refine hmk (const_app_vertex _ _) (SSet.comp_const _ _) ?_ _ _ _ _ _ _ _ _
    rw [htrack, lift_const_one_id_intervalMin]

/-- **The square commutes**: both ways round are the morphism of its diagonal. -/
theorem pathHom_comp_pathHom_of_square (S : Δ[1] ⊗ Δ[1] ⟶ X.obj (op (zeroIndex (n + 1))))
    {l t q r : Δ[1] ⟶ X.obj (op (zeroIndex (n + 1)))}
    (hl : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ S = l)
    (ht : lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ S = t)
    (hq : lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ S = q)
    (hr : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ S = r)
    (hl₀ : intervalVertex 0 ≫ l = SSet.const a) (hl₁ : intervalVertex 1 ≫ l = SSet.const c)
    (ht₀ : intervalVertex 0 ≫ t = SSet.const c) (ht₁ : intervalVertex 1 ≫ t = SSet.const d)
    (hq₀ : intervalVertex 0 ≫ q = SSet.const a) (hq₁ : intervalVertex 1 ≫ q = SSet.const b)
    (hr₀ : intervalVertex 0 ≫ r = SSet.const b) (hr₁ : intervalVertex 1 ≫ r = SSet.const d) :
    pathHom q hq₀ hq₁ ≫ pathHom r hr₀ hr₁ = pathHom l hl₀ hl₁ ≫ pathHom t ht₀ ht₁ := by
  have hd₀ : intervalVertex 0 ≫ lift (𝟙 Δ[1]) (𝟙 Δ[1]) ≫ S = SSet.const a := by
    rw [← hl₀, ← hl, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ S) ?_
    simp [comp_lift, SSet.comp_const, intervalVertex]
  have hd₁ : intervalVertex 1 ≫ lift (𝟙 Δ[1]) (𝟙 Δ[1]) ≫ S = SSet.const d := by
    rw [← ht₁, ← ht, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ S) ?_
    simp [comp_lift, SSet.comp_const, intervalVertex]
  refine Eq.trans ?_ (pathHom_comp_pathHom_eq_diagonal S hl ht rfl hl₀ hl₁ ht₀ ht₁ hd₀ hd₁).symm
  refine (pathHom_comp_pathHom_eq_diagonal (lift (snd _ _) (fst _ _) ≫ S) ?_ ?_ ?_ hq₀ hq₁ hr₀ hr₁
    hd₀ hd₁)
  all_goals rw [← Category.assoc, comp_lift, lift_snd, lift_fst]
  exacts [hq, hr]

section Triangle

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 1)}

/-- The vertices of the triangle that collapses the last side of the square. -/
def triangleVertexOfSquare : Fin 2 × Fin 2 →o Fin 3 where
  toFun x := if x.2 = 1 then 2 else x.1.castSucc
  monotone' := by decide

/-- The projection of the square to the triangle that collapses its last side. -/
def squareToTriangle : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ Δ[2] where
  app _ := ↾fun x => SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    (triangleVertexOfSquare.comp ((SSet.stdSimplex.objEquiv x.1).toOrderHom.prod
      (SSet.stdSimplex.objEquiv x.2).toOrderHom)))
  naturality _ _ _ := rfl

/-- Paths with the same ends in a space in which triangles fill give the same morphism. -/
theorem pathHom_eq_of_eq_ends {S : SSet.{0}}
    (hS : ∀ σ : (∂Δ[2] : SSet.{0}) ⟶ S, ∃ τ : Δ[2] ⟶ S, ∂Δ[2].ι ≫ τ = σ)
    (f : S ⟶ X.obj (op (zeroIndex (n + 1)))) {x₀ x₁ : S _⦋0⦌} {γ γ' : Δ[1] ⟶ S}
    (h₀ : intervalVertex 0 ≫ γ = SSet.const x₀) (h₁ : intervalVertex 1 ≫ γ = SSet.const x₁)
    (h₀' : intervalVertex 0 ≫ γ' = SSet.const x₀) (h₁' : intervalVertex 1 ≫ γ' = SSet.const x₁)
    {a b : X.Obj} (ha : f.app (op ⦋0⦌) x₀ = a) (hb : f.app (op ⦋0⦌) x₁ = b) :
    pathHom (γ ≫ f) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) h₀).trans
        ((SSet.const_comp _ _).trans (congrArg SSet.const ha))))
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) h₁).trans
        ((SSet.const_comp _ _).trans (congrArg SSet.const hb)))) =
    pathHom (γ' ≫ f) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) h₀').trans
        ((SSet.const_comp _ _).trans (congrArg SSet.const ha))))
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) h₁').trans
        ((SSet.const_comp _ _).trans (congrArg SSet.const hb)))) := by
  have hedge : ∀ (δ : Δ[1] ⟶ S), intervalVertex 0 ≫ δ = SSet.const x₀ →
      intervalVertex 1 ≫ δ = SSet.const x₁ → ∃ e : SSet.Edge x₀ x₁, e.edge = SSet.yonedaEquiv δ :=
    fun δ e₀ e₁ => ⟨SSet.Edge.mk (SSet.yonedaEquiv δ)
      ((edgeOfEndpoints δ e₀ e₁).src_eq.trans (SSet.yonedaEquiv_const _))
      ((edgeOfEndpoints δ e₀ e₁).tgt_eq.trans (SSet.yonedaEquiv_const _)), rfl⟩
  obtain ⟨e, he⟩ := hedge γ h₀ h₁
  obtain ⟨e', he'⟩ := hedge γ' h₀' h₁'
  obtain ⟨σ, -, hσ⟩ := InfinityCat.exists_boundary_two e (SSet.Edge.id x₁) e'
  obtain ⟨c⟩ := hσ.1 (hS σ)
  let τ : Δ[2] ⟶ S := SSet.yonedaEquiv.symm c.simplex
  have hface : ∀ (i : Fin 3) (s : S _⦋1⦌), S.map (SimplexCategory.δ i).op c.simplex = s →
      SSet.stdSimplex.δ i ≫ τ = SSet.yonedaEquiv.symm s := fun i s h => by
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
    exact congrArg _ h
  have hc₁ : intervalVertex 1 ≫ γ' ≫ f = SSet.const b :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) h₁').trans
      ((SSet.const_comp _ _).trans (congrArg SSet.const hb)))
  have h := pathHom_comp_pathHom_of_square (squareToTriangle ≫ τ ≫ f)
    (q := γ ≫ f) (r := SSet.const b) (l := γ' ≫ f) (t := SSet.const b) ?_ ?_ ?_ ?_
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) h₀').trans
      ((SSet.const_comp _ _).trans (congrArg SSet.const ha)))) hc₁
    (SSet.comp_const _ _) (SSet.comp_const _ _)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) h₀).trans
      ((SSet.const_comp _ _).trans (congrArg SSet.const ha))))
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) h₁).trans
      ((SSet.const_comp _ _).trans (congrArg SSet.const hb))))
    (SSet.comp_const _ _) (SSet.comp_const _ _)
  · have : pathHom (X := X) (a := b) (b := b) (SSet.const b) (SSet.comp_const _ _)
        (SSet.comp_const _ _) = 𝟙 _ := by
      refine Eq.trans ?_ (homMk_degenerateArrow_self (x := b) (SSet.const (X.objZero b))
        (SSet.comp_const _ _) (SSet.comp_const _ _))
      unfold pathHom
      congr 2
      exact SSet.const_comp _ _
    simpa only [this, Category.comp_id] using h
  -- the sides of the square are the faces of the triangle
  · rw [← Category.assoc, show lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))
      (𝟙 (Δ[1] : SSet.{0})) ≫ squareToTriangle = SSet.stdSimplex.δ 1 from ?_, ← Category.assoc,
      hface 1 e'.edge c.d₁, he', Equiv.symm_apply_apply]
    apply SSet.yonedaEquiv.injective
    apply SSet.stdSimplex.objEquiv.injective
    ext i : 3
    fin_cases i <;> rfl
  · rw [← Category.assoc, show lift (𝟙 (Δ[1] : SSet.{0}))
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ squareToTriangle =
        SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) ≫ SSet.stdSimplex.δ 1 from ?_,
      Category.assoc, ← Category.assoc (SSet.stdSimplex.δ 1), hface 1 e'.edge c.d₁, he',
      Equiv.symm_apply_apply]
    · rw [← SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from Δ[1])
        (SSet.stdSimplex.obj₀Equiv.symm 1), Category.assoc, hc₁, SSet.comp_const]
    apply SSet.yonedaEquiv.injective
    apply SSet.stdSimplex.objEquiv.injective
    ext i : 3
    fin_cases i <;> rfl
  · rw [← Category.assoc, show lift (𝟙 (Δ[1] : SSet.{0}))
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ squareToTriangle = SSet.stdSimplex.δ 2
        from ?_, ← Category.assoc, hface 2 e.edge c.d₂, he, Equiv.symm_apply_apply]
    apply SSet.yonedaEquiv.injective
    apply SSet.stdSimplex.objEquiv.injective
    ext i : 3
    fin_cases i <;> rfl
  · rw [← Category.assoc, show lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1))
      (𝟙 (Δ[1] : SSet.{0})) ≫ squareToTriangle = SSet.stdSimplex.δ 0 from ?_, ← Category.assoc,
      hface 0 (SSet.Edge.id x₁).edge c.d₀]
    · have hid : SSet.yonedaEquiv.symm (SSet.Edge.id x₁).edge = (SSet.const x₁ : Δ[1] ⟶ S) :=
        SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans
          ((SSet.Edge.id_edge _).trans (congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => S.map φ.op x₁)
            (SimplexCategory.isTerminalZero.hom_ext _ _))))
      rw [hid, SSet.const_comp, hb]
    apply SSet.yonedaEquiv.injective
    apply SSet.stdSimplex.objEquiv.injective
    ext i : 3
    fin_cases i <;> rfl

/-- Equal paths between equal objects have morphisms that differ by the identifications. -/
theorem pathHom_comp_eqToHom {γ γ' : Δ[1] ⟶ X.obj (op (zeroIndex (n + 1)))} (h : γ = γ')
    {a b a' b' : X.Obj} (ea : a = a') (eb : b = b') (h₀ : intervalVertex 0 ≫ γ = SSet.const a)
    (h₁ : intervalVertex 1 ≫ γ = SSet.const b) (h₀' : intervalVertex 0 ≫ γ' = SSet.const a')
    (h₁' : intervalVertex 1 ≫ γ' = SSet.const b') :
    pathHom γ h₀ h₁ ≫ eqToHom (congrArg hoCat.mk eb) =
      eqToHom (congrArg hoCat.mk ea) ≫ pathHom γ' h₀' h₁' := by
  subst h ea eb
  simp

end Triangle

end FusionFieldTheory
