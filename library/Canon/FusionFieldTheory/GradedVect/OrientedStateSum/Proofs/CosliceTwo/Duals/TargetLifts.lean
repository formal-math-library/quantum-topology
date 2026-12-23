/-
Lifts of arrows with a given target along a map of Segal spaces.
-/
import Canon.FusionFieldTheory.Proofs.LaxCoslice.UnderSliceComplete
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.Cover
import Canon.Lemmas.HigherCat.InvertibleTriangle

/-!
# Lifts of arrows with a given target

Let `p : L ⟶ T` be a map of Segal spaces whose square at the target end of the arrows is a
homotopy pullback.  Arrows of `T` into the image of a point lift with that target, and `p`
reflects invertible arrows.

## Main results

* `FusionFieldTheory.CosliceTwo.exists_lift_of_target`: **lifts of arrows with a given target.**
* `FusionFieldTheory.CosliceTwo.isIso_of_isIso_map`: **invertible arrows are reflected.**
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat

namespace FusionFieldTheory.CosliceTwo

variable {L T : SimplicialObject SSet.{u}} {p : L ⟶ T} (hL : IsSegalSpace L) (hT : IsSegalSpace T)
  (h : IsHomotopyPullback (L.δ (n := 0) 0) (p.app (op ⦋1⦌)) (p.app (op ⦋0⦌)) (T.δ (n := 0) 0))

/-- The two short sides of the triangles of a Segal space form a homotopy pullback. -/
theorem isHomotopyPullback_sides {X : SimplicialObject SSet.{u}} (hX : IsSegalSpace X) :
    IsHomotopyPullback (X.δ (n := 1) 0) (X.δ (n := 1) 2) (X.δ (n := 0) 1) (X.δ (n := 0) 0) := by
  have hs := hX.isHomotopyPullback_segal (m := 1) (n := 1) (N := 2) rfl
  refine (isHomotopyPullback_flip_iff _ _ _ _).1 ?_
  convert hs using 1 <;> refine congrArg (fun φ ↦ X.map (Quiver.Hom.op φ)) ?_ <;> ext i : 3 <;>
    fin_cases i <;> rfl

include hL hT h in
/-- A triangle is its last side and the image of it. -/
theorem isHomotopyPullback_δ_zero :
    IsHomotopyPullback (L.δ (n := 1) 0) (p.app (op ⦋2⦌)) (p.app (op ⦋1⦌))
      (T.δ (n := 1) 0) := by
  have := hL.1 0; have := hL.1 1; have := hT.1 0; have := hT.1 1; have := hT.1 2
  have nat : ∀ {a b : ℕ} (θ : ⦋a⦌ ⟶ ⦋b⦌),
      L.map θ.op ≫ p.app (op ⦋a⦌) = p.app (op ⦋b⦌) ≫ T.map θ.op := fun θ => p.naturality θ.op
  refine ((isHomotopyPullback_sides hT).paste_iff (nat _)).1 ?_
  rw [show p.app (op ⦋2⦌) ≫ T.δ (n := 1) 2 = L.δ (n := 1) 2 ≫ p.app (op ⦋1⦌) from (nat _).symm,
    show p.app (op ⦋1⦌) ≫ T.δ (n := 0) 1 = L.δ (n := 0) 1 ≫ p.app (op ⦋0⦌) from (nat _).symm]
  exact (h.paste_iff (isHomotopyPullback_sides hL).w).2 (isHomotopyPullback_sides hL)

include hL hT h in
/-- An arrow over a degenerate one is degenerate, up to a path. -/
theorem π₀_mk_eq_σ_of_map (e : (L _⦋1⦌) _⦋0⦌) (z : (T _⦋0⦌) _⦋0⦌)
    (he : SSet.π₀.mk ((p.app (op ⦋1⦌)).app (op ⦋0⦌) e) =
      SSet.π₀.mk ((T.σ 0).app (op ⦋0⦌) z)) :
    SSet.π₀.mk e = SSet.π₀.mk ((L.σ 0).app (op ⦋0⦌) ((L.δ 0).app (op ⦋0⦌) e)) := by
  have := hL.1 0; have := hL.1 1; have := hT.1 0; have := hT.1 1
  have hw := isWeakEquivalence_hoPullback_fst_comp h (σ := T.σ 0) (T.δ_comp_σ_self (i := 0))
  let y := (L.δ 0).app (op ⦋0⦌) e
  obtain ⟨k, hk, -⟩ := hoPullback.exists_app_fst_eq_of_π₀_mk_eq (p.app (op ⦋1⦌)) (T.σ 0) e z he
  obtain ⟨k', hk', -⟩ := hoPullback.exists_app_fst_eq_of_π₀_mk_eq (p.app (op ⦋1⦌)) (T.σ 0)
    ((L.σ 0).app (op ⦋0⦌) y) ((p.app (op ⦋0⦌)).app (op ⦋0⦌) y)
    (congrArg SSet.π₀.mk (congrArg (fun f => f.app (op ⦋0⦌) y)
      (p.naturality (SimplexCategory.σ (n := 0) 0).op)))
  have hkk : SSet.π₀.mk k = SSet.π₀.mk k' := by
    refine hw.bijective_mapπ₀.1 ((SSet.mapπ₀_mk _ _).trans
      ((congrArg SSet.π₀.mk ?_).trans (SSet.mapπ₀_mk _ _).symm))
    refine (congrArg ((L.δ 0).app (op ⦋0⦌)) hk).trans (Eq.trans ?_
      (congrArg ((L.δ 0).app (op ⦋0⦌)) hk').symm)
    exact (congrArg (fun f => f.app (op ⦋0⦌) y) (L.δ_comp_σ_self (i := 0))).symm
  have := congrArg (SSet.mapπ₀ (hoPullback.fst (p.app (op ⦋1⦌)) (T.σ 0))) hkk
  rwa [SSet.mapπ₀_mk, SSet.mapπ₀_mk, hk, hk'] at this

include hL hT h in
/-- An arrow with invertible image is, up to a path, the last side of a triangle with invertible
long side and a first side with invertible image. -/
theorem exists_triangle_of_isInvertible_map (e : (L _⦋1⦌) _⦋0⦌)
    (he : IsInvertible T ((p.app (op ⦋1⦌)).app (op ⦋0⦌) e)) :
    ∃ s : (L _⦋2⦌) _⦋0⦌, SSet.π₀.mk ((L.δ 0).app (op ⦋0⦌) s) = SSet.π₀.mk e ∧
      IsInvertible L ((L.δ 1).app (op ⦋0⦌) s) ∧
      IsInvertible T ((p.app (op ⦋1⦌)).app (op ⦋0⦌) ((L.δ 2).app (op ⦋0⦌) s)) := by
  have := hL.1 1; have := hT.1 1; have := hT.1 2
  obtain ⟨-, t, ht₀, ht₁⟩ := exists_triangles_of_isInvertible he
  obtain ⟨k, hk₁, hk₂⟩ := hoPullback.exists_app_fst_eq_of_π₀_mk_eq (p.app (op ⦋1⦌))
    (T.δ (n := 1) 0) e t ht₀.symm
  obtain ⟨c, hc⟩ := (isHomotopyPullback_δ_zero hL hT h).isWeakEquivalence_lift.bijective_mapπ₀.2
    (SSet.π₀.mk k)
  obtain ⟨s, rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk] at hc
  have hs : SSet.π₀.mk ((L.δ 0).app (op ⦋0⦌) s) = SSet.π₀.mk e := by
    have := Bridge.π₀_mk_app_eq (hoPullback.fst _ _) hc
    rwa [hk₁, ← NatTrans.comp_app_apply, hoPullback.lift_fst] at this
  have hps : SSet.π₀.mk ((p.app (op ⦋2⦌)).app (op ⦋0⦌) s) = SSet.π₀.mk t := by
    have := Bridge.π₀_mk_app_eq (hoPullback.snd _ _) hc
    rwa [hk₂, ← NatTrans.comp_app_apply, hoPullback.lift_snd] at this
  have nat : ∀ i : Fin 3,
      (p.app (op ⦋1⦌)).app (op ⦋0⦌) ((L.δ i).app (op ⦋0⦌) s) =
        (T.δ i).app (op ⦋0⦌) ((p.app (op ⦋2⦌)).app (op ⦋0⦌) s) := fun i =>
    congrArg (fun f => f.app (op ⦋0⦌) s) (p.naturality (SimplexCategory.δ i).op)
  refine ⟨s, hs, ?_, ?_⟩
  · have e₁ := π₀_mk_eq_σ_of_map hL hT h ((L.δ 1).app (op ⦋0⦌) s) _
      (((congrArg SSet.π₀.mk (nat 1)).trans (Bridge.π₀_mk_app_eq (T.δ 1) hps)).trans ht₁)
    exact (isInvertible_congr_of_π₀_mk_eq hL.1 e₁).2 (isInvertible_degenerate L _)
  · rw [nat, isInvertible_congr_of_π₀_mk_eq hT.1 (Bridge.π₀_mk_app_eq (T.δ 2) hps)]
    exact isInvertible_δ_two_of_triangle hT t ((isInvertible_congr_of_π₀_mk_eq hT.1 ht₀).2 he)
      ((isInvertible_congr_of_π₀_mk_eq hT.1 ht₁).2 (isInvertible_degenerate T _))

include hL hT h in
/-- An edge with invertible image is invertible. -/
theorem isInvertible_of_map {e : (L _⦋1⦌) _⦋0⦌}
    (he : IsInvertible T ((p.app (op ⦋1⦌)).app (op ⦋0⦌) e)) : IsInvertible L e := by
  obtain ⟨s, hs₀, hs₁, hs₂⟩ := exists_triangle_of_isInvertible_map hL hT h e he
  obtain ⟨s', hs₀', hs₁', -⟩ := exists_triangle_of_isInvertible_map hL hT h _ hs₂
  exact (isInvertible_congr_of_π₀_mk_eq hL.1 hs₀).1 (isInvertible_δ_zero_of_triangle hL s
    (isInvertible_of_triangles hL s s' hs₁ hs₁' hs₀'.symm) hs₁)

/-- An arrow of a point of level `1` with paths is invertible exactly when the point is. -/
theorem isIso_pathPoint_iff {X : SimplicialObject SSet.{u}} (hX : IsSegalSpace X)
    {x y : HoPoint hX} (a : (X _⦋1⦌) _⦋0⦌) (q q' : Δ[1] ⟶ X _⦋0⦌)
    (h₀ : intervalVertex 0 ≫ q = SSet.const (edgeSource X a))
    (h₁ : intervalVertex 1 ≫ q = SSet.const x.point)
    (h₀' : intervalVertex 0 ≫ q' = SSet.const (edgeTarget X a))
    (h₁' : intervalVertex 1 ≫ q' = SSet.const y.point) :
    IsIso (C := HoPoint hX) (X := x) (Y := y)
      (SSet.π₀.mk (SSet.yonedaEquiv (mapSpace.pathPoint X a q q' h₀ h₁ h₀' h₁'))) ↔
      IsInvertible X a := by
  rw [isInvertible_iff_pathPoint X hX.1 a q q' h₀ h₁ h₀' h₁']
  constructor
  · rintro ⟨g, hg, hg'⟩
    exact ⟨⟨g, Eq.mp (congrArg _ hg) (HoPoint.isComposite_composite hX _ g)⟩,
      g, Eq.mp (congrArg _ hg') (HoPoint.isComposite_composite hX g _)⟩
  · rintro ⟨⟨g, hg⟩, g', hg'⟩
    have e₁ := HoPoint.composite_eq hX hg
    have e₂ := HoPoint.composite_eq hX hg'
    let G : y ⟶ x := g
    let G' : y ⟶ x := g'
    let F : x ⟶ y := SSet.π₀.mk (SSet.yonedaEquiv (mapSpace.pathPoint X a q q' h₀ h₁ h₀' h₁'))
    have k₁ : F ≫ G = 𝟙 x := e₁
    have k₂ : G' ≫ F = 𝟙 y := e₂
    have k : G' = G := by rw [← Category.comp_id G', ← k₁, reassoc_of% k₂]
    exact ⟨G, k₁, k ▸ k₂⟩

include hL h in
/-- **Invertible arrows are reflected.** -/
theorem isIso_of_isIso_map {x y : HoPoint hL} (v : x ⟶ y)
    (hv : IsIso ((HoPoint.map (hZ' := hT) p).map v)) : IsIso v := by
  obtain ⟨c, rfl⟩ := SSet.π₀.mk_surjective v
  obtain ⟨a, q, q', h₀, h₁, h₀', h₁', hc⟩ :=
    mapSpace.exists_eq_pathPoint _ (SSet.yonedaEquiv.symm c)
  obtain rfl : c = SSet.yonedaEquiv (mapSpace.pathPoint L a q q' h₀ h₁ h₀' h₁') :=
    SSet.yonedaEquiv.symm_apply_eq.1 hc
  refine (isIso_pathPoint_iff hL a q q' h₀ h₁ h₀' h₁').2 (isInvertible_of_map hL hT h ?_)
  let x' : HoPoint hT := (HoPoint.map p).obj x
  let y' : HoPoint hT := (HoPoint.map p).obj y
  have e := HoArrow.map_mk_pathPoint (f := p) (z := x'.point) (w := y'.point) rfl rfl a q q'
    h₀ h₁ h₀' h₁'
  refine (isIso_pathPoint_iff hT (x := x') (y := y') _ (q ≫ p.app (op ⦋0⦌))
    (q' ≫ p.app (op ⦋0⦌)) (((reassoc_of% h₀) _).trans
      ((SSet.const_comp _ _).trans (congrArg SSet.const (edgeSource_map p a).symm)))
    (((reassoc_of% h₁) _).trans (SSet.const_comp _ _))
    (((reassoc_of% h₀') _).trans
      ((SSet.const_comp _ _).trans (congrArg SSet.const (edgeTarget_map p a).symm)))
    (((reassoc_of% h₁') _).trans (SSet.const_comp _ _))).1 ((HoPoint.isIso_iff _).2 ?_)
  exact Eq.mp (congrArg HoArrow.IsIso e) ((HoPoint.isIso_iff _).1 hv)

/-- An edge of level `1` with squares over its two ends joins two points of a space of arrows. -/
theorem π₀_mk_pathPoint_eq_of_squares {X : SimplicialObject SSet.{u}}
    {x y : (X _⦋0⦌) _⦋0⦌} {a b : (X _⦋1⦌) _⦋0⦌} (E : Δ[1] ⟶ X _⦋1⦌)
    (hEa : intervalVertex 0 ≫ E = SSet.const a) (hEb : intervalVertex 1 ≫ E = SSet.const b)
    (G G' : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X _⦋0⦌) (q q' r r' : Δ[1] ⟶ X _⦋0⦌)
    (hs : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ G =
      E ≫ X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    (hs' : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ G' =
      E ≫ X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
    (hx : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ G = SSet.const x)
    (hy : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ G' = SSet.const y)
    (hq : lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ G = q)
    (hq' : lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ G' = q')
    (hr : lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ G = r)
    (hr' : lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ G' = r')
    (q₀ q₁ q₀' q₁' r₀ r₁ r₀' r₁') :
    SSet.π₀.mk (SSet.yonedaEquiv (mapSpace.pathPoint X (x := x) (y := y) a q q' q₀ q₁ q₀' q₁')) =
      SSet.π₀.mk (SSet.yonedaEquiv
        (mapSpace.pathPoint X (x := x) (y := y) b r r' r₀ r₁ r₀' r₁')) := by
  let K : Δ[1] ⟶ mapSpace X x y :=
    hoPullback.mk E (SSet.stdSimplex.isTerminalObj₀.from _)
      (MonoidalClosed.curry (lift G G'))
      (by rw [curry_comp_ev, comp_lift, comp_lift, hs, hs'])
      (by rw [curry_comp_ev, comp_lift, comp_lift, hx, hy, SSet.comp_const, SSet.comp_const])
  have key : ∀ (i : Fin 2) (c : (X _⦋1⦌) _⦋0⦌) (s s' : Δ[1] ⟶ X _⦋0⦌)
      (s₀ s₁ s₀' s₁'), intervalVertex i ≫ E = SSet.const c →
      lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ G = s →
      lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ G' = s' →
      intervalVertex i ≫ K = mapSpace.pathPoint X c s s' s₀ s₁ s₀' s₁' := by
    intro i c s s' s₀ s₁ s₀' s₁' hc hs hs'
    refine (hoPullback.comp_mk _ _ _ _ _ _).trans (hoPullback.mk_congr _ _ hc
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_)
    rw [intervalVertex_comp_curry_ofHom]
    rw [comp_lift, hs, hs']
  rw [← key 0 a q q' q₀ q₁ q₀' q₁' hEa hq hq', ← key 1 b r r' r₀ r₁ r₀' r₁' hEb hr hr']
  exact π₀_mk_intervalVertex_comp K 0 1

/-- Paths along maps with the same path are equal. -/
theorem ofHom_injective {K : SSet.{u}} {γ γ' : Δ[1] ⟶ K}
    (e : pathSpace.ofHom γ = pathSpace.ofHom γ') : γ = γ' := by
  have := congrArg (fun t => lift (𝟙 (Δ[1] : SSet.{u})) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ t)
    (MonoidalClosed.curry_injective e)
  simpa only [← Category.assoc, lift_fst, Category.id_comp] using this

/-- A path to the source of an arrow and the arrow compose as in the paths. -/
theorem comp_pathPoint_source {X : SimplicialObject SSet.{u}} (hX : IsSegalSpace X)
    {x x' y : HoPoint hX} (a : (X _⦋1⦌) _⦋0⦌) (r r' q : Δ[1] ⟶ X _⦋0⦌)
    (h₀ : intervalVertex 0 ≫ r = SSet.const (edgeSource X a))
    (h₁ : intervalVertex 1 ≫ r = SSet.const x.point)
    (h₀' : intervalVertex 0 ≫ r' = SSet.const (edgeSource X a))
    (h₁' : intervalVertex 1 ≫ r' = SSet.const x'.point)
    (k₀ : intervalVertex 0 ≫ q = SSet.const (edgeTarget X a))
    (k₁ : intervalVertex 1 ≫ q = SSet.const y.point) :
    ∃ i : x ≅ x', i.hom ≫ (SSet.π₀.mk (SSet.yonedaEquiv
        (mapSpace.pathPoint X a r' q h₀' h₁' k₀ k₁)) : x' ⟶ y) =
      SSet.π₀.mk (SSet.yonedaEquiv (mapSpace.pathPoint X a r q h₀ h₁ k₀ k₁)) := by
  let t := (X.σ (n := 1) 0).app (op ⦋0⦌) a
  have d : ∀ (θ : ⦋1⦌ ⟶ ⦋2⦌) (φ : ⦋1⦌ ⟶ ⦋1⦌), θ ≫ SimplexCategory.σ (n := 1) 0 = φ →
      (X.map θ.op).app (op ⦋0⦌) t = (X.map φ.op).app (op ⦋0⦌) a := by
    intro θ φ e
    rw [← e, op_comp, X.map_comp]
    rfl
  have d₂ : (X.δ 2).app (op ⦋0⦌) t = (X.σ (n := 0) 0).app (op ⦋0⦌) (edgeSource X a) :=
    (d _ (SimplexCategory.σ (n := 0) 0 ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (by decide)).trans (by
      rw [op_comp, X.map_comp]; rfl)
  have d₀ : (X.δ 0).app (op ⦋0⦌) t = a := (d _ (𝟙 _) (by decide)).trans (by simp)
  have d₁ : (X.δ 1).app (op ⦋0⦌) t = a := (d _ (𝟙 _) (by decide)).trans (by simp)
  have v₀ : intervalVertex 0 ≫ r = SSet.const (triangleVertex X t 0) := by
    rw [show triangleVertex X t 0 = _ from (edgeSource_δ X t 1).symm, d₁, h₀]
  have v₁ : intervalVertex 0 ≫ r' = SSet.const (triangleVertex X t 1) := by
    rw [show triangleVertex X t 1 = _ from (edgeSource_δ X t 0).symm, d₀, h₀']
  have v₂ : intervalVertex 0 ≫ q = SSet.const (triangleVertex X t 2) := by
    rw [show triangleVertex X t 2 = _ from (edgeTarget_δ X t 0).symm, d₀, k₀]
  let f : x ⟶ x' := SSet.π₀.mk (SSet.yonedaEquiv (mapSpace.pathPoint X
    ((X.δ 2).app (op ⦋0⦌) t) r r' (v₀.trans (congrArg SSet.const (edgeSource_δ X t 2).symm)) h₁
      (v₁.trans (congrArg SSet.const (edgeTarget_δ X t 2).symm)) h₁'))
  have : IsIso f := (isIso_pathPoint_iff hX _ _ _ _ _ _ _).2 (d₂ ▸ isInvertible_degenerate X _)
  refine ⟨asIso f, HoPoint.composite_eq hX ⟨SSet.yonedaEquiv
    (compSpace.pathPoint X t r r' q v₀ h₁ v₁ h₁' v₂ k₁), ?_, ?_, ?_⟩⟩ <;>
    rw [← SSet.yonedaEquiv_comp]
  · rw [compSpace.pathPoint_first]
    rfl
  · rw [compSpace.pathPoint_second]
    exact congrArg (fun P => SSet.π₀.mk (SSet.yonedaEquiv P))
      (mapSpace.pathPoint_congr X d₀ _ _ _ _ _ _ h₀' k₀)
  · rw [compSpace.pathPoint_composite]
    exact congrArg (fun P => SSet.π₀.mk (SSet.yonedaEquiv P))
      (mapSpace.pathPoint_congr X d₁ _ _ _ _ _ _ h₀ k₀)

include h in
/-- **Lifts of arrows with a given target.** -/
theorem exists_lift_of_target (y : HoPoint hL) {x : HoPoint hT}
    (u : x ⟶ (HoPoint.map p).obj y) :
    ∃ (x' : HoPoint hL) (v : x' ⟶ y) (i : (HoPoint.map p).obj x' ≅ x),
      (HoPoint.map p).map v = i.hom ≫ u := by
  have := hL.1 0; have := hL.1 1; have := hT.1 0; have := hT.1 1
  obtain ⟨c, rfl⟩ := SSet.π₀.mk_surjective u
  obtain ⟨a, r, q, hr₀, hr₁, hq₀, hq₁, hc⟩ :=
    mapSpace.exists_eq_pathPoint _ (SSet.yonedaEquiv.symm c)
  obtain rfl : c = SSet.yonedaEquiv (mapSpace.pathPoint T a r q hr₀ hr₁ hq₀ hq₁) :=
    SSet.yonedaEquiv.symm_apply_eq.1 hc
  have hd : ∀ X : SimplicialObject SSet.{u},
      X.δ (n := 0) 0 = X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op := fun X =>
    congrArg (fun θ => X.map (Quiver.Hom.op θ)) (by decide)
  have h' := (isHomotopyPullback_flip_iff _ _ _ _).1 h
  rw [hd L, hd T] at h'
  let f := T.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op
  let P : Δ[0] ⟶ hoPullback f (p.app (op ⦋0⦌)) :=
    hoPullback.mk (SSet.const a) (SSet.const y.point) (pathSpace.ofHom q)
      (by rw [pathSpace.ofHom_ev, SSet.const_comp, hq₀])
      (by rw [pathSpace.ofHom_ev, SSet.const_comp, hq₁, HoPoint.point_map_obj])
  obtain ⟨c, hc⟩ := h'.isWeakEquivalence_lift.bijective_mapπ₀.2 (SSet.π₀.mk (SSet.yonedaEquiv P))
  obtain ⟨s, rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk] at hc
  have := kanComplex_hoPullback f (p.app (op ⦋0⦌))
  obtain ⟨ed⟩ := nonempty_edge_of_π₀_mk_eq _ hc
  let E : Δ[1] ⟶ hoPullback f (p.app (op ⦋0⦌)) := SSet.yonedaEquiv.symm ed.edge
  have hE₀ : intervalVertex 0 ≫ E = SSet.const s ≫ hoPullback.lift h'.w :=
    (intervalVertex_zero_comp_edge ed).trans (SSet.const_comp _ _).symm
  have hE₁ : intervalVertex 1 ≫ E = P :=
    (intervalVertex_one_comp_edge ed).trans (eq_const_yonedaEquiv P).symm
  obtain ⟨A, hA⟩ : ∃ A : Δ[1] ⟶ T _⦋1⦌, A = E ≫ hoPullback.fst _ _ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Δ[1] ⟶ L _⦋0⦌, B = E ≫ hoPullback.snd _ _ := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, MonoidalClosed.curry H = E ≫ hoPullback.path _ _ :=
    ⟨_, MonoidalClosed.curry_uncurry _⟩
  let ps := (p.app (op ⦋1⦌)).app (op ⦋0⦌) s
  have hA₀ : intervalVertex 0 ≫ A = SSet.const ps := by
    rw [hA, reassoc_of% hE₀, hoPullback.lift_fst, SSet.const_comp]
  have hA₁ : intervalVertex 1 ≫ A = SSet.const a := by
    rw [hA, reassoc_of% hE₁, hoPullback.mk_fst]
  have hB₀ : intervalVertex 0 ≫ B = SSet.const (edgeTarget L s) := by
    rw [hB, reassoc_of% hE₀, hoPullback.lift_snd, SSet.const_comp]
  have hB₁ : intervalVertex 1 ≫ B = SSet.const y.point := by
    rw [hB, reassoc_of% hE₁, hoPullback.mk_snd]
  let c₀ : (Δ[1] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  let c₁ : (Δ[1] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 1
  have H₀ : lift (SSet.const c₀) (𝟙 _) ≫ H = A ≫ f := by
    rw [← curry_comp_ev, hH, Category.assoc, ← hoPullback.condition₀, hA, Category.assoc]
  have H₁ : lift (SSet.const c₁) (𝟙 _) ≫ H = B ≫ p.app (op ⦋0⦌) := by
    rw [← curry_comp_ev, hH, Category.assoc, ← hoPullback.condition₁, hB, Category.assoc]
  have Hq : lift (𝟙 _) (SSet.const c₁) ≫ H = q := ofHom_injective (by
    rw [← intervalVertex_comp_curry_ofHom, hH, reassoc_of% hE₁, hoPullback.mk_path])
  have Hd : lift (𝟙 _) (SSet.const c₀) ≫ H = SSet.const (edgeTarget T ps) := ofHom_injective (by
    rw [← intervalVertex_comp_curry_ofHom, hH, reassoc_of% hE₀, hoPullback.lift_path,
      ← pathSpace.const_comp_const, ← Category.assoc, ← Category.assoc, SSet.const_comp,
      SSet.const_comp])
  let γ := A ≫ T.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
  have hγ₀ : intervalVertex 0 ≫ γ = SSet.const (edgeSource T ps) := by
    rw [reassoc_of% hA₀, SSet.const_comp]
  have hγ₁ : intervalVertex 1 ≫ γ = SSet.const (edgeSource T a) := by
    rw [reassoc_of% hA₁, SSet.const_comp]
  let d := lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 _) ≫ H
  have cd : ∀ i, intervalVertex i ≫ d = lift (intervalVertex i) (intervalVertex i) ≫ H :=
    fun i => by simp only [d, comp_lift_assoc, Category.comp_id]
  have hd₀ : intervalVertex 0 ≫ d = SSet.const (edgeTarget T ps) := by
    refine (cd 0).trans (Eq.trans ?_ ((congrArg (intervalVertex 0 ≫ ·) Hd).trans
      (SSet.comp_const _ _)))
    rw [comp_lift_assoc, Category.comp_id, SSet.comp_const]
  have hd₁ : intervalVertex 1 ≫ d = SSet.const ((p.app (op ⦋0⦌)).app (op ⦋0⦌) y.point) := by
    refine (cd 1).trans (Eq.trans ?_ ((congrArg (intervalVertex 1 ≫ ·) H₁).trans
      (((reassoc_of% hB₁) _).trans (SSet.const_comp _ _))))
    rw [comp_lift_assoc, Category.comp_id, SSet.comp_const]
  have hcorner : lift (SSet.const c₁ : (Δ[1] : SSet.{u}) ⟶ Δ[1]) (SSet.const c₁) ≫ H =
      SSet.const ((p.app (op ⦋0⦌)).app (op ⦋0⦌) y.point) := by
    refine Eq.trans ?_ ((congrArg (SSet.stdSimplex.isTerminalObj₀.from _ ≫ ·)
      ((cd 1).symm.trans hd₁)).trans (SSet.comp_const _ _))
    rw [comp_lift_assoc, SSet.comp_const]
  let xa : HoPoint hT := ⟨edgeSource T a⟩
  let y' : HoPoint hT := (HoPoint.map p).obj y
  let x₀ : HoPoint hL := ⟨edgeSource L s⟩
  -- along the first square the representative moves to the image of the lifted edge
  have e₁ : SSet.π₀.mk (SSet.yonedaEquiv (mapSpace.pathPoint T (x := xa.point) (y := y'.point)
      ps γ d hγ₀ hγ₁ hd₀ hd₁)) = SSet.π₀.mk (SSet.yonedaEquiv (mapSpace.pathPoint T a
        (SSet.const xa.point) q (SSet.comp_const _ _) (SSet.comp_const _ _) hq₀ hq₁)) := by
    refine π₀_mk_pathPoint_eq_of_squares A hA₀ hA₁ (intervalMax ≫ γ)
      (lift (fst _ _) intervalMax ≫ H) _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ _ _ _
    · rw [reassoc_of% lift_const_zero_id_intervalMax]
    · rw [comp_lift_assoc, lift_fst, lift_const_zero_id_intervalMax]
      exact H₀
    · rw [reassoc_of% lift_const_one_id_intervalMax, ← SSet.comp_const
        (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) c₁, Category.assoc, hγ₁,
        SSet.comp_const]
    · rw [comp_lift_assoc, lift_fst, lift_const_one_id_intervalMax]
      exact hcorner
    · rw [reassoc_of% lift_id_const_zero_intervalMax]
    · rw [comp_lift_assoc, lift_fst, lift_id_const_zero_intervalMax]
    · rw [reassoc_of% lift_id_const_one_intervalMax, ← SSet.comp_const
        (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) c₁, Category.assoc, hγ₁,
        SSet.comp_const]
    · rw [comp_lift_assoc, lift_fst, lift_id_const_one_intervalMax]
      exact Hq
  -- the diagonal moves to the lifted path of the target
  have e₂ : SSet.π₀.mk (SSet.yonedaEquiv (mapSpace.pathPoint T (x := xa.point) (y := y'.point)
      ps γ d hγ₀ hγ₁ hd₀ hd₁)) = SSet.π₀.mk (SSet.yonedaEquiv (mapSpace.pathPoint T ps γ
        (B ≫ p.app (op ⦋0⦌)) hγ₀ hγ₁
        (by rw [reassoc_of% hB₀, SSet.const_comp, edgeTarget_map])
        (by rw [reassoc_of% hB₁, SSet.const_comp]; rfl))) := by
    refine π₀_mk_pathPoint_eq_of_squares (SSet.const ps) (SSet.comp_const _ _)
      (SSet.comp_const _ _) (fst _ _ ≫ γ) (lift intervalMax (fst _ _) ≫ H)
      _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ _ _ _
    · rw [lift_fst_assoc, ← SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from
        (Δ[1] : SSet.{u})) c₀, Category.assoc, hγ₀, SSet.comp_const, SSet.const_comp]
    · rw [comp_lift_assoc, lift_fst, lift_const_zero_id_intervalMax, Hd, SSet.const_comp]
    · rw [lift_fst_assoc, ← SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from
        (Δ[1] : SSet.{u})) c₁, Category.assoc, hγ₁, SSet.comp_const]
    · rw [comp_lift_assoc, lift_fst, lift_const_one_id_intervalMax]
      exact hcorner
    · rw [lift_fst_assoc, Category.id_comp]
    · rw [comp_lift_assoc, lift_fst, lift_id_const_zero_intervalMax]
    · rw [lift_fst_assoc, Category.id_comp]
    · rw [comp_lift_assoc, lift_fst, lift_id_const_one_intervalMax]
      exact H₁
  let v : x₀ ⟶ y := SSet.π₀.mk (SSet.yonedaEquiv (mapSpace.pathPoint L s
    (SSet.const x₀.point) B (SSet.comp_const _ _) (SSet.comp_const _ _) hB₀ hB₁))
  obtain ⟨i, hi⟩ := comp_pathPoint_source hT (x := xa) (x' := x) (y := y') a
    (SSet.const xa.point) r q (SSet.comp_const _ _) (SSet.comp_const _ _) hr₀ hr₁ hq₀ hq₁
  obtain ⟨j, hj⟩ := comp_pathPoint_source hT (x := (HoPoint.map p).obj x₀) (x' := xa) (y := y') ps
    (SSet.const x₀.point ≫ p.app (op ⦋0⦌)) γ (B ≫ p.app (op ⦋0⦌))
    (((reassoc_of% (SSet.comp_const (intervalVertex 0) x₀.point)) _).trans
      ((SSet.const_comp _ _).trans (congrArg SSet.const (edgeSource_map p s).symm)))
    (((reassoc_of% (SSet.comp_const (intervalVertex 1) x₀.point)) _).trans (SSet.const_comp _ _))
    hγ₀ hγ₁
    (by rw [reassoc_of% hB₀, SSet.const_comp, edgeTarget_map])
    (by rw [reassoc_of% hB₁, SSet.const_comp]; rfl)
  refine ⟨x₀, v, j ≪≫ i, HoPoint.arrow_injective ?_⟩
  rw [HoPoint.arrow_map]
  refine (HoArrow.map_mk_pathPoint (f := p) (z := ((HoPoint.map p).obj x₀).point) (w := y'.point)
    rfl rfl s _ _ _ _ _ _).trans (congrArg HoPoint.arrow ?_)
  rw [Iso.trans_hom, Category.assoc]
  refine Eq.trans hj.symm (congrArg (j.hom ≫ ·) ?_)
  exact (e₂.symm.trans e₁).trans hi.symm

end FusionFieldTheory.CosliceTwo
