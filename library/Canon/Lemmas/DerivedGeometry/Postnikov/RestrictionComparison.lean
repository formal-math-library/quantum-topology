import Canon.Lemmas.HigherCat.ConnectedFibreProduct
import Canon.Lemmas.InfinityCat.Filtered.LeftKan
import Canon.Lemmas.DerivedGeometry.Postnikov.SplitConnected
import Canon.Lemmas.HigherCat.ConnectedFibreLoops
import Canon.Lemmas.HigherCat.InvertibleArrow
import Canon.Lemmas.InfinityCat.LeftFibrationVertices

/-!
# Restriction of homotopy fibre products

Let a map of cospans `(φ₁, y₁) ⟶ (φ₀, y₀)` be given, the three maps of which we call restrictions.
A point of `hoPullback φ₁ y₁` gives a point of `hoPullback φ₀ rL`, where `rL` is the restriction of
the common target, namely its restriction in the first factor with the image of its second end.
The homotopy fibres of the comparison `θ : W₁ ⟶ hoPullback φ₀ rL` decide the components of
`hoPullback φ₁ y₁` over those of `hoPullback φ₀ y₀` and of `A₁`: where they are nonempty there is
a component, where they are connected at most one.

## Main definitions

* `HigherCat.restrictionPoint`: the point given by a point of the fibre product.

## Main results

* `HigherCat.π₀_mk_eq_of_hoPullback_snd`: second ends in one component, connected fibre there.
* `HigherCat.exists_point_of_restriction`: existence.
* `HigherCat.π₀_mk_eq_of_restriction`: uniqueness.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace HigherCat

section Moving

variable {A B C : SSet.{u}} [SSet.KanComplex B] [SSet.KanComplex C]

/-- Two points of a homotopy fibre product with second ends in one component are in one component
when the homotopy fibre over the image of that end is connected. -/
theorem π₀_mk_eq_of_hoPullback_snd (a : A ⟶ C) (b : B ⟶ C) {v v' : (hoPullback a b) _⦋0⦌}
    (h₂ : SSet.π₀.mk ((hoPullback.snd a b).app _ v) =
      SSet.π₀.mk ((hoPullback.snd a b).app _ v'))
    (h : Subsingleton (SSet.π₀ (hoPullback a
      ((SSet.const ((hoPullback.snd a b).app _ v') : Δ[0] ⟶ B) ≫ b)))) :
    SSet.π₀.mk v = SSet.π₀.mk v' := by
  have := fibration_hoPullback_fst_snd a b
  let x := (hoPullback.fst a b).app _ v
  let y := (hoPullback.snd a b).app _ v'
  obtain ⟨e₂⟩ := nonempty_edge_of_π₀_mk_eq B h₂
  let e₁ : SSet.Edge x x := SSet.Edge.id x
  let e : SSet.Edge ((lift (hoPullback.fst a b) (hoPullback.snd a b)).app _ v)
      ((x, y) : (A ⊗ B : SSet.{u}) _⦋0⦌) :=
    SSet.Edge.mk (X := A ⊗ B) (e₁.edge, e₂.edge) (Prod.ext e₁.src_eq e₂.src_eq)
      (Prod.ext e₁.tgt_eq e₂.tgt_eq)
  obtain ⟨w, hw, ⟨d⟩⟩ := SSet.exists_edge_over_of_fibration _ v e
  rw [SSet.π₀.sound d]
  let py : Δ[0] ⟶ B := SSet.const y
  let m : hoPullback a (py ≫ b) ⟶ hoPullback a b :=
    hoPullback.map (𝟙 A) py (𝟙 C) (by simp) (by simp)
  have hmem : ∀ u : (hoPullback a b) _⦋0⦌, (hoPullback.snd a b).app _ u = y →
      ∃ s, m.app _ s = u := fun u hy => by
    have hpy : SSet.const u ≫ hoPullback.snd a b = py := by rw [SSet.const_comp, hy]
    let s : Δ[0] ⟶ hoPullback a (py ≫ b) :=
      hoPullback.mk (SSet.const u ≫ hoPullback.fst a b) (𝟙 _) (SSet.const u ≫ hoPullback.path a b)
        (by rw [Category.assoc, Category.assoc, hoPullback.condition₀])
        (by rw [Category.assoc, ← hoPullback.condition₁, reassoc_of% hpy, Category.id_comp])
    refine ⟨SSet.yonedaEquiv s, ?_⟩
    rw [← SSet.yonedaEquiv_comp, show s ≫ m = SSet.const u from ?_, SSet.yonedaEquiv_const]
    refine hoPullback.hom_ext ?_ ?_ ?_
    · simp [s, m]
    · simp [s, m, hpy]
    · simp [s, m]
  obtain ⟨s, hs⟩ := hmem w (congrArg Prod.snd hw :)
  obtain ⟨s', hs'⟩ := hmem v' rfl
  rw [← hs, ← hs', ← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk]
  exact congrArg _ (h.elim _ _)

/-- The ends of two paths with one start and one image under a fibration are joined over the
image of their end. -/
theorem exists_edge_of_paths {E B' : SSet.{u}} (p : E ⟶ B') [Fibration p] {e₀ e₁ e₂ : E _⦋0⦌}
    (d : SSet.Edge e₀ e₁) (d' : SSet.Edge e₀ e₂) (h : p.app _ d.edge = p.app _ d'.edge) :
    ∃ d'' : SSet.Edge e₁ e₂, p.app _ d''.edge = B'.σ 0 (p.app _ e₁) := by
  let τ := B'.σ 1 (p.app _ d.edge)
  have hτ₂ : B'.δ 2 τ = p.app _ d.edge := B'.δ_comp_σ_succ_apply (i := (1 : Fin 2)) _
  have hτ₁ : B'.δ 1 τ = p.app _ d'.edge :=
    (B'.δ_comp_σ_self_apply (i := (1 : Fin 2)) _).trans h
  have hτ₀ : B'.δ 0 τ = B'.σ 0 (p.app _ e₁) := by
    refine (B'.δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _).trans ?_
    rw [← SSet.δ_naturality_apply, d.tgt_eq]
  obtain ⟨σ, hσ₂, hσ₁, hσ⟩ := (leftFibrations_of_fibration p).exists_triangle d.edge d'.edge τ
    (d.src_eq.trans d'.src_eq.symm) hτ₂ hτ₁
  refine ⟨SSet.Edge.mk (E.δ 0 σ)
    ((SSet.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) σ).symm.trans
      ((congrArg (E.δ 0) hσ₂).trans d.tgt_eq))
    ((SSet.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl σ).symm.trans
      ((congrArg (E.δ 0) hσ₁).trans d'.tgt_eq)), ?_⟩
  change p.app _ (E.δ 0 σ) = _
  rw [SSet.δ_naturality_apply, hσ, hτ₀]

end Moving

variable {W₁ W₀ L₁ L₀ A₁ A₀ : SSet.{u}} {φ₁ : W₁ ⟶ L₁} {φ₀ : W₀ ⟶ L₀} {y₁ : A₁ ⟶ L₁}
  {y₀ : A₀ ⟶ L₀} {rW : W₁ ⟶ W₀} {rL : L₁ ⟶ L₀} {rA : A₁ ⟶ A₀}
  (hφ : φ₁ ≫ rL = rW ≫ φ₀) (hy : y₁ ≫ rL = rA ≫ y₀)

/-- The restriction of the first end of a point, with the image of the second end and the
restriction of the path. -/
def restrictionPoint (hφ : φ₁ ≫ rL = rW ≫ φ₀) : hoPullback φ₁ y₁ ⟶ hoPullback φ₀ rL :=
  hoPullback.mk (hoPullback.fst φ₁ y₁ ≫ rW) (hoPullback.snd φ₁ y₁ ≫ y₁)
    (hoPullback.path φ₁ y₁ ≫ (ihom Δ[1]).map rL)
    (by rw [Category.assoc, Category.assoc, pathSpace.map_ev, ← hoPullback.condition₀_assoc, hφ])
    (by rw [Category.assoc, Category.assoc, pathSpace.map_ev, hoPullback.condition₁_assoc])

/-- At an end the square of minima restricts along the minimum of that end. -/
theorem pathSpace.incl_associator_intervalMin (K : SSet.{u}) (i : Fin 2) :
    pathSpace.incl (Δ[1] ⊗ K) i ≫ (α_ Δ[1] Δ[1] K).inv ≫ intervalMin ▷ K =
      lift (fst Δ[1] K ≫ lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 Δ[1]) ≫
        intervalMin) (snd Δ[1] K) := by
  have h : pathSpace.incl (Δ[1] ⊗ K) i ≫ (α_ Δ[1] Δ[1] K).inv =
      lift (fst Δ[1] K ≫ lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 Δ[1]))
        (snd Δ[1] K) := by
    ext : 1
    · ext : 1 <;> simp [pathSpace.incl, SSet.comp_const]
    · simp [pathSpace.incl]
  rw [reassoc_of% h, lift_whiskerRight, Category.assoc]

/-- The family of paths from the comparison at the first end to the restricted point. -/
def restrictionPath (hφ : φ₁ ≫ rL = rW ≫ φ₀) : hoPullback φ₁ y₁ ⟶ pathSpace (hoPullback φ₀ rL) :=
  MonoidalClosed.curry (hoPullback.mk (f := φ₀) (g := rL)
    (snd _ _ ≫ hoPullback.fst φ₁ y₁ ≫ rW)
    (MonoidalClosed.uncurry (hoPullback.path φ₁ y₁))
    (MonoidalClosed.curry ((α_ Δ[1] Δ[1] _).inv ≫ intervalMin ▷ hoPullback φ₁ y₁ ≫
      MonoidalClosed.uncurry (hoPullback.path φ₁ y₁) ≫ rL))
    (by
      rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry,
        reassoc_of% (pathSpace.incl_associator_intervalMin (hoPullback φ₁ y₁) 0),
        lift_const_zero_id_intervalMin]
      have e : lift (fst Δ[1] (hoPullback φ₁ y₁) ≫
            SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (snd Δ[1] (hoPullback φ₁ y₁)) =
          snd Δ[1] (hoPullback φ₁ y₁) ≫ pathSpace.incl (hoPullback φ₁ y₁) 0 := by
        ext : 1 <;> simp [pathSpace.incl, SSet.comp_const]
      rw [reassoc_of% e, ← Category.assoc (pathSpace.incl _ _), ← pathSpace.comp_ev,
        ← hoPullback.condition₀, Category.assoc, Category.assoc, Category.assoc, hφ])
    (by
      rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry,
        reassoc_of% (pathSpace.incl_associator_intervalMin (hoPullback φ₁ y₁) 1),
        lift_const_one_id_intervalMin, Category.comp_id, lift_fst_snd, Category.id_comp]))

theorem restrictionPath_ev_zero :
    restrictionPath (y₁ := y₁) hφ ≫ pathSpace.ev _ 0 =
      hoPullback.fst φ₁ y₁ ≫ hoPullback.lift hφ.symm := by
  rw [restrictionPath, pathSpace.comp_ev, MonoidalClosed.uncurry_curry]
  refine hoPullback.hom_ext ?_ ?_ (MonoidalClosed.uncurry_injective ?_)
  · simp [pathSpace.incl]
  · rw [Category.assoc, hoPullback.mk_snd, ← pathSpace.comp_ev, ← hoPullback.condition₀,
      Category.assoc, hoPullback.lift_snd]
  · rw [Category.assoc, hoPullback.mk_path, Category.assoc, hoPullback.lift_path,
      MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, pathSpace.const]
    simp only [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    have e : Δ[1] ◁ pathSpace.incl (hoPullback φ₁ y₁) 0 ≫ (α_ Δ[1] Δ[1] _).inv ≫
          intervalMin ▷ hoPullback φ₁ y₁ =
        snd Δ[1] (hoPullback φ₁ y₁) ≫ pathSpace.incl (hoPullback φ₁ y₁) 0 := by
      have h : Δ[1] ◁ pathSpace.incl (hoPullback φ₁ y₁) 0 ≫ (α_ Δ[1] Δ[1] _).inv =
          lift (fst Δ[1] _ ≫ lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)))
            (snd Δ[1] _) := by
        ext : 1
        · ext : 1 <;> simp [pathSpace.incl, SSet.comp_const]
        · simp [pathSpace.incl]
      rw [reassoc_of% h, lift_whiskerRight, Category.assoc, lift_id_const_zero_intervalMin]
      ext : 1 <;> simp [pathSpace.incl, SSet.comp_const]
    rw [reassoc_of% e, ← Category.assoc (pathSpace.incl _ _), ← pathSpace.comp_ev,
      ← hoPullback.condition₀]
    simp [hφ]

theorem restrictionPath_ev_one :
    restrictionPath (y₁ := y₁) hφ ≫ pathSpace.ev _ 1 = restrictionPoint (y₁ := y₁) hφ := by
  rw [restrictionPath, restrictionPoint, pathSpace.comp_ev, MonoidalClosed.uncurry_curry]
  refine hoPullback.hom_ext ?_ ?_ (MonoidalClosed.uncurry_injective ?_)
  · simp [pathSpace.incl]
  · rw [Category.assoc, hoPullback.mk_snd, hoPullback.mk_snd, ← pathSpace.comp_ev,
      ← hoPullback.condition₁]
  · rw [Category.assoc, hoPullback.mk_path, hoPullback.mk_path,
      MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_natural_right]
    have h : Δ[1] ◁ pathSpace.incl (hoPullback φ₁ y₁) 1 ≫ (α_ Δ[1] Δ[1] _).inv =
        lift (fst Δ[1] _ ≫ lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)))
          (snd Δ[1] _) := by
      ext : 1
      · ext : 1 <;> simp [pathSpace.incl, SSet.comp_const]
      · simp [pathSpace.incl]
    have e : Δ[1] ◁ pathSpace.incl (hoPullback φ₁ y₁) 1 ≫ (α_ Δ[1] Δ[1] _).inv ≫
          intervalMin ▷ hoPullback φ₁ y₁ = 𝟙 _ := by
      rw [reassoc_of% h, lift_whiskerRight, Category.assoc, lift_id_const_one_intervalMin,
        Category.comp_id, lift_fst_snd]
    rw [reassoc_of% e]

theorem restrictionPath_map_snd :
    restrictionPath (y₁ := y₁) hφ ≫ (ihom Δ[1]).map (hoPullback.snd φ₀ rL) =
      hoPullback.path φ₁ y₁ := by
  rw [restrictionPath, ← MonoidalClosed.curry_natural_right, hoPullback.mk_snd,
    MonoidalClosed.curry_uncurry]

section Points

variable [SSet.KanComplex W₀] [SSet.KanComplex L₀]

include hy in
/-- **Existence.** Over a point `x` of the restricted fibre product and a point `a` over its
second end there is a point as soon as the homotopy fibre of the comparison is nonempty. -/
theorem exists_point_of_restriction (x : (hoPullback φ₀ y₀) _⦋0⦌) (a : A₁ _⦋0⦌)
    (ha : rA.app _ a = (hoPullback.snd φ₀ y₀).app _ x)
    (u : Δ[0] ⟶ hoPullback φ₀ rL)
    (hu₁ : u ≫ hoPullback.fst φ₀ rL = SSet.const x ≫ hoPullback.fst φ₀ y₀)
    (hu₂ : u ≫ hoPullback.snd φ₀ rL = SSet.const a ≫ y₁)
    (hu₃ : u ≫ hoPullback.path φ₀ rL = SSet.const x ≫ hoPullback.path φ₀ y₀)
    (h : Nonempty ((hoPullback (hoPullback.lift hφ.symm) u) _⦋0⦌)) :
    ∃ z : (hoPullback φ₁ y₁) _⦋0⦌, (hoPullback.snd φ₁ y₁).app _ z = a ∧
      SSet.π₀.mk ((hoPullback.map rW rA rL hφ hy).app _ z) = SSet.π₀.mk x := by
  obtain ⟨q⟩ := h
  let θ : W₁ ⟶ hoPullback φ₀ rL := hoPullback.lift hφ.symm
  let Q : Δ[0] ⟶ hoPullback θ u := SSet.const q
  have hid : ∀ t : Δ[0] ⟶ (Δ[0] : SSet.{u}), t = 𝟙 _ := fun t =>
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  -- forget the restriction of the path
  let Z : Δ[0] ⟶ hoPullback φ₁ y₁ := hoPullback.mk (Q ≫ hoPullback.fst θ u) (SSet.const a)
    (Q ≫ hoPullback.path θ u ≫ (ihom Δ[1]).map (hoPullback.snd φ₀ rL))
    (by
      rw [Category.assoc, Category.assoc, Category.assoc, pathSpace.map_ev,
        ← hoPullback.condition₀_assoc, hoPullback.lift_snd])
    (by
      rw [Category.assoc, Category.assoc, pathSpace.map_ev, ← hoPullback.condition₁_assoc,
        reassoc_of% (hid (Q ≫ hoPullback.snd θ u)), ← hu₂])
  refine ⟨SSet.yonedaEquiv Z, ?_, ?_⟩
  · rw [← SSet.yonedaEquiv_comp, hoPullback.mk_snd, SSet.yonedaEquiv_const]
  -- two paths with one start and one image: their ends agree over the image
  obtain ⟨γ, hγ⟩ := pathSpace.exists_ofHom_eq (Q ≫ hoPullback.path θ u)
  obtain ⟨γ', hγ'⟩ := pathSpace.exists_ofHom_eq (Z ≫ restrictionPath (y₁ := y₁) hφ)
  have h₀ : intervalVertex 0 ≫ γ = intervalVertex 0 ≫ γ' := by
    rw [← pathSpace.ofHom_ev, ← pathSpace.ofHom_ev, hγ, hγ', Category.assoc, Category.assoc,
      ← hoPullback.condition₀, restrictionPath_ev_zero, hoPullback.mk_fst_assoc, Category.assoc]
  have hs : γ ≫ hoPullback.snd φ₀ rL = γ' ≫ hoPullback.snd φ₀ rL := by
    have h : pathSpace.ofHom (γ ≫ hoPullback.snd φ₀ rL) =
        pathSpace.ofHom (γ' ≫ hoPullback.snd φ₀ rL) := by
      have e : ∀ g : Δ[1] ⟶ hoPullback φ₀ rL, pathSpace.ofHom (g ≫ hoPullback.snd φ₀ rL) =
          pathSpace.ofHom g ≫ (ihom Δ[1]).map (hoPullback.snd φ₀ rL) := fun g => by
        rw [pathSpace.ofHom, pathSpace.ofHom, ← MonoidalClosed.curry_natural_right,
          Category.assoc]
      rw [e, e, hγ, hγ', Category.assoc, Category.assoc, restrictionPath_map_snd,
        hoPullback.mk_path]
    simpa using congrArg
      (lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ ·)
      (MonoidalClosed.curry_injective h)
  let Y := hoPullback φ₀ rL
  have := fibration_hoPullback_snd φ₀ rL
  let e : ∀ g : Δ[1] ⟶ Y, SSet.Edge (X := Y) (SSet.yonedaEquiv (intervalVertex 0 ≫ g))
      (SSet.yonedaEquiv (intervalVertex 1 ≫ g)) := fun g => SSet.Edge.mk (SSet.yonedaEquiv g)
    (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_one_eq_const])
    (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_zero_eq_const])
  obtain ⟨d, hd⟩ := exists_edge_of_paths (hoPullback.snd φ₀ rL) (e γ)
    ((e γ').ofEq (congrArg _ h₀.symm) rfl) (by
      change (hoPullback.snd φ₀ rL).app _ (SSet.yonedaEquiv γ) =
        (hoPullback.snd φ₀ rL).app _ (SSet.yonedaEquiv γ')
      rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, hs])
  let δ : Δ[1] ⟶ Y := SSet.yonedaEquiv.symm d.edge
  have hend : intervalVertex 1 ≫ γ = u := by
    rw [← pathSpace.ofHom_ev, hγ, Category.assoc, ← hoPullback.condition₁,
      reassoc_of% (hid (Q ≫ hoPullback.snd θ u))]
  have hend' : intervalVertex 1 ≫ γ' = Z ≫ restrictionPoint (y₁ := y₁) hφ := by
    rw [← pathSpace.ofHom_ev, hγ', Category.assoc, restrictionPath_ev_one]
  have hδ₀ : intervalVertex 0 ≫ δ = u := by
    rw [intervalVertex_zero_comp_edge, hend]; exact const_yonedaEquiv _
  have hδ₁ : intervalVertex 1 ≫ δ = Z ≫ restrictionPoint (y₁ := y₁) hφ := by
    rw [intervalVertex_one_comp_edge, hend']; exact const_yonedaEquiv _
  have hδ : δ ≫ hoPullback.snd φ₀ rL = SSet.stdSimplex.isTerminalObj₀.from _ ≫
      (SSet.const a ≫ y₁) := by
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hd, ← SSet.yonedaEquiv_comp, hend, hu₂,
      SSet.const_comp, SSet.comp_const, SSet.yonedaEquiv_const]
    exact congrArg (fun f => L₁.map f (y₁.app _ a)) (congrArg Quiver.Hom.op (Subsingleton.elim _ _))
  -- the edge in the restricted fibre product
  let a₀ : Δ[0] ⟶ A₀ := SSet.const a ≫ rA
  let E : Δ[1] ⟶ hoPullback φ₀ y₀ := hoPullback.mk (δ ≫ hoPullback.fst φ₀ rL)
    (SSet.stdSimplex.isTerminalObj₀.from _ ≫ a₀) (δ ≫ hoPullback.path φ₀ rL)
    (by rw [Category.assoc, Category.assoc, hoPullback.condition₀])
    (by rw [Category.assoc, Category.assoc, Category.assoc, ← hy,
      ← hoPullback.condition₁, reassoc_of% hδ])
  have hE : ∀ i, intervalVertex i ≫ E ≫ hoPullback.snd φ₀ y₀ = a₀ := fun i => by
    rw [hoPullback.mk_snd, ← Category.assoc, hid (intervalVertex i ≫ _), Category.id_comp]
  have h₁ : intervalVertex 1 ≫ E = Z ≫ hoPullback.map rW rA rL hφ hy := by
    refine hoPullback.hom_ext ?_ ?_ ?_
    · rw [Category.assoc, hoPullback.mk_fst, reassoc_of% hδ₁, restrictionPoint,
        hoPullback.mk_fst, Category.assoc, hoPullback.map_fst]
    · rw [Category.assoc, hE, Category.assoc, hoPullback.map_snd, hoPullback.mk_snd_assoc]
    · rw [Category.assoc, hoPullback.mk_path, reassoc_of% hδ₁, restrictionPoint,
        hoPullback.mk_path, Category.assoc, hoPullback.map_path]
  have h₀' : intervalVertex 0 ≫ E = SSet.const x := by
    refine hoPullback.hom_ext ?_ ?_ ?_
    · rw [Category.assoc, hoPullback.mk_fst, reassoc_of% hδ₀, hu₁]
    · rw [Category.assoc, hE, SSet.const_comp, ← ha]
      exact SSet.const_comp _ _
    · rw [Category.assoc, hoPullback.mk_path, reassoc_of% hδ₀, hu₃]
  have := SSet.π₀.sound (SSet.Edge.mk (SSet.yonedaEquiv E)
    (show _ = SSet.yonedaEquiv (intervalVertex 0 ≫ E) by
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_one_eq_const])
    (show _ = SSet.yonedaEquiv (intervalVertex 1 ≫ E) by
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_zero_eq_const]))
  rw [h₁, h₀', SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at this
  exact this.symm

include hy in
/-- **Uniqueness.** Two points with restrictions and second ends in one component are in one
component, when the restriction of the second factor is a fibration onto one with connected loops
at the end and the homotopy fibre of the comparison at the second point is connected. -/
theorem π₀_mk_eq_of_restriction [SSet.KanComplex L₁] [SSet.KanComplex A₁] [SSet.KanComplex A₀]
    [Fibration rA] {z z' : (hoPullback φ₁ y₁) _⦋0⦌}
    (h₀ : SSet.π₀.mk ((hoPullback.map rW rA rL hφ hy).app _ z) =
      SSet.π₀.mk ((hoPullback.map rW rA rL hφ hy).app _ z'))
    (h₁ : SSet.π₀.mk ((hoPullback.snd φ₁ y₁).app _ z) =
      SSet.π₀.mk ((hoPullback.snd φ₁ y₁).app _ z'))
    (hA : Subsingleton (SSet.π₀ (hoPullback
      ((SSet.const ((hoPullback.snd φ₁ y₁).app _ z') : Δ[0] ⟶ A₁) ≫ rA)
      ((SSet.const ((hoPullback.snd φ₁ y₁).app _ z') : Δ[0] ⟶ A₁) ≫ rA))))
    (h : Subsingleton (SSet.π₀ (hoPullback (hoPullback.lift hφ.symm)
      ((SSet.const z' : Δ[0] ⟶ hoPullback φ₁ y₁) ≫ restrictionPoint (y₁ := y₁) hφ)))) :
    SSet.π₀.mk z = SSet.π₀.mk z' := by
  let θ : W₁ ⟶ hoPullback φ₀ rL := hoPullback.lift hφ.symm
  let P₀ := hoPullback φ₀ y₀
  have : SSet.KanComplex P₀ := kanComplex_hoPullback _ _
  have : SSet.KanComplex (hoPullback φ₀ rL) := kanComplex_hoPullback _ _
  let p := hoPullback.snd φ₀ y₀
  have hp := fibration_hoPullback_snd φ₀ y₀
  let Z := pullback rA p
  let χ : hoPullback φ₁ y₁ ⟶ Z := pullback.lift (hoPullback.snd φ₁ y₁)
    (hoPullback.map rW rA rL hφ hy) (hoPullback.map_snd ..).symm
  have : Fibration p := hp
  have : Fibration (pullback.fst rA p) :=
    fibration_of_isPullback (IsPullback.of_hasPullback rA p).flip
  have : SSet.KanComplex Z := CobordismProgram.kanComplex_of_fibration (pullback.fst rA p)
  have hχ : SSet.π₀.mk (χ.app _ z) = SSet.π₀.mk (χ.app _ z') := by
    have e₁ : ∀ t, (pullback.fst rA p).app _ (χ.app _ t) = (hoPullback.snd φ₁ y₁).app _ t :=
      fun t => congrArg (fun m => m.app (op ⦋0⦌) t)
        (pullback.lift_fst _ _ _ : χ ≫ pullback.fst rA p = _)
    have e₂ : ∀ t, (pullback.snd rA p).app _ (χ.app _ t) =
        (hoPullback.map rW rA rL hφ hy).app _ t :=
      fun t => congrArg (fun m => m.app (op ⦋0⦌) t)
        (pullback.lift_snd _ _ _ : χ ≫ pullback.snd rA p = _)
    refine π₀_mk_eq_of_fibreProduct (IsPullback.of_hasPullback rA p) ?_ ?_ ?_
    · rw [e₁, e₁, h₁]
    · rw [e₂, e₂, h₀]
    · rw [e₁]; exact hA
  -- the points over the comparison
  let Ξ : Z ⟶ hoPullback φ₀ rL := hoPullback.mk (pullback.snd rA p ≫ hoPullback.fst φ₀ y₀)
    (pullback.fst rA p ≫ y₁) (pullback.snd rA p ≫ hoPullback.path φ₀ y₀)
    (by rw [Category.assoc, Category.assoc, hoPullback.condition₀])
    (by rw [Category.assoc, Category.assoc, hy, pullback.condition_assoc,
      hoPullback.condition₁])
  have hχ₁ : χ ≫ pullback.fst rA p = hoPullback.snd φ₁ y₁ := pullback.lift_fst _ _ _
  have hχ₂ : χ ≫ pullback.snd rA p = hoPullback.map rW rA rL hφ hy := pullback.lift_snd _ _ _
  have hΞ : χ ≫ Ξ = restrictionPoint (y₁ := y₁) hφ := by
    refine hoPullback.hom_ext ?_ ?_ ?_
    · rw [Category.assoc, hoPullback.mk_fst, reassoc_of% hχ₂, hoPullback.map_fst,
        restrictionPoint, hoPullback.mk_fst]
    · rw [Category.assoc, hoPullback.mk_snd, reassoc_of% hχ₁, restrictionPoint,
        hoPullback.mk_snd]
    · rw [Category.assoc, hoPullback.mk_path, reassoc_of% hχ₂, hoPullback.map_path,
        restrictionPoint, hoPullback.mk_path]
  let S : hoPullback φ₁ y₁ ⟶ hoPullback θ Ξ := hoPullback.mk (hoPullback.fst φ₁ y₁) χ
    (restrictionPath (y₁ := y₁) hφ) (restrictionPath_ev_zero hφ).symm
    (hΞ.trans (restrictionPath_ev_one hφ).symm)
  let F : hoPullback θ Ξ ⟶ hoPullback φ₁ y₁ :=
    hoPullback.mk (hoPullback.fst θ Ξ) (hoPullback.snd θ Ξ ≫ pullback.fst rA p)
      (hoPullback.path θ Ξ ≫ (ihom Δ[1]).map (hoPullback.snd φ₀ rL))
      (by rw [Category.assoc, pathSpace.map_ev, ← hoPullback.condition₀_assoc,
        hoPullback.lift_snd])
      (by rw [Category.assoc, Category.assoc, pathSpace.map_ev, ← hoPullback.condition₁_assoc,
        hoPullback.mk_snd])
  have hSF : S ≫ F = 𝟙 _ := by
    refine hoPullback.hom_ext ?_ ?_ ?_
    · simp [S, F]
    · rw [Category.assoc, hoPullback.mk_snd, hoPullback.mk_snd_assoc, hχ₁, Category.id_comp]
    · simp [S, F, restrictionPath_map_snd]
  have key : SSet.π₀.mk (S.app _ z) = SSet.π₀.mk (S.app _ z') := by
    have e : ∀ t, (hoPullback.snd θ Ξ).app _ (S.app _ t) = χ.app _ t := fun t =>
      congrArg (fun m => m.app (op ⦋0⦌) t) (hoPullback.mk_snd .. : S ≫ hoPullback.snd θ Ξ = χ)
    refine π₀_mk_eq_of_hoPullback_snd θ Ξ ?_ ?_
    · rw [e, e, hχ]
    · rw [e, show (SSet.const (χ.app _ z') : Δ[0] ⟶ Z) = SSet.const z' ≫ χ from
        (SSet.const_comp _ _).symm, Category.assoc, hΞ]
      exact h
  have := congrArg (SSet.mapπ₀ F) key
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at this
  have e : ∀ t, F.app _ (S.app _ t) = t := fun t =>
    congrArg (fun m => m.app (op ⦋0⦌) t) hSF
  rwa [e, e] at this

end Points

end HigherCat
