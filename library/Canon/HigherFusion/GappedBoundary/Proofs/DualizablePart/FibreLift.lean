import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Cells
import Canon.FusionFieldTheory.Framed.Proofs.Converse.FibreReflect

/-!
# Lifting to fibres over a common base

Let two Kan fibrations over one base be joined by a map over it. A point of the first total space
whose image is, up to a path, the image of a point of the second fibre is, up to a path, the image
of a point of the first fibre lying over that point of the second fibre. Applied to spaces of
arrows, this lifts an arrow of the total space to the fibre with a prescribed image under a map,
and shows that arrows of the fibre are invertible when their images are.

## Main results

* `HigherFusion.DualizablePart.exists_fibre_over`: lifting of points.
* `HigherFusion.DualizablePart.exists_hoArrow_fibre_over`: lifting of arrows.
* `HigherFusion.DualizablePart.isIso_of_isIso_map`: invertibility is reflected.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  HomotopicalAlgebra SSet.modelCategoryQuillen HigherCat
open HigherCat.Bridge FusionFieldTheory.Converse

namespace HigherFusion.DualizablePart

section Points

variable {F₁ E₁ F₀ E₀ M : SSet.{u}} {i₁ : F₁ ⟶ E₁} {q₁ : E₁ ⟶ M} {i₀ : F₀ ⟶ E₀} {q₀ : E₀ ⟶ M}
  {b : M _⦋0⦌}

/-- A point of the total space over, up to a path, a point of the fibre of a second one is in the
component of a point of the fibre over that point up to a path. -/
theorem exists_fibre_over [SSet.KanComplex E₀] [Fibration q₁] [Fibration q₀]
    (h₁ : IsPullback i₁ (SSet.stdSimplex.isTerminalObj₀.from F₁) q₁ (SSet.const b))
    (h₀ : IsPullback i₀ (SSet.stdSimplex.isTerminalObj₀.from F₀) q₀ (SSet.const b))
    (v : E₁ ⟶ E₀) (hv : v ≫ q₀ = q₁) (w : F₁ ⟶ F₀) (hw : w ≫ i₀ = i₁ ≫ v)
    (h : E₁ _⦋0⦌) (a : F₀ _⦋0⦌)
    (e : SSet.π₀.mk (v.app _ h) = SSet.π₀.mk (i₀.app _ a)) :
    ∃ c : F₁ _⦋0⦌, SSet.π₀.mk (i₁.app _ c) = SSet.π₀.mk h ∧
      SSet.π₀.mk (w.app _ c) = SSet.π₀.mk a := by
  obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq E₀ e
  let ρ₀ : Δ[1] ⟶ E₀ := SSet.yonedaEquiv.symm γ.edge
  have hρ₀ : intervalVertex 0 ≫ ρ₀ = SSet.const (v.app _ h) := intervalVertex_zero_comp_edge γ
  have hρ₀' : intervalVertex 1 ≫ ρ₀ = SSet.const (i₀.app _ a) := intervalVertex_one_comp_edge γ
  have hb : ∀ {F E : SSet.{u}} {i : F ⟶ E} {q : E ⟶ M}
      (_ : IsPullback i (SSet.stdSimplex.isTerminalObj₀.from F) q (SSet.const b)) (c : F _⦋0⦌),
      (SSet.const (i.app _ c) : Δ[0] ⟶ E) ≫ q = SSet.const b := fun hp c => by
    rw [← SSet.yonedaEquiv_symm_zero, ← SSet.yonedaEquiv_symm_comp, Category.assoc, hp.w,
      ← Category.assoc, SSet.comp_const]
  obtain ⟨ρ₁, hρ₁, hρ₁'⟩ := exists_path_lift q₁ 0 (ρ₀ ≫ q₀) h (by
    rw [← Category.assoc, hρ₀, SSet.const_comp, ← hv]
    rfl)
  obtain ⟨d, hd⟩ : ∃ d, intervalVertex 1 ≫ ρ₁ = SSet.const d := ⟨_, eq_const_yonedaEquiv _⟩
  have hdq : SSet.const (X := Δ[0]) d ≫ q₁ = 𝟙 _ ≫ SSet.const b := by
    rw [← hd, Category.assoc, hρ₁, ← Category.assoc, hρ₀', hb h₀, Category.id_comp]
  refine ⟨SSet.yonedaEquiv (h₁.lift (SSet.const d) (𝟙 _) hdq), ?_, ?_⟩
  · rw [← SSet.yonedaEquiv_comp, h₁.lift_fst, SSet.yonedaEquiv_const]
    have := π₀_mk_interval ρ₁
    rw [hρ₁', hd, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at this
    exact this.symm
  let c := SSet.yonedaEquiv (h₁.lift (SSet.const d) (𝟙 _) hdq)
  have hc : i₁.app _ c = d := by
    rw [← SSet.yonedaEquiv_comp, h₁.lift_fst, SSet.yonedaEquiv_const]
  -- the two lifts of the path, made into a square
  let β : Δ[1] ⟶ M := ρ₀ ≫ q₀
  let z : Δ[0] ⟶ E₀ := SSet.const (v.app _ h)
  have hz₁ : intervalVertex 0 ≫ ρ₁ ≫ v = z := by
    rw [← Category.assoc, hρ₁', SSet.const_comp]
  have hdesc : ∀ {K Z : SSet.{u}} (b₀ : K ⟶ Z),
      boundaryOneTensorDesc b₀ b₀ = snd (∂Δ[1] : SSet.{u}) K ≫ b₀ := fun {K Z} b₀ => by
    have := boundary_ι_whiskerRight_comp (snd (Δ[1] : SSet.{u}) K ≫ b₀)
    rw [whiskerRight_snd_assoc, pathSpace.incl, lift_snd_assoc, pathSpace.incl, lift_snd_assoc,
      Category.id_comp] at this
    exact this.symm
  have hpost : ∀ (b₀ b₁ : Δ[1] ⟶ E₀),
      boundaryOneTensorDesc b₀ b₁ ≫ q₀ = boundaryOneTensorDesc (b₀ ≫ q₀) (b₁ ≫ q₀) :=
    fun b₀ b₁ => by
    refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun s => ?_)
    show q₀.app n (if _ then _ else _) = if _ then _ else _
    split_ifs <;> rfl
  obtain ⟨G, hG, -, hGS⟩ := exists_lift_cylinder (p := q₀)
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) 0 (SSet.stdSimplex.isTerminalObj₀.from _ ≫ z)
    (boundaryOneTensorDesc (ρ₁ ≫ v) ρ₀) (snd _ _ ≫ β)
    (by
      have hl : ∀ S : SSet.{u}, lift (𝟙 S) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) =
          lift (𝟙 S) (SSet.stdSimplex.isTerminalObj₀.from S) ≫ S ◁ intervalVertex 0 := fun S => by
        ext : 1
        · simp
        · simp [intervalVertex, SSet.comp_const]
      rw [hl, Category.assoc, whiskerLeft_boundaryOneTensorDesc, hz₁, hρ₀, hdesc, lift_snd_assoc,
        ← Category.assoc]
      exact congrArg (· ≫ z) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
    (by
      rw [lift_snd_assoc, Category.assoc, SSet.const_comp]
      have hβ : intervalVertex 0 ≫ β = SSet.const (q₀.app _ (v.app _ h)) := by
        rw [← Category.assoc, hρ₀, SSet.const_comp]
      rw [← hβ, intervalVertex, ← Category.assoc, SSet.comp_const])
    (by
      rw [hpost, Category.assoc, hv, hρ₁, hdesc, whiskerRight_snd_assoc])
  obtain ⟨e₀, e₁⟩ := incl_comp_eq_of_boundary_ι_whiskerRight_comp_eq hGS
  let ρ : Δ[1] ⟶ E₀ := lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ G
  have hρ : ρ ≫ q₀ = SSet.stdSimplex.isTerminalObj₀.from _ ≫ SSet.const b := by
    rw [Category.assoc, hG, lift_snd_assoc]
    have hβ : intervalVertex 1 ≫ β = SSet.const b := by
      rw [← Category.assoc, hρ₀', hb h₀]
    rw [← hβ, ← Category.assoc]
    exact congrArg (· ≫ β) (SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from Δ[1]) _).symm
  have ends : ∀ j, intervalVertex j ≫ ρ = intervalVertex 1 ≫ pathSpace.incl Δ[1] j ≫ G :=
      fun j => by
    rw [← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ G) ?_
    ext : 1 <;> simp [pathSpace.incl, intervalVertex, SSet.comp_const]
  have hl := h₀.lift_fst ρ (SSet.stdSimplex.isTerminalObj₀.from _) hρ
  have key : ∀ (j : Fin 2) (x : F₀ _⦋0⦌), intervalVertex j ≫ ρ = SSet.const (i₀.app _ x) →
      SSet.yonedaEquiv (intervalVertex j ≫ h₀.lift ρ _ hρ) = x := fun j x hx => by
    rw [← Equiv.eq_symm_apply]
    refine h₀.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, hl, hx, SSet.yonedaEquiv_symm_zero, SSet.const_comp]
  have := π₀_mk_interval (h₀.lift ρ _ hρ)
  rwa [key 0 (w.app _ c) (by
      rw [ends, e₀, ← Category.assoc, hd, SSet.const_comp, ← hc]
      exact congrArg SSet.const (congrArg (fun t : F₁ ⟶ E₀ => t.app (op ⦋0⦌) c) hw).symm),
    key 1 a (by rw [ends, e₁, hρ₀'])] at this

end Points

section Arrows

/-- Two composites of maps of homotopy fibre products over a point agree when their components
do. -/
theorem hoPullback_map_comp_eq {A C A₁ C₁ A₂ C₂ A₁' C₁' : SSet.{u}} {f : A ⟶ C} {g : Δ[0] ⟶ C}
    {f₁ : A₁ ⟶ C₁} {g₁ : Δ[0] ⟶ C₁} {f₂ : A₂ ⟶ C₂} {g₂ : Δ[0] ⟶ C₂} {f₁' : A₁' ⟶ C₁'}
    {g₁' : Δ[0] ⟶ C₁'} {α : A ⟶ A₁} {γ : C ⟶ C₁} {α₂ : A₁ ⟶ A₂} {γ₂ : C₁ ⟶ C₂} {α' : A ⟶ A₁'}
    {γ' : C ⟶ C₁'} {α₂' : A₁' ⟶ A₂} {γ₂' : C₁' ⟶ C₂} (w : f ≫ γ = α ≫ f₁)
    (z : g ≫ γ = 𝟙 _ ≫ g₁) (w₂ : f₁ ≫ γ₂ = α₂ ≫ f₂) (z₂ : g₁ ≫ γ₂ = 𝟙 _ ≫ g₂)
    (w' : f ≫ γ' = α' ≫ f₁') (z' : g ≫ γ' = 𝟙 _ ≫ g₁') (w₂' : f₁' ≫ γ₂' = α₂' ≫ f₂)
    (z₂' : g₁' ≫ γ₂' = 𝟙 _ ≫ g₂) (hα : α ≫ α₂ = α' ≫ α₂') (hγ : γ ≫ γ₂ = γ' ≫ γ₂') :
    hoPullback.map α (𝟙 _) γ w z ≫ hoPullback.map α₂ (𝟙 _) γ₂ w₂ z₂ =
      hoPullback.map α' (𝟙 _) γ' w' z' ≫ hoPullback.map α₂' (𝟙 _) γ₂' w₂' z₂' := by
  refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  · simp [hα]
  · simp [← Functor.map_comp, hγ]

/-- A composite of maps of homotopy fibre products over a point is one. -/
theorem hoPullback_map_comp_map {A C A₁ C₁ A₂ C₂ : SSet.{u}} {f : A ⟶ C} {g : Δ[0] ⟶ C}
    {f₁ : A₁ ⟶ C₁} {g₁ : Δ[0] ⟶ C₁} {f₂ : A₂ ⟶ C₂} {g₂ : Δ[0] ⟶ C₂} {α : A ⟶ A₁} {γ : C ⟶ C₁}
    {α₂ : A₁ ⟶ A₂} {γ₂ : C₁ ⟶ C₂} {α' : A ⟶ A₂} {γ' : C ⟶ C₂} (w : f ≫ γ = α ≫ f₁)
    (z : g ≫ γ = 𝟙 _ ≫ g₁) (w₂ : f₁ ≫ γ₂ = α₂ ≫ f₂) (z₂ : g₁ ≫ γ₂ = 𝟙 _ ≫ g₂)
    (w' : f ≫ γ' = α' ≫ f₂) (z' : g ≫ γ' = 𝟙 _ ≫ g₂) (hα : α ≫ α₂ = α') (hγ : γ ≫ γ₂ = γ') :
    hoPullback.map α (𝟙 _) γ w z ≫ hoPullback.map α₂ (𝟙 _) γ₂ w₂ z₂ =
      hoPullback.map α' (𝟙 _) γ' w' z' := by
  refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  · simp [hα]
  · simp [← Functor.map_comp, hγ]

variable {X₁ Z₁ X₀ Z₀ : SimplicialObject SSet.{u}} {K : SSet.{u}} {e : K _⦋0⦌} {ι₁ : X₁ ⟶ Z₁}
  {π₁ : Z₁ ⟶ (Functor.const SimplexCategoryᵒᵖ).obj K} {ι₀ : X₀ ⟶ Z₀}
  {π₀ : Z₀ ⟶ (Functor.const SimplexCategoryᵒᵖ).obj K}

/-- An arrow of the total space between points of the fibre lifts to the fibre with a prescribed
image under a map of fibres, once that image lifts the image of the arrow. -/
theorem exists_hoArrow_fibre_over [SSet.KanComplex K] [∀ m, Fibration (π₁.app m)]
    [∀ m, Fibration (π₀.app m)]
    (hp₁ : ∀ m, IsPullback (ι₁.app m) (SSet.stdSimplex.isTerminalObj₀.from _) (π₁.app m)
      (SSet.const e))
    (hp₀ : ∀ m, IsPullback (ι₀.app m) (SSet.stdSimplex.isTerminalObj₀.from _) (π₀.app m)
      (SSet.const e))
    (φ : Z₁ ⟶ Z₀) (hφ : φ ≫ π₀ = π₁) (ψ : X₁ ⟶ X₀) (hψ : ψ ≫ ι₀ = ι₁ ≫ φ)
    (u : HoArrow Z₁) {x y : (X₁ _⦋0⦌) _⦋0⦌}
    (hs : u.src = (ι₁.app (op ⦋0⦌)).app (op ⦋0⦌) x) (ht : u.tgt = (ι₁.app (op ⦋0⦌)).app (op ⦋0⦌) y)
    (κ : HoArrow X₀) (hκs : κ.src = (ψ.app (op ⦋0⦌)).app (op ⦋0⦌) x)
    (hκt : κ.tgt = (ψ.app (op ⦋0⦌)).app (op ⦋0⦌) y) (h : κ.map ι₀ = u.map φ) :
    ∃ v : HoArrow X₁, v.src = x ∧ v.tgt = y ∧ v.map ι₁ = u ∧ v.map ψ = κ := by
  obtain ⟨a, b, c⟩ := u
  obtain ⟨a', b', k⟩ := κ
  change a = _ at hs
  change b = _ at ht
  change a' = _ at hκs
  change b' = _ at hκt
  subst hs ht hκs hκt
  have at₀ : ∀ z, (φ.app (op ⦋0⦌)).app (op ⦋0⦌) ((ι₁.app (op ⦋0⦌)).app (op ⦋0⦌) z) =
      (ι₀.app (op ⦋0⦌)).app (op ⦋0⦌) ((ψ.app (op ⦋0⦌)).app (op ⦋0⦌) z) := fun z =>
    (congrArg (fun t : X₁ ⟶ Z₀ => (t.app (op ⦋0⦌)).app (op ⦋0⦌) z) hψ).symm
  rw [hoArrow_map_eq φ (at₀ x) (at₀ y)] at h
  have h' := eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2
  obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨k, rfl⟩ := SSet.π₀.mk_surjective k
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h'
  have := fibration_tensorHom (π₁.app (op ⦋0⦌)) (π₁.app (op ⦋0⦌))
  have := fibration_tensorHom (π₀.app (op ⦋0⦌)) (π₀.app (op ⦋0⦌))
  have : Fibration (mapSpaceMapOfEq π₁ (app_fibre_eq hp₁ x) (app_fibre_eq hp₁ y)) :=
    CobordismGeneral.Values.fibration_hoPullback_map _ _ _ _ _
  have : Fibration (mapSpaceMapOfEq π₀ (app_fibre_eq hp₀ ((ψ.app (op ⦋0⦌)).app (op ⦋0⦌) x))
      (app_fibre_eq hp₀ ((ψ.app (op ⦋0⦌)).app (op ⦋0⦌) y))) :=
    CobordismGeneral.Values.fibration_hoPullback_map _ _ _ _ _
  have := kanComplex_tensor K K
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have : SSet.KanComplex (mapSpace ((Functor.const SimplexCategoryᵒᵖ).obj K) e e) :=
    kanComplex_hoPullback (lift (𝟙 K) (𝟙 K)) (lift (SSet.const e) (SSet.const e))
  have : SSet.KanComplex (mapSpace Z₀
      ((ι₀.app (op ⦋0⦌)).app (op ⦋0⦌) ((ψ.app (op ⦋0⦌)).app (op ⦋0⦌) x))
      ((ι₀.app (op ⦋0⦌)).app (op ⦋0⦌) ((ψ.app (op ⦋0⦌)).app (op ⦋0⦌) y))) :=
    isFibrant_of_fibration (mapSpaceMapOfEq π₀ (app_fibre_eq hp₀ _) (app_fibre_eq hp₀ _))
  obtain ⟨d, hd, hd'⟩ := exists_fibre_over (isPullback_mapSpace_fibre hp₁ x y)
    (isPullback_mapSpace_fibre hp₀ _ _) (mapSpaceMapOfEq φ (at₀ x) (at₀ y))
    (hoPullback_map_comp_map _ _ _ _ _ _ (congrArg (fun t => t.app (op ⦋1⦌)) hφ)
      ((MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).trans
        (congrArg (fun t => t.app (op ⦋0⦌) ⊗ₘ t.app (op ⦋0⦌)) hφ)))
    (mapSpace.map ψ x y)
    (hoPullback_map_comp_eq _ _ _ _ _ _ _ _ (congrArg (fun t => t.app (op ⦋1⦌)) hψ)
      ((MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).trans
        ((congrArg (fun t => t.app (op ⦋0⦌) ⊗ₘ t.app (op ⦋0⦌)) hψ).trans
          (MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).symm)))
    v k h'.symm
  refine ⟨⟨x, y, SSet.π₀.mk d⟩, rfl, rfl, ?_, ?_⟩
  · exact congrArg (fun c => (⟨_, _, c⟩ : HoArrow Z₁)) ((SSet.mapπ₀_mk _ _).trans hd)
  · exact congrArg (fun c => (⟨_, _, c⟩ : HoArrow X₀)) ((SSet.mapπ₀_mk _ _).trans hd')

end Arrows

section Fibre

variable {X Z : SimplicialObject SSet.{u}} {K : SSet.{u}} [SSet.KanComplex K] {e : K _⦋0⦌}
  {ι : X ⟶ Z} {π : Z ⟶ (Functor.const SimplexCategoryᵒᵖ).obj K} [hπ : ∀ m, Fibration (π.app m)]
  (hp : ∀ m, IsPullback (ι.app m) (SSet.stdSimplex.isTerminalObj₀.from _) (π.app m)
    (SSet.const e))

include hp in
omit hπ [SSet.KanComplex K] in
/-- The image in the base of an arrow of the fibre is the identity. -/
theorem map_fibre_base (u : HoArrow X) : (u.map ι).map π = HoArrow.id e := by
  obtain ⟨x, y, c⟩ := u
  obtain ⟨c, rfl⟩ := SSet.π₀.mk_surjective c
  change HoArrow.map π ⟨_, _, SSet.mapπ₀ (mapSpace.map ι x y) (SSet.π₀.mk c)⟩ = _
  rw [hoArrow_map_eq π (app_fibre_eq hp x) (app_fibre_eq hp y), SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  refine congrArg (fun t => (⟨e, e, SSet.π₀.mk t⟩ :
    HoArrow ((Functor.const SimplexCategoryᵒᵖ).obj K))) ?_
  exact (congrArg (fun t : mapSpace X x y ⟶ _ => t.app (op ⦋0⦌) c)
    ((isPullback_mapSpace_fibre hp x y).w.trans (SSet.comp_const _ _))).trans
      (const_app_vertex _ c)

include hp hπ in
/-- **Invertibility is reflected.** An arrow of the fibre with invertible image is invertible. -/
theorem isIso_of_isIso_map (hX : IsSegalSpace X) (hZ : IsSegalSpace Z) (u : HoArrow X)
    (h : (u.map ι).IsIso) : u.IsIso := by
  have hK : IsSegalSpace ((Functor.const SimplexCategoryᵒᵖ).obj K) := isSegalSpace_const K
  have loop : ∀ (w : HoArrow X) (x : (X _⦋0⦌) _⦋0⦌), w.src = x → w.tgt = x →
      w.map ι = HoArrow.id ((ι.app (op ⦋0⦌)).app (op ⦋0⦌) x) → w.IsIso := by
    intro w x hs ht hw
    have : SSet.KanComplex (X _⦋0⦌) := hX.1 0
    have : ∀ m, Fibration ((constSpaceMap (π.app (op ⦋0⦌))).app m) := fun _ => hπ _
    obtain ⟨v, -, -, -, rfl⟩ := exists_hoArrow_fibre_over (K := K)
      (ι₁ := constSpaceMap (ι.app (op ⦋0⦌))) (π₁ := constSpaceMap (π.app (op ⦋0⦌)))
      (fun _ => hp _) hp (constMap Z)
      (NatTrans.ext (funext fun k => (π.naturality _).trans (Category.comp_id _)))
      (constMap X) (constMap_naturality ι).symm
      (HoArrow.id (X := constSimplicialSpace (Z _⦋0⦌)) ((ι.app (op ⦋0⦌)).app (op ⦋0⦌) x))
      (x := x) (y := x) rfl rfl w (hs.trans (constMap_app_zero_apply X x).symm)
      (ht.trans (constMap_app_zero_apply X x).symm)
      (by rw [HoArrow.map_id_arrow, constMap_app_zero_apply]; exact hw)
    let hX₀ : IsSegalSpace (constSimplicialSpace (X _⦋0⦌)) := isSegalSpace_const _
    obtain ⟨f, hf⟩ := HoPoint.exists_arrow_eq (hZ := hX₀) v (p := ⟨v.src⟩) (q := ⟨v.tgt⟩) rfl rfl
    exact HoArrow.IsIso.map _ (hf ▸ (HoPoint.isIso_iff f).1 (HoPoint.isIso_constSpace f))
  obtain ⟨⟨v, hv⟩, ⟨v', hv'⟩⟩ := h
  have lift : ∀ (v : HoArrow Z), v.src = (ι.app (op ⦋0⦌)).app (op ⦋0⦌) u.tgt →
      v.tgt = (ι.app (op ⦋0⦌)).app (op ⦋0⦌) u.src → v.map π = HoArrow.id e →
      ∃ v₀ : HoArrow X, v₀.src = u.tgt ∧ v₀.tgt = u.src ∧ v₀.map ι = v :=
    fun v hs ht hv => exists_hoArrow_fibre hp v hs ht hv
  have hb : ∀ x, (HoArrow.id ((ι.app (op ⦋0⦌)).app (op ⦋0⦌) x)).map π = HoArrow.id e := fun x => by
    rw [HoArrow.map_id_arrow, app_fibre_eq hp x]
  obtain ⟨a, as_, at_, rfl⟩ := lift v (hv.endpoints.1.symm.trans (HoArrow.tgt_map ι u))
    (hv.endpoints.2.2.symm.trans (HoArrow.src_map ι u)) (by
      have hc := hv.map π
      rw [map_fibre_base hp, HoArrow.src_map, hb] at hc
      exact eq_id_of_isComposite_right hK hc)
  obtain ⟨b, bs, bt, rfl⟩ := lift v' (hv'.endpoints.2.1.symm.trans (HoArrow.tgt_map ι u))
    (hv'.endpoints.1.trans (HoArrow.src_map ι u)) (by
      have hc := hv'.map π
      rw [map_fibre_base hp, HoArrow.tgt_map, hb] at hc
      exact eq_id_of_isComposite_left hK hc)
  obtain ⟨w, hw⟩ := exists_isComposite hX (u := u) (v := a) as_.symm
  obtain ⟨w', hw'⟩ := exists_isComposite hX (u := b) (v := u) bt
  have hwi : w.IsIso := loop w u.src hw.endpoints.2.1 (hw.endpoints.2.2.trans at_)
    ((hw.map ι).unique_of_isSegalSpace hZ (by rwa [HoArrow.src_map] at hv))
  have hwi' : w'.IsIso := loop w' u.tgt (hw'.endpoints.2.1.trans bs) hw'.endpoints.2.2
    ((hw'.map ι).unique_of_isSegalSpace hZ (by rwa [HoArrow.tgt_map] at hv'))
  obtain ⟨f, hf⟩ := HoPoint.exists_arrow_eq (hZ := hX) u (p := ⟨u.src⟩) (q := ⟨u.tgt⟩) rfl rfl
  obtain ⟨g, hg⟩ := HoPoint.exists_arrow_eq (hZ := hX) a (p := ⟨u.tgt⟩) (q := ⟨u.src⟩) as_ at_
  obtain ⟨g', hg'⟩ := HoPoint.exists_arrow_eq (hZ := hX) b (p := ⟨u.tgt⟩) (q := ⟨u.src⟩) bs bt
  have hfg : HoPoint.arrow (f ≫ g) = w :=
    (HoPoint.isComposite_arrow f g).unique_of_isSegalSpace hX (by rwa [hf, hg])
  have hgf : HoPoint.arrow (g' ≫ f) = w' :=
    (HoPoint.isComposite_arrow g' f).unique_of_isSegalSpace hX (by rwa [hf, hg'])
  have : IsIso (f ≫ g) := (HoPoint.isIso_iff _).2 (by rw [hfg]; exact hwi)
  have : IsIso (g' ≫ f) := (HoPoint.isIso_iff _).2 (by rw [hgf]; exact hwi')
  have : IsSplitMono f := IsSplitMono.mk' ⟨g ≫ inv (f ≫ g), by
    rw [← Category.assoc, IsIso.hom_inv_id]⟩
  have : Epi f := epi_of_epi g' f
  have : IsIso f := isIso_of_epi_of_isSplitMono f
  exact hf ▸ (HoPoint.isIso_iff f).1 inferInstance

end Fibre

end HigherFusion.DualizablePart
