import Canon.InfinityCat.MultilinearTransformation
import Canon.Lemmas.ComplementaryLemmas.CoherentModules.Operation
import Canon.Lemmas.ComplementaryLemmas.CoherentModules.Points

/-!
# Diagrams in the fibres over the simplex category

For a coCartesian fibration over the nerve of the opposite of the simplex category, homotopies with
coCartesian components give cocartesian arrows between diagrams, and the arrows over identities are
the homotopies in a fibre, up to homotopy; their composites are composites of transformations.

## Main results

* `ComplementaryLemmas.CoherentModules.exists_vert`: arrows over identities come from homotopies.
* `ComplementaryLemmas.CoherentModules.isComposite_of_vert_comp`: composites of arrows are composites of
  transformations.
* `ComplementaryLemmas.CoherentModules.isCoOver_arr`, `isCoOver_res`: cocartesian arrows.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat InfinityCat.HomotopyAction
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open InfinityCat.MapEdge (component)

namespace ComplementaryLemmas

namespace CoherentModules

variable {K L X Y : SSet.{u}} {p : X ⟶ NDelta.{u} 1} {n m : ℕ}

/-- The object `[n]` of the base. -/
abbrev pt (n : ℕ) : (NDelta.{u} 1) _⦋0⦌ := NDelta.pt fun _ => ⦋n⦌

/-- An edge of the families of diagrams over an identity lies over a degenerate edge. -/
theorem app_edge_of_isOver {u v : K ⟶ (fibre p (pt n) : SSet.{u})} (E : Edge (vtx u) (vtx v))
    (h : IsOver (baseFunctor (powerProj K p)) (id : Fin (n + 1) → Fin (n + 1))
      (HomotopyCategory.homMk E.toTruncated)) :
    (powerProj K p).app _ E.edge = (Edge.id (pt.{u} n)).edge := by
  have : (baseFunctor (powerProj K p)).IsHomLift (𝟙 (ordinal n))
    (HomotopyCategory.homMk E.toTruncated) := h.2
  exact (mk₁_arrowBelow (D := (DeltaN.{u} 1)ᵒᵖ) (powerProj K p) E).symm.trans
    ((congrArg ComposableArrows.mk₁ (indexFunctor_map (D := (DeltaN.{u} 1)ᵒᵖ) (powerProj K p)
      E).symm).trans ((congrArg ComposableArrows.arrowEquiv.symm (arrowMk_eq_of_isHomLift
        (baseFunctor (powerProj K p)) (𝟙 (ordinal n))
          (HomotopyCategory.homMk E.toTruncated))).trans
            (mk₁_id_eq (D := (DeltaN.{u} 1)ᵒᵖ) (pt n))))

/-- Every arrow over an identity is given by a homotopy in the fibre. -/
theorem exists_vert [Quasicategory (power K p)] {u v : K ⟶ (fibre p (pt n) : SSet.{u})}
    {φ : ob u ⟶ ob v}
    (h : IsOver (baseFunctor (powerProj K p)) (id : Fin (n + 1) → Fin (n + 1)) φ) :
    ∃ (H : K ⊗ Δ[1] ⟶ (fibre p (pt n) : SSet.{u})) (h₀ : ι₀ ≫ H = u) (h₁ : ι₁ ≫ H = v),
      vert H h₀ h₁ = φ := by
  obtain ⟨e, H, hH, h₀, h₁, rfl⟩ := exists_arr φ
  have he : e = Edge.id _ := Edge.ext (app_edge_of_isOver _ h)
  subst he
  have hH' : H ≫ p = SSet.const (pt n) := by
    rw [hH, yonedaEquiv_symm_id]
    rfl
  exact ⟨Subcomplex.lift H (range_le_fibre p _ H hH'), (cancel_mono (fibre p (pt n)).ι).1 h₀,
    (cancel_mono (fibre p (pt n)).ι).1 h₁, rfl⟩

/-- A degenerate simplex at a vertex, as a map out of a standard simplex. -/
theorem yonedaEquiv_symm_map {S : SSet.{u}} {d : SimplexCategory} (f : d ⟶ ⦋0⦌) (s : S _⦋0⦌) :
    SSet.yonedaEquiv.symm (S.map f.op s) = SSet.const s := by
  rw [← SSet.yonedaEquiv_symm_naturality_left, SSet.yonedaEquiv_symm_zero]
  rfl

/-- A composite of arrows given by homotopies in a fibre gives a composite of the homotopies. -/
theorem isComposite_of_vert_comp [Quasicategory (power K p)]
    {u v w : K ⟶ (fibre p (pt n) : SSet.{u})} {H₁ H₂ H₃ : K ⊗ Δ[1] ⟶ (fibre p (pt n) : SSet.{u})}
    {a₀ : ι₀ ≫ H₁ = u} {a₁ : ι₁ ≫ H₁ = v} {b₀ : ι₀ ≫ H₂ = v} {b₁ : ι₁ ≫ H₂ = w}
    {c₀ : ι₀ ≫ H₃ = u} {c₁ : ι₁ ≫ H₃ = w} (h : vert H₁ a₀ a₁ ≫ vert H₂ b₀ b₁ = vert H₃ c₀ c₁) :
    IsCompositeTransformation H₁ H₂ H₃ := by
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff _ _ _).2 h
  have d₂ := t.d₂
  have d₀ := t.d₀
  have d₁ := t.d₁
  have e : t.simplex.1.2 = (NDelta.{u} 1).σ 1 ((NDelta.{u} 1).σ 0 (pt n)) := by
    refine nerve_ext_two (D := (DeltaN.{u} 1)ᵒᵖ) ?_ ?_
    · exact (congrArg (fun x => x.1.2) d₂).trans (δ_comp_σ_succ_apply (1 : Fin 2) _).symm
    · exact (congrArg (fun x => x.1.2) d₀).trans
        ((δ_comp_σ_of_le_apply (n := 0) (i := 0) (j := 0) le_rfl _).trans
          (congrArg ((NDelta.{u} 1).σ 0) (δ_comp_σ_self_apply (0 : Fin 1) _))).symm
  have hσ : t.simplex.1.1 ≫ p = SSet.const (pt n) := by
    have e' : (NDelta.{u} 1).σ 1 ((NDelta.{u} 1).σ 0 (pt n)) = (NDelta.{u} 1).map
        (SimplexCategory.σ (1 : Fin 2) ≫ SimplexCategory.σ 0).op (pt n) := by
      rw [op_comp, Functor.map_comp_apply]
      rfl
    rw [t.simplex.2, e, e', yonedaEquiv_symm_map]
    rfl
  refine ⟨Subcomplex.lift t.simplex.1.1 (range_le_fibre p _ _ hσ), ?_, ?_, ?_⟩
  · exact (cancel_mono (fibre p (pt n)).ι).1 (congrArg (fun x => x.1.1) d₂)
  · exact (cancel_mono (fibre p (pt n)).ι).1 (congrArg (fun x => x.1.1) d₀)
  · exact (cancel_mono (fibre p (pt n)).ι).1 (congrArg (fun x => x.1.1) d₁)

/-- An arrow given by a homotopy lies over the map of its edge. -/
theorem isOver_arr {θ : Fin (m + 1) → Fin (n + 1)} (hθ : Monotone θ)
    {u : K ⟶ (fibre p (pt n) : SSet.{u})} {v : K ⟶ (fibre p (pt m) : SSet.{u})}
    {e : Edge (pt.{u} n) (pt m)} (he : e = NDelta.edgeOf (SimplexCategory.mkHom ⟨θ, hθ⟩))
    {H : K ⊗ Δ[1] ⟶ X} (h : H ≫ p = snd K Δ[1] ≫ SSet.yonedaEquiv.symm e.edge)
    (h₀ : ι₀ ≫ H = u ≫ (fibre p (pt n)).ι) (h₁ : ι₁ ≫ H = v ≫ (fibre p (pt m)).ι) :
    IsOver (baseFunctor (powerProj K p)) θ (arr e H h h₀ h₁) :=
  ⟨hθ, isHomLift_homMk (D := (DeltaN.{u} 1)ᵒᵖ) (powerProj K p) (hEdge e H h h₀ h₁)
    (ordHom ⟨θ, hθ⟩) (congrArg Edge.edge he)⟩

/-- An arrow given by a homotopy in a fibre lies over an identity. -/
theorem isOver_vert {u v : K ⟶ (fibre p (pt n) : SSet.{u})}
    (H : K ⊗ Δ[1] ⟶ (fibre p (pt n) : SSet.{u})) (h₀ : ι₀ ≫ H = u) (h₁ : ι₁ ≫ H = v) :
    IsOver (baseFunctor (powerProj K p)) (id : Fin (n + 1) → Fin (n + 1)) (vert H h₀ h₁) :=
  isOver_arr monotone_id (e := Edge.id (pt.{u} n))
    (Edge.ext (mk₁_id_eq (D := (DeltaN.{u} 1)ᵒᵖ) (pt n)).symm) _ _ _

/-- A homotopy whose arrow is an isomorphism has invertible components. -/
theorem isInvertibleTransformation_of_isIso {u v : K ⟶ (fibre p (pt n) : SSet.{u})}
    (hp : IsCoCartesianFibration p) {H : K ⊗ Δ[1] ⟶ (fibre p (pt n) : SSet.{u})}
    {h₀ : ι₀ ≫ H = u} {h₁ : ι₁ ≫ H = v} (h : IsIso (vert H h₀ h₁)) :
    IsInvertibleTransformation H := by
  have := (isCoCartesianFibration_powerProj K p hp).quasicategory_nDelta
  have := hp.1
  have : Quasicategory (fibre p (pt n) : SSet.{u}) := quasicategory_fibre _ _
  have hv := (isOver_vert H h₀ h₁).isCoOver
  obtain ⟨ψ, hψ, e⟩ := hv.exists_fac (isOver_vert (fst K Δ[1] ≫ u) (ι₀_fst_assoc _ _)
    (ι₁_fst_assoc _ _)) monotone_id fun _ => rfl
  have e' : ψ ≫ vert H h₀ h₁ = 𝟙 _ := by
    rw [vert_fst] at e
    rw [← cancel_epi (vert H h₀ h₁), ← Category.assoc, e, Category.id_comp, Category.comp_id]
  obtain ⟨H', h₀', h₁', rfl⟩ := exists_vert hψ
  obtain ⟨σ, σ₂, σ₀, σ₁⟩ := isComposite_of_vert_comp e
  obtain ⟨τ, τ₂, τ₀, τ₁⟩ := isComposite_of_vert_comp (e'.trans (vert_fst v).symm)
  refine (MapEdge.isInvertibleTransformation_iff H h₀ h₁).2 fun k => ?_
  obtain ⟨s⟩ := MapEdge.nonempty_compStruct_component (a₀ := h₀) (a₁ := h₁) (b₀ := h₀') (b₁ := h₁')
    (c₀ := ι₀_fst_assoc _ _) (c₁ := ι₁_fst_assoc _ _) σ₂ σ₀ σ₁ k
  obtain ⟨t⟩ := MapEdge.nonempty_compStruct_component (a₀ := h₀') (a₁ := h₁') (b₀ := h₀) (b₁ := h₁)
    (c₀ := ι₀_fst_assoc _ _) (c₁ := ι₁_fst_assoc _ _) τ₂ τ₀ τ₁ k
  have e₁ := HomotopyCategory.homMk_comp_homMk s.toTruncated
  have e₂ := HomotopyCategory.homMk_comp_homMk t.toTruncated
  rw [MapEdge.component_fst] at e₁ e₂
  exact ⟨_, e₁.trans (HomotopyCategory.homMk_id _), e₂.trans (HomotopyCategory.homMk_id _)⟩

/-- The edge of the families of diagrams given by a homotopy, as a map out of the interval. -/
theorem yonedaEquiv_powerMk {S : SSet.{u}} {p : X ⟶ S} (H : K ⊗ Δ[1] ⟶ X) (e : S _⦋1⦌)
    (h : H ≫ p = snd K Δ[1] ≫ SSet.yonedaEquiv.symm e) :
    SSet.yonedaEquiv (powerMk H _ h) = (⟨(H, e), h⟩ : (power K p).obj (op ⦋1⦌)) := by
  let x : (power K p) _⦋1⦌ := ⟨(H, e), h⟩
  exact (Equiv.eq_symm_apply SSet.yonedaEquiv).1 ((isPullback_power K p).hom_ext
    ((powerMk_fun H _ h).trans (((Equiv.eq_symm_apply SSet.yonedaEquiv).2 rfl).trans
      (SSet.yonedaEquiv_symm_comp x (powerFun K p)).symm))
    ((powerMk_proj H _ h).trans (SSet.yonedaEquiv_symm_comp x (powerProj K p)).symm))

/-- An arrow given by a homotopy with coCartesian components is cocartesian. -/
theorem isCoOver_arr [Quasicategory (power K p)] (hp : InnerFibration p)
    {θ : Fin (m + 1) → Fin (n + 1)} (hθ : Monotone θ)
    {u : K ⟶ (fibre p (pt n) : SSet.{u})} {v : K ⟶ (fibre p (pt m) : SSet.{u})}
    {e : Edge (pt.{u} n) (pt m)} (he : e = NDelta.edgeOf (SimplexCategory.mkHom ⟨θ, hθ⟩))
    {H : K ⊗ Δ[1] ⟶ X} (hH : IsCoCartesianTransformation p e.edge H)
    (h₀ : ι₀ ≫ H = u ≫ (fibre p (pt n)).ι) (h₁ : ι₁ ≫ H = v ≫ (fibre p (pt m)).ι) :
    IsCoOver (baseFunctor (powerProj K p)) θ (arr e H hH.1 h₀ h₁) := by
  refine ⟨hθ, IsCoCartesianEdge.isStronglyCocartesian_homMk
    (p := (show power K p ⟶ nerve (DeltaN.{u} 1)ᵒᵖ from powerProj K p))
    (e := hEdge e H hH.1 h₀ h₁) ?_ (ordHom ⟨θ, hθ⟩) (congrArg Edge.edge he)⟩
  have := isCoCartesianEdge_powerMk hp H _ hH.1 hH.2
  rwa [yonedaEquiv_powerMk] at this

/-- A map over the base preserves lying over a map of ordinals. -/
theorem isOver_toBaseHo {X Y : SSet.{u}} {p : X ⟶ NDelta.{u} 1} {q : Y ⟶ NDelta.{u} 1} (g : X ⟶ Y)
    (hg : g ≫ q = p) {θ : Fin (m + 1) → Fin (n + 1)} {x y : ((truncation 2).obj X).HomotopyCategory}
    {φ : x ⟶ y} (h : IsOver (baseFunctor p) θ φ) :
    IsOver (baseFunctor q) θ ((toBaseHo g).map φ) := by
  subst hg
  rw [← toBaseHo_comp_baseFunctor] at h
  exact Operation.isOver_map h

/-- A map over the base that preserves coCartesian edges preserves cocartesian arrows. -/
theorem isCoOver_toBaseHo {X Y : SSet.{u}} {p : X ⟶ NDelta.{u} 1} {q : Y ⟶ NDelta.{u} 1}
    (hp : IsCoCartesianFibration p) [Quasicategory Y] (g : X ⟶ Y) (hg : g ≫ q = p)
    (hge : ∀ e : X _⦋1⦌, IsCoCartesianEdge p e → IsCoCartesianEdge q (g.app _ e))
    {θ : Fin (m + 1) → Fin (n + 1)} {x y : ((truncation 2).obj X).HomotopyCategory}
    {φ : x ⟶ y} (h : IsCoOver (baseFunctor p) θ φ) :
    IsCoOver (baseFunctor q) θ ((toBaseHo g).map φ) := by
  have := hp.quasicategory_nDelta
  exact ⟨h.1, isStronglyCocartesian_map (p := (show X ⟶ nerve (DeltaN.{u} 1)ᵒᵖ from p))
    (p' := (show Y ⟶ nerve (DeltaN.{u} 1)ᵒᵖ from q)) hp g hg hge _ φ h.2⟩

/-- Restriction preserves coCartesian edges. -/
theorem isCoCartesianEdge_powerPre (hp : IsCoCartesianFibration p) (j : L ⟶ K)
    (e : (power K p) _⦋1⦌) (he : IsCoCartesianEdge (powerProj K p) e) :
    IsCoCartesianEdge (powerProj L p) ((powerPre p j).app _ e) := by
  obtain ⟨H, h, hsrc, hHc⟩ := exists_powerMk_lift hp ((power K p).δ 1 e) ((powerProj K p).app _ e)
    (δ_naturality_apply _ _ _).symm
  refine isCoCartesianEdge_app_of_same_source
    (p := (show power K p ⟶ nerve (DeltaN.{u} 1)ᵒᵖ from powerProj K p))
    (q := (show power L p ⟶ nerve (DeltaN.{u} 1)ᵒᵖ from powerProj L p))
    (isCoCartesianFibration_powerProj K p hp) (isCoCartesianFibration_powerProj L p hp).1 he
    (isCoCartesianEdge_powerMk hp.1 H _ h hHc) hsrc.symm ?_ ?_
  · exact (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
      (powerMk_proj H _ h)).trans (Equiv.apply_symm_apply _ _))
  · refine cast (congrArg (IsCoCartesianEdge (powerProj L p)) ?_)
      (isCoCartesianEdge_powerMk hp.1 ((j ▷ Δ[1]) ≫ H)
        (SSet.yonedaEquiv.symm ((powerProj K p).app _ e))
        (by rw [Category.assoc, h, whiskerRight_snd_assoc]) fun k => ?_)
    · rw [← SSet.yonedaEquiv_comp, powerMk_pre]
    · rw [← Category.assoc, lift_whiskerRight, const_comp]
      exact hHc _

section

variable {u : K ⟶ (fibre p (pt n) : SSet.{u})} {v : K ⟶ (fibre p (pt m) : SSet.{u})}
  {φ : ob u ⟶ ob v} {θ : Fin (m + 1) → Fin (n + 1)}

/-- Restriction preserves cocartesian arrows. -/
theorem isCoOver_res (hp : IsCoCartesianFibration p) (j : L ⟶ K)
    {u' : L ⟶ (fibre p (pt n) : SSet.{u})} {v' : L ⟶ (fibre p (pt m) : SSet.{u})}
    (hu : j ≫ u = u') (hv : j ≫ v = v') (h : IsCoOver (baseFunctor (powerProj K p)) θ φ) :
    IsCoOver (baseFunctor (powerProj L p)) θ (res j hu hv φ) := by
  have := (isCoCartesianFibration_powerProj L p hp).quasicategory_nDelta
  subst hu hv
  exact isCoOver_toBaseHo (isCoCartesianFibration_powerProj K p hp) (powerPre p j)
    (powerPre_proj j) (isCoCartesianEdge_powerPre hp j) h

end

end CoherentModules

end ComplementaryLemmas
