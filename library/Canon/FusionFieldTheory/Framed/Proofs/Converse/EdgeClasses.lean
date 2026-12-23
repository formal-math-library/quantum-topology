/-
Composing with invertible arrows in a complete Segal space does not change the component of edges.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Cells
import Canon.Lemmas.HigherCat.HoPullbackOfIso
import Canon.Lemmas.HigherCat.SegalInverse

/-!
# Components of edges of composites with invertible arrows

In a Segal space a triangle with one short side in the component of a degenerate edge has its
other two sides in one component. In a complete Segal space the invertible arrows lie in
components of degenerate edges, so composing with them does not change the path component of
the underlying edge.

* `FusionFieldTheory.π₀_δ_one_eq_δ_zero`, `FusionFieldTheory.π₀_δ_one_eq_δ_two`: the triangle.
* `FusionFieldTheory.edgeClass_comp_left`, `FusionFieldTheory.edgeClass_comp_right`: composites.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HomotopicalAlgebra
  SSet.modelCategoryQuillen

namespace FusionFieldTheory

section Pullback

variable {A B C : SSet.{u}} {f : A ⟶ C} {g : B ⟶ C}

/-- When the first factor is a section image and the second is arbitrary, the components of a
homotopy fibre product over points of the section are those of the second factor. -/
theorem π₀_eq_of_π₀_fst_eq_section [SSet.KanComplex A] [SSet.KanComplex B] [SSet.KanComplex C]
    (s : C ⟶ A) (hs : s ≫ f = 𝟙 C) {p q : (hoPullback f g) _⦋0⦌} {c : C _⦋0⦌}
    (hp : SSet.π₀.mk ((hoPullback.fst f g).app (op ⦋0⦌) p) = SSet.π₀.mk (s.app (op ⦋0⦌) c))
    {d : C _⦋0⦌}
    (hq : (hoPullback.fst f g).app (op ⦋0⦌) q = s.app (op ⦋0⦌) d)
    (hsnd : SSet.π₀.mk ((hoPullback.snd f g).app (op ⦋0⦌) p) =
      SSet.π₀.mk ((hoPullback.snd f g).app (op ⦋0⦌) q)) :
    SSet.π₀.mk p = SSet.π₀.mk q := by
  have := kanComplex_hoPullback f g
  let k : hoPullback (𝟙 C) g ⟶ hoPullback f g :=
    hoPullback.map s (𝟙 B) (𝟙 C) (by rw [Category.comp_id, hs]) (by simp)
  have hk₂ : k ≫ hoPullback.snd f g = hoPullback.snd _ _ :=
    (hoPullback.map_snd ..).trans (Category.comp_id _)
  -- a point over the section is the image of a point of the paths
  have lift : ∀ (r : (hoPullback f g) _⦋0⦌) (e : C _⦋0⦌),
      (hoPullback.fst f g).app (op ⦋0⦌) r = s.app (op ⦋0⦌) e →
      ∃ r₀, k.app (op ⦋0⦌) r₀ = r := by
    intro r e he
    let ρ : Δ[0] ⟶ hoPullback f g := SSet.yonedaEquiv.symm r
    have h₁ : ρ ≫ hoPullback.fst f g = (SSet.const e : Δ[0] ⟶ C) ≫ s := by
      refine SSet.yonedaEquiv.injective ?_
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.const_comp, SSet.yonedaEquiv_const,
        he]
    refine ⟨SSet.yonedaEquiv (hoPullback.mk (SSet.const e : Δ[0] ⟶ C) (ρ ≫ hoPullback.snd f g)
      (ρ ≫ hoPullback.path f g) ?_ ?_), ?_⟩
    · have := congrArg (· ≫ f) h₁
      simp only [Category.assoc, hs, Category.comp_id, hoPullback.condition₀] at this
      simpa using this.symm
    · simp [hoPullback.condition₁]
    · rw [← SSet.yonedaEquiv_comp, hoPullback.mk_map]
      refine (congrArg SSet.yonedaEquiv ((hoPullback.mk_congr _ _ ?_ ?_ ?_).trans
        (hoPullback.mk_eta ρ))).trans (Equiv.apply_symm_apply _ _)
      · exact h₁.symm
      · simp
      · simp
  -- move the point until its first component is in the section
  have : Fibration (hoPullback.fst f g) := fibration_hoPullback_fst _ _
  obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq A hp
  obtain ⟨y, hy, hyγ⟩ := Canon.exists_lift_edge (hoPullback.fst f g) p 1 γ.edge γ.src_eq
  have hpy : SSet.π₀.mk p = SSet.π₀.mk ((hoPullback f g).δ 0 y) :=
    SSet.π₀.sound (SSet.Edge.mk y hy rfl)
  have hfy : (hoPullback.fst f g).app (op ⦋0⦌) ((hoPullback f g).δ 0 y) = s.app (op ⦋0⦌) c :=
    (SSet.δ_naturality_apply _ 0 y).trans ((congrArg _ hyγ).trans γ.tgt_eq)
  obtain ⟨r₀, hr₀⟩ := lift _ c hfy
  obtain ⟨q₀, hq₀⟩ := lift q d hq
  have key : ∀ r : (hoPullback (𝟙 C) g) _⦋0⦌,
      (hoPullback.snd f g).app (op ⦋0⦌) (k.app (op ⦋0⦌) r) =
        (hoPullback.snd (𝟙 C) g).app (op ⦋0⦌) r :=
    fun r => congrArg (fun t => t.app (op ⦋0⦌) r) hk₂
  have e : SSet.π₀.mk r₀ = SSet.π₀.mk q₀ := by
    refine (isWeakEquivalence_hoPullback_snd_id g).bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← key, ← key, hr₀, hq₀, ← hsnd]
    have := congrArg (SSet.mapπ₀ (hoPullback.snd f g)) hpy
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at this
    exact this.symm
  have := congrArg (SSet.mapπ₀ k) e
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, hr₀, hq₀] at this
  exact hpy.trans this

/-- When the second factor is a section image and the first is arbitrary, the components of a
homotopy fibre product over points of the section are those of the first factor. -/
theorem π₀_eq_of_π₀_snd_eq_section [SSet.KanComplex A] [SSet.KanComplex B] [SSet.KanComplex C]
    (s : C ⟶ B) (hs : s ≫ g = 𝟙 C) {p q : (hoPullback f g) _⦋0⦌} {c : C _⦋0⦌}
    (hp : SSet.π₀.mk ((hoPullback.snd f g).app (op ⦋0⦌) p) = SSet.π₀.mk (s.app (op ⦋0⦌) c))
    {d : C _⦋0⦌}
    (hq : (hoPullback.snd f g).app (op ⦋0⦌) q = s.app (op ⦋0⦌) d)
    (hfst : SSet.π₀.mk ((hoPullback.fst f g).app (op ⦋0⦌) p) =
      SSet.π₀.mk ((hoPullback.fst f g).app (op ⦋0⦌) q)) :
    SSet.π₀.mk p = SSet.π₀.mk q := by
  have := kanComplex_hoPullback f g
  let k : hoPullback f (𝟙 C) ⟶ hoPullback f g :=
    hoPullback.map (𝟙 A) s (𝟙 C) (by simp) (by rw [Category.comp_id, hs])
  have hk₂ : k ≫ hoPullback.fst f g = hoPullback.fst _ _ :=
    (hoPullback.map_fst ..).trans (Category.comp_id _)
  -- a point over the section is the image of a point of the paths
  have lift : ∀ (r : (hoPullback f g) _⦋0⦌) (e : C _⦋0⦌),
      (hoPullback.snd f g).app (op ⦋0⦌) r = s.app (op ⦋0⦌) e →
      ∃ r₀, k.app (op ⦋0⦌) r₀ = r := by
    intro r e he
    let ρ : Δ[0] ⟶ hoPullback f g := SSet.yonedaEquiv.symm r
    have h₁ : ρ ≫ hoPullback.snd f g = (SSet.const e : Δ[0] ⟶ C) ≫ s := by
      refine SSet.yonedaEquiv.injective ?_
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.const_comp, SSet.yonedaEquiv_const,
        he]
    refine ⟨SSet.yonedaEquiv (hoPullback.mk (ρ ≫ hoPullback.fst f g) (SSet.const e : Δ[0] ⟶ C)
      (ρ ≫ hoPullback.path f g) ?_ ?_), ?_⟩
    · simp [hoPullback.condition₀]
    · have := congrArg (· ≫ g) h₁
      simp only [Category.assoc, hs, Category.comp_id, hoPullback.condition₁] at this
      simpa using this.symm
    · rw [← SSet.yonedaEquiv_comp, hoPullback.mk_map]
      refine (congrArg SSet.yonedaEquiv ((hoPullback.mk_congr _ _ ?_ ?_ ?_).trans
        (hoPullback.mk_eta ρ))).trans (Equiv.apply_symm_apply _ _)
      · simp
      · exact h₁.symm
      · simp
  -- move the point until its first component is in the section
  have : Fibration (hoPullback.snd f g) := fibration_hoPullback_snd _ _
  obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq B hp
  obtain ⟨y, hy, hyγ⟩ := Canon.exists_lift_edge (hoPullback.snd f g) p 1 γ.edge γ.src_eq
  have hpy : SSet.π₀.mk p = SSet.π₀.mk ((hoPullback f g).δ 0 y) :=
    SSet.π₀.sound (SSet.Edge.mk y hy rfl)
  have hfy : (hoPullback.snd f g).app (op ⦋0⦌) ((hoPullback f g).δ 0 y) = s.app (op ⦋0⦌) c :=
    (SSet.δ_naturality_apply _ 0 y).trans ((congrArg _ hyγ).trans γ.tgt_eq)
  obtain ⟨r₀, hr₀⟩ := lift _ c hfy
  obtain ⟨q₀, hq₀⟩ := lift q d hq
  have key : ∀ r : (hoPullback f (𝟙 C)) _⦋0⦌,
      (hoPullback.fst f g).app (op ⦋0⦌) (k.app (op ⦋0⦌) r) =
        (hoPullback.fst f (𝟙 C)).app (op ⦋0⦌) r :=
    fun r => congrArg (fun t => t.app (op ⦋0⦌) r) hk₂
  have e : SSet.π₀.mk r₀ = SSet.π₀.mk q₀ := by
    refine (isWeakEquivalence_hoPullback_fst_of_isIso f (𝟙 C)).bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← key, ← key, hr₀, hq₀, ← hfst]
    have := congrArg (SSet.mapπ₀ (hoPullback.fst f g)) hpy
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at this
    exact this.symm
  have := congrArg (SSet.mapπ₀ k) e
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, hr₀, hq₀] at this
  exact hpy.trans this

end Pullback

variable {Z : SimplicialObject SSet.{u}}

/-- In a Segal space a triangle whose first side lies in the component of a degenerate edge has
its long side in the component of the second. -/
theorem π₀_δ_one_eq_δ_zero (hZ : IsSegalSpace Z) (t : (Z _⦋2⦌) _⦋0⦌) {z : (Z _⦋0⦌) _⦋0⦌}
    (h : SSet.π₀.mk ((Z.δ 2).app (op ⦋0⦌) t) = SSet.π₀.mk ((Z.σ 0).app (op ⦋0⦌) z)) :
    SSet.π₀.mk ((Z.δ 1).app (op ⦋0⦌) t) = SSet.π₀.mk ((Z.δ 0).app (op ⦋0⦌) t) := by
  have := hZ.1 0
  have := hZ.1 1
  have := hZ.1 2
  let b := (Z.δ 0).app (op ⦋0⦌) t
  let t' := (Z.σ (0 : Fin 2)).app (op ⦋0⦌) b
  have e₂ : SimplexCategory.subinterval (n := 1 + 1) 0 1 (by omega) = SimplexCategory.δ 2 := by
    decide
  have e₀ : SimplexCategory.subinterval (n := 1 + 1) 1 1 le_rfl = SimplexCategory.δ 0 := by
    decide
  have hS := hZ.2 1 1
  have hdeg : (SimplexCategory.δ (0 : Fin 3)) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 _ := by decide
  have hlong : (SimplexCategory.δ (1 : Fin 3)) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 _ := by decide
  have hshort : (SimplexCategory.δ (2 : Fin 3)) ≫ SimplexCategory.σ (0 : Fin 2) =
      SimplexCategory.σ 0 ≫ SimplexCategory.δ (1 : Fin 2) := by decide
  have app : ∀ {m n p : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (β : ⦋n⦌ ⟶ ⦋p⦌) (x : (Z _⦋p⦌) _⦋0⦌),
      (Z.map α.op).app (op ⦋0⦌) ((Z.map β.op).app (op ⦋0⦌) x) =
        (Z.map (α ≫ β).op).app (op ⦋0⦌) x := fun α β x => by
    rw [op_comp, Z.map_comp]
    rfl
  have ht'₀ : (Z.δ 0).app (op ⦋0⦌) t' = b := by
    refine (app _ _ b).trans ?_
    rw [hdeg, op_id, Z.map_id]
    rfl
  have ht'₁ : (Z.δ 1).app (op ⦋0⦌) t' = b := by
    refine (app _ _ b).trans ?_
    rw [hlong, op_id, Z.map_id]
    rfl
  have ht'₂ : (Z.δ 2).app (op ⦋0⦌) t' =
      (Z.σ 0).app (op ⦋0⦌) ((Z.δ (1 : Fin 2)).app (op ⦋0⦌) b) :=
    ((app _ _ b).trans (congrArg (fun θ : ⦋1⦌ ⟶ ⦋1⦌ => (Z.map θ.op).app (op ⦋0⦌) b) hshort)).trans
      (app _ _ b).symm
  let L := hoPullback.lift hS.w
  have hL₁ : ∀ x, (hoPullback.fst _ _).app (op ⦋0⦌) (L.app (op ⦋0⦌) x) =
      (Z.δ 2).app (op ⦋0⦌) x := fun x =>
    (congrArg (fun k => k.app (op ⦋0⦌) x) (hoPullback.lift_fst hS.w)).trans
      (congrArg (fun θ => (Z.map (Quiver.Hom.op θ)).app (op ⦋0⦌) x) e₂)
  have hL₀ : ∀ x, (hoPullback.snd _ _).app (op ⦋0⦌) (L.app (op ⦋0⦌) x) =
      (Z.δ 0).app (op ⦋0⦌) x := fun x =>
    (congrArg (fun k => k.app (op ⦋0⦌) x) (hoPullback.lift_snd hS.w)).trans
      (congrArg (fun θ => (Z.map (Quiver.Hom.op θ)).app (op ⦋0⦌) x) e₀)
  have et : SSet.π₀.mk t = SSet.π₀.mk t' := by
    refine hS.isWeakEquivalence_lift.bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    refine π₀_eq_of_π₀_fst_eq_section (Z.σ 0) (σ_comp_map_const Z 1) (c := z)
      (d := (Z.δ (1 : Fin 2)).app (op ⦋0⦌) b) ?_ ?_ ?_
    · exact (congrArg SSet.π₀.mk (hL₁ t)).trans h
    · exact (hL₁ t').trans ht'₂
    · exact congrArg SSet.π₀.mk ((hL₀ t).trans (ht'₀.symm.trans (hL₀ t').symm))
  have := congrArg (SSet.mapπ₀ (Z.δ 1)) et
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ht'₁] at this
  exact this

/-- In a Segal space a triangle whose second side lies in the component of a degenerate edge has
its long side in the component of the first. -/
theorem π₀_δ_one_eq_δ_two (hZ : IsSegalSpace Z) (t : (Z _⦋2⦌) _⦋0⦌) {z : (Z _⦋0⦌) _⦋0⦌}
    (h : SSet.π₀.mk ((Z.δ 0).app (op ⦋0⦌) t) = SSet.π₀.mk ((Z.σ 0).app (op ⦋0⦌) z)) :
    SSet.π₀.mk ((Z.δ 1).app (op ⦋0⦌) t) = SSet.π₀.mk ((Z.δ 2).app (op ⦋0⦌) t) := by
  have := hZ.1 0
  have := hZ.1 1
  have := hZ.1 2
  let b := (Z.δ 2).app (op ⦋0⦌) t
  let t' := (Z.σ (1 : Fin 2)).app (op ⦋0⦌) b
  have e₂ : SimplexCategory.subinterval (n := 1 + 1) 0 1 (by omega) = SimplexCategory.δ 2 := by
    decide
  have e₀ : SimplexCategory.subinterval (n := 1 + 1) 1 1 le_rfl = SimplexCategory.δ 0 := by
    decide
  have hS := hZ.2 1 1
  have hdeg : (SimplexCategory.δ (2 : Fin 3)) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 _ := by decide
  have hlong : (SimplexCategory.δ (1 : Fin 3)) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 _ := by decide
  have hshort : (SimplexCategory.δ (0 : Fin 3)) ≫ SimplexCategory.σ (1 : Fin 2) =
      SimplexCategory.σ 0 ≫ SimplexCategory.δ (0 : Fin 2) := by decide
  have app : ∀ {m n p : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (β : ⦋n⦌ ⟶ ⦋p⦌) (x : (Z _⦋p⦌) _⦋0⦌),
      (Z.map α.op).app (op ⦋0⦌) ((Z.map β.op).app (op ⦋0⦌) x) =
        (Z.map (α ≫ β).op).app (op ⦋0⦌) x := fun α β x => by
    rw [op_comp, Z.map_comp]
    rfl
  have ht'₀ : (Z.δ 2).app (op ⦋0⦌) t' = b := by
    refine (app _ _ b).trans ?_
    rw [hdeg, op_id, Z.map_id]
    rfl
  have ht'₁ : (Z.δ 1).app (op ⦋0⦌) t' = b := by
    refine (app _ _ b).trans ?_
    rw [hlong, op_id, Z.map_id]
    rfl
  have ht'₂ : (Z.δ 0).app (op ⦋0⦌) t' =
      (Z.σ 0).app (op ⦋0⦌) ((Z.δ (0 : Fin 2)).app (op ⦋0⦌) b) :=
    ((app _ _ b).trans (congrArg (fun θ : ⦋1⦌ ⟶ ⦋1⦌ => (Z.map θ.op).app (op ⦋0⦌) b) hshort)).trans
      (app _ _ b).symm
  let L := hoPullback.lift hS.w
  have hL₁ : ∀ x, (hoPullback.fst _ _).app (op ⦋0⦌) (L.app (op ⦋0⦌) x) =
      (Z.δ 2).app (op ⦋0⦌) x := fun x =>
    (congrArg (fun k => k.app (op ⦋0⦌) x) (hoPullback.lift_fst hS.w)).trans
      (congrArg (fun θ => (Z.map (Quiver.Hom.op θ)).app (op ⦋0⦌) x) e₂)
  have hL₀ : ∀ x, (hoPullback.snd _ _).app (op ⦋0⦌) (L.app (op ⦋0⦌) x) =
      (Z.δ 0).app (op ⦋0⦌) x := fun x =>
    (congrArg (fun k => k.app (op ⦋0⦌) x) (hoPullback.lift_snd hS.w)).trans
      (congrArg (fun θ => (Z.map (Quiver.Hom.op θ)).app (op ⦋0⦌) x) e₀)
  have et : SSet.π₀.mk t = SSet.π₀.mk t' := by
    refine hS.isWeakEquivalence_lift.bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    refine π₀_eq_of_π₀_snd_eq_section (Z.σ 0) (σ_comp_map_const Z 0) (c := z)
      (d := (Z.δ (0 : Fin 2)).app (op ⦋0⦌) b) ?_ ?_ ?_
    · exact (congrArg SSet.π₀.mk (hL₀ t)).trans h
    · exact (hL₀ t').trans ht'₂
    · exact congrArg SSet.π₀.mk ((hL₁ t).trans (ht'₀.symm.trans (hL₁ t').symm))
  have := congrArg (SSet.mapπ₀ (Z.δ 1)) et
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ht'₁] at this
  exact this

variable {hZ : IsSegalSpace Z}

/-- The component of the image of an arrow is the image of its component. -/
theorem edgeClass_map {Z' : SimplicialObject SSet.{u}} (φ : Z ⟶ Z') (a : HoArrow Z) :
    (a.map φ).edgeClass = SSet.mapπ₀ (φ.app (op ⦋1⦌)) a.edgeClass := by
  obtain ⟨x, y, c⟩ := a
  obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective c
  simp only [HoArrow.edgeClass, HoArrow.map, SSet.mapπ₀_mk]
  exact congrArg (fun k => SSet.π₀.mk (k.app (op ⦋0⦌) p)) (hoPullback.map_fst ..)

/-- In a complete Segal space an invertible arrow lies in the component of a degenerate edge. -/
theorem exists_edgeClass_eq_σ (hc : IsCompleteSegalSpace Z) {p q : HoPoint hZ} (f : p ⟶ q)
    [IsIso f] : ∃ z, (HoPoint.arrow f).edgeClass = SSet.π₀.mk ((Z.σ 0).app (op ⦋0⦌) z) := by
  obtain ⟨g, -, -, hg⟩ := CobordismLow.DimensionTwo.DualPart.isPath_of_isIso hc f
  obtain ⟨z, hz⟩ := SSet.π₀.mk_surjective g.edgeClass
  refine ⟨z, ?_⟩
  rw [← hg, edgeClass_map, ← hz, SSet.mapπ₀_mk]
  exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ => SSet.π₀.mk ((Z.map θ.op).app (op ⦋0⦌) z))
    (Subsingleton.elim _ _)

/-- A composite is witnessed by a triangle whose sides lie in the components of the arrows. -/
theorem exists_triangle_comp {p q r : HoPoint hZ} (f : p ⟶ q) (g : q ⟶ r) :
    ∃ t : (Z _⦋2⦌) _⦋0⦌, SSet.π₀.mk ((Z.δ 2).app (op ⦋0⦌) t) = (HoPoint.arrow f).edgeClass ∧
      SSet.π₀.mk ((Z.δ 0).app (op ⦋0⦌) t) = (HoPoint.arrow g).edgeClass ∧
      SSet.π₀.mk ((Z.δ 1).app (op ⦋0⦌) t) = (HoPoint.arrow (f ≫ g)).edgeClass := by
  obtain ⟨w, h₁, h₂, h₃⟩ := HoPoint.isComposite_composite hZ f g
  refine ⟨(hoPullback.fst _ _).app (op ⦋0⦌) w, ?_, ?_, ?_⟩
  · refine Eq.trans ?_ (congrArg (SSet.mapπ₀ (hoPullback.fst _ _)) h₁)
    refine Eq.trans ?_ (SSet.mapπ₀_mk _ _).symm
    exact congrArg SSet.π₀.mk (hoPullback.map_fst_app _ _ _ _ _ _ w).symm
  · refine Eq.trans ?_ (congrArg (SSet.mapπ₀ (hoPullback.fst _ _)) h₂)
    refine Eq.trans ?_ (SSet.mapπ₀_mk _ _).symm
    exact congrArg SSet.π₀.mk (hoPullback.map_fst_app _ _ _ _ _ _ w).symm
  · refine Eq.trans ?_ (congrArg (SSet.mapπ₀ (hoPullback.fst _ _)) h₃)
    refine Eq.trans ?_ (SSet.mapπ₀_mk _ _).symm
    exact congrArg SSet.π₀.mk (hoPullback.map_fst_app _ _ _ _ _ _ w).symm

/-- Composing with an invertible arrow on the left does not change the component of the edge. -/
theorem edgeClass_comp_left (hc : IsCompleteSegalSpace Z) {p q r : HoPoint hZ} (f : p ⟶ q)
    [IsIso f] (g : q ⟶ r) :
    (HoPoint.arrow (f ≫ g)).edgeClass = (HoPoint.arrow g).edgeClass := by
  obtain ⟨t, h₂, h₀, h₁⟩ := exists_triangle_comp f g
  obtain ⟨z, hz⟩ := exists_edgeClass_eq_σ hc f
  rw [← h₁, ← h₀]
  exact π₀_δ_one_eq_δ_zero hc.1 t (h₂.trans hz)

/-- Composing with an invertible arrow on the right does not change the component of the edge. -/
theorem edgeClass_comp_right (hc : IsCompleteSegalSpace Z) {p q r : HoPoint hZ} (f : p ⟶ q)
    (g : q ⟶ r) [IsIso g] :
    (HoPoint.arrow (f ≫ g)).edgeClass = (HoPoint.arrow f).edgeClass := by
  obtain ⟨t, h₂, h₀, h₁⟩ := exists_triangle_comp f g
  obtain ⟨z, hz⟩ := exists_edgeClass_eq_σ hc g
  rw [← h₁, ← h₂]
  exact π₀_δ_one_eq_δ_two hc.1 t (h₀.trans hz)

end FusionFieldTheory
