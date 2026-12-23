import Canon.Lemmas.InfinityCat.LocalObjects.Precomposition
import Canon.Lemmas.InfinityCat.Limits.ConeSpace
import Canon.Lemmas.InfinityCat.MapSpaceConjugation
import Canon.Lemmas.InfinityCat.Monadicity.FinalObjects
import Canon.Lemmas.InfinityCat.RestrictionClasses
import Canon.Lemmas.InfinityCat.StronglyInitialContraction

/-!
# Cones into universal arrows and limits

In the homotopy category of the maps from `K` to a quasicategory, the constant map at an initial
vertex is initial, and the constant map at a final vertex is final.  Read for the objects under a
vertex and for the cones over a diagram, this says that cones factor uniquely through universal
arrows, and families of cones through limits.

## Main results

* `ComplementaryLemmas.CoaffineStack.exists_cone_of_isUniversalArrow` and
  `ComplementaryLemmas.CoaffineStack.cls_eq_of_isUniversalArrow`: cones factor through universal arrows.
* `ComplementaryLemmas.CoaffineStack.exists_family_of_isFinalCone` and
  `ComplementaryLemmas.CoaffineStack.cls_eq_of_isFinalCone`: families of cones factor through limits.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace ComplementaryLemmas.CoaffineStack

open MapEdge (cls)

section Extremal

variable {X K : SSet.{u}} [Quasicategory X] {v : X _⦋0⦌} {f : K ⟶ X} {a b : K ⊗ Δ[1] ⟶ X}

/-- Homotopies from the constant map at an initial vertex to one map have the same class. -/
theorem cls_eq_of_isStronglyInitial (hv : IsStronglyInitial v) (a₀ : ι₀ ≫ a = SSet.const v)
    (a₁ : ι₁ ≫ a = f) (b₀ : ι₀ ≫ b = SSet.const v) (b₁ : ι₁ ≫ b = f) :
    cls a a₀ a₁ = cls b b₀ b₁ := by
  obtain ⟨H, H₀, H₁, Hv⟩ := hv.exists_contraction
  have key : ∀ (c : K ⊗ Δ[1] ⟶ X) (c₀ : ι₀ ≫ c = SSet.const v) (c₁ : ι₁ ≫ c = f),
      cls (f ▷ Δ[1] ≫ H) (by rw [ι₀_comp_assoc, H₀, comp_const])
        (by rw [ι₁_comp_assoc, H₁, Category.comp_id]) = cls c c₀ c₁ := fun c c₀ c₁ => by
    have h := MapEdge.cls_square (c ▷ Δ[1] ≫ H) (fst K Δ[1] ≫ SSet.const v) (f ▷ Δ[1] ≫ H)
      (fst K Δ[1] ≫ SSet.const v) c (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)
      (by rw [ι₀_comp_assoc, H₀, comp_const]) (by rw [ι₁_comp_assoc, H₁, Category.comp_id])
      (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) c₀ c₁
      (by rw [ι₀_comp_assoc, H₀, comp_const, comp_const])
      (by rw [← comp_whiskerRight_assoc, c₁])
      (by
        rw [← comp_whiskerRight_assoc, c₀, show (SSet.const v : K ⟶ X) ▷ Δ[1] =
          snd _ _ ≫ lift (SSet.const v) (𝟙 _) from by ext : 1 <;> simp [comp_const],
          Category.assoc, Hv, comp_const, comp_const])
      (by rw [ι₁_comp_assoc, H₁, Category.comp_id])
    rwa [MapEdge.cls_fst, Category.id_comp, Category.id_comp] at h
  exact (key a a₀ a₁).symm.trans (key b b₀ b₁)

/-- Homotopies from one map to the constant map at a final vertex have the same class. -/
theorem cls_eq_of_isStronglyFinal (hv : IsStronglyFinal v) (a₀ : ι₀ ≫ a = f)
    (a₁ : ι₁ ≫ a = SSet.const v) (b₀ : ι₀ ≫ b = f) (b₁ : ι₁ ≫ b = SSet.const v) :
    cls a a₀ a₁ = cls b b₀ b₁ := by
  obtain ⟨H, H₀, H₁, Hv⟩ := hv.exists_contraction
  have hconst : (SSet.const v : K ⟶ X) ▷ Δ[1] ≫ H = SSet.const v := by
    have h : (SSet.const v : K ⟶ X) =
        stdSimplex.isTerminalObj₀.from K ≫ SSet.yonedaEquiv.symm v := by
      rw [SSet.yonedaEquiv_symm_zero, comp_const]
    rw [h, comp_whiskerRight_assoc, Hv, comp_const]
  have key : ∀ (c : K ⊗ Δ[1] ⟶ X) (c₀ : ι₀ ≫ c = f) (c₁ : ι₁ ≫ c = SSet.const v),
      cls c c₀ c₁ = cls (f ▷ Δ[1] ≫ H) (by rw [ι₀_comp_assoc, H₀, Category.comp_id])
        (by rw [ι₁_comp_assoc, H₁, comp_const]) := fun c c₀ c₁ => by
    have h := MapEdge.cls_square (c ▷ Δ[1] ≫ H) c (fst K Δ[1] ≫ SSet.const v)
      (f ▷ Δ[1] ≫ H) (fst K Δ[1] ≫ SSet.const v) c₀ c₁ (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)
      (by rw [ι₀_comp_assoc, H₀, Category.comp_id]) (by rw [ι₁_comp_assoc, H₁, comp_const])
      (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)
      (by rw [ι₀_comp_assoc, H₀, Category.comp_id])
      (by rw [← comp_whiskerRight_assoc, c₁, hconst, comp_const])
      (by rw [← comp_whiskerRight_assoc, c₀])
      (by rw [ι₁_comp_assoc, H₁, comp_const, comp_const])
    rwa [MapEdge.cls_fst, Category.comp_id, Category.comp_id] at h
  exact (key a a₀ a₁).trans (key b b₀ b₁).symm

end Extremal

section Universal

variable {C D K : SSet.{u}}

/-- The square in a family of triangles that is constant on the side at the time `0`. -/
theorem squareToTriangle_faces (σ : K ⊗ Δ[2] ⟶ C) :
    ι₀ ≫ (α_ K Δ[1] Δ[1]).hom ≫ (K ◁ squareToTriangle) ≫ σ =
        fst K Δ[1] ≫ ι₀ ≫ (K ◁ stdSimplex.δ 2) ≫ σ ∧
      ι₁ ≫ (α_ K Δ[1] Δ[1]).hom ≫ (K ◁ squareToTriangle) ≫ σ = (K ◁ stdSimplex.δ 0) ≫ σ ∧
      (ι₀ ▷ Δ[1]) ≫ (α_ K Δ[1] Δ[1]).hom ≫ (K ◁ squareToTriangle) ≫ σ =
        (K ◁ stdSimplex.δ 2) ≫ σ ∧
      (ι₁ ▷ Δ[1]) ≫ (α_ K Δ[1] Δ[1]).hom ≫ (K ◁ squareToTriangle) ≫ σ =
        (K ◁ stdSimplex.δ 1) ≫ σ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext m ⟨x, s⟩ <;>
    refine congrArg (σ.app m) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun l => ?_))
  · change (![![0, 1], ![0, 2]] : Fin 2 → Fin 2 → Fin 3) (stdSimplex.asOrderHom s l) 0 = 0
    generalize stdSimplex.asOrderHom s l = j
    fin_cases j <;> rfl
  · change (![![0, 1], ![0, 2]] : Fin 2 → Fin 2 → Fin 3) (stdSimplex.asOrderHom s l) 1 =
      (0 : Fin 3).succAbove (stdSimplex.asOrderHom s l)
    generalize stdSimplex.asOrderHom s l = j
    fin_cases j <;> rfl
  · change (![![0, 1], ![0, 2]] : Fin 2 → Fin 2 → Fin 3) 0 (stdSimplex.asOrderHom s l) =
      (2 : Fin 3).succAbove (stdSimplex.asOrderHom s l)
    generalize stdSimplex.asOrderHom s l = j
    fin_cases j <;> rfl
  · change (![![0, 1], ![0, 2]] : Fin 2 → Fin 2 → Fin 3) 1 (stdSimplex.asOrderHom s l) =
      (1 : Fin 3).succAbove (stdSimplex.asOrderHom s l)
    generalize stdSimplex.asOrderHom s l = j
    fin_cases j <;> rfl

/-- The square in a family of triangles that is constant on the side at the time `1`. -/
theorem collapseTopSide_faces (σ : K ⊗ Δ[2] ⟶ C) :
    ι₀ ≫ (α_ K Δ[1] Δ[1]).hom ≫ (K ◁ collapseTopSide) ≫ σ = (K ◁ stdSimplex.δ 2) ≫ σ ∧
      ι₁ ≫ (α_ K Δ[1] Δ[1]).hom ≫ (K ◁ collapseTopSide) ≫ σ =
        fst K Δ[1] ≫ ι₁ ≫ (K ◁ stdSimplex.δ 0) ≫ σ ∧
      (ι₀ ▷ Δ[1]) ≫ (α_ K Δ[1] Δ[1]).hom ≫ (K ◁ collapseTopSide) ≫ σ =
        (K ◁ stdSimplex.δ 1) ≫ σ ∧
      (ι₁ ▷ Δ[1]) ≫ (α_ K Δ[1] Δ[1]).hom ≫ (K ◁ collapseTopSide) ≫ σ =
        (K ◁ stdSimplex.δ 0) ≫ σ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext m ⟨x, s⟩ <;>
    refine congrArg (σ.app m) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun l => ?_))
  · exact (Fin.succAbove_last_apply _).symm
  · rfl
  · change (if stdSimplex.asOrderHom s l = 0 then (0 : Fin 2).castSucc else Fin.last 2) =
      (1 : Fin 3).succAbove (stdSimplex.asOrderHom s l)
    generalize stdSimplex.asOrderHom s l = j
    fin_cases j <;> rfl
  · change (if stdSimplex.asOrderHom s l = 0 then (1 : Fin 2).castSucc else Fin.last 2) =
      (0 : Fin 3).succAbove (stdSimplex.asOrderHom s l)
    generalize stdSimplex.asOrderHom s l = j
    fin_cases j <;> rfl

variable {D : SSet.{u}} [Quasicategory C] [Quasicategory D] {G : D ⟶ C} {c : C _⦋0⦌}
  {d : D _⦋0⦌} {e : Edge c (G.app _ d)} (he : IsUniversalArrow G e) {F : K ⟶ D} {F' : K ⟶ C}
  (hF : F ≫ G = F')

include he

/-- **Cones factor through universal arrows.** -/
theorem exists_cone_of_isUniversalArrow (a : K ⊗ Δ[1] ⟶ C) (a₀ : ι₀ ≫ a = SSet.const c)
    (a₁ : ι₁ ≫ a = F') :
    ∃ (b : K ⊗ Δ[1] ⟶ D) (b₀ : ι₀ ≫ b = SSet.const d) (b₁ : ι₁ ≫ b = F),
      constCls K e ≫ cls (b ≫ G) (by rw [reassoc_of% b₀, const_comp])
        (by rw [reassoc_of% b₁, hF]) = cls a a₀ a₁ := by
  subst hF
  obtain ⟨H, H₀, H₁, -⟩ :=
    (underObjects.isStronglyInitial_of_isUniversalArrow he).exists_contraction
  let f : K ⟶ underObjects G c := underObjects.mk F a a₀ a₁
  let g : K ⊗ Δ[1] ⟶ underObjects G c := f ▷ Δ[1] ≫ H
  have g₀ : ι₀ ≫ g = SSet.const (underObjects.ofEdge e) := by
    rw [ι₀_comp_assoc, H₀, comp_const]
  have g₁ : ι₁ ≫ g = f := by rw [ι₁_comp_assoc, H₁, Category.comp_id]
  have b₀ : ι₀ ≫ g ≫ underObjects.base G c = SSet.const d := by
    rw [reassoc_of% g₀, const_comp, underObjects.base_ofEdge]
  have b₁ : ι₁ ≫ g ≫ underObjects.base G c = F := by
    rw [reassoc_of% g₁, underObjects.mk_base]
  refine ⟨g ≫ underObjects.base G c, b₀, b₁, ?_⟩
  have key := MapEdge.cls_square (underObjects.homotopy g) (fst K Δ[1] ≫ SSet.const c) a
    (constEdge K e) ((g ≫ underObjects.base G c) ≫ G) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) a₀ a₁
    (ι₀_constEdge e) (ι₁_constEdge e)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G) b₀).trans (const_comp _ _)))
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ G) b₁))
    ((underObjects.homotopy_ends g).1.trans (comp_const _ _).symm)
    (by rw [← underObjects.homotopy_comp, g₁, underObjects.homotopy_mk])
    (by rw [← underObjects.homotopy_comp, g₀, underObjects.homotopy_const_ofEdge]; rfl)
    (underObjects.homotopy_ends g).2
  rw [MapEdge.cls_fst, Category.id_comp] at key
  exact key.symm

/-- The factorisation of a cone through a universal arrow is unique. -/
theorem cls_eq_of_isUniversalArrow {b b' : K ⊗ Δ[1] ⟶ D} (b₀ : ι₀ ≫ b = SSet.const d)
    (b₁ : ι₁ ≫ b = F) (b₀' : ι₀ ≫ b' = SSet.const d) (b₁' : ι₁ ≫ b' = F)
    (h : constCls K e ≫ cls (b ≫ G) (g := F') (by rw [reassoc_of% b₀, const_comp])
        (by rw [reassoc_of% b₁, hF]) =
      constCls K e ≫ cls (b' ≫ G) (by rw [reassoc_of% b₀', const_comp])
        (by rw [reassoc_of% b₁', hF])) : cls b b₀ b₁ = cls b' b₀' b₁' := by
  subst hF
  obtain ⟨a, a₀, a₁, ha⟩ := MapEdge.exists_cls_eq (constCls K e ≫ cls (b ≫ G) (g := F ≫ G)
    (by rw [reassoc_of% b₀, const_comp]) (by rw [reassoc_of% b₁]))
  have key : ∀ (x : K ⊗ Δ[1] ⟶ D) (x₀ : ι₀ ≫ x = SSet.const d) (x₁ : ι₁ ≫ x = F),
      constCls K e ≫ cls (x ≫ G) (by rw [reassoc_of% x₀, const_comp])
        (by rw [reassoc_of% x₁]) = cls a a₀ a₁ →
      ∃ g : K ⊗ Δ[1] ⟶ underObjects G c, ι₀ ≫ g = SSet.const (underObjects.ofEdge e) ∧
        ι₁ ≫ g = underObjects.mk F a a₀ a₁ ∧ g ≫ underObjects.base G c = x := by
    intro x x₀ x₁ hx
    obtain ⟨σ, h₂, h₀, h₁⟩ := (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 hx
    obtain ⟨f₀, f₁, f₂, f₃⟩ := squareToTriangle_faces σ
    refine ⟨underObjects.mk x _ (f₀.trans ?_) (f₁.trans h₀), underObjects.hom_ext ?_ ?_,
      underObjects.hom_ext ?_ ?_, underObjects.mk_base _ _ _ _⟩
    · rw [h₂, ι₀_constEdge, comp_const]
    · rw [Category.assoc, underObjects.mk_base, x₀, const_comp, underObjects.base_ofEdge]
    · rw [underObjects.homotopy_comp, underObjects.homotopy_mk, f₂, h₂,
        underObjects.homotopy_const_ofEdge]
      rfl
    · rw [Category.assoc, underObjects.mk_base, underObjects.mk_base, x₁]
    · rw [underObjects.homotopy_comp, underObjects.homotopy_mk, underObjects.homotopy_mk, f₃, h₁]
  obtain ⟨g, g₀, g₁, rfl⟩ := key b b₀ b₁ ha.symm
  obtain ⟨g', g₀', g₁', rfl⟩ := key b' b₀' b₁' (h.symm.trans ha.symm)
  have := underObjects.quasicategory G c
  have hg := cls_eq_of_isStronglyInitial
    (underObjects.isStronglyInitial_of_isUniversalArrow he) g₀ g₁ g₀' g₁'
  have hd : SSet.const (underObjects.ofEdge e) ≫ underObjects.base G c =
      (SSet.const d : K ⟶ D) := by rw [const_comp, underObjects.base_ofEdge]
  have := congrArg (MapEdge.postcompHom (underObjects.base G c) hd
    (underObjects.mk_base F a a₀ a₁)) hg
  rwa [MapEdge.postcompHom_cls, MapEdge.postcompHom_cls] at this

end Universal

section Limit

variable {C K M : SSet.{u}} {p : K ⟶ C}

/-- The cones of a constant family. -/
theorem coneSpaceCylinder_const (z : (coneSpace p) _⦋0⦌) :
    coneSpaceCylinder (SSet.const z : M ⟶ coneSpace p) = fst K M ▷ Δ[1] ≫ coneCylinder z := by
  have h : (SSet.const z : M ⟶ coneSpace p) =
      stdSimplex.isTerminalObj₀.from M ≫ SSet.yonedaEquiv.symm z := by
    rw [SSet.yonedaEquiv_symm_zero, comp_const]
  rw [h, coneSpaceCylinder_comp, coneCylinder, ← comp_whiskerRight_assoc]
  congr 2

/-- The faces of a family of cones along an interval. -/
theorem coneSpaceCylinder_faces (g : M ⊗ Δ[1] ⟶ coneSpace p) :
    ι₀ ≫ (α_ K M Δ[1]).hom ▷ Δ[1] ≫ coneSpaceCylinder g =
        snd K M ▷ Δ[1] ≫ g ≫ Limits.pullback.snd _ _ ∧
      ι₁ ≫ (α_ K M Δ[1]).hom ▷ Δ[1] ≫ coneSpaceCylinder g = fst (K ⊗ M) Δ[1] ≫ fst K M ≫ p ∧
      (ι₀ ▷ Δ[1]) ≫ (α_ K M Δ[1]).hom ▷ Δ[1] ≫ coneSpaceCylinder g =
        coneSpaceCylinder (ι₀ ≫ g) ∧
      (ι₁ ▷ Δ[1]) ≫ (α_ K M Δ[1]).hom ▷ Δ[1] ≫ coneSpaceCylinder g =
        coneSpaceCylinder (ι₁ ≫ g) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ι₀_comp_assoc, ι₀_coneSpaceCylinder]
    rfl
  · rw [ι₁_comp_assoc, ι₁_coneSpaceCylinder]
    rfl
  · rw [coneSpaceCylinder_comp, ← comp_whiskerRight_assoc]
    rfl
  · rw [coneSpaceCylinder_comp, ← comp_whiskerRight_assoc]
    rfl

variable [Quasicategory C] {h : K ⊗ Δ[1] ⟶ C} {x : C _⦋0⦌} {v : M ⟶ C} {v' p' : K ⊗ M ⟶ C}
  (hh : IsFinalCone h x) (h₀ : ι₀ ≫ h = SSet.const x) (h₁ : ι₁ ≫ h = p)
  (hv : snd K M ≫ v = v') (hp : fst K M ≫ p = p')

include hh

/-- **Families of cones factor through limits.** -/
theorem exists_family_of_isFinalCone (b : (K ⊗ M) ⊗ Δ[1] ⟶ C) (b₀ : ι₀ ≫ b = v')
    (b₁ : ι₁ ≫ b = p') :
    ∃ (g : M ⊗ Δ[1] ⟶ C) (g₀ : ι₀ ≫ g = v) (g₁ : ι₁ ≫ g = SSet.const x),
      cls (snd K M ▷ Δ[1] ≫ g) (f := v') (g := SSet.const x) (by rw [ι₀_comp_assoc, g₀, hv])
          (by rw [ι₁_comp_assoc, g₁, comp_const]) ≫
        cls (fst K M ▷ Δ[1] ≫ h) (by rw [ι₀_comp_assoc, h₀, comp_const])
          (by rw [ι₁_comp_assoc, h₁, hp]) = cls b b₀ b₁ := by
  subst hv hp
  obtain ⟨z, rfl, rfl⟩ := exists_coneCylinder_eq h x h₀ h₁
  obtain ⟨H, H₀, H₁, -⟩ := ((isStronglyFinal_iff_isFinalCone z).2 hh).exists_contraction
  obtain ⟨f, rfl, rfl⟩ := exists_coneSpaceCylinder_eq b v b₀ b₁
  let g : M ⊗ Δ[1] ⟶ coneSpace p := f ▷ Δ[1] ≫ H
  have g₀ : ι₀ ≫ g = f := by rw [ι₀_comp_assoc, H₀, Category.comp_id]
  have g₁ : ι₁ ≫ g = SSet.const z := by rw [ι₁_comp_assoc, H₁, comp_const]
  have e₀ : ι₀ ≫ g ≫ Limits.pullback.snd _ _ = f ≫ Limits.pullback.snd _ _ := by
    rw [reassoc_of% g₀]
  have e₁ : ι₁ ≫ g ≫ Limits.pullback.snd _ _ = SSet.const (coneApex z) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) g₁).trans (const_comp _ _))
  obtain ⟨f₀, f₁, f₂, f₃⟩ := coneSpaceCylinder_faces g
  refine ⟨_, e₀, e₁, ?_⟩
  have key := MapEdge.cls_square ((α_ K M Δ[1]).hom ▷ Δ[1] ≫ coneSpaceCylinder g)
    (snd K M ▷ Δ[1] ≫ g ≫ Limits.pullback.snd _ _) (fst K M ▷ Δ[1] ≫ coneCylinder z)
    (coneSpaceCylinder f) (fst (K ⊗ M) Δ[1] ≫ fst K M ≫ p) (by rw [ι₀_comp_assoc, e₀])
    (by rw [ι₁_comp_assoc, e₁, comp_const]) (by rw [ι₀_comp_assoc, h₀, comp_const])
    (by rw [ι₁_comp_assoc, h₁]) b₀ b₁ (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) f₀
    (by rw [f₃, g₁, coneSpaceCylinder_const]) (by rw [f₂, g₀]) f₁
  rwa [MapEdge.cls_fst, Category.comp_id] at key

/-- The factorisation of a family of cones through a limit is unique. -/
theorem cls_eq_of_isFinalCone {g g' : M ⊗ Δ[1] ⟶ C} (g₀ : ι₀ ≫ g = v)
    (g₁ : ι₁ ≫ g = SSet.const x) (g₀' : ι₀ ≫ g' = v) (g₁' : ι₁ ≫ g' = SSet.const x)
    (hg : cls (snd K M ▷ Δ[1] ≫ g) (f := v') (g := SSet.const x)
          (by rw [ι₀_comp_assoc, g₀, hv]) (by rw [ι₁_comp_assoc, g₁, comp_const]) ≫
        cls (fst K M ▷ Δ[1] ≫ h) (g := p') (by rw [ι₀_comp_assoc, h₀, comp_const])
          (by rw [ι₁_comp_assoc, h₁, hp]) =
      cls (snd K M ▷ Δ[1] ≫ g') (by rw [ι₀_comp_assoc, g₀', hv])
          (by rw [ι₁_comp_assoc, g₁', comp_const]) ≫
        cls (fst K M ▷ Δ[1] ≫ h) (by rw [ι₀_comp_assoc, h₀, comp_const])
          (by rw [ι₁_comp_assoc, h₁, hp])) : cls g g₀ g₁ = cls g' g₀' g₁' := by
  subst hv hp
  obtain ⟨z, rfl, rfl⟩ := exists_coneCylinder_eq h x h₀ h₁
  obtain ⟨b, b₀, b₁, hb⟩ := MapEdge.exists_cls_eq (cls (snd K M ▷ Δ[1] ≫ g) (f := snd K M ≫ v)
    (g := SSet.const (coneApex z)) (by rw [ι₀_comp_assoc, g₀])
    (by rw [ι₁_comp_assoc, g₁, comp_const]) ≫
      cls (fst K M ▷ Δ[1] ≫ coneCylinder z) (g := fst K M ≫ p)
        (by rw [ι₀_comp_assoc, h₀, comp_const]) (by rw [ι₁_comp_assoc, h₁]))
  obtain ⟨f, rfl, rfl⟩ := exists_coneSpaceCylinder_eq b v b₀ b₁
  have key : ∀ (a : M ⊗ Δ[1] ⟶ C) (a₀ : ι₀ ≫ a = f ≫ Limits.pullback.snd _ _)
      (a₁ : ι₁ ≫ a = SSet.const (coneApex z)),
      cls (snd K M ▷ Δ[1] ≫ a) (by rw [ι₀_comp_assoc, a₀])
          (by rw [ι₁_comp_assoc, a₁, comp_const]) ≫
        cls (fst K M ▷ Δ[1] ≫ coneCylinder z) (by rw [ι₀_comp_assoc, h₀, comp_const])
          (by rw [ι₁_comp_assoc, h₁]) = cls (coneSpaceCylinder f) b₀ b₁ →
      ∃ G : M ⊗ Δ[1] ⟶ coneSpace p, ι₀ ≫ G = f ∧ ι₁ ≫ G = SSet.const z ∧
        G ≫ Limits.pullback.snd _ _ = a := by
    intro a a₀ a₁ ha
    obtain ⟨σ, s₂, s₀, s₁⟩ := (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 ha
    obtain ⟨f₀, f₁, f₂, f₃⟩ := collapseTopSide_faces σ
    obtain ⟨G, hG, rfl⟩ := exists_coneSpaceCylinder_eq (p := p) ((α_ K M Δ[1]).inv ▷ Δ[1] ≫
      (α_ (K ⊗ M) Δ[1] Δ[1]).hom ≫ ((K ⊗ M) ◁ collapseTopSide) ≫ σ) a
      (by
        rw [ι₀_comp_assoc, f₀, s₂]
        rfl)
      (by
        rw [ι₁_comp_assoc, f₁, s₀, ι₁_comp_assoc, h₁]
        rfl)
    obtain ⟨-, -, e₂, e₃⟩ := coneSpaceCylinder_faces G
    rw [hG, hom_inv_whiskerRight_assoc] at e₂ e₃
    refine ⟨G, coneSpace_hom_ext (e₂.symm.trans (f₂.trans s₁)) ((Category.assoc _ _ _).trans a₀),
      coneSpace_hom_ext (e₃.symm.trans (f₃.trans (s₀.trans (coneSpaceCylinder_const z).symm)))
        ((Category.assoc _ _ _).trans (a₁.trans (const_comp _ _).symm)), rfl⟩
  obtain ⟨G, G₀, G₁, rfl⟩ := key g g₀ g₁ hb.symm
  obtain ⟨G', G₀', G₁', rfl⟩ := key g' g₀' g₁' (hg.symm.trans hb.symm)
  have := quasicategory_coneSpace p
  have := congrArg (MapEdge.postcompHom (Limits.pullback.snd _ _ : coneSpace p ⟶ C) rfl
    (const_comp z _)) (cls_eq_of_isStronglyFinal ((isStronglyFinal_iff_isFinalCone z).2 hh)
      G₀ G₁ G₀' G₁')
  rwa [MapEdge.postcompHom_cls, MapEdge.postcompHom_cls] at this

end Limit

end ComplementaryLemmas.CoaffineStack
