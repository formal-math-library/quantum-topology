/-
Two cuts of a step with the parts outside the slab joined to degenerate ones.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.CutMorphism
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.PointLeg

/-!
# A step cut on both sides of a slab

A step cut at the two ends of a slab gives two triangles with one common side, and the two outer
sides are joined by paths to degenerate arrows over paths of the empty slices.  The slices at the
cuts then lie on the legs of two bimodule categories, with all paths constant: the two triangles
are cut cells with one common side, whose outer sides are joined to degenerate arrows.

## Main results

* `FusionFieldTheory.Handles.exists_legLift`: the paths at a cut on the leg of a bimodule category.
* `FusionFieldTheory.Handles.exists_legsPath`: a path of arrows over paths of the legs.
* `FusionFieldTheory.Handles.exists_cutParts`: **the two cut cells.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace FusionFieldTheory.Handles

open HigherCat HigherCat.NUpleSimplicialSpace TensorCat

/-- The multi-index of one interval. -/
abbrev intervalIndex : Fin 1 → SimplexCategory :=
  (consFunctor 0).obj (⦋1⦌, zeroIndex 0)

/-- An end of the interval. -/
def intervalStart : zeroIndex 1 ⟶ intervalIndex :=
  fun _ => SimplexCategory.const _ _ 0

/-- The multi-index of one interval ends in objects. -/
theorem intervalStart_toZero : intervalStart ≫ toZero intervalIndex = 𝟙 (zeroIndex 1) :=
  hom_zeroIndex_ext _ _

/-- The degeneracy from the objects is that from the vertices. -/
theorem toZero_interval :
    toZero intervalIndex = (consFunctor 0).map ((SimplexCategory.σ (0 : Fin 1), 𝟙 (zeroIndex 0)) :
      ((⦋1⦌, zeroIndex 0) : SimplexCategory × (Fin 0 → SimplexCategory)) ⟶ (⦋0⦌, zeroIndex 0)) ≫
        toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)) :=
  hom_zeroIndex_ext _ _

/-- A degeneracy from the objects is one in the first direction. -/
theorem exists_σ_eq_toZero {L : NUpleSimplicialSpace.{0} 1}
    (a : (L.obj (op (zeroIndex 1))) _⦋0⦌) :
    ∃ c : (L.zeroSlice _⦋0⦌) _⦋0⦌, (L.map (toZero intervalIndex).op).app (op ⦋0⦌) a =
      (L.zeroSlice.σ 0).app (op ⦋0⦌) c := by
  refine ⟨(L.map (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op).app (op ⦋0⦌) a, ?_⟩
  rw [toZero_interval, op_comp, Functor.map_comp]
  rfl

/-- A pair of constant maps is the constant map at the pair. -/
theorem lift_const_const {K X Y : SSet.{0}} (x : X _⦋0⦌) (y : Y _⦋0⦌) :
    lift (SSet.const x) (SSet.const y) = (SSet.const ((x, y) : (X ⊗ Y) _⦋0⦌) : K ⟶ X ⊗ Y) :=
  rfl

variable {W : NUpleSimplicialSpace.{0} 2} {F G : (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
  (f : F ⟶ W.curry _⦋0⦌) (g : G ⟶ W.curry _⦋0⦌)

/-- **A path of arrows over paths of the legs.** An arrow joined to a degenerate one, over paths of
the legs ending at degenerate points, is a point of the arrows between the legs joined to a
degenerate one. -/
theorem exists_legsPath (Γ : Δ[1] ⟶ (W.curry _⦋1⦌).obj (op intervalIndex))
    (ρ : Δ[1] ⟶ F.obj (op intervalIndex)) (τ : Δ[1] ⟶ G.obj (op intervalIndex))
    (hρ : ρ ≫ f.app (op intervalIndex) =
      Γ ≫ (W.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op intervalIndex))
    (hτ : τ ≫ g.app (op intervalIndex) =
      Γ ≫ (W.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op intervalIndex))
    {q : ((W.curry _⦋1⦌).obj (op intervalIndex)) _⦋0⦌}
    (hq : intervalVertex 0 ≫ Γ = SSet.const q)
    {c : ((W.curry _⦋1⦌).obj (op (zeroIndex 1))) _⦋0⦌}
    (hc : intervalVertex 1 ≫ Γ =
      SSet.const (((W.curry _⦋1⦌).map (toZero intervalIndex).op).app (op ⦋0⦌) c))
    {a : (F.obj (op (zeroIndex 1))) _⦋0⦌}
    (ha : intervalVertex 1 ≫ ρ = SSet.const ((F.map (toZero intervalIndex).op).app (op ⦋0⦌) a))
    {b : (G.obj (op (zeroIndex 1))) _⦋0⦌}
    (hb : intervalVertex 1 ≫ τ = SSet.const ((G.map (toZero intervalIndex).op).app (op ⦋0⦌) b))
    {v : (F.obj (op intervalIndex)) _⦋0⦌} (hv : intervalVertex 0 ≫ ρ = SSet.const v)
    {w : (G.obj (op intervalIndex)) _⦋0⦌} (hw : intervalVertex 0 ≫ τ = SSet.const w)
    (h : (W.ends.app (op intervalIndex)).app (op ⦋0⦌) q =
      ((f ⊗ₘ g).app (op intervalIndex)).app (op ⦋0⦌) (v, w)) :
    ∃ γ : Δ[1] ⟶ (legsHom f g).zeroSlice _⦋1⦌,
      intervalVertex 0 ≫ γ = SSet.const (hoPullback.vertex (f := W.ends.app (op intervalIndex))
        (g := (f ⊗ₘ g).app (op intervalIndex)) q (v, w) h) ∧
      ∃ z, intervalVertex 1 ≫ γ = SSet.const (((legsHom f g).zeroSlice.σ 0).app (op ⦋0⦌) z) := by
  have hW : Γ ≫ W.ends.app (op intervalIndex) =
      lift ρ τ ≫ (f ⊗ₘ g).app (op intervalIndex) := by
    refine Eq.trans ?_ (lift_map _ _ _ _).symm
    rw [hρ, hτ]
    exact comp_lift _ _ _
  let m := (toZero intervalIndex).op
  let s := intervalStart.op
  have hm : m ≫ s = 𝟙 (op (zeroIndex 1)) := by
    rw [← op_comp, intervalStart_toZero, op_id]
  have hcab : (W.ends.app (op (zeroIndex 1))).app (op ⦋0⦌) c =
      ((f ⊗ₘ g).app (op (zeroIndex 1))).app (op ⦋0⦌) (a, b) := by
    have hab : intervalVertex 1 ≫ lift ρ τ = SSet.const (((F ⊗ G).map m).app (op ⦋0⦌) (a, b)) :=
      (comp_lift _ _ _).trans ((congrArg₂ lift ha hb).trans (lift_const_const _ _))
    have h2 := congrArg SSet.yonedaEquiv ((SSet.const_comp _ _).symm.trans
      ((congrArg (· ≫ W.ends.app (op intervalIndex)) hc).symm.trans ((Category.assoc _ _ _).trans
        ((congrArg (intervalVertex 1 ≫ ·) hW).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) hab).trans (SSet.const_comp _ _)))))))
    have h1 := (SSet.yonedaEquiv_const _).symm.trans (h2.trans (SSet.yonedaEquiv_const _))
    have key : ∀ {U V : (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} (t : U ⟶ V)
        (x : (U.obj (op (zeroIndex 1))) _⦋0⦌), (V.map s).app (op ⦋0⦌)
          ((t.app (op intervalIndex)).app (op ⦋0⦌) ((U.map m).app (op ⦋0⦌) x)) =
          (t.app (op (zeroIndex 1))).app (op ⦋0⦌) x := by
      intro U V t x
      refine Eq.trans (congrArg (fun k => k.app (op ⦋0⦌) x)
        (show U.map m ≫ t.app (op intervalIndex) ≫ V.map s = t.app (op (zeroIndex 1)) by
          rw [← t.naturality s, ← Category.assoc, ← U.map_comp, hm, U.map_id, Category.id_comp]))
        rfl
    refine (key W.ends c).symm.trans (Eq.trans ?_ (key (f ⊗ₘ g) ((a, b) : ((F ⊗ G).obj _) _⦋0⦌)))
    exact congrArg (((W.curry _⦋0⦌ ⊗ W.curry _⦋0⦌).map s).app (op ⦋0⦌)) h1
  refine ⟨hoPullback.lift hW, ?_, ?_⟩
  · refine SSet.yonedaEquiv.injective (Eq.trans ?_ (SSet.yonedaEquiv_const _).symm)
    unfold hoPullback.vertex
    refine congrArg SSet.yonedaEquiv ((hoPullback.comp_lift _ _).trans
      (hoPullback.lift_congr _ hq ?_))
    exact (comp_lift _ _ _).trans ((congrArg₂ lift hv hw).trans (lift_const_const _ _))
  · obtain ⟨z, hz⟩ := exists_σ_eq_toZero (L := legsHom f g) (hoPullback.vertex
      (f := W.ends.app (op (zeroIndex 1))) (g := (f ⊗ₘ g).app (op (zeroIndex 1))) c (a, b) hcab)
    refine ⟨z, Eq.trans ?_ (congrArg SSet.const hz)⟩
    have e := hoPullbackFunctor.map_app_vertex (f := W.ends) (g := f ⊗ₘ g) m c
      ((a, b) : ((F ⊗ G).obj _) _⦋0⦌) hcab (x' := ((W.curry _⦋1⦌).map m).app (op ⦋0⦌) c)
      (y' := ((F ⊗ G).map m).app (op ⦋0⦌) (a, b)) rfl rfl
      ((congrArg (fun t => t.app (op ⦋0⦌) c) (W.ends.naturality m)).trans
        ((congrArg (((W.curry _⦋0⦌ ⊗ W.curry _⦋0⦌).map m).app (op ⦋0⦌)) hcab).trans
          (congrArg (fun t => t.app (op ⦋0⦌) (a, b)) ((f ⊗ₘ g).naturality m)).symm))
    refine SSet.yonedaEquiv.injective (Eq.trans ?_ ((SSet.yonedaEquiv_const _).trans e).symm)
    unfold hoPullback.vertex
    refine congrArg SSet.yonedaEquiv ((hoPullback.comp_lift _ _).trans
      (hoPullback.lift_congr _ hc ?_))
    exact (comp_lift _ _ _).trans ((congrArg₂ lift ha hb).trans (lift_const_const _ _))

/-- The end of a path is the value at the last vertex of its edge. -/
theorem δ_yonedaEquiv {X : SSet.{0}} (γ : Δ[1] ⟶ X) {x : X _⦋0⦌} (j i : Fin 2) (hij : j ≠ i)
    (h : intervalVertex j ≫ γ = SSet.const x) : X.δ i (SSet.yonedaEquiv γ) = x := by
  rw [← SSet.stdSimplex.yonedaEquiv_δ_comp]
  refine (congrArg SSet.yonedaEquiv ?_).trans (SSet.yonedaEquiv_const x)
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (j = 0 ∧ i = 1) ∨ (j = 1 ∧ i = 0) := by omega
  · rw [SSet.stdSimplex.δ_one_eq_const]
    exact h
  · rw [SSet.stdSimplex.δ_zero_eq_const]
    exact h

/-- An edge is a path between its vertices. -/
theorem intervalVertex_comp_symm {X : SSet.{0}} (ρ : X _⦋1⦌) (j i : Fin 2) (hij : j ≠ i) :
    intervalVertex j ≫ SSet.yonedaEquiv.symm ρ = SSet.const (X.δ i ρ) := by
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (j = 0 ∧ i = 1) ∨ (j = 1 ∧ i = 0) := by omega
  · rw [intervalVertex, ← SSet.stdSimplex.δ_one_eq_const, SSet.stdSimplex.δ_comp_yonedaEquiv_symm,
      SSet.yonedaEquiv_symm_zero]
  · rw [intervalVertex, ← SSet.stdSimplex.δ_zero_eq_const,
      SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]

variable {k : Type} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) {C D : FinTensorCat.{0, 0, 1} k}
  (Φ : oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D) ⟶ W) (hΦ : ∀ K, IsWeakEquivalence (Φ.app K))
  (kW : ∀ K, SSet.KanComplex (W.obj K))

include hΦ kW in
/-- **The paths at a cut on the leg of a bimodule category.** A path of slices to a degenerate one
is under a path of the leg of some bimodule category. -/
theorem exists_legLift (γ : Δ[1] ⟶ (W.curry _⦋0⦌).obj (op intervalIndex))
    (c : (W.zeroSlice _⦋0⦌) _⦋0⦌)
    (hγ : intervalVertex 1 ≫ γ =
      SSet.const (((W.curry _⦋0⦌).map (toZero intervalIndex).op).app (op ⦋0⦌) c)) :
    ∃ (Q : FinBimodCat k C D)
      (ρ : Δ[1] ⟶ (pointLeg W (objMap Φ (P.one Q))).obj (op intervalIndex))
      (b : ((pointLeg W (objMap Φ (P.one Q))).obj (op (zeroIndex 1))) _⦋0⦌),
      ρ ≫ (pointLegProj W (objMap Φ (P.one Q))).app (op intervalIndex) = γ ∧
      intervalVertex 1 ≫ ρ = SSet.const
        (((pointLeg W (objMap Φ (P.one Q))).map (toZero intervalIndex).op).app (op ⦋0⦌) b) := by
  have := isIso_objLevel W
  let o : W.Obj := (inv (objLevel W)).app (op ⦋0⦌) c
  have ho : W.objZero o = c := congrArg (fun t => t.app (op ⦋0⦌) c) (IsIso.inv_hom_id (objLevel W))
  obtain ⟨Q, hQ⟩ := exists_one_component P Φ hΦ o
  let z := objMap Φ (P.one Q)
  obtain ⟨b, hb⟩ := exists_pointLeg_of_π₀_mk_eq W z kW o hQ
  obtain ⟨e, he₀, he⟩ := exists_path_pointLeg W z kW (op intervalIndex) (SSet.yonedaEquiv γ)
    (((pointLeg W z).map (toZero intervalIndex).op).app (op ⦋0⦌) b) (by
      refine (δ_yonedaEquiv γ 1 0 (by decide) hγ).trans ?_
      refine Eq.trans ?_ (congrArg (fun t => t.app (op ⦋0⦌) b)
        ((pointLegProj W z).naturality (toZero intervalIndex).op)).symm
      exact congrArg (((W.curry _⦋0⦌).map (toZero intervalIndex).op).app (op ⦋0⦌))
        (ho.symm.trans hb.symm))
  refine ⟨Q, SSet.yonedaEquiv.symm e, b, ?_, ?_⟩
  · refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans ?_)
    rw [Equiv.apply_symm_apply]
    exact he
  · exact (intervalVertex_comp_symm e 1 0 (by decide)).trans (congrArg SSet.const he₀)

/-- The ends of a structure map of arrows are those of the ends. -/
theorem map_comp_map (c : ((W.curry _⦋1⦌).obj (op (zeroIndex 1))) _⦋0⦌) (j : Fin 2) :
    ((W.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op intervalIndex)).app (op ⦋0⦌)
        (((W.curry _⦋1⦌).map (toZero intervalIndex).op).app (op ⦋0⦌) c) =
      ((W.curry _⦋0⦌).map (toZero intervalIndex).op).app (op ⦋0⦌)
        (((W.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op (zeroIndex 1))).app
          (op ⦋0⦌) c) :=
  congrArg (fun t => t.app (op ⦋0⦌) c)
    ((W.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).naturality (toZero intervalIndex).op)

/-- On a leg that determines its points a path to a degenerate slice ends at a degenerate point. -/
theorem exists_degenerate_end {f : F ⟶ W.curry _⦋0⦌}
    (hf : Function.Injective ((f.app (op intervalIndex)).app (op ⦋0⦌)))
    (ρ : Δ[1] ⟶ F.obj (op intervalIndex)) (c : ((W.curry _⦋0⦌).obj (op (zeroIndex 1))) _⦋0⦌)
    (h : intervalVertex 1 ≫ ρ ≫ f.app (op intervalIndex) =
      SSet.const (((W.curry _⦋0⦌).map (toZero intervalIndex).op).app (op ⦋0⦌) c)) :
    ∃ a, intervalVertex 1 ≫ ρ = SSet.const ((F.map (toZero intervalIndex).op).app (op ⦋0⦌) a) := by
  let m := (toZero intervalIndex).op
  let s := intervalStart.op
  have hm : m ≫ s = 𝟙 (op (zeroIndex 1)) := by
    rw [← op_comp, intervalStart_toZero, op_id]
  obtain ⟨x, hx⟩ : ∃ x, intervalVertex 1 ≫ ρ = SSet.const x :=
    ⟨SSet.yonedaEquiv (intervalVertex 1 ≫ ρ),
      SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _).symm⟩
  have hfx : (f.app (op intervalIndex)).app (op ⦋0⦌) x =
      ((W.curry _⦋0⦌).map m).app (op ⦋0⦌) c :=
    (SSet.yonedaEquiv_const _).symm.trans ((congrArg SSet.yonedaEquiv
      ((SSet.const_comp _ _).symm.trans ((congrArg (· ≫ _) hx).symm.trans
        ((Category.assoc _ _ _).trans h)))).trans (SSet.yonedaEquiv_const _))
  refine ⟨(F.map s).app (op ⦋0⦌) x, hx.trans (congrArg SSet.const (hf ?_))⟩
  have h1 : ((W.curry _⦋0⦌).map s).app (op ⦋0⦌)
      (((W.curry _⦋0⦌).map m).app (op ⦋0⦌) c) = c := by
    refine congrArg (fun t => t.app (op ⦋0⦌) c)
      (show (W.curry _⦋0⦌).map m ≫ (W.curry _⦋0⦌).map s = 𝟙 _ by
        rw [← (W.curry _⦋0⦌).map_comp, hm, (W.curry _⦋0⦌).map_id])
  refine hfx.trans (Eq.trans ?_ (congrArg (fun t => t.app (op ⦋0⦌)
    ((F.map s).app (op ⦋0⦌) x)) (f.naturality m)).symm)
  refine congrArg (((W.curry _⦋0⦌).map m).app (op ⦋0⦌)) (h1.symm.trans ?_)
  exact ((congrArg (((W.curry _⦋0⦌).map s).app (op ⦋0⦌)) hfx).symm).trans
    (congrArg (fun t => t.app (op ⦋0⦌) x) (f.naturality s)).symm

include hΦ kW in
/-- **The two cut cells.** The triangles of a step cut at both ends of a slab have their slices on
the empty leg and on the legs of two bimodule categories, with constant paths, have a common side
and have outer sides joined to degenerate arrows. -/
theorem exists_cutParts {f : F ⟶ W.curry _⦋0⦌}
    (hf : Function.Injective ((f.app (op intervalIndex)).app (op ⦋0⦌)))
    (T₁ T₂ : ((W.curry _⦋2⦌).obj (op intervalIndex)) _⦋0⦌)
    (hT : ((W.curry.δ 0).app (op intervalIndex)).app (op ⦋0⦌) T₁ =
      ((W.curry.δ 1).app (op intervalIndex)).app (op ⦋0⦌) T₂)
    (Γ₁ Γ₃ : Δ[1] ⟶ (W.curry _⦋1⦌).obj (op intervalIndex))
    (hΓ₁ : intervalVertex 0 ≫ Γ₁ =
      SSet.const (((W.curry.δ 2).app (op intervalIndex)).app (op ⦋0⦌) T₁))
    (hΓ₃ : intervalVertex 0 ≫ Γ₃ =
      SSet.const (((W.curry.δ 0).app (op intervalIndex)).app (op ⦋0⦌) T₂))
    (c₁ c₃ : ((W.curry _⦋1⦌).obj (op (zeroIndex 1))) _⦋0⦌)
    (hc₁ : intervalVertex 1 ≫ Γ₁ =
      SSet.const (((W.curry _⦋1⦌).map (toZero intervalIndex).op).app (op ⦋0⦌) c₁))
    (hc₃ : intervalVertex 1 ≫ Γ₃ =
      SSet.const (((W.curry _⦋1⦌).map (toZero intervalIndex).op).app (op ⦋0⦌) c₃))
    (ρ₀ ρ₃ : Δ[1] ⟶ F.obj (op intervalIndex))
    (hρ₀ : ρ₀ ≫ f.app (op intervalIndex) =
      Γ₁ ≫ (W.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op intervalIndex))
    (hρ₃ : ρ₃ ≫ f.app (op intervalIndex) =
      Γ₃ ≫ (W.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op intervalIndex)) :
    ∃ (Q₁ Q₂ : FinBimodCat k C D)
      (v z : (F.obj (op intervalIndex)) _⦋0⦌)
      (w₁ : ((pointLeg W (objMap Φ (P.one Q₁))).obj (op intervalIndex)) _⦋0⦌)
      (w₂ : ((pointLeg W (objMap Φ (P.one Q₂))).obj (op intervalIndex)) _⦋0⦌)
      (hX : ((triangleCorners W).app (op intervalIndex)).app (op ⦋0⦌) T₁ =
        ((f ⊗ₘ (pointLegProj W (objMap Φ (P.one Q₁)) ⊗ₘ f)).app (op intervalIndex)).app (op ⦋0⦌)
          (v, (w₁, z)))
      (hY : ((triangleCorners W).app (op intervalIndex)).app (op ⦋0⦌) T₂ =
        ((pointLegProj W (objMap Φ (P.one Q₁)) ⊗ₘ
          (pointLegProj W (objMap Φ (P.one Q₂)) ⊗ₘ f)).app (op intervalIndex)).app (op ⦋0⦌)
          (w₁, (w₂, z))),
      ((legsSecond f (pointLegProj W (objMap Φ (P.one Q₁))) f).app (op intervalIndex)).app
          (op ⦋0⦌) (hoPullback.vertex (f := (triangleCorners W).app (op intervalIndex))
            (g := (f ⊗ₘ (pointLegProj W (objMap Φ (P.one Q₁)) ⊗ₘ f)).app (op intervalIndex))
            T₁ (v, (w₁, z)) hX) =
        ((legsComposite (pointLegProj W (objMap Φ (P.one Q₁)))
          (pointLegProj W (objMap Φ (P.one Q₂))) f).app (op intervalIndex)).app (op ⦋0⦌)
          (hoPullback.vertex (f := (triangleCorners W).app (op intervalIndex))
            (g := (pointLegProj W (objMap Φ (P.one Q₁)) ⊗ₘ
              (pointLegProj W (objMap Φ (P.one Q₂)) ⊗ₘ f)).app (op intervalIndex))
            T₂ (w₁, (w₂, z)) hY) ∧
      (∃ γ : Δ[1] ⟶ (legsHom f (pointLegProj W (objMap Φ (P.one Q₁)))).zeroSlice _⦋1⦌,
        intervalVertex 0 ≫ γ = SSet.const
          (((legsFirst f (pointLegProj W (objMap Φ (P.one Q₁))) f).app (op intervalIndex)).app
            (op ⦋0⦌) (hoPullback.vertex (f := (triangleCorners W).app (op intervalIndex))
              (g := (f ⊗ₘ (pointLegProj W (objMap Φ (P.one Q₁)) ⊗ₘ f)).app (op intervalIndex))
              T₁ (v, (w₁, z)) hX)) ∧
        ∃ c, intervalVertex 1 ≫ γ = SSet.const
          (((legsHom f (pointLegProj W (objMap Φ (P.one Q₁)))).zeroSlice.σ 0).app (op ⦋0⦌) c)) ∧
      ∃ γ : Δ[1] ⟶ (legsHom (pointLegProj W (objMap Φ (P.one Q₂))) f).zeroSlice _⦋1⦌,
        intervalVertex 0 ≫ γ = SSet.const
          (((legsSecond (pointLegProj W (objMap Φ (P.one Q₁)))
            (pointLegProj W (objMap Φ (P.one Q₂))) f).app (op intervalIndex)).app (op ⦋0⦌)
            (hoPullback.vertex (f := (triangleCorners W).app (op intervalIndex))
              (g := (pointLegProj W (objMap Φ (P.one Q₁)) ⊗ₘ
                (pointLegProj W (objMap Φ (P.one Q₂)) ⊗ₘ f)).app (op intervalIndex))
              T₂ (w₁, (w₂, z)) hY)) ∧
        ∃ c, intervalVertex 1 ≫ γ = SSet.const
          (((legsHom (pointLegProj W (objMap Φ (P.one Q₂))) f).zeroSlice.σ 0).app (op ⦋0⦌) c) := by
  let K := op intervalIndex
  let d : Fin 2 → ((W.curry _⦋1⦌).obj K ⟶ (W.curry _⦋0⦌).obj K) := fun j =>
    (W.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app K
  have hend : ∀ {Γ : Δ[1] ⟶ (W.curry _⦋1⦌).obj K}
      {c : ((W.curry _⦋1⦌).obj (op (zeroIndex 1))) _⦋0⦌}
      (_ : intervalVertex 1 ≫ Γ =
        SSet.const (((W.curry _⦋1⦌).map (toZero intervalIndex).op).app (op ⦋0⦌) c)) (j : Fin 2),
      intervalVertex 1 ≫ Γ ≫ d j = SSet.const
        (((W.curry _⦋0⦌).map (toZero intervalIndex).op).app (op ⦋0⦌)
          (((W.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op (zeroIndex 1))).app
            (op ⦋0⦌) c)) := fun hc j =>
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ d j) hc).trans
      ((SSet.const_comp _ _).trans (congrArg SSet.const (map_comp_map _ j))))
  -- the four paths
  obtain ⟨Q₁, τ₁, b₁, hτ₁, hb₁⟩ := exists_legLift P Φ hΦ kW (Γ₁ ≫ d 1) _ (hend hc₁ 1)
  obtain ⟨Q₂, τ₂, b₂, hτ₂, hb₂⟩ := exists_legLift P Φ hΦ kW (Γ₃ ≫ d 0) _ (hend hc₃ 0)
  obtain ⟨a₀, ha₀⟩ := exists_degenerate_end hf ρ₀ _ (by rw [hρ₀]; exact hend hc₁ 0)
  obtain ⟨a₃, ha₃⟩ := exists_degenerate_end hf ρ₃ _ (by rw [hρ₃]; exact hend hc₃ 1)
  have hst : ∀ {Y : SSet.{0}} (ρ : Δ[1] ⟶ Y),
      intervalVertex 0 ≫ ρ = SSet.const (SSet.yonedaEquiv (intervalVertex 0 ≫ ρ)) := fun ρ =>
    SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _).symm
  let g₁ := pointLegProj W (objMap Φ (P.one Q₁))
  let g₂ := pointLegProj W (objMap Φ (P.one Q₂))
  -- a vertex of a side is the point of the leg at the start of its path
  have hpt : ∀ {L : (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} (l : L ⟶ W.curry _⦋0⦌)
      (Γ : Δ[1] ⟶ (W.curry _⦋1⦌).obj K) {q : ((W.curry _⦋1⦌).obj K) _⦋0⦌}
      (_ : intervalVertex 0 ≫ Γ = SSet.const q) (ρ : Δ[1] ⟶ L.obj K) (j : Fin 2)
      (_ : ρ ≫ l.app K = Γ ≫ d j),
      (d j).app (op ⦋0⦌) q =
        (l.app K).app (op ⦋0⦌) (SSet.yonedaEquiv (intervalVertex 0 ≫ ρ)) := by
    intro L l Γ q hq ρ j hρ
    have e : intervalVertex 0 ≫ Γ ≫ d j = SSet.const ((d j).app (op ⦋0⦌) q) :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ d j) hq).trans (SSet.const_comp _ _))
    rw [← hρ, ← Category.assoc, hst ρ, SSet.const_comp] at e
    exact ((SSet.yonedaEquiv_const _).symm.trans
      ((congrArg SSet.yonedaEquiv e).trans (SSet.yonedaEquiv_const _))).symm
  have p₀ := hpt f Γ₁ hΓ₁ ρ₀ 0 hρ₀
  have p₁ := hpt g₁ Γ₁ hΓ₁ τ₁ 1 hτ₁
  have p₂ := hpt g₂ Γ₃ hΓ₃ τ₂ 0 hτ₂
  have p₃ := hpt f Γ₃ hΓ₃ ρ₃ 1 hρ₃
  -- the vertices of the triangles
  have hv : ∀ (t : ((W.curry _⦋2⦌).obj K) _⦋0⦌) (i : Fin 3) (j : Fin 2) (l : Fin 3),
      SimplexCategory.const ⦋0⦌ ⦋2⦌ l =
        SimplexCategory.const ⦋0⦌ ⦋1⦌ j ≫ SimplexCategory.δ i →
      ((W.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ l).op).app K).app (op ⦋0⦌) t =
        (d j).app (op ⦋0⦌) (((W.curry.δ i).app K).app (op ⦋0⦌) t) := fun t i j l h =>
    vertex_face t h
  have hz₁ := (hv T₁ 0 1 2 (by decide)).trans ((congrArg ((d 1).app (op ⦋0⦌)) hT).trans
    ((hv T₂ 1 1 2 (by decide)).symm.trans ((hv T₂ 0 1 2 (by decide)).trans p₃)))
  have hw₁ := (hv T₂ 1 0 0 (by decide)).trans ((congrArg ((d 0).app (op ⦋0⦌)) hT).symm.trans
    ((hv T₁ 0 0 1 (by decide)).symm.trans ((hv T₁ 2 1 1 (by decide)).trans p₁)))
  have hX : ((triangleCorners W).app K).app (op ⦋0⦌) T₁ =
      ((f ⊗ₘ (g₁ ⊗ₘ f)).app K).app (op ⦋0⦌) (SSet.yonedaEquiv (intervalVertex 0 ≫ ρ₀),
        (SSet.yonedaEquiv (intervalVertex 0 ≫ τ₁), SSet.yonedaEquiv (intervalVertex 0 ≫ ρ₃))) :=
    Prod.ext ((hv T₁ 2 0 0 (by decide)).trans p₀)
      (Prod.ext ((hv T₁ 2 1 1 (by decide)).trans p₁) hz₁)
  have hY : ((triangleCorners W).app K).app (op ⦋0⦌) T₂ =
      ((g₁ ⊗ₘ (g₂ ⊗ₘ f)).app K).app (op ⦋0⦌) (SSet.yonedaEquiv (intervalVertex 0 ≫ τ₁),
        (SSet.yonedaEquiv (intervalVertex 0 ≫ τ₂), SSet.yonedaEquiv (intervalVertex 0 ≫ ρ₃))) :=
    Prod.ext hw₁ (Prod.ext ((hv T₂ 0 0 1 (by decide)).trans p₂)
      ((hv T₂ 0 1 2 (by decide)).trans p₃))
  refine ⟨Q₁, Q₂, _, _, _, _, hX, hY, ?_, ?_, ?_⟩
  · have h₁ : (W.ends.app K).app (op ⦋0⦌) (((W.curry.δ 0).app K).app (op ⦋0⦌) T₁) =
        ((g₁ ⊗ₘ f).app K).app (op ⦋0⦌) (SSet.yonedaEquiv (intervalVertex 0 ≫ τ₁),
          SSet.yonedaEquiv (intervalVertex 0 ≫ ρ₃)) :=
      Prod.ext ((hv T₁ 0 0 1 (by decide)).symm.trans ((hv T₁ 2 1 1 (by decide)).trans p₁))
        ((hv T₁ 0 1 2 (by decide)).symm.trans hz₁)
    refine (legsSecond_vertex f g₁ f intervalIndex T₁ _ _ _ hX h₁).trans (Eq.trans ?_
      (legsComposite_vertex g₁ g₂ f intervalIndex T₂ _ _ _ hY (hT ▸ h₁)).symm)
    exact hoPullback.vertex_congr _ hT rfl
  · obtain ⟨γ, hγ, c, hc⟩ := exists_legsPath f g₁ Γ₁ ρ₀ τ₁ hρ₀ hτ₁ hΓ₁ hc₁ ha₀ hb₁ (hst ρ₀)
      (hst τ₁) (Prod.ext p₀ p₁)
    exact ⟨γ, hγ.trans (congrArg SSet.const
      (legsFirst_vertex f g₁ f intervalIndex T₁ _ _ _ hX (Prod.ext p₀ p₁)).symm), c, hc⟩
  · obtain ⟨γ, hγ, c, hc⟩ := exists_legsPath g₂ f Γ₃ τ₂ ρ₃ hτ₂ hρ₃ hΓ₃ hc₃ hb₂ ha₃ (hst τ₂)
      (hst ρ₃) (Prod.ext p₂ p₃)
    exact ⟨γ, hγ.trans (congrArg SSet.const
      (legsSecond_vertex g₁ g₂ f intervalIndex T₂ _ _ _ hY (Prod.ext p₂ p₃)).symm), c, hc⟩

end FusionFieldTheory.Handles
