import Canon.DerivedGeometry.SmoothPoints
import Canon.Lemmas.DerivedGeometry.SmoothPointsAux
import Canon.Lemmas.InfinityCat.AltSliceQuasicategory
import Canon.Lemmas.InfinityCat.ColimitHigher
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial

/-!
# Initial points are smooth

The base changes of the affine of an initial point are identities, so the point is smooth; an
identity edge at a smooth point is one of the affines smooth over the prestack.

## Main results

* `DerivedGeometry.Prestack.isSmoothPoint_of_isHomInitial`.
* `DerivedGeometry.Prestack.mem_smoothPoints_of_isSmoothPoint`,
  `DerivedGeometry.Prestack.isSmoothPoint_of_mem_smoothPoints`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

namespace DerivedGeometry

open animatedAlgebras

variable {k : Type u} [CommRing k]

/-- If the animated algebras form an infinity-category, an initial point is smooth: its base
changes are identities. -/
theorem Prestack.isSmoothPoint_of_isHomInitial [Quasicategory (animatedAlgebras k)]
    (Y : Prestack k) [Quasicategory Y.points]
    {a : Y.points _⦋0⦌} (ha : IsHomInitial Y.points a) : Prestack.IsSmoothPoint Y a := by
  have hf := HomInitial.trivialFibrations_forget ha
  have hq : leftFibrations Y.proj := by
    cases Y
    assumption
  refine ⟨inferInstance, hq, ?_, fun y => ?_⟩
  · have key {A C : SSet.{u + 1}} (i : A ⟶ C) (hi : Mono i) (h : HasLiftingProperty i Y.proj) :
        HasLiftingProperty i
          (altSlice.forget (SSet.const a : (Δ[0] : SSet.{u + 1}) ⟶ Y.points) ≫ Y.proj) := by
      have := hf i hi
      infer_instance
    intro _ _ i hi
    refine key i ?_ (hq i hi)
    cases hi
    infer_instance
  let B := Y.points
  let f := altSlice.forget (SSet.const a : (Δ[0] : SSet.{u + 1}) ⟶ B)
  let e := altSlice.coconeVertexOf (p := (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ B)) (SSet.const y) y
    (comp_const _ _) (comp_const _ _)
  have hlift : ∀ (n : ℕ) (s : (∂Δ[n] : SSet.{u + 1}) ⟶ altSlice (SSet.const a : Δ[0] ⟶ B))
      (w : Δ[n] ⟶ B), s ≫ f = ∂Δ[n].ι ≫ w →
        ∃ r : Δ[n] ⟶ altSlice (SSet.const a : Δ[0] ⟶ B), ∂Δ[n].ι ≫ r = s ∧ r ≫ f = w := by
    intro n s w hw
    have := hf ∂Δ[n].ι (inferInstanceAs (Mono ∂Δ[n].ι))
    exact ⟨(CommSq.mk hw).lift, CommSq.fac_left _, CommSq.fac_right _⟩
  let a₀ := altSlice.coconeVertexOf (p := (SSet.const a : (Δ[0] : SSet.{u + 1}) ⟶ B))
    (SSet.const a) a (comp_const _ _) (comp_const _ _)
  obtain ⟨r, -, hr⟩ := hlift 0 (∂Δ[0].ι ≫ SSet.const a₀)
    (SSet.const ((altSlice.forget _).app _ e)) (by ext)
  refine ⟨⟨(yonedaEquiv r, e), ?_⟩, fun n σ hσ => ?_, ?_⟩
  · change f.app _ (yonedaEquiv r) = _
    rw [← SSet.yonedaEquiv_comp, hr]
    exact SSet.yonedaEquiv_const _
  · let P := pointFibreProduct f y
    obtain ⟨τ, hτ⟩ := HomInitial.isStronglyInitial_identity y n (σ ≫ P.ι ≫ snd _ _)
      (congrArg (fun c : (P : SSet.{u + 1}) _⦋0⦌ => c.1.2) hσ)
    obtain ⟨ρ, hρ, hρ'⟩ := hlift (n + 1) (σ ≫ P.ι ≫ fst _ _) (τ ≫ altSlice.forget _) (by
      rw [← Category.assoc ∂Δ[n + 1].ι, hτ]
      ext d x
      exact (σ.app d x).2)
    refine ⟨yonedaEquiv.symm ⟨(yonedaEquiv ρ, yonedaEquiv τ), ?_⟩, ?_⟩
    · change f.app _ (yonedaEquiv ρ) = (altSlice.forget _).app _ (yonedaEquiv τ)
      rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, hρ']
    · ext d b
      refine Subtype.ext (Prod.ext ?_ ?_)
      · exact (congrFun (congrArg (fun φ : Δ[n + 1] ⟶ _ => (φ.app d : _ → _))
          (yonedaEquiv.symm_apply_apply ρ)) (b.1 : Δ[n + 1].obj d)).trans
            (congrFun (congrArg (fun φ : (∂Δ[n + 1] : SSet.{u + 1}) ⟶ _ => (φ.app d : _ → _)) hρ) b)
      · exact (congrFun (congrArg (fun φ : Δ[n + 1] ⟶ _ => (φ.app d : _ → _))
          (yonedaEquiv.symm_apply_apply τ)) (b.1 : Δ[n + 1].obj d)).trans
            (congrFun (congrArg (fun φ : (∂Δ[n + 1] : SSet.{u + 1}) ⟶ _ => (φ.app d : _ → _)) hτ) b)
  · have hd : yonedaEquiv (lift (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0))
        (SSet.const (stdSimplex.obj₀Equiv.symm 0))) (𝟙 _) ≫ e.1.1) = B.σ 0 y := by
      change yonedaEquiv (lift (lift (SSet.const _) (SSet.const _)) (𝟙 _) ≫ (fst _ _ ▷ Δ[1]) ≫
        SSet.const y) = _
      rw [comp_const, comp_const]
      exact congrArg (fun φ => B.map φ y) (congrArg Quiver.Hom.op (Subsingleton.elim _ _))
    show IsSmooth (Y.proj.app _ (pointFibreProduct.edge _))
    rw [show pointFibreProduct.edge (f := f) (y := y) ⟨(yonedaEquiv r, e), _⟩ = B.σ 0 y from hd,
      show Y.proj.app _ (B.σ 0 y) = (animatedAlgebras k).σ 0 (Y.proj.app _ y) from
        NatTrans.naturality_apply Y.proj _ y]
    exact isSmooth_σ _

/-- A vertex of dg points with a smooth point is an affine smooth over the prestack. -/
theorem Prestack.mem_smoothPoints_of_isSmoothPoint {Y : Prestack k}
    {y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (h : Prestack.IsSmoothPoint Y ((Prestack.dgPoints.point Y).app _ y)) :
    y ∈ (Prestack.smoothPoints Y).obj (op ⦋0⦌) := fun e => by
  obtain rfl : e = SimplexCategory.σ 0 := Subsingleton.elim _ _
  refine ⟨((SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) y).symm ▸ h :),
    ((SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) y).symm ▸ h :), ?_⟩
  rw [NatTrans.naturality_apply (Prestack.dgPoints.point Y ≫ Y.proj) _ y]
  exact isSmooth_σ _

/-- The point of an affine smooth over a prestack is smooth. -/
theorem Prestack.isSmoothPoint_of_mem_smoothPoints {Y : Prestack k}
    (y : (Prestack.smoothPoints Y : SSet.{u + 1}) _⦋0⦌) :
    Prestack.IsSmoothPoint Y ((Prestack.dgPoints.point Y).app _ y.1) :=
  (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) y.1) ▸ (y.2 (SimplexCategory.σ 0)).1

end DerivedGeometry
