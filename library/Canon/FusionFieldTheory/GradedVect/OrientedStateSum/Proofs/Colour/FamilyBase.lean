/-
The family over which loops of caps lie, from loops with the classes of the elements of a group.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.Assembly
import Canon.FusionFieldTheory.Proofs.Powers.NerveMaps
import Canon.Lemmas.FusionFieldTheory.Powers.HoPullbackFibration

/-!
# Loops of caps over a map out of the nerve of a group

Let a map out of the nerve of a group send each element to a loop with the arrow of a given loop,
and let the given loops lift along a map to loops at a point, over each loop at which lies a loop
at a point of the source of a Kan fibration. Then loops at that point lie over all edges of the
map out of the nerve pushed to the base: loops with one arrow bound a triangle, and its image
lifts relative to a horn. For the caps of theories of curves this gives the hypotheses at the
point and at the edges of `FusionFieldTheory.Colour.exists_family_fixedTheories_over`.

## Main results

* `FusionFieldTheory.Colour.exists_loop_over_of_pathArrow_eq`: loops over loops with one arrow.
* `FusionFieldTheory.Colour.forall_edge_exists_loop_over`: loops over the edges of the nerve.
* `FusionFieldTheory.Colour.loops_over_capFamilies`: **loops of caps over the family.**
-/

open CategoryTheory Simplicial Opposite HigherCat HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.RotationSphere (restrictFields forgetColourTheory)
open FusionFieldTheory.TwoDim

noncomputable section

namespace FusionFieldTheory.Colour

variable {E B S S' : SSet.{0}} [SSet.KanComplex S]

/-- Loops with one arrow have loops at a point over their images as soon as one of them does. -/
theorem exists_loop_over_of_pathArrow_eq (p : E ⟶ B) [Fibration p] (N : S ⟶ B) {s : S _⦋0⦌}
    {a b : S _⦋1⦌} (ha : ∀ i, S.δ i a = s) (hb : ∀ i, S.δ i b = s)
    (h : pathArrow (SSet.yonedaEquiv.symm a) = pathArrow (SSet.yonedaEquiv.symm b))
    {z : E _⦋0⦌} (L : E _⦋1⦌) (hL : ∀ i, E.δ i L = z) (hLp : p.app _ L = N.app _ a) :
    ∃ L' : E _⦋1⦌, (∀ i, E.δ i L' = z) ∧ p.app _ L' = N.app _ b := by
  let A : SSet.Edge s s := SSet.Edge.mk a (ha 1) (ha 0)
  let A' : SSet.Edge s s := SSet.Edge.mk b (hb 1) (hb 0)
  obtain ⟨t⟩ := Canon.PathGroupoid.nonempty_compStruct
    (a := A) (b := SSet.Edge.id s) (c := A')
    (by simp [(pathArrow_eq_iff_cls_eq A A').1 h])
  have hz : p.app _ z = N.app _ s := by
    rw [← hL 0, SSet.δ_naturality_apply, hLp, ← SSet.δ_naturality_apply, ha]
  obtain ⟨x, hx, hxp⟩ := exists_horn_filler_over p 1 (N.app _ t.simplex)
    ![E.σ 0 z, L, L] (fun j hj => by
      rw [← SSet.δ_naturality_apply]
      fin_cases j
      · exact (SSet.σ_naturality_apply p 0 z).trans ((congrArg (B.σ 0) hz).trans
          ((SSet.σ_naturality_apply N 0 s).symm.trans (congrArg (N.app _) t.d₀.symm)))
      · exact absurd rfl hj
      · exact hLp.trans (congrArg (N.app _) t.d₂.symm))
    (fun j k hjk hj hk => by
      fin_cases j <;> fin_cases k <;> simp at hj hk hjk
      exact (SSet.δ_comp_σ_succ_apply 0 z).trans (hL 0).symm)
  refine ⟨E.δ 1 x, fun i => ?_, ?_⟩
  · fin_cases i
    · exact (SSet.δ_comp_δ_apply (i := 0) (j := 0) le_rfl x).trans
        ((congrArg (E.δ 0) (hx 0 (by decide))).trans (SSet.δ_comp_σ_self_apply 0 z))
    · exact (SSet.δ_comp_δ_apply (i := 1) (j := 1) le_rfl x).symm.trans
        ((congrArg (E.δ 1) (hx 2 (by decide))).trans (hL 1))
  · rw [SSet.δ_naturality_apply, hxp, ← SSet.δ_naturality_apply, t.d₁]
    rfl

variable {Γ : Type} [Group Γ]

omit [SSet.KanComplex S] in
/-- The nerve of a group has one vertex. -/
theorem eq_const_star (x : (nerve (SingleObj Γ)) _⦋0⦌) :
    x = (CategoryTheory.Functor.const (Fin 1)).obj (SingleObj.star Γ) :=
  ComposableArrows.ext₀ (Subsingleton.elim _ _)

/-- **Loops over the edges of the nerve.** When the loops of the elements lift along `π` to loops
at a point, and loops at `z` lie over the images of all loops there, loops at `z` lie over the
images of all edges of a map out of the nerve whose edges have the arrows of those loops. -/
theorem forall_edge_exists_loop_over (p : E ⟶ B) [Fibration p] (N : S ⟶ B)
    (f : nerve (SingleObj Γ) ⟶ S) {s : S _⦋0⦌}
    (hs : f.app (op ⦋0⦌) ((CategoryTheory.Functor.const (Fin 1)).obj (SingleObj.star Γ)) = s)
    (l : Γ → (Δ[1] ⟶ S))
    (hf : ∀ γ : Γ, pathArrow (SSet.yonedaEquiv.symm (f.app (op ⦋1⦌) (ComposableArrows.mk₁
      (show SingleObj.star Γ ⟶ SingleObj.star Γ from γ)))) = pathArrow (l γ⁻¹))
    (π : S' ⟶ S) {s' : S' _⦋0⦌} (hπ : π.app (op ⦋0⦌) s' = s)
    (hl : ∀ γ, ∃ m : Δ[1] ⟶ S', (∀ i, intervalVertex i ≫ m = SSet.const s') ∧ m ≫ π = l γ)
    {z : E _⦋0⦌}
    (hloop : ∀ e : S' _⦋1⦌, (∀ i, S'.δ i e = s') →
      ∃ a : E _⦋1⦌, (∀ i, E.δ i a = z) ∧ p.app _ a = (π ≫ N).app _ e)
    (e : (nerve (SingleObj Γ)) _⦋1⦌) :
    ∃ a : E _⦋1⦌, (∀ i, E.δ i a = z) ∧ p.app _ a = (f ≫ N).app _ e := by
  have he : e = ComposableArrows.mk₁ (show SingleObj.star Γ ⟶ SingleObj.star Γ from
      e.map' 0 1) :=
    ComposableArrows.ext₁ rfl rfl (by simp)
  obtain ⟨m, hm, hmπ⟩ := hl (show Γ from e.map' 0 1)⁻¹
  have hm' : ∀ i, S'.δ i (SSet.yonedaEquiv m) = s' := fun i => by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp]
    fin_cases i
    · exact (congrArg (fun u => SSet.yonedaEquiv (u ≫ m)) SSet.stdSimplex.δ_zero_eq_const).trans
        ((congrArg SSet.yonedaEquiv (hm 1)).trans (SSet.yonedaEquiv_const _))
    · exact (congrArg (fun u => SSet.yonedaEquiv (u ≫ m)) SSet.stdSimplex.δ_one_eq_const).trans
        ((congrArg SSet.yonedaEquiv (hm 0)).trans (SSet.yonedaEquiv_const _))
  obtain ⟨L, hL, hLp⟩ := hloop _ hm'
  refine exists_loop_over_of_pathArrow_eq p N (s := s) (fun i => ?_) (fun i => ?_) ?_ L hL hLp
  · exact (SSet.δ_naturality_apply π i _).symm.trans ((congrArg (π.app _) (hm' i)).trans hπ)
  · exact (SSet.δ_naturality_apply f i _).symm.trans
      ((congrArg (f.app _) (eq_const_star _)).trans hs)
  · refine Eq.trans ?_ ((hf _).symm.trans
      (congrArg (fun w => pathArrow (SSet.yonedaEquiv.symm (f.app _ w))) he.symm))
    rw [← hmπ]
    exact congrArg pathArrow ((congrArg SSet.yonedaEquiv.symm
      (SSet.yonedaEquiv_comp m π).symm).trans (Equiv.symm_apply_apply _ _))

variable {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (Ψ : C ⟶ C')

/-- **Loops of caps over the family.** A map of a space into the homotopy fibre of theories of
curves, whose loops at a point lifting those of the elements carry loops of caps at `z`, gives
with a map out of the nerve the family for which `z` lies over the point and carries loops over
all edges. -/
theorem loops_over_capFamilies (hC : IsSymmetricMonoidalComplete C)
    (hC' : IsSymmetricMonoidalComplete C')
    (x₁ : (hoPullback (restrictFields C') (forgetColourTheory C')) _⦋0⦌)
    (N : S ⟶ hoPullback (curveTheoriesMap Ψ) (SSet.const
      ((hoPullback.snd (restrictFields C') (forgetColourTheory C')).app (op ⦋0⦌) x₁) :
        Δ[0] ⟶ _))
    (f : nerve (SingleObj Γ) ⟶ S) {s : S _⦋0⦌}
    (hs : f.app (op ⦋0⦌) ((CategoryTheory.Functor.const (Fin 1)).obj (SingleObj.star Γ)) = s)
    (l : Γ → (Δ[1] ⟶ S))
    (hf : ∀ γ : Γ, pathArrow (SSet.yonedaEquiv.symm (f.app (op ⦋1⦌) (ComposableArrows.mk₁
      (show SingleObj.star Γ ⟶ SingleObj.star Γ from γ)))) = pathArrow (l γ⁻¹))
    (π : S' ⟶ S) {s' : S' _⦋0⦌} (hπ : π.app (op ⦋0⦌) s' = s)
    (hl : ∀ γ, ∃ m : Δ[1] ⟶ S', (∀ i, intervalVertex i ≫ m = SSet.const s') ∧ m ≫ π = l γ)
    (z : (hoPullback (capFamiliesMap Ψ) (SSet.const x₁ : Δ[0] ⟶ _)) _⦋0⦌)
    (hz : (hoFibreMap (capFamiliesMap_snd Ψ) x₁).app (op ⦋0⦌) z = N.app (op ⦋0⦌) s)
    (hloop : ∀ e : S' _⦋1⦌, (∀ i, S'.δ i e = s') →
      ∃ a : (hoPullback (capFamiliesMap Ψ) (SSet.const x₁ : Δ[0] ⟶ _)) _⦋1⦌,
        (∀ i, (hoPullback (capFamiliesMap Ψ) (SSet.const x₁ : Δ[0] ⟶ _)).δ i a = z) ∧
          (hoFibreMap (capFamiliesMap_snd Ψ) x₁).app _ a = (π ≫ N).app _ e) :
    (hoFibreMap (capFamiliesMap_snd Ψ) x₁).app (op ⦋0⦌) z =
        (f ≫ N).app (op ⦋0⦌)
          ((CategoryTheory.Functor.const (Fin 1)).obj (SingleObj.star Γ)) ∧
      ∀ e : (nerve (SingleObj Γ)) _⦋1⦌,
        ∃ a : (hoPullback (capFamiliesMap Ψ) (SSet.const x₁ : Δ[0] ⟶ _)) _⦋1⦌,
          (∀ i, (hoPullback (capFamiliesMap Ψ) (SSet.const x₁ : Δ[0] ⟶ _)).δ i a = z) ∧
            (hoFibreMap (capFamiliesMap_snd Ψ) x₁).app _ a = (f ≫ N).app _ e := by
  have hK : ∀ d, SSet.KanComplex ((Functor.uncurry.obj C).obj d) :=
    fun d => (hC.2 d.1).2.1 d.2.unop
  have hK' : ∀ d, SSet.KanComplex ((Functor.uncurry.obj C').obj d) :=
    fun d => (hC'.2 d.1).2.1 d.2.unop
  have (X : CobordismLow.Local.Diagram 2) :
      SSet.KanComplex (coherentNat X (Functor.uncurry.obj C)) :=
    Bridge.kanComplex_coherentNat X hK
  have (X : CobordismLow.Local.Diagram 2) :
      SSet.KanComplex (coherentNat X (Functor.uncurry.obj C')) :=
    Bridge.kanComplex_coherentNat X hK'
  have : Fibration (hoPullback.snd (restrictFields C) (forgetColourTheory C)) :=
    fibration_hoPullback_snd _ _
  have : Fibration (hoPullback.snd (restrictFields C') (forgetColourTheory C')) :=
    fibration_hoPullback_snd _ _
  have : Fibration (hoFibreMap (capFamiliesMap_snd Ψ) x₁) := fibration_hoPullback_map _ _ _ _ _
  exact ⟨hz.trans (congrArg (N.app _) hs.symm),
    forall_edge_exists_loop_over _ N f hs l hf π hπ hl hloop⟩

end FusionFieldTheory.Colour
