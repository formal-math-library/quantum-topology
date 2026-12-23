import Canon.Lemmas.ComplementaryLemmas.Operad.Retract.Algebras
import Canon.Lemmas.SSet.HomSpaceEdge

/-!
# Objects of a comma object that are not initial

In the category of `0` and `X`, the objects under `X` are `X = X`, the zero morphism `X ⟶ X` and
`X ⟶ 0`. The last two have no morphism to the first.

## Main results

* `ComplementaryLemmas.Retract.value_square`: the two ways through a square.
* `ComplementaryLemmas.Retract.exists_isEmpty_homSpace`: two objects under `X` without a morphism.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite SSet

noncomputable section

namespace ComplementaryLemmas.Retract

/-- One way through a square in the nerve is the identity of `X` exactly when the other is. -/
theorem value_square {K L : SSet.{0}} (f : K ⊗ L ⟶ nerve Obj) (k : K _⦋1⦌) (l : L _⦋1⦌) :
    (value (f.app _ ((K.σ 0 (K.δ 1 k), l) : (K ⊗ L : SSet.{0}) _⦋1⦌)) &&
        value (f.app _ ((k, L.σ 0 (L.δ 0 l)) : (K ⊗ L : SSet.{0}) _⦋1⦌))) =
      (value (f.app _ ((k, L.σ 0 (L.δ 1 l)) : (K ⊗ L : SSet.{0}) _⦋1⦌)) &&
        value (f.app _ ((K.σ 0 (K.δ 0 k), l) : (K ⊗ L : SSet.{0}) _⦋1⦌))) := by
  have key (a : K _⦋2⦌) (b : L _⦋2⦌) :
      value (f.app _ ((K.δ 1 a, L.δ 1 b) : (K ⊗ L : SSet.{0}) _⦋1⦌)) =
        (value (f.app _ ((K.δ 2 a, L.δ 2 b) : (K ⊗ L : SSet.{0}) _⦋1⦌)) &&
          value (f.app _ ((K.δ 0 a, L.δ 0 b) : (K ⊗ L : SSet.{0}) _⦋1⦌))) := by
    have h (i : Fin 3) : f.app _ ((K.δ i a, L.δ i b) : (K ⊗ L : SSet.{0}) _⦋1⦌) =
        (nerve Obj).δ i (f.app _ ((a, b) : (K ⊗ L : SSet.{0}) _⦋2⦌)) :=
      SSet.δ_naturality_apply f i ((a, b) : (K ⊗ L : SSet.{0}) _⦋2⦌)
    rw [h, h, h]
    exact value_δ_one _
  have e₁ (X : SSet.{0}) (a : X _⦋1⦌) : X.δ 1 (X.σ 0 a) = a := SSet.δ_comp_σ_succ_apply 0 a
  have e₂ (X : SSet.{0}) (a : X _⦋1⦌) : X.δ 0 (X.σ 0 a) = a := SSet.δ_comp_σ_self_apply 0 a
  have e₃ (X : SSet.{0}) (a : X _⦋1⦌) : X.δ 2 (X.σ 0 a) = X.σ 0 (X.δ 1 a) :=
    SSet.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) a
  have e₄ (X : SSet.{0}) (a : X _⦋1⦌) : X.δ 1 (X.σ 1 a) = a := SSet.δ_comp_σ_self_apply 1 a
  have e₅ (X : SSet.{0}) (a : X _⦋1⦌) : X.δ 2 (X.σ 1 a) = a := SSet.δ_comp_σ_succ_apply 1 a
  have e₆ (X : SSet.{0}) (a : X _⦋1⦌) : X.δ 0 (X.σ 1 a) = X.σ 0 (X.δ 0 a) :=
    SSet.δ_comp_σ_of_le_apply (i := 0) (j := 0) (by decide) a
  have h₀ := key (K.σ 0 k) (L.σ 1 l)
  have h₁ := key (K.σ 1 k) (L.σ 0 l)
  rw [e₁, e₂, e₃, e₄, e₅, e₆] at h₀ h₁
  exact h₀.symm.trans h₁

/-- An edge is an object of a comma object. -/
theorem exists_commaCylinder_eq_edge {B D : SSet.{0}} (G : D ⟶ B) {x : B _⦋0⦌} {d : D _⦋0⦌}
    (e : Edge x (G.app _ d)) : ∃ v : (comma (SSet.const (X := (Δ[0] : SSet.{0})) x) G) _⦋0⦌,
      commaCylinder (SSet.yonedaEquiv.symm v) = snd _ _ ≫ SSet.yonedaEquiv.symm e.edge := by
  have h₀ : ι₀ ≫ snd (Δ[0] : SSet.{0}) Δ[1] ≫ SSet.yonedaEquiv.symm e.edge =
      lift (𝟙 Δ[0]) (SSet.yonedaEquiv.symm d) ≫ fst _ _ ≫
        SSet.const (X := (Δ[0] : SSet.{0})) x := by
    rw [InfinityCat.ι₀_snd_yonedaEquiv_symm, e.src_eq]
    simp only [comp_const]
  have h₁ : ι₁ ≫ snd (Δ[0] : SSet.{0}) Δ[1] ≫ SSet.yonedaEquiv.symm e.edge =
      lift (𝟙 Δ[0]) (SSet.yonedaEquiv.symm d) ≫ snd _ _ ≫ G := by
    rw [InfinityCat.ι₁_snd_yonedaEquiv_symm, e.tgt_eq, lift_snd_assoc, SSet.yonedaEquiv_symm_comp,
      SSet.yonedaEquiv_symm_zero]
  obtain ⟨f, hf, -⟩ := exists_commaCylinder_eq _ _ h₀ h₁
  exact ⟨SSet.yonedaEquiv f, by rwa [Equiv.symm_apply_apply]⟩

/-- Among the objects under `X`, the object `0` has no morphism to `X = X`. -/
theorem exists_isEmpty_homSpace {B D : SSet.{0}} (G : D ⟶ B) (i : B ⟶ nerve Obj) [IsIso i]
    {x : B _⦋0⦌} (hx : i.app _ x = vertex true) {a b : D _⦋0⦌}
    (ha : i.app _ (G.app _ a) = vertex false) (hb : G.app _ b = x) :
    ∃ v w : (comma (SSet.const (X := (Δ[0] : SSet.{0})) x) G) _⦋0⦌,
      IsEmpty ((homSpace _ v w) _⦋0⦌) := by
  obtain ⟨v, hv⟩ := exists_commaCylinder_eq_edge G (edgeIn i hx ha)
  obtain ⟨w, hw⟩ := exists_commaCylinder_eq_edge G (Edge.mk (B.σ 0 x) (δ_comp_σ_succ_apply 0 x)
    ((δ_comp_σ_self_apply (0 : Fin 1) x).trans hb.symm))
  refine ⟨v, w, ⟨fun z => ?_⟩⟩
  let E := homSpaceEdge z
  let ι : (Δ[1] : SSet.{0}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 Δ[1])
  let c := commaCylinder (SSet.yonedaEquiv.symm E.edge)
  have hι (j : Fin 2) : (stdSimplex.δ j : (Δ[0] : SSet.{0}) ⟶ Δ[1]).app _ ((Δ[0] : SSet.{0}).σ 0
      (SSet.yonedaEquiv (𝟙 Δ[0]))) = (Δ[1] : SSet.{0}).σ 0 ((Δ[1] : SSet.{0}).δ j ι) :=
    (σ_naturality_apply _ _ _).trans (congrArg _ ((SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv ((Category.id_comp _).trans (Category.comp_id _).symm)).trans
        (stdSimplex.yonedaEquiv_δ_comp _ _))))
  have hc (j : Fin 2) {y : (comma (SSet.const (X := (Δ[0] : SSet.{0})) x) G) _⦋0⦌}
      (hy : (comma _ G).δ j E.edge = y) {f : B _⦋1⦌} (hf : commaCylinder (SSet.yonedaEquiv.symm y) =
        snd _ _ ≫ SSet.yonedaEquiv.symm f) :
      c.app _ ((Δ[1] : SSet.{0}).σ 0 ((Δ[1] : SSet.{0}).δ j ι), ι) = f := by
    have hE : stdSimplex.δ j ≫ SSet.yonedaEquiv.symm E.edge = SSet.yonedaEquiv.symm y :=
      SSet.yonedaEquiv.injective ((stdSimplex.yonedaEquiv_δ_comp _ _).trans
        (((congrArg _ (Equiv.apply_symm_apply _ _)).trans hy).trans
          (Equiv.apply_symm_apply _ _).symm))
    have hc := (commaCylinder_comp (stdSimplex.δ j) (SSet.yonedaEquiv.symm E.edge)).symm
    rw [hE, hf] at hc
    rw [← hι]
    exact (congrArg (fun φ => φ.app (op ⦋1⦌) ((Δ[0] : SSet.{0}).σ 0
      (SSet.yonedaEquiv (𝟙 Δ[0])), ι)) hc).trans (Equiv.apply_symm_apply SSet.yonedaEquiv _)
  have hx' : i.app _ (B.σ 0 x) = (nerve Obj).σ 0 (vertex true) :=
    (σ_naturality_apply i 0 x).trans (congrArg _ hx)
  have h₀ : c.app _ (ι, (Δ[1] : SSet.{0}).σ 0 ((Δ[1] : SSet.{0}).δ 1 ι)) = B.σ 0 x := by
    have h := ι₀_commaCylinder (SSet.yonedaEquiv.symm E.edge)
    simp only [comp_const] at h
    rw [InfinityCat.stdSimplex_δ_one_id, ← yonedaEquiv_const_one]
    exact ((yonedaEquiv_const_one x).symm.trans (congrArg SSet.yonedaEquiv h.symm)).symm
  have key := value_square (c ≫ i) ι ι
  rw [show (c ≫ i).app _ _ = _ from (congrArg (i.app _) (hc 1 E.src_eq hv)).trans (inv_app i _),
    show (c ≫ i).app _ _ = _ from (congrArg (i.app _) (hc 0 E.tgt_eq hw)).trans hx',
    show (c ≫ i).app _ _ = _ from (congrArg (i.app _) h₀).trans hx',
    show value zeroEdge = false from rfl, Bool.false_and] at key
  exact absurd (show false = true from key) (by decide)

end ComplementaryLemmas.Retract
