import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.WeakHom
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.UnitComposite

/-!
# The normal form of an edge over a degenerate edge

Let `i` be a map of calculi with a section `j`.  An edge whose image under `i` is degenerate up to
a path, and one of whose ends is joined to the image of `j` compatibly with that path, can be moved
along paths so that both ends of its image are one point and its image is degenerate up to a path
with identity sides.

## Main results

* `HigherCat.PointedMorita.PathClass.exists_normalForm`
* `HigherCat.PointedMorita.PathClass.exists_compatiblePath`
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat.PointedMorita.PathClass

open SquareData

variable {C D : SquareCalculus.{u}} {P : PathClass C} {Q : PathClass D}

/-- An edge over an edge which is degenerate up to a path, moved to one over a degenerate edge
up to a path with identity sides, the end `w` fixed. -/
theorem exists_normalForm {v w : ⦋0⦌ ⟶ ⦋1⦌}
    (hvw : v = vtx ![0] ∧ w = vtx ![1] ∨ v = vtx ![1] ∧ w = vtx ![0]) (i : C.toSquareData.Hom D.toSquareData)
    (j : D.toSquareData.Hom C.toSquareData)
    (hi : ∀ {n : ℕ} {f : C.Mor n}, P.IsPath f → Q.IsPath (i.mor f))
    (hj : ∀ {n : ℕ} {f : D.Mor n}, Q.IsPath f → P.IsPath (j.mor f))
    (hji : ∀ {f : D.Mor 0}, i.mor (j.mor f) = f) (x : C.Ob 1) {a : D.Ob 0} {k : D.Mor 1}
    (hk : Q.IsPath k) (ks : D.src k = i.ob x) (kt : D.tgt k = D.deg 1 a) {p : C.Mor 0}
    (hp : P.IsPath p) (ps : C.src p = C.res v x) (pt : C.tgt p = j.ob a)
    (hip : i.mor p = D.resM v k) :
    ∃ r k', P.IsPath r ∧ Q.IsPath k' ∧ C.src r = x ∧
      C.res v (C.tgt r) = j.ob (i.ob (C.res w x)) ∧
      C.res w (C.tgt r) = C.res w x ∧ D.src k' = i.ob (C.tgt r) ∧
      D.tgt k' = D.deg 1 (i.ob (C.res w x)) ∧
      D.resM v k' = D.one (i.ob (C.res w x)) ∧
      D.resM w k' = D.one (i.ob (C.res w x)) := by
  have bt : D.tgt (D.resM w k) = a := by rw [D.tgt_resM, kt, D.res_deg, D.deg_zero]
  have bs : D.src (D.resM w k) = i.ob (C.res w x) := by
    rw [D.src_resM, ks, i.ob_res]
  obtain ⟨b, hb, hb', hbP, eb, eb'⟩ := Q.exists_symm (Q.isPath_resM w hk)
  rw [bt] at hb eb'
  rw [bs] at hb' eb
  have hpb : C.tgt p = C.src (j.mor b) := by rw [pt, j.src_mor, ← hb]
  obtain ⟨r, hr, rs, r₀, r₁⟩ : ∃ r, P.IsPath r ∧ C.src r = x ∧
      C.resM v r = C.comp p (j.mor b) hpb ∧ C.resM w r = C.one (C.res w x) := by
    have hpP := P.isPath_comp hpb hp (hj hbP)
    have hps : C.src (C.comp p (j.mor b) hpb) = C.res v x := by rw [C.src_comp, ps]
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hvw
    · exact P.exists_reframe x _ _ hpP (P.isPath_one _) hps (C.src_one _)
    · obtain ⟨r, hr, rs, r₁, r₀⟩ :=
        P.exists_reframe x _ _ (P.isPath_one _) hpP (C.src_one _) hps
      exact ⟨r, hr, rs, r₀, r₁⟩
  obtain ⟨r', rh, rh', hr', er, er'⟩ := Q.exists_symm (hi hr)
  have t₀ : C.res v (C.tgt r) = j.ob (i.ob (C.res w x)) := by
    rw [← C.tgt_resM, r₀, C.tgt_comp, j.tgt_mor, hb']
  have t₁ : C.res w (C.tgt r) = C.res w x := by
    rw [← C.tgt_resM, r₁, C.tgt_one]
  have h₁ : D.tgt r' = D.src k := by rw [rh', i.src_mor, rs, ks]
  have h₂ : D.tgt (D.comp r' k h₁) = D.src (D.degM 1 b) := by
    rw [D.tgt_comp, kt, degM, D.src_resM, ← hb]
    rfl
  refine ⟨r, _, hr, Q.isPath_comp h₂ (Q.isPath_comp h₁ hr' hk) (Q.isPath_degM hbP), rs, t₀, t₁,
    by rw [D.src_comp, D.src_comp, ← rh, i.tgt_mor], ?_, ?_, ?_⟩
  · rw [D.tgt_comp, degM, D.tgt_resM, hb']
    rfl
  all_goals rw [D.resM_comp, D.comp_congr rfl (D.resM_degM _ _), D.comp_congr rfl (D.degM_zero _)]
  · have er₀ := congrArg (D.resM v) er'
    rw [D.resM_comp, D.resM_one, i.tgt_mor, ← i.ob_res, t₀] at er₀
    rw [D.comp_congr (D.resM_comp _ _ _ _) rfl, D.assoc]
    swap; · rw [D.tgt_resM, kt, D.res_deg, D.deg_zero, ← hb]
    refine Eq.trans (D.comp_congr rfl ?_ _) (er₀.trans (congrArg D.one ?_))
    · rw [← i.mor_resM, r₀, i.mor_comp]
      exact D.comp_congr hip.symm hji.symm _
    · have e := congrArg D.src (hji (f := D.one (i.ob (C.res w x))))
      rwa [i.src_mor, j.src_mor, D.src_one] at e
  · have er₁ := congrArg (D.resM w) er'
    rw [D.resM_comp, D.resM_one, i.tgt_mor, ← i.ob_res, t₁] at er₁
    have e₁ : D.resM w r' = D.one (i.ob (C.res w x)) := by
      have e : D.resM w (i.mor r) = D.one (i.ob (C.res w x)) := by
        rw [← i.mor_resM, r₁, i.mor_one]
      rw [D.comp_congr rfl e, D.comp_one'] at er₁
      exact er₁
    rw [D.comp_congr ((D.resM_comp _ _ _ _).trans ((D.comp_congr e₁ rfl _).trans (D.one_comp' _)))
      rfl]
    exact eb

/-- An end joined to the image of the section is joined to it compatibly with a given path of its
image. -/
theorem exists_compatiblePath (i : C.toSquareData.Hom D.toSquareData)
    (j : D.toSquareData.Hom C.toSquareData)
    (hi : ∀ {n : ℕ} {f : C.Mor n}, P.IsPath f → Q.IsPath (i.mor f))
    (hj : ∀ {n : ℕ} {f : D.Mor n}, Q.IsPath f → P.IsPath (j.mor f))
    (hji : ∀ {f : D.Mor 0}, i.mor (j.mor f) = f) {u : C.Mor 0} (hu : P.IsPath u) {w a : D.Ob 0}
    (ut : C.tgt u = j.ob w) {α : D.Mor 0} (hα : Q.IsPath α) (αs : D.src α = i.ob (C.src u))
    (αt : D.tgt α = a) :
    ∃ p, P.IsPath p ∧ C.src p = C.src u ∧ C.tgt p = j.ob a ∧ i.mor p = α := by
  obtain ⟨u', hu₁, hu₂, hu', eu, -⟩ := Q.exists_symm (hi hu)
  have k : D.tgt u' = D.src α := by rw [hu₂, i.src_mor, αs]
  have hw : D.src u' = w := by
    have e := congrArg D.src (hji (f := D.one w))
    rw [i.src_mor, j.src_mor, D.src_one] at e
    rw [← hu₁, i.tgt_mor, ut, e]
  have h : C.tgt u = C.src (j.mor (D.comp u' α k)) := by rw [ut, j.src_mor, D.src_comp, hw]
  refine ⟨_, P.isPath_comp h hu (hj (Q.isPath_comp k hu' hα)), C.src_comp _ _ _,
    by rw [C.tgt_comp, j.tgt_mor, D.tgt_comp, αt], ?_⟩
  rw [i.mor_comp, D.comp_congr rfl hji, ← D.assoc (i.mor u) u' α hu₁ k, D.comp_congr eu rfl,
    D.one_comp']

end HigherCat.PointedMorita.PathClass
