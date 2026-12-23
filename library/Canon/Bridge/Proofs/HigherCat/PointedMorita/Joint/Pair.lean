import Canon.Bridge.Proofs.HigherCat.PointedMorita.Joint.DataMap
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Joint.NormalForm

/-!
# The one-object trick

Over a glued shape, restriction `i` to the second copy has the fold `j` as a section, and the
copies are exchanged by `s`.  An edge whose restriction is degenerate up to a path, with one end on
the diagonal, moves to one with ends `g O` and `s O` for one object `O`, where `g = s ≫ i ≫ j`.
The duals of the two ends are then the images of one dual at `O` and restrict to the same data, so
the restriction of the composite presenting the adjoint is degenerate up to a path.

## Main results

* `HigherCat.PointedMorita.PathClass.exists_oneObject`
* `HigherCat.PointedMorita.ObjectDuals.exists_path_long_oneObject`
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat.PointedMorita

open SquareData

variable {C D : SquareCalculus.{u}} {P : PathClass C} {Q : PathClass D}
  (i : C.toSquareData.Hom D.toSquareData) (j : D.toSquareData.Hom C.toSquareData)
  (s : C.toSquareData.Hom C.toSquareData)

/-- The map of the one-object trick, onto the diagonal of the first copy. -/
abbrev firstDiagonal : C.toSquareData.Hom C.toSquareData :=
  s.comp (i.comp j)

/-- An edge over a path-degenerate edge moves to one whose ends are images of one object. -/
theorem PathClass.exists_oneObject {v w : ⦋0⦌ ⟶ ⦋1⦌}
    (hvw : v = vtx ![0] ∧ w = vtx ![1] ∨ v = vtx ![1] ∧ w = vtx ![0])
    (hi : ∀ {n : ℕ} {f : C.Mor n}, P.IsPath f → Q.IsPath (i.mor f))
    (hj : ∀ {n : ℕ} {f : D.Mor n}, Q.IsPath f → P.IsPath (j.mor f))
    (hji : ∀ {f : D.Mor 0}, i.mor (j.mor f) = f) (hss : ∀ y : C.Ob 0, s.ob (s.ob y) = y)
    (x : C.Ob 1) {a : D.Ob 0} {k : D.Mor 1}
    (hk : Q.IsPath k) (ks : D.src k = i.ob x) (kt : D.tgt k = D.deg 1 a) {p : C.Mor 0}
    (hp : P.IsPath p) (ps : C.src p = C.res v x) (pt : C.tgt p = j.ob a)
    (hip : i.mor p = D.resM v k) :
    ∃ r k' O, O = s.ob (C.res w x) ∧ P.IsPath r ∧ C.src r = x ∧
      C.res v (C.tgt r) = (firstDiagonal i j s).ob O ∧
      C.res w (C.tgt r) = s.ob O ∧
      Q.IsPath k' ∧ D.src k' = i.ob (C.tgt r) ∧ D.tgt k' = D.deg 1 (i.ob (s.ob O)) ∧
      D.resM v k' = D.one (i.ob (s.ob O)) ∧
      D.resM w k' = D.one (i.ob (s.ob O)) := by
  obtain ⟨r, k', hr, hk', rs, r₀, r₁, ks', kt', k₀, k₁⟩ :=
    P.exists_normalForm hvw i j hi hj hji x hk ks kt hp ps pt hip
  exact ⟨r, k', s.ob (C.res w x), rfl, hr, rs, by rw [r₀]; simp [hss], by rw [r₁, hss],
    hk', ks', by rw [kt', hss], by rw [k₀, hss], by rw [k₁, hss]⟩

/-- The two maps of the one-object trick have one restriction. -/
theorem firstDiagonal_comp (hob : ∀ {n : ℕ} {y : D.Ob n}, i.ob (j.ob y) = y)
    (hmor : ∀ {n : ℕ} {f : D.Mor n}, i.mor (j.mor f) = f) :
    (firstDiagonal i j s).comp i = s.comp i := by
  ext n x
  · exact hob
  · exact hmor

variable {i}

/-- With companions pulled back from one object along two maps with one restriction, the
restriction of the composite presenting the adjoint is degenerate up to a path with identity
sides. -/
theorem PathClass.exists_path_long_oneObject
    (hi : ∀ {n : ℕ} {f : C.Mor n}, P.IsPath f → Q.IsPath (i.mor f))
    {f g : C.toSquareData.Hom C.toSquareData}
    (hg : ∀ {n : ℕ} {h : C.Mor n}, P.IsPath h → P.IsPath (g.mor h))
    (hfg : f.comp i = g.comp i) (hQ : Q.HasLifts) {O : C.Ob 0} {c₁ e₁ : C.Ob 1}
    (hK : P.HasUnitPath O (C.ten (C.deg 1 O) c₁) (C.ten e₁ (C.deg 1 O))) {σM : C.Ob 1}
    {k : D.Mor 1} {t : D.Ob 0} (hk : Q.IsPath k)
    (ks : D.src k = i.ob σM) (kt : D.tgt k = D.deg 1 t) (k₀ : D.resM (vtx ![0]) k = D.one t)
    (k₁ : D.resM (vtx ![1]) k = D.one t) {R : C.Ob 3}
    (r₁ : C.res (vtx ![0, 1]) R = C.ten (C.deg 1 (g.ob O)) (f.ob c₁))
    (r₂ : C.res (vtx ![1, 2]) R = C.ten (C.deg 1 (g.ob O)) (C.ten σM (C.deg 1 (f.ob O))))
    (r₃ : C.res (vtx ![2, 3]) R = C.ten (g.ob e₁) (C.deg 1 (f.ob O))) :
    ∃ q, Q.IsPath q ∧ D.src q = i.ob (C.res (vtx ![0, 3]) R) ∧
      D.tgt q = D.deg 1 (i.ob (g.ob O)) ∧ D.resM (vtx ![0]) q = D.one (i.ob (g.ob O)) ∧
      D.resM (vtx ![1]) q = D.one (i.ob (g.ob O)) := by
  have e : ∀ {n : ℕ} (x : C.Ob n), i.ob (f.ob x) = i.ob (g.ob x) := fun x =>
    congrArg (fun F : C.toSquareData.Hom D.toSquareData => F.ob x) hfg
  have h := HasUnitPath.map i hi (HasUnitPath.map g hg hK)
  rw [g.ob_ten, g.ob_ten, g.ob_deg, i.ob_ten, i.ob_ten, i.ob_deg] at h
  exact h.exists_path_long_map i hQ (e O) rfl (e c₁) rfl hk ks kt k₀ k₁ r₁ r₂ r₃

end HigherCat.PointedMorita
