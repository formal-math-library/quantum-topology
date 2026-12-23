import Canon.Bridge.Proofs.HigherCat.PointedMorita.Joint.Ground
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Joint.Pair

/-!
# The data of the adjoint of a pair

An edge over a path-degenerate edge with an end on the diagonal moves to an edge with duals at
both ends and squares over its reversal, such that the restriction of every composite of
`B ⊗ c₁`, `B ⊗ σM ⊗ A` and `e₁ ⊗ A` below is degenerate up to a path with identity sides.

## Main results

* `HigherCat.PointedMorita.Ground.Reversal.exists_pairPartner`
* `HigherCat.PointedMorita.Ground.Reversal.exists_pair`
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat.PointedMorita.Ground

open SquareData

/-- Duals at the ends of an edge and squares over the evaluations and coevaluations there. -/
def HasSquares {G : Ground.{u}} {a b : G.base.Ob 0} (DA : G.Duals a) (DB : G.Duals b)
    (M σM : G.base.Ob 1) : Prop :=
  G.base.res (vtx ![0]) σM = DA.σB ∧ G.base.res (vtx ![1]) σM = DB.σB ∧
    ∃ S T : G.cells.Mor 1, G.cells.src S = G.cells.ten (G.U.ob M) (G.U.ob σM) ∧
      G.cells.tgt S = G.cells.unit 1 ∧
      G.cells.resM (vtx ![0]) S = DA.duals.e ∧ G.cells.resM (vtx ![1]) S = DB.duals.e ∧
      G.cells.src T = G.cells.unit 1 ∧
      G.cells.tgt T = G.cells.ten (G.U.ob σM) (G.U.ob M) ∧
      G.cells.resM (vtx ![0]) T = DA.duals.c ∧ G.cells.resM (vtx ![1]) T = DB.duals.c ∧
      (∀ h, G.cells.comp (G.cells.tenM (G.cells.one (G.U.ob M)) T)
        (G.cells.tenM S (G.cells.one (G.U.ob M))) h = G.cells.one (G.U.ob M)) ∧
      ∀ h, G.cells.comp (G.cells.tenM T (G.cells.one (G.U.ob σM)))
        (G.cells.tenM (G.cells.one (G.U.ob σM)) S) h = G.cells.one (G.U.ob σM)

/-- Every composite presenting the adjoint with the given data has image degenerate up to a path
with identity sides. -/
def HasDegenerateComposites {G : Ground.{u}} {D : SquareCalculus.{u}} (Q : PathClass D)
    (i : G.base.toSquareData.Hom D.toSquareData) {a b : G.base.Ob 0} (DA : G.Duals a)
    (DB : G.Duals b) (σM : G.base.Ob 1) : Prop :=
  ∀ Z : G.base.Ob 3, G.base.res (vtx ![0, 1]) Z = G.base.ten (G.base.deg 1 b) DA.c₁ →
    G.base.res (vtx ![1, 2]) Z = G.base.ten (G.base.deg 1 b) (G.base.ten σM (G.base.deg 1 a)) →
    G.base.res (vtx ![2, 3]) Z = G.base.ten DB.e₁ (G.base.deg 1 a) →
    ∃ q, Q.IsPath q ∧ D.src q = i.ob (G.base.res (vtx ![0, 3]) Z) ∧
      D.tgt q = D.deg 1 (i.ob b) ∧ D.resM (vtx ![0]) q = D.one (i.ob b) ∧
      D.resM (vtx ![1]) q = D.one (i.ob b)

namespace Reversal

variable {G G' : Ground.{u}} {R : G.Reversal} {R' : G'.Reversal} {i : G.Hom G'}
  (hR : R.IsMap R' i) (hQ : G'.paths.HasLifts)
  (hdata : ∀ O : G.base.Ob 0, R.IsPoint O →
    ∃ L : G.Duals O, L.σB = R.σ.ob O ∧ L.duals.e = R.cap O)

include hR hQ hdata

/-- Partners at an edge whose ends are the images of one object under two maps with one
restriction. -/
theorem exists_pairPartner {f g : G.Hom G} (hf : R.IsMap R f) (hg : R.IsMap R g)
    (hfg : f.base.comp i.base = g.base.comp i.base) {O : G.base.Ob 0} (hO : R.IsPoint O)
    {X M : G.base.Ob 1} (hX : R.IsPoint X) {w : G.base.Mor 1} (hw : G.paths.IsPath w)
    (ws : G.base.src w = X) (wt : G.base.tgt w = M)
    (M₀ : G.base.res (vtx ![0]) M = f.base.ob O) (M₁ : G.base.res (vtx ![1]) M = g.base.ob O)
    {q : G'.base.Mor 1} (hq : G'.paths.IsPath q) (qs : G'.base.src q = i.base.ob M)
    (qt : G'.base.tgt q = G'.base.deg 1 (i.base.ob (g.base.ob O)))
    (q₀ : G'.base.resM (vtx ![0]) q = G'.base.one (i.base.ob (g.base.ob O)))
    (q₁ : G'.base.resM (vtx ![1]) q = G'.base.one (i.base.ob (g.base.ob O))) :
    ∃ (DA : G.Duals (f.base.ob O)) (DB : G.Duals (g.base.ob O)),
      HasSquares DA DB M (R.σ.ob M) ∧
        HasDegenerateComposites G'.paths i.base DA DB (R.σ.ob M) := by
  obtain ⟨L, Lσ, Le⟩ := hdata O hO
  obtain ⟨DA, Aσ, -, Ac, Ae⟩ := L.exists_map f
  obtain ⟨DB, Bσ, Be₁, -, Be⟩ := L.exists_map g
  refine ⟨DA, DB, ?_, fun Z z₁ z₂ z₃ => ?_⟩
  · exact R.exists_partner DA DB (hf.isPoint hO) (hg.isPoint hO)
      (Aσ.trans ((congrArg f.base.ob Lσ).trans (hf.ob_σ O)))
      (Ae.trans ((congrArg f.cells.mor Le).trans (hf.mor_cap hO)))
      (Bσ.trans ((congrArg g.base.ob Lσ).trans (hg.ob_σ O)))
      (Be.trans ((congrArg g.cells.mor Le).trans (hg.mor_cap hO))) hX hw ws wt M₀ M₁
  · rw [Ac] at z₁
    rw [Be₁] at z₃
    refine PathClass.exists_path_long_oneObject i.isPath_base g.isPath_base hfg hQ L.hasUnitPath
      (R'.isPath_σ hq) (t := R'.σ.ob (i.base.ob (g.base.ob O))) ?_ ?_ ?_ ?_ z₁ z₂ z₃
    · rw [R'.σ.src_mor, qs, hR.ob_σ]
    · rw [R'.σ.tgt_mor, qt, R'.σ.ob_deg]
    · rw [← R'.σ.mor_resM, q₀, R'.σ.mor_one]
    · rw [← R'.σ.mor_resM, q₁, R'.σ.mor_one]

/-- A point over a path-degenerate edge with an end on the diagonal moves along a path to an edge
with duals at its ends, squares over its reversal and degenerate composites. -/
theorem exists_pair {j : G'.Hom G} {s : G.Hom G} (hj : R'.IsMap R j) (hs : R.IsMap R s)
    (hob : ∀ {n : ℕ} {y : G'.base.Ob n}, i.base.ob (j.base.ob y) = y)
    (hmor : ∀ {n : ℕ} {f : G'.base.Mor n}, i.base.mor (j.base.mor f) = f)
    (hss : ∀ y : G.base.Ob 0, s.base.ob (s.base.ob y) = y) {v w : ⦋0⦌ ⟶ ⦋1⦌}
    (hvw : v = vtx ![0] ∧ w = vtx ![1] ∨ v = vtx ![1] ∧ w = vtx ![0])
    {X : G.base.Ob 1} (hX : R.IsPoint X) {a : G'.base.Ob 0} {k : G'.base.Mor 1}
    (hk : G'.paths.IsPath k) (ks : G'.base.src k = i.base.ob X)
    (kt : G'.base.tgt k = G'.base.deg 1 a) {p : G.base.Mor 0} (hp : G.paths.IsPath p)
    (ps : G.base.src p = G.base.res v X) (pt : G.base.tgt p = j.base.ob a)
    (hip : i.base.mor p = G'.base.resM v k) :
    ∃ (r : G.base.Mor 1) (A B : G.base.Ob 0) (DA : G.Duals A) (DB : G.Duals B),
      G.paths.IsPath r ∧ G.base.src r = X ∧
      G.base.res (vtx ![0]) (G.base.tgt r) = A ∧ G.base.res (vtx ![1]) (G.base.tgt r) = B ∧
      HasSquares DA DB (G.base.tgt r) (R.σ.ob (G.base.tgt r)) ∧
      HasDegenerateComposites G'.paths i.base DA DB (R.σ.ob (G.base.tgt r)) := by
  obtain ⟨r, k', O, rfl, hr, rs, rv, rw', hk', ks', kt', kv, kw⟩ :=
    G.paths.exists_oneObject i.base j.base s.base hvw i.isPath_base j.isPath_base hmor hss X hk
      ks kt hp ps pt hip
  have hd : R.IsMap R (s.comp (i.comp j)) := hs.comp (hR.comp hj)
  have hfg := firstDiagonal_comp i.base j.base s.base hob hmor
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hvw
  · have hO := hs.isPoint (R.isPoint_res (vtx ![1]) hX)
    obtain ⟨DA, DB, h⟩ := exists_pairPartner hR hQ hdata hd hs hfg hO hX hr rs rfl rv
      rw' hk' ks' kt' kv kw
    exact ⟨r, _, _, DA, DB, hr, rs, rv, rw', h⟩
  · have hO := hs.isPoint (R.isPoint_res (vtx ![0]) hX)
    have e : ∀ y : G.base.Ob 0, i.base.ob ((s.comp (i.comp j)).base.ob y) =
        i.base.ob (s.base.ob y) := fun y =>
      congrArg (fun F : G.base.toSquareData.Hom G'.base.toSquareData => F.ob y) hfg
    obtain ⟨DA, DB, h⟩ := exists_pairPartner hR hQ hdata hs hd hfg.symm hO hX hr rs rfl
      rw' rv hk' ks' (by rw [e]; exact kt') (by rw [e]; exact kw) (by rw [e]; exact kv)
    exact ⟨r, _, _, DA, DB, hr, rs, rw', rv, h⟩

end Reversal

end HigherCat.PointedMorita.Ground
