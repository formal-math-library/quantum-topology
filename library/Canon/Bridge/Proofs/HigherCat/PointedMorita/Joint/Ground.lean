import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.SnakeTransport
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.SquareNormal
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Joint.DataMap

/-!
# Partners over the ground calculus

A ground is a calculus of squares with a strict map from a calculus whose arrows are paths. Over
it a reversal is a strict map of the lower calculus which gives every point a
partner, with caps and cups above whose snakes are invertible and which are natural along paths of
points.  Then an edge joined to a point by a path has as partner the image of its reversal.

## Main definitions and results

* `HigherCat.PointedMorita.Ground`, `Ground.Hom`
* `HigherCat.PointedMorita.Ground.Duals`, `Ground.Duals.exists_map`
* `HigherCat.PointedMorita.Ground.Reversal`, `Ground.Reversal.exists_partner`
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat.PointedMorita

open SquareData

/-- A calculus of squares over a calculus of paths. -/
structure Ground : Type (u + 1) where
  /-- The calculus of paths. -/
  base : SquareCalculus.{u}
  /-- The calculus of cells. -/
  cells : SquareCalculus.{u}
  /-- The cell of a path. -/
  U : base.toSquareData.Hom cells.toSquareData
  /-- The paths below. -/
  paths : PathClass base
  /-- The paths among the cells. -/
  cellPaths : PathClass cells
  isPath_U {n : ℕ} {f : base.Mor n} : paths.IsPath f → cellPaths.IsPath (U.mor f)

namespace Ground

variable {G G' : Ground.{u}}

/-- A map of grounds. -/
structure Hom (G G' : Ground.{u}) : Type u where
  /-- The map of the calculi of paths. -/
  base : G.base.toSquareData.Hom G'.base.toSquareData
  /-- The map of the calculi of cells. -/
  cells : G.cells.toSquareData.Hom G'.cells.toSquareData
  ob_U {n : ℕ} (x : G.base.Ob n) : G'.U.ob (base.ob x) = cells.ob (G.U.ob x)
  mor_U {n : ℕ} (f : G.base.Mor n) : G'.U.mor (base.mor f) = cells.mor (G.U.mor f)
  isPath_base {n : ℕ} {f : G.base.Mor n} : G.paths.IsPath f → G'.paths.IsPath (base.mor f)
  isPath_cells {n : ℕ} {f : G.cells.Mor n} :
    G.cellPaths.IsPath f → G'.cellPaths.IsPath (cells.mor f)

/-- The composite of two maps of grounds. -/
@[simps]
def Hom.comp {G'' : Ground.{u}} (F : G.Hom G') (F' : G'.Hom G'') : G.Hom G'' where
  base := F.base.comp F'.base
  cells := F.cells.comp F'.cells
  ob_U x := (F'.ob_U _).trans (congrArg F'.cells.ob (F.ob_U x))
  mor_U f := (F'.mor_U _).trans (congrArg F'.cells.mor (F.mor_U f))
  isPath_base h := F'.isPath_base (F.isPath_base h)
  isPath_cells h := F'.isPath_cells (F.isPath_cells h)

variable (G) in
/-- Duals of an object with partner, companions and unit composite below. -/
structure Duals (B : G.base.Ob 0) : Type u where
  /-- The duals among the cells. -/
  duals : ObjectDuals G.cellPaths (G.U.ob B)
  /-- The partner. -/
  σB : G.base.Ob 0
  /-- The companion of the evaluation. -/
  e₁ : G.base.Ob 1
  /-- The companion of the coevaluation. -/
  c₁ : G.base.Ob 1
  ob_σB : G.U.ob σB = duals.σB
  ob_e₁ : G.U.ob e₁ = duals.e₁
  ob_c₁ : G.U.ob c₁ = duals.c₁
  e₁₀ : G.base.res (vtx ![0]) e₁ = G.base.ten B σB
  c₁₁ : G.base.res (vtx ![1]) c₁ = G.base.ten σB B
  hasUnitPath : G.paths.HasUnitPath B (G.base.ten (G.base.deg 1 B) c₁)
    (G.base.ten e₁ (G.base.deg 1 B))

/-- Maps carry duals of objects. -/
theorem Duals.exists_map {B : G.base.Ob 0} (L : G.Duals B) (F : G.Hom G') :
    ∃ L' : G'.Duals (F.base.ob B), L'.σB = F.base.ob L.σB ∧ L'.e₁ = F.base.ob L.e₁ ∧
      L'.c₁ = F.base.ob L.c₁ ∧ L'.duals.e = F.cells.mor L.duals.e := by
  obtain ⟨D, hσ, he₁, hc₁, he⟩ : ∃ D : ObjectDuals G'.cellPaths (G'.U.ob (F.base.ob B)),
      D.σB = F.cells.ob L.duals.σB ∧ D.e₁ = F.cells.ob L.duals.e₁ ∧
      D.c₁ = F.cells.ob L.duals.c₁ ∧ D.e = F.cells.mor L.duals.e := by
    rw [F.ob_U]
    exact ⟨L.duals.map F.cells F.isPath_cells, rfl, rfl, rfl, rfl⟩
  have hK := L.hasUnitPath.map F.base F.isPath_base
  rw [F.base.ob_ten, F.base.ob_ten, F.base.ob_deg] at hK
  exact ⟨⟨D, F.base.ob L.σB, F.base.ob L.e₁, F.base.ob L.c₁,
    by rw [F.ob_U, L.ob_σB, hσ], by rw [F.ob_U, L.ob_e₁, he₁], by rw [F.ob_U, L.ob_c₁, hc₁],
    by rw [← F.base.ob_res, L.e₁₀, F.base.ob_ten],
    by rw [← F.base.ob_res, L.c₁₁, F.base.ob_ten], hK⟩, rfl, rfl, rfl, he⟩

variable (G) in
/-- A strict reversal below, with caps and cups of points above, natural along paths of points. -/
structure Reversal : Type u where
  /-- The reversal. -/
  σ : G.base.toSquareData.Hom G.base.toSquareData
  isPath_σ {n : ℕ} {f : G.base.Mor n} : G.paths.IsPath f → G.paths.IsPath (σ.mor f)
  /-- The chains with a cap and a cup. -/
  IsPoint {n : ℕ} : G.base.Ob n → Prop
  /-- The cap. -/
  cap {n : ℕ} : G.base.Ob n → G.cells.Mor n
  /-- The cup. -/
  cup {n : ℕ} : G.base.Ob n → G.cells.Mor n
  isPoint_res (v : ⦋0⦌ ⟶ ⦋1⦌) {x : G.base.Ob 1} : IsPoint x → IsPoint (G.base.res v x)
  cap_res (v : ⦋0⦌ ⟶ ⦋1⦌) {x : G.base.Ob 1} : IsPoint x →
    G.cells.resM v (cap x) = cap (G.base.res v x)
  src_cap {n : ℕ} {x : G.base.Ob n} : IsPoint x →
    G.cells.src (cap x) = G.cells.ten (G.U.ob x) (G.U.ob (σ.ob x))
  tgt_cap {n : ℕ} {x : G.base.Ob n} : IsPoint x → G.cells.tgt (cap x) = G.cells.unit n
  src_cup {n : ℕ} {x : G.base.Ob n} : IsPoint x → G.cells.src (cup x) = G.cells.unit n
  tgt_cup {n : ℕ} {x : G.base.Ob n} : IsPoint x →
    G.cells.tgt (cup x) = G.cells.ten (G.U.ob (σ.ob x)) (G.U.ob x)
  snake {n : ℕ} {x : G.base.Ob n} : IsPoint x → ∀ h, G.cells.IsIso
    (G.cells.comp (G.cells.tenM (G.cells.one (G.U.ob x)) (cup x))
      (G.cells.tenM (cap x) (G.cells.one (G.U.ob x))) h)
  snake' {n : ℕ} {x : G.base.Ob n} : IsPoint x → ∀ h, G.cells.IsIso
    (G.cells.comp (G.cells.tenM (cup x) (G.cells.one (G.U.ob (σ.ob x))))
      (G.cells.tenM (G.cells.one (G.U.ob (σ.ob x))) (cap x)) h)
  comp_cap {x y : G.base.Ob 0} {t : G.base.Mor 0} : IsPoint x → IsPoint y →
    G.paths.IsPath t → G.base.src t = x → G.base.tgt t = y →
    ∀ h, G.cells.comp (G.cells.tenM (G.U.mor t) (G.U.mor (σ.mor t))) (cap y) h = cap x

namespace Reversal

variable (R : G.Reversal)

/-- A map keeping points, reversals and caps. -/
structure IsMap (R' : G'.Reversal) (F : G.Hom G') : Prop where
  isPoint {n : ℕ} {x : G.base.Ob n} : R.IsPoint x → R'.IsPoint (F.base.ob x)
  ob_σ {n : ℕ} (x : G.base.Ob n) : F.base.ob (R.σ.ob x) = R'.σ.ob (F.base.ob x)
  mor_cap {n : ℕ} {x : G.base.Ob n} : R.IsPoint x →
    F.cells.mor (R.cap x) = R'.cap (F.base.ob x)

/-- Composites of such maps are such maps. -/
theorem IsMap.comp {G'' : Ground.{u}} {R : G.Reversal} {R' : G'.Reversal} {R'' : G''.Reversal} {F : G.Hom G'}
    {F' : G'.Hom G''} (h : R.IsMap R' F) (h' : R'.IsMap R'' F') : R.IsMap R'' (F.comp F') :=
  ⟨fun hx => h'.isPoint (h.isPoint hx),
    fun x => (congrArg F'.base.ob (h.ob_σ x)).trans (h'.ob_σ _),
    fun hx => (congrArg F'.cells.mor (h.mor_cap hx)).trans (h'.mor_cap (h.isPoint hx))⟩

/-- The reversal of an edge joined to a point is a partner of it, with squares over the
evaluations and coevaluations at its ends. -/
theorem exists_partner {a b : G.base.Ob 0} (DA : G.Duals a) (DB : G.Duals b)
    (ha : R.IsPoint a) (hb : R.IsPoint b) (σA : DA.σB = R.σ.ob a) (eA : DA.duals.e = R.cap a)
    (σB : DB.σB = R.σ.ob b) (eB : DB.duals.e = R.cap b) {X M : G.base.Ob 1} (hX : R.IsPoint X)
    {w : G.base.Mor 1} (hw : G.paths.IsPath w) (ws : G.base.src w = X) (wt : G.base.tgt w = M)
    (M₀ : G.base.res (vtx ![0]) M = a) (M₁ : G.base.res (vtx ![1]) M = b) :
    G.base.res (vtx ![0]) (R.σ.ob M) = DA.σB ∧ G.base.res (vtx ![1]) (R.σ.ob M) = DB.σB ∧
    ∃ S T : G.cells.Mor 1, G.cells.src S = G.cells.ten (G.U.ob M) (G.U.ob (R.σ.ob M)) ∧
      G.cells.tgt S = G.cells.unit 1 ∧
      G.cells.resM (vtx ![0]) S = DA.duals.e ∧ G.cells.resM (vtx ![1]) S = DB.duals.e ∧
      G.cells.src T = G.cells.unit 1 ∧
      G.cells.tgt T = G.cells.ten (G.U.ob (R.σ.ob M)) (G.U.ob M) ∧
      G.cells.resM (vtx ![0]) T = DA.duals.c ∧ G.cells.resM (vtx ![1]) T = DB.duals.c ∧
      (∀ h, G.cells.comp (G.cells.tenM (G.cells.one (G.U.ob M)) T)
        (G.cells.tenM S (G.cells.one (G.U.ob M))) h = G.cells.one (G.U.ob M)) ∧
      ∀ h, G.cells.comp (G.cells.tenM T (G.cells.one (G.U.ob (R.σ.ob M))))
        (G.cells.tenM (G.cells.one (G.U.ob (R.σ.ob M))) S) h =
          G.cells.one (G.U.ob (R.σ.ob M)) := by
  have σ₀ : G.base.res (vtx ![0]) (R.σ.ob M) = DA.σB := by rw [← R.σ.ob_res, M₀, σA]
  have σ₁ : G.base.res (vtx ![1]) (R.σ.ob M) = DB.σB := by rw [← R.σ.ob_res, M₁, σB]
  obtain ⟨w', ww, w't, hw', ew, ew'⟩ := G.paths.exists_symm hw
  rw [ws] at w't
  rw [wt] at ww
  have hk := R.isPath_σ hw
  have hk' := R.isPath_σ hw'
  have ks : G.cells.src (G.U.mor (R.σ.mor w)) = G.U.ob (R.σ.ob X) := by
    rw [G.U.src_mor, R.σ.src_mor, ws]
  have kt : G.cells.tgt (G.U.mor (R.σ.mor w')) = G.U.ob (R.σ.ob X) := by
    rw [G.U.tgt_mor, R.σ.tgt_mor, w't]
  have wsU : G.cells.src (G.U.mor w) = G.U.ob X := by rw [G.U.src_mor, ws]
  have wtU : G.cells.tgt (G.U.mor w') = G.U.ob X := by rw [G.U.tgt_mor, w't]
  have hS : G.cells.tgt (G.cells.tenM (G.U.mor w') (G.U.mor (R.σ.mor w'))) =
      G.cells.src (R.cap X) := by
    rw [G.cells.tgt_tenM, wtU, kt, R.src_cap hX]
  have hT : G.cells.tgt (R.cup X) =
      G.cells.src (G.cells.tenM (G.U.mor (R.σ.mor w)) (G.U.mor w)) := by
    rw [R.tgt_cup hX, G.cells.src_tenM, ks, wsU]
  let D₀ : Pairing G.cells.toSquareData 1 := ⟨G.U.ob X, G.U.ob (R.σ.ob X), R.cap X, R.cup X,
    R.src_cap hX, R.tgt_cap hX, R.src_cup hX, R.tgt_cup hX⟩
  let D₁ : Pairing G.cells.toSquareData 1 := ⟨G.U.ob M, G.U.ob (R.σ.ob M),
    G.cells.comp _ _ hS, G.cells.comp _ _ hT,
    by rw [G.cells.src_comp, G.cells.src_tenM, G.U.src_mor, G.U.src_mor, R.σ.src_mor, ← ww],
    by rw [G.cells.tgt_comp, R.tgt_cap hX], by rw [G.cells.src_comp, R.src_cup hX],
    by rw [G.cells.tgt_comp, G.cells.tgt_tenM, G.U.tgt_mor, G.U.tgt_mor, R.σ.tgt_mor, wt]⟩
  obtain ⟨i, i'⟩ := D₀.isIso_snakes_transport (R.snake hX _) (R.snake' hX _)
    (G.cellPaths.isIso (G.isPath_U hw)) (G.cellPaths.isIso (G.isPath_U hw'))
    (G.cellPaths.isIso (G.isPath_U hk)) (G.cellPaths.isIso (G.isPath_U hk'))
    wsU wtU ks kt (by rw [G.U.tgt_mor, G.U.src_mor, wt, ww])
    (by rw [G.U.tgt_mor, G.U.src_mor, R.σ.tgt_mor, R.σ.src_mor, wt, ww])
    (by
      rw [← G.U.mor_comp w w' (wt.trans ww), ew, G.U.mor_one, ws])
    (by
      rw [← G.U.mor_comp (R.σ.mor w) (R.σ.mor w')
        (by rw [R.σ.tgt_mor, R.σ.src_mor, wt, ww]), ← R.σ.mor_comp w w' (wt.trans ww), ew,
        R.σ.mor_one, G.U.mor_one, ws])
    D₁ (by rw [G.U.tgt_mor, wt]) (by rw [G.U.tgt_mor, R.σ.tgt_mor, wt]) rfl rfl
  have hside : ∀ (v : ⦋0⦌ ⟶ ⦋1⦌) (c : G.base.Ob 0), R.IsPoint c → G.base.res v M = c →
      G.cells.resM v D₁.S = R.cap c := by
    intro v c hc hM
    have t := R.comp_cap (t := G.base.resM v w') hc (R.isPoint_res v hX)
      (G.paths.isPath_resM v hw') (by rw [G.base.src_resM, ← ww, hM])
      (by rw [G.base.tgt_resM, w't])
    obtain ⟨g, e⟩ := resM_comp_eq v hS
      (show G.cells.resM v (G.cells.tenM (G.U.mor w') (G.U.mor (R.σ.mor w'))) =
          G.cells.tenM (G.U.mor (G.base.resM v w')) (G.U.mor (R.σ.mor (G.base.resM v w'))) by
        rw [G.cells.resM_tenM, ← G.U.mor_resM, ← G.U.mor_resM, ← R.σ.mor_resM])
      (R.cap_res v hX)
    exact e.trans (t g)
  have S₀ : G.cells.resM (vtx ![0]) D₁.S = DA.duals.e := (hside _ a ha M₀).trans eA.symm
  have S₁ : G.cells.resM (vtx ![1]) D₁.S = DB.duals.e := (hside _ b hb M₁).trans eB.symm
  obtain ⟨T, Ts, Tt, T₀, T₁, sn, sn'⟩ := DA.duals.exists_square DB.duals
    (by rw [← G.U.ob_res, M₀]) (by rw [← G.U.ob_res, M₁])
    (by rw [← G.U.ob_res, σ₀, DA.ob_σB]) (by rw [← G.U.ob_res, σ₁, DB.ob_σB])
    D₁.src_S D₁.tgt_S S₀ S₁ D₁.src_T D₁.tgt_T (fun _ => i) (fun _ => i')
  exact ⟨σ₀, σ₁, D₁.S, T, D₁.src_S, D₁.tgt_S, S₀, S₁, Ts, Tt, T₀, T₁, sn, sn'⟩

end Reversal

end Ground

end HigherCat.PointedMorita
