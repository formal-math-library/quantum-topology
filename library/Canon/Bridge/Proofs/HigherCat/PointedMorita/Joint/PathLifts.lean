import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.UnitComposite

/-!
# Paths between chains with equal faces

A class of paths has lifts when paths between the faces of two chains which agree on the common
face are the faces of a path.  Families inherit this from the weak calculus.  With lifts, a chain
of three edges whose middle edge is degenerate up to a path with identity sides and whose outer
edges have a unit composite has a long edge which is degenerate up to a path with identity sides.

## Main results

* `HigherCat.PointedMorita.WeakCalculus.hasLifts_pathClass`
* `HigherCat.PointedMorita.PathClass.HasUnitPath.exists_path_long`
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat.PointedMorita

namespace PathClass

variable {C : SquareCalculus.{u}}

/-- Paths between the faces of two chains agreeing on the common face are the faces of a path. -/
def HasLifts (P : PathClass C) : Prop :=
  ∀ {a b c n : ℕ} {θ : ⦋a⦌ ⟶ ⦋n⦌} {φ : ⦋b⦌ ⟶ ⦋n⦌} {γ : ⦋c⦌ ⟶ ⦋a⦌} {δ : ⦋c⦌ ⟶ ⦋b⦌},
    IsCover θ φ γ δ → ∀ (x y : C.Ob n) (f : C.Mor a) (g : C.Mor b), P.IsPath f → P.IsPath g →
      C.src f = C.res θ x → C.tgt f = C.res θ y → C.src g = C.res φ x → C.tgt g = C.res φ y →
      C.resM γ f = C.resM δ g →
      ∃ w, P.IsPath w ∧ C.src w = x ∧ C.tgt w = y ∧ C.resM θ w = f ∧ C.resM φ w = g

open SquareData

variable {P : PathClass C}

/-- The long edge of a chain of three edges: the outer ones have a unit composite and the middle
one is degenerate up to a path with identity sides. -/
theorem HasUnitPath.exists_path_long (hP : P.HasLifts) {x : C.Ob 0} {h₁ h₂ : C.Ob 1}
    (hK : P.HasUnitPath x h₁ h₂) {Q : C.Ob 3} {y : C.Ob 0} {μ : C.Mor 1}
    (q₁ : C.res (vtx ![0, 1]) Q = h₁) (q₂ : C.res (vtx ![2, 3]) Q = h₂)
    (hμ : P.IsPath μ) (μs : C.src μ = C.res (vtx ![1, 2]) Q) (μt : C.tgt μ = C.deg 1 y)
    (μ₀ : C.resM (vtx ![0]) μ = C.one y) (μ₁ : C.resM (vtx ![1]) μ = C.one y) :
    ∃ q, P.IsPath q ∧ C.src q = C.res (vtx ![0, 3]) Q ∧ C.tgt q = C.deg 1 x ∧
      C.resM (vtx ![0]) q = C.one x ∧ C.resM (vtx ![1]) q = C.one x := by
  obtain ⟨K, κ, k₁, k₂, κs, κt, hκ, κ₀, κ₁⟩ := hK
  have hy : C.res (vtx ![1]) h₁ = y := by
    have e : C.src (C.resM (vtx ![0]) μ) = y := by rw [μ₀, C.src_one]
    rw [C.src_resM, μs, C.res_res] at e
    rw [← q₁, C.res_res]
    exact (congrArg (C.res · Q) (by decide)).trans e
  have hy' : C.res (vtx ![1]) K = y := by
    rw [← hy, ← k₁, C.res_res]
    exact congrArg (C.res · K) (by decide)
  -- the two first edges, then all three
  have c₂ : IsCover (n := 2) (vtx (m := 1) ![0, 1]) (vtx (m := 1) ![1, 2])
      (vtx (m := 0) ![1]) (vtx (m := 0) ![0]) := by
    have h := IsCover.interval 1 0 1
    convert h using 1 <;> decide
  have c₃ : IsCover (n := 3) (vtx (m := 2) ![0, 1, 2]) (vtx (m := 1) ![2, 3])
      (vtx (m := 0) ![2]) (vtx (m := 0) ![0]) := by
    have h := IsCover.interval 2 0 1
    convert h using 1 <;> decide
  obtain ⟨w₂, hw₂, w₂s, w₂t, w₂θ, w₂φ⟩ := hP c₂ (C.res (vtx ![0, 1, 2]) Q)
    (C.res (vtx ![0, 1, 1]) K) (C.one h₁) μ (P.isPath_one _) hμ
    (by rw [C.src_one, ← q₁, C.res_res]; exact congrArg (C.res · Q) (by decide))
    (by rw [C.tgt_one, ← k₁, C.res_res]; exact congrArg (C.res · K) (by decide))
    (by rw [μs, C.res_res]; exact congrArg (C.res · Q) (by decide))
    (by rw [μt, ← hy', deg, C.res_res, C.res_res]; exact congrArg (C.res · K) (by decide))
    (by rw [C.resM_one, hy, μ₀])
  have w₂₂ : C.resM (vtx ![2]) w₂ = C.one y := by
    rw [← μ₁, ← w₂φ, C.resM_resM]
    exact congrArg (C.resM · w₂) (by decide)
  obtain ⟨w₃, hw₃, w₃s, w₃t, w₃θ, w₃φ⟩ := hP c₃ Q (C.res (vtx ![0, 1, 1, 2]) K) w₂ (C.one h₂)
    hw₂ (P.isPath_one _) w₂s
    (by rw [w₂t, C.res_res]; exact congrArg (C.res · K) (by decide))
    (by rw [C.src_one, q₂])
    (by rw [C.tgt_one, ← k₂, C.res_res]; exact congrArg (C.res · K) (by decide))
    (by rw [w₂₂, C.resM_one, ← k₂, C.res_res, ← hy']; congr 2; decide)
  have hq : C.tgt (C.resM (vtx ![0, 3]) w₃) = C.src κ := by
    rw [C.tgt_resM, w₃t, κs, C.res_res]
    exact congrArg (C.res · K) (by decide)
  have e₀ : C.res (vtx ![0]) h₁ = x := by
    have e : C.src (C.resM (vtx ![0]) κ) = x := by rw [κ₀, C.src_one]
    rw [C.src_resM, κs, C.res_res] at e
    rw [← k₁, C.res_res]
    exact (congrArg (C.res · K) (by decide)).trans e
  have e₁ : C.res (vtx ![1]) h₂ = x := by
    have e : C.src (C.resM (vtx ![1]) κ) = x := by rw [κ₁, C.src_one]
    rw [C.src_resM, κs, C.res_res] at e
    rw [← k₂, C.res_res]
    exact (congrArg (C.res · K) (by decide)).trans e
  have w₀ : C.resM (vtx ![0]) (C.resM (vtx ![0, 3]) w₃) = C.one x := by
    rw [← e₀, ← C.resM_one, ← w₂θ, ← w₃θ, C.resM_resM, C.resM_resM, C.resM_resM]
    exact congrArg (C.resM · w₃) (by decide)
  have w₁ : C.resM (vtx ![1]) (C.resM (vtx ![0, 3]) w₃) = C.one x := by
    rw [← e₁, ← C.resM_one, ← w₃φ, C.resM_resM, C.resM_resM]
    exact congrArg (C.resM · w₃) (by decide)
  refine ⟨_, P.isPath_comp hq (P.isPath_resM _ hw₃) hκ, ?_, by rw [C.tgt_comp, κt], ?_, ?_⟩
  · rw [C.src_comp, C.src_resM, w₃s]
  · rw [C.resM_comp, C.comp_congr w₀ κ₀, C.comp_one']
  · rw [C.resM_comp, C.comp_congr w₁ κ₁, C.comp_one']

end PathClass

namespace WeakCalculus

variable {E : WeakCalculus.{u}} {n : ℕ}

variable (E) in
/-- Paths between the faces of two chains agreeing on the common face are the faces of a path. -/
def HasLifts : Prop :=
  ∀ {a b c n : ℕ} {θ : ⦋a⦌ ⟶ ⦋n⦌} {φ : ⦋b⦌ ⟶ ⦋n⦌} {γ : ⦋c⦌ ⟶ ⦋a⦌} {δ : ⦋c⦌ ⟶ ⦋b⦌},
    IsCover θ φ γ δ → ∀ (x y : E.Ob n) (f : E.Mor a) (g : E.Mor b), E.IsPath f → E.IsPath g →
      E.src f = E.res θ x → E.tgt f = E.res θ y → E.src g = E.res φ x → E.tgt g = E.res φ y →
      E.resM γ f = E.resM δ g →
      ∃ w, E.IsPath w ∧ E.src w = x ∧ E.tgt w = y ∧ E.resM θ w = f ∧ E.resM φ w = g

/-- A path of families between restrictions, at the chains of the whole families. -/
theorem exists_conjugatePath {a : ℕ} (θ : ⦋a⦌ ⟶ ⦋n⦌) (x y : Family E n) (f : FamilyHom E a)
    (hf : f.IsPath) (hd : f.dom = x.restrict θ) (hc : f.cod = y.restrict θ) :
    ∃ f₀, E.IsPath f₀ ∧ E.src f₀ = E.res θ (x.pt (𝟙 _)) ∧ E.tgt f₀ = E.res θ (y.pt (𝟙 _)) ∧
      ∀ {c : ℕ} (γ : ⦋c⦌ ⟶ ⦋a⦌), E.Commutes (x.cmp (γ ≫ θ) (𝟙 _)) (f.app γ) (E.resM γ f₀)
        (y.cmp (γ ≫ θ) (𝟙 _)) := by
  have h : E.tgt (x.cmp θ (𝟙 _)) = E.src (f.app (𝟙 _)) := by
    rw [x.tgt_cmp, f.src_app, hd]
    simp [Family.restrict]
  have hq := y.isPath_cmp θ (𝟙 _)
  have k : E.tgt (E.comp _ _ h) = E.src (E.symmPath hq) := by
    rw [E.tgt_comp, src_symmPath, f.tgt_app, hc, y.tgt_cmp]
    simp [Family.restrict]
  refine ⟨_, E.isPath_comp k (E.isPath_comp h (x.isPath_cmp _ _) hf) (isPath_symmPath hq),
    by rw [E.src_comp, E.src_comp, x.src_cmp], by rw [E.tgt_comp, tgt_symmPath, y.src_cmp],
    fun {c} γ => ?_⟩
  have hc' : E.Commutes (x.cmp θ (𝟙 _)) (f.app (𝟙 _)) (E.comp _ _ k) (y.cmp θ (𝟙 _)) := by
    refine ⟨h, by rw [E.tgt_comp, tgt_symmPath], ?_⟩
    rw [E.assoc _ _ _ k (tgt_symmPath hq), E.comp_congr rfl (symmPath_comp _ _), E.comp_one']
  have hn := f.natural γ (𝟙 _)
  simp only [hd, hc, Family.restrict, Category.comp_id, Category.id_comp] at hn
  have hp := (hc'.resM γ).paste hn (by rw [E.tgt_resM, x.tgt_cmp, x.src_cmp, Category.comp_id])
    (by rw [E.tgt_resM, y.tgt_cmp, y.src_cmp, Category.comp_id])
  have ex := x.cmp_comp γ θ (𝟙 _)
  have ey := y.cmp_comp γ θ (𝟙 _)
  simp only [Category.comp_id] at ex ey
  rwa [ex, ey] at hp

/-- Families have lifts of paths when the weak calculus has them. -/
theorem hasLifts_pathClass (hE : E.HasLifts) : E.pathClass.HasLifts := by
  intro a b c n θ φ γ δ hC x y f g hf hg hfs hft hgs hgt e
  change FamilyHom E a at f
  change FamilyHom E b at g
  change Family E n at x y
  obtain ⟨f₀, hf₀, f₀s, f₀t, hf'⟩ := exists_conjugatePath θ x y f hf hfs hft
  obtain ⟨g₀, hg₀, g₀s, g₀t, hg'⟩ := exists_conjugatePath φ x y g hg hgs hgt
  have eγ : E.resM γ f₀ = E.resM δ g₀ := by
    have h₁ := hf' γ
    have h₂ := hg' δ
    have e' : f.app γ = g.app δ := by
      simpa [FamilyHom.restrict] using congrArg (fun k : FamilyHom E c => k.app (𝟙 _))
        (show f.restrict γ = g.restrict δ from e)
    rw [hC.comp_eq, e'] at h₁
    exact commutes_unique_left (y.isPath_cmp _ _) h₁ h₂
  obtain ⟨w₀, hw₀, w₀s, w₀t, w₀θ, w₀φ⟩ := hE hC _ _ f₀ g₀ hf₀ hg₀ f₀s f₀t g₀s g₀t eγ
  obtain ⟨w, wd, wc, w_app⟩ := FamilyHom.exists_of_app_id x y w₀ w₀s w₀t
  have key : ∀ {l : ℕ} (χ : ⦋l⦌ ⟶ ⦋n⦌) (u : FamilyHom E l) (u₀ : E.Mor l),
      u.dom = x.restrict χ → u.cod = y.restrict χ → E.resM χ w₀ = u₀ →
      E.Commutes (x.cmp (𝟙 _ ≫ χ) (𝟙 _)) (u.app (𝟙 _)) (E.resM (𝟙 _) u₀)
        (y.cmp (𝟙 _ ≫ χ) (𝟙 _)) → w.restrict χ = u := by
    intro l χ u u₀ hud huc hu₀ hu
    refine FamilyHom.ext_id (by rw [hud, ← wd]; rfl) (by rw [huc, ← wc]; rfl) ?_
    have hw := w.commutes_app χ
    rw [wd, wc, w_app, hu₀] at hw
    rw [Category.id_comp, E.resM_id] at hu
    simpa [FamilyHom.restrict] using commutes_unique_right (x.isPath_cmp _ _) hw hu
  refine ⟨w, ?_, wd, wc, key θ f f₀ hfs hft w₀θ (hf' (𝟙 _)), key φ g g₀ hgs hgt w₀φ (hg' (𝟙 _))⟩
  change E.IsPath (w.app (𝟙 _))
  rw [w_app]
  exact hw₀

end WeakCalculus

end HigherCat.PointedMorita
