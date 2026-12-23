import Canon.Lemmas.ComplementaryLemmas.TowerLimit.Constant
import Canon.Lemmas.ComplementaryLemmas.TowerLimit.Invariance

/-!
# Homotopy limits of towers of homotopy equivalences

The graph of a tower has the natural numbers as its vertices and one edge from `k + 1` to `k` for
every `k`.  If all the maps of a tower of spaces are homotopy equivalences, then the projection of
its homotopy limit to the first stage is a homotopy equivalence.
-/

universe u v₁

open CategoryTheory ContinuousMap unitInterval

namespace ComplementaryLemmas

variable [Quiver.{v₁} ℕ] [∀ a b : ℕ, Subsingleton (a ⟶ b)] (e : ∀ k : ℕ, (k + 1 : ℕ) ⟶ (k : ℕ))
  (he : ∀ ⦃a b : ℕ⦄, (a ⟶ b) → a = b + 1)

/-- The constant tower of a space. -/
abbrev constantTower (P : TopCat.{u}) : ℕ ⥤q TopCat.{u} where
  obj _ := P
  map _ := 𝟙 P

/-- The homotopy limit of the constant tower of a space is the space of the sequences of points with
paths between consecutive ones. -/
def constantTowerHomeomorph (P : TopCat.{u}) :
    TopCat.HomotopyLimit (constantTower P) ≃ₜ HomotopyEqualizer (shiftMap P) (.id (ℕ → P)) where
  toFun p := ⟨p.pt, ⟨fun t k => p.path (e k) t, continuous_pi fun k => (p.path (e k)).continuous⟩,
    funext fun k => (p.path (e k)).source, funext fun k => (p.path (e k)).target⟩
  invFun q := ⟨q.pt, fun a b f => ⟨⟨fun t => q.path t b, (continuous_apply b).comp
    q.path.continuous⟩, (congrFun q.source b).trans (congrArg q.pt (he f).symm),
      congrFun q.target b⟩⟩
  left_inv p := homotopyLimit_ext (fun _ => rfl) fun a b f t => by
    obtain rfl := he f
    obtain rfl : f = e b := Subsingleton.elim _ _
    rfl
  right_inv _ := rfl
  continuous_toFun := (HomotopyEqualizer.lift (f := shiftMap P) (g := .id (ℕ → P))
    ⟨fun p : TopCat.HomotopyLimit (constantTower P) => p.pt,
      continuous_pi continuous_homotopyLimit_pt⟩
    ⟨fun q k => q.1.path (e k) q.2, continuous_pi fun k => continuous_homotopyLimit_path (e k)⟩
    (fun p => funext fun k => (p.path (e k)).source)
    fun p => funext fun k => (p.path (e k)).target).continuous
  continuous_invFun := continuous_homotopyLimit
    (fun v => (continuous_apply v).comp HomotopyEqualizer.continuous_pt)
    fun _ _ _ => (continuous_apply _).comp
      (HomotopyEqualizer.continuous_eval continuous_fst continuous_snd)

variable (X : ℕ ⥤q TopCat.{u})

/-- The composite of the maps of a tower from a stage down to the first one. -/
def toFirstStage : ∀ k : ℕ, C(X.obj k, X.obj 0)
  | 0 => .id _
  | k + 1 => (toFirstStage k).comp (X.map (e k)).hom

include he in
/-- **The homotopy limit of a tower of homotopy equivalences** is its first stage: the projection is
a homotopy equivalence. -/
theorem isHomotopyEquiv_homotopyLimit_projection
    (hX : ∀ k, IsHomotopyEquiv (X.map (e k)).hom) :
    IsHomotopyEquiv (⟨fun p => p.pt 0, continuous_homotopyLimit_pt 0⟩ :
      C(TopCat.HomotopyLimit X, X.obj 0)) := by
  have h₀ : ∀ k, IsHomotopyEquiv (toFirstStage e X k) := fun k => by
    induction k with
    | zero => exact isHomotopyEquiv_id _
    | succ k ih => exact isHomotopyEquiv_comp ih (hX k)
  have h₁ := isHomotopyEquiv_homotopyLimitMap (X := X) (Y := constantTower (X.obj 0))
    (φ := toFirstStage e X) (fun a b f x => by
      obtain rfl := he f
      obtain rfl : f = e b := Subsingleton.elim _ _
      rfl) h₀
  exact isHomotopyEquiv_of_homotopic (isHomotopyEquiv_comp isHomotopyEquiv_firstPoint
    (isHomotopyEquiv_comp (isHomotopyEquiv_homeomorph (constantTowerHomeomorph e he (X.obj 0))) h₁))
    (homotopic_of_eq fun _ => rfl)

end ComplementaryLemmas
