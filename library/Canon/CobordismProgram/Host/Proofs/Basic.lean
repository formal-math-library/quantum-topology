import Canon.CobordismGeneral.Generation.Proofs.Classes.Basic
import Canon.CobordismGeneral.Generation.Proofs.Models.Framing
import Canon.CobordismGeneral.Generation.Proofs.Models.ProfileMap
import Canon.CobordismGeneral.Values.Proofs.FrameChange.LabelReflection
import Canon.CobordismGeneral.Values.Proofs.Reverse.Subdiagrams
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.Regrid
import Canon.CobordismLow.Structured.Proofs.Assembly.Glue

/-!
# Filtered classes of labelled bordisms which contain the level models

A model whose rows have no last component is even in the last coordinate when its labels are
constant along it and have no last component, so its points without last coordinate are a wall and
its critical points lie there.  A host is, in each dimension, an increasing family of classes of
labelled bordisms which contain these models by the index of their critical points and are kept by
cutting to other intervals, by the reversal of a lower time and by the reflection of another
coordinate.  The members by which the values of theories on walls are computed lie in every host.

## Main definitions

* `CobordismProgram.Host`: the classes.
* `CobordismProgram.Host.filtration`: their names as a filtration.
-/

open CategoryTheory Simplicial Opposite Canon Canon.Bordism HigherCat CobordismLow
open CobordismLow.Opens (fieldBord)
open CobordismGeneral CobordismGeneral.Generation
open CobordismGeneral.Values (timeReversal frameReflection)
open CobordismGeneral.Generation (IsProfileModel timedRows modelForm standardFrame)

noncomputable section

namespace CobordismProgram

/-- Framing vectors without last component. -/
def IsLevelFraming {P : Type} [TopologicalSpace P] {k d : ℕ}
    (B : C(P, FramingSpace k (d + 1))) : Prop :=
  ∀ p i, (B p).1 i (Fin.last d) = 0

/-- Labels constant along the members and without last component. -/
def IsLevelLabel {P : Type} [TopologicalSpace P] {d : ℕ}
    (tag : C(Coord (d + 1) × P, Fin (d + 1) → Coord (d + 1))) : Prop :=
  ∀ u p, tag (u, p) = tag (0, p) ∧ ∀ i, tag (u, p) i (Fin.last d) = 0

/-- The label by the framing vectors of a level framing is level. -/
theorem IsLevelFraming.isLevelLabel_framingLabel {P : Type} [TopologicalSpace P] {k d : ℕ}
    {B : C(P, FramingSpace k (d + 1))} (hB : IsLevelFraming B) :
    IsLevelLabel (framingLabel B) := fun u p ↦
  ⟨rfl, fun i ↦ by
    simp only [framingLabel, ContinuousMap.coe_mk]
    split
    · exact hB p _
    · rfl⟩

/-- A multiple of a level label by a function of the parameter is level. -/
theorem IsLevelLabel.of_smul {P : Type} [TopologicalSpace P] {d : ℕ}
    {tag tag' : C(Coord (d + 1) × P, Fin (d + 1) → Coord (d + 1))} (h : IsLevelLabel tag)
    (s : P → ℝ) (e : ∀ u p, tag' (u, p) = s p • tag (u, p)) : IsLevelLabel tag' := fun u p ↦ by
  obtain ⟨h1, h2⟩ := h u p
  exact ⟨by rw [e, e, h1], fun i ↦ by simp [e, h2]⟩

/-- An increasing family of classes of labelled bordisms in each dimension which contain the level
models by their index and are kept by regridding, reversals and reflections. -/
class Host where
  /-- The classes. -/
  sub : ∀ n, ℕ → Local.Sub (fieldBord (labelType (n + 1)))
  /-- They increase. -/
  mono : ∀ n, Monotone (sub n)
  /-- A member cut to other intervals is a member. -/
  regrid : ∀ {n K : ℕ} {d : Local.Index (n + 1)} {l l' : SimplexCategoryᵒᵖ}
    {σ : ((fieldBord (labelType (n + 1))).obj d).obj l}
    {c : C(Canon.TopologicalSimplex l'.unop.len, Canon.TopologicalSimplex l.unop.len)}
    {J : IntervalGrid (fun r ↦ (d.2.unop r).len) l'.unop.len}
    (hJ : Sites.IsRegridding
      (σ : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _) c J),
    (sub n K).Mem σ → (sub n K).Mem ((Sites.regrid hJ :) :
      ((fieldBord (labelType (n + 1))).obj d).obj l')
  /-- The models which are level along a simplex of parameters, with critical points of the
  index, give members. -/
  profile_along : ∀ {n k c K : ℕ} {P : Type} [TopologicalSpace P] [T2Space P] {d : Local.Index (n +
      1)}
    {l : SimplexCategoryᵒᵖ} {D : MovingGrid P fun r ↦ (d.2.unop r).len}
    {B : C(P, FramingSpace k (n + 1))} {μ : (Fin n → ℝ) × P → ℝ}
    {o : Option (Fin (Bridge.toCanonGamma.obj d.1).card)}
    (h : IsProfileModel D (timedRows B) μ (modelForm B c) (standardFrame n P) o)
    {tag : C(Coord (n + 1) × P, Fin (n + 1) → Coord (n + 1))}
    (g : C(Canon.TopologicalSimplex l.unop.len, P)),
    IsLevelFraming (B.comp g) → IsLevelLabel (tag.comp ((ContinuousMap.id _).prodMap g)) →
      HasCriticalPointsIn (CriticalData.IsInFiltration K)
          (h.family tag.continuous.continuousOn g (a := l.unop)) →
        (sub n K).Mem ((h.family tag.continuous.continuousOn g :) :
          ((fieldBord (labelType (n + 1))).obj d).obj l)
  /-- The reversal of a lower time keeps members. -/
  reversal : ∀ {n K : ℕ} {i : Fin (n + 1)}, i ≠ Fin.last n →
    ∀ {d : Local.Index (n + 1)} {l : SimplexCategoryᵒᵖ}
      (z : ((fieldBord (labelType (n + 1))).obj d).obj l),
      (sub n K).Mem z → (sub n K).Mem (((timeReversal i).app d).app l z)
  /-- The reflection of another coordinate with another frame vector keeps members. -/
  reflection : ∀ {n K : ℕ} (j : ℕ) {r : Fin (n + 1)}, j ≠ n + 1 → r ≠ Fin.last n →
    ∀ {d : Local.Index (n + 1)} {l : SimplexCategoryᵒᵖ}
      (z : ((fieldBord (labelType (n + 1))).obj d).obj l),
      (sub n K).Mem z → (sub n K).Mem (((frameReflection j r).app d).app l z)

namespace Host

variable [H : Host] {n : ℕ}

/-- The filtration of a host. -/
abbrev filtration (n k : ℕ) : Local.Sub (fieldBord (labelType (n + 1))) :=
  H.sub n k

/-- The filtration increases. -/
theorem monotone_filtration : Monotone (filtration n) :=
  H.mono n

/-- A level model with critical points of the index gives members. -/
theorem profile {k c K : ℕ} {P : Type} [TopologicalSpace P] [T2Space P]
    {d : Local.Index (n + 1)} {l : SimplexCategoryᵒᵖ} {D : MovingGrid P fun r ↦ (d.2.unop r).len}
    {B : C(P, FramingSpace k (n + 1))} {μ : (Fin n → ℝ) × P → ℝ}
    {o : Option (Fin (Bridge.toCanonGamma.obj d.1).card)}
    (h : IsProfileModel D (timedRows B) μ (modelForm B c) (standardFrame n P) o)
    {tag : C(Coord (n + 1) × P, Fin (n + 1) → Coord (n + 1))} (hB : IsLevelFraming B)
    (htag : IsLevelLabel tag) (g : C(Canon.TopologicalSimplex l.unop.len, P))
    (hQ : HasCriticalPointsIn (CriticalData.IsInFiltration K)
      (h.family tag.continuous.continuousOn g (a := l.unop))) :
    (H.sub n K).Mem ((h.family tag.continuous.continuousOn g :) :
      ((fieldBord (labelType (n + 1))).obj d).obj l) :=
  H.profile_along h g (fun p ↦ hB (g p)) (fun u p ↦ htag u (g p)) hQ

/-- The filtration of a host, in a dimension found from the data. -/
abbrev criticalSub (k : ℕ) : Local.Sub (fieldBord (labelType (n + 1))) :=
  H.sub n k

end Host

end CobordismProgram
