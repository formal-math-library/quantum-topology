/-
Cuts of the objects of the simplex category, and operadic colimits for one direction.
-/
import Canon.InfinityCat.CompositeAlgebra.OperadicExtension
import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.Examples.OneDirection
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.CoCartesianDegenerate
import Canon.Lemmas.InfinityCat.Cylinder

/-!
# Cuts and pushforwards along a direction

The cuts of `[m]` are the pairs of the intervals `{0, …, i}` and `{i, …, m}`.  Every diagram is a
pushforward of itself along every direction.  For one direction it follows that the sums of an
operadic colimit with objects are weak operadic colimits.

## Main results

* `ComparisonTheorems.CompositeAlgebra.isCut_iff`
* `ComparisonTheorems.CompositeAlgebra.IsDeltaOperadicColimit.isWeak_of_isSum`
-/

namespace ComparisonTheorems.CompositeAlgebra

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

/-- The inclusion of the interval `{j, …, j + l}` in `[m]`, as a morphism of `Δ¹`. -/
def interval (m j l : ℕ) (h : j + l ≤ m) :
    DeltaN.of.{u} (fun _ : Fin 1 => ⦋l⦌) ⟶ DeltaN.of fun _ => ⦋m⦌ :=
  fun _ => SimplexCategory.subinterval j l h

/-- The edge of `N(Δᵒᵖ)` from `[m]` to `[l]` given by the inclusion of the interval
`{j, …, j + l}` in `[m]`. -/
def intervalEdge (m j l : ℕ) (h : j + l ≤ m) : (NDelta.{u} 1) _⦋1⦌ :=
  ComposableArrows.mk₁ (interval m j l h).op

/-- The inclusion of an interval is inert. -/
theorem isInertMap_subinterval {m j l : ℕ} (h : j + l ≤ m) :
    IsInertMap (SimplexCategory.subinterval j l h) := fun x => by
  change (x : ℕ) + j = 0 + j + x
  omega

/-- An inert morphism is the inclusion of an interval. -/
theorem eq_subinterval {l m : ℕ} {f : ⦋l⦌ ⟶ ⦋m⦌} (hf : IsInertMap f) {j : ℕ}
    (hj : ((f.toOrderHom 0 : Fin (m + 1)) : ℕ) = j) :
    ∃ h, f = SimplexCategory.subinterval j l h := by
  subst hj
  have hl : ((f.toOrderHom 0 : Fin (m + 1)) : ℕ) + l ≤ m := by
    have := hf (Fin.last l)
    have h₂ : ((f.toOrderHom (Fin.last l) : Fin (m + 1)) : ℕ) < m + 1 := Fin.isLt _
    have h₃ : ((Fin.last l : Fin (l + 1)) : ℕ) = l := rfl
    omega
  refine ⟨hl, SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => Fin.ext ?_))⟩
  exact (hf x).trans (Nat.add_comm _ _)

/-- The cuts of the objects of `Δ` are the pairs of the intervals `{0, …, i}` and
`{i, …, i + j}` in `[i + j]`. -/
theorem isCut_iff {e e' : (NDelta.{u} 1) _⦋1⦌} :
    IsCut e e' ↔ ∃ i j : ℕ, e = intervalEdge (i + j) 0 i (by omega) ∧
      e' = intervalEdge (i + j) i j le_rfl := by
  constructor
  · rintro ⟨h, hc⟩
    obtain ⟨⟨X⟩, ⟨A⟩, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    obtain ⟨⟨Y⟩, ⟨B⟩, g, rfl⟩ := ComposableArrows.mk₁_surjective e'
    obtain rfl : X = Y := Opposite.op_injective h
    have key : ∀ X : DeltaN.{u} 1, ∃ m : ℕ, X = DeltaN.of fun _ => ⦋m⦌ := fun X =>
      ⟨(X.shape 0).len, ULift.ext _ _ (funext fun k => by rw [Subsingleton.elim k 0])⟩
    obtain ⟨m, rfl⟩ := key X
    obtain ⟨i, rfl⟩ := key A
    obtain ⟨j, rfl⟩ := key B
    obtain ⟨hf, hg, h₀, h₁, h₂⟩ := hc
    replace hf : IsInertMap (f.unop 0) := hf
    replace hg : IsInertMap (g.unop 0) := hg
    obtain ⟨hi, hf'⟩ := eq_subinterval hf (congrArg Fin.val h₀)
    have hgi : (((g.unop 0).toOrderHom 0 : Fin (m + 1)) : ℕ) = i :=
      h₁.symm.trans ((hf (Fin.last i)).trans
        ((congrArg (· + i) (congrArg Fin.val h₀)).trans (Nat.zero_add i)))
    obtain ⟨hj, hg'⟩ := eq_subinterval hg hgi
    obtain rfl : i + j = m :=
      ((hg (Fin.last j)).trans (congrArg (· + j) hgi)).symm.trans (congrArg Fin.val h₂)
    have ext : ∀ {l : ℕ} {f g : DeltaN.of.{u} (fun _ : Fin 1 => ⦋l⦌) ⟶ DeltaN.of fun _ => ⦋i + j⦌},
        f 0 = g 0 → f = g := fun h => funext fun k => by rwa [Subsingleton.elim k 0]
    exact ⟨i, j, congrArg ComposableArrows.mk₁ (Quiver.Hom.unop_inj (ext hf')),
      congrArg ComposableArrows.mk₁ (Quiver.Hom.unop_inj (ext hg'))⟩
  · rintro ⟨i, j, rfl, rfl⟩
    have h₀ : 0 + i ≤ i + j := by omega
    refine ⟨rfl, isInertMap_subinterval h₀, isInertMap_subinterval (le_refl (i + j)), rfl, ?_,
      Fin.ext ?_⟩
    · change i + 0 = 0 + i
      omega
    · change j + i = i + j
      omega

/-- The object `[m]` of `N(Δᵒᵖ)`. -/
abbrev ord (m : ℕ) : (NDelta.{u} 1) _⦋0⦌ :=
  NDelta.pt fun _ => ⦋m⦌

/-! ### One direction -/

variable {n : ℕ} {C K L : SSet.{u}}

/-- A degenerate edge of the base is the identity. -/
theorem exists_σ_eq (x : (NDelta.{u} n) _⦋0⦌) :
    ∃ z, (NDelta.{u} n).σ 0 x = ComposableArrows.mk₁ (𝟙 z) := by
  obtain ⟨z, rfl⟩ := ComposableArrows.mk₀_surjective x
  exact ⟨z, nerve.σ₀_mk₀_eq z⟩

/-- Every diagram is a pushforward of itself along every direction. -/
theorem isAxisPushforward_refl {p : C ⟶ NDelta.{u} n} (hp : InnerFibration p) (k : Fin n)
    (F : L ⟶ C) : IsAxisPushforward p k F F := by
  have key : ∀ l, component (fst L Δ[1] ≫ F) l = C.σ 0 (F.app _ l) := component_fst_comp F
  refine ⟨fst _ _ ≫ F, ι₀_fst_assoc _ _, ι₁_fst_assoc _ _, fun l => ⟨?_, ?_⟩, fun l => ?_⟩
  · exact (congrArg (IsCoCartesianEdge p) (key l)).mpr (isCoCartesianEdge_σ_zero hp _)
  · obtain ⟨z, hz⟩ := exists_σ_eq (p.app _ (F.app _ l))
    change NDelta.IsActiveEdge (p.app _ (component _ l))
    rw [key, σ_naturality_apply, hz]
    exact fun _ => ⟨rfl, rfl⟩
  · obtain ⟨z, hz⟩ := exists_σ_eq (p.app _ (F.app _ l))
    rw [key, σ_naturality_apply, hz]
    exact IsIso.id _

/-- For one direction, the sums of an operadic colimit with objects are weak operadic colimits. -/
theorem IsDeltaOperadicColimit.isWeak_of_isSum {p : C ⟶ NDelta.{u} 1} (hp : InnerFibration p)
    {F H : cone K ⟶ (activePart p : SSet.{u})} (h : IsDeltaOperadicColimit p F) {X : C _⦋0⦌}
    (hH : IsSum p (F ≫ (activePart p).ι) (const X) (H ≫ (activePart p).ι) ∨
      IsSum p (const X) (F ≫ (activePart p).ι) (H ≫ (activePart p).ι)) :
    IsWeakDeltaOperadicColimit p H :=
  h.2 0 C p (𝟙 C) F H X (by rw [incl_eq_id]; exact IsPullback.of_horiz_isIso ⟨by simp⟩)
    (by rw [Category.comp_id]; exact isAxisPushforward_refl hp 0 _) hH

end ComparisonTheorems.CompositeAlgebra
