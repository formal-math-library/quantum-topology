/-
The boundary values of the maps from a simplex can be moved.
-/
import Canon.Lemmas.ComplementaryLemmas.SimplexLoops.Basic
import Canon.Lemmas.ComplementaryLemmas.TotTower.Face
import Canon.Lemmas.ComplementaryLemmas.TotTower.FirstPage
import Canon.Lemmas.ComplementaryLemmas.TotTower.OverInterval
import Canon.Lemmas.HomotopyGroup.BasepointChange

/-!
# Maps from a simplex with moving boundary values

The homotopy groups of the space of maps from a simplex with given boundary values do not change
when the boundary values move.

## Main definitions

* `ComplementaryLemmas.movingFillings`: the maps with the boundary values at some time, with the time.

## Main results

* `ComplementaryLemmas.fillingAt_bijective`: the maps at one time have the same homotopy groups.
-/

universe u

open CategoryTheory DeltaGeneratedQuillen
open scoped unitInterval Topology Topology.Homotopy

noncomputable section

namespace ComplementaryLemmas

variable {m : ℕ} {Z : Type u} [TopologicalSpace Z] (B : C(I, C(stdSimplex ℝ (Fin (m + 1)), Z)))

/-- The times `t` with the maps `Δᵐ → Z` that have the boundary values of `B t`. -/
abbrev movingFillings : Type u :=
  {x : I × C(stdSimplex ℝ (Fin (m + 1)), Z) // ∀ w, (∃ i, w i = 0) → x.2 w = B x.1 w}

/-- The time of a map with moving boundary values. -/
def fillingTime : C(movingFillings B, I) := ⟨fun x => x.1.1, by fun_prop⟩

/-- The time of a map with moving boundary values is a fibration. -/
theorem isSerreFibration_fillingTime : IsSerreFibration (fillingTime B) := by
  intro n g H hH
  obtain ⟨K, hK0, hKB⟩ := exists_extension_simplex
    ⟨fun x => (g x.1).1.2 x.2, continuous_eval.comp ((continuous_snd.comp
      (continuous_subtype_val.comp (g.continuous.comp continuous_fst))).prodMk continuous_snd)⟩
    ⟨fun q => B (H (q.1.1, q.2)) q.1.2, continuous_eval.comp ((B.continuous.comp
      (H.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))⟩
    (fun c z => (congrArg (fun t => B t z.1) (hH c)).trans ((g c).2 z.1 z.2).symm)
  let e : C((I^(Fin n)) × I, C(stdSimplex ℝ (Fin (m + 1)), Z)) :=
    ContinuousMap.curry ⟨fun x => K ((x.1.1, x.2), x.1.2), by fun_prop⟩
  exact ⟨⟨fun q => ⟨(H q, e q), fun w hw => hKB q.1 ⟨w, hw⟩ q.2⟩,
    Continuous.subtype_mk (H.continuous.prodMk e.continuous) _⟩, fun c => Subtype.ext
      (Prod.ext (hH c) (ContinuousMap.ext fun z => hK0 (c, z))), rfl⟩

variable {B} {t : I} {β : C(stdSimplex ℝ (Fin (m + 1)), Z)}
  (h : ∀ w, (∃ i, w i = 0) → β w = B t w)

/-- The maps with the boundary values at a given time among those with moving boundary values. -/
def fillingAt : simplexFillings β ⟶ ⟨movingFillings B, ⟨(t, β), h⟩⟩ :=
  ⟨⟨fun g => ⟨(t, g.1), fun w hw => (g.2 w hw).trans (h w hw)⟩, Continuous.subtype_mk
    (continuous_const.prodMk continuous_subtype_val) _⟩, rfl⟩

/-- A map with the boundary values at the time of the base point, without the time. -/
def ofLevel :
    levelFibre (X := ⟨movingFillings B, ⟨(t, β), h⟩⟩) (fillingTime B) ⟶ simplexFillings β :=
  ⟨⟨fun x => ⟨x.1.1.2, fun w hw => (x.1.2 w hw).trans
      ((congrArg (fun s => B s w) x.2).trans (h w hw).symm)⟩, Continuous.subtype_mk
    (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)) _⟩, rfl⟩

/-- The maps with the boundary values at one time have the homotopy groups of the maps with moving
boundary values. -/
theorem fillingAt_bijective (n : ℕ) : Function.Bijective (basedHomotopyMap (fillingAt h) n) := by
  let f : simplexFillings β ⟶ levelFibre (X := ⟨movingFillings B, ⟨(t, β), h⟩⟩) (fillingTime B) :=
    ⟨⟨fun g => ⟨(fillingAt h).1 g, rfl⟩, (fillingAt h).1.continuous.subtype_mk _⟩, rfl⟩
  have h₁ : Function.Bijective (basedHomotopyMap f n) :=
    bijective_basedHomotopyMap (f := f) (g := ofLevel h) rfl (Subtype.ext (ContinuousMap.ext
      fun x => Subtype.ext (Subtype.ext (Prod.ext x.2.symm rfl)))) n
  have h₂ := (levelInclusion_bijective (X := ⟨movingFillings B, ⟨(t, β), h⟩⟩)
    (isSerreFibration_fillingTime B) n).comp h₁
  rwa [show basedHomotopyMap (fillingAt h) n = _ from funext
    (basedHomotopyMap_comp f (levelInclusion (X := ⟨movingFillings B, ⟨(t, β), h⟩⟩) _) n)]

variable {β' : C(stdSimplex ℝ (Fin (m + 1)), Z)} (h₀ : B 0 = β) (h₁ : B 1 = β')

/-- The path of the moving boundary values. -/
def fillingPath : Path (X := movingFillings B) ⟨(0, β), fun w _ => DFunLike.congr_fun h₀.symm w⟩
    ⟨(1, β'), fun w _ => DFunLike.congr_fun h₁.symm w⟩ where
  toFun t := ⟨(t, B t), fun _ _ => rfl⟩
  continuous_toFun := Continuous.subtype_mk (continuous_id.prodMk B.continuous) _
  source' := Subtype.ext (Prod.ext rfl h₀)
  target' := Subtype.ext (Prod.ext rfl h₁)

/-- When the boundary values move from those of `β` to those of `β'`, the homotopy groups of the
spaces of maps with these boundary values are identified. -/
def moveFillings (n : ℕ) : π_ n (simplexFillings β) (simplexFillings β).base ≃
    π_ n (simplexFillings β') (simplexFillings β').base :=
  (Equiv.ofBijective _ (fillingAt_bijective _ n)).trans
    ((transportEquiv (fillingPath h₀ h₁) n).symm.trans
      (Equiv.ofBijective _ (fillingAt_bijective _ n)).symm)

/-- In positive degrees the identification is a homomorphism. -/
theorem moveFillings_mul (n : ℕ) (x y : π_ (n + 1) (simplexFillings β) (simplexFillings β).base) :
    moveFillings h₀ h₁ (n + 1) (x * y) =
      moveFillings h₀ h₁ (n + 1) x * moveFillings h₀ h₁ (n + 1) y :=
  map_mul ((MulEquiv.ofBijective (basedHomotopyHom (fillingAt _) n)
    (fillingAt_bijective _ (n + 1))).trans ((transportMulEquiv (fillingPath h₀ h₁) n).symm.trans
      (MulEquiv.ofBijective (basedHomotopyHom (fillingAt _) n)
        (fillingAt_bijective _ (n + 1))).symm)) x y

/-- The identification follows a cube of maps whose boundary values move. -/
theorem moveFillings_eq {n : ℕ} {δ : Ω^ (Fin n) (simplexFillings β) (simplexFillings β).base}
    {δ' : Ω^ (Fin n) (simplexFillings β') (simplexFillings β').base}
    (H : C(I × I^(Fin n), C(stdSimplex ℝ (Fin (m + 1)), Z)))
    (hB : ∀ t c w, (∃ i, w i = 0) → H (t, c) w = B t w)
    (hc : ∀ t, ∀ c ∈ Cube.boundary (Fin n), H (t, c) = B t)
    (hδ : ∀ c, H (0, c) = (δ c).1) (hδ' : ∀ c, H (1, c) = (δ' c).1) :
    moveFillings h₀ h₁ n (Quotient.mk' δ) = Quotient.mk' δ' := by
  refine (Equiv.symm_apply_eq (Equiv.ofBijective _ (fillingAt_bijective _ n))).2
    ((Equiv.symm_apply_eq (transportEquiv (fillingPath h₀ h₁) n)).2 (Eq.symm ?_))
  exact transport_eq_of_alongPath ⟨⟨fun q => ⟨(q.1, H q), hB q.1 q.2⟩,
    Continuous.subtype_mk (continuous_fst.prodMk H.continuous) _⟩, fun c => Subtype.ext
      (Prod.ext rfl (hδ c)), fun c => Subtype.ext (Prod.ext rfl (hδ' c)), fun t c h =>
        Subtype.ext (Prod.ext rfl (hc t c h))⟩

/-- If the boundary values do not move, the identification is the identity. -/
theorem moveFillings_const (hB : ∀ t, B t = β) (n : ℕ)
    (x : π_ n (simplexFillings β) (simplexFillings β).base) :
    moveFillings (hB 0) (hB 1) n x = x := by
  induction x using Quotient.inductionOn with
  | _ δ =>
    exact moveFillings_eq _ _ ⟨fun q => (δ q.2).1, continuous_subtype_val.comp
      (δ.1.continuous.comp continuous_snd)⟩ (fun t c w hw => ((δ c).2 w hw).trans
        (DFunLike.congr_fun (hB t).symm w)) (fun t c hc => (congrArg Subtype.val (δ.2 c hc)).trans
          (hB t).symm) (fun _ => rfl) fun _ => rfl

end ComplementaryLemmas
