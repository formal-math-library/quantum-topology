import Canon.CobordismProgram.CobordismCategory.Proofs.Stages.ScanTower
import Canon.CobordismProgram.Submanifolds.Proofs.MapValue
import Canon.CobordismProgram.ThomZoom.Proofs.ThetaPlanes
import Canon.HigherCat.Gamma

/-!
# Colours

`m` colours make a tangential structure out of one: `X × {1, …, m}` with the structure of the
first factor.  A map of pointed finite sets acts on members with coloured values: it drops the
points whose colour goes to the base point and recolours the others.  It commutes with
translations, scans and stabilisation and carries planes to planes.

## Main definitions

* `CobordismProgram.Collapse.changeBase g`: values moved along a partial map of bases.
* `CobordismProgram.Collapse.colours θ m`: the coloured structure.
* `CobordismProgram.Collapse.recolour θ α`: the action on members.

## Main results

* `CobordismProgram.Collapse.isFamily_recolour`
* `CobordismProgram.Collapse.recolour_id`, `CobordismProgram.Collapse.recolour_comp`
-/

open Set CategoryTheory CobordismProgram.Submanifolds CobordismProgram.Stages
open HigherCat (SegalGamma)
open scoped unitInterval

noncomputable section

namespace CobordismProgram.Collapse

/-! ### Changed members and motions -/

section Motions

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {D D' : FieldKind E}
  (c : D.Value → Option D'.Value)

/-- Changing values commutes with scans. -/
theorem bindValue_scan (a : E) (u : I) (μ : Member D) :
    bindValue c (scan a u μ) = scan a u (bindValue c μ) := by
  unfold scan
  split_ifs <;> rfl

end Motions

/-! ### Values moved along maps of bases -/

variable {d : ℕ} {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']
  {θ : C(X, TopCat.infiniteGrassmannian d)} {θ' : C(X', TopCat.infiniteGrassmannian d)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A value moved along a partial map of bases, its columns kept. -/
def changeBase (g : X → Option X') (y : (thetaKind θ E).Value) :
    Option (thetaKind θ' E).Value :=
  (g y.1).map fun x ↦ (x, y.2)

variable {g : X → Option X'} (hg : ∀ x x', g x = some x' → θ' x' = θ x)
include hg

/-- Moving values along a map over the Grassmannian keeps them admissible. -/
theorem isAdmissible_changeBase {W : Submodule ℝ E} {y : (thetaKind θ E).Value}
    {y' : (thetaKind θ' E).Value} (h : (thetaKind θ E).IsAdmissible W y)
    (hy : changeBase g y = some y') : (thetaKind θ' E).IsAdmissible W y' := by
  obtain ⟨x', hx', rfl⟩ := Option.map_eq_some_iff.1 hy
  show IsThetaValue θ' W (x', _)
  simp only [IsThetaValue, hg _ _ hx']
  exact h

/-- Families stay families along a map of bases defined on an open and closed set. -/
theorem isFamily_changeBase [FiniteDimensional ℝ E] (hO : IsClopen {x | (g x).isSome})
    (hc : Continuous fun x : {x | (g x).isSome} ↦ (g x.1).get x.2) {P : Type*} [TopologicalSpace P]
    {U : Set E} {v : P → Member (thetaKind θ E)} (hv : IsFamily (thetaKind θ E) d U v) :
    IsFamily (thetaKind θ' E) d U fun s ↦ bindValue (changeBase g) (v s) := by
  have hiff : ∀ p : familyGraph v,
      (changeBase (θ' := θ') g (fieldValue v p)).isSome ↔ (fieldValue v p).1 ∈ {x | (g x).isSome} :=
    fun p ↦ iff_of_eq (congrArg (· = true) Option.isSome_map)
  have hpt : Continuous fun p : familyGraph v ↦ ((fieldValue v p).1 : X) :=
    continuous_fst.comp hv.continuous_value
  refine hv.bindValue ?_ ?_ fun W y y' h hy ↦ isAdmissible_changeBase hg h hy
  · convert hO.preimage hpt using 1
    exact ext hiff
  · let k : {p : familyGraph v | (changeBase (θ' := θ') g (fieldValue v p)).isSome} →
        {x | (g x).isSome} := fun p ↦ ⟨_, (hiff p.1).1 p.2⟩
    have hk : Continuous k := (hpt.comp continuous_subtype_val).subtype_mk _
    refine ((hc.comp hk).prodMk (continuous_snd.comp (hv.continuous_value.comp
      continuous_subtype_val))).congr fun p ↦ Option.some_injective _ ?_
    show some ((g (k p).1).get (k p).2, _) = some ((changeBase g (fieldValue v p.1)).get p.2)
    rw [Option.some_get, changeBase]
    exact congrArg (Option.map fun x ↦ (x, (fieldValue v p.1).2)) (Option.some_get (k p).2)

omit hg

/-- Stabilisation commutes with moving values along a map of bases. -/
theorem bindValue_stabilise (g : X → Option X') (N : ℕ) (μ : Member (kind θ N)) :
    bindValue (changeBase (θ' := θ') g) (stabilise θ N μ) =
      stabilise θ' N (bindValue (changeBase g) μ) := by
  funext e
  simp only [stabilise, pushMember, bindValue]
  split_ifs
  · cases μ (projSucc N e) with
    | none => rfl
    | some y =>
      show (g y.1).map _ = ((g y.1).map _).map (stabValue θ' N)
      cases g y.1 <;> rfl
  · rfl

/-! ### Colours -/

variable (θ) in
/-- The structure of `m` colours: that of the first factor. -/
def colours (m : ℕ) : C(X × Fin m, TopCat.infiniteGrassmannian d) :=
  θ.comp ⟨Prod.fst, continuous_fst⟩

/-- The image of a colour under a map of pointed sets, if it is one. -/
def colourImage {m m' : ℕ} (α : @Quiver.Hom SegalGamma _ m m') (j : Fin m) : Option (Fin m') :=
  if h : α.hom.toFun j.succ = 0 then none else some ((α.hom.toFun j.succ).pred h)

/-- A colour that maps to a colour, as a point of the pointed set. -/
theorem colourImage_eq_some {m m' : ℕ} {α : @Quiver.Hom SegalGamma _ m m'} {j : Fin m}
    {k : Fin m'} : colourImage α j = some k ↔ α.hom.toFun j.succ = k.succ := by
  unfold colourImage
  split_ifs with h
  · simp [h, (Fin.succ_ne_zero k).symm]
  · rw [Option.some_inj]
    exact ⟨fun e ↦ by rw [← e]; exact (Fin.succ_pred _ h).symm,
      fun e ↦ Fin.succ_inj.1 ((Fin.succ_pred _ h).trans e)⟩

/-- The identity keeps every colour. -/
theorem colourImage_id (m : ℕ) (j : Fin m) :
    colourImage (m := m) (m' := m) (𝟙 (show SegalGamma from m)) j = some j :=
  colourImage_eq_some.2 rfl

/-- A composite moves colours in turn. -/
theorem colourImage_comp {m m' m'' : ℕ} (α : @Quiver.Hom SegalGamma _ m m')
    (β : @Quiver.Hom SegalGamma _ m' m'') (j : Fin m) :
    colourImage (α ≫ β) j = (colourImage α j).bind (colourImage β) := by
  by_cases h : α.hom.toFun j.succ = 0
  · have h' : (α ≫ β).hom.toFun j.succ = 0 :=
      (congrArg β.hom.toFun h).trans β.hom.map_point
    simp [colourImage, h, h']
  · simp only [colourImage, dif_neg h, Option.bind_some]
    have e : (α ≫ β).hom.toFun j.succ = β.hom.toFun ((α.hom.toFun j.succ).pred h).succ :=
      congrArg β.hom.toFun (Fin.succ_pred _ h).symm
    simp only [← e]

/-- The map of coloured bases of a map of pointed sets. -/
def colourMap {m m' : ℕ} (α : @Quiver.Hom SegalGamma _ m m') (p : X × Fin m) :
    Option (X × Fin m') :=
  (colourImage α p.2).map fun k ↦ (p.1, k)

/-- It is a map over the Grassmannian. -/
theorem colours_colourMap {m m' : ℕ} (α : @Quiver.Hom SegalGamma _ m m') (p : X × Fin m)
    (p' : X × Fin m') (h : colourMap α p = some p') : colours θ m' p' = colours θ m p := by
  obtain ⟨k, -, rfl⟩ := Option.map_eq_some_iff.1 h
  rfl

variable (θ) in
/-- The action of a map of pointed sets on coloured members. -/
def recolour {m m' : ℕ} (α : @Quiver.Hom SegalGamma _ m m')
    (μ : Member (thetaKind (colours θ m) E)) : Member (thetaKind (colours θ m') E) :=
  bindValue (changeBase (colourMap α)) μ

/-- The empty member stays empty. -/
theorem recolour_emptyMember {m m' : ℕ} (α : @Quiver.Hom SegalGamma _ m m') :
    recolour θ (E := E) α (emptyMember _) = emptyMember _ :=
  rfl

/-- The identity changes nothing. -/
theorem recolour_id (m : ℕ) (μ : Member (thetaKind (colours θ m) E)) :
    recolour θ (m := m) (m' := m) (𝟙 (show SegalGamma from m)) μ = μ := by
  refine Eq.trans ?_ (bindValue_some μ)
  refine congrArg (bindValue · μ) (funext fun y ↦ ?_)
  show ((colourImage (m := m) (m' := m) _ y.1.2).map _).map _ = _
  rw [colourImage_id]
  rfl

/-- Composites act in turn. -/
theorem recolour_comp {m m' m'' : ℕ} (α : @Quiver.Hom SegalGamma _ m m')
    (β : @Quiver.Hom SegalGamma _ m' m'') (μ : Member (thetaKind (colours θ m) E)) :
    recolour θ (α ≫ β) μ = recolour θ β (recolour θ α μ) := by
  refine Eq.trans ?_ (bindValue_bindValue _ _ μ).symm
  refine congrArg (bindValue · μ) (funext fun y ↦ ?_)
  show ((colourImage (α ≫ β) y.1.2).map _).map _ =
    (((colourImage α y.1.2).map _).map _).bind (changeBase (colourMap β))
  rw [colourImage_comp]
  rcases colourImage α y.1.2 with _ | k
  · rfl
  · show ((colourImage β k).map _).map _ = ((colourImage β k).map _).map _
    rcases colourImage β k with _ | k' <;> rfl

/-- Recolouring carries families to families. -/
theorem isFamily_recolour [FiniteDimensional ℝ E] {m m' : ℕ} (α : @Quiver.Hom SegalGamma _ m m')
    {P : Type*} [TopologicalSpace P] {U : Set E} {v : P → Member (thetaKind (colours θ m) E)}
    (hv : IsFamily (thetaKind (colours θ m) E) d U v) :
    IsFamily (thetaKind (colours θ m') E) d U fun s ↦ recolour θ α (v s) := by
  refine isFamily_changeBase (colours_colourMap α) ?_ ?_ hv
  · convert (isClopen_discrete {j : Fin m | (colourImage α j).isSome}).preimage
      (continuous_snd : Continuous fun p : X × Fin m ↦ p.2) using 1
    exact ext fun p ↦ by simp [colourMap]
  · have hp : ∀ p : {p : X × Fin m | (colourMap α p).isSome}, (colourImage α p.1.2).isSome :=
      fun p ↦ (congrArg (· = true) Option.isSome_map).mp p.2
    let k : {p : X × Fin m | (colourMap α p).isSome} → {j : Fin m // (colourImage α j).isSome} :=
      fun p ↦ ⟨p.1.2, hp p⟩
    have hk : Continuous k :=
      (continuous_snd.comp continuous_subtype_val).subtype_mk _
    have hj : Continuous fun p : {p : X × Fin m | (colourMap α p).isSome} ↦
        (colourImage α (k p).1).get (k p).2 :=
      (continuous_of_discreteTopology (f := fun j : {j : Fin m // (colourImage α j).isSome} ↦
        (colourImage α j.1).get j.2)).comp hk
    refine ((continuous_fst.comp continuous_subtype_val).prodMk hj).congr fun p ↦ ?_
    exact (Option.get_map).symm

end CobordismProgram.Collapse
