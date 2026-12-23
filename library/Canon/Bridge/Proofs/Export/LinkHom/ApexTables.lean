/-
The columns, disks and signs at the retract of the chain map cut at the apex.
-/
import Canon.Bridge.Proofs.BarNatan.TriangleSigns
import Canon.Bridge.Proofs.BarNatan.TriangleSurface
import Canon.Bridge.Proofs.ClarkMorrisonWalker.ApexFrame
import Canon.Bridge.Proofs.Export.LinkHom.ApexRows
import Canon.Lemmas.BarNatan.TriangleColumn

/-!
# The retract at the apex, on the models

Where the orthogonal layer comes first, the chain map cut at the apex, followed by the matching
backwards and any multiple of the disks out of the circle, is the projection of the first triangle.
The disks between the states of the retract and the circle join no more than arcs, and the
coefficients are the signs of the places of the corners, the apex being last.

## Main definitions and results

* `ClarkMorrisonWalker.Triangle.cornerIndex`, `slidIndex`: the places of the corners;
* `ClarkMorrisonWalker.Triangle.sum_apexMap_comp_column`: the columns;
* `ClarkMorrisonWalker.Triangle.joinsArcs_apex`: the disks;
* `ClarkMorrisonWalker.Triangle.signs_apex`, `signs_apex_mirror`: the coefficients.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory BarNatan BarNatan.TangleDiagram

namespace ClarkMorrisonWalker.Triangle

open BarNatan.OrientedTangleDiagram (stateOnes placeSign placeParity)

variable (h : Equiv.Perm (Fin 3))

/-- The place of a crossing among the corners, the apex being last. -/
def cornerIndex (x : Fin 3) : Fin 3 := if x = corner h 0 then 0 else if x = corner h 1 then 1 else 2

/-- The place of a crossing after the slide, the corners on the lowest strand exchanging theirs. -/
def slidIndex (x : Fin 3) : Fin 3 := Equiv.swap 0 1 (cornerIndex h x)

/-- The places undo the naming of the corners, and there are as many `1`-smoothings at the targets
of a state of the retract. -/
theorem cornerIndex_facts :
    (∀ x, corner h (cornerIndex h x) = x) ∧
    (∀ s, IsRetractState h s → (stateOnes (slideState h s)).card = (stateOnes s).card) ∧
    (stateOnes (triangleCircle (heights h))).card = (stateOnes (straightState h)).card ∧
    straightState h ≠ triangleCircle (heights h) := by
  revert h
  decide +kernel

/-- The signs of the places where the orthogonal layer comes last. -/
theorem signs_apex (ha : triangleCircle (heights h) (apex h) = false) (s : Fin 3 → Bool)
    (hs : IsRetractState h s) :
    placeSign (cornerIndex h) (slidIndex h) s (slideState h s) = apexSign h s ∧
      (s = straightState h →
        placeSign (cornerIndex h) (cornerIndex h) s (triangleCircle (heights h)) = 1 ∧
        placeSign (cornerIndex h) (slidIndex h) s (triangleCircle (heights h)) = apexSign h s) := by
  revert h s
  decide +kernel

/-- The signs of the places where the orthogonal layer comes first. -/
theorem signs_apex_mirror (ha : triangleCircle (heights h) (apex h) = true) (c : Fin 3 → Bool)
    (hc : IsRetractState h c) :
    placeParity (slidIndex h) (cornerIndex h) (slideState h c) c *
        placeSign (slidIndex h) (cornerIndex h) (slideState h c) c = apexSign h c ∧
      (c = straightState h →
        placeParity (cornerIndex h) (cornerIndex h) (triangleCircle (heights h)) c *
            placeSign (cornerIndex h) (cornerIndex h) (triangleCircle (heights h)) c =
          -(cubeSign inferInstance (apexEdge h false) (triangleCircle (heights h)) *
            cubeSign inferInstance (apexEdge h false) c)) := by
  revert h c
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 1024 in
/-- The disks on the models. -/
theorem joinsArcs_models_apex (s : Fin 3 → Bool) (hs : IsRetractState h s) :
    let o := heights h
    let p := fun c => s c == o c
    let q := fun c => triangleCircle o c == o c
    let t := fun c => slideState h s c == o c
    ((triModelL p).JoinsArcs (triModelR t) ∧ (triModelR t).JoinsArcs (triModelL p) ∧
      (Cobordism.disks (triModelL p) (triModelR t)).compSearch
        (Cobordism.disks (triModelR t) (triModelL p)) = Cobordism.id _) ∧
    (s = straightState h →
      (triModelL p).JoinsArcs (triModelL q) ∧ (triModelL q).JoinsArcs (triModelL p) ∧
      (triModelL p).JoinsArcs (triModelR q) ∧ (triModelR q).JoinsArcs (triModelL p)) := by
  revert h s
  decide +kernel

/-- **The disks at the retract join no more than arcs.** -/
theorem joinsArcs_apex {s : Fin 3 → Bool} (hs : IsRetractState h s) :
    let L := (TangleDiagram.triangle h).smoothing
    let R := (TangleDiagram.triangle' h).smoothing
    (L s).JoinsArcs (R (slideState h s)) ∧ (R (slideState h s)).JoinsArcs (L s) ∧
      (s = straightState h →
        (L s).JoinsArcs (L (triangleCircle (heights h))) ∧
        (L (triangleCircle (heights h))).JoinsArcs (L s) ∧
        (L s).JoinsArcs (R (triangleCircle (heights h))) ∧
        (R (triangleCircle (heights h))).JoinsArcs (L s)) := by
  obtain ⟨⟨a1, a2, -⟩, a3⟩ := joinsArcs_models_apex h s hs
  have hL := triangle_isModel h
  have hR := triangle'_isModel h
  exact ⟨Smoothing.joinsArcs_of_isModel hL hR a1, Smoothing.joinsArcs_of_isModel hR hL a2,
    fun e => ⟨Smoothing.joinsArcs_of_isModel hL hL (a3 e).1,
      Smoothing.joinsArcs_of_isModel hL hL (a3 e).2.1,
      Smoothing.joinsArcs_of_isModel hL hR (a3 e).2.2.1,
      Smoothing.joinsArcs_of_isModel hR hL (a3 e).2.2.2⟩⟩

/-- The matching is inverted by disks. -/
theorem disks_comp_disks_slideState {s : Fin 3 → Bool} (hs : IsRetractState h s) :
    Cob3l.homMk (Cobordism.disks ((TangleDiagram.triangle h).smoothing s)
        ((TangleDiagram.triangle' h).smoothing (slideState h s))) ≫
      Cob3l.homMk (Cobordism.disks ((TangleDiagram.triangle' h).smoothing (slideState h s))
        ((TangleDiagram.triangle h).smoothing s)) =
      𝟙 (Cob3l.of ((TangleDiagram.triangle h).smoothing s)) :=
  (triangle_isModel h).disks_comp_disks (triangle'_isModel h) s _
    (joinsArcs_models_apex h s hs).1.2.2

/-- The matching squares its signs to one. -/
theorem apexSign_mul_self (s : Fin 3 → Bool) : apexSign h s * apexSign h s = 1 := by
  revert h s
  decide +kernel

/-- **The columns.**  Followed by the matching backwards and any multiple of disks out of the
circle, the chain map cut at the apex is the projection of the first triangle. -/
theorem sum_apexMap_comp_column (ha : triangleCircle (heights h) (apex h) = true)
    {c : Fin 3 → Bool} (hc : IsRetractState h c) (s : Fin 3 → Bool) (k : ℤ)
    {C : ∀ u : Fin 3 → Bool, Cob3l.of ((TangleDiagram.triangle' h).smoothing u) ⟶
      Cob3l.of ((TangleDiagram.triangle h).smoothing c)}
    (hC : ∀ u, C u = if u = slideState h c then
        apexSign h c • Cob3l.homMk (Cobordism.disks ((TangleDiagram.triangle' h).smoothing u)
          ((TangleDiagram.triangle h).smoothing c))
      else if u = triangleCircle (heights h) ∧ c = straightState h then
        k • Cob3l.homMk (Cobordism.disks ((TangleDiagram.triangle' h).smoothing u)
          ((TangleDiagram.triangle h).smoothing c))
      else 0) :
    ∑ u : Fin 3 → Bool, apexMap h s u ≫ C u =
      cubeDelta (fun u => Cob3l.of ((TangleDiagram.triangle h).smoothing u)) s c +
        if s = triangleCircle (heights h) ∧ c = straightState h then
          (-(cubeSign inferInstance (apexEdge h false) (triangleCircle (heights h)) *
              cubeSign inferInstance (apexEdge h false) c)) •
            Cob3l.homMk (Cobordism.disks ((TangleDiagram.triangle h).smoothing s)
              ((TangleDiagram.triangle h).smoothing c))
        else 0 := by
  obtain ⟨hτ, hττ, hτp⟩ := slideState_retract h c hc
  obtain ⟨hpp, hεp, -⟩ := apex_signs h
  rw [if_pos ha] at hεp
  have hε := apexSign_mul_self h c
  have hback := disks_comp_disks_slideState h hc
  have hall := isRetractState_iff_not_contracted h
  refine (Finset.sum_congr rfl fun u _ => congrArg (_ ≫ ·) ((hC u).trans (?_ : _ =
    apexSign h c • ((cubeDelta (fun u => Cob3l.of ((TangleDiagram.triangle' h).smoothing u)) u
        (slideState h c) +
      if u = triangleCircle (heights h) ∧ slideState h c = straightState h then
        (-k) • Cob3l.homMk (Cobordism.disks ((TangleDiagram.triangle' h).smoothing u)
          ((TangleDiagram.triangle' h).smoothing (slideState h c)))
      else 0) ≫ Cob3l.homMk (Cobordism.disks
        ((TangleDiagram.triangle' h).smoothing (slideState h c))
        ((TangleDiagram.triangle h).smoothing c)))))).trans ?_
  · by_cases hu : u = slideState h c
    · subst hu
      erw [if_pos rfl, cubeDelta_self,
        if_neg fun e => (hall _).1 hτ (.inr (.inl e.1)), add_zero, Category.id_comp]
    · erw [if_neg hu, cubeDelta_of_ne _ hu, zero_add]
      by_cases hp : u = triangleCircle (heights h) ∧ c = straightState h
      · obtain ⟨rfl, rfl⟩ := hp
        rw [if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, hpp⟩, hεp, Preadditive.zsmul_comp, hpp,
          (isApexSide h).2.disks_ident, neg_one_zsmul, neg_zsmul, neg_neg]
      · rw [if_neg hp, if_neg fun e => hp ⟨e.1, hτp.1 e.2⟩, Limits.zero_comp, smul_zero]
  simp only [Preadditive.comp_zsmul, ← Finset.smul_sum, ← Category.assoc, ← Preadditive.sum_comp]
  rw [sum_apexMap_comp_retract h ha (-k) s hτ]
  by_cases hs : s = c
  · subst hs
    rw [if_pos ⟨hc, rfl⟩, Preadditive.zsmul_comp, hback, smul_smul, hε, one_smul]
    erw [cubeDelta_self, if_neg fun e => (hall _).1 hc (.inr (.inl e.1)), add_zero]
  · erw [if_neg fun e => hs ?_, cubeDelta_of_ne _ hs, zero_add]
    swap
    · rw [← hττ, e.2, (slideState_retract h s e.1).2.1]
    by_cases hp : s = triangleCircle (heights h) ∧ c = straightState h
    · obtain ⟨rfl, rfl⟩ := hp
      rw [if_pos ⟨rfl, hpp⟩, if_pos ⟨rfl, rfl⟩, hεp, Preadditive.zsmul_comp, smul_smul,
        neg_one_mul, hpp, ← (isApexSide h).1.disks_ident, Category.assoc]
      rw [hpp] at hback
      rw [hback, Category.comp_id]
    · rw [if_neg fun e => hp ⟨e.1, hτp.1 e.2⟩, if_neg hp, Limits.zero_comp, smul_zero]

end ClarkMorrisonWalker.Triangle

end
