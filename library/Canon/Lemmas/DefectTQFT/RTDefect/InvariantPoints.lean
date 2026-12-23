/-
The labels of points whose spheres have few punctures.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.StateRows
import Canon.Lemmas.DefectTQFT.RTDefect.TwoPunctures
import Canon.Lemmas.FurtherTheory.RTDefect.DrawnPoints

/-!
# Invariant states in regions, in walls and on lines

In regions and in walls all states are invariant.  On a line a state is invariant if it commutes
with the rotations of the walls.

## Main results

* `DefectTQFT.RTDefect.isInvariant_bulkPoint`: points in a region.
* `DefectTQFT.RTDefect.isInvariant_wallPoint`: points in a wall.
* `DefectTQFT.RTDefect.isInvariant_linePoint_iff`: points on a line.
-/

open CategoryTheory MonoidalCategory TensorCat BraidRep Braid Finset
open DefectTQFT DefectTQFT.RTDefect DefectTQFT.StratifiedComplex FurtherTheory.RTDefect
open Published3.closedBraidLongitude (strand)

noncomputable section

universe v

namespace DefectTQFT.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}

attribute [local instance] regionPivotal

/-- If all punctures are the ends of lines no wall passes one. -/
theorem hasLikeWalls_of_isLeft {d : SphereDrawing P E} (h : ∀ b i, (d.strand b i).isLeft) :
    HasLikeWalls d.around d.sphere d.strand := fun _ _ _ _ _ _ =>
  ⟨1, fun _ hq => (Sum.not_isLeft.2 hq.2 (h _ _)).elim⟩

/-- A permutation that keeps one end in each row keeps both, and so does the braid. -/
theorem keeps_ends {β : BraidGroup 2} {π : Equiv.Perm (Σ _ : Bool, Fin 1)}
    {place : (Σ _ : Bool, Fin 1) → Fin 2} (h₀ : place ⟨false, 0⟩ = 0) (h₁ : place ⟨true, 0⟩ = 1)
    (h : ∀ q, (π q).1 = q.1 ∧ place (π q) = BraidGroup.toPerm 2 β (place q)) :
    (∀ b, π ⟨b, 0⟩ = ⟨b, 0⟩) ∧ BraidGroup.toPerm 2 β = 1 := by
  have hπ (b : Bool) : π ⟨b, 0⟩ = ⟨b, 0⟩ := by
    have h := (h ⟨b, 0⟩).1
    generalize π ⟨b, 0⟩ = q at h
    obtain ⟨b', i⟩ := q
    obtain rfl : b' = b := h
    obtain rfl := Subsingleton.elim i 0
    rfl
  refine ⟨hπ, Equiv.ext fun i => ?_⟩
  have h₂ := (h ⟨false, 0⟩).2
  have h₃ := (h ⟨true, 0⟩).2
  rw [hπ, h₀] at h₂
  rw [hπ, h₁] at h₃
  fin_cases i
  exacts [h₂.symm, h₃.symm]

section Line

variable (x : LineLabel P E) (M : Bool → LineModule x)

/-- The ends of the walls. -/
theorem way_lineDrawing (hx : x.size ≠ 0) (b : Bool) (m : ℤ) :
    winding (way (lineDrawing x M).around (lineDrawing x M).back ⟨b, (0 : Fin 1)⟩ m) =
      Multiplicative.ofAdd (m / x.size) := by
  have hl : (((lineDrawing x M).around b (0 : Fin 1)).length : ℤ) = x.size :=
    congrArg Nat.cast (List.length_ofFn (f := fun i : Fin x.size => 6 * (i : ℕ) + 1))
  have hb : (((lineDrawing x M).back b (0 : Fin 1) : ℕ) : ℤ) = x.size := hl
  have hm : m % x.size < x.size := Int.emod_lt_of_pos m (by omega)
  simp only [way, hl, hb, if_pos hm, one_mul]
  cases b
  · refine (map_zpow winding _ _).trans ((congrArg (· ^ _) (winding_of 0)).trans ?_)
    rw [← ofAdd_zsmul]
    simp
  · refine (map_zpow winding _ _).trans ((congrArg (· ^ _) (winding_of 1)).trans ?_)
    rw [← ofAdd_zsmul]
    simp

/-- The walls at the marks. -/
theorem wall_lineDrawing (hx : x.size ≠ 0) (b : Bool) (m : ℤ) :
    ((lineDrawing x M).around b (0 : Fin 1))[(m % ((lineDrawing x M).around b
      (0 : Fin 1)).length).toNat]? = some (6 * (m % x.size).toNat + 1) := by
  have hl : ((lineDrawing x M).around b (0 : Fin 1)).length = x.size :=
    List.length_ofFn (f := fun i : Fin x.size => 6 * (i : ℕ) + 1)
  have h₀ := Int.emod_nonneg m (b := x.size) (by omega)
  have hm : m % x.size < x.size := Int.emod_lt_of_pos m (by omega)
  have h : (m % x.size).toNat < x.size := by omega
  rw [hl]
  exact (List.getElem?_eq_getElem (h.trans_eq hl.symm)).trans
    (congrArg some (List.getElem_ofFn ..))

open FurtherNotions.RTDefect in
/-- Every wall joins the two marks. -/
theorem isJoined_lineDrawing (hx : x.size ≠ 0) {b b' : Bool} {m m' : ℤ} :
    IsJoined (lineDrawing x M).around (lineDrawing x M).sphere ⟨b, (0 : Fin 1)⟩ ⟨b', (0 : Fin 1)⟩
      m m' ↔ b ≠ b' ∧ m % x.size = m' % x.size := by
  have h₀ (m : ℤ) := Int.emod_nonneg m (b := x.size) (by omega)
  have h₁ (m : ℤ) : m % x.size < x.size := Int.emod_lt_of_pos m (by omega)
  constructor
  · rintro ⟨l, u, u', hu, hu', hl, h, h'⟩
    obtain rfl := Option.some.inj ((wall_lineDrawing x M hx b m).symm.trans hu)
    obtain rfl := Option.some.inj ((wall_lineDrawing x M hx b' m').symm.trans hu')
    have h₂ (m : ℤ) : (m % x.size).toNat < x.size := by
      have := h₀ m
      have := h₁ m
      omega
    have hl := isArc_of_isPiece (hasArcs_lineDrawing x M) hl h.isInfix
    obtain ⟨hb, e⟩ := eq_of_isArc x M (i := ⟨_, h₂ m⟩) (i' := ⟨_, h₂ m'⟩) hl h h'
    have := congrArg Fin.val e
    have := h₀ m
    have := h₀ m'
    exact ⟨hb, by simp only at *; omega⟩
  · rintro ⟨hb, e⟩
    refine ⟨_, _, _, wall_lineDrawing x M hx b m, wall_lineDrawing x M hx b' m',
      (isArc_iff.1 ((isArc_setLabel (label_lineSuspension x M) (withModule x (M true))).2
        (isArc_pole _ _ _ (a := if b then 1 else 0) (by cases b <;> decide)
          ⟨(m % x.size).toNat, by have := h₀ m; have := h₁ m; omega⟩))).2, ?_, ?_⟩
    · cases b <;> exact ⟨_, rfl⟩
    · rw [← e]
      cases b <;> cases b'
      exacts [(hb rfl).elim, ⟨_, rfl⟩, ⟨_, rfl⟩, (hb rfl).elim]

/-- A symmetry of the sphere around a point of a line keeps the two ends of the line, winds them
around each other, and turns them accordingly. -/
theorem exists_of_isSymmetry {β : BraidGroup 2} {π : Equiv.Perm (Puncture (lineDrawing x M).marks)}
    {r : Puncture (lineDrawing x M).marks → ℤ} (h : IsSymmetry (lineDrawing x M).around
      (lineDrawing x M).back (lineDrawing x M).sphere (lineDrawing x M).strand β π r) :
    ∃ n : ℤ, (BraidGroup.σ (n := 2) (0 : Fin 1) ^ 2) ^ n = β ∧ (x.size ≠ 0 →
      r ⟨true, (0 : Fin 1)⟩ = r ⟨false, (0 : Fin 1)⟩ + 2 * n * x.size) := by
  obtain ⟨hq, hβ⟩ := keeps_ends (β := β) (π := π)
    (place := place (marks := (lineDrawing x M).marks)) rfl rfl
      fun q => ⟨(h.1 q).1, (h.1 q).2.2⟩
  have hπ (b : Bool) : π ⟨b, (0 : Fin 1)⟩ = ⟨b, (0 : Fin 1)⟩ := hq b
  obtain ⟨n, hn, h₀, h₁⟩ := exists_zpow_of_toPerm_eq_one hβ
  refine ⟨n, hn, fun hx => ?_⟩
  have hj := h.2 ⟨false, (0 : Fin 1)⟩ ⟨true, (0 : Fin 1)⟩ 0 0
    ((isJoined_lineDrawing x M hx).2 ⟨Bool.false_ne_true, rfl⟩)
  rw [hπ, hπ] at hj
  exact turn_sub_turn (front := 0) h₀ h₁ hβ (T := x.size)
    (fun m => (way_lineDrawing x M hx false m).trans (by simp))
    (fun m => (way_lineDrawing x M hx true m).trans (by simp)) rfl
    ((isJoined_lineDrawing x M hx).1 hj.1).2 hj.2

/-- A morphism between the objects of the two ends of a line. -/
abbrev lineHom (f : (M false).obj ⟶ (M true).obj) :
    ((lineDrawing x M).strand false (0 : Fin 1)).obj ⟶
      ((lineDrawing x M).strand true (0 : Fin 1)).obj :=
  (FurtherNotions.RTDefect.regionInclusion E subset_rfl).map f

/-- The turns of the two ends under a symmetry. -/
theorem comp_turn {f : (M false).obj ⟶ (M true).obj}
    (hf : ∀ p hp h, f ≫ ((M true).rotation p hp h).hom = ((M false).rotation p hp h).hom ≫ f)
    {r : Bool → ℤ} {n : ℤ} (hr : x.size ≠ 0 → r true = r false + 2 * n * x.size)
    {ρ : ∀ b, ((lineDrawing x M).strand b (0 : Fin 1)).obj ≅ _}
    (hρ : ∀ b, ((lineDrawing x M).strand b (0 : Fin 1)).IsTurn (r b) (ρ b)) :
    lineHom x M f ≫ (ρ true).hom = (ρ false).hom ≫ lineHom x M f ≫
      (fullTurns (regionProduct E (lineDrawing x M).regions).twist (2 * n) _).hom := by
  let F := FurtherNotions.RTDefect.regionInclusion E (subset_refl (loopRegions x.region))
  let τ := (regionProduct E (loopRegions x.region)).twist
  by_cases hx : x.size = 0
  · have h (b : Bool) := isTurn_of_size_eq_zero (x := withModule x (M b)) hx subset_rfl (hρ b)
    exact (congrArg (F.map f ≫ Iso.hom ·) (h true).2.1).trans (Eq.trans (congrArg
      (F.map f ≫ Iso.hom ·) (fullTurns_eq_refl (h true).2.2 (2 * n)).symm)
        ((Category.id_comp _).symm.trans (congrArg (Iso.hom · ≫ _) (h false).2.1.symm)))
  · have hr := hr hx
    obtain ⟨p, c, hp, e, h₁, h₂, hρ₀⟩ :=
      exists_lt_of_isTurn (x := withModule x (M false)) hx subset_rfl (hρ false)
    obtain ⟨p', c', hp', e', h₁', h₂', hρ₁⟩ :=
      exists_lt_of_isTurn (x := withModule x (M true)) hx subset_rfl (hρ true)
    change p < x.size at hp
    change p' < x.size at hp'
    change _ = _ + _ * (x.size : ℤ) at e
    change _ = _ + _ * (x.size : ℤ) at e'
    have hpp : p' = p := by
      have h : (p' : ℤ) = p + (c + 2 * n - c') * x.size := by linarith
      have := congrArg (· % (x.size : ℤ)) h
      simp only [Int.add_mul_emod_self_right] at this
      rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at this
      exact_mod_cast this
    subst hpp
    have hc : c' = c + 2 * n := by
      refine mul_right_cancel₀ (b := (x.size : ℤ)) (by exact_mod_cast hx) (by linarith)
    subst hc
    have h := congrArg F.map (hf p' h₁ h₂)
    rw [F.map_comp, F.map_comp] at h
    refine (congrArg (fun ρ => F.map f ≫ Iso.hom ρ) hρ₁).trans
      (Eq.trans ?_ (congrArg (fun ρ => Iso.hom ρ ≫ F.map f ≫ _) hρ₀.symm))
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h)).trans ?_
    refine ((Category.assoc _ _ _).trans ?_).trans (Category.assoc _ _ _).symm
    refine congrArg (_ ≫ ·) ((comp_fullTurns τ _ _).trans ?_)
    refine (congrArg (fun u => Iso.hom u ≫ F.map f) (fullTurns_add τ c (2 * n) _)).trans ?_
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (comp_fullTurns τ _ _).symm)

/-- The row of the two ends of a line. -/
theorem row_linePoint {y : (lineDrawing x M).Label} {f : (M false).obj ⟶ (M true).obj}
    (hy : y.hom = lineEquiv x M f) {Z : (regionProduct E (lineDrawing x M).regions).carrier}
    (c : ∀ i : Fin 1, 𝟙_ _ ⟶ Z ⊗ ((lineDrawing x M).strand false i).obj)
    (z : ∀ i : Fin 1, ((lineDrawing x M).strand true i).obj ⟶ Z) :
    bendLower (n := 1) (m := 1) (Nat.add_comm 1 1) c (y.hom ≫ colourUpper z) =
      pairRow (c 0 ≫ Z ◁ (lineHom x M f ≫ z 0)) :=
  (congrArg (fun g => bendLower (n := 1) (m := 1) (Nat.add_comm 1 1) c (g ≫ colourUpper z))
    (hy.trans (lineEquiv_apply x M f))).trans (bendLower_one_one c z _)

/-- A label of a point on a line is invariant if it commutes with the rotations of the walls. -/
theorem isInvariant_linePoint {y : (lineDrawing x M).Label} {f : (M false).obj ⟶ (M true).obj}
    (hy : y.hom = lineEquiv x M f)
    (hf : ∀ p hp h, f ≫ ((M true).rotation p hp h).hom = ((M false).rotation p hp h).hom ≫ f) :
    ∃ like, y.IsInvariant like := by
  refine ⟨hasLikeWalls_of_isLeft fun b i => rfl, fun β π r hs ρ hρ Z c z => ?_⟩
  obtain ⟨n, hn, hr⟩ := exists_of_isSymmetry x M hs
  subst hn
  have h := comp_turn x M hf (r := fun b => r ⟨b, (0 : Fin 1)⟩) hr
    (ρ := fun b => ρ b (0 : Fin 1)) fun b => hρ b (0 : Fin 1)
  have hR : IsRibbon (regionProduct E (lineDrawing x M).regions).twist := x.isRibbon
  refine (congrArg (· ≫ _) (row_linePoint x M hy _ _)).trans
    (Eq.trans ?_ (row_linePoint x M hy _ _).symm)
  exact (congrArg (fun u => pairRow u ≫ _) ((Category.assoc _ _ _).trans
    (congrArg (c _ ≫ ·) (MonoidalCategory.whiskerLeft_comp _ _ _).symm))).trans
      (pairRow_turned hR h (c _) (z _))

/-- The rotations of the line are symmetries. -/
theorem isSymmetry_rotation (hx : x.size ≠ 0) (p : ℤ) :
    IsSymmetry (lineDrawing x M).around (lineDrawing x M).back (lineDrawing x M).sphere
      (lineDrawing x M).strand (1 : BraidGroup 2) 1 fun _ => p := by
  refine ⟨fun q => ⟨rfl, rfl, ?_⟩, fun q q' m m' h => ?_⟩
  · exact (congrArg (· (place q)) (map_one (BraidGroup.toPerm 2))).symm
  · obtain ⟨b, i : Fin 1⟩ := q
    obtain ⟨b', i' : Fin 1⟩ := q'
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim i' 0
    obtain ⟨hb, e⟩ := (isJoined_lineDrawing x M hx).1 h
    have e' : (m + p) % x.size = (m' + p) % x.size :=
      Int.ModEq.add_right p (show m ≡ m' [ZMOD x.size] from e)
    refine ⟨(isJoined_lineDrawing x M hx).2 ⟨hb, e'⟩, (mem_normalClosure_one_iff _ _).2 ?_⟩
    have hw (b : Bool) (m : ℤ) := way_lineDrawing x M hx b m
    have hn : (x.size : ℤ) ≠ 0 := by exact_mod_cast hx
    obtain ⟨t, rfl⟩ : ∃ t, m' = m + t * x.size := by
      obtain ⟨t, ht⟩ := Int.ModEq.dvd (show m ≡ m' [ZMOD x.size] from e)
      exact ⟨t, by linarith [mul_comm t (x.size : ℤ)]⟩
    refine (congrArg₂ (· * ·) (hw _ _) (hw _ _)).trans
      (Eq.trans ?_ (congrArg₂ (· * ·) (hw _ _) (hw _ _)).symm)
    rw [← ofAdd_add, ← ofAdd_add, add_right_comm m, Int.add_mul_ediv_right _ _ hn,
      Int.add_mul_ediv_right _ _ hn]
    exact congrArg _ (by ring)

open Classical in
/-- **Points on lines.**  The labels of a point on a line are the morphisms of multimodules that
commute with the rotations of the walls. -/
theorem isInvariant_linePoint_iff {y : (lineDrawing x M).Label} {f : (M false).obj ⟶ (M true).obj}
    (hy : y.hom = lineEquiv x M f) : (∃ like, y.IsInvariant like) ↔
      ∀ p hp h, f ≫ ((M true).rotation p hp h).hom = ((M false).rotation p hp h).hom ≫ f := by
  refine ⟨fun ⟨_, H⟩ p hp h => ?_, isInvariant_linePoint x M hy⟩
  by_cases hx : x.size = 0
  · obtain rfl : p = 0 := by omega
    rw [(M true).rotation_zero, (M false).rotation_zero]
    simp
  let F := FurtherNotions.RTDefect.regionInclusion E (subset_refl (loopRegions x.region))
  let ρ (b : Bool) (i : Fin 1) : ((lineDrawing x M).strand b i).obj ≅
      ((lineDrawing x M).strand b i).obj :=
    F.mapIso ((M b).rotation p hp h) ≪≫ fullTurns (regionProduct E _).twist 0 _
  have H := H _ _ _ (isSymmetry_rotation x M hx p) ρ fun b i =>
    ⟨p, 0, by simp, hp, h, rfl⟩
  have e : (ρ false 0).inv ≫ lineHom x M f ≫ (ρ true 0).hom = lineHom x M f := by
    have := (regionProduct E (lineDrawing x M).regions).hasFiniteBiproducts
    have := Limits.hasBinaryBiproducts_of_finite_biproducts
      (regionProduct E (lineDrawing x M).regions).carrier
    refine eq_of_pairRow fun Z c z => ?_
    let c' : ∀ X : StrandLabel P E (lineDrawing x M).regions, 𝟙_ _ ⟶ Z ⊗ X.obj :=
      Function.update (fun _ => 0) ((lineDrawing x M).strand false (0 : Fin 1)) c
    let z' : ∀ X : StrandLabel P E (lineDrawing x M).regions, X.obj ⟶ Z :=
      Function.update (fun _ => 0) ((lineDrawing x M).strand true (0 : Fin 1)) z
    have hc : c' ((lineDrawing x M).strand false (0 : Fin 1)) = c := Function.update_self ..
    have hz : z' ((lineDrawing x M).strand true (0 : Fin 1)) = z := Function.update_self ..
    have h₁ := (congrArg (· ≫ braidRow Z 2 1) (row_linePoint x M hy _ _)).symm.trans
      ((H Z c' z').trans (row_linePoint x M hy _ _))
    have h₂ := (Category.comp_id _).symm.trans
      ((congrArg (_ ≫ ·) (braidRow_one Z 2)).symm.trans h₁)
    rw [hc, hz] at h₂
    refine Eq.trans (congrArg pairRow ?_) h₂
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (c ≫ ·) (MonoidalCategory.whiskerLeft_comp _ _ _).symm)).symm
    exact congrArg (fun u => c ≫ Z ◁ u)
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))
  have hρ (b : Bool) : (ρ b 0).hom = F.map ((M b).rotation p hp h).hom :=
    (congrArg (F.map _ ≫ Iso.hom ·) (fullTurns_zero _ _)).trans (Category.comp_id _)
  refine F.map_injective ((F.map_comp _ _).trans (Eq.trans ?_ (F.map_comp _ _).symm))
  exact (congrArg (_ ≫ ·) (hρ true)).symm.trans
    (((Iso.inv_comp_eq _).1 e).trans (congrArg (· ≫ _) (hρ false)))

end Line

section Wall

variable (w : WallLabel P)

/-- The ends of the walls around a point in a wall. -/
theorem way_wallDrawing (b : Bool) (m : ℤ) :
    winding (way (wallDrawing E w).around (wallDrawing E w).back ⟨b, (0 : Fin 1)⟩ m) =
      Multiplicative.ofAdd ((if m % 2 < 1 then 0 else 1) + m / 2) := by
  cases b
  · exact (winding_ite (m % 2 < 1) 1 0 (m / 2)).trans (congrArg _ (by simp))
  · exact (winding_ite (m % 2 < 1) 1 1 (-(m / 2))).trans (congrArg _ (by simp))

theorem wall_wallDrawing (b : Bool) (m : ℤ) :
    ((wallDrawing E w).around b (0 : Fin 1))[(m % ((wallDrawing E w).around b
      (0 : Fin 1)).length).toNat]? = some (if m % 2 = 0 then if b then 2 else 0 else 4) := by
  have h₀ := Int.emod_nonneg m (b := 2) (by omega)
  have h₁ := Int.emod_lt_of_pos m (b := 2) (by omega)
  change [if b then 2 else 0, 4][(m % 2).toNat]? = _
  obtain h | h : m % 2 = 0 ∨ m % 2 = 1 := by omega
  · rw [h]; rfl
  · rw [h]; rfl

open FurtherNotions.RTDefect in
/-- The two marks are joined behind the equator and in front of it. -/
theorem isJoined_wallDrawing {m m' : ℤ} :
    IsJoined (wallDrawing E w).around (wallDrawing E w).sphere ⟨false, (0 : Fin 1)⟩
      ⟨true, (0 : Fin 1)⟩ m m' ↔ m % 2 = m' % 2 := by
  have h₀ (m : ℤ) : m % 2 = 0 ∨ m % 2 = 1 := by omega
  constructor
  · rintro ⟨l, u, u', hu, hu', hl, h, h'⟩
    obtain rfl := Option.some.inj ((wall_wallDrawing w false m).symm.trans hu)
    obtain rfl := Option.some.inj ((wall_wallDrawing w true m').symm.trans hu')
    have hm (b : Bool) (m : ℤ) : (if m % 2 = 0 then if b then 2 else 0 else 4) ∈
        (wallDrawing E w).next b (0 : Fin 1) (decide (m % 2 = 0)) := by
      rcases h₀ m with h | h <;> simp [h, wallDrawing]
    have e := behind_eq_of_isPiece (wallDrawing E w) hl h h' (hm false m) (hm true m')
    have e := decide_eq_decide.1 e
    have := h₀ m
    have := h₀ m'
    omega
  · intro e
    have hl (behind : Bool) : IsArc (wallSphere E w) {v | ∃ b : Bool, v ∈ [if b then 0 else 2]}
        (if behind then [2, 0] else [2, 4, 0]) := by
      refine isArc_of_table _ mem_wallMarks ?_
      revert behind
      decide +kernel
    refine ⟨_, _, _, wall_wallDrawing w _ m, wall_wallDrawing w _ m',
      (isArc_iff.1 (hl (decide (m % 2 = 0)))).2, ?_, ?_⟩
    · rcases h₀ m with h | h <;> simp [h] <;> rfl
    · rcases h₀ m with h | h <;> simp [h, ← e] <;> rfl

/-- The wall passes both marks. -/
theorem isOn_wallDrawing (q : Puncture (wallDrawing E w).marks) {t : Finset ℕ} {w' : WallLabel P}
    (ht : (wallDrawing E w).sphere.label t = some ⟨2, w'⟩) : IsOn (wallDrawing E w).sphere q t := by
  have key : ∀ t ∈ ({0, 2, 4, 6, 8} : Finset ℕ).powerset, coneShade t = none ∨
      (∃ b, coneShade t = some (regionShade b)) ∨ coneShade t = some wallShade ∧
        ∃ v ∈ t, ∀ b : Bool, (if b then 0 else 2) = v ∨ coneShade {v} = some wallShade ∧
          coneShade {if b then 0 else 2, v} = some wallShade := by
    decide +kernel
  obtain ⟨b, i⟩ := q
  obtain ⟨z, hz, -⟩ := Option.map_eq_some_iff.1 ht
  rcases key t (mem_powerset.2 (isSome_coneShade.1 (Option.isSome_iff_exists.2 ⟨z, hz⟩)).2.1) with
    h | ⟨c, h⟩ | ⟨ht, v, hv, h⟩
  · exact absurd (h.symm.trans hz) (by simp)
  · exact absurd (congrArg (fun p : Σ i, HigherLabel P E i => (p.1 : ℕ))
      (Option.some.inj (ht.symm.trans (label_wallSphere_region E h)))) (by norm_num)
  · refine ⟨v, hv, ?_⟩
    obtain rfl := Subsingleton.elim (α := Fin 1) i 0
    have ht := (label_wallSphere_wall (w := w) E ht).symm
    rcases h b with rfl | ⟨h, h'⟩
    · exact .refl
    · exact .single ⟨(label_wallSphere_wall E h).trans ht, (label_wallSphere_wall E h').trans ht⟩

theorem hasLikeWalls_wallDrawing : HasLikeWalls (wallDrawing E w).around (wallDrawing E w).sphere
    (wallDrawing E w).strand := fun _ _ _ _ ht' _ =>
  ⟨1, fun q hq => ⟨⟨isOn_wallDrawing w q ht', hq.2⟩, rfl, rfl, fun _ _ _ _ h => h⟩⟩

/-- All labels of points in a wall are invariant. -/
theorem isInvariant_wallPoint (hR : IsRibbon (regionProduct E (ownRegions w)).twist)
    {y : (wallDrawing E w).Label} {g : ((ownWall w).mon E).X ⟶ ((ownWall w).mon E).X}
    (hy : y.hom = g ▷ 𝟙_ _) : ∃ like, y.IsInvariant like := by
  refine ⟨hasLikeWalls_wallDrawing w, fun β π r hs ρ hρ Z c z => ?_⟩
  have hR : IsRibbon (regionProduct E (wallDrawing E w).regions).twist := hR
  let g : ((wallDrawing E w).strand false (0 : Fin 1)).obj ⟶
    ((wallDrawing E w).strand true (0 : Fin 1)).obj := g
  obtain ⟨hq, hβ⟩ := keeps_ends (β := β) (π := π)
    (place := place (marks := (wallDrawing E w).marks)) rfl rfl
      fun q => ⟨(hs.1 q).1, (hs.1 q).2.2⟩
  have hπ (b : Bool) : π ⟨b, (0 : Fin 1)⟩ = ⟨b, (0 : Fin 1)⟩ := hq b
  obtain ⟨n, hn, h₀, h₁⟩ := exists_zpow_of_toPerm_eq_one hβ
  have hj := hs.2 ⟨false, (0 : Fin 1)⟩ ⟨true, (0 : Fin 1)⟩ 0 0
    ((isJoined_wallDrawing w).2 rfl)
  rw [hπ, hπ] at hj
  have e := turn_sub_turn (front := fun m => if m < 1 then 0 else 1) h₀ h₁ hβ (T := 2)
    (way_wallDrawing w false) (way_wallDrawing w true) rfl ((isJoined_wallDrawing w).1 hj.1) hj.2
  obtain ⟨a, ha, hρ₀⟩ := hρ false (0 : Fin 1)
  obtain ⟨a', ha', hρ₁⟩ := hρ true (0 : Fin 1)
  obtain rfl : a' = a + 2 * n := by omega
  have h : g ≫ (ρ true (0 : Fin 1)).hom = (ρ false (0 : Fin 1)).hom ≫ g ≫
      (fullTurns (regionProduct E (wallDrawing E w).regions).twist (2 * n) _).hom :=
    (congrArg (fun ρ => g ≫ Iso.hom ρ) (hρ₁.trans (fullTurns_add _ _ _ _))).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ((comp_fullTurns _ g a).trans
        (congrArg (fun ρ => Iso.hom ρ ≫ g) hρ₀.symm))).trans (Category.assoc _ _ _)))
  have hr (c : ∀ i : Fin 1, 𝟙_ _ ⟶ Z ⊗ ((wallDrawing E w).strand false i).obj)
      (z : ∀ i : Fin 1, ((wallDrawing E w).strand true i).obj ⟶ Z) :
      bendLower (n := 1) (m := 1) (Nat.add_comm 1 1) c (y.hom ≫ colourUpper z) =
        pairRow (c 0 ≫ Z ◁ (g ≫ z 0)) :=
    (congrArg (fun g => bendLower (n := 1) (m := 1) (Nat.add_comm 1 1) c (g ≫ colourUpper z))
      hy).trans (bendLower_one_one c z _)
  subst hn
  refine (congrArg (· ≫ _) (hr _ _)).trans (Eq.trans ?_ (hr _ _).symm)
  exact (congrArg (fun u => pairRow u ≫ _) ((Category.assoc _ _ _).trans
    (congrArg (c _ ≫ ·) (MonoidalCategory.whiskerLeft_comp _ _ _).symm))).trans
      (pairRow_turned hR h (c _) (z _))

end Wall

section Region

variable (P E) (r : ι)

/-- All labels of points in a region are invariant. -/
theorem isInvariant_bulkPoint (y : (bulkDrawing P E r).Label) : ∃ like, y.IsInvariant like := by
  refine ⟨hasLikeWalls_of_isLeft fun b (i : Fin 0) => i.elim0, fun β π r hs ρ hρ Z c z => ?_⟩
  have h : Subsingleton (BraidGroup 0) := BraidGroup.subsingleton_of_le_one zero_le_one
  obtain rfl : β = 1 := h.elim _ _
  exact (congrArg (_ ≫ ·) (braidRow_one Z 0)).trans (Category.comp_id _)

end Region

end DefectTQFT.RTDefect
