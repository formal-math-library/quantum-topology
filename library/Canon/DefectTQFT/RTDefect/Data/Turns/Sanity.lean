import Canon.DefectTQFT.RTDefect.Data.Turns
import Canon.Lemmas.DefectTQFT.RTDefect.GradedLine
import Canon.Lemmas.DefectTQFT.RTDefect.StrandTurns

/-!
# Tests of the turns of strands

* A strand can be turned by the cyclic permutations that leave the list of its walls as it is, and
  by no others.  At a point of a wall these are the full turns.
* The turn is determined by the number of walls, turns can be added, and no wall is no turn.
* The turn by all walls is the twist.
* A turn carries the action of a wall to that of the wall it is carried to.
* If no proper cyclic permutation leaves the list of the walls as it is, all turns are full turns.
* A line at which no walls end is not turned, and the twist of its object is trivial.
* Over `n` transparent walls the turn by one wall can be any root of order `n` of the twist.  So a
  third of a turn can be a root of unity where the twist is trivial.
* The sum of the lines graded by `ℤ/3` is changed by one full turn, and by two.
-/

noncomputable section

universe v

namespace DefectTQFT.RTDefect.TurnsSanity

open CategoryTheory MonoidalCategory TensorCat FurtherTheory.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)} {I : Finset ι}

/-- Lists that a rotation leaves as they are. -/
private theorem rotate_ofFn_eq_iff {α : Type*} {n : ℕ} (f : Fin n → α) (p : ℕ) :
    (List.ofFn f).rotate p = List.ofFn f ↔ ∀ i, f ((finRotate n ^ p) i) = f i := by
  have h : (List.ofFn f).rotate p = List.ofFn fun i => f ((finRotate n ^ p) i) := by
    refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
    rw [List.getElem_rotate, List.getElem_ofFn, List.getElem_ofFn]
    refine congrArg f (Fin.ext ?_)
    simp [val_finRotate_pow]
  rw [h, List.ofFn_injective.eq_iff, funext_iff]

/-- **Turns of a strand.**  A strand at which walls end can be turned by `r` walls exactly if this
cyclic permutation leaves the list of its walls as it is. -/
theorem exists_isTurn_iff (X : StrandLabel P E I) (h : X.walls ≠ []) (r : ℤ) :
    (∃ ρ, X.IsTurn r ρ) ↔ X.walls.rotate (r % X.walls.length).toNat = X.walls := by
  rcases X with ⟨x, hI⟩ | ⟨w, s⟩
  · have hx : x.size ≠ 0 := fun hx => h (List.ofFn_eq_nil_iff.2 hx)
    have hl : ((StrandLabel.walls (.inl ⟨x, hI⟩ : StrandLabel P E I)).length : ℤ) = x.size :=
      congrArg Nat.cast List.length_ofFn
    have hr := Int.emod_nonneg r (b := x.size) (by omega)
    have hr' : r % x.size < x.size := Int.emod_lt_of_pos r (by omega)
    rw [hl]
    refine Iff.trans ?_ (rotate_ofFn_eq_iff (fun i => ((x.wall i).1, x.sign i)) _).symm
    constructor
    · rintro ⟨ρ, hρ⟩ i
      obtain ⟨p, c, hp, e, -, h, -⟩ := exists_lt_of_isTurn hx hI hρ
      have hp : r % x.size = p := by
        rw [e, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [hp, Int.toNat_natCast]
      exact congrArg (Prod.map Subtype.val id) (h i)
    · intro h
      have hp : (r % x.size).toNat ≤ x.size := by omega
      refine ⟨_, (r % x.size).toNat, r / x.size, ?_, hp, fun i => ?_, rfl⟩
      · rw [Int.toNat_of_nonneg hr, mul_comm, Int.emod_add_mul_ediv]
      · exact Prod.ext (Subtype.ext (congrArg Prod.fst (h i):)) (congrArg Prod.snd (h i):)
  · constructor
    · rintro ⟨ρ, c, rfl, -⟩
      exact congrArg (List.rotate _ ·.toNat) (Int.mul_emod_left c 2)
    · intro h
      obtain hr | hr : r % 2 = 0 ∨ r % 2 = 1 := by omega
      · exact ⟨_, r / 2, by omega, rfl⟩
      · have h : [(w.1, s), (w.1, -s)] = [(w.1, -s), (w.1, s)] :=
          (congrArg (fun q : ℤ => [(w.1, -s), (w.1, s)].rotate q.toNat) hr).symm.trans h
        exact (units_ne_neg_self s (congrArg Prod.snd (List.cons.inj h).1)).elim

/-- The number of walls determines the turn. -/
theorem isTurn_unique {X : StrandLabel P E I} {r : ℤ} {ρ ρ' : X.obj ≅ X.obj} (h : X.IsTurn r ρ)
    (h' : X.IsTurn r ρ') : ρ = ρ' :=
  h.unique h'

/-- One turn after another. -/
theorem isTurn_add {X : StrandLabel P E I} {r r' : ℤ} {ρ ρ' : X.obj ≅ X.obj} (h : X.IsTurn r ρ)
    (h' : X.IsTurn r' ρ') : X.IsTurn (r + r') (ρ ≪≫ ρ') :=
  h.add h'

/-- Without a turn the strand stays as it is. -/
theorem isTurn_zero_iff {X : StrandLabel P E I} {ρ : X.obj ≅ X.obj} :
    X.IsTurn 0 ρ ↔ ρ = CategoryTheory.Iso.refl _ :=
  ⟨fun h => h.unique (isTurn_zero X), fun h => h ▸ isTurn_zero X⟩

/-- The turn by all walls is the twist. -/
theorem isTurn_length_iff {X : StrandLabel P E I} {ρ : X.obj ≅ X.obj} :
    X.IsTurn X.walls.length ρ ↔ ρ = (regionProduct E I).twist.app X.obj :=
  ⟨fun h => h.unique (isTurn_length X), fun h => h ▸ isTurn_length X⟩

/-- **Lines without walls.**  They are not turned, and the twist of their object is trivial. -/
theorem isTurn_iff_of_walls_eq_nil {X : StrandLabel P E I} (h : X.walls = []) {r : ℤ}
    {ρ : X.obj ≅ X.obj} : (X.IsTurn r ρ ↔ r = 0 ∧ ρ = CategoryTheory.Iso.refl _) ∧
      (regionProduct E I).twist.app X.obj = CategoryTheory.Iso.refl _ := by
  have hl := isTurn_length X
  rw [h] at hl
  refine ⟨⟨fun hρ => ?_, fun ⟨hr, hρ⟩ => hr ▸ hρ ▸ isTurn_zero X⟩, isTurn_zero_iff.1 hl⟩
  rcases X with ⟨x, hI⟩ | ⟨w, s⟩
  · obtain ⟨hr, hρ, -⟩ := isTurn_of_size_eq_zero (List.ofFn_eq_nil_iff.1 h) hI hρ
    exact ⟨hr, hρ⟩
  · exact absurd h (List.cons_ne_nil _ _)

/-- **Unlike walls.**  If no proper cyclic permutation leaves the list of the walls as it is, all
turns are full turns. -/
theorem isTurn_iff_of_rotate_ne {X : StrandLabel P E I} (h₀ : X.walls ≠ [])
    (h : ∀ p, 0 < p → p < X.walls.length → X.walls.rotate p ≠ X.walls) {r : ℤ}
    {ρ : X.obj ≅ X.obj} : X.IsTurn r ρ ↔
      ∃ c : ℤ, r = c * X.walls.length ∧ ρ = fullTurns (regionProduct E I).twist c X.obj := by
  refine ⟨fun hρ => ?_, fun ⟨c, hr, hρ⟩ => hr ▸ hρ ▸ isTurn_mul_length X c⟩
  have hn := List.length_pos_iff.2 h₀
  have h₁ := (exists_isTurn_iff X h₀ r).1 ⟨ρ, hρ⟩
  have h₂ := Int.emod_nonneg r (b := X.walls.length) (by omega)
  have h₃ : r % X.walls.length < X.walls.length := Int.emod_lt_of_pos r (by omega)
  obtain ⟨c, rfl⟩ := Int.dvd_of_emod_eq_zero
    (by_contra fun hr : ¬ r % X.walls.length = 0 => h _ (by omega) (by omega) h₁)
  exact ⟨c, mul_comm _ c, hρ.unique (mul_comm c _ ▸ isTurn_mul_length X c)⟩

/-- A turn by `r` walls carries the action of a wall to that of the wall `r` places further on. -/
theorem comp_action {X : StrandLabel P E I} {r : ℕ} {ρ : X.obj ≅ X.obj} (h : X.IsTurn r ρ) {i : ℕ}
    {w : WallAmong P I} {s : ℤˣ} {a b : (w.mon E).X ⊗ X.obj ⟶ X.obj}
    (ha : X.actions[i]? = some ⟨w, s, a⟩) (hb : X.actions[i + r]? = some ⟨w, s, b⟩) :
    a ≫ ρ.hom = (w.mon E).X ◁ ρ.hom ≫ b :=
  h.comp_action ha hb

private theorem zpow_eq_div_mod {G : Type*} [Group G] (g : G) {n : ℕ} {q : ℤ} (h : 0 ≤ q % n) :
    g ^ q = (g ^ n) ^ (q / n) * g ^ (q % n).toNat := by
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add, Int.toNat_of_nonneg h,
    Int.mul_ediv_add_emod]

/-- **Roots of the twist.**  Any automorphism whose power `n` is the twist turns a line over `n`
transparent walls by one wall, and its powers are the turns by more. -/
theorem isTurn_unitLine_iff (r : ι) {n : ℕ} (hn : n ≠ 0)
    (h : IsRibbon (regionProduct E (loopRegions fun _ : Fin (n + 1) => r)).twist)
    {M : (regionProduct E (loopRegions fun _ : Fin (n + 1) => r)).carrier} (τ : Aut M)
    (hτ : τ ^ n = (regionProduct E (loopRegions fun _ : Fin (n + 1) => r)).twist.app M) {q : ℤ}
    {ρ : (StrandLabel.obj (.inl ⟨unitLine P E r n h τ hτ, subset_rfl⟩)) ≅ _} :
    StrandLabel.IsTurn (.inl ⟨unitLine P E r n h τ hτ, subset_rfl⟩) q ρ ↔
      ρ = (FurtherNotions.RTDefect.regionInclusion E subset_rfl).mapIso (show Aut M from τ ^ q) := by
  let F := FurtherNotions.RTDefect.regionInclusion E
    (subset_refl (loopRegions fun _ : Fin (n + 1) => r))
  have hp := Int.emod_nonneg q (b := n) (by omega)
  have hp' : q % n < n := Int.emod_lt_of_pos q (by omega)
  have key : StrandLabel.IsTurn (.inl ⟨unitLine P E r n h τ hτ, subset_rfl⟩) q
      (F.mapIso (show Aut M from τ ^ q)) := by
    refine ⟨(q % n).toNat, q / n, ?_, show (q % n).toNat ≤ n by omega, fun _ => rfl, ?_⟩
    · change q = ((q % n).toNat : ℤ) + q / n * n
      rw [Int.toNat_of_nonneg hp, mul_comm, Int.emod_add_mul_ediv]
    · let Φ : Aut M →* Aut (F.obj M) := F.mapAut M
      let t := (regionProduct E (loopRegions fun _ : Fin (n + 1) => r)).twist
      have ht : (show Aut (F.obj M) from t.app (F.obj M)) = Φ τ ^ n :=
        (Iso.ext (FurtherNotions.RTDefect.regionInclusion_map_twist E subset_rfl M).symm).trans
          ((congrArg Φ hτ).symm.trans (map_pow Φ τ n))
      refine (map_zpow Φ τ q).trans ((zpow_eq_div_mod (Φ τ) hp).trans ((congrArg₂ (· * ·)
        (congrArg (· ^ (q / n)) ht).symm (map_pow Φ τ _).symm).trans ?_))
      exact congrArg (· * Φ (τ ^ (q % n).toNat)) (fullTurns_eq_zpow t (q / n) (F.obj M)).symm
  exact ⟨fun h => h.unique key, fun h => h ▸ key⟩

attribute [local instance] GradedAlgebra.homDecEq in
/-- **A third of a turn.**  Over three transparent walls the turn of the unit by one wall can be a
root of unity of order three.  This is no full turn, since the twist of the unit is trivial. -/
theorem exists_isTurn_third :
    ∃ (x : LineLabel (C := fun _ : PUnit.{2} => GradedAlgebra.Graded)
        (θ := fun _ => GradedAlgebra.gradedTwist) (fun _ _ => GradedAlgebra.gradedProduct)
          GradedAlgebra.gradedRegions) (ρ : _), x.size = 3 ∧
      StrandLabel.IsTurn (.inl ⟨x, subset_rfl⟩) 1 ρ ∧ ∀ c, ρ ≠ fullTurns (regionProduct
        (k := ZMod 7) (C := fun _ : PUnit.{2} => GradedAlgebra.Graded)
          (θ := fun _ => GradedAlgebra.gradedTwist) GradedAlgebra.gradedRegions _).twist c _ := by
  let E {n : ℕ} (f : Fin n → PUnit.{2}) := GradedAlgebra.gradedRegions f
  let S : Finset PUnit.{2} := loopRegions fun _ : Fin (3 + 1) => PUnit.unit
  have hr : PUnit.unit ∈ S := mem_loopRegions (fun _ : Fin (3 + 1) => PUnit.unit) 0
  let F := regionFunctor (k := ZMod 7) (C := fun _ : PUnit.{2} => GradedAlgebra.Graded)
    (θ := fun _ => GradedAlgebra.gradedTwist) E S hr
  let σ : Aut (𝟙_ GradedAlgebra.Graded) :=
    { hom := (2 : ZMod 7) • 𝟙 _
      inv := (4 : ZMod 7) • 𝟙 _
      hom_inv_id := by
        rw [Linear.smul_comp, Linear.comp_smul, smul_smul, Category.comp_id]
        exact one_smul (ZMod 7) _
      inv_hom_id := by
        rw [Linear.smul_comp, Linear.comp_smul, smul_smul, Category.comp_id]
        exact one_smul (ZMod 7) _ }
  have hσ : σ ^ 3 = 1 := by
    refine Iso.ext ?_
    rw [pow_succ, pow_two]
    change ((2 : ZMod 7) • 𝟙 _) ≫ ((2 : ZMod 7) • 𝟙 _) ≫ ((2 : ZMod 7) • 𝟙 _) = 𝟙 _
    simp only [Linear.comp_smul, smul_smul, Category.comp_id]
    exact one_smul (ZMod 7) _
  have h₁ : (regionProduct (k := ZMod 7) (C := fun _ : PUnit.{2} => GradedAlgebra.Graded)
      (θ := fun _ => GradedAlgebra.gradedTwist) E S).twist.hom.app (F.obj (𝟙_ _)) = 𝟙 _ :=
    (twist_factorFunctor (k := ZMod 7) (C := fun _ : PUnit.{2} => GradedAlgebra.Graded)
      (θ := fun _ => GradedAlgebra.gradedTwist) E S.toList.get _ _ _).trans
        ((congrArg F.map (VecG.isRibbon_twist _).1.app_unit).trans (F.map_id _))
  have hτ : F.mapAut _ σ ^ 3 = (regionProduct (k := ZMod 7)
      (C := fun _ : PUnit.{2} => GradedAlgebra.Graded) (θ := fun _ => GradedAlgebra.gradedTwist)
        E S).twist.app (F.obj (𝟙_ _)) :=
    ((map_pow _ σ 3).symm.trans ((congrArg (F.mapAut _) hσ).trans (map_one _))).trans
      (Iso.ext h₁.symm)
  have hR := isRibbon_regionProduct (k := ZMod 7) (GradedAlgebra.gradedRegions S.toList.get)
    fun _ => VecG.isRibbon_twist _
  refine ⟨unitLine _ _ PUnit.unit 3 hR (F.mapAut _ σ) hτ, _, rfl,
    (isTurn_unitLine_iff (C := fun _ : PUnit.{2} => GradedAlgebra.Graded)
      (θ := fun _ => GradedAlgebra.gradedTwist) PUnit.unit three_ne_zero hR _ hτ).2 rfl,
    fun c hc => ?_⟩
  let F' := FurtherNotions.RTDefect.regionInclusion (k := ZMod 7)
    (C := fun _ : PUnit.{2} => GradedAlgebra.Graded) (θ := fun _ => GradedAlgebra.gradedTwist)
    GradedAlgebra.gradedRegions (subset_refl S)
  have h₂ := (FurtherNotions.RTDefect.regionInclusion_map_twist (k := ZMod 7)
    (C := fun _ : PUnit.{2} => GradedAlgebra.Graded) (θ := fun _ => GradedAlgebra.gradedTwist)
    E (subset_refl S) (F.obj (𝟙_ _))).symm.trans ((congrArg F'.map h₁).trans (F'.map_id _))
  have h₃ : F'.map (F.mapAut _ σ ^ (1 : ℤ)).hom = F'.map (𝟙 _) :=
    (congrArg Iso.hom (hc.trans (fullTurns_eq_refl h₂ c))).trans (F'.map_id _).symm
  have h₄ : F.map σ.hom = F.map (𝟙 _) :=
    (congrArg Iso.hom (zpow_one (F.mapAut _ σ)).symm).trans
      ((F'.map_injective h₃).trans (F.map_id _).symm)
  have h₅ := (bijective_regionFunctor_map (k := ZMod 7)
    (C := fun _ : PUnit.{2} => GradedAlgebra.Graded) (θ := fun _ => GradedAlgebra.gradedTwist)
    (E := E) (Finset.eq_singleton_iff_unique_mem.2 ⟨hr, fun _ _ => rfl⟩) hr _ _).1 h₄
  exact absurd h₅ (by decide)

/-- **A line with a twist.**  A full turn changes the sum of the lines graded by `ℤ/3`, and so do
two of them. -/
theorem exists_isTurn_gradedLine :
    ∃ ρ, StrandLabel.IsTurn (C := fun _ => GradedAlgebra.Graded) (.inl ⟨gradedLine, subset_rfl⟩)
      1 ρ ∧ ρ.hom ≠ 𝟙 _ ∧ ρ.hom ≫ ρ.hom ≠ 𝟙 _ :=
  ⟨_, isTurn_length (C := fun _ : PUnit.{2} => GradedAlgebra.Graded)
    (.inl ⟨gradedLine, subset_rfl⟩), twist_strand_gradedLine_ne⟩

end DefectTQFT.RTDefect.TurnsSanity

end
