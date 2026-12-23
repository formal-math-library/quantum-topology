/-
Turns of the strands at punctures.
-/
import Canon.DefectTQFT.RTDefect.Data.Turns
import Canon.Lemmas.FurtherTheory.RTDefect.Multimodule
import Canon.Lemmas.FurtherNotions.RTDefect.InclusionTwist

/-!
# Turns of strands

A turn of a strand by a number of walls is one automorphism at most, turns after each other add up,
and a turn by all walls is the twist.

## Main results

* `DefectTQFT.RTDefect.StrandLabel.IsTurn.unique`
* `DefectTQFT.RTDefect.StrandLabel.IsTurn.add`
-/

open CategoryTheory MonoidalCategory TensorCat FurtherTheory.RTDefect

noncomputable section

universe v u

namespace DefectTQFT.RTDefect

section Turns

variable {B : Type u} [Category.{v} B] (θ : 𝟭 B ≅ 𝟭 B)

@[simp]
theorem fullTurns_zero (X : B) : fullTurns θ 0 X = Iso.refl _ :=
  congrArg (Iso.app · X) (zpow_zero (G := Aut (𝟭 B)) _)

@[simp]
theorem fullTurns_one (X : B) : fullTurns θ 1 X = θ.app X :=
  congrArg (Iso.app · X) (zpow_one (G := Aut (𝟭 B)) _)

theorem fullTurns_add (a b : ℤ) (X : B) :
    fullTurns θ (a + b) X = fullTurns θ a X ≪≫ fullTurns θ b X :=
  (congrArg (fullTurns θ · X) (add_comm a b)).trans
    (congrArg (Iso.app · X) (zpow_add (G := Aut (𝟭 B)) _ b a))

theorem fullTurns_neg (a : ℤ) (X : B) : fullTurns θ (-a) X = (fullTurns θ a X).symm :=
  congrArg (Iso.app · X) (zpow_neg (α := Aut (𝟭 B)) _ a)

/-- Full turns are natural. -/
theorem comp_fullTurns {X Y : B} (f : X ⟶ Y) (a : ℤ) :
    f ≫ (fullTurns θ a Y).hom = (fullTurns θ a X).hom ≫ f :=
  NatTrans.naturality (F := 𝟭 B) (G := 𝟭 B) _ f

/-- Full turns are powers of the twist. -/
theorem fullTurns_eq_zpow (c : ℤ) (X : B) : fullTurns θ c X = (show Aut X from θ.app X) ^ c :=
  map_zpow (MonoidHom.mk' (fun η : Aut (𝟭 B) => (show Aut X from Iso.app η X)) fun _ _ => rfl)
    (show Aut (𝟭 B) from θ) c

/-- Full turns of an object with trivial twist. -/
theorem fullTurns_eq_refl {B : Type*} [Category* B] {θ : 𝟭 B ≅ 𝟭 B} {X : B}
    (h : θ.hom.app X = 𝟙 X) (c : ℤ) : fullTurns θ c X = CategoryTheory.Iso.refl X :=
  (fullTurns_eq_zpow θ c X).trans
    ((congrArg (fun τ : Aut X => τ ^ c) (Iso.ext h)).trans (one_zpow c))

end Turns

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}

attribute [local instance] regionPivotal

/-- Nothing is turned. -/
theorem isTurn_zero {I : Finset ι} (X : StrandLabel P E I) :
    X.IsTurn 0 (CategoryTheory.Iso.refl _) := by
  rcases X with x | w
  · refine ⟨0, 0, by simp, Nat.zero_le _, fun _ => rfl, CategoryTheory.Iso.ext ?_⟩
    let F := FurtherNotions.RTDefect.regionInclusion E x.2
    exact (((congrArg₂ (fun u v => F.map (Iso.hom u) ≫ Iso.hom v)
      (x.1.multimodule.rotation_zero (Nat.zero_le _) fun _ => rfl) (fullTurns_zero _ _)).trans
        (Category.comp_id _)).trans (F.map_id _)).symm
  · exact ⟨0, by simp, (fullTurns_zero _ _).symm⟩

/-- A turn of a line by walls is a rotation by less than all walls and full turns. -/
theorem exists_lt_of_isTurn {I : Finset ι} {x : LineLabel P E} (hx : x.size ≠ 0)
    (h : loopRegions x.region ⊆ I) {r : ℤ}
    {ρ : (StrandLabel.obj (.inl ⟨x, h⟩ : StrandLabel P E I)) ≅ _}
    (hρ : StrandLabel.IsTurn (.inl ⟨x, h⟩) r ρ) :
    ∃ (p : ℕ) (c : ℤ), p < x.size ∧ r = p + c * x.size ∧ ∃ hp h',
      ρ = (FurtherNotions.RTDefect.regionInclusion E h).mapIso (x.multimodule.rotation p hp h') ≪≫
        fullTurns (regionProduct E I).twist c _ := by
  obtain ⟨p, c, hr, hp, h', hρ⟩ := hρ
  rcases hp.lt_or_eq with hlt | rfl
  · exact ⟨p, c, hlt, hr, hp, h', hρ⟩
  · refine ⟨0, c + 1, Nat.pos_of_ne_zero hx, by rw [hr]; push_cast; ring, Nat.zero_le _,
      fun _ => rfl, hρ.trans ?_⟩
    let F := FurtherNotions.RTDefect.regionInclusion E h
    let τ := (regionProduct E I).twist
    have e₁ : F.map (x.multimodule.rotation x.size hp h').hom =
        (fullTurns τ 1 (F.obj x.multimodule.obj)).hom :=
      (congrArg (fun u => F.map (Iso.hom u)) (x.multimodule.rotation_full hp h')).trans
        ((FurtherNotions.RTDefect.regionInclusion_map_twist E h _).trans
          (congrArg Iso.hom (fullTurns_one τ _)).symm)
    have e₀ : F.map (x.multimodule.rotation 0 (Nat.zero_le _) fun _ => rfl).hom = 𝟙 _ :=
      (congrArg (fun u => F.map (Iso.hom u)) (x.multimodule.rotation_zero _ _)).trans (F.map_id _)
    refine Iso.ext ((congrArg (· ≫ _) e₁).trans (Eq.trans ?_ (congrArg (· ≫ _) e₀.symm)))
    exact (congrArg Iso.hom ((fullTurns_add τ 1 c _).symm.trans
      (congrArg (fullTurns τ · _) (add_comm 1 c)))).trans (Category.id_comp _).symm

/-- A line without walls is not turned, and its object has trivial twist. -/
theorem isTurn_of_size_eq_zero {I : Finset ι} {x : LineLabel P E} (hx : x.size = 0)
    (h : loopRegions x.region ⊆ I) {r : ℤ}
    {ρ : (StrandLabel.obj (.inl ⟨x, h⟩ : StrandLabel P E I)) ≅ _}
    (hρ : StrandLabel.IsTurn (.inl ⟨x, h⟩) r ρ) :
    r = 0 ∧ ρ = CategoryTheory.Iso.refl _ ∧
      (regionProduct E I).twist.hom.app ((FurtherNotions.RTDefect.regionInclusion E h).obj x.obj) =
        𝟙 _ := by
  obtain ⟨p, c, hr, hp, h', hρ⟩ := hρ
  let F := FurtherNotions.RTDefect.regionInclusion E h
  have h₁ {p : ℕ} (h : p = 0) (hp h') : x.multimodule.rotation p hp h' =
      CategoryTheory.Iso.refl _ := by
    subst h
    exact x.multimodule.rotation_zero hp h'
  have h₂ : (regionProduct E I).twist.hom.app (F.obj x.obj) = 𝟙 _ :=
    (FurtherNotions.RTDefect.regionInclusion_map_twist E h _).symm.trans
      ((congrArg (fun u => F.map (Iso.hom u)) ((x.multimodule.rotation_full le_rfl
        fun i => (Fin.cast hx i).elim0).symm.trans (h₁ hx _ _))).trans (F.map_id _))
  obtain rfl : p = 0 := Nat.le_zero.1 (hx ▸ hp)
  refine ⟨by simp [hr, hx], hρ.trans (CategoryTheory.Iso.ext ?_), h₂⟩
  exact (congrArg₂ (fun u v => F.map (Iso.hom u) ≫ Iso.hom v) (h₁ rfl _ _)
    (fullTurns_eq_refl h₂ c)).trans ((Category.comp_id _).trans (F.map_id _))

/-- There is one turn by a given number of walls at most. -/
theorem StrandLabel.IsTurn.unique {I : Finset ι} {X : StrandLabel P E I} {r : ℤ}
    {ρ ρ' : X.obj ≅ X.obj} (h : X.IsTurn r ρ) (h' : X.IsTurn r ρ') : ρ = ρ' := by
  rcases X with ⟨x, hI⟩ | w
  · by_cases hx : x.size = 0
    · exact (isTurn_of_size_eq_zero hx hI h).2.1.trans (isTurn_of_size_eq_zero hx hI h').2.1.symm
    · obtain ⟨p, c, hp, hr, h₁, h₂, rfl⟩ := exists_lt_of_isTurn hx hI h
      obtain ⟨p', c', hp', hr', h₁', h₂', rfl⟩ := exists_lt_of_isTurn hx hI h'
      have hn : (x.size : ℤ) ≠ 0 := by exact_mod_cast hx
      have e := congrArg (· % (x.size : ℤ)) (hr.symm.trans hr')
      simp only [Int.add_mul_emod_self_right] at e
      rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at e
      obtain rfl : p = p' := by exact_mod_cast e
      obtain rfl : c = c' := mul_right_cancel₀ hn (add_left_cancel (hr.symm.trans hr'))
      rfl
  · obtain ⟨c, hr, rfl⟩ := h
    obtain ⟨c', hr', rfl⟩ := h'
    obtain rfl : c = c' := by omega
    rfl

/-- Turns by all walls are full turns. -/
theorem isTurn_mul_length {I : Finset ι} (X : StrandLabel P E I) (c : ℤ) :
    X.IsTurn (c * X.walls.length) (fullTurns (regionProduct E I).twist c X.obj) := by
  rcases X with ⟨x, hI⟩ | w
  · refine ⟨0, c, by simp [StrandLabel.walls], Nat.zero_le _, fun _ => rfl,
      CategoryTheory.Iso.ext ?_⟩
    let F := FurtherNotions.RTDefect.regionInclusion E hI
    exact ((congrArg (fun u => F.map (Iso.hom u) ≫ _)
      (x.multimodule.rotation_zero (Nat.zero_le _) fun _ => rfl)).trans
        ((congrArg (· ≫ _) (F.map_id _)).trans (Category.id_comp _))).symm
  · exact ⟨c, rfl, rfl⟩

/-- A turn by all walls is the twist. -/
theorem isTurn_length {I : Finset ι} (X : StrandLabel P E I) :
    X.IsTurn X.walls.length ((regionProduct E I).twist.app X.obj) := by
  simpa using isTurn_mul_length X 1

/-- Turns after each other add up. -/
theorem StrandLabel.IsTurn.add {I : Finset ι} {X : StrandLabel P E I} {r r' : ℤ}
    {ρ ρ' : X.obj ≅ X.obj} (h : X.IsTurn r ρ) (h' : X.IsTurn r' ρ') :
    X.IsTurn (r + r') (ρ ≪≫ ρ') := by
  rcases X with ⟨x, hI⟩ | w
  · by_cases hx : x.size = 0
    · obtain ⟨rfl, rfl, -⟩ := isTurn_of_size_eq_zero hx hI h
      obtain ⟨rfl, rfl, -⟩ := isTurn_of_size_eq_zero hx hI h'
      rw [Iso.refl_trans]
      exact isTurn_zero (.inl ⟨x, hI⟩)
    obtain ⟨p, c, hp, rfl, h₁, h₂, rfl⟩ := exists_lt_of_isTurn hx hI h
    obtain ⟨p', c', hp', rfl, h₁', h₂', rfl⟩ := exists_lt_of_isTurn hx hI h'
    let F := FurtherNotions.RTDefect.regionInclusion E hI
    let τ := (regionProduct E I).twist
    let N := x.multimodule
    have key : (F.mapIso (N.rotation p h₁ h₂) ≪≫ fullTurns τ c _) ≪≫
        F.mapIso (N.rotation p' h₁' h₂') ≪≫ fullTurns τ c' _ =
          F.mapIso (N.rotation p h₁ h₂ ≪≫ N.rotation p' h₁' h₂') ≪≫ fullTurns τ (c + c') _ := by
      refine CategoryTheory.Iso.ext ?_
      simp only [Iso.trans_hom, Functor.mapIso_hom, F.map_comp, fullTurns_add, Category.assoc]
      rw [← reassoc_of% comp_fullTurns τ (F.map (N.rotation p' h₁' h₂').hom) c]
    have hadd (a b : ℕ) (i : Fin x.size) :
        (finRotate x.size ^ (a + b)) i = (finRotate x.size ^ a) ((finRotate x.size ^ b) i) := by
      rw [pow_add, Equiv.Perm.mul_apply]
    by_cases hle : p + p' ≤ x.size
    · have h₃ i := (congrArg (fun i => (x.wall i, x.sign i)) (hadd p p' i)).trans
        ((h₂ _).trans (h₂' i))
      refine ⟨p + p', c + c', by push_cast; ring, hle, h₃, key.trans ?_⟩
      exact congrArg (F.mapIso · ≪≫ _) (N.rotation_add p p' h₁ h₁' hle h₂ h₂' h₃).symm
    · obtain ⟨q, rfl⟩ : ∃ q, p' = x.size - p + q := ⟨p + p' - x.size, by omega⟩
      have hn (i : Fin x.size) : (finRotate x.size ^ x.size) i = i :=
        Fin.ext ((val_finRotate_pow _ i).trans (by simp [Nat.mod_eq_of_lt i.isLt]))
      have hp₂ : p + (x.size - p) = x.size := by omega
      have h₃ i : (x.wall ((finRotate x.size ^ (x.size - p)) i),
          x.sign ((finRotate x.size ^ (x.size - p)) i)) = (x.wall i, x.sign i) := by
        have h := h₂ ((finRotate x.size ^ (x.size - p)) i)
        rw [← hadd, hp₂, hn] at h
        exact h.symm
      have h₄ i : (x.wall ((finRotate x.size ^ q) i), x.sign ((finRotate x.size ^ q) i)) =
          (x.wall i, x.sign i) := by
        have h := h₂' i
        rw [hadd] at h
        exact (h₃ _).symm.trans h
      have e {a : ℕ} (ha : a = x.size) (h h') : N.rotation a h h' =
          (regionProduct E (loopRegions x.region)).twist.app N.obj := by
        subst ha
        exact N.rotation_full h h'
      have h₅ i := (congrArg (fun i => (x.wall i, x.sign i)) (hadd p (x.size - p) i)).trans
        ((h₂ _).trans (h₃ i))
      have e' : N.rotation p h₁ h₂ ≪≫ N.rotation (x.size - p + q) h₁' h₂' =
          (regionProduct E (loopRegions x.region)).twist.app N.obj ≪≫
            N.rotation q (by omega) h₄ := by
        rw [N.rotation_add _ q (Nat.sub_le _ _) (by omega) h₁' h₃ h₄ h₂', ← Iso.trans_assoc,
          ← N.rotation_add p _ h₁ (Nat.sub_le _ _) hp₂.le h₂ h₃ h₅, e hp₂]
      have hq : q ≤ x.size := by omega
      have e₆ (d : ℤ) : F.mapIso ((regionProduct E (loopRegions x.region)).twist.app N.obj ≪≫
          N.rotation q hq h₄) ≪≫ fullTurns τ d _ =
            F.mapIso (N.rotation q hq h₄) ≪≫ fullTurns τ (1 + d) _ := by
        refine CategoryTheory.Iso.ext ?_
        rw [fullTurns_add, fullTurns_one]
        simp only [Iso.trans_hom, Functor.mapIso_hom, F.map_comp, Category.assoc]
        refine (congrArg (· ≫ _)
          (FurtherNotions.RTDefect.regionInclusion_map_twist E hI N.obj)).trans ?_
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
          (τ.hom.naturality (F.map (N.rotation q hq h₄).hom)).symm).trans (Category.assoc _ _ _))
      refine ⟨q, 1 + (c + c'), ?_, hq, h₄,
        key.trans ((congrArg (F.mapIso · ≪≫ _) e').trans (e₆ (c + c')))⟩
      have h := congrArg (Nat.cast (R := ℤ)) hp₂
      push_cast at h ⊢
      linarith
  · obtain ⟨c, rfl, rfl⟩ := h
    obtain ⟨c', rfl, rfl⟩ := h'
    exact ⟨c + c', by ring, (fullTurns_add _ _ _ _).symm⟩

/-- Two turns of a strand that differ by all walls some times differ by full turns. -/
theorem StrandLabel.IsTurn.eq_trans_fullTurns {I : Finset ι} {X : StrandLabel P E I} {r r' n : ℤ}
    {ρ ρ' : X.obj ≅ X.obj} (h : X.IsTurn r ρ) (h' : X.IsTurn r' ρ')
    (hn : X.walls ≠ [] → r = r' + n * X.walls.length) :
    ρ = ρ' ≪≫ fullTurns (regionProduct E I).twist n X.obj := by
  by_cases hX : X.walls = []
  · rcases X with ⟨x, hI⟩ | ⟨w, s⟩
    · obtain ⟨-, rfl, hθ⟩ := isTurn_of_size_eq_zero (List.ofFn_eq_nil_iff.1 hX) hI h
      obtain ⟨-, rfl, -⟩ := isTurn_of_size_eq_zero (List.ofFn_eq_nil_iff.1 hX) hI h'
      exact ((congrArg (_ ≪≫ ·) (fullTurns_eq_refl hθ n)).trans (Iso.refl_trans _)).symm
    · exact absurd hX (List.cons_ne_nil _ _)
  · exact h.unique (hn hX ▸ h'.add (isTurn_mul_length X n))

/-- Functors keep the equivariance of actions. -/
theorem map_comp_action {B : Type*} [Category* B] [MonoidalCategory B] {D : Type*} [Category* D]
    [MonoidalCategory D] (F : B ⥤ D) [F.LaxMonoidal] {A A' M : B} {W : D} (f : W ⟶ F.obj A)
    (h : A = A') {a b : A' ⊗ M ⟶ M} {φ : M ⟶ M} (hφ : a ≫ φ = A' ◁ φ ≫ b) :
    (f ▷ F.obj M ≫ Functor.LaxMonoidal.μ F A M ≫ F.map (eqToHom (congrArg (· ⊗ M) h) ≫ a)) ≫
        F.map φ =
      W ◁ F.map φ ≫ f ▷ F.obj M ≫ Functor.LaxMonoidal.μ F A M ≫
        F.map (eqToHom (congrArg (· ⊗ M) h) ≫ b) := by
  subst h
  simp only [eqToHom_refl, Category.id_comp, Category.assoc]
  rw [← F.map_comp, hφ, F.map_comp, whisker_exchange_assoc,
    Functor.LaxMonoidal.μ_natural_right_assoc]

/-- A turn by `r` walls carries the action of each wall to that of the wall `r` further on. -/
theorem StrandLabel.IsTurn.comp_action {I : Finset ι} {X : StrandLabel P E I} {r : ℕ}
    {ρ : X.obj ≅ X.obj} (h : X.IsTurn r ρ) {i : ℕ} {w : WallAmong P I} {s : ℤˣ}
    {a b : (w.mon E).X ⊗ X.obj ⟶ X.obj} (ha : X.actions[i]? = some ⟨w, s, a⟩)
    (hb : X.actions[i + r]? = some ⟨w, s, b⟩) :
    a ≫ ρ.hom = (w.mon E).X ◁ ρ.hom ≫ b := by
  rcases X with ⟨x, hI⟩ | ⟨w', s'⟩
  · obtain ⟨hi, ha⟩ := List.getElem?_eq_some_iff.1 ha
    obtain ⟨hj, hb⟩ := List.getElem?_eq_some_iff.1 hb
    have hn : (StrandLabel.actions (.inl ⟨x, hI⟩ : StrandLabel P E I)).length = x.size :=
      List.length_ofFn
    rw [hn] at hi hj
    obtain ⟨p, c, hp, hr, h₁, h₂, rfl⟩ := exists_lt_of_isTurn (by omega) hI h
    have e := congrArg (· % (x.size : ℤ)) hr
    simp only [Int.add_mul_emod_self_right] at e
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at e
    obtain rfl : r = p := by exact_mod_cast e
    obtain rfl : c = 0 :=
      (by simpa using hr : c = 0 ∨ x.size = 0).resolve_right (by omega)
    let F := FurtherNotions.RTDefect.regionInclusion E hI
    let B := regionRibbon E _ x.isRibbon
    let alg (w : WallAmong P (loopRegions x.region)) : Mon B.Obj := ⟨(w.algebra E x.isRibbon).obj⟩
    have hs (c : WallAmong P (loopRegions x.region) × ℤˣ) :
        (wallFunctor P E _ c.1.2.1 c.1.2.2).obj c.1.1.surface.obj = (signedAlgebra B alg c).X := by
      simp only [signedAlgebra]
      split <;> rfl
    let A (j : Fin x.size) (c : WallAmong P (loopRegions x.region) × ℤˣ)
        (hc : (x.wall j, x.sign j) = c) :
        Σ w : WallAmong P I, ℤˣ × ((w.mon E).X ⊗ F.obj x.obj ⟶ F.obj x.obj) :=
      ⟨⟨c.1.1, hI c.1.2.1, hI c.1.2.2⟩, c.2,
        (FurtherNotions.RTDefect.wallInclusionIso P E hI c.1.2.1 c.1.2.2).inv.app _ ▷ _ ≫
          Functor.LaxMonoidal.μ F _ x.obj ≫
            F.map (eqToHom (congrArg (· ⊗ x.obj) (hs c)) ≫ (x.multimodule.act j hc).smul)⟩
    have hA (j c hc) : A j _ rfl = A j c hc := by
      subst hc
      rfl
    have ha : A ⟨i, by omega⟩ _ rfl = ⟨w, s, a⟩ := (List.getElem_ofFn ..).symm.trans ha
    have hb : A ⟨i + r, by omega⟩ _ rfl = ⟨w, s, b⟩ := (List.getElem_ofFn ..).symm.trans hb
    have hi' : (finRotate x.size ^ r) ⟨i, by omega⟩ = ⟨i + r, by omega⟩ :=
      Fin.ext ((val_finRotate_pow r _).trans (Nat.mod_eq_of_lt hj))
    have hc := h₂ ⟨i, by omega⟩
    have hact := x.multimodule.rotation_act r h₁ h₂ ⟨i, by omega⟩
    rw [Nat.div_eq_of_lt hj, Function.iterate_zero, id_eq] at hact
    rw [← hi'] at hb
    have hb := (hA _ _ hc).symm.trans hb
    obtain ⟨rfl, ha⟩ := Sigma.mk.inj_iff.1 ha
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq ha)
    obtain ⟨-, rfl⟩ := Prod.mk.inj (eq_of_heq (Sigma.mk.inj_iff.1 hb).2)
    have hρ : (F.mapIso (x.multimodule.rotation r h₁ h₂) ≪≫
        fullTurns (regionProduct E I).twist 0 _).hom = F.map (x.multimodule.rotation r h₁ h₂).hom :=
      (congrArg (F.map _ ≫ Iso.hom ·) (fullTurns_zero _ _)).trans (Category.comp_id _)
    refine (congrArg (_ ≫ ·) hρ).trans (Eq.trans ?_ (congrArg (_ ◁ · ≫ _) hρ.symm))
    exact map_comp_action F _ (hs _) hact
  · obtain ⟨hi, ha⟩ := List.getElem?_eq_some_iff.1 ha
    obtain ⟨hj, hb⟩ := List.getElem?_eq_some_iff.1 hb
    obtain ⟨c, hc, rfl⟩ := h
    change i + r < 2 at hj
    obtain rfl : c = 0 := by omega
    obtain rfl : r = 0 := by omega
    obtain ⟨-, rfl⟩ := Prod.mk.inj (eq_of_heq (Sigma.mk.inj_iff.1 (ha.symm.trans hb)).2)
    rw [fullTurns_zero]
    simp

end DefectTQFT.RTDefect

end
