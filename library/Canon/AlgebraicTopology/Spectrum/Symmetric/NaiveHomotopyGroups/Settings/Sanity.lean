import Canon.AlgebraicTopology.Spectrum.Symmetric.NaiveHomotopyGroups.Settings
import Mathlib.Algebra.Category.Grp.FilteredColimits

open CategoryTheory Limits Equiv InjectionMonoid

noncomputable section

attribute [local instance high] Rep.hV2 Finsupp.module Submodule.Quotient.module

namespace SymmetricSpectrum.Sanity

variable {W : Type} [AddCommGroup W]

section EilenbergMacLane
variable {C : Type} [Category.{0} C] {S : HomotopySetting.{0} C} {P : LevelSetting S}

/-- For a trivial `M`-module `W` (`HW` the ordinary Eilenberg-Mac Lane spectrum) `M` acts
trivially on `π̂_0 HW`. -/
theorem eilenbergMacLane_trivial_action (E : EilenbergMacLaneSetting P) (f : InjectionMonoid) :
    (P.action 0 (E.eilenbergMacLane (Representation.trivial ℤ InjectionMonoid W))).ρ f =
      LinearMap.id := by
  unfold EilenbergMacLaneSetting.eilenbergMacLane
  set A := eilenbergMacLaneCoefficients (Representation.trivial ℤ InjectionMonoid W)
  set D := P.homotopy 0 (E.linearize A)
  have hact (m : ℕ) (γ : Perm (Fin (m + 2))) (y : D.levels.obj (m + 2)) :
      ((Perm.sign γ : ℤˣ) : ℤ) • D.act (m + 2) γ y = y := by
    have h : (E.homotopyIso A m).hom (((Perm.sign γ : ℤˣ) : ℤ) • D.act (m + 2) γ y) =
        (E.homotopyIso A m).hom y := by
      rw [map_zsmul, E.homotopyIso_act, smul_smul, ← Units.val_mul, Int.units_mul_self,
        Units.val_one, one_smul]
      exact Subtype.ext rfl
    simpa only [Iso.hom_inv_id_apply] using congrArg (E.homotopyIso A m).inv h
  ext x
  obtain ⟨n, y, rfl⟩ := Concrete.colimit_exists_rep D.levels x
  obtain ⟨m, h, γ, hγ⟩ := exists_perm_extending f n 2
  rw [(P.action 0 (E.linearize A)).ρ_ι f h γ hγ, hact, LinearMap.id_apply]
  exact colimit.w_apply D.levels (homOfLE h) y

/-- Characterisation (half of `π̂_0 HW ≅ W`): `W^(n+2) → π̂_0 HW`, `w ↦ [w]` (through
`π_{n+2}(HW)_{n+2} ≅ W^(n+2)`), is injective. -/
theorem eilenbergMacLane_naive_injective (E : EilenbergMacLaneSetting P)
    (ρ : Representation ℤ InjectionMonoid W) (n : ℕ) :
    Function.Injective fun w : filtration ρ (n + 2) =>
      (P.naiveIso 0 (E.eilenbergMacLane ρ)).hom
        (colimit.ι (P.homotopy 0 (E.eilenbergMacLane ρ)).levels (n + 2)
          ((E.homotopyIso (eilenbergMacLaneCoefficients ρ) n).inv w)) := by
  unfold EilenbergMacLaneSetting.eilenbergMacLane
  intro a b hab
  have h1 := congrArg
    (ConcreteCategory.hom (P.naiveIso 0 (E.linearize (eilenbergMacLaneCoefficients ρ))).inv) hab
  simp only [Iso.hom_inv_id_apply] at h1
  obtain ⟨k, f, g, hfg⟩ := (Concrete.colimit_rep_eq_iff_exists _ _ _).1 h1
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by have := leOfHom f; omega⟩
  have hk : n ≤ k := by have := leOfHom f; omega
  obtain rfl : f = g := Subsingleton.elim _ _
  obtain rfl : f = homOfLE (Nat.add_le_add_right hk 2) := Subsingleton.elim _ _
  have key (c : (eilenbergMacLaneCoefficients ρ).levels.obj (n + 2)) :
      (E.homotopyIso (eilenbergMacLaneCoefficients ρ) k).hom
        ((P.homotopy 0 (E.linearize (eilenbergMacLaneCoefficients ρ))).levels.map
          (homOfLE (Nat.add_le_add_right hk 2))
          ((E.homotopyIso (eilenbergMacLaneCoefficients ρ) n).inv c)) =
        (eilenbergMacLaneCoefficients ρ).levels.map (homOfLE (Nat.add_le_add_right hk 2)) c := by
    have := ConcreteCategory.congr_hom (E.homotopyIso_map (eilenbergMacLaneCoefficients ρ) hk)
      ((E.homotopyIso (eilenbergMacLaneCoefficients ρ) n).inv c)
    simpa only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply] using this
  have h2 := congrArg (E.homotopyIso (eilenbergMacLaneCoefficients ρ) k).hom hfg
  exact Subtype.ext (congrArg Subtype.val ((key a).symm.trans (h2.trans (key b))) :)

/-- Characterisation: `π̂_k HW = 0` for `k ≠ 0` (the homotopy of `HW` is concentrated in degree
`0`). -/
theorem eilenbergMacLane_naive_subsingleton (E : EilenbergMacLaneSetting P)
    (ρ : Representation ℤ InjectionMonoid W) (k : ℤ) (hk : k ≠ 0) :
    Subsingleton ((S.naive k).obj (E.eilenbergMacLane ρ)) := by
  set D := P.homotopy k (E.eilenbergMacLane ρ)
  have hD : Subsingleton D.naive := ⟨fun a b => by
    obtain ⟨n, y, rfl⟩ := Concrete.colimit_exists_rep D.levels a
    obtain ⟨m, z, rfl⟩ := Concrete.colimit_exists_rep D.levels b
    have hs := E.homotopy_subsingleton (eilenbergMacLaneCoefficients ρ) k hk (n + m)
    rw [← colimit.w_apply D.levels (homOfLE (by omega : n ≤ n + m)) y,
      ← colimit.w_apply D.levels (homOfLE (by omega : m ≤ n + m)) z,
      @Subsingleton.elim _ hs (D.levels.map _ y) (D.levels.map _ z)]⟩
  refine ⟨fun a b => ?_⟩
  rw [← Iso.inv_hom_id_apply (P.naiveIso k _) a, ← Iso.inv_hom_id_apply (P.naiveIso k _) b,
    Subsingleton.elim (ConcreteCategory.hom (P.naiveIso k _).inv a)
      (ConcreteCategory.hom (P.naiveIso k _).inv b)]

end EilenbergMacLane

section Truncation
variable {C : Type} [Category.{0} C] {S : HomotopySetting.{0} C} {P : LevelSetting S}
  (T : TruncationSetting P)

/-- Characterisation (Example 8.23): every naive homotopy group `π̂_k (F₁S¹)≤i` is `0`. -/
theorem truncatedFree_naive_subsingleton (i : ℕ) (k : ℤ) :
    Subsingleton ((S.naive k).obj (T.truncatedFree i)) := by
  set D := P.homotopy k (T.truncatedFree i)
  have hD : Subsingleton D.naive := ⟨fun a b => by
    obtain ⟨n, y, rfl⟩ := Concrete.colimit_exists_rep D.levels a
    obtain ⟨m, z, rfl⟩ := Concrete.colimit_exists_rep D.levels b
    have hs := T.subsingleton_homotopy i (n + m + i + 1) (by omega) k (S.free 1 1)
    rw [← colimit.w_apply D.levels (homOfLE (by omega : n ≤ n + m + i + 1)) y,
      ← colimit.w_apply D.levels (homOfLE (by omega : m ≤ n + m + i + 1)) z,
      @Subsingleton.elim _ hs (D.levels.map _ y) (D.levels.map _ z)]⟩
  refine ⟨fun a b => ?_⟩
  rw [← Iso.inv_hom_id_apply (P.naiveIso k _) a, ← Iso.inv_hom_id_apply (P.naiveIso k _) b,
    Subsingleton.elim (ConcreteCategory.hom (P.naiveIso k _).inv a)
      (ConcreteCategory.hom (P.naiveIso k _).inv b)]

/-- Characterisation: every class of `π_{k+n}` of level `n ≤ i + 1` of `(F₁S¹)≤i` stabilises to
`0` in level `i + 1`. -/
theorem truncatedFree_stabilisation_zero (i n : ℕ) (h : n ≤ i + 1) (k : ℤ)
    (x : (P.homotopy k (T.truncatedFree i)).levels.obj n) :
    (P.homotopy k (T.truncatedFree i)).levels.map (homOfLE h) x = 0 :=
  @Subsingleton.elim _ (T.subsingleton_homotopy i (i + 1) (Nat.lt_succ_self i) k (S.free 1 1)) _ _

/-- Level `0` of `(F₁S¹)≤i` is a point, as is `(F₁S¹)₀`. -/
theorem truncatedFree_ev_zero (i : ℕ) : Subsingleton ((T.ev 0).obj (T.truncatedFree i)).X := by
  have := T.isIso_ev i 0 (Nat.zero_le i) (S.free 1 1)
  set φ := (T.ev 0).map ((T.toTruncate i).app (S.free 1 1))
  have e (x : ((T.ev 0).obj (T.truncatedFree i)).X) : φ.toFun ((inv φ).toFun x) = x :=
    congrArg (fun ψ : _ ⟶ _ => Pointed.Hom.toFun ψ x) (IsIso.inv_hom_id φ)
  refine ⟨fun a b => ?_⟩
  rw [← e a, ← e b, @Subsingleton.elim _ T.subsingleton_ev_free ((inv φ).toFun a) ((inv φ).toFun b)]

/-- Degenerate (`i = 0`): `(F₁S¹)≤0` is a point in every level, the trivial spectrum. -/
theorem truncatedFree_zero_trivial (n : ℕ) :
    Subsingleton ((T.ev n).obj (T.truncatedFree 0)).X := by
  rcases n with _ | n
  · exact truncatedFree_ev_zero T 0
  · exact T.subsingleton_ev 0 (n + 1) (Nat.succ_pos n) (S.free 1 1)

end Truncation

section TwistedSmash
variable {C : Type} [Category.{0} C] {S : HomotopySetting.{0} C} {P : LevelSetting S}

/-- Uniqueness: two maps out of `L ⊳ₘ X` that agree after `η_{L,X}` are equal. -/
theorem twisted_hom_ext {m : ℕ} (T : TwistedSmash P m) {L : T.Coeff} {X Y : C}
    {f g : T.twisted L X ⟶ Y} (h : T.eta L X ≫ T.shift.map f = T.eta L X ≫ T.shift.map g) :
    f = g :=
  (T.existsUnique_lift L X Y _).unique h rfl

/-- Not an example: `η_{L,X}` is zero only if `L ⊳ₘ X` is. -/
theorem isZero_twisted [HasZeroMorphisms C] [HasZeroObject C] {m : ℕ}
    (T : TwistedSmash P m) [T.shift.PreservesZeroMorphisms] {L : T.Coeff} {X : C}
    (h : T.eta L X = 0) : IsZero (T.twisted L X) :=
  (IsZero.iff_id_eq_zero _).2 (twisted_hom_ext T (by rw [h, zero_comp, zero_comp]))

/-- Every object with the trivial action. -/
def trivialAction (G : Type) [Monoid G] : C ⥤ Action C G where
  obj X := Action.trivial G X
  map f := { hom := f, comm := fun g => (Category.id_comp f).trans (Category.comp_id f).symm }

theorem blockSum_zero (p : Perm (Fin 0) × InjectionMonoid) : blockSum 0 p = p.2 := by
  have : p.1 = 1 := Subsingleton.elim _ _
  show permExtend 0 p.1 * shiftPow 0 p.2 = p.2
  rw [this, map_one, one_mul]; rfl

theorem equivariantNaive_trivial_ρ (k : ℤ) (X : C) (p : Perm (Fin 0) × InjectionMonoid) :
    (P.equivariantNaive k (Action.trivial _ X)).ρ p = twistedShift 0 (P.action k X).ρ p := by
  refine LinearMap.ext fun x => ?_
  have h := DFunLike.congr_fun (P.naiveMap_id k X) ((P.action k X).ρ p.2 x)
  refine Eq.trans h ?_
  have h2 : twistedShift 0 (P.action k X).ρ p = (P.action k X).ρ p.2 := by
    show ((Perm.sign p.1 : ℤˣ) : ℤ) • (P.action k X).ρ (blockSum 0 p) = _
    rw [blockSum_zero, Subsingleton.elim p.1 1, map_one, Units.val_one, one_smul]
  rw [h2]; rfl

/-- (8.14) for `m = 0`, in a degree `j` equal to `k`. -/
def untwist {j k : ℤ} (h : j = k) (X : C) : P.equivariantNaive j (Action.trivial (Perm (Fin 0)) X) ≅
    Rep.of (twistedShift 0 (P.action k X).ρ) := by
  subst h
  exact Rep.mkIso (.mk (.refl ℤ (P.homotopy j X).naive) (equivariantNaive_trivial_ρ j X))

theorem untwist_naturality {j k : ℤ} (h : j = k) {X Y : C} (f : X ⟶ Y)
    (x : (P.homotopy j X).naive) :
    (untwist h Y).hom (P.naiveMap j f x) = P.naiveMap k f ((untwist h X).hom x) := by
  subst h; rfl

/-- Example: `S⁰ ⊳₀ X = X`. -/
def sphereSmash (P : LevelSetting S) : TwistedSmash P 0 where
  Coeff := Unit
  smash _ X := Action.trivial _ X
  shift := trivialAction _
  twisted _ X := X
  eta _ _ := 𝟙 _
  existsUnique_lift _ X Y φ := ⟨φ.hom, by ext; exact Category.id_comp _, fun ψ h => by
    rw [← h]; exact (Category.id_comp _).symm⟩
  shiftIso k Y := untwist (by simp) Y
  shiftIso_naturality k _ _ f x := untwist_naturality _ f x

end TwistedSmash

end SymmetricSpectrum.Sanity
