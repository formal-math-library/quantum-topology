import Canon.CategoryTheory.Monoidal.Fusion.ColoredGraph
import Mathlib.LinearAlgebra.Dimension.Constructions


noncomputable section

open CategoryTheory MonoidalCategory SphericalGraph

namespace WideningProbe.RTEvaluationNotFusion


theorem orbitCount_eq_one {H : Type} [Finite H] (G : Subgroup (Equiv.Perm H)) (x₀ : H)
    (h : ∀ y, ∃ g ∈ G, g y = x₀) : orbitCount G = 1 := by
  unfold orbitCount
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b => ?_⟩, ⟨Quotient.mk _ x₀⟩⟩
  induction a using Quotient.inductionOn with | h y => ?_
  induction b using Quotient.inductionOn with | h z => ?_
  obtain ⟨g, hg, e⟩ := h y
  obtain ⟨g', hg', e'⟩ := h z
  apply Quotient.sound
  refine ⟨⟨g⁻¹ * g', G.mul_mem (G.inv_mem hg) hg'⟩, ?_⟩
  show (g⁻¹ * g') z = y
  rw [Equiv.Perm.mul_apply, e', ← e]
  exact g.symm_apply_apply y

theorem orbitCount_bot {H : Type} : orbitCount (⊥ : Subgroup (Equiv.Perm H)) = Nat.card H := by
  unfold orbitCount
  refine (Nat.card_congr (Equiv.ofBijective
    (fun x : H => Quotient.mk (MulAction.orbitRel (⊥ : Subgroup (Equiv.Perm H)) H) x)
    ⟨fun a b hab => ?_, Quotient.mk_surjective⟩)).symm
  obtain ⟨⟨g, hg⟩, e⟩ := Quotient.exact hab
  rw [Subgroup.mem_bot] at hg
  subst hg
  exact e.symm

def flipBool : Equiv.Perm Bool := Equiv.swap false true

def flowerGraph : SphericalGraph Bool :=
  ⟨flipBool, by decide, by decide, flipBool, fun b => b, by decide, by
    have h1 : orbitCount (Subgroup.zpowers flipBool) = 1 :=
      orbitCount_eq_one _ true fun y => by
        cases y
        · exact ⟨flipBool, Subgroup.mem_zpowers _, by decide⟩
        · exact ⟨1, Subgroup.one_mem _, rfl⟩
    have h2 : orbitCount (Subgroup.closure {flipBool, flipBool}) = 1 :=
      orbitCount_eq_one _ true fun y => by
        cases y
        · exact ⟨flipBool, Subgroup.subset_closure (Set.mem_insert _ _), by decide⟩
        · exact ⟨1, Subgroup.one_mem _, rfl⟩
    have h3 : flipBool * flipBool = 1 := Equiv.swap_mul_self _ _
    rw [h1, h2, h3, Subgroup.zpowers_one_eq_bot, orbitCount_bot, Nat.card_eq_fintype_card,
      Fintype.card_bool]⟩

def flowerColoring {C : Type*} (X : C) : Coloring C flowerGraph :=
  ⟨fun _ => X, fun b => b,
    fun h => ⟨true, rfl, by
      cases h
      · exact ⟨1, by decide⟩
      · exact Equiv.Perm.SameCycle.refl _ _⟩,
    fun s t hs ht _ => by
      cases s <;> cases t <;>
        first | rfl | exact absurd hs (by decide) | exact absurd ht (by decide)⟩


def OnePoint (_A : Type) : Type := Unit

variable (A : Type) [CommRing A]

instance : Category (OnePoint A) where
  Hom _ _ := A
  id _ := (1 : A)
  comp f g := (f * g : A)
  id_comp f := one_mul (M := A) f
  comp_id f := mul_one (M := A) f
  assoc f g h := mul_assoc (G := A) f g h

instance : MonoidalCategory (OnePoint A) where
  tensorObj _ _ := ()
  whiskerLeft := fun _ {_ _} f => f
  whiskerRight := fun {_ _} f _ => f
  tensorHom := fun {_ _ _ _} f g => (f * g : A)
  tensorUnit := ()
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := mul_one (1 : A)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    show (f₁ * f₂ : A) * (g₁ * g₂) = (f₁ * g₁) * (f₂ * g₂)
    ring
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality f₁ f₂ f₃ := by
    show (f₁ * f₂ * f₃ : A) * 1 = 1 * (f₁ * (f₂ * f₃))
    ring
  leftUnitor_naturality f := by
    show (f : A) * 1 = 1 * f
    ring
  rightUnitor_naturality f := by
    show (f : A) * 1 = 1 * f
    ring
  pentagon _ _ _ _ := by
    show (1 : A) * (1 * 1) = 1 * 1
    ring
  triangle _ _ := by
    show (1 : A) * 1 = 1
    ring

instance : Preadditive (OnePoint A) where
  homGroup _ _ := inferInstanceAs (AddCommGroup A)
  add_comp _ _ _ f f' g := add_mul (R := A) f f' g
  comp_add _ _ _ f g g' := mul_add (R := A) f g g'

instance : MonoidalPreadditive (OnePoint A) where
  whiskerLeft_zero := by intros; rfl
  zero_whiskerRight := by intros; rfl
  whiskerLeft_add := by intros; rfl
  add_whiskerRight := by intros; rfl

@[reducible] def onePointExactPairing (X : OnePoint A) : ExactPairing X X where
  coevaluation' := (1 : A)
  evaluation' := (1 : A)
  coevaluation_evaluation' := by
    show (1 : A) * (1 * 1) = 1 * 1
    simp only [mul_one]
  evaluation_coevaluation' := by
    show (1 : A) * (1 * 1) = 1 * 1
    simp only [mul_one]

instance : LeftRigidCategory (OnePoint A) where
  leftDual := fun X => { leftDual := X, exact := onePointExactPairing A X }

def onePivot (X : OnePoint A) : X ≅ ᘁ(ᘁX : OnePoint A) := Iso.refl X

section linear

variable (k : Type) [Field k] [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]

instance : Linear k (OnePoint A) where
  homModule _ _ := inferInstanceAs (Module k A)
  smul_comp _ _ _ r f g := smul_mul_assoc (β := A) r f g
  comp_smul _ _ _ f r g := mul_smul_comm (α := k) (β := A) r f g

instance : MonoidalLinear k (OnePoint A) where
  whiskerLeft_smul := by intros; rfl
  smul_whiskerRight := by intros; rfl

end linear


section simps

variable {A}

theorem comp_eq {X Y Z : OnePoint A} (f : X ⟶ Y) (g : Y ⟶ Z) :
    f ≫ g = ((f : A) * (g : A) : A) := rfl
theorem id_eq (X : OnePoint A) : 𝟙 X = (1 : A) := rfl
theorem whiskerLeft_eq (X : OnePoint A) {Y Z : OnePoint A} (f : Y ⟶ Z) :
    X ◁ f = (f : A) := rfl
theorem whiskerRight_eq {Y Z : OnePoint A} (f : Y ⟶ Z) (X : OnePoint A) :
    f ▷ X = (f : A) := rfl
theorem tensorHom_eq {X Y X' Y' : OnePoint A} (f : X ⟶ Y) (g : X' ⟶ Y') :
    f ⊗ₘ g = ((f : A) * (g : A) : A) := rfl
theorem associator_hom (X Y Z : OnePoint A) : (α_ X Y Z).hom = (1 : A) := rfl
theorem associator_inv (X Y Z : OnePoint A) : (α_ X Y Z).inv = (1 : A) := rfl
theorem leftUnitor_hom (X : OnePoint A) : (λ_ X).hom = (1 : A) := rfl
theorem leftUnitor_inv (X : OnePoint A) : (λ_ X).inv = (1 : A) := rfl
theorem rightUnitor_hom (X : OnePoint A) : (ρ_ X).hom = (1 : A) := rfl
theorem rightUnitor_inv (X : OnePoint A) : (ρ_ X).inv = (1 : A) := rfl
theorem coev_eq (X : OnePoint A) : η_ (ᘁX : OnePoint A) X = (1 : A) := rfl
theorem ev_eq (X : OnePoint A) : ε_ (ᘁX : OnePoint A) X = (1 : A) := rfl
theorem pivot_hom (X : OnePoint A) : (onePivot A X).hom = (1 : A) := rfl
theorem pivot_inv (X : OnePoint A) : (onePivot A X).inv = (1 : A) := rfl
theorem eqToHom_eq {X Y : OnePoint A} (e : X = Y) : eqToHom e = (1 : A) := by
  cases e; rfl

theorem tensorListAppendIso_hom_inv :
    ∀ l l' : List (OnePoint A), (tensorListAppendIso l l').hom = (1 : A) ∧
      (tensorListAppendIso l l').inv = (1 : A)
  | [], _ => ⟨rfl, rfl⟩
  | [_], [] => ⟨rfl, rfl⟩
  | [_], _ :: _ => ⟨rfl, rfl⟩
  | a :: b :: l, l' => by
    obtain ⟨h1, h2⟩ := tensorListAppendIso_hom_inv (b :: l) l'
    rw [tensorListAppendIso]
    refine ⟨?_, ?_⟩
    · change ((tensorListAppendIso (b :: l) l').hom : A) * 1 = 1
      rw [h1, mul_one]
    · change (1 : A) * (tensorListAppendIso (b :: l) l').inv = 1
      rw [h2, mul_one]

theorem tensorListAppendIso_hom (l l' : List (OnePoint A)) :
    (tensorListAppendIso l l').hom = (1 : A) := (tensorListAppendIso_hom_inv l l').1
theorem tensorListAppendIso_inv (l l' : List (OnePoint A)) :
    (tensorListAppendIso l l').inv = (1 : A) := (tensorListAppendIso_hom_inv l l').2

omit [CommRing A] in
theorem list_eq_of_length {l l' : List (OnePoint A)} (h : l.length = l'.length) : l = l' := by
  induction l generalizing l' with
  | nil => exact (List.length_eq_zero_iff.mp h.symm).symm
  | cons x l ih =>
    cases l' with
    | nil => exact absurd h (by simp)
    | cons y l' => exact congrArg₂ List.cons rfl (ih (by simpa using h))

theorem finprod_split {α : Type} [Finite α] (f : α → A) (S : Set α) :
    ∏ᶠ x, f x = (∏ᶠ x ∈ S, f x) * ∏ᶠ x ∈ Sᶜ, f x := by
  rw [← finprod_mem_univ, ← Set.union_compl_self S,
    finprod_mem_union disjoint_compl_right (Set.toFinite _) (Set.toFinite _)]

theorem finprod_mem_of_support {α : Type} [Finite α] (f : α → A) (S t : Set α) (ht : t ⊆ S)
    (h : ∀ x ∈ S, x ∉ t → f x = 1) : ∏ᶠ x ∈ S, f x = ∏ᶠ x ∈ t, f x := by
  have h1 : ∏ᶠ x ∈ S \ t, f x = 1 :=
    finprod_mem_eq_one_of_forall_eq_one fun x hx => h x hx.1 hx.2
  rw [← Set.union_sdiff_cancel ht,
    finprod_mem_union Set.disjoint_sdiff_right (Set.toFinite _) (Set.toFinite _), h1, mul_one]

end simps

theorem perm_sameCycle_pow {H : Type} (σ : Equiv.Perm H) (x : H) (n : ℕ) :
    σ.SameCycle x ((σ ^ n) x) :=
  ⟨n, by rw [zpow_natCast]⟩

theorem cycle_induction {H : Type} [Finite H] (σ : Equiv.Perm H) (a : H) (P : H → Prop) (h0 : P a)
    (hstep : ∀ y, P y → P (σ y)) (x : H) (hx : σ.SameCycle x a) : P x := by
  obtain ⟨n, hn⟩ := hx.symm.exists_nat_pow_eq
  subst hn
  induction n with
  | zero => exact h0
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact hstep _ (ih (perm_sameCycle_pow σ a n).symm)


theorem legCap_eq (X : OnePoint A) (b : Bool) : legCap (onePivot A) X b = (1 : A) := by
  cases b
  · change (1 : A) * 1 = 1
    exact mul_one 1
  · rfl

section graph

variable {H : Type} [Finite H] (Γ : SphericalGraph H)

theorem skip_of_ne (a x : H) (h1 : Γ.rotation x ≠ a) (h2 : Γ.rotation x ≠ Γ.edgeInv a) :
    Γ.skip a x = Γ.rotation x := by
  unfold SphericalGraph.skip
  rw [if_neg h1, if_neg h2]

theorem sameCycle_pow (x : H) (n : ℕ) : Γ.rotation.SameCycle x ((Γ.rotation ^ n) x) :=
  ⟨n, by rw [zpow_natCast]⟩

def vertexPair (a : H) : Set H :=
  {h | Γ.rotation.SameCycle h a ∨ Γ.rotation.SameCycle h (Γ.edgeInv a)}

variable {H' : Type} [Finite H'] (Γ' : SphericalGraph H') (i : H' → H) (a : H)

theorem minimalPeriod_eq_of_removal (hi : Function.Injective i)
    (hrot : ∀ h, i (Γ'.rotation h) = Γ.skip a (i h)) (h : H')
    (ha : ¬ Γ.rotation.SameCycle (i h) a) (hb : ¬ Γ.rotation.SameCycle (i h) (Γ.edgeInv a)) :
    Function.minimalPeriod Γ'.rotation h = Function.minimalPeriod Γ.rotation (i h) := by
  have key : ∀ n : ℕ, i ((Γ'.rotation ^ n) h) = (Γ.rotation ^ n) (i h) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have hc := sameCycle_pow Γ (i h) (n + 1)
      rw [pow_succ', Equiv.Perm.mul_apply] at hc
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hrot, ih]
      apply skip_of_ne
      · intro e
        exact ha (e ▸ hc)
      · intro e
        exact hb (e ▸ hc)
  apply Function.minimalPeriod_eq_minimalPeriod_iff.mpr
  intro n
  simp only [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.iterate_eq_pow]
  rw [← key n]
  exact hi.eq_iff.symm

theorem merge (hi : Function.Injective i) (hrange : Set.range i = {a, Γ.edgeInv a}ᶜ)
    (hrot : ∀ h, i (Γ'.rotation h) = Γ.skip a (i h)) (s' : H') (z : H)
    (hz : z = a ∨ z = Γ.edgeInv a)
    (hpred : ∀ x, x ≠ a → x ≠ Γ.edgeInv a → Γ.rotation x = z →
      ∃ g, i g = Γ.skip a x ∧ Γ'.rotation.SameCycle g s')
    (hnot : ∀ x, Γ.rotation.SameCycle x z → x ≠ a → x ≠ Γ.edgeInv a → Γ.rotation x ≠ z →
      Γ.rotation x ≠ a ∧ Γ.rotation x ≠ Γ.edgeInv a) :
    ∀ h', Γ.rotation.SameCycle (i h') z → Γ'.rotation.SameCycle h' s' := by
  have hx : ∀ h', i h' ≠ a ∧ i h' ≠ Γ.edgeInv a := by
    intro h'
    have : i h' ∈ Set.range i := ⟨h', rfl⟩
    rw [hrange] at this
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at this
    exact this
  intro h' hc
  obtain ⟨n, hn⟩ := hc.exists_nat_pow_eq
  induction n generalizing h' with
  | zero =>
    rw [pow_zero, Equiv.Perm.one_apply] at hn
    rcases hz with rfl | rfl
    · exact absurd hn (hx h').1
    · exact absurd hn (hx h').2
  | succ n ih =>
    rw [pow_succ, Equiv.Perm.mul_apply] at hn
    by_cases hr : Γ.rotation (i h') = z
    · obtain ⟨g, hg, hgs⟩ := hpred (i h') (hx h').1 (hx h').2 hr
      rw [← hrot] at hg
      rw [hi hg] at hgs
      exact Equiv.Perm.sameCycle_apply_left.mp hgs
    · obtain ⟨n1, n2⟩ := hnot (i h') hc (hx h').1 (hx h').2 hr
      have e : i (Γ'.rotation h') = Γ.rotation (i h') :=
        (hrot h').trans (skip_of_ne Γ a _ n1 n2)
      refine Equiv.Perm.sameCycle_apply_left.mp (ih (Γ'.rotation h') ?_ ?_)
      · rw [e]
        exact Equiv.Perm.sameCycle_apply_left.mpr hc
      · rw [e]
        exact hn

end graph

section eval

variable {A}

theorem length_signedColors {H : Type} [Finite H] (Γ : SphericalGraph H)
    (color : H → OnePoint A) (h : H) :
    (Γ.signedColors color h).length = Function.minimalPeriod Γ.rotation h := by
  simp only [SphericalGraph.signedColors, List.length_map, List.length_range]

variable (A) in
def couponValue {H : Type} [Finite H] (Γ : SphericalGraph H) (c : Γ.Coloring (OnePoint A))
    (φ : Γ.Coupons c) (h : H) : A :=
  if hs : c.isStart h = true then (φ h hs : A) else 1

theorem couponValue_of_isStart {H : Type} [Finite H] {Γ : SphericalGraph H}
    {c : Γ.Coloring (OnePoint A)} (φ : Γ.Coupons c) {h : H} (hs : c.isStart h = true) :
    couponValue A Γ c φ h = φ h hs := dif_pos hs

theorem couponValue_of_unique {H : Type} [Finite H] {Γ : SphericalGraph H}
    {c : Γ.Coloring (OnePoint A)} (φ : Γ.Coupons c) {s x : H} (hs : c.isStart s = true)
    (hx : Γ.rotation.SameCycle x s) (hne : x ≠ s) : couponValue A Γ c φ x = 1 :=
  dif_neg fun hx' => hne (c.start_unique x s hx' hs hx)

theorem rest_eq {H : Type} [Finite H] (Γ : SphericalGraph H) {H' : Type} [Finite H']
    (Γ' : SphericalGraph H') (i : H' → H) (a : H) {c : Γ.Coloring (OnePoint A)}
    {c' : Γ'.Coloring (OnePoint A)} (φ : Γ.Coupons c) (φ' : Γ'.Coupons c')
    (hR : Γ.IsEdgeRemoval Γ' i a φ φ') :
    ∏ᶠ h' ∈ (i ⁻¹' vertexPair Γ a)ᶜ, couponValue A Γ' c' φ' h' =
      ∏ᶠ h ∈ (vertexPair Γ a)ᶜ, couponValue A Γ c φ h := by
  obtain ⟨hi, hrange, -, hR⟩ := hR
  have himg : i '' (i ⁻¹' vertexPair Γ a)ᶜ = (vertexPair Γ a)ᶜ := by
    rw [← Set.preimage_compl, Set.image_preimage_eq_inter_range, hrange]
    apply Set.inter_eq_left.mpr
    intro x hx hx2
    rcases hx2 with rfl | rfl
    · exact hx (Or.inl (Equiv.Perm.SameCycle.refl _ _))
    · exact hx (Or.inr (Equiv.Perm.SameCycle.refl _ _))
  rw [← himg, finprod_mem_image hi.injOn]
  apply finprod_mem_congr rfl
  intro h' hh'
  simp only [Set.mem_compl_iff, Set.mem_preimage, vertexPair, Set.mem_ofPred_eq, not_or] at hh'
  obtain ⟨hst, hφ⟩ := (hR h').2.2.2 hh'.1 hh'.2
  have hper := minimalPeriod_eq_of_removal Γ Γ' i a hi (fun h => (hR h).2.2.1) h' hh'.1 hh'.2
  have e : Γ'.signedColors c'.color h' = Γ.signedColors c.color (i h') :=
    list_eq_of_length (by rw [length_signedColors, length_signedColors, hper])
  by_cases hs : c.isStart (i h') = true
  · rw [couponValue_of_isStart φ' (hst.trans hs), couponValue_of_isStart φ hs,
      ← hφ (hst.trans hs) hs e, comp_eq, eqToHom_eq, mul_one]
  · unfold couponValue
    rw [dif_neg hs, dif_neg (hst ▸ hs)]

end eval

section laws

variable {H : Type} [Finite H] (Γ : SphericalGraph H) {H' : Type} [Finite H']
  (Γ' : SphericalGraph H') (i : H' → H) (a : H)

omit [Finite H'] in
theorem mem_range_iff (hrange : Set.range i = {a, Γ.edgeInv a}ᶜ) (x : H) :
    x ∈ Set.range i ↔ x ≠ a ∧ x ≠ Γ.edgeInv a := by
  rw [hrange]
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]

open scoped Classical in
theorem merge_contract (hi : Function.Injective i) (hrange : Set.range i = {a, Γ.edgeInv a}ᶜ)
    (hrot : ∀ h, i (Γ'.rotation h) = Γ.skip a (i h)) (s' : H')
    (hnc : ¬ Γ.rotation.SameCycle a (Γ.edgeInv a))
    (hs' : i s' = if Γ.rotation a = a then Γ.rotation (Γ.edgeInv a) else Γ.rotation a) (h' : H')
    (hh : i h' ∈ vertexPair Γ a) : Γ'.rotation.SameCycle h' s' := by
  have hne : Γ.edgeInv a ≠ a := Γ.edgeInv_ne a
  have hB : ∀ g, Γ.rotation.SameCycle (i g) (Γ.edgeInv a) → Γ'.rotation.SameCycle g s' := by
    refine merge Γ Γ' i a hi hrange hrot s' _ (Or.inr rfl) ?_ ?_
    · intro x _ _ hx
      refine ⟨s', ?_, Equiv.Perm.SameCycle.refl _ _⟩
      unfold SphericalGraph.skip
      rw [if_neg (hx ▸ hne), if_pos hx, hs']
    · intro x hx _ _ hr
      refine ⟨fun e => hnc ?_, hr⟩
      have := Equiv.Perm.sameCycle_apply_left.mpr hx
      rw [e] at this
      exact this
  have hA : ∀ g, Γ.rotation.SameCycle (i g) a → Γ'.rotation.SameCycle g s' := by
    refine merge Γ Γ' i a hi hrange hrot s' _ (Or.inl rfl) ?_ ?_
    · intro x hxa _ hx
      have hskip : Γ.skip a x = if Γ.rotation (Γ.edgeInv a) = Γ.edgeInv a then Γ.rotation a
          else Γ.rotation (Γ.edgeInv a) := by
        unfold SphericalGraph.skip
        rw [if_pos hx]
      by_cases hb : Γ.rotation (Γ.edgeInv a) = Γ.edgeInv a
      · refine ⟨s', ?_, Equiv.Perm.SameCycle.refl _ _⟩
        have hra : Γ.rotation a ≠ a := fun e => hxa (Γ.rotation.injective (hx.trans e.symm))
        rw [hskip, if_pos hb, hs', if_neg hra]
      · have h1 : Γ.rotation (Γ.edgeInv a) ≠ a := fun e =>
          hnc (by
            have := Equiv.Perm.sameCycle_apply_right.mpr
              (Equiv.Perm.SameCycle.refl Γ.rotation (Γ.edgeInv a))
            rw [e] at this
            exact this.symm)
        obtain ⟨g, hg⟩ := (mem_range_iff Γ i a hrange _).mpr ⟨h1, hb⟩
        refine ⟨g, by rw [hg, hskip, if_neg hb], hB g ?_⟩
        rw [hg]
        exact Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl _ _)
    · intro x hx _ _ hr
      refine ⟨hr, fun e => hnc ?_⟩
      have := Equiv.Perm.sameCycle_apply_left.mpr hx
      rw [e] at this
      exact this.symm
  rcases hh with h | h
  · exact hA h' h
  · exact hB h' h

theorem merge_loop (hi : Function.Injective i) (hrange : Set.range i = {a, Γ.edgeInv a}ᶜ)
    (hrot : ∀ h, i (Γ'.rotation h) = Γ.skip a (i h)) (s' : H')
    (hra : Γ.rotation a = Γ.edgeInv a) (hs' : i s' = Γ.rotation (Γ.edgeInv a)) (h' : H')
    (hh : i h' ∈ vertexPair Γ a) : Γ'.rotation.SameCycle h' s' := by
  have hne : Γ.edgeInv a ≠ a := Γ.edgeInv_ne a
  have hab : Γ.rotation.SameCycle (Γ.edgeInv a) a := by
    rw [← hra]
    exact Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl _ _)
  have hA : ∀ g, Γ.rotation.SameCycle (i g) a → Γ'.rotation.SameCycle g s' := by
    refine merge Γ Γ' i a hi hrange hrot s' _ (Or.inl rfl) ?_ ?_
    · intro x _ _ hx
      refine ⟨s', ?_, Equiv.Perm.SameCycle.refl _ _⟩
      have hb : Γ.rotation (Γ.edgeInv a) ≠ Γ.edgeInv a := fun e =>
        hne (Γ.rotation.injective (e.trans hra.symm))
      unfold SphericalGraph.skip
      rw [if_pos hx, if_neg hb, hs']
    · intro x _ hxa _ hr
      exact ⟨hr, fun e => hxa (Γ.rotation.injective (e.trans hra.symm))⟩
  rcases hh with h | h
  · exact hA h' h
  · exact hA h' (h.trans hab)

end laws

attribute [local simp] comp_eq id_eq whiskerLeft_eq whiskerRight_eq tensorHom_eq associator_hom
  associator_inv leftUnitor_hom leftUnitor_inv rightUnitor_hom rightUnitor_inv coev_eq ev_eq
  pivot_hom pivot_inv eqToHom_eq tensorListAppendIso_hom tensorListAppendIso_inv legCap_eq

variable (k : Type) [Field k] [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]

noncomputable def onePointRTEvaluation : RTEvaluation (OnePoint A) k (onePivot A) where
  eval Γ c φ := ∏ᶠ h, couponValue A Γ c φ h
  eval_empty Γ c φ := finprod_of_isEmpty _
  eval_rotate := by
    intro H _ Γ c c' φ φ' s l B hs hs' e e' hcol hoff hrot
    let S : Set H := {h | Γ.rotation.SameCycle h s}
    have hsS : Γ.rotation.SameCycle (Γ.rotation.symm s) s :=
      Equiv.Perm.sameCycle_symm_apply_left.mpr (Equiv.Perm.SameCycle.refl _ _)
    rw [finprod_split _ S, finprod_split (couponValue A Γ c φ) S]
    congr 1
    · rw [finprod_mem_of_support _ S {Γ.rotation.symm s} (Set.singleton_subset_iff.mpr hsS) ?_,
        finprod_mem_of_support _ S {s}
          (Set.singleton_subset_iff.mpr (Equiv.Perm.SameCycle.refl _ _)) ?_,
        finprod_mem_singleton, finprod_mem_singleton, couponValue_of_isStart φ' hs',
        couponValue_of_isStart φ hs]
      · simpa [rotateMultiplicity] using hrot
      · intro x hx hxt
        exact couponValue_of_unique φ hs hx hxt
      · intro x hx hxt
        exact couponValue_of_unique φ' hs' (Equiv.Perm.SameCycle.trans hx hsS.symm) hxt
    · apply finprod_mem_congr rfl
      intro x hx
      obtain ⟨hst, hφ⟩ := hoff x hx
      have e : Γ.signedColors c'.color x = Γ.signedColors c.color x := by rw [hcol]
      by_cases hsx : c.isStart x = true
      · rw [couponValue_of_isStart φ' (hst.trans hsx), couponValue_of_isStart φ hsx,
          ← hφ (hst.trans hsx) hsx e, comp_eq, eqToHom_eq, mul_one]
      · unfold couponValue
        rw [dif_neg hsx, dif_neg (hst ▸ hsx)]
  eval_contract := by
    intro H H' _ _ Γ Γ' i a c c' φ φ' s' V W X hu hv hs' eu ev e' hR _ hnc hs'eq hφ
    obtain ⟨hi, hrange, -, hR2⟩ := id hR
    have hra : Γ.rotation.SameCycle (Γ.rotation a) a :=
      Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl _ _)
    have hmem : Γ.rotation a ∈ vertexPair Γ a := Or.inl hra
    have hbm : Γ.edgeInv a ∈ vertexPair Γ a := Or.inr (Equiv.Perm.SameCycle.refl _ _)
    have hdist : Γ.rotation a ≠ Γ.edgeInv a := fun e => hnc (e ▸ hra).symm
    have hs'S : s' ∈ i ⁻¹' vertexPair Γ a := by
      show i s' ∈ vertexPair Γ a
      rw [hs'eq]
      split_ifs
      · exact Or.inr (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl _ _))
      · exact hmem
    rw [finprod_split _ (i ⁻¹' vertexPair Γ a),
      finprod_split (couponValue A Γ c φ) (vertexPair Γ a),
      rest_eq Γ Γ' i a φ φ' hR]
    congr 1
    rw [finprod_mem_of_support _ _ {s'} (Set.singleton_subset_iff.mpr hs'S) ?_,
      finprod_mem_singleton,
      finprod_mem_of_support _ _ {Γ.rotation a, Γ.edgeInv a}
        (Set.insert_subset_iff.mpr ⟨hmem, Set.singleton_subset_iff.mpr hbm⟩) ?_,
      finprod_mem_pair hdist, couponValue_of_isStart φ' hs', couponValue_of_isStart φ hu,
      couponValue_of_isStart φ hv]
    · simpa [compositionMap] using hφ
    · intro x hx hxt
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hxt
      rcases hx with hx | hx
      · exact couponValue_of_unique φ hu (hx.trans hra.symm) hxt.1
      · exact couponValue_of_unique φ hv hx hxt.2
    · intro x hx hxt
      exact couponValue_of_unique φ' hs' (merge_contract Γ Γ' i a hi hrange
        (fun h => (hR2 h).2.2.1) s' hnc hs'eq x hx) hxt
  eval_loop := by
    intro H H' _ _ Γ Γ' i a c c' φ φ' s' V hs hs' e e' hR hra _ hs'eq hφ
    obtain ⟨hi, hrange, -, hR2⟩ := id hR
    have hab : Γ.rotation.SameCycle (Γ.edgeInv a) a := by
      rw [← hra]
      exact Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl _ _)
    have htb : Γ.rotation.SameCycle (Γ.rotation (Γ.edgeInv a)) (Γ.edgeInv a) :=
      Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl _ _)
    have ht : Γ.rotation (Γ.edgeInv a) ∈ vertexPair Γ a := Or.inr htb
    have hs'S : s' ∈ i ⁻¹' vertexPair Γ a := by
      show i s' ∈ vertexPair Γ a
      rw [hs'eq]
      exact ht
    rw [finprod_split _ (i ⁻¹' vertexPair Γ a),
      finprod_split (couponValue A Γ c φ) (vertexPair Γ a),
      rest_eq Γ Γ' i a φ φ' hR]
    congr 1
    rw [finprod_mem_of_support _ _ {s'} (Set.singleton_subset_iff.mpr hs'S) ?_,
      finprod_mem_singleton,
      finprod_mem_of_support _ _ {Γ.rotation (Γ.edgeInv a)} (Set.singleton_subset_iff.mpr ht) ?_,
      finprod_mem_singleton, couponValue_of_isStart φ' hs', couponValue_of_isStart φ hs]
    · simpa using hφ
    · intro x hx hxt
      have hxa : Γ.rotation.SameCycle x a := hx.elim id fun h => h.trans hab
      exact couponValue_of_unique φ hs (hxa.trans (htb.trans hab).symm) hxt
    · intro x hx hxt
      exact couponValue_of_unique φ' hs' (merge_loop Γ Γ' i a hi hrange
        (fun h => (hR2 h).2.2.1) s' hra hs'eq x hx) hxt
  eval_flower := by
    intro H H' _ _ Γ Γ' i a c c' φ φ' hs e hR hra hrb
    obtain ⟨hi, hrange, -, -⟩ := id hR
    have hab : Γ.rotation.SameCycle (Γ.edgeInv a) a := by
      rw [← hra]
      exact Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl _ _)
    have hcyc : ∀ x, Γ.rotation.SameCycle x a → x = a ∨ x = Γ.edgeInv a :=
      cycle_induction Γ.rotation a _ (Or.inl rfl) fun y hy =>
        hy.elim (fun h => Or.inr (h ▸ hra)) (fun h => Or.inl (h ▸ hrb))
    rw [finprod_split (couponValue A Γ c φ) (vertexPair Γ a),
      finprod_split (couponValue A Γ' c' φ') (i ⁻¹' vertexPair Γ a),
      rest_eq Γ Γ' i a φ φ' hR,
      finprod_mem_eq_one_of_forall_eq_one (f := couponValue A Γ' c' φ')
        (s := i ⁻¹' vertexPair Γ a) ?_, one_mul,
      finprod_mem_of_support _ _ {a}
        (Set.singleton_subset_iff.mpr (Or.inl (Equiv.Perm.SameCycle.refl _ _))) ?_,
      finprod_mem_singleton, couponValue_of_isStart φ hs]
    · simp only [comp_eq, eqToHom_eq, legCap_eq, mul_one]
    · intro x hx hxt
      exact couponValue_of_unique φ hs (hx.elim id fun h => h.trans hab) hxt
    · intro x hx
      exfalso
      have hr := (mem_range_iff Γ i a hrange _).mp ⟨x, rfl⟩
      rcases hcyc _ (hx.elim id fun h => h.trans hab) with h | h
      · exact hr.1 h
      · exact hr.2 h
  eval_segment := by
    intro H H' _ _ Γ Γ' i a c c' φ φ' X hu hv eu ev hR _ hra hrb
    obtain ⟨hi, hrange, -, -⟩ := id hR
    have hne : a ≠ Γ.edgeInv a := (Γ.edgeInv_ne a).symm
    have hcyc : ∀ x, x ∈ vertexPair Γ a → x = a ∨ x = Γ.edgeInv a := by
      intro x hx
      rcases hx with hx | hx
      · exact Or.inl (cycle_induction Γ.rotation a (· = a) rfl
          (fun y hy => by rw [hy]; exact hra) x hx)
      · exact Or.inr (cycle_induction Γ.rotation _ (· = Γ.edgeInv a) rfl
          (fun y hy => by rw [hy]; exact hrb) x hx)
    rw [finprod_split (couponValue A Γ c φ) (vertexPair Γ a),
      finprod_split (couponValue A Γ' c' φ') (i ⁻¹' vertexPair Γ a),
      rest_eq Γ Γ' i a φ φ' hR,
      finprod_mem_eq_one_of_forall_eq_one (f := couponValue A Γ' c' φ')
        (s := i ⁻¹' vertexPair Γ a) ?_, one_mul,
      finprod_mem_of_support _ _ {a, Γ.edgeInv a}
        (Set.insert_subset_iff.mpr ⟨Or.inl (Equiv.Perm.SameCycle.refl _ _),
          Set.singleton_subset_iff.mpr (Or.inr (Equiv.Perm.SameCycle.refl _ _))⟩) ?_,
      finprod_mem_pair hne, couponValue_of_isStart φ hu, couponValue_of_isStart φ hv]
    · simp only [compositionMap, LinearMap.mk₂_apply, comp_eq, tensorHom_eq, whiskerLeft_eq,
        whiskerRight_eq, associator_hom, associator_inv, leftUnitor_hom, leftUnitor_inv, ev_eq,
        eqToHom_eq, tensorListAppendIso_hom, tensorListAppendIso_inv, mul_one, one_mul]
    · intro x hx hxt
      exfalso
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hxt
      rcases hcyc _ hx with h | h
      · exact hxt.1 h
      · exact hxt.2 h
    · intro x hx
      exfalso
      have hr := (mem_range_iff Γ i a hrange _).mp ⟨x, rfl⟩
      rcases hcyc _ hx with h | h
      · exact hr.1 h
      · exact hr.2 h


noncomputable def rtEvaluationPair : RTEvaluation (OnePoint (ℚ × ℚ)) ℚ (onePivot (ℚ × ℚ)) :=
  onePointRTEvaluation (ℚ × ℚ) ℚ

theorem rtEvaluationPair_flower :
    rtEvaluationPair.eval flowerGraph (flowerColoring (() : OnePoint (ℚ × ℚ)))
      (fun _ _ => ((2, 3) : ℚ × ℚ)) = ((2, 3) : ℚ × ℚ) := by
  show ∏ᶠ h, couponValue (ℚ × ℚ) flowerGraph (flowerColoring (() : OnePoint (ℚ × ℚ))) _ h = (2, 3)
  rw [finprod_eq_prod_of_fintype, Fintype.prod_bool]
  show ((2, 3) : ℚ × ℚ) * 1 = (2, 3)
  exact mul_one _

theorem rtEvaluationPair_flower_ne_smul (r : ℚ) :
    rtEvaluationPair.eval flowerGraph (flowerColoring (() : OnePoint (ℚ × ℚ)))
      (fun _ _ => ((2, 3) : ℚ × ℚ)) ≠ r • 𝟙 (𝟙_ (OnePoint (ℚ × ℚ))) := by
  rw [rtEvaluationPair_flower]
  intro h
  have h1 : (2 : ℚ) = r * 1 := congrArg Prod.fst h
  have h2 : (3 : ℚ) = r * 1 := congrArg Prod.snd h
  rw [← h1] at h2
  norm_num at h2

theorem finrank_end_unit_ne_one :
    Module.finrank ℚ (𝟙_ (OnePoint (ℚ × ℚ)) ⟶ 𝟙_ (OnePoint (ℚ × ℚ))) ≠ 1 := by
  show Module.finrank ℚ (ℚ × ℚ) ≠ 1
  rw [Module.finrank_prod, Module.finrank_self]
  norm_num

end WideningProbe.RTEvaluationNotFusion
