/-
The canonical resolution of a flasque presheaf.
-/
import Canon.Lemmas.ComparisonTheorems.DeligneWeights.Godement

/-!
# The canonical resolution of a flasque presheaf

Let the sections of a presheaf extend to larger open sets, and let a closed family of germs of
sections come from a section.  Then the canonical resolution of Godement is exact on the sections
over each open set.

## Main results

* `ComparisonTheorems.DeligneWeights.exists_powerD_eq`
-/

open CategoryTheory Opposite FurtherNotions.Godement TopologicalSpace

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace ComparisonTheorems.DeligneWeights

variable {S : TopCat.{0}} {F : Coefficients S} {n : ℕ} {V W : Opens S}

/-- Restriction of the sections of a power. -/
def powerRes (F : Coefficients S) (n : ℕ) (h : W ≤ V) :
    ((power n).obj F).obj (op V) →ₗ[ℚ] ((power n).obj F).obj (op W) :=
  (((power n).obj F).map (homOfLE h).op).hom

/-- The differential on sections. -/
def powerD (F : Coefficients S) (n : ℕ) (V : Opens S) :
    ((power n).obj F).obj (op V) →ₗ[ℚ] ((power (n + 1)).obj F).obj (op V) :=
  (((differential n).app F).app (op V)).hom

/-- The differential commutes with restriction. -/
theorem powerRes_powerD (h : W ≤ V) (s : ((power n).obj F).obj (op V)) :
    powerRes F (n + 1) h (powerD F n V s) = powerD F n W (powerRes F n h s) :=
  (congrArg (fun g => g.hom s) (((differential n).app F).naturality (homOfLE h).op)).symm

/-- The differential of the canonical resolution has square zero on sections. -/
theorem powerD_powerD (s : ((power n).obj F).obj (op V)) :
    powerD F (n + 1) V (powerD F n V s) = 0 :=
  congrArg (fun g => (g.app (op V)).hom s) (differential_comp n F)

/-- A closed family of germs is locally a differential. -/
theorem exists_powerD_eq_powerRes (s : ((power (n + 1)).obj F).obj (op V))
    (hs : powerD F (n + 1) V s = 0) {x : S} (hx : x ∈ V) :
    ∃ (W : Opens S) (h : W ≤ V) (t : ((power n).obj F).obj (op W)), x ∈ W ∧
      powerD F n W t = powerRes F (n + 1) h s := by
  let g := ((power (n + 1)).obj F).germ V x hx s
  have h0 : (TopCat.Presheaf.stalkFunctor _ x).map ((differential (n + 1)).app F) g = 0 :=
    (TopCat.Presheaf.stalkFunctor_map_germ_apply V x hx ((differential (n + 1)).app F) s).trans
      ((congrArg (((power (n + 2)).obj F).germ V x hx) hs).trans (map_zero _))
  let e : ((power n).obj F).stalk x ⟶ ((power (n + 1)).obj F).stalk x :=
    (TopCat.Presheaf.stalkFunctor _ x).map ((differential n).app F)
  have h1 : g - e (valueAt ((power n).obj F) x g) = 0 :=
    (congrArg (fun f => f.hom g) (stalk_differential_valueAt n F x)).symm.trans
      ((congrArg (valueAt ((power (n + 1)).obj F) x) h0).trans (map_zero _))
  obtain ⟨W, hWV, hW, t, ht⟩ :=
    TopCat.Presheaf.exists_le_germ_eq _ (valueAt ((power n).obj F) x g) hx
  have h2 : ((power (n + 1)).obj F).germ W x hW (powerD F n W t) = g :=
    (TopCat.Presheaf.stalkFunctor_map_germ_apply W x hW ((differential n).app F) t).symm.trans
      ((congrArg e ht).trans (sub_eq_zero.1 h1).symm)
  obtain ⟨W', hx', i, i', hi⟩ := TopCat.Presheaf.germ_eq _ x hW hx _ _ h2
  exact ⟨W', leOfHom i', powerRes F n (leOfHom i) t, hx',
    (powerRes_powerD (leOfHom i) t).symm.trans hi⟩

/-- The member at `x` of a family of germs. -/
def value (s : ((power (n + 1)).obj F).obj (op V)) (x : S) (hx : x ∈ V) :
    ((power n).obj F).stalk x :=
  s ⟨x, hx⟩

/-- Two families of germs are equal if they have the same members. -/
theorem value_ext {s t : ((power (n + 1)).obj F).obj (op V)}
    (h : ∀ x hx, value s x hx = value t x hx) : s = t :=
  funext fun x => h x.1 x.2

/-- Restriction does not change the members of a family of germs. -/
theorem value_powerRes (h : W ≤ V) (s : ((power (n + 1)).obj F).obj (op V)) (x : S) (hx : x ∈ W) :
    value (powerRes F (n + 1) h s) x hx = value s x (h hx) :=
  rfl

/-- Families of germs that agree where they meet are restrictions of one. -/
theorem exists_powerRes_eq {ι : Type*} {Vs : ι → Opens S} (hV : V ≤ ⨆ a, Vs a)
    (hV' : ∀ a, Vs a ≤ V) (s : ∀ a, ((power (n + 1)).obj F).obj (op (Vs a)))
    (h : ∀ a b x (ha : x ∈ Vs a) (hb : x ∈ Vs b), value (s a) x ha = value (s b) x hb) :
    ∃ t, ∀ a, powerRes F (n + 1) (hV' a) t = s a := by
  choose a ha using fun x : V => Opens.mem_iSup.1 (hV x.2)
  exact ⟨fun x => value (s (a x)) x.1 (ha x), fun b => value_ext fun x hx => h _ _ x _ _⟩

/-- Two families of germs that agree where they meet are restrictions of one. -/
theorem exists_powerRes_eq₂ {W₁ W₂ : Opens S} {s₁ : ((power (n + 1)).obj F).obj (op W₁)}
    {s₂ : ((power (n + 1)).obj F).obj (op W₂)}
    (h : powerRes F (n + 1) (inf_le_left : W₁ ⊓ W₂ ≤ W₁) s₁ = powerRes F (n + 1) inf_le_right s₂) :
    ∃ t, powerRes F (n + 1) (le_sup_left : W₁ ≤ W₁ ⊔ W₂) t = s₁ ∧
      powerRes F (n + 1) le_sup_right t = s₂ := by
  have h' (y : S) (h₁ : y ∈ W₁) (h₂ : y ∈ W₂) : value s₁ y h₁ = value s₂ y h₂ :=
    congrArg (fun s : ((power (n + 1)).obj F).obj (op (W₁ ⊓ W₂)) => value s y ⟨h₁, h₂⟩) h
  let Vs : Bool → Opens S := fun b => bif b then W₁ else W₂
  obtain ⟨t, ht⟩ := exists_powerRes_eq (V := W₁ ⊔ W₂) (Vs := Vs)
    (by rw [iSup_bool_eq]; exact le_rfl) (Bool.forall_bool.2 ⟨le_sup_right, le_sup_left⟩)
    (fun b => Bool.rec (motive := fun b => ((power (n + 1)).obj F).obj (op (Vs b))) s₂ s₁ b) (by
      rintro (_ | _) (_ | _) y ha hb
      · rfl
      · exact (h' y hb ha).symm
      · exact h' y ha hb
      · rfl)
  exact ⟨t, ht true, ht false⟩

/-- An equality of families of germs is local. -/
theorem eq_of_powerRes_eq {s t : ((power (n + 1)).obj F).obj (op V)}
    (h : ∀ x ∈ V, ∃ (W : Opens S) (hW : W ≤ V), x ∈ W ∧
      powerRes F (n + 1) hW s = powerRes F (n + 1) hW t) : s = t :=
  value_ext fun x hx => by
    obtain ⟨W, hW, hxW, he⟩ := h x hx
    exact congrArg (fun s => value s x hxW) he

/-- Restriction is transitive. -/
theorem powerRes_powerRes {W' : Opens S} (h : W' ≤ W) (h' : W ≤ V)
    (s : ((power n).obj F).obj (op V)) :
    powerRes F n h (powerRes F n h' s) = powerRes F n (h.trans h') s :=
  (congrArg (fun g => g.hom s) (((power n).obj F).map_comp (homOfLE h').op (homOfLE h).op)).symm

/-- The sections of the powers of a flasque presheaf extend. -/
theorem powerRes_surjective
    (hF : ∀ {V W : Opens S} (h : W ≤ V), Function.Surjective (powerRes F 0 h)) (n : ℕ)
    (h : W ≤ V) : Function.Surjective (powerRes F n h) := by
  cases n with
  | zero => exact hF h
  | succ n => exact power_succ_flasque F n (homOfLE h)

/-- **The Godement resolution of a flasque presheaf is exact on sections** when it is so in the
lowest degree. -/
theorem exists_powerD_eq
    (hF : ∀ {V W : Opens S} (h : W ≤ V), Function.Surjective (powerRes F 0 h))
    (h0 : ∀ V s, powerD F 1 V s = 0 → ∃ t, powerD F 0 V t = s) :
    ∀ n V s, powerD F (n + 1) V s = 0 → ∃ t, powerD F n V t = s := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    intro V s hs
    let T := {p : Σ W : Opens S, ((power (n + 1)).obj F).obj (op W) //
      ∃ h : p.1 ≤ V, powerD F (n + 1) p.1 p.2 = powerRes F (n + 2) h s}
    let r : T → T → Prop := fun p q => ∃ h : p.1.1 ≤ q.1.1, powerRes F (n + 1) h q.1.2 = p.1.2
    have htrans : ∀ {p q s : T}, r p q → r q s → r p s := by
      rintro p q s ⟨h, e⟩ ⟨h', e'⟩
      exact ⟨h.trans h', by rw [← powerRes_powerRes h h', e', e]⟩
    have hub : ∀ C : Set T, IsChain r C → ∃ m, ∀ p ∈ C, r p m := by
      intro C hC
      have hle (a : C) : a.1.1.1 ≤ ⨆ a : C, a.1.1.1 := le_iSup (fun a : C => a.1.1.1) a
      obtain ⟨t, ht⟩ := exists_powerRes_eq (le_refl (⨆ a : C, a.1.1.1)) hle (fun a => a.1.1.2)
        fun a b x ha hb => by
          rcases eq_or_ne a.1 b.1 with h | h
          · obtain rfl := Subtype.ext h
            rfl
          rcases hC a.2 b.2 h with ⟨hab, e⟩ | ⟨hba, e⟩
          · rw [← e]
            rfl
          · rw [← e]
            rfl
      refine ⟨⟨⟨_, t⟩, iSup_le fun a => a.1.2.choose, eq_of_powerRes_eq fun x hx => ?_⟩,
        fun p hp => ⟨hle ⟨p, hp⟩, ht ⟨p, hp⟩⟩⟩
      obtain ⟨a, ha⟩ := Opens.mem_iSup.1 hx
      refine ⟨a.1.1.1, hle a, ha, ?_⟩
      rw [powerRes_powerD, ht a, powerRes_powerRes]
      exact a.1.2.choose_spec
    obtain ⟨⟨⟨W₁, t₁⟩, h₁, hdt₁⟩, hmax⟩ := exists_maximal_of_chains_bounded hub htrans
    suffices h : V ≤ W₁ by
      refine ⟨powerRes F (n + 1) h t₁, ?_⟩
      rw [← powerRes_powerD, hdt₁, powerRes_powerRes]
      exact congrArg (fun g => g.hom s) (((power (n + 2)).obj F).map_id (op V))
    intro x hx
    obtain ⟨W₂, h₂, t₂, hxW₂, hdt₂⟩ := exists_powerD_eq_powerRes s hs hx
    obtain ⟨u, hu⟩ := ih (W₁ ⊓ W₂) (powerRes F (n + 1) inf_le_left t₁ -
      powerRes F (n + 1) inf_le_right t₂) (by
        rw [map_sub, ← powerRes_powerD, ← powerRes_powerD, hdt₁, hdt₂, powerRes_powerRes,
          powerRes_powerRes, sub_self])
    obtain ⟨v, hv⟩ := powerRes_surjective hF n (inf_le_right : W₁ ⊓ W₂ ≤ W₂) u
    have h₁₂ : powerRes F (n + 1) (inf_le_right : W₁ ⊓ W₂ ≤ W₂) (t₂ + powerD F n W₂ v) =
        powerRes F (n + 1) inf_le_left t₁ := by
      rw [map_add, powerRes_powerD, hv, hu, add_sub_cancel]
    obtain ⟨t, ht₁, ht₂⟩ := exists_powerRes_eq₂ h₁₂.symm
    refine (hmax ⟨⟨W₁ ⊔ W₂, t⟩, sup_le h₁ h₂, ?_⟩ ⟨le_sup_left, ht₁⟩).1 (Or.inr hxW₂)
    show powerD F (n + 1) (W₁ ⊔ W₂) t = _
    refine eq_of_powerRes_eq fun y hy => ?_
    rcases hy with hy | hy
    · refine ⟨W₁, le_sup_left, hy, ?_⟩
      rw [powerRes_powerD, ht₁, powerRes_powerRes]
      exact hdt₁
    · refine ⟨W₂, le_sup_right, hy, ?_⟩
      rw [powerRes_powerD, ht₂, powerRes_powerRes, map_add, powerD_powerD, add_zero]
      exact hdt₂

end ComparisonTheorems.DeligneWeights
