import Canon.AlgebraicGeometry.Group.SkewPairing
import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes

universe u

open CategoryTheory

namespace AlgebraicGeometry.FunctorOfPoints

variable {R : Type u} [CommRing R] (G : CommAlgCat.{u} R ⥤ AddCommGrpCat.{u})

/-- `Alt_G^(2)(A) = (CoCyc_G / CoCyc_G^s)(A)`: skew pairings that after each base change `A → A'`
are `c(x, y) c(y, x)⁻¹`, `c` a cocycle over a faithfully flat finitely presented `A'`-algebra.
See more: hopkins-lurie-ambidexterity, Definition 3.2.5, p. 70.
Catalogue: ht-def-the-group-scheme-algebraic-space-of-alternating-pairings-alt. -/
def altTwoSubgroup (A : CommAlgCat.{u} R) : Subgroup (GmFamily (power G 2) A) :=
  Subgroup.closure {b | b ∈ skewSubgroup G 2 A ∧ ∀ (A' : CommAlgCat.{u} R) (g : A ⟶ A'),
    ∃ (B : CommAlgCat.{u} R) (f : A' ⟶ B), (f.hom : A' →+* B).FaithfullyFlat ∧
      (f.hom : A' →+* B).FinitePresentation ∧ ∃ c : (cocycles G).obj B,
        ∀ (C : CommAlgCat.{u} R) (t : B ⟶ C) (x : Fin 2 → G.obj C),
          ((cocyclesToSkew G).app B c).1 C t x = b C (g ≫ f ≫ t) x}

/-- The group scheme `Alt_G^(2)` of alternating pairings, a subfunctor of `Skew_G^(2)`.
See more: hopkins-lurie-ambidexterity, Definition 3.2.5, p. 70.
Catalogue: ht-def-the-group-scheme-algebraic-space-of-alternating-pairings-alt. -/
def altTwo : CommAlgCat.{u} R ⥤ CommGrpCat.{u + 1} :=
  gmMapsFunctor (power G 2) (altTwoSubgroup G) (fun _ => (Subgroup.closure_le _).2 fun _ h => h.1.1)
    fun A A' g φ h _ => by
      refine ((Subgroup.closure_le _).2 fun b hb => ?_ :
        altTwoSubgroup G A ≤ (altTwoSubgroup G A').comap (GmFamily.restrict (power G 2) g)) h
      show GmFamily.restrict (power G 2) g b ∈ altTwoSubgroup G A'
      refine Subgroup.subset_closure ⟨⟨fun B B' s f x => ?_, fun B s => hb.1.2.1 B (g ≫ s),
        fun B s => hb.1.2.2 B (g ≫ s)⟩, fun A'' g' => ?_⟩
      · show b B' (g ≫ s ≫ f) _ = Units.map _ (b B (g ≫ s) x)
        rw [← Category.assoc]; exact hb.1.1 B B' (g ≫ s) f x
      · obtain ⟨B, f, hf, hf', c, hc⟩ := hb.2 A'' (g ≫ g')
        exact ⟨B, f, hf, hf', c, fun C t x =>
          (hc C t x).trans (congrArg (fun v => b C v x) (Category.assoc g g' (f ≫ t)))⟩

/-- `Alt_G^(d)(A)`, `d ≥ 2`: skew `b` with all slices `(x₁, x₂) ↦ b(x₁, x₂, x₃, …)` in `Alt_G^(2)`,
i.e. `(Alt_G^(2))^{G^{d-2}} ×_{(Skew_G^(2))^{G^{d-2}}} Skew_G^(d)`; `Skew_G^(d)` for `d ≤ 1`.
See more: hopkins-lurie-ambidexterity, Construction 3.2.11, p. 72.
See more: lurie-ec3, §4.4, unnumbered (p. 110, prose, continuing Notation 4.4.11).
Catalogue: ht-con-alternating-form-subgroup-scheme-alt-g-d-of-a-finite-flat-co. -/
def altSubgroup : (d : ℕ) → (A : CommAlgCat.{u} R) → Subgroup (GmFamily (power G d) A)
  | 0, A => skewSubgroup G 0 A
  | 1, A => skewSubgroup G 1 A
  | n + 2, A =>
    { carrier := {b | b ∈ skewSubgroup G (n + 2) A ∧ ∀ (B : CommAlgCat.{u} R) (s : A ⟶ B)
        (x : Fin n → G.obj B), (fun C t y => b C (s ≫ t) (Matrix.vecCons (y 0)
          (Matrix.vecCons (y 1) fun i => G.map t (x i))) : GmFamily (power G 2) B) ∈
            altTwoSubgroup G B}
      mul_mem' := fun h h' => ⟨mul_mem h.1 h'.1, fun B s x => by
        have := mul_mem (h.2 B s x) (h'.2 B s x); exact this⟩
      one_mem' := ⟨one_mem _, fun B _ _ => by have := one_mem (altTwoSubgroup G B); exact this⟩
      inv_mem' := fun h => ⟨inv_mem h.1, fun B s x => by have := inv_mem (h.2 B s x); exact this⟩ }

/-- The group scheme `Alt_G^(d)`, a subfunctor of `Skew_G^(d)`.
See more: hopkins-lurie-ambidexterity, Construction 3.2.11, p. 72.
See more: lurie-ec3, §4.4, unnumbered (p. 110, prose, continuing Notation 4.4.11).
Catalogue: ht-con-alternating-form-subgroup-scheme-alt-g-d-of-a-finite-flat-co. -/
def alt (d : ℕ) : CommAlgCat.{u} R ⥤ CommGrpCat.{u + 1} :=
  gmMapsFunctor (power G d) (altSubgroup G d)
    (fun A b h => by rcases d with _ | _ | n; exacts [h.1, h.1, h.1.1])
    fun A A' g b h hn => by
      rcases d with _ | _ | n
      iterate 2 exact ⟨hn, fun B s => h.2.1 B (g ≫ s), fun B s => h.2.2 B (g ≫ s)⟩
      refine ⟨⟨hn, fun B s => h.1.2.1 B (g ≫ s), fun B s => h.1.2.2 B (g ≫ s)⟩, fun B s x => ?_⟩
      have := h.2 B (g ≫ s) x; simp only [Category.assoc] at this; exact this

variable {G}

/-- The maps `b : (G₀)_A^{d₀} × (G₁)_A^{d₁} → G_m` whose slices `b(-, y)`, `b(x, -)` (over every
`A`-algebra) lie in `S₀`, `S₁`: multilinear skew-symmetric in each variable for `S_i = Skew`.
See more: hopkins-lurie-ambidexterity, Definition 3.2.18, p. 73.
Catalogue: ht-def-mixed-skew-symmetric-pairing-skew-g0-g1-d0-d1-and-alt-g0-g1. -/
def mixedSubgroup {G₀ G₁ : CommAlgCat.{u} R ⥤ AddCommGrpCat.{u}} {d₀ d₁ : ℕ}
    (S₀ : ∀ B, Subgroup (GmFamily (power G₀ d₀) B)) (S₁ : ∀ B, Subgroup (GmFamily (power G₁ d₁) B))
    (A : CommAlgCat.{u} R) :
    Subgroup (GmFamily (FunctorToTypes.prod (power G₀ d₀) (power G₁ d₁)) A) where
  carrier := {b | b ∈ gmMaps _ A ∧
    (∀ (B : CommAlgCat.{u} R) (s : A ⟶ B) (y : Fin d₁ → G₁.obj B),
      (fun C t x => b C (s ≫ t) (x, fun i => G₁.map t (y i)) : GmFamily (power G₀ d₀) B) ∈ S₀ B) ∧
    ∀ (B : CommAlgCat.{u} R) (s : A ⟶ B) (x : Fin d₀ → G₀.obj B),
      (fun C t y => b C (s ≫ t) (fun i => G₀.map t (x i), y) : GmFamily (power G₁ d₁) B) ∈ S₁ B}
  mul_mem' {b b'} h h' := ⟨mul_mem h.1 h'.1,
    fun B s y => by have := mul_mem (h.2.1 B s y) (h'.2.1 B s y); exact this,
    fun B s x => by have := mul_mem (h.2.2 B s x) (h'.2.2 B s x); exact this⟩
  one_mem' := ⟨one_mem _, fun B _ _ => by have := one_mem (S₀ B); exact this, fun B _ _ => by
    have := one_mem (S₁ B); exact this⟩
  inv_mem' {b} h := ⟨inv_mem h.1, fun B s y => by have := inv_mem (h.2.1 B s y); exact this,
    fun B s x => by have := inv_mem (h.2.2 B s x); exact this⟩

variable (G₀ G₁ : CommAlgCat.{u} R ⥤ AddCommGrpCat.{u}) (d₀ d₁ : ℕ)

/-- `Skew_{G₀,G₁}^(d₀,d₁)`: maps `G₀^{d₀} × G₁^{d₁} → G_m` multilinear skew in each variable.
See more: hopkins-lurie-ambidexterity, Definition 3.2.18, p. 73.
Catalogue: ht-def-mixed-skew-symmetric-pairing-skew-g0-g1-d0-d1-and-alt-g0-g1. -/
def skewMixed : CommAlgCat.{u} R ⥤ CommGrpCat.{u + 1} :=
  gmMapsFunctor _ (mixedSubgroup (skewSubgroup G₀ d₀) (skewSubgroup G₁ d₁)) (fun _ _ h => h.1)
    fun _ _ g _ h hn => ⟨hn, fun B s y => by
      have := h.2.1 B (g ≫ s) y; simp only [Category.assoc] at this; exact this, fun B s x => by
      have := h.2.2 B (g ≫ s) x; simp only [Category.assoc] at this; exact this⟩

/-- `Alt_{G₀,G₁}^(d₀,d₁)`, the fiber product
`(Alt_{G₀}^(d₀))^{G₁^{d₁}} ×_{…} Skew_{G₀,G₁}^(d₀,d₁) ×_{…} (Alt_{G₁}^(d₁))^{G₀^{d₀}}`.
See more: hopkins-lurie-ambidexterity, Definition 3.2.18, p. 73.
Catalogue: ht-def-mixed-skew-symmetric-pairing-skew-g0-g1-d0-d1-and-alt-g0-g1. -/
def altMixed : CommAlgCat.{u} R ⥤ CommGrpCat.{u + 1} :=
  gmMapsFunctor _ (mixedSubgroup (altSubgroup G₀ d₀) (altSubgroup G₁ d₁)) (fun _ _ h => h.1)
    fun _ _ g _ h hn => ⟨hn, fun B s y => by
      have := h.2.1 B (g ≫ s) y; simp only [Category.assoc] at this; exact this, fun B s x => by
      have := h.2.2 B (g ≫ s) x; simp only [Category.assoc] at this; exact this⟩

variable {G₀ G₁} in
/-- The comparison `γ_{d₀,d₁} : Skew_G^(d) → Skew_{G₀,G₁}^(d₀,d₁)`, `d = d₀ + d₁`: composition with
`j : G₀^{d₀} × G₁^{d₁} → G^d`, `(x, y) ↦ (i₀ x₁, …, i₀ x_{d₀}, i₁ y₁, …, i₁ y_{d₁})`.
See more: hopkins-lurie-ambidexterity, Construction 3.2.19, p. 73.
Catalogue: ht-con-comparison-map-d0-d1-skew-g-d-skew-g0-g1-d0-d1. -/
def comparison (i₀ : G₀ ⟶ G) (i₁ : G₁ ⟶ G) : skew G (d₀ + d₁) ⟶ skewMixed G₀ G₁ d₀ d₁ where
  app A := CommGrpCat.ofHom
    { toFun := fun b => ⟨fun B s p => b.1 B s (Fin.append (fun i => i₀.app B (p.1 i))
          fun i => i₁.app B (p.2 i)), by
        have hn : ∀ (B B' : CommAlgCat.{u} R) (s : A ⟶ B) (f : B ⟶ B') (x : Fin d₀ → G₀.obj B)
            (y : Fin d₁ → G₁.obj B), b.1 B' (s ≫ f) (Fin.append (fun i => i₀.app B'
              (G₀.map f (x i))) fun i => i₁.app B' (G₁.map f (y i))) = Units.map (f.hom : B →* B')
                (b.1 B s (Fin.append (fun i => i₀.app B (x i)) fun i => i₁.app B (y i))) := by
          intro B B' s f x y; refine Eq.trans (congrArg _ (funext fun k => ?_)) (b.2.1 B B' s f _)
          refine Fin.addCases (fun i => ?_) (fun i => ?_) k <;>
            simp only [NatTrans.naturality_apply, Fin.append_left, Fin.append_right,
              TypeCat.hom_ofHom, TypeCat.Fun.coe_mk]
        have ne : ∀ (a : Fin d₀) (c : Fin d₁), (Fin.natAdd d₀ c = Fin.castAdd d₁ a ↔ False) ∧
            (Fin.castAdd d₁ a = Fin.natAdd d₀ c ↔ False) := fun a c => by
          refine ⟨iff_false_intro fun h => ?_, iff_false_intro fun h => ?_⟩ <;>
            have h1 := congrArg Fin.val h <;> have h2 := a.isLt <;>
            simp only [Fin.val_natAdd, Fin.val_castAdd] at h1 <;> omega
        have upd : ∀ {α : Type u} (v : Fin d₀ → α) (w : Fin d₁ → α),
            (∀ k z, Fin.append (Function.update v k z) w =
              Function.update (Fin.append v w) (Fin.castAdd d₁ k) z) ∧
            ∀ k z, Fin.append v (Function.update w k z) =
              Function.update (Fin.append v w) (Fin.natAdd d₀ k) z := fun v w =>
          ⟨fun k z => funext fun m => Fin.addCases
            (fun i => by simp only [Fin.append_left, Function.update_apply, Fin.castAdd_inj])
            (fun i => by
              simp only [Fin.append_right, ne_eq, ne, not_false_eq_true, Function.update_of_ne])
            m, fun k z => funext fun m => Fin.addCases
            (fun i => by
              simp only [Fin.append_left, ne_eq, ne, not_false_eq_true, Function.update_of_ne])
            (fun i => by simp only [Fin.append_right, Function.update_apply, Fin.natAdd_inj]) m⟩
        have swp : ∀ {α : Type u} (v : Fin d₀ → α) (w : Fin d₁ → α),
            (∀ a a', Fin.append (v ∘ Equiv.swap a a') w =
              Fin.append v w ∘ Equiv.swap (Fin.castAdd d₁ a) (Fin.castAdd d₁ a')) ∧
            ∀ c c', Fin.append v (w ∘ Equiv.swap c c') =
              Fin.append v w ∘ Equiv.swap (Fin.natAdd d₀ c) (Fin.natAdd d₀ c') := fun v w =>
          ⟨fun a a' => funext fun m => Fin.addCases
            (fun i => by simp only [Fin.append_left, Function.comp_apply,
              (Fin.castAdd_injective d₀ d₁).swap_apply])
            (fun i => by simp only [Fin.append_right, Function.comp_apply, ne_eq, ne,
              not_false_eq_true, Equiv.swap_apply_of_ne_of_ne]) m, fun c c' => funext fun m =>
            Fin.addCases (fun i => by simp only [Fin.append_left, Function.comp_apply, ne_eq, ne,
                not_false_eq_true, Equiv.swap_apply_of_ne_of_ne])
              (fun i => by simp only [Fin.append_right, Function.comp_apply,
                (Fin.natAdd_injective d₁ d₀).swap_apply]) m⟩
        have eL : ∀ (C : CommAlgCat.{u} R) (x : Fin d₀ → G₀.obj C) (Y : Fin d₁ → G.obj C) k z,
            Fin.append (fun i => i₀.app C (Function.update x k z i)) Y = Function.update
              (Fin.append (fun i => i₀.app C (x i)) Y) (Fin.castAdd d₁ k) (i₀.app C z) :=
          fun C x Y k z => by
            rw [← (upd _ Y).1 k]; congr 1; funext i; by_cases h : i = k <;>
              simp only [ne_eq, h, not_false_eq_true, Function.update_self, Function.update_of_ne]
        have eR : ∀ (C : CommAlgCat.{u} R) (X : Fin d₀ → G.obj C) (y : Fin d₁ → G₁.obj C) k z,
            Fin.append X (fun i => i₁.app C (Function.update y k z i)) = Function.update
              (Fin.append X (fun i => i₁.app C (y i))) (Fin.natAdd d₀ k) (i₁.app C z) :=
          fun C X y k z => by
            rw [← (upd X _).2 k]; congr 1; funext i; by_cases h : i = k <;>
              simp only [ne_eq, h, not_false_eq_true, Function.update_self, Function.update_of_ne]
        refine ⟨fun B B' s f p => hn B B' s f p.1 p.2, fun B s y => ⟨fun C C' t f x => ?_,
          fun C t x k v w => ?_, fun C t x a a' h => ?_⟩, fun B s x => ⟨fun C C' t f y => ?_,
          fun C t y k v w => ?_, fun C t y c c' h => ?_⟩⟩
        · refine Eq.trans ?_ (hn C C' (s ≫ t) f x fun i => G₁.map t (y i))
          simp only [Category.assoc, Functor.map_comp]; try rfl
        · dsimp only; rw [eL, eL, eL, map_add]; exact b.2.2.1 C (s ≫ t) _ _ _ _
        · show b.1 C (s ≫ t) (Fin.append ((fun i => i₀.app C (x i)) ∘ Equiv.swap a a') _) =
            (b.1 C (s ≫ t) (Fin.append (fun i => i₀.app C (x i)) _))⁻¹
          rw [(swp _ _).1]; exact b.2.2.2 C (s ≫ t) _ _ _ (by simp only [Fin.val_castAdd]; omega)
        · refine Eq.trans ?_ (hn C C' (s ≫ t) f (fun i => G₀.map t (x i)) y)
          simp only [Category.assoc, Functor.map_comp]; try rfl
        · dsimp only; rw [eR, eR, eR, map_add]; exact b.2.2.1 C (s ≫ t) _ _ _ _
        · show b.1 C (s ≫ t) (Fin.append _ ((fun i => i₁.app C (y i)) ∘ Equiv.swap c c')) =
            (b.1 C (s ≫ t) (Fin.append _ (fun i => i₁.app C (y i))))⁻¹
          rw [(swp _ _).2]; exact b.2.2.2 C (s ≫ t) _ _ _ (by simp only [Fin.val_natAdd]; omega)⟩
      map_one' := rfl
      map_mul' _ _ := rfl }
  naturality _ _ _ := rfl

end AlgebraicGeometry.FunctorOfPoints
