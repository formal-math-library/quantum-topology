import Canon.Algebra.Homology.DerivedCategory.Filtered
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact

universe w v u

open CategoryTheory Limits Opposite

/-- `ℤ̄ = ℤ ∪ {-∞, +∞}`. -/
local notation "ℤ∞" => WithBot (WithTop ℤ)

namespace CochainComplex.Filtered

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- `F^n` on filtered complexes: `(K, F) ↦ (F^n K, F)`, the diagram `i ↦ F^{max(i, n)} K`, so
the underlying complex is `F^n K` and the filtration is the one induced from `F`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, Formula (3.1.2.5).
Catalogue: rt-con-functor-f-0-dfa-dfa. -/
def filtrationPart (n : ℤ) : Filtered C ⥤ Filtered C :=
  ObjectProperty.lift _ ((IsFiniteFiltration C).ι ⋙ (Functor.whiskeringLeft _ _ _).obj
      (Monotone.functor (f := fun i : ℤ∞ ↦ max i ((n : WithTop ℤ) : ℤ∞))
        (fun _ _ h ↦ max_le_max h le_rfl)).op)
    (fun X ↦ by
      obtain ⟨hmono, a, b, -, hb⟩ := X.2
      have hc : ∀ {m m' : ℤ}, m ≤ m' → ((m : WithTop ℤ) : ℤ∞) ≤ ((m' : WithTop ℤ) : ℤ∞) :=
        fun h ↦ WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 h)
      have key : ∀ {i j : ℤ∞} (h : i ≤ j), i = j → IsIso (X.obj.map (homOfLE h).op) := by
        rintro i j h rfl
        rw [Subsingleton.elim (homOfLE h) (𝟙 i), op_id, CategoryTheory.Functor.map_id]
        infer_instance
      refine ⟨fun i j h ↦ hmono (max_le_max h le_rfl), n, max b n, fun i hi ↦
        key (max_le_max bot_le le_rfl) (by rw [max_eq_right bot_le, max_eq_right hi]),
        fun i hi ↦ hb _ ((hc (le_max_left b n)).trans (hi.trans (le_max_left _ _)))⟩)

end CochainComplex.Filtered

namespace FilteredDerivedCategory

open CochainComplex

variable (C : Type u) [Category.{v} C] [Abelian C]

/-- The forgetful functor `ω : DFA ⥤ DA`, `(K, F) ↦ K`: the underlying complex `F^{-∞} K`
in the derived category. A filtered quasi-isomorphism (all `Gr^p f` quasi-isomorphisms) is a
quasi-isomorphism on `K`, by descending induction along the finite filtration.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, Formula (3.1.2.2).
Catalogue: rt-con-forgetful-functor-omega-dfa-da. -/
noncomputable def forget [HasDerivedCategory.{w} C] :
    FilteredDerivedCategory C ⥤ DerivedCategory C :=
  Localization.Construction.lift ((IsFiniteFiltration C).ι ⋙
      (evaluation ℤ∞ᵒᵖ (CochainComplex C ℤ)).obj (op ⊥) ⋙ DerivedCategory.Q)
    (fun X Y f hf ↦ by
      change IsIso (DerivedCategory.Q.map (f.hom.app (op ⊥)))
      have hc : ∀ {m m' : ℤ}, m ≤ m' → ((m : WithTop ℤ) : ℤ∞) ≤ ((m' : WithTop ℤ) : ℤ∞) :=
        fun h ↦ WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 h)
      have step : ∀ p : ℤ,
          IsIso (DerivedCategory.Q.map (f.hom.app (op (((p + 1 : ℤ) : WithTop ℤ) : ℤ∞)))) →
          IsIso (DerivedCategory.Q.map (f.hom.app (op ((p : WithTop ℤ) : ℤ∞)))) := by
        intro p hp
        have h : ((p : WithTop ℤ) : ℤ∞) ≤ (((p + 1 : ℤ) : WithTop ℤ) : ℤ∞) := hc (by omega)
        let S : Filtered C → ShortComplex (CochainComplex C ℤ) := fun Z ↦
          ShortComplex.mk (Z.obj.map (homOfLE h).op) (cokernel.π _) (cokernel.condition _)
        have hS : ∀ Z : Filtered C, (S Z).ShortExact := fun Z ↦ by
          have := Z.2.1 h
          exact ShortComplex.ShortExact.mk'
            (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)) inferInstance
            inferInstance
        let φ : S X ⟶ S Y :=
          { τ₁ := f.hom.app _
            τ₂ := f.hom.app _
            τ₃ := (gr p).map f.hom
            comm₁₂ := (f.hom.naturality _).symm
            comm₂₃ := (cokernel.π_desc _ _ _).symm }
        have h₃ : IsIso (DerivedCategory.Q.map φ.τ₃) :=
          (DerivedCategory.isIso_Q_map_iff_quasiIso C _).2 (hf p)
        exact Pretriangulated.isIso₂_of_isIso₁₃ (DerivedCategory.triangleOfSES.map _ _ φ)
          (DerivedCategory.triangleOfSES_distinguished (hS X))
          (DerivedCategory.triangleOfSES_distinguished (hS Y)) hp h₃
      obtain ⟨-, aX, bX, haX, hbX⟩ := X.2
      obtain ⟨-, aY, bY, haY, hbY⟩ := Y.2
      obtain ⟨b, hbX', hbY'⟩ : ∃ b : ℤ, bX ≤ b ∧ bY ≤ b :=
        ⟨max bX bY, le_max_left _ _, le_max_right _ _⟩
      obtain ⟨a, haX', haY', hab⟩ : ∃ a : ℤ, a ≤ aX ∧ a ≤ aY ∧ a ≤ b :=
        ⟨min (min aX aY) b, (min_le_left _ _).trans (min_le_left _ _),
          (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩
      have down : ∀ k : ℕ,
          IsIso (DerivedCategory.Q.map (f.hom.app (op (((b - k : ℤ) : WithTop ℤ) : ℤ∞)))) := by
        intro k
        induction k with
        | zero =>
          rw [Nat.cast_zero, sub_zero]
          have := isIso_of_source_target_iso_zero (f.hom.app (op ((b : WithTop ℤ) : ℤ∞)))
            (hbX _ (hc hbX')).isoZero (hbY _ (hc hbY')).isoZero
          infer_instance
        | succ k ih =>
          have := step (b - ((k + 1 : ℕ) : ℤ))
          rw [show b - ((k + 1 : ℕ) : ℤ) + 1 = b - k by omega] at this
          exact this ih
      have ha := down (b - a).toNat
      rw [Int.toNat_of_nonneg (by omega), sub_sub_cancel] at ha
      have := haX _ (hc haX')
      have := haY _ (hc haY')
      let g : op ((a : WithTop ℤ) : ℤ∞) ⟶ op (⊥ : ℤ∞) :=
        (homOfLE (bot_le : ⊥ ≤ ((a : WithTop ℤ) : ℤ∞))).op
      have hnat := congrArg DerivedCategory.Q.map (f.hom.naturality g)
      simp only [Functor.map_comp] at hnat
      have : IsIso (DerivedCategory.Q.map (X.obj.map g) ≫
          DerivedCategory.Q.map (f.hom.app (op ⊥))) := by
        rw [hnat]
        infer_instance
      exact IsIso.of_isIso_comp_left (DerivedCategory.Q.map (X.obj.map g)) _)

/-- The functor `F^n : DFA ⥤ DFA`, `(K, F) ↦ (F^n K, induced filtration)`, with
`F^i (F^n K) = F^{max(i, n)} K`; BBD's `F^0` is `filtrationPart C 0`. Filtered
quasi-isomorphisms are preserved: `Gr^p F^n = Gr^p` for `p ≥ n` and `Gr^p F^n = 0` for `p < n`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, Formula (3.1.2.5).
Catalogue: rt-con-functor-f-0-dfa-dfa. -/
noncomputable def filtrationPart (n : ℤ) : FilteredDerivedCategory C ⥤ FilteredDerivedCategory C :=
  Localization.Construction.lift (Filtered.filtrationPart n ⋙ (Filtered.quasiIso C).Q)
    (fun X Y f hf ↦ by
      refine MorphismProperty.Q_inverts _ _ (fun p ↦ ?_)
      have hc : ∀ {m m' : ℤ}, m ≤ m' → ((m : WithTop ℤ) : ℤ∞) ≤ ((m' : WithTop ℤ) : ℤ∞) :=
        fun h ↦ WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 h)
      have hp : ((p : WithTop ℤ) : ℤ∞) ≤ (((p + 1 : ℤ) : WithTop ℤ) : ℤ∞) := hc (by omega)
      change QuasiIso ((subquotient (max_le_max hp (le_refl ((n : WithTop ℤ) : ℤ∞)))).map f.hom)
      have cong : ∀ {i j i' j' : ℤ∞} (h : i ≤ j) (h' : i' ≤ j'), i = i' → j = j' →
          (QuasiIso ((subquotient h).map f.hom) ↔ QuasiIso ((subquotient h').map f.hom)) := by
        rintro _ _ _ _ _ _ rfl rfl
        rfl
      rcases le_or_gt n p with hnp | hpn
      · rw [cong _ hp (max_eq_left (hc hnp)) (max_eq_left (hc (by omega)))]
        exact hf p
      · have hz : ∀ (Z : ℤ∞ᵒᵖ ⥤ CochainComplex C ℤ) {i j : ℤ∞} (h : i ≤ j), i = j →
            IsZero ((subquotient h).obj Z) := by
          rintro Z i j h rfl
          have : IsIso (Z.map (homOfLE h).op) := by
            rw [Subsingleton.elim (homOfLE h) (𝟙 i), op_id, CategoryTheory.Functor.map_id]
            infer_instance
          change IsZero (cokernel (Z.map (homOfLE h).op))
          exact isZero_cokernel_of_epi _
        have e : max ((p : WithTop ℤ) : ℤ∞) ((n : WithTop ℤ) : ℤ∞) =
            max (((p + 1 : ℤ) : WithTop ℤ) : ℤ∞) ((n : WithTop ℤ) : ℤ∞) := by
          rw [max_eq_right (hc hpn.le), max_eq_right (hc (by omega))]
        have := isIso_of_source_target_iso_zero
          ((subquotient (max_le_max hp (le_refl ((n : WithTop ℤ) : ℤ∞)))).map f.hom)
          (hz X.obj _ e).isoZero (hz Y.obj _ e).isoZero
        infer_instance)

end FilteredDerivedCategory
