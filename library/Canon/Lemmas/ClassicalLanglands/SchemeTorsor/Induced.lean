/-
The universal property of a torsor induced along a homomorphism of groups.
-/
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.TwoChartTorsor
import Canon.Lemmas.ClassicalLanglands.TorsorDesc.Invariant

/-!
# Maps out of an induced torsor

Let `t : E → T` be equivariant along a homomorphism `π : G → G'` and lie over the base `Y'`, so
that `T` is the torsor induced from `E`. A map `h : E → F` to a `G'`-torsor over `q : Y' → Y` that
is equivariant along `π` factors uniquely through `t` by a `G'`-equivariant map over `q`.

## Main results

* `AlgebraicGeometry.SchemeTorsor.existsUnique_induced_desc`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open scoped MonObj

namespace AlgebraicGeometry.SchemeTorsor

variable {B : Scheme.{u}} {G G' : Over B} [GrpObj G] [GrpObj G'] (π : G ⟶ G')
  {Y Y' : Over B} {E : SchemeTorsor G Y'} {T : SchemeTorsor G' Y'} {F : SchemeTorsor G' Y}

/-- Maps out of the base of a torsor are determined on its total space. -/
theorem cancel_proj {X Z : Over B} (P : SchemeTorsor G X) {a b : X ⟶ Z}
    (h : P.proj ≫ a = P.proj ≫ b) : a = b :=
  (P.existsUnique_desc (P.proj ≫ b) (by rw [reassoc_of% P.act_proj])).unique h rfl

/-- **Maps out of the torsor induced along a homomorphism.** -/
theorem existsUnique_induced_desc (t : E.tot ⟶ T.tot) (ht_proj : t ≫ T.proj = E.proj)
    (ht : E.act ≫ t = lift (fst E.tot G ≫ t) (snd E.tot G ≫ π) ≫ T.act) {q : Y' ⟶ Y}
    (h : E.tot ⟶ F.tot) (hh_proj : h ≫ F.proj = E.proj ≫ q)
    (hh : E.act ≫ h = lift (fst E.tot G ≫ h) (snd E.tot G ≫ π) ≫ F.act) :
    ∃! θ : T.tot ⟶ F.tot, t ≫ θ = h ∧ θ ≫ F.proj = T.proj ≫ q ∧
      T.act ≫ θ = lift (fst T.tot G' ≫ θ) (snd T.tot G') ≫ F.act := by
  let e := E.pullbackFst T.proj
  let s := (E.pullback T.proj).proj
  have hes : (e ≫ t) ≫ T.proj = s ≫ T.proj := by
    rw [Category.assoc, ht_proj]
    exact E.pullbackFst_proj T.proj
  obtain ⟨g, hg, -⟩ := T.existsUnique_translation (e ≫ t) s hes
  obtain ⟨θ, hθ, -⟩ := (E.pullback T.proj).existsUnique_desc (lift (e ≫ h) g ≫ F.act) (by
    let a := fst (E.pullback T.proj).tot G ≫ e
    let β := snd (E.pullback T.proj).tot G
    let g₁ := (E.pullback T.proj).act ≫ g
    have ha : (E.pullback T.proj).act ≫ e = lift a β ≫ E.act := E.act_pullbackFst T.proj
    have hg₁ : (β ≫ π) * g₁ = fst (E.pullback T.proj).tot G ≫ g := by
      refine (T.existsUnique_translation (a ≫ t) (fst (E.pullback T.proj).tot G ≫ s)
        (by simp only [a, Category.assoc, ← hes])).unique ?_ ?_
      · refine (T.action.act_mul _ _ _).trans (Eq.trans ?_ (E.pullback T.proj).act_proj)
        have e₁ := (E.pullback T.proj).act ≫= hg
        rw [comp_lift_assoc, reassoc_of% ha, ht, comp_lift_assoc, lift_fst_assoc,
          lift_snd_assoc] at e₁
        exact e₁
      · have e₁ := fst (E.pullback T.proj).tot G ≫= hg
        rw [comp_lift_assoc] at e₁
        simpa [a] using e₁
    rw [comp_lift_assoc, comp_lift_assoc, reassoc_of% ha, hh, comp_lift_assoc, lift_fst_assoc,
      lift_snd_assoc]
    change lift (lift (a ≫ h) (β ≫ π) ≫ F.act) g₁ ≫ F.act = _
    rw [← F.action.act_mul, hg₁]
    simp only [a, Category.assoc])
  -- the value at a point translated from the image of `E`
  have key : ∀ {V : Over B} (y : V ⟶ E.tot) (x : V ⟶ T.tot) (γ : V ⟶ G'),
      lift (y ≫ t) γ ≫ T.act = x → x ≫ θ = lift (y ≫ h) γ ≫ F.act := by
    intro V y x γ hx
    have hw : y ≫ E.proj = x ≫ T.proj := by
      rw [← hx, Category.assoc, T.act_proj, lift_fst_assoc, Category.assoc, ht_proj]
    let j := (E.isPullback_pullbackFst T.proj).lift y x hw
    have hje : j ≫ e = y := IsPullback.lift_fst _ _ _ _
    have hjs : j ≫ s = x := IsPullback.lift_snd _ _ _ _
    have hjg : j ≫ g = γ := by
      refine (T.existsUnique_translation (y ≫ t) x ?_).unique ?_ hx
      · rw [Category.assoc, ht_proj, hw]
      · rw [← hjs, ← hg, comp_lift_assoc, reassoc_of% hje]
    rw [← hjs, Category.assoc, hθ, comp_lift_assoc, reassoc_of% hje, hjg]
  refine ⟨θ, ⟨?_, ?_, ?_⟩, fun θ' ⟨h₁, h₂, h₃⟩ ↦ ?_⟩
  · refine (key (𝟙 _) t 1 ?_).trans ?_
    · rw [Category.id_comp]; exact T.action.act_one_point t
    · rw [Category.id_comp]; exact F.action.act_one_point h
  · refine (E.pullback T.proj).cancel_proj ?_
    rw [reassoc_of% hθ, F.act_proj, lift_fst_assoc, Category.assoc, hh_proj]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q)
      (E.pullbackFst_proj T.proj)).trans (Category.assoc _ _ _))
  · refine (E.pullback (fst T.tot G' ≫ T.proj)).cancel_proj ?_
    let p := (E.pullback (fst T.tot G' ≫ T.proj)).proj
    let y := E.pullbackFst (fst T.tot G' ≫ T.proj)
    have hy : (y ≫ t) ≫ T.proj = (p ≫ fst T.tot G') ≫ T.proj := by
      rw [Category.assoc, ht_proj, Category.assoc]
      exact E.pullbackFst_proj _
    obtain ⟨γ, hγ, -⟩ := T.existsUnique_translation (y ≫ t) (p ≫ fst T.tot G') hy
    have h₁ := key y (p ≫ T.act) (γ * (p ≫ snd T.tot G')) (by
      rw [T.action.act_mul, hγ, ← comp_lift_assoc, lift_fst_snd, Category.id_comp])
    have h₂ := key y (p ≫ fst T.tot G') γ hγ
    change p ≫ T.act ≫ θ = p ≫ lift _ _ ≫ F.act
    rw [← Category.assoc, h₁, F.action.act_mul, ← h₂, comp_lift_assoc, Category.assoc]
  · refine (E.pullback T.proj).cancel_proj ?_
    rw [hθ]
    conv_lhs => rw [show (E.pullback T.proj).proj = s from rfl, ← hg, Category.assoc, h₃,
      comp_lift_assoc, lift_fst_assoc, lift_snd, Category.assoc, h₁]

end AlgebraicGeometry.SchemeTorsor
