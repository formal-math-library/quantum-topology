/-
Comma objects of ∞-groupoids under equivalences of the legs and of the target.
-/
import Canon.Lemmas.InfinityCat.AdjunctionRetract
import Canon.Lemmas.InfinityCat.EquivalencePrecomp
import Canon.Lemmas.InfinityCat.LocalFibrewise
import Canon.Lemmas.FieldTheoryResults.DefectTriple.CommaGroupoid

/-!
# Invariance of comma objects

Between comma objects over the same pair of ∞-groupoids a map over the pair is an equivalence as
soon as its arrows are the given ones conjugated by natural equivalences of the legs.  So
naturally equivalent legs and equivalences of the target do not change the comma object
(Cisinski, *Higher categories and homotopical algebra*, 3.6.8 in this special case).

## Main results

* `FieldTheoryResults.DefectTriple.exists_isEquivalence_comma_legs`: naturally equivalent legs.
* `FieldTheoryResults.DefectTriple.exists_isEquivalence_comma_postcomp`: an equivalence of the target.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat InfinityCat.MapEdge

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {E F B B' : SSet.{u}} [Quasicategory B]

/-- Four homotopies bound two prisms with a common diagonal. -/
def IsSquare {K : SSet.{u}} (a b c d : K ⊗ Δ[1] ⟶ B) : Prop :=
  ∃ σ σ' : K ⊗ Δ[2] ⟶ B, (K ◁ stdSimplex.δ 2) ≫ σ = a ∧ (K ◁ stdSimplex.δ 0) ≫ σ = b ∧
    (K ◁ stdSimplex.δ 2) ≫ σ' = c ∧ (K ◁ stdSimplex.δ 0) ≫ σ' = d ∧
      (K ◁ stdSimplex.δ 1) ≫ σ = (K ◁ stdSimplex.δ 1) ≫ σ'

omit [Quasicategory B] in
/-- Squares restrict along maps. -/
theorem IsSquare.precomp {K L : SSet.{u}} {a b c d : K ⊗ Δ[1] ⟶ B} (h : IsSquare a b c d)
    (φ : L ⟶ K) : IsSquare ((φ ▷ Δ[1]) ≫ a) ((φ ▷ Δ[1]) ≫ b) ((φ ▷ Δ[1]) ≫ c)
      ((φ ▷ Δ[1]) ≫ d) := by
  obtain ⟨σ, σ', rfl, rfl, rfl, rfl, h⟩ := h
  refine ⟨(φ ▷ Δ[2]) ≫ σ, (φ ▷ Δ[2]) ≫ σ', ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [← Category.assoc, whisker_exchange]
  simp only [Category.assoc, h]

/-- A square gives equal composites of classes. -/
theorem IsSquare.cls_eq {K : SSet.{u}} {a b c d : K ⊗ Δ[1] ⟶ B} (h : IsSquare a b c d)
    {f g g' k : K ⟶ B} (a₀ : ι₀ ≫ a = f) (a₁ : ι₁ ≫ a = g) (b₀ : ι₀ ≫ b = g) (b₁ : ι₁ ≫ b = k)
    (c₀ : ι₀ ≫ c = f) (c₁ : ι₁ ≫ c = g') (d₀ : ι₀ ≫ d = g') (d₁ : ι₁ ≫ d = k) :
    cls a a₀ a₁ ≫ cls b b₀ b₁ = cls c c₀ c₁ ≫ cls d d₀ d₁ := by
  obtain ⟨m, m₀, m₁, hm⟩ := exists_cls_eq (cls a a₀ a₁ ≫ cls b b₀ b₁)
  obtain ⟨σ, σ', h₂, h₀, h₂', h₀', h₁⟩ := h
  obtain ⟨j, j₀, j₁, hj⟩ := exists_cls_eq (cls c c₀ c₁ ≫ cls d d₀ d₁)
  have e : ι₀ ≫ (K ◁ stdSimplex.δ 1) ≫ σ = f ∧ ι₁ ≫ (K ◁ stdSimplex.δ 1) ≫ σ = k := by
    refine ⟨a₀ ▸ h₂ ▸ ?_, b₁ ▸ h₀ ▸ ?_⟩ <;>
    · simp only [← Category.assoc]
      refine congrArg (· ≫ σ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
      simp only [Category.assoc, whiskerLeft_snd, ι₀_snd_assoc, ι₁_snd_assoc, const_comp]
      exact congrArg SSet.const (SSet.stdSimplex.ext _ _ fun _ => rfl)
  exact ((cls_comp_cls_iff a b _ a₀ a₁ b₀ b₁ e.1 e.2).2 ⟨σ, h₂, h₀, rfl⟩).trans
    ((cls_comp_cls_iff c d _ c₀ c₁ d₀ d₁ e.1 e.2).2 ⟨σ', h₂', h₀', h₁.symm⟩).symm

/-- Equal composites of classes give a square. -/
theorem isSquare_of_cls_eq {K : SSet.{u}} {a b c d : K ⊗ Δ[1] ⟶ B} {f g g' k : K ⟶ B}
    {a₀ : ι₀ ≫ a = f} {a₁ : ι₁ ≫ a = g} {b₀ : ι₀ ≫ b = g} {b₁ : ι₁ ≫ b = k}
    {c₀ : ι₀ ≫ c = f} {c₁ : ι₁ ≫ c = g'} {d₀ : ι₀ ≫ d = g'} {d₁ : ι₁ ≫ d = k}
    (h : cls a a₀ a₁ ≫ cls b b₀ b₁ = cls c c₀ c₁ ≫ cls d d₀ d₁) : IsSquare a b c d := by
  obtain ⟨m, m₀, m₁, hm⟩ := exists_cls_eq (cls a a₀ a₁ ≫ cls b b₀ b₁)
  obtain ⟨σ, h₂, h₀, h₁⟩ := (cls_comp_cls_iff a b m a₀ a₁ b₀ b₁ m₀ m₁).1 hm.symm
  obtain ⟨σ', h₂', h₀', h₁'⟩ := (cls_comp_cls_iff c d m c₀ c₁ d₀ d₁ m₀ m₁).1 (h.symm.trans hm.symm)
  exact ⟨σ, σ', h₂, h₀, h₂', h₀', h₁.trans h₁'.symm⟩

omit [Quasicategory B] in
/-- A whiskered invertible transformation is invertible. -/
theorem isInvertibleTransformation_whiskerRight {K L : SSet.{u}} (φ : L ⟶ K)
    {θ : K ⊗ Δ[1] ⟶ B} (h : IsInvertibleTransformation θ) :
    IsInvertibleTransformation ((φ ▷ Δ[1]) ≫ θ) := fun k => by
  rw [← Category.assoc, show lift (SSet.const k) (𝟙 Δ[1]) ≫ φ ▷ Δ[1] =
    lift (SSet.const (φ.app _ k)) (𝟙 Δ[1]) from CartesianMonoidalCategory.hom_ext _ _
      (by simp [const_comp]) (by simp)]
  exact h _

variable [KanComplex E] [KanComplex F]

/-- A map of comma objects over the pairs is an equivalence when its arrows are the given ones
conjugated by natural equivalences of the legs. -/
theorem isEquivalence_of_cls {p p' : E ⟶ B} {q q' : F ⟶ B} {α : E ⊗ Δ[1] ⟶ B}
    {β : F ⊗ Δ[1] ⟶ B} {α₀ : ι₀ ≫ α = p} {α₁ : ι₁ ≫ α = p'} {β₀ : ι₀ ≫ β = q}
    {β₁ : ι₁ ≫ β = q'} (hα : IsInvertibleTransformation α) (hβ : IsInvertibleTransformation β)
    (Φ : comma p q ⟶ comma p' q') (hΦ : Φ ≫ comma.toProd p' q' = comma.toProd p q)
    (h : IsSquare (((comma.toProd p q ≫ fst E F) ▷ Δ[1]) ≫ α) (commaCylinder Φ)
      (commaCylinder (𝟙 (comma p q))) (((comma.toProd p q ≫ snd E F) ▷ Δ[1]) ≫ β)) :
    IsEquivalence Φ := by
  have := kanComplex_comma p q
  have := kanComplex_comma p' q'
  let M := comma p q
  let M' := comma p' q'
  let πE : M ⟶ E := comma.toProd p q ≫ fst E F
  let πF : M ⟶ F := comma.toProd p q ≫ snd E F
  let ρE : M' ⟶ E := comma.toProd p' q' ≫ fst E F
  let ρF : M' ⟶ F := comma.toProd p' q' ≫ snd E F
  have := isIso_cls (f := ρE ≫ p) (g := ρE ≫ p') ((ρE ▷ Δ[1]) ≫ α) (by rw [ι₀_comp_assoc, α₀])
    (by rw [ι₁_comp_assoc, α₁]) (isInvertibleTransformation_whiskerRight ρE hα)
  have := isIso_cls (f := πF ≫ q) (g := πF ≫ q') ((πF ▷ Δ[1]) ≫ β) (by rw [ι₀_comp_assoc, β₀])
    (by rw [ι₁_comp_assoc, β₁]) (isInvertibleTransformation_whiskerRight πF hβ)
  have := isIso_cls (f := ρF ≫ q) (g := ρF ≫ q') ((ρF ▷ Δ[1]) ≫ β) (by rw [ι₀_comp_assoc, β₀])
    (by rw [ι₁_comp_assoc, β₁]) (isInvertibleTransformation_whiskerRight ρF hβ)
  obtain ⟨k, k₀, k₁, hk⟩ := exists_cls_eq
    ((cls (f := ρE ≫ p) (g := ρE ≫ p') ((ρE ▷ Δ[1]) ≫ α) (by rw [ι₀_comp_assoc, α₀])
        (by rw [ι₁_comp_assoc, α₁]) ≫
      cls (g := ρF ≫ q') (commaCylinder (𝟙 M'))
        (by simp [ι₀_commaCylinder, M', ρE]) (by simp [ι₁_commaCylinder, M', ρF])) ≫
      inv (cls (f := ρF ≫ q) (g := ρF ≫ q') ((ρF ▷ Δ[1]) ≫ β) _
        _))
  rw [IsIso.eq_comp_inv] at hk
  obtain ⟨Ψ, hΨc, hΨ⟩ := exists_commaCylinder_eq (p := p) (q := q) (comma.toProd p' q') k
    (by rw [k₀, Category.assoc]) (by rw [k₁, Category.assoc])
  have hΦE : Φ ≫ ρE = πE := by simp only [ρE, πE, reassoc_of% hΦ]
  have hΦF : Φ ≫ ρF = πF := by simp only [ρF, πF, reassoc_of% hΦ]
  have hΨE : Ψ ≫ πE = ρE := by simp only [ρE, πE, reassoc_of% hΨ]
  have hΨF : Ψ ≫ πF = ρF := by simp only [ρF, πF, reassoc_of% hΨ]
  have hΦτ : (Φ ▷ Δ[1]) ≫ commaCylinder (𝟙 M') = commaCylinder Φ := by
    rw [← commaCylinder_comp, Category.comp_id]
  have hΨτ : (Ψ ▷ Δ[1]) ≫ commaCylinder (𝟙 M) = commaCylinder Ψ := by
    rw [← commaCylinder_comp, Category.comp_id]
  have eΦ := (isSquare_of_cls_eq hk).precomp Φ
  have eΨ := h.precomp Ψ
  rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, hΦE, hΦF, hΦτ, ← hΨc,
    ← commaCylinder_comp] at eΦ
  rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, hΨE, hΨF, hΨτ, hΨc,
    ← commaCylinder_comp] at eΨ
  refine (isEquivalence_iff_isWeakEquivalence Φ).2
    (HigherCat.isWeakEquivalence_of_homotopyInverse Φ Ψ ?_ ?_)
  · obtain ⟨H, H₀, H₁, -⟩ := exists_commaHomotopy (Φ ≫ Ψ) (𝟙 M)
      (by rw [Category.assoc, hΨ, hΦ, Category.id_comp]) (s := πE ≫ p) (t := πF ≫ q)
      (hs := by simp [ι₀_commaCylinder, reassoc_of% hΨ, reassoc_of% hΦ, πE])
      (ht := by simp [ι₁_commaCylinder, reassoc_of% hΨ, reassoc_of% hΦ, πF])
      (hs' := by simp [ι₀_commaCylinder, M, πE]) (ht' := by simp [ι₁_commaCylinder, M, πF])
      ((cancel_mono (cls (f := πF ≫ q) (g := πF ≫ q') ((πF ▷ Δ[1]) ≫ β) _ _)).1
        ((eΦ.cls_eq (f := πE ≫ p) (g := πF ≫ q) (g' := πE ≫ p') (k := πF ≫ q') _ _ _ _
            (by rw [ι₀_comp_assoc, α₀]) (by rw [ι₁_comp_assoc, α₁])
            (by simp [ι₀_commaCylinder, reassoc_of% hΦ, πE])
            (by simp [ι₁_commaCylinder, reassoc_of% hΦ, πF])).trans
          (h.cls_eq _ _ _ _ _ _ _ _)))
    exact HigherCat.HomotopyClass.mk_eq_of_homotopy (InfinityCat.homotopyMk H H₀ H₁)
  · obtain ⟨H, H₀, H₁, -⟩ := exists_commaHomotopy (Ψ ≫ Φ) (𝟙 M')
      (by rw [Category.assoc, hΦ, hΨ, Category.id_comp]) (s := ρE ≫ p') (t := ρF ≫ q')
      (hs := by simp [ι₀_commaCylinder, reassoc_of% hΨ, reassoc_of% hΦ, ρE])
      (ht := by simp [ι₁_commaCylinder, reassoc_of% hΨ, reassoc_of% hΦ, ρF])
      (hs' := by simp [ι₀_commaCylinder, M', ρE]) (ht' := by simp [ι₁_commaCylinder, M', ρF])
      ((cancel_epi (cls (f := ρE ≫ p) (g := ρE ≫ p') ((ρE ▷ Δ[1]) ≫ α) _ _)).1
        ((eΨ.cls_eq (g' := ρF ≫ q) _ _ _ _ k₀ k₁ _ _).trans hk))
    exact HigherCat.HomotopyClass.mk_eq_of_homotopy (InfinityCat.homotopyMk H H₀ H₁)

/-- Naturally equivalent legs have equivalent comma objects over the pairs. -/
theorem exists_isEquivalence_comma_legs {p p' : E ⟶ B} {q q' : F ⟶ B}
    (hp : AreNaturallyEquivalent p p') (hq : AreNaturallyEquivalent q q') :
    ∃ Φ : comma p q ⟶ comma p' q', IsEquivalence Φ ∧
      Φ ≫ comma.toProd p' q' = comma.toProd p q := by
  obtain ⟨α, α₀, α₁, hα⟩ := hp
  obtain ⟨β, β₀, β₁, hβ⟩ := hq
  let πE : comma p q ⟶ E := comma.toProd p q ≫ fst E F
  let πF : comma p q ⟶ F := comma.toProd p q ≫ snd E F
  have := isIso_cls (f := πE ≫ p) (g := πE ≫ p') ((πE ▷ Δ[1]) ≫ α) (by rw [ι₀_comp_assoc, α₀])
    (by rw [ι₁_comp_assoc, α₁]) (isInvertibleTransformation_whiskerRight πE hα)
  obtain ⟨k, k₀, k₁, hk⟩ := exists_cls_eq
    (inv (cls (f := πE ≫ p) (g := πE ≫ p') ((πE ▷ Δ[1]) ≫ α) _
        _) ≫
      (cls (g := πF ≫ q) (commaCylinder (𝟙 (comma p q))) (by simp [ι₀_commaCylinder, πE])
        (by simp [ι₁_commaCylinder, πF]) ≫
      cls (g := πF ≫ q') ((πF ▷ Δ[1]) ≫ β) (by rw [ι₀_comp_assoc, β₀])
        (by rw [ι₁_comp_assoc, β₁])))
  rw [IsIso.eq_inv_comp] at hk
  obtain ⟨Φ, hΦc, hΦ⟩ := exists_commaCylinder_eq (p := p') (q := q') (comma.toProd p q) k
    (by rw [k₀, Category.assoc]) (by rw [k₁, Category.assoc])
  exact ⟨Φ, isEquivalence_of_cls (α₀ := α₀) (α₁ := α₁) (β₀ := β₀) (β₁ := β₁) hα hβ Φ hΦ
    (by rw [hΦc]; exact isSquare_of_cls_eq hk), hΦ⟩

variable [Quasicategory B']

/-- Composition with two maps inverse to each other up to natural equivalence is an equivalence
of comma objects. -/
theorem isEquivalence_of_commaCylinder_eq_comp (p : E ⟶ B) (q : F ⟶ B) {p' : E ⟶ B}
    {q' : F ⟶ B}
    {J : B ⟶ B} (hp : p' = p ≫ J) (hq : q' = q ≫ J) {η : B ⊗ Δ[1] ⟶ B}
    (η₀ : ι₀ ≫ η = 𝟙 B) (η₁ : ι₁ ≫ η = J) (hη : IsInvertibleTransformation η)
    (Φ : comma p q ⟶ comma p' q')
    (hΦc : commaCylinder Φ = commaCylinder (𝟙 _) ≫ J)
    (hΦ : Φ ≫ comma.toProd _ _ = comma.toProd p q) : IsEquivalence Φ := by
  subst hp hq
  refine isEquivalence_of_cls (α := (p ▷ Δ[1]) ≫ η) (β := (q ▷ Δ[1]) ≫ η)
    (α₀ := by rw [ι₀_comp_assoc, η₀, Category.comp_id]) (α₁ := by rw [ι₁_comp_assoc, η₁])
    (β₀ := by rw [ι₀_comp_assoc, η₀, Category.comp_id]) (β₁ := by rw [ι₁_comp_assoc, η₁])
    (isInvertibleTransformation_whiskerRight p hη) (isInvertibleTransformation_whiskerRight q hη)
    Φ hΦ ?_
  have n := cls_whisker_natural η η₀ η₁ (commaCylinder (𝟙 (comma p q)))
    (f := (comma.toProd p q ≫ fst E F) ≫ p) (f' := (comma.toProd p q ≫ snd E F) ≫ q)
    (by simp [ι₀_commaCylinder]) (by simp [ι₁_commaCylinder])
  simp only [Category.comp_id, comp_whiskerRight, Category.assoc, hΦc] at n ⊢
  exact isSquare_of_cls_eq n.symm

omit [Quasicategory B] [Quasicategory B'] in
/-- An equivalence of the target gives an equivalence of comma objects over the pairs. -/
theorem exists_isEquivalence_comma_postcomp {e : B ⟶ B'} (he : IsEquivalence e) (p : E ⟶ B)
    (q : F ⟶ B) : ∃ Φ : comma p q ⟶ comma (p ≫ e) (q ≫ e), IsEquivalence Φ ∧
      Φ ≫ comma.toProd _ _ = comma.toProd p q := by
  obtain ⟨_, _, g, ⟨η, η₀, η₁, hη⟩, hε⟩ := he
  obtain ⟨ε, ε₀, ε₁, hε'⟩ := hε.symm
  obtain ⟨Φ, hΦc, hΦ⟩ := exists_commaCylinder_eq (p := p ≫ e) (q := q ≫ e) (comma.toProd p q)
    (commaCylinder (𝟙 (comma p q)) ≫ e) (by simp [← Category.assoc, ι₀_commaCylinder])
    (by simp [← Category.assoc, ι₁_commaCylinder])
  obtain ⟨Γ, hΓc, hΓ⟩ := exists_commaCylinder_eq (p := (p ≫ e) ≫ g) (q := (q ≫ e) ≫ g)
    (comma.toProd (p ≫ e) (q ≫ e)) (commaCylinder (𝟙 _) ≫ g)
    (by simp [← Category.assoc, ι₀_commaCylinder]) (by simp [← Category.assoc, ι₁_commaCylinder])
  obtain ⟨Φ', hΦc', hΦ'⟩ := exists_commaCylinder_eq (p := ((p ≫ e) ≫ g) ≫ e)
    (q := ((q ≫ e) ≫ g) ≫ e) (comma.toProd ((p ≫ e) ≫ g) ((q ≫ e) ≫ g))
    (commaCylinder (𝟙 _) ≫ e) (by simp [← Category.assoc, ι₀_commaCylinder])
    (by simp [← Category.assoc, ι₁_commaCylinder])
  have h₁ : IsEquivalence (Φ ≫ Γ) :=
    isEquivalence_of_commaCylinder_eq_comp p q (Category.assoc _ _ _) (Category.assoc _ _ _) η₀ η₁
      hη _ (by rw [commaCylinder_comp, hΓc, ← Category.assoc, ← commaCylinder_comp,
        Category.comp_id, hΦc, Category.assoc]) (by rw [Category.assoc, hΓ, hΦ])
  have h₂ : IsEquivalence (Γ ≫ Φ') :=
    isEquivalence_of_commaCylinder_eq_comp (p ≫ e) (q ≫ e) (Category.assoc _ _ _)
      (Category.assoc _ _ _) ε₀ ε₁ hε' _ (by rw [commaCylinder_comp, hΦc', ← Category.assoc,
        ← commaCylinder_comp, Category.comp_id, hΓc, Category.assoc])
      (by rw [Category.assoc, hΦ', hΓ])
  exact ⟨Φ, (h₁.of_two_out_of_six h₂).of_comp_right h₁, hΦ⟩

end FieldTheoryResults.DefectTriple

end
