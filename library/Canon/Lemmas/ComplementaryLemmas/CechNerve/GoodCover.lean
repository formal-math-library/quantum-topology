import Canon.Lemmas.HigherCat.CartesianGoodCover
import Canon.Lemmas.Manifold.CartesianBoxCover
import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks

/-!
# Fibre products of members of a good open cover

In the category of cartesian spaces, finitely many members of a good open cover have a fibre product
over the covered space exactly if they have a common point. The line, covered by itself and by two
disjoint intervals, is an example of a good open cover some of whose members have none.

## Main results

* `ComplementaryLemmas.CechNerve.hasWidePullback_iff_nonempty`
* `ComplementaryLemmas.CechNerve.exists_goodOpenCover_disjoint`
-/

open CategoryTheory Limits CartesianSpace
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.CechNerve

variable {A : CartesianSpace} {R : Presieve A} {k : ℕ} {B : Fin (k + 1) → CartesianSpace}
  (φ : ∀ i, B i ⟶ A)

/-- Finitely many members of a good open cover have a fibre product in the category of cartesian
spaces exactly if they have a common point. -/
theorem hasWidePullback_iff_nonempty (hR : R ∈ goodOpenCover.coverings A) (hφ : ∀ i, R (φ i)) :
    HasWidePullback A B φ ↔ (⋂ i, Set.range (φ i)).Nonempty := by
  constructor
  · intro h
    obtain ⟨x⟩ := nonempty_carrier_cartesianSpace (widePullback A B φ)
    refine ⟨WidePullback.base φ x, Set.mem_iInter.2 fun i => ⟨WidePullback.π φ i x, ?_⟩⟩
    exact DFunLike.congr_fun (WidePullback.π_arrow φ i) x
  · intro h
    obtain ⟨hemb, -, hgood⟩ := hR
    obtain ⟨ψ, hψ, hψ', hr⟩ := (hgood k B φ hφ).resolve_left h.ne_empty
    let f : euclideanSpace A.dim ⟶ A := ⟨fun v => ψ v.1, hψ'.contMDiff.comp contMDiff_subtype_val⟩
    have hf : Topology.IsOpenEmbedding f :=
      hψ.comp (⊤ : TopologicalSpace.Opens _).isOpenEmbedding'
    have hf' : IsLocalDiffeomorph (𝓡 A.dim) (𝓡 A.dim) ∞ f := fun v =>
      ((topDiffeomorph A.dim).isLocalDiffeomorph v).comp (hg := hψ' v.1)
    have hfr : Set.range f = ⋂ i, Set.range (φ i) := by
      rw [← hr]
      exact Set.ext fun x => ⟨fun ⟨v, hv⟩ => ⟨v.1, hv⟩, fun ⟨v, hv⟩ => ⟨⟨v, trivial⟩, hv⟩⟩
    choose g hg using fun i => exists_lift_of_range_subset (φ i) (hemb _ (hφ i)).1
      (hemb _ (hφ i)).2 f (hfr.trans_subset (Set.iInter_subset _ i))
    refine ⟨⟨⟨WidePullbackShape.mkCone f g hg, ?_⟩⟩⟩
    have hlift (s : Cone (WidePullbackShape.wideCospan A B φ)) :
        ∃ l : s.pt ⟶ euclideanSpace A.dim, l ≫ f = s.π.app none := by
      refine exists_lift_of_range_subset f hf hf' _ ?_
      rintro _ ⟨x, rfl⟩
      rw [hfr]
      refine Set.mem_iInter.2 fun i => ⟨s.π.app (some i) x, ?_⟩
      exact DFunLike.congr_fun (s.w (WidePullbackShape.Hom.term i)) x
    choose l hl using hlift
    have hinj {X : CartesianSpace} {a b : X ⟶ euclideanSpace A.dim} (h : a ≫ f = b ≫ f) : a = b :=
      ContMDiffMap.ext fun x => hf.injective (DFunLike.congr_fun h x)
    have hinj' (i : Fin (k + 1)) {X : CartesianSpace} {a b : X ⟶ B i} (h : a ≫ φ i = b ≫ φ i) :
        a = b :=
      ContMDiffMap.ext fun x => (hemb _ (hφ i)).1.injective (DFunLike.congr_fun h x)
    exact
      { lift := l
        fac := fun s j => by
          cases j with
          | none => exact hl s
          | some i =>
            refine hinj' i ?_
            change (l s ≫ g i) ≫ φ i = s.π.app (some i) ≫ φ i
            rw [Category.assoc, hg, hl]
            exact (s.w (WidePullbackShape.Hom.term i)).symm
        uniq := fun s m hm => hinj ((hm none).trans (hl s).symm) }

/-- The line, covered by itself and by two disjoint intervals: a good open cover with two members that
have no common point. -/
theorem exists_goodOpenCover_disjoint :
    ∃ (A : CartesianSpace) (R : Presieve A), R ∈ goodOpenCover.coverings A ∧
      ∃ (B : Fin 2 → CartesianSpace) (φ : ∀ i, B i ⟶ A), (∀ i, R (φ i)) ∧
        ¬ (⋂ i, Set.range (φ i)).Nonempty := by
  let A : CartesianSpace := euclideanSpace 1
  -- an open embedding of a copy of the line has as its image the image of an embedding of `ℝ`
  have himage {B : CartesianSpace} (f : B ⟶ A) (d : Diffeomorph (𝓡 B.dim) (𝓡 1) B.carrier
      (EuclideanSpace ℝ (Fin 1)) ∞) (h : Topology.IsOpenEmbedding f)
      (h' : IsLocalDiffeomorph (𝓡 B.dim) (𝓡 1) ∞ f) :
      ∃ ψ : EuclideanSpace ℝ (Fin 1) → A.carrier, Topology.IsOpenEmbedding ψ ∧
        IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ ψ ∧ Set.range ψ = Set.range f :=
    ⟨f ∘ d.symm, h.comp d.symm.toHomeomorph.isOpenEmbedding, fun y =>
      IsLocalDiffeomorphAt.comp (hf := d.symm.isLocalDiffeomorph y) (hg := h' (d.symm y)),
      d.symm.surjective.range_comp f⟩
  obtain ⟨B₁, f₁, ⟨d₁⟩, h₁, h₁', r₁⟩ := BoxCover.exists_box_inclusion A (fun _ => 0) (fun _ => 1)
    (fun _ => one_pos) fun _ _ => trivial
  obtain ⟨B₂, f₂, ⟨d₂⟩, h₂, h₂', r₂⟩ := BoxCover.exists_box_inclusion A (fun _ => 2) (fun _ => 3)
    (fun _ => by norm_num) fun _ _ => trivial
  have hdisj (x : A.carrier) (hx₁ : x ∈ Set.range f₁) (hx₂ : x ∈ Set.range f₂) : False := by
    rw [r₁] at hx₁
    rw [r₂] at hx₂
    have := (hx₁ 0).2
    have := (hx₂ 0).1
    linarith
  have hid : Set.range (𝟙 A : A ⟶ A) = Set.univ := Set.eq_univ_of_forall fun x => ⟨x, rfl⟩
  let R : Presieve A := .singleton (𝟙 A) ⊔ .singleton f₁ ⊔ .singleton f₂
  have hR (P : ∀ B : CartesianSpace, (B ⟶ A) → Prop) (p : P A (𝟙 A)) (p₁ : P B₁ f₁) (p₂ : P B₂ f₂)
      {B : CartesianSpace} {φ : B ⟶ A} (h : R φ) : P B φ := by
    rcases h with (h | h) | h
    · cases h with | mk => exact p
    · cases h with | mk => exact p₁
    · cases h with | mk => exact p₂
  refine ⟨A, R, ⟨fun B φ => hR (fun B φ => Topology.IsOpenEmbedding φ ∧
    IsLocalDiffeomorph (𝓡 B.dim) (𝓡 A.dim) ∞ φ)
      ⟨.id, (Diffeomorph.refl _ _ _).isLocalDiffeomorph⟩ ⟨h₁, h₁'⟩ ⟨h₂, h₂'⟩, fun p => ?_, ?_⟩,
    ![B₁, B₂], fun i => match i with | 0 => f₁ | 1 => f₂, fun i => ?_, ?_⟩
  · exact ⟨A, 𝟙 A, .inl (.inl ⟨⟩), p, rfl⟩
  · intro k B φ hφ
    have hr (i) := hR (fun B φ => Set.range φ = Set.univ ∨ Set.range φ = Set.range f₁ ∨
      Set.range φ = Set.range f₂) (.inl hid) (.inr (.inl rfl)) (.inr (.inr rfl)) (hφ i)
    by_cases c₁ : ∃ i, Set.range (φ i) = Set.range f₁
    · obtain ⟨i, hi⟩ := c₁
      by_cases c₂ : ∃ j, Set.range (φ j) = Set.range f₂
      · obtain ⟨j, hj⟩ := c₂
        exact .inl (Set.eq_empty_of_forall_notMem fun x hx => hdisj x
          (hi ▸ Set.mem_iInter.1 hx i) (hj ▸ Set.mem_iInter.1 hx j))
      · have e : ⋂ i, Set.range (φ i) = Set.range f₁ := by
          refine ((Set.iInter_subset _ i).trans hi.subset).antisymm (Set.subset_iInter fun j => ?_)
          obtain h | h | h := hr j
          exacts [h ▸ Set.subset_univ _, h.ge, absurd ⟨j, h⟩ c₂]
        exact .inr (e ▸ himage f₁ d₁ h₁ h₁')
    · by_cases c₂ : ∃ j, Set.range (φ j) = Set.range f₂
      · obtain ⟨i, hi⟩ := c₂
        have e : ⋂ i, Set.range (φ i) = Set.range f₂ := by
          refine ((Set.iInter_subset _ i).trans hi.subset).antisymm (Set.subset_iInter fun j => ?_)
          obtain h | h | h := hr j
          exacts [h ▸ Set.subset_univ _, absurd ⟨j, h⟩ c₁, h.ge]
        exact .inr (e ▸ himage f₂ d₂ h₂ h₂')
      · have e : ⋂ i, Set.range (φ i) = Set.range (𝟙 A : A ⟶ A) := by
          rw [hid]
          refine Set.iInter_eq_univ.2 fun j => ?_
          obtain h | h | h := hr j
          exacts [h, absurd ⟨j, h⟩ c₁, absurd ⟨j, h⟩ c₂]
        exact .inr (e ▸ himage (𝟙 A) (topDiffeomorph 1) .id
          (Diffeomorph.refl _ _ _).isLocalDiffeomorph)
  · fin_cases i
    exacts [.inl (.inr ⟨⟩), .inr ⟨⟩]
  · rintro ⟨x, hx⟩
    exact hdisj x (Set.mem_iInter.1 hx 0) (Set.mem_iInter.1 hx 1)

end ComplementaryLemmas.CechNerve
