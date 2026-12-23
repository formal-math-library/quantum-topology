/-
Spiders: the classes of the spheres with one or no incoming circle and several outgoing circles.
-/
import Canon.Lemmas.Bordism.GeometricSplit
import Canon.Lemmas.Bordism.CircleLaws

/-!
# Spiders in the bordism category

In the monoidal category of closed oriented one-manifolds and classes of oriented surfaces, the
iterated reversed pair of pants `BordismB.coprodIter k : S¹ ⟶ (S¹)^{⊗(k+1)}` is the class of a
sphere with one incoming and `k + 1` outgoing circles, and the *spider*
`BordismB.spider k : ∅ ⟶ (S¹)^{⊗(k+1)}` is the class of a sphere with `k + 1` outgoing circles.
This file proves the rules for computing with spiders that follow from the laws of the pair of
pants.

## Main results

* `BordismB.spider_comp_gen`, `BordismB.spider_comp_hom_of_isGeometric`: a spider does not change
  when its legs are exchanged, or relabelled by an orientation-preserving diffeomorphism.
* `BordismB.spider_zero_comp_cap`, `BordismB.spider_succ_comp_cap`: closing the first leg by a
  reversed disc gives a closed sphere, or the spider with one leg less.
* `BordismB.whiskerLeft_spider_comp_pants`: a pair of pants on a circle and the first leg of a
  spider gives the iterated reversed pair of pants.
* `BordismB.spider_succ_comp_pants`: a pair of pants on the first two legs of a spider gives a
  handle on the first leg of the spider with one leg less.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory

noncomputable section

namespace BordismB

open ClosedOrientedManifold

variable {M N L : ClosedOrientedManifold 1}

/-- The iterated reversed pair of pants on the first circle: the class `S¹ → (S¹)^{⊗(k+1)}` of
a sphere with one incoming and `k + 1` outgoing circles. -/
def coprodIter : (k : ℕ) → (circle ⟶ BraidRep.tensorPow circle (k + 1))
  | 0 => (ρ_ circle).inv
  | k + 1 => coprodIter k ≫ (Hom.mk copants ▷ BraidRep.tensorPow circle k) ≫
      (α_ circle circle (BraidRep.tensorPow circle k)).hom

/-- The spider with `k + 1` legs: the class `∅ → (S¹)^{⊗(k+1)}` of a sphere with `k + 1`
outgoing circles, the disc followed by the iterated reversed pair of pants. -/
def spider (k : ℕ) : 𝟙_ (ClosedOrientedManifold 1) ⟶ BraidRep.tensorPow circle (k + 1) :=
  Hom.mk disc ≫ coprodIter k

/-- The spider with one more leg is the spider followed by the reversed pair of pants on its
first leg. -/
theorem spider_succ (k : ℕ) : spider (k + 1) = spider k ≫
    (Hom.mk copants ▷ BraidRep.tensorPow circle k) ≫
      (α_ circle circle (BraidRep.tensorPow circle k)).hom := by
  unfold spider
  rw [coprodIter]
  exact (Category.assoc _ _ _).symm

/-! ### Exchanging two adjacent legs -/

section Comul

variable {C : Type*} [Category C] [MonoidalCategory C] {X W Y : C}

/-- A morphism that absorbs an endomorphism of the second tensor factor still absorbs it after a
comultiplication has split the first factor. -/
theorem comp_whiskerRight_comp_whiskerLeft_whiskerLeft (Δ : X ⟶ X ⊗ X) (f : W ⟶ X ⊗ Y)
    (g : Y ⟶ Y) (h : f ≫ (X ◁ g) = f) :
    (f ≫ (Δ ▷ Y) ≫ (α_ X X Y).hom) ≫ (X ◁ X ◁ g) = f ≫ (Δ ▷ Y) ≫ (α_ X X Y).hom := by
  simp only [Category.assoc]
  rw [← associator_naturality_right, ← whisker_exchange_assoc, reassoc_of% h]

variable [BraidedCategory C]

/-- A cocommutative comultiplication on the first tensor factor absorbs the braiding of its two
legs. -/
theorem comp_whiskerRight_comp_braidFirst (Δ : X ⟶ X ⊗ X) (hcomm : Δ ≫ (β_ X X).hom = Δ)
    (f : W ⟶ X ⊗ Y) :
    (f ≫ (Δ ▷ Y) ≫ (α_ X X Y).hom) ≫ (BraidRep.braidFirst X Y).hom =
      f ≫ (Δ ▷ Y) ≫ (α_ X X Y).hom := by
  simp only [Category.assoc, BraidRep.braidFirst_hom, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, hcomm]

/-- Splitting the first tensor factor twice by a cocommutative and coassociative
comultiplication absorbs the braiding of the second and the third of the three legs. -/
theorem comp_whiskerRight_comp_whiskerLeft_braidFirst (Δ : X ⟶ X ⊗ X)
    (hcomm : Δ ≫ (β_ X X).hom = Δ)
    (hassoc : Δ ≫ (X ◁ Δ) = Δ ≫ (Δ ▷ X) ≫ (α_ X X X).hom) (f : W ⟶ X ⊗ Y) :
    ((f ≫ (Δ ▷ Y) ≫ (α_ X X Y).hom) ≫ (Δ ▷ (X ⊗ Y)) ≫ (α_ X X (X ⊗ Y)).hom) ≫
        (X ◁ (BraidRep.braidFirst X Y).hom) =
      (f ≫ (Δ ▷ Y) ≫ (α_ X X Y).hom) ≫ (Δ ▷ (X ⊗ Y)) ≫ (α_ X X (X ⊗ Y)).hom := by
  have key : (Δ ▷ Y) ≫ (α_ X X Y).hom ≫ (Δ ▷ (X ⊗ Y)) ≫ (α_ X X (X ⊗ Y)).hom =
      ((Δ ≫ (X ◁ Δ)) ▷ Y) ≫ (BraidRep.reassoc X Y).hom := by
    rw [hassoc]
    simp only [BraidRep.reassoc, Iso.trans_hom, whiskerLeftIso_hom, comp_whiskerRight,
      Category.assoc]
    rw [pentagon, associator_naturality_left_assoc]
  simp only [Category.assoc]
  rw [reassoc_of% key, key, BraidRep.whiskerLeft_braidFirst_hom, Iso.hom_inv_id_assoc,
    ← comp_whiskerRight_assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hcomm]

end Comul

/-- The iterated reversed pair of pants is unchanged by exchanging two adjacent outgoing
circles. -/
theorem coprodIter_comp_gen : ∀ (n : ℕ) (i : Fin n),
    coprodIter n ≫ (BraidRep.gen circle n i).hom = coprodIter n
  | 0, i => i.elim0
  | n + 1, i => by
    have ih := coprodIter_comp_gen n
    induction i using Fin.cases with
    | zero =>
      change coprodIter (n + 1) ≫
        (BraidRep.braidFirst circle (BraidRep.tensorPow circle n)).hom = coprodIter (n + 1)
      exact comp_whiskerRight_comp_braidFirst (Y := BraidRep.tensorPow circle n)
        (Hom.mk copants) mk_copants_comp_braiding_hom (coprodIter n)
    | succ j =>
      cases n with
      | zero => exact j.elim0
      | succ m =>
        induction j using Fin.cases with
        | zero =>
          change coprodIter (m + 1 + 1) ≫
            (circle ◁ (BraidRep.braidFirst circle (BraidRep.tensorPow circle m)).hom) =
              coprodIter (m + 1 + 1)
          exact comp_whiskerRight_comp_whiskerLeft_braidFirst
            (Y := BraidRep.tensorPow circle m) (Hom.mk copants) mk_copants_comp_braiding_hom
            mk_copants_comp_whiskerLeft_mk_copants (coprodIter m)
        | succ j =>
          change coprodIter (m + 1 + 1) ≫ (circle ◁ circle ◁ (BraidRep.gen circle m j).hom) =
            coprodIter (m + 1 + 1)
          exact comp_whiskerRight_comp_whiskerLeft_whiskerLeft
            (Y := BraidRep.tensorPow circle (m + 1)) (Hom.mk copants) (coprodIter (m + 1))
            (BraidRep.gen circle m j).hom (ih j.succ)

/-- The spider is unchanged by exchanging two adjacent legs. -/
theorem spider_comp_gen (n : ℕ) (i : Fin n) :
    spider n ≫ (BraidRep.gen circle n i).hom = spider n := by
  rw [spider, Category.assoc, coprodIter_comp_gen]

/-! ### Invariance under diffeomorphisms of the legs -/

/-- The spider is fixed by every automorphism of its legs in the subgroup generated by the
exchanges of two adjacent legs. -/
theorem spider_comp_hom_of_mem_closure (n : ℕ) {g : Aut (BraidRep.tensorPow circle (n + 1))}
    (hg : g ∈ Subgroup.closure (Set.range (BraidRep.gen circle n))) :
    spider n ≫ g.hom = spider n := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact spider_comp_gen n i
  | one => exact Category.comp_id _
  | mul x y _ _ ihx ihy =>
    change spider n ≫ y.hom ≫ x.hom = spider n
    rw [← Category.assoc, ihy, ihx]
  | inv x _ ih =>
    exact (Iso.comp_inv_eq (show BraidRep.tensorPow circle (n + 1) ≅
      BraidRep.tensorPow circle (n + 1) from x)).2 ih.symm

/-- The disjoint union of a circle with a product of exchanges of adjacent circles is a product
of exchanges of adjacent circles. -/
theorem whiskerLeftIso_mem_closure {n : ℕ} {g : Aut (BraidRep.tensorPow circle (n + 1))}
    (hg : g ∈ Subgroup.closure (Set.range (BraidRep.gen circle n))) :
    (show Aut (BraidRep.tensorPow circle (n + 1 + 1)) from whiskerLeftIso circle g) ∈
      Subgroup.closure (Set.range (BraidRep.gen circle (n + 1))) := by
  let wl : Aut (BraidRep.tensorPow circle (n + 1)) →*
      Aut (BraidRep.tensorPow circle (n + 1 + 1)) :=
    { toFun := fun g => whiskerLeftIso circle g
      map_one' := Iso.ext (MonoidalCategory.whiskerLeft_id circle _)
      map_mul' := fun g g' => Iso.ext (MonoidalCategory.whiskerLeft_comp circle g'.hom g.hom) }
  have hle : Subgroup.closure (Set.range (BraidRep.gen circle n)) ≤
      (Subgroup.closure (Set.range (BraidRep.gen circle (n + 1)))).comap wl := by
    rw [Subgroup.closure_le]
    rintro _ ⟨j, rfl⟩
    exact Subgroup.subset_closure ⟨j.succ, rfl⟩
  exact hle hg

/-- The automorphisms attached to diffeomorphisms compose: if two of them lie in a subgroup, so
does the one attached to the composite. -/
theorem isoOfDiffeo_trans_mem {X : ClosedOrientedManifold 1} (H : Subgroup (Aut X))
    {d e : X.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ X.carrier} {hd : X.orientation.Preserves X.orientation d}
    {he : X.orientation.Preserves X.orientation e}
    (h1 : (show Aut X from isoOfDiffeo d hd) ∈ H) (h2 : (show Aut X from isoOfDiffeo e he) ∈ H) :
    (show Aut X from isoOfDiffeo (d.trans e) (preserves_trans hd he)) ∈ H := by
  have e1 : (show Aut X from isoOfDiffeo (d.trans e) (preserves_trans hd he)) =
      (show Aut X from isoOfDiffeo e he) * (show Aut X from isoOfDiffeo d hd) :=
    Iso.ext (Hom.ofDiffeo_comp_ofDiffeo d hd e he).symm
  rw [e1]
  exact mul_mem h2 h1

/-- Moving a component to the front.  For every point `p` of the union of `l + 1` circles there
is a diffeomorphism of this union whose class is a product of exchanges of adjacent circles
and whose inverse carries `p` into the first circle. -/
theorem exists_diffeomorph_symm_mem_range_inl_mem_closure (l : ℕ)
    (p : (BraidRep.tensorPow circle (l + 1)).carrier) :
    ∃ (π : (BraidRep.tensorPow circle (l + 1)).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯
        (BraidRep.tensorPow circle (l + 1)).carrier)
      (hπ : (BraidRep.tensorPow circle (l + 1)).orientation.Preserves
        (BraidRep.tensorPow circle (l + 1)).orientation π),
      (∃ x : circle.carrier, π.symm p = (Sum.inl x :
        circle.carrier ⊕ (BraidRep.tensorPow circle l).carrier)) ∧
      (show Aut (BraidRep.tensorPow circle (l + 1)) from isoOfDiffeo π hπ) ∈
        Subgroup.closure (Set.range (BraidRep.gen circle l)) := by
  have hrefl : ∀ k : ℕ, (show Aut (BraidRep.tensorPow circle (k + 1)) from
      isoOfDiffeo (Diffeomorph.refl (𝓡 1) _ ∞) (preserves_refl _)) ∈
      Subgroup.closure (Set.range (BraidRep.gen circle k)) := fun k => by
    have e1 : (show Aut (BraidRep.tensorPow circle (k + 1)) from
        isoOfDiffeo (Diffeomorph.refl (𝓡 1) _ ∞) (preserves_refl _)) = 1 := Iso.ext rfl
    rw [e1]
    exact one_mem _
  induction l with
  | zero =>
    refine ⟨Diffeomorph.refl (𝓡 1) _ ∞, preserves_refl _, ?_, hrefl 0⟩
    rcases p with x | q
    · exact ⟨x, rfl⟩
    · exact isEmptyElim (α := (ClosedOrientedManifold.empty 1).carrier) q
  | succ l ih =>
    rcases p with x | q
    · exact ⟨Diffeomorph.refl (𝓡 1) _ ∞, preserves_refl _, ⟨x, rfl⟩, hrefl (l + 1)⟩
    · obtain ⟨π', hπ', ⟨y, hy⟩, hI⟩ := ih q
      have h1 : (show Aut (BraidRep.tensorPow circle (l + 1 + 1)) from
          isoOfDiffeo (braidFirstDiffeo circle (BraidRep.tensorPow circle l))
            (preserves_braidFirstDiffeo circle (BraidRep.tensorPow circle l))) ∈
          Subgroup.closure (Set.range (BraidRep.gen circle (l + 1))) := by
        have e1 : (show Aut (BraidRep.tensorPow circle (l + 1 + 1)) from
            isoOfDiffeo (braidFirstDiffeo circle (BraidRep.tensorPow circle l))
              (preserves_braidFirstDiffeo circle (BraidRep.tensorPow circle l))) =
            BraidRep.gen circle (l + 1) 0 :=
          Iso.ext (braidFirst_hom_eq circle (BraidRep.tensorPow circle l)).symm
        rw [e1]
        exact Subgroup.subset_closure ⟨0, rfl⟩
      have h2 : (show Aut (BraidRep.tensorPow circle (l + 1 + 1)) from
          isoOfDiffeo (sumCongr (Diffeomorph.refl (𝓡 1) circle.carrier ∞) π')
            (preserves_sumCongr (preserves_refl circle) hπ')) ∈
          Subgroup.closure (Set.range (BraidRep.gen circle (l + 1))) := by
        have e1 : (show Aut (BraidRep.tensorPow circle (l + 1 + 1)) from
            isoOfDiffeo (sumCongr (Diffeomorph.refl (𝓡 1) circle.carrier ∞) π')
              (preserves_sumCongr (preserves_refl circle) hπ')) =
            whiskerLeftIso circle (show Aut (BraidRep.tensorPow circle (l + 1)) from
              isoOfDiffeo π' hπ') :=
          Iso.ext (whiskerLeft_ofDiffeo circle π' hπ').symm
        rw [e1]
        exact whiskerLeftIso_mem_closure hI
      refine ⟨(braidFirstDiffeo circle (BraidRep.tensorPow circle l)).trans
          (sumCongr (Diffeomorph.refl (𝓡 1) circle.carrier ∞) π'),
        preserves_trans (preserves_braidFirstDiffeo circle (BraidRep.tensorPow circle l))
          (preserves_sumCongr (preserves_refl circle) hπ'), ⟨y, ?_⟩, ?_⟩
      · change (braidFirstDiffeo circle (BraidRep.tensorPow circle l)).symm
          (Sum.inr (π'.symm q)) = _
        rw [hy]
        exact braidFirstDiffeo_symm_inr_inl circle (BraidRep.tensorPow circle l) y
      · exact isoOfDiffeo_trans_mem _ h1 h2

/-- A diffeomorphism of unions of circles which carries a point of the first circle into the
first circle has the class of the disjoint union of the circle with a diffeomorphism of the
remaining unions. -/
theorem exists_ofDiffeo_eq_whiskerLeft {k l : ℕ}
    (d : (circle.sum (BraidRep.tensorPow circle k)).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯
      (circle.sum (BraidRep.tensorPow circle l)).carrier)
    (hd : (circle.sum (BraidRep.tensorPow circle k)).orientation.Preserves
      (circle.sum (BraidRep.tensorPow circle l)).orientation d)
    {x₀ : circle.carrier} (h₀ : d (Sum.inl x₀) ∈ Set.range
      (Sum.inl : circle.carrier → circle.carrier ⊕ (BraidRep.tensorPow circle l).carrier)) :
    ∃ (f₂ : (BraidRep.tensorPow circle k).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯
        (BraidRep.tensorPow circle l).carrier)
      (hf₂ : (BraidRep.tensorPow circle k).orientation.Preserves
        (BraidRep.tensorPow circle l).orientation f₂),
      (Hom.ofDiffeo d hd : BraidRep.tensorPow circle (k + 1) ⟶ BraidRep.tensorPow circle (l + 1)) =
        circle ◁ (Hom.ofDiffeo f₂ hf₂ :
          BraidRep.tensorPow circle k ⟶ BraidRep.tensorPow circle l) := by
  have : ConnectedSpace circle.carrier := inferInstanceAs (ConnectedSpace Circle)
  obtain ⟨f₁, f₂, hf₁, hf₂, rfl⟩ := exists_sumCongr_of_mem_range_inl d hd h₀
  refine ⟨f₂, hf₂, Eq.symm ?_⟩
  refine Eq.trans ?_ (Hom.ofDiffeo_tensor_ofDiffeo f₁ hf₁ f₂ hf₂)
  exact congrArg (fun φ => Hom.tensor φ (Hom.ofDiffeo f₂ hf₂)) (Hom.ofDiffeo_circle f₁ hf₁).symm

/-- The class of every orientation-preserving diffeomorphism of a union of circles is a product
of exchanges of adjacent circles. -/
theorem isoOfDiffeo_mem_closure : ∀ (n : ℕ)
    (d : (BraidRep.tensorPow circle (n + 1)).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯
      (BraidRep.tensorPow circle (n + 1)).carrier)
    (hd : (BraidRep.tensorPow circle (n + 1)).orientation.Preserves
      (BraidRep.tensorPow circle (n + 1)).orientation d),
    (show Aut (BraidRep.tensorPow circle (n + 1)) from isoOfDiffeo d hd) ∈
      Subgroup.closure (Set.range (BraidRep.gen circle n)) := by
  intro n
  induction n with
  | zero =>
    intro d hd
    have h₀ : d (Sum.inl (1 : Circle)) ∈ Set.range
        (Sum.inl : circle.carrier → circle.carrier ⊕ (BraidRep.tensorPow circle 0).carrier) := by
      rcases d (Sum.inl (1 : Circle)) with x | q
      · exact ⟨x, rfl⟩
      · exact isEmptyElim (α := (ClosedOrientedManifold.empty 1).carrier) q
    obtain ⟨f₂, hf₂, e⟩ := exists_ofDiffeo_eq_whiskerLeft d hd (x₀ := (1 : Circle)) h₀
    have e2 : Hom.ofDiffeo f₂ hf₂ = 𝟙 (BraidRep.tensorPow circle 0) :=
      Hom.ofDiffeo_congr hf₂ (preserves_refl _)
        fun x => isEmptyElim (α := (ClosedOrientedManifold.empty 1).carrier) x
    have e1 : (show Aut (BraidRep.tensorPow circle (0 + 1)) from isoOfDiffeo d hd) = 1 := by
      refine Iso.ext (e.trans ?_)
      rw [e2]
      exact MonoidalCategory.whiskerLeft_id circle _
    rw [e1]
    exact one_mem _
  | succ n ih =>
    intro d hd
    obtain ⟨π, hπ, ⟨x, hx⟩, hI⟩ :=
      exists_diffeomorph_symm_mem_range_inl_mem_closure (n + 1) (d (Sum.inl (1 : Circle)))
    have hd' : (BraidRep.tensorPow circle (n + 1 + 1)).orientation.Preserves
        (BraidRep.tensorPow circle (n + 1 + 1)).orientation (d.trans π.symm) :=
      preserves_trans hd (preserves_symm π hπ)
    obtain ⟨f₂, hf₂, e⟩ := exists_ofDiffeo_eq_whiskerLeft (d.trans π.symm) hd'
      (x₀ := (1 : Circle)) ⟨x, hx.symm⟩
    have h1 : (show Aut (BraidRep.tensorPow circle (n + 1 + 1)) from
        isoOfDiffeo (d.trans π.symm) hd') ∈
        Subgroup.closure (Set.range (BraidRep.gen circle (n + 1))) := by
      have e1 : (show Aut (BraidRep.tensorPow circle (n + 1 + 1)) from
          isoOfDiffeo (d.trans π.symm) hd') =
          whiskerLeftIso circle (show Aut (BraidRep.tensorPow circle (n + 1)) from
            isoOfDiffeo f₂ hf₂) := Iso.ext e
      rw [e1]
      exact whiskerLeftIso_mem_closure (ih f₂ hf₂)
    have e3 : (show Aut (BraidRep.tensorPow circle (n + 1 + 1)) from isoOfDiffeo d hd) =
        (show Aut (BraidRep.tensorPow circle (n + 1 + 1)) from
          isoOfDiffeo ((d.trans π.symm).trans π) (preserves_trans hd' hπ)) :=
      Iso.ext (Hom.ofDiffeo_congr hd _ fun y => (π.apply_symm_apply (d y)).symm)
    rw [e3]
    exact isoOfDiffeo_trans_mem _ h1 hI

/-- A spider is unchanged by relabelling its legs along an orientation-preserving diffeomorphism
of the union of its outgoing circles. -/
theorem spider_comp_hom_of_isGeometric (n : ℕ)
    {π : BraidRep.tensorPow circle (n + 1) ≅ BraidRep.tensorPow circle (n + 1)}
    (hπ : IsGeometric π) : spider n ≫ π.hom = spider n := by
  obtain ⟨d, hd, rfl⟩ := hπ
  exact spider_comp_hom_of_mem_closure n (isoOfDiffeo_mem_closure n d hd)

/-! ### Cap, pants and handle on the first leg -/

/-- Splitting the first circle of a class `A → S¹ ⊔ X` by the reversed pair of pants and capping
off the new first circle changes nothing, up to the left unitor. -/
theorem comp_mk_copants_comp_mk_cap {A X : ClosedOrientedManifold 1} (s : A ⟶ circle ⊗ X) :
    (s ≫ ((Hom.mk copants : circle ⟶ circle ⊗ circle) ▷ X) ≫ (α_ circle circle X).hom) ≫
      ((Hom.mk cap : circle ⟶ 𝟙_ (ClosedOrientedManifold 1)) ▷ (circle ⊗ X)) =
      s ≫ (λ_ (circle ⊗ X)).inv := by
  have key : ((Hom.mk copants : circle ⟶ circle ⊗ circle) ▷ X) ≫ (α_ circle circle X).hom ≫
      ((Hom.mk cap : circle ⟶ 𝟙_ (ClosedOrientedManifold 1)) ▷ (circle ⊗ X)) =
      (λ_ (circle ⊗ X)).inv := by
    rw [← associator_naturality_left, ← Category.assoc, ← comp_whiskerRight,
      mk_copants_comp_mk_cap_whiskerRight]
    monoidal
  rw [Category.assoc, Category.assoc, key]

/-- If the pair of pants absorbs a class `c : S¹ → S¹ ⊔ X` on its second leg, it also absorbs
`c` followed by the reversed pair of pants on the first circle: this is the Frobenius relation
between the pair of pants and its reverse. -/
theorem whiskerLeft_comp_mk_copants_comp_mk_pants {X : ClosedOrientedManifold 1}
    (c : circle ⟶ circle ⊗ X)
    (h : (circle ◁ c) ≫ (α_ circle circle X).inv ≫
      ((Hom.mk pants : circle ⊗ circle ⟶ circle) ▷ X) = Hom.mk pants ≫ c) :
    (circle ◁ (c ≫ ((Hom.mk copants : circle ⟶ circle ⊗ circle) ▷ X) ≫
        (α_ circle circle X).hom)) ≫ (α_ circle circle (circle ⊗ X)).inv ≫
      ((Hom.mk pants : circle ⊗ circle ⟶ circle) ▷ (circle ⊗ X)) =
      Hom.mk pants ≫ c ≫ ((Hom.mk copants : circle ⟶ circle ⊗ circle) ▷ X) ≫
        (α_ circle circle X).hom := by
  have gen : ∀ (P : circle ⊗ circle ⟶ circle) (D : circle ⟶ circle ⊗ circle),
      (circle ◁ (D ▷ X)) ≫ (circle ◁ (α_ circle circle X).hom) ≫
        (α_ circle circle (circle ⊗ X)).inv ≫ (P ▷ (circle ⊗ X)) =
      (α_ circle circle X).inv ≫
        (((circle ◁ D) ≫ (α_ circle circle circle).inv ≫ (P ▷ circle)) ▷ X) ≫
        (α_ circle circle X).hom := by
    intro P D
    monoidal
  have key : (circle ◁ ((Hom.mk copants : circle ⟶ circle ⊗ circle) ▷ X)) ≫
      (circle ◁ (α_ circle circle X).hom) ≫ (α_ circle circle (circle ⊗ X)).inv ≫
        ((Hom.mk pants : circle ⊗ circle ⟶ circle) ▷ (circle ⊗ X)) =
      (α_ circle circle X).inv ≫
        (((Hom.mk pants : circle ⊗ circle ⟶ circle) ≫
          (Hom.mk copants : circle ⟶ circle ⊗ circle)) ▷ X) ≫ (α_ circle circle X).hom := by
    rw [mk_pants_comp_mk_copants]
    exact gen _ _
  calc (circle ◁ (c ≫ ((Hom.mk copants : circle ⟶ circle ⊗ circle) ▷ X) ≫
          (α_ circle circle X).hom)) ≫ (α_ circle circle (circle ⊗ X)).inv ≫
        ((Hom.mk pants : circle ⊗ circle ⟶ circle) ▷ (circle ⊗ X))
      = (circle ◁ c) ≫ (circle ◁ ((Hom.mk copants : circle ⟶ circle ⊗ circle) ▷ X)) ≫
          (circle ◁ (α_ circle circle X).hom) ≫ (α_ circle circle (circle ⊗ X)).inv ≫
            ((Hom.mk pants : circle ⊗ circle ⟶ circle) ▷ (circle ⊗ X)) := by
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = ((circle ◁ c) ≫ (α_ circle circle X).inv ≫
          ((Hom.mk pants : circle ⊗ circle ⟶ circle) ▷ X)) ≫
          ((Hom.mk copants : circle ⟶ circle ⊗ circle) ▷ X) ≫ (α_ circle circle X).hom := by
        rw [key, comp_whiskerRight]
        simp only [Category.assoc]
    _ = Hom.mk pants ≫ c ≫ ((Hom.mk copants : circle ⟶ circle ⊗ circle) ▷ X) ≫
          (α_ circle circle X).hom := by
        rw [h, Category.assoc]

/-- Splitting the first circle of a class `A → S¹ ⊔ X` by the reversed pair of pants and merging
the two new circles again amounts to the handle, the reversed pair of pants followed by the pair
of pants, on the first circle. -/
theorem comp_mk_copants_comp_mk_pants {A X : ClosedOrientedManifold 1} (s : A ⟶ circle ⊗ X) :
    (s ≫ ((Hom.mk copants : circle ⟶ circle ⊗ circle) ▷ X) ≫ (α_ circle circle X).hom) ≫
      (α_ circle circle X).inv ≫ ((Hom.mk pants : circle ⊗ circle ⟶ circle) ▷ X) =
      s ≫ (((Hom.mk copants : circle ⟶ circle ⊗ circle) ≫
        (Hom.mk pants : circle ⊗ circle ⟶ circle)) ▷ X) := by
  rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, comp_whiskerRight]

/-- The disc is a unit on the second leg of the pair of pants: a class starting at the circle
is unchanged when the disc is merged into it first. -/
theorem rightUnitor_inv_comp_whiskerLeft_mk_disc_comp_mk_pants {Y : ClosedOrientedManifold 1}
    (c : circle ⟶ Y) :
    (ρ_ circle).inv ≫ (circle ◁ (Hom.mk disc : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle)) ≫
      (Hom.mk pants : circle ⊗ circle ⟶ circle) ≫ c = c := by
  rw [← Category.assoc (circle ◁ _), whiskerLeft_mk_disc_comp_mk_pants, Iso.inv_hom_id_assoc]

/-- The one-legged spider with its leg capped off is the sphere, the disc followed by the
reversed disc, up to the unitor of the empty manifold. -/
theorem spider_zero_comp_cap :
    spider 0 ≫ (Hom.mk cap ▷ BraidRep.tensorPow circle 0) =
      ((Hom.mk disc : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle) ≫
        (Hom.mk cap : circle ⟶ 𝟙_ (ClosedOrientedManifold 1))) ≫
          (ρ_ (𝟙_ (ClosedOrientedManifold 1))).inv := by
  have h : (ρ_ circle).inv ≫ ((Hom.mk cap : circle ⟶ 𝟙_ (ClosedOrientedManifold 1)) ▷
      𝟙_ (ClosedOrientedManifold 1)) =
      (Hom.mk cap : circle ⟶ 𝟙_ (ClosedOrientedManifold 1)) ≫
        (ρ_ (𝟙_ (ClosedOrientedManifold 1))).inv :=
    (rightUnitor_inv_naturality _).symm
  rw [Category.assoc, ← h]
  exact Category.assoc _ _ _

/-- Capping off the first leg of the spider with `k + 2` legs gives the spider with `k + 1`
legs, up to the left unitor. -/
theorem spider_succ_comp_cap (k : ℕ) :
    spider (k + 1) ≫ (Hom.mk cap ▷ BraidRep.tensorPow circle (k + 1)) =
      spider k ≫ (λ_ (BraidRep.tensorPow circle (k + 1))).inv := by
  rw [spider_succ]
  exact comp_mk_copants_comp_mk_cap (X := BraidRep.tensorPow circle k) (spider k)

/-- The pair of pants absorbs the iterated reversed pair of pants on its second leg: splitting
the second incoming circle and then merging equals merging and then splitting. -/
theorem whiskerLeft_coprodIter_comp_pants (k : ℕ) :
    (circle ◁ coprodIter k) ≫ (α_ circle circle (BraidRep.tensorPow circle k)).inv ≫
      (Hom.mk pants ▷ BraidRep.tensorPow circle k) = Hom.mk pants ≫ coprodIter k := by
  induction k with
  | zero =>
    have h : (circle ◁ (ρ_ circle).inv) ≫
        (α_ circle circle (𝟙_ (ClosedOrientedManifold 1))).inv = (ρ_ (circle ⊗ circle)).inv := by
      monoidal
    have h' : (ρ_ (circle ⊗ circle)).inv ≫ ((Hom.mk pants : circle ⊗ circle ⟶ circle) ▷
        𝟙_ (ClosedOrientedManifold 1)) = Hom.mk pants ≫ (ρ_ circle).inv :=
      (rightUnitor_inv_naturality _).symm
    show (circle ◁ (ρ_ circle).inv) ≫ (α_ circle circle (𝟙_ (ClosedOrientedManifold 1))).inv ≫
      ((Hom.mk pants : circle ⊗ circle ⟶ circle) ▷ 𝟙_ (ClosedOrientedManifold 1)) =
      Hom.mk pants ≫ (ρ_ circle).inv
    rw [← Category.assoc, h, h']
  | succ k ih =>
    exact whiskerLeft_comp_mk_copants_comp_mk_pants (X := BraidRep.tensorPow circle k)
      (coprodIter k) ih

/-- Feeding the spider with `k + 1` legs into the second leg of the pair of pants gives the
iterated reversed pair of pants. -/
theorem whiskerLeft_spider_comp_pants (k : ℕ) :
    (ρ_ circle).inv ≫ (circle ◁ spider k) ≫ (α_ circle circle (BraidRep.tensorPow circle k)).inv ≫
      (Hom.mk pants ▷ BraidRep.tensorPow circle k) = coprodIter k := by
  have h : (circle ◁ spider k) ≫ (α_ circle circle (BraidRep.tensorPow circle k)).inv ≫
      (Hom.mk pants ▷ BraidRep.tensorPow circle k) =
      (circle ◁ (Hom.mk disc : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle)) ≫
        (Hom.mk pants : circle ⊗ circle ⟶ circle) ≫ coprodIter k := by
    rw [spider, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      whiskerLeft_coprodIter_comp_pants]
    rfl
  exact (congrArg ((ρ_ circle).inv ≫ ·) h).trans
    (rightUnitor_inv_comp_whiskerLeft_mk_disc_comp_mk_pants (coprodIter k))

/-- Merging the first two legs of the spider with `k + 2` legs gives the spider with `k + 1`
legs followed, on its first leg, by the handle: the reversed pair of pants and then the pair of
pants. -/
theorem spider_succ_comp_pants (k : ℕ) :
    spider (k + 1) ≫ (α_ circle circle (BraidRep.tensorPow circle k)).inv ≫
      (Hom.mk pants ▷ BraidRep.tensorPow circle k) =
      spider k ≫ (((Hom.mk copants : circle ⟶ circle ⊗ circle) ≫
        (Hom.mk pants : circle ⊗ circle ⟶ circle) : circle ⟶ circle) ▷
          BraidRep.tensorPow circle k) := by
  rw [spider_succ]
  exact comp_mk_copants_comp_mk_pants (X := BraidRep.tensorPow circle k) (spider k)

end BordismB
