/-
Sections restricted to two disjoint parts at once.
-/
import Canon.Lemmas.InfinityCat.CoCartesianMarkedExtension
import Canon.Lemmas.InfinityCat.SectionKan.Sections
import Canon.Lemmas.FieldTheoryResults.DefectTriple.SectionRestrictionLifts

/-!
# Restriction of sections to two disjoint parts

Sections over the union of two disjoint monomorphisms are pairs of sections.  So restriction of
sections to both at once is an inner fibration along which invertible edges lift (Lurie, *Higher
topos theory*, 2.4.6.5).

## Main results

* `FieldTheoryResults.DefectTriple.innerFibration_restrictPair`.
* `FieldTheoryResults.DefectTriple.exists_invertible_lift_restrictPair`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {P Q K V S : SSet.{u}} {q : V ⟶ S} {v : K ⟶ S} {u₁ : P ⟶ S} {u₂ : Q ⟶ S}
  {C : Set (((ihom K).obj V) _⦋0⦌)} {A : Set (((ihom P).obj V) _⦋0⦌)}
  {B : Set (((ihom Q).obj V) _⦋0⦌)}

/-- A simplicial map into the range of a monomorphism factors through it. -/
theorem exists_fac_mono {X Y Z : SSet.{u}} (i : X ⟶ Y) [Mono i] (g : Z ⟶ Y)
    (h : Subcomplex.range g ≤ Subcomplex.range i) : ∃ g' : Z ⟶ X, g' ≫ i = g := by
  refine ⟨Subcomplex.lift g h ≫ inv (Subcomplex.toRange i), ?_⟩
  rw [Category.assoc, show inv (Subcomplex.toRange i) ≫ i = (Subcomplex.range i).ι by simp,
    Subcomplex.lift_ι]

/-- The inclusion of a part into a union of two. -/
abbrev intoUnion₁ (i : P ⟶ K) (j : Q ⟶ K) :
    P ⟶ ((Subcomplex.range i ⊔ Subcomplex.range j : K.Subcomplex) : SSet.{u}) :=
  Subcomplex.lift i le_sup_left

/-- The inclusion of the other part into a union of two. -/
abbrev intoUnion₂ (i : P ⟶ K) (j : Q ⟶ K) :
    Q ⟶ ((Subcomplex.range i ⊔ Subcomplex.range j : K.Subcomplex) : SSet.{u}) :=
  Subcomplex.lift j le_sup_right

/-- The sections over the union with restrictions satisfying the two conditions. -/
abbrev pairCondition (i : P ⟶ K) (j : Q ⟶ K) (A : Set (((ihom P).obj V) _⦋0⦌))
    (B : Set (((ihom Q).obj V) _⦋0⦌)) :
    Set (((ihom ((Subcomplex.range i ⊔ Subcomplex.range j : K.Subcomplex) : SSet.{u})).obj V)
      _⦋0⦌) :=
  {s | ((pre (intoUnion₁ i j)).app V).app _ s ∈ A ∧ ((pre (intoUnion₂ i j)).app V).app _ s ∈ B}

/-- The map of the sections over the union to pairs of sections. -/
abbrev toSectionPairs (i : P ⟶ K) (j : Q ⟶ K) (h₁ : i ≫ v = u₁) (h₂ : j ≫ v = u₂) :
    (fullSections q ((Subcomplex.range i ⊔ Subcomplex.range j).ι ≫ v) (pairCondition i j A B) :
        SSet.{u}) ⟶
      (fullSections q u₁ A : SSet.{u}) ⊗ (fullSections q u₂ B : SSet.{u}) :=
  lift (SectionKan.restrict (q := q) (intoUnion₁ i j)
      (by rw [Subcomplex.lift_ι_assoc, h₁]) fun _ hs _ => hs.1)
    (SectionKan.restrict (q := q) (intoUnion₂ i j)
      (by rw [Subcomplex.lift_ι_assoc, h₂]) fun _ hs _ => hs.2)

/-- Sections over a disjoint union are pairs of sections. -/
theorem isIso_toSectionPairs (i : P ⟶ K) (j : Q ⟶ K) [Mono i] [Mono j]
    (hdisj : ∀ (d : SimplexCategoryᵒᵖ) (x : P.obj d) (y : Q.obj d), i.app d x ≠ j.app d y)
    (h₁ : i ≫ v = u₁) (h₂ : j ≫ v = u₂) :
    IsIso (toSectionPairs (q := q) (A := A) (B := B) i j h₁ h₂) := by
  let U := Subcomplex.range i ⊔ Subcomplex.range j
  let Z : SSet.{u} := fullSections q (U.ι ≫ v) (pairCondition i j A B)
  let W : SSet.{u} := (fullSections q u₁ A : SSet.{u}) ⊗ (fullSections q u₂ B : SSet.{u})
  let a : W ⟶ (sections q u₁ : SSet.{u}) := fst _ _ ≫ Subcomplex.homOfLE inf_le_left
  let b : W ⟶ (sections q u₂ : SSet.{u}) := snd _ _ ≫ Subcomplex.homOfLE inf_le_left
  -- the glued section over the union times the pairs
  let P' := (Subcomplex.range i).preimage (fst (U : SSet.{u}) W ≫ U.ι)
  let Q' := (Subcomplex.range j).preimage (fst (U : SSet.{u}) W ≫ U.ι)
  obtain ⟨p', hp'⟩ := exists_fac_mono i (P'.ι ≫ fst _ _ ≫ U.ι) (by
    rintro d _ ⟨x, rfl⟩
    exact x.2)
  obtain ⟨q', hq'⟩ := exists_fac_mono j (Q'.ι ≫ fst _ _ ≫ U.ι) (by
    rintro d _ ⟨x, rfl⟩
    exact x.2)
  obtain ⟨G, hGP, hGQ⟩ := exists_desc_sup P' Q'
    (lift p' (P'.ι ≫ snd _ _) ≫ uncurry (a ≫ (sections q u₁).ι))
    (lift q' (Q'.ι ≫ snd _ _) ≫ uncurry (b ≫ (sections q u₂).ι)) (fun d x hP hQ => by
      obtain ⟨y, hy⟩ := id hP
      obtain ⟨z, hz⟩ := id hQ
      exact absurd (hy.trans hz.symm) (hdisj d y z))
  have htop : ∀ (d : SimplexCategoryᵒᵖ) (x : ((U : SSet.{u}) ⊗ W).obj d),
      x ∈ (P' ⊔ Q').obj d := fun d x => x.1.2
  let G' : (U : SSet.{u}) ⊗ W ⟶ V := Subcomplex.lift (𝟙 _) (fun d x _ => htop d x) ≫ G
  have hGi : intoUnion₁ i j ▷ W ≫ G' = uncurry (a ≫ (sections q u₁).ι) := by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨x, w⟩ => ?_
    have hP : (⟨i.app d x, Or.inl ⟨x, rfl⟩⟩, w) ∈ P'.obj d := ⟨x, rfl⟩
    refine (hGP d _ hP).trans ?_
    change (uncurry (a ≫ (sections q u₁).ι)).app d (p'.app d ⟨_, hP⟩, w) = _
    have e : i.app d (p'.app d ⟨_, hP⟩) = i.app d x :=
      congrArg (fun φ : (P' : SSet.{u}) ⟶ K => φ.app d ⟨_, hP⟩) hp'
    rw [(mono_iff_injective (i.app d)).1 inferInstance e]
  have hGj : intoUnion₂ i j ▷ W ≫ G' = uncurry (b ≫ (sections q u₂).ι) := by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨x, w⟩ => ?_
    have hQ : (⟨j.app d x, Or.inr ⟨x, rfl⟩⟩, w) ∈ Q'.obj d := ⟨x, rfl⟩
    refine (hGQ d _ hQ).trans ?_
    change (uncurry (b ≫ (sections q u₂).ι)).app d (q'.app d ⟨_, hQ⟩, w) = _
    have e : j.app d (q'.app d ⟨_, hQ⟩) = j.app d x :=
      congrArg (fun φ : (Q' : SSet.{u}) ⟶ K => φ.app d ⟨_, hQ⟩) hq'
    rw [(mono_iff_injective (j.app d)).1 inferInstance e]
  -- maps out of the union are determined on the two parts
  have hext : ∀ {T Y : SSet.{u}} (f g : (U : SSet.{u}) ⊗ T ⟶ Y),
      intoUnion₁ i j ▷ T ≫ f = intoUnion₁ i j ▷ T ≫ g →
      intoUnion₂ i j ▷ T ≫ f = intoUnion₂ i j ▷ T ≫ g → f = g := fun {T Y} f g hf hg => by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨⟨k, hk⟩, t⟩ => ?_
    rcases id hk with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact congrArg (fun φ : P ⊗ T ⟶ Y => φ.app d (x, t)) hf
    · exact congrArg (fun φ : Q ⊗ T ⟶ Y => φ.app d (x, t)) hg
  have hG'q : G' ≫ q = fst _ _ ≫ U.ι ≫ v := by
    refine hext _ _ ?_ ?_
    · rw [reassoc_of% hGi, uncurry_sections_comp, whiskerRight_fst_assoc,
        Subcomplex.lift_ι_assoc, h₁]
    · rw [reassoc_of% hGj, uncurry_sections_comp, whiskerRight_fst_assoc,
        Subcomplex.lift_ι_assoc, h₂]
  obtain ⟨g, hg⟩ := exists_hom_sections G' hG'q
  let g₀ := g ≫ (sections q (U.ι ≫ v)).ι
  have hg₁ : g₀ ≫ (pre (intoUnion₁ i j)).app V = a ≫ (sections q u₁).ι :=
    uncurry_injective (by rw [SectionKan.uncurry_pre, hg, hGi])
  have hg₂ : g₀ ≫ (pre (intoUnion₂ i j)).app V = b ≫ (sections q u₂).ι :=
    uncurry_injective (by rw [SectionKan.uncurry_pre, hg, hGj])
  have hrange : Subcomplex.range g₀ ≤ fullSections q (U.ι ≫ v) (pairCondition i j A B) := by
    refine le_inf ?_ (range_le_fullSubcomplex _ fun w => ⟨?_, ?_⟩)
    · rintro d _ ⟨w, rfl⟩
      exact (g.app d w).2
    · rw [← NatTrans.comp_app_apply, hg₁]
      exact (vertex_mem_fullSubcomplex_iff _).1 w.1.2.2
    · rw [← NatTrans.comp_app_apply, hg₂]
      exact (vertex_mem_fullSubcomplex_iff _).1 w.2.2.2
  let Ψ : W ⟶ Z := Subcomplex.lift g₀ hrange
  have hΨ : Ψ ≫ (fullSections q (U.ι ≫ v) (pairCondition i j A B)).ι = g₀ := Subcomplex.lift_ι _ _
  refine ⟨Ψ, ?_, ?_⟩
  · rw [← cancel_mono (fullSections q (U.ι ≫ v) (pairCondition i j A B)).ι, Category.assoc, hΨ,
      Category.id_comp]
    refine uncurry_injective (hext _ _ ?_ ?_) <;> rw [← SectionKan.uncurry_pre,
      ← SectionKan.uncurry_pre] <;> refine congrArg uncurry ?_
    · rw [Category.assoc, hg₁, ← SectionKan.restrict_ι (q := q) (P := pairCondition i j A B)
        (Q := A) (intoUnion₁ i j) (by rw [Subcomplex.lift_ι_assoc, h₁]) fun _ hs _ => hs.1]
      simp only [a, Category.assoc, Subcomplex.homOfLE_ι]
      exact lift_fst_assoc _ _ _
    · rw [Category.assoc, hg₂, ← SectionKan.restrict_ι (q := q) (P := pairCondition i j A B)
        (Q := B) (intoUnion₂ i j) (by rw [Subcomplex.lift_ι_assoc, h₂]) fun _ hs _ => hs.2]
      simp only [b, Category.assoc, Subcomplex.homOfLE_ι]
      exact lift_snd_assoc _ _ _
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, Category.id_comp, ← cancel_mono (fullSections q u₁ A).ι,
        Category.assoc, SectionKan.restrict_ι, reassoc_of% hΨ, hg₁]
      simp only [a, Category.assoc, Subcomplex.homOfLE_ι]
    · rw [Category.assoc, lift_snd, Category.id_comp, ← cancel_mono (fullSections q u₂ B).ι,
        Category.assoc, SectionKan.restrict_ι, reassoc_of% hΨ, hg₂]
      simp only [b, Category.assoc, Subcomplex.homOfLE_ι]

/-- Restriction to the union sends the conditions to the pair of conditions. -/
theorem pairCondition_of_restrict (i : P ⟶ K) (j : Q ⟶ K)
    (hA : ∀ s ∈ C, (sections q v).obj (op ⦋0⦌) s → ((pre i).app V).app _ s ∈ A)
    (hB : ∀ s ∈ C, (sections q v).obj (op ⦋0⦌) s → ((pre j).app V).app _ s ∈ B) :
    ∀ s ∈ C, (sections q v).obj (op ⦋0⦌) s →
      ((pre (Subcomplex.range i ⊔ Subcomplex.range j).ι).app V).app _ s ∈ pairCondition i j A B := by
  refine fun s hs hsv => ⟨?_, ?_⟩
  · rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app, ← pre_map, Subcomplex.lift_ι]
    exact hA s hs hsv
  · rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app, ← pre_map, Subcomplex.lift_ι]
    exact hB s hs hsv

/-- Restriction to the two parts is restriction to their union, read as pairs. -/
theorem lift_restrict_eq (i : P ⟶ K) (j : Q ⟶ K) (h₁ : i ≫ v = u₁) (h₂ : j ≫ v = u₂)
    (hA : ∀ s ∈ C, (sections q v).obj (op ⦋0⦌) s → ((pre i).app V).app _ s ∈ A)
    (hB : ∀ s ∈ C, (sections q v).obj (op ⦋0⦌) s → ((pre j).app V).app _ s ∈ B) :
    lift (SectionKan.restrict (q := q) i h₁ hA) (SectionKan.restrict (q := q) j h₂ hB) =
      SectionKan.restrict (q := q) (Subcomplex.range i ⊔ Subcomplex.range j).ι rfl
        (pairCondition_of_restrict i j hA hB) ≫ toSectionPairs i j h₁ h₂ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [lift_fst, Category.assoc, lift_fst, ← cancel_mono (fullSections q u₁ A).ι, Category.assoc,
      SectionKan.restrict_ι, SectionKan.restrict_ι, ← Category.assoc, SectionKan.restrict_ι,
      Category.assoc, ← NatTrans.comp_app, ← pre_map, Subcomplex.lift_ι]
  · rw [lift_snd, Category.assoc, lift_snd, ← cancel_mono (fullSections q u₂ B).ι, Category.assoc,
      SectionKan.restrict_ι, SectionKan.restrict_ι, ← Category.assoc, SectionKan.restrict_ι,
      Category.assoc, ← NatTrans.comp_app, ← pre_map, Subcomplex.lift_ι]

/-- Restriction to two disjoint parts is an inner fibration to the pairs. -/
theorem innerFibration_restrictPair (i : P ⟶ K) (j : Q ⟶ K) [Mono i] [Mono j] [InnerFibration q]
    (hdisj : ∀ (d : SimplexCategoryᵒᵖ) (x : P.obj d) (y : Q.obj d), i.app d x ≠ j.app d y)
    (h₁ : i ≫ v = u₁) (h₂ : j ≫ v = u₂)
    (hA : ∀ s ∈ C, (sections q v).obj (op ⦋0⦌) s → ((pre i).app V).app _ s ∈ A)
    (hB : ∀ s ∈ C, (sections q v).obj (op ⦋0⦌) s → ((pre j).app V).app _ s ∈ B) :
    InnerFibration
      (lift (SectionKan.restrict (q := q) i h₁ hA) (SectionKan.restrict (q := q) j h₂ hB)) := by
  rw [lift_restrict_eq i j h₁ h₂ hA hB]
  have hr := innerFibration_restrict (q := q) (Subcomplex.range i ⊔ Subcomplex.range j).ι rfl
    (pairCondition_of_restrict i j hA hB)
  have := isIso_toSectionPairs (q := q) (A := A) (B := B) i j hdisj h₁ h₂
  exact ⟨innerFibrations.comp_mem _ _ hr.mem InnerFibration.mem⟩

/-- Invertible edges lift along restriction to two disjoint parts. -/
theorem exists_invertible_lift_restrictPair (i : P ⟶ K) (j : Q ⟶ K) [Mono i] [Mono j]
    [InnerFibration q] [Quasicategory S]
    (hdisj : ∀ (d : SimplexCategoryᵒᵖ) (x : P.obj d) (y : Q.obj d), i.app d x ≠ j.app d y)
    (h₁ : i ≫ v = u₁) (h₂ : j ≫ v = u₂)
    (hA : ∀ s ∈ C, (sections q v).obj (op ⦋0⦌) s → ((pre i).app V).app _ s ∈ A)
    (hB : ∀ s ∈ C, (sections q v).obj (op ⦋0⦌) s → ((pre j).app V).app _ s ∈ B)
    (hC : ∀ x y : ((ihom K).obj V) _⦋0⦌, AreNaturallyEquivalentOver q
      ((homVertexEquiv K V).symm x) ((homVertexEquiv K V).symm y) → x ∈ C → y ∈ C)
    (x : (fullSections q v C : SSet.{u}) _⦋0⦌)
    {y : ((fullSections q u₁ A : SSet.{u}) ⊗ (fullSections q u₂ B : SSet.{u})) _⦋0⦌}
    (f : Edge ((lift (SectionKan.restrict (q := q) i h₁ hA)
      (SectionKan.restrict (q := q) j h₂ hB)).app _ x) y) (hf : IsInvertibleEdge f) :
    ∃ (x' : (fullSections q v C : SSet.{u}) _⦋0⦌) (e : Edge x x'), IsInvertibleEdge e ∧
      (lift (SectionKan.restrict (q := q) i h₁ hA)
        (SectionKan.restrict (q := q) j h₂ hB)).app _ e.edge = f.edge := by
  let U := Subcomplex.range i ⊔ Subcomplex.range j
  let r := SectionKan.restrict (q := q) U.ι rfl (pairCondition_of_restrict i j hA hB)
  let Φ := toSectionPairs (q := q) (A := A) (B := B) i j h₁ h₂
  have hΦ : IsIso Φ := isIso_toSectionPairs (q := q) (A := A) (B := B) i j hdisj h₁ h₂
  have hr := lift_restrict_eq (q := q) i j h₁ h₂ hA hB
  have hxΦ : (inv Φ).app _ ((lift (SectionKan.restrict (q := q) i h₁ hA)
      (SectionKan.restrict (q := q) j h₂ hB)).app _ x) = r.app _ x := by
    rw [hr, ← NatTrans.comp_app_apply, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  let f' : Edge (r.app _ x) ((inv Φ).app _ y) :=
    Edge.mk ((inv Φ).app _ f.edge)
      ((δ_naturality_apply (inv Φ) _ _).symm.trans ((congrArg _ f.src_eq).trans hxΦ))
      ((δ_naturality_apply (inv Φ) _ _).symm.trans (congrArg _ f.tgt_eq))
  obtain ⟨x', e, he, hef⟩ := exists_invertible_lift U.ι rfl (pairCondition_of_restrict i j hA hB)
    hC x f' (isInvertibleEdge_of_edge_eq (f := f.map (inv Φ)) rfl (hf.map _))
  refine ⟨x', e, he, ?_⟩
  refine (congrArg (fun φ : (fullSections q v C : SSet.{u}) ⟶
    (fullSections q u₁ A : SSet.{u}) ⊗ (fullSections q u₂ B : SSet.{u}) => φ.app _ e.edge) hr).trans ?_
  rw [NatTrans.comp_app_apply, hef]
  change Φ.app _ ((inv Φ).app _ f.edge) = _
  rw [← NatTrans.comp_app_apply, IsIso.inv_hom_id]
  rfl

end FieldTheoryResults.DefectTriple

end
