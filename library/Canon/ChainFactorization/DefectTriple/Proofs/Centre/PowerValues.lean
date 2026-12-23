/-
Values of objects of marked powers, and colimits detected on them.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.Centre.ActionPairsEquivalence
import Canon.ChainFactorization.DefectTriple.Proofs.Centre.FullCurrying
import Canon.Lemmas.InfinityCat.ColimitHigher
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.SectionTransports

/-!
# Values of objects of marked powers

An object of a marked power over `z` has a value at each object `o`, over `β (o, z)`; the values
commute with transports along `z` and are related by transports along marked edges.  A cocone in
a fibre is a colimit cocone when its values are colimit cocones kept by transports (Lurie,
*Higher algebra*, 3.2.3.1), and the objects sending all edges to coCartesian ones are their
values at an initial object.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.powerValue`
* `FieldTheoryResults.DefectTriple.areNaturallyEquivalent_powerValue_comp`,
  `FieldTheoryResults.DefectTriple.areNaturallyEquivalent_powerValue_edge`
* `FieldTheoryResults.DefectTriple.isColimitCocone_fibre_markedPowers`
* `FieldTheoryResults.DefectTriple.isEquivalence_powerValue_initial`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite Limits InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple

section Sections

variable {K C V S : SSet.{u}} [Quasicategory S] {p : C ⟶ S} {q : V ⟶ S}
  {P : Set (((ihom C).obj V) _⦋0⦌)}

/-- **A cocone of sections is a colimit cocone** when its values are colimit cocones and every
edge out of the image of a vertex has a transport keeping the value there one. -/
theorem isColimitCocone_fullSections_of_moved_values (hq : IsCoCartesianFibration q)
    {h : K ⊗ Δ[1] ⟶ (fullSections q p P : SSet.{u})}
    {x : (fullSections q p P : SSet.{u}) _⦋0⦌} (hx : ι₁ ≫ h = SSet.const x)
    (hmove : ∀ (c : C _⦋0⦌) {t : S _⦋0⦌} (f : Edge (p.app _ c) t), ∃ F,
      IsAssociatedFunctor q f F ∧ IsColimitCocone (h ≫ fullSectionsValue q p P c ≫ F)
        (F.app _ ((fullSectionsValue q p P c).app _ x))) :
    IsColimitCocone h x := by
  let inc : (fullSections q p P : SSet.{u}) ⟶ (sections q p : SSet.{u}) :=
    Subcomplex.homOfLE inf_le_left
  have hsec : IsColimitCocone (h ≫ inc) (inc.app _ x) :=
    isColimitCocone_sections_of_transports hq (ι₁_comp_comp_eq_const inc hx) fun c t f => by
      obtain ⟨F, hF, hFc⟩ := hmove c f
      simp only [fullSectionsValue, Category.assoc] at hFc
      exact ⟨F, hF, by simp only [Category.assoc]; exact hFc⟩
  let Q : Set ((sections q p : SSet.{u}) _⦋0⦌) := Subtype.val ⁻¹' P
  let back : (InfinityCat.fullSubcomplex (sections q p : SSet.{u}) Q : SSet.{u}) ⟶
      fullSections q p P :=
    Subcomplex.lift ((InfinityCat.fullSubcomplex _ Q).ι ≫ (sections q p).ι) (by
      rintro m _ ⟨y, rfl⟩
      exact ⟨y.1.2, fun f => y.2 f⟩)
  let there' : (fullSections q p P : SSet.{u}) ⟶
      (InfinityCat.fullSubcomplex (sections q p : SSet.{u}) Q : SSet.{u}) :=
    Subcomplex.lift inc (by
      rintro m _ ⟨y, rfl⟩
      exact fun f => y.2.2 f)
  let iso : (InfinityCat.fullSubcomplex (sections q p : SSet.{u}) Q : SSet.{u}) ≅
      fullSections q p P := { hom := back, inv := there' }
  have e : IsColimitCocone ((h ≫ iso.inv) ≫ iso.hom) (iso.hom.app _ (iso.inv.app _ x)) :=
    (isColimitCocone_of_comp_fullSubcomplex_ι (h ≫ iso.inv) (iso.inv.app _ x) hsec).comp_iso iso
  rwa [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_app_apply] at e

end Sections

variable {O V : SSet.{u}} {q : V ⟶ NFin.{u}} {β : O ⊗ NFin.{u} ⟶ NFin.{u}} {M : Set (O _⦋1⦌)}
  {z : NFin.{u} _⦋0⦌}

/-- The value of the objects of a marked power over `z` at an object of the variables. -/
def powerValue (o : O _⦋0⦌) {s : NFin.{u} _⦋0⦌} (hs : β.app _ (o, z) = s) :
    (fibre (markedPowers.proj q β M) z : SSet.{u}) ⟶ (fibre q s : SSet.{u}) :=
  Subcomplex.lift ((fibre (markedPowers.proj q β M) z).ι ≫ (markedPowers q β M).ι ≫
      lift (SSet.const o) (𝟙 _) ≫ powers.eval q β) (range_le_fibre _ _ _ (by
    have h : (fibre (markedPowers.proj q β M) z).ι ≫ (markedPowers q β M).ι ≫
        powers.proj q β = SSet.const z := fibre_ι_comp _ _
    rw [Category.assoc, Category.assoc, Category.assoc, powers.eval_comp, lift_whiskerLeft_assoc,
      Category.id_comp, comp_lift_assoc, comp_lift_assoc, comp_const, comp_const, h, ← hs]
    ext d y
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (SSet.const_comp
      (X := (fibre (markedPowers.proj q β M) z : SSet.{u})) ((o, z) : (O ⊗ NFin.{u}) _⦋0⦌) β) d)
        y)))

/-- The value is evaluation. -/
theorem powerValue_ι (o : O _⦋0⦌) {s : NFin.{u} _⦋0⦌} (hs : β.app _ (o, z) = s) :
    powerValue (q := q) (M := M) o hs ≫ (fibre q s).ι =
      lift (SSet.const o) (𝟙 _) ≫
        O ◁ ((fibre (markedPowers.proj q β M) z).ι ≫ (markedPowers q β M).ι) ≫
          powers.eval q β := by
  rw [powerValue, Subcomplex.lift_ι, lift_whiskerLeft_assoc, Category.id_comp, comp_lift_assoc,
    comp_lift_assoc, comp_const, comp_const, Category.comp_id]

/-- **Values commute with transports.** -/
theorem areNaturallyEquivalent_powerValue_comp (hq : IsCoCartesianFibration q) {z' : NFin.{u} _⦋0⦌}
    {φ : Edge z z'} {G : (fibre (markedPowers.proj q β M) z : SSet.{u}) ⟶
      (fibre (markedPowers.proj q β M) z' : SSet.{u})}
    (hG : IsAssociatedFunctor (markedPowers.proj q β M) φ G) (o : O _⦋0⦌) {s t : NFin.{u} _⦋0⦌}
    (hs : β.app _ (o, z) = s) (ht : β.app _ (o, z') = t) {f : Edge s t}
    (hf : β.app _ (O.σ 0 o, φ.edge) = f.edge)
    {F : (fibre q s : SSet.{u}) ⟶ fibre q t} (hF : IsAssociatedFunctor q f F) :
    AreNaturallyEquivalent (powerValue (M := M) o hs ≫ F) (G ≫ powerValue o ht) := by
  obtain ⟨θ, hθ, hθ₀, hθ₁⟩ := hG
  refine IsAssociatedFunctor.areNaturallyEquivalent_comp_of_transformation hq hF
    (h := θ ≫ (markedPowers q β M).ι ≫ lift (SSet.const o) (𝟙 _) ≫ powers.eval q β)
    ⟨?_, fun y => ?_⟩ ?_ ?_
  · rw [Category.assoc, Category.assoc, Category.assoc, powers.eval_comp, lift_whiskerLeft_assoc,
      Category.id_comp, comp_lift_assoc, comp_lift_assoc, comp_const, comp_const,
      show θ ≫ (markedPowers q β M).ι ≫ powers.proj q β = snd _ _ ≫ SSet.yonedaEquiv.symm φ.edge
        from hθ.1, ← hf]
    have e : lift (SSet.const o) (SSet.yonedaEquiv.symm φ.edge) =
        SSet.yonedaEquiv.symm ((O.σ 0 o, φ.edge) : (O ⊗ NFin.{u}) _⦋1⦌) := by
      refine SSet.yonedaEquiv.injective (Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm)
      exact Prod.ext (const_app_one (A := Δ[1]) o (SSet.yonedaEquiv (𝟙 _)))
        (SSet.yonedaEquiv.apply_symm_apply φ.edge)
    rw [← comp_const (snd (fibre (markedPowers.proj q β M) z : SSet.{u}) Δ[1]) o, ← comp_lift,
      Category.assoc]
    exact congrArg (snd _ _ ≫ ·)
      ((congrArg (· ≫ β) e).trans (SSet.yonedaEquiv_symm_comp _ _))
  · let ε : (markedPowers q β M : SSet.{u}) _⦋1⦌ :=
      SSet.yonedaEquiv (lift (SSet.const y) (𝟙 _) ≫ θ)
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    refine (congrArg (IsCoCartesianEdge q) ?_).mpr
      ((isCoCartesianEdge_markedPowers_iff hq ε).1 (hθ.2 y) o)
    exact congrArg (fun w => (powers.eval q β).app _ (w, ε.1)) (const_app_one o ε.1)
  · rw [← Category.assoc ι₀, hθ₀, powerValue, Subcomplex.lift_ι]
  · rw [← Category.assoc ι₁, hθ₁, Category.assoc G, Category.assoc G]
    exact congrArg (G ≫ ·) (Subcomplex.lift_ι _ _).symm

/-- **Values along an edge of the variables** are related by transport where the edge goes to
coCartesian edges. -/
theorem areNaturallyEquivalent_powerValue_edge (hq : IsCoCartesianFibration q) {T : SSet.{u}}
    (a : T ⟶ (fibre (markedPowers.proj q β M) z : SSet.{u})) {o o' : O _⦋0⦌} (e : Edge o o')
    (he : ∀ y, IsCoCartesianEdge q
      ((powers.eval q β).app _ (e.edge, (powers q β).σ 0 (a.app _ y).1.1)))
    {s t : NFin.{u} _⦋0⦌} (hs : β.app _ (o, z) = s) (ht : β.app _ (o', z) = t) {f : Edge s t}
    (hf : β.app _ (e.edge, NFin.{u}.σ 0 z) = f.edge)
    {F : (fibre q s : SSet.{u}) ⟶ fibre q t} (hF : IsAssociatedFunctor q f F) :
    AreNaturallyEquivalent (a ≫ powerValue o hs ≫ F) (a ≫ powerValue o' ht) := by
  let c : T ⟶ powers q β :=
    a ≫ (fibre (markedPowers.proj q β M) z).ι ≫ (markedPowers q β M).ι
  have hcp : c ≫ powers.proj q β = SSet.const z := by
    have h : (fibre (markedPowers.proj q β M) z).ι ≫ (markedPowers q β M).ι ≫
        powers.proj q β = SSet.const z := fibre_ι_comp _ _
    rw [Category.assoc, Category.assoc, h, comp_const]
  have hv : ∀ (k : O _⦋0⦌) {r : NFin.{u} _⦋0⦌} (hr : β.app _ (k, z) = r),
      (a ≫ powerValue (q := q) (M := M) k hr) ≫ (fibre q r).ι =
        lift (SSet.const k) (𝟙 T) ≫ O ◁ c ≫ powers.eval q β := fun k r hr => by
    rw [Category.assoc, powerValue, Subcomplex.lift_ι, lift_whiskerLeft_assoc, Category.id_comp]
    simp only [c, comp_lift_assoc, comp_const, Category.comp_id]
  rw [← Category.assoc]
  refine areNaturallyEquivalent_value_of_edge hq (O ◁ c ≫ powers.eval q β)
    (v := lift (𝟙 O) (SSet.const z) ≫ β) ?_ e.edge (fun y => ?_) ?_ hF
    ((hv o hs).trans (by rw [e.src_eq])) ((hv o' ht).trans (by rw [e.tgt_eq]))
  · rw [Category.assoc, powers.eval_comp, ← MonoidalCategory.whiskerLeft_comp_assoc, hcp]
    ext d y
    rfl
  · refine (congrArg (IsCoCartesianEdge q) ?_).mpr (he y)
    exact congrArg (fun w : (powers q β) _⦋1⦌ => (powers.eval q β).app _ (e.edge, w))
      (σ_naturality_apply c 0 y)
  · exact (congrArg (fun w => β.app _ (e.edge, w)) (const_app_one z e.edge)).trans hf

/-- The value of curried sections is their value. -/
theorem exists_fibreCurrying_value :
    ∃ φ : (fullSections q (lift (𝟙 O) (SSet.const z) ≫ β) {x | ∀ e ∈ M,
          IsCoCartesianEdge q (((homVertexEquiv O V).symm x).app (op ⦋1⦌) e)} : SSet.{u}) ⟶
        (fibre (markedPowers.proj q β M) z : SSet.{u}),
      IsIso φ ∧
      O ◁ (φ ≫ (fibre (markedPowers.proj q β M) z).ι ≫ (markedPowers q β M).ι) ≫
          powers.eval q β = uncurry (fullSections q (lift (𝟙 O) (SSet.const z) ≫ β) _).ι ∧
      ∀ (o : O _⦋0⦌) {s : NFin.{u} _⦋0⦌} (hs : β.app _ (o, z) = s),
        φ ≫ powerValue o hs ≫ (fibre q s).ι =
          fullSectionsValue q (lift (𝟙 O) (SSet.const z) ≫ β) _ o ≫ (fibre q _).ι := by
  obtain ⟨φ, hφ, hφi⟩ := exists_fibreCurrying_isIso (q := q) (β := β) (M := M) z
  refine ⟨φ, hφi, hφ, fun o s hs => ?_⟩
  rw [powerValue_ι, fullSectionsValue_ι, comp_lift_assoc, comp_const, Category.comp_id,
    lift_whiskerLeft_assoc]
  refine Eq.trans ?_ (congrArg (lift (SSet.const o) (𝟙 _) ≫ ·) hφ)
  rw [lift_whiskerLeft_assoc, Category.id_comp]

/-- **Colimit cocones in a fibre of a marked power are detected on values.** -/
theorem isColimitCocone_fibre_markedPowers (hq : IsCoCartesianFibration q) {K : SSet.{u}}
    {h : K ⊗ Δ[1] ⟶ (fibre (markedPowers.proj q β M) z : SSet.{u})}
    {x : (fibre (markedPowers.proj q β M) z : SSet.{u}) _⦋0⦌} (hx : ι₁ ≫ h = SSet.const x)
    (hmove : ∀ o : O _⦋0⦌, ∃ (s : NFin.{u} _⦋0⦌) (hs : β.app _ (o, z) = s),
      ∀ {t : NFin.{u} _⦋0⦌} (f : Edge s t) (F : (fibre q s : SSet.{u}) ⟶ fibre q t),
        IsAssociatedFunctor q f F →
          IsColimitCocone (h ≫ powerValue o hs ≫ F) (F.app _ ((powerValue o hs).app _ x))) :
    IsColimitCocone h x := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  obtain ⟨φ, hφi, -, hval⟩ := exists_fibreCurrying_value (q := q) (β := β) (M := M) (z := z)
  let e := asIso φ
  have hx' : ι₁ ≫ h ≫ e.inv = SSet.const (e.inv.app _ x) := ι₁_comp_comp_eq_const e.inv hx
  have hc := isColimitCocone_fullSections_of_moved_values hq hx' fun o t f => by
    obtain ⟨s, hs, hm⟩ := hmove o
    obtain rfl : (lift (𝟙 O) (SSet.const z) ≫ β).app _ o = s :=
      (congrArg (fun w => β.app _ (o, w)) (SSet.const_app_vertex z o)).trans hs
    obtain ⟨F, hF⟩ := hq.exists_isAssociatedFunctor f
    have hv : e.inv ≫ fullSectionsValue q (lift (𝟙 O) (SSet.const z) ≫ β) _ o = powerValue o hs :=
      (Iso.inv_comp_eq e).2 ((cancel_mono (fibre q _).ι).1
        ((hval o hs).symm.trans (Category.assoc _ _ _).symm))
    refine ⟨F, hF, ?_⟩
    have h' := hm f F hF
    rw [← hv] at h'
    simp only [Category.assoc] at h' ⊢
    exact h'
  have := hc.comp_iso e
  rwa [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_app_apply] at this

/-- **The objects sending all edges to coCartesian edges are their values at an initial
object.** -/
theorem isEquivalence_powerValue_initial (hq : IsCoCartesianFibration q) {o : O _⦋0⦌}
    (ho : IsStronglyInitial o) {s : NFin.{u} _⦋0⦌} (hs : β.app _ (o, z) = s)
    {Q : Set ((fibre (markedPowers.proj q β M) z : SSet.{u}) _⦋0⦌)}
    (hQ : ∀ x, x ∈ Q ↔ x.1.1 ∈ markedVertices q β Set.univ) :
    IsEquivalence ((InfinityCat.fullSubcomplex _ Q).ι ≫ powerValue o hs) := by
  have := hq.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  obtain ⟨φ, hφi, hφ, hval⟩ := exists_fibreCurrying_value (q := q) (β := β) (M := M) (z := z)
  let v : O ⟶ NFin.{u} := lift (𝟙 O) (SSet.const z) ≫ β
  let P : Set (((ihom O).obj V) _⦋0⦌) :=
    {x | ∀ e ∈ M, IsCoCartesianEdge q (((homVertexEquiv O V).symm x).app (op ⦋1⦌) e)}
  let C : Set (((ihom O).obj V) _⦋0⦌) :=
    {f | ∀ e, IsCoCartesianEdge q (((homVertexEquiv O V).symm f).app _ e)}
  let Y := InfinityCat.fullSubcomplex (fibre (markedPowers.proj q β M) z : SSet.{u}) Q
  let j : (fullSections q v C : SSet.{u}) ⟶ (fullSections q v P : SSet.{u}) :=
    Subcomplex.lift (fullSections q v C).ι (le_inf (by rintro d _ ⟨y, rfl⟩; exact y.2.1)
      (range_le_fullSubcomplex _ fun y e _ => (vertex_mem_fullSubcomplex_iff _).1 y.2.2 e))
  have hmem : ∀ y : (fullSections q v P : SSet.{u}) _⦋0⦌, φ.app _ y ∈ Q ↔ y.1 ∈ C := fun y => by
    rw [hQ]
    refine forall_congr' fun e => ?_
    have h₁ := congrArg (fun ψ => ψ.app (op ⦋1⦌)
      ((e, (fullSections q v P : SSet.{u}).σ 0 y) : (O ⊗ (fullSections q v P : SSet.{u})) _⦋1⦌)) hφ
    have h₂ := congrArg (fun w : (fullSections q v P : SSet.{u}) _⦋1⦌ =>
      (uncurry (fullSections q v P).ι).app _ (e, w)) (const_app_one y e).symm
    have h₃ := congrArg (fun ψ => ψ.app (op ⦋1⦌) e)
      (homVertexEquiv_symm_app_eq_lift_comp_uncurry (fullSections q v P).ι y)
    have h₄ := congrArg (fun w : (powers q β) _⦋1⦌ => (powers.eval q β).app _ (e, w))
      (σ_naturality_apply (φ ≫ (fibre (markedPowers.proj q β M) z).ι ≫
        (markedPowers q β M).ι) 0 y).symm
    have key := congrArg (IsCoCartesianEdge q)
      (h₄.trans (h₁.trans (h₂.trans h₃.symm)))
    exact ⟨fun h => key.mp (h trivial), fun h _ => key.mpr h⟩
  let ψ : (fullSections q v C : SSet.{u}) ⟶ (Y : SSet.{u}) :=
    Subcomplex.lift (j ≫ φ) (range_le_fullSubcomplex _ fun y =>
      (hmem _).2 ((vertex_mem_fullSubcomplex_iff _).1 y.2.2))
  have : IsIso ψ := by
    let χ : (Y : SSet.{u}) ⟶ (fullSections q v C : SSet.{u}) :=
      Subcomplex.lift (Y.ι ≫ inv φ ≫ (fullSections q v P).ι) (le_inf
        (by rintro d _ ⟨y, rfl⟩; exact ((inv φ).app d y.1).2.1)
        (range_le_fullSubcomplex _ fun y => (hmem ((inv φ).app _ y.1)).1
          ((ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id φ) _) y.1).symm ▸
            (vertex_mem_fullSubcomplex_iff _).1 y.2)))
    have hχj : χ ≫ j = Y.ι ≫ inv φ := by
      rw [← cancel_mono (fullSections q v P).ι, Category.assoc, Subcomplex.lift_ι,
        Subcomplex.lift_ι, Category.assoc]
    refine ⟨χ, (cancel_mono (fullSections q v C).ι).1 ?_, (cancel_mono Y.ι).1 ?_⟩
    · rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι,
        Category.assoc j, IsIso.hom_inv_id_assoc, Subcomplex.lift_ι, Category.id_comp]
    · rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc, hχj, Category.assoc,
        IsIso.inv_hom_id, Category.comp_id, Category.id_comp]
  have hv : v.app _ o = s :=
    (congrArg (fun w => β.app _ (o, w)) (SSet.const_app_vertex z o)).trans hs
  have hE : IsEquivalence (ψ ≫ Y.ι ≫ powerValue o hs) := by
    refine isEquivalence_vertexValue hq ho hv _ ?_
    rw [← Category.assoc ψ, Subcomplex.lift_ι, Category.assoc, Category.assoc, hval o hs,
      fullSectionsValue_ι, comp_lift_assoc, comp_const, Category.comp_id]
    rw [← Subcomplex.lift_ι (fullSections q v C).ι _, uncurry_natural_left, lift_whiskerLeft_assoc,
      Category.id_comp]
  have := SectionKan.quasicategory_fullSections q v C
  exact (isEquivalence_of_isIso ψ).of_comp_left hE

end FieldTheoryResults.DefectTriple

end
