/-
Pointed actions extend from a full part when their lines are extended from it.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.ArrowActions
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.ExtendedProducts
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.MemberGlue
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.RefinedExtensions
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.StarDetection
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Proofs.Centre.CollapsedColimits
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Proofs.Centre.ExtendedFromFull
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Proofs.Centre.StarExtension

/-!
# Pointed actions extend from a full part

Let the part of the vertices with a property be cofinal in the slices over the targets and let
the lines of actions on lines and stars be extended from it.  Then families of pointed actions
on the part extend to all parameters: line by line they extend by colimits, the algebra at the
module colour being kept, and the extensions are pointed actions as their lines are homotopic to
those of an action on lines and stars (compare Lurie, *Higher topos theory*, 4.3.2.15, and
*Higher algebra*, Lemma 3.1.3.4).

## Main results

* `FieldTheoryResults.DefectTriple.LineExtensions.hasExtensions_fullPart`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat ChainFactorization
open InfinityCat.KanExtensions (IsExtendedAt HasColimitsAlong sliceProj sliceCylinder)

noncomputable section

namespace FieldTheoryResults.DefectTriple.LineExtensions

/-! ### Maps extended from a full part -/

section Extended

variable {L Y Y' : SSet.{u}} [Quasicategory L] [Quasicategory Y] [Quasicategory Y']
  (P : L _⦋0⦌ → Prop)

/-- A map is extended at all vertices. -/
abbrev IsExtended (f : L ⟶ Y) : Prop :=
  ∀ h, IsExtendedAt P f h

omit [Quasicategory L] [Quasicategory Y'] in
variable {P} in
/-- The restriction of an extended map has colimits along the part. -/
theorem hasColimitsAlong_restrict (f : L ⟶ Y) (hf : IsExtended P f) :
    HasColimitsAlong (L.fullSubcomplex_o P).ι ((L.fullSubcomplex_o P).ι ≫ f) :=
  (FullPart.hasColimitsAlong_iff P _).2 fun h =>
    ⟨sliceCylinder P h ≫ f, f.app _ h,
      by rw [← Category.assoc, KanExtensions.ι₀_sliceCylinder, Category.assoc], hf h⟩

omit [Quasicategory L] [Quasicategory Y'] in
variable {P} in
/-- A map to which an extended one is homotopic by invertible components is extended. -/
theorem isExtended_end (H : L ⊗ Δ[1] ⟶ Y) (hf : IsExtended P (ι₀ ≫ H))
    (hH : ∀ h, Y.IsInvertibleEdge (SSet.yonedaEquiv (lift (SSet.const h) (𝟙 Δ[1]) ≫ H))) :
    IsExtended P (ι₁ ≫ H) := fun h =>
  isExtendedAt_of_invertible P H (hf h) hH

/-- Maps that are extended, also after composing with a given map, extend from the part. -/
theorem extends_lines (q : Y ⟶ Y') :
    ExtendsFamilies (L.fullSubcomplex_o P).ι (fun f => IsExtended P f ∧ IsExtended P (f ≫ q))
      fun F => ∃ G, (L.fullSubcomplex_o P).ι ≫ G = F ∧ IsExtended P G ∧ IsExtended P (G ≫ q) :=
  (extends_fullSubcomplex P).refine (fun _ => hasColimitsAlong_restrict _)
    (K' := fun f => IsExtended P (f ≫ q)) fun H h₀ hH => by
      rw [Category.assoc]
      refine isExtended_end (H ≫ q) (by rwa [← Category.assoc]) fun h => ?_
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
      exact LocalizationExistence.isInvertibleEdge_app q (hH h)

end Extended

/-! ### Pointed actions -/

variable {D E V L : SSet.{u}}

/-- The module colour, as a vertex. -/
abbrev moduleColourVertex : (nerve SmallFamily.{u}) _⦋0⦌ :=
  nerveEquiv.symm smallModule

/-- The parameters at one small family. -/
abbrev lineAt {W : SSet.{u}} (w : W _⦋0⦌) (L : SSet.{u}) : L ⟶ W ⊗ L :=
  lift (SSet.const w) (𝟙 L)

/-- The parameters on a part and at the module colour. -/
abbrev modulePart (U : L.Subcomplex) : (nerve SmallFamily.{u} ⊗ L).Subcomplex :=
  Squares.pointedParams moduleColourVertex U

variable (π : L ⟶ D) (t₀ : D ⟶ E) (p : E ⟶ NFin.{u}) (q : V ⟶ NFin.{u}) (B : E ⟶ V)
  (P : L _⦋0⦌ → Prop)

/-- Being a pointed action on the parameters. -/
abbrev IsAction (g : nerve SmallFamily.{u} ⊗ L ⟶ V) : Prop :=
  IsPointedAction q (inertOver p (π ≫ t₀)) Set.univ g

/-- Being a pointed action on the part. -/
abbrev IsActionOnPart (g : nerve SmallFamily.{u} ⊗ (L.fullSubcomplex_o P : SSet.{u}) ⟶ V) :
    Prop :=
  IsPointedAction q (inertOver p (((L.fullSubcomplex_o P).ι ≫ π) ≫ t₀)) Set.univ g

/-- The algebra over the base at the module colour. -/
theorem algebra_comp (hB : B ≫ q = p) :
    (π ≫ t₀ ≫ B) ≫ q = lineAt moduleColourVertex L ≫ smallProj (π ≫ t₀) p := by
  rw [Category.assoc, Category.assoc, hB, smallProj, lift_whiskerLeft_assoc, Category.id_comp]
  conv_lhs => rw [← smallModule_comp_smashProj p]
  rw [comp_lift_assoc, comp_lift_assoc, Category.comp_id]
  exact congrArg (fun a => lift a (π ≫ t₀) ≫ smashProj smallEnvelope p)
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

/-- The module colour on the parameters is in the part with it. -/
theorem range_lineAt_le (U : L.Subcomplex) :
    Subcomplex.range (lineAt moduleColourVertex L) ≤ modulePart U := by
  rintro d _ ⟨l, rfl⟩
  exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (Squares.const_app_mem d l))

/-- A line over the base goes through the targets. -/
theorem lineAt_smallProj (w : (nerve SmallFamily.{u}) _⦋0⦌) :
    lineAt w L ≫ smallProj (π ≫ t₀) p =
      π ≫ lineAt w D ≫ smallProj t₀ p :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

variable [Quasicategory L]

section Base

variable (hj : ∀ h, SSet.IsCofinal (toTargetSlice π P h))

local instance : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))

omit [Quasicategory L] in
include hj in
/-- The lines over the base are extended. -/
theorem isExtended_baseLine (w : (nerve SmallFamily.{u}) _⦋0⦌) :
    IsExtended P (lineAt w L ≫ smallProj (π ≫ t₀) p) := fun h => by
  rw [lineAt_smallProj]
  exact isExtendedAt_comp (hj h) _

variable {π t₀ p q B P}
variable [IsSymmetricMonoidal q] [InnerFibration p] (hB : B ≫ q = p) {z : L _⦋0⦌}
  (hz : IsStronglyInitial z) (hPz : P z)

omit hj in
include hB hz hPz in
/-- A pointed action on the part is the restriction of an action on lines and stars. -/
theorem exists_starAction (f₁ : nerve SmallFamily.{u} ⊗ (L.fullSubcomplex_o P : SSet.{u}) ⟶ V)
    (h₁q : f₁ ≫ q = nerve SmallFamily.{u} ◁ (L.fullSubcomplex_o P).ι ≫ smallProj (π ≫ t₀) p)
    (hm : lineAt moduleColourVertex _ ≫ f₁ = (L.fullSubcomplex_o P).ι ≫ π ≫ t₀ ≫ B)
    (h₁ : IsActionOnPart π t₀ p q P f₁) :
    ∃ g : (starPart.{u} : SSet.{u}) ⊗ L ⟶ V,
      g ≫ q = starPart.ι ▷ L ≫ smallProj (π ≫ t₀) p ∧ IsStarAction q (π ≫ t₀ ≫ B) g ∧
      (starPart.{u} : SSet.{u}) ◁ (L.fullSubcomplex_o P).ι ≫ g = starPart.ι ▷ _ ≫ f₁ := by
  have hN : ∀ h, (L.fullSubcomplex_o P : SSet.{u}).σ 0 h ∈
      inertOver p (((L.fullSubcomplex_o P).ι ≫ π) ≫ t₀) := fun h => by
    change IsCoCartesianEdge p _
    rw [σ_naturality_apply]
    exact isCoCartesianEdge_σ inferInstance _
  have hs := h₁.isStarAction hN
  rw [hm] at hs
  let e : (starPart.{u} : SSet.{u}) ⊗ (L.fullSubcomplex_o P : SSet.{u}) ⟶ V :=
    starPart.ι ▷ _ ≫ f₁
  let empty : ((starPart.{u} : SSet.{u}) ⊗ L) ⊗ ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})
      ⟶ V :=
    { app := fun _ => ↾fun z => z.2.2.elim
      naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun z => z.2.2.elim }
  let o : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  obtain ⟨g, hgq, hgj, -, -, hgP⟩ := hasExtensions_starAction (q := q) (π ≫ t₀) p hz hPz
    (π ≫ t₀ ≫ B) (algebra_comp π t₀ p q B hB) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι empty
    (fst _ _ ≫ e)
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun z => z.2.2.elim)
    (by
      simp only [e, Category.assoc, h₁q]
      exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun z => z.2.2.elim)
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun z => z.2.2.elim)
    (by
      rw [whiskerRight_fst_assoc, ← hs.module])
    (fun c => c.2.elim)
    (fun c => by rw [lift_fst_assoc, Category.id_comp]; exact hs)
  refine ⟨lift (𝟙 _) (SSet.const o) ≫ g, ?_, hgP o, ?_⟩
  · rw [Category.assoc, hgq, lift_fst_assoc, Category.id_comp]
  · have key : (starPart.{u} : SSet.{u}) ◁ (L.fullSubcomplex_o P).ι ≫
        lift (𝟙 _) (SSet.const o) =
          lift (𝟙 _) (SSet.const o) ≫
            ((starPart.{u} : SSet.{u}) ◁ (L.fullSubcomplex_o P).ι) ▷ Δ[0] := by
      rw [lift_whiskerRight, Category.id_comp, comp_lift, Category.comp_id, comp_const]
    rw [reassoc_of% key, hgj, lift_fst_assoc, Category.id_comp]

variable [Quasicategory V]
  (hA : ∀ f : (starPart.{u} : SSet.{u}) ⊗ L ⟶ V,
    f ≫ q = starPart.ι ▷ L ≫ smallProj (π ≫ t₀) p → IsStarAction q (π ≫ t₀ ≫ B) f →
      ∀ (x : SmallFamily.{u}) (h : L _⦋0⦌), IsExtendedAt P (lineAt (starVertex x) L ≫ f) h)

include hB hz hPz hA in
/-- The lines of a pointed action on the part have extensions that are extended over the base. -/
theorem exists_line_extension (hj : ∀ h, SSet.IsCofinal (toTargetSlice π P h))
    (f₁ : nerve SmallFamily.{u} ⊗ (L.fullSubcomplex_o P : SSet.{u}) ⟶ V)
    (h₁q : f₁ ≫ q = nerve SmallFamily.{u} ◁ (L.fullSubcomplex_o P).ι ≫ smallProj (π ≫ t₀) p)
    (hm : lineAt moduleColourVertex _ ≫ f₁ = (L.fullSubcomplex_o P).ι ≫ π ≫ t₀ ≫ B)
    (h₁ : IsActionOnPart π t₀ p q P f₁) (x : SmallFamily.{u}) :
    ∃ G : L ⟶ V, (L.fullSubcomplex_o P).ι ≫ G = lineAt (nerveEquiv.symm x) _ ≫ f₁ ∧
      IsExtended P G ∧ IsExtended P (G ≫ q) := by
  obtain ⟨g, hgq, hg, hgf⟩ := exists_starAction hB hz hPz f₁ h₁q hm h₁
  have e : lineAt (starVertex x) (L.fullSubcomplex_o P : SSet.{u}) ≫
      starPart.ι ▷ (L.fullSubcomplex_o P : SSet.{u}) = lineAt (nerveEquiv.symm x) _ :=
    SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl
  refine ⟨lineAt (starVertex x) L ≫ g, ?_, hA g hgq hg x, ?_⟩
  · rw [← reassoc_of% e, ← hgf]
    exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl
  · rw [Category.assoc, hgq]
    exact isExtended_baseLine π t₀ p P hj (nerveEquiv.symm x)

include hB hz hPz hA in
/-- **A map with extended lines that is a pointed action on the part is one.** -/
theorem isAction_of_extended (hBc : ∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge q (B.app _ e))
    (f : nerve SmallFamily.{u} ⊗ L ⟶ V) (hfq : f ≫ q = smallProj (π ≫ t₀) p)
    (hm : lineAt moduleColourVertex L ≫ f = π ≫ t₀ ≫ B)
    (h₁ : IsActionOnPart π t₀ p q P (nerve SmallFamily.{u} ◁ (L.fullSubcomplex_o P).ι ≫ f))
    (hK : ∀ w, IsExtended P (lineAt w L ≫ f)) : IsAction π t₀ p q f := by
  have hq := (IsSymmetricMonoidal.isCoCartesianFibration (p := q)).1
  obtain ⟨g, hgq, hg, hgf⟩ := exists_starAction hB hz hPz _ (by rw [Category.assoc, hfq])
    (by
      rw [← hm]
      exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl) h₁
  let f' := starPart.ι ▷ L ≫ f
  let sw : L ⊗ (starPart.{u} : SSet.{u}) ⟶ (starPart.{u} : SSet.{u}) ⊗ L :=
    lift (snd _ _) (fst _ _)
  have hline : ∀ (k : (starPart.{u} : SSet.{u}) ⊗ L ⟶ V) (s : (starPart.{u} : SSet.{u}) _⦋0⦌),
      lift (𝟙 L) (SSet.const s) ≫ sw ≫ k = lineAt s L ≫ k := fun k s =>
    SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl
  obtain ⟨H, hH₀, hH₁, hHinv, -, -⟩ := (extends_fullSubcomplex P (E := V)).exists_homotopy
    (fun _ => hasColimitsAlong_restrict _)
    (⊥ : ((starPart.{u} : SSet.{u})).Subcomplex).ι (sw ≫ g) (sw ≫ f')
    (by
      refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨l, s⟩ => ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hgf d)
        ((s, l) : ((starPart.{u} : SSet.{u}) ⊗ (L.fullSubcomplex_o P : SSet.{u})).obj d))
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun z => z.2.2.elim)
    (fun s => by
      rw [hline]
      obtain ⟨x, hx⟩ := nerveEquiv.symm.surjective s.1
      obtain rfl : starVertex x = s := Subtype.ext hx
      exact hA g hgq hg x)
    (fun s => by
      rw [hline]
      have e : lineAt s L ≫ f' = lineAt s.1 L ≫ f :=
        SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl
      rw [e]
      exact hK _)
  have heq : AreNaturallyEquivalent (sw ≫ g) (sw ≫ f') :=
    ⟨H, hH₀, hH₁, fun y => (isInvertibleEdge_iff_edge (Edge.mk' _)).2 (hHinv y)⟩
  have hf' : IsStarAction q (π ≫ t₀ ≫ B) f' := by
    refine ⟨?_, fun x hx l => ?_, fun x j h => ?_⟩
    · rw [← hm]
      exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl
    · exact IsCoCartesianEdge.of_areNaturallyEquivalent hq heq
        (e := (l, (starPart.{u} : SSet.{u}).σ 0 (starVertex x))) (hg.line x hx l)
    · exact IsCoCartesianEdge.of_areNaturallyEquivalent hq heq
        (e := (L.σ 0 h, (toStarPart x).app _ (Star.rayEdge j).edge)) (hg.ray x j h)
  refine isPointedAction_of_starAction f hfq (fun l hl => ?_) hf' z
    (fun h => IsStronglyInitial.nonempty_edge hz h) fun e he => ?_
  · rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply]
    exact hBc _ hl
  · let z' : (L.fullSubcomplex_o P : SSet.{u}) _⦋0⦌ :=
      ⟨z, fun _ => (congrArg P ((congrArg (fun θ => L.map θ z) (Quiver.Hom.unop_inj
        (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ (𝟙 _)))).trans (L.map_id_apply _ z))).mpr hPz⟩
    exact h₁.1 e ((L.fullSubcomplex_o P : SSet.{u}).σ 0 z') (by
      change IsCoCartesianEdge p _
      rw [σ_naturality_apply]
      exact isCoCartesianEdge_σ inferInstance _) he

/-! ### The extension -/

omit [Quasicategory L] [Quasicategory V] [IsSymmetricMonoidal q] [InnerFibration p] in
/-- Values on the part and the algebra at the module colour glue. -/
theorem exists_partValues {T : SSet.{u}} (U : L.Subcomplex) {b : L ⟶ V} {S : SSet.{u}}
    {r : V ⟶ S} {v : nerve SmallFamily.{u} ⊗ L ⟶ S}
    (f₁ : (nerve SmallFamily.{u} ⊗ (U : SSet.{u})) ⊗ T ⟶ V)
    (h₁q : f₁ ≫ r = fst _ _ ≫ nerve SmallFamily.{u} ◁ U.ι ≫ v)
    (hm₁ : lineAt moduleColourVertex (U : SSet.{u}) ▷ T ≫ f₁ = fst _ _ ≫ U.ι ≫ b)
    (hb : b ≫ r = lineAt moduleColourVertex L ≫ v) :
    ∃ g : (modulePart U : SSet.{u}) ⊗ T ⟶ V, g ≫ r = fst _ _ ≫ (modulePart U).ι ≫ v ∧
      Subcomplex.unionProd.ι₁ _ U ▷ T ≫ g = f₁ ∧
      Subcomplex.lift (lineAt moduleColourVertex L) (range_lineAt_le U) ▷ T ≫ g = fst L T ≫ b := by
  obtain ⟨g, hgU, hgm⟩ := exists_glue_pointed U.ι f₁ b hm₁
  have hle : modulePart U ≤ modulePart (Subcomplex.range U.ι) := fun d x hx => by
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hx with h | h
    · exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl ⟨⟨x.2, h⟩, rfl⟩)
    · exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr h)
  refine ⟨Subcomplex.homOfLE hle ▷ T ≫ g,
    SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_,
    SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨⟨x, l⟩, s⟩ => hgU d x l s _,
    SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨l, s⟩ => hgm d l s _⟩
  obtain ⟨⟨⟨x, l⟩, hx⟩, s⟩ := z
  change r.app d (g.app d (⟨(x, l), hle d hx⟩, s)) = v.app d (x, l)
  rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hx with hl | hm
  · exact (congrArg (r.app d) (hgU d x ⟨l, hl⟩ s _)).trans (ConcreteCategory.congr_hom
      (NatTrans.congr_app h₁q d)
        (((x, ⟨l, hl⟩), s) : ((nerve SmallFamily.{u} ⊗ (U : SSet.{u})) ⊗ T).obj d))
  · obtain rfl := Squares.const_app_eq hm l
    exact (congrArg (r.app d) (hgm d l s _)).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hb d) l :)

/-- The parameters on the part and the module colour, at the module colour. -/
abbrev toModulePart (U : L.Subcomplex) : L ⟶ (modulePart U : SSet.{u}) :=
  Subcomplex.lift (lineAt moduleColourVertex L) (range_lineAt_le U)

omit [Quasicategory L] [IsSymmetricMonoidal q] in
include hA in
/-- The lines of a pointed action are extended, also over the base. -/
theorem isExtended_lines (hj : ∀ h, SSet.IsCofinal (toTargetSlice π P h))
    (f : nerve SmallFamily.{u} ⊗ L ⟶ V) (hfq : f ≫ q = smallProj (π ≫ t₀) p)
    (hf : IsAction π t₀ p q f) (hm : lineAt moduleColourVertex L ≫ f = π ≫ t₀ ≫ B)
    (w : (nerve SmallFamily.{u}) _⦋0⦌) :
    IsExtended P (lineAt w L ≫ f) ∧ IsExtended P ((lineAt w L ≫ f) ≫ q) := by
  refine ⟨?_, by rw [Category.assoc, hfq]; exact isExtended_baseLine π t₀ p P hj w⟩
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective w
  have hN : ∀ h, L.σ 0 h ∈ inertOver p (π ≫ t₀) := fun h => by
    change IsCoCartesianEdge p _
    rw [σ_naturality_apply]
    exact isCoCartesianEdge_σ inferInstance _
  have hs := hf.isStarAction hN
  rw [hm] at hs
  have e := hA (starPart.ι ▷ L ≫ f) (by rw [Category.assoc, hfq]) hs x
  rwa [show lineAt (starVertex x) L ≫ starPart.ι ▷ L ≫ f = lineAt (nerveEquiv.symm x) L ≫ f
    from SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl] at e

omit [Quasicategory L] [IsSymmetricMonoidal q] [InnerFibration p] in
include hB in
/-- At the module colour the lines are the algebra and are extended. -/
theorem isExtended_moduleLine (hj : ∀ h, SSet.IsCofinal (toTargetSlice π P h))
    (f : (modulePart (L.fullSubcomplex_o P) : SSet.{u}) ⟶ V)
    (hm : toModulePart (L.fullSubcomplex_o P) ≫ f = π ≫ t₀ ≫ B)
    (w : (Subcomplex.range (SSet.const moduleColourVertex :
      (Δ[0] : SSet.{u}) ⟶ nerve SmallFamily.{u}) : SSet.{u}) _⦋0⦌) :
    IsExtended P (lineAt w L ≫ Subcomplex.unionProd.ι₂ _ _ ≫ f) ∧
      IsExtended P ((lineAt w L ≫ Subcomplex.unionProd.ι₂ _ _ ≫ f) ≫ q) := by
  have e : lineAt w L ≫ Subcomplex.unionProd.ι₂ _ _ ≫ f = π ≫ t₀ ≫ B := by
    rw [← hm]
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun l => ?_
    refine congrArg (f.app d) (Subtype.ext (Prod.ext ?_ rfl))
    exact Squares.const_app_eq ((Subcomplex.range (SSet.const moduleColourVertex :
      (Δ[0] : SSet.{u}) ⟶ nerve SmallFamily.{u})).map
        (SimplexCategory.const d.unop ⦋0⦌ 0).op w.2) l
  rw [e]
  refine ⟨fun h => isExtendedAt_comp (hj h) _, ?_⟩
  rw [algebra_comp π t₀ p q B hB]
  exact isExtended_baseLine π t₀ p P hj _

omit [Quasicategory L] [IsSymmetricMonoidal q] [InnerFibration p] in
/-- Extended lines are kept by homotopies with invertible components. -/
theorem isExtended_lines_end (H : (nerve SmallFamily.{u} ⊗ L) ⊗ Δ[1] ⟶ V)
    (hH : ∀ x, V.IsInvertibleEdge (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H)))
    (w : (nerve SmallFamily.{u}) _⦋0⦌)
    (h₀ : IsExtended P (lineAt w L ≫ ι₀ ≫ H) ∧ IsExtended P ((lineAt w L ≫ ι₀ ≫ H) ≫ q)) :
    IsExtended P (lineAt w L ≫ ι₁ ≫ H) ∧ IsExtended P ((lineAt w L ≫ ι₁ ≫ H) ≫ q) := by
  have hc : ∀ h : L _⦋0⦌, V.IsInvertibleEdge (SSet.yonedaEquiv
      (lift (SSet.const h) (𝟙 Δ[1]) ≫ lineAt w L ▷ Δ[1] ≫ H)) := fun h => by
    have e : lift (SSet.const h) (𝟙 Δ[1]) ≫ lineAt w L ▷ Δ[1] =
        lift (SSet.const ((w, h) : (nerve SmallFamily.{u} ⊗ L) _⦋0⦌)) (𝟙 Δ[1]) :=
      SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl
    rw [reassoc_of% e]
    exact hH (w, h)
  refine ⟨?_, ?_⟩
  · rw [← ι₁_comp_assoc]
    exact isExtended_end _ (by rw [ι₀_comp_assoc]; exact h₀.1) hc
  · have := isExtended_end (P := P) ((lineAt w L ▷ Δ[1] ≫ H) ≫ q)
      (by simpa only [Category.assoc, ι₀_comp_assoc] using h₀.2)
      fun h => by
        rw [← Category.assoc, SSet.yonedaEquiv_comp]
        exact LocalizationExistence.isInvertibleEdge_app q (hc h)
    simpa only [Category.assoc, ι₁_comp_assoc] using this

/-- A map whose lines are extended, also over the base. -/
abbrev HasExtendedLines (g : nerve SmallFamily.{u} ⊗ L ⟶ V) : Prop :=
  ∀ w, IsExtended P (lineAt w L ≫ g) ∧ IsExtended P ((lineAt w L ≫ g) ≫ q)

variable (P q) in
/-- Lines on the part with extended extensions, and extended lines at the module colour. -/
abbrev HasExtendableLines (g : (modulePart (L.fullSubcomplex_o P) : SSet.{u}) ⟶ V) : Prop :=
  (∀ w, ∃ G, (L.fullSubcomplex_o P).ι ≫ G = lineAt w _ ≫ Subcomplex.unionProd.ι₁ _ _ ≫ g ∧
      IsExtended P G ∧ IsExtended P (G ≫ q)) ∧
    ∀ w, IsExtended P (lineAt w L ≫ Subcomplex.unionProd.ι₂ _ _ ≫ g) ∧
      IsExtended P ((lineAt w L ≫ Subcomplex.unionProd.ι₂ _ _ ≫ g) ≫ q)

variable (P q) in
omit [IsSymmetricMonoidal q] [InnerFibration p] in
/-- Families with extendable lines extend to families with extended lines. -/
theorem extends_modulePart : ExtendsFamilies (modulePart (L.fullSubcomplex_o P)).ι
    (HasExtendedLines (q := q) (P := P)) (HasExtendableLines q P) :=
  (extends_lines P q).unionProd _

include hB hz hPz hA in
/-- A pointed action on the part has extendable lines. -/
theorem hasExtendableLines_of_action (hj : ∀ h, SSet.IsCofinal (toTargetSlice π P h))
    (f : (modulePart (L.fullSubcomplex_o P) : SSet.{u}) ⟶ V)
    (hfq : f ≫ q = (modulePart (L.fullSubcomplex_o P)).ι ≫ smallProj (π ≫ t₀) p)
    (hm : toModulePart (L.fullSubcomplex_o P) ≫ f = π ≫ t₀ ≫ B)
    (h₁ : IsActionOnPart π t₀ p q P (Subcomplex.unionProd.ι₁ _ _ ≫ f)) :
    HasExtendableLines q P f := by
  refine ⟨fun w => ?_, fun w => isExtended_moduleLine hB hj f hm w⟩
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective w
  refine exists_line_extension hB hz hPz hA hj _ ?_ ?_ h₁ x
  · rw [Category.assoc, hfq, Subcomplex.unionProd.ι₁_ι_assoc]
  · rw [← hm]
    exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

variable (π t₀ p q P B) in
/-- The pointed actions on the algebra. -/
abbrev IsActionWithAlgebra (g : nerve SmallFamily.{u} ⊗ L ⟶ V) : Prop :=
  IsAction π t₀ p q g ∧ lineAt moduleColourVertex L ≫ g = π ≫ t₀ ≫ B

variable (π t₀ p q P) in
/-- The maps that are pointed actions on the part. -/
abbrev IsActionThere (g : (modulePart (L.fullSubcomplex_o P) : SSet.{u}) ⟶ V) : Prop :=
  IsActionOnPart π t₀ p q P (Subcomplex.unionProd.ι₁ _ _ ≫ g)

include hB hz hPz hA in
/-- A map with extended lines that is a pointed action on the part is one on the algebra. -/
theorem isActionWithAlgebra_of_extended
    (hBc : ∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge q (B.app _ e))
    (f : nerve SmallFamily.{u} ⊗ L ⟶ V) (hfq : f ≫ q = smallProj (π ≫ t₀) p)
    (hm : toModulePart (L.fullSubcomplex_o P) ≫ (modulePart (L.fullSubcomplex_o P)).ι ≫ f =
      π ≫ t₀ ≫ B)
    (h₁ : IsActionThere π t₀ p q P ((modulePart (L.fullSubcomplex_o P)).ι ≫ f))
    (hK : HasExtendedLines (q := q) (P := P) f) :
    IsActionWithAlgebra π t₀ p q B f :=
  ⟨isAction_of_extended hB hz hPz hA hBc f hfq hm h₁ fun w => (hK w).1, hm⟩

include hB hz hPz hA in
/-- Pointed actions extend from the part with the module colour. -/
theorem hasExtensions_modulePart
    (hBc : ∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge q (B.app _ e))
    (hj : ∀ h, SSet.IsCofinal (toTargetSlice π P h)) :
    HasExtensions q (smallProj (π ≫ t₀) p) (modulePart (L.fullSubcomplex_o P)).ι
      (IsActionWithAlgebra π t₀ p q B) (IsActionThere π t₀ p q P)
      (lineAt moduleColourVertex L) (toModulePart _) (𝟙 L) (π ≫ t₀ ≫ B) := by
  have hS : ExtendsFamilies (modulePart (L.fullSubcomplex_o P)).ι
      (fun g : nerve SmallFamily.{u} ⊗ L ⟶ NFin.{u} => ∀ w, IsExtended P (lineAt w L ≫ g))
      (fun g => (∀ w, HasColimitsAlong (L.fullSubcomplex_o P).ι
          (lineAt w _ ≫ Subcomplex.unionProd.ι₁ _ _ ≫ g)) ∧
        ∀ w, IsExtended P (lineAt w L ≫ Subcomplex.unionProd.ι₂ _ _ ≫ g)) :=
    (extends_fullSubcomplex P).unionProd _
  have hlift : toModulePart (L.fullSubcomplex_o P) ≫ (modulePart (L.fullSubcomplex_o P)).ι =
      lineAt moduleColourVertex L := Subcomplex.lift_ι _ _
  rw [← hlift]
  refine hasExtensions_of_extends (P := IsActionWithAlgebra π t₀ p q B)
    (P₁ := IsActionThere π t₀ p q P) (m₁ := toModulePart _)
    IsSymmetricMonoidal.isCoCartesianFibration (extends_modulePart q P) hS
    (fun _ hf => ⟨fun w => hasColimitsAlong_restrict _ (hf w), fun w => hf w.1⟩)
    (fun f hfq hf w => isExtended_lines hA hj f hfq hf.1 hf.2 w)
    (fun f hfq hm h₁ => hasExtendableLines_of_action hB hz hPz hA hj f hfq hm h₁)
    (fun g hg w => (congrArg (IsExtended P) (Category.assoc (lineAt w L) g q)).mp (hg w).2)
    (fun w => isExtended_baseLine π t₀ p P hj w)
    (fun H h₀ hH w => isExtended_lines_end H hH w (h₀ w))
    (isActionWithAlgebra_of_extended hB hz hPz hA hBc)

include hB hz hPz hA in
/-- **Pointed actions extend from the part.** -/
theorem hasExtensions_fullPart
    (hBc : ∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge q (B.app _ e))
    (hj : ∀ h, SSet.IsCofinal (toTargetSlice π P h)) :
    HasExtensions q (nerve SmallFamily.{u} ◁ π ≫ nerve SmallFamily.{u} ◁ t₀ ≫
        smashProj smallEnvelope p)
      (nerve SmallFamily.{u} ◁ (L.fullSubcomplex_o P).ι) (IsAction π t₀ p q)
      (IsActionOnPart π t₀ p q P) (lineAt moduleColourVertex L) (lineAt moduleColourVertex _)
      (L.fullSubcomplex_o P).ι (π ≫ t₀ ≫ B) := by
  intro T₀ T i _ f₀ f₁ h₀q h₁q hc hm₀ hm₁ hP₀ hP₁
  rw [← MonoidalCategory.whiskerLeft_comp_assoc] at h₀q h₁q ⊢
  obtain ⟨f, hfq, hfU, hfm⟩ := exists_partValues (L.fullSubcomplex_o P) f₁ h₁q hm₁
    (algebra_comp π t₀ p q B hB)
  have hm : ∀ t, lineAt moduleColourVertex L ≫ lift (𝟙 _) (SSet.const t) ≫ f₀ = π ≫ t₀ ≫ B :=
    fun t => by
      have e : lineAt moduleColourVertex L ≫ lift (𝟙 _) (SSet.const t) =
          lift (𝟙 L) (SSet.const t) ≫ lineAt moduleColourVertex L ▷ T₀ := by
        rw [comp_lift, lift_whiskerRight, Category.comp_id, Category.id_comp, comp_const]
      rw [reassoc_of% e, hm₀, lift_fst_assoc, Category.id_comp]
  obtain ⟨g, hgq, hgj, hgi, hgm, hgP⟩ := hasExtensions_modulePart hB hz hPz hA hBc hj i f₀ f
    h₀q hfq (SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨⟨⟨x, l⟩, hx⟩, s⟩ => by
      rcases id ((Subcomplex.mem_unionProd_iff _ _ _).1 hx) with hl | hl
      · refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hfU d)
          (((x, ⟨l, hl⟩), i.app d s) : ((nerve SmallFamily.{u} ⊗
            (L.fullSubcomplex_o P : SSet.{u})) ⊗ T).obj d) :).symm
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hc d)
          (((x, ⟨l, hl⟩), s) : ((nerve SmallFamily.{u} ⊗
            (L.fullSubcomplex_o P : SSet.{u})) ⊗ T₀).obj d)
      · obtain rfl := Squares.const_app_eq hl l
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app hm₀ d)
          ((l, s) : (L ⊗ T₀).obj d)).trans ?_
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app hfm d)
          ((l, i.app d s) : (L ⊗ T).obj d)).symm)
    hm₀ (by rw [hfm, Category.id_comp]) (fun t => ⟨hP₀ t, hm t⟩) fun t => by
      have e : Subcomplex.unionProd.ι₁ _ (L.fullSubcomplex_o P) ≫
          lift (𝟙 _) (SSet.const t) ≫ f = lift (𝟙 _) (SSet.const t) ≫ f₁ := by
        rw [← hfU]
        exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl
      exact Eq.mpr (congrArg (IsActionOnPart π t₀ p q P) e) (hP₁ t)
  refine ⟨g, hgq, ?_, hgi, hgm, fun t => (hgP t).1⟩
  rw [← hfU, ← hgj, ← comp_whiskerRight_assoc, Subcomplex.unionProd.ι₁_ι]

end Base

end FieldTheoryResults.DefectTriple.LineExtensions

end
