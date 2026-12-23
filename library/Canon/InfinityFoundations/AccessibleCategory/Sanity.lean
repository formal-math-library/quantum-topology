import Canon.InfinityFoundations.AccessibleCategory
import Canon.InfinityFoundations.SmallColimits
import Canon.InfinityCat.Equivalence.Sanity
import Canon.AlgebraicTopology.Quasicategory.IndCompletion.Sanity
import Canon.AlgebraicTopology.Quasicategory.PresheafCategory.Sanity
import Canon.Lemmas.InfinityCat.ColimitInterchange
import Canon.Lemmas.InfinityCat.DiscreteDiagram
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.Stable.FullInclusion
import Canon.Lemmas.InfinityCat.Transport.Equivalence
import Canon.Lemmas.SSet.CodiscreteHomotopy
import Canon.Lemmas.SSet.CommaNerve
import Canon.Lemmas.SSet.UliftEquivalence

/-!
# Tests for accessible infinity-categories

* Being equivalent is reflexive on infinity-categories and symmetric, does not see the universe,
  contains the equivalences of one universe and holds of nothing that is not a quasicategory.
  The category with two uniquely isomorphic objects is equivalent to the point, two points are
  not, and neither is `{0 < 1}`.
* `Ind_κ` of a small infinity-category is accessible: so is `Ind_ω` of the natural numbers, which
  has an object that is not representable.  Accessibility passes along equivalences.
* The empty infinity-category is accessible although it does not have all small colimits.
* As soon as presheaves have small colimits, an accessible infinity-category has `κ`-filtered
  colimits for some `κ`.  So the category with one object and an idempotent that does not split is
  not accessible, although it is small.
* An accessible infinity-category has no very large family of objects without edges between
  them, as its objects are presheaves on a small infinity-category.  So the discrete
  infinity-category on such a large set is not accessible, and neither is a simplicial set that
  is not a quasicategory.
-/

namespace InfinityCat.AccessibleCategorySanity

universe w v u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

noncomputable section

/-! ### Equivalent infinity-categories -/

/-- Infinity-categories with isomorphic lifts are equivalent. -/
theorem isEquivalentTo_of_iso {C : SSet.{u}} {D : SSet.{v}} [C.Quasicategory] [D.Quasicategory]
    (e : uliftFunctor.{v, u}.obj C ≅ uliftFunctor.{u, v}.obj D) : IsEquivalentTo C D :=
  ⟨e.hom, EquivalenceSanity.isEquivalence_of_iso e⟩

/-- Every infinity-category is equivalent to itself. -/
theorem isEquivalentTo_refl (C : SSet.{u}) [C.Quasicategory] : IsEquivalentTo C C :=
  isEquivalentTo_of_iso (Iso.refl _)

/-- An infinity-category is equivalent to its lift to a larger universe. -/
theorem isEquivalentTo_uliftFunctor (C : SSet.{u}) [C.Quasicategory] :
    IsEquivalentTo C (uliftFunctor.{v}.obj C) :=
  isEquivalentTo_of_iso (NatIso.ofComponents
    (fun _ => (Equiv.ulift.trans (Equiv.ulift.trans Equiv.ulift).symm).toIso) fun _ => rfl)

/-- A simplicial set that is equivalent to something is a quasicategory, and so is the other. -/
theorem quasicategory_of_isEquivalentTo {C : SSet.{u}} {D : SSet.{v}} (h : IsEquivalentTo C D) :
    C.Quasicategory ∧ D.Quasicategory := by
  obtain ⟨F, hC, hD, -⟩ := h
  exact ⟨(Ulift.quasicategory_iff C).1 hC, (Ulift.quasicategory_iff D).1 hD⟩

/-- Being equivalent is symmetric. -/
theorem isEquivalentTo_symm {C : SSet.{u}} {D : SSet.{v}} (h : IsEquivalentTo C D) :
    IsEquivalentTo D C := by
  obtain ⟨F, hC, hD, G, h₁, h₂⟩ := h
  exact ⟨G, hD, hC, F, h₂.symm, h₁.symm⟩

/-- A simplicial set and itself in its own universe. -/
def uliftSelfIso (C : SSet.{u}) : uliftFunctor.{u, u}.obj C ≅ C :=
  NatIso.ofComponents (fun _ => Equiv.ulift.toIso) fun _ => rfl

/-- In one universe, being equivalent is the existence of an equivalence. -/
theorem isEquivalentTo_iff {C D : SSet.{u}} :
    IsEquivalentTo C D ↔ ∃ F : C ⟶ D, IsEquivalence F :=
  ⟨fun ⟨_, hF⟩ => ⟨_, hF.iso_comp_iso (uliftSelfIso C).symm (uliftSelfIso D)⟩,
    fun ⟨_, hF⟩ => ⟨_, hF.iso_comp_iso (uliftSelfIso C) (uliftSelfIso D).symm⟩⟩

/-- The category with two uniquely isomorphic objects is equivalent to the point, without being
isomorphic to it. -/
theorem isEquivalentTo_codiscrete_point :
    IsEquivalentTo (nerve (Codiscrete Bool)) (nerve (Fin 1)) ∧
      IsEmpty (nerve (Codiscrete Bool) ≅ nerve (Fin 1)) := by
  refine ⟨isEquivalentTo_iff.2
    ⟨_, EquivalenceSanity.isEquivalence_nerveMap_codiscreteToPoint⟩, ⟨fun e => ?_⟩⟩
  let q : Bool → (nerve (Fin 1)) _⦋0⦌ := fun b =>
    e.hom.app (op ⦋0⦌) (nerveEquiv.symm (⟨b⟩ : Codiscrete Bool))
  have hq : q true = q false := nerveEquiv.injective (Subsingleton.elim _ _)
  have h : (true : Bool) = false := congrArg Codiscrete.as
    (nerveEquiv.symm.injective ((e.app (op ⦋0⦌)).toEquiv.injective hq))
  exact Bool.noConfusion h

/-- An equivalence gives a map on objects under which objects with one image are joined by an
edge. -/
theorem exists_vertexMap_of_isEquivalentTo {C : SSet.{u}} {D : SSet.{v}} (h : IsEquivalentTo C D) :
    ∃ f : C _⦋0⦌ → D _⦋0⦌, ∀ a b, f a = f b → Nonempty (Edge a b) := by
  obtain ⟨F, hC, hD, G, h₁, -⟩ := h
  refine ⟨fun a => (F.app _ (ULift.up a)).down, fun a b hab => ?_⟩
  have hF : F.app _ (ULift.up a) = F.app _ (ULift.up b) := ULift.ext _ _ hab
  obtain ⟨ea, -⟩ := EquivalenceSanity.exists_invertible_edge_of_areNaturallyEquivalent h₁
    (ULift.up a)
  obtain ⟨eb, g, -, -⟩ := EquivalenceSanity.exists_invertible_edge_of_areNaturallyEquivalent h₁
    (ULift.up b)
  have he : (F ≫ G).app _ (ULift.up a) = (F ≫ G).app _ (ULift.up b) :=
    congrArg (G.app (op ⦋0⦌)) hF
  obtain ⟨e, -⟩ := exists_compStruct ea
    (Edge.mk g.edge (g.src_eq.trans he.symm) g.tgt_eq)
  exact ⟨Edge.mk e.edge.down (congrArg ULift.down e.src_eq) (congrArg ULift.down e.tgt_eq)⟩

/-- In a discrete simplicial set the ends of an edge are equal. -/
theorem eq_of_edge {S : Type u} {a b : (DiscreteDiagram.sset S) _⦋0⦌} (e : Edge a b) : a = b :=
  e.src_eq.symm.trans e.tgt_eq

/-- Two points are not equivalent to one. -/
theorem not_isEquivalentTo_two_points :
    ¬ IsEquivalentTo (DiscreteDiagram.sset Bool) (nerve (Fin 1)) := fun h => by
  obtain ⟨f, hf⟩ := exists_vertexMap_of_isEquivalentTo h
  obtain ⟨e⟩ := hf true false (nerveEquiv.injective (Subsingleton.elim _ _))
  exact Bool.noConfusion (eq_of_edge e)

/-- The interval `{0 < 1}` is not equivalent to the point. -/
theorem not_isEquivalentTo_interval_point :
    ¬ IsEquivalentTo (nerve (Fin 2)) (nerve (Fin 1)) := fun h => by
  obtain ⟨f, hf⟩ := exists_vertexMap_of_isEquivalentTo h
  obtain ⟨e⟩ := hf (nerveEquiv.symm 1) (nerveEquiv.symm 0)
    (nerveEquiv.injective (Subsingleton.elim _ _))
  have h10 := leOfHom (nerve.homEquiv e)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h10
  exact absurd h10 (by decide)

/-- Equivalence is transitive. -/
theorem isEquivalentTo_trans {C D E : SSet.{u}} (h : IsEquivalentTo C D)
    (h' : IsEquivalentTo D E) : IsEquivalentTo C E := by
  obtain ⟨F, hF⟩ := isEquivalentTo_iff.1 h
  obtain ⟨G, hG⟩ := isEquivalentTo_iff.1 h'
  exact isEquivalentTo_iff.2 ⟨_, hF.comp hG⟩

/-! ### Accessible infinity-categories -/

/-- An accessible infinity-category is a quasicategory. -/
theorem quasicategory_of_isAccessible {C : SSet.{u}} (h : IsAccessible.{w} C) :
    C.Quasicategory := by
  obtain ⟨κ, hκ, D, -, -, hCD⟩ := h
  exact (quasicategory_of_isEquivalentTo hCD).1

/-- `Ind_κ` of a simplicial set is a quasicategory. -/
theorem quasicategory_indCategory (D : SSet.{w + 1}) (κ : Cardinal.{w}) (hκ : κ.IsRegular) :
    (indCategory D κ hκ : SSet.{w + 1}).Quasicategory := by
  have := PresheafCategorySanity.quasicategory_presheaves.{w} D
  have h : ∀ S : (presheaves.{w} D) _⦋0⦌ → Prop,
      SSet.fullSubcomplex _ S = InfinityCat.fullSubcomplex _ {x | S x} := fun S => rfl
  unfold indCategory
  rw [h]
  exact InfinityCat.quasicategory_fullSubcomplex _

/-- Example: the `κ`-filtered cocompletion of a small infinity-category is accessible. -/
theorem isAccessible_indCategory (D : SSet.{w + 1}) [D.Quasicategory]
    (hD : ∀ n, Small.{w} (D.obj n)) (κ : Cardinal.{w}) (hκ : κ.IsRegular) :
    IsAccessible.{w} (indCategory D κ hκ : SSet.{w + 1}) :=
  have := quasicategory_indCategory D κ hκ
  ⟨κ, hκ, D, inferInstance, hD, isEquivalentTo_refl _⟩

/-- Example: `Ind_ω` of the natural numbers is accessible, and the point presheaf is an object
of it that is not representable, the colimit of the chain of the representable ones. -/
theorem isAccessible_indCategory_nat :
    IsAccessible.{w} (indCategory PresheafChain.N.{w} Cardinal.aleph0
        Cardinal.isRegular_aleph0 : SSet.{w + 1}) ∧
      IndCompletionSanity.pointPresheaf PresheafChain.N.{w} ∈
        (indCategory PresheafChain.N.{w} Cardinal.aleph0 Cardinal.isRegular_aleph0).obj (op ⦋0⦌) ∧
      ¬ presheaves.IsRepresentable (IndCompletionSanity.pointPresheaf PresheafChain.N.{w}) :=
  ⟨isAccessible_indCategory _ IndCompletionSanity.small_chain _ _,
    IndCompletionSanity.pointPresheaf_chain_mem,
    IndCompletionSanity.not_isRepresentable_pointPresheaf_chain⟩

/-- Accessibility passes along equivalences. -/
theorem isAccessible_of_isEquivalence {C C' : SSet.{u}} {F : C ⟶ C'} (hF : IsEquivalence F)
    (h : IsAccessible.{w} C') : IsAccessible.{w} C := by
  obtain ⟨κ, hκ, D, hD, hs, G, hG⟩ := h
  exact ⟨κ, hκ, D, hD, hs, _, (Ulift.isEquivalence_map hF).comp hG⟩

/-- Infinity-categories without objects are equivalent. -/
theorem isEquivalentTo_of_isEmpty {C : SSet.{u}} {D : SSet.{v}} [C.Quasicategory]
    [D.Quasicategory] (hC : IsEmpty (C _⦋0⦌)) (hD : IsEmpty (D _⦋0⦌)) : IsEquivalentTo C D := by
  have hC' : IsEmpty ((uliftFunctor.{v, u}.obj C) _⦋0⦌) := ⟨fun x => hC.false x.down⟩
  have hD' : IsEmpty ((uliftFunctor.{u, v}.obj D) _⦋0⦌) := ⟨fun x => hD.false x.down⟩
  exact isEquivalentTo_of_iso ⟨fromOfIsEmptyVertices hC' _, fromOfIsEmptyVertices hD' _,
    hom_ext_of_isEmpty_vertices hC' _ _, hom_ext_of_isEmpty_vertices hD' _ _⟩

/-- The empty infinity-category is accessible and does not have all small colimits, so
accessibility is weaker than presentability. -/
theorem isAccessible_empty_and_not_hasSmallColimits :
    IsAccessible.{w} (DiscreteDiagram.sset PEmpty.{u + 1}) ∧
      ¬ HasSmallColimits.{w} (DiscreteDiagram.sset PEmpty.{u + 1}) := by
  have := kanComplex_const PEmpty.{u + 1}
  have := kanComplex_const PEmpty.{w + 2}
  refine ⟨⟨Cardinal.aleph0, Cardinal.isRegular_aleph0, DiscreteDiagram.sset PEmpty.{w + 2},
    inferInstance, fun _ => inferInstanceAs (Small.{w} PEmpty.{w + 2}), ?_⟩, fun h => ?_⟩
  · have := quasicategory_indCategory.{w} (DiscreteDiagram.sset PEmpty.{w + 2}) Cardinal.aleph0
      Cardinal.isRegular_aleph0
    have : IsEmpty ((DiscreteDiagram.sset PEmpty.{w + 2}) _⦋0⦌) :=
      inferInstanceAs (IsEmpty PEmpty.{w + 2})
    exact isEquivalentTo_of_isEmpty ⟨fun x => (x : PEmpty).elim⟩ ⟨fun F =>
      IndCompletionSanity.not_mem_of_isEmpty_vertices (C := DiscreteDiagram.sset PEmpty.{w + 2})
        Cardinal.isRegular_aleph0 F.1 F.2⟩
  · obtain ⟨c, -⟩ := h (DiscreteDiagram.sset PEmpty.{u + 1})
      (fun _ => inferInstanceAs (Small.{w} PEmpty.{u + 1})) (𝟙 _)
    exact (coconeApex c : PEmpty).elim

/-- Non-example: the horn `Λ[2, 1]`, which is not a quasicategory, is not accessible and not
equivalent to itself. -/
theorem not_isAccessible_and_not_isEquivalentTo_horn :
    ¬ IsAccessible.{w} (Λ[2, 1] : SSet.{u}) ∧
      ¬ IsEquivalentTo (Λ[2, 1] : SSet.{u}) (Λ[2, 1] : SSet.{u}) :=
  ⟨fun h => EquivalenceSanity.not_quasicategory_horn_two_one (quasicategory_of_isAccessible h),
    fun h => EquivalenceSanity.not_quasicategory_horn_two_one (quasicategory_of_isEquivalentTo h).1⟩

/-- In `Ind_κ` of a small infinity-category every small `κ`-filtered diagram has a colimit, as
presheaves have one. -/
theorem exists_isColimitCocone_indCategory (D : SSet.{w + 1}) [D.Quasicategory]
    (hP : HasSmallColimits.{w} (presheaves.{w} D)) (κ : Cardinal.{w}) (hκ : κ.IsRegular)
    {K : SSet.{w + 1}}
    (hK : ∀ n, Small.{w} (K.obj n)) (hKf : SSet.IsCardinalFiltered κ K)
    (p : K ⟶ (indCategory D κ hκ : SSet.{w + 1})) :
    ∃ c : (coconeSpace p) _⦋0⦌, SSet.IsColimitCocone c := by
  obtain ⟨d, hd⟩ := hP K hK (p ≫ (indCategory D κ hκ).ι)
  have hm : coconeApex d ∈ (indCategory D κ hκ).obj (op ⦋0⦌) :=
    IndCompletionSanity.coconeApex_mem hκ hK hKf hd fun k => (p.app _ k).2
  have hfull : IsFullInclusion (indCategory D κ hκ).ι := by
    unfold indCategory
    exact isFullInclusion_fullSubcomplex _
  obtain ⟨c, -, -, hc⟩ := hfull.exists_isColimitCocone p hd (x := ⟨coconeApex d, hm⟩) rfl
  exact ⟨c, hc⟩

/-- An accessible infinity-category has small `κ`-filtered colimits for some regular `κ`, given
that the presheaves on every infinity-category have small colimits (Lurie, Corollary 5.1.2.4). -/
theorem exists_cardinal_filtered_colimits
    (hP : ∀ D : SSet.{w + 1}, D.Quasicategory → HasSmallColimits.{w} (presheaves.{w} D))
    {C : SSet.{w + 1}} (h : IsAccessible.{w} C) :
    ∃ κ : Cardinal.{w}, κ.IsRegular ∧ ∀ (K : SSet.{w + 1}), (∀ n, Small.{w} (K.obj n)) →
      SSet.IsCardinalFiltered κ K →
        ∀ p : K ⟶ C, ∃ c : (coconeSpace p) _⦋0⦌, SSet.IsColimitCocone c := by
  have := quasicategory_of_isAccessible h
  obtain ⟨κ, hκ, D, hD, -, he⟩ := h
  obtain ⟨F, hF⟩ := isEquivalentTo_iff.1 he
  refine ⟨κ, hκ, fun K hK hKf p => ?_⟩
  obtain ⟨Z, a, b, i, ha, hb, hia, rfl⟩ := hF.exists_trivialFibrations
  have := quasicategory_indCategory D κ hκ
  have : Quasicategory Z := quasicategory_of_trivialFibrations hb
  obtain ⟨c', hc'⟩ := exists_isColimitCocone_indCategory D (hP D hD) κ hκ hK hKf ((p ≫ i) ≫ b)
  obtain ⟨s, hs⟩ := SSet.exists_section_of_trivialFibrations hb
  obtain ⟨c, hc, hx⟩ := exists_cocone_lift hb rfl c' _
    (congrArg (fun φ => φ.app (op ⦋0⦌) (coconeApex c')) hs)
  have hc₁ : SSet.IsColimitCocone c :=
    (isColimitCocone_sset_iff_of_trivialFibration hb hc
      (hx ▸ congrArg (fun φ => φ.app (op ⦋0⦌) (coconeApex c')) hs)).1 hc'
  obtain ⟨d, hd, hy⟩ := exists_cocone_map a c
  have e : (p ≫ i) ≫ a = p := by rw [Category.assoc, hia, Category.comp_id]
  exact e ▸ ⟨d, (isColimitCocone_sset_iff_of_trivialFibration ha hd hy).2 hc₁⟩

/-- The category with one object, the identity and one more, idempotent, endomorphism `0`. -/
abbrev IdempotentCategory : Type (w + 1) := AsSmall.{w + 1} (SingleObj (Fin 2))

/-- The element of the monoid that a morphism is. -/
abbrev elementOf {x y : IdempotentCategory.{w}} (f : x ⟶ y) : Fin 2 := ULift.down f

/-- All objects are equal. -/
theorem eq_star (x : IdempotentCategory.{w}) : x = ⟨SingleObj.star (Fin 2)⟩ :=
  ULift.ext _ _ rfl

/-- A morphism is determined by its element. -/
theorem heq_of_elementOf {x y x' y' : IdempotentCategory.{w}} {f : x ⟶ y} {g : x' ⟶ y'}
    (h : elementOf f = elementOf g) : HEq f g := by
  obtain rfl := (eq_star x').trans (eq_star x).symm
  obtain rfl := (eq_star y').trans (eq_star y).symm
  exact heq_of_eq (ULift.ext _ _ h)

/-- The endomorphism `0` absorbs all. -/
theorem comp_zero {x y z : IdempotentCategory.{w}} (f : x ⟶ y) :
    f ≫ (⟨(0 : Fin 2)⟩ : y ⟶ z) = (⟨(0 : Fin 2)⟩ : x ⟶ z) :=
  ULift.ext _ _ (zero_mul (elementOf f))

/-- Non-example: a small infinity-category with an idempotent that does not split is not
accessible.  It is `κ`-filtered for every `κ`, and its identity diagram has no colimit.  So being
small, or a full subcategory of presheaves on a small infinity-category, is not enough. -/
theorem not_isAccessible_idempotent
    (hP : ∀ D : SSet.{w + 1}, D.Quasicategory → HasSmallColimits.{w} (presheaves.{w} D)) :
    (nerve IdempotentCategory.{w}).Quasicategory ∧
      (∀ n, Small.{w} ((nerve IdempotentCategory.{w}).obj n)) ∧
        ¬ IsAccessible.{w} (nerve IdempotentCategory.{w}) := by
  have hsmall : ∀ n, Small.{w} ((nerve IdempotentCategory.{w}).obj n) := fun n => by
    refine small_of_injective (f := fun F : ComposableArrows IdempotentCategory.{w} n.unop.len =>
      fun (i j : Fin (n.unop.len + 1)) (h : i ≤ j) => elementOf (F.map (homOfLE h)))
      fun F G h => ?_
    exact CategoryTheory.Functor.hext (fun _ => (eq_star _).trans (eq_star _).symm) fun i j g =>
      heq_of_elementOf (congrFun (congrFun (congrFun h i) j) (leOfHom g))
  refine ⟨inferInstance, hsmall, fun hA => ?_⟩
  obtain ⟨κ, -, hκ⟩ := exists_cardinal_filtered_colimits hP hA
  obtain ⟨c, hc⟩ := hκ (nerve IdempotentCategory.{w}) hsmall
    ⟨inferInstance, fun A p _ => by
      obtain ⟨h, h₀, h₁, -⟩ := exists_cocone_of_legs.{w + 1, w + 1} p
        (⟨SingleObj.star (Fin 2)⟩ : IdempotentCategory.{w}) (fun _ => ⟨(0 : Fin 2)⟩)
        fun e => comp_zero _
      exact ⟨(SSet.exists_coconeCylinder_eq h _ h₀ h₁).choose⟩⟩ (𝟙 _)
  obtain ⟨a, α, ha, hα, hcomp⟩ := exists_legs_of_cocone.{w + 1, w + 1}
    (coconeCylinder c) (ι₀_coconeCylinder c)
    (coconeApex c) (ι₁_coconeCylinder c)
  have hU := isColimitCocone_of_sset hc
  rw [ha] at hU
  have U := (isColimitCocone_nerve_iff_of_legs.{w + 1, w + 1}
    (coconeCylinder c) (ι₀_coconeCylinder c)
    ((ι₁_coconeCylinder c).trans (congrArg SSet.const ha)) hα).1 hU
  obtain ⟨f, -, hf⟩ := U a (fun _ => ⟨(0 : Fin 2)⟩) fun e => comp_zero _
  have hα₀ : ∀ k, α k = ⟨(0 : Fin 2)⟩ := fun k => by
    obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective k
    have h := hcomp (nerve.edgeMk (⟨(0 : Fin 2)⟩ : x ⟶ x))
    refine ULift.ext _ _ ?_
    refine (congrArg ULift.down h).symm.trans ?_
    exact mul_zero (elementOf (α (nerveEquiv.symm x)))
  have h₀ := hf ⟨(0 : Fin 2)⟩ fun k => comp_zero _
  have h₁ := hf ⟨(1 : Fin 2)⟩ fun k => ULift.ext _ _
    ((one_mul (elementOf (α k))).trans (congrArg elementOf (hα₀ k)))
  exact (show (0 : Fin 2) ≠ 1 by decide) (congrArg elementOf (h₀.trans h₁.symm))

/-- The objects of an accessible infinity-category are presheaves on a small infinity-category.
So some fixed set is too large to index, in any of them, objects of which no two are joined by
an edge. -/
theorem exists_bound : ∃ X : Type (w + 1), ∀ (C : SSet.{w + 1}), IsAccessible.{w} C →
    ∀ x : X → C _⦋0⦌, ∃ a b, a ≠ b ∧ Nonempty (Edge (x a) (x b)) := by
  refine ⟨Set (Σ ι : Type w, ι → Σ n, kanComplexNerve.{w}.obj n), fun C hC x => ?_⟩
  obtain ⟨κ, hκ, D, -, hD, hCD⟩ := hC
  obtain ⟨f, hf⟩ := exists_vertexMap_of_isEquivalentTo hCD
  have : ∀ n, Small.{w} (D.op.obj n) := fun n => hD _
  let ι : Type w := Shrink.{w} (Σ n, D.op.obj n)
  let g : (indCategory D κ hκ : SSet.{w + 1}) _⦋0⦌ →
      (Σ ι : Type w, ι → Σ n, kanComplexNerve.{w}.obj n) :=
    fun F => ⟨ι, fun i => ⟨((equivShrink _).symm i).1,
      (homOfVertex F.1).app _ ((equivShrink _).symm i).2⟩⟩
  have hg : Function.Injective g := fun F F' h => by
    have h' := eq_of_heq (Sigma.mk.inj h).2
    refine Subtype.ext ((homOfVertex_bijective _ _).1 (SSet.hom_ext fun n => ?_))
    ext s
    have hs := congrFun h' (equivShrink _ ⟨n, s⟩)
    rw [Equiv.symm_apply_apply] at hs
    exact eq_of_heq (Sigma.mk.inj hs).2
  by_contra hx
  refine Function.cantor_injective (g ∘ f ∘ x) fun a b hab => ?_
  by_contra hne
  exact hx ⟨a, b, hne, hf _ _ (hg hab)⟩

/-- Non-example: for some set, the discrete infinity-category on it is not accessible. -/
theorem exists_quasicategory_not_isAccessible :
    ∃ S : Type (w + 1), (DiscreteDiagram.sset S).Quasicategory ∧
      ¬ IsAccessible.{w} (DiscreteDiagram.sset S) := by
  obtain ⟨X, hX⟩ := exists_bound.{w}
  have := kanComplex_const X
  refine ⟨X, inferInstance, fun h => ?_⟩
  obtain ⟨a, b, hne, ⟨e⟩⟩ := hX _ h id
  exact hne (eq_of_edge e)

end

end InfinityCat.AccessibleCategorySanity
