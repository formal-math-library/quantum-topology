import Canon.AlgebraicTopology.TQFT.FiniteGauge.Extended
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.CategoryTheory.Action
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

open CategoryTheory

noncomputable section

namespace ExtendedFiniteGaugeSanity

section Cor2

variable (F : Type) [Group F]

/-- `pt ← pt → BF`. -/
abbrev ptToBF : Groupoid.Correspondence.{0} (Discrete PUnit.{1}) (SingleObj F) :=
  ⟨Discrete PUnit.{1}, 𝟭 _, Functor.fromPUnit.{0} (SingleObj.star F)⟩

/-- `BF ← pt → pt`. -/
abbrev bFToPt : Groupoid.Correspondence.{0} (SingleObj F) (Discrete PUnit.{1}) :=
  ⟨Discrete PUnit.{1}, Functor.fromPUnit.{0} (SingleObj.star F), 𝟭 _⟩

/-- The objects of `pt ×^h_{BF} pt` are the elements of `F`. -/
def ptHofibEquiv : ((ptToBF F).comp (bFToPt F)).apex ≃ F where
  toFun c := Comma.hom (L := Functor.fromPUnit.{0} (SingleObj.star F))
    (R := Functor.fromPUnit.{0} (SingleObj.star F)) c
  invFun g := ⟨⟨PUnit.unit⟩, ⟨PUnit.unit⟩, g⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Teleman, Example 3.8: the homotopy fibre product `pt ×^h_{BF} pt` has `|F|` objects. -/
theorem card_apex_comp_ptToBF_bFToPt :
    Nat.card ((ptToBF F).comp (bFToPt F)).apex = Nat.card F :=
  Nat.card_congr (ptHofibEquiv F)

/-- `pt ×^h_{BF} pt` is discrete: an arrow only joins an object to itself. -/
theorem eq_of_hom_apex_comp_ptToBF_bFToPt (a b : ((ptToBF F).comp (bFToPt F)).apex)
    (φ : a ⟶ b) : a = b := by
  apply (ptHofibEquiv F).injective
  have w : 𝟙 (SingleObj.star F) ≫ (ptHofibEquiv F b : SingleObj.star F ⟶ SingleObj.star F) =
      (ptHofibEquiv F a : SingleObj.star F ⟶ SingleObj.star F) ≫ 𝟙 (SingleObj.star F) :=
    CommaMorphism.w φ
  rw [Category.id_comp, Category.comp_id] at w
  exact w.symm

/-- `B(ℤ)` (infinite automorphism group) is not a finite groupoid. -/
theorem not_isFinite_singleObj_int : ¬ Groupoid.IsFinite (SingleObj (Multiplicative ℤ)) :=
  fun h => @not_finite ℤ _
    (@Finite.of_equiv (Multiplicative ℤ) ℤ (h.finite_hom (SingleObj.star _) (SingleObj.star _))
      Multiplicative.toAdd)

/-- `BF` is a finite groupoid for a finite group `F`. -/
theorem isFinite_singleObj [Finite F] : Groupoid.IsFinite (SingleObj F) :=
  ⟨inferInstanceAs (Finite Unit), fun _ _ => inferInstanceAs (Finite F)⟩

/-- The discrete groupoid on `ℕ` is not a finite groupoid, although each of its hom-sets has at
most one element: finitely many objects are asked for as well. -/
theorem not_isFinite_discrete_nat : ¬ Groupoid.IsFinite (Discrete ℕ) :=
  fun h => @not_finite ℕ _ (@Finite.of_equiv ℕ (Discrete ℕ) h.finite discreteEquiv)

/-- The translation groupoid of `ℤ` acting on itself has exactly one arrow between any two of its
objects, so it is connected with trivial automorphism groups, and it has infinitely many objects:
it is not a finite groupoid. Finiteness is asked of the groupoid itself, where a reading up to
equivalence would take it for finite. -/
theorem not_isFinite_actionCategory_int :
    (∀ p q : ActionCategory (Multiplicative ℤ) (Multiplicative ℤ), Nonempty (Unique (p ⟶ q))) ∧
      ¬ Groupoid.IsFinite (ActionCategory (Multiplicative ℤ) (Multiplicative ℤ)) := by
  refine ⟨fun p q => ⟨?_⟩, fun h => ?_⟩
  · have key : ∀ m : Multiplicative ℤ, m • p.back = q.back ↔ m = q.back * p.back⁻¹ :=
      fun m => by rw [smul_eq_mul, eq_mul_inv_iff_mul_eq]
    have u : Unique {m : Multiplicative ℤ // m • p.back = q.back} :=
      ⟨⟨⟨q.back * p.back⁻¹, (key _).2 rfl⟩⟩, fun f => Subtype.ext ((key _).1 f.2)⟩
    exact (Equiv.cast (ActionCategory.hom_as_subtype _ _ p q)).unique
  · exact @not_finite ℤ _ (@Finite.of_equiv ℤ (ActionCategory (Multiplicative ℤ) (Multiplicative ℤ))
      h.finite ((ActionCategory.objEquiv (Multiplicative ℤ) (Multiplicative ℤ)).symm.trans
        Multiplicative.toAdd))

/-- Finiteness is not invariant enough to be missed by an equivalence: a groupoid equivalent to
`B(ℤ)` has an object with infinitely many automorphisms, so it is not finite. -/
theorem not_isFinite_of_equivalence_singleObj_int (G : Type) [Groupoid.{0} G]
    (e : G ≌ SingleObj (Multiplicative ℤ)) : ¬ Groupoid.IsFinite G := fun h =>
  @not_finite ℤ _ (@Finite.of_equiv (Multiplicative ℤ) ℤ
    (@Finite.of_equiv _ _ (h.finite_hom (e.inverse.obj (SingleObj.star _))
      (e.inverse.obj (SingleObj.star _))) e.fullyFaithfulInverse.homEquiv.symm)
    Multiplicative.toAdd)

end Cor2

section Quantize

variable (F : Type) [Group F]

/-- An arrow of `BF` as an element of `F`. -/
abbrev elt {x y : SingleObj F} (f : x ⟶ y) : F := f

/-- Iso classes of the homotopy fibre of the diagonal `BF → BF × BF` at `(⋆, ⋆)`. -/
abbrev IsoClassesHofibId : Type :=
  Quotient (isIsomorphicSetoid
    ((Groupoid.Correspondence.id (SingleObj F)).hofib (SingleObj.star F, SingleObj.star F)))

/-- `(a, b) ↦ a b⁻¹` identifies those iso classes with `F`. -/
def isoClassesHofibIdEquiv : IsoClassesHofibId F ≃ F where
  toFun := Quotient.lift (fun c => elt F c.hom.1 * (elt F c.hom.2)⁻¹) (by
    rintro a b ⟨e⟩
    have h1 : elt F b.hom.1 * elt F e.hom.left = elt F a.hom.1 :=
      congrArg Prod.fst (CostructuredArrow.w e.hom)
    have h2 : elt F b.hom.2 * elt F e.hom.left = elt F a.hom.2 :=
      congrArg Prod.snd (CostructuredArrow.w e.hom)
    change elt F a.hom.1 * (elt F a.hom.2)⁻¹ = elt F b.hom.1 * (elt F b.hom.2)⁻¹
    rw [← h1, ← h2]
    simp only [mul_inv_rev, mul_assoc, mul_inv_cancel_left])
  invFun g := Quotient.mk _ (CostructuredArrow.mk
    (S := (Groupoid.Correspondence.id (SingleObj F)).toProd) (Y := SingleObj.star F)
    (Prod.mkHom (show SingleObj.star F ⟶ SingleObj.star F from g)
      (show SingleObj.star F ⟶ SingleObj.star F from (1 : F))))
  left_inv := by
    rintro ⟨c⟩
    exact Quotient.sound (Nonempty.intro (CostructuredArrow.isoMk
      (@asIso (SingleObj F) _ (SingleObj.star F) c.left (elt F c.hom.2)⁻¹
        (IsIso.of_groupoid _))
      (Prod.ext rfl (mul_inv_cancel (elt F c.hom.2)))))
  right_inv g := by
    change g * (1 : F)⁻¹ = g
    rw [inv_one, mul_one]

/-- `Q(BF ← BF → BF)` at `(⋆, ⋆)`: the homotopy fibre has exactly `|F|` iso classes. -/
theorem card_isoClassesHofibId : Nat.card (IsoClassesHofibId F) = Nat.card F :=
  Nat.card_congr (isoClassesHofibIdEquiv F)

/-- The interval's value `A = ℂ⟨F⟩` has dimension `|F|`. -/
theorem finrank_intervalBimodule [Finite F] :
    Module.finrank ℂ ((FiniteGaugeTheory.intervalBimodule F).obj
      (Opposite.op (SingleObj.star F, SingleObj.star F))) = Nat.card F := by
  have : Finite (IsoClassesHofibId F) := Finite.of_equiv _ (isoClassesHofibIdEquiv F).symm
  have := Fintype.ofFinite (IsoClassesHofibId F)
  change Module.finrank ℂ (IsoClassesHofibId F → ℂ) = _
  rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, card_isoClassesHofibId]

/-- The arrow `(g, 1)` of `BF × BF` moves the class `h` of the homotopy fibre to `g h`. -/
theorem isoClassesHofibIdEquiv_hofibMap (g : F) (q : IsoClassesHofibId F) :
    isoClassesHofibIdEquiv F ((Groupoid.Correspondence.id (SingleObj F)).hofibMap
      (Prod.mkHom (show SingleObj.star F ⟶ SingleObj.star F from g) (𝟙 (SingleObj.star F))) q) =
      g * isoClassesHofibIdEquiv F q := by
  induction q using Quotient.inductionOn with | h c => ?_
  change elt F (c.hom.1 ≫ show SingleObj.star F ⟶ SingleObj.star F from g) *
    (elt F (c.hom.2 ≫ 𝟙 (SingleObj.star F)))⁻¹ = g * (elt F c.hom.1 * (elt F c.hom.2)⁻¹)
  rw [Category.comp_id]
  exact mul_assoc g _ _

/-- `Q(BF ← BF → BF)` is the regular bimodule: `(g, 1)` acts on `A = ℂ⟨F⟩` (functions on the
homotopy fibre `≃ F`) by left translation `φ ↦ (h ↦ φ (g h))`. -/
theorem intervalBimodule_map_apply (g : F) (φ : IsoClassesHofibId F → ℂ)
    (q : IsoClassesHofibId F) :
    ((FiniteGaugeTheory.intervalBimodule F).map (Quiver.Hom.op
      (Prod.mkHom (show SingleObj.star F ⟶ SingleObj.star F from g) (𝟙 (SingleObj.star F))))).hom
      φ q = φ ((isoClassesHofibIdEquiv F).symm (g * isoClassesHofibIdEquiv F q)) := by
  change φ _ = _
  congr 1
  apply (isoClassesHofibIdEquiv F).injective
  rw [Equiv.apply_symm_apply]
  exact isoClassesHofibIdEquiv_hofibMap F g q

/-- Degenerate case, the trivial group: `A = ℂ` with the trivial action. -/
theorem intervalBimodule_trivial [Subsingleton F] :
    Module.finrank ℂ ((FiniteGaugeTheory.intervalBimodule F).obj
      (Opposite.op (SingleObj.star F, SingleObj.star F))) = 1 ∧
    ∀ f : Opposite.op (SingleObj.star F, SingleObj.star F) ⟶
        Opposite.op (SingleObj.star F, SingleObj.star F),
      (FiniteGaugeTheory.intervalBimodule F).map f = 𝟙 _ := by
  have : Finite F := Finite.of_subsingleton
  refine ⟨by rw [finrank_intervalBimodule, Nat.card_unique], fun f => ?_⟩
  have hf : f = 𝟙 _ := Quiver.Hom.unop_inj
    (Prod.ext (Subsingleton.elim (α := F) _ _) (Subsingleton.elim (α := F) _ _))
  rw [hf, CategoryTheory.Functor.map_id]

/-- `pt ← BF → pt`. -/
abbrev bFOverPt : Groupoid.Correspondence.{0} (Discrete PUnit.{1}) (Discrete PUnit.{1}) :=
  ⟨SingleObj F, Functor.star (SingleObj F), Functor.star (SingleObj F)⟩

/-- `pt ← pt → pt`. -/
abbrev ptPt : Groupoid.Correspondence.{0} (Discrete PUnit.{1}) (Discrete PUnit.{1}) :=
  ⟨Discrete PUnit.{1}, 𝟭 _, 𝟭 _⟩

/-- The collapse 2-morphism `(pt ← BF → pt) ⇒ (pt ← pt → pt)`, apex `BF`. -/
def collapse : (bFOverPt F).Hom2 ptPt where
  apex := SingleObj F
  fst := 𝟭 _
  snd := Functor.star (SingleObj F)
  iso := Iso.refl _

/-- The base point of `pt × pt`. -/
abbrev basePt : Discrete PUnit.{1} × Discrete PUnit.{1} := (⟨PUnit.unit⟩, ⟨PUnit.unit⟩)

/-- The source of the relative homotopy fibre of the collapse. -/
abbrev CollapseFib (q : ptPt.hofib basePt) :=
  CostructuredArrow ((CostructuredArrow.mapNatIso (collapse F).iso).functor ⋙
    CostructuredArrow.pre (collapse F).snd ptPt.toProd basePt) q

/-- Arrows of the relative homotopy fibre of the collapse are the elements of `F`. -/
def collapseFibHomEquiv {q} (a b : CollapseFib F q) : (a ⟶ b) ≃ F where
  toFun φ := φ.left.left
  invFun g := CostructuredArrow.homMk (CostructuredArrow.homMk g
      (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)))
    (Comma.hom_ext _ _ (Subsingleton.elim _ _) (Subsingleton.elim _ _))
  left_inv _ := Comma.hom_ext _ _
    (Comma.hom_ext _ _ rfl (Subsingleton.elim _ _)) (Subsingleton.elim _ _)
  right_inv _ := rfl

/-- `Q` on 2-morphisms weighs by automorphisms: `Q(collapse)(1) = 1/|F|` (the groupoid
cardinality of `BF`). -/
theorem collapse_quantize_one [Finite F] (q) :
    (collapse F).quantize basePt (fun _ => 1) q = ((Nat.card F : ℂ))⁻¹ := by
  have hne : Nonempty (CollapseFib F q.out) := ⟨CostructuredArrow.mk (Y :=
    CostructuredArrow.mk (Y := SingleObj.star F) (𝟙 basePt))
    (CostructuredArrow.homMk (eqToHom (Subsingleton.elim _ _))
      (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)))⟩
  have hsub : ∀ c c' : Quotient (isIsomorphicSetoid (CollapseFib F q.out)), c = c' := by
    rintro ⟨a⟩ ⟨b⟩
    exact Quotient.sound (Nonempty.intro (asIso ((collapseFibHomEquiv F a b).symm 1)))
  obtain ⟨a⟩ := hne
  unfold Groupoid.Correspondence.Hom2.quantize Groupoid.pushPull
  rw [tsum_eq_single (Quotient.mk _ a) (fun c h => absurd (hsub c _) h),
    Nat.card_congr (collapseFibHomEquiv F _ _), mul_one]

end Quantize

section Cor2Hom2

variable (F : Type) [Group F]

/-- The 2-morphism `(pt ← pt → pt) ⇒ (pt ← BF → pt)`: apex `pt`, legs `id` and `⋆`. -/
def ptIntoBF : ptPt.Hom2 (bFOverPt F) where
  apex := Discrete PUnit.{1}
  fst := 𝟭 _
  snd := Functor.fromPUnit.{0} (SingleObj.star F)
  iso := Iso.refl _

/-- The 2-morphism `(pt ← BF → pt) ⇒ (pt ← pt → pt)`: apex `pt`, legs `⋆` and `id`. -/
def bFOntoPt : (bFOverPt F).Hom2 ptPt where
  apex := Discrete PUnit.{1}
  fst := Functor.fromPUnit.{0} (SingleObj.star F)
  snd := 𝟭 _
  iso := Iso.refl _

/-- The objects of the vertical composite `pt ×^h_{BF} pt` of the two 2-morphisms are the
elements of `F`. -/
def vcompApexEquiv : ((ptIntoBF F).vcomp (bFOntoPt F)).apex ≃ F where
  toFun c := Comma.hom (L := Functor.fromPUnit.{0} (SingleObj.star F))
    (R := Functor.fromPUnit.{0} (SingleObj.star F)) c
  invFun g := ⟨⟨PUnit.unit⟩, ⟨PUnit.unit⟩, g⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Teleman, Example 3.8 one level up: the vertical composite of `pt ⇒ BF` and `BF ⇒ pt` (both
with apex `pt`) has the homotopy fibre product `pt ×^h_{BF} pt` as apex, with `|F|` objects
(the strict fibre product would have one). -/
theorem card_apex_vcomp_ptIntoBF_bFOntoPt :
    Nat.card ((ptIntoBF F).vcomp (bFOntoPt F)).apex = Nat.card F :=
  Nat.card_congr (vcompApexEquiv F)

/-- The point as an object of `Cor_2`. -/
abbrev finPt : FinGroupoid.{0} where
  carrier := Discrete PUnit.{1}
  isFinite := ⟨inferInstance, fun _ _ => inferInstance⟩

/-- `BF` as an object of `Cor_2`, for a finite group `F`. -/
abbrev finBF [Finite F] : FinGroupoid.{0} where
  carrier := SingleObj F
  isFinite := isFinite_singleObj F

/-- `pt ← pt → BF` as a 1-morphism of `Cor_2`. -/
abbrev ptToBFHom [Finite F] : finPt.Hom (finBF F) where
  toCorrespondence := ptToBF F
  isFinite := finPt.isFinite

/-- `BF ← pt → pt` as a 1-morphism of `Cor_2`. -/
abbrev bFToPtHom [Finite F] : (finBF F).Hom finPt where
  toCorrespondence := bFToPt F
  isFinite := finPt.isFinite

/-- Teleman, Example 3.8 in `Cor_2` proper: for finite `F`, the composite 1-morphism
`pt → BF → pt` of finite groupoids has an apex with `|F|` objects. -/
theorem card_apex_finGroupoid_comp_ptToBF_bFToPt [Finite F] :
    Nat.card ((ptToBFHom F).comp (bFToPtHom F)).apex = Nat.card F :=
  Nat.card_congr (ptHofibEquiv F)

/-- `B(ℤ)` is not an object of `Cor_2`, and neither is any groupoid equivalent to it. -/
theorem not_exists_finGroupoid_equivalence_singleObj_int :
    ¬ ∃ G : FinGroupoid.{0}, Nonempty (G.carrier ≌ SingleObj (Multiplicative ℤ)) := by
  rintro ⟨G, ⟨e⟩⟩
  exact not_isFinite_of_equivalence_singleObj_int G.carrier e G.isFinite

/-- `pt ← B(ℤ) → pt` is not a 1-morphism of `Cor_2`: the apex of a 1-morphism is a finite
groupoid, so it is not equivalent to `B(ℤ)`. -/
theorem not_exists_hom_apex_equivalence_singleObj_int :
    ¬ ∃ X : finPt.Hom finPt, Nonempty (X.apex ≌ SingleObj (Multiplicative ℤ)) := by
  rintro ⟨X, ⟨e⟩⟩
  exact not_isFinite_of_equivalence_singleObj_int X.apex e X.isFinite

/-- A groupoid equivalent to the discrete groupoid on `ℕ` has infinitely many objects. -/
theorem infinite_of_equivalence_discrete_nat (G : Type) [Groupoid.{0} G] (e : G ≌ Discrete ℕ) :
    Infinite G :=
  Infinite.of_surjective (fun g => (e.functor.obj g).as) fun n =>
    ⟨e.inverse.obj ⟨n⟩, Discrete.eq_of_hom (e.counitIso.hom.app ⟨n⟩)⟩

/-- The discrete groupoid on `ℕ` is not an object of `Cor_2` either: its arrows are few, but it
has infinitely many objects, and so has every groupoid equivalent to it. -/
theorem not_exists_finGroupoid_equivalence_discrete_nat :
    ¬ ∃ G : FinGroupoid.{0}, Nonempty (G.carrier ≌ Discrete ℕ) := by
  rintro ⟨G, ⟨e⟩⟩
  have := infinite_of_equivalence_discrete_nat G.carrier e
  have := G.isFinite.finite
  exact not_finite G.carrier

/-- No 1-morphism of `Cor_2` has an apex equivalent to the discrete groupoid on `ℕ`. -/
theorem not_exists_hom_apex_equivalence_discrete_nat :
    ¬ ∃ X : finPt.Hom finPt, Nonempty (X.apex ≌ Discrete ℕ) := by
  rintro ⟨X, ⟨e⟩⟩
  have := infinite_of_equivalence_discrete_nat X.apex e
  have := X.isFinite.finite
  exact not_finite X.apex

/-- By contrast `pt ← B(ℤ) → pt` is a correspondence from the point to itself: a correspondence
carries no finiteness, and its apex may have arrows that neither leg sees, so it is more than a
relation between the two groupoids. -/
theorem exists_correspondence_apex_equivalence_singleObj_int :
    ∃ X : Groupoid.Correspondence.{0} (Discrete PUnit.{1}) (Discrete PUnit.{1}),
      Nonempty (X.apex ≌ SingleObj (Multiplicative ℤ)) :=
  ⟨bFOverPt (Multiplicative ℤ), ⟨CategoryTheory.Equivalence.refl⟩⟩

/-- The same holds among finite groupoids: `pt ← B(ℤ/2) → pt`, whose apex has an arrow other than
the identity that neither leg sees, is a correspondence from the point to itself. -/
theorem exists_correspondence_apex_equivalence_singleObj_zmod_two :
    ∃ X : Groupoid.Correspondence.{0} (Discrete PUnit.{1}) (Discrete PUnit.{1}),
      Nonempty (X.apex ≌ SingleObj (Multiplicative (ZMod 2))) :=
  ⟨bFOverPt (Multiplicative (ZMod 2)), ⟨CategoryTheory.Equivalence.refl⟩⟩

/-- The span `pt ← pt → {false, true}` that picks the point `b` of the discrete groupoid on the
two truth values. -/
abbrev ptToBool (b : Bool) : Groupoid.Correspondence.{0} (Discrete PUnit.{1}) (Discrete Bool) :=
  ⟨Discrete PUnit.{1}, 𝟭 _, (Functor.const _).obj (Discrete.mk b)⟩

/-- A 2-morphism lies over the target `Z` as well as over the source `Y`: the two spans from the
point to the two truth values that pick `true` and `false` agree over the point and differ over
the truth values, and every 2-morphism between them has an empty apex. -/
theorem isEmpty_apex_hom2_ptToBool (C : (ptToBool true).Hom2 (ptToBool false)) :
    IsEmpty C.apex :=
  ⟨fun c => Bool.noConfusion (Discrete.eq_of_hom (C.iso.hom.app c).2)⟩

end Cor2Hom2

section Cor2Unit

/-- For a functor `F : B ⥤ A` of groupoids, the projection `A ×^h_A B ⥤ B` from the homotopy
fibre product along the identity of `A` is an equivalence: an object `(a, b, f : a ⟶ F b)` is
isomorphic to `(F b, b, 𝟙)`, and a morphism is determined by its `B`-component. -/
theorem isEquivalence_comma_snd_id {A B : Type} [Groupoid.{0} A] [Groupoid.{0} B] (F : B ⥤ A) :
    (Comma.snd (𝟭 A) F).IsEquivalence := by
  have h1 : (Comma.snd (𝟭 A) F).Faithful :=
    ⟨fun {a b} f g h => by
      ext
      · have hf := f.w
        have hg := g.w
        have hr : f.right = g.right := h
        rw [← cancel_mono b.hom]
        exact hf.trans ((congrArg (fun r => a.hom ≫ F.map r) hr).trans hg.symm)
      · exact h⟩
  have h2 : (Comma.snd (𝟭 A) F).Full :=
    ⟨fun {a b} r => ⟨⟨a.hom ≫ F.map r ≫ inv b.hom, r, by simp⟩, rfl⟩⟩
  have h3 : (Comma.snd (𝟭 A) F).EssSurj :=
    ⟨fun b => ⟨⟨F.obj b, b, 𝟙 _⟩, ⟨Iso.refl _⟩⟩⟩
  exact {}

variable {Y Z : Type} [Groupoid.{0} Y] [Groupoid.{0} Z]
  {X X' X'' : Groupoid.Correspondence.{0} Y Z}

/-- The composite iso of a vertical composite, computed: at an object `(c, c', f : C.snd c ⟶
C'.fst c')` of the homotopy fibre product it is the iso of `C` at `c`, then the image of `f`,
then the iso of `C'` at `c'`. -/
theorem vcomp_iso_hom_app (C : X.Hom2 X') (C' : X'.Hom2 X'') (c : (C.vcomp C').apex) :
    (C.vcomp C').iso.hom.app c =
      C.iso.hom.app c.left ≫ X'.toProd.map c.hom ≫ C'.iso.hom.app c.right :=
  rfl

/-- The composite iso of `id ∘ C`, computed: at an object `(a, b, f : a ⟶ C.fst b)` of the
homotopy fibre product it is the image of `f` followed by the iso of `C` at `b`. -/
theorem vcomp_id_iso_hom_app (C : X.Hom2 X')
    (c : ((Groupoid.Correspondence.Hom2.id X).vcomp C).apex) :
    ((Groupoid.Correspondence.Hom2.id X).vcomp C).iso.hom.app c =
      X.toProd.map c.hom ≫ C.iso.hom.app c.right :=
  Category.id_comp _

/-- The unit law of vertical composition, up to equivalence: the apex of `id ∘ C` is equivalent
to the apex of `C`, compatibly with both legs (up to isomorphisms `α`, `β`) and with the
structure isos. -/
theorem exists_equivalence_vcomp_id (C : X.Hom2 X') :
    ∃ (e : ((Groupoid.Correspondence.Hom2.id X).vcomp C).apex ≌ C.apex)
      (α : ((Groupoid.Correspondence.Hom2.id X).vcomp C).fst ≅ e.functor ⋙ C.fst)
      (β : e.functor ⋙ C.snd ≅ ((Groupoid.Correspondence.Hom2.id X).vcomp C).snd),
      ∀ c, ((Groupoid.Correspondence.Hom2.id X).vcomp C).iso.hom.app c =
        X.toProd.map (α.hom.app c) ≫ C.iso.hom.app (e.functor.obj c) ≫
          X'.toProd.map (β.hom.app c) := by
  have := isEquivalence_comma_snd_id C.fst
  refine ⟨(Comma.snd (𝟭 X.apex) C.fst).asEquivalence,
    @asIso _ _ _ _ (Comma.natTrans (𝟭 X.apex) C.fst) (NatIso.isIso_of_isIso_app _), Iso.refl _,
    fun c => ?_⟩
  refine (vcomp_id_iso_hom_app C c).trans (congrArg (X.toProd.map c.hom ≫ ·) ?_)
  exact ((congrArg (C.iso.hom.app c.right ≫ ·) (X'.toProd.map_id _)).trans
    (Category.comp_id _)).symm

/-- The unit law of the composition of spans, up to equivalence over both ends: the apex of
`id ∘ X` is equivalent to the whole groupoid `X`, arrows included, and both legs correspond. -/
theorem exists_equivalence_id_comp (X : Groupoid.Correspondence.{0} Y Z) :
    ∃ e : ((Groupoid.Correspondence.id Y).comp X).apex ≌ X.apex,
      Nonempty (((Groupoid.Correspondence.id Y).comp X).fst ≅ e.functor ⋙ X.fst) ∧
        Nonempty (((Groupoid.Correspondence.id Y).comp X).snd ≅ e.functor ⋙ X.snd) := by
  have := isEquivalence_comma_snd_id X.fst
  exact ⟨(Comma.snd (𝟭 Y) X.fst).asEquivalence,
    ⟨@asIso _ _ _ _ (Comma.natTrans (𝟭 Y) X.fst) (NatIso.isIso_of_isIso_app _)⟩, ⟨Iso.refl _⟩⟩

/-- The unit law of the composition of finite spans, up to equivalence over both ends. -/
theorem exists_equivalence_finGroupoid_id_comp {Y Z : FinGroupoid.{0}} (X : Y.Hom Z) :
    ∃ e : ((FinGroupoid.Hom.id Y).comp X).apex ≌ X.apex,
      Nonempty (((FinGroupoid.Hom.id Y).comp X).fst ≅ e.functor ⋙ X.fst) ∧
        Nonempty (((FinGroupoid.Hom.id Y).comp X).snd ≅ e.functor ⋙ X.snd) :=
  exists_equivalence_id_comp X.toCorrespondence

end Cor2Unit

section PathModule

open scoped Classical

variable {Y Z : Type} [Groupoid.{0} Y] [Groupoid.{0} Z] [Groupoid.IsFinite Y]
  [Groupoid.IsFinite Z] (X : Groupoid.Correspondence.{0} Y Z)

/-- The basis element `e_m` of the path algebra `Q(Y × Z)`, as an element of `Q(Y × Z)ᵐᵒᵖ`. -/
abbrev pathBasis (m : Σ x y : Y × Z, x ⟶ y) :
    letI := Groupoid.IsFinite.finCategory (Y × Z)
    (pathAlgebra ℂ (Y × Z))ᵐᵒᵖ :=
  letI := Groupoid.IsFinite.finCategory (Y × Z)
  MulOpposite.op ⟨pathAlgebraOp ℂ m, Algebra.subset_adjoin ⟨m, rfl⟩⟩

/-- Rule (ii): for an arrow `m : x ⟶ y`, `e_m` sends a section `s` to the transport of `s y`
along `m`, placed at `x`. -/
theorem pathBasis_smul_apply_self {x y : Y × Z} (m : x ⟶ y)
    (s : (q : Y × Z) → X.quantize.obj (Opposite.op q)) :
    letI := Groupoid.IsFinite.finCategory (Y × Z)
    letI := X.quantizeModule
    (pathBasis ⟨x, y, m⟩ • s) x = (X.quantize.map m.op).hom (s y) := by
  change X.pathAlgebraSMul s (pathAlgebraOp ℂ ⟨x, y, m⟩) x = _
  simp only [Groupoid.Correspondence.pathAlgebraSMul, prod_Hom,
    Groupoid.Correspondence.transportSections, pathAlgebraOp, prod_comp, eqToHom_fst, eqToHom_snd,
    Finsupp.coe_lsum, ↓reduceDIte, prod_id_fst, eqToHom_refl, Category.id_comp, prod_id_snd,
    Prod.mk.eta, Finsupp.lsingle_apply, Finsupp.single_zero, Finsupp.sum_single_index,
    Finsupp.linearCombination_single, Pi.smul_apply, Pi.single_eq_same, one_smul]

/-- Rule (ii): for an arrow `m : x ⟶ y`, `e_m • s` vanishes off `x`. -/
theorem pathBasis_smul_apply_of_ne {x y : Y × Z} (m : x ⟶ y)
    (s : (q : Y × Z) → X.quantize.obj (Opposite.op q)) {q : Y × Z} (h : q ≠ x) :
    letI := Groupoid.IsFinite.finCategory (Y × Z)
    letI := X.quantizeModule
    (pathBasis ⟨x, y, m⟩ • s) q = 0 := by
  change X.pathAlgebraSMul s (pathAlgebraOp ℂ ⟨x, y, m⟩) q = _
  simp only [Groupoid.Correspondence.pathAlgebraSMul, prod_Hom,
    Groupoid.Correspondence.transportSections, pathAlgebraOp, prod_comp, eqToHom_fst, eqToHom_snd,
    Finsupp.coe_lsum, h, ↓reduceDIte, LinearMap.zero_apply, Finsupp.sum_single_index, map_zero,
    Pi.zero_apply]

/-- Degenerate case of rule (ii): the idempotent `e_{1_p}` acts on sections by projection onto
the `p`-component. -/
theorem pathBasis_id_smul (p : Y × Z) (s : (q : Y × Z) → X.quantize.obj (Opposite.op q)) :
    letI := Groupoid.IsFinite.finCategory (Y × Z)
    letI := X.quantizeModule
    pathBasis ⟨p, p, 𝟙 p⟩ • s = Pi.single p (s p) := by
  funext q
  by_cases h : q = p
  · subst h
    refine (pathBasis_smul_apply_self X (𝟙 q) s).trans ?_
    rw [Pi.single_eq_same, op_id, CategoryTheory.Functor.map_id]
    rfl
  · rw [Pi.single_eq_of_ne h]
    exact pathBasis_smul_apply_of_ne X (𝟙 p) s h

end PathModule

section Bun

variable (F : Type) [Group F] [TopologicalSpace F] [DiscreteTopology F] {M : Type}
  [TopologicalSpace M] (S₀ S₁ : Set M)

/-- Degenerate case `S₀ = ∅`: the left leg sends all of `BunF(M)` to one isomorphism class
(a bundle over the empty set has empty total space). -/
theorem bunCorrespondence_fst_empty (P Q : PrincipalBundle.Bun F M) :
    Nonempty ((PrincipalBundle.bunCorrespondence F (∅ : Set M) S₁).fst.obj P ≅
      (PrincipalBundle.bunCorrespondence F (∅ : Set M) S₁).fst.obj Q) := by
  have hE (R : PrincipalBundle.Bun F M) :
      IsEmpty ((PrincipalBundle.bunCorrespondence F (∅ : Set M) S₁).fst.obj R).of.E :=
    ⟨fun p => Set.notMem_empty _ p.2⟩
  let f (R R' : PrincipalBundle.Bun F M) :
      ((PrincipalBundle.bunCorrespondence F (∅ : Set M) S₁).fst.obj R).of ⟶
        ((PrincipalBundle.bunCorrespondence F (∅ : Set M) S₁).fst.obj R').of :=
    PrincipalBundle.Hom.mk ⟨fun p => (hE R).elim p, continuous_of_const fun p => (hE R).elim p⟩
      (fun p => (hE R).elim p) (fun _ p => (hE R).elim p)
  exact ⟨Core.isoMk
    { hom := f P Q, inv := f Q P
      hom_inv_id := PrincipalBundle.Hom.ext (ContinuousMap.ext fun p => (hE P).elim p)
      inv_hom_id := PrincipalBundle.Hom.ext (ContinuousMap.ext fun p => (hE Q).elim p) }⟩

/-- Degenerate case `S₀ = M`: restriction to the whole base loses no gauge transformation (the
left leg is faithful). -/
theorem bunCorrespondence_fst_map_injective_univ {P P' : PrincipalBundle.Bun F M} :
    Function.Injective fun φ : P ⟶ P' =>
      (PrincipalBundle.bunCorrespondence F (Set.univ : Set M) S₁).fst.map φ := by
  intro φ ψ h
  refine Core.hom_ext (PrincipalBundle.Hom.ext (ContinuousMap.ext fun p => ?_))
  exact congrArg (fun χ : (PrincipalBundle.bunCorrespondence F (Set.univ : Set M) S₁).fst.obj P ⟶
      (PrincipalBundle.bunCorrespondence F (Set.univ : Set M) S₁).fst.obj P' =>
    (PrincipalBundle.Hom.toFun χ.iso.hom ⟨p, Set.mem_univ _⟩).1) h

end Bun

section Mapping

variable (X : Type) [TopologicalSpace X] {M : Type} [TopologicalSpace M]

/-- Restriction `Map(M, X) → Map(M, X)` along `S₀ = M` is onto. -/
theorem mappingSpan_l_surjective_univ (S₁ : Set M) :
    Function.Surjective (HomotopyGaugeTheory.mappingSpan X (Set.univ : Set M) S₁).l.hom :=
  fun g => ⟨g.comp ⟨fun m => ⟨m, trivial⟩, continuous_id.subtype_mk _⟩, rfl⟩

/-- Both legs come from one map on `M`: they agree on `S₀ ∩ S₁`. -/
theorem mappingSpan_l_eq_r (S₀ S₁ : Set M) (f : C(M, X)) (x : M) (h₀ : x ∈ S₀)
    (h₁ : x ∈ S₁) :
    (HomotopyGaugeTheory.mappingSpan X S₀ S₁).l.hom f ⟨x, h₀⟩ =
      (HomotopyGaugeTheory.mappingSpan X S₀ S₁).r.hom f ⟨x, h₁⟩ :=
  rfl

end Mapping

section Tower

/-- Vect has finite-dimensional hom spaces (its objects are finite-dimensional). -/
theorem vect_module_finite_hom (V W : LinearFinColimCat.vect.carrier) : Module.Finite ℂ (V ⟶ W) :=
  (inferInstance : Module.Finite ℂ ((show FGModuleCat ℂ from V) ⟶ (show FGModuleCat ℂ from W)))

/-- The constant functor at `ℂ` is not a 1-morphism `Vect → Vect` (it is not linear). -/
theorem not_const_hom_vect :
    ¬ ∃ G : LinearFinColimCat.Hom LinearFinColimCat.vect LinearFinColimCat.vect,
      G.obj = (Functor.const _).obj (FGModuleCat.of ℂ ℂ) := by
  rintro ⟨G, hc⟩
  have hG := G.property.2
  rw [hc] at hG
  have h : 𝟙 (FGModuleCat.of ℂ ℂ) = 0 := by
    have := hG.map_smul (X := FGModuleCat.of ℂ ℂ) (Y := FGModuleCat.of ℂ ℂ) (𝟙 _) 0
    simp only [zero_smul] at this
    exact this
  have hz := (forget₂ (FGModuleCat ℂ) (ModuleCat ℂ)).map_isZero
    ((Limits.IsZero.iff_id_eq_zero _).2 h)
  have := ModuleCat.isZero_iff_subsingleton.1 hz
  exact one_ne_zero (@Subsingleton.elim ℂ this 1 0)

/-- The zero space is a zero object of Vect. -/
theorem isZero_punit : Limits.IsZero (FGModuleCat.of ℂ PUnit.{1}) :=
  (Limits.IsZero.iff_id_eq_zero _).2 (by ext)

/-- The zero 1-morphism `Vect → Vect`: the constant functor at the zero space. -/
def zeroHom : LinearFinColimCat.vect ⟶ LinearFinColimCat.vect :=
  show LinearFinColimCat.Hom ⟨FGModuleCat ℂ⟩ ⟨FGModuleCat ℂ⟩ from
  haveI : Limits.HasZeroObject (FGModuleCat ℂ) := ⟨⟨_, isZero_punit⟩⟩
  ⟨(Functor.const (FGModuleCat ℂ)).obj (FGModuleCat.of ℂ PUnit.{1}),
    ⟨fun J _ _ => Functor.preservesColimitsOfShape_of_isZero _
      ((Functor.isZero_iff _).2 fun _ => isZero_punit) J⟩,
    ⟨fun _ _ => isZero_punit.eq_of_src _ _⟩⟩

/-- The 1-morphism `V ↦ ℂ² ⊗ V ≅ V ⊞ V` of Vect. -/
def doubleHom : LinearFinColimCat.vect ⟶ LinearFinColimCat.vect :=
  show LinearFinColimCat.Hom ⟨FGModuleCat ℂ⟩ ⟨FGModuleCat ℂ⟩ from
  ⟨MonoidalCategory.tensorLeft (FGModuleCat.of ℂ (Fin 2 → ℂ)), inferInstance, inferInstance⟩

/-- Level 2: the self-composite of `V ↦ V ⊞ V` multiplies the dimension by `4`. -/
theorem finrank_doubleHom_comp_doubleHom (V : FGModuleCat ℂ) :
    Module.finrank ℂ ((doubleHom ≫ doubleHom).obj.obj V : FGModuleCat ℂ).obj =
      4 * Module.finrank ℂ V.obj := by
  change Module.finrank ℂ (TensorProduct ℂ (Fin 2 → ℂ) (TensorProduct ℂ (Fin 2 → ℂ) V.obj)) = _
  rw [Module.finrank_tensorProduct, Module.finrank_tensorProduct, Module.finrank_fin_fun]
  ring

/-- The composition of 1-morphisms of the tower is the one of the bicategory, here on the
self-composite of `V ↦ V ⊞ V`. -/
theorem hom_comp_doubleHom :
    LinearFinColimCat.Hom.comp doubleHom doubleHom = doubleHom ≫ doubleHom :=
  rfl

/-- The identity 1-morphism of Vect fixes every space. -/
theorem hom_id_obj_obj (V : FGModuleCat ℂ) :
    ((LinearFinColimCat.Hom.id LinearFinColimCat.vect).obj.obj V : FGModuleCat ℂ) = V :=
  rfl

/-- Level 2, degenerate case: the zero functor followed by any 1-morphism has only zero
objects. -/
theorem isZero_zeroHom_comp (G : LinearFinColimCat.vect ⟶ LinearFinColimCat.vect)
    (V : FGModuleCat ℂ) :
    Limits.IsZero ((zeroHom ≫ G).obj.obj V : FGModuleCat ℂ) := by
  have hG := G.property.2
  refine (Limits.IsZero.iff_id_eq_zero _).2 ?_
  let P : LinearFinColimCat.vect.carrier := FGModuleCat.of ℂ PUnit.{1}
  have hP : Limits.IsZero P := isZero_punit
  change 𝟙 (G.obj.obj P) = 0
  rw [← G.obj.map_id P, hP.eq_of_src (𝟙 P) ((0 : ℂ) • 𝟙 P), hG.map_smul, zero_smul]

end Tower

section Flat

variable {Y : Type} [TopologicalSpace Y]

/-- Flat vector bundles have finite rank. -/
theorem fdRep_finite (E : FundamentalGroupoid.FDRep Y) (y : FundamentalGroupoid Y) :
    Module.Finite ℂ (E.obj y) :=
  inferInstance

/-- The rank of a flat bundle is constant along paths (parallel transport). -/
theorem finrank_fdRep_eq {y y' : Y} (E : FundamentalGroupoid.FDRep Y) (γ : Path y y') :
    Module.finrank ℂ (E.obj (FundamentalGroupoid.mk y)) =
      Module.finrank ℂ (E.obj (FundamentalGroupoid.mk y')) :=
  ((forget₂ (FGModuleCat ℂ) (ModuleCat ℂ)).mapIso
    (E.mapIso (asIso (FundamentalGroupoid.fromPath ⟦γ⟧)))).toLinearEquiv.finrank_eq

/-- Degenerate case, `Y` a point: every flat bundle has trivial monodromy. -/
theorem fdRep_punit_map_eq_id (E : FundamentalGroupoid.FDRep PUnit.{1})
    (x : FundamentalGroupoid PUnit.{1}) (γ : x ⟶ x) : E.map γ = 𝟙 _ := by
  rw [Subsingleton.elim γ (𝟙 x), E.map_id]

/-- The double cover `u ↦ 2u` of the circle `ℝ/ℤ`. -/
theorem isCoveringMap_two_nsmul : IsCoveringMap (fun u : AddCircle (1 : ℝ) => 2 • u) :=
  (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) 2).isCoveringMap

/-- The fibres of the double cover are finite. -/
theorem finite_fibre_two_nsmul (x : AddCircle (1 : ℝ)) :
    Finite ((fun u : AddCircle (1 : ℝ) => 2 • u) ⁻¹' {x}) := by
  rcases isEmpty_or_nonempty ((fun u : AddCircle (1 : ℝ) => 2 • u) ⁻¹' {x}) with h | ⟨⟨e₀⟩⟩
  · infer_instance
  have := (AddCircle.finite_torsion (1 : ℝ) (n := 2) two_pos).to_subtype
  refine Finite.of_injective (β := {u : AddCircle (1 : ℝ) | 2 • u = 0})
    (fun e => ⟨e.1 - e₀.1, by
      simp only [Set.mem_ofPred_eq, smul_sub]
      rw [show 2 • e.1 = x from e.2, show 2 • e₀.1 = x from e₀.2, sub_self]⟩) fun e e' h => ?_
  exact Subtype.ext (sub_left_inj.1 (congrArg Subtype.val h))

/-- The rank-two flat bundle of the double cover: `ℂ[p⁻¹ x]` with transport by monodromy. -/
def doubleCoverFDRep : FundamentalGroupoid.FDRep (AddCircle (1 : ℝ)) where
  obj x := have := finite_fibre_two_nsmul x.as
    FGModuleCat.of ℂ ((fun u : AddCircle (1 : ℝ) => 2 • u) ⁻¹' {x.as} →₀ ℂ)
  map {x y} γ := have := finite_fibre_two_nsmul x.as; have := finite_fibre_two_nsmul y.as
    FGModuleCat.ofHom (Finsupp.lmapDomain ℂ ℂ (isCoveringMap_two_nsmul.monodromy γ))
  map_id x := by
    refine InducedCategory.hom_ext (ModuleCat.hom_ext (Finsupp.lhom_ext fun e r => ?_))
    change Finsupp.mapDomain _ (Finsupp.single e r) = Finsupp.single e r
    rw [Finsupp.mapDomain_single]
    exact congrArg (Finsupp.single · r) (congrFun isCoveringMap_two_nsmul.monodromy_refl e)
  map_comp γ γ' := by
    refine InducedCategory.hom_ext (ModuleCat.hom_ext (Finsupp.lhom_ext fun e r => ?_))
    change Finsupp.mapDomain _ (Finsupp.single e r) =
      Finsupp.mapDomain _ (Finsupp.mapDomain _ (Finsupp.single e r))
    rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
    exact congrArg (Finsupp.single · r)
      (isCoveringMap_two_nsmul.monodromy_trans_apply γ γ' e)

/-- A flat bundle with nontrivial monodromy: around the loop `t ↦ t` of `ℝ/ℤ` the double cover's
bundle swaps the two sheets. -/
theorem exists_fdRep_map_ne_id : ∃ (E : FundamentalGroupoid.FDRep (AddCircle (1 : ℝ)))
    (x : FundamentalGroupoid (AddCircle (1 : ℝ))) (γ : x ⟶ x), E.map γ ≠ 𝟙 _ := by
  let x₀ : AddCircle (1 : ℝ) := ((0 : ℝ) : AddCircle (1 : ℝ))
  let γ : Path x₀ x₀ :=
    { toFun := fun t => ((t : ℝ) : AddCircle (1 : ℝ))
      continuous_toFun := continuous_quotient_mk'.comp continuous_subtype_val
      source' := rfl
      target' := by
        simp only [Set.Icc.coe_one, AddCircle.coe_period, QuotientAddGroup.mk_zero, x₀] }
  let Γ : Path x₀ ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) :=
    { toFun := fun t => (((t : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ))
      continuous_toFun := continuous_quotient_mk'.comp (continuous_subtype_val.div_const 2)
      source' := by simp only [Set.Icc.coe_zero, zero_div, QuotientAddGroup.mk_zero, x₀]
      target' := by simp only [Set.Icc.coe_one, one_div] }
  have hex : x₀ ∈ (fun u : AddCircle (1 : ℝ) => 2 • u) ⁻¹' {x₀} := by
    simp only [QuotientAddGroup.mk_zero, Set.mem_preimage, nsmul_zero, Set.mem_singleton_iff, x₀]
  have hey : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ∈ (fun u : AddCircle (1 : ℝ) => 2 • u) ⁻¹' {x₀} := by
    simp only [Set.mem_preimage, Set.mem_singleton_iff, x₀, ← AddCircle.coe_nsmul]
    norm_num [AddCircle.coe_period]
  have hmono : isCoveringMap_two_nsmul.monodromy (Path.Homotopic.Quotient.mk γ) ⟨x₀, hex⟩ =
      ⟨_, hey⟩ := by
    refine isCoveringMap_two_nsmul.monodromy_eq_of_map_eq (Path.Homotopic.Quotient.mk Γ) ?_
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
    change 2 • (((t : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ)) = ((t : ℝ) : AddCircle (1 : ℝ))
    rw [← AddCircle.coe_nsmul]
    congr 1
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  refine ⟨doubleCoverFDRep, FundamentalGroupoid.mk x₀,
    FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk γ), fun h => ?_⟩
  have h1 := congrArg (fun φ => φ.hom.hom (Finsupp.single (⟨x₀, hex⟩ :
    (fun u : AddCircle (1 : ℝ) => 2 • u) ⁻¹' {x₀}) (1 : ℂ))) h
  change Finsupp.mapDomain (isCoveringMap_two_nsmul.monodromy (Path.Homotopic.Quotient.mk γ))
    (Finsupp.single ⟨x₀, hex⟩ 1) = Finsupp.single ⟨x₀, hex⟩ 1 at h1
  rw [Finsupp.mapDomain_single, hmono, Finsupp.single_left_inj one_ne_zero] at h1
  have h2 := congrArg Subtype.val h1
  change ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) at h2
  rw [AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0)] at h2
  · norm_num at h2
  · constructor <;> norm_num
  · constructor <;> norm_num

end Flat

section Inhabitants

/-- `ℤ/2` as a multiplicative group. -/
abbrev ZTwo : Type := Multiplicative (ZMod 2)

/-- The Klein four-group `ℤ/2 × ℤ/2`. -/
abbrev Klein : Type := ZTwo × ZTwo

/-- The translation groupoid `F × F ⇒ F` of Teleman's Example 3.8 for `F = ℤ/2`: the action
groupoid of `ℤ/2` acting on itself by left translation (objects the elements of `ℤ/2`, an arrow
`x ⟶ y` a group element `m` with `m • x = y`). -/
abbrev Transl : Type := ActionCategory ZTwo ZTwo

/-- `B(ℤ/2 × ℤ/2)` is a finite groupoid: one object, automorphism group of order `4`. -/
instance isFinite_singleObj_klein : Groupoid.IsFinite (SingleObj Klein) :=
  isFinite_singleObj Klein

/-- The translation groupoid `ℤ/2 × ℤ/2 ⇒ ℤ/2` is a finite groupoid. -/
instance isFinite_transl : Groupoid.IsFinite Transl where
  finite := Finite.of_equiv ZTwo (ActionCategory.objEquiv ZTwo ZTwo)
  finite_hom p q := Finite.of_equiv {m : ZTwo // m • p.back = q.back}
    (Equiv.cast (ActionCategory.hom_as_subtype ZTwo ZTwo p q).symm)

/-- Teleman, Example 3.8 for `F = ℤ/2 × ℤ/2`: `pt ×^h_{BK} pt` has `|K| = 4` objects. -/
theorem card_apex_comp_klein : Nat.card ((ptToBF Klein).comp (bFToPt Klein)).apex = 4 := by
  rw [card_apex_comp_ptToBF_bFToPt, Nat.card_prod, Nat.card_eq_fintype_card,
    Fintype.card_multiplicative, ZMod.card]

/-- The translation groupoid `F × F ⇒ F` has `|F| = 2` objects. -/
theorem card_transl : Nat.card Transl = 2 :=
  (Nat.card_congr (ActionCategory.objEquiv ZTwo ZTwo)).symm.trans
    (by rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card])

/-- The interval correspondence `BK ← BK → BK` for the Klein four-group (Teleman §3.5:
`Bun_K(pt) ← Bun_K(I) → Bun_K(pt)`, whose `Q` is the regular bimodule `A = ℂ⟨K⟩`). -/
def intervalKlein : Groupoid.Correspondence.{0} (SingleObj Klein) (SingleObj Klein) :=
  ⟨SingleObj Klein, 𝟭 _, 𝟭 _⟩

/-- The projection span `Bℤ/2 ← B(ℤ/2 × ℤ/2) → Bℤ/2`, legs induced by the two projections. -/
def projSpan : Groupoid.Correspondence.{0} (SingleObj ZTwo) (SingleObj ZTwo) :=
  ⟨SingleObj Klein, (MonoidHom.fst ZTwo ZTwo).toFunctor, (MonoidHom.snd ZTwo ZTwo).toFunctor⟩

/-- The element `(1, 0)` of `K = ℤ/2 × ℤ/2`. -/
def twistElt : Klein := (Multiplicative.ofAdd 1, 1)

/-- The central element `((1, 0), 1)` of `K × K` as an arrow of `BK × BK`. -/
def twistArrow : (SingleObj.star Klein, SingleObj.star Klein) ⟶
    (SingleObj.star Klein, SingleObj.star Klein) :=
  show Klein × Klein from (twistElt, 1)

/-- The twist of the interval correspondence by `((1, 0), 1)`: a 2-morphism
`intervalKlein ⇒ intervalKlein` with apex `BK`, both legs the identity, and compatibility
isomorphism over `BK × BK` with component `twistArrow` (natural because `K` is abelian). -/
def twistKlein : intervalKlein.Hom2 intervalKlein where
  apex := SingleObj Klein
  fst := 𝟭 _
  snd := 𝟭 _
  iso := NatIso.ofComponents (fun _ => asIso twistArrow)
    (fun g => Prod.ext (@mul_comm Klein _ twistElt g) (@mul_comm Klein _ 1 g))

/-- The twist is not the identity 2-morphism: its component is not the identity arrow. -/
theorem twistKlein_iso_hom_app_ne_id :
    twistKlein.iso.hom.app (SingleObj.star Klein) ≠ 𝟙 _ := fun h => by
  have h1 : twistElt = 1 := congrArg (fun φ : Klein × Klein => φ.1) h
  exact absurd (congrArg (fun k : Klein => Multiplicative.toAdd k.1) h1) (by decide)

/-- Compatibility over `Y × Z` is an isomorphism, not an equality: some 2-morphism of the
interval of `BK` has a component that is no identity arrow. -/
theorem exists_hom2_iso_hom_app_ne_eqToHom :
    ∃ (C : (Groupoid.Correspondence.id (SingleObj Klein)).Hom2
        (Groupoid.Correspondence.id (SingleObj Klein))) (c : C.apex),
      ¬ ∃ h, C.iso.hom.app c = eqToHom h :=
  ⟨twistKlein, SingleObj.star Klein, fun ⟨_, h⟩ => twistKlein_iso_hom_app_ne_id h⟩

/-- `B(ℤ/2 × ℤ/2)` as an object of `Cor_2`. -/
abbrev kleinFin : FinGroupoid.{0} where
  carrier := SingleObj Klein
  isFinite := isFinite_singleObj_klein

/-- The translation groupoid `ℤ/2 × ℤ/2 ⇒ ℤ/2` as an object of `Cor_2`. -/
abbrev translFin : FinGroupoid.{0} where
  carrier := Transl
  isFinite := isFinite_transl

/-- `Bℤ/2` as an object of `Cor_2`. -/
abbrev zTwoFin : FinGroupoid.{0} where
  carrier := SingleObj ZTwo
  isFinite := isFinite_singleObj ZTwo

/-- The projection span `Bℤ/2 ← B(ℤ/2 × ℤ/2) → Bℤ/2` as a 1-morphism of `Cor_2`. -/
def projHom : zTwoFin.Hom zTwoFin where
  toCorrespondence := projSpan
  isFinite := isFinite_singleObj_klein

/-- The identity 1-morphism of `Cor_2` on the translation groupoid `ℤ/2 × ℤ/2 ⇒ ℤ/2` has that
groupoid as apex, with its two objects (the span of all pairs would have four). -/
theorem card_apex_hom_id_translFin : Nat.card (FinGroupoid.Hom.id translFin).apex = 2 :=
  card_transl

/-- Both legs of the identity 1-morphism of `Cor_2` fix every object. -/
theorem hom_id_fst_obj_eq_snd_obj (Y : FinGroupoid.{0}) (y : (FinGroupoid.Hom.id Y).apex) :
    (FinGroupoid.Hom.id Y).fst.obj y = (FinGroupoid.Hom.id Y).snd.obj y :=
  rfl

/-- The identity 2-morphism on the identity span of the translation groupoid has that groupoid
as apex, with its two objects. -/
theorem card_apex_hom2_id_transl :
    Nat.card (Groupoid.Correspondence.Hom2.id (Groupoid.Correspondence.id Transl)).apex = 2 :=
  card_transl

/-- The two legs of an identity 2-morphism agree, and its compatibility isomorphism is the
identity at every object. -/
theorem hom2_id_iso_hom_app {Y Z : Type} [Groupoid.{0} Y] [Groupoid.{0} Z]
    (X : Groupoid.Correspondence.{0} Y Z) (c : (Groupoid.Correspondence.Hom2.id X).apex) :
    (Groupoid.Correspondence.Hom2.id X).fst.obj c = (Groupoid.Correspondence.Hom2.id X).snd.obj c ∧
      (Groupoid.Correspondence.Hom2.id X).iso.hom.app c = 𝟙 _ :=
  ⟨rfl, rfl⟩

/-- `Vect`, finite-dimensional complex vector spaces, as a `ℂ`-linear category with finite
colimits: the unit object of the tower (Teleman §3.2). -/
def vectCat : LinearFinColimCat.{0} := ⟨FGModuleCat.{0} ℂ⟩

/-- The model is the module's `vect`. -/
theorem vectCat_eq_vect : vectCat = LinearFinColimCat.vect := rfl

end Inhabitants

end ExtendedFiniteGaugeSanity

namespace ExtendedFiniteGaugeSanity

/-- Finiteness passes to vertical composites: if the apexes of two composable 2-morphisms
`C : X ⇒ X'` and `C' : X' ⇒ X''` are finite groupoids, and so is the apex of the middle
1-morphism `X'`, then the apex of `C.vcomp C'` is a finite groupoid. -/
theorem isFinite_apex_vcomp {Y Z : Type} [Groupoid.{0} Y] [Groupoid.{0} Z]
    {X X' X'' : Groupoid.Correspondence.{0} Y Z} (C : X.Hom2 X') (C' : X'.Hom2 X'')
    (hC : Groupoid.IsFinite C.apex) (hC' : Groupoid.IsFinite C'.apex)
    (hX' : Groupoid.IsFinite X'.apex) : Groupoid.IsFinite (C.vcomp C').apex := by
  have := hC.finite
  have := hC'.finite
  have := hX'.finite_hom
  have := hC.finite_hom
  have := hC'.finite_hom
  refine ⟨?_, fun c c' => ?_⟩
  · exact Finite.of_surjective
      (fun q : Σ x x', C.snd.obj x ⟶ C'.fst.obj x' => (⟨q.1, q.2.1, q.2.2⟩ : Comma _ _))
      fun c => ⟨⟨c.left, c.right, c.hom⟩, rfl⟩
  · exact Finite.of_injective (fun f : CommaMorphism c c' => (f.left, f.right))
      fun f g h => Comma.hom_ext f g (Prod.ext_iff.1 h).1 (Prod.ext_iff.1 h).2

/-- For a finite group `F` the vertical composite of `pt ⇒ BF` and `BF ⇒ pt` is a finite
2-morphism: both apexes are the point and the middle 1-morphism has the finite apex `BF`. -/
theorem isFinite_apex_vcomp_ptIntoBF_bFOntoPt (F : Type) [Group F] [Finite F] :
    Groupoid.IsFinite ((ptIntoBF F).vcomp (bFOntoPt F)).apex :=
  have hpt : Groupoid.IsFinite (Discrete PUnit.{1}) := ⟨inferInstance, fun _ _ => inferInstance⟩
  isFinite_apex_vcomp _ _ hpt hpt (isFinite_singleObj F)

/-- The hypothesis on the middle 1-morphism is needed: for `F = ℤ` the 2-morphisms `pt ⇒ BF` and
`BF ⇒ pt` both have the one-point apex, yet their vertical composite, over the infinite `BF`,
has an apex with infinitely many objects. -/
theorem not_isFinite_apex_vcomp_int :
    ¬ Groupoid.IsFinite
      ((ptIntoBF (Multiplicative ℤ)).vcomp (bFOntoPt (Multiplicative ℤ))).apex := fun h =>
  have := h.finite
  have : Finite (Multiplicative ℤ) := Finite.of_equiv _ (vcompApexEquiv (Multiplicative ℤ))
  not_finite (Multiplicative ℤ)

end ExtendedFiniteGaugeSanity
