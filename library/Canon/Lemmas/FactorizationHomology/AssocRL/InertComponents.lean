/-
The morphisms of families of disks that are inert on components.
-/
import Canon.Lemmas.FactorizationHomology.AssocRL.Components
import Canon.Lemmas.InfinityCat.NFinIsofibration

/-!
# Morphisms of families of disks that are inert on components

Disjoint unions of disks and isotopy equivalences are inert on components: every component of the
target contains exactly one component of the source, and this one has the same colour.

## Main results

* `ComparisonTheorems.IntervalAlgebra.isInert_mapComponents_of_subset`
* `ComparisonTheorems.IntervalAlgebra.isInert_mapComponents_of_isIsotopyEquivalence`
-/

universe u w

open CategoryTheory Set InfinityCat
open FactorizationHomology FactorizationHomology.IntervalOp

noncomputable section

namespace ComparisonTheorems.IntervalAlgebra

namespace AssocRL.Operators

variable {X Y Z : Operators.{w}}

/-- Inert morphisms compose. -/
theorem IsInert.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsInert f) (hg : IsInert g) :
    IsInert (f ≫ g) :=
  ⟨FinPtd.IsInert.comp (f := forget.map f) (g := forget.map g) hf.1 hg.1, fun i k h => by
    obtain ⟨j, hj, hk⟩ := Option.bind_eq_some_iff.1 h
    exact (hf.2 i j hj).trans (hg.2 j k hk)⟩

/-- Isomorphisms are inert. -/
theorem IsInert.of_isIso (f : X ⟶ Y) [IsIso f] : IsInert f :=
  isInert_of_existsUnique (FinPtd.IsInert.of_isIso (forget.map f)) fun Z g v hv =>
    ⟨inv f ≫ g, ⟨by rw [Functor.map_comp, ← hv, ← Functor.map_comp_assoc, IsIso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp], IsIso.hom_inv_id_assoc f g⟩,
      fun h hh => by rw [← hh.2, IsIso.inv_hom_id_assoc]⟩

end AssocRL.Operators

open AssocRL.Operators IntervalFam

variable {J : Set ℝ} {X Y : Fam.{u} J}

/-- When the members of a family of disks are unions of those of another, every component of the
first is a component of the second. -/
theorem isInert_mapComponents_of_subset (f : X ⟶ Y)
    (hf : ∀ j, Y.mem j ⊆ Fam.pushMem X f.down.1 j) : IsInert (mapComponents f).1 := by
  have hX := isDecomposition_ofComponents X
  have hY := isDecomposition_ofComponents Y
  have hfac : ∀ a, ((mapComponents f).1.map a).bind (ofComponents Y).down.1 =
      ((ofComponents X).down.1 a).bind f.down.1 := fun a => congrFun
    (congrArg (fun k : (toFam J).obj (componentFam X) ⟶ Y => k.down.1) (map_mapComponents f)) a
  have key : ∀ b, ∃ a, (mapComponents f).1.map a = some b ∧
      (componentFam Y).mem b ⊆ (componentFam X).mem a := fun b => by
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hY.ne_none b)
    obtain ⟨a, ha, hba⟩ := exists_subset_mem (ε := ofComponents X ≫ f) (i := j) (fun x hx => by
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hf j hx)
      obtain ⟨a, ha, hxa⟩ := hX.exists_mem i x hxi
      exact ⟨a, (congrArg (Option.bind · f.down.1) ha).trans hi, hxa⟩)
        (isBasic_mem (componentFam Y) b) ((ofComponents Y).down.2.2 b j hj)
    obtain ⟨b', hb', hbj⟩ := Option.bind_eq_some_iff.1 ((hfac a).trans ha)
    obtain rfl : b' = b := IsDecomposition.eq_of_subset (isBasic_mem (componentFam Y) b).2.1 hbj hj
      (hba.trans ((mapComponents f).2.1 a b' hb')) subset_rfl
    exact ⟨a, hb', hba⟩
  have huniq : ∀ {a a' b}, (mapComponents f).1.map a = some b →
      (mapComponents f).1.map a' = some b →
        (componentFam Y).mem b ⊆ (componentFam X).mem a → a' = a := fun {a a' b} ha ha' hba => by
    obtain ⟨x, hx⟩ := (isBasic_mem (componentFam X) a').2.1
    by_contra hne
    exact Set.disjoint_left.1 (IntervalFam.disjoint (mapComponents f) a' a b ha' ha hne) hx
      (hba ((mapComponents f).2.1 a' b ha' hx))
  refine ⟨fun b => ?_, fun a b hab => ?_⟩
  · obtain ⟨a, ha, hba⟩ := key b
    exact ⟨a, ha, fun a' ha' => huniq ha ha' hba⟩
  · obtain ⟨a', ha', hba⟩ := key b
    obtain rfl := huniq ha' hab hba
    exact congrArg (colour J) (subset_antisymm ((mapComponents f).2.1 a b hab) hba)

/-- A morphism of families of disks is inert on components when it is on decompositions. -/
theorem isInert_mapComponents_of_isDecomposition (f : X ⟶ Y) {R R' : IntervalFam.{u} J}
    {ε : (toFam J).obj R ⟶ X} {ε' : (toFam J).obj R' ⟶ Y} (hε : IsDecomposition ε)
    (hε' : IsDecomposition ε') (m : R ⟶ R') (h : (toFam J).map m ≫ ε' = ε ≫ f)
    (hm : IsInert m.1) : IsInert (mapComponents f).1 := by
  obtain ⟨u, hu⟩ := (isDecomposition_ofComponents X).exists_iso hε
  obtain ⟨v, hv⟩ := (isDecomposition_ofComponents Y).exists_iso hε'
  obtain ⟨u', rfl⟩ := (fullyFaithfulToFam J).isoEquiv.surjective u
  obtain ⟨v', rfl⟩ := (fullyFaithfulToFam J).isoEquiv.surjective v
  have key : mapComponents f = u'.hom ≫ m ≫ v'.inv := hom_ext_ofComponents (by
    replace hu : (toFam J).map u'.hom ≫ ε = ofComponents X := hu
    replace hv : (toFam J).map v'.hom ≫ ε' = ofComponents Y := hv
    rw [map_mapComponents, ← hu, ← hv, Category.assoc, ← h, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc, Iso.map_inv_hom_id_assoc])
  rw [key]
  exact (IsInert.of_isIso ((toOperators J).map u'.hom)).comp
    (IsInert.comp hm (IsInert.of_isIso ((toOperators J).map v'.inv)))

/-- A disk is decomposed by every family of disjoint basic intervals with that union. -/
theorem exists_isDecomposition_single {k : ℕ} {I : Fin k → Set ℝ} (hI : ∀ i, IsBasic J (I i))
    (hd : Pairwise (Function.onFun Disjoint I)) {U : Set ℝ} (hU : IsDiscLike J U)
    (h : U = ⋃ i, I i) :
    ∃ ε : (toFam J).obj (.up ⟨k, fun i => ⟨I i, hI i⟩⟩) ⟶ Fam.single.{u} hU,
      IsDecomposition ε ∧ ∀ i, ε.down.1 i = some (0 : Fin 1) :=
  ⟨Fam.homMk (fun _ => some (0 : Fin 1)) ⟨fun _ _ _ _ _ hne => hd hne,
    fun i _ _ => (subset_iUnion I i).trans h.superset⟩, ⟨hI, fun _ => Option.some_ne_none _,
      fun j x hx => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 (h.subset hx)
        exact ⟨i, congrArg some (Subsingleton.elim (α := Fin 1) _ _), hi⟩⟩, fun _ => rfl⟩

/-- A smaller basic interval that contains the end points of `J` in a given one has its colour. -/
theorem colour_eq_of_subset {I I' : Set ℝ} (hI : IsBasic J I) (hI' : IsBasic J I') (h : I ⊆ I')
    (h' : ∀ x ∈ I', IsLeast J x ∨ IsGreatest J x → x ∈ I) : colour J I = colour J I' := by
  have hL : colour J I = .L ↔ colour J I' = .L := by
    rw [colour_eq_L_iff, colour_eq_L_iff]
    exact ⟨fun ⟨x, hx, hxJ⟩ => ⟨x, h hx, hxJ⟩, fun ⟨x, hx, hxJ⟩ => ⟨x, h' x hx (.inl hxJ), hxJ⟩⟩
  have hR : colour J I = .R ↔ colour J I' = .R := by
    rw [colour_eq_R_iff hI, colour_eq_R_iff hI']
    exact ⟨fun ⟨x, hx, hxJ⟩ => ⟨x, h hx, hxJ⟩, fun ⟨x, hx, hxJ⟩ => ⟨x, h' x hx (.inr hxJ), hxJ⟩⟩
  cases hc : colour J I <;> cases hc' : colour J I' <;> simp_all

/-- An isotopy equivalence of disks is a bijection of the components that keeps the colours. -/
theorem isInert_mapComponents_of_isIsotopyEquivalence {U U' : Set ℝ}
    (h : IsIsotopyEquivalence J U U') :
    IsInert (mapComponents (Fam.homMk.{u} (X := Fam.single h.isDiscLike_left)
      (Y := Fam.single h.isDiscLike_right) some
        (Fam.isAdmissible_some_single _ _ h.subset))).1 := by
  obtain ⟨k, I, I', hI, hd, hU, hU'⟩ := id h
  obtain ⟨ε, hε, h₀⟩ := exists_isDecomposition_single.{u} (fun i => (hI i).1)
    (fun i j hij => (hd hij).mono (hI i).2.2.1 (hI j).2.2.1) h.isDiscLike_left hU
  obtain ⟨ε', hε', h₀'⟩ := exists_isDecomposition_single.{u} (fun i => (hI i).2.1) hd
    h.isDiscLike_right hU'
  obtain ⟨m, hm⟩ := exists_toFam_map_eq (X := .up ⟨k, fun i => ⟨I i, (hI i).1⟩⟩)
    (Y := .up ⟨k, fun i => ⟨I' i, (hI i).2.1⟩⟩) (Fam.homMk some ⟨fun i j l hi hj hne =>
      absurd (Option.some_injective _ (hi.trans hj.symm)) hne, fun i j hij => by
        obtain rfl := Option.some_injective _ hij
        exact (hI i).2.2.1⟩)
  have hm' : ∀ i, m.1.map i = some i := fun i => congrFun (congrArg (fun k => k.down.1) hm) i
  refine isInert_mapComponents_of_isDecomposition _ hε hε' m ?_
    ⟨fun b => ⟨b, hm' b, fun i h => Option.some_injective _ ((hm' i).symm.trans h)⟩,
      fun i j hij => ?_⟩
  · rw [hm]
    refine Fam.hom_ext (funext fun i => ?_)
    exact (h₀' i).trans (congrArg (Option.bind · some) (h₀ i)).symm
  · obtain rfl := Option.some_injective _ ((hm' i).symm.trans hij)
    exact colour_eq_of_subset (hI i).1 (hI i).2.1 (hI i).2.2.1 (hI i).2.2.2

end ComparisonTheorems.IntervalAlgebra

end
