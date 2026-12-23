import Canon.InfinityCat.FullSubcomplex.Sanity
import Canon.InfinityCat.SiftedColimits
import Canon.InfinityFoundations.SmallColimits
import Canon.Lemmas.FoundationalLemmas.GoodTypes.FreeInvolutions
import Canon.Lemmas.FoundationalLemmas.Sifted.TerminalObject
import Canon.Lemmas.FoundationalLemmas.SiftedCategory.SimplexCategoryOp
import Canon.Lemmas.InfinityCat.RightAnodyne
import Canon.Lemmas.InfinityCat.SiftedDirected
import Canon.Lemmas.FurtherNotions.InfinityTests.IdempotentMonoid
import Canon.Lemmas.FurtherNotions.InfinityTests.ProductPresheaves
import Canon.Lemmas.SSet.NerveColimitExists
import Canon.Lemmas.SatakeTheory.IndCompletion.SpacesColimits
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.CategoryTheory.WithTerminal.Basic

/-!
# Tests for sifted colimits

An infinity-category with all small colimits, such as that of spaces, has the sifted ones, among
them geometric realisations. An antichain of two elements has all sifted colimits, which are
singletons there, although it has no initial object; the natural numbers have no colimit of their
own sifted diagram, and the types with an involution without fixed point lack a sifted colimit. In
the natural numbers with a top element the finite numbers are not closed under sifted colimits, and
in the chain `0 < 1` the greatest element is closed under them although it misses the colimit of the
empty diagram. The presheaves of sets that preserve finite products are closed under sifted
colimits; one of two isomorphic objects is not.
-/

namespace InfinityCat

namespace SiftedColimitsSanity

universe w u

open CategoryTheory Simplicial SSet Opposite

/-- The values of a map to the nerve of a preorder increase along edges. -/
theorem le_of_edge {K : SSet.{u}} {P : Type u} [Preorder P] (p : K ⟶ nerve P) (e : K _⦋1⦌) :
    nerveEquiv (p.app _ (K.δ 1 e)) ≤ nerveEquiv (p.app _ (K.δ 0 e)) := by
  rw [SSet.δ_naturality_apply p 1 e, SSet.δ_naturality_apply p 0 e]
  exact DiscreteDiagram.le_of_nerve_edge (p.app _ e)

/-- An infinity-category with all small colimits has all small sifted colimits. -/
theorem hasSiftedColimits_of_hasSmallColimits {X : SSet.{u}} (h : HasSmallColimits.{w} X) :
    HasSiftedColimits.{w} X :=
  fun K hK _ p => h K hK p

/-- The infinity-category of spaces has all small sifted colimits. -/
theorem hasSiftedColimits_spaces : HasSiftedColimits.{u} infinityCategoryOfSpaces.{u} := by
  have := quasicategory_infinityCategoryOfSpaces.{u}
  intro K hK _ p
  obtain ⟨h, x, rfl, hh⟩ := SatakeTheory.IndCompletion.hasColimitsOfShape_spaces hK p
  obtain ⟨c, hc, ha⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ h) h x rfl hh.1
  exact ⟨c, IsColimitCocone.sset (by rwa [hc, ha])⟩

/-- Where sifted colimits exist, simplicial objects have a geometric realisation: the opposite of
the simplex category is sifted. -/
theorem exists_isColimitCocone_of_simplicialObject {X : SSet.{0}} (hX : HasSiftedColimits.{0} X)
    (p : nerve SimplexCategoryᵒᵖ ⟶ X) :
    ∃ c : (coconeSpace p) _⦋0⦌, SSet.IsColimitCocone c :=
  hX _ (fun _ => inferInstance) FoundationalLemmas.SiftedCategory.isSifted_nerve_simplexCategory_op p

open FoundationalLemmas.GoodTypes in
/-- The category of the types with an involution without fixed point lacks a sifted colimit. -/
theorem not_hasSiftedColimits_freeInvol : ¬ HasSiftedColimits.{0} (nerve FreeInvol) := fun h =>
  not_hasColimitsOfShape_nerve_freeInvol fun p =>
    (exists_isColimitCocone_nerve_iff_exists_infinityCat p).1
      (h _ small_nerve_involShape isSifted_nerve_involShape p)

/-- The sequence of copies of the idempotent has no colimit: its one cocone has two
endomorphisms. -/
theorem not_hasSiftedColimits_idempotentArrow :
    ¬ HasSiftedColimits.{0} (nerve IdempotentArrow) := by
  intro h
  let F : ℕ ⥤ IdempotentArrow :=
    { obj := fun _ => SingleObj.star (ZMod 2)
      map := fun {a b} _ => (if a = b then 1 else 0 : ZMod 2)
      map_id := fun a => if_pos rfl
      map_comp := fun {a b c} f g => by
        have hab := leOfHom f
        have hbc := leOfHom g
        change (if a = c then 1 else 0 : ZMod 2) =
          (if b = c then 1 else 0) * (if a = b then 1 else 0)
        grind }
  obtain ⟨c, hc⟩ := h (nerve ℕ) (fun _ => inferInstance)
    (isSifted_nerve_of_semilatticeSup ℕ) (nerveMap F)
  obtain ⟨a, l, hl, -, -, hu⟩ := exists_coconeLegs (nerveMap F)
  let l' (k) : ZMod 2 := l c k
  have h0 (k) : l' k = 0 := by
    obtain ⟨n, rfl⟩ := nerveEquiv.symm.surjective k
    have e := hl c (nerve.edgeMk (homOfLE (Nat.le_succ n)))
    have hF : nerve.homEquiv ((nerve.edgeMk (homOfLE (Nat.le_succ n))).map (nerveMap F)) =
        F.map (homOfLE (Nat.le_succ n)) := nerve.homEquiv_edgeMk_map_nerveMap _ _
    rw [hF] at e
    refine e.symm.trans ?_
    change l' (nerveEquiv.symm n.succ) * (if n = n.succ then 1 else 0 : ZMod 2) = 0
    rw [if_neg (Nat.succ_ne_self n).symm, mul_zero]
  obtain ⟨f, -, hf⟩ := (hu c).1 hc (a c) (l c) (hl c)
  have h1 : (0 : ZMod 2) = f := hf (0 : ZMod 2) fun k => (zero_mul (l' k)).trans (h0 k).symm
  have h2 : (1 : ZMod 2) = f := hf (1 : ZMod 2) fun k => one_mul (l' k)
  exact zero_ne_one (h1.trans h2.symm)

/-- Two incomparable elements. -/
abbrev TwoPoints : Type :=
  {x : Fin 2 × Fin 2 // x = (0, 1) ∨ x = (1, 0)}

/-- An antichain of two elements has all small sifted colimits, and no colimit of the empty
diagram. -/
theorem hasSiftedColimits_twoPoints :
    HasSiftedColimits.{0} (nerve TwoPoints) ∧ ¬ HasSmallColimits.{0} (nerve TwoPoints) := by
  refine ⟨fun K _ hK p => ?_, fun h => ?_⟩
  · obtain ⟨k₀⟩ := hK.1
    refine (NerveColimit.exists_isColimitCocone_iff p).2 ⟨nerveEquiv (p.app _ k₀), ?_, ?_⟩
    · rintro _ ⟨k, rfl⟩
      obtain ⟨j, h1, h2⟩ := hK.exists_le_le (fun k => nerveEquiv (p.app _ k)) (le_of_edge p) k k₀
      have hanti : ∀ a b : TwoPoints, a ≤ b → a = b := by decide
      exact ((hanti _ _ h1).trans (hanti _ _ h2).symm).le
    · exact fun b hb => hb ⟨k₀, rfl⟩
  · obtain ⟨b, hb⟩ := (NerveColimit.exists_isColimitCocone_iff _).1
      (h _ (fun _ => inferInstance) (NerveColimit.setDiagram (∅ : Set TwoPoints)))
    rw [NerveColimit.range_setDiagram] at hb
    have key : ∀ b : TwoPoints, ∃ c, ¬ b ≤ c := by decide
    obtain ⟨c, hc⟩ := key b
    exact hc (hb.2 (by simp))

/-- The natural numbers lack the colimit of a sifted diagram, their identity. -/
theorem not_hasSiftedColimits_nat : ¬ HasSiftedColimits.{0} (nerve ℕ) := by
  intro h
  obtain ⟨b, hb⟩ := (NerveColimit.exists_isColimitCocone_iff _).1
    (h (nerve ℕ) (fun _ => inferInstance) (isSifted_nerve_of_semilatticeSup ℕ) (𝟙 _))
  exact absurd (hb.1 ⟨nerveEquiv.symm (b + 1), rfl⟩) (Nat.not_succ_le_self _)

/-- The whole simplicial set is closed under sifted colimits. -/
theorem isClosedUnderSiftedColimits_top (X : SSet.{u}) :
    IsClosedUnderSiftedColimits.{w} (⊤ : X.Subcomplex) :=
  fun _ _ _ _ _ _ => trivial

/-- The vertices of `nerve P` lying in a set are those of the full subcomplex. -/
theorem mem_iff {P : Type u} [Preorder P] (S : Set P) (x : (nerve P) _⦋0⦌) :
    x ∈ (fullSubcomplex (nerve P) {v | nerveEquiv v ∈ S}).obj (op ⦋0⦌) ↔ nerveEquiv x ∈ S :=
  FullSubcomplexSanity.vertex_mem_iff x

/-- The greatest element of the chain `0 < 1` is closed under sifted colimits, although the
colimit of the empty diagram, the least element, is missing. -/
theorem isClosedUnderSiftedColimits_one :
    IsClosedUnderSiftedColimits.{0}
        (fullSubcomplex (nerve (Fin 2)) {v | nerveEquiv v ∈ ({1} : Set (Fin 2))}) ∧
      IsLUB (∅ : Set (Fin 2)) 0 ∧ (0 : Fin 2) ∉ ({1} : Set (Fin 2)) := by
  refine ⟨fun K _ hK p c hc => ?_, ⟨by simp, fun x _ => Fin.zero_le _⟩, by simp⟩
  obtain ⟨k₀⟩ := hK.1
  rw [mem_iff]
  have h := ((isColimitCocone_nerve_iff_isLUB _ c).1 hc).1 ⟨k₀, rfl⟩
  have h1 := (mem_iff _ _).1 (p.app _ k₀).2
  exact le_antisymm (Fin.le_last _) (le_of_eq_of_le h1.symm h)

/-- The natural numbers among those with a top element. -/
abbrev finiteNumbers : Set (WithTop ℕ) :=
  {x | x ≠ (⊤ : WithTop ℕ)}

/-- The inclusion of the natural numbers in those with a top element. -/
noncomputable def chain : nerve ℕ ⟶ nerve (WithTop ℕ) :=
  nerveMap (WithTop.coe_mono (α := ℕ)).functor

/-- The finite numbers are not closed under sifted colimits among the natural numbers with a top
element: the top is the colimit of all finite numbers. -/
theorem not_isClosedUnderSiftedColimits_finite :
    ¬ IsClosedUnderSiftedColimits.{0}
      (fullSubcomplex (nerve (WithTop ℕ)) {v | nerveEquiv v ∈ finiteNumbers}) := by
  intro h
  let p := Subcomplex.lift chain
    (FullSubcomplexSanity.range_le (X := nerve (WithTop ℕ))
      (P := {v | nerveEquiv v ∈ finiteNumbers}) chain fun y => WithTop.coe_ne_top)
  obtain ⟨c, hc⟩ := exists_coconeApex_eq_of_upperBound (p ≫ Subcomplex.ι _) (⊤ : WithTop ℕ)
    fun _ => le_top
  refine (mem_iff _ _).1 (h (nerve ℕ) (fun _ => inferInstance)
    (isSifted_nerve_of_semilatticeSup ℕ) p c
      ((isColimitCocone_nerve_iff_isLUB _ c).2 ?_)) hc
  rw [hc, Subcomplex.lift_ι]
  refine ⟨fun _ _ => le_top, fun b hb => ?_⟩
  induction b with
  | top => exact le_rfl
  | coe n =>
    have h' : ((n + 1 : ℕ) : WithTop ℕ) ≤ (n : WithTop ℕ) := hb ⟨nerveEquiv.symm (n + 1), rfl⟩
    exact absurd (WithTop.coe_le_coe.1 h') (Nat.not_succ_le_self n)

/-- The presheaves of sets that preserve finite products are closed under sifted colimits among all
presheaves on a small category with finite coproducts. -/
theorem isClosedUnderSiftedColimits_productPresheaves (A : Type u) [SmallCategory A]
    [Limits.HasFiniteCoproducts A] :
    IsClosedUnderSiftedColimits.{u} (fullSubcomplex (nerve (Aᵒᵖ ⥤ Type u))
      {P | Limits.PreservesFiniteProducts (nerveEquiv P)}) :=
  fun _ hK hs p _ hc => (vertex_mem_fullSubcomplex_iff _).2
    (preservesFiniteProducts_coconeApex (p := p ≫ Subcomplex.ι _) hK hs
      (fun k => (vertex_mem_fullSubcomplex_iff _).1 (p.app _ k).2) hc)

/-- One of two isomorphic objects is not closed under sifted colimits: the other one is the colimit
of a point. -/
theorem not_isClosedUnderSiftedColimits_false :
    ¬ IsClosedUnderSiftedColimits.{0}
      (fullSubcomplex (nerve (Codiscrete Bool)) {x | nerveEquiv x = Codiscrete.mk false}) := by
  intro h
  let p := Subcomplex.lift (SSet.const (nerveEquiv.symm (Codiscrete.mk false)) :
      nerve PUnit ⟶ nerve (Codiscrete Bool))
    (FullSubcomplexSanity.range_le (X := nerve (Codiscrete Bool))
      (P := {x | nerveEquiv x = Codiscrete.mk false}) _ fun _ => rfl)
  have hα : IsUniversalFamily.{0, 0} (p ≫ Subcomplex.ι _) (a := Codiscrete.mk true)
      fun _ => (Codiscrete.iso _ _).hom :=
    ⟨fun _ => Subsingleton.elim (α := Unit) _ _, fun b β _ => ⟨(Codiscrete.iso _ _).hom,
      fun _ => Subsingleton.elim (α := Unit) _ _, fun _ _ => Subsingleton.elim (α := Unit) _ _⟩⟩
  obtain ⟨c, hc, ha⟩ := hα.exists_isColimitCocone
  have := (vertex_mem_fullSubcomplex_iff _).1 (h _ (fun _ => inferInstance)
    (FoundationalLemmas.Sifted.isSifted_nerve_of_orderTop PUnit) p c hc)
  rw [ha] at this
  exact Bool.noConfusion (congrArg Codiscrete.as this)

open FoundationalLemmas.GoodTypes in
/-- Among the involutions without fixed point and a terminal object added to them, those without
fixed point are not closed under sifted colimits. -/
theorem not_isClosedUnderSiftedColimits_freeInvol :
    ¬ IsClosedUnderSiftedColimits.{0}
      (fullSubcomplex (nerve (WithTerminal FreeInvol)) {x | nerveEquiv x ≠ .star}) := by
  intro h
  let F := InvolShape.incl ⋙ WithTerminal.incl
  let p := Subcomplex.lift (nerveMap F)
    (FullSubcomplexSanity.range_le (X := nerve (WithTerminal FreeInvol))
      (P := {x | nerveEquiv x ≠ .star}) _ fun y (h : WithTerminal.of _ = .star) => by
        cases h)
  have hα : ∀ q, q = nerveMap F → IsUniversalFamily.{0, 1} q
      (a := (.star : WithTerminal FreeInvol)) fun _ => WithTerminal.starTerminal.from _ := by
    rintro _ rfl
    refine ⟨fun _ => WithTerminal.starTerminal.hom_ext _ _, fun b β hβ => ?_⟩
    cases b with
    | star => exact ⟨𝟙 _, fun _ => WithTerminal.starTerminal.hom_ext _ _,
        fun _ _ => WithTerminal.starTerminal.hom_ext _ _⟩
    | of X =>
      refine (not_nonempty_cocone_incl ⟨⟨X,
        { app := fun n => β (nerveEquiv.symm n), naturality := fun m n f => ?_ }⟩⟩).elim
      have h := hβ (nerve.edgeMk f)
      rw [nerve.homEquiv_edgeMk_map_nerveMap] at h
      exact h.trans (Category.comp_id _).symm
  obtain ⟨c, hc, ha⟩ := (hα (p ≫ Subcomplex.ι _) (Subcomplex.lift_ι _ _)).exists_isColimitCocone
  have := (vertex_mem_fullSubcomplex_iff _).1 (h _ small_nerve_involShape
    isSifted_nerve_involShape p c hc)
  rw [ha] at this
  exact this rfl

end SiftedColimitsSanity

end InfinityCat
