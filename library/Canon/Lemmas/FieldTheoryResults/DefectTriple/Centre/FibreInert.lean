/-
Inert morphisms of lettered families with given letters.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Actions.CoCartesianLegs
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.FibreFamilies

/-!
# Inert morphisms in a fibre of the lettered families

A morphism over the identity of the letters is inert when it has one point over each point of the
target.  Maps to a symmetric monoidal infinity-category over the indices send the inert morphisms
to coCartesian edges as soon as they do so for those to families with one point (Lurie, *Higher
algebra*, Remark 2.1.2.19).

## Main definitions and results

* `FieldTheoryResults.DefectTriple.LetterFibre.IsInertHom`, `HasInertLegs`, `KeepsInert`.
* `LetterFibre.IsSmallFibre`: at most one algebra and one module colour.
* `LetterFibre.keepsInert_of_hasInertLegs`.
-/

universe u

open CategoryTheory Simplicial SSet Opposite InfinityCat InfinityCat.SectionKan ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple.LetterFibre

open SplitFamily

variable {S : Letters.{u}} {x y z : LetterFibre S}

/-- The pointed set of members. -/
abbrev fibreIndex (S : Letters.{u}) : LetterFibre S ⥤ FinPtd.{u} :=
  Functor.Fiber.fiberInclusion ⋙ LetteredFamily.toFamily ⋙ splitInclusion ⋙
    ModuleFamily.indexFunctor

/-- The number of members. -/
abbrev memberCount (x : LetterFibre S) : ℕ :=
  x.1.family.obj.card

/-- The number of members is the number of points. -/
theorem card_pts (x : LetterFibre S) : Fintype.card (Pts x) = memberCount x :=
  (Fintype.card_congr (member x.1.family)).trans (Fintype.card_fin _)

/-- A morphism with one point over each point. -/
def IsInertHom (f : x ⟶ y) : Prop :=
  ∀ t, ∃ i, fibreList f t = [i]

/-- Inert morphisms compose. -/
theorem IsInertHom.comp {f : x ⟶ y} {g : y ⟶ z} (hf : IsInertHom f) (hg : IsInertHom g) :
    IsInertHom (f ≫ g) := fun t => by
  obtain ⟨j, hj⟩ := hg t
  obtain ⟨i, hi⟩ := hf j
  exact ⟨i, by rw [fibreList_comp, hj, List.flatMap_singleton, hi]⟩

/-- The projection to a part is inert. -/
theorem isInertHom_toPart (x : LetterFibre S) (p : Pts x → Prop) : IsInertHom (toPart x p) :=
  fun j => ⟨(partEquiv x p j).1, rfl⟩

/-- Inert morphisms are those that are coCartesian among all families of colours. -/
theorem isInertHom_iff (f : x ⟶ y) : IsInertHom f ↔
    IsCoCartesianEdge moduleEnvelope (ComposableArrows.mk₁ (splitInclusion.map f.1.onFamily)) :=
  ⟨fun h => ModuleFamily.isCoCartesianEdge_of_fibre_singleton _ (fun t => (h t).choose)
      fun t => (h t).choose_spec,
    fun h => fun t => (exists_fibre_singleton _ h).imp' (fun ι => ι t) fun _ hι => hι t⟩

/-- At most one algebra colour and at most one module colour. -/
def IsSmallFibre (x : LetterFibre S) : Prop :=
  ∀ i j, (letterOf x i = none ↔ letterOf x j = none) → i = j

/-- A family with at most one point is small. -/
theorem isSmallFibre_of_le_one (h : memberCount x ≤ 1) : IsSmallFibre x := fun i j _ => by
  have : Subsingleton (Pts x) := Fintype.card_le_one_iff_subsingleton.1 ((card_pts x).trans_le h)
  exact Subsingleton.elim i j

/-- The family of one point. -/
abbrev single (x : LetterFibre S) (i : Pts x) : LetterFibre S :=
  part x (· = i)

/-- A family of one point has one member. -/
theorem memberCount_single (x : LetterFibre S) (i : Pts x) : memberCount (single x i) = 1 := by
  classical
  rw [← card_pts, Fintype.card_congr (partEquiv x (· = i))]
  exact Fintype.card_subtype_eq i

/-- The index of a morphism with one member of the target. -/
theorem fibreIndex_map_apply (f : x ⟶ y) (i : Pts x) :
    (fibreIndex S).map f (member x.1.family i) =
      (f.1.onFamily.hom.1.1.map i).map (member y.1.family) :=
  f.1.onFamily.hom.2 i

/-- A member is kept exactly when its point occurs in a list. -/
theorem fibreIndex_map_ne_none_iff (f : x ⟶ y) (i : Pts x) :
    (fibreIndex S).map f (member x.1.family i) ≠ none ↔ ∃ t, i ∈ fibreList f t := by
  refine (not_congr ((iff_of_eq (congrArg (· = none) (fibreIndex_map_apply f i))).trans
    Option.map_eq_none_iff)).trans (Option.ne_none_iff_exists'.trans ?_)
  exact exists_congr fun t => (f.1.onFamily.hom.1.1.mem_fibre i t).symm

/-- An inert morphism has an inert index. -/
theorem isInert_fibreIndex_map {f : x ⟶ y} (hf : IsInertHom f) :
    FinPtd.IsInert ((fibreIndex S).map f) := by
  intro c
  obtain ⟨t, rfl⟩ := (member y.1.family).surjective c
  obtain ⟨i, hi⟩ := hf t
  have hkey : ∀ j, (fibreIndex S).map f (member x.1.family j) = some (member y.1.family t) ↔
      j ∈ fibreList f t := fun j => by
    refine (iff_of_eq (congrArg (· = some _) (fibreIndex_map_apply f j))).trans ?_
    refine Option.map_eq_some_iff.trans ⟨?_, fun h => ⟨t, (f.1.onFamily.hom.1.1.mem_fibre j t).1 h,
      rfl⟩⟩
    rintro ⟨t', h, e⟩
    obtain rfl := (member y.1.family).injective e
    exact (f.1.onFamily.hom.1.1.mem_fibre j t').2 h
  refine ⟨member x.1.family i, (hkey i).2 (hi ▸ List.mem_singleton_self i), fun a ha => ?_⟩
  obtain ⟨j, rfl⟩ := (member x.1.family).surjective a
  exact congrArg _ (List.mem_singleton.1 (hi ▸ (hkey j).1 ha))

/-- A map of indices with one member in the target that keeps one point alone is a projection. -/
theorem edge_eq_rho {n m : ℕ} (hm : m = 1) (i : Fin n) (φ : FinPtd.of.{u} n ⟶ FinPtd.of m)
    (hφ : ∀ a, φ a ≠ none ↔ a = i) :
    (ComposableArrows.mk₁ φ : NFin.{u} _⦋1⦌) = (NFin.rho n i).edge := by
  subst hm
  refine congrArg ComposableArrows.mk₁ (funext fun (a : Fin n) => ?_)
  change φ a = if a = i then some (0 : Fin 1) else none
  by_cases h : a = i
  · obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 ((hφ a).2 h)
    rw [if_pos h, hc, Subsingleton.elim (α := Fin 1) c 0]
  · rw [if_neg h]
    exact not_not.1 fun h' => h ((hφ a).1 h')

/-- The projection to a point lies over the projection of its member. -/
theorem fibreIndex_toPart_single (x : LetterFibre S) (i : Pts x) :
    (ComposableArrows.mk₁ ((fibreIndex S).map (toPart x (· = i))) : NFin.{u} _⦋1⦌) =
      (NFin.rho (memberCount x) (member x.1.family i)).edge := by
  refine edge_eq_rho (memberCount_single x i) _ _ fun a => ?_
  obtain ⟨j, rfl⟩ := (member x.1.family).surjective a
  refine (fibreIndex_map_ne_none_iff _ j).trans
    (Iff.trans ?_ (member x.1.family).apply_eq_iff_eq.symm)
  refine ⟨fun ⟨t, ht⟩ => (List.mem_singleton.1 ht).trans (partEquiv x (· = i) t).2,
    fun e => ⟨(partEquiv x (· = i)).symm ⟨j, e⟩, ?_⟩⟩
  rw [fibreList_toPart, Equiv.apply_symm_apply]
  exact List.mem_singleton_self j

variable {V : SSet.{u}}

/-- A map on the fibre sends inert morphisms to coCartesian edges. -/
def KeepsInert (q : V ⟶ NFin.{u}) (G : nerve (LetterFibre S) ⟶ V) : Prop :=
  ∀ ⦃a b : LetterFibre S⦄ (f : a ⟶ b), IsInertHom f →
    IsCoCartesianEdge q (G.app (op ⦋1⦌) (ComposableArrows.mk₁ f))

/-- A map on a category over the fibre sends inert morphisms to families with one point to
coCartesian edges. -/
def HasInertLegs (q : V ⟶ NFin.{u}) {Q : Type u} [Category.{0} Q] (Φ : Q ⥤ LetterFibre S)
    (G : nerve Q ⟶ V) : Prop :=
  ∀ ⦃a b : Q⦄ (f : a ⟶ b), IsInertHom (Φ.map f) → memberCount (Φ.obj b) = 1 →
    IsCoCartesianEdge q (G.app (op ⦋1⦌) (ComposableArrows.mk₁ f))

variable {q : V ⟶ NFin.{u}} [IsSymmetricMonoidal q]

/-- **A map over the indices keeps inert morphisms when it does so at those to single points.** -/
theorem keepsInert_of_hasInertLegs (G : nerve (LetterFibre S) ⟶ V)
    (hG : G ≫ q = nerveMap (fibreIndex S)) (hlegs : HasInertLegs q (𝟭 _) G) :
    KeepsInert q G := by
  intro a b f hf
  refine NonAbsorbing.isCoCartesianEdge_of_rho inferInstance (sectionEdge G f)
    (n := memberCount b)
    ((congrArg (fun φ => φ.app (op ⦋0⦌) (nerveEquiv.symm b)) hG).trans
      (ComposableArrows.ext₀ rfl)) fun c => ?_
  obtain ⟨j, rfl⟩ := (member b.1.family).surjective c
  refine ⟨_, sectionEdge G (toPart b (· = j)), sectionEdge G (f ≫ toPart b (· = j)),
    hlegs _ (isInertHom_toPart b _) (memberCount_single b j), ?_,
    nonempty_compStruct_sectionEdge G f _,
    hlegs _ (hf.comp (isInertHom_toPart b _)) (memberCount_single b j)⟩
  refine (congrArg (fun φ : nerve (LetterFibre S) ⟶ NFin.{u} =>
    φ.app (op ⦋1⦌) (ComposableArrows.mk₁ (toPart b (· = j)))) hG).trans ?_
  exact (nerveMap_app_mk₁ (fibreIndex S) _).trans (fibreIndex_toPart_single b j)

end FieldTheoryResults.DefectTriple.LetterFibre

end
