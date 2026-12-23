/-
Two dots and three dots generate the same relations between disoriented cobordisms.
-/
import Canon.Lemmas.ClarkMorrisonWalker.DeloopBeside

/-!
# Two dots or three

Where the sphere with one dot and the cutting of necks hold, a disc with two dots vanishes as soon
as one with three does, and conversely.  For the neck across the cylinder over a circle writes a
disc with `k` dots as dotted discs times spheres with `k` and `k + 1` dots, and cutting a sphere
with two dots makes it twice itself.

## Main results

* `ClarkMorrisonWalker.DotReplacement.twoDots_mem`, `threeDots_mem`: each follows from the other.
* `ClarkMorrisonWalker.DotReplacement.relationSpan_eq`: so the relations with three dots in place
  of two span what the local relations span.
-/

noncomputable section

namespace ClarkMorrisonWalker.DotReplacement

open CategoryTheory Sum LocalPicture DisorientedSurface DeloopBeside

variable {R : Type} [CommRing R] {S T U : DisorientedSmoothing}

/-- A surface as a formal combination. -/
def single (Y : DisorientedSurface S T) : Free.of R S ⟶ Free.of R T :=
  Finsupp.single (DisorientedCobordism.mk Y) 1

/-- Formal surfaces compose as surfaces glue. -/
theorem single_comp {f : DisorientedSurface S T} {g : DisorientedSurface T U}
    {M : DisorientedSurface S U} (h : (f.comp g).IsHomeomorphic M) :
    (single f : Free.of R S ⟶ _) ≫ single g = single M := by
  refine (Free.single_comp_single R DisorientedSmoothing _ _ 1 1).trans ?_
  rw [one_mul]
  exact congrArg (Finsupp.single · (1 : R)) (Quotient.sound h)

/-- The product is the identity. -/
theorem single_product : (single (DisorientedSurface.product T) : Free.of R T ⟶ _) = 𝟙 _ :=
  rfl

/-- A sphere with one dot, less the empty picture. -/
abbrev dottedSphere : LocalCombination R :=
  ⟨DisorientedSmoothing.empty, Finsupp.single (sphere.withDots fun _ => 1) 1 -
    Finsupp.single (DisorientedSurface.product _) 1⟩

/-- A tube, less the discs with one dot. -/
abbrev neck : LocalCombination R :=
  ⟨DisorientedSmoothing.ofCircles Bool, Finsupp.single tube 1 -
    Finsupp.single dottedFirst 1 - Finsupp.single dottedSecond 1⟩

/-- A disc with `k` dots. -/
abbrev dots (k : ℕ) : LocalCombination R :=
  ⟨DisorientedSmoothing.ofCircles Unit, Finsupp.single (disc.withDots fun _ => k) 1⟩

/-- A disc with dots put beside a product is the cap beside it. -/
theorem glueRelation_dots (T : DisorientedSmoothing) (k : ℕ) :
    glueRelation T (dots k : LocalCombination R) = single (capBeside T k) :=
  Finsupp.mapDomain_single

variable {L : Set (LocalCombination R)}

/-- A relation put into any surface is in the span. -/
theorem comp_glue_mem {r : LocalCombination R} (hr : r ∈ L)
    (f : Free.of R S ⟶ Free.of R (T.disjointUnion r.1)) :
    f ≫ glueRelation T r ∈ relationSpan L (Free.of R S) (Free.of R T) :=
  Submodule.subset_span ⟨r, hr, T, f, 𝟙 _, by simp⟩

variable (T)

/-- A sphere with `k` dots beside the product. -/
def sphereBeside (k : ℕ) : Free.of R T ⟶ Free.of R T :=
  single ((DisorientedSurface.product T).addSphere k)

/-- A disc over the circle followed by one under it is a sphere. -/
theorem cup_comp_cap (d e : ℕ) :
    (single (cupBeside T d) : Free.of R T ⟶ _) ≫ single (capBeside T e) =
      sphereBeside T (d + e) :=
  single_comp (cupBeside_comp_capBeside_isHomeomorphic T d e)

/-- A sphere with one dot can be left out. -/
theorem sphereBeside_one_sub_mem (hs : dottedSphere ∈ L) :
    (sphereBeside T 1 : Free.of R T ⟶ _) - 𝟙 _ ∈ relationSpan L _ _ := by
  obtain ⟨f, hM, hX⟩ := exists_dottedSphereCut ((DisorientedSurface.product T).addSphere 1) none
    (fun _ => Option.some_ne_none _) rfl rfl
  have h := comp_glue_mem (T := T) hs (single f)
  rw [show glueRelation T (dottedSphere : LocalCombination R) =
      single ((sphere.withDots fun _ => 1).insertPicture T) -
        single ((DisorientedSurface.product DisorientedSmoothing.empty).insertPicture T) from by
      simp only [glueRelation, dottedSphere, Finsupp.mapDomain_sub, Finsupp.mapDomain_single]
      rfl, Preadditive.comp_sub, single_comp hM,
    single_comp (hX.trans (addSphere_eraseRegion_isHomeomorphic T 1)), single_product] at h
  exact h

/-- The cylinder over the new circle, less the two ways of cutting it. -/
def cylinder : Free.of R (withCircle T) ⟶ Free.of R (withCircle T) :=
  𝟙 _ - single (capBeside T 0) ≫ single (cupBeside T 1) -
    single (capBeside T 1) ≫ single (cupBeside T 0)

/-- The cylinder can be cut. -/
theorem cylinder_mem (ht : neck ∈ L) :
    (cylinder T : Free.of R (withCircle T) ⟶ _) ∈ relationSpan L _ _ := by
  obtain ⟨f, hM, hA, hB⟩ := exists_cylinderCut T
  have h := comp_glue_mem (T := withCircle T) ht (single f)
  rw [show glueRelation (withCircle T) (neck : LocalCombination R) =
      single (tube.insertPicture (withCircle T)) -
        single (dottedFirst.insertPicture (withCircle T)) -
        single (dottedSecond.insertPicture (withCircle T)) from by
      simp only [glueRelation, neck, Finsupp.mapDomain_sub, Finsupp.mapDomain_single]
      rfl, Preadditive.comp_sub, Preadditive.comp_sub, single_comp hM, single_comp hA,
    single_comp hB, single_product] at h
  rwa [← single_comp (IsHomeomorphic.rfl' _), ← single_comp (IsHomeomorphic.rfl' _)] at h

/-- A sphere with two dots vanishes. -/
theorem sphereBeside_two_mem (hs : dottedSphere ∈ L) (ht : neck ∈ L) :
    (sphereBeside T 2 : Free.of R T ⟶ _) ∈ relationSpan L _ _ := by
  have h : single (cupBeside T 1) ≫ cylinder T ≫ single (capBeside T 1) ∈
      relationSpan L (Free.of R T) (Free.of R T) :=
    comp_mem_relationSpan _ (mem_relationSpan_comp (cylinder_mem T ht) _)
  have e : single (cupBeside T 1) ≫ cylinder T ≫ single (capBeside T 1) =
      sphereBeside T 2 - sphereBeside T 1 ≫ (sphereBeside T 2 : Free.of R T ⟶ _) -
        sphereBeside T 2 ≫ sphereBeside T 1 := by
    simp only [cylinder, Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc,
      Category.id_comp, cup_comp_cap]
    rw [← Category.assoc (single (cupBeside T 1)), ← Category.assoc (single (cupBeside T 1)),
      cup_comp_cap, cup_comp_cap]
  have h1 : (sphereBeside T 1 : Free.of R T ⟶ _) - 𝟙 _ ∈ relationSpan L _ _ :=
    sphereBeside_one_sub_mem T hs
  have hl := mem_relationSpan_comp h1 (sphereBeside T 2)
  have hr := comp_mem_relationSpan (sphereBeside T 2) h1
  rw [Preadditive.sub_comp, Category.id_comp] at hl
  rw [Preadditive.comp_sub, Category.comp_id] at hr
  rw [e] at h
  convert neg_mem (add_mem (add_mem h hl) hr) using 1
  abel

/-- A disc under the circle, cut. -/
theorem capBeside_sub_mem (ht : neck ∈ L) (k : ℕ) :
    (single (capBeside T k) : Free.of R (withCircle T) ⟶ Free.of R T) -
        single (capBeside T 0) ≫ sphereBeside T (1 + k) -
        single (capBeside T 1) ≫ sphereBeside T k ∈ relationSpan L _ _ := by
  have h := mem_relationSpan_comp (cylinder_mem T ht)
    (single (capBeside T k) : Free.of R (withCircle T) ⟶ Free.of R T)
  simpa only [cylinder, Preadditive.sub_comp, Category.assoc, Category.id_comp, cup_comp_cap,
    zero_add] using h

/-- **Three dots give two.** -/
theorem twoDots_mem (hs : dottedSphere ∈ L) (ht : neck ∈ L) (h3 : dots 3 ∈ L) :
    glueRelation T (dots 2 : LocalCombination R) ∈ relationSpan L _ _ := by
  have e3 : (sphereBeside T 3 : Free.of R T ⟶ _) ∈ relationSpan L _ _ := by
    have := comp_glue_mem (T := T) h3 (single (cupBeside T 0) : Free.of R T ⟶ _)
    rwa [glueRelation_dots, cup_comp_cap] at this
  have h : glueRelation T (dots 2 : LocalCombination R) - single (capBeside T 0) ≫ sphereBeside T 3 -
      single (capBeside T 1) ≫ sphereBeside T 2 ∈ relationSpan L _ _ := by
    rw [glueRelation_dots]
    exact capBeside_sub_mem T ht 2
  convert add_mem (add_mem h (comp_mem_relationSpan (single (capBeside T 0)) e3))
    (comp_mem_relationSpan (single (capBeside T 1)) (sphereBeside_two_mem T hs ht)) using 1
  abel

/-- **Two dots give three.** -/
theorem threeDots_mem (ht : neck ∈ L) (h2 : dots 2 ∈ L) :
    glueRelation T (dots 3 : LocalCombination R) ∈ relationSpan L _ _ := by
  have e : ∀ d, (sphereBeside T (d + 2) : Free.of R T ⟶ _) ∈ relationSpan L _ _ := fun d => by
    have := comp_glue_mem (T := T) h2 (single (cupBeside T d) : Free.of R T ⟶ _)
    rwa [glueRelation_dots, cup_comp_cap] at this
  have h : glueRelation T (dots 3 : LocalCombination R) - single (capBeside T 0) ≫ sphereBeside T 4 -
      single (capBeside T 1) ≫ sphereBeside T 3 ∈ relationSpan L _ _ := by
    rw [glueRelation_dots]
    exact capBeside_sub_mem T ht 3
  convert add_mem (add_mem h (comp_mem_relationSpan (single (capBeside T 0)) (e 2)))
    (comp_mem_relationSpan (single (capBeside T 1)) (e 1)) using 1
  abel

/-- A span of relations lies in another if each relation does, wherever it is put. -/
theorem relationSpan_le {L' : Set (LocalCombination R)}
    (h : ∀ r ∈ L, ∀ T, glueRelation T r ∈ relationSpan L' _ _)
    (X Y : Free R DisorientedSmoothing) : relationSpan L X Y ≤ relationSpan L' X Y :=
  Submodule.span_le.2 fun _ ⟨r, hr, T, f, g, e⟩ =>
    e ▸ comp_mem_relationSpan f (mem_relationSpan_comp (h r hr T) g)

/-- **The local relations with three dots in place of two span what they span.** -/
theorem relationSpan_eq {L' : Set (LocalCombination R)} (hs : dottedSphere ∈ L) (ht : neck ∈ L)
    (h2 : dots 2 ∈ L) (hL : ∀ r, r ∈ L' ↔ (r ∈ L ∧ r ≠ dots 2) ∨ r = dots 3)
    (X Y : Free R DisorientedSmoothing) : relationSpan L' X Y = relationSpan L X Y := by
  have hne : ∀ r : LocalCombination R, Nat.card r.1.Circle ≠ 1 → r ≠ dots 2 := by
    rintro r hr rfl
    exact hr (Nat.card_unique (α := Unit))
  have hs' : (dottedSphere : LocalCombination R) ∈ L' :=
    (hL _).2 (.inl ⟨hs, hne _ (by
      show Nat.card PEmpty.{1} ≠ 1
      simp)⟩)
  have ht' : (neck : LocalCombination R) ∈ L' :=
    (hL _).2 (.inl ⟨ht, hne _ (by
      show Nat.card Bool ≠ 1
      simp)⟩)
  refine le_antisymm (relationSpan_le (fun r hr T => ?_) X Y)
    (relationSpan_le (fun r hr T => ?_) X Y)
  · rcases (hL r).1 hr with ⟨hr, -⟩ | rfl
    · simpa using comp_glue_mem (T := T) hr (𝟙 _)
    · exact threeDots_mem T ht h2
  · by_cases h : r = dots 2
    · subst h
      exact twoDots_mem T hs' ht' ((hL _).2 (.inr rfl))
    · simpa using comp_glue_mem (T := T) ((hL r).2 (.inl ⟨hr, h⟩)) (𝟙 _)

end ClarkMorrisonWalker.DotReplacement

end
