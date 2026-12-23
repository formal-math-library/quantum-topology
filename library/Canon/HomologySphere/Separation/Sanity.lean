/-
Tests for the separation of integral homology 3-spheres by finite type invariants.
-/
import Canon.HomologySphere.Separation
import Canon.Manifold3.FiniteType.Sanity
import Canon.Lemmas.Algebra.SaturatedSpan
import Canon.Lemmas.Manifold3.FiniteTypeAugmentation
import Canon.Lemmas.Manifold3.FiniteTypeBaseChange

/-!
# Tests for `HomologySphere.IsSeparatedByFiniteType`

* Separation in a degree: it is the existence of a linear form which vanishes on the term of
  index `d + 1` and takes different values on the two classes; no class is separated from
  itself; the relation is symmetric; it holds for some ring exactly when the difference of the
  two classes in `ℤℳ` lies outside the term of index `d + 1` of the filtration of `ℤℳ`.
* Degree `0`: two classes are separated in `F^as`-degree `0` exactly when no chain of surgeries
  on knots with framings `±1` joins them.  The 3-sphere and a surgery on the trefoil are
  distinct, and no invariant of `F^as`-degree `0` or of `F^b`-degree `0`, over any ring,
  separates them.  Separation for the algebraically split filtration gives it for the boundary
  link filtration, and for the Y-graph filtration it passes to higher degrees.
* Separation of two classes by a finite type invariant in the words of the source; it is
  irreflexive and symmetric; the universe of the ring does not matter; it holds exactly when the
  difference of the two classes lies outside some term of one of the three filtrations of `ℤℳ`.
* Sets separated by finite type invariants: sets with at most one element are; a pair is when
  its two elements are equal or separated; a subset of a separated set is separated; a set is
  separated exactly when two of its elements on which all finite type invariants agree are
  equal, and exactly when no difference of two distinct elements lies in all terms of the three
  filtrations of `ℤℳ`.
* The set of all homology spheres: its separation is the statement of the source about two
  homology spheres with no orientation-preserving diffeomorphism between them; it would separate
  the Poincaré homology sphere from the 3-sphere; and the same statement with the degree `0`
  alone is false for the two filtrations by links.
-/

namespace HomologySphere.SeparationSanity

open scoped Manifold ContDiff

open Manifold3 hiding isIntegralHomologySphere_sphere

open Manifold3.FiniteTypeSanity

universe u

/-! ### Separation in a degree -/

section Degree

variable {R : Type u} [CommRing R] {F : ℕ → Submodule R (HomologySphereClass →₀ R)} {d : ℕ}
  {c c' : HomologySphereClass}

/-- Separation in degree `d` for the algebraically split filtration, written out: a linear form
vanishes on the term of index `d + 1` and takes different values on the two classes. -/
theorem inDegree_asFiltration_iff :
    IsSeparatedByFiniteType.InDegree (asFiltration R) d c c' ↔
      ∃ v : (HomologySphereClass →₀ R) →ₗ[R] R, asFiltration R (d + 1) ≤ LinearMap.ker v ∧
        v (Finsupp.single c 1) ≠ v (Finsupp.single c' 1) :=
  exists_congr fun _ => and_congr ⟨fun h => h.2, fun h => ⟨Or.inl rfl, h⟩⟩ Iff.rfl

/-- Non-example. No class is separated from itself, in any degree and for any family. -/
theorem not_inDegree_self (F : ℕ → Submodule R (HomologySphereClass →₀ R)) (d : ℕ)
    (c : HomologySphereClass) : ¬ IsSeparatedByFiniteType.InDegree F d c c :=
  fun ⟨_, _, h⟩ => h rfl

/-- Separation in a degree is symmetric. -/
theorem inDegree_symm (h : IsSeparatedByFiniteType.InDegree F d c c') :
    IsSeparatedByFiniteType.InDegree F d c' c :=
  let ⟨v, hv, hne⟩ := h
  ⟨v, hv, hne.symm⟩

/-- Non-example. Over a ring with one element no two classes are separated. -/
theorem not_inDegree_of_subsingleton [Subsingleton R] :
    ¬ IsSeparatedByFiniteType.InDegree F d c c' :=
  fun ⟨_, _, h⟩ => h (Subsingleton.elim _ _)

/-- Two classes separated in degree `d` for the algebraically split filtration are separated in
degree `d` for the boundary link filtration. -/
theorem inDegree_boundaryFiltration_of_asFiltration
    (h : IsSeparatedByFiniteType.InDegree (asFiltration R) d c c') :
    IsSeparatedByFiniteType.InDegree (boundaryFiltration R) d c c' :=
  let ⟨v, hv, hne⟩ := h
  ⟨v, isFiniteTypeOfDegree_boundaryFiltration_of_asFiltration hv, hne⟩

/-- Two classes separated in degree `d` for the filtration by Y-graphs are separated in every
degree `e ≥ d` for it. -/
theorem inDegree_yFiltration_of_le {e : ℕ} (hde : d ≤ e)
    (h : IsSeparatedByFiniteType.InDegree (yFiltration R) d c c') :
    IsSeparatedByFiniteType.InDegree (yFiltration R) e c c' :=
  let ⟨v, hv, hne⟩ := h
  ⟨v, isFiniteTypeOfDegree_yFiltration_of_le hde hv, hne⟩

end Degree

/-- Two classes are separated in degree `d`, over some ring, for a family of submodules whose
terms over each ring are spanned by the images of the terms `F₀` over the integers, exactly when
their difference in `ℤℳ` lies outside `F₀ (d + 1)`. -/
theorem exists_inDegree_iff_of_eq_span
    (F : ∀ (R : Type u) [CommRing R], ℕ → Submodule R (HomologySphereClass →₀ R))
    (F₀ : ℕ → Submodule ℤ (HomologySphereClass →₀ ℤ))
    (hF : ∀ (R : Type u) [CommRing R],
      F R = asFiltration R ∨ F R = boundaryFiltration R ∨ F R = yFiltration R)
    (hspan : ∀ (R : Type u) [CommRing R] (d : ℕ), F R d =
      Submodule.span R (homologySphereIntCast R '' (F₀ d : Set (HomologySphereClass →₀ ℤ))))
    (d : ℕ) (c c' : HomologySphereClass) :
    (∃ (R : Type u) (_ : CommRing R), IsSeparatedByFiniteType.InDegree (F R) d c c') ↔
      Finsupp.single c (1 : ℤ) - Finsupp.single c' 1 ∉ F₀ (d + 1) := by
  have key : ∀ (R : Type u) [CommRing R] (v : (HomologySphereClass →₀ R) →ₗ[R] R),
      v (homologySphereIntCast R (Finsupp.single c 1 - Finsupp.single c' 1)) =
        v (Finsupp.single c 1) - v (Finsupp.single c' 1) := by
    intro R _ v
    rw [map_sub, homologySphereIntCast_single, homologySphereIntCast_single, Int.cast_one,
      map_sub]
  constructor
  · rintro ⟨R, _, v, ⟨-, hv⟩, hne⟩ hx
    have h1 := (le_ker_iff_forall_intCast (hspan R (d + 1)) v).1 hv _ hx
    rw [key, sub_eq_zero] at h1
    exact hne h1
  · intro hx
    obtain ⟨R, hR, v, hne, hv⟩ := exists_linearMap_intCast_ne_zero_of_notMem.{u} _ hx
    refine ⟨R, hR, v, ⟨hF R, (le_ker_iff_forall_intCast (hspan R (d + 1)) v).2 hv⟩, ?_⟩
    rw [key] at hne
    exact fun h => hne (sub_eq_zero.2 h)

/-- Two classes are separated in `F^as`-degree `d` over some ring exactly when their difference
lies outside the subgroup `F_{d+1}^as` of `ℤℳ`. -/
theorem exists_inDegree_asFiltration_iff (d : ℕ) (c c' : HomologySphereClass) :
    (∃ (R : Type u) (_ : CommRing R), IsSeparatedByFiniteType.InDegree (asFiltration R) d c c') ↔
      Finsupp.single c (1 : ℤ) - Finsupp.single c' 1 ∉ asFiltration ℤ (d + 1) :=
  exists_inDegree_iff_of_eq_span (fun R _ => asFiltration R) (asFiltration ℤ)
    (fun _ _ => Or.inl rfl) (fun R _ d => asFiltration_eq_span_image_intCast R d) d c c'

/-- Two classes are separated in `F^b`-degree `d` over some ring exactly when their difference
lies outside the subgroup `F_{d+1}^b` of `ℤℳ`. -/
theorem exists_inDegree_boundaryFiltration_iff (d : ℕ) (c c' : HomologySphereClass) :
    (∃ (R : Type u) (_ : CommRing R),
        IsSeparatedByFiniteType.InDegree (boundaryFiltration R) d c c') ↔
      Finsupp.single c (1 : ℤ) - Finsupp.single c' 1 ∉ boundaryFiltration ℤ (d + 1) :=
  exists_inDegree_iff_of_eq_span (fun R _ => boundaryFiltration R)
    (boundaryFiltration ℤ) (fun _ _ => Or.inr (Or.inl rfl))
    (fun R _ d => boundaryFiltration_eq_span_image_intCast R d) d c c'

/-- Two classes are separated in `F^Y`-degree `d` over some ring exactly when their difference
lies outside the subgroup `F_{d+1}^Y` of `ℤℳ`. -/
theorem exists_inDegree_yFiltration_iff (d : ℕ) (c c' : HomologySphereClass) :
    (∃ (R : Type u) (_ : CommRing R), IsSeparatedByFiniteType.InDegree (yFiltration R) d c c') ↔
      Finsupp.single c (1 : ℤ) - Finsupp.single c' 1 ∉ yFiltration ℤ (d + 1) :=
  exists_inDegree_iff_of_eq_span (fun R _ => yFiltration R) (yFiltration ℤ)
    (fun _ _ => Or.inr (Or.inr rfl)) (fun R _ d => yFiltration_eq_span_image_intCast R d) d c c'

/-- The class `c'` is the class of a homology sphere obtained from a homology sphere of class `c`
by surgery along a knot with framing `1` or `-1`. -/
def IsUnitSurgery (c c' : HomologySphereClass) : Prop :=
  ∃ (M W : BordismB.ClosedOrientedManifold 3) (hM : IsIntegralHomologySphere (𝓡 3) M.carrier)
    (hW : IsIntegralHomologySphere (𝓡 3) W.carrier) (K : Knot.Link (𝓡 3) M.carrier 1)
    (T : Knot.Tube K), T.HasUnitFraming ∧
      IsOrientedDehnSurgery M.orientation T (fun _ => 0) (fun _ => 1) W.orientation ∧
      c = HomologySphereClass.mk M hM ∧ c' = HomologySphereClass.mk W hW

/-- Value. Separation in `F^as`-degree `0`: two classes are separated by an invariant of
`F^as`-degree `0`, over some ring, exactly when no chain of surgeries along knots with framings
`1` or `-1`, and of inverses of such surgeries, leads from one to the other.  So the invariants
of `F^as`-degree `0` are the functions on the classes of this equivalence relation. -/
theorem exists_inDegree_asFiltration_zero_iff (c c' : HomologySphereClass) :
    (∃ (R : Type u) (_ : CommRing R), IsSeparatedByFiniteType.InDegree (asFiltration R) 0 c c') ↔
      ¬ Relation.EqvGen IsUnitSurgery c c' := by
  rw [exists_inDegree_asFiltration_iff, not_iff_not]
  have hG : ∀ x ∈ {x : HomologySphereClass →₀ ℤ | ∃ (M : BordismB.ClosedOrientedManifold 3)
      (L : Knot.Link (𝓡 3) M.carrier (0 + 1)) (T : Knot.Tube L),
      IsIntegralHomologySphere (𝓡 3) M.carrier ∧ IsAlgebraicallySplit L ∧
        T.HasUnitFraming ∧ IsLinkBracket ℤ T x},
      ∃ a b, x = Finsupp.single a 1 - Finsupp.single b 1 := by
    rintro y ⟨M, L, T, hM, -, -, hy⟩
    obtain ⟨W, hW, -, rfl⟩ := (isLinkBracket_one_iff ℤ hM T y).1 hy
    exact ⟨_, _, rfl⟩
  refine (Finsupp.single_sub_single_mem_span_iff hG c c').trans ⟨fun h => ?_, fun h => ?_⟩
  · induction h with
    | rel a b h =>
      obtain ⟨M, L, T, hM, -, hT, hy⟩ := h
      obtain ⟨W, hW, hS, hab⟩ := (isLinkBracket_one_iff ℤ hM T _).1 hy
      by_cases hne : a = b
      · rw [hne]
        exact Relation.EqvGen.refl b
      · obtain ⟨rfl, rfl⟩ := Finsupp.eq_and_eq_of_single_sub_single_eq hne hab
        exact Relation.EqvGen.rel _ _ ⟨M, W, hM, hW, L, T, hT, hS, rfl, rfl⟩
    | refl a => exact Relation.EqvGen.refl a
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans _ _ _ ih2
  · refine Relation.EqvGen.mono ?_ _ _ h
    rintro a b ⟨M, W, hM, hW, K, T, hT, hS, rfl, rfl⟩
    exact ⟨M, K, T, hM, isAlgebraicallySplit_of_le_one hM K le_rfl, hT,
      (isLinkBracket_one_iff ℤ hM T _).2 ⟨W, hW, hS, rfl⟩⟩

/-- Non-example. Degree `0` is not enough to separate homology spheres: there is a class
different from the class of the 3-sphere, that of a surgery on the trefoil with framing `1`,
which no invariant of `F^as`-degree `0` and no invariant of `F^b`-degree `0`, over any ring,
separates from the 3-sphere. -/
theorem exists_ne_forall_not_inDegree_zero :
    ∃ c : HomologySphereClass, c ≠ HomologySphereClass.unitSphere ∧
      ∀ (R : Type u) [CommRing R],
        ¬ IsSeparatedByFiniteType.InDegree (asFiltration R) 0 HomologySphereClass.unitSphere c ∧
        ¬ IsSeparatedByFiniteType.InDegree (boundaryFiltration R) 0
          HomologySphereClass.unitSphere c := by
  obtain ⟨T, W, hW, -, hT, hne, hs, -⟩ := exists_isLinkBracket_trefoil ℤ
  refine ⟨HomologySphereClass.mk W hW, hne, fun R _ => ⟨?_, ?_⟩⟩
  · rintro ⟨v, hv, h⟩
    exact h ((eq_of_isFiniteTypeOfDegree_zero (v := v) isIntegralHomologySphere_sphere hW T hT
      hs).1 hv)
  · rintro ⟨v, hv, h⟩
    exact h ((eq_of_isFiniteTypeOfDegree_zero (v := v) isIntegralHomologySphere_sphere hW T hT
      hs).2 hv isBoundaryLink_trefoil)

/-! ### Separation by a finite type invariant -/

section Separation

variable {c c' : HomologySphereClass}

/-- The relation in the words of the source: some commutative ring `R`, some `d` and some linear
form `v` on `Rℳ` exist such that `v(c) ≠ v(c')` and `v` is a finite type invariant of
`F^as`-degree `d`, of `F^b`-degree `d` or of `F^Y`-degree `d`. -/
theorem rel_iff :
    IsSeparatedByFiniteType.Rel c c' ↔
      ∃ (R : Type) (_ : CommRing R) (d : ℕ) (v : (HomologySphereClass →₀ R) →ₗ[R] R),
        v (Finsupp.single c 1) ≠ v (Finsupp.single c' 1) ∧
          (IsFiniteTypeOfDegree (asFiltration R) d v ∨
            IsFiniteTypeOfDegree (boundaryFiltration R) d v ∨
            IsFiniteTypeOfDegree (yFiltration R) d v) := by
  constructor
  · rintro ⟨R, hR, d, ⟨v, hv, h⟩ | ⟨v, hv, h⟩ | ⟨v, hv, h⟩⟩
    · exact ⟨R, hR, d, v, h, Or.inl hv⟩
    · exact ⟨R, hR, d, v, h, Or.inr (Or.inl hv)⟩
    · exact ⟨R, hR, d, v, h, Or.inr (Or.inr hv)⟩
  · rintro ⟨R, hR, d, v, h, hv | hv | hv⟩
    · exact ⟨R, hR, d, Or.inl ⟨v, hv, h⟩⟩
    · exact ⟨R, hR, d, Or.inr (Or.inl ⟨v, hv, h⟩)⟩
    · exact ⟨R, hR, d, Or.inr (Or.inr ⟨v, hv, h⟩)⟩

/-- Non-example. No class is separated from itself by a finite type invariant. -/
theorem not_rel_self (c : HomologySphereClass) :
    ¬ IsSeparatedByFiniteType.Rel c c := by
  rintro ⟨R, _, d, h | h | h⟩
  · exact not_inDegree_self _ d c h
  · exact not_inDegree_self _ d c h
  · exact not_inDegree_self _ d c h

/-- Two classes separated by a finite type invariant are distinct. -/
theorem ne_of_rel (h : IsSeparatedByFiniteType.Rel c c') : c ≠ c' := by
  rintro rfl
  exact not_rel_self c h

/-- Separation by a finite type invariant is symmetric. -/
theorem rel_symm (h : IsSeparatedByFiniteType.Rel c c') :
    IsSeparatedByFiniteType.Rel c' c := by
  obtain ⟨R, hR, d, h⟩ := h
  exact ⟨R, hR, d, h.imp inDegree_symm (Or.imp inDegree_symm
    inDegree_symm)⟩

/-- Two classes are separated by a finite type invariant exactly when their difference in `ℤℳ`
lies outside some term of one of the three filtrations of `ℤℳ`. -/
theorem rel_iff_exists_sub_notMem :
    IsSeparatedByFiniteType.Rel c c' ↔ ∃ d : ℕ,
      Finsupp.single c (1 : ℤ) - Finsupp.single c' 1 ∉ asFiltration ℤ (d + 1) ∨
        Finsupp.single c (1 : ℤ) - Finsupp.single c' 1 ∉ boundaryFiltration ℤ (d + 1) ∨
        Finsupp.single c (1 : ℤ) - Finsupp.single c' 1 ∉ yFiltration ℤ (d + 1) := by
  constructor
  · rintro ⟨R, hR, d, h | h | h⟩
    · exact ⟨d, Or.inl ((exists_inDegree_asFiltration_iff d c c').1 ⟨R, hR, h⟩)⟩
    · exact ⟨d, Or.inr (Or.inl
        ((exists_inDegree_boundaryFiltration_iff d c c').1 ⟨R, hR, h⟩))⟩
    · exact ⟨d, Or.inr (Or.inr
        ((exists_inDegree_yFiltration_iff d c c').1 ⟨R, hR, h⟩))⟩
  · rintro ⟨d, h | h | h⟩
    · obtain ⟨R, hR, h1⟩ := (exists_inDegree_asFiltration_iff.{0} d c c').2 h
      exact ⟨R, hR, d, Or.inl h1⟩
    · obtain ⟨R, hR, h1⟩ := (exists_inDegree_boundaryFiltration_iff.{0} d c c').2 h
      exact ⟨R, hR, d, Or.inr (Or.inl h1)⟩
    · obtain ⟨R, hR, h1⟩ := (exists_inDegree_yFiltration_iff.{0} d c c').2 h
      exact ⟨R, hR, d, Or.inr (Or.inr h1)⟩

/-- The universe of the ring does not matter: two classes which are separated in some degree,
for one of the three filtrations, over a commutative ring of any universe are separated by a
finite type invariant. -/
theorem rel_of_inDegree {R : Type u} [CommRing R] {d : ℕ}
    (h : IsSeparatedByFiniteType.InDegree (asFiltration R) d c c' ∨
      IsSeparatedByFiniteType.InDegree (boundaryFiltration R) d c c' ∨
      IsSeparatedByFiniteType.InDegree (yFiltration R) d c c') :
    IsSeparatedByFiniteType.Rel c c' := by
  refine rel_iff_exists_sub_notMem.2 ⟨d, ?_⟩
  rcases h with h | h | h
  · exact Or.inl ((exists_inDegree_asFiltration_iff d c c').1 ⟨R, inferInstance, h⟩)
  · exact Or.inr (Or.inl
      ((exists_inDegree_boundaryFiltration_iff d c c').1 ⟨R, inferInstance, h⟩))
  · exact Or.inr (Or.inr
      ((exists_inDegree_yFiltration_iff d c c').1 ⟨R, inferInstance, h⟩))

/-- The clause of the algebraically split filtration is covered by that of the boundary link
filtration: two classes are separated by a finite type invariant exactly when their difference
lies outside some term of the boundary link filtration or of the Y-graph filtration of `ℤℳ`. -/
theorem rel_iff_exists_sub_notMem_boundary_or_y :
    IsSeparatedByFiniteType.Rel c c' ↔ ∃ d : ℕ,
      Finsupp.single c (1 : ℤ) - Finsupp.single c' 1 ∉ boundaryFiltration ℤ (d + 1) ∨
        Finsupp.single c (1 : ℤ) - Finsupp.single c' 1 ∉ yFiltration ℤ (d + 1) := by
  rw [rel_iff_exists_sub_notMem]
  refine exists_congr fun d => ⟨?_, Or.inr⟩
  rintro (h | h | h)
  · exact Or.inl fun hb => h (boundaryFiltration_le_asFiltration (d + 1) hb)
  · exact Or.inl h
  · exact Or.inr h

end Separation

/-! ### Sets separated by finite type invariants -/

section Sets

variable {S T : Set HomologySphereClass}

/-- Example. A set with at most one element, such as the empty set or the set of the 3-sphere
alone, is separated by finite type invariants. -/
theorem isSeparatedByFiniteType_of_subsingleton (h : S.Subsingleton) :
    IsSeparatedByFiniteType S :=
  fun _ hc _ hc' hne => (hne (h hc hc')).elim

/-- A set of two classes is separated by finite type invariants exactly when the two classes are
equal or separated by a finite type invariant. -/
theorem isSeparatedByFiniteType_pair_iff (c c' : HomologySphereClass) :
    IsSeparatedByFiniteType {c, c'} ↔ c = c' ∨ IsSeparatedByFiniteType.Rel c c' := by
  constructor
  · intro h
    by_cases e : c = c'
    · exact Or.inl e
    · exact Or.inr (h (Set.mem_insert c _) (Set.mem_insert_of_mem c rfl) e)
  · rintro (rfl | h)
    · exact isSeparatedByFiniteType_of_subsingleton (by simp)
    · intro a ha b hb hne
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hne rfl).elim
      · exact h
      · exact rel_symm h
      · exact (hne rfl).elim

/-- A subset of a set which finite type invariants separate is separated by them. -/
theorem isSeparatedByFiniteType_mono (hST : S ⊆ T) (h : IsSeparatedByFiniteType T) :
    IsSeparatedByFiniteType S :=
  fun _ hc _ hc' hne => h (hST hc) (hST hc') hne

/-- A set is separated by finite type invariants exactly when two of its elements on which all
finite type invariants agree, with values in the commutative rings of any one universe, are
equal. -/
theorem isSeparatedByFiniteType_iff_forall_eq :
    IsSeparatedByFiniteType S ↔
      ∀ c ∈ S, ∀ c' ∈ S,
        (∀ (R : Type u) [CommRing R] (v : (HomologySphereClass →₀ R) →ₗ[R] R) (d : ℕ),
          IsFiniteTypeOfDegree (asFiltration R) d v ∨
            IsFiniteTypeOfDegree (boundaryFiltration R) d v ∨
            IsFiniteTypeOfDegree (yFiltration R) d v →
          v (Finsupp.single c 1) = v (Finsupp.single c' 1)) → c = c' := by
  constructor
  · intro H c hc c' hc' K
    by_contra hne
    obtain ⟨d, h | h | h⟩ := rel_iff_exists_sub_notMem.1 (H hc hc' hne)
    · obtain ⟨R, _, v, hv, hv'⟩ := (exists_inDegree_asFiltration_iff.{u} d c c').2 h
      exact hv' (K R v d (Or.inl hv))
    · obtain ⟨R, _, v, hv, hv'⟩ :=
        (exists_inDegree_boundaryFiltration_iff.{u} d c c').2 h
      exact hv' (K R v d (Or.inr (Or.inl hv)))
    · obtain ⟨R, _, v, hv, hv'⟩ := (exists_inDegree_yFiltration_iff.{u} d c c').2 h
      exact hv' (K R v d (Or.inr (Or.inr hv)))
  · intro H c hc c' hc' hne
    by_contra hsep
    refine hne (H c hc c' hc' fun R _ v d hv => ?_)
    by_contra hv'
    exact hsep (rel_of_inDegree
      (hv.imp (fun h => ⟨v, h, hv'⟩) (Or.imp (fun h => ⟨v, h, hv'⟩) fun h => ⟨v, h, hv'⟩)))

/-- A set is separated by finite type invariants exactly when the difference of two of its
elements lies in all terms of the three filtrations of `ℤℳ` only if the two elements are
equal. -/
theorem isSeparatedByFiniteType_iff_forall_mem :
    IsSeparatedByFiniteType S ↔
      ∀ c ∈ S, ∀ c' ∈ S,
        (∀ d : ℕ, Finsupp.single c (1 : ℤ) - Finsupp.single c' 1 ∈
          asFiltration ℤ d ⊓ boundaryFiltration ℤ d ⊓ yFiltration ℤ d) → c = c' := by
  constructor
  · intro H c hc c' hc' K
    by_contra hne
    obtain ⟨d, h⟩ := rel_iff_exists_sub_notMem.1 (H hc hc' hne)
    obtain ⟨⟨h1, h2⟩, h3⟩ := K (d + 1)
    rcases h with h | h | h
    · exact h h1
    · exact h h2
    · exact h h3
  · intro H c hc c' hc' hne
    by_contra hsep
    refine hne (H c hc c' hc' fun d => ?_)
    rcases d with _ | d
    · rw [asFiltration_zero ℤ, boundaryFiltration_zero ℤ, yFiltration_zero ℤ]
      exact ⟨⟨Submodule.mem_top, Submodule.mem_top⟩, Submodule.mem_top⟩
    · by_contra hd
      refine hsep (rel_iff_exists_sub_notMem.2 ⟨d, ?_⟩)
      by_contra hall
      have h1 := not_or.1 hall
      have h2 := not_or.1 h1.2
      exact hd ⟨⟨not_not.1 h1.1, not_not.1 h2.1⟩, not_not.1 h2.2⟩

end Sets

/-! ### The set of all homology spheres -/

/-- The case of the set of all homology spheres in the words of the source: whenever `M` and
`M'` are oriented integral homology 3-spheres with no orientation-preserving diffeomorphism from
one to the other, some commutative ring `R`, some `d` and some linear form `v` on `Rℳ` exist
such that `v(M) ≠ v(M')` and `v` is a finite type invariant of `F^as`-degree `d`, of
`F^b`-degree `d` or of `F^Y`-degree `d`. -/
theorem isSeparatedByFiniteType_univ_iff :
    IsSeparatedByFiniteType Set.univ ↔
      ∀ (M M' : BordismB.ClosedOrientedManifold 3)
        (hM : IsIntegralHomologySphere (𝓡 3) M.carrier)
        (hM' : IsIntegralHomologySphere (𝓡 3) M'.carrier),
        ¬ M.orientation.Diffeomorphic M'.orientation →
        ∃ (R : Type) (_ : CommRing R) (d : ℕ) (v : (HomologySphereClass →₀ R) →ₗ[R] R),
          v (Finsupp.single (HomologySphereClass.mk M hM) 1) ≠
              v (Finsupp.single (HomologySphereClass.mk M' hM') 1) ∧
            (IsFiniteTypeOfDegree (asFiltration R) d v ∨
              IsFiniteTypeOfDegree (boundaryFiltration R) d v ∨
              IsFiniteTypeOfDegree (yFiltration R) d v) := by
  constructor
  · intro H M M' hM hM' hne
    exact rel_iff.1 (H (Set.mem_univ _) (Set.mem_univ _)
      fun e => hne ((mk_eq_mk_iff M M' hM hM').1 e))
  · intro H c _ c' _ hne
    obtain ⟨M, hM, rfl⟩ := exists_mk_eq c
    obtain ⟨M', hM', rfl⟩ := exists_mk_eq c'
    exact rel_iff.2 (H M M' hM hM' fun e => hne ((mk_eq_mk_iff M M' hM hM').2 e))

/-- The separation of the set of all homology spheres is not an empty statement: it gives that
the Poincaré homology sphere, with each of its orientations, is separated from the 3-sphere by
a finite type invariant. -/
theorem rel_poincareSphere_of_isSeparatedByFiniteType_univ
    (h : IsSeparatedByFiniteType Set.univ) (o : Manifold.Orientation (𝓡 3) PoincareSphere) :
    IsSeparatedByFiniteType.Rel
      (HomologySphereClass.mk { carrier := PoincareSphere, orientation := o }
        isIntegralHomologySphere_poincareSphere)
      (HomologySphereClass.mk sphere isIntegralHomologySphere_sphere) :=
  h (Set.mem_univ _) (Set.mem_univ _) (mk_poincareSphere_ne_mk_sphere.2 o)

/-- Non-example. The same statement with the degree `0` alone is false for the two filtrations
by links: some class different from that of the 3-sphere is separated from it by no invariant
of `F^as`-degree `0` and by none of `F^b`-degree `0`, over any ring. -/
theorem not_pairwise_exists_inDegree_zero :
    ¬ (Set.univ : Set HomologySphereClass).Pairwise fun c c' =>
      ∃ (R : Type u) (_ : CommRing R),
        IsSeparatedByFiniteType.InDegree (asFiltration R) 0 c c' ∨
          IsSeparatedByFiniteType.InDegree (boundaryFiltration R) 0 c c' := by
  intro H
  obtain ⟨c, hc, h⟩ := exists_ne_forall_not_inDegree_zero.{u}
  obtain ⟨R, _, h1 | h1⟩ := H (Set.mem_univ _) (Set.mem_univ _) hc.symm
  · exact (h R).1 h1
  · exact (h R).2 h1

end HomologySphere.SeparationSanity
