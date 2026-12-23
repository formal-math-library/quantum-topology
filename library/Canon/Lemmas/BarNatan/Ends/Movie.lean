/-
The entries of a movie of tangle diagrams commute with the differentials, keep the homological
degree and are homogeneous.
-/
import Canon.Lemmas.BarNatan.Ends.Degree
import Canon.Lemmas.BarNatan.Ends.Relabel
import Canon.Lemmas.BarNatan.MovieCompEntry
import Canon.Lemmas.BarNatan.MovieDottedDegree

/-!
# The entries of a movie of tangle diagrams

The entries `BarNatan.TangleMovie.entry` of a movie of tangle diagrams are the product of the
matrices of its steps.  They commute with the differentials of the brackets of the first and of the
last frame, so that they are the entries of a chain map, and they are homogeneous of the degree of
the movie.

## Main results

* `BarNatan.TangleMovie.isChainMap_entry`: the entries of a movie of tangle diagrams commute with
  the differentials.
* `BarNatan.TangleMovie.entry_mem_homogeneous`: the entries are homogeneous.
-/

open CategoryTheory

namespace BarNatan

/-- A state of a tangle diagram without crossings has the homological degree `0`. -/
theorem cubeHeight_sub_numNegative_eq_zero {s : List Bool} (X : OrientedTangleDiagram s)
    (hX : X.numCrossings = 0) (a : X.State) : (cubeHeight a : ℤ) - X.numNegative = 0 := by
  have : IsEmpty (Fin X.numCrossings) := by rw [hX]; infer_instance
  have e1 : cubeHeight a = 0 := by
    unfold cubeHeight
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun c => isEmptyElim c
  have e2 : X.numNegative = 0 := by
    unfold OrientedTangleDiagram.numNegative
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun c => isEmptyElim c
  rw [e1, e2]
  rfl

/-- The entries of an elementary string interaction vanish between states of different homological
degrees. -/
theorem LocalStep.entry_eq_zero_of_degree {s : List Bool} {L L' : OrientedTangleDiagram s}
    (σ : LocalStep L L') (a : L.State) (a' : L'.State)
    (h : (cubeHeight a : ℤ) - L.numNegative ≠ cubeHeight a' - L'.numNegative) :
    σ.entry a a' = 0 := by
  rcases σ.exists_localEquiv_or_numCrossings_eq_zero with ⟨E, hE⟩ | ⟨h1, h2⟩
  · exact hE ▸ E.support a a' h
  · exact absurd ((cubeHeight_sub_numNegative_eq_zero L h1 a).trans
      (cubeHeight_sub_numNegative_eq_zero L' h2 a').symm) h

/-- Homogeneity of the matrix entries of a chain map is not affected by rewriting its source
and its target along equalities of complexes. -/
theorem eqToHom_comp_f_mem_homogeneous_of_ends {k : ℕ}
    {K L K' L' : CochainComplex (Mat_ (Cob3l k)) ℤ}
    (hK : K = K') (hL : L' = L) (f : K' ⟶ L') (d : ℤ)
    (hf : ∀ (i : ℤ) (q : (K'.X i).ι) (q' : (L'.X i).ι),
      (f.f i) q q' ∈ Cob3l.homogeneous ((K'.X i).X q).smoothing ((L'.X i).X q').smoothing d)
    (i : ℤ) (p : (K.X i).ι) (p' : (L.X i).ι) :
    ((eqToHom hK ≫ f ≫ eqToHom hL).f i) p p' ∈
      Cob3l.homogeneous ((K.X i).X p).smoothing ((L.X i).X p').smoothing d := by
  subst hK hL
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact hf i p p'

variable {s : List Bool}

/-- The matrix entries of the chain map with entries `m` between the brackets of two tangle
diagrams: if the entry from a state `a` to a state `a'` is homogeneous of degree
`grade X a - grade Y a' + c`, then every matrix entry of the chain map is homogeneous of degree
`(n₊(X) - n₋(X)) - (n₊(Y) - n₋(Y)) + c`. -/
theorem bracketMap_f_mem_homogeneous_of_ends {X Y : OrientedTangleDiagram s}
    (so : LinearOrder X.State) (so' : LinearOrder Y.State)
    (m : ∀ (a : X.State) (a' : Y.State), Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a'))
    (hm : IsChainMap X Y m) (c : ℤ)
    (h : ∀ a a', m a a' ∈ Cob3l.homogeneous (X.smoothing a) (Y.smoothing a')
      (LocalEquiv.grade X a - LocalEquiv.grade Y a' + c))
    (i : ℤ) (p : (((toKob s.length).obj (khovanovBracket X Fin.instLinearOrder so)).obj.X i).ι)
    (p' : (((toKob s.length).obj (khovanovBracket Y Fin.instLinearOrder so')).obj.X i).ι) :
    ((bracketMap X Y so so' m hm).hom.f i) p p' ∈ Cob3l.homogeneous _ _
      ((X.numPositive : ℤ) - X.numNegative - ((Y.numPositive : ℤ) - Y.numNegative) + c) := by
  refine eqToHom_comp_f_mem_homogeneous_of_ends
    (toKob_obj_khovanovBracket_obj X inferInstance so)
    (toKob_obj_khovanovBracket_obj Y inferInstance so').symm
    (cubeComplexHom _ _ inferInstance so X.numNegative inferInstance so' Y.numNegative m hm) _
    (fun j q q' => ?_) i p p'
  have hq := (mem_cubeLayer_iff _ _ _).1 (cubeVertex_mem so X.numNegative j q)
  have hq' := (mem_cubeLayer_iff _ _ _).1 (cubeVertex_mem so' Y.numNegative j q')
  have hd : LocalEquiv.grade X (cubeVertex so X.numNegative j q) -
      LocalEquiv.grade Y (cubeVertex so' Y.numNegative j q') + c =
      (X.numPositive : ℤ) - X.numNegative - ((Y.numPositive : ℤ) - Y.numNegative) + c := by
    unfold LocalEquiv.grade
    rw [hq, hq']
    ring
  exact hd ▸ h (cubeVertex so X.numNegative j q) (cubeVertex so' Y.numNegative j q')

namespace TangleStep

/-- The entries of a step of a movie of tangle diagrams commute with the differentials. -/
theorem isChainMap_entry : ∀ {X Y : OrientedTangleDiagram s} (σ : TangleStep X Y),
    IsChainMap X Y σ.entry
  | _, _, .act D σ T J ν hJ J' ν' hJ' =>
    D.isChainMap_tangleActEntry σ.entry T J ν hJ J' ν' hJ' σ.isChainMap_entry
  | _, _, .relabel e r π h => isChainMap_tangleRelabelEntry e r π h.1 h.2.1

/-- The entries of a step of a movie of tangle diagrams vanish between states of different
homological degrees. -/
theorem entry_eq_zero_of_degree : ∀ {X Y : OrientedTangleDiagram s} (σ : TangleStep X Y)
    (a : X.State) (a' : Y.State), (cubeHeight a : ℤ) - X.numNegative ≠
      cubeHeight a' - Y.numNegative → σ.entry a a' = 0
  | _, _, .act D σ T J ν hJ J' ν' hJ', a, a', h =>
    D.tangleActEntry_eq_zero_of_degree σ.entry T J ν hJ J' ν' hJ' σ.entry_eq_zero_of_degree a a' h
  | _, _, .relabel e r π h', a, a', h => by
    refine tangleRelabelEntry_eq_zero e r π fun ha => h ?_
    rw [ha, cubeHeight_cubeReindex, h'.card_sign.1]

/-- The Euler characteristic of a step of a movie of tangle diagrams: that of its interaction, `0`
for a relabelling. -/
def eulerDegree : ∀ {X Y : OrientedTangleDiagram s}, TangleStep X Y → ℤ
  | _, _, .act _ σ _ _ _ _ _ _ _ => σ.eulerDegree
  | _, _, .relabel _ _ _ _ => 0

/-- The entries of a step of a movie of tangle diagrams are homogeneous of the difference of the
degree shifts plus the Euler characteristic of the step. -/
theorem entry_mem_homogeneous : ∀ {X Y : OrientedTangleDiagram s} (σ : TangleStep X Y)
    (a : X.State) (a' : Y.State), σ.entry a a' ∈ Cob3l.homogeneous (X.smoothing a) (Y.smoothing a')
      (LocalEquiv.grade X a - LocalEquiv.grade Y a' + σ.eulerDegree)
  | _, _, .act D σ T J ν hJ J' ν' hJ', a, a' =>
    D.tangleActEntry_mem_homogeneous σ.entry T J ν hJ J' ν' hJ' _ σ.entry_mem_homogeneous a a'
  | X, Y, .relabel e r π h, a, a' =>
    (add_zero (LocalEquiv.grade X a - LocalEquiv.grade Y a')).symm ▸
      tangleRelabelEntry_mem_homogeneous e r π h a a'

end TangleStep

namespace TangleMovie

/-- The degree of a movie of tangle diagrams followed by a step. -/
theorem degree_snoc {X : OrientedTangleDiagram s} : ∀ {Y Z : OrientedTangleDiagram s}
    (m : TangleMovie X Y) (σ : TangleStep Y Z), (m.snoc σ).degree = m.degree + σ.eulerDegree
  | _, _, _, .act _ σ _ _ _ _ _ _ _ => by cases σ <;> rfl
  | _, _, _, .relabel _ _ _ _ => (add_zero _).symm

/-- The entries of a movie of tangle diagrams vanish between states of different homological
degrees. -/
theorem entry_eq_zero_of_degree {X : OrientedTangleDiagram s} :
    ∀ {Y : OrientedTangleDiagram s} (m : TangleMovie X Y) (a : X.State) (c : Y.State),
      (cubeHeight a : ℤ) - X.numNegative ≠ cubeHeight c - Y.numNegative → m.entry a c = 0
  | _, @Quiver.Path.nil _ (tangleMovieQuiver _) _, a, c, h =>
    cubeDelta_of_ne _ fun hac => h (by rw [hac])
  | _, @Quiver.Path.cons _ (tangleMovieQuiver _) _ Y _ m σ, a, c, h => by
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : (cubeHeight a : ℤ) - X.numNegative = cubeHeight b - Y.numNegative
    · rw [σ.entry_eq_zero_of_degree b c (hb ▸ h), Limits.comp_zero]
    · rw [entry_eq_zero_of_degree m a b hb, Limits.zero_comp]

/-- The entries of a movie of tangle diagrams followed by a step are the product of the entries of
the movie and of the step within each homological degree. -/
theorem entry_snoc {X Y Z : OrientedTangleDiagram s} (m : TangleMovie X Y) (σ : TangleStep Y Z) :
    (m.snoc σ).entry = compEntry m.entry σ.entry := by
  funext a c
  refine (Finset.sum_subset (Finset.subset_univ _) fun b _ hb => ?_).symm
  rw [entry_eq_zero_of_degree m a b fun h => hb ?_, Limits.zero_comp]
  rw [mem_cubeLayer_iff]
  omega

/-- **The entries of a movie of tangle diagrams commute with the differentials.** -/
theorem isChainMap_entry {X : OrientedTangleDiagram s} :
    ∀ {Y : OrientedTangleDiagram s} (m : TangleMovie X Y), IsChainMap X Y m.entry
  | _, @Quiver.Path.nil _ (tangleMovieQuiver _) _ => isChainMap_cubeDelta_self X
  | _, @Quiver.Path.cons _ (tangleMovieQuiver _) _ _ _ m σ =>
    (entry_snoc m σ).symm ▸ (isChainMap_entry m).compEntry σ.isChainMap_entry

/-- The entries of a movie of tangle diagrams are homogeneous of the difference of the degree shifts
plus the degree of the movie. -/
theorem entry_mem_homogeneous {X : OrientedTangleDiagram s} :
    ∀ {Y : OrientedTangleDiagram s} (m : TangleMovie X Y) (a : X.State) (c : Y.State),
      m.entry a c ∈ Cob3l.homogeneous (X.smoothing a) (Y.smoothing c)
        (LocalEquiv.grade X a - LocalEquiv.grade Y c + m.degree)
  | _, @Quiver.Path.nil _ (tangleMovieQuiver _) _, a, c => by
    have h := cubeDelta_mem_homogeneous X.toTangleDiagram a c
    by_cases hac : a = c
    · subst hac
      have e : LocalEquiv.grade X a - LocalEquiv.grade X a + 0 = 0 := by ring
      exact e.symm ▸ h
    · rw [TangleMovie.entry, cubeDelta_of_ne _ hac]
      exact zero_mem _
  | Z, @Quiver.Path.cons _ (tangleMovieQuiver _) _ Y _ m σ, a, c => by
    refine sum_mem fun b _ => ?_
    have h := Cob3l.comp_mem_homogeneous (entry_mem_homogeneous m a b)
      (σ.entry_mem_homogeneous b c)
    have e : LocalEquiv.grade X a - LocalEquiv.grade Y b + TangleMovie.degree m +
        (LocalEquiv.grade Y b - LocalEquiv.grade Z c + σ.eulerDegree) =
        LocalEquiv.grade X a - LocalEquiv.grade Z c + (TangleMovie.snoc m σ).degree := by
      rw [degree_snoc]
      ring
    rw [e] at h
    exact h

end TangleMovie

end BarNatan
