/-
The hat and plus homology of a part of the generators along a chain of moves.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.PlusRelation
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.PlusSquare
import Canon.Lemmas.FloerAnalysis.Flavours.SpinBlocks

/-!
# The homology of a Spin^c structure along moves

For a diagram with one basepoint and a set of generators, the complexes of hat and `+` on the set
are given by the counts between its members.  Two diagrams with sets are plus equivalent on them
when at regular paths of any data these counts are equivalent up to every multiplicity by maps
that pass the relative degrees.  Moves
whose maps respect the sets give this relation, it passes along chains, and where the squares on
the sets vanish it gives isomorphic hat and plus homologies of the sets.  For the generators of a
Spin^c structure this is the invariance of the homology of that structure (Ozsváth and Szabó,
Theorem 1.1).

## Main definitions

* `FloerAnalysis.FlavourLevels.setCount D m J S`: the counts between the generators in `S`.
* `FloerAnalysis.FlavourLevels.IsClassClosed D S`: classes of discs join `S` only with `S`.
* `FloerAnalysis.FlavourLevels.ArePlusEquivalentOn D S D' S'`: equivalence at all regular paths.
* `FloerAnalysis.FlavourLevels.HasSquareZeroOn D S`: generic paths square to zero on `S`.

## Main results

* `FloerAnalysis.FlavourLevels.exists_isEquivUpTo_setCount`: maps that respect closed sets.
* `FloerAnalysis.FlavourLevels.arePlusEquivalentOn_of_block`: from maps that respect the sets.
* `FloerAnalysis.FlavourLevels.ArePlusEquivalentOn.of_chain`: along a chain.
* `FloerAnalysis.FlavourLevels.ArePlusEquivalentOn.exists_homology_equiv`: the isomorphisms.
* `FloerAnalysis.FlavourLevels.exists_homology_equiv_of_chain`: for diagrams with analytic data.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff ENNReal Polynomial

noncomputable section

namespace FloerAnalysis.FlavourLevels

variable {D D' D'' : PointedDiagram} {S : Set D.Generator} {S' : Set D'.Generator}
  {S'' : Set D''.Generator}

/-- The count of the discs of index one between two generators of `S` at a drop of levels. -/
abbrev setCount (D : PointedDiagram) (m : Fin D.k) (J : PlusPath D) (S : Set D.Generator)
    (x y : S) (n : ℤ) : ZMod 2 :=
  DiscLevels.count D.lower D.upper (D.w m) J x.1 y.1 n

/-- The counts vanish for negative drops. -/
theorem setCount_of_neg (m : Fin D.k) (J : PlusPath D) (S : Set D.Generator) :
    ∀ x y n, n < 0 → setCount D m J S x y n = 0 :=
  fun x y _ hn => DiscLevels.count_of_neg x.1 y.1 hn

/-- A class of discs joins a generator of the set only with one of the set, and a generator
outside only with one outside. -/
def IsClassClosed (D : PointedDiagram) (S : Set D.Generator) : Prop :=
  ∀ x y : D.Generator, Nonempty (Degeneration.Cls D.lower D.upper x y) → (x ∈ S ↔ y ∈ S)

/-- All generators form a closed set. -/
theorem isClassClosed_univ (D : PointedDiagram) : IsClassClosed D univ :=
  fun _ _ _ => iff_of_true trivial trivial

/-- A count that is not zero has a class. -/
theorem nonempty_cls_of_count_ne_zero {x y : D.Generator} {p : D.Surface} {J : PlusPath D} {n : ℤ}
    (h : DiscLevels.count D.lower D.upper p J x y n ≠ 0) :
    Nonempty (Degeneration.Cls D.lower D.upper x y) := by
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  refine h ?_
  rw [DiscLevels.count, levelCount]
  split_ifs
  · rfl
  · exact @finsum_of_isEmpty _ _ _ hemp _

/-- The counts respect a set that is closed under classes. -/
theorem IsClassClosed.respectsBlock (hS : IsClassClosed D S) (m : Fin D.k) (J : PlusPath D) :
    RespectsBlock (plusCount D m J) (Subtype.val ⁻¹' S) (Subtype.val ⁻¹' S) :=
  fun x y _ h => hS x.1 y.1 (nonempty_cls_of_count_ne_zero h)

/-- At regular paths of any data the counts on the sets are equivalent up to every
multiplicity by maps that pass degrees. -/
def ArePlusEquivalentOn (D : PointedDiagram) (S : Set D.Generator) (D' : PointedDiagram)
    (S' : Set D'.Generator) : Prop :=
  ∀ (A : AnalyticData D) (A' : AnalyticData D') (J : PlusPath D) (J' : PlusPath D'),
    IsPlusRegular A J → IsPlusRegular A' J' → ∀ (m : Fin D.k) (m' : Fin D'.k) (N : ℕ),
      AreDegreeEquivalentUpTo N (setDegree D S) (setDegree D' S') (setCount D m J S)
        (setCount D' m' J' S')

/-- The relation is symmetric. -/
theorem ArePlusEquivalentOn.symm (h : ArePlusEquivalentOn D S D' S') :
    ArePlusEquivalentOn D' S' D S :=
  fun A' A J' J hJ' hJ m' m N => (h A A' J J' hJ hJ' m m' N).symm

/-- The relation is transitive. -/
theorem ArePlusEquivalentOn.trans (hk : 0 < D'.k) (h : ArePlusEquivalentOn D S D' S')
    (h' : ArePlusEquivalentOn D' S' D'' S'') : ArePlusEquivalentOn D S D'' S'' := by
  intro A A'' J J'' hJ hJ'' m m'' N
  have := D.finite_generator
  have := D'.finite_generator
  have := D''.finite_generator
  obtain ⟨A'⟩ := Diag.nonempty_analyticData D'
  obtain ⟨J', hJ'⟩ := exists_isPlusRegular A'
  exact (h A A' J J' hJ hJ' m ⟨0, hk⟩ N).trans (h' A' A'' J' J'' hJ' hJ'' ⟨0, hk⟩ m'' N)
    (setCount_of_neg m J S) (setCount_of_neg _ J' S') (setCount_of_neg m'' J'' S'')

/-- An equivalence of the counts on all generators that respects two closed sets is one on the
sets, and passes degrees there if it does. -/
theorem exists_isEquivUpTo_setCount (hS : IsClassClosed D S) (hS' : IsClassClosed D' S')
    {N : ℕ} {m : Fin D.k} {m' : Fin D'.k} {J : PlusPath D} {J' : PlusPath D'}
    {f : ↥(univ : Set D.Generator) → ↥(univ : Set D'.Generator) → ℤ → ZMod 2}
    (hf : RespectsBlock f (Subtype.val ⁻¹' S) (Subtype.val ⁻¹' S'))
    (hd : PassesDegrees (setDegree D univ) (setDegree D' univ) f)
    (h : IsEquivUpTo N (plusCount D m J) (plusCount D' m' J') f) :
    ∃ g, IsEquivUpTo N (setCount D m J S) (setCount D' m' J' S') g ∧
      PassesDegrees (setDegree D S) (setDegree D' S') g := by
  have := D.finite_generator
  have := D'.finite_generator
  let ε : ∀ (E : PointedDiagram) (V : Set E.Generator),
      V ≃ ↥(Subtype.val ⁻¹' V : Set ↥(univ : Set E.Generator)) := fun E V =>
    ⟨fun x => ⟨⟨x.1, trivial⟩, x.2⟩, fun x => ⟨x.1.1, x.2⟩, fun _ => rfl, fun _ => rfl⟩
  have hR := h.restrict (plusCount_of_neg m J) (plusCount_of_neg m' J') (hS.respectsBlock m J)
    (hS'.respectsBlock m' J') hf
  let deg : ∀ (E : PointedDiagram) (V : Set E.Generator),
      ↥(Subtype.val ⁻¹' V : Set ↥(univ : Set E.Generator)) →
        ↥(Subtype.val ⁻¹' V : Set ↥(univ : Set E.Generator)) → ℤ → Prop :=
    fun E V x y => setDegree E univ x.1 y.1
  have hl : ∀ E V, PassesDegrees (setDegree E V) (deg E V) (mapCoeff (ZMod 2) (ε E V)) :=
    fun E V => passesDegrees_mapCoeff fun _ _ _ => Iff.rfl
  have hr : ∀ E V, PassesDegrees (deg E V) (setDegree E V) (mapCoeff (ZMod 2) (ε E V).symm) :=
    fun E V => passesDegrees_mapCoeff fun _ _ _ => Iff.rfl
  have hmid : PassesDegrees (deg D S) (deg D' S')
      (restrictCoeff f (Subtype.val ⁻¹' S) (Subtype.val ⁻¹' S')) :=
    fun x y n x' y' n' => hd x.1 y.1 n x'.1 y'.1 n'
  exact ⟨_, ((isEquivUpTo_mapCoeff (ε D S) fun _ _ _ _ _ => rfl).comp hR (setCount_of_neg m J S)
    (fun x y => plusCount_of_neg m J x.1 y.1) fun x y => plusCount_of_neg m' J' x.1 y.1).comp
    (isEquivUpTo_mapCoeff (c' := setCount D' m' J' S') (ε D' S').symm fun _ _ _ _ _ => rfl)
    (setCount_of_neg m J S) (fun x y => plusCount_of_neg m' J' x.1 y.1)
    (setCount_of_neg m' J' S'),
    ((hl D S).convolve hmid).convolve (hr D' S')⟩

/-- **Maps that respect the sets give the relation.** -/
theorem arePlusEquivalentOn_of_block (hS : IsClassClosed D S) (hS' : IsClassClosed D' S')
    (h : ∀ (A : AnalyticData D) (A' : AnalyticData D') (J : PlusPath D) (J' : PlusPath D'),
      IsPlusRegular A J → IsPlusRegular A' J' → ∀ (m : Fin D.k) (m' : Fin D'.k) (N : ℕ),
        (∃ f, IsEquivUpTo N (plusCount D m J) (plusCount D' m' J') f ∧
          RespectsBlock f (Subtype.val ⁻¹' S) (Subtype.val ⁻¹' S') ∧
          PassesDegrees (setDegree D univ) (setDegree D' univ) f) ∧
        ∃ g, IsEquivUpTo N (plusCount D' m' J') (plusCount D m J) g ∧
          RespectsBlock g (Subtype.val ⁻¹' S') (Subtype.val ⁻¹' S) ∧
          PassesDegrees (setDegree D' univ) (setDegree D univ) g) :
    ArePlusEquivalentOn D S D' S' := by
  intro A A' J J' hJ hJ' m m' N
  obtain ⟨⟨f, hf, hfS, hfd⟩, g, hg, hgS, hgd⟩ := h A A' J J' hJ hJ' m m' N
  exact ⟨exists_isEquivUpTo_setCount hS hS' hfS hfd hf,
    exists_isEquivUpTo_setCount hS' hS hgS hgd hg⟩

/-- A diagram with one basepoint and a set of its generators. -/
abbrev PlusStage : Type 1 := Σ E : PointedDiagram, Set E.Generator

/-- **The relation along a chain**: if each step keeps one basepoint and gives the relation, so
does a chain of steps. -/
theorem ArePlusEquivalentOn.of_chain {R : PlusStage → PlusStage → Prop}
    (hR : ∀ P Q : PlusStage, P.1.k = 1 → R P Q →
      Q.1.k = 1 ∧ ArePlusEquivalentOn P.1 P.2 Q.1 Q.2)
    (hk : D.k = 1) (hrefl : ArePlusEquivalentOn D S D S)
    (h : Relation.ReflTransGen R ⟨D, S⟩ ⟨D', S'⟩) :
    D'.k = 1 ∧ ArePlusEquivalentOn D S D' S' := by
  suffices key : ∀ Q : PlusStage, Relation.ReflTransGen R ⟨D, S⟩ Q →
      Q.1.k = 1 ∧ ArePlusEquivalentOn D S Q.1 Q.2 from key _ h
  intro Q hQ
  induction hQ with
  | refl => exact ⟨hk, hrefl⟩
  | @tail P Q _ hstep ih =>
    obtain ⟨hPk, hiso⟩ := ih
    obtain ⟨hQk, hiso'⟩ := hR P Q hPk hstep
    exact ⟨hQk, hiso.trans (by omega) hiso'⟩

/-- At a generic path of any data the differential of `+` on the set squares to zero. -/
def HasSquareZeroOn (D : PointedDiagram) (S : Set D.Generator) : Prop :=
  ∀ (A : AnalyticData D) (m : Fin D.k), A.HoldsForGenericPath fun J =>
    ∀ v, levelMap (setCount D m J S) Flavour.plus.levels
      (levelMap (setCount D m J S) Flavour.plus.levels v) = 0

/-- On an admissible diagram the square vanishes on every set closed under classes, given the
inputs for the vanishing of the parities. -/
theorem hasSquareZeroOn_of_isAdmissible (I : MinusParity.SystemInputs) (hk : D.k = 1)
    (hD : D.IsAdmissible) (hS : IsClassClosed D S) : HasSquareZeroOn D S := by
  intro A m
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have := D.finite_generator
  have hp : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  obtain ⟨G, hG, hd, hGJ⟩ := A.holdsForGenericPath_isMinusRegular (p := 3) (by norm_num) hp
  refine ⟨G, hG, hd, fun J hJ v => ?_⟩
  obtain ⟨hpath, hreg⟩ := hGJ J hJ
  obtain ⟨l, w, hw⟩ := A.exists_range_eq_marked
  have hu := A.levelInputs_univ (by norm_num) hp hpath hreg hk m hw hD
    fun x => MinusParity.parity_eq_zero I D hk A hpath hreg x
  have h : DiscLevels.Inputs D.lower D.upper (D.w m) J.1 S :=
    { off := hu.off
      finite := fun x _ y _ n => hu.finite x trivial y trivial n
      nonneg := hu.nonneg
      even := hu.even
      parity_eq_zero := fun x _ => hu.parity_eq_zero x trivial
      closed := fun x y hx hc => (hS x y hc).1 hx }
  exact levelMap_plus_sq_eq_zero (setCount_of_neg m J.1 S) (fun x y n =>
    h.convolve_eq_zero D.isCurveFamily_lower D.isCurveFamily_upper D.crosses x y n) v

/-- A flavour without negative levels is hat or `+`. -/
theorem eq_hat_or_plus {f : Flavour} (hf : (-1 : ℤ) ∉ f.levels) :
    f = Flavour.hat ∨ f = Flavour.plus := by
  obtain ⟨L, hL⟩ := f
  rcases hL with h | h | h | h
  · exact Or.inl (by subst h; rfl)
  · exact Or.inr (by subst h; rfl)
  · exact absurd (h ▸ (by simp : (-1 : ℤ) ∈ Iio (0 : ℤ))) hf
  · exact absurd (show (-1 : ℤ) ∈ L from h.symm ▸ mem_univ _) hf

/-- **Isomorphic homologies of the sets** in hat and `+`, for any data and generic paths. -/
theorem ArePlusEquivalentOn.exists_homology_equiv (h : ArePlusEquivalentOn D S D' S')
    (hsq : HasSquareZeroOn D S) (hsq' : HasSquareZeroOn D' S') {f : Flavour}
    (hf : (-1 : ℤ) ∉ f.levels) (A : AnalyticData D) (A' : AnalyticData D') :
    ∃ (P : PlusPath D → Prop) (P' : PlusPath D' → Prop),
      A.HoldsForGenericPath P ∧ A'.HoldsForGenericPath P' ∧
      ∀ J J', P J → P' J' → ∀ (m : Fin D.k) (m' : Fin D'.k),
        Nonempty (floerHomology (range ∘ D.lower) (range ∘ D.upper) (D.w m) J f S ≃ₗ[(ZMod 2)[X]]
          floerHomology (range ∘ D'.lower) (range ∘ D'.upper) (D'.w m') J' f S') := by
  have : Finite D.Generator := D.finite_generator
  have : Finite D'.Generator := D'.finite_generator
  have : Finite S := Subtype.finite
  have : Finite S' := Subtype.finite
  refine ⟨fun J => ∀ b : Bool, cond b (IsPlusRegular A J) (∀ m v,
      levelMap (setCount D m J S) Flavour.plus.levels
        (levelMap (setCount D m J S) Flavour.plus.levels v) = 0),
    fun J => ∀ b : Bool, cond b (IsPlusRegular A' J) (∀ m v,
      levelMap (setCount D' m J S') Flavour.plus.levels
        (levelMap (setCount D' m J S') Flavour.plus.levels v) = 0),
    A.toNearlySymmetricData.holdsForGenericPath_forall fun
      | true => holdsForGenericPath_isPlusRegular A
      | false => A.toNearlySymmetricData.holdsForGenericPath_forall fun m => hsq A m,
    A'.toNearlySymmetricData.holdsForGenericPath_forall fun
      | true => holdsForGenericPath_isPlusRegular A'
      | false => A'.toNearlySymmetricData.holdsForGenericPath_forall fun m => hsq' A' m,
    fun J J' hJ hJ' m m' => ?_⟩
  have hN := fun N => h A A' J J' (hJ true) (hJ' true) m m' N
  rcases eq_hat_or_plus hf with rfl | rfl
  · obtain ⟨g, hg, -⟩ := (hN 0).1
    exact nonempty_linearEquiv_hat (G := S) (G' := S') (setCount_of_neg m J S)
      (setCount_of_neg m' J' S') hg
  · exact nonempty_linearEquiv_plus (G := S) (G' := S') (setCount_of_neg m J S)
      (setCount_of_neg m' J' S')
      (hJ false m) (hJ' false m') fun N => (hN N).areEquivalentUpTo

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- **The homology of a set of generators along a chain**, for diagrams with analytic data: for
generic paths the homologies in hat and `+` of the sets at the two ends are isomorphic. -/
theorem exists_homology_equiv_of_chain (E E' : AnalyticDiagram o) (hd : 0 < E.genus + 1 - 1)
    (hd' : 0 < E'.genus + 1 - 1) (S : Set E.Generator) (S' : Set E'.Generator)
    {R : PlusStage → PlusStage → Prop}
    (hR : ∀ P Q : PlusStage, P.1.k = 1 → R P Q →
      Q.1.k = 1 ∧ ArePlusEquivalentOn P.1 P.2 Q.1 Q.2)
    (hrefl : ArePlusEquivalentOn (AnalyticBridge.pointed E hd) S (AnalyticBridge.pointed E hd) S)
    (hsq : HasSquareZeroOn (AnalyticBridge.pointed E hd) S)
    (hsq' : HasSquareZeroOn (AnalyticBridge.pointed E' hd') S')
    (hjoin : Relation.ReflTransGen R ⟨AnalyticBridge.pointed E hd, S⟩
      ⟨AnalyticBridge.pointed E' hd', S'⟩)
    {f : Flavour} (hf : (-1 : ℤ) ∉ f.levels) :
    E.HoldsForGenericPath fun J => E'.HoldsForGenericPath fun J' =>
      Nonempty (E.homology J f S ≃ₗ[(ZMod 2)[X]] E'.homology J' f S') := by
  obtain ⟨-, he⟩ := ArePlusEquivalentOn.of_chain hR rfl hrefl hjoin
  obtain ⟨P, P', ⟨G, hG, hGd, hGP⟩, ⟨G', hG', hGd', hGP'⟩, hPP⟩ :=
    he.exists_homology_equiv hsq hsq' hf (AnalyticBridge.data E hd) (AnalyticBridge.data E' hd')
  exact AnalyticBridge.holdsForGenericPath_of_data E hd ⟨G, hG, hGd, fun J hJ =>
    AnalyticBridge.holdsForGenericPath_of_data E' hd' ⟨G', hG', hGd', fun J' hJ' =>
      hPP J.1 J'.1 (hGP J hJ) (hGP' J' hJ') (0 : Fin 1) (0 : Fin 1)⟩⟩

end FloerAnalysis.FlavourLevels
