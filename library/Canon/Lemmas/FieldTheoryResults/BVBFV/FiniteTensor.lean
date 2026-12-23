/-
States on two parts of finitely many points.
-/
import Canon.FieldTheoryResults.BVBFV.StateProduct
import Canon.Lemmas.FieldTheoryResults.BVBFV.FiniteStates
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# The states on finitely many points as a tensor product

For a part `s` of a finite manifold of dimension zero every formal functional of the fields is
determined by its values on lists of fields on `s` followed by fields off `s`.  A generalised
inverse of the finite matrix of these values writes it as a finite sum of products on any given
finite set of lists.

## Main results

* `FieldTheoryResults.BVBFV.isLetterSymmetric_mul`: a product is symmetric in the letters if the factors are.
* `FieldTheoryResults.BVBFV.isDenseTensorProduct_of_dim_zero`: the states on two complementary parts.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

/-- A matrix over a field has a generalised inverse. -/
theorem exists_generalisedInverse {K α β : Type*} [Field K] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Matrix α β K) :
    ∃ C : Matrix β α K, A * C * A = A := by
  obtain ⟨h₀, hh₀⟩ := LinearMap.exists_rightInverse_of_surjective (Matrix.toLin' A).rangeRestrict
    (LinearMap.range_rangeRestrict _)
  obtain ⟨h, hh⟩ := LinearMap.exists_extend h₀
  refine ⟨LinearMap.toMatrix' h, Matrix.toLin'.injective (LinearMap.ext fun x => ?_)⟩
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
  have h1 := LinearMap.congr_fun hh ((Matrix.toLin' A).rangeRestrict x)
  have h2 := LinearMap.congr_fun hh₀ ((Matrix.toLin' A).rangeRestrict x)
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.codRestrict_apply,
    LinearMap.id_apply] at h1 h2 ⊢
  exact (congrArg (Matrix.toLin' A) h1).trans (congrArg Subtype.val h2)

/-- A formal functional moves a field to the front with the Koszul sign. -/
theorem map_moveFront {W : GradedSpace} {R : Type*} [CommRing R] [Algebra ℝ R]
    {G : List W.Point → R} (hG : G ∈ formalFunctionals W R) (pre post : List W.Point)
    (x : W.Point) :
    G (pre ++ x :: post) =
      koszulSign R (W.degree x.1) (W.listDegree pre) * G (x :: (pre ++ post)) := by
  induction pre generalizing G with
  | nil => simp [GradedSpace.listDegree]
  | cons z pre ih =>
    have h1 := ih (insertion_mem hG z)
    have h2 : G (z :: x :: (pre ++ post)) =
        koszulSign R (W.degree z.1) (W.degree x.1) * G (x :: z :: (pre ++ post)) :=
      hG.2.2 [] (pre ++ post) z x
    simp only [insertion] at h1
    rw [List.cons_append, h1, h2, listDegree_cons, koszulSign_add_right,
      koszulSign_comm (W.degree z.1), List.cons_append]
    ring

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι ρ : Type} {aPart : Set N} {deg : ρ → ℕ}

/-- The product of formal functionals symmetric in the letters is symmetric in the letters. -/
theorem isLetterSymmetric_mul {R : Type} [CommRing R] [Algebra ℝ R]
    {f g : List (compositeSpace n N ι ρ aPart deg).Point → R}
    (hf : f ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) R)
    (hg : g ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) R)
    (hf' : IsLetterSymmetric f) (hg' : IsLetterSymmetric g) :
    IsLetterSymmetric (mul f g) := by
  intro pre post inA u v a b q α
  set ε : R := koszulSign R (if inA then (n : ℤ) - 1 else 1) (if inA then (n : ℤ) - 1 else 1)
  set x : (compositeSpace n N ι ρ aPart deg).Point :=
    ⟨Sum.inr (inA, ⟨u ++ a :: b :: v, by simp⟩, q), α⟩
  set y : (compositeSpace n N ι ρ aPart deg).Point :=
    ⟨Sum.inr (inA, ⟨u ++ b :: a :: v, by simp⟩, q), α⟩
  have hd : (compositeSpace n N ι ρ aPart deg).degree x.1 =
      (compositeSpace n N ι ρ aPart deg).degree y.1 := by
    simp [x, y, compositeSpace]
  have e : ∀ {p : List (compositeSpace n N ι ρ aPart deg).Point → R}, IsLetterSymmetric p →
      insertion x p = ε • insertion y p :=
    fun hp => funext fun l => hp [] l inA u v a b q α
  rw [map_moveFront (mul_mem hf hg), map_moveFront (mul_mem hf hg) pre post y, mul_cons, mul_cons,
    e hf', e hg', hd, _root_.BVBFV.smul_mul', _root_.BVBFV.mul_smul', Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

section Points

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) N]
  [IsManifold (𝓡 0) ∞ N] {ι : Type} {aPart : Set N} {s : Set N}

open scoped Classical in
/-- The part on `s` of a field on points. -/
def pointPartForm (s : Set N) (c : FieldKind ι) :
    KindForms 0 N aPart c →ₗ[ℝ] KindForms 0 N aPart c where
  toFun α := ⟨fun y => if y ∈ s then α.1 y else 0,
    fun _ => PointFunctional.contDiffOn_point _ _, fun y hy => by simp [α.2.2 y hy]⟩
  map_add' α β := Subtype.ext (funext fun y => by by_cases h : y ∈ s <;> simp [h])
  map_smul' z α := Subtype.ext (funext fun y => by by_cases h : y ∈ s <;> simp [h])

/-- The part on `s` of a variable. -/
def pointPart (s : Set N) :
    (boundarySpace 0 N ι aPart).Point → (boundarySpace 0 N ι aPart).Point
  | ⟨Sum.inl (_, _, r), _⟩ => r.elim
  | ⟨Sum.inr c, α⟩ => ⟨Sum.inr c, pointPartForm s c α⟩

/-- Taking a part keeps the kind. -/
theorem pointPart_index (s : Set N) (x : (boundarySpace 0 N ι aPart).Point) : (pointPart s x).1 = x.1 := by
  obtain ⟨⟨_, _, r⟩ | c, α⟩ := x
  · exact r.elim
  · rfl

/-- A part is zero outside. -/
theorem pointPartForm_apply_of_notMem {c : FieldKind ι} (α : KindForms 0 N aPart c) {y : N}
    (hy : y ∉ s) : (pointPartForm s c α).1 y = 0 := by
  classical
  exact if_neg hy

variable {F G : List (boundarySpace 0 N ι aPart).Point → LaurentSeries ℂ}

/-- A formal functional is additive in the two parts of a field. -/
theorem map_cons_pointPart (hG : G ∈ formalFunctionals (boundarySpace 0 N ι aPart) (LaurentSeries ℂ))
    (x : (boundarySpace 0 N ι aPart).Point) (l : List (boundarySpace 0 N ι aPart).Point) :
    G (x :: l) = G (pointPart s x :: l) + G (pointPart sᶜ x :: l) := by
  classical
  obtain ⟨⟨_, _, r⟩ | c, α⟩ := x
  · exact r.elim
  · have h : pointPartForm s c α + pointPartForm sᶜ c α = α :=
      Subtype.ext (funext fun y => by by_cases h : y ∈ s <;> simp [pointPartForm, h])
    conv_lhs => rw [← h]
    exact hG.1 [] l (Sum.inr c) _ _

/-- The values on the lists of parts on `s` followed by parts off `s` determine a formal
functional. -/
theorem map_eq_sum_splits
    (hG : G ∈ formalFunctionals (boundarySpace 0 N ι aPart) (LaurentSeries ℂ)) (s : Set N)
    (l : List (boundarySpace 0 N ι aPart).Point) :
    G l = ((splits (LaurentSeries ℂ) l).map fun p =>
      p.2.2 * G (p.1.map (pointPart s) ++ p.2.1.map (pointPart sᶜ))).sum := by
  induction l generalizing G with
  | nil => simp [splits]
  | cons x l ih =>
    simp only [splits, sum_map_flatMap_pair]
    rw [map_cons_pointPart (s := s) hG x l]
    refine congrArg₂ (· + ·) ((ih (insertion_mem hG (pointPart s x))).trans rfl) ?_
    refine (ih (insertion_mem hG (pointPart sᶜ x))).trans
      (congrArg List.sum (List.map_congr_left fun p _ => ?_))
    have hdeg : (boundarySpace 0 N ι aPart).listDegree (p.1.map (pointPart s)) =
        (boundarySpace 0 N ι aPart).listDegree p.1 := by
      simp [GradedSpace.listDegree, List.map_map, Function.comp_def, pointPart_index]
    simp only [insertion, List.map_cons]
    rw [map_moveFront hG (p.1.map (pointPart s)) (p.2.1.map (pointPart sᶜ)) (pointPart sᶜ x), hdeg,
      pointPart_index]
    linear_combination (-(p.2.2 * G (pointPart sᶜ x ::
      (p.1.map (pointPart s) ++ p.2.1.map (pointPart sᶜ))))) *
        koszulSign_mul_self (R := LaurentSeries ℂ) ((boundarySpace 0 N ι aPart).degree x.1)
          ((boundarySpace 0 N ι aPart).listDegree p.1)

/-- A part off `s` is not seen by a functional supported on `s`. -/
theorem insertion_pointPart_eq_zero (hG : G ∈ supportedFunctionals s) {t : Set N}
    (h : Disjoint s t) (x : (boundarySpace 0 N ι aPart).Point) :
    insertion (pointPart t x) G = 0 := by
  obtain ⟨⟨_, _, r⟩ | ⟨b, I, q⟩, α⟩ := x
  · exact r.elim
  · exact funext fun l => hG [] l b I q _ fun y hy =>
      pointPartForm_apply_of_notMem α (Set.disjoint_left.1 h hy)

/-- A functional supported on `s` sees only the parts on `s`. -/
theorem map_eq_map_pointPart (hG : G ∈ formalFunctionals (boundarySpace 0 N ι aPart) (LaurentSeries ℂ))
    (hs : G ∈ supportedFunctionals s) (l : List (boundarySpace 0 N ι aPart).Point) :
    G l = G (l.map (pointPart s)) := by
  induction l generalizing G with
  | nil => rfl
  | cons x l ih =>
    have h0 := congrFun (insertion_pointPart_eq_zero hs (t := sᶜ) disjoint_compl_right x) l
    simp only [insertion, Pi.zero_apply] at h0
    rw [map_cons_pointPart (s := s) hG x l, h0, add_zero, List.map_cons]
    exact ih (insertion_mem hG (pointPart s x)) fun pre => hs (pointPart s x :: pre)

/-- The product of a functional supported on `s` and one supported off `s`, on parts on `s`
followed by parts off `s`. -/
theorem mul_pointParts {f g : List (boundarySpace 0 N ι aPart).Point → LaurentSeries ℂ}
    (hf : f ∈ supportedFunctionals s) (hg : g ∈ supportedFunctionals sᶜ)
    (u v : List (boundarySpace 0 N ι aPart).Point) :
    mul f g (u.map (pointPart s) ++ v.map (pointPart sᶜ)) =
      f (u.map (pointPart s)) * g (v.map (pointPart sᶜ)) := by
  have z₁ : ∀ h : List (boundarySpace 0 N ι aPart).Point → LaurentSeries ℂ, ∀ l,
      mul h 0 l = 0 ∧ mul 0 h l = 0 := fun h l => by simp [mul]
  induction u generalizing f with
  | cons x u ih =>
    simp only [List.map_cons, List.cons_append, mul_cons]
    rw [insertion_pointPart_eq_zero hg disjoint_compl_left x, (z₁ _ _).1, add_zero,
      ih (f := insertion (pointPart s x) f) fun pre => hf (pointPart s x :: pre)]
    rfl
  | nil =>
    simp only [List.map_nil, List.nil_append]
    induction v generalizing f g with
    | nil => exact mul_nil f g
    | cons y v ih =>
      simp only [List.map_cons, mul_cons]
      rw [insertion_pointPart_eq_zero hf disjoint_compl_right y, (z₁ _ _).2, zero_add,
        ih (f := twist ((boundarySpace 0 N ι aPart).degree (pointPart sᶜ y).1) f)
          (g := insertion (pointPart sᶜ y) g) (fun pre => hg (pointPart sᶜ y :: pre))
          (fun pre post inA I q α hα => by
            show koszulSign _ _ _ * f _ = 0
            rw [hf pre post inA I q α hα, mul_zero])]
      simp [twist, insertion, GradedSpace.listDegree]

/-- The value of a formal functional on parts on `s` between fixed lists, a functional of the
fields supported on `s`. -/
theorem pointSlice_mem (hF : F ∈ formalFunctionals (boundarySpace 0 N ι aPart) (LaurentSeries ℂ))
    (hF' : IsLetterSymmetric F) (s : Set N) (u v : List (boundarySpace 0 N ι aPart).Point) :
    let f := fun l : List (boundarySpace 0 N ι aPart).Point => F (u ++ (l.map (pointPart s) ++ v))
    f ∈ formalFunctionals (boundarySpace 0 N ι aPart) (LaurentSeries ℂ) ∧ IsLetterSymmetric f ∧
      f ∈ supportedFunctionals s := by
  have hsplit : ∀ (pre post : List (boundarySpace 0 N ι aPart).Point) x,
      u ++ ((pre ++ x :: post).map (pointPart s) ++ v) =
        (u ++ pre.map (pointPart s)) ++ pointPart s x :: (post.map (pointPart s) ++ v) := by
    simp
  refine ⟨⟨fun pre post i a b => ?_, fun pre post i z a => ?_, fun pre post x y => ?_⟩,
    fun pre post inA w w' a b q α => ?_, fun pre post inA I q α hα => ?_⟩
  · rcases i with ⟨_, _, r⟩ | c
    · exact r.elim
    · simp only [hsplit, pointPart]
      exact (congrArg (fun w => F (_ ++ ⟨Sum.inr c, w⟩ :: _)) ((pointPartForm s c).map_add a b)).trans
        (hF.1 _ _ (Sum.inr c) _ _)
  · rcases i with ⟨_, _, r⟩ | c
    · exact r.elim
    · simp only [hsplit, pointPart]
      exact (congrArg (fun w => F (_ ++ ⟨Sum.inr c, w⟩ :: _)) ((pointPartForm s c).map_smul z a)).trans
        (hF.2.1 _ _ (Sum.inr c) _ _)
  · simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append]
    have h := hF.2.2 (u ++ pre.map (pointPart s)) (post.map (pointPart s) ++ v) (pointPart s x) (pointPart s y)
    simp only [pointPart_index, List.append_assoc] at h
    exact h
  · simp only [hsplit]
    exact hF' _ _ inA w w' a b q _
  · classical
    simp only [hsplit, pointPart]
    have h0 : pointPartForm s (inA, I, q) α = 0 :=
      Subtype.ext (funext fun y => by by_cases h : y ∈ s <;> simp [pointPartForm, h, hα])
    erw [h0]
    exact map_zero_field hF _ _ _

variable [DiscreteTopology N] [T2Space N] [CompactSpace N] [Finite N]

/-- **On finitely many points the states on a part and on the other points make all states their
completed tensor product**, and on any finite set of lists the approximation is exact. -/
theorem isDenseTensorProduct_of_dim_zero (oN : Manifold.Orientation (𝓡 0) N) (s : Set N) :
    IsDenseTensorProduct (supportedStates ι Empty aPart Empty.elim oN s)
      (supportedStates ι Empty aPart Empty.elim oN sᶜ)
      (stateSpace ι aPart Empty Empty.elim oN) mul := by
  classical
  have st := fun (t : Set N) (f : List (boundarySpace 0 N ι aPart).Point → LaurentSeries ℂ)
      (hf : f ∈ supportedStates ι Empty aPart Empty.elim oN t) =>
    And.intro ((mem_stateSpace_iff_of_dim_zero oN).1 hf.1) hf.2
  refine ⟨fun f hf g hg => ⟨(mem_stateSpace_iff_of_dim_zero oN).2
      ⟨BVBFV.mul_mem (st _ f hf).1.1 (st _ g hg).1.1, isLetterSymmetric_mul (st _ f hf).1.1
        (st _ g hg).1.1 (st _ f hf).1.2 (st _ g hg).1.2⟩, fun f' _ a => ?_, fun g' _ a => ?_⟩,
    fun k f g hf hg hind hs i => funext fun l => ?_, fun F hF S ε hε => ?_⟩
  · rw [_root_.BVBFV.add_mul', _root_.BVBFV.smul_mul']
  · rw [_root_.BVBFV.mul_add', _root_.BVBFV.mul_smul']
  · have hv : ∑ j, g j (l.map (pointPart sᶜ)) • f j = 0 := funext fun m => by
      have h := congrFun hs (m.map (pointPart s) ++ l.map (pointPart sᶜ))
      simp only [Finset.sum_apply, mul_pointParts (hf _).2 (hg _).2, Pi.zero_apply] at h
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← h]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← map_eq_map_pointPart (st _ _ (hf j)).1.1 (hf j).2, mul_comm]
    rw [map_eq_map_pointPart (st _ _ (hg i)).1.1 (hg i).2]
    exact Fintype.linearIndependent_iff.1 hind _ hv i
  obtain ⟨hF₁, hF₂⟩ := (mem_stateSpace_iff_of_dim_zero oN).1 hF
  let U : Finset (List (boundarySpace 0 N ι aPart).Point) :=
    S.biUnion fun p => ((splits (LaurentSeries ℂ) p.1).map fun r => r.1.map (pointPart s)).toFinset
  let V : Finset (List (boundarySpace 0 N ι aPart).Point) :=
    S.biUnion fun p => ((splits (LaurentSeries ℂ) p.1).map fun r => r.2.1.map (pointPart sᶜ)).toFinset
  let A : Matrix U V (LaurentSeries ℂ) := Matrix.of fun u v => F (u.1 ++ v.1)
  obtain ⟨C, hC⟩ := exists_generalisedInverse A
  let e := Fintype.equivFin (V × U)
  let f : V × U → List (boundarySpace 0 N ι aPart).Point → LaurentSeries ℂ :=
    fun j => C j.1 j.2 • fun l => F ([] ++ (l.map (pointPart s) ++ j.1.1))
  let g : V × U → List (boundarySpace 0 N ι aPart).Point → LaurentSeries ℂ :=
    fun j l => F (j.2.1 ++ (l.map (pointPart sᶜ) ++ []))
  have hf : ∀ j, f j ∈ supportedStates ι Empty aPart Empty.elim oN s := fun j => by
    obtain ⟨h1, h2, h3⟩ := pointSlice_mem hF₁ hF₂ s [] j.1.1
    exact Submodule.smul_mem _ _ ⟨(mem_stateSpace_iff_of_dim_zero oN).2 ⟨h1, h2⟩, h3⟩
  have hg : ∀ j, g j ∈ supportedStates ι Empty aPart Empty.elim oN sᶜ := fun j => by
    obtain ⟨h1, h2, h3⟩ := pointSlice_mem hF₁ hF₂ sᶜ j.2.1 []
    exact ⟨(mem_stateSpace_iff_of_dim_zero oN).2 ⟨h1, h2⟩, h3⟩
  refine ⟨_, fun i => f (e.symm i), fun i => g (e.symm i), fun i => hf _, fun i => hg _,
    fun p hp => ?_⟩
  suffices h : F p.1 = (∑ i, mul (f (e.symm i)) (g (e.symm i))) p.1 by
    rw [h, sub_self, norm_zero]
    exact hε
  rw [Finset.sum_apply, Equiv.sum_comp e.symm fun j => mul (f j) (g j) p.1,
    map_eq_sum_splits hF₁ s p.1]
  simp only [fun j => map_eq_sum_splits
    (BVBFV.mul_mem (st _ _ (hf j)).1.1 (st _ _ (hg j)).1.1) s p.1, mul_pointParts (hf _).2 (hg _).2]
  have swap : ∀ {β : Type} (L : List β) (h : V × U → β → LaurentSeries ℂ),
      ∑ x, (L.map (h x)).sum = (L.map fun r => ∑ x, h x r).sum := fun L h => by
    induction L with
    | nil => simp
    | cons r L ih => simp [Finset.sum_add_distrib, ih]
  rw [swap]
  refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
  rw [← Finset.mul_sum]
  refine congrArg (r.2.2 * ·) ?_
  let u : U := ⟨r.1.map (pointPart s), Finset.mem_biUnion.2
    ⟨p, hp, List.mem_toFinset.2 (List.mem_map.2 ⟨r, hr, rfl⟩)⟩⟩
  let v : V := ⟨r.2.1.map (pointPart sᶜ), Finset.mem_biUnion.2
    ⟨p, hp, List.mem_toFinset.2 (List.mem_map.2 ⟨r, hr, rfl⟩)⟩⟩
  have h := congrFun (congrFun hC u) v
  simp only [Matrix.mul_apply, A, Matrix.of_apply, Finset.sum_mul] at h
  refine h.symm.trans ?_
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  have hidem : ∀ (t : Set N) (l : List (boundarySpace 0 N ι aPart).Point),
      (l.map (pointPart t)).map (pointPart t) = l.map (pointPart t) := fun t l => by
    rw [List.map_map]
    refine List.map_congr_left fun x _ => ?_
    obtain ⟨⟨_, _, z⟩ | c, α⟩ := x
    · exact z.elim
    · exact congrArg (Sigma.mk (Sum.inr c)) (Subtype.ext (funext fun y => by
        by_cases h : y ∈ t <;> simp [pointPartForm, h]))
  simp only [f, g, u, v, Pi.smul_apply, smul_eq_mul, hidem, List.nil_append, List.append_nil]
  ring

end Points

end FieldTheoryResults.BVBFV

end
