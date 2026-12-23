import Canon.CobordismSingularities.Structured.Stratum
import Canon.CobordismSingularities.Reduction.Proofs.PushOut
import Canon.Lemmas.Bordism.Higher.FibrePreimage

/-!
# Doubles that avoid a hyperplane

A stratum whose graph avoids the hyperplane of a corner coordinate `a` is the same thing as a
stratum given by halves: families on the positive side of the hyperplane, symmetric in the other
corner coordinates, with the same framed graph.  One way the half is the positive part of the
double, the other way the double is the union of the half and its reflection.

## Main definitions

* `CobordismSingularities.Reduction.negPos a`: the reflection of `ℝ^r` in the coordinate `a`.
* `CobordismSingularities.Reduction.IsHalfStratum a c I G`: a stratum given by halves.

## Main results

* `CobordismSingularities.Reduction.isBundleGraph_congr`: the framed graph depends on the corner
  bundle alone.
* `CobordismSingularities.Reduction.exists_double`: the double of a half.
* `CobordismSingularities.Reduction.isHalfStratum_of_isBundleStratum`,
  `CobordismSingularities.Reduction.IsHalfStratum.isBundleStratum`
-/

open Set Bundle
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Reduction

open HigherBord

variable {r n j c a l m : ℕ} {B : Type} {E : B → Type} [∀ b, AddCommGroup (E b)]
  [∀ b, Module ℝ (E b)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (n - j))) E)]
  {K : Fin n → ℕ}

/-! ### The corner bundle and the framed graph -/

/-- The base point with the zero vector lies in the corner bundle of a point of the orthant. -/
theorem zero_mem_cornerBundle {M : Set (Total r n l)} {x : Total r n l} (hx : x ∈ M)
    (hpos : ∀ p : Fin r, (p : ℕ) < c → 0 ≤ x.1 p) : (x, 0) ∈ cornerBundle M c :=
  ⟨⟨hx, Submodule.zero_mem _⟩, hpos⟩

/-- Families with the same corner bundle have the same framed graphs. -/
theorem isBundleGraph_congr {σ τ : PBordSimplex r (n - j) n K l}
    {G : Set (GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l)}
    (hG : IsBundleGraph σ c G) (h : cornerBundle τ.M c = cornerBundle σ.M c) :
    IsBundleGraph τ c G := by
  obtain ⟨F, hF, hlin, hGF⟩ := hG
  refine ⟨fun q => F ⟨q.1, h ▸ q.2⟩,
    hF.comp (Continuous.subtype_mk continuous_subtype_val _), fun x hx hpos => ?_, ?_⟩
  · have hxσ : (x, 0) ∈ cornerBundle σ.M c := h ▸ zero_mem_cornerBundle hx hpos
    have hv : verticalSpace τ.M x = verticalSpace σ.M x := by
      ext u
      constructor
      · intro hu
        exact (h ▸ (⟨⟨hx, hu⟩, hpos⟩ : (x, u) ∈ cornerBundle τ.M c) :
          (x, u) ∈ cornerBundle σ.M c).1.2
      · intro hu
        exact (h.symm ▸ (⟨⟨hxσ.1.1, hu⟩, hpos⟩ : (x, u) ∈ cornerBundle σ.M c) :
          (x, u) ∈ cornerBundle τ.M c).1.2
    obtain ⟨b, e, he⟩ := hlin x hxσ.1.1 hpos
    exact ⟨b, (LinearEquiv.ofEq _ _ hv).trans e, fun q hq => he ⟨q.1, h ▸ q.2⟩ hq⟩
  · rw [hGF]
    ext z
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨⟨q.1, h.symm ▸ q.2⟩, rfl⟩
    · rintro ⟨q, rfl⟩
      exact ⟨⟨q.1, h ▸ q.2⟩, rfl⟩

/-- A point of the orthant lies under the graph. -/
theorem exists_mem_graph {σ : PBordSimplex r (n - j) n K l}
    {G : Set (GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l)}
    (hG : IsBundleGraph σ c G) {x : Total r n l} (hx : x ∈ σ.M)
    (hpos : ∀ p : Fin r, (p : ℕ) < c → 0 ≤ x.1 p) : ∃ z ∈ G, z.1.1 = x.toInf := by
  obtain ⟨F, -, -, rfl⟩ := hG
  exact ⟨_, ⟨⟨(x, 0), zero_mem_cornerBundle hx hpos⟩, rfl⟩, rfl⟩

/-! ### The reflection in a coordinate -/

/-- The reflection of `ℝ^r` in the coordinate `a`, the identity if `r ≤ a`. -/
def negPos (r a : ℕ) : (Fin r → ℝ) →L[ℝ] Fin r → ℝ :=
  ContinuousLinearMap.pi fun p =>
    if (p : ℕ) = a then -ContinuousLinearMap.proj p else ContinuousLinearMap.proj p

/-- The reflection in coordinates. -/
theorem negPos_apply (v : Fin r → ℝ) (p : Fin r) :
    negPos r a v p = if (p : ℕ) = a then -v p else v p := by
  by_cases h : (p : ℕ) = a <;> simp [negPos, h]

/-- The reflection is an involution. -/
theorem negPos_negPos (v : Fin r → ℝ) : negPos r a (negPos r a v) = v := by
  funext p
  by_cases h : (p : ℕ) = a <;> simp [negPos_apply, h]

/-- The reflection changes the sign of its coordinate in `ℝ^∞`. -/
theorem extendZero_negPos_self (v : Fin r → ℝ) :
    extendZero r (negPos r a v) a = -extendZero r v a := by
  by_cases h : a < r <;> simp [extendZero, h, negPos_apply]

/-- Updating at `a` by the negated value is the reflection. -/
theorem update_eq_negPos (v : Fin r → ℝ) (p : Fin r) :
    Function.update v p (-v p) = negPos r p v := by
  funext q
  by_cases h : q = p
  · subst h
    simp [negPos_apply]
  · simp [negPos_apply, h, Fin.val_ne_of_ne h]

/-- In `ℝ^∞` the reflection is the negation of the coordinate. -/
theorem toInf_negPos (x : Total r n l) :
    Total.toInf ((negPos r a x.1, x.2) : Total r n l) = negCoord a x.toInf := by
  refine Prod.ext (funext fun b => ?_) rfl
  show extendZero r (negPos r a x.1) b =
    Function.update (extendZero r x.1) a (-extendZero r x.1 a) b
  by_cases hb : b = a
  · subst hb
    rw [Function.update_self, extendZero_negPos_self]
  · rw [Function.update_of_ne hb]
    by_cases h : b < r <;> simp [extendZero, h, negPos_apply, hb]

/-- The reflection of a family. -/
def reflectSimplex {N : ℕ} (σ : PBordSimplex r N n K l) (a : ℕ) : PBordSimplex r N n K l :=
  σ.fibrePreimage (fun e => negPos r a e.1) ((negPos r a).contDiff.comp contDiff_fst)
    (fun x u => ⟨negPos r a u, by
      refine (congrArg (fun L => L (negPos r a u, 0))
        (((negPos r a).hasFDerivAt).comp x hasFDerivAt_fst).fderiv).trans ?_
      exact negPos_negPos u⟩)
    (((negPos r a).lipschitz.isBounded_image σ.isBounded).subset (by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨negPos r a x.1, ⟨_, hx, rfl⟩, negPos_negPos x.1⟩))

/-- The points of the reflection. -/
theorem mem_reflectSimplex {N : ℕ} (σ : PBordSimplex r N n K l) (a : ℕ) (x : Total r n l) :
    x ∈ (reflectSimplex σ a).M ↔ ((negPos r a x.1, x.2) : Total r n l) ∈ σ.M :=
  Iff.rfl

/-! ### Halves and doubles -/

/-- A family symmetric in the corner coordinates avoids the hyperplane of one of them if its
framed graph does. -/
theorem forall_extendZero_ne_zero {σ : PBordSimplex r (n - j) n K l}
    {G : Set (GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l)} (hsym : IsWallSymmetric σ.M c)
    (hG : IsBundleGraph σ c G)
    (hne : ∀ z ∈ G, z.1.1.1 a ≠ 0) : ∀ x ∈ σ.M, extendZero r x.1 a ≠ 0 := by
  classical
  have hinv : ∀ b < c, ∀ y ∈ Total.toInf '' σ.M, negCoord b y ∈ Total.toInf '' σ.M := by
    rintro b hb _ ⟨x, hx, rfl⟩
    refine ⟨(negPos r b x.1, x.2), ?_, toInf_negPos x⟩
    by_cases hbr : b < r
    · simpa [update_eq_negPos] using hsym x hx ⟨b, hbr⟩ hb
    · have he : negPos r b x.1 = x.1 := funext fun p => by
        simp [negPos_apply, (lt_of_lt_of_le p.2 (not_lt.1 hbr)).ne]
      rwa [he]
  intro x hx h0
  refine forall_ne_zero_of_invariant (M := Total.toInf '' σ.M) (a := a)
    (S := (Finset.range c).erase a) (Finset.notMem_erase a _)
    (fun b hb => hinv b (Finset.mem_range.1 (Finset.mem_of_mem_erase hb))) ?_ _ ⟨x, hx, rfl⟩ h0
  rintro _ ⟨y, hy, rfl⟩ hS h
  have hpos : ∀ p : Fin r, (p : ℕ) < c → 0 ≤ y.1 p := fun p hp => by
    have hyp : extendZero r y.1 p = y.1 p := by simp [extendZero]
    rw [← hyp]
    by_cases hpa : (p : ℕ) = a
    · rw [hpa]
      exact h.symm.le
    · exact hS p (Finset.mem_erase.2 ⟨hpa, Finset.mem_range.2 hp⟩)
  obtain ⟨z, hz, hzy⟩ := exists_mem_graph hG hy hpos
  exact hne z hz ((congrArg (fun q : TotalInf n l => q.1 a) hzy).trans h)

/-- The positive part of a double keeps the symmetry in the other coordinates. -/
theorem simplexPosPart_symmetric {N : ℕ} {σ : PBordSimplex r N n K l}
    (hsym : IsWallSymmetric σ.M c) (h : ∀ x ∈ σ.M, extendZero r x.1 a ≠ 0) :
    ∀ x ∈ (simplexPosPart σ a h).M, ∀ p : Fin r, (p : ℕ) < c → (p : ℕ) ≠ a →
      (Function.update x.1 p (-x.1 p), x.2) ∈ (simplexPosPart σ a h).M := by
  intro x hx p hp hpa
  refine ⟨hsym x hx.1 p hp, ?_⟩
  show 0 < extendZero r (Function.update x.1 p (-x.1 p)) a
  have he : extendZero r (Function.update x.1 p (-x.1 p)) a = extendZero r x.1 a := by
    by_cases ha : a < r
    · simp [extendZero, ha, Function.update_of_ne (Fin.ne_of_val_ne (Ne.symm hpa) :
        (⟨a, ha⟩ : Fin r) ≠ p)]
    · simp [extendZero, ha]
  rw [he]
  exact hx.2

/-- The corner bundle of the positive part is that of the double. -/
theorem cornerBundle_simplexPosPart {N : ℕ} (σ : PBordSimplex r N n K l) (ha : a < c)
    (h : ∀ x ∈ σ.M, extendZero r x.1 a ≠ 0) :
    cornerBundle (simplexPosPart σ a h).M c = cornerBundle σ.M c := by
  ext ⟨x, u⟩
  constructor
  · rintro ⟨⟨hx, hu⟩, hpos⟩
    exact ⟨⟨hx.1, verticalSpace_simplexPosPart σ h hx ▸ hu⟩, hpos⟩
  · rintro ⟨⟨hx, hu⟩, hpos⟩
    have hne := h x hx
    have har : a < r := by
      by_contra har
      exact hne (by simp [extendZero, har])
    have hmem : x ∈ (simplexPosPart σ a h).M := by
      refine ⟨hx, lt_of_le_of_ne ?_ hne.symm⟩
      have hp := hpos ⟨a, har⟩ ha
      show 0 ≤ extendZero r x.1 a
      simpa [extendZero, har] using hp
    exact ⟨⟨hmem, (verticalSpace_simplexPosPart σ h hmem).symm ▸ hu⟩, hpos⟩

/-- The double of a half on the positive side of the hyperplane of a corner coordinate: symmetric
in all corner coordinates, with the same framed graph. -/
theorem exists_double (P : PBordSimplex r (n - j) n K l) (ha : a < c)
    (hP : ∀ x ∈ P.M, 0 < extendZero r x.1 a)
    (hsym : ∀ x ∈ P.M, ∀ p : Fin r, (p : ℕ) < c → (p : ℕ) ≠ a →
      (Function.update x.1 p (-x.1 p), x.2) ∈ P.M)
    {G : Set (GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l)} (hG : IsBundleGraph P c G) :
    ∃ τ : PBordSimplex r (n - j) n K l, τ.I = P.I ∧ τ.M = P.M ∪ (reflectSimplex P a).M ∧
      IsWallSymmetric τ.M c ∧ IsBundleGraph τ c G := by
  let S : Bool → PBordSimplex r (n - j) n K l := fun b => if b then P else reflectSimplex P a
  have hS : ∀ b, (S b).I = P.I := fun b => by cases b <;> rfl
  have hneg : ∀ x ∈ (reflectSimplex P a).M, extendZero r x.1 a < 0 := fun x hx => by
    have h : 0 < extendZero r (negPos r a x.1) a := hP _ hx
    rwa [extendZero_negPos_self, Left.neg_pos_iff] at h
  have hdisj : Disjoint P.M (reflectSimplex P a).M :=
    Set.disjoint_left.2 fun x hx hx' => lt_asymm (hP x hx) (hneg x hx')
  have hpair : Pairwise (Function.onFun Disjoint fun b => (S b).M) := by
    intro b b' hne
    cases b <;> cases b'
    · exact absurd rfl hne
    · exact hdisj.symm
    · exact hdisj
    · exact absurd rfl hne
  obtain ⟨τ, hτI, hτM⟩ := PBordSimplex.exists_iUnion P.I S hS hpair
  have hM : τ.M = P.M ∪ (reflectSimplex P a).M := by
    rw [hτM]
    ext x
    simp [S, or_comm]
  refine ⟨τ, hτI, hM, ?_, isBundleGraph_congr hG ?_⟩
  · intro x hx p hp
    rw [hM] at hx ⊢
    rw [update_eq_negPos]
    by_cases hpa : (p : ℕ) = a
    · rw [hpa]
      rcases hx with hx | hx
      · refine Or.inr ?_
        rw [mem_reflectSimplex, negPos_negPos]
        exact hx
      · exact Or.inl hx
    · rcases hx with hx | hx
      · exact Or.inl (update_eq_negPos x.1 p ▸ hsym x hx p hp hpa)
      · refine Or.inr ?_
        rw [mem_reflectSimplex]
        have h := hsym _ hx p hp hpa
        rw [update_eq_negPos] at h
        have he : negPos r a (negPos r p x.1) = negPos r p (negPos r a x.1) := funext fun q => by
          simp only [negPos_apply]
          split_ifs <;> rfl
        rw [he]
        exact h
  · ext ⟨x, u⟩
    constructor
    · rintro ⟨⟨hx, hu⟩, hpos⟩
      have hxP : x ∈ P.M := by
        rcases (hM ▸ hx : x ∈ P.M ∪ (reflectSimplex P a).M) with h | h
        · exact h
        · have hlt := hneg x h
          have har : a < r := by
            by_contra har
            simp [extendZero, har] at hlt
          exact absurd (hpos ⟨a, har⟩ ha) (not_le.2 (by simpa [extendZero, har] using hlt))
      refine ⟨⟨hxP, ?_⟩, hpos⟩
      have hv := PBordSimplex.verticalSpace_iUnion P.I S hS hpair true x hxP
      rw [← hτM] at hv
      exact hv ▸ hu
    · rintro ⟨⟨hx, hu⟩, hpos⟩
      refine ⟨⟨hM ▸ Or.inl hx, ?_⟩, hpos⟩
      have hv := PBordSimplex.verticalSpace_iUnion P.I S hS hpair true x hx
      rw [← hτM] at hv
      exact hv.symm ▸ hu

/-- Two doubles of disjoint halves are disjoint. -/
theorem disjoint_double {N : ℕ} {P Q : PBordSimplex r N n K l} (h : Disjoint P.M Q.M)
    (hP : ∀ x ∈ P.M, 0 < extendZero r x.1 a) (hQ : ∀ x ∈ Q.M, 0 < extendZero r x.1 a) :
    Disjoint (P.M ∪ (reflectSimplex P a).M) (Q.M ∪ (reflectSimplex Q a).M) := by
  have key : ∀ {A B : PBordSimplex r N n K l}, (∀ x ∈ A.M, 0 < extendZero r x.1 a) →
      (∀ x ∈ B.M, 0 < extendZero r x.1 a) → Disjoint A.M (reflectSimplex B a).M :=
    fun hA hB => Set.disjoint_left.2 fun x hx hx' => by
      have h1 := hA x hx
      have h2 : 0 < extendZero r (negPos r a x.1) a := hB _ hx'
      rw [extendZero_negPos_self] at h2
      linarith
  refine disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨h, key hP hQ⟩,
    disjoint_union_right.2 ⟨(key hQ hP).symm, ?_⟩⟩
  exact Set.disjoint_left.2 fun x hx hx' => Set.disjoint_left.1 h hx hx'

/-- A stratum given by halves on the positive side of the hyperplane of the corner coordinate
`a`, symmetric in the other corner coordinates. -/
def IsHalfStratum (a c : ℕ) (I : ∀ d : Fin n, IntSimplex (K d) l)
    (G : Fin m → Set (GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l)) : Prop :=
  ∃ (r : ℕ) (σ : Fin m → PBordSimplex r (n - j) n K l),
    Pairwise (Function.onFun Disjoint fun β => (σ β).M) ∧
    ∀ β, (σ β).I = I ∧ (∀ x ∈ (σ β).M, 0 < extendZero r x.1 a) ∧
      (∀ x ∈ (σ β).M, ∀ p : Fin r, (p : ℕ) < c → (p : ℕ) ≠ a →
        (Function.update x.1 p (-x.1 p), x.2) ∈ (σ β).M) ∧
      IsBundleGraph (σ β) c (G β)

variable {I : ∀ d : Fin n, IntSimplex (K d) l}
  {G : Fin m → Set (GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l)}

/-- A stratum whose graphs avoid the hyperplane of a corner coordinate is given by halves. -/
theorem isHalfStratum_of_isBundleStratum (h : IsBundleStratum c I G) (ha : a < c)
    (hne : ∀ β, ∀ z ∈ G β, z.1.1.1 a ≠ 0) : IsHalfStratum a c I G := by
  obtain ⟨r, σ, hdisj, hσ⟩ := h
  have havoid : ∀ β, ∀ x ∈ (σ β).M, extendZero r x.1 a ≠ 0 := fun β =>
    forall_extendZero_ne_zero (hσ β).2.1 (hσ β).2.2 (hne β)
  exact ⟨r, fun β => simplexPosPart (σ β) a (havoid β),
    fun β β' hne => (hdisj hne).mono (fun x hx => hx.1) fun x hx => hx.1,
    fun β => ⟨(hσ β).1, fun x hx => hx.2, simplexPosPart_symmetric (hσ β).2.1 (havoid β),
      isBundleGraph_congr (hσ β).2.2 (cornerBundle_simplexPosPart (σ β) ha (havoid β))⟩⟩

/-- A stratum given by halves is a stratum. -/
theorem IsHalfStratum.isBundleStratum (h : IsHalfStratum a c I G) (ha : a < c) :
    IsBundleStratum c I G := by
  obtain ⟨r, σ, hdisj, hσ⟩ := h
  choose τ hI hM hsym hG using fun β =>
    exists_double (σ β) ha (hσ β).2.1 (hσ β).2.2.1 (hσ β).2.2.2
  refine ⟨r, τ, fun β β' hne => ?_, fun β => ⟨(hI β).trans (hσ β).1, hsym β, hG β⟩⟩
  show Disjoint (τ β).M (τ β').M
  rw [hM, hM]
  exact disjoint_double (hdisj hne) (hσ β).2.1 (hσ β').2.1

end CobordismSingularities.Reduction
