import Canon.FockGoncharov.DonaldsonThomas.Proofs.WeylRun
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.ThreePointReflection
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Thrice.Shape
import Canon.Lemmas.Surface.IdealRealization.VertexLimit

/-!
# The Weyl groups on the sphere with three punctures

For `m = 2` every element of the product of the three Weyl groups maps the three coordinates of a
triangulation without self-folded triangles by monomials, with an integral involution as the
matrix of exponents.

* `GarsideBaxter.DonaldsonThomas.Thrice.sideIndexEquiv`: the three inner vertices.
* `GarsideBaxter.DonaldsonThomas.Thrice.isCornerTriple`: the two faces at the centre of the first.
* `GarsideBaxter.DonaldsonThomas.Thrice.exists_monomial_imageAt`: the monomial maps.
-/

open Cluster FockGoncharov Surface
open scoped MatrixGroups Manifold

noncomputable section

namespace GarsideBaxter.DonaldsonThomas.Thrice

universe u v

variable {M : Type u} [TopologicalSpace M] {P : Finset M}

/-- A flag of the plane has only the position `1` to itself. -/
theorem eq_one_of_hasRelativePosition_self {K : Type v} [Field K] {F : Flag K 2}
    {w : Equiv.Perm (Fin 2)} (h : HasRelativePosition F F w) : w = 1 := by
  obtain ⟨g, g', rfl, hg, e⟩ := h
  by_contra hw
  have key : ∀ w : Equiv.Perm (Fin 2), w ≠ 1 → w 0 = 1 := by decide
  have h0 := key w hw
  have := flag_eq_iff_det.1 hg
  rw [e] at this
  simp only [Matrix.submatrix_apply, id_eq, h0] at this
  refine ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero ?_
  rw [Matrix.det_fin_two]
  linear_combination -this

/-- The flags of a generic triple of the plane are different. -/
theorem ne_of_isGenericTriple {K : Type v} [Field K] {G : Fin 3 → Flag K 2}
    (hG : IsGenericTriple G) (i : Fin 3) : G i ≠ G (i + 1) := fun e => by
  choose g hg using fun j => QuotientGroup.mk_surjective (G (i + j))
  have h : IsGenericTriple fun j => ((![g 0, g 0, g 2] j : GL (Fin 2) K) : Flag K 2) := by
    convert hG.rotate i using 1
    funext j
    fin_cases j
    · simp [hg]
    · simp [hg, e]
    · simp [hg]
  have := (isGenericFrames_iff _).2 h 1 1 0 rfl
  exact this (by simp [frameMinor, prefixCols, colVec, List.range_succ, rowsDet, rowsMatrix,
    Matrix.det_fin_two]; ring)

variable {F E : Type*} {T : IdealTriangulation ↥((P : Set M)ᶜ) F E} {f g : F} {c : Fin 3}

variable (hfg : f ≠ g) (hall : ∀ u, u = f ∨ u = g) (hmate : ∀ k, T.IsMate (f, k) (g, c - k))

include hfg hall hmate in
/-- The inner vertices are the middles of the three sides of one face. -/
theorem bijective_innerSideVertex :
    Function.Bijective fun k : Fin 3 =>
      innerSideVertex T (f, k) ⟨_, hmate k⟩ (Nat.one_pos) (Nat.one_lt_two) := by
  classical
  have hs : ∀ (x : InnerVertex T.side 2 → ℚ) k,
      x (innerSideVertex T (f, k) ⟨_, hmate k⟩ Nat.one_pos Nat.one_lt_two) =
        sideValues T x (f, k) 1 := fun x k => by
    rw [sideValues, dif_pos ⟨Nat.one_pos, Nat.one_lt_two, _, hmate k⟩]
  have hempty : IsEmpty (TripleIndex 2) := ⟨fun w => by
    have h := Finset.mem_filter.1 w.2
    have h' := Finset.Nat.mem_antidiagonalTuple.1 h.1
    rw [Fin.sum_univ_three] at h'
    have := h.2 0; have := h.2 1; have := h.2 2
    omega⟩
  refine ⟨fun k k' e => ?_, fun v => ?_⟩
  · obtain ⟨x, -, hx⟩ := exists_values (T := T) (m := 2) (fun _ _ => (1 : ℚ))
      (fun q _ => if q = (f, k) ∨ q = (g, c - k) then 0 else 1) fun q q' hq a _ _ => by
        refine if_congr ⟨?_, ?_⟩ rfl rfl <;> rintro (rfl | rfl)
        · exact .inr (hq.symm.unique (hmate k)).symm.symm
        · exact .inl (hq.symm.unique (hmate k).symm)
        · exact .inr (hq.unique (hmate k))
        · exact .inl (hq.unique (hmate k).symm)
    have h := hs x k'
    rw [← show innerSideVertex T (f, k) ⟨_, hmate k⟩ Nat.one_pos Nat.one_lt_two =
      innerSideVertex T (f, k') ⟨_, hmate k'⟩ Nat.one_pos Nat.one_lt_two from e, hs x,
      hx _ ⟨_, hmate k⟩ 1 Nat.one_pos Nat.one_lt_two,
      hx _ ⟨_, hmate k'⟩ 1 Nat.one_pos Nat.one_lt_two] at h
    simp only [true_or, if_true] at h
    by_contra hne
    simp [Ne.symm hne, hfg] at h
  · by_contra hv
    simp only [not_exists] at hv
    have h0 : (Pi.single v 1 : InnerVertex T.side 2 → ℚ) = 0 :=
      ext_values (fun _ w => hempty.elim w) fun q _ a ha ham => by
        obtain rfl : a = 1 := by omega
        obtain ⟨u, k⟩ := q
        have key : ∀ j, sideValues T (Pi.single v 1 : InnerVertex T.side 2 → ℚ) (f, j) 1 =
            sideValues T (0 : InnerVertex T.side 2 → ℚ) (f, j) 1 := fun j => by
          rw [← hs, ← hs]
          exact Pi.single_eq_of_ne (hv j) _
        rcases hall u with rfl | rfl
        · exact key k
        · rw [← show c - (c - k) = k from sub_sub_cancel c k, sideValues_of_isMate _ (hmate _),
            sideValues_of_isMate _ (hmate _)]
          exact key _
    simpa using congrFun h0 v

/-- The inner vertices, one on each side of the first face. -/
def sideIndexEquiv : Fin 3 ≃ InnerVertex T.side 2 :=
  Equiv.ofBijective _ (bijective_innerSideVertex hfg hall hmate)

include hfg hall hmate in
/-- The index of a side carries the value of that side. -/
theorem apply_sideIndexEquiv {K : Type v} [Field K] (x : InnerVertex T.side 2 → K) (k : Fin 3) :
    x (sideIndexEquiv hfg hall hmate k) = sideValues T x (f, k) 1 := by
  rw [sideValues, dif_pos ⟨Nat.one_pos, Nat.one_lt_two, _, hmate k⟩]
  rfl

variable {K : Type v} [Field K] {L L' : FramedLocalSystem K 2 P}

variable (T) in
/-- The monodromy at the corner `k` of the first face, at its centre. -/
def gamma (L : FramedLocalSystem K 2 P) (f g : F) (c k : Fin 3) : PGL(2, K) :=
  (centreCrossing T L (f, k + 2) (g, c - (k + 2)))⁻¹ * centreCrossing T L (f, k) (g, c - k)

variable [CompactSpace M] [T2Space M] {G : F → Fin 3 → Flag K 2}

omit [CompactSpace M] in
include hmate in
/-- The monodromies fix the glued flags and carry the apexes. -/
theorem gamma_smul (hls : L'.localSystem = L.localSystem)
    (hG : ∀ u i, IsCornerFlag T L' u i triangleCentre (G u i)) (k : Fin 3) :
    gamma T L f g c k • G f k = G f k ∧
      gamma T L f g c k • G f (k + 1) =
        (centreCrossing T L (f, k + 2) (g, c - (k + 2)))⁻¹ • G g (c - (k + 2) + 2) ∧
      gamma T L f g c k • (centreCrossing T L (f, k) (g, c - k))⁻¹ • G g (c - k + 2) =
        G f (k + 2) := by
  have h0 := fun j => centreCrossing_smul hG (hmate j)
  have h1 := fun j => centreCrossing_smul_add_one hG (hmate j)
  simp only [centreCrossing_of_localSystem_eq hls] at h0 h1
  have e : ∀ c k : Fin 3, c - (k + 2) = c - k + 1 ∧ c - k + 1 + 1 = c - k + 2 ∧
      k + 2 + 1 = k ∧ c - k + 1 + 2 = c - k := by decide
  obtain ⟨e1, e2, e3, e4⟩ := e c k
  refine ⟨?_, ?_, ?_⟩
  · rw [gamma, mul_smul, h0, inv_smul_eq_iff]
    conv_rhs => arg 2; rw [← e3]
    rw [h1, e1]
  · rw [gamma, mul_smul, h1, e1, e4]
  · rw [gamma, mul_smul, smul_inv_smul, inv_smul_eq_iff, h0, e1, e2]

include hfg hall hmate in
/-- **The two faces at the centre of the first one.** -/
theorem isCornerTriple {x : InnerVertex T.side 2 → K} (hL : HasInnerCoordinates T L x)
    (hG : ∀ u i, IsCornerFlag T L u i triangleCentre (G u i)) :
    IsCornerTriple (G f) (fun k => (centreCrossing T L (f, k) (g, c - k))⁻¹ • G g (c - k + 2))
      (gamma T L f g c) fun k => x (sideIndexEquiv hfg hall hmate k) := by
  have hx := HasInnerCoordinates.ne_zero hL
  obtain ⟨hv, he⟩ := (hasInnerCoordinates_iff_edgeCoordinate hG).1 hL
  refine ⟨(hv f).1, fun k => hx _, fun k => ?_, fun k => (gamma_smul hmate rfl hG k).1,
    fun k => (gamma_smul hmate rfl hG k).2⟩
  rw [apply_sideIndexEquiv hfg hall hmate x, he _ _ (hmate k) 1 Nat.one_pos Nat.one_lt_two]
  simp [sideQuad, sideTriple]

include hfg hall hmate in
/-- **The coordinates of a Weyl image.** -/
theorem hasInnerCoordinates_of_isWeylImage [Fintype F]
    (hpun : ∀ p : P, (p : M) ∉ TopManifold.boundary 2 M) {w : P → Equiv.Perm (Fin 2)}
    {x : InnerVertex T.side 2 → K} (hL : HasInnerCoordinates T L x)
    (hgen : IsReflectionGeneric fun k => x (sideIndexEquiv hfg hall hmate k))
    (h : IsWeylImage w L L') :
    HasInnerCoordinates T L' fun v =>
      ∏ u, x u ^ reflectionExponent (fun k => decide (w (cornerPoint T (f, k)) ≠ 1))
        ((sideIndexEquiv hfg hall hmate).symm v) ((sideIndexEquiv hfg hall hmate).symm u) := by
  obtain ⟨G, hG⟩ := exists_centreFlags T L
  obtain ⟨G', hG'⟩ := exists_centreFlags T L'
  obtain ⟨hls, hpos⟩ := (isWeylImage_iff w hG hG').1 h
  set s : Fin 3 → Bool := fun k => decide (w (cornerPoint T (f, k)) ≠ 1) with hs
  have hγ := gamma_smul hmate hls hG'
  obtain ⟨hgenF, hedge⟩ := (isCornerTriple hfg hall hmate hL hG).reflection hgen s
    (F' := G' f) (fun k => (hγ k).1) fun k => by
      have hk := (hpos f k).2 (hpun _)
      simp only [hs, decide_eq_false_iff_not, not_not]
      exact ⟨fun e => eq_one_of_hasRelativePosition_self (e ▸ hk),
        fun e => hasRelativePosition_one_iff.1 (e ▸ hk)⟩
  have hne := ne_of_isGenericTriple hgenF
  have hgenG : ∀ u, IsGenericTriple (G' u) := fun u => by
    rcases hall u with rfl | rfl
    · exact hgenF
    refine isGenericTriple_of_ne fun j e => hne (c - j) ?_
    rw [← sub_sub_cancel c j, ← centreCrossing_smul hG' (hmate (c - j)),
      ← centreCrossing_smul_add_one hG' (hmate (c - j))] at e
    exact (smul_left_cancel _ e).symm
  obtain ⟨y, hy⟩ := exists_hasInnerCoordinates_of_isGenericTriple hG' hgenG
  convert hy using 1
  funext v
  obtain ⟨k, rfl⟩ := (sideIndexEquiv hfg hall hmate).surjective v
  rw [Equiv.symm_apply_apply, apply_sideIndexEquiv hfg hall hmate y,
    ((hasInnerCoordinates_iff_edgeCoordinate hG').1 hy).2 _ _ (hmate k) 1 Nat.one_pos
      Nat.one_lt_two, ← (sideIndexEquiv hfg hall hmate).prod_comp]
  simp only [Equiv.symm_apply_apply]
  rw [← hedge k]
  congr 1
  funext i
  fin_cases i <;> simp [sideQuad, sideTriple, centreCrossing_of_localSystem_eq hls]
  rw [← (hγ k).2.2, inv_smul_smul]

include hfg hall hmate in
/-- **The Weyl groups act by monomials** with the exponents `reflectionExponent`. -/
theorem holdsGenerically_imageAt [Fintype F] (hM : IsOfType M 0 0 0)
    (w : P → Equiv.Perm (Fin 2)) :
    HoldsGenerically fun K _ _ x =>
      ImageAt T T (fun _ _ L L' => IsWeylImage w L L') K x fun v =>
        ∏ u, x u ^ reflectionExponent (fun k => decide (w (cornerPoint T (f, k)) ≠ 1))
          ((sideIndexEquiv hfg hall hmate).symm v) ((sideIndexEquiv hfg hall hmate).symm u) := by
  classical
  have : ChartedSpace (EuclideanHalfSpace 2) M := (nonempty_chartedSpace_of_isOfType hM).some
  have hpun : ∀ p : P, (p : M) ∉ TopManifold.boundary 2 M := fun p => by
    simp [hM.topManifold_boundary_eq_empty_iff.2 rfl]
  set e := sideIndexEquiv hfg hall hmate
  obtain ⟨q, hq, hreg⟩ := exists_polynomial_isRegularFamily (T := T) 2 (by norm_num)
  let X : Fin 3 → MvPolynomial (InnerVertex T.side 2) ℚ := fun k => MvPolynomial.X (e k)
  let r : MvPolynomial (InnerVertex T.side 2) ℚ :=
    (∏ k, (1 + X k) * (1 - X k * X (k + 2))) * (1 + X 0 * X 1 * X 2)
  refine ⟨q * r, mul_ne_zero hq fun h => ?_, fun K _ _ x hx hqx L hL => ?_⟩
  · have := congrArg (MvPolynomial.aeval fun _ : InnerVertex T.side 2 => (2 : ℚ)) h
    norm_num [r, X, Fin.prod_univ_three] at this
  simp only [r, X, map_mul, map_prod, map_add, map_sub, map_one, MvPolynomial.aeval_X,
    mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ, forall_const] at hqx
  obtain ⟨G, hG⟩ := exists_centreFlags T L
  exact ⟨exists_isWeylImage (hreg K x hx hqx.1 L hL G hG) hG w,
    fun L' hL' => hasInnerCoordinates_of_isWeylImage hfg hall hmate hpun hL
      ⟨fun k => ⟨hx _, (hqx.2.1 k).1, (hqx.2.1 k).2⟩, hqx.2.2⟩ hL'⟩

/-- **The Weyl groups act by involutive monomial maps** on the sphere with three punctures, for
`m = 2`. -/
theorem exists_monomial_imageAt [Fintype F] (hM : IsOfType M 0 0 0) (hP : P.card = 3)
    (hT : ∀ f, Function.Injective (T.side f)) (w : P → Equiv.Perm (Fin 2)) :
    ∃ A : Matrix (InnerVertex T.side 2) (InnerVertex T.side 2) ℤ, A * A = 1 ∧
      HoldsGenerically fun K _ _ x =>
        ImageAt T T (fun _ _ L L' => IsWeylImage w L L') K x fun i => ∏ j, x j ^ A i j := by
  classical
  have : ChartedSpace (EuclideanHalfSpace 2) M := (nonempty_chartedSpace_of_isOfType hM).some
  obtain ⟨f, g, c, hfg, hall, hmate, -⟩ :=
    exists_mirror hM hP T hT (dense_compl_of_finite P.finite_toSet)
  set e := sideIndexEquiv hfg hall hmate
  set s : Fin 3 → Bool := fun k => decide (w (cornerPoint T (f, k)) ≠ 1)
  refine ⟨Matrix.of fun i j => reflectionExponent s (e.symm i) (e.symm j), ?_,
    holdsGenerically_imageAt hfg hall hmate hM w⟩
  ext i l
  rw [Matrix.mul_apply, ← e.sum_comp]
  simp only [Matrix.of_apply, Equiv.symm_apply_apply, reflectionExponent_mul_self]
  simp [Matrix.one_apply]

end GarsideBaxter.DonaldsonThomas.Thrice
