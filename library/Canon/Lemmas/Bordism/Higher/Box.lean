import Canon.Lemmas.Bordism.Higher.PBordSimplex
import Canon.Lemmas.Bordism.Higher.Tangent
import Canon.Lemmas.Bordism.Higher.SimplexTangent

/-!
# The family of boxes as a family of embedded bordisms

For intervals `I`, the total space of the family of open boxes `B(I(s))` over the extended
simplex is itself a simplex of the space of embedded bordisms, with ambient space `V = ℝ^0` and
manifolds of the dimension of the box: it is closed in itself, its projection to the family of
boxes is the identity, and it is cut transversally everywhere.  The same holds for the empty
family of manifolds, with any ambient space and any dimension.

## Main definitions

* `HigherBord.Ambient.simplexSum r d l`: the sum of the simplex coordinates, as a continuous
  linear map to `ℝ^1`; the total space is its level set at `1`.
* `HigherBord.PBordSimplex.box I`: the family of boxes spanned by `I`, as a simplex of the space
  of `d`-dimensional bordisms embedded in `ℝ^0 × ℝ^d`.
* `HigherBord.PBordSimplex.empty r n I`: the empty family of manifolds with the intervals `I`.
-/

open scoped ContDiff

namespace HigherBord

variable {r d l : ℕ} {k : Fin d → ℕ}

/-- The sum of the simplex coordinates of a vector of `ℝ^r × ℝ^d × ℝ^(l+1)`, as a continuous
linear map to `ℝ^1`. -/
def Ambient.simplexSum (r d l : ℕ) : Ambient r d l →L[ℝ] (Fin 1 → ℝ) :=
  ContinuousLinearMap.pi fun _ =>
    (∑ i : Fin (l + 1), (ContinuousLinearMap.proj i : (Fin (l + 1) → ℝ) →L[ℝ] ℝ)).comp
      ((ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin (l + 1) → ℝ)).comp
        (ContinuousLinearMap.snd ℝ (Fin r → ℝ) ((Fin d → ℝ) × (Fin (l + 1) → ℝ))))

/-- The value of the sum of the simplex coordinates. -/
theorem Ambient.simplexSum_apply (e : Ambient r d l) (j : Fin 1) :
    Ambient.simplexSum r d l e j = ∑ i, e.2.2 i := by
  simp [Ambient.simplexSum]

/-- The sum of the simplex coordinates is onto `ℝ^1`. -/
theorem Ambient.simplexSum_surjective (r d l : ℕ) :
    Function.Surjective (Ambient.simplexSum r d l) := by
  intro y
  refine ⟨(0, 0, Pi.single 0 (y 0)), ?_⟩
  funext j
  rw [Ambient.simplexSum_apply, Subsingleton.elim j 0]
  simp

/-- The vectors killed by the sum of the simplex coordinates are those whose simplex component
is a direction of the extended simplex. -/
theorem Ambient.simplexSum_eq_zero_iff (e : Ambient r d l) :
    Ambient.simplexSum r d l e = 0 ↔ e.2.2 ∈ simplexDirection l := by
  rw [mem_simplexDirection]
  constructor
  · intro h
    have h0 := congrFun h 0
    rwa [Ambient.simplexSum_apply] at h0
  · intro h
    funext j
    rw [Ambient.simplexSum_apply, h]
    rfl

/-- The image of the total space in the ambient vector space is the level set at `1` of the sum
of the simplex coordinates. -/
theorem Total.range_toAmbient (r d l : ℕ) :
    Set.range (Total.toAmbient : Total r d l → Ambient r d l) =
      {e | Ambient.simplexSum r d l e = fun _ => 1} := by
  ext e
  constructor
  · rintro ⟨x, rfl⟩
    funext j
    rw [Ambient.simplexSum_apply]
    exact x.2.2.2
  · intro h
    have h0 := congrFun h 0
    rw [Ambient.simplexSum_apply] at h0
    exact ⟨(e.1, e.2.1, ⟨e.2.2, h0⟩), rfl⟩

/-- At each of its points, the family of boxes times `ℝ^r` has the sum of the simplex
coordinates minus one as a local equation in the ambient vector space. -/
theorem isLocalEquation_box (I : ∀ i : Fin d, IntSimplex (k i) l) (x : Total r d l)
    (hx : x.2 ∈ boxFamily I) :
    IsLocalEquation (Total.toAmbient '' (Prod.snd ⁻¹' boxFamily I : Set (Total r d l)))
      x.toAmbient (fun e => Ambient.simplexSum r d l e - fun _ => 1) := by
  obtain ⟨W, hWo, hW⟩ := exists_isOpen_ambient_box r I
  refine isLocalEquation_affine (Ambient.simplexSum r d l) (fun _ => 1)
    (Ambient.simplexSum_surjective r d l) hWo ((hW x).2 hx) ?_
  ext e
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, heW⟩
    refine ⟨?_, heW⟩
    have : y.toAmbient ∈ Set.range (Total.toAmbient : Total r d l → Ambient r d l) := ⟨y, rfl⟩
    rwa [Total.range_toAmbient] at this
  · rintro ⟨he, heW⟩
    have : e ∈ Set.range (Total.toAmbient : Total r d l → Ambient r d l) := by
      rw [Total.range_toAmbient]
      exact he
    obtain ⟨y, rfl⟩ := this
    exact ⟨⟨y, (hW y).1 heW, rfl⟩, heW⟩

/-- The derivative of the local equation of the family of boxes is the sum of the simplex
coordinates. -/
theorem fderiv_simplexSum_sub (x : Ambient r d l) :
    fderiv ℝ (fun e => Ambient.simplexSum r d l e - fun _ => 1) x = Ambient.simplexSum r d l :=
  fderiv_clm_sub_const _ _ x

/-- The projection of the family of boxes times `ℝ^r` to the extended simplex is a
submersion. -/
theorem isSubmersiveOnAt_box_simplexProj (I : ∀ i : Fin d, IntSimplex (k i) l) {n : ℕ}
    (hn : n = r + d) (x : Total r d l) (hx : x.2 ∈ boxFamily I) :
    IsSubmersiveOnAt (n + l) (Total.toAmbient '' (Prod.snd ⁻¹' boxFamily I : Set (Total r d l)))
      (simplexProj r d l) (simplexDirection l) x.toAmbient := by
  refine ⟨⟨x, hx, rfl⟩, 1, fun e => Ambient.simplexSum r d l e - fun _ => 1, ?_,
    isLocalEquation_box I x hx,
    fun e he => (isLocalEquation_box I x hx).simplexProj_mem hx he,
    fun w hw => ⟨(0, 0, w), ?_, rfl⟩⟩
  · rw [finrank_ambient]
    omega
  · rw [fderiv_simplexSum_sub]
    exact (Ambient.simplexSum_eq_zero_iff _).2 hw

/-- The projection of the family of boxes times `ℝ^r` to the box coordinates from the `i`-th
on and the extended simplex is a submersion. -/
theorem isSubmersiveOnAt_box_cutProj (I : ∀ i : Fin d, IntSimplex (k i) l) {n : ℕ}
    (hn : n = r + d) (i : Fin d) (x : Total r d l) (hx : x.2 ∈ boxFamily I) :
    IsSubmersiveOnAt (n + l) (Total.toAmbient '' (Prod.snd ⁻¹' boxFamily I : Set (Total r d l)))
      (cutProj r d l i) (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient := by
  refine ⟨⟨x, hx, rfl⟩, 1, fun e => Ambient.simplexSum r d l e - fun _ => 1, ?_,
    isLocalEquation_box I x hx,
    fun e he => (isLocalEquation_box I x hx).cutProj_mem hx i he,
    fun w hw => ⟨(0, fun j => if h : i ≤ j then w.1 ⟨j, h⟩ else 0, w.2), ?_, ?_⟩⟩
  · rw [finrank_ambient]
    omega
  · rw [fderiv_simplexSum_sub]
    exact (Ambient.simplexSum_eq_zero_iff _).2 hw.2
  · refine Prod.ext (funext fun j => ?_) rfl
    show (if h : i ≤ j.1 then w.1 ⟨j.1, h⟩ else 0) = w.1 j
    rw [dif_pos j.2]

/-- The family of boxes spanned by intervals `I`, as a simplex of the space of `d`-dimensional
bordisms embedded in `ℝ^0 × ℝ^d`: the manifold over each parameter is the whole open box. -/
def PBordSimplex.box (I : ∀ i : Fin d, IntSimplex (k i) l) : PBordSimplex 0 d d k l where
  I := I
  M := Prod.snd ⁻¹' boxFamily I
  subset_box _ hx := hx
  isBounded := (Set.Subsingleton.finite Set.subsingleton_of_subsingleton).isBounded
  isClosed _ _ hx := hx
  proper K hK hKc := by
    have h : (Prod.snd ⁻¹' boxFamily I ∩ Prod.snd ⁻¹' K : Set (Total 0 d l)) =
        Set.univ ×ˢ K := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨hK h, h⟩⟩
    rw [h]
    exact isCompact_univ.prod hKc
  submersion x hx := isSubmersiveOnAt_box_simplexProj I (by omega) x hx
  cut_submersive i _ x hx _ _ := isSubmersiveOnAt_box_cutProj I (by omega) i x hx

/-- The intervals of the box simplex. -/
@[simp]
theorem PBordSimplex.box_I (I : ∀ i : Fin d, IntSimplex (k i) l) : (PBordSimplex.box I).I = I :=
  rfl

/-- The manifold of the box simplex is the whole family of boxes. -/
@[simp]
theorem PBordSimplex.box_M (I : ∀ i : Fin d, IntSimplex (k i) l) :
    (PBordSimplex.box I).M = Prod.snd ⁻¹' boxFamily I :=
  rfl

/-- The empty family of manifolds with the intervals `I`, for any ambient space `ℝ^r` and any
dimension `n`. -/
def PBordSimplex.empty (r n : ℕ) (I : ∀ i : Fin d, IntSimplex (k i) l) :
    PBordSimplex r n d k l where
  I := I
  M := ∅
  subset_box _ hx := absurd hx (Set.notMem_empty _)
  isBounded := by simp
  isClosed x hx _ := by simp at hx
  proper K _ _ := by simp
  submersion _ hx := absurd hx (Set.notMem_empty _)
  cut_submersive _ _ _ hx _ _ := absurd hx (Set.notMem_empty _)

/-- The intervals of the empty simplex. -/
@[simp]
theorem PBordSimplex.empty_I (r n : ℕ) (I : ∀ i : Fin d, IntSimplex (k i) l) :
    (PBordSimplex.empty r n I).I = I :=
  rfl

/-- The manifold of the empty simplex is empty. -/
@[simp]
theorem PBordSimplex.empty_M (r n : ℕ) (I : ∀ i : Fin d, IntSimplex (k i) l) :
    (PBordSimplex.empty r n I).M = ∅ :=
  rfl

/-- The constant family all of whose intervals are the unit interval. -/
def IntSimplex.unitFamily (k l : ℕ) : IntSimplex k l where
  a _ _ := 0
  b _ _ := 1
  smooth_a _ := ExtSimplex.isSmooth_const 0
  smooth_b _ := ExtSimplex.isSmooth_const 1
  lt _ _ := one_pos
  a_mono _ _ _ _ := le_rfl
  b_mono _ _ _ _ := le_rfl

end HigherBord
