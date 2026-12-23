import Canon.Lemmas.Bordism.Higher.PBordSimplex

/-!
# The product of a family of embedded bordisms with an open interval

A family `M ⊆ ℝ^r × ℝ^d × |Δ^l|_e` of `n`-dimensional bordisms, cut along intervals in the `d`
box directions, has a product `M × (0, 1) ⊆ ℝ^r × ℝ^(d+1) × |Δ^l|_e` with the open unit interval
in a new last box direction.  The product is a family of `(n + 1)`-dimensional bordisms for the
intervals of `M` in the first `d` directions and any number of copies of the interval from `0`
to `1` in the new direction: it is cut transversally there, because the new coordinate is a
submersion of the product.  This is the family of bordisms that underlies the stabilisation of
framed bordisms from dimension `n` to dimension `n + 1`.

## Main definitions

* `HigherBord.IntSimplex.unit k l`: the family of `k + 1` copies of the interval from `0` to `1`.
* `HigherBord.prodIntervals I`: the intervals `I` in the first `d` directions and the unit
  intervals in the last one.
* `HigherBord.PBordSimplex.prodInterval σ`: the product of the simplex `σ` with the open unit
  interval.
-/

open scoped ContDiff

namespace HigherBord

section Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- Submersivity passes to the preimage under a continuous linear map `L` with a section, whose
source has one dimension more than its target: if the restriction of `p` to `M` is submersive
onto `T` at `L x'`, and every vector of `T'` comes from a vector `w` of `T` in such a way that
every `e` over `w` lifts along `L` to a vector over the given one, and `p'` takes values in `T'`
where `p ∘ L` takes values in `T`, then the restriction of `p'` to the preimage of `M` is
submersive onto `T'` at `x'`. -/
theorem IsSubmersiveOnAt.preimage_linear_of_section {c c' : ℕ} {M : Set E} (L : E' →L[ℝ] E)
    (j : E → E') (hj : ∀ e, L (j e) = e) (hdim : Module.finrank ℝ E' = Module.finrank ℝ E + 1)
    (hc : c' = c + 1) {x' : E'} {G : Type*} [AddCommGroup G] [Module ℝ G] {p : E →ₗ[ℝ] G}
    {T : Submodule ℝ G} {G' : Type*} [AddCommGroup G'] [Module ℝ G'] {p' : E' →ₗ[ℝ] G'}
    {T' : Submodule ℝ G'} (h : IsSubmersiveOnAt c M p T (L x'))
    (hT : ∀ w' ∈ T', ∃ w ∈ T, ∀ e, p e = w → ∃ e', L e' = e ∧ p' e' = w')
    (hmaps' : ∀ e', p (L e') ∈ T → p' e' ∈ T') :
    IsSubmersiveOnAt c' (L ⁻¹' M) p' T' x' := by
  obtain ⟨hxM, a, F, ha, hF, hmaps, hT0⟩ := h
  refine ⟨hxM, a, F ∘ L, by omega, hF.comp_linear L fun y => ?_,
    fun e' he' => hmaps' e' (hmaps _ (by rwa [fderiv_comp_linear hF.1 L x'] at he')),
    fun w' hw' => ?_⟩
  · obtain ⟨e, he⟩ := hF.2.1 y
    exact ⟨j e, by rw [hj]; exact he⟩
  · obtain ⟨w, hw, hlift⟩ := hT w' hw'
    obtain ⟨e, he0, hpe⟩ := hT0 w hw
    obtain ⟨e', hLe', hp'⟩ := hlift e hpe
    refine ⟨e', ?_, hp'⟩
    rw [fderiv_comp_linear hF.1 L x', ContinuousLinearMap.comp_apply, hLe']
    exact he0

end Linear

variable {r n d l : ℕ}

/-! ### Forgetting the last box coordinate -/

/-- The map `ℝ^r × ℝ^(d+1) × |Δ^l|_e → ℝ^r × ℝ^d × |Δ^l|_e` that forgets the last box
coordinate. -/
def Total.dropBox (x : Total r (d + 1) l) : Total r d l :=
  (x.1, fun i => x.2.1 i.castSucc, x.2.2)

/-- The linear map `ℝ^r × ℝ^(d+1) × ℝ^(l+1) → ℝ^r × ℝ^d × ℝ^(l+1)` that forgets the last box
coordinate. -/
def Ambient.dropBox (r d l : ℕ) : Ambient r (d + 1) l →L[ℝ] Ambient r d l :=
  (ContinuousLinearMap.id ℝ (Fin r → ℝ)).prodMap
    ((Pi.compRightL ℝ (fun _ => ℝ) Fin.castSucc).prodMap
      (ContinuousLinearMap.id ℝ (Fin (l + 1) → ℝ)))

/-- The last box coordinate as a linear functional on `ℝ^r × ℝ^(d+1) × ℝ^(l+1)`. -/
def Ambient.lastBox (r d l : ℕ) : Ambient r (d + 1) l →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (Fin.last d)).comp
    ((ContinuousLinearMap.fst ℝ (Fin (d + 1) → ℝ) (Fin (l + 1) → ℝ)).comp
      (ContinuousLinearMap.snd ℝ (Fin r → ℝ) ((Fin (d + 1) → ℝ) × (Fin (l + 1) → ℝ))))

/-- The vector of `ℝ^r × ℝ^(d+1) × ℝ^(l+1)` with the components of `e` and the last box
coordinate `t`. -/
def Ambient.snocBox (e : Ambient r d l) (t : ℝ) : Ambient r (d + 1) l :=
  (e.1, Fin.snoc (α := fun _ => ℝ) e.2.1 t, e.2.2)

@[simp]
theorem Ambient.dropBox_apply (e : Ambient r (d + 1) l) :
    Ambient.dropBox r d l e = (e.1, fun i => e.2.1 i.castSucc, e.2.2) := rfl

@[simp]
theorem Ambient.lastBox_apply (e : Ambient r (d + 1) l) :
    Ambient.lastBox r d l e = e.2.1 (Fin.last d) := rfl

@[simp]
theorem Ambient.dropBox_snocBox (e : Ambient r d l) (t : ℝ) :
    Ambient.dropBox r d l (Ambient.snocBox e t) = e := by
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
  simp [Ambient.snocBox]

@[simp]
theorem Ambient.lastBox_snocBox (e : Ambient r d l) (t : ℝ) :
    Ambient.lastBox r d l (Ambient.snocBox e t) = t := by
  simp [Ambient.snocBox]

theorem Total.toAmbient_dropBox (x : Total r (d + 1) l) :
    (Total.dropBox x).toAmbient = Ambient.dropBox r d l x.toAmbient := rfl

/-- Forgetting the last box coordinate is continuous. -/
theorem Total.continuous_dropBox :
    Continuous (Total.dropBox (r := r) (d := d) (l := l)) :=
  continuous_fst.prodMk
    ((continuous_pi fun i => (continuous_apply i.castSucc).comp
      (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd))

/-- The product with the open unit interval, in a new last box coordinate, of a subset of
`ℝ^r × ℝ^d × |Δ^l|_e`. -/
def Total.prodInterval (M : Set (Total r d l)) : Set (Total r (d + 1) l) :=
  {x | Total.dropBox x ∈ M ∧ 0 < x.2.1 (Fin.last d) ∧ x.2.1 (Fin.last d) < 1}

/-- The image in the ambient space of the product of a set `M` with the open unit interval is
the part of the preimage of the image of `M` where the last box coordinate lies strictly between
`0` and `1`. -/
theorem Total.image_prodInterval (M : Set (Total r d l)) :
    Total.toAmbient '' Total.prodInterval M =
      Ambient.dropBox r d l ⁻¹' (Total.toAmbient '' M) ∩
        {e | 0 < Ambient.lastBox r d l e ∧ Ambient.lastBox r d l e < 1} := by
  ext e
  constructor
  · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
    exact ⟨⟨Total.dropBox x, hx, rfl⟩, hx0⟩
  · rintro ⟨⟨y, hy, hye⟩, he0⟩
    have h1 : y.1 = e.1 := congrArg Prod.fst hye
    have h2 : y.2.1 = fun i => e.2.1 i.castSucc := congrArg (fun z => z.2.1) hye
    have h3 : y.2.2.1 = e.2.2 := congrArg (fun z => z.2.2) hye
    refine ⟨(e.1, e.2.1, y.2.2), ⟨?_, he0⟩, Prod.ext rfl (Prod.ext rfl h3)⟩
    have : Total.dropBox (e.1, e.2.1, y.2.2) = y := Prod.ext h1.symm (Prod.ext h2.symm rfl)
    exact this ▸ hy

/-- The set of vectors of the ambient space whose last box coordinate lies strictly between `0`
and `1` is open. -/
theorem Ambient.isOpen_lastBox_mem (r d l : ℕ) :
    IsOpen {e : Ambient r (d + 1) l | 0 < Ambient.lastBox r d l e ∧
      Ambient.lastBox r d l e < 1} :=
  (isOpen_lt continuous_const (Ambient.lastBox r d l).continuous).inter
    (isOpen_lt (Ambient.lastBox r d l).continuous continuous_const)

/-- Submersivity on a family passes to its product with the open unit interval, for a target
that also records the last box coordinate or not: if every vector of `T'` comes from a vector
`w` of `T` such that every vector over `w` has, for a suitable last box coordinate, an
extension over the given vector, and every extension of a vector over `T` goes to `T'`. -/
theorem IsSubmersiveOnAt.prodInterval {c c' : ℕ} (hc : c' = c + 1) {M : Set (Total r d l)}
    {G : Type*} [AddCommGroup G] [Module ℝ G] {p : Ambient r d l →ₗ[ℝ] G} {T : Submodule ℝ G}
    {G' : Type*} [AddCommGroup G'] [Module ℝ G'] {p' : Ambient r (d + 1) l →ₗ[ℝ] G'}
    {T' : Submodule ℝ G'} {x : Total r (d + 1) l} (hx : x ∈ Total.prodInterval M)
    (h : IsSubmersiveOnAt c (Total.toAmbient '' M) p T (Total.dropBox x).toAmbient)
    (hT : ∀ w' ∈ T', ∃ w ∈ T, ∀ e, p e = w → ∃ t : ℝ, p' (Ambient.snocBox e t) = w')
    (hmaps : ∀ e, p (Ambient.dropBox r d l e) ∈ T → p' e ∈ T') :
    IsSubmersiveOnAt c' (Total.toAmbient '' Total.prodInterval M) p' T' x.toAmbient := by
  rw [Total.image_prodInterval]
  have h1 : IsSubmersiveOnAt c' (Ambient.dropBox r d l ⁻¹' (Total.toAmbient '' M)) p' T'
      x.toAmbient := by
    refine IsSubmersiveOnAt.preimage_linear_of_section (Ambient.dropBox r d l)
      (fun e => Ambient.snocBox e 0)
      (fun e => Ambient.dropBox_snocBox e 0) ?_ hc h (fun w' hw' => ?_) hmaps
    · rw [finrank_ambient, finrank_ambient]
      omega
    · obtain ⟨w, hw, hlift⟩ := hT w' hw'
      refine ⟨w, hw, fun e he => ?_⟩
      obtain ⟨t, ht⟩ := hlift e he
      exact ⟨Ambient.snocBox e t, Ambient.dropBox_snocBox e t, ht⟩
  refine h1.congr_inter (Ambient.isOpen_lastBox_mem r d l) hx.2 ?_
  rw [Set.inter_assoc, Set.inter_self]

/-! ### The unit intervals -/

/-- The family of `k + 1` copies of the closed interval from `0` to `1`, constant over the
extended simplex. -/
def IntSimplex.unit (k l : ℕ) : IntSimplex k l where
  a _ _ := 0
  b _ _ := 1
  smooth_a _ := ⟨fun _ => 0, contDiff_const, fun _ => rfl⟩
  smooth_b _ := ⟨fun _ => 1, contDiff_const, fun _ => rfl⟩
  lt _ _ := zero_lt_one
  a_mono _ _ _ _ := le_rfl
  b_mono _ _ _ _ := le_rfl

variable {k : Fin (d + 1) → ℕ}

/-- The intervals `I` in the first `d` box directions together with the unit intervals in a new
last direction. -/
def prodIntervals (I : ∀ i : Fin d, IntSimplex (k i.castSucc) l) :
    ∀ i : Fin (d + 1), IntSimplex (k i) l :=
  Fin.lastCases (motive := fun i => IntSimplex (k i) l) (IntSimplex.unit _ l) I

@[simp]
theorem prodIntervals_last (I : ∀ i : Fin d, IntSimplex (k i.castSucc) l) :
    prodIntervals I (Fin.last d) = IntSimplex.unit _ l :=
  Fin.lastCases_last

@[simp]
theorem prodIntervals_castSucc (I : ∀ i : Fin d, IntSimplex (k i.castSucc) l) (i : Fin d) :
    prodIntervals I i.castSucc = I i :=
  Fin.lastCases_castSucc ..

/-- A point lies in the family of boxes spanned by the intervals `I` and the unit intervals
exactly when the point without its last box coordinate lies in the family of boxes spanned by
`I` and its last box coordinate lies strictly between `0` and `1`. -/
theorem mem_boxFamily_prodIntervals (I : ∀ i : Fin d, IntSimplex (k i.castSucc) l)
    (q : (Fin (d + 1) → ℝ) × ExtSimplex l) :
    q ∈ boxFamily (prodIntervals I) ↔
      ((fun i => q.1 i.castSucc, q.2) : (Fin d → ℝ) × ExtSimplex l) ∈ boxFamily I ∧
        0 < q.1 (Fin.last d) ∧ q.1 (Fin.last d) < 1 := by
  constructor
  · intro h
    refine ⟨fun i => ?_, ?_⟩
    · simpa using h i.castSucc
    · simpa [IntSimplex.unit] using h (Fin.last d)
  · rintro ⟨h1, h2⟩ i
    induction i using Fin.lastCases with
    | last => simpa [IntSimplex.unit] using h2
    | cast i => simpa using h1 i

/-! ### The product of a simplex with the open unit interval -/

namespace PBordSimplex

variable (σ : PBordSimplex r n d (fun i => k i.castSucc) l)

theorem prodInterval_isBounded :
    Bornology.IsBounded (Prod.fst '' Total.prodInterval σ.M) := by
  refine σ.isBounded.subset ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨Total.dropBox x, hx.1, rfl⟩

theorem prodInterval_isClosed (x : Total r (d + 1) l)
    (hx : x ∈ closure (Total.prodInterval σ.M))
    (hbox : x.2 ∈ boxFamily (prodIntervals (k := k) σ.I)) : x ∈ Total.prodInterval σ.M := by
  obtain ⟨hb1, hb2⟩ := (mem_boxFamily_prodIntervals σ.I x.2).1 hbox
  have h1 : Total.dropBox x ∈ closure σ.M :=
    Total.continuous_dropBox.closure_preimage_subset σ.M (closure_mono (fun y hy => hy.1) hx)
  exact ⟨σ.isClosed _ h1 hb1, hb2⟩

/-- The product of a family of `n`-dimensional bordisms embedded in `ℝ^r × ℝ^d` with the open
unit interval in a new last box direction: a family of `(n + 1)`-dimensional bordisms embedded
in `ℝ^r × ℝ^(d+1)`, with the intervals of the given family in the first `d` directions and
copies of the interval from `0` to `1` in the last one. -/
def prodInterval : PBordSimplex r (n + 1) (d + 1) k l where
  I := prodIntervals σ.I
  M := Total.prodInterval σ.M
  subset_box x hx :=
    (mem_boxFamily_prodIntervals σ.I x.2).2 ⟨σ.subset_box _ hx.1, hx.2⟩
  isBounded := σ.prodInterval_isBounded
  isClosed := σ.prodInterval_isClosed
  proper _ hK hKc :=
    isCompact_inter_preimage_of_isBounded σ.prodInterval_isBounded σ.prodInterval_isClosed hK hKc
  submersion x hx := by
    refine IsSubmersiveOnAt.prodInterval (by omega) hx (σ.submersion _ hx.1) (fun w' hw' => ?_)
      fun _ he => he
    exact ⟨w', hw', fun e he => ⟨0, he⟩⟩
  cut_submersive i j x hx h1 h2 := by
    induction i using Fin.lastCases with
    | last =>
      refine IsSubmersiveOnAt.prodInterval (by omega) hx (σ.submersion _ hx.1) (fun w' hw' => ?_)
        fun _ he => ⟨trivial, he⟩
      refine ⟨w'.2, hw'.2, fun e he => ⟨w'.1 ⟨Fin.last d, le_rfl⟩, ?_⟩⟩
      refine Prod.ext (funext fun a => ?_) he
      obtain ⟨a, ha⟩ := a
      obtain rfl : a = Fin.last d := le_antisymm (Fin.le_last a) ha
      simp [cutProj, Ambient.snocBox]
    | cast i =>
      rw [prodIntervals_castSucc] at h1 h2
      refine IsSubmersiveOnAt.prodInterval (by omega) hx
        (σ.cut_submersive i j _ hx.1 h1 h2) (fun w' hw' => ?_) fun _ he => ⟨trivial, he.2⟩
      refine ⟨(fun a => w'.1 ⟨a.1.castSucc, Fin.castSucc_le_castSucc_iff.2 a.2⟩, w'.2),
        ⟨trivial, hw'.2⟩, fun e he => ⟨w'.1 ⟨Fin.last d, Fin.le_last _⟩, ?_⟩⟩
      have he1 : ∀ a : {a : Fin d // i ≤ a}, e.2.1 a.1 =
          w'.1 ⟨a.1.castSucc, Fin.castSucc_le_castSucc_iff.2 a.2⟩ := fun a =>
        congrFun (congrArg Prod.fst he) a
      have he2 : e.2.2 = w'.2 := congrArg Prod.snd he
      refine Prod.ext (funext fun a => ?_) he2
      obtain ⟨a, ha⟩ := a
      induction a using Fin.lastCases with
      | last => simp [cutProj, Ambient.snocBox]
      | cast a =>
        have := he1 ⟨a, Fin.castSucc_le_castSucc_iff.1 ha⟩
        simpa [cutProj, Ambient.snocBox] using this

@[simp]
theorem prodInterval_I : (σ.prodInterval (k := k)).I = prodIntervals σ.I := rfl

@[simp]
theorem prodInterval_M : (σ.prodInterval (k := k)).M = Total.prodInterval σ.M := rfl

end PBordSimplex

end HigherBord
