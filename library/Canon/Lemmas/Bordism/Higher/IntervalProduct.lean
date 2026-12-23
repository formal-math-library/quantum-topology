import Canon.Bordism.Higher.Structured
import Canon.Lemmas.Bordism.Higher.Box

/-!
# The product of a family of embedded bordisms with an open interval

A family of `n`-dimensional bordisms embedded in `ℝ^r × ℝ^d` gives a family of
`(n + 1)`-dimensional bordisms embedded in `ℝ^r × ℝ^(d+1)`: the product of each bordism with an
open interval `(a, b)` in a new last box coordinate, over the intervals of the given family in
the first `d` directions and the constant interval `[a, b]` in the new one.

## Main definitions

* `HigherBord.Total.initBox`, `HigherBord.Ambient.initBox`: forgetting the last box coordinate.
* `HigherBord.IntSimplex.constFamily`: the constant family of intervals `[a, b]`.
* `HigherBord.IntSimplex.snocFamily I J`: the intervals `I` in the first `d` directions and
  `J` in the last one.
* `HigherBord.PBordSimplex.timesInterval σ a b hab`: the product of the family `σ` with the
  open interval `(a, b)`.

## Main results

* `HigherBord.PBordSimplex.mem_verticalSpace_timesInterval`: a vector is vertical for the
  product exactly when the vector of its first coordinates is vertical for the given family.
-/

open scoped ContDiff

namespace HigherBord

variable {r n d l : ℕ}

/-! ### Forgetting the last box coordinate -/

/-- The map `ℝ^r × ℝ^(d+1) × |Δ^l|_e → ℝ^r × ℝ^d × |Δ^l|_e` that forgets the last box
coordinate. -/
def Total.initBox (x : Total r (d + 1) l) : Total r d l :=
  (x.1, fun i => x.2.1 i.castSucc, x.2.2)

/-- The linear map `ℝ^r × ℝ^(d+1) × ℝ^(l+1) → ℝ^r × ℝ^d × ℝ^(l+1)` that forgets the last box
coordinate. -/
def Ambient.initBox (r d l : ℕ) : Ambient r (d + 1) l →L[ℝ] Ambient r d l :=
  (ContinuousLinearMap.id ℝ (Fin r → ℝ)).prodMap
    ((Pi.compRightL ℝ (fun _ => ℝ) Fin.castSucc).prodMap
      (ContinuousLinearMap.id ℝ (Fin (l + 1) → ℝ)))

/-- The last box coordinate as a linear functional on `ℝ^r × ℝ^(d+1) × ℝ^(l+1)`. -/
def Ambient.lastBoxCoord (r d l : ℕ) : Ambient r (d + 1) l →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (Fin.last d)).comp
    ((ContinuousLinearMap.fst ℝ (Fin (d + 1) → ℝ) (Fin (l + 1) → ℝ)).comp
      (ContinuousLinearMap.snd ℝ (Fin r → ℝ) ((Fin (d + 1) → ℝ) × (Fin (l + 1) → ℝ))))

/-- The vector of `ℝ^r × ℝ^(d+1) × ℝ^(l+1)` with a given image in `ℝ^r × ℝ^d × ℝ^(l+1)` and a
given last box coordinate. -/
def Ambient.addBox (t : ℝ) (e : Ambient r d l) : Ambient r (d + 1) l :=
  (e.1, Fin.snoc (α := fun _ => ℝ) e.2.1 t, e.2.2)

theorem Ambient.initBox_apply (e : Ambient r (d + 1) l) :
    Ambient.initBox r d l e = (e.1, fun i => e.2.1 i.castSucc, e.2.2) := rfl

theorem Ambient.lastBoxCoord_apply (e : Ambient r (d + 1) l) :
    Ambient.lastBoxCoord r d l e = e.2.1 (Fin.last d) := rfl

theorem Ambient.initBox_addBox (t : ℝ) (e : Ambient r d l) :
    Ambient.initBox r d l (Ambient.addBox t e) = e := by
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
  simp [Ambient.initBox_apply, Ambient.addBox]

theorem Total.toAmbient_initBox (x : Total r (d + 1) l) :
    x.initBox.toAmbient = Ambient.initBox r d l x.toAmbient := rfl

/-- Forgetting the last box coordinate is continuous. -/
theorem Total.continuous_initBox :
    Continuous (Total.initBox (r := r) (d := d) (l := l)) :=
  continuous_fst.prodMk
    ((continuous_pi fun i => (continuous_apply i.castSucc).comp
      (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd))

/-- The image in the ambient space of the product with the open interval `(a, b)`, in a new
last box coordinate, of a set `M`. -/
theorem Total.image_initBox_preimage (a b : ℝ) (M : Set (Total r d l)) :
    Total.toAmbient ''
        {x : Total r (d + 1) l | x.initBox ∈ M ∧ x.2.1 (Fin.last d) ∈ Set.Ioo a b} =
      Ambient.initBox r d l ⁻¹' (Total.toAmbient '' M) ∩
        {e | Ambient.lastBoxCoord r d l e ∈ Set.Ioo a b} := by
  ext e
  constructor
  · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
    exact ⟨⟨x.initBox, hx, rfl⟩, hx0⟩
  · rintro ⟨⟨y, hy, hye⟩, he0⟩
    have h1 : y.1 = e.1 := congrArg Prod.fst hye
    have h2 : y.2.1 = fun i => e.2.1 i.castSucc := congrArg (fun z => z.2.1) hye
    have h3 : y.2.2.1 = e.2.2 := congrArg (fun z => z.2.2) hye
    refine ⟨(e.1, e.2.1, y.2.2), ⟨?_, he0⟩, Prod.ext rfl (Prod.ext rfl h3)⟩
    have : Total.initBox (e.1, e.2.1, y.2.2) = y := Prod.ext h1.symm (Prod.ext h2.symm rfl)
    exact this ▸ hy

/-- The part of `ℝ^r × ℝ^(d+1) × ℝ^(l+1)` where the last box coordinate lies in an open
interval is open. -/
theorem Ambient.isOpen_lastBoxCoord_mem_Ioo (a b : ℝ) :
    IsOpen {e : Ambient r (d + 1) l | Ambient.lastBoxCoord r d l e ∈ Set.Ioo a b} :=
  isOpen_Ioo.preimage (Ambient.lastBoxCoord r d l).continuous

/-- Submersivity passes to the product with an open interval in a new last box coordinate.
Suppose `p` is submersive on `M` at the image of `x` onto `T`, and every vector of `T'` is the
image under `p'` of every vector with a suitable last box coordinate whose image, after that
coordinate is forgotten, is sent by `p` to a suitable vector of `T`, and `p'` takes values in `T'`
where `p` takes values in `T` after that coordinate is forgotten.  Then `p'` is submersive
onto `T'` at `x` on the product, whose dimension is one more. -/
theorem IsSubmersiveOnAt.timesInterval {c c' : ℕ} (hc : c' = c + 1) {M : Set (Total r d l)}
    (a b : ℝ) {G G' : Type*} [AddCommGroup G] [Module ℝ G] [AddCommGroup G'] [Module ℝ G']
    {p : Ambient r d l →ₗ[ℝ] G} {T : Submodule ℝ G} {p' : Ambient r (d + 1) l →ₗ[ℝ] G'}
    {T' : Submodule ℝ G'} {x : Total r (d + 1) l} (hx : x.2.1 (Fin.last d) ∈ Set.Ioo a b)
    (h : IsSubmersiveOnAt c (Total.toAmbient '' M) p T x.initBox.toAmbient)
    (hp : ∀ w' ∈ T', ∃ w ∈ T, ∃ t : ℝ, ∀ e : Ambient r d l, p e = w →
      p' (Ambient.addBox t e) = w')
    (hp' : ∀ e, p (Ambient.initBox r d l e) ∈ T → p' e ∈ T') :
    IsSubmersiveOnAt c'
      (Total.toAmbient ''
        {x : Total r (d + 1) l | x.initBox ∈ M ∧ x.2.1 (Fin.last d) ∈ Set.Ioo a b})
      p' T' x.toAmbient := by
  rw [Total.image_initBox_preimage]
  have h' : IsSubmersiveOnAt c' (Ambient.initBox r d l ⁻¹' (Total.toAmbient '' M)) p' T'
      x.toAmbient := by
    refine IsSubmersiveOnAt.preimage_linear (Ambient.initBox r d l) ?_ h ?_ ?_ hp'
    · rw [finrank_ambient, finrank_ambient]
      omega
    · intro K _ y
      exact ⟨Ambient.addBox 0 y, 0, K.zero_mem, by rw [Ambient.initBox_addBox, add_zero]⟩
    · intro K hK w' hw'
      obtain ⟨w, hw, t, ht⟩ := hp w' hw'
      obtain ⟨e, he, hpe⟩ := hK w hw
      exact ⟨Ambient.addBox t e, by rw [Ambient.initBox_addBox]; exact he, ht e hpe⟩
  exact h'.inter_open (Ambient.isOpen_lastBoxCoord_mem_Ioo a b) hx

/-! ### The intervals of the product -/

/-- The constant family all of whose intervals are the interval from `a` to `b`. -/
def IntSimplex.constFamily (k l : ℕ) (a b : ℝ) (hab : a < b) : IntSimplex k l where
  a _ _ := a
  b _ _ := b
  smooth_a _ := ExtSimplex.isSmooth_const a
  smooth_b _ := ExtSimplex.isSmooth_const b
  lt _ _ := hab
  a_mono _ _ _ _ := le_rfl
  b_mono _ _ _ _ := le_rfl

/-- The constant family of unit intervals is the family of unit intervals. -/
theorem IntSimplex.constFamily_zero_one (k l : ℕ) :
    IntSimplex.constFamily k l 0 1 one_pos = IntSimplex.unitFamily k l := rfl

/-- The families of intervals in `d + 1` directions given by families `I` in the first `d`
directions and a family `J` in the last direction. -/
def IntSimplex.snocFamily {K : Fin (d + 1) → ℕ} (I : ∀ i : Fin d, IntSimplex (K i.castSucc) l)
    (J : IntSimplex (K (Fin.last d)) l) : ∀ i : Fin (d + 1), IntSimplex (K i) l :=
  Fin.lastCases J I

@[simp]
theorem IntSimplex.snocFamily_castSucc {K : Fin (d + 1) → ℕ}
    (I : ∀ i : Fin d, IntSimplex (K i.castSucc) l) (J : IntSimplex (K (Fin.last d)) l)
    (i : Fin d) : IntSimplex.snocFamily I J i.castSucc = I i := by
  simp [IntSimplex.snocFamily]

@[simp]
theorem IntSimplex.snocFamily_last {K : Fin (d + 1) → ℕ}
    (I : ∀ i : Fin d, IntSimplex (K i.castSucc) l) (J : IntSimplex (K (Fin.last d)) l) :
    IntSimplex.snocFamily I J (Fin.last d) = J := by
  simp [IntSimplex.snocFamily]

/-- A point lies in the box spanned by the intervals `I` in the first `d` directions and `J`
in the last one exactly when its first `d` coordinates lie in the box spanned by `I` and its
last coordinate lies strictly between the ends of `J`. -/
theorem mem_boxFamily_snocFamily {K : Fin (d + 1) → ℕ}
    (I : ∀ i : Fin d, IntSimplex (K i.castSucc) l) (J : IntSimplex (K (Fin.last d)) l)
    (q : (Fin (d + 1) → ℝ) × ExtSimplex l) :
    q ∈ boxFamily (IntSimplex.snocFamily I J) ↔
      ((fun i => q.1 i.castSucc, q.2) : (Fin d → ℝ) × ExtSimplex l) ∈ boxFamily I ∧
        J.a 0 q.2 < q.1 (Fin.last d) ∧ q.1 (Fin.last d) < J.b (Fin.last _) q.2 := by
  constructor
  · intro h
    refine ⟨fun i => ?_, ?_⟩
    · simpa using h i.castSucc
    · simpa using h (Fin.last d)
  · rintro ⟨h1, h2⟩ i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa using h2
    · simpa using h1 i

/-! ### The product of a family of bordisms with an open interval -/

section Product

variable {K : Fin (d + 1) → ℕ}

/-- The product with an open interval keeps the image in `V` bounded. -/
theorem PBordSimplex.timesInterval_isBounded (σ : PBordSimplex r n d (fun i => K i.castSucc) l)
    (a b : ℝ) :
    Bornology.IsBounded (Prod.fst ''
      {x : Total r (d + 1) l | x.initBox ∈ σ.M ∧ x.2.1 (Fin.last d) ∈ Set.Ioo a b}) :=
  σ.isBounded.subset (by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨Total.initBox x, hx.1, rfl⟩)

/-- The product with an open interval is closed in `V` times the family of boxes spanned by
the intervals of the given family and the constant interval. -/
theorem PBordSimplex.timesInterval_isClosed (σ : PBordSimplex r n d (fun i => K i.castSucc) l)
    (a b : ℝ) (hab : a < b) (x : Total r (d + 1) l)
    (hx : x ∈ closure
      {x : Total r (d + 1) l | x.initBox ∈ σ.M ∧ x.2.1 (Fin.last d) ∈ Set.Ioo a b})
    (hbox : x.2 ∈ boxFamily
      (IntSimplex.snocFamily σ.I (IntSimplex.constFamily (K (Fin.last d)) l a b hab))) :
    x.initBox ∈ σ.M ∧ x.2.1 (Fin.last d) ∈ Set.Ioo a b := by
  have h1 : x.initBox ∈ closure σ.M :=
    Total.continuous_initBox.closure_preimage_subset σ.M (closure_mono (fun y hy => hy.1) hx)
  obtain ⟨hb1, hb2, hb3⟩ := (mem_boxFamily_snocFamily _ _ _).1 hbox
  exact ⟨σ.isClosed _ h1 hb1, hb2, hb3⟩

/-- The product of a family of `n`-dimensional bordisms embedded in `ℝ^r × ℝ^d` with the open
interval `(a, b)`: the family of `(n + 1)`-dimensional bordisms embedded in `ℝ^r × ℝ^(d+1)`
whose manifold consists of the points with last box coordinate strictly between `a` and `b`
that lie in the given manifold after that coordinate is forgotten.  Its intervals are those of
the given family in the first `d` directions, and all its intervals in the last direction are
the interval from `a` to `b`. -/
def PBordSimplex.timesInterval (σ : PBordSimplex r n d (fun i => K i.castSucc) l) (a b : ℝ)
    (hab : a < b) : PBordSimplex r (n + 1) (d + 1) K l where
  I := IntSimplex.snocFamily σ.I (IntSimplex.constFamily (K (Fin.last d)) l a b hab)
  M := {x | Total.initBox x ∈ σ.M ∧ x.2.1 (Fin.last d) ∈ Set.Ioo a b}
  subset_box x hx :=
    (mem_boxFamily_snocFamily _ _ _).2 ⟨σ.subset_box (Total.initBox x) hx.1, hx.2.1, hx.2.2⟩
  isBounded := σ.timesInterval_isBounded a b
  isClosed := σ.timesInterval_isClosed a b hab
  proper _ hK hKc :=
    isCompact_inter_preimage_of_isBounded (σ.timesInterval_isBounded a b)
      (σ.timesInterval_isClosed a b hab) hK hKc
  submersion x hx :=
    IsSubmersiveOnAt.timesInterval (by omega) a b hx.2 (σ.submersion _ hx.1)
      (fun w' hw' => ⟨w', hw', 0, fun _ he => he⟩) fun _ he => he
  cut_submersive i := by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · intro j x hx _ _
      refine IsSubmersiveOnAt.timesInterval (by omega) a b hx.2 (σ.submersion _ hx.1)
        (fun w' hw' => ⟨w'.2, (Submodule.mem_prod.1 hw').2, w'.1 ⟨Fin.last d, le_rfl⟩,
          fun e he => Prod.ext (funext fun j => ?_) he⟩) fun _ he => ⟨trivial, he⟩
      obtain ⟨j, hj⟩ := j
      obtain rfl : j = Fin.last d := le_antisymm (Fin.le_last j) hj
      simp [cutProj, Ambient.addBox]
    · intro j x hx h1 h2
      rw [IntSimplex.snocFamily_castSucc] at h1 h2
      refine IsSubmersiveOnAt.timesInterval (by omega) a b hx.2
        (σ.cut_submersive i j _ hx.1 h1 h2)
        (fun w' hw' => ⟨(fun j => w'.1 ⟨j.1.castSucc, Fin.castSucc_le_castSucc_iff.2 j.2⟩, w'.2),
          Submodule.mem_prod.2 ⟨Submodule.mem_top, (Submodule.mem_prod.1 hw').2⟩,
          w'.1 ⟨Fin.last d, Fin.le_last _⟩, fun e he => ?_⟩) fun _ he => ⟨trivial, he.2⟩
      have he1 : (fun j : {j : Fin d // i ≤ j} => e.2.1 j.1) =
          fun j => w'.1 ⟨j.1.castSucc, Fin.castSucc_le_castSucc_iff.2 j.2⟩ := congrArg Prod.fst he
      have he2 : e.2.2 = w'.2 := congrArg Prod.snd he
      refine Prod.ext (funext fun j => ?_) he2
      obtain ⟨j, hj⟩ := j
      revert hj
      refine Fin.lastCases ?_ (fun j => ?_) j
      · intro hj
        simp [cutProj, Ambient.addBox]
      · intro hj
        have := congrFun he1 ⟨j, Fin.castSucc_le_castSucc_iff.1 hj⟩
        simpa [cutProj, Ambient.addBox] using this

end Product

end HigherBord
