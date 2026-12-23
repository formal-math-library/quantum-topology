/-
Squares which are products are mapping cylinders.
-/
import Canon.Bridge.Proofs.Bord2.Geometry.Equivalence
import Canon.Lemmas.Bordism.Oriented.TwoClassForget
import Canon.Other.Proofs.TQFT.Extended.TensorFunctor

/-!
# Product cells

If the normalised surface of a 2-bordism is the cylinder on the normalised source, by a
diffeomorphism which is the identity near the lower edge and near the two vertical edges and a
diffeomorphism of the curves near the upper edge, then its square is the mapping cylinder of that
diffeomorphism.  In particular the cylinder on a Moore bordism gives the identity class.

## Main results

* `Bridge.Bord2.exists_slabDiffeo`, `Bridge.Bord2.exists_orientedSlabDiffeo`: maps of normalised
  curves which fix the points near the ends give isomorphisms of slabs.
* `Bridge.Bord2.equiv_mappingCylinder_square`: the square of a product is a mapping cylinder.
* `Bridge.Bord2.squareClass_id`, `Bridge.Bord2.orientedSquareClass_id`: identities go to
  identities.
* `Bridge.Bord2.exists_squareClass_ofShapeEq`: cylinders between bordisms with the same curve go
  to mapping cylinders of identity maps.
-/

open Set Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Bridge.Bord2

open Canon SignedSubmanifold

/-- The product of the unit interval with a smooth domain is a smooth domain. -/
theorem isSmoothDomain_Icc_prodMap {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {K : Type} [TopologicalSpace K] [ChartedSpace H K] {ι : K → W}
    (h : IsSmoothDomain I ι) :
    IsSmoothDomain ((𝓡∂ 1).prod I) (fun p : Icc (0 : ℝ) 1 × K => ((p.1 : ℝ), ι p.2)) where
  injective := fun p q e =>
    Prod.ext (Subtype.ext (congrArg Prod.fst e)) (h.injective (congrArg Prod.snd e))
  contMDiff := (contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk_space
    (h.contMDiff.comp contMDiff_snd)
  lift := by
    intro E' _ _ H' _ J Q _ _ f x hf
    have h' := (contMDiffAt_prod_module_iff _).1 hf
    exact ContMDiffAt.prodMk ((isRealCoord_Icc (a := (0 : ℝ)) (b := 1)).contMDiffAt_of_coord
      J _ x (Topology.IsInducing.subtypeVal.continuousAt_iff.2 h'.1.continuousAt) h'.1)
      (h.lift J _ x h'.2)

variable {ε : Type} [InvolutiveNeg ε] {X Y : BordismPoints ε} {M N : MooreBordism X Y}

/-- The points within `m` of the ends of the unit interval or beyond them. -/
def nearEnds (m : ℝ) : Set (ℝ × BordismAmbient) :=
  {q | q.1 < m ∨ 1 - m < q.1}

/-- Near the ends two normalised bordisms between the same points have the same points. -/
theorem mem_normalise_iff_near {m : ℝ} (hM : m ≤ slabWidth M) (hN : m ≤ slabWidth N)
    {q : ℝ × BordismAmbient} (hq : q ∈ nearEnds m) :
    q ∈ (normalise M).toSubmanifold.carrier ↔ q ∈ (normalise N).toSubmanifold.carrier := by
  rcases hq with hq | hq
  · rw [mem_normalise_iff_left M (hq.trans_le hM), mem_normalise_iff_left N (hq.trans_le hN)]
  · rw [mem_normalise_iff_right M (show 1 - slabWidth M < q.1 by linarith),
      mem_normalise_iff_right N (show 1 - slabWidth N < q.1 by linarith)]

/-- A map of normalised curves which fixes the points near the ends maps slabs into slabs. -/
theorem mapsTo_slabSet {m : ℝ} (hm : 0 < m) (hM : m ≤ slabWidth M) (hN : m ≤ slabWidth N)
    {a b : ℝ × BordismAmbient → ℝ × BordismAmbient}
    (ha : MapsTo a (normalise M).toSubmanifold.carrier (normalise N).toSubmanifold.carrier)
    (hba : LeftInvOn b a (normalise M).toSubmanifold.carrier)
    (hfix : EqOn a id ((normalise M).toSubmanifold.carrier ∩ nearEnds m)) (k : Slab M) :
    a (slabVal k) ∈ range (slabVal (M := N)) := by
  obtain ⟨hk, hk'⟩ := slabVal_mem k
  refine ⟨⟨a (slabVal k), ha hk, ?_⟩, rfl⟩
  by_contra hout
  simp only [mem_prod, mem_Icc, mem_univ, and_true, not_and_or, not_le] at hout
  have hnear : a (slabVal k) ∈ nearEnds m := hout.imp (fun h => by linarith) fun h => by linarith
  have hq := (mem_normalise_iff_near hM hN hnear).2 (ha hk)
  have he : b (a (a (slabVal k))) = b (a (slabVal k)) := by rw [hfix ⟨hq, hnear⟩]; rfl
  rw [hba hq, hba hk] at he
  have hk₁ := hk'.1
  rw [← he] at hk₁
  rcases hout with h | h <;> linarith [hk₁.1, hk₁.2]

/-- Mutually inverse maps of normalised curves which fix the points near the ends. -/
structure IsCurveIso (M N : MooreBordism X Y) (m : ℝ)
    (a b : ℝ × BordismAmbient → ℝ × BordismAmbient) : Prop where
  isSignedMap : IsSignedMap a (normalise M).toSubmanifold (normalise N).toSubmanifold
  isSignedMap_inv : IsSignedMap b (normalise N).toSubmanifold (normalise M).toSubmanifold
  left_inv : LeftInvOn b a (normalise M).toSubmanifold.carrier
  right_inv : LeftInvOn a b (normalise N).toSubmanifold.carrier
  pos : 0 < m
  le_left : m ≤ slabWidth M
  le_right : m ≤ slabWidth N
  fix : EqOn a id ((normalise M).toSubmanifold.carrier ∩ nearEnds m)

variable {m : ℝ} {a b : ℝ × BordismAmbient → ℝ × BordismAmbient}

/-- The inverse of such a map is one too. -/
theorem IsCurveIso.symm (h : IsCurveIso M N m a b) : IsCurveIso N M m b a where
  isSignedMap := h.isSignedMap_inv
  isSignedMap_inv := h.isSignedMap
  left_inv := h.right_inv
  right_inv := h.left_inv
  pos := h.pos
  le_left := h.le_right
  le_right := h.le_left
  fix := fun q hq => by
    have hq' := (mem_normalise_iff_near h.le_left h.le_right hq.2).2 hq.1
    have e := h.left_inv hq'
    rwa [h.fix ⟨hq', hq.2⟩] at e

/-- Such a map gives an isomorphism of the slabs. -/
theorem exists_slabDiffeo (h : IsCurveIso M N m a b) :
    ∃ ψ : Unoriented.BordismB.CollarDiffeo (slab M) (slab N),
      ∀ k : Slab M, slabVal (M := N) (ψ k) = a (slabVal k) := by
  obtain ⟨η₁, hη₁, h₁⟩ := (isCollarProfile_slab M).exists_lt h.pos
  obtain ⟨η₂, hη₂, h₂⟩ := (isCollarProfile_slab N).exists_lt h.pos
  have hσ : ∀ r : EuclideanHalfSpace 1, r.1 0 < min η₁ η₂ →
      slabProfile M (halfLineCoord r) = slabProfile N (halfLineCoord r) ∧
        slabProfile M (halfLineCoord r) < m := fun r hr => by
    have e₁ := h₁ _ (halfLineCoord_nonneg r) (hr.trans_le (min_le_left _ _))
    have e₂ := h₂ _ (halfLineCoord_nonneg r) (hr.trans_le (min_le_right _ _))
    exact ⟨e₁.1.trans e₂.1.symm, e₁.2⟩
  set Φ : Slab M ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Slab N :=
    domainDiffeomorph isSmoothDomain_slabVal (fun k => (slabVal_mem k).1)
      isSmoothDomain_slabVal (fun k => (slabVal_mem k).1) h.isSignedMap.2.1
      h.isSignedMap_inv.2.1 (mapsTo_slabSet h.pos h.le_left h.le_right h.isSignedMap.1 h.left_inv
        h.fix)
      (mapsTo_slabSet h.symm.pos h.symm.le_left h.symm.le_right h.symm.isSignedMap.1
        h.symm.left_inv h.symm.fix) h.left_inv h.right_inv
  have hΦ : ∀ k : Slab M, slabVal (Φ k) = a (slabVal k) := fun k =>
    domainDiffeomorph_apply _ _ _ _ _ _ _ _ _ _ k
  refine ⟨⟨Φ, ⟨min η₁ η₂, lt_min hη₁ hη₂, fun p hp => ?_⟩,
    ⟨min η₁ η₂, lt_min hη₁ hη₂, fun p hp => ?_⟩⟩, hΦ⟩ <;>
    refine isSmoothDomain_slabVal.injective ((hΦ _).trans ?_)
  · refine (h.fix (x := slabVal (slabInCollar M p))
      ⟨(slabVal_mem _).1, Or.inl (hσ p.1 hp).2⟩).trans ?_
    show (slabProfile M _, X.toSubmanifold.incl p.2) = (slabProfile N _, X.toSubmanifold.incl p.2)
    rw [(hσ p.1 hp).1]
  · refine (h.fix (x := slabVal (slabOutCollar M p)) ⟨(slabVal_mem _).1, Or.inr ?_⟩).trans ?_
    · show 1 - m < 1 - slabProfile M (halfLineCoord p.1)
      linarith [(hσ p.1 hp).2]
    show (1 - slabProfile M _, Y.toSubmanifold.incl p.2) =
      (1 - slabProfile N _, Y.toSubmanifold.incl p.2)
    rw [(hσ p.1 hp).1]

/-- For signs in `ℤˣ` such a map gives an isomorphism of the oriented slabs. -/
theorem exists_orientedSlabDiffeo {X Y : BordismPoints ℤˣ} {M N : MooreBordism X Y}
    (h : IsCurveIso M N m a b) :
    ∃ ψ : BordismB.CollarDiffeo (orientedSlab M) (orientedSlab N),
      ∀ k : Slab M, slabVal (M := N) (ψ k) = a (slabVal k) := by
  obtain ⟨ψ, hψ⟩ := exists_slabDiffeo h
  have hd : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ (fun k : Slab M => (ψ.toDiffeomorph k : Slab N)) :=
    ψ.toDiffeomorph.contMDiff
  exact ⟨⟨ψ.toDiffeomorph, preserves_comap_domainMap contMDiff_slabPoint
    bijective_mfderiv_slabPoint contMDiff_slabPoint bijective_mfderiv_slabPoint
    hd h.isSignedMap hψ, ψ.inCollar, ψ.outCollar⟩, hψ⟩

/-- A surface which is the cylinder on the source, by a map which fixes the points near the lower
and the vertical edges and is `id × a` near the upper edge, has a mapping cylinder as its
square. -/
theorem equiv_mappingCylinder_square {S : Canon.TwoBordism M N}
    (ψ : Unoriented.BordismB.CollarDiffeo (slab M) (slab N))
    (hψ : ∀ k : Slab M, slabVal (M := N) (ψ k) = a (slabVal k))
    {f g : SurfaceAmbient → SurfaceAmbient} (hm : 0 < m)
    (hf : IsSignedMap f (normalise M).toSubmanifold.cylinder (normaliseSurface S).toSubmanifold)
    (hg : IsSignedMap g (normaliseSurface S).toSubmanifold (normalise M).toSubmanifold.cylinder)
    (hgf : LeftInvOn g f (normalise M).toSubmanifold.cylinder.carrier)
    (hfg : LeftInvOn f g (normaliseSurface S).toSubmanifold.carrier)
    (hfix : EqOn f id ((normalise M).toSubmanifold.cylinder.carrier ∩
      {q | q.1 < m ∨ q.2.1 < m ∨ 1 - m < q.2.1}))
    (htop : EqOn f (Prod.map id a) ((normalise M).toSubmanifold.cylinder.carrier ∩
      {q | 1 - m < q.1})) :
    (Unoriented.BordismB.TwoBordism.mappingCylinder ψ.toDiffeomorph ψ.inCollar ψ.outCollar).Equiv
      (square S) := by
  set m' := min m (min (squareWidth S) (slabWidth M))
  have hm' : 0 < m' ∧ m' ≤ m ∧ m' ≤ squareWidth S ∧ m' ≤ slabWidth M :=
    ⟨lt_min hm (lt_min (squareWidth_pos S) (slabWidth_pos M)), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  set ι : Icc (0 : ℝ) 1 × Slab M → SurfaceAmbient := fun p => ((p.1 : ℝ), slabVal p.2)
  have hι : IsSmoothDomain ((𝓡∂ 1).prod (𝓡∂ 1)) ι :=
    isSmoothDomain_Icc_prodMap isSmoothDomain_slabVal
  have hA : ∀ p, ι p ∈ (normalise M).toSubmanifold.cylinder.carrier := fun p =>
    ⟨trivial, (slabVal_mem p.2).1⟩
  -- the inverse of a point of the square lies over the unit square
  have hback : ∀ k : Square S, g (squareVal k) ∈ range ι := by
    intro k
    obtain ⟨hk, hk₁, hk₂, -⟩ := squareVal_mem k
    obtain ⟨-, hp⟩ := hg.1 hk
    have e := hfg hk
    suffices h : (g (squareVal k)).1 ∈ Icc (0 : ℝ) 1 ∧ (g (squareVal k)).2.1 ∈ Icc (0 : ℝ) 1 from
      ⟨(⟨_, h.1⟩, ⟨(g (squareVal k)).2, hp, h.2, trivial⟩), rfl⟩
    have hside : ∀ {p : SurfaceAmbient}, p ∈ (normalise M).toSubmanifold.cylinder.carrier →
        f p = squareVal k → (p.1 < m ∨ p.2.1 < m ∨ 1 - m < p.2.1) → p = squareVal k :=
      fun hp e h => ((hfix ⟨hp, h⟩).symm.trans e)
    have h₂ : (g (squareVal k)).2.1 ∈ Icc (0 : ℝ) 1 := by
      by_contra hc
      simp only [mem_Icc, not_and_or, not_le] at hc
      have := hside (hg.1 hk) e (Or.inr (hc.imp (fun h => by linarith) fun h => by linarith))
      rw [this] at hc
      rcases hc with h | h <;> linarith [hk₂.1, hk₂.2]
    refine ⟨⟨?_, ?_⟩, h₂⟩
    · by_contra hc
      have := hside (hg.1 hk) e (Or.inl (by linarith [not_le.1 hc]))
      rw [this] at hc
      exact hc hk₁.1
    · by_contra hc
      have := (htop ⟨hg.1 hk, show 1 - m < _ by linarith [not_le.1 hc]⟩).symm.trans e
      exact hc ((congrArg Prod.fst this).le.trans hk₁.2)
  -- a point over the unit square goes to a point of the square
  have hfwd : ∀ p, f (ι p) ∈ range (squareVal (S := S)) := by
    intro p
    have hq := hf.1 (hA p)
    refine ⟨⟨f (ι p), hq, ?_⟩, rfl⟩
    have hne : ∀ q ∈ (normalise M).toSubmanifold.cylinder.carrier, f q = f (ι p) →
        q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2.1 ∈ Icc (0 : ℝ) 1 := fun q hqA e => by
      rw [(hgf hqA).symm.trans ((congrArg g e).trans (hgf (hA p)))]
      exact ⟨p.1.2, (slabVal_mem p.2).2.1⟩
    have h₂ : (f (ι p)).2.1 ∈ Icc (0 : ℝ) 1 := by
      by_contra hc
      simp only [mem_Icc, not_and_or, not_le] at hc
      have hqA : f (ι p) ∈ (normalise M).toSubmanifold.cylinder.carrier := by
        refine ⟨trivial, ?_⟩
        rcases hc with h | h
        · exact (mem_normalise_iff_left M (by linarith)).2
            ((mem_surface_iff_left S (by linarith)).1 hq)
        · exact (mem_normalise_iff_right M (by linarith)).2
            ((mem_surface_iff_right S (by linarith)).1 hq)
      have h := (hne _ hqA (hfix ⟨hqA, Or.inr (hc.imp (fun h => by linarith)
        fun h => by linarith)⟩)).2
      rcases hc with h' | h' <;> linarith [h.1, h.2]
    refine ⟨⟨?_, ?_⟩, h₂, trivial⟩
    · by_contra hc
      have hqA : f (ι p) ∈ (normalise M).toSubmanifold.cylinder.carrier :=
        ⟨trivial, (mem_surface_iff_bottom S (by linarith [not_le.1 hc])).1 hq⟩
      exact hc (hne _ hqA (hfix ⟨hqA, Or.inl (by linarith [not_le.1 hc])⟩)).1.1
    · by_contra hc
      set z' : Slab N := ⟨(f (ι p)).2,
        (mem_surface_iff_top S (by linarith [not_le.1 hc])).1 hq, h₂, trivial⟩
      set q : SurfaceAmbient := ((f (ι p)).1, slabVal (M := M) (ψ.toDiffeomorph.symm z'))
      have hqA : q ∈ (normalise M).toSubmanifold.cylinder.carrier :=
        ⟨trivial, (slabVal_mem (M := M) _).1⟩
      have e : f q = f (ι p) := by
        rw [htop ⟨hqA, show 1 - m < (f (ι p)).1 by linarith [not_le.1 hc]⟩]
        refine Prod.ext rfl ((hψ _).symm.trans ?_)
        exact (congrArg (slabVal (M := N)) (ψ.toDiffeomorph.apply_symm_apply z')).trans rfl
      exact hc (hne q hqA e).1.2
  obtain ⟨η₁, hη₁, h₁⟩ := (isCollarProfile_square S).exists_lt hm'.1
  obtain ⟨η₂, hη₂, h₂⟩ := (isCollarProfile_slab M).exists_lt hm'.1
  set η := min (min η₁ η₂) m'
  have hη : 0 < η ∧ η ≤ η₁ ∧ η ≤ η₂ ∧ η ≤ m' := ⟨lt_min (lt_min hη₁ hη₂) hm'.1,
    (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
    min_le_right _ _⟩
  have hσ : ∀ r : EuclideanHalfSpace 1, r.1 0 < η →
      squareProfile S (halfLineCoord r) = BordismB.collarProfile (halfLineCoord r) ∧
      slabProfile M (halfLineCoord r) = BordismB.collarProfile (halfLineCoord r) ∧
      BordismB.collarProfile (halfLineCoord r) < m := fun r hr => by
    have e₁ := h₁ _ (halfLineCoord_nonneg r) (hr.trans_le hη.2.1)
    have e₂ := h₂ _ (halfLineCoord_nonneg r) (hr.trans_le hη.2.2.1)
    exact ⟨e₁.1, e₂.1, e₂.1 ▸ e₂.2.trans_le hm'.2.1⟩
  refine ⟨domainDiffeomorph hι hA isSmoothDomain_squareVal (fun k => (squareVal_mem k).1)
    hf.2.1 hg.2.1 hfwd hback hgf hfg, η, hη.1, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_,
    fun p hp => ?_⟩ <;>
    refine isSmoothDomain_squareVal.injective
      ((domainDiffeomorph_apply _ _ _ _ _ _ _ _ _ _ _).trans ?_)
  · have e : ι (BordismB.cylinderInCollar (Slab M) p) =
        (BordismB.collarProfile (halfLineCoord p.1), slabVal p.2) :=
      Prod.ext (BordismB.cylinderInCollar_fst p) rfl
    refine (hfix (x := ι (BordismB.cylinderInCollar (Slab M) p)) ⟨hA _, Or.inl ?_⟩).trans ?_
    · exact lt_of_eq_of_lt (congrArg Prod.fst e) (hσ p.1 hp).2.2
    show ι (BordismB.cylinderInCollar (Slab M) p) = (squareProfile S _, slabVal p.2)
    rw [e, (hσ p.1 hp).1]
  · have e : ι (BordismB.cylinderOutCollar (Slab M)
          (p.1, ψ.toDiffeomorph.symm p.2)) =
        (1 - BordismB.collarProfile (halfLineCoord p.1),
          slabVal (M := M) (ψ.toDiffeomorph.symm p.2)) :=
      Prod.ext (BordismB.cylinderOutCollar_fst _) rfl
    refine (htop (x := ι (BordismB.cylinderOutCollar (Slab M)
      (p.1, ψ.toDiffeomorph.symm p.2))) ⟨hA _, ?_⟩).trans ?_
    · show 1 - m < (ι _).1
      rw [e]
      linarith [(hσ p.1 hp).2.2]
    rw [e]
    show (1 - BordismB.collarProfile _, a _) = (1 - squareProfile S _, slabVal p.2)
    rw [(hσ p.1 hp).1]
    exact congrArg (Prod.mk _) ((hψ _).symm.trans
      (congrArg (slabVal (M := N)) (ψ.toDiffeomorph.apply_symm_apply p.2)))
  · refine (hfix (x := _) ⟨hA _, Or.inr (Or.inl ?_)⟩).trans ?_
    · show slabProfile M (halfLineCoord p.1) < m
      exact (hσ p.1 hp).2.1 ▸ (hσ p.1 hp).2.2
    show (_, (slabProfile M _, _)) = swapLine BordismAmbient (squareProfile S _, sideVal X p.2)
    rw [(hσ p.1 hp).1, (hσ p.1 hp).2.1]
    rfl
  · refine (hfix (x := _) ⟨hA _, Or.inr (Or.inr ?_)⟩).trans ?_
    · show 1 - m < 1 - slabProfile M (halfLineCoord p.1)
      linarith [(hσ p.1 hp).2.1, (hσ p.1 hp).2.2]
    show (_, (1 - slabProfile M _, _)) = swapLine BordismAmbient
      (reflectLine (ℝ × BordismAmbient) (squareProfile S _, sideVal Y p.2))
    rw [(hσ p.1 hp).1, (hσ p.1 hp).2.1]
    rfl

/-- The class of a product cell is the class of the mapping cylinder. -/
theorem squareClass_eq_ofDiffeo {S : Canon.TwoBordism M N}
    (ψ : Unoriented.BordismB.CollarDiffeo (slab M) (slab N))
    (hψ : ∀ k : Slab M, slabVal (M := N) (ψ k) = a (slabVal k))
    {f g : SurfaceAmbient → SurfaceAmbient} (hm : 0 < m)
    (hf : IsSignedMap f (normalise M).toSubmanifold.cylinder (normaliseSurface S).toSubmanifold)
    (hg : IsSignedMap g (normaliseSurface S).toSubmanifold (normalise M).toSubmanifold.cylinder)
    (hgf : LeftInvOn g f (normalise M).toSubmanifold.cylinder.carrier)
    (hfg : LeftInvOn f g (normaliseSurface S).toSubmanifold.carrier)
    (hfix : EqOn f id ((normalise M).toSubmanifold.cylinder.carrier ∩
      {q | q.1 < m ∨ q.2.1 < m ∨ 1 - m < q.2.1}))
    (htop : EqOn f (Prod.map id a) ((normalise M).toSubmanifold.cylinder.carrier ∩
      {q | 1 - m < q.1})) :
    squareClass (TwoCell.mk S) = Unoriented.BordismB.TwoBordism.Class.ofDiffeo ψ :=
  (Unoriented.BordismB.TwoBordism.Class.mk_eq_mk_iff.2
    (equiv_mappingCylinder_square ψ hψ hm hf hg hgf hfg hfix htop)).symm

/-- The oriented class of a product cell is the class of the mapping cylinder. -/
theorem orientedSquareClass_eq_ofDiffeo {X Y : BordismPoints ℤˣ} {M N : MooreBordism X Y}
    {S : Canon.TwoBordism M N} (ψ : BordismB.CollarDiffeo (orientedSlab M) (orientedSlab N))
    (hψ : ∀ k : Slab M, slabVal (M := N) (ψ k) = a (slabVal k))
    {f g : SurfaceAmbient → SurfaceAmbient} (hm : 0 < m)
    (hf : IsSignedMap f (normalise M).toSubmanifold.cylinder (normaliseSurface S).toSubmanifold)
    (hg : IsSignedMap g (normaliseSurface S).toSubmanifold (normalise M).toSubmanifold.cylinder)
    (hgf : LeftInvOn g f (normalise M).toSubmanifold.cylinder.carrier)
    (hfg : LeftInvOn f g (normaliseSurface S).toSubmanifold.carrier)
    (hfix : EqOn f id ((normalise M).toSubmanifold.cylinder.carrier ∩
      {q | q.1 < m ∨ q.2.1 < m ∨ 1 - m < q.2.1}))
    (htop : EqOn f (Prod.map id a) ((normalise M).toSubmanifold.cylinder.carrier ∩
      {q | 1 - m < q.1})) :
    orientedSquareClass (TwoCell.mk S) = BordismB.TwoBordism.Class.ofDiffeo ψ :=
  (BordismB.TwoBordism.Class.mk_eq_mk_iff.2
    (BordismB.TwoBordism.equiv_of_forget_equiv
      (W := BordismB.TwoBordism.mappingCylinder ψ.toDiffeomorph ψ.preserves ψ.inCollar
        ψ.outCollar) (W' := orientedSquare S)
      (BordismB.TwoBordism.exists_isPreconnected_cylinder (orientedSlab M))
      (equiv_mappingCylinder_square ⟨ψ.toDiffeomorph, ψ.inCollar, ψ.outCollar⟩ hψ hm hf hg hgf hfg
        hfix htop))).symm

/-- Moore bordisms with the same curve have the same normalised curve. -/
theorem normalise_toSubmanifold_congr (h : M.toSubmanifold = N.toSubmanifold) :
    (normalise M).toSubmanifold = (normalise N).toSubmanifold := by
  obtain ⟨E, hE⟩ := exists_isNormaliser (max (M.length + 1) (N.length + 1))
  simp only [normalise_eq M hE (le_max_left _ _), normalise_eq N hE (le_max_right _ _), h]

/-- The cylinder on a Moore bordism is carried to the cylinder on the normalised bordism. -/
theorem normaliseSurface_id_reshape (h : M.toSubmanifold = N.toSubmanifold) :
    (normaliseSurface ((Canon.TwoBordism.id M).reshape rfl h)).toSubmanifold =
      (normalise M).toSubmanifold.cylinder := by
  obtain ⟨R, hR⟩ := exists_isBoxed ((Canon.TwoBordism.id M).reshape rfl h)
  obtain ⟨E, hE⟩ := exists_isNormaliser (R + 1)
  rw [normaliseSurface_eq hR hE le_rfl, normalise_eq M hE (by linarith [hR.length_left])]
  exact hE.transport_squareMap_cylinder M.toSubmanifold

/-- Moore bordisms with the same curve have the same slab, up to the identity. -/
theorem isCurveIso_id (h : M.toSubmanifold = N.toSubmanifold) :
    IsCurveIso M N (min (slabWidth M) (slabWidth N)) id id where
  isSignedMap := normalise_toSubmanifold_congr h ▸ isSignedMap_id _
  isSignedMap_inv := normalise_toSubmanifold_congr h ▸ isSignedMap_id _
  left_inv := fun _ _ => rfl
  right_inv := fun _ _ => rfl
  pos := lt_min (slabWidth_pos M) (slabWidth_pos N)
  le_left := min_le_left _ _
  le_right := min_le_right _ _
  fix := fun _ _ => rfl

/-- The cylinder between Moore bordisms with the same curve goes to the mapping cylinder of the
identity map. -/
theorem exists_squareClass_ofShapeEq (h : M.toSubmanifold = N.toSubmanifold) :
    ∃ ψ : Unoriented.BordismB.CollarDiffeo (slab M) (slab N),
      (∀ k : Slab M, slabVal (M := N) (ψ k) = slabVal k) ∧
      squareClass (TwoCell.ofShapeEq h) = Unoriented.BordismB.TwoBordism.Class.ofDiffeo ψ := by
  obtain ⟨ψ, hψ⟩ := exists_slabDiffeo (isCurveIso_id h)
  refine ⟨ψ, hψ, squareClass_eq_ofDiffeo (f := id) (g := id) ψ hψ one_pos ?_ ?_ (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl⟩ <;>
    rw [normaliseSurface_id_reshape h] <;> exact isSignedMap_id _

/-- For signs in `ℤˣ` the cylinder between Moore bordisms with the same curve goes to the mapping
cylinder of the identity map. -/
theorem exists_orientedSquareClass_ofShapeEq {X Y : BordismPoints ℤˣ} {M N : MooreBordism X Y}
    (h : M.toSubmanifold = N.toSubmanifold) :
    ∃ ψ : BordismB.CollarDiffeo (orientedSlab M) (orientedSlab N),
      (∀ k : Slab M, slabVal (M := N) (ψ k) = slabVal k) ∧
      orientedSquareClass (TwoCell.ofShapeEq h) = BordismB.TwoBordism.Class.ofDiffeo ψ := by
  obtain ⟨ψ, hψ⟩ := exists_orientedSlabDiffeo (isCurveIso_id h)
  refine ⟨ψ, hψ, orientedSquareClass_eq_ofDiffeo (f := id) (g := id) ψ hψ one_pos ?_ ?_
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl⟩ <;>
    rw [normaliseSurface_id_reshape h] <;> exact isSignedMap_id _

/-- The identity 2-cell goes to the identity class. -/
theorem squareClass_id (M : MooreBordism X Y) :
    squareClass (TwoCell.mk (Canon.TwoBordism.id M)) =
      Unoriented.BordismB.TwoBordism.Class.id (slab M) := by
  obtain ⟨ψ, hψ, h⟩ := exists_squareClass_ofShapeEq (M := M) (N := M) rfl
  refine h.trans ?_
  rw [show ψ = Unoriented.BordismB.CollarDiffeo.refl (slab M) from
    Unoriented.BordismB.CollarDiffeo.ext fun k => isSmoothDomain_slabVal.injective (hψ k)]
  exact Unoriented.BordismB.TwoBordism.Class.ofDiffeo_refl _

/-- The identity 2-cell goes to the oriented identity class. -/
theorem orientedSquareClass_id {X Y : BordismPoints ℤˣ} (M : MooreBordism X Y) :
    orientedSquareClass (TwoCell.mk (Canon.TwoBordism.id M)) =
      BordismB.TwoBordism.Class.id (orientedSlab M) := by
  obtain ⟨ψ, hψ, h⟩ := exists_orientedSquareClass_ofShapeEq (M := M) (N := M) rfl
  refine h.trans ?_
  rw [show ψ = BordismB.CollarDiffeo.refl (orientedSlab M) from
    BordismB.CollarDiffeo.ext fun k => isSmoothDomain_slabVal.injective (hψ k)]
  exact BordismB.TwoBordism.Class.ofDiffeo_refl _

end Bridge.Bord2
