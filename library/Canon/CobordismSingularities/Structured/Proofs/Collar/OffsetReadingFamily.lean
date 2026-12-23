import Canon.CobordismSingularities.Structured.Proofs.Collar.OffsetReadingBands
import Canon.CobordismSingularities.Structured.Proofs.Collar.OffsetReadingPointwise

/-!
# The families of offsets read from an identification

Over the double of each part the images of offsets read from an identification are the pairs of
its offsets.  So they form families over the double next to the wall, to which the lifts take the
tangent vectors: at the points with radial coordinates that are not negative by the tangent pairs
of the identification, elsewhere by the reflections.

## Main results

* `CobordismSingularities.Collar.IsFamilyOverOn.of_parts`: families over finitely many open
  pieces.
* `CobordismSingularities.Collar.IsPointReading.mem_offsetImages_iff`: the images.
* `CobordismSingularities.Collar.IsPointReading.family`: the images form families.
* `CobordismSingularities.Collar.IsPointReading.lift_mem_overTangent`: the lifts are tangent.
-/

open CategoryTheory Set Filter Canon Canon.Bordism
open CobordismSingularities.Excision (fold)
open CobordismSingularities.Structured.Excision (ConfigShape Walls IsLinkData boxComb)
open CobordismSingularities.StrataSmoothing (radialIndex exists_radialCoord_eq radialCoord_lt)
open HigherBord (extendZero)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

/-- **Families over open pieces.** Pairs which over finitely many pieces, each open in the whole,
are families on a closed set of parameters form a family over the whole on it. -/
theorem IsFamilyOverOn.of_parts {n l d e r : ℕ} {κ : Type*} [Finite κ]
    {M : Set (Point n l)} {M' : κ → Set (Point n l)} {R : Set (Point n l × (Fin r → ℝ))}
    {R' : κ → Set (Point n l × (Fin r → ℝ))} {Q : Set (TopologicalSimplex l)} (hQ : IsClosed Q)
    (h : ∀ i, IsFamilyOverOn d e (M' i) (R' i) Q) (hM : ∀ w, w ∈ M ↔ ∃ i, w ∈ M' i)
    (hopen : ∀ i, ∀ w ∈ M' i, ∀ᶠ w' in 𝓝 w, w' ∈ M → w' ∈ M' i)
    (hR : ∀ x ∈ R, x.1.2 ∈ Q → x.1 ∈ M)
    (hR' : ∀ i, ∀ x : Point n l × (Fin r → ℝ), x.1.2 ∈ Q → x.1 ∈ M' i → (x ∈ R ↔ x ∈ R' i)) :
    IsFamilyOverOn d e M R Q where
  mem := hR
  chart := by
    cases nonempty_fintype κ
    choose N₀ hN₀ using fun i ↦ (h i).exists_chart_le
    let N := Finset.univ.sup N₀
    have hN := fun i ↦ hN₀ i N (Finset.le_sup (Finset.mem_univ i))
    refine ⟨N, fun w hw hwQ ↦ ?_, IsFibrewiseSubmanifold.of_local fun q hq ↦ ?_⟩
    · obtain ⟨i, hi⟩ := (hM w).1 hw
      exact (hN i).1 w hi hwQ
    · obtain ⟨i, hi⟩ := (hM _).1 (hR _ hq q.2.2)
      obtain ⟨O, hO, hOo, hqO⟩ := eventually_nhds_iff.1 (hopen i _ hi)
      refine ⟨totalChartOn N (R' i) Q,
        (fun q : (((Fin N → ℝ) × (Fin n → ℝ)) × (Fin r → ℝ)) × Q ↦
          inclPoint N (q.1.1, q.2.1)) ⁻¹' O, (hN i).2, (hR' i _ q.2.2 hi).1 hq,
        hOo.preimage ((continuous_inclPoint N).comp ((continuous_fst.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))), hqO, fun q' hq' ↦
        ⟨fun h' ↦ ?_, fun h' ↦ ?_⟩⟩
      · exact (hR' i _ q'.2.2 (hO (inclPoint N (q'.1.1, q'.2.1)) hq' (hR _ h' q'.2.2))).1 h'
      · exact (hR' i _ q'.2.2 ((h i).mem _ h' q'.2.2)).2 h'
  lift x hx hxQ v hv := by
    obtain ⟨i, hi⟩ := (hM _).1 (hR x hx hxQ)
    have hv' : v ∈ verticalTangent (M' i) x.1 := by
      obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1 (hopen i _ hi)
      refine Submodule.span_mono ?_ hv
      rw [← tangentConeAt_inter_nhds (s := fibre M x.1.2)
        ((hOo.preimage (Continuous.prodMk_left x.1.2)).mem_nhds hxO)]
      exact tangentConeAt_mono fun b hb ↦ hO _ hb.2 hb.1
    obtain ⟨y, hy, hyv⟩ := (h i).lift x ((hR' i x hxQ hi).1 hx) hxQ v hv'
    exact ⟨y, Submodule.span_mono (tangentConeAt_mono
      (show fibreOver (R' i) x.1.2 ⊆ fibreOver R x.1.2 from fun b hb ↦
        (hR' i ((b.1, x.1.2), b.2) hxQ ((h i).mem _ hb hxQ)).2 hb)) hy, hyv⟩
  isClosed x hx hxM := by
    have hxQ : x.1.2 ∈ Q := (hQ.preimage (continuous_snd.comp continuous_fst)).closure_subset
      (closure_mono inter_subset_right hx)
    obtain ⟨i, hi⟩ := (hM _).1 hxM
    obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1 (hopen i _ hi)
    refine (hR' i x hxQ hi).2 ((h i).isClosed x (closure_mono ?_
      ((hOo.preimage continuous_fst).inter_closure ⟨hxO, hx⟩)) hi)
    rintro z ⟨hzO, hz, hzQ⟩
    exact ⟨(hR' i z hzQ (hO _ hzO (hR z hz hzQ))).1 hz, hzQ⟩
  bounded := by
    refine (Bornology.isBounded_iUnion.2 fun i ↦ (h i).bounded).subset ?_
    rintro _ ⟨z, ⟨hz, hzQ⟩, rfl⟩
    obtain ⟨i, hi⟩ := (hM _).1 (hR z hz hzQ)
    exact mem_iUnion.2 ⟨i, z, ⟨(hR' i z hzQ hi).1 hz, hzQ⟩, rfl⟩

/-- A linear map which keeps a member carries its tangent pairs to tangent pairs. -/
theorem mem_overTangent_of_mapsTo {n l r : ℕ} {R : Set (Point n l × (Fin r → ℝ))}
    {x x' : Point n l × (Fin r → ℝ)} (hs : x'.1.2 = x.1.2)
    (Φ : Ambient n × (Fin r → ℝ) →L[ℝ] Ambient n × (Fin r → ℝ))
    (hΦ : MapsTo Φ (fibreOver R x.1.2) (fibreOver R x.1.2))
    (hx : Φ (x.1.1, x.2) = (x'.1.1, x'.2)) {y : Ambient n × (Fin r → ℝ)}
    (hy : y ∈ overTangent R x) : Φ y ∈ overTangent R x' := by
  have hle : overTangent R x ≤ (overTangent R x').comap Φ.toLinearMap := by
    refine Submodule.span_le.2 fun w hw ↦ Submodule.subset_span ?_
    rw [hs, ← hx]
    exact mapsTo_tangentConeAt Φ hΦ _ hw
  exact hle hy

variable {n k m M N r : ℕ} {K : Fin n → ℕ} {a : SimplexCategory} {X : ConfigShape n (k + 1)}
  {σ : StructuredFamily
    (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a}
  {ω : Point n a.len → X.Frame (Fin.last k).succ → Walls n}
  {Q : Set (Canon.TopologicalSimplex a.len)}
  {ι : Fin (k + 1) → Point n a.len → (Fin M → ℝ) → (Fin r → ℝ)}
  {h : Fin (k + 1) → Point n a.len × (Fin r → ℝ) →
    (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin r → ℝ)}
  {hM : k ≤ M} {hr : k ≤ r}

/-- The clauses of a part of the identification in the coordinates of the reading. -/
theorem family_pad (hQc : IsClosed Q) (β : Fin m) (j : Fin (k + 1))
    (hr₀ : ∃ r₀ ≤ r,
      (∀ z ∈ identifiedReps σ ω β k, z.1.2 ∈ Q → ∀ w ∈ z.2.walls j, ∀ p, r₀ ≤ p →
        w.2.1 (linkCoord (k + 1) k p) = 0 ∧ w.2.2 (linkCoord (k + 1) k p) = 0) ∧
      IsFamilyOverOn (n - k) (k - j) (classDouble σ β k) (offsetPairs σ ω β j r₀) Q ∧
      ∀ x ∈ offsetPairs σ ω β j r₀, x.1.2 ∈ Q → ∀ v : Excision.ConfigValue (pointShape n k),
        ∀ u : X.Frame (Fin.last k).succ, (x.1, (v, u)) ∈ liftStrata σ β →
          Excision.codim v = k → ∀ e U V,
            ((e, U), (linkEmb (k + 1) k (extendZero r₀ x.2), V)) ∈
                ω ((collarMove k x.1.1.1, x.1.1.2), x.1.2) u j →
              (boxComb (k + 1) v.2 U.2, fun q : Fin r₀ ↦ linkBack k V q) ∈
                overTangent (offsetPairs σ ω β j r₀) x) :
    IsFamilyOverOn (n - k) (k - j) (classDouble σ β k) (offsetPairs σ ω β j r) Q ∧
      ∀ x ∈ offsetPairs σ ω β j r, x.1.2 ∈ Q → ∀ v : Excision.ConfigValue (pointShape n k),
        ∀ u : X.Frame (Fin.last k).succ, (x.1, (v, u)) ∈ liftStrata σ β →
          Excision.codim v = k → ∀ e U V,
            ((e, U), (linkEmb (k + 1) k (extendZero r x.2), V)) ∈
                ω ((collarMove k x.1.1.1, x.1.1.2), x.1.2) u j →
              (boxComb (k + 1) v.2 U.2, fun q : Fin r ↦ linkBack k V q) ∈
                overTangent (offsetPairs σ ω β j r) x := by
  obtain ⟨r₀, hle, hsupp, hfam, htan⟩ := hr₀
  have hpairs : ∀ x : Point n a.len × (Fin r → ℝ), x.1.2 ∈ Q →
      (x ∈ offsetPairs σ ω β j r ↔ ∃ y, Reduction.pad r₀ r y = x.2 ∧
        (x.1, y) ∈ offsetPairs σ ω β j r₀) := fun x hx ↦ by
    constructor
    · rintro ⟨hd, z, hz, h₁, e, hw⟩
      obtain ⟨y, hy, hy'⟩ := exists_pad_eq hle (v := x.2) fun p hp ↦ by
        have h0 := (hsupp z hz ((congrArg Prod.snd h₁ :).symm ▸ hx) _ hw p hp).1
        dsimp only at h0
        rw [linkEmb_apply_linkCoord (Nat.le_add_right k 1)] at h0
        simp only [fold] at h0
        split_ifs at h0
        exacts [abs_eq_zero.1 h0, h0]
      exact ⟨y, hy, hd, z, hz, h₁, e, hy' ▸ hw⟩
    · rintro ⟨y, hy, hd, z, hz, h₁, e, hw⟩
      refine ⟨hd, z, hz, h₁, e, ?_⟩
      rwa [← hy, Reduction.extendZero_pad hle]
  have hback : ∀ y, Reduction.pad r r₀ (Reduction.pad r₀ r y) = y := fun y ↦
    funext fun p ↦ by simp [Reduction.pad, p.2, p.2.trans_le hle]
  refine ⟨hfam.of_leftInverse hQc (Reduction.pad r₀ r) (Reduction.pad r r₀) hback hpairs,
    fun x hx hxQ v u hv hc e U V hw ↦ ?_⟩
  obtain ⟨y, hy, hmem⟩ := (hpairs x hxQ).1 hx
  rw [← hy, Reduction.extendZero_pad hle] at hw
  have hV : ∀ p, r₀ ≤ p → linkBack k V p = 0 := fun p hp ↦
    (hsupp ((((collarMove k x.1.1.1, x.1.1.2), x.1.2) : Point n a.len),
      ⟨u, moveFrame k v.2, ω ((collarMove k x.1.1.1, x.1.1.2), x.1.2) u⟩)
      ⟨(((collarMove k x.1.1.1, x.1.1.2), x.1.2), (moveFrame k v.2, u)),
        ⟨_, hv, hc, rfl, rfl⟩, rfl⟩ hxQ _ hw p hp).2
  have hpad : (fun q : Fin r ↦ linkBack k V q) =
      Reduction.pad r₀ r fun q : Fin r₀ ↦ linkBack k V q := funext fun p ↦ by
    by_cases hp : (p : ℕ) < r₀
    · simp [Reduction.pad, hp]
    · simp [Reduction.pad, hp, hV p (not_lt.1 hp)]
  rw [hpad, show x = (x.1, Reduction.pad r₀ r y) from Prod.ext rfl hy.symm]
  exact mem_overTangent_of_leftInverse _ _ hback hpairs (x := (x.1, y)) hxQ
    (htan (x.1, y) hmem hxQ v u hv hc e U V hw)

variable (H : IsPointReading σ ω Q ι h hM hr) (hω : IsIdentificationOn σ ω Q) (hk : k < n)
  (hσ : IsClassConfig σ) (hX : IsLinkData X)
include H hω hk hσ hX

/-- **The images are the pairs of the offsets.** -/
theorem IsPointReading.mem_offsetImages_iff (j : Fin (k + 1)) {β : Fin m}
    {x : Point n a.len × (Fin r → ℝ)} (hQ : x.1.2 ∈ Q) (hx : x.1 ∈ classDouble σ β k) :
    x ∈ offsetImages σ univ ι j ↔ x ∈ offsetPairs σ ω β j r := by
  have hd : x.1 ∈ doubleOn σ Q := ⟨hQ, β, hx⟩
  obtain ⟨v, u, hl⟩ := exists_isLiftOver hσ hd
  obtain ⟨β', hx', -, hz, -⟩ := hl.exists_part hk hσ
  obtain rfl : β' = β := eq_of_mem_classDouble hx' hx
  constructor
  · rintro ⟨-, e, he, hxe⟩
    obtain ⟨e₀, h₀, -, rep, hrep⟩ := exists_fold_eq_extendZero hk hσ hl he
    obtain ⟨pt, V, hw⟩ := hω.exists_pointWall hl hQ hrep (Submodule.zero_mem _)
    have hW := hω.isWalls_pointWalls hl hQ
    have hV : linkEmb (k + 1) k V = 0 := by
      have h' := hW.smul_mem j _ _ _ _ 0 hw
      rw [smul_zero, zero_smul] at h'
      exact congrArg Prod.snd (hW.unique j _ hw _ h' rfl)
    refine ⟨hx, (((collarMove k (fold 1 x.1.1.1), x.1.1.2), x.1.2),
      ⟨u, moveFrame k v.2, pointWalls ω x.1 u⟩),
      ⟨(((collarMove k (fold 1 x.1.1.1), x.1.1.2), x.1.2), (moveFrame k v.2, u)),
        ⟨_, hz, hl.1, rfl, rfl⟩, rfl⟩, rfl,
      extendZero M e₀, ?_⟩
    convert hw using 3
    · refine Eq.trans ?_ (H.bound j x.1 v u hl hQ _ hw).1
      rw [linkLift_apply]
      congr 1
      rw [hxe, (H.offset j x.1 hd).2.apply_eq hk hX hσ hω hl hQ he (h₀ ▸ hw)]
      funext p
      have hnn := fun hp ↦ (hω.pointWall_support hl hQ hw).2.2.2 p hp
      unfold Excision.fold HigherBord.extendZero signVector
      by_cases hp : p < k - (j : ℕ)
      · rw [if_pos hp]
        split_ifs <;> simp [linkRead, abs_of_nonneg (hnn hp)]
      · simp [hp]
    · exact hV.symm
  · rintro ⟨-, _, ⟨z, ⟨zS, hzS, hc, h₁, h₂⟩, rfl⟩, hz₁, e', hw⟩
    have hx₀ : zS.1 = foldOne x.1 := hσ.fst_eq_of_move_eq hk hzS hz (h₁.symm.trans hz₁)
    have hl' : IsLiftOver σ x.1 zS.2.1 zS.2.2 := ⟨hc, β', hx₀ ▸ hzS⟩
    dsimp only at hz₁ hw
    rw [hz₁, show z.2.2 = zS.2.2 from congrArg Prod.snd h₂] at hw
    change _ ∈ pointWalls ω x.1 zS.2.2 j at hw
    obtain ⟨rep, hrep, -⟩ := ((hω.isWalls_pointWalls hl' hQ).domain j e' 0).1 ⟨_, hw⟩
    have hu := hl'.pointClasses_eq hk hσ
    obtain ⟨e₀, rfl, he₀, -⟩ := exists_eq_extendZero_of_link hu (H.links x.1 hd) hX hM hrep
    have hι := H.offset_eq hω hk hσ hl' hQ hrep hw
    have hfix : ι j x.1 e₀ = fun p : Fin r ↦ if (p : ℕ) < k - (j : ℕ) then |x.2 p| else x.2 p := by
      rw [hι, fold_extendZero]
      funext p
      simp [linkRead, linkBack, linkEmb_apply_linkCoord k.le_succ, HigherBord.extendZero]
    refine ⟨⟨trivial, β', hx⟩, ?_⟩
    obtain ⟨e, he, hex⟩ : ∃ e ∈ pointLink σ j M x.1, ι j x.1 e = x.2 := by
      refine induction_sign (P := fun y ↦ ∃ e ∈ pointLink σ j M x.1, ι j x.1 e = y) ?_
        ⟨e₀, he₀, rfl⟩ (c := k - (j : ℕ)) ?_
      · rintro _ ⟨e, he, rfl⟩ p hp
        obtain ⟨i, hji, hi⟩ := exists_radialCoord_eq hp
        refine ⟨_, flip_mem_pointLink hu hM hji he, ((H.offset j x.1 hd).2.2.1 i hji e).trans ?_⟩
        rw [linkStrataCoords_flip, show radialIndex hr i = p from Fin.ext hi]
      · rw [hfix, fold_extendZero, fold_extendZero]
        congr 1
        funext p
        split_ifs <;> simp
    exact ⟨e, he, hex.symm⟩

variable (hQc : IsClosed Q)
  (hr₀ : ∀ (β : Fin m) (j : Fin (k + 1)), ∃ r₀ ≤ r,
    (∀ z ∈ identifiedReps σ ω β k, z.1.2 ∈ Q → ∀ w ∈ z.2.walls j, ∀ p, r₀ ≤ p →
      w.2.1 (linkCoord (k + 1) k p) = 0 ∧ w.2.2 (linkCoord (k + 1) k p) = 0) ∧
    IsFamilyOverOn (n - k) (k - j) (classDouble σ β k) (offsetPairs σ ω β j r₀) Q ∧
    ∀ x ∈ offsetPairs σ ω β j r₀, x.1.2 ∈ Q → ∀ v : Excision.ConfigValue (pointShape n k),
      ∀ u : X.Frame (Fin.last k).succ, (x.1, (v, u)) ∈ liftStrata σ β →
        Excision.codim v = k → ∀ e U V,
          ((e, U), (linkEmb (k + 1) k (extendZero r₀ x.2), V)) ∈
              ω ((collarMove k x.1.1.1, x.1.1.2), x.1.2) u j →
            (boxComb (k + 1) v.2 U.2, fun q : Fin r₀ ↦ linkBack k V q) ∈
              overTangent (offsetPairs σ ω β j r₀) x)
include hQc hr₀

/-- **The images form families** over the doubles. -/
theorem IsPointReading.family (j : Fin (k + 1)) :
    IsFamilyOverOn (n - k) (k - (j : ℕ)) (doubleOn σ univ) (offsetImages σ univ ι j) Q :=
  IsFamilyOverOn.of_parts hQc (M' := fun β ↦ classDouble σ β k)
    (R' := fun β ↦ offsetPairs σ ω β j r)
    (fun β ↦ (family_pad hQc β j (hr₀ β j)).1)
    (fun _ ↦ ⟨fun hw ↦ hw.2, fun hw ↦ ⟨trivial, hw⟩⟩)
    (fun _ _ hw ↦ (eventually_mem_classDouble_iff hw).mono fun _ h ↦ h.2)
    (fun _ hx _ ↦ hx.1)
    fun _ _ hxQ hx ↦ H.mem_offsetImages_iff hω hk hσ hX j hxQ hx

/-- At a folded point and a point of the orthant the lifts are tangent. -/
theorem IsPointReading.lift_mem_overTangent_of_nonneg {x : Point n a.len}
    (hd : x ∈ doubleOn σ Q) (hf : foldOne x = x) {j : Fin (k + 1)} {e : Fin M → ℝ}
    (he : e ∈ pointLink σ j M x)
    (hpos : ∀ i₁ : Fin k, j ≤ i₁.castSucc → 0 ≤ (linkStrataCoords hM).radial i₁ e)
    {t : Ambient n} (ht : t ∈ verticalTangent (doubleOn σ Q) x) :
    (t, h j (x, ι j x e) (projLinear n N t)) ∈
      overTangent (offsetImages σ Q ι j) (x, ι j x e) := by
  obtain ⟨v, u, hl⟩ := exists_isLiftOver hσ hd
  have hu := hl.pointClasses_eq hk hσ
  obtain ⟨β, hxβ, -, hz, -⟩ := hl.exists_part hk hσ
  obtain ⟨b, hb, rfl⟩ := hl.exists_boxComb_eq hk hσ hd.1 hf ht
  obtain ⟨rep, hrep⟩ := exists_link_of_nonneg hu hM he hpos
  obtain ⟨pt, V, hw⟩ := hω.exists_pointWall hl hd.1 hrep (hX.exists_mem_span hrep b hb)
  have hlift := H.lift j x v u hl hd.1 e b _ hw
  rw [hf] at hlift hz
  rw [hlift]
  have hpairs : ((x, ι j x e) : Point n a.len × (Fin r → ℝ)) ∈ offsetPairs σ ω β j r :=
    (H.mem_offsetImages_iff hω hk hσ hX j (x := (x, ι j x e)) hd.1 hxβ).1
      ⟨⟨trivial, hd.2⟩, e, he, rfl⟩
  have hι : linkEmb (k + 1) k (extendZero r (ι j x e)) = linkEmb (k + 1) k pt := by
    rw [H.offset_eq hω hk hσ hl hd.1 hrep hw, ← linkLift_apply]
    exact (H.bound j x v u hl hd.1 _ hw).1
  have hwall : ((extendZero M e, ((0 : ℕ → ℝ), b)),
      (linkEmb (k + 1) k (extendZero r (ι j x e)), linkEmb (k + 1) k V)) ∈
      ω ((collarMove k x.1.1, x.1.2), x.2) u j := by
    rw [hι]
    have hfx : fold 1 x.1.1 = x.1.1 := congrArg (fun z : Point n a.len ↦ z.1.1) hf
    simpa only [pointWalls, hfx] using hw
  have htan := (family_pad hQc β j (hr₀ β j)).2 _ hpairs hd.1 v u hz hl.1 _ _ _ hwall
  refine Submodule.span_mono (tangentConeAt_mono ?_) htan
  rintro y hy
  exact ⟨⟨hd.1, β, hy.1⟩,
    ((H.mem_offsetImages_iff hω hk hσ hX j (x := ((y.1, x.2), y.2)) hd.1 hy.1).2 hy).2⟩

/-- At a folded point the lifts are tangent. -/
theorem IsPointReading.lift_mem_overTangent_of_folded {x : Point n a.len}
    (hd : x ∈ doubleOn σ Q) (hf : foldOne x = x) {j : Fin (k + 1)} {e : Fin M → ℝ}
    (he : e ∈ pointLink σ j M x) {t : Ambient n} (ht : t ∈ verticalTangent (doubleOn σ Q) x) :
    (t, h j (x, ι j x e) (projLinear n N t)) ∈
      overTangent (offsetImages σ Q ι j) (x, ι j x e) := by
  obtain ⟨v, u, hl⟩ := exists_isLiftOver hσ hd
  refine pointLink_induction (hl.pointClasses_eq hk hσ) hM
    (P := fun y ↦ (t, h j (x, ι j x y) (projLinear n N t)) ∈
      overTangent (offsetImages σ Q ι j) (x, ι j x y)) (fun y hy hP i hji ↦ ?_)
    (fun y hy hpos ↦ H.lift_mem_overTangent_of_nonneg hω hk hσ hX hQc hr₀ hd hf hy hpos ht) he
  set F := (linkStrataCoords hr).flip i
  have hmap : MapsTo ((ContinuousLinearMap.id ℝ (Ambient n)).prodMap F)
      (fibreOver (offsetImages σ Q ι j) x.2) (fibreOver (offsetImages σ Q ι j) x.2) := by
    rintro ⟨w, q⟩ ⟨hw, e', he', hq⟩
    obtain ⟨v', u', hl'⟩ := exists_isLiftOver hσ hw
    refine ⟨hw, _, flip_mem_pointLink (hl'.pointClasses_eq hk hσ) hM hji he', ?_⟩
    show F q = ι j ((w, x.2) : Point n a.len) _
    rw [(H.offset j ((w, x.2) : Point n a.len) hw).2.2.1 i hji]
    exact congrArg F hq
  rw [(H.offset j x hd).2.2.1 i hji, H.lift_flip i j hji x hd y hy]
  exact mem_overTangent_of_mapsTo (x := (x, ι j x y)) (x' := (x, F (ι j x y))) rfl
    ((ContinuousLinearMap.id ℝ (Ambient n)).prodMap F) hmap rfl hP

/-- **The lifts are tangent.** -/
theorem IsPointReading.lift_mem_overTangent (j : Fin (k + 1)) :
    ∀ y ∈ offsetImages σ Q ι j, ∀ w ∈ verticalTangent (doubleOn σ Q) y.1,
      (w, h j y (projLinear n N w)) ∈ overTangent (offsetImages σ Q ι j) y := by
  rintro ⟨x, q⟩ ⟨hd, e, he, hq⟩ w hw
  obtain rfl : q = ι j x e := hq
  rcases le_or_gt 0 (x.1.1 0) with hx | hx
  · exact H.lift_mem_overTangent_of_folded hω hk hσ hX hQc hr₀ hd (foldOne_of_nonneg hx) he hw
  obtain ⟨v, u, hl⟩ := exists_isLiftOver hσ hd
  have hl' := isLiftOver_foldOne.2 hl
  have hd' : foldOne x ∈ doubleOn σ Q := hl'.mem_doubleOn hk hσ hd.1
  have he' : e ∈ pointLink σ j M (foldOne x) := by
    rw [hl'.mem_pointLink_iff hk hσ]
    exact (hl.mem_pointLink_iff hk hσ).1 he
  rw [verticalTangent_doubleOn_of_neg hk hσ hx] at hw
  obtain ⟨t, ht, rfl⟩ := hw
  have hin := H.lift_mem_overTangent_of_folded hω hk hσ hX hQc hr₀ hd' (foldOne_foldOne x) he' ht
  have hι : ι j (foldOne x) e = ι j x e := (congrFun (H.offset j x hd).1 e).symm
  rw [hι] at hin
  have hmap : MapsTo ((headFlip n).prodMap (ContinuousLinearMap.id ℝ (Fin r → ℝ)))
      (fibreOver (offsetImages σ Q ι j) x.2) (fibreOver (offsetImages σ Q ι j) x.2) := by
    rintro ⟨p, q⟩ ⟨⟨hp, β, hβ⟩, e', hee, hq⟩
    have hp' : ((headFlip n p, x.2) : Point n a.len) ∈ doubleOn σ Q :=
      ⟨hp, β, headFlip_mem_classDouble hk hσ (x := (p, x.2)) hβ⟩
    have hsame : foldOne ((headFlip n p, x.2) : Point n a.len) = foldOne (p, x.2) := by
      refine Prod.ext (Prod.ext (funext fun q ↦ ?_) ?_) rfl
      · simp only [foldOne, fold, headFlip_apply]
        by_cases h0 : q = 0
        · subst h0
          simp
        · simp [h0]
      · rw [headFlip_apply]
        rfl
    have hcls : pointClasses σ ((headFlip n p, x.2) : Point n a.len) =
        pointClasses σ ((p, x.2) : Point n a.len) := by
      unfold pointClasses
      rw [hsame]
    obtain ⟨b, hb, hb'⟩ := hee
    refine ⟨hp', e', ⟨b, hcls.symm ▸ hb, hb'⟩, ?_⟩
    · show q = ι j ((headFlip n p, x.2) : Point n a.len) e'
      rw [(H.offset j _ hp').1, hsame, ← (H.offset j _ ⟨hp, β, hβ⟩).1]
      exact hq
  have hhead : headFlip n (foldOne x).1 = x.1 := by
    rw [foldOne_of_neg hx, headFlip_headFlip]
  convert mem_overTangent_of_mapsTo (x := (foldOne x, ι j x e)) (x' := (x, ι j x e)) rfl
    ((headFlip n).prodMap (ContinuousLinearMap.id ℝ (Fin r → ℝ))) hmap (Prod.ext hhead rfl) hin
    using 1
  refine Prod.ext rfl ?_
  show h j (x, ι j x e) _ = h j (foldOne x, ι j x e) _
  rw [H.lift_fold j (x, ι j x e) ⟨hd, e, he, rfl⟩]
  congr 1
  refine Prod.ext (funext fun p ↦ ?_) ?_
  · by_cases hp : (p : ℕ) = 0 <;> simp [projLinear, headFlip_apply, hp, hx]
  · simp [projLinear, headFlip_apply]

end CobordismSingularities.Collar
