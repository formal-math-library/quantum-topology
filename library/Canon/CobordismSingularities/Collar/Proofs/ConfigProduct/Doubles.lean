import Canon.CobordismSingularities.Collar.Proofs.ConfigProduct.Points
import Canon.CobordismSingularities.Collar.Proofs.ConfigProduct.SumFamily

/-!
# The doubles of products of configurations with a link

For each codimension the product of a part has a double: the moved wall, or the sum of the moved
double and the double of the link.  These are families of bordisms cut by the intervals of the
configuration, tangent to the sums of moved tangent vectors of the factors, and the points of the
product are the doubles with stand-ins.

## Main definitions

* `CobordismSingularities.Collar.sumDouble x σ β j`, `wallDouble σ β`: the doubles.

## Main results

* `CobordismSingularities.Collar.isBordismFamilyOfDim_sumDouble`,
  `isBordismFamilyOfDim_wallDouble`: they are families of bordisms.
* `CobordismSingularities.Collar.mem_productPart_iff_double`: the points by doubles.
-/

open Set Canon.Bordism HigherBord
open CobordismSingularities.Excision

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k : ℕ} {X Y : SingularityShape n (k + 1)} {m : ℕ} {K : Fin n → ℕ}
  {a : SimplexCategory}

/-- The point of the double of the point datum below a point of a double of a product. -/
def doubleBack (k : ℕ) (q : Point n a.len) : Point n a.len :=
  ((collarBack k q.1.1, q.1.2), q.2)

/-- The double of the stratum `j` of a product: the moved double plus the double of the link. -/
def sumDouble (x : X.Label (Fin.last k).succ)
    (σ : StructuredFamily (fieldStructure (configType Y)) m K a) (β : Fin m) (j : Fin (k + 1)) :
    Set (Point n a.len) :=
  {q | fold (k - (j : ℕ)) (linkBack k q.1.1) ∈ linkPositions x j ∧
    doubleBack k q ∈ doublePart σ β k}

/-- The double of the stratum of greatest codimension of a product: the moved wall. -/
def wallDouble (k : ℕ) {Y : SingularityShape n (k + 1)}
    (σ : StructuredFamily (fieldStructure (configType Y)) m K a) (β : Fin m) :
    Set (Point n a.len) :=
  {q | linkBack k q.1.1 = 0 ∧ doubleBack k q ∈ doublePart σ β (k + 1)}

variable {x : X.Label (Fin.last k).succ}
  {σ : StructuredFamily (fieldStructure (configType Y)) m K a} {β : Fin m} {j : Fin (k + 1)}

/-- **The points of a product are its doubles with stand-ins.** -/
theorem mem_productPart_iff_double (hn : k < n) (hx : X.IsLink (Fin.last k) x)
    (h : IsConfigPart σ β) {p : Point n a.len} :
    p ∈ productPart x σ β ↔
      (IsStandIn n (k + 1) p.1.1 ∧ dropPoint p ∈ wallDouble k σ β) ∨
      ∃ j : Fin (k + 1), IsStandIn n j p.1.1 ∧ dropPoint p ∈ sumDouble x σ β j :=
  mem_productPart_iff hn hx h

/-- The doubles that are moved use only the coordinates of the stratum `k`. -/
theorem doublePart_eq_zero_of_notMem_range (h : IsConfigPart σ β) {i : ℕ} (hi : k ≤ i)
    (hi' : i ≤ k + 1) {p : Point n a.len} (hp : p ∈ doublePart σ β i) {q : ℕ}
    (hq : q ∉ range (bulkCoord k)) : p.1.1 q = 0 := by
  refine h.doublePart_support hp fun h' ↦ hq ?_
  rw [range_bulkCoord]
  rcases h' with h' | ⟨h', hd⟩
  · exact Or.inl (by omega)
  · exact Or.inr ⟨h', (pow_dvd_pow 2 hi).trans hd⟩

/-- The double of a stratum of a product is the sum of the moved double and a double of the
link. -/
theorem sumDouble_eq_sumFamily (h : IsConfigPart σ β) {r : ℕ} {P : PBordSimplex r (k - j) 0 ![] 0}
    (hP : {e | fold (k - (j : ℕ)) e ∈ linkPositions x j} = (fun b ↦ extendZero r b.1) '' P.M) :
    sumDouble x σ β j = sumFamily (wallCoord k) (bulkCoord k) (linkCoord (k + 1) k)
      (doublePart σ β k) (Prod.fst '' P.M) := by
  ext q
  constructor
  · rintro ⟨he, hd⟩
    obtain ⟨b, hb, hbe⟩ := hP.subset he
    refine ⟨doubleBack k q, hd, b.1, mem_image_of_mem _ hb, ?_, rfl, rfl⟩
    rw [show extendZero r b.1 = _ from hbe]
    exact (collarMove_collarBack_add q.1.1).symm
  · rintro ⟨w, hw, _, ⟨b, hb, rfl⟩, hq, ht, hs⟩
    have hsupp : ∀ p ∉ stratumCoords (k + 1) k, w.1.1 p = 0 :=
      fun p hp ↦ h.doublePart_support hw hp
    have hlink : linkBack k q.1.1 = extendZero r b.1 := by
      rw [hq]
      exact linkBack_collarMove_add w.1.1 (extendZero r b.1)
    have hback : doubleBack k q = w := by
      refine Prod.ext (Prod.ext ?_ ht) hs
      show collarBack k q.1.1 = w.1.1
      rw [hq]
      exact collarBack_collarMove_add hsupp (extendZero r b.1)
    exact ⟨hP.symm.subset ⟨b, hb, hlink.symm⟩, hback.symm ▸ hw⟩

/-- The double of the greatest codimension of a product is the moved wall. -/
theorem wallDouble_eq_image (h : IsConfigPart σ β) :
    wallDouble k σ β =
      (fun p : Point n a.len ↦ ((push (wallCoord k) (p.1.1 ∘ bulkCoord k), p.1.2), p.2)) ''
        doublePart σ β (k + 1) := by
  have hzero : linkEmb (k + 1) k 0 = 0 := push_zero (linkCoord_injective k.le_succ)
  ext q
  constructor
  · rintro ⟨h0, hd⟩
    refine ⟨doubleBack k q, hd, Prod.ext (Prod.ext ?_ rfl) rfl⟩
    have := collarMove_collarBack_add (k := k) q.1.1
    rwa [h0, hzero, add_zero] at this
  · rintro ⟨w, hw, rfl⟩
    have hsupp : ∀ p ∉ stratumCoords (k + 1) k, w.1.1 p = 0 := fun p hp ↦
      doublePart_eq_zero_of_notMem_range h k.le_succ le_rfl hw (range_bulkCoord k ▸ hp)
    refine ⟨?_, ?_⟩
    · have := linkBack_collarMove_add (k := k) w.1.1 0
      rwa [hzero, add_zero] at this
    · have hback : collarBack k (collarMove k w.1.1) = w.1.1 := collarBack_collarMove hsupp
      show ((collarBack k (collarMove k w.1.1), w.1.2), w.2) ∈ doublePart σ β (k + 1)
      rwa [hback]

/-- **The doubles of a product are families of bordisms.** -/
theorem isBordismFamilyOfDim_sumDouble (hn : k < n) (hx : X.IsLink (Fin.last k) x)
    (h : IsConfigPart σ β) (j : Fin (k + 1)) :
    IsBordismFamilyOfDim (n - j) σ.family.intervals (sumDouble x σ β j) := by
  obtain ⟨r, P, hPc, hP, -⟩ := exists_linkDouble hx hn j
  rw [sumDouble_eq_sumFamily h hP, show n - (j : ℕ) = n - k + (k - j) by
    have := Nat.lt_succ_iff.1 j.isLt
    omega]
  exact isBordismFamilyOfDim_sumFamily (h.isBordismFamilyOfDim_doublePart hn.le)
    (wallCoord_injective k) (bulkCoord_injective k) (linkCoord_injective k.le_succ)
    (disjoint_range_wallCoord k)
    (fun _ hp _ hq ↦ doublePart_eq_zero_of_notMem_range h le_rfl k.le_succ hp hq) P hPc

/-- The moved wall is a family of bordisms. -/
theorem isBordismFamilyOfDim_wallDouble (hn : k < n) (h : IsConfigPart σ β) :
    IsBordismFamilyOfDim (n - (k + 1)) σ.family.intervals (wallDouble k σ β) := by
  rw [wallDouble_eq_image h]
  exact isBordismFamilyOfDim_image_push (wallCoord_injective k)
    (linkCoord_injective k.le_succ) (h.isBordismFamilyOfDim_doublePart hn)
    (bulkCoord_injective k) (disjoint_range_wallCoord k)
    fun _ hp _ hq ↦ doublePart_eq_zero_of_notMem_range h k.le_succ le_rfl hp hq

/-- The moved tangent vectors of the wall are tangent to the moved wall. -/
theorem mem_verticalTangent_wallDouble (h : IsConfigPart σ β) {q : Point n a.len}
    (hq : q ∈ wallDouble k σ β) {e : Ambient n}
    (he : e ∈ verticalTangent (doublePart σ β (k + 1)) (doubleBack k q)) :
    (collarMove k e.1, e.2) ∈ verticalTangent (wallDouble k σ β) q := by
  have hzero : linkEmb (k + 1) k 0 = 0 := push_zero (linkCoord_injective k.le_succ)
  have hq' : ((push (wallCoord k) ((doubleBack k q).1.1 ∘ bulkCoord k), q.1.2), q.2) = q := by
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    have := collarMove_collarBack_add (k := k) q.1.1
    rwa [hq.1, hzero, add_zero] at this
  have := mem_verticalTangent_image_push (κ := bulkCoord k) (wallCoord_injective k)
    (linkCoord_injective k.le_succ) he
  rwa [← wallDouble_eq_image h, show ((push (wallCoord k) ((doubleBack k q).1.1 ∘ bulkCoord k),
    (doubleBack k q).1.2), (doubleBack k q).2) = q from hq'] at this

/-- The sums of moved tangent vectors of the double and tangent vectors of the double of the link
are tangent to the double of the product. -/
theorem mem_verticalTangent_sumDouble (h : IsConfigPart σ β) {r : ℕ}
    {P : PBordSimplex r (k - j) 0 ![] 0}
    (hP : {e | fold (k - (j : ℕ)) e ∈ linkPositions x j} = (fun b ↦ extendZero r b.1) '' P.M)
    {q : Point n a.len} (hq : q ∈ sumDouble x σ β j) {e : Ambient n}
    (he : e ∈ verticalTangent (doublePart σ β k) (doubleBack k q)) {b : Total r 0 0} (hb : b ∈ P.M)
    (hbq : extendZero r b.1 = linkBack k q.1.1) {vE : (Fin r → ℝ) × (Fin 0 → ℝ)}
    (hv : vE ∈ verticalSpace P.M b) :
    (collarMove k e.1 + linkEmb (k + 1) k (extendZero r vE.1), e.2) ∈
      verticalTangent (sumDouble x σ β j) q := by
  rw [sumDouble_eq_sumFamily h hP]
  have hpos : q.1.1 = push (wallCoord k) ((doubleBack k q).1.1 ∘ bulkCoord k) +
      push (linkCoord (k + 1) k) (extendZero r b.1) := by
    rw [← linkEmb_eq_push, hbq]
    exact (collarMove_collarBack_add q.1.1).symm
  exact mem_verticalTangent_sumFamily (M := doublePart σ β k) (P := P) (κ := bulkCoord k)
    (ι := wallCoord k) (L := linkCoord (k + 1) k) (wallCoord_injective k)
    (linkCoord_injective k.le_succ) (w := doubleBack k q) hq.2 hb hpos rfl rfl he hv

end CobordismSingularities.Collar
