/-
The edges of a double complex with exact columns or rows.
-/
import Canon.Lemmas.ComparisonTheorems.DeligneWeights.Triangular
import Canon.Lemmas.FurtherNotions.WeightFiltration.Algebra.QuasiIso

/-!
# The edges of a double complex

A double complex in the first quadrant whose columns are resolutions has the cohomology of the
complex that they resolve, and the same holds for the rows.

## Main definitions

* `ComparisonTheorems.DeligneWeights.sequenceD d`: a complex as a module with an endomorphism.
* `ComparisonTheorems.DeligneWeights.transpose B`: the double complex with the two indices exchanged.

## Main results

* `ComparisonTheorems.DeligneWeights.isQuasiIsoOn_columns`
* `ComparisonTheorems.DeligneWeights.isQuasiIsoOn_rows`
-/

open FurtherNotions.WeightFiltration FurtherNotions.WeightFiltration.DoubleComplex

namespace ComparisonTheorems.DeligneWeights

universe u v v'

variable {k : Type u} [CommRing k]

section

variable {X : ℕ → Type v} [∀ q, AddCommGroup (X q)] [∀ q, Module k (X q)]

/-- The differential of a complex, on the families with one element of each degree. -/
def sequenceD (d : ∀ q, X q →ₗ[k] X (q + 1)) : (∀ q, X q) →ₗ[k] ∀ q, X q where
  toFun x
    | 0 => 0
    | q + 1 => d q (x q)
  map_add' x y := by
    funext q
    cases q <;> simp
  map_smul' c x := by
    funext q
    cases q <;> simp

variable {d : ∀ q, X q →ₗ[k] X (q + 1)}

/-- The differential of a family has no component of degree zero. -/
@[simp] theorem sequenceD_zero (x : ∀ q, X q) : sequenceD d x 0 = 0 := rfl

/-- The component of degree `q + 1` of the differential of a family. -/
@[simp] theorem sequenceD_succ (x : ∀ q, X q) (q : ℕ) : sequenceD d x (q + 1) = d q (x q) := rfl

/-- A family is closed if and only if all its members are. -/
theorem sequenceD_eq_zero {x : ∀ q, X q} : sequenceD d x = 0 ↔ ∀ q, d q (x q) = 0 :=
  ⟨fun h q => congrFun h (q + 1), fun h => funext fun q => by cases q <;> simp [h]⟩

/-- The differential of the families has square zero. -/
theorem sequenceD_sequenceD (hd : ∀ q x, d (q + 1) (d q x) = 0) (x : ∀ q, X q) :
    sequenceD d (sequenceD d x) = 0 := by
  funext q
  rcases q with _ | _ | q <;> simp [hd]

end

section

variable (B : DoubleComplex.{u, v} k) {G : ℕ → Type v'} [∀ q, AddCommGroup (G q)]
  [∀ q, Module k (G q)] {e : ∀ q, G q →ₗ[k] G (q + 1)}

/-- The families in the first row, as families in the double complex. -/
def firstRow : (∀ p, B.X p 0) →ₗ[k] B.Total :=
  LinearMap.piMap fun p => LinearMap.single k (B.X p) 0

variable {B}

/-- The first row of the double complex contains the family itself. -/
theorem firstRow_zero (z : ∀ p, B.X p 0) (p : ℕ) : firstRow B z p 0 = z p :=
  Pi.single_eq_same 0 (z p)

/-- A family in the first row has no components in the other rows. -/
theorem firstRow_succ (z : ∀ p, B.X p 0) (p q : ℕ) : firstRow B z p (q + 1) = 0 :=
  Pi.single_eq_of_ne (Nat.succ_ne_zero q) (z p)

/-- On the closed families of the first row the total differential is the horizontal one. -/
theorem totalD_firstRow {x : ∀ p, B.X p 0} (hx : ∀ p, B.d p 0 (x p) = 0) :
    firstRow B (sequenceD (fun p => B.δ p 0) x) = B.totalD (firstRow B x) := by
  funext p q
  rcases q with _ | q
  · rw [firstRow_zero]
    rcases p with _ | p
    · simp
    · simp [firstRow_zero]
  · rw [firstRow_succ]
    rcases p with _ | p
    · rcases q with _ | q
      · simp [firstRow_zero, hx 0]
      · simp [firstRow_succ]
    · rcases q with _ | q
      · simp [firstRow_zero, firstRow_succ, hx (p + 1)]
      · simp [firstRow_succ]

/-- The closed families in the first row have the cohomology of the double complex when the columns
are exact in positive degrees. -/
theorem isQuasiIsoOn_firstRow (h : ∀ p q x, B.d p (q + 1) x = 0 → ∃ y, B.d p q y = x) :
    IsQuasiIsoOn (sequenceD fun p => B.δ p 0) B.totalD (firstRow B)
      (Submodule.pi Set.univ fun p => LinearMap.ker (B.d p 0)) ⊤ := by
  have hε p : (-1 : k) ^ p * (-1) ^ p = 1 := by rw [← pow_add, Even.neg_one_pow ⟨p, rfl⟩]
  refine Submodule.pi_top (R := k) (ι := ℕ) (φ := fun p => ∀ q, B.X p q) Set.univ ▸
    isQuasiIsoOn_of_triangular (k := k) (D := sequenceD fun p => B.δ p 0)
      (D' := B.totalD) (f := firstRow B) (d := fun _ _ => 0)
      (d' := fun p x => (-1 : k) ^ p • B.columnD p x) (g := fun p => Pi.single 0)
      (W := fun p => LinearMap.ker (B.d p 0)) (W' := fun _ => ⊤)
      (fun x _ => sequenceD_sequenceD (fun p => B.δ_δ p 0) x) (fun x _ => B.totalD_totalD x)
      (fun x hx => totalD_firstRow hx) (fun x p hx => ?_) (fun x p hx => ?_)
      (fun _ _ _ => rfl) (fun x hx p => ?_) (fun _ _ _ => trivial) (fun _ _ _ => trivial)
      fun p a ha b _ _ hab => ?_
  · rcases p with _ | p
    · rfl
    · rw [sequenceD_succ, hx p p.lt_succ_self, map_zero]
  · rcases p with _ | p
    · rw [totalD_zero, pow_zero, one_smul]
    · rw [totalD_succ, hx p p.lt_succ_self, map_zero, add_zero]
  · rcases p with _ | p
    · exact zero_mem _
    · rw [sequenceD_succ, LinearMap.mem_ker, ← B.δ_d, LinearMap.mem_ker.1 (hx p), map_zero]
  · have ha0 : a = 0 := by
      have := congrFun hab 0
      simpa using this
    subst ha0
    have hb' : (-1 : k) ^ p • B.columnD p b = 0 := hab.symm.trans (Pi.single_zero 0)
    have hb : B.columnD p b = 0 := by
      rw [← one_smul k (B.columnD p b), ← hε p, mul_smul, hb', smul_zero]
    rw [columnD_eq_zero] at hb
    choose w hw using fun q => h p q (b (q + 1)) (hb (q + 1))
    refine ⟨b 0, hb 0, (-1 : k) ^ p • w, trivial, rfl, funext fun q => ?_⟩
    rcases q with _ | q
    · simp
    · simp [hw, smul_smul, hε]

/-- Maps that commute with the differentials give a map of the families. -/
theorem piMap_sequenceD {X : ℕ → Type v} [∀ q, AddCommGroup (X q)] [∀ q, Module k (X q)]
    {d : ∀ q, X q →ₗ[k] X (q + 1)} {ε : ∀ p, G p →ₗ[k] X p}
    (h : ∀ p x, d p (ε p x) = ε (p + 1) (e p x)) (x : ∀ p, G p) :
    LinearMap.piMap ε (sequenceD e x) = sequenceD d (LinearMap.piMap ε x) := by
  funext p
  rcases p with _ | p
  · exact map_zero (ε 0)
  · exact (h p (x p)).symm

/-- Maps to the closed elements of the first row give a map of complexes. -/
theorem totalD_columns {ε : ∀ p, G p →ₗ[k] B.X p 0} (hεd : ∀ p x, B.d p 0 (ε p x) = 0)
    (hεδ : ∀ p x, B.δ p 0 (ε p x) = ε (p + 1) (e p x)) (x : ∀ p, G p) :
    firstRow B (LinearMap.piMap ε (sequenceD e x)) = B.totalD (firstRow B (LinearMap.piMap ε x)) :=
  (congrArg (firstRow B) (piMap_sequenceD hεδ x)).trans (totalD_firstRow fun p => hεd p (x p))

/-- **A double complex with exact columns has the cohomology of its edge**: the complex `G` maps to
the first row, onto the closed elements and with an exact kernel. -/
theorem isQuasiIsoOn_columns (ε : ∀ p, G p →ₗ[k] B.X p 0) (he : ∀ p x, e (p + 1) (e p x) = 0)
    (hεd : ∀ p x, B.d p 0 (ε p x) = 0) (hεδ : ∀ p x, B.δ p 0 (ε p x) = ε (p + 1) (e p x))
    (hε : ∀ p x, B.d p 0 x = 0 → ∃ y, ε p y = x)
    (h : ∀ p q x, B.d p (q + 1) x = 0 → ∃ y, B.d p q y = x)
    (h0 : ∀ x, e 0 x = 0 → ε 0 x = 0 → x = 0)
    (h1 : ∀ p x, e (p + 1) x = 0 → ε (p + 1) x = 0 → ∃ y, ε p y = 0 ∧ e p y = x) :
    IsQuasiIsoOn (sequenceD e) B.totalD (firstRow B ∘ₗ LinearMap.piMap ε)
      (⊤ : Submodule k (∀ p, G p)) (⊤ : Submodule k B.Total) := by
  have hεD := piMap_sequenceD hεδ
  refine (isQuasiIsoOn_firstRow h).comp (isQuasiIsoOn_of_surjective hεD (sequenceD_sequenceD he)
    (fun _ _ => trivial) (fun x hx => ?_) fun x _ hx hεx => ?_) (fun x _ => hεD x)
    (fun x hx => totalD_firstRow fun p => hx p trivial) (fun x _ p _ => hεd p (x p))
    fun _ _ => trivial
  · choose y hy using fun p => hε p (x p) (hx p trivial)
    exact ⟨y, trivial, funext hy⟩
  · have hx' := sequenceD_eq_zero.1 hx
    choose y hy hy' using fun p => h1 p (x (p + 1)) (hx' (p + 1)) (congrFun hεx (p + 1))
    refine ⟨y, trivial, funext hy, funext fun p => ?_⟩
    rcases p with _ | p
    · exact (h0 (x 0) (hx' 0) (congrFun hεx 0)).symm
    · exact hy' p

end

section

variable (B : DoubleComplex.{u, v} k)

/-- The double complex with the two indices exchanged. -/
abbrev transpose : DoubleComplex.{u, v} k where
  X p q := B.X q p
  addCommGroup p q := B.addCommGroup q p
  module p q := B.module q p
  d p q := B.δ q p
  δ p q := B.d q p
  d_d p q := B.δ_δ q p
  δ_δ p q := B.d_d q p
  δ_d p q x := (B.δ_d q p x).symm

/-- The total complexes of the two double complexes are isomorphic, with signs. -/
def exchange : (transpose B).Total →ₗ[k] B.Total where
  toFun x p q := (-1 : k) ^ (p * q) • x q p
  map_add' x y := funext₂ fun p q => smul_add _ (x q p) (y q p)
  map_smul' c x := funext₂ fun p q => smul_comm _ c (x q p)

variable {B}

/-- The components of the family with the two indices exchanged. -/
theorem exchange_apply (x : (transpose B).Total) (p q : ℕ) :
    exchange B x p q = (-1 : k) ^ (p * q) • x q p := rfl

/-- To exchange the two indices twice changes nothing. -/
theorem exchange_exchange (x : B.Total) : exchange B (exchange (transpose B) x) = x := by
  funext p q
  refine (smul_smul ((-1 : k) ^ (p * q)) ((-1) ^ (q * p)) (x p q)).trans ?_
  rw [mul_comm q p, ← pow_add, Even.neg_one_pow ⟨p * q, rfl⟩, one_smul]

/-- The exchange of the two indices commutes with the total differentials. -/
theorem totalD_exchange (x : (transpose B).Total) :
    B.totalD (exchange B x) = exchange B ((transpose B).totalD x) := by
  funext p q
  rcases p with _ | p <;> rcases q with _ | q
  · rw [exchange_apply]
    simp
  · rw [exchange_apply]
    simp [exchange_apply]
  · rw [exchange_apply]
    simp [exchange_apply]
  · rw [exchange_apply]
    simp only [totalD_succ_succ, exchange_apply, map_smul, smul_add, smul_smul]
    have h₁ : (-1 : k) ^ (p + 1) * (-1) ^ ((p + 1) * q) = (-1) ^ ((p + 1) * (q + 1)) := by
      ring
    have h₂ : (-1 : k) ^ ((p + 1) * (q + 1)) * (-1) ^ (q + 1) = (-1) ^ (p * (q + 1)) := by
      rw [← pow_add, show (p + 1) * (q + 1) + (q + 1) = p * (q + 1) + ((q + 1) + (q + 1)) by ring,
        pow_add _ (p * (q + 1)), Even.neg_one_pow ⟨q + 1, rfl⟩, mul_one]
    rw [h₁, h₂]
    exact add_comm _ _

/-- **A double complex with exact rows has the cohomology of its edge**: the complex `G` maps to
the first column, onto the closed elements and injectively. -/
theorem isQuasiIsoOn_rows {G : ℕ → Type v'} [∀ q, AddCommGroup (G q)] [∀ q, Module k (G q)]
    {e : ∀ q, G q →ₗ[k] G (q + 1)} (η : ∀ q, G q →ₗ[k] B.X 0 q)
    (he : ∀ q x, e (q + 1) (e q x) = 0) (hηδ : ∀ q x, B.δ 0 q (η q x) = 0)
    (hηd : ∀ q x, B.d 0 q (η q x) = η (q + 1) (e q x))
    (hη : ∀ q x, B.δ 0 q x = 0 → ∃ y, η q y = x) (hη' : ∀ q, Function.Injective (η q))
    (h : ∀ p q x, B.δ (p + 1) q x = 0 → ∃ y, B.δ p q y = x) :
    IsQuasiIsoOn (sequenceD e) B.totalD (LinearMap.single k _ 0 ∘ₗ LinearMap.piMap η)
      (⊤ : Submodule k (∀ p, G p)) (⊤ : Submodule k B.Total) := by
  have hf x : exchange B (firstRow (transpose B) (LinearMap.piMap η x)) =
      (LinearMap.single k (fun p => ∀ q, B.X p q) 0 ∘ₗ LinearMap.piMap η) x := by
    funext p q
    rw [exchange_apply]
    rcases p with _ | p
    · rw [firstRow_zero]
      simp
    · rw [firstRow_succ]
      simp
  intro a _ b _ ha hab
  obtain ⟨v, -, w, -, hv, hw⟩ := isQuasiIsoOn_columns (B := transpose B) η he hηδ hηd hη
    (fun p q x => h q p x) (fun x _ hx => hη' 0 (hx.trans (map_zero _).symm))
    (fun p x _ hx => ⟨0, map_zero _, by
      rw [map_zero, hη' (p + 1) (hx.trans (map_zero _).symm)]⟩) a trivial
    (exchange (transpose B) b) trivial ha (by
      rw [totalD_exchange (B := transpose B), ← hab, ← hf]
      exact (exchange_exchange (B := transpose B) _).symm)
  refine ⟨v, trivial, exchange B w, trivial, hv, ?_⟩
  rw [totalD_exchange, hw, map_sub, exchange_exchange, ← hf]
  rfl

end

end ComparisonTheorems.DeligneWeights
