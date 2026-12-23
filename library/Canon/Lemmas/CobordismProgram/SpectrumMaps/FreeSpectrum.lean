import Canon.Lemmas.CobordismProgram.SpectrumMaps.Restriction

/-!
# The free spectrum on a point at one level

The free spectrum at the level `n` has at a level `q ≥ n` the cube in the coordinates `n ≤ i < q`
with its boundary collapsed, and a point below; the structure map appends the coordinate `q`.
Every simplex `x` of the level `n` of a spectrum gives the iterated suspensions of `x`.

## Main definitions

* `CobordismProgram.FreeSpectrum.obj n`: the free spectrum at the level `n`.
* `CobordismProgram.FreeSpectrum.iterate X x`: the iterated suspensions of a simplex.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace CobordismProgram.FreeSpectrum

open CoherentSpectrumMap

variable {n q : ℕ} {k l : SimplexCategoryᵒᵖ}

/-- The simplices of the cube in the coordinates `n ≤ i < q`. -/
abbrev Cube (n q : ℕ) (k : SimplexCategoryᵒᵖ) : Type u :=
  {i : ℕ // n ≤ i ∧ i < q} → (Δ[1] : SSet.{u}).obj k

/-- A cube simplex lies in the boundary when one of its coordinates is an end. -/
def IsBoundary (w : Cube.{u} n q k) : Prop :=
  ∃ i, w i ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj k

/-- Reindexing of a cube simplex. -/
def Cube.map (θ : k ⟶ l) (w : Cube.{u} n q k) : Cube.{u} n q l :=
  fun i => (Δ[1] : SSet.{u}).map θ (w i)

/-- The boundary is closed under reindexing. -/
theorem IsBoundary.map (θ : k ⟶ l) {w : Cube.{u} n q k} (h : IsBoundary w) :
    IsBoundary (Cube.map θ w) :=
  h.imp fun _ hi => (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map θ hi

/-- Appending the coordinate `q`. -/
def Cube.snoc (w : Cube.{u} n q k) (e : (Δ[1] : SSet.{u}).obj k) : Cube.{u} n (q + 1) k :=
  fun i => if h : i.1 = q then e else w ⟨i.1, i.2.1, by have := i.2.2; omega⟩

/-- Putting the coordinate `n` in front. -/
def Cube.cons (e : (Δ[1] : SSet.{u}).obj k) (w : Cube.{u} (n + 1) q k) : Cube.{u} n q k :=
  fun i => if h : i.1 = n then e else w ⟨i.1, by have := i.2.1; omega, i.2.2⟩

/-- Forgetting the coordinate `n`. -/
def Cube.tail (w : Cube.{u} n q k) : Cube.{u} (n + 1) q k :=
  fun i => w ⟨i.1, by have := i.2.1; omega, i.2.2⟩

/-- Forgetting the last coordinate. -/
def Cube.init (w : Cube.{u} n (q + 1) k) : Cube.{u} n q k :=
  fun i => w ⟨i.1, i.2.1, by have := i.2.2; omega⟩

/-- The only simplex of the cube without coordinates. -/
def Cube.empty (n : ℕ) (k : SimplexCategoryᵒᵖ) : Cube.{u} n n k :=
  fun i => absurd i.2 (by omega)

/-- All cube simplices without coordinates are equal. -/
theorem Cube.eq_empty (w : Cube.{u} n n k) : w = Cube.empty n k :=
  funext fun i => absurd i.2 (by omega)

/-- Appending and reindexing commute. -/
theorem Cube.map_snoc (θ : k ⟶ l) (w : Cube.{u} n q k) (e : (Δ[1] : SSet.{u}).obj k) :
    Cube.map θ (w.snoc e) = (Cube.map θ w).snoc ((Δ[1] : SSet.{u}).map θ e) :=
  funext fun i => by
    simp only [Cube.map, Cube.snoc]
    split_ifs <;> rfl

/-- Putting in front and reindexing commute. -/
theorem Cube.map_cons (θ : k ⟶ l) (e : (Δ[1] : SSet.{u}).obj k) (w : Cube.{u} (n + 1) q k) :
    Cube.map θ (Cube.cons e w) = Cube.cons ((Δ[1] : SSet.{u}).map θ e) (Cube.map θ w) :=
  funext fun i => by
    simp only [Cube.map, Cube.cons]
    split_ifs <;> rfl

/-- Putting in front and appending commute. -/
theorem Cube.cons_snoc (h : n + 1 ≤ q) (e : (Δ[1] : SSet.{u}).obj k) (w : Cube.{u} (n + 1) q k)
    (e' : (Δ[1] : SSet.{u}).obj k) :
    Cube.cons e (w.snoc e') = (Cube.cons e w).snoc e' :=
  funext fun i => by
    simp only [Cube.cons, Cube.snoc]
    split_ifs <;> first | rfl | omega

/-- A cube simplex is its first coordinate in front of the others. -/
theorem Cube.cons_tail (h : n < q) (w : Cube.{u} n q k) :
    Cube.cons (w ⟨n, le_rfl, h⟩) w.tail = w :=
  funext fun i => by
    simp only [Cube.cons, Cube.tail]
    split_ifs with hi
    · exact congrArg w (Subtype.ext hi.symm)
    · rfl

/-- Appending to a boundary simplex gives one. -/
theorem IsBoundary.snoc {w : Cube.{u} n q k} (h : IsBoundary w) (e : (Δ[1] : SSet.{u}).obj k) :
    IsBoundary (w.snoc e) := by
  obtain ⟨i, hi⟩ := h
  refine ⟨⟨i.1, i.2.1, by have := i.2.2; omega⟩, ?_⟩
  simp only [Cube.snoc]
  rw [dif_neg (by have := i.2.2; omega)]
  exact hi

/-- Putting a coordinate in front of a boundary simplex gives one. -/
theorem IsBoundary.cons {w : Cube.{u} (n + 1) q k} (h : IsBoundary w)
    (e : (Δ[1] : SSet.{u}).obj k) : IsBoundary (Cube.cons e w) := by
  obtain ⟨i, hi⟩ := h
  refine ⟨⟨i.1, by have := i.2.1; omega, i.2.2⟩, ?_⟩
  simp only [Cube.cons]
  rw [dif_neg (by have := i.2.1; omega)]
  exact hi

/-- An end appended gives a boundary simplex. -/
theorem isBoundary_snoc_of_mem (h : n ≤ q) (w : Cube.{u} n q k) {e : (Δ[1] : SSet.{u}).obj k}
    (he : e ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj k) : IsBoundary (w.snoc e) := by
  refine ⟨⟨q, h, by omega⟩, ?_⟩
  simp only [Cube.snoc]
  rw [dif_pos trivial]
  exact he

/-- An end put in front gives a boundary simplex. -/
theorem isBoundary_cons_of_mem (h : n < q) (w : Cube.{u} (n + 1) q k)
    {e : (Δ[1] : SSet.{u}).obj k}
    (he : e ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj k) : IsBoundary (Cube.cons e w) := by
  refine ⟨⟨n, le_rfl, h⟩, ?_⟩
  simp only [Cube.cons]
  rw [dif_pos trivial]
  exact he

/-- The simplices before collapsing: the base point, and the cube when `n ≤ q`. -/
abbrev Simplex (n q : ℕ) (k : SimplexCategoryᵒᵖ) : Type u :=
  Option {_w : Cube.{u} n q k // n ≤ q}

/-- The boundary is collapsed to the base point. -/
def Rel (n q : ℕ) (k : SimplexCategoryᵒᵖ) (a b : Simplex.{u} n q k) : Prop :=
  b = none ∧ ∃ w, a = some w ∧ IsBoundary w.1

/-- Two related simplices stay related under a map that keeps the base point and the
boundary. -/
theorem Rel.optionMap {n' q' : ℕ} {k' : SimplexCategoryᵒᵖ}
    (f : {_w : Cube.{u} n q k // n ≤ q} → {_w : Cube.{u} n' q' k' // n' ≤ q'})
    (hf : ∀ w, IsBoundary w.1 → IsBoundary (f w).1) {a b : Simplex.{u} n q k}
    (h : Rel n q k a b) : Rel n' q' k' (a.map f) (b.map f) := by
  obtain ⟨rfl, w, rfl, hw⟩ := h
  exact ⟨rfl, f w, rfl, hf w hw⟩

/-- The level `q` of the free spectrum at the level `n`. -/
def level (n q : ℕ) : SSet.{u} where
  obj k := Quot (Rel n q k)
  map θ := ↾Quot.map (Option.map fun w => ⟨Cube.map θ w.1, w.2⟩)
    fun _ _ h => h.optionMap _ fun _ hw => hw.map θ
  map_id k := by
    ext ⟨_ | w⟩
    · rfl
    · exact congrArg (fun v => Quot.mk _ (some v)) (Subtype.ext (funext fun i =>
        ConcreteCategory.congr_hom ((Δ[1] : SSet.{u}).map_id k) (w.1 i)))
  map_comp θ θ' := by
    ext ⟨_ | w⟩
    · rfl
    · exact congrArg (fun v => Quot.mk _ (some v)) (Subtype.ext (funext fun i =>
        ConcreteCategory.congr_hom ((Δ[1] : SSet.{u}).map_comp θ θ') (w.1 i)))

/-- The simplex of the free spectrum given by a cube simplex. -/
def cell (h : n ≤ q) (w : Cube.{u} n q k) : (level.{u} n q).obj k :=
  Quot.mk _ (some ⟨w, h⟩)

/-- A boundary cell is the base point. -/
theorem cell_eq_base (h : n ≤ q) {w : Cube.{u} n q k} (hw : IsBoundary w) :
    cell h w = Quot.mk _ none :=
  Quot.sound ⟨rfl, ⟨w, h⟩, rfl, hw⟩

/-- The **free spectrum at the level `n`**: at a level `q ≥ n` the cube in the coordinates
`n ≤ i < q` modulo its boundary, below a point; the structure map appends a coordinate. -/
noncomputable def obj (n : ℕ) : SSet.Spectrum.{u} :=
  SSet.Spectrum.mk (level n)
  (fun q =>
    { app := fun k => ↾fun _ => (Quot.mk _ none : (level.{u} n q).obj k)
      naturality := fun _ _ _ => rfl })
  (fun q =>
    { app := fun k => ↾fun p : (level.{u} n q).obj k × (Δ[1] : SSet.{u}).obj k =>
        (Quot.map (Option.map fun w => ⟨Cube.snoc w.1 p.2, by have := w.2; omega⟩)
          (fun _ _ h => h.optionMap _ fun _ hw => hw.snoc p.2) p.1 :
            (level.{u} n (q + 1)).obj k)
      naturality := fun k l θ => by
        refine ConcreteCategory.hom_ext _ _ fun p => ?_
        obtain ⟨⟨_ | w⟩, e⟩ := p
        · rfl
        · exact congrArg (fun v => Quot.mk _ (some v))
            (Subtype.ext (Cube.map_snoc θ w.1 e).symm) })
  (fun q => by
    ext k p
    rfl)
  (fun q => by
    ext k ⟨⟨_ | w⟩, ⟨e, he⟩⟩
    · rfl
    · exact cell_eq_base _ (isBoundary_snoc_of_mem w.2 w.1 he))

/-- The suspension of a cell appends a coordinate. -/
theorem σ_cell (h : n ≤ q) (w : Cube.{u} n q k) (e : (Δ[1] : SSet.{u}).obj k) :
    ((obj n).σ q).app k (cell h w, e) = cell (h.trans q.le_succ) (w.snoc e) :=
  rfl

variable (X : SSet.Spectrum.{u})

/-- The iterated suspension of a simplex of the level `n` by the coordinates of a cube simplex. -/
def iterate {n : ℕ} (x : (X.X n).obj k) (q : ℕ) (h : n ≤ q) (w : Cube.{u} n q k) :
    (X.X q).obj k :=
  match q with
  | 0 => Nat.le_zero.1 h ▸ x
  | q + 1 =>
    if hq : n ≤ q then (X.σ q).app k (iterate x q hq w.init, w ⟨q, hq, q.lt_succ_self⟩)
    else (le_antisymm h (Nat.lt_of_not_le hq)) ▸ x

/-- Without coordinates nothing is suspended. -/
theorem iterate_self {n : ℕ} (x : (X.X n).obj k) (h : n ≤ n) (w : Cube.{u} n n k) :
    iterate X x n h w = x := by
  cases n with
  | zero => simp [iterate]
  | succ n => simp [iterate]

/-- One coordinate more is one suspension more. -/
theorem iterate_succ {n q : ℕ} (x : (X.X n).obj k) (h : n ≤ q) (w : Cube.{u} n (q + 1) k) :
    iterate X x (q + 1) (h.trans q.le_succ) w =
      (X.σ q).app k (iterate X x q h w.init, w ⟨q, h, q.lt_succ_self⟩) := by
  simp [iterate, h]

/-- Suspension of an appended coordinate. -/
theorem iterate_snoc {n q : ℕ} (x : (X.X n).obj k) (h : n ≤ q) (w : Cube.{u} n q k)
    (e : (Δ[1] : SSet.{u}).obj k) :
    iterate X x (q + 1) (h.trans q.le_succ) (w.snoc e) =
      (X.σ q).app k (iterate X x q h w, e) := by
  rw [iterate_succ X x h]
  have hw : (w.snoc e).init = w := funext fun i => by
    simp only [Cube.init, Cube.snoc]
    rw [dif_neg (by have := i.2.2; omega)]
  have he : w.snoc e ⟨q, h, q.lt_succ_self⟩ = e := by
    simp [Cube.snoc]
  rw [hw, he]

/-- The iterated suspensions are natural. -/
theorem map_iterate (θ : k ⟶ l) {n : ℕ} (x : (X.X n).obj k) :
    ∀ q (h : n ≤ q) (w : Cube.{u} n q k),
      (X.X q).map θ (iterate X x q h w) = iterate X ((X.X n).map θ x) q h (Cube.map θ w) := by
  intro q
  induction q with
  | zero =>
    intro h w
    obtain rfl := Nat.le_zero.1 h
    rw [iterate_self, iterate_self]
  | succ q ih =>
    intro h w
    by_cases hq : n ≤ q
    · rw [iterate_succ X _ hq, iterate_succ X _ hq]
      refine (NatTrans.naturality_apply (X.σ q) θ
        ((iterate X x q hq w.init, w ⟨q, hq, q.lt_succ_self⟩) :
          (X.X q ⊗ Δ[1] : SSet.{u}).obj k)).symm.trans ?_
      exact congrArg (fun y => (X.σ q).app l (y, (Δ[1] : SSet.{u}).map θ
        (w ⟨q, hq, q.lt_succ_self⟩))) (ih hq w.init)
    · obtain rfl := le_antisymm h (Nat.lt_of_not_le hq)
      rw [iterate_self, iterate_self]

/-- The iterated suspensions of the base point. -/
theorem iterate_base {n : ℕ} : ∀ q (h : n ≤ q) (w : Cube.{u} n q k),
    iterate X (baseAt X n k) q h w = baseAt X q k := by
  intro q
  induction q with
  | zero =>
    intro h w
    obtain rfl := Nat.le_zero.1 h
    rw [iterate_self]
  | succ q ih =>
    intro h w
    by_cases hq : n ≤ q
    · rw [iterate_succ X _ hq, ih hq, σ_base_apply]
    · obtain rfl := le_antisymm h (Nat.lt_of_not_le hq)
      rw [iterate_self]

/-- Over the boundary of the cube the iterated suspension is the base point. -/
theorem iterate_boundary {n : ℕ} (x : (X.X n).obj k) : ∀ q (h : n ≤ q) (w : Cube.{u} n q k),
    IsBoundary w → iterate X x q h w = baseAt X q k := by
  intro q
  induction q with
  | zero =>
    rintro h w ⟨i, -⟩
    exact absurd i.2.2 (by omega)
  | succ q ih =>
    rintro h w ⟨i, hi⟩
    have hq : n ≤ q := by have := i.2.1; have := i.2.2; omega
    rw [iterate_succ X x hq]
    by_cases hiq : i.1 = q
    · obtain rfl : i = ⟨q, hq, q.lt_succ_self⟩ := Subtype.ext hiq
      exact σ_boundary_apply X q k _ hi
    · rw [ih hq w.init ⟨⟨i.1, i.2.1, by have := i.2.2; omega⟩, hi⟩, σ_base_apply]

/-- Suspending the simplex first puts a coordinate in front. -/
theorem iterate_σ {n : ℕ} (x : (X.X n).obj k) (e : (Δ[1] : SSet.{u}).obj k) :
    ∀ q (h : n + 1 ≤ q) (w : Cube.{u} (n + 1) q k),
      iterate X ((X.σ n).app k (x, e)) q h w =
        iterate X x q (n.le_succ.trans h) (Cube.cons e w) := by
  intro q
  induction q with
  | zero => intro h; omega
  | succ q ih =>
    intro h w
    by_cases hq : n + 1 ≤ q
    · rw [iterate_succ X _ hq, iterate_succ X x (n.le_succ.trans hq), ih hq]
      have h1 : (Cube.cons e w).init = Cube.cons e w.init := funext fun i => by
        simp only [Cube.cons, Cube.init]
      have h2 : Cube.cons e w ⟨q, n.le_succ.trans hq, q.lt_succ_self⟩ =
          w ⟨q, hq, q.lt_succ_self⟩ := by
        simp only [Cube.cons]
        rw [dif_neg (by omega)]
      rw [h1, h2]
    · obtain rfl : n = q := by omega
      rw [iterate_self, iterate_succ X x le_rfl, iterate_self]
      simp [Cube.cons]

/-- A map of spectra commutes with iterated suspensions. -/
theorem hom_iterate {Y : SSet.Spectrum.{u}} (g : X ⟶ Y) {n : ℕ} (x : (X.X n).obj k) :
    ∀ q (h : n ≤ q) (w : Cube.{u} n q k),
      (g.app q).app k (iterate X x q h w) = iterate Y ((g.app n).app k x) q h w := by
  intro q
  induction q with
  | zero =>
    intro h w
    obtain rfl := Nat.le_zero.1 h
    rw [iterate_self, iterate_self]
  | succ q ih =>
    intro h w
    by_cases hq : n ≤ q
    · rw [iterate_succ X _ hq, iterate_succ Y _ hq, hom_σ_apply, ih hq]
    · obtain rfl := le_antisymm h (Nat.lt_of_not_le hq)
      rw [iterate_self, iterate_self]

end CobordismProgram.FreeSpectrum
