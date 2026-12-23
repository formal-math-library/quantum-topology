import Canon.ClassicalLanglands.DModule.OrderFiltration
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.CharacteristicLocalization
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Symbols

/-!
# Operators of bounded order on basic open subsets

The order of an operator is local, and on a smooth scheme in characteristic zero the operators of
order at most `p` on a basic open `D(g)` of an affine open are the fractions, with powers of `g` as
denominators, of those on the affine open.

## Main results

* `ClassicalLanglands.mem_belowDegree_of_cover`: orders may be checked on a cover.
* `ClassicalLanglands.exists_coordinateSystem_basicOpen`: affine opens are covered by basic opens
  with coordinates.
* `ClassicalLanglands.exists_pow_mul_mem_belowDegree`: lower order on `D(g)` gives lower order
  after multiplying by a power of `g`.
* `ClassicalLanglands.exists_restrictOperators_eq_pow_mul`: denominators of operators clear.
-/

universe u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory DerivedGeometry TopologicalSpace

attribute [local instance] sectionsAlgebra operatorsRing

section Ring

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} {U V W : X.left.Opens}

theorem restrictOperators_restrictOperators (h : V ≤ U) (h' : W ≤ V)
    (P : differentialOperatorsOn X U) :
    restrictOperators X h' (restrictOperators X h P) = restrictOperators X (h'.trans h) P :=
  rfl

theorem restrictOperators_mulOn (h : V ≤ U) (a : Γ(X.left, U)) :
    restrictOperators X h (mulOn X U a) = mulOn X V (restrictSections X h a) :=
  Subtype.ext (funext fun T => congrArg (Algebra.lsmul k k _)
    (restrictSections_restrictSections X h T.2 a).symm)

/-- Multiplication of the operators on a smaller open by a power of a function. -/
def powMul (g : Γ(X.left, U)) (h : V ≤ U) (N : ℕ) :
    differentialOperatorsOn X V →+ differentialOperatorsOn X V :=
  AddMonoidHom.mulLeft (mulOn X V (restrictSections X h g ^ N))

theorem powMul_apply (g : Γ(X.left, U)) (h : V ≤ U) (N : ℕ) (P : differentialOperatorsOn X V) :
    powMul g h N P = mulOn X V (restrictSections X h g ^ N) * P :=
  rfl

theorem powMul_self (g : Γ(X.left, U)) (N : ℕ) (P : differentialOperatorsOn X U) :
    powMul g le_rfl N P = mulOn X U (g ^ N) * P := by
  rw [powMul_apply, restrictSections_self]

theorem powMul_restrictSections (g : Γ(X.left, U)) (h : V ≤ U) (h' : W ≤ V) (N : ℕ)
    (P : differentialOperatorsOn X W) :
    powMul (restrictSections X h g) h' N P = powMul g (h'.trans h) N P := by
  rw [powMul_apply, powMul_apply, restrictSections_restrictSections]

theorem powMul_powMul (g : Γ(X.left, U)) (h : V ≤ U) (i j : ℕ)
    (P : differentialOperatorsOn X V) :
    powMul g h i (powMul g h j P) = powMul g h (i + j) P := by
  rw [powMul_apply, powMul_apply, powMul_apply, pow_add, (mulOn X V).map_mul, mul_assoc]

/-- Operators whose difference is killed by a power of `g` agree after any higher power. -/
private theorem powMul_eq_of_le (g : Γ(X.left, U)) (h : V ≤ U) {i j : ℕ} (hij : i ≤ j)
    {P Q : differentialOperatorsOn X V} (hPQ : powMul g h i (P - Q) = 0) :
    powMul g h j P = powMul g h j Q := by
  rw [← sub_eq_zero, ← AddMonoidHom.map_sub, ← Nat.sub_add_cancel hij, ← powMul_powMul, hPQ,
    AddMonoidHom.map_zero]

theorem restrictOperators_powMul (g : Γ(X.left, U)) (h : V ≤ U) (h' : W ≤ V) (N : ℕ)
    (P : differentialOperatorsOn X V) :
    restrictOperators X h' (powMul g h N P) =
      powMul g (h'.trans h) N (restrictOperators X h' P) := by
  exact ((restrictOperators X h').toRingHom.map_mul _ _).trans
    (congrArg (· * restrictOperators X h' P) ((restrictOperators_mulOn h' _).trans
      (congrArg (mulOn X W) ((map_pow _ _ _).trans
        (congrArg (· ^ N) (restrictSections_restrictSections X h h' g))))))

theorem mulOn_mem_orderFiltration (a : Γ(X.left, U)) : mulOn X U a ∈ orderFiltration X U 0 :=
  fun _ => IsDifferentialOperatorLE.lsmul _

theorem mulOn_mul_mem_orderFiltration (a : Γ(X.left, U)) {p : ℕ} {P : differentialOperatorsOn X U}
    (hP : P ∈ orderFiltration X U p) : mulOn X U a * P ∈ orderFiltration X U p := by
  simpa using mul_mem_orderFiltration (mulOn_mem_orderFiltration a) hP

theorem mulOn_mul_mem_belowDegree (a : Γ(X.left, U)) {d : ℕ} {P : differentialOperatorsOn X U}
    (hP : P ∈ belowDegree (orderFiltration X U) d) :
    mulOn X U a * P ∈ belowDegree (orderFiltration X U) d := by
  cases d with
  | zero =>
    obtain rfl : P = 0 := hP
    rw [mul_zero]
    exact zero_mem _
  | succ d => exact mulOn_mul_mem_orderFiltration a hP

theorem powMul_mem_belowDegree (g : Γ(X.left, U)) (h : V ≤ U) (N : ℕ) {d : ℕ}
    {P : differentialOperatorsOn X V} (hP : P ∈ belowDegree (orderFiltration X V) d) :
    powMul g h N P ∈ belowDegree (orderFiltration X V) d :=
  mulOn_mul_mem_belowDegree _ hP

theorem restrictOperators_mem_belowDegree (h : V ≤ U) {d : ℕ} {P : differentialOperatorsOn X U}
    (hP : P ∈ belowDegree (orderFiltration X U) d) :
    restrictOperators X h P ∈ belowDegree (orderFiltration X V) d := by
  cases d with
  | zero =>
    obtain rfl : P = 0 := hP
    rw [map_zero]
    exact zero_mem _
  | succ d => exact restrictOperators_mem_orderFiltration X h hP

variable {ι : Type*} {T : ι → X.left.Opens}

/-- Operators that agree on the members of a cover agree. -/
theorem operators_ext_of_cover (hT : ∀ i, T i ≤ U) (hcov : U ≤ iSup T)
    {P Q : differentialOperatorsOn X U}
    (h : ∀ i, restrictOperators X (hT i) P = restrictOperators X (hT i) Q) : P = Q := by
  refine Subtype.ext (funext fun V => LinearMap.ext fun s => sections_ext_nhds X fun x hx => ?_)
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hcov (V.2 hx))
  refine ⟨V.1 ⊓ T i, inf_le_left, ⟨hx, hi⟩, ?_⟩
  rw [P.2.1 V ⟨_, inf_le_left.trans V.2⟩ inf_le_left,
    Q.2.1 V ⟨_, inf_le_left.trans V.2⟩ inf_le_left]
  exact congrArg (fun R : differentialOperatorsOn X (T i) =>
    R.1 ⟨V.1 ⊓ T i, inf_le_right⟩ (restrictSections X inf_le_left s)) (h i)

/-- The order of an operator may be checked on a cover. -/
theorem mem_orderFiltration_of_cover (hT : ∀ i, T i ≤ U) (hcov : U ≤ iSup T) {p : ℕ}
    {P : differentialOperatorsOn X U}
    (h : ∀ i, restrictOperators X (hT i) P ∈ orderFiltration X (T i) p) :
    P ∈ orderFiltration X U p := by
  refine isDifferentialOperatorLE_of_basis X P.2.1 (fun R => ∃ i, R ≤ T i) (fun V hV x hx => ?_)
    fun V ⟨i, hi⟩ => h i ⟨V.1, hi⟩
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hcov (hV hx))
  exact ⟨V ⊓ T i, inf_le_left, ⟨hx, hi⟩, i, inf_le_right⟩

/-- Being of order less than `d` may be checked on a cover. -/
theorem mem_belowDegree_of_cover (hT : ∀ i, T i ≤ U) (hcov : U ≤ iSup T) {d : ℕ}
    {P : differentialOperatorsOn X U}
    (h : ∀ i, restrictOperators X (hT i) P ∈ belowDegree (orderFiltration X (T i)) d) :
    P ∈ belowDegree (orderFiltration X U) d := by
  cases d with
  | zero => exact operators_ext_of_cover hT hcov fun i => (h i).trans (map_zero _).symm
  | succ d => exact mem_orderFiltration_of_cover hT hcov h

/-- Compatible operators on the members of a cover glue. -/
theorem exists_restrictOperators_eq {ι : Type u} {T : ι → X.left.Opens} (hT : ∀ i, T i ≤ U)
    (hcov : U ≤ iSup T) (P : ∀ i, differentialOperatorsOn X (T i))
    (h : ∀ i j, restrictOperators X (inf_le_left : T i ⊓ T j ≤ T i) (P i) =
      restrictOperators X (inf_le_right : T i ⊓ T j ≤ T j) (P j)) :
    ∃ Q : differentialOperatorsOn X U, ∀ i, restrictOperators X (hT i) Q = P i := by
  obtain ⟨Q, hQ, -⟩ := TopCat.Sheaf.existsUnique_gluing'
    (⟨differentialOperatorPresheaf X, differentialOperatorPresheaf_isSheaf X⟩ :
      TopCat.Sheaf RingCat.{u} X.left.toTopCat) T U (fun i => homOfLE (hT i)) hcov (sf := P)
      fun i j => h i j
  exact ⟨Q, hQ⟩

end Ring

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {U : X.left.Opens}

omit [CharZero k] in
/-- Around each point of an affine open of a smooth scheme there is a basic open with
coordinates. -/
theorem exists_coordinateSystem_basicOpen [Smooth X.hom] (hU : IsAffineOpen U) {x : X.left}
    (hx : x ∈ U) :
    ∃ f : Γ(X.left, U), x ∈ X.left.basicOpen f ∧
      ∃ n : ℕ, Nonempty (CoordinateSystem k Γ(X.left, X.left.basicOpen f) (Fin n)) := by
  obtain ⟨W, hxW, hW, n, ⟨c⟩⟩ := exists_isAffineOpen_coordinateSystem X x
  obtain ⟨f, g, e, hxf⟩ := exists_basicOpen_le_affine_inter hU hW x ⟨hx, hxW⟩
  exact ⟨f, hxf, n, e ▸ ⟨basicOpenCoordinates X hW g c⟩⟩

omit [CharZero k] in
/-- An affine open of a smooth scheme is covered by finitely many basic opens with coordinates. -/
theorem exists_coordinate_cover [Smooth X.hom] (hU : IsAffineOpen U) :
    ∃ s : Finset Γ(X.left, U), U ≤ ⨆ f : s, X.left.basicOpen (f : Γ(X.left, U)) ∧
      ∀ f ∈ s, ∃ n : ℕ, Nonempty (CoordinateSystem k Γ(X.left, X.left.basicOpen f) (Fin n)) := by
  classical
  choose f hf hc using fun x : U => exists_coordinateSystem_basicOpen hU x.2
  obtain ⟨t, ht⟩ := hU.isCompact.elim_finite_subcover
    (fun x : U => (X.left.basicOpen (f x) : Set X.left)) (fun x => (X.left.basicOpen (f x)).isOpen)
    fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, hf ⟨x, hx⟩⟩
  refine ⟨t.image f, fun x hx => ?_, fun g hg => ?_⟩
  · obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (ht hx)
    exact Opens.mem_iSup.2 ⟨⟨f y, Finset.mem_image_of_mem f hy⟩, hxy⟩
  · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hg
    exact hc y

theorem exists_pow_mul_mem_belowDegree_of_coordinates (hU : IsAffineOpen U) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, U) (Fin n)) (g : Γ(X.left, U)) {d : ℕ}
    {P : differentialOperatorsOn X U}
    (hP : restrictOperators X (X.left.basicOpen_le g) P ∈
      belowDegree (orderFiltration X (X.left.basicOpen g)) d) :
    ∃ N : ℕ, mulOn X U (g ^ N) * P ∈ belowDegree (orderFiltration X U) d := by
  classical
  let := restrictionAlgebra X (X.left.basicOpen_le g)
  have : IsLocalization (Submonoid.powers g) Γ(X.left, X.left.basicOpen g) :=
    hU.isLocalization_basicOpen g
  obtain ⟨s, rfl⟩ := (differentialFrameOn X hU c).nf.surjective P
  rw [restrictOperators_nf X hU g c, belowDegree_orderFiltration (hU.basicOpen g)
    (basicOpenCoordinates X hU g c), DifferentialFrame.mem_orderLT, AddEquiv.symm_apply_apply,
    DifferentialFrame.mem_polyLT] at hP
  have hz : ∀ α, ∃ N : ℕ, d ≤ α.degree → g ^ N * s.coeff α = 0 := by
    intro α
    by_cases h : d ≤ α.degree
    · have h0 : algebraMap Γ(X.left, U) Γ(X.left, X.left.basicOpen g) (s.coeff α) = 0 := by
        by_contra hne
        exact absurd (hP α (by rwa [MvPolynomial.coeff_map])) (not_lt.2 h)
      obtain ⟨⟨_, N, rfl⟩, hN⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers g) _ _).1 h0
      exact ⟨N, fun _ => hN⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose N hN using hz
  refine ⟨s.support.sup N, (belowDegree_orderFiltration hU c).2 ?_⟩
  rw [← coe_differentialFrameOn_coeff X hU c, ← DifferentialFrame.nf_C_mul]
  refine (differentialFrameOn X hU c).nf_mem_orderLT (DifferentialFrame.mem_polyLT.2 fun α hα => ?_)
  rw [MvPolynomial.coeff_C_mul] at hα
  by_contra hd
  refine hα ?_
  by_cases hs : α ∈ s.support
  · rw [← Nat.sub_add_cancel (Finset.le_sup (f := N) hs), pow_add, mul_assoc,
      hN α (not_lt.1 hd), mul_zero]
  · rw [MvPolynomial.notMem_support_iff.1 hs, mul_zero]

theorem exists_restrictOperators_eq_pow_mul_of_coordinates (hU : IsAffineOpen U) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, U) (Fin n)) (g : Γ(X.left, U)) {p : ℕ}
    {Q : differentialOperatorsOn X (X.left.basicOpen g)}
    (hQ : Q ∈ orderFiltration X (X.left.basicOpen g) p) :
    ∃ (N : ℕ) (P : differentialOperatorsOn X U), P ∈ orderFiltration X U p ∧
      restrictOperators X (X.left.basicOpen_le g) P =
        mulOn X _ (restrictSections X (X.left.basicOpen_le g) g ^ N) * Q := by
  let := restrictionAlgebra X (X.left.basicOpen_le g)
  have : IsLocalization (Submonoid.powers g) Γ(X.left, X.left.basicOpen g) :=
    hU.isLocalization_basicOpen g
  have hQ' := (mem_orderFiltration_iff (hU.basicOpen g) (basicOpenCoordinates X hU g c)).1 hQ
  rw [DifferentialFrame.mem_orderLT] at hQ'
  obtain ⟨_, ⟨N, rfl⟩, s, hs, he⟩ :=
    DifferentialFrame.exists_map_eq_C_mul (Submonoid.powers g) hQ'
  refine ⟨N, (differentialFrameOn X hU c).nf s,
    (mem_orderFiltration_iff hU c).2 ((differentialFrameOn X hU c).nf_mem_orderLT hs), ?_⟩
  rw [restrictOperators_nf X hU g c, ← map_pow, ← coe_differentialFrameOn_coeff X (hU.basicOpen g)
    (basicOpenCoordinates X hU g c)]
  refine (congrArg (differentialFrameBasicOpen X hU g c).nf he).trans ?_
  rw [DifferentialFrame.nf_C_mul, AddEquiv.apply_symm_apply]
  rfl

variable [Smooth X.hom]

/-- If an operator on an affine open has order less than `d` on `D(g)`, then some power of `g`
times it has order less than `d`. -/
theorem exists_pow_mul_mem_belowDegree (hU : IsAffineOpen U) (g : Γ(X.left, U)) {d : ℕ}
    {P : differentialOperatorsOn X U}
    (hP : restrictOperators X (X.left.basicOpen_le g) P ∈
      belowDegree (orderFiltration X (X.left.basicOpen g)) d) :
    ∃ N : ℕ, mulOn X U (g ^ N) * P ∈ belowDegree (orderFiltration X U) d := by
  obtain ⟨s, hs, hc⟩ := exists_coordinate_cover hU
  have hloc : ∀ f : s, ∃ N : ℕ, powMul g (X.left.basicOpen_le f.1) N
      (restrictOperators X (X.left.basicOpen_le f.1) P) ∈
        belowDegree (orderFiltration X (X.left.basicOpen f.1)) d := by
    intro f
    obtain ⟨n, ⟨c⟩⟩ := hc f.1 f.2
    have hle : X.left.basicOpen (restrictSections X (X.left.basicOpen_le f.1) g) ≤
        X.left.basicOpen g :=
      (X.left.basicOpen_res g (homOfLE (X.left.basicOpen_le f.1)).op).le.trans inf_le_right
    exact exists_pow_mul_mem_belowDegree_of_coordinates (hU.basicOpen f.1) c
      (restrictSections X (X.left.basicOpen_le f.1) g)
      (P := restrictOperators X (X.left.basicOpen_le f.1) P)
      (restrictOperators_mem_belowDegree hle hP)
  choose N hN using hloc
  refine ⟨Finset.univ.sup N, ?_⟩
  rw [← powMul_self]
  refine mem_belowDegree_of_cover (fun f : s => X.left.basicOpen_le f.1) hs fun f => ?_
  have h := powMul_mem_belowDegree g (X.left.basicOpen_le f.1) (Finset.univ.sup N - N f) (hN f)
  refine Eq.mpr (congrArg (· ∈ belowDegree (orderFiltration X (X.left.basicOpen f.1)) d) ?_) h
  refine (restrictOperators_powMul g le_rfl (X.left.basicOpen_le f.1) _ P).trans ?_
  exact ((powMul_powMul g _ _ _ _).trans (congrArg (fun m => powMul g (X.left.basicOpen_le f.1) m _)
    (Nat.sub_add_cancel (Finset.le_sup (Finset.mem_univ f))))).symm

/-- An operator of order at most `p` on a basic open `D(g)` of an affine open is, after
multiplying by a power of `g`, the restriction of one of order at most `p`. -/
theorem exists_restrictOperators_eq_pow_mul (hU : IsAffineOpen U) (g : Γ(X.left, U)) {p : ℕ}
    {Q : differentialOperatorsOn X (X.left.basicOpen g)}
    (hQ : Q ∈ orderFiltration X (X.left.basicOpen g) p) :
    ∃ (N : ℕ) (P : differentialOperatorsOn X U), P ∈ orderFiltration X U p ∧
      restrictOperators X (X.left.basicOpen_le g) P =
        mulOn X _ (restrictSections X (X.left.basicOpen_le g) g ^ N) * Q := by
  obtain ⟨s, hs, hc⟩ := exists_coordinate_cover hU
  let D (f : s) := X.left.basicOpen f.1
  have hD (f : s) : D f ≤ U := X.left.basicOpen_le f.1
  let Dg (f : s) := X.left.basicOpen (restrictSections X (hD f) g)
  have hg (f : s) : Dg f = D f ⊓ X.left.basicOpen g :=
    X.left.basicOpen_res g (homOfLE (hD f)).op
  have hDg (f : s) : Dg f ≤ X.left.basicOpen g := (hg f).le.trans inf_le_right
  have hDf (f : s) : Dg f ≤ D f := (hg f).le.trans inf_le_left
  -- lifts on the members of the cover, with one exponent
  have hlift : ∀ f, ∃ (N : ℕ) (P : differentialOperatorsOn X (D f)),
      P ∈ orderFiltration X (D f) p ∧ restrictOperators X (hDf f) P =
        powMul g ((hDf f).trans (hD f)) N (restrictOperators X (hDg f) Q) := by
    intro f
    obtain ⟨n, ⟨c⟩⟩ := hc f.1 f.2
    obtain ⟨N, P, hP, he⟩ := exists_restrictOperators_eq_pow_mul_of_coordinates (hU.basicOpen f.1) c
      (restrictSections X (hD f) g) (restrictOperators_mem_orderFiltration X (hDg f) hQ)
    exact ⟨N, P, hP, he.trans ((powMul_apply _ _ _ _).symm.trans
      (powMul_restrictSections g (hD f) (hDf f) N _))⟩
  choose N P hP hPQ using hlift
  let N₀ := Finset.univ.sup N
  let P' (f : s) := powMul g (hD f) (N₀ - N f) (P f)
  have hP' (f : s) : restrictOperators X (hDf f) (P' f) =
      powMul g ((hDf f).trans (hD f)) N₀ (restrictOperators X (hDg f) Q) :=
    ((restrictOperators_powMul g (hD f) (hDf f) _ (P f)).trans
      (congrArg (powMul g _ _) (hPQ f))).trans ((powMul_powMul g _ _ _ _).trans
        (by rw [Nat.sub_add_cancel (Finset.le_sup (Finset.mem_univ f))]))
  -- the lifts agree on overlaps after a further power
  have hov : ∀ q : s × s, ∃ M : ℕ, powMul g (inf_le_left.trans (hD q.1)) M
      (restrictOperators X (inf_le_left : D q.1 ⊓ D q.2 ≤ D q.1) (P' q.1) -
        restrictOperators X (inf_le_right : D q.1 ⊓ D q.2 ≤ D q.2) (P' q.2)) = 0 := by
    intro q
    have hT : IsAffineOpen (D q.1 ⊓ D q.2) := by
      rw [← X.left.basicOpen_mul]
      exact hU.basicOpen _
    let h := restrictSections X (inf_le_left.trans (hD q.1) : D q.1 ⊓ D q.2 ≤ U) g
    have hh : X.left.basicOpen h = D q.1 ⊓ D q.2 ⊓ X.left.basicOpen g :=
      X.left.basicOpen_res g (homOfLE _).op
    have h1 : X.left.basicOpen h ≤ Dg q.1 := by
      rw [hh, hg]
      exact inf_le_inf_right _ inf_le_left
    have h2 : X.left.basicOpen h ≤ Dg q.2 := by
      rw [hh, hg]
      exact inf_le_inf_right _ inf_le_right
    have e : ∀ (f : s) (hf : X.left.basicOpen h ≤ Dg f),
        restrictOperators X (hf.trans (hDf f)) (P' f) = powMul g (hf.trans ((hDf f).trans (hD f)))
          N₀ (restrictOperators X (hf.trans (hDg f)) Q) := fun f hf =>
      (restrictOperators_restrictOperators (hDf f) hf (P' f)).symm.trans
        ((congrArg (restrictOperators X hf) (hP' f)).trans
          (restrictOperators_powMul g _ hf N₀ _))
    refine exists_pow_mul_mem_belowDegree hT h (d := 0) ?_
    exact ((restrictOperators X (X.left.basicOpen_le h)).toRingHom.map_sub _ _).trans
      (sub_eq_zero.2 ((e q.1 h1).trans (e q.2 h2).symm))
  choose M hM using hov
  let M₀ := Finset.univ.sup M
  obtain ⟨R, hR⟩ := exists_restrictOperators_eq (U := U) hD hs
    (fun f => powMul g (hD f) M₀ (P' f)) fun i j => by
      exact (restrictOperators_powMul g _ _ _ _).trans ((powMul_eq_of_le g _
        (Finset.le_sup (f := M) (Finset.mem_univ (i, j))) (hM (i, j))).trans
          (restrictOperators_powMul g _ _ _ _).symm)
  refine ⟨M₀ + N₀, R, mem_orderFiltration_of_cover hD hs fun f => hR f ▸
    powMul_mem_belowDegree g (hD f) M₀ (d := p + 1)
      (powMul_mem_belowDegree g (hD f) (N₀ - N f) (d := p + 1) (hP f)), ?_⟩
  refine operators_ext_of_cover hDg (fun x hx => ?_) fun f => ?_
  · obtain ⟨f, hf⟩ := Opens.mem_iSup.1 (hs (X.left.basicOpen_le g hx))
    exact Opens.mem_iSup.2 ⟨f, (hg f).ge ⟨hf, hx⟩⟩
  calc restrictOperators X (hDg f) (restrictOperators X (X.left.basicOpen_le g) R)
      = restrictOperators X (hDf f) (powMul g (hD f) M₀ (P' f)) :=
        congrArg (restrictOperators X (hDf f)) (hR f)
    _ = powMul g ((hDf f).trans (hD f)) (M₀ + N₀) (restrictOperators X (hDg f) Q) :=
        (restrictOperators_powMul g _ _ _ _).trans
          ((congrArg (powMul g _ M₀) (hP' f)).trans (powMul_powMul g _ _ _ _))
    _ = restrictOperators X (hDg f) (powMul g (X.left.basicOpen_le g) (M₀ + N₀) Q) :=
        (restrictOperators_powMul g _ _ _ _).symm

end ClassicalLanglands
