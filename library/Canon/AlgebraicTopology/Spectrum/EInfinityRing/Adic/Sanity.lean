import Canon.AlgebraicTopology.Spectrum.EInfinityRing.Adic

universe u

open EInfinityRingSpace
open scoped Topology Topology.Homotopy

namespace AdicSanity

variable {P : Operad.EInfinityPair.{u}}

/-- The ring structure of `R` on the carrier of `R` as an `E∞` ring space. -/
instance ofCommRing_commRing (R : Type u) [CommRing R] : CommRing (ofCommRing P R).carrier :=
  inferInstanceAs (CommRing R)

/-- An ordinary ring is discrete as an `E∞` ring space. -/
instance ofCommRing_discrete (R : Type u) [CommRing R] :
    DiscreteTopology (ofCommRing P R).carrier := ⟨rfl⟩

theorem ofCommRing_one (R : Type u) [CommRing R] : (ofCommRing P R).one = (1 : R) :=
  Fin.prod_univ_zero (Fin.elim0 : Fin 0 → R)

theorem eq_of_joined {X : Type*} [TopologicalSpace X] [DiscreteTopology X] {a b : X}
    (h : Joined a b) : a = b := by
  obtain ⟨γ⟩ := h
  simpa using PreconnectedSpace.constant inferInstance γ.continuous (x := 0) (y := 1)

variable (P) in
/-- `π₀` of a discrete ring is the ring. -/
def pi0Equiv (R : Type u) [CommRing R] : ZerothHomotopy (ofCommRing P R).carrier ≃ R where
  toFun := ZerothHomotopy.lift (fun x => (show R from x)) fun _ _ h =>
    eq_of_joined (X := (ofCommRing P R).carrier) ⟨h⟩
  invFun x := ZerothHomotopy.mk (show (ofCommRing P R).carrier from x)
  left_inv x := by induction x; rfl
  right_inv _ := rfl

variable (P) in
/-- The commutative ring `π₀R = R` of a discrete ring `R`. -/
def pi0 (R : Type u) [CommRing R] : (ofCommRing P R).Pi0Ring where
  ring := CommRingCat.of R
  equiv := (pi0Equiv P R).symm
  map_add x y := congrArg (ZerothHomotopy.mk (X := (ofCommRing P R).carrier))
    (by simp [Fin.sum_univ_two] : (x + y : R) = ∑ i, ![x, y] i)
  map_mul x y := congrArg (ZerothHomotopy.mk (X := (ofCommRing P R).carrier))
    (by simp [Fin.prod_univ_two] : (x * y : R) = ∏ i, ![x, y] i)

variable (P) in
/-- A discrete ring `R` with a topology `τ` on `π₀R = R` that is adic. -/
def adicOf (R : Type u) [CommRing R] (τ : TopologicalSpace R) (h : @IsAdicTopology R _ τ) :
    AdicEInfinityRing P where
  ring := ofCommRing P R
  pi0 := pi0 P R
  top := τ
  isAdicTopology := h

theorem fg_top (R : Type*) [CommRing R] : (⊤ : Ideal R).FG := ⟨{1}, by simp⟩

theorem fg_bot (R : Type*) [CommRing R] : (⊥ : Ideal R).FG := ⟨∅, by simp⟩

variable (P) in
/-- An element of `R` as a point of the `E∞` ring space `R`. -/
def toC {R : Type u} [CommRing R] (x : R) : (ofCommRing P R).carrier := x

/-- The identity map of an `E∞` ring space. -/
def homId (A : EInfinityRingSpace P) : Hom A A where
  toContinuousMap := ContinuousMap.id _
  isHom_add := by intro _ _ _; rfl
  isHom_mul := by intro _ _ _; rfl

/-- A ring map of discrete rings as a map of `E∞` ring spaces. -/
def ofRingHom {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) :
    Hom (ofCommRing P R) (ofCommRing P S) where
  toContinuousMap := ⟨fun x => φ x, continuous_of_discreteTopology⟩
  isHom_add := by
    intro _ _ y; show φ (∑ i, y i) = ∑ i, φ (y i); exact map_sum φ y _
  isHom_mul := by
    intro _ _ y; show φ (∏ i, y i) = ∏ i, φ (y i); exact map_prod φ y _

theorem homotopic_of_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f g : C(X, Y)}
    (h : f = g) : f.Homotopic g := by
  subst h; exact .refl f

/-- The one-point infinite loop sequence. -/
abbrev zeroSeq : InfiniteLoopSequence.{u} where
  space _ := PUnit.{u + 1}
  base _ := PUnit.unit
  toLoop _ := @Homeomorph.homeomorphOfUnique _ _ _ _ _
    ⟨⟨⟨⟨fun _ => PUnit.unit, continuous_const⟩, rfl, rfl⟩⟩, fun _ => Path.ext rfl⟩
  toLoop_base _ := Path.ext rfl

/-- The zero `A`-module. -/
abbrev zeroModule (A : EInfinityRingSpace P) : A.RingSpaceHomotopyModule where
  seq := zeroSeq
  act _ := ContinuousMap.const _ PUnit.unit
  act_base _ _ := rfl
  toLoop_act _ _ _ _ := rfl
  act_one _ := homotopic_of_eq (ContinuousMap.ext fun _ => rfl)
  act_zero _ := homotopic_of_eq (ContinuousMap.ext fun _ => rfl)
  act_mul _ _ := homotopic_of_eq (ContinuousMap.ext fun _ => rfl)
  act_add _ _ := homotopic_of_eq (ContinuousMap.ext fun _ => Path.ext (funext fun _ => rfl))

theorem isWeakHomotopyEquiv_const {X : Type u} [TopologicalSpace X] [Subsingleton X] (x : X) :
    (ContinuousMap.const X PUnit.unit.{u + 1}).IsWeakHomotopyEquiv := by
  refine ⟨⟨fun a b _ => ?_, fun y => ⟨.mk x, by
    obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective y; rfl⟩⟩,
    fun n z => ⟨fun a b _ => ?_, fun y => ?_⟩⟩
  · obtain ⟨a, rfl⟩ := ZerothHomotopy.mk_surjective a
    obtain ⟨b, rfl⟩ := ZerothHomotopy.mk_surjective b
    rw [Subsingleton.elim a b]
  · obtain ⟨a, rfl⟩ := Quot.exists_rep a
    obtain ⟨b, rfl⟩ := Quot.exists_rep b
    exact congrArg (Quot.mk _) (Subtype.ext (ContinuousMap.ext fun _ => Subsingleton.elim _ _))
  · obtain ⟨y, rfl⟩ := Quot.exists_rep y
    exact ⟨Quot.mk _ GenLoop.const, congrArg (Quot.mk _) (Subtype.ext (ContinuousMap.ext
      fun _ => rfl))⟩

/-- A retract `X` of a weakly contractible space `T` (`r ∘ s = id`) is weakly
contractible. -/
theorem isWeakHomotopyEquiv_const_of_retract {X T : Type u} [TopologicalSpace X]
    [TopologicalSpace T] (s : C(X, T)) (r : C(T, X)) (hrs : ∀ x, r (s x) = x) (x₀ : X)
    (hT : (ContinuousMap.const T PUnit.unit.{u + 1}).IsWeakHomotopyEquiv) :
    (ContinuousMap.const X PUnit.unit.{u + 1}).IsWeakHomotopyEquiv := by
  refine ⟨⟨fun a b _ => ?_, fun y => ⟨.mk x₀, by
    obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective y; rfl⟩⟩,
    fun n z => ⟨fun a b _ => ?_, fun y => ?_⟩⟩
  · obtain ⟨a, rfl⟩ := ZerothHomotopy.mk_surjective a
    obtain ⟨b, rfl⟩ := ZerothHomotopy.mk_surjective b
    have h : ZerothHomotopy.mk (s a) = ZerothHomotopy.mk (s b) := hT.1.1 rfl
    obtain ⟨γ⟩ := Quotient.exact h
    rw [← hrs a, ← hrs b]
    exact ZerothHomotopy.sound (γ.map r.continuous)
  · obtain ⟨p, rfl⟩ := Quot.exists_rep a
    obtain ⟨q, rfl⟩ := Quot.exists_rep b
    let sl : Ω^ (Fin n) X z → Ω^ (Fin n) T (s z) := fun p =>
      ⟨s.comp p.1, fun t ht => congrArg s (p.2 t ht)⟩
    have h : (Quot.mk _ (sl p) : π_ n T (s z)) = Quot.mk _ (sl q) :=
      (hT.2 n (s z)).1 (congrArg (Quot.mk _)
        (Subtype.ext (ContinuousMap.ext fun _ => Subsingleton.elim _ _)))
    obtain ⟨H⟩ := Quotient.exact (s := GenLoop.Homotopic.setoid (Fin n) (s z)) h
    have e : ∀ f : C(Fin n → unitInterval, X), r.comp (s.comp f) = f := fun f =>
      ContinuousMap.ext fun _ => hrs _
    have H' : (r.comp (s.comp p.1)).HomotopicRel (r.comp (s.comp q.1)) (Cube.boundary (Fin n)) :=
      ⟨H.compContinuousMap r⟩
    rw [e, e] at H'
    exact Quotient.sound (s := GenLoop.Homotopic.setoid (Fin n) z) H'
  · obtain ⟨y, rfl⟩ := Quot.exists_rep y
    exact ⟨Quot.mk _ GenLoop.const, congrArg (Quot.mk _) (Subtype.ext (ContinuousMap.ext
      fun _ => rfl))⟩

theorem zerothHomotopy_real_eq (a b : ZerothHomotopy ℝ) : a = b := by
  obtain ⟨a, rfl⟩ := ZerothHomotopy.mk_surjective a
  obtain ⟨b, rfl⟩ := ZerothHomotopy.mk_surjective b
  exact ZerothHomotopy.sound ⟨⟨fun t => (1 - (t : ℝ)) * a + t * b, by fun_prop⟩, by simp, by simp⟩

/-- `ℝ` (Euclidean topology) is weakly contractible, by straight-line homotopies. -/
theorem isWeakHomotopyEquiv_const_real :
    (ContinuousMap.const ℝ PUnit.unit.{1}).IsWeakHomotopyEquiv := by
  refine ⟨⟨fun a b _ => zerothHomotopy_real_eq a b, fun y => ⟨.mk 0, by
    obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective y; rfl⟩⟩,
    fun n z => ⟨fun a b _ => ?_, fun y => ?_⟩⟩
  · obtain ⟨p, rfl⟩ := Quot.exists_rep a
    obtain ⟨q, rfl⟩ := Quot.exists_rep b
    refine Quotient.sound (s := GenLoop.Homotopic.setoid (Fin n) z) ⟨
      { toFun := fun st => (1 - (st.1 : ℝ)) * p.1 st.2 + st.1 * q.1 st.2
        continuous_toFun := by fun_prop
        map_zero_left := fun t => by simp
        map_one_left := fun t => by simp
        prop' := fun s t ht => ?_ }⟩
    simp only [ContinuousMap.coe_mk]
    rw [p.2 t ht, q.2 t ht]
    ring
  · obtain ⟨y, rfl⟩ := Quot.exists_rep y
    exact ⟨Quot.mk _ GenLoop.const, congrArg (Quot.mk _) (Subtype.ext (ContinuousMap.ext
      fun _ => rfl))⟩

/-- Twice the sup-distance of a point of the cube `Iⁿ` from its centre. -/
noncomputable def cubeRad {n : ℕ} (u : Fin n → unitInterval) : ℝ :=
  2 * ‖fun j => (u j : ℝ) - 1 / 2‖

theorem continuous_cubeRad (n : ℕ) : Continuous (cubeRad (n := n)) :=
  continuous_const.mul (continuous_pi fun j =>
    ((continuous_subtype_val.comp (continuous_apply j)).sub continuous_const)).norm

theorem cubeRad_eq_one {n : ℕ} {u : Fin n → unitInterval} (hu : u ∈ Cube.boundary (Fin n)) :
    cubeRad u = 1 := by
  obtain ⟨j, hj⟩ := hu
  have hle : ‖fun j => (u j : ℝ) - 1 / 2‖ ≤ 1 / 2 := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
    rw [Real.norm_eq_abs, abs_le]
    constructor; all_goals linarith [(u i).2.1, (u i).2.2]
  have hge : 1 / 2 ≤ ‖fun j => (u j : ℝ) - 1 / 2‖ := by
    refine le_trans ?_ (norm_le_pi_norm (fun j => (u j : ℝ) - 1 / 2) j)
    rcases hj with h | h
    · simp [h]
    · simp [h]; norm_num
  unfold cubeRad
  linarith

/-- The radial retraction of `Iⁿ` that blows the cube of radius `1/4` up to `Iⁿ` and
sends the collar `cubeRad ≥ 1/2` onto the boundary. -/
noncomputable def cubeRet {n : ℕ} (u : Fin n → unitInterval) (j : Fin n) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (1 / 2 + ((u j : ℝ) - 1 / 2) / max (cubeRad u) (1 / 2))

theorem continuous_cubeRet (n : ℕ) : Continuous fun u : Fin n → unitInterval => cubeRet u :=
  continuous_pi fun j => continuous_projIcc.comp (continuous_const.add
    (((continuous_subtype_val.comp (continuous_apply j)).sub continuous_const).div
      ((continuous_cubeRad n).max continuous_const)
      fun _ => (lt_of_lt_of_le (by norm_num) (le_max_right _ _)).ne'))

theorem cubeRet_of_mem_boundary {n : ℕ} {u : Fin n → unitInterval}
    (hu : u ∈ Cube.boundary (Fin n)) : cubeRet u = u := by
  funext j
  simp only [cubeRet, cubeRad_eq_one hu, show max (1 : ℝ) (1 / 2) = 1 by norm_num, div_one,
    add_sub_cancel, Set.projIcc_val]

theorem cubeRet_mem_boundary {n : ℕ} {u : Fin n → unitInterval} (hu : 1 / 2 < cubeRad u) :
    cubeRet u ∈ Cube.boundary (Fin n) := by
  set v : Fin n → ℝ := fun j => (u j : ℝ) - 1 / 2
  have hpos : 0 < ‖v‖ := by unfold cubeRad at hu; linarith
  obtain ⟨j, hj⟩ : ∃ j, ‖v j‖ = ‖v‖ := by
    by_contra h
    push Not at h
    exact lt_irrefl _ ((pi_norm_lt_iff hpos).2 fun j =>
      lt_of_le_of_ne (norm_le_pi_norm v j) (h j))
  have hmax : max (cubeRad u) (1 / 2) = 2 * ‖v‖ := max_eq_left hu.le
  refine ⟨j, ?_⟩
  rw [Real.norm_eq_abs] at hj
  rcases abs_eq (norm_nonneg v) |>.1 hj with h | h
  · right
    apply Subtype.ext
    simp only [cubeRet, hmax]
    rw [show (u j : ℝ) - 1 / 2 = v j from rfl, h, Set.projIcc_of_right_le]
    · rfl
    · rw [mul_comm, ← div_div, div_self hpos.ne']; norm_num
  · left
    apply Subtype.ext
    simp only [cubeRet, hmax]
    rw [show (u j : ℝ) - 1 / 2 = v j from rfl, h, Set.projIcc_of_le_left]
    · rfl
    · rw [neg_div, mul_comm, ← div_div, div_self hpos.ne']; norm_num

/-- The collar homotopy. At time `s`, a map `p : Iⁿ → X` is first pushed to the boundary
along `cubeRet` and then contracted by `H` up to time `s·2(1 - cubeRad)`. -/
noncomputable def collapseHom {X : Type*} [TopologicalSpace X] {x₀ : X}
    (H : (ContinuousMap.id X).Homotopy (ContinuousMap.const X x₀)) {n : ℕ}
    (p : C(Fin n → unitInterval, X)) : C(unitInterval × (Fin n → unitInterval), X) :=
  ⟨fun su => H (Set.projIcc 0 1 zero_le_one ((su.1 : ℝ) * (2 * (1 - cubeRad su.2))),
      p fun j => Set.projIcc 0 1 zero_le_one
        ((1 - (su.1 : ℝ)) * (su.2 j : ℝ) + (su.1 : ℝ) * (cubeRet su.2 j : ℝ))), by
    refine H.continuous.comp (Continuous.prodMk ?_ (p.continuous.comp (continuous_pi fun j => ?_)))
    · exact continuous_projIcc.comp (continuous_subtype_val.comp continuous_fst |>.mul
        (continuous_const.mul (continuous_const.sub ((continuous_cubeRad n).comp continuous_snd))))
    · exact continuous_projIcc.comp (((continuous_const.sub
        (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_subtype_val.comp ((continuous_apply j).comp continuous_snd))).add
        ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp
          ((continuous_apply j).comp ((continuous_cubeRet n).comp continuous_snd)))))⟩

/-- The end of the collar homotopy. -/
noncomputable def collapse {X : Type*} [TopologicalSpace X] {x₀ : X}
    (H : (ContinuousMap.id X).Homotopy (ContinuousMap.const X x₀)) {n : ℕ}
    (p : C(Fin n → unitInterval, X)) : C(Fin n → unitInterval, X) :=
  (collapseHom H p).comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _))

theorem homotopicRel_collapse {X : Type*} [TopologicalSpace X] {x₀ : X}
    (H : (ContinuousMap.id X).Homotopy (ContinuousMap.const X x₀)) {n : ℕ}
    (p : C(Fin n → unitInterval, X)) :
    p.HomotopicRel (collapse H p) (Cube.boundary (Fin n)) :=
  ⟨{ toFun := collapseHom H p
     continuous_toFun := (collapseHom H p).continuous
     map_zero_left := fun u => by
       simp only [collapseHom, ContinuousMap.coe_mk, Set.Icc.coe_zero, zero_mul, sub_zero, one_mul,
         add_zero, Set.projIcc_val]
       rw [show Set.projIcc (0 : ℝ) 1 zero_le_one 0 = 0 from Set.projIcc_left _]
       exact H.apply_zero _
     map_one_left := fun _ => rfl
     prop' := fun s u hu => by
       simp only [ContinuousMap.coe_mk, collapseHom, cubeRad_eq_one hu, cubeRet_of_mem_boundary hu,
         sub_self, mul_zero]
       rw [show Set.projIcc (0 : ℝ) 1 zero_le_one 0 = 0 from Set.projIcc_left _, H.apply_zero]
       simp only [ContinuousMap.id_apply]
       congr 1
       funext j
       rw [← add_mul, sub_add_cancel, one_mul, Set.projIcc_val] }⟩

theorem collapse_apply {X : Type*} [TopologicalSpace X] {x₀ : X}
    (H : (ContinuousMap.id X).Homotopy (ContinuousMap.const X x₀)) {n : ℕ}
    (p : C(Fin n → unitInterval, X)) (u : Fin n → unitInterval) :
    collapse H p u = H (Set.projIcc 0 1 zero_le_one (2 * (1 - cubeRad u)), p (cubeRet u)) := by
  change H (Set.projIcc 0 1 zero_le_one (((1 : unitInterval) : ℝ) * (2 * (1 - cubeRad u))),
    p fun j => Set.projIcc 0 1 zero_le_one ((1 - ((1 : unitInterval) : ℝ)) * (u j : ℝ) +
      ((1 : unitInterval) : ℝ) * (cubeRet u j : ℝ))) = _
  simp only [Set.Icc.coe_one, one_mul, sub_self, zero_mul, zero_add, Set.projIcc_val]

theorem collapse_eq {X : Type*} [TopologicalSpace X] {x₀ : X}
    (H : (ContinuousMap.id X).Homotopy (ContinuousMap.const X x₀)) {n : ℕ} {z : X}
    (p q : Ω^ (Fin n) X z) : collapse H p.1 = collapse H q.1 := by
  ext u
  rw [collapse_apply, collapse_apply]
  by_cases h : cubeRad u ≤ 1 / 2
  · rw [Set.projIcc_of_right_le _ (by linarith)]
    exact (H.apply_one (p.1 (cubeRet u))).trans (H.apply_one (q.1 (cubeRet u))).symm
  · push Not at h
    rw [p.2 _ (cubeRet_mem_boundary h), q.2 _ (cubeRet_mem_boundary h)]

/-- A space whose identity is homotopic to a constant map has trivial homotopy groups at
every basepoint. -/
theorem subsingleton_homotopyGroup {X : Type*} [TopologicalSpace X] {x₀ : X}
    (H : (ContinuousMap.id X).Homotopy (ContinuousMap.const X x₀)) (n : ℕ) (z : X) :
    Subsingleton (π_ n X z) :=
  ⟨fun a b => Quotient.inductionOn₂ (s₁ := GenLoop.Homotopic.setoid (Fin n) z)
    (s₂ := GenLoop.Homotopic.setoid (Fin n) z) a b fun p q => Quotient.sound
      ((homotopicRel_collapse H p.1).trans
        ((collapse_eq H p q).symm ▸ (homotopicRel_collapse H q.1).symm))⟩

theorem subsingleton_zerothHomotopy {X : Type*} [TopologicalSpace X] {x₀ : X}
    (H : (ContinuousMap.id X).Homotopy (ContinuousMap.const X x₀)) :
    Subsingleton (ZerothHomotopy X) :=
  ⟨fun a b => by
    obtain ⟨a, rfl⟩ := ZerothHomotopy.mk_surjective a
    obtain ⟨b, rfl⟩ := ZerothHomotopy.mk_surjective b
    exact ZerothHomotopy.sound ((H.evalAt a).trans (H.evalAt b).symm)⟩

/-- The one-point space contracts onto its point. -/
def punitContraction :
    (ContinuousMap.id PUnit.{u + 1}).Homotopy (ContinuousMap.const PUnit.{u + 1} PUnit.unit) where
  toFun _ := PUnit.unit
  map_zero_left _ := rfl
  map_one_left _ := rfl

/-- A map with nonempty source between spaces whose `π₀` and `πₙ` are all trivial is a weak
homotopy equivalence. -/
theorem isWeakHomotopyEquiv_of_subsingleton {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) (x₀ : X) (hX : Subsingleton (ZerothHomotopy X))
    (hY : Subsingleton (ZerothHomotopy Y)) (hXn : ∀ n x, Subsingleton (π_ n X x))
    (hYn : ∀ n y, Subsingleton (π_ n Y y)) : f.IsWeakHomotopyEquiv :=
  ⟨⟨fun a b _ => Subsingleton.elim a b, fun _ => ⟨.mk x₀, Subsingleton.elim _ _⟩⟩,
    fun n x => ⟨fun a b _ => (hXn n x).elim a b,
      fun _ => ⟨Quot.mk _ GenLoop.const, (hYn n (f x)).elim _ _⟩⟩⟩

/-- The identity is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquiv_id (X : Type*) [TopologicalSpace X] :
    (ContinuousMap.id X).IsWeakHomotopyEquiv := by
  refine ⟨⟨fun a b hab => ?_, fun a => ⟨a, ?_⟩⟩, fun n x => ⟨fun a b hab => ?_, fun a => ⟨a, ?_⟩⟩⟩
  · induction a
    induction b
    exact hab
  · induction a
    rfl
  · revert hab
    exact Quotient.inductionOn₂ (s₁ := GenLoop.Homotopic.setoid (Fin n) x)
      (s₂ := GenLoop.Homotopic.setoid (Fin n) x) a b fun _ _ h => h
  · exact Quotient.inductionOn (s := GenLoop.Homotopic.setoid (Fin n) x) a fun _ => rfl

/-- A composite of weak homotopy equivalences is one. -/
theorem isWeakHomotopyEquiv_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {g : C(Y, Z)} {f : C(X, Y)} (hg : g.IsWeakHomotopyEquiv)
    (hf : f.IsWeakHomotopyEquiv) : (g.comp f).IsWeakHomotopyEquiv := by
  refine ⟨?_, fun n x => ?_⟩
  · convert hg.1.comp hf.1 using 1
    funext a
    induction a
    rfl
  · have e : (Quotient.map' (s₁ := GenLoop.Homotopic.setoid (Fin n) x)
        (s₂ := GenLoop.Homotopic.setoid (Fin n) (g (f x)))
        (fun p => (⟨(g.comp f).comp p.1, fun t ht => congrArg (g.comp f) (p.2 t ht)⟩ :
          Ω^ (Fin n) Z (g (f x))))
        (fun _ _ ⟨H⟩ => ⟨H.compContinuousMap (g.comp f)⟩) : π_ n X x → π_ n Z (g (f x))) =
        (Quotient.map' (s₁ := GenLoop.Homotopic.setoid (Fin n) (f x))
          (s₂ := GenLoop.Homotopic.setoid (Fin n) (g (f x)))
          (fun p => (⟨g.comp p.1, fun t ht => congrArg g (p.2 t ht)⟩ : Ω^ (Fin n) Z (g (f x))))
          (fun _ _ ⟨H⟩ => ⟨H.compContinuousMap g⟩)) ∘
        (Quotient.map' (s₁ := GenLoop.Homotopic.setoid (Fin n) x)
          (s₂ := GenLoop.Homotopic.setoid (Fin n) (f x))
          (fun p => (⟨f.comp p.1, fun t ht => congrArg f (p.2 t ht)⟩ : Ω^ (Fin n) Y (f x)))
          (fun _ _ ⟨H⟩ => ⟨H.compContinuousMap f⟩)) := by
      funext a
      exact Quotient.inductionOn (s := GenLoop.Homotopic.setoid (Fin n) x) a fun _ => rfl
    exact (congrArg Function.Bijective e).mpr ((hg.2 n (f x)).comp (hf.2 n x))

theorem isOpen_ideal {R : Type*} [CommRing R] (I : Ideal R) :
    IsOpen[I.adicTopology] (I : Set R) := by
  let := I.adicTopology
  refine isOpen_iff_mem_nhds.mpr fun x hx => (I.hasBasis_nhds_adic x).mem_iff.mpr ⟨1, trivial, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact I.add_mem hx (by simpa using hy)

theorem mem_of_isOpen_top_adic {R : Type*} [CommRing R] {s : Set R}
    (hs : IsOpen[(⊤ : Ideal R).adicTopology] s) {y : R} (hy : y ∈ s) (x : R) : x ∈ s := by
  let := (⊤ : Ideal R).adicTopology
  obtain ⟨n, -, hn⟩ := ((⊤ : Ideal R).hasBasis_nhds_adic y).mem_iff.mp (hs.mem_nhds hy)
  exact hn ⟨x - y, by simp [Ideal.top_pow], by simp⟩

theorem one_mem_of_top_adic {R : Type*} [CommRing R] (I : Ideal R)
    (h : @IsIdealOfDefinition R _ (⊤ : Ideal R).adicTopology I) : (1 : R) ∈ I := by
  have e : (⊤ : Ideal R).adicTopology = I.adicTopology := h.2
  have ho := isOpen_ideal I
  rw [← e] at ho
  exact mem_of_isOpen_top_adic ho I.zero_mem 1

theorem continuous_bot_adic {R : Type*} [CommRing R] (f : R → R) :
    @Continuous R R (⊥ : Ideal R).adicTopology (⊥ : Ideal R).adicTopology f := by
  let := (⊥ : Ideal R).adicTopology
  have := (⊥ : Ideal R).nonarchimedean
  have : DiscreteTopology R := is_bot_adic_iff.mp rfl
  exact continuous_of_discreteTopology

/-- Characterisation: the `I`-adic topology of a finitely generated ideal `I` is adic. -/
theorem isAdicTopology_adicTopology {R : Type*} [CommRing R] (I : Ideal R) (hI : I.FG) :
    @IsAdicTopology R _ I.adicTopology :=
  ⟨I, hI, rfl⟩

/-- Non-instance: the unit ideal is not an ideal of definition of the discrete topology on `ℤ`
(its adic topology is the indiscrete one). -/
theorem not_isIdealOfDefinition_top_discrete :
    ¬ @IsIdealOfDefinition ℤ _ ⊥ (⊤ : Ideal ℤ) := by
  intro h
  have e : (⊥ : TopologicalSpace ℤ) = (⊤ : Ideal ℤ).adicTopology := h.2
  have ho : IsOpen[(⊤ : Ideal ℤ).adicTopology] ({0} : Set ℤ) := by
    rw [← e]; exact @isOpen_discrete ℤ ⊥ ⟨rfl⟩ _
  have h1 := mem_of_isOpen_top_adic ho (Set.mem_singleton 0) 1
  simp at h1

/-- Degenerate: the discrete topology on `ℤ` is adic, with ideal of definition `(0)`. -/
theorem isAdicTopology_discrete_int : @IsAdicTopology ℤ _ ⊥ := by
  let : TopologicalSpace ℤ := ⊥
  have : DiscreteTopology ℤ := ⟨rfl⟩
  exact ⟨⊥, fg_bot ℤ, is_bot_adic_iff.mpr inferInstance⟩

/-- Every element of an ideal of definition is topologically nilpotent. -/
theorem isTopologicallyNilpotent_of_mem {R : Type*} [CommRing R] [TopologicalSpace R]
    {I : Ideal R} (hI : IsIdealOfDefinition I) {x : R} (hx : x ∈ I) :
    IsTopologicallyNilpotent x := by
  unfold IsTopologicallyNilpotent
  rw [hI.2.hasBasis_nhds_zero.tendsto_right_iff]
  intro n _
  filter_upwards [Filter.eventually_ge_atTop n] with m hm
  exact Ideal.pow_le_pow_right hm (Ideal.pow_mem_pow hx m)

/-- Non-instance: in a nonzero ring with the discrete (`(0)`-adic) topology, `1` is not
topologically nilpotent (`1ⁿ = 1` never reaches the open neighbourhood `{0}` of `0`). -/
theorem not_isTopologicallyNilpotent_one (R : Type*) [CommRing R] [TopologicalSpace R]
    [DiscreteTopology R] [Nontrivial R] : ¬ IsTopologicallyNilpotent (1 : R) := by
  intro h
  unfold IsTopologicallyNilpotent at h
  rw [nhds_discrete, Filter.tendsto_pure] at h
  obtain ⟨n, hn⟩ := h.exists
  simp at hn

/-- Degenerate: every `E∞`-ring has a module, the zero module. -/
theorem nonempty_ringSpaceHomotopyModule (A : EInfinityRingSpace P) :
    Nonempty A.RingSpaceHomotopyModule :=
  ⟨zeroModule A⟩

/-- Characterisation: if `0` and `1` lie in one path component of `A` (`π₀A = 0`), every level of
every `A`-module is path-connected. -/
theorem joined_base_of_joined_zero_one {A : EInfinityRingSpace P} (h : Joined A.zero A.one)
    (M : A.RingSpaceHomotopyModule) (i : ℕ) (y : M.seq.space i) : Joined y (M.seq.base i) := by
  obtain ⟨γ⟩ := h
  obtain ⟨H1⟩ := M.act_one i
  obtain ⟨H0⟩ := M.act_zero i
  have h' : Joined (M.act i (A.zero, y)) (M.act i (A.one, y)) :=
    ⟨γ.map (f := fun a => M.act i (a, y))
      ((M.act i).continuous.comp (continuous_id.prodMk continuous_const))⟩
  have h1 : Joined (M.act i (A.one, y)) y := ⟨H1.evalAt y⟩
  have h0 : Joined (M.act i (A.zero, y)) (M.seq.base i) := ⟨H0.evalAt y⟩
  exact (h1.symm.trans h'.symm).trans h0

/-- Degenerate: the zero module is discrete (`πₙ = 0` for every `n`, in particular `n ≠ 0`). -/
theorem zeroModule_isDiscrete (A : EInfinityRingSpace P) : (zeroModule A).IsDiscrete :=
  fun _ _ => ⟨fun a b => by
    obtain ⟨a, rfl⟩ := Quot.exists_rep a
    obtain ⟨b, rfl⟩ := Quot.exists_rep b
    exact congrArg (Quot.mk _) (Subtype.ext (ContinuousMap.ext fun _ => Subsingleton.elim _ _))⟩

/-- Characterisation: levelwise weak equivalences contain the identities. -/
theorem levelwiseWeakEquivalences_containsIdentities (A : EInfinityRingSpace P) :
    (RingSpaceHomotopyModule.levelwiseWeakEquivalences (A := A)).ContainsIdentities :=
  ⟨fun _ _ => isWeakHomotopyEquiv_id _⟩

/-- Characterisation: levelwise weak equivalences are closed under composition. -/
theorem levelwiseWeakEquivalences_comp {A : EInfinityRingSpace P}
    {M N L : A.RingSpaceHomotopyModule} (g : N.Hom L) (f : M.Hom N)
    (hg : RingSpaceHomotopyModule.levelwiseWeakEquivalences g)
    (hf : RingSpaceHomotopyModule.levelwiseWeakEquivalences f) :
    RingSpaceHomotopyModule.levelwiseWeakEquivalences (RingSpaceHomotopyModule.Hom.comp g f) :=
  fun i => isWeakHomotopyEquiv_comp (hg i) (hf i)

/-- If `0` and `1` lie in one path component of `A`, the identity of every level of every
`A`-module is homotopic to the constant map at the basepoint, `id ≃ 1·(-) ≃ 0·(-) ≃ ∗`. -/
theorem homotopic_id_const_of_joined_zero_one {A : EInfinityRingSpace P} (h : Joined A.zero A.one)
    (M : A.RingSpaceHomotopyModule) (i : ℕ) :
    (ContinuousMap.id (M.seq.space i)).Homotopic (ContinuousMap.const _ (M.seq.base i)) := by
  obtain ⟨γ⟩ := h
  refine (M.act_one i).symm.trans (.trans ⟨?_⟩ (M.act_zero i))
  exact
    { toFun := fun ty => M.act i (γ.symm ty.1, ty.2)
      continuous_toFun := (M.act i).continuous.comp
        ((γ.symm.continuous.comp continuous_fst).prodMk continuous_snd)
      map_zero_left := fun y => by simp
      map_one_left := fun y => by simp }

/-- Characterisation: if `0` and `1` lie in one path component of `A` (`π₀A = 0`), every level of
every `A`-module is weakly contractible. -/
theorem isWeakHomotopyEquiv_const_of_joined_zero_one {A : EInfinityRingSpace P}
    (h : Joined A.zero A.one) (M : A.RingSpaceHomotopyModule) (i : ℕ) :
    (ContinuousMap.const (M.seq.space i) PUnit.unit.{u + 1}).IsWeakHomotopyEquiv := by
  obtain ⟨H⟩ := homotopic_id_const_of_joined_zero_one h M i
  exact isWeakHomotopyEquiv_of_subsingleton _ (M.seq.base i) (subsingleton_zerothHomotopy H)
    (subsingleton_zerothHomotopy punitContraction) (subsingleton_homotopyGroup H)
    (subsingleton_homotopyGroup punitContraction)

/-- Characterisation: if `0` and `1` lie in one path component of `A`, every `A`-module is
discrete. -/
theorem isDiscrete_of_joined_zero_one {A : EInfinityRingSpace P} (h : Joined A.zero A.one)
    (M : A.RingSpaceHomotopyModule) : M.IsDiscrete := fun n _ => by
  obtain ⟨H⟩ := homotopic_id_const_of_joined_zero_one h M ((-n).toNat + 2)
  exact subsingleton_homotopyGroup H _ _

/-- Characterisation: if `0` and `1` lie in one path component of `A`, every map of `A`-modules
is a levelwise weak equivalence. -/
theorem levelwiseWeakEquivalences_of_joined_zero_one {A : EInfinityRingSpace P}
    (h : Joined A.zero A.one) {M N : A.RingSpaceHomotopyModule} (f : M ⟶ N) :
    RingSpaceHomotopyModule.levelwiseWeakEquivalences f := fun i => by
  obtain ⟨H⟩ := homotopic_id_const_of_joined_zero_one h M i
  obtain ⟨H'⟩ := homotopic_id_const_of_joined_zero_one h N i
  exact isWeakHomotopyEquiv_of_subsingleton _ (M.seq.base i) (subsingleton_zerothHomotopy H)
    (subsingleton_zerothHomotopy H') (subsingleton_homotopyGroup H) (subsingleton_homotopyGroup H')

/-- Degenerate: the zero module is `(x)`-complete for every `x`. -/
theorem zeroModule_isCompleteAt (A : EInfinityRingSpace P) (a : A.carrier) :
    (zeroModule A).IsCompleteAt a := fun i => by
  have : Subsingleton ((zeroModule A).towerLimit a i) :=
    ⟨fun p q => Subtype.ext (Prod.ext (funext fun _ => Subsingleton.elim (α := PUnit.{u + 1}) _ _)
      (funext fun _ => ContinuousMap.ext fun _ => Subsingleton.elim (α := PUnit.{u + 1}) _ _))⟩
  exact isWeakHomotopyEquiv_const
    ⟨(fun _ => PUnit.unit, fun _ => ContinuousMap.const _ PUnit.unit), fun _ => ⟨rfl, rfl⟩⟩

/-- A module that is `(1)`-complete has weakly contractible levels (`1` acts as the
identity up to homotopy, so the tower of multiplications by `1` has limit `M`, and `M` vanishes):
`Mᵢ` is a retract of the level-`i` limit of the tower. -/
theorem isWeakHomotopyEquiv_of_isCompleteAt_one {A : EInfinityRingSpace P}
    (M : A.RingSpaceHomotopyModule) (h : M.IsCompleteAt A.one) (i : ℕ) :
    (ContinuousMap.const (M.seq.space i) PUnit.unit.{u + 1}).IsWeakHomotopyEquiv := by
  obtain ⟨H⟩ := M.act_one i
  let Hc : C(M.seq.space i, C(unitInterval, M.seq.space i)) :=
    (H.toContinuousMap.comp ContinuousMap.prodSwap).curry
  let s : C(M.seq.space i, M.towerLimit A.one i) :=
    ⟨fun y => ⟨(fun _ => y, fun _ => Hc y), fun _ => ⟨H.apply_zero y, H.apply_one y⟩⟩,
      ((continuous_pi fun _ => continuous_id).prodMk
        (continuous_pi fun _ => Hc.continuous)).subtype_mk _⟩
  let r : C(M.towerLimit A.one i, M.seq.space i) :=
    ⟨fun p => p.1.1 0, (continuous_apply 0).comp (continuous_fst.comp continuous_subtype_val)⟩
  exact isWeakHomotopyEquiv_const_of_retract s r (fun _ => rfl) (M.seq.base i) (h i)

variable (P) in
/-- A discrete ring `R` with the `I`-adic topology on `π₀R = R`, `I` finitely generated. -/
abbrev adicIdeal (R : Type u) [CommRing R] (I : Ideal R) (hI : I.FG) : AdicEInfinityRing P :=
  adicOf P R I.adicTopology (isAdicTopology_adicTopology I hI)

/-- Non-instance: for a nonzero ring `R`, the identity is not a map of adic `E∞`-rings from `R`
with the indiscrete (`(1)`-adic) topology to `R` with the discrete (`(0)`-adic) topology. -/
theorem not_hom_top_bot (P : Operad.EInfinityPair.{u}) (R : Type u) [CommRing R] [Nontrivial R] :
    ∀ f : (adicIdeal P R ⊤ (fg_top R)).Hom (adicIdeal P R ⊥ (fg_bot R)),
      ∃ x : R, f.1.toContinuousMap (toC P x) ≠ toC P x := by
  intro f
  by_contra hne
  push Not at hne
  have hc : @Continuous R R (⊤ : Ideal R).adicTopology (⊥ : Ideal R).adicTopology
      (fun x : R => x) := by
    have h := f.2
    rwa [show f.1.pi0Map _ _ = (fun x : R => x) from funext hne] at h
  obtain ⟨hpre⟩ := hc
  have h1 := mem_of_isOpen_top_adic (hpre _ (isOpen_ideal (⊥ : Ideal R))) (y := 0) (by simp) 1
  simp at h1

/-- Instance: the identity is a map of adic `E∞`-rings from the discrete to the indiscrete
topology. -/
theorem exists_hom_bot_top (P : Operad.EInfinityPair.{u}) (R : Type u) [CommRing R] :
    ∃ f : (adicIdeal P R ⊥ (fg_bot R)).Hom (adicIdeal P R ⊤ (fg_top R)),
      ∀ x : R, f.1.toContinuousMap (toC P x) = toC P x := by
  refine ⟨⟨homId (ofCommRing P R), continuous_def.mpr fun s hs => ?_⟩, fun _ => rfl⟩
  rcases s.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · simp
  · rw [Set.eq_univ_of_forall (mem_of_isOpen_top_adic hs hy)]
    simp

/-- Characterisation: `π₀` of the identity map of `E∞`-rings is the identity. -/
theorem pi0Map_id (A : EInfinityRingSpace P) (R : A.Pi0Ring) :
    (Hom.id A).pi0Map R R = _root_.id := by
  funext x
  change R.equiv.symm (ZerothHomotopy.lift _ _ (R.equiv x)) = x
  conv_rhs => rw [← R.equiv.symm_apply_apply x]
  congr 1
  generalize R.equiv x = q
  induction q
  rfl

/-- Characterisation: `π₀(g ∘ f) = π₀g ∘ π₀f`. -/
theorem pi0Map_comp {A B C : EInfinityRingSpace P} (g : Hom B C) (f : Hom A B)
    (R : A.Pi0Ring) (S : B.Pi0Ring) (T : C.Pi0Ring) :
    (g.comp f).pi0Map R T = g.pi0Map S T ∘ f.pi0Map R S := by
  funext x
  simp only [Hom.pi0Map, Function.comp_apply, Equiv.apply_symm_apply]
  generalize R.equiv x = q
  induction q
  rfl

/-- Characterisation: if `π₀f` and `π₀g` are continuous, so is `π₀(g ∘ f)`, i.e. maps with
continuous `π₀` compose (`CAlg^ad` is closed under composition in `CAlg`). -/
theorem continuous_pi0Map_comp {A B C : EInfinityRingSpace P} {g : Hom B C} {f : Hom A B}
    {R : A.Pi0Ring} {S : B.Pi0Ring} {T : C.Pi0Ring} [TopologicalSpace R.ring]
    [TopologicalSpace S.ring] [TopologicalSpace T.ring] (hg : Continuous (g.pi0Map S T))
    (hf : Continuous (f.pi0Map R S)) : Continuous ((g.comp f).pi0Map R T) := by
  rw [pi0Map_comp g f R S T]
  exact hg.comp hf

/-- `ℤ × ℤ`, discrete, as an adic `E∞`-algebra over itself. -/
def prodAlg (P : Operad.EInfinityPair.{0}) : AdicEInfinityAlgebra (ofCommRing P (ℤ × ℤ)) where
  toAdicEInfinityRing :=
    adicOf P (ℤ × ℤ) (⊥ : Ideal (ℤ × ℤ)).adicTopology (isAdicTopology_adicTopology ⊥ (fg_bot _))
  unit := homId _

/-- Non-instance: the swap of `ℤ × ℤ` is not a map of adic `E∞`-algebras over `ℤ × ℤ`. -/
theorem not_exists_hom_swap (P : Operad.EInfinityPair.{0}) :
    ¬ ∃ f : (prodAlg P).Hom (prodAlg P), f.toAdicHom.1.toContinuousMap =
      (ofRingHom (P := P) (RingEquiv.prodComm (R := ℤ) (S := ℤ)).toRingHom).toContinuousMap := by
  rintro ⟨f, hf⟩
  let x : (ofCommRing P (ℤ × ℤ)).carrier := ((1 : ℤ), (0 : ℤ))
  have hev : Continuous fun h : Hom (ofCommRing P (ℤ × ℤ)) (ofCommRing P (ℤ × ℤ)) =>
      h.toContinuousMap x :=
    (continuous_eval_const x).comp continuous_induced_dom
  have h10 := eq_of_joined (X := (ofCommRing P (ℤ × ℤ)).carrier) ⟨f.path.map hev⟩
  change f.toAdicHom.1.toContinuousMap x = x at h10
  rw [hf] at h10
  change ((0 : ℤ), (1 : ℤ)) = ((1 : ℤ), (0 : ℤ)) at h10
  simp at h10

/-- `ℤ × ℤ`, discrete, as an adic `E∞`-algebra over `ℤ` through the diagonal. -/
def diagAlg (P : Operad.EInfinityPair.{0}) : AdicEInfinityAlgebra (ofCommRing P ℤ) where
  toAdicEInfinityRing :=
    adicOf P (ℤ × ℤ) (⊥ : Ideal (ℤ × ℤ)).adicTopology (isAdicTopology_adicTopology ⊥ (fg_bot _))
  unit := ofRingHom ((RingHom.id ℤ).prod (RingHom.id ℤ))

/-- Instance: the swap of `ℤ × ℤ` IS a map of adic `E∞`-algebras over `ℤ` when `ℤ × ℤ` is an
algebra through the diagonal, with the constant path (`swap ∘ diag = diag`). Contrast
`not_exists_hom_swap`, where the structure map is the identity of `ℤ × ℤ`. -/
theorem exists_hom_swap_diag (P : Operad.EInfinityPair.{0}) :
    ∃ f : (diagAlg P).Hom (diagAlg P), f.toAdicHom.1.toContinuousMap =
      (ofRingHom (P := P) (RingEquiv.prodComm (R := ℤ) (S := ℤ)).toRingHom).toContinuousMap :=
  ⟨⟨⟨ofRingHom (RingEquiv.prodComm (R := ℤ) (S := ℤ)).toRingHom,
    continuous_bot_adic (R := ℤ × ℤ) _⟩, Path.refl _⟩, rfl⟩

/-- Non-instance: a nonzero ring `R` with the indiscrete (`(1)`-adic) topology is not complete:
`1` lies in every ideal of definition, and `R` is not `(1)`-complete. -/
theorem not_isComplete_top (P : Operad.EInfinityPair.{u}) (R : Type u) [CommRing R]
    [Nontrivial R] : ¬ (adicIdeal P R ⊤ (fg_top R)).IsComplete := by
  rintro ⟨I, hI, M, ⟨e, -, he, -, -, -⟩, hM⟩
  have h1 : (1 : R) ∈ I := one_mem_of_top_adic I hI
  have hc : M.IsCompleteAt (ofCommRing P R).one :=
    hM 1 h1 _ (congrArg ZerothHomotopy.mk (ofCommRing_one R))
  have hw := isWeakHomotopyEquiv_of_isCompleteAt_one M hc 0
  have hj : ZerothHomotopy.mk (e (toC P 0)) = ZerothHomotopy.mk (e (toC P 1)) := hw.1.1 rfl
  have h01 : ZerothHomotopy.mk (toC P 0) = ZerothHomotopy.mk (toC P 1) :=
    @he.1.1 (.mk (toC P 0)) (.mk (toC P 1)) hj
  obtain ⟨γ⟩ := Quotient.exact h01
  exact zero_ne_one (α := R) (eq_of_joined (X := (ofCommRing P R).carrier) ⟨γ⟩)

/-- Degenerate: the zero ring, with its only topology, is a complete adic `E∞`-ring. -/
theorem isComplete_zero (P : Operad.EInfinityPair.{u}) :
    (adicOf P PUnit.{u + 1} (⊥ : Ideal PUnit.{u + 1}).adicTopology
      (isAdicTopology_adicTopology ⊥ (fg_bot _))).IsComplete := by
  refine ⟨⊥, ⟨fg_bot _, rfl⟩, zeroModule _, ⟨ContinuousMap.const _ PUnit.unit,
    Classical.choice ((P.isEInfinity_mul.2 2).elim fun g _ => ⟨g PUnit.unit⟩),
    isWeakHomotopyEquiv_const (X := PUnit.{u + 1}) PUnit.unit, rfl,
    homotopic_of_eq (ContinuousMap.ext fun _ => rfl), fun _ => ⟨fun a b => ?_⟩⟩,
    fun _ _ a _ => zeroModule_isCompleteAt _ a⟩
  obtain ⟨a, rfl⟩ := ZerothHomotopy.mk_surjective a
  obtain ⟨b, rfl⟩ := ZerothHomotopy.mk_surjective b
  rfl

/-- `π₀ℝ = 0`, the zero ring, for `ℝ` with its Euclidean topology. -/
def pi0Real (P : Operad.EInfinityPair.{0}) : (ofTopologicalRing P ℝ).Pi0Ring where
  ring := CommRingCat.of PUnit
  equiv :=
    { toFun := fun _ => ZerothHomotopy.mk (show ℝ from 0)
      invFun := fun _ => PUnit.unit
      left_inv := fun _ => rfl
      right_inv := fun q => zerothHomotopy_real_eq _ q }
  map_add _ _ := zerothHomotopy_real_eq _ _
  map_mul _ _ := zerothHomotopy_real_eq _ _

/-- `ℝ` (Euclidean topology) as an adic `E∞`-ring, `π₀ℝ = 0` with its only topology. -/
def adicReal (P : Operad.EInfinityPair.{0}) : AdicEInfinityRing P where
  ring := ofTopologicalRing P ℝ
  pi0 := pi0Real P
  top := (⊥ : Ideal (pi0Real P).ring).adicTopology
  isAdicTopology := isAdicTopology_adicTopology (R := (pi0Real P).ring) ⊥ (fg_bot _)

/-- Instance: `ℝ` with its Euclidean topology, not a point, is a complete adic `E∞`-ring: the
weak homotopy equivalence `ℝ → ∗` exhibits the zero module as `ℝ` regarded as a module over
itself (`IsSelf` asks for a weak equivalence, not a homeomorphism). -/
theorem isComplete_real (P : Operad.EInfinityPair.{0}) : (adicReal P).IsComplete := by
  refine ⟨⊥, ⟨fg_bot _, rfl⟩, zeroModule _, ⟨ContinuousMap.const _ PUnit.unit,
    Classical.choice ((P.isEInfinity_mul.2 2).elim fun g _ => ⟨g PUnit.unit⟩),
    isWeakHomotopyEquiv_const_real, rfl,
    homotopic_of_eq (ContinuousMap.ext fun _ => rfl), fun _ => ⟨fun a b => ?_⟩⟩,
    fun _ _ a _ => zeroModule_isCompleteAt _ a⟩
  obtain ⟨a, rfl⟩ := ZerothHomotopy.mk_surjective a
  obtain ⟨b, rfl⟩ := ZerothHomotopy.mk_surjective b
  rfl

end AdicSanity
