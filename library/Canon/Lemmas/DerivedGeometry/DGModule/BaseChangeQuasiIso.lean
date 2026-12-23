import Canon.Lemmas.DerivedGeometry.DGModule.BaseChangeHom
import Canon.Lemmas.DerivedGeometry.DGModule.CylinderFactor

/-!
# Base change of quasi-isomorphisms of semifree modules

An acyclic semifree module is contractible, so its base change along any map of dg algebras is
acyclic.  Applied to cones, this says that base change preserves quasi-isomorphisms between
semifree modules.

## Main results

* `DerivedGeometry.SemifreeModule.exists_contraction`;
* `DerivedGeometry.SemifreeModule.quasiIsomorphisms_baseChangeHom`.
-/

universe u v

open CategoryTheory

namespace DerivedGeometry.SemifreeModule

variable {k : Type v} [CommRing k] {A B : DGAlgCat.{u} k}

/-- The involution is an involution. -/
theorem twist_twist (a : A.carrier) : Twist.twist A (Twist.twist A a) = a := by
  rw [Twist.twist_eq_twistPow, Twist.twist_eq_twistPow, Twist.twistPow_twistPow_self]

/-- The degree one map with given values on the generators, with the sign of the involution. -/
theorem linearCombination_twist_mem (K : SemifreeModule A) {v : K.basis → K.toDGModule.carrier}
    (hv : ∀ i, v i ∈ K.toDGModule.deg (K.degree i + 1)) {n : ℤ} {x : K.basis →₀ A.carrier}
    (hx : x ∈ K.degSubgroup n) :
    Finsupp.linearCombination A.carrier v (x.mapRange (Twist.twist A) (map_zero _)) ∈
      K.toDGModule.deg (n + 1) := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  refine sum_mem fun i _ => ?_
  have := K.toDGModule.smul_mem (Twist.twist_mem (hx i)) (hv i)
  rwa [show n - K.degree i + (K.degree i + 1) = n + 1 by ring] at this

/-- An acyclic semifree module has a contraction, given on the generators. -/
theorem exists_contraction (K : SemifreeModule A)
    (hK : ∀ n, ∀ x ∈ K.toDGModule.cycles n, x ∈ K.toDGModule.boundaries n) :
    ∃ v : K.basis → K.toDGModule.carrier, (∀ i, v i ∈ K.toDGModule.deg (K.degree i + 1)) ∧
      ∀ i, K.toDGModule.d (v i) + Finsupp.linearCombination A.carrier v
          ((K.differential i).mapRange (Twist.twist A) (map_zero _)) = (K.gen i).val := by
  classical
  let F : ∀ i : K.basis, (∀ j, K.rank j < K.rank i → K.toDGModule.carrier) →
      K.toDGModule.carrier := fun i r =>
    let u : K.basis → K.toDGModule.carrier := fun j => if h : K.rank j < K.rank i then r j h else 0
    let z : K.toDGModule.carrier := (K.gen i).val - Finsupp.linearCombination A.carrier u
      ((K.differential i).mapRange (Twist.twist A) (map_zero _))
    if h : ∃ w ∈ K.toDGModule.deg (K.degree i + 1), K.toDGModule.d w = z then h.choose else 0
  let v : K.basis → K.toDGModule.carrier := (InvImage.wf K.rank wellFounded_lt).fix F
  have hv : ∀ i, v i = F i fun j _ => v j := (InvImage.wf K.rank wellFounded_lt).fix_eq F
  suffices key : ∀ (n : ℕ) i, K.rank i = n → v i ∈ K.toDGModule.deg (K.degree i + 1) ∧
      K.toDGModule.d (v i) + Finsupp.linearCombination A.carrier v
          ((K.differential i).mapRange (Twist.twist A) (map_zero _)) = (K.gen i).val from
    ⟨v, fun i => (key _ i rfl).1, fun i => (key _ i rfl).2⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rintro i rfl
  let u : K.basis → K.toDGModule.carrier := fun j => if K.rank j < K.rank i then v j else 0
  have hu : ∀ j, u j ∈ K.toDGModule.deg (K.degree j + 1) := fun j => by
    by_cases h : K.rank j < K.rank i
    · rw [show u j = v j from if_pos h]
      exact (ih _ h j rfl).1
    · rw [show u j = 0 from if_neg h]
      exact zero_mem _
  have huv : Finsupp.linearCombination A.carrier u
      ((K.differential i).mapRange (Twist.twist A) (map_zero _)) =
      Finsupp.linearCombination A.carrier v
        ((K.differential i).mapRange (Twist.twist A) (map_zero _)) := by
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
    refine Finsupp.sum_congr fun j hj => congrArg _ (if_pos (K.rank_lt i j fun h0 => ?_))
    exact Finsupp.mem_support_iff.1 hj (by rw [Finsupp.mapRange_apply, h0, map_zero])
  let y := Finsupp.linearCombination A.carrier u
    ((K.differential i).mapRange (Twist.twist A) (map_zero _))
  have hy : y ∈ K.toDGModule.deg (K.degree i) := by
    have := K.linearCombination_twist_mem hu (n := K.degree i - 1) (x := K.differential i)
      (fun j => K.differential_mem i j)
    rwa [sub_add_cancel] at this
  have hz : K.toDGModule.d ((K.gen i).val - y) = 0 := by
    have h := d_linearCombination_twist (P := K.toDGModule) u (K.differential i)
    rw [K.differential_sq, Finsupp.mapRange_zero, map_zero, add_zero] at h
    rw [map_sub, d_gen, h]
    refine sub_eq_zero.2 ?_
    refine Eq.trans ?_
      (Finsupp.linearCombination_apply A.carrier _).symm
    conv_lhs => rw [← Finsupp.sum_single (K.differential i)]
    refine Finsupp.sum_congr fun j hj => ?_
    have hjr : K.rank j < K.rank i := K.rank_lt i j (Finsupp.mem_support_iff.1 hj)
    have e : K.toDGModule.d (u j) + Finsupp.linearCombination A.carrier u
        ((K.differential j).mapRange (Twist.twist A) (map_zero _)) = (K.gen j).val := by
      refine Eq.trans ?_ (ih _ hjr j rfl).2
      rw [show u j = v j from if_pos hjr]
      refine congrArg (fun t : K.toDGModule.carrier => K.toDGModule.d (v j) + t) ?_
      rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
      refine Finsupp.sum_congr fun l hl => congrArg _ (if_pos ((K.rank_lt j l fun h0 => ?_).trans hjr))
      exact Finsupp.mem_support_iff.1 hl (by rw [Finsupp.mapRange_apply, h0, map_zero])
    rw [e]
    change _ = (K.differential i j) • (Finsupp.single j (1 : A.carrier))
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  obtain ⟨w, hw, hdw⟩ := hK (K.degree i) _ ⟨sub_mem (H := K.toDGModule.deg (K.degree i)) (K.gen_mem i) hy, hz⟩
  have hex : ∃ w ∈ K.toDGModule.deg (K.degree i + 1),
      K.toDGModule.d w = (K.gen i).val - y := ⟨w, hw, hdw⟩
  have hvi : v i = hex.choose := (hv i).trans (dif_pos hex)
  obtain ⟨h1, h2⟩ := hex.choose_spec
  rw [hvi]
  exact ⟨h1, by rw [h2, ← huv]; exact sub_add_cancel _ _⟩

/-- The base change of an acyclic semifree module is acyclic. -/
theorem mem_boundaries_baseChange (φ : A ⟶ B) (K : SemifreeModule A)
    (hK : ∀ n, ∀ x ∈ K.toDGModule.cycles n, x ∈ K.toDGModule.boundaries n) {n : ℤ}
    {x : (K.baseChange φ).toDGModule.carrier} (hx : x ∈ (K.baseChange φ).toDGModule.cycles n) :
    x ∈ (K.baseChange φ).toDGModule.boundaries n := by
  obtain ⟨v, hv, hvd⟩ := K.exists_contraction hK
  let w : (K.baseChange φ).basis → (K.baseChange φ).toDGModule.carrier := fun i =>
    K.toBaseChange φ (v i)
  have hwd : ∀ i, (K.baseChange φ).toDGModule.d (w i) + Finsupp.linearCombination B.carrier w
      (((K.baseChange φ).differential i).mapRange (Twist.twist B) (map_zero _)) =
      ((K.baseChange φ).gen i).val := fun i => by
    refine Eq.trans ?_ (toBaseChange_gen φ i)
    refine Eq.trans ?_ (congrArg (K.toBaseChange φ) (hvd i))
    refine Eq.trans ?_ (map_add (K.toBaseChange φ) _ _).symm
    refine congrArg₂ (· + ·) (K.toBaseChange_d φ (v i)).symm ?_
    refine Eq.trans (congrArg (Finsupp.linearCombination B.carrier w) ?_)
      (K.map_extend φ (P := K.toDGModule) (Q := (K.baseChange φ).toDGModule)
        (K.toBaseChange φ) (K.toBaseChange_smul φ) v _).symm
    ext j
    exact (Twist.map_twist φ (K.differential i j)).symm
  let x' : (K.baseChange φ).basis →₀ B.carrier := x
  refine ⟨Finsupp.linearCombination B.carrier w (x'.mapRange (Twist.twist B) (map_zero _)),
    (K.baseChange φ).linearCombination_twist_mem (fun i => K.toBaseChange_mem φ (hv i)) hx.1, ?_⟩
  have h := d_linearCombination_twist (P := (K.baseChange φ).toDGModule) w x'
  rw [show extendD B (K.baseChange φ).differential x' = 0 from hx.2, Finsupp.mapRange_zero,
    map_zero, add_zero, funext hwd] at h
  refine h.trans ?_
  rw [Finsupp.linearCombination_apply]
  refine Eq.trans (Finsupp.sum_congr fun j _ => ?_) (Finsupp.sum_single x')
  change x' j • Finsupp.single j (1 : B.carrier) = _
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]

section Cone

variable {M N : SemifreeModule A} (f : M.toDGModule ⟶ N.toDGModule)

/-- The element of the cone with given parts in the target and in the shifted source. -/
noncomputable def conePair (y : N.basis →₀ A.carrier) (x : M.basis →₀ A.carrier) :
    N.basis ⊕ M.basis →₀ A.carrier :=
  Finsupp.mapDomain Sum.inl y + coneShift x

theorem conePair_inl (y : N.basis →₀ A.carrier) (x : M.basis →₀ A.carrier) (j : N.basis) :
    conePair y x (.inl j) = y j := by
  simp [conePair, coneShift, Finsupp.mapDomain_apply Sum.inl_injective,
    Finsupp.mapDomain_of_notMem_range]

theorem conePair_inr (y : N.basis →₀ A.carrier) (x : M.basis →₀ A.carrier) (i : M.basis) :
    conePair y x (.inr i) = Twist.twist A (x i) := by
  simp [conePair, coneShift, Finsupp.mapDomain_apply Sum.inr_injective,
    Finsupp.mapDomain_of_notMem_range]

theorem conePair_zero : conePair (0 : N.basis →₀ A.carrier) (0 : M.basis →₀ A.carrier) = 0 := by
  simp [conePair]

/-- The differential of the cone on a pair. -/
theorem extendD_conePair (y : N.basis →₀ A.carrier) (x : M.basis →₀ A.carrier) :
    extendD A (cone f).differential (conePair y x) =
      conePair (extendD A N.differential y + combMap f x) (-extendD A M.differential x) := by
  have hc : extendD A (coneDifferential f) (Finsupp.mapDomain Sum.inl y) =
      Finsupp.mapDomain Sum.inl (extendD A N.differential y) :=
    extendD_mapDomain (A := A) (Sum.inl : N.basis → N.basis ⊕ M.basis) N.differential
      (coneDifferential f) (fun _ => rfl) y
  change extendD A (coneDifferential f) (Finsupp.mapDomain Sum.inl y + coneShift x) =
    Finsupp.mapDomain Sum.inl _ + coneShift (-_)
  rw [map_add, hc, extendD_coneShift, Finsupp.mapDomain_add, map_neg]
  abel

/-- The parts of a pair are unique. -/
theorem conePair_injective {y y' : N.basis →₀ A.carrier} {x x' : M.basis →₀ A.carrier}
    (h : conePair y x = conePair y' x') : y = y' ∧ x = x' := by
  refine ⟨Finsupp.ext fun j => ?_, Finsupp.ext fun i => ?_⟩
  · rw [← conePair_inl y x j, h, conePair_inl]
  · rw [← twist_twist (x i), ← conePair_inr y x i, h, conePair_inr, twist_twist]

/-- Homogeneous parts give a homogeneous pair. -/
theorem conePair_mem {n : ℤ} {y : N.basis →₀ A.carrier} {x : M.basis →₀ A.carrier}
    (hy : y ∈ N.degSubgroup n) (hx : x ∈ M.degSubgroup (n - 1)) :
    conePair y x ∈ (cone f).degSubgroup n := by
  rintro (j | i)
  · change conePair y x (.inl j) ∈ A.deg (n - N.degree j)
    rw [conePair_inl]
    exact hy j
  · change conePair y x (.inr i) ∈ A.deg (n - (M.degree i + 1))
    rw [conePair_inr, show n - (M.degree i + 1) = n - 1 - M.degree i by ring]
    exact Twist.twist_mem (hx i)

/-- A homogeneous element of the cone is a pair. -/
theorem exists_eq_conePair {n : ℤ} {z : N.basis ⊕ M.basis →₀ A.carrier}
    (hz : z ∈ (cone f).degSubgroup n) :
    ∃ y ∈ N.degSubgroup n, ∃ x ∈ M.degSubgroup (n - 1), z = conePair y x := by
  refine ⟨z.comapDomain Sum.inl Sum.inl_injective.injOn, fun j => hz (.inl j),
    (z.comapDomain Sum.inr Sum.inr_injective.injOn).mapRange (Twist.twist A) (map_zero _),
    fun i => ?_, ?_⟩
  · rw [Finsupp.mapRange_apply, show n - 1 - M.degree i = n - (M.degree i + 1) by ring]
    exact Twist.twist_mem (hz (.inr i))
  · ext (j | i)
    · rw [conePair_inl, Finsupp.comapDomain_apply]
    · rw [conePair_inr, Finsupp.mapRange_apply, twist_twist, Finsupp.comapDomain_apply]

/-- The cone of a quasi-isomorphism is acyclic. -/
theorem mem_boundaries_cone (hf : DGModule.quasiIsomorphisms A f) {n : ℤ}
    {z : (cone f).toDGModule.carrier} (hz : z ∈ (cone f).toDGModule.cycles n) :
    z ∈ (cone f).toDGModule.boundaries n := by
  obtain ⟨y, hy, x, hx, rfl⟩ := exists_eq_conePair f hz.1
  have hd : conePair (extendD A N.differential y + combMap f x) (-extendD A M.differential x) =
      conePair 0 0 := ((extendD_conePair f y x).symm.trans hz.2).trans conePair_zero.symm
  obtain ⟨h1, h2⟩ := conePair_injective hd
  have hfx : combMap f x = extendD A N.differential (-y) := by
    rw [map_neg]
    exact eq_neg_of_add_eq_zero_right h1
  obtain ⟨x', hx', hdx'⟩ := (hf (n - 1)).2 x ⟨hx, neg_eq_zero.1 h2⟩
    ⟨(-y : N.basis →₀ A.carrier), by rw [sub_add_cancel]; exact neg_mem hy, hfx.symm⟩
  rw [sub_add_cancel] at hx'
  let p : M.basis →₀ A.carrier := x'
  have hp : extendD A M.differential p = x := hdx'
  have hfp : extendD A N.differential (combMap f p) = combMap f x :=
    (f.map_d x').symm.trans (congrArg f.toLinearMap hdx')
  have hc : extendD A N.differential (y + combMap f p) = 0 := by rw [map_add, hfp, h1]
  obtain ⟨m, hm, ⟨w, hw, hdw⟩⟩ := (hf n).1 (y + combMap f p : N.basis →₀ A.carrier)
    ⟨N.degSubgroup n |>.add_mem hy (f.map_mem hx'), hc⟩
  let m' : M.basis →₀ A.carrier := m
  let w' : N.basis →₀ A.carrier := w
  have hm' : extendD A M.differential m' = 0 := hm.2
  have hw' : extendD A N.differential w' = combMap f m' - (y + combMap f p) := hdw
  refine ⟨conePair (-w') (m' - p), conePair_mem f (neg_mem hw)
    (by rw [add_sub_cancel_right]; exact AddSubgroup.sub_mem _ hm.1 hx'), ?_⟩
  refine (extendD_conePair f _ _).trans (congrArg₂ conePair ?_ ?_)
  · rw [map_neg, map_sub, hw']
    abel
  · rw [map_sub, hm', hp, zero_sub, neg_neg]

/-- A map with an acyclic cone is a quasi-isomorphism. -/
theorem quasiIsomorphisms_of_cone
    (h : ∀ n, ∀ z ∈ (cone f).toDGModule.cycles n, z ∈ (cone f).toDGModule.boundaries n) :
    DGModule.quasiIsomorphisms A f := by
  intro n
  refine ⟨fun y hy => ?_, fun x hx hb => ?_⟩
  · let b : N.basis →₀ A.carrier := y
    have hb : extendD A N.differential b = 0 := hy.2
    have hc : conePair b (0 : M.basis →₀ A.carrier) ∈ (cone f).toDGModule.cycles n :=
      ⟨conePair_mem f hy.1 (zero_mem _), (extendD_conePair f _ _).trans
        ((congrArg₂ conePair (by rw [hb, map_zero, add_zero]) (by rw [map_zero, neg_zero])).trans
          conePair_zero)⟩
    obtain ⟨z, hz, hdz⟩ := h n _ hc
    obtain ⟨y', hy', x', hx', rfl⟩ := exists_eq_conePair f hz
    obtain ⟨h1, h2⟩ := conePair_injective ((extendD_conePair f y' x').symm.trans hdz)
    rw [add_sub_cancel_right] at hx'
    refine ⟨x', ⟨hx', neg_eq_zero.1 h2⟩, (-y' : N.basis →₀ A.carrier), neg_mem hy', ?_⟩
    change extendD A N.differential (-y') = combMap f x' - b
    rw [map_neg, ← h1]
    abel
  · obtain ⟨w, hw, hdw⟩ := hb
    let a : M.basis →₀ A.carrier := x
    let c : N.basis →₀ A.carrier := w
    have ha : extendD A M.differential a = 0 := hx.2
    have hc' : extendD A N.differential c = combMap f a := hdw
    have hc : conePair (-c) a ∈ (cone f).toDGModule.cycles (n + 1) :=
      ⟨conePair_mem f (neg_mem hw) (by rw [add_sub_cancel_right]; exact hx.1),
        (extendD_conePair f _ _).trans ((congrArg₂ conePair
          (by rw [map_neg, hc', neg_add_cancel]) (by rw [ha, neg_zero])).trans conePair_zero)⟩
    obtain ⟨z, hz, hdz⟩ := h _ _ hc
    obtain ⟨y', -, x', hx', rfl⟩ := exists_eq_conePair f hz
    obtain ⟨-, h2⟩ := conePair_injective ((extendD_conePair f y' x').symm.trans hdz)
    rw [add_sub_cancel_right] at hx'
    exact ⟨(-x' : M.basis →₀ A.carrier), neg_mem hx', (map_neg _ _).trans h2⟩

/-- The differential of the cone of a base change is that of the base change of the cone. -/
theorem coneDifferential_baseChangeHom (φ : A ⟶ B) (p q : N.basis ⊕ M.basis) :
    coneDifferential (baseChangeHom φ f) p q = φ.toAlgHom (coneDifferential f p q) := by
  rcases p with j | i <;> rcases q with j' | i'
  · refine (coneDifferential_inl_inl (baseChangeHom φ f) j j').trans ?_
    rw [coneDifferential_inl_inl f]
    rfl
  · refine (coneDifferential_inl_inr (baseChangeHom φ f) j i').trans ?_
    rw [coneDifferential_inl_inr f, map_zero]
  · refine (coneDifferential_inr_inl (baseChangeHom φ f) i j').trans ?_
    rw [coneDifferential_inr_inl f]
    exact congrArg (fun t : N.basis →₀ B.carrier => t j') (baseChangeHom_gen φ f i)
  · refine (coneDifferential_inr_inr (baseChangeHom φ f) i i').trans ?_
    rw [coneDifferential_inr_inr f, map_neg, Twist.map_twist]
    rfl

/-- A map with the matrix of a base change is a quasi-isomorphism when the base change of the
cone of the original map is acyclic. -/
theorem quasiIsomorphisms_of_coneDifferential_eq (φ : A ⟶ B)
    (g : (M.baseChange φ).toDGModule ⟶ (N.baseChange φ).toDGModule)
    (hg : ∀ p q : N.basis ⊕ M.basis,
      coneDifferential g p q = φ.toAlgHom (coneDifferential f p q))
    (h : ∀ n, ∀ z ∈ ((cone f).baseChange φ).toDGModule.cycles n,
      z ∈ ((cone f).baseChange φ).toDGModule.boundaries n) :
    DGModule.quasiIsomorphisms B g := by
  refine quasiIsomorphisms_of_cone _ fun n z hz => ?_
  have e : extendD B (cone g).differential =
      extendD B ((cone f).baseChange φ).differential :=
    congrArg (extendD B (ι := N.basis ⊕ M.basis)) (funext fun p => Finsupp.ext fun q =>
      (hg p q).trans (Finsupp.mapRange_apply (hf := map_zero φ.toAlgHom)).symm)
  let z' : N.basis ⊕ M.basis →₀ B.carrier := z
  -- stated on combinations, so that the two modules are never compared
  have hdz : extendD B (cone g).differential z' = (0 : N.basis ⊕ M.basis →₀ B.carrier) := hz.2
  have hdz' : extendD B ((cone f).baseChange φ).differential z' =
      (0 : N.basis ⊕ M.basis →₀ B.carrier) :=
    (congrArg (fun D : (N.basis ⊕ M.basis →₀ B.carrier) →+ _ => D z') e).symm.trans hdz
  obtain ⟨w, hw, hdw⟩ := h n z' (show z' ∈ ((cone f).baseChange φ).toDGModule.cycles n from
    ⟨hz.1, hdz'⟩)
  let w' : N.basis ⊕ M.basis →₀ B.carrier := w
  exact ⟨w', hw, (congrArg (fun D : (N.basis ⊕ M.basis →₀ B.carrier) →+ _ => D w') e).trans hdw⟩

/-- Base change preserves quasi-isomorphisms between semifree modules. -/
theorem quasiIsomorphisms_baseChangeHom (φ : A ⟶ B) (hf : DGModule.quasiIsomorphisms A f) :
    DGModule.quasiIsomorphisms B (baseChangeHom φ f) :=
  quasiIsomorphisms_of_coneDifferential_eq f φ _ (coneDifferential_baseChangeHom f φ) fun _ _ hz =>
    mem_boundaries_baseChange φ (cone f) (fun _ _ hx => mem_boundaries_cone f hf hx) hz

end Cone

end DerivedGeometry.SemifreeModule
