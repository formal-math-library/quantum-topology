import Canon.Lemmas.DerivedGeometry.DGModule.CylinderFactor

/-!
# Fibre models of maps of semifree modules

For a map `f : N ⟶ P` of semifree modules let `L` be the cone of `f` shifted down by one; it
contains `P` shifted down by one, and `K` is the cone of that inclusion.  The map `N ⟶ K` that
sends `x` to `x + f x` is inverse up to chain homotopy to the projection, and followed by the
projection `K ⟶ P`, which kills the cells of `L`, it is `f`.  So `L` is a model of the fibre of
`f`: the kernel, on cells, of a projection that replaces `f`.

## Main results

* `DerivedGeometry.SemifreeModule.exists_fibreModel`.
-/

universe u v

open CategoryTheory

namespace DerivedGeometry.SemifreeModule

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k} {N P : SemifreeModule A}

/-- Twisted combinations along a map of generators. -/
theorem linearCombination_twist_mapDomain {ι κ Q : Type u} [AddCommGroup Q] [Module A.carrier Q]
    (v : κ → Q)
    (j : ι → κ) (y : ι →₀ A.carrier) :
    Finsupp.linearCombination A.carrier v
        (Finsupp.mapRange (Twist.twist A) (map_zero _) (Finsupp.mapDomain j y)) =
      Finsupp.linearCombination A.carrier (v ∘ j)
        (Finsupp.mapRange (Twist.twist A) (map_zero _) y) := by
  rw [← Finsupp.mapDomain_mapRange _ _ _ (map_zero _) (map_add (Twist.twist A)),
    Finsupp.linearCombination_mapDomain]

/-- The involution squares to the identity. -/
theorem twist_twist_apply (a : A.carrier) : Twist.twist A (Twist.twist A a) = a := by
  rw [Twist.twist_eq_twistPow, Twist.twist_eq_twistPow, Twist.twistPow_twistPow_self]

/-- Twisting the coefficients twice gives them back. -/
theorem mapRange_twist_twist {ι : Type u} (y : ι →₀ A.carrier) :
    Finsupp.mapRange (Twist.twist A) (map_zero _)
      (Finsupp.mapRange (Twist.twist A) (map_zero _) y) = y := by
  ext i
  simp [twist_twist_apply]

/-- The differential of a shift down by one. -/
theorem shiftDifferential_neg_one (M : SemifreeModule A) (i : M.basis) :
    M.shiftDifferential (-1) i =
      -Finsupp.mapRange (Twist.twist A) (map_zero _) (M.differential i) := by
  ext j
  simp [shiftDifferential, suspend, Twist.twistPow]

/-- The twisted differential of a shift down by one. -/
theorem mapRange_twist_shift_differential (M : SemifreeModule A) (i : M.basis) :
    (show M.basis →₀ A.carrier from
      Finsupp.mapRange (Twist.twist A) (map_zero _) ((M.shift (-1)).differential i)) =
        -M.differential i := by
  refine (congrArg (Finsupp.mapRange (Twist.twist A) (map_zero _))
    (shiftDifferential_neg_one M i)).trans ?_
  rw [Finsupp.mapRange_neg (map_neg (Twist.twist A)), mapRange_twist_twist]

variable (f : N.toDGModule ⟶ P.toDGModule)

/-- The shifted cone, a model of the fibre. -/
noncomputable abbrev fibreModule : SemifreeModule A := (cone f).shift (-1)

/-- The differential of the shifted cone at the cells of the shifted target. -/
theorem fibreModule_differential_target (p : P.basis) :
    (show P.basis ⊕ N.basis →₀ A.carrier from (fibreModule f).differential (.inl p)) =
      -Finsupp.mapDomain Sum.inl
        (Finsupp.mapRange (Twist.twist A) (map_zero _) (P.differential p)) :=
  (shiftDifferential_neg_one (cone f) _).trans (congrArg Neg.neg
    (Finsupp.mapDomain_mapRange Sum.inl (P.differential p) (Twist.twist A) (map_zero _)
      (map_add (Twist.twist A))).symm)

/-- The differential of the shifted cone at the cells of the source. -/
theorem fibreModule_differential_source (i : N.basis) :
    (show P.basis ⊕ N.basis →₀ A.carrier from (fibreModule f).differential (.inr i)) =
      -Finsupp.mapDomain Sum.inl (Finsupp.mapRange (Twist.twist A) (map_zero _) (genValue f i)) +
        Finsupp.mapDomain Sum.inr (N.differential i) := by
  have h : -Finsupp.mapRange (Twist.twist A) (map_zero _)
      (Finsupp.mapDomain Sum.inl (genValue f i) - Finsupp.mapDomain Sum.inr
        (Finsupp.mapRange (Twist.twist A) (map_zero _) (N.differential i))) =
      -Finsupp.mapDomain Sum.inl (Finsupp.mapRange (Twist.twist A) (map_zero _) (genValue f i)) +
        Finsupp.mapDomain Sum.inr (N.differential i) := by
    rw [Finsupp.mapRange_sub (map_sub (Twist.twist A)),
      ← Finsupp.mapDomain_mapRange _ _ _ (map_zero _) (map_add (Twist.twist A)),
      ← Finsupp.mapDomain_mapRange _ _ _ (map_zero _) (map_add (Twist.twist A)),
      mapRange_twist_twist]
    abel
  exact (shiftDifferential_neg_one (cone f) _).trans h

/-- The inclusion of the shifted target in the shifted cone. -/
noncomputable def fibreModuleIncl : (P.shift (-1)).toDGModule ⟶ (fibreModule f).toDGModule :=
  mapBasis (M := P.shift (-1)) (M' := fibreModule f) (Sum.inl : P.basis → P.basis ⊕ N.basis)
    (fun _ => rfl) fun p => (fibreModule_differential_target f p).trans
      ((map_neg (Finsupp.mapDomain.addMonoidHom (M := A.carrier)
          (Sum.inl : P.basis → P.basis ⊕ N.basis)) _).symm.trans
        (congrArg (Finsupp.mapDomain Sum.inl) (shiftDifferential_neg_one P p).symm))

/-- The generators of the replacement of the source. -/
abbrev FibreBasis (N P : SemifreeModule A) : Type u := (P.basis ⊕ N.basis) ⊕ P.basis

/-- The replacement of the source: the cone of the inclusion in the fibre model. -/
noncomputable abbrev fibreTotal : SemifreeModule A := cone (fibreModuleIncl f)

/-- The differential of the replacement at the cells of the shifted target. -/
theorem fibreTotal_differential_target (p : P.basis) :
    (show FibreBasis N P →₀ A.carrier from (fibreTotal f).differential (.inl (.inl p))) =
      -Finsupp.mapDomain (Sum.inl ∘ Sum.inl)
        (Finsupp.mapRange (Twist.twist A) (map_zero _) (P.differential p)) := by
  refine (congrArg (Finsupp.mapDomain Sum.inl) (fibreModule_differential_target f p)).trans ?_
  rw [← Finsupp.mapDomain.addMonoidHom_apply Sum.inl, map_neg,
    Finsupp.mapDomain.addMonoidHom_apply, ← Finsupp.mapDomain_comp]
  rfl

/-- The differential of the replacement at the cells of the source. -/
theorem fibreTotal_differential_source (i : N.basis) :
    (show FibreBasis N P →₀ A.carrier from (fibreTotal f).differential (.inl (.inr i))) =
      -Finsupp.mapDomain (Sum.inl ∘ Sum.inl)
          (Finsupp.mapRange (Twist.twist A) (map_zero _) (genValue f i)) +
        Finsupp.mapDomain (Sum.inl ∘ Sum.inr) (N.differential i) := by
  refine (congrArg (Finsupp.mapDomain Sum.inl) (fibreModule_differential_source f i)).trans ?_
  rw [Finsupp.mapDomain_add, ← Finsupp.mapDomain.addMonoidHom_apply Sum.inl, map_neg,
    Finsupp.mapDomain.addMonoidHom_apply, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  rfl

/-- The differential of the replacement at the cells of the target. -/
theorem fibreTotal_differential_cone (p : P.basis) :
    (show FibreBasis N P →₀ A.carrier from (fibreTotal f).differential (.inr p)) =
      Finsupp.single (.inl (.inl p)) 1 + Finsupp.mapDomain Sum.inr (P.differential p) := by
  have e : (show P.basis ⊕ N.basis →₀ A.carrier from genValue (fibreModuleIncl f) p) =
      Finsupp.single (Sum.inl p) 1 :=
    mapBasis_gen (M := P.shift (-1)) (M' := fibreModule f) _ _ _ p
  refine (congrArg₂ (α := FibreBasis N P →₀ A.carrier) (β := FibreBasis N P →₀ A.carrier)
    (· - ·) ((congrArg (Finsupp.mapDomain Sum.inl) e).trans Finsupp.mapDomain_single)
    (congrArg (Finsupp.mapDomain Sum.inr) (mapRange_twist_shift_differential P p))).trans ?_
  rw [← Finsupp.mapDomain.addMonoidHom_apply Sum.inr, map_neg, sub_neg_eq_add]
  rfl

/-- The copy of an element of the target among the cells of the replacement. -/
theorem extendD_fibreTotal_inr (y : P.basis →₀ A.carrier) :
    extendD A (show FibreBasis N P → (FibreBasis N P →₀ A.carrier) from (fibreTotal f).differential)
        (Finsupp.mapDomain Sum.inr y) =
      Finsupp.mapDomain (Sum.inl ∘ Sum.inl) (Finsupp.mapRange (Twist.twist A) (map_zero _) y) +
        Finsupp.mapDomain Sum.inr (extendD A P.differential y) := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [Finsupp.mapDomain_add, map_add, Finsupp.mapRange_add (map_add (Twist.twist A)),
      hx, hy]
    abel
  | single p a =>
    rw [Finsupp.mapDomain_single, extendD_single, extendD_single, Finsupp.mapRange_single,
      Finsupp.mapDomain_single, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
      Finsupp.mapDomain_smul]
    refine (congrArg (fun t : FibreBasis N P →₀ A.carrier =>
      Finsupp.single (Sum.inr p) (A.d a) + Twist.twist A a • t)
      (fibreTotal_differential_cone f p)).trans ?_
    rw [smul_add, Finsupp.smul_single, smul_eq_mul, mul_one]
    simp only [Function.comp_apply]
    abel

/-- The homotopy on generators: it moves the cells of the shifted target to those of the
target. -/
noncomputable def fibreHomotopy : FibreBasis N P → (FibreBasis N P →₀ A.carrier)
  | .inl (.inl p) => Finsupp.single (.inr p) 1
  | _ => 0

/-- The homotopy on combinations of cells of the shifted target. -/
theorem linearCombination_fibreHomotopy_target (y : P.basis →₀ A.carrier) :
    Finsupp.linearCombination A.carrier ((fibreHomotopy (N := N) (P := P)) ∘ (Sum.inl ∘ Sum.inl))
      y = Finsupp.mapDomain Sum.inr y := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy, Finsupp.mapDomain_add]
  | single p a =>
    rw [Finsupp.linearCombination_single, Finsupp.mapDomain_single]
    show a • Finsupp.single (Sum.inr p) (1 : A.carrier) = _
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]

/-- The homotopy vanishes on combinations of the other cells. -/
theorem linearCombination_fibreHomotopy_zero {ι : Type u} (j : ι → FibreBasis N P)
    (hj : ∀ i p, j i ≠ .inl (.inl p)) (y : ι →₀ A.carrier) :
    Finsupp.linearCombination A.carrier (fibreHomotopy ∘ j) y = 0 := by
  have h0 : fibreHomotopy ∘ j = fun _ => (0 : FibreBasis N P →₀ A.carrier) := funext fun i => by
    simp only [Function.comp_apply]
    rcases h : j i with (p | n) | p
    · exact absurd h (hj i p)
    · rfl
    · rfl
  rw [h0, Finsupp.linearCombination_apply, Finsupp.sum]
  exact Finset.sum_eq_zero fun _ _ => smul_zero _

/-- The commutator of the homotopy and the differential at the cells of the shifted target. -/
theorem fibre_commutator_target (p : P.basis) :
    (show FibreBasis N P →₀ A.carrier from (fibreTotal f).differential (.inr p)) +
      Finsupp.linearCombination A.carrier (fibreHomotopy (N := N) (P := P))
        (Finsupp.mapRange (Twist.twist A) (map_zero _)
          (show FibreBasis N P →₀ A.carrier from (fibreTotal f).differential (.inl (.inl p)))) =
      Finsupp.single (.inl (.inl p)) 1 := by
  rw [fibreTotal_differential_cone, fibreTotal_differential_target,
    Finsupp.mapRange_neg (map_neg (Twist.twist A)), map_neg, linearCombination_twist_mapDomain,
    mapRange_twist_twist, linearCombination_fibreHomotopy_target, add_neg_cancel_right]

/-- The commutator of the homotopy and the differential at the cells of the source. -/
theorem fibre_commutator_source (i : N.basis) :
    Finsupp.linearCombination A.carrier (fibreHomotopy (N := N) (P := P))
        (Finsupp.mapRange (Twist.twist A) (map_zero _)
          (show FibreBasis N P →₀ A.carrier from (fibreTotal f).differential (.inl (.inr i)))) =
      -Finsupp.mapDomain Sum.inr (genValue f i) := by
  rw [fibreTotal_differential_source, Finsupp.mapRange_add (map_add (Twist.twist A)),
    Finsupp.mapRange_neg (map_neg (Twist.twist A)), map_add, map_neg,
    linearCombination_twist_mapDomain, linearCombination_twist_mapDomain, mapRange_twist_twist,
    linearCombination_fibreHomotopy_target,
    linearCombination_fibreHomotopy_zero (Sum.inl ∘ Sum.inr) (by simp), add_zero]

/-- The commutator of the homotopy and the differential at the cells of the target. -/
theorem fibre_commutator_cone (p : P.basis) :
    Finsupp.linearCombination A.carrier (fibreHomotopy (N := N) (P := P))
        (Finsupp.mapRange (Twist.twist A) (map_zero _)
          (show FibreBasis N P →₀ A.carrier from (fibreTotal f).differential (.inr p))) =
      Finsupp.single (.inr p) 1 := by
  rw [fibreTotal_differential_cone, Finsupp.mapRange_add (map_add (Twist.twist A)),
    Finsupp.mapRange_single, map_add, Finsupp.linearCombination_single,
    linearCombination_twist_mapDomain, linearCombination_fibreHomotopy_zero Sum.inr (by simp),
    add_zero, Twist.twist_apply (SetLike.one_mem_graded A.deg), Int.negOnePow_zero, Units.val_one,
    one_smul]
  exact one_smul _ _

/-- The commutator of the homotopy and the differential on generators. -/
noncomputable def fibreCommutator : FibreBasis N P → (FibreBasis N P →₀ A.carrier) :=
  Sum.elim (Sum.elim (fun p => Finsupp.single (.inl (.inl p)) 1)
    fun i => -Finsupp.mapDomain Sum.inr (genValue f i)) fun p => Finsupp.single (.inr p) 1

/-- The homotopy raises degrees by one. -/
theorem fibreHomotopy_mem (x : FibreBasis N P) :
    (show (fibreTotal f).toDGModule.carrier from fibreHomotopy x) ∈
      (fibreTotal f).toDGModule.deg ((fibreTotal f).degree x + 1) := by
  rcases x with (p | i) | p
  · have hd : (fibreTotal f).degree (Sum.inr p : FibreBasis N P) =
        (fibreTotal f).degree (Sum.inl (Sum.inl p) : FibreBasis N P) + 1 := rfl
    exact hd ▸ (fibreTotal f).gen_mem (Sum.inr p : FibreBasis N P)
  · exact zero_mem _
  · exact zero_mem _

/-- The commutator of the homotopy and the differential. -/
theorem d_fibreHomotopy_add (x : FibreBasis N P) :
    (fibreTotal f).toDGModule.d (show (fibreTotal f).toDGModule.carrier from fibreHomotopy x) +
      Finsupp.linearCombination A.carrier
        (show FibreBasis N P → (fibreTotal f).toDGModule.carrier from fibreHomotopy)
        (((fibreTotal f).differential x).mapRange (Twist.twist A) (map_zero _)) =
      (show (fibreTotal f).toDGModule.carrier from fibreCommutator f x) := by
  rcases x with (p | i) | p
  · exact (congrArg₂ (α := FibreBasis N P →₀ A.carrier) (β := FibreBasis N P →₀ A.carrier)
      (· + ·) ((fibreTotal f).d_gen (Sum.inr p : FibreBasis N P)) rfl).trans
        (fibre_commutator_target f p)
  · exact (congrArg₂ (α := FibreBasis N P →₀ A.carrier) (β := FibreBasis N P →₀ A.carrier)
      (· + ·) (map_zero (fibreTotal f).toDGModule.d) (fibre_commutator_source f i)).trans
        (zero_add _)
  · exact (congrArg₂ (α := FibreBasis N P →₀ A.carrier) (β := FibreBasis N P →₀ A.carrier)
      (· + ·) (map_zero (fibreTotal f).toDGModule.d) (fibre_commutator_cone f p)).trans
        (zero_add _)

/-- A retraction whose complement on generators is the commutator is a quasi-isomorphism. -/
theorem quasiIsomorphisms_of_fibreCommutator (s : N.toDGModule ⟶ (fibreTotal f).toDGModule)
    (r : (fibreTotal f).toDGModule ⟶ N.toDGModule) (hsr : s ≫ r = 𝟙 _)
    (hw : ∀ x, ((fibreTotal f).gen x).val - s.toLinearMap (r.toLinearMap ((fibreTotal f).gen x).val)
      = (show (fibreTotal f).toDGModule.carrier from fibreCommutator f x)) :
    DGModule.quasiIsomorphisms A r := by
  let K := fibreTotal f
  let v : K.basis → K.toDGModule.carrier := fibreHomotopy
  let H : K.toDGModule.carrier →+ K.toDGModule.carrier :=
    (Finsupp.linearCombination A.carrier v).toAddMonoidHom.comp
      (Finsupp.mapRange.addMonoidHom (Twist.twist A))
  refine DGModule.quasiIsomorphisms_of_chainHomotopy r s hsr H (fun n x hx => ?_) fun x => ?_
  · show Finsupp.linearCombination A.carrier v
      (Finsupp.mapRange (Twist.twist A) (map_zero _) x) ∈ _
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    refine sum_mem fun p _ => ?_
    have := K.toDGModule.smul_mem (Twist.twist_mem (hx p)) (fibreHomotopy_mem f p)
    rwa [show n - K.degree p + (K.degree p + 1) = n + 1 by ring] at this
  refine (d_linearCombination_twist (M := K) (P := K.toDGModule) v x).trans ?_
  refine LinearMap.congr_fun (g := LinearMap.id - (r ≫ s).toLinearMap)
    (Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_) x
  exact ((Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)).trans
    ((d_fibreHomotopy_add f p).trans (hw p).symm)

/-- **Fibre models.**  A map is, up to a quasi-isomorphism of the source, a projection that kills
a subcomplex of cells and sends the other cells to the generators of the target. -/
theorem exists_fibreModel :
    ∃ (L K : SemifreeModule A) (h : L.basis → K.basis) (e : P.basis → K.basis)
      (_hdeg : ∀ i, K.degree (h i) = L.degree i)
      (_hδ : ∀ i, K.differential (h i) = Finsupp.mapDomain h (L.differential i))
      (q : K.toDGModule ⟶ P.toDGModule) (s : N.toDGModule ⟶ K.toDGModule),
      Function.Injective h ∧ Function.Injective e ∧ Set.range e = (Set.range h)ᶜ ∧
        (∀ i, q.toLinearMap (K.gen (h i)).val = 0) ∧
        (∀ p, q.toLinearMap (K.gen (e p)).val = (P.gen p).val) ∧
        (∀ p, K.degree (e p) = P.degree p) ∧
        DGModule.quasiIsomorphisms A s ∧ s ≫ q = f := by
  let K := fibreTotal f
  have hnull : IsNullHomotopy (fibreModuleIncl f) (0 : (fibreModule f).toDGModule ⟶ P.toDGModule)
      fun p => (P.gen p).val := by
    refine ⟨fun p => ?_, fun p => ?_⟩
    · convert P.gen_mem p using 2
      show P.degree p + -1 + 1 = P.degree p
      ring
    · refine Eq.trans ?_ (DGModule.zero_apply _).symm
      have e1 : P.toDGModule.d (P.gen p).val = P.differential p := P.d_gen p
      have e2 : Finsupp.linearCombination A.carrier (fun j => (P.gen j).val)
          (Finsupp.mapRange (Twist.twist A) (map_zero _) (P.shiftDifferential (-1) p)) =
            -P.differential p := by
        refine (congrArg (Finsupp.linearCombination A.carrier fun j => (P.gen j).val)
          (mapRange_twist_shift_differential P p)).trans ((map_neg _ _).trans ?_)
        exact congrArg Neg.neg ((extend_gen_comp (M' := P) id _).trans Finsupp.mapDomain_id)
      exact (congrArg₂ (α := P.toDGModule.carrier) (β := P.toDGModule.carrier) (· + ·) e1 e2).trans
        (add_neg_cancel (G := P.basis →₀ A.carrier) _)
  let q : K.toDGModule ⟶ P.toDGModule :=
    coneLift (fibreModuleIncl f) 0 (fun p => (P.gen p).val) hnull
  have hqh : ∀ i : P.basis ⊕ N.basis, q.toLinearMap (K.gen (Sum.inl i : FibreBasis N P)).val = 0 :=
    fun i => (K.lift_gen _ _ _ _).trans (DGModule.zero_apply _)
  have hqe : ∀ p, q.toLinearMap (K.gen (Sum.inr p : FibreBasis N P)).val = (P.gen p).val :=
    fun p => K.lift_gen _ _ _ _
  let sv : N.basis → (FibreBasis N P →₀ A.carrier) := fun i =>
    Finsupp.single (Sum.inl (Sum.inr i)) 1 + Finsupp.mapDomain Sum.inr (genValue f i)
  have hsv : ∀ y : N.basis →₀ A.carrier, Finsupp.linearCombination A.carrier sv y =
      Finsupp.mapDomain (Sum.inl ∘ Sum.inr) y + Finsupp.mapDomain Sum.inr (combMap f y) := by
    intro y
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      rw [map_add, hx, hy, map_add, Finsupp.mapDomain_add, Finsupp.mapDomain_add]
      exact add_add_add_comm _ _ _ _
    | single i a =>
      rw [Finsupp.linearCombination_single, Finsupp.mapDomain_single]
      show a • (Finsupp.single (Sum.inl (Sum.inr i)) (1 : A.carrier) +
        Finsupp.mapDomain Sum.inr (genValue f i)) = _
      rw [smul_add, Finsupp.smul_single, smul_eq_mul, mul_one, ← Finsupp.mapDomain_smul]
      refine congrArg (fun t : P.basis →₀ A.carrier =>
        Finsupp.single (Sum.inl (Sum.inr i)) a + Finsupp.mapDomain Sum.inr t) ?_
      refine ((combMap f).map_smul a (Finsupp.single i (1 : A.carrier))).symm.trans ?_
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  have hsvmem : ∀ i, (show K.toDGModule.carrier from sv i) ∈ K.toDGModule.deg (N.degree i) := by
    intro i
    refine add_mem ?_ ?_
    · have hd : K.degree (Sum.inl (Sum.inr i) : FibreBasis N P) = N.degree i :=
        show N.degree i + 1 + -1 = N.degree i by ring
      exact hd ▸ K.gen_mem (Sum.inl (Sum.inr i) : FibreBasis N P)
    · intro b
      show (Finsupp.mapDomain Sum.inr (genValue f i) : FibreBasis N P →₀ A.carrier) b ∈ _
      rcases b with b | p
      · exact (Finsupp.mapDomain_of_notMem_range (f := (Sum.inr : P.basis → FibreBasis N P))
          (genValue f i) (Sum.inl b : FibreBasis N P) (by simp)).symm ▸ zero_mem _
      · refine (Finsupp.mapDomain_apply (Sum.inr_injective (α := P.basis ⊕ N.basis))
          (genValue f i) p).symm ▸ ?_
        have hd : K.degree (Sum.inr p : FibreBasis N P) = P.degree p :=
          show P.degree p + -1 + 1 = P.degree p by ring
        exact hd.symm ▸ f.map_mem (N.gen_mem i) p
  let s : N.toDGModule ⟶ K.toDGModule := N.lift sv hsvmem
    (fun i => by
      refine Eq.trans ?_ (hsv _).symm
      refine (map_add K.toDGModule.d _ _).trans ?_
      have e1 : K.toDGModule.d (K.gen (Sum.inl (Sum.inr i) : FibreBasis N P)).val =
          K.differential (Sum.inl (Sum.inr i) : FibreBasis N P) := K.d_gen _
      have e2 := extendD_fibreTotal_inr f (genValue f i)
      have h : extendD A P.differential (genValue f i) = combMap f (N.differential i) :=
        ((f.map_d _).symm.trans (congrArg f.toLinearMap (N.d_gen i)) :)
      refine (congrArg₂ (α := FibreBasis N P →₀ A.carrier) (β := FibreBasis N P →₀ A.carrier)
        (· + ·) (e1.trans (fibreTotal_differential_source f i)) e2).trans ?_
      rw [h]
      abel)
  have hsq : s ≫ q = f := N.hom_ext fun i => by
    rw [DGModule.comp_apply]
    refine (congrArg q.toLinearMap (N.lift_gen _ _ _ i)).trans ((map_add q.toLinearMap _ _).trans ?_)
    refine (congrArg₂ (α := P.toDGModule.carrier) (β := P.toDGModule.carrier) (· + ·)
      (hqh (Sum.inr i)) ?_).trans (zero_add _)
    refine (K.apply_eq_extend q _).trans ?_
    show Finsupp.linearCombination A.carrier _ (Finsupp.mapDomain Sum.inr (genValue f i)) = _
    refine (Finsupp.linearCombination_mapDomain A.carrier
      (v' := fun j : FibreBasis N P => q.toLinearMap (K.gen j).val) Sum.inr (genValue f i)).trans ?_
    refine (congrArg (fun v => Finsupp.linearCombination A.carrier v (genValue f i))
      (funext hqe)).trans ?_
    exact (extend_gen_comp (M' := P) id _).trans Finsupp.mapDomain_id
  let rv : FibreBasis N P → N.toDGModule.carrier :=
    Sum.elim (Sum.elim (fun _ => 0) fun i => (N.gen i).val) fun _ => 0
  have hrz : ∀ {ι : Type u} (j : ι → FibreBasis N P), (∀ i, rv (j i) = 0) →
      ∀ y : ι →₀ A.carrier,
        Finsupp.linearCombination A.carrier rv (Finsupp.mapDomain j y) = 0 := by
    intro ι j hj y
    rw [Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Function.comp_apply, hj, smul_zero]
  let r : K.toDGModule ⟶ N.toDGModule := K.lift rv
    (by
      rintro ((p | i) | p)
      · exact zero_mem _
      · convert N.gen_mem i using 2
        · show N.degree i + 1 + -1 = N.degree i
          ring
        · rfl
      · exact zero_mem _)
    (by
      rintro ((p | i) | p)
      · refine (map_zero N.toDGModule.d).trans (Eq.symm ?_)
        refine (congrArg (Finsupp.linearCombination A.carrier rv)
          (fibreTotal_differential_target f p)).trans ?_
        rw [map_neg, hrz _ (fun _ => rfl), neg_zero]
      · refine (N.d_gen i).trans (Eq.symm ?_)
        refine (congrArg (Finsupp.linearCombination A.carrier rv)
          (fibreTotal_differential_source f i)).trans ?_
        rw [map_add, map_neg, hrz _ (fun _ => rfl), neg_zero, zero_add,
          Finsupp.linearCombination_mapDomain]
        exact (extend_gen_comp (M' := N) id _).trans Finsupp.mapDomain_id
      · refine (map_zero N.toDGModule.d).trans (Eq.symm ?_)
        refine (congrArg (Finsupp.linearCombination A.carrier rv)
          (fibreTotal_differential_cone f p)).trans ?_
        rw [map_add, Finsupp.linearCombination_single, hrz _ (fun _ => rfl), add_zero]
        exact smul_zero _)
  have hsr : s ≫ r = 𝟙 _ := N.hom_ext fun i => by
    rw [DGModule.comp_apply, DGModule.id_apply]
    refine (congrArg r.toLinearMap (N.lift_gen _ _ _ i)).trans ((map_add r.toLinearMap _ _).trans ?_)
    refine (congrArg₂ (α := N.toDGModule.carrier) (β := N.toDGModule.carrier) (· + ·)
      (K.lift_gen rv _ _ (Sum.inl (Sum.inr i) : FibreBasis N P))
      (hrz Sum.inr (fun _ => rfl) _)).trans (add_zero _)
  have hr : DGModule.quasiIsomorphisms A r := by
    refine quasiIsomorphisms_of_fibreCommutator f s r hsr fun x => ?_
    refine (congrArg (fun t => (K.gen x).val - s.toLinearMap t) (K.lift_gen rv _ _ x)).trans ?_
    rcases x with (p | i) | p
    · exact (congrArg (_ - ·) (map_zero s.toLinearMap)).trans (sub_zero _)
    · refine (congrArg (_ - ·) (N.lift_gen _ _ _ i)).trans ?_
      exact sub_add_cancel_left (G := FibreBasis N P →₀ A.carrier) _ _
    · exact (congrArg (_ - ·) (map_zero s.toLinearMap)).trans (sub_zero _)
  refine ⟨fibreModule f, K, Sum.inl, Sum.inr, fun _ => rfl, fun _ => rfl, q, s, Sum.inl_injective,
    Sum.inr_injective, Set.compl_range_inl.symm, hqh, hqe, fun p => ?_, ?_, hsq⟩
  · show P.degree p + -1 + 1 = P.degree p
    ring
  refine MorphismProperty.of_postcomp (DGModule.quasiIsomorphisms A) s r hr ?_
  rw [hsr]
  exact DGModule.quasiIsomorphisms_of_bijective Function.bijective_id fun n y hy => ⟨y, hy, rfl⟩

end DerivedGeometry.SemifreeModule
