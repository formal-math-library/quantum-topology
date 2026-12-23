import Canon.Lemmas.ComplementaryLemmas.KoszulDuality.ModuleCategory
import Canon.Lemmas.DerivedGeometry.DGHom.Lifting
import Canon.Lemmas.DerivedGeometry.EtaleLift.SquareZeroShift

/-!
# The exterior algebra on one generator and the resolution of the ground ring

The functions on the derived self-intersection of the origin in a line are the exterior algebra on
one generator `ε` of degree one.  Over it the ground ring, on which `ε` acts as zero, has a
resolution with one generator in each even degree.

## Main definitions and results

All names are in `ComplementaryLemmas.KoszulDuality`.

* `exterior k`, `ground k` and `resolution k`: the algebra, the ground ring as a module over it, and
  the resolution.
* `resolution_homologyVanishes`: the resolution has homology in degree zero alone.
* `valueAt`: the maps of degree `-2 n` from the resolution to the ground ring are the elements of
  the ground ring.
-/

universe u

open CategoryTheory

namespace ComplementaryLemmas.KoszulDuality

open DerivedGeometry DerivedGeometry.DGModule TrivSqZeroExt

variable (k : Type u) [CommRing k]

/-- The exterior algebra on one generator of degree one, with zero differential. -/
noncomputable abbrev exterior : DGAlgCat.{u} k := (squareZeroShift k k k 1).obj

/-- The ground ring in degree zero. -/
def groundDeg (n : ℤ) : AddSubgroup k := if n = 0 then ⊤ else ⊥

variable {k} in
/-- An element of another degree is zero. -/
theorem eq_zero_of_mem_groundDeg {n : ℤ} {x : k} (hx : x ∈ groundDeg k n) (hn : n ≠ 0) : x = 0 := by
  rwa [groundDeg, if_neg hn, AddSubgroup.mem_bot] at hx

/-- The ground ring is the sum of its pieces. -/
theorem isInternal_groundDeg : DirectSum.IsInternal (groundDeg k) := by
  let j : k →+ DirectSum ℤ fun n => groundDeg k n :=
    (DirectSum.of (fun n => groundDeg k n) 0).comp
      (AddMonoidHom.id k |>.codRestrict (groundDeg k 0) fun _ => AddSubgroup.mem_top _)
  have h : j.comp (DirectSum.coeAddMonoidHom (groundDeg k)) = AddMonoidHom.id _ :=
    DirectSum.addHom_ext fun n x => by
      obtain ⟨x, hx⟩ := x
      rw [AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of]
      rcases eq_or_ne n 0 with rfl | hn
      · rfl
      · obtain rfl := eq_zero_of_mem_groundDeg hx hn
        exact (map_zero j).trans (map_zero (DirectSum.of (fun n => groundDeg k n) n)).symm
  exact Function.bijective_iff_has_inverse.2 ⟨j, DFunLike.congr_fun h, fun x =>
    DirectSum.coeAddMonoidHom_of (groundDeg k) 0 _⟩

/-- The ground ring in degree zero, on which the generator acts as zero. -/
noncomputable def ground : DGModule (exterior k) where
  carrier := k
  module := Module.compHom k (fstHom k k k).toRingHom
  deg := groundDeg k
  isInternal := isInternal_groundDeg k
  smul_mem {m n a x} ha hx := by
    change fst a * x ∈ _
    rcases eq_or_ne m 0 with rfl | hm
    · rw [zero_add]
      rcases eq_or_ne n 0 with rfl | hn
      · exact AddSubgroup.mem_top _
      · rw [eq_zero_of_mem_groundDeg hx hn, mul_zero]
        exact zero_mem _
    · rw [ha.1 hm, zero_mul]
      exact zero_mem _
  d := 0
  d_mem _ := zero_mem _
  d_d _ := rfl
  d_smul x _ := by
    change (0 : k) = fst (0 : TrivSqZeroExt k k) * x + _ • (_ * (0 : k))
    rw [fst_zero, zero_mul, mul_zero, smul_zero, add_zero]

/-- The generator. -/
def epsilon : (exterior k).carrier := (inr 1 : TrivSqZeroExt k k)

/-- It has degree one. -/
theorem epsilon_mem : epsilon k ∈ (exterior k).deg 1 :=
  ⟨fun _ => fst_inr k 1, fun h => absurd rfl h⟩

/-- Its square is zero. -/
theorem epsilon_mul_epsilon : epsilon k * epsilon k = 0 := inr_mul_inr k 1 1

/-- The differential of the generators of the resolution: the product of `ε` and the generator
before. -/
noncomputable def resolutionD (n : ULift.{u} ℕ) : ULift.{u} ℕ →₀ (exterior k).carrier :=
  n.down.casesOn 0 fun m => Finsupp.single ⟨m⟩ (epsilon k)

/-- The first generator is a cycle. -/
theorem resolutionD_zero : resolutionD k ⟨0⟩ = 0 := rfl

/-- The differential of the other generators. -/
theorem resolutionD_succ (n : ℕ) :
    resolutionD k ⟨n + 1⟩ = Finsupp.single (⟨n⟩ : ULift.{u} ℕ) (epsilon k) :=
  rfl

/-- The coefficients of the differential of an element. -/
theorem extendD_resolutionD_apply (x : ULift.{u} ℕ →₀ (exterior k).carrier) (i : ℕ) :
    SemifreeModule.extendD (exterior k) (resolutionD k) x ⟨i⟩ =
      Twist.twist (exterior k) (x ⟨i + 1⟩) * epsilon k := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, Finsupp.add_apply, hx, hy, Finsupp.add_apply, map_add, add_mul]
  | single j c =>
    obtain ⟨j⟩ := j
    have h0 : (exterior k).d c = 0 := rfl
    rw [SemifreeModule.extendD_single, h0, Finsupp.single_zero, zero_add, Finsupp.smul_apply,
      smul_eq_mul]
    rcases j with _ | j
    · rw [resolutionD_zero, Finsupp.single_eq_of_ne fun h => ?_]
      · simp
      · simpa using congrArg ULift.down h
    · rw [resolutionD_succ]
      rcases eq_or_ne i j with rfl | h
      · rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
      · rw [Finsupp.single_eq_of_ne fun e => h (congrArg ULift.down e), Finsupp.single_eq_of_ne
          fun e => h (Nat.succ_injective (congrArg ULift.down e))]
        simp

/-- The resolution of the ground ring: it has one generator of degree `2 n` for every `n`, whose
differential is the product of `ε` and the generator before it. -/
noncomputable def resolution : SemifreeModule (exterior k) where
  basis := ULift ℕ
  degree n := 2 * n.down
  rank n := n.down
  differential := resolutionD k
  differential_mem := by
    rintro ⟨i⟩ ⟨j⟩
    rcases i with _ | i
    · exact zero_mem _
    · rw [resolutionD_succ]
      rcases eq_or_ne i j with rfl | h
      · rw [Finsupp.single_eq_same]
        convert epsilon_mem k using 2
        push_cast
        ring
      · rw [Finsupp.single_eq_of_ne fun e => h (congrArg ULift.down e).symm]
        exact zero_mem _
  rank_lt := by
    rintro ⟨i⟩ ⟨j⟩ h
    rcases i with _ | i
    · exact absurd rfl h
    · rw [resolutionD_succ] at h
      obtain rfl : j = i := by
        by_contra e
        exact h (Finsupp.single_eq_of_ne fun e' => e (congrArg ULift.down e'))
      exact Nat.lt_succ_self j
  differential_sq := by
    rintro ⟨i⟩
    refine Finsupp.ext fun ⟨j⟩ => ?_
    rw [extendD_resolutionD_apply]
    rcases i with _ | i
    · simp [resolutionD_zero]
    · rw [resolutionD_succ]
      rcases eq_or_ne (j + 1) i with rfl | h
      · rw [Finsupp.single_eq_same, Twist.twist_apply (epsilon_mem k), smul_mul_assoc,
          epsilon_mul_epsilon, smul_zero, Finsupp.zero_apply]
      · rw [Finsupp.single_eq_of_ne fun e => h (congrArg ULift.down e), map_zero, zero_mul,
          Finsupp.zero_apply]

variable {k}

/-- The coefficients of an element of the algebra. -/
theorem carrier_ext {a b : (exterior k).carrier}
    (h : (fst : TrivSqZeroExt k k → k) a = (fst : TrivSqZeroExt k k → k) b)
    (h' : (snd : TrivSqZeroExt k k → k) a = (snd : TrivSqZeroExt k k → k) b) : a = b :=
  TrivSqZeroExt.ext h h'

/-- The product with the generator has the degree zero part as coefficient. -/
theorem mul_epsilon (a : (exterior k).carrier) :
    a * epsilon k = (inr ((fst : TrivSqZeroExt k k → k) a) : TrivSqZeroExt k k) := by
  refine carrier_ext ?_ ?_
  · exact (fst_mul (R := k) (M := k) a (inr 1)).trans (by simp)
  · exact (snd_mul (R := k) (M := k) a (inr 1)).trans (by simp)

/-- **The resolution has homology in degree zero alone.** -/
theorem resolution_homologyVanishes {n : ℤ} (hn : n ≠ 0) :
    (resolution k).toDGModule.HomologyVanishes n := by
  rintro (x : ULift.{u} ℕ →₀ (exterior k).carrier) ⟨hx, hdx⟩
  have hx : ∀ i : ULift.{u} ℕ, x i ∈ (exterior k).deg (n - 2 * i.down) := hx
  have hdx : SemifreeModule.extendD (exterior k) (resolutionD k) x = 0 := hdx
  have h0 : ∀ i : ℕ, (fst : TrivSqZeroExt k k → k) (x ⟨i⟩) = 0 := fun i => by
    rcases i with _ | i
    · exact (hx ⟨0⟩).1 (by simpa using hn)
    · have h := extendD_resolutionD_apply k x i
      rw [hdx, Finsupp.zero_apply, Twist.twist_apply (hx _), smul_mul_assoc, eq_comm,
        ← Units.smul_def, smul_eq_zero_iff_eq, mul_epsilon] at h
      exact congrArg (snd : TrivSqZeroExt k k → k) h
  let s : (exterior k).carrier → (exterior k).carrier :=
    (fun a => inl (snd a) : TrivSqZeroExt k k → TrivSqZeroExt k k)
  let y : ULift.{u} ℕ →₀ (exterior k).carrier :=
    (x.mapRange s rfl).mapDomain fun i => ⟨i.down + 1⟩
  have hy : ∀ i : ℕ, y ⟨i + 1⟩ = s (x ⟨i⟩) := fun i =>
    (Finsupp.mapDomain_apply (f := fun i : ULift.{u} ℕ => (⟨i.down + 1⟩ : ULift.{u} ℕ))
      (fun a b h => ULift.ext _ _ (Nat.succ_injective (congrArg ULift.down h))) _ ⟨i⟩).trans
      Finsupp.mapRange_apply
  have hy0 : y ⟨0⟩ = 0 := Finsupp.mapDomain_of_notMem_range _ _ fun ⟨i, h⟩ =>
    Nat.succ_ne_zero _ (congrArg ULift.down h)
  refine ⟨y, ?_, ?_⟩
  · rintro ⟨i⟩
    rcases i with _ | i
    · change y ⟨0⟩ ∈ _
      rw [hy0]
      exact zero_mem _
    · change y ⟨i + 1⟩ ∈ (exterior k).deg (n + 1 - 2 * (i + 1 : ℕ))
      rw [hy]
      refine ⟨fun h => (hx ⟨i⟩).2 fun h' => h ?_, fun _ => snd_inl k _⟩
      change n - 2 * (i : ℤ) = 1 at h'
      push_cast
      omega
  · refine Finsupp.ext fun ⟨i⟩ => (extendD_resolutionD_apply k y i).trans ?_
    have h : s (x ⟨i⟩) ∈ (exterior k).deg 0 := ⟨fun h => absurd rfl h, fun _ => snd_inl k _⟩
    rw [hy, Twist.twist_apply h, Int.negOnePow_zero, Units.val_one, one_smul, mul_epsilon]
    exact carrier_ext (h0 i).symm rfl

/-- A map of degree `m` to the ground ring vanishes at the generators of other degrees than `-m`. -/
theorem apply_gen_eq_zero {m : ℤ} {f : (resolution k).toDGModule.carrier →+ (ground k).carrier}
    (hf : f ∈ gradedHom (resolution k).toDGModule (ground k) m) {i : ℕ} (h : 2 * (i : ℤ) + m ≠ 0) :
    f ((resolution k).gen ⟨i⟩).val = 0 :=
  eq_zero_of_mem_groundDeg (k := k) (hf.1 ((resolution k).gen ⟨i⟩).mem) h

/-- Maps to the ground ring that agree at the generators agree. -/
theorem hom_ext_gen {m : ℤ} {f g : (resolution k).toDGModule.carrier →+ (ground k).carrier}
    (hf : f ∈ gradedHom (resolution k).toDGModule (ground k) m)
    (hg : g ∈ gradedHom (resolution k).toDGModule (ground k) m)
    (h : ∀ i : ℕ, f ((resolution k).gen ⟨i⟩).val = g ((resolution k).gen ⟨i⟩).val) : f = g :=
  AddMonoidHom.ext fun x => SemifreeModule.apply_congr hf hg x fun i _ => h i.down

/-- The maps from the resolution to the ground ring have zero differential. -/
theorem homD_eq_zero {m : ℤ} {f : (resolution k).toDGModule.carrier →+ (ground k).carrier}
    (hf : f ∈ gradedHom (resolution k).toDGModule (ground k) m) :
    homD (resolution k).toDGModule (ground k) m f = 0 := by
  refine hom_ext_gen (homD_mem _ _ hf) (zero_mem _) fun i => ?_
  have hd : f ((resolution k).toDGModule.d ((resolution k).gen ⟨i⟩).val) = 0 := by
    refine (congrArg f (SemifreeModule.d_gen (M := resolution k) ⟨i⟩)).trans ?_
    rcases i with _ | i
    · exact map_zero f
    · have h1 : resolutionD k ⟨i + 1⟩ = epsilon k • ((resolution k).gen ⟨i⟩).val :=
        (Finsupp.smul_single_one _ _).symm
      have h2 (x : (ground k).carrier) : epsilon k • x = 0 :=
        zero_mul (M₀ := k) x
      exact (congrArg f h1).trans ((hf.2 (epsilon_mem k) _).trans (by rw [h2, smul_zero]))
  rw [homD_apply, hd, smul_zero, sub_zero]
  rfl

variable (k) in
/-- The resolution, as an object of the differential graded category of modules. -/
noncomputable abbrev resolutionObj : DGModuleCat (exterior k) := ⟨(resolution k).toDGModule⟩

variable (k) in
/-- The ground ring, as an object of the differential graded category of modules. -/
noncomputable abbrev groundObj : DGModuleCat (exterior k) := ⟨ground k⟩

/-- **The maps of degree `-2 n` from the resolution to the ground ring are the elements of the
ground ring.** -/
noncomputable def valueAt (n : ℕ) :
    DGModuleCat.homDeg (resolutionObj k) (groundObj k) (-(2 * n)) ≃+ k :=
  AddEquiv.ofBijective
    (AddMonoidHom.mk' (fun f => (f.1.1 ((resolution k).gen ⟨n⟩).val : k)) fun _ _ => rfl) <| by
    refine ⟨(injective_iff_map_eq_zero _).2 fun f hf => ?_, fun c => ?_⟩
    · refine Subtype.ext (Subtype.ext (hom_ext_gen f.2 (zero_mem _) fun i => ?_))
      rcases eq_or_ne i n with rfl | h
      · exact hf
      · exact apply_gen_eq_zero f.2 (by omega)
    · classical
      have hv : ∀ i : ULift.{u} ℕ, (Pi.single ⟨n⟩ c : ULift.{u} ℕ → k) i ∈
          groundDeg k (2 * (i.down : ℤ) + -(2 * (n : ℤ))) := by
        rintro ⟨i⟩
        rcases eq_or_ne i n with rfl | h
        · rw [add_neg_cancel]
          exact AddSubgroup.mem_top _
        · rw [Pi.single_eq_of_ne fun e => h (congrArg ULift.down e)]
          exact zero_mem _
      have hf := SemifreeModule.extendDeg_mem (F := resolution k) (V := ground k) _ hv
      refine ⟨⟨⟨_, homPart_le_homTotal _ _ _ hf⟩, hf⟩, ?_⟩
      exact (SemifreeModule.extendDeg_gen (F := resolution k) (V := ground k) _ _ _).trans
        (Pi.single_eq_same (M := fun _ : ULift.{u} ℕ => k) _ _)

/-- In the other degrees there are no maps from the resolution to the ground ring. -/
theorem homDeg_eq_bot {m : ℤ} (h : ∀ n : ℕ, m ≠ -(2 * n)) :
    DGModuleCat.homDeg (resolutionObj k) (groundObj k) m = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun _ hf => Subtype.ext <| hom_ext_gen hf (zero_mem _) fun i =>
    apply_gen_eq_zero hf fun e => h i (by omega)

end ComplementaryLemmas.KoszulDuality
