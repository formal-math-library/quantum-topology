import Canon.Lemmas.ComplementaryLemmas.UpperShriek.Tower

/-!
# The exceptional inverse image of a quasi-finite algebra

For an algebra `B` over `A` that is quasi-finite and of finite type and an `A`-module `M`, the
`B`-module `Shriek A B M` consists of the germs at zero of the maps `B → M` that are `A`-linear on
a conductor of `B`. For finite `B` it is the module of `A`-linear maps `B → M`, and for a
localisation it is the localisation of `M`.
-/

namespace ComplementaryLemmas.UpperShriek

open Filter

variable (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
  [Algebra.FiniteType A B] [Algebra.QuasiFinite A B]

/-- The neighbourhoods of zero in `B`: the sets that contain a conductor over `A`. -/
def nhdZero : Filter B where
  sets := {s | ∃ J, IsConductor A B J ∧ (J : Set B) ⊆ s}
  univ_sets := by
    obtain ⟨J, hJ⟩ := exists_isConductor (A := A) (B := B)
    exact ⟨J, hJ, Set.subset_univ _⟩
  sets_of_superset := fun ⟨J, hJ, hs⟩ h => ⟨J, hJ, hs.trans h⟩
  inter_sets := fun ⟨J, hJ, hs⟩ ⟨J', hJ', hs'⟩ => by
    obtain ⟨J'', h, h₁, h₂⟩ := hJ.exists_le_inf hJ'
    exact ⟨J'', h, Set.subset_inter (le_trans h₁ hs) (le_trans h₂ hs')⟩

variable {A B}

theorem eventually_nhdZero {p : B → Prop} :
    (∀ᶠ b in nhdZero A B, p b) ↔ ∃ J, IsConductor A B J ∧ ∀ b ∈ J, p b := Iff.rfl

theorem IsConductor.eventually_mem {J : Submodule A B} (hJ : IsConductor A B J) :
    ∀ᶠ b in nhdZero A B, b ∈ J := ⟨J, hJ, fun _ => id⟩

theorem tendsto_mul_nhdZero (b : B) : Tendsto (fun x => b * x) (nhdZero A B) (nhdZero A B) := by
  rintro s ⟨J, hJ, hs⟩
  obtain ⟨n, hn⟩ := hJ.exists_mul_mem b
  exact ⟨_, hJ.pow n, fun x hx => hs (hn x hx)⟩

variable {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- A map `B → M` that is `A`-linear on the submodule `J`. -/
structure LinearOn (J : Submodule A B) (φ : B → M) : Prop where
  map_add : ∀ x ∈ J, ∀ y ∈ J, φ (x + y) = φ x + φ y
  map_smul : ∀ (a : A), ∀ x ∈ J, φ (a • x) = a • φ x

omit [Algebra.FiniteType A B] [Algebra.QuasiFinite A B] in
theorem LinearOn.mono {J J' : Submodule A B} {φ : B → M} (h : LinearOn J φ) (hJ : J' ≤ J) :
    LinearOn J' φ :=
  ⟨fun x hx y hy => h.map_add x (hJ hx) y (hJ hy), fun a x hx => h.map_smul a x (hJ hx)⟩

variable (A B M) in
/-- The maps `B → M` that are `A`-linear on some conductor. -/
def nearlyLinear : AddSubgroup (B → M) where
  carrier := {φ | ∃ J, IsConductor A B J ∧ LinearOn J φ}
  zero_mem' := by
    obtain ⟨J, hJ⟩ := exists_isConductor (A := A) (B := B)
    exact ⟨J, hJ, fun _ _ _ _ => (add_zero _).symm, fun a _ _ => (smul_zero a).symm⟩
  add_mem' := by
    rintro φ ψ ⟨J, hJ, hφ⟩ ⟨J', hJ', hψ⟩
    obtain ⟨J'', h, h₁, h₂⟩ := hJ.exists_le_inf hJ'
    refine ⟨J'', h, fun x hx y hy => ?_, fun a x hx => ?_⟩
    · simp only [Pi.add_apply, hφ.map_add x (h₁ hx) y (h₁ hy), hψ.map_add x (h₂ hx) y (h₂ hy)]
      abel
    · simp only [Pi.add_apply, hφ.map_smul a x (h₁ hx), hψ.map_smul a x (h₂ hx), smul_add]
  neg_mem' := by
    rintro φ ⟨J, hJ, hφ⟩
    refine ⟨J, hJ, fun x hx y hy => ?_, fun a x hx => ?_⟩
    · simp only [Pi.neg_apply, hφ.map_add x hx y hy, neg_add]
    · simp only [Pi.neg_apply, hφ.map_smul a x hx, smul_neg]

variable (A B M) in
/-- The maps `B → M` that vanish on some conductor. -/
def nearlyZero : AddSubgroup (B → M) where
  carrier := {φ | ∀ᶠ b in nhdZero A B, φ b = 0}
  zero_mem' := by
    rw [Set.mem_ofPred_eq]
    exact Eventually.of_forall fun _ => rfl
  add_mem' := fun h h' => by
    rw [Set.mem_ofPred_eq] at h h' ⊢
    filter_upwards [h, h'] with b h h'
    rw [Pi.add_apply, h, h', add_zero]
  neg_mem' := fun h => by
    rw [Set.mem_ofPred_eq] at h ⊢
    filter_upwards [h] with b h
    rw [Pi.neg_apply, h, neg_zero]

omit [Module A M] in
theorem mem_nearlyZero {φ : B → M} :
    φ ∈ nearlyZero A B M ↔ ∀ᶠ b in nhdZero A B, φ b = 0 := Iff.rfl

theorem nearlyLinear_congr {φ ψ : B → M} (h : ∀ᶠ b in nhdZero A B, φ b = ψ b) :
    φ ∈ nearlyLinear A B M ↔ ψ ∈ nearlyLinear A B M := by
  have key {φ ψ : B → M} (h : ∀ᶠ b in nhdZero A B, φ b = ψ b) (hφ : φ ∈ nearlyLinear A B M) :
      ψ ∈ nearlyLinear A B M := by
    obtain ⟨J, hJ, hφ⟩ := hφ
    obtain ⟨J', hJ', h⟩ := h
    obtain ⟨J'', h'', h₁, h₂⟩ := hJ.exists_le_inf hJ'
    refine ⟨J'', h'', fun x hx y hy => ?_, fun a x hx => ?_⟩
    · have := hφ.map_add x (h₁ hx) y (h₁ hy)
      rwa [h (h₂ hx), h (h₂ hy), h (h₂ (add_mem hx hy))] at this
    · have := hφ.map_smul a x (h₁ hx)
      rwa [h (h₂ hx), h (h₂ (J''.smul_mem a hx))] at this
  exact ⟨key h, key (h.mono fun _ => Eq.symm)⟩

theorem comp_mul_mem_nearlyLinear {φ : B → M} (hφ : φ ∈ nearlyLinear A B M) (b : B) :
    (fun x => φ (b * x)) ∈ nearlyLinear A B M := by
  obtain ⟨J, hJ, hφ⟩ := hφ
  obtain ⟨n, hn⟩ := hJ.exists_mul_mem b
  refine ⟨_, hJ.pow n, fun x hx y hy => ?_, fun a x hx => ?_⟩
  · rw [mul_add, hφ.map_add _ (hn x hx) _ (hn y hy)]
  · rw [mul_smul_comm, hφ.map_smul a _ (hn x hx)]

variable (A B M) in
/-- The exceptional inverse image of the `A`-module `M`: germs of `A`-linear maps `B → M`. -/
def Shriek : Type _ :=
  nearlyLinear A B M ⧸ (nearlyZero A B M).addSubgroupOf (nearlyLinear A B M)

instance : AddCommGroup (Shriek A B M) :=
  inferInstanceAs (AddCommGroup (_ ⧸ (nearlyZero A B M).addSubgroupOf (nearlyLinear A B M)))

/-- The germ of a map that is linear near zero. -/
def toShriek : nearlyLinear A B M →+ Shriek A B M :=
  QuotientAddGroup.mk' ((nearlyZero A B M).addSubgroupOf (nearlyLinear A B M))

open Classical in
variable (A) in
/-- The germ of a map `B → M` (zero if it is not linear near zero). -/
noncomputable def germ (φ : B → M) : Shriek A B M :=
  if h : φ ∈ nearlyLinear A B M then toShriek ⟨φ, h⟩ else 0

theorem germ_eq {φ : B → M} (hφ : φ ∈ nearlyLinear A B M) : germ A φ = toShriek ⟨φ, hφ⟩ :=
  dif_pos hφ

theorem exists_germ (γ : Shriek A B M) : ∃ φ ∈ nearlyLinear A B M, germ A φ = γ := by
  obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk'_surjective _ γ
  exact ⟨φ, φ.2, germ_eq φ.2⟩

theorem germ_eq_germ_iff {φ ψ : B → M} (hφ : φ ∈ nearlyLinear A B M)
    (hψ : ψ ∈ nearlyLinear A B M) : germ A φ = germ A ψ ↔ ∀ᶠ b in nhdZero A B, φ b = ψ b := by
  rw [germ_eq hφ, germ_eq hψ]
  refine QuotientAddGroup.eq.trans ?_
  rw [AddSubgroup.mem_addSubgroupOf, mem_nearlyZero]
  refine eventually_congr (Eventually.of_forall fun b => ?_)
  simp only [AddSubgroup.coe_add, NegMemClass.coe_neg, Pi.add_apply, Pi.neg_apply]
  rw [neg_add_eq_zero]

theorem germ_congr {φ ψ : B → M} (h : ∀ᶠ b in nhdZero A B, φ b = ψ b) :
    germ A φ = germ A ψ := by
  by_cases hφ : φ ∈ nearlyLinear A B M
  · exact (germ_eq_germ_iff hφ ((nearlyLinear_congr h).1 hφ)).2 h
  · rw [germ, germ, dif_neg hφ, dif_neg (mt (nearlyLinear_congr h).2 hφ)]

theorem germ_zero : germ A (0 : B → M) = 0 := by
  rw [germ_eq (zero_mem _)]
  exact map_zero _

theorem germ_add {φ ψ : B → M} (hφ : φ ∈ nearlyLinear A B M) (hψ : ψ ∈ nearlyLinear A B M) :
    germ A (φ + ψ) = germ A φ + germ A ψ := by
  rw [germ_eq hφ, germ_eq hψ, germ_eq (add_mem hφ hψ), ← map_add]
  rfl

theorem germ_eq_zero_iff {φ : B → M} (hφ : φ ∈ nearlyLinear A B M) :
    germ A φ = 0 ↔ ∀ᶠ b in nhdZero A B, φ b = 0 := by
  rw [← germ_zero, germ_eq_germ_iff hφ (zero_mem _)]
  rfl

/-- Multiplication by `b` on germs: `(b φ)(x) = φ(b x)`. -/
noncomputable def mulGerm (b : B) : Shriek A B M →+ Shriek A B M :=
  QuotientAddGroup.map _ _
    ({ toFun := fun φ => ⟨fun x => φ.1 (b * x), comp_mul_mem_nearlyLinear φ.2 b⟩
       map_zero' := rfl
       map_add' := fun _ _ => rfl } : nearlyLinear A B M →+ nearlyLinear A B M)
    fun φ hφ => by
      rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf, mem_nearlyZero]
      exact (tendsto_mul_nhdZero b).eventually
        (mem_nearlyZero.1 (AddSubgroup.mem_addSubgroupOf.1 hφ))

theorem mulGerm_germ (b : B) {φ : B → M} (hφ : φ ∈ nearlyLinear A B M) :
    mulGerm b (germ A φ) = germ A fun x => φ (b * x) := by
  rw [germ_eq hφ, germ_eq (comp_mul_mem_nearlyLinear hφ b)]
  rfl

noncomputable instance : Module B (Shriek A B M) where
  smul b γ := mulGerm b γ
  one_smul γ := by
    obtain ⟨φ, hφ, rfl⟩ := exists_germ γ
    exact (mulGerm_germ 1 hφ).trans (by simp only [one_mul])
  mul_smul b b' γ := by
    obtain ⟨φ, hφ, rfl⟩ := exists_germ γ
    change mulGerm (b * b') (germ A φ) = mulGerm b (mulGerm b' (germ A φ))
    rw [mulGerm_germ _ hφ, mulGerm_germ _ hφ, mulGerm_germ _ (comp_mul_mem_nearlyLinear hφ b')]
    exact congrArg (germ A) (funext fun x => congrArg φ (by ring))
  smul_zero b := map_zero _
  smul_add b := map_add _
  add_smul b b' γ := by
    obtain ⟨φ, hφ, rfl⟩ := exists_germ γ
    change mulGerm (b + b') (germ A φ) = mulGerm b (germ A φ) + mulGerm b' (germ A φ)
    rw [mulGerm_germ _ hφ, mulGerm_germ _ hφ, mulGerm_germ _ hφ,
      ← germ_add (comp_mul_mem_nearlyLinear hφ b) (comp_mul_mem_nearlyLinear hφ b')]
    obtain ⟨J, hJ, hφ⟩ := hφ
    refine germ_congr ?_
    filter_upwards [(tendsto_mul_nhdZero b).eventually hJ.eventually_mem,
      (tendsto_mul_nhdZero b').eventually hJ.eventually_mem] with x h h'
    rw [add_mul, hφ.map_add _ h _ h', Pi.add_apply]
  zero_smul γ := by
    obtain ⟨φ, hφ, rfl⟩ := exists_germ γ
    change mulGerm 0 (germ A φ) = 0
    rw [mulGerm_germ _ hφ, germ_eq_zero_iff (comp_mul_mem_nearlyLinear hφ 0)]
    obtain ⟨J, -, hφ⟩ := hφ
    refine Eventually.of_forall fun x => ?_
    have := hφ.map_smul 0 0 J.zero_mem
    rwa [zero_smul, zero_smul, ← zero_mul x] at this

theorem smul_germ (b : B) {φ : B → M} (hφ : φ ∈ nearlyLinear A B M) :
    b • germ A φ = germ A fun x => φ (b * x) := mulGerm_germ b hφ

end ComplementaryLemmas.UpperShriek
