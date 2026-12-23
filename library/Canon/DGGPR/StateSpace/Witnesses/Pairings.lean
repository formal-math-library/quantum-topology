import Canon.Lemmas.DGGPR.Bichrome.ClosedValue
import Canon.Lemmas.DGGPR.Bichrome.Vectors
import Canon.Lemmas.StatementNotions.DGGPR.EmptyStateSpace

/-!
# Pairings of fillings and cofillings

The pairings `⟨M', -⟩` of bichrome cobordisms in terms of the sets of values of the renormalised
invariant on the closed composites.
-/

noncomputable section

open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set
open scoped Manifold ContDiff

universe w v u

namespace DGGPR.StateSpaceTest

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {S S' : DecoratedSurface C}

variable (i S) in
/-- The admissible cobordisms from the empty surface to `S`. -/
abbrev Filling : Type _ := {M : BichromeCobordism i DecoratedSurface.empty S // M.IsAdmissible}

variable (i S) in
/-- The admissible cobordisms from `S` to the empty surface. -/
abbrev Cofilling : Type _ := {M : BichromeCobordism i S DecoratedSurface.empty // M.IsAdmissible}

/-- The class of an admissible cobordism. -/
def toClass (M : {M : BichromeCobordism i S S' // M.IsAdmissible}) : AdmissibleClass i S S' :=
  Quot.mk _ M

/-- The cobordism without points of weight `n`. -/
def emptyClass (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) (S S' : DecoratedSurface C)
    [IsEmpty S.surface.carrier] [IsEmpty S'.surface.carrier] (n : ℤ) :
    {M : BichromeCobordism i S S' // M.IsAdmissible} :=
  ⟨⟨.ofIsEmpty S.blue S'.blue n, fun r => r.elim0, fun b => b.1.elim0, fun c => c.elim0⟩,
    fun x => isEmptyElim (α := (emptyBordism S.surface S'.surface).carrier) x⟩

instance (S S' : DecoratedSurface C) [IsEmpty S.surface.carrier] [IsEmpty S'.surface.carrier]
    (n : ℤ) : IsEmpty (emptyClass i S S' n).1.toDecorated.toBordismB.carrier :=
  inferInstanceAs (IsEmpty (emptyBordism S.surface S'.surface).carrier)

section Pick

variable {k : Type*} [Zero k] {s : Set k}

open Classical in
/-- An element of a set of scalars, and zero for the empty set. -/
def pick (s : Set k) : k := if h : s.Nonempty then h.some else 0

theorem pick_mem_or (s : Set k) : pick s ∈ s ∨ s = ∅ ∧ pick s = 0 := by
  rcases s.eq_empty_or_nonempty with rfl | h
  · exact .inr ⟨rfl, dif_neg Set.not_nonempty_empty⟩
  · exact .inl (by rw [pick, dif_pos h]; exact h.some_mem)

theorem pick_eq (hs : s.Subsingleton) {z : k} (hz : z ∈ s) : pick s = z :=
  hs ((pick_mem_or s).resolve_right fun h => h.1.le hz) hz

end Pick

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {hF : TensorCat.IsDualCoend (𝟭 C) F i} {Λ : 𝟙_ C ⟶ F}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} {D δ : k}
  {M N X Y : BichromeCobordism i (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty} {z : k}

variable (θ hF Λ t D δ) in
/-- The values of the renormalised invariant on a closed cobordism. -/
def values (X : BichromeCobordism i (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty) : Set k :=
  {z | IsClosedValue k θ hF Λ t D δ X z}

/-- Diffeomorphic closed cobordisms have the same values. -/
theorem values_congr (e : X.toDecorated.IsDiffeomorphic Y.toDecorated) :
    values θ hF Λ t D δ X = values θ hF Λ t D δ Y := by
  have key {X Y : BichromeCobordism i DecoratedSurface.empty DecoratedSurface.empty}
      (e : X.toDecorated.IsDiffeomorphic Y.toDecorated) :
      values θ hF Λ t D δ X ⊆ values θ hF Λ t D δ Y := fun z h => by
    let E := emptyClass i DecoratedSurface.empty DecoratedSurface.empty 0
    have hE := DecoratedCobordism.isMappingCylinder_ofIsEmpty
      (DecoratedSurface.empty : DecoratedSurface C).blue DecoratedSurface.empty.blue (.refl _ _ _)
    obtain ⟨Z, hZ⟩ := X.exists_isGluing E.1
    have h1 := IsClosedValue.union X E.1 Y z _ h (.empty E.1 inferInstance)
      (StatementNotions.DGGPR.isGluing_of_isDiffeomorphic hZ
        ((DecoratedCobordism.gluing_refl hE hZ).trans e))
    have h2 : z * δ ^ E.1.toDecorated.weight = z :=
      (congrArg (z * ·) (zpow_zero δ)).trans (mul_one z)
    rwa [h2] at h1
  exact (key e).antisymm (key e.symm)

variable (θ hF Λ t D δ) in
/-- The renormalised invariant has at most one value on each admissible closed cobordism. -/
def IsSingleValued : Prop :=
  ∀ X : BichromeCobordism i (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty,
    X.IsAdmissible → (values θ hF Λ t D δ X).Subsingleton

/-- The invariant has one value on closed cobordisms only for nonzero `δ`. -/
theorem IsSingleValued.ne_zero (hL : IsSingleValued θ hF Λ t D δ) : δ ≠ 0 := by
  rintro rfl
  let E := emptyClass i (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty
  have h : IsClosedValue k θ hF Λ t D 0 (E 0).1 _ := .union (E 1).1 (E (-1)).1 (E 0).1 _ _
    (.empty _ inferInstance) (.empty _ inferInstance)
    (StatementNotions.DGGPR.isGluing_of_isEmpty _ _ _ rfl)
  have h0 := hL _ (E 0).2 h (.empty (E 0).1 inferInstance)
  have h1 : (0 : k) ^ (1 : ℤ) * 0 ^ (-1 : ℤ) = 0 ^ (0 : ℤ) := h0
  simp at h1

/-- The values of a disjoint union are products. -/
theorem pick_values_of_isGluing (hδ : δ ≠ 0) (hX : (values θ hF Λ t D δ X).Subsingleton)
    (h : M.toDecorated.IsGluing N.toDecorated X.toDecorated) :
    pick (values θ hF Λ t D δ X) =
      pick (values θ hF Λ t D δ M) * pick (values θ hF Λ t D δ N) := by
  rcases pick_mem_or (values θ hF Λ t D δ M) with hM | ⟨hM, hM'⟩
  · rcases pick_mem_or (values θ hF Λ t D δ N) with hN | ⟨hN, hN'⟩
    · exact pick_eq hX (.union M N X _ _ hM hN h)
    · rw [hN', mul_zero]
      refine ((pick_mem_or _).resolve_left fun hx => ?_).2
      obtain ⟨_, y, -, hy, -⟩ := (isClosedValue_iff_of_isGluing hδ h).1 hx
      exact hN.le hy
  · rw [hM', zero_mul]
    refine ((pick_mem_or _).resolve_left fun hx => ?_).2
    obtain ⟨y, -, hy, -⟩ := (isClosedValue_iff_of_isGluing hδ h).1 hx
    exact hM.le hy

variable (θ hF Λ t D δ) in
/-- The values on the closed composites of the fillings of a class with `M'`. -/
def pairingValues (M' : BichromeCobordism i S DecoratedSurface.empty) :
    AdmissibleClass i DecoratedSurface.empty S → Set k :=
  Quot.lift (fun N => values θ hF Λ t D δ (N.1.exists_isGluing M').choose) fun N N' h =>
    values_congr ((N.1.exists_isGluing M').choose_spec.isDiffeomorphic_congr h
      M'.toDecorated.isDiffeomorphic_refl (N'.1.exists_isGluing M').choose_spec)

theorem pairingValues_mk {M' : BichromeCobordism i S DecoratedSurface.empty}
    {N : {M : BichromeCobordism i DecoratedSurface.empty S // M.IsAdmissible}}
    (hX : N.1.toDecorated.IsGluing M'.toDecorated X.toDecorated) :
    pairingValues θ hF Λ t D δ M' (Quot.mk _ N) = values θ hF Λ t D δ X :=
  values_congr ((N.1.exists_isGluing M').choose_spec.isDiffeomorphic hX)

/-- A pairing takes one of the values on each class of fillings, and is zero where there is none. -/
theorem isPairing_iff {M' : BichromeCobordism i S DecoratedSurface.empty}
    {l : AdmissibleClass i DecoratedSurface.empty S → k} :
    IsPairing k θ hF Λ t D δ M' l ↔ ∀ N, l N ∈ pairingValues θ hF Λ t D δ M' N ∨
      pairingValues θ hF Λ t D δ M' N = ∅ ∧ l N = 0 := by
  constructor
  · rintro h ⟨N⟩
    obtain ⟨X, hX⟩ := N.1.exists_isGluing M'
    refine (h N X hX).imp (fun h => ?_) fun ⟨h, h0⟩ => ⟨?_, h0⟩
    · exact (pairingValues_mk hX).superset h
    · exact (pairingValues_mk hX).trans (eq_empty_of_forall_notMem h)
  · intro h N X hX
    exact (h (Quot.mk _ N)).imp (fun h => (pairingValues_mk hX).le h) fun ⟨h, h0⟩ =>
      ⟨fun z hz => h.le ((pairingValues_mk hX).superset hz), h0⟩

theorem isPairing_pick (M' : BichromeCobordism i S DecoratedSurface.empty) :
    IsPairing k θ hF Λ t D δ M' fun N => pick (pairingValues θ hF Λ t D δ M' N) :=
  isPairing_iff.2 fun _ => pick_mem_or _

/-- A pairing that takes a given value. -/
theorem exists_isPairing_eq (M' : BichromeCobordism i S DecoratedSurface.empty)
    (N : {M : BichromeCobordism i DecoratedSurface.empty S // M.IsAdmissible})
    (hX : N.1.toDecorated.IsGluing M'.toDecorated X.toDecorated)
    (hz : IsClosedValue k θ hF Λ t D δ X z) :
    ∃ l, IsPairing k θ hF Λ t D δ M' l ∧ l (Quot.mk _ N) = z := by
  classical
  refine ⟨Function.update (fun N => pick (pairingValues θ hF Λ t D δ M' N)) (Quot.mk _ N) z,
    isPairing_iff.2 fun N' => ?_, Function.update_self _ _ _⟩
  by_cases h : N' = Quot.mk _ N
  · subst h
    rw [Function.update_self, pairingValues_mk hX]
    exact .inl hz
  · rw [Function.update_of_ne h]
    exact pick_mem_or _

/-- When the invariant has at most one value on admissible closed cobordisms, each cofilling has one
pairing. -/
theorem isPairing_iff_eq_pick (hL : IsSingleValued θ hF Λ t D δ)
    {M' : BichromeCobordism i S DecoratedSurface.empty} (hM' : M'.IsAdmissible)
    {l : AdmissibleClass i DecoratedSurface.empty S → k} :
    IsPairing k θ hF Λ t D δ M' l ↔ l = fun N => pick (pairingValues θ hF Λ t D δ M' N) := by
  refine ⟨fun h => funext fun N => ?_, fun h => h ▸ isPairing_pick M'⟩
  rcases isPairing_iff.1 h N with h | ⟨h, h0⟩
  · obtain ⟨N, rfl⟩ := Quot.exists_rep N
    obtain ⟨X, hX⟩ := N.1.exists_isGluing M'
    rw [pairingValues_mk hX] at h ⊢
    exact (pick_eq (hL X (N.2.of_isGluing hM' hX)) h).symm
  · rw [h0, ((pick_mem_or _).resolve_left fun h' => h.le h').2]

/-- A combination of fillings is zero in the state space when all pairings vanish on it. -/
theorem mk_eq_zero_iff (a : AdmissibleClass i DecoratedSurface.empty S →₀ k) :
    (Submodule.Quotient.mk a : StateSpace k θ hF Λ t D δ S) = 0 ↔
      ∀ (M' : BichromeCobordism i S DecoratedSurface.empty) (l), M'.IsAdmissible →
        IsPairing k θ hF Λ t D δ M' l → Finsupp.linearCombination k l a = 0 := by
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_iInf]
  exact ⟨fun h M' l hM' hl => h ⟨l, M', hM', hl⟩, fun h ⟨l, M', hM', hl⟩ => h M' l hM' hl⟩

/-- When all pairings are multiples of one function `f` on the fillings, the state space is the
ground field. -/
theorem exists_equiv_of_isPairing (f : AdmissibleClass i DecoratedSurface.empty S → k)
    (h : ∀ (M' : BichromeCobordism i S DecoratedSurface.empty) (l), M'.IsAdmissible →
      IsPairing k θ hF Λ t D δ M' l → ∃ c : k, l = c • f)
    (hf : ∃ (M' : BichromeCobordism i S DecoratedSurface.empty) (l : _) (N : _), M'.IsAdmissible ∧
      IsPairing k θ hF Λ t D δ M' l ∧ l N ≠ 0) :
    ∃ e : StateSpace k θ hF Λ t D δ S ≃ₗ[k] k,
      ∀ N, e (Submodule.Quotient.mk (Finsupp.single N 1)) = f N := by
  obtain ⟨M₀, l₀, N₀, hM₀, hl₀, hne⟩ := hf
  obtain ⟨c₀, rfl⟩ := h M₀ l₀ hM₀ hl₀
  have hc₀ : c₀ ≠ 0 := left_ne_zero_of_mul hne
  have hN₀ : f N₀ ≠ 0 := right_ne_zero_of_mul hne
  have hsurj : Function.Surjective (Finsupp.linearCombination k f) := fun x =>
    ⟨Finsupp.single N₀ (x / f N₀), by simp [hN₀]⟩
  have hlc : ∀ c : k, Finsupp.linearCombination k (c • f) = c • Finsupp.linearCombination k f :=
    fun c => Finsupp.lhom_ext fun N a => by simp [mul_left_comm]
  have hker : LinearMap.ker (Finsupp.linearCombination k f) =
      ⨅ l : {l : AdmissibleClass i DecoratedSurface.empty S → k //
        ∃ M' : BichromeCobordism i S DecoratedSurface.empty,
          M'.IsAdmissible ∧ IsPairing k θ hF Λ t D δ M' l},
        LinearMap.ker (Finsupp.linearCombination k l.1) := by
    refine le_antisymm (le_iInf fun ⟨l, M', hM', hl⟩ a ha => ?_)
      (iInf_le_of_le ⟨_, M₀, hM₀, hl₀⟩ fun a ha => ?_)
    · obtain ⟨c, rfl⟩ := h M' l hM' hl
      rw [LinearMap.mem_ker] at ha ⊢
      rw [hlc, LinearMap.smul_apply, ha, smul_zero]
    · rw [LinearMap.mem_ker] at ha ⊢
      rw [hlc, LinearMap.smul_apply] at ha
      exact (smul_eq_zero.1 ha).resolve_left hc₀
  exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans
    ((Finsupp.linearCombination k f).quotKerEquivOfSurjective hsurj), fun N => by
      simp [Submodule.quotEquivOfEq_mk]⟩

end DGGPR.StateSpaceTest

end
