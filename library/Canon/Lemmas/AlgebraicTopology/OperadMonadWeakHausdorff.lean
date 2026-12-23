import Canon.AlgebraicTopology.Operad.AssociatedMonad
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Separation.Regular

/-!
# The space `CX` of a weak Hausdorff space is weak Hausdorff

Let `C` be an operad of spaces and `X` a space with the base point `x₀`.  A space is weak
Hausdorff when the image of every continuous map from a compact Hausdorff space is closed.  This
file proves that the space `CX` of the monad associated to `C` is weak Hausdorff when `X` and
the spaces `C(j)` are.

Two pairs `(c, y)` and `(c', y')` have the same class in `CX` exactly when, after some entries
equal to `x₀` are deleted on both sides, the pairs differ by a relabelling.  For fixed arities
this is a finite union of conditions, each of which asks that finitely many pairs of points of
`X` or of a space `C(m)` agree; so the equivalence relation of `CX` is closed along compact
Hausdorff spaces, and the quotient is weak Hausdorff.
-/

universe u

open TopologicalSpace Topology

namespace Operad

namespace ClassMap

variable {C : Operad.{u}} {X : Type u}

/-- The pair obtained from `p = (c, y)` by deleting the entries of `y` at the indices where `b`
is true: `c` is composed with the point `∗` of `C(0)` at these indices and with the unit at the
others. -/
def red (p : Σ j, C.ops j × (Fin j → X)) (b : Fin p.1 → Bool) : Σ j, C.ops j × (Fin j → X) :=
  ⟨_, degen b p.2.1, fun m => p.2.2 (finSigmaFinEquiv.symm m).1⟩

/-- Differing by a relabelling is an equivalence relation. -/
theorem relStep_equivalence : Equivalence (RelStep (C := C) (X := X)) :=
  ⟨RelStep.refl, RelStep.symm, RelStep.trans⟩

/-- Two pairs with the same class up to relabelling differ by a relabelling. -/
theorem relStep_of_quot_eq {a b : Σ j, C.ops j × (Fin j → X)}
    (h : Quot.mk RelStep a = Quot.mk RelStep b) : RelStep a b :=
  relStep_equivalence.eqvGen_iff.1 (Quot.eqvGen_exact h)

/-- The class up to relabelling satisfies the rule of the relabellings. -/
theorem quot_relabel (j : ℕ) (σ : Equiv.Perm (Fin j)) (c : C.ops j) (y : Fin j → X) :
    Quot.mk RelStep (⟨j, C.relabel σ c, y⟩ : Σ j, C.ops j × (Fin j → X)) =
      Quot.mk RelStep ⟨j, c, y ∘ σ⟩ :=
  (Quot.sound ⟨σ, rfl, rfl⟩).symm

/-- The pairs `(∗, ∅)` and `(1, x)` written with a Boolean do not depend on how the Boolean is
given. -/
theorem slot_congr (β β' : Bool) (h : β = β') (g : Fin (cond β 0 1) → X) (x : X)
    (hg : ∀ s, g s = x) :
    RelStep (C := C) ⟨cond β 0 1, C.toData.pointOrUnit β, g⟩
      ⟨cond β' 0 1, C.toData.pointOrUnit β', fun _ => x⟩ := by
  subst h
  obtain rfl : g = fun _ => x := funext hg
  exact RelStep.refl _

/-- The pair written with the Boolean `true` is the empty pair. -/
theorem slot_true (β : Bool) (h : β = true) (x : X) :
    RelStep (C := C) ⟨cond β 0 1, C.toData.pointOrUnit β, fun _ => x⟩ ⟨0, default, Fin.elim0⟩ := by
  subst h
  exact RelStep.of_eq (Sigma.ext rfl (heq_of_eq (Prod.ext rfl (funext fun i => i.elim0))))

/-- Deleting entries commutes with relabelling. -/
theorem red_relStep {a a' : Σ j, C.ops j × (Fin j → X)} (τ : Fin a.1 ≃ Fin a'.1)
    (h1 : a'.2.1 = C.relabel τ a.2.1) (h2 : a.2.2 = a'.2.2 ∘ τ) (b : Fin a'.1 → Bool) :
    RelStep (red a (b ∘ τ)) (red a' b) := by
  obtain ⟨n, c, y⟩ := a
  obtain ⟨n', c', y'⟩ := a'
  dsimp only at τ h1 h2 b
  rw [h1, h2]
  refine relStep_of_quot_eq ?_
  exact (preMul_relabel quot_relabel τ c
    fun i => ⟨cond (b i) 0 1, C.toData.pointOrUnit (b i), fun _ => y' i⟩).symm

/-- A block of `γ(c; 1, …, ∗, …, 1)` belongs to an index where the Boolean is false. -/
theorem red_fst_false {n : ℕ} (b : Fin n → Bool) (m : Fin (∑ l, cond (b l) 0 1)) :
    b (finSigmaFinEquiv.symm m).1 = false := by
  obtain ⟨l, t⟩ := finSigmaFinEquiv.symm m
  show b l = false
  by_contra hb
  have h3 : cond (b l) 0 1 = 0 := by rw [Bool.eq_true_of_not_eq_false hb]; rfl
  have h := t.2
  omega

/-- A block of `γ(c; 1, …, ∗, …, 1)` has at most one position. -/
theorem red_fst_injective {n : ℕ} (b : Fin n → Bool) (m m' : Fin (∑ l, cond (b l) 0 1))
    (h : (finSigmaFinEquiv.symm m).1 = (finSigmaFinEquiv.symm m').1) : m = m' := by
  refine finSigmaFinEquiv.symm.injective ?_
  revert h
  generalize finSigmaFinEquiv.symm m = s
  generalize finSigmaFinEquiv.symm m' = s'
  obtain ⟨l, t⟩ := s
  obtain ⟨l', t'⟩ := s'
  intro h
  change l = l' at h
  subst h
  have h1 := t.2
  have h2 := t'.2
  have h3 : cond (b l) 0 1 ≤ 1 := by cases b l <;> simp
  exact congrArg (Sigma.mk l) (Fin.ext (by omega))

/-- Deleting entries twice is deleting once: if `B` is true where `b` is and, at the other
indices, where `b'` is true at the position that is left, then the pair obtained from `p` by
deleting along `b` and then along `b'` differs by a relabelling from the one obtained by deleting
along `B`. -/
theorem red_red (p : Σ j, C.ops j × (Fin j → X)) (b : Fin p.1 → Bool)
    (b' : Fin (∑ l, cond (b l) 0 1) → Bool) (B : Fin p.1 → Bool)
    (h1 : ∀ l, b l = true → B l = true)
    (h2 : ∀ m : Fin (∑ l, cond (b l) 0 1), B (finSigmaFinEquiv.symm m).1 = b' m) :
    RelStep (red (red p b) b') (red p B) := by
  obtain ⟨n, c, y⟩ := p
  dsimp only at b b' B h1 h2
  refine relStep_of_quot_eq ?_
  refine (cls_comp_comp quot_relabel _ _ c _ _ _).trans ?_
  refine Eq.trans ?_ (show preMul (Quot.mk RelStep) c
    (fun i => ⟨cond (B i) 0 1, C.toData.pointOrUnit (B i), fun _ => y i⟩) =
      Quot.mk RelStep (red ⟨n, c, y⟩ B) from rfl)
  refine preMul_congr quot_relabel c (fun i => ⟨_, _, fun r => _⟩) _ fun i => ?_
  by_cases hb : b i = true
  · exact (point_relStep (b i) hb _ _ _).trans (slot_true (B i) (h1 i hb) (y i)).symm
  · have hb' : b i = false := Bool.eq_false_iff.2 hb
    let t₀ : Fin (cond (b i) 0 1) := ⟨0, by rw [hb']; exact Nat.one_pos⟩
    have hB : b' (finSigmaFinEquiv ⟨i, t₀⟩) = B i := by
      have h := h2 (finSigmaFinEquiv ⟨i, t₀⟩)
      rw [Equiv.symm_apply_apply] at h
      exact h.symm
    refine (unit_relStep (b i) hb' _ _
      (fun t s => y (finSigmaFinEquiv.symm (finSigmaFinEquiv.symm
        (finSigmaFinEquiv (n := fun m => cond (b' m) 0 1)
          ⟨finSigmaFinEquiv (n := fun l => cond (b l) 0 1) ⟨i, t⟩, s⟩)).1).1) t₀).trans ?_
    refine slot_congr _ _ hB _ (y i) fun s => ?_
    simp only [Equiv.symm_apply_apply]

variable (x₀ : X)

/-- The pair `r` is obtained from `p` by deleting some entries equal to `x₀` and relabelling. -/
def IsRed (p r : Σ j, C.ops j × (Fin j → X)) : Prop :=
  ∃ b : Fin p.1 → Bool, (∀ l, b l = true → p.2.2 l = x₀) ∧ RelStep (red p b) r

variable {x₀}

/-- A relabelling is a deletion of no entry. -/
theorem IsRed.of_relStep {p r : Σ j, C.ops j × (Fin j → X)} (h : RelStep p r) : IsRed x₀ p r :=
  ⟨fun _ => false, fun _ hl => (Bool.false_ne_true hl).elim,
    (degen_false_relStep p.2.1 p.2.2).trans h⟩

/-- Deleting entries of a relabelled pair. -/
theorem IsRed.relStep_trans {p p' r : Σ j, C.ops j × (Fin j → X)} (h : RelStep p p')
    (h' : IsRed x₀ p' r) : IsRed x₀ p r := by
  obtain ⟨τ, h1, h2⟩ := h
  obtain ⟨b, hb, hr⟩ := h'
  exact ⟨b ∘ τ, fun l hl => (congrFun h2 l).trans (hb (τ l) hl), (red_relStep τ h1 h2 b).trans hr⟩

/-- Deleting entries twice. -/
theorem IsRed.trans {p r s : Σ j, C.ops j × (Fin j → X)} (h : IsRed x₀ p r)
    (h' : IsRed x₀ r s) : IsRed x₀ p s := by
  obtain ⟨b, hb, hr⟩ := h
  obtain ⟨b', hb', hs⟩ := IsRed.relStep_trans hr h'
  classical
  refine ⟨fun l => b l || decide (∃ m, (finSigmaFinEquiv.symm m).1 = l ∧ b' m = true),
    fun l hl => ?_, (red_red p b b' _ (fun l hl => ?_) fun m => ?_).symm.trans hs⟩
  · rcases Bool.or_eq_true_iff.1 hl with h | h
    · exact hb l h
    · obtain ⟨m, rfl, hm⟩ := of_decide_eq_true h
      exact hb' m hm
  · simp only [hl, Bool.true_or]
  · simp only [red_fst_false b m, Bool.false_or]
    rcases hm : b' m with _ | _
    · refine decide_eq_false ?_
      rintro ⟨m', h, hm'⟩
      rw [red_fst_injective b m' m h, hm] at hm'
      exact Bool.false_ne_true hm'
    · exact decide_eq_true ⟨m, rfl, hm⟩

/-- Two deletions of entries of one pair have a common further deletion. -/
theorem IsRed.diamond {q r₁ r₂ : Σ j, C.ops j × (Fin j → X)} (h₁ : IsRed x₀ q r₁)
    (h₂ : IsRed x₀ q r₂) : ∃ s, IsRed x₀ r₁ s ∧ IsRed x₀ r₂ s := by
  obtain ⟨b₁, hb₁, hr₁⟩ := h₁
  obtain ⟨b₂, hb₂, hr₂⟩ := h₂
  have hB : ∀ l, (b₁ l || b₂ l) = true → q.2.2 l = x₀ := fun l hl =>
    (Bool.or_eq_true_iff.1 hl).elim (hb₁ l) (hb₂ l)
  refine ⟨red q fun l => b₁ l || b₂ l, IsRed.relStep_trans hr₁.symm ?_,
    IsRed.relStep_trans hr₂.symm ?_⟩
  · exact ⟨fun m => b₁ (finSigmaFinEquiv.symm m).1 || b₂ (finSigmaFinEquiv.symm m).1,
      fun m hm => hB _ hm,
      red_red q b₁ _ _ (fun l hl => by simp only [hl, Bool.true_or]) fun m => rfl⟩
  · exact ⟨fun m => b₁ (finSigmaFinEquiv.symm m).1 || b₂ (finSigmaFinEquiv.symm m).1,
      fun m hm => hB _ hm,
      red_red q b₂ _ _ (fun l hl => by simp only [hl, Bool.or_true]) fun m => rfl⟩

/-- The pair `(σᵢ c, y)` is obtained from `(c, sᵢ y)` by deleting the entry of index `i`. -/
theorem isRed_degeneracy {j : ℕ} (i : Fin (j + 1)) (c : C.ops (j + 1)) (y : Fin j → X) :
    IsRed x₀ ⟨j + 1, c, Fin.insertNth i x₀ y⟩ ⟨j, C.degeneracy i c, y⟩ := by
  refine ⟨fun l => decide (l = i), fun l hl => ?_,
    ⟨finCongr (sum_arity_pointOrUnit i), degeneracy_eq i c, ?_⟩⟩
  · rw [of_decide_eq_true hl]
    exact Fin.insertNth_apply_same (α := fun _ => X) i x₀ y
  · funext m
    simp only [red, degen_fst, Fin.insertNth_apply_succAbove]
    rfl

/-- Two pairs with the same class in `CX` have a common deletion of entries equal to `x₀`, up
to relabelling. -/
theorem exists_isRed_of_eqvGen {p q : Σ j, C.ops j × (Fin j → X)}
    (h : Relation.EqvGen (monad.Rel C x₀) p q) : ∃ r, IsRed x₀ p r ∧ IsRed x₀ q r := by
  induction h with
  | rel p q h =>
    obtain ⟨j, i, c, y, rfl, rfl⟩ | ⟨j, σ, c, y, rfl, rfl⟩ := h
    · exact ⟨_, IsRed.of_relStep (RelStep.refl _), isRed_degeneracy i c y⟩
    · exact ⟨_, IsRed.of_relStep (RelStep.refl _), IsRed.of_relStep ⟨σ, rfl, rfl⟩⟩
  | refl p => exact ⟨p, IsRed.of_relStep (RelStep.refl _), IsRed.of_relStep (RelStep.refl _)⟩
  | symm p q _ ih =>
    obtain ⟨r, h1, h2⟩ := ih
    exact ⟨r, h2, h1⟩
  | trans p q r _ _ ih₁ ih₂ =>
    obtain ⟨r₁, hp, hq⟩ := ih₁
    obtain ⟨r₂, hq', hr⟩ := ih₂
    obtain ⟨s, hs₁, hs₂⟩ := IsRed.diamond hq hq'
    exact ⟨s, hp.trans hs₁, hr.trans hs₂⟩

end ClassMap

namespace monad

open ClassMap

variable {C : Operad.{u}} {X : Type u}

/-- The class of `(∗, ∅)` or of `(1, x)`, written with a Boolean that is true only if `x` is
the base point, is `η(x)`. -/
theorem mk_slot (x₀ : X) (β : Bool) (x : X) (h : β = true → x = x₀) :
    (Quot.mk (Rel C x₀) ⟨cond β 0 1, C.toData.pointOrUnit β, fun _ => x⟩ : Space C x₀) =
      Quot.mk (Rel C x₀) ⟨1, C.one, fun _ => x⟩ := by
  cases β
  · rfl
  · obtain rfl := h rfl
    exact ((unit_base (C := C) x).trans
      (congrArg (mk x default) (funext fun i => i.elim0))).symm

/-- Deleting entries equal to the base point does not change the class. -/
theorem mk_red (x₀ : X) {j : ℕ} (c : C.ops j) (y : Fin j → X) (b : Fin j → Bool)
    (hb : ∀ l, b l = true → y l = x₀) :
    (Quot.mk (Rel C x₀) (red ⟨j, c, y⟩ b) : Space C x₀) = mk x₀ c y := by
  have h1 := act_mk x₀ c fun i => ⟨cond (b i) 0 1, C.toData.pointOrUnit (b i), fun _ => y i⟩
  have h2 := act_mk x₀ c fun i => ⟨1, C.one, fun _ => y i⟩
  have h3 : (fun i => (Quot.mk (Rel C x₀)
      ⟨cond (b i) 0 1, C.toData.pointOrUnit (b i), fun _ => y i⟩ : Space C x₀)) =
      fun i => Quot.mk (Rel C x₀) ⟨1, C.one, fun _ => y i⟩ :=
    funext fun i => mk_slot x₀ (b i) (y i) (hb i)
  rw [h3, h2] at h1
  exact h1.symm.trans (ClassMap.preMul_unit (sound_perm x₀) c y)

/-- Two pairs have the same class in `CX` exactly when, after the deletion of some entries equal
to the base point on both sides, they differ by a relabelling. -/
theorem mk_eq_mk_iff_exists_red (x₀ : X) {j j' : ℕ} (c : C.ops j) (y : Fin j → X)
    (c' : C.ops j') (y' : Fin j' → X) :
    mk x₀ c y = mk x₀ c' y' ↔ ∃ (b : Fin j → Bool) (b' : Fin j' → Bool),
      (∀ l, b l = true → y l = x₀) ∧ (∀ l, b' l = true → y' l = x₀) ∧
        RelStep (red ⟨j, c, y⟩ b) (red ⟨j', c', y'⟩ b') := by
  constructor
  · intro h
    obtain ⟨r, ⟨b, hb, h1⟩, ⟨b', hb', h2⟩⟩ := exists_isRed_of_eqvGen (Quot.eqvGen_exact h)
    exact ⟨b, b', hb, hb', h1.trans h2.symm⟩
  · rintro ⟨b, b', hb, hb', h⟩
    rw [← mk_red x₀ c y b hb, ← mk_red x₀ c' y' b' hb']
    exact RelStep.ev_eq (sound_perm x₀) h

end monad

end Operad

/-- In a weak Hausdorff space, two continuous maps from a compact Hausdorff space agree on a
closed set. -/
theorem isClosed_eq_of_isClosed_range {Y : Type u} [TopologicalSpace Y]
    (hY : ∀ (K : CompHaus.{u}) (f : K → Y), Continuous f → IsClosed (Set.range f))
    (K : CompHaus.{u}) {f g : K → Y} (hf : Continuous f) (hg : Continuous g) :
    IsClosed {k | f k = g k} := by
  have hpt : ∀ y : Y, IsClosed ({y} : Set Y) := fun y => by
    have h := hY (CompHaus.of PUnit.{u + 1}) (fun _ => y) continuous_const
    rwa [Set.range_const] at h
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro k hk
  have hU : f ⁻¹' {g k}ᶜ ∈ 𝓝 k := ((hpt (g k)).isOpen_compl.preimage hf).mem_nhds hk
  obtain ⟨N, hN, hNc, hNU⟩ := exists_mem_nhds_isClosed_subset hU
  have hfN : IsClosed (f '' N) := by
    have : CompactSpace N := isCompact_iff_compactSpace.1 hNc.isCompact
    have h := hY (CompHaus.of N) (fun n => f n) (hf.comp continuous_subtype_val)
    have h' : Set.range (fun n : N => f n) = f '' N := by
      ext z
      constructor
      · rintro ⟨⟨n, hn⟩, rfl⟩
        exact ⟨n, hn, rfl⟩
      · rintro ⟨n, hn, rfl⟩
        exact ⟨⟨n, hn⟩, rfl⟩
    rwa [h'] at h
  have hV : g ⁻¹' (f '' N)ᶜ ∈ 𝓝 k := (hfN.isOpen_compl.preimage hg).mem_nhds (by
    rintro ⟨n, hn, h⟩
    exact hNU hn h)
  filter_upwards [hN, hV] with k' h1 h2 h3
  exact h2 ⟨k', h1, h3⟩

namespace Operad

namespace monad

open ClassMap

variable {C : Operad.{u}} {X : Type u} [TopologicalSpace X]

/-- Deleting inputs of an operation is continuous. -/
theorem continuous_degen {n : ℕ} (b : Fin n → Bool) :
    Continuous fun c : C.ops n => degen b c :=
  (C.continuous_comp fun l => cond (b l) 0 1).comp (continuous_id.prodMk continuous_const)

variable (x₀ : X)
  (hX : ∀ (K : CompHaus.{u}) (f g : K → X), Continuous f → Continuous g → IsClosed {k | f k = g k})
  (hC : ∀ (n : ℕ) (K : CompHaus.{u}) (f g : K → C.ops n), Continuous f → Continuous g →
    IsClosed {k | f k = g k})

include hX hC

/-- Two continuous families of pairs over a compact Hausdorff space have the same class in `CX`
on a closed set. -/
theorem isClosed_setOf_mk_eq_mk (K : CompHaus.{u}) {j j' : ℕ} {c : K → C.ops j} {y : K → Fin j → X}
    {c' : K → C.ops j'} {y' : K → Fin j' → X} (hc : Continuous c) (hy : Continuous y)
    (hc' : Continuous c') (hy' : Continuous y') :
    IsClosed {k | mk x₀ (c k) (y k) = mk x₀ (c' k) (y' k)} := by
  have h : {k | mk x₀ (c k) (y k) = mk x₀ (c' k) (y' k)} =
      ⋃ (b : Fin j → Bool), ⋃ (b' : Fin j' → Bool),
        ⋃ (τ : Fin (∑ l, cond (b l) 0 1) ≃ Fin (∑ l, cond (b' l) 0 1)),
          ((⋂ l, {k | b l = true → y k l = x₀}) ∩ ⋂ l, {k | b' l = true → y' k l = x₀}) ∩
            ({k | degen b' (c' k) = C.relabel τ (degen b (c k))} ∩
              ⋂ m, {k | y k (finSigmaFinEquiv.symm m).1 =
                y' k (finSigmaFinEquiv.symm (τ m)).1}) := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter]
    rw [mk_eq_mk_iff_exists_red]
    constructor
    · rintro ⟨b, b', hb, hb', τ, h1, h2⟩
      exact ⟨b, b', τ, ⟨hb, hb'⟩, h1, fun m => congrFun h2 m⟩
    · rintro ⟨b, b', τ, ⟨hb, hb'⟩, h1, h2⟩
      exact ⟨b, b', hb, hb', τ, h1, funext h2⟩
  rw [h]
  refine isClosed_iUnion_of_finite fun b => isClosed_iUnion_of_finite fun b' =>
    isClosed_iUnion_of_finite fun τ => ?_
  refine ((isClosed_iInter fun l => ?_).inter (isClosed_iInter fun l => ?_)).inter
    (IsClosed.inter ?_ (isClosed_iInter fun m => ?_))
  · by_cases hb : b l = true
    · simpa only [hb, forall_true_left] using
        hX K (fun k => y k l) (fun _ => x₀) ((continuous_apply l).comp hy) continuous_const
    · rw [Set.eq_univ_of_forall fun k (h : b l = true) => absurd h hb]
      exact isClosed_univ
  · by_cases hb : b' l = true
    · simpa only [hb, forall_true_left] using
        hX K (fun k => y' k l) (fun _ => x₀) ((continuous_apply l).comp hy') continuous_const
    · rw [Set.eq_univ_of_forall fun k (h : b' l = true) => absurd h hb]
      exact isClosed_univ
  · exact hC _ K _ _ ((continuous_degen b').comp hc')
      ((C.continuous_relabel τ).comp ((continuous_degen b).comp hc))
  · exact hX K _ _ ((continuous_apply _).comp hy) ((continuous_apply _).comp hy')

/-- Two continuous maps from a compact Hausdorff space to `CX` agree on a closed set. -/
theorem isClosed_setOf_eq (K : CompHaus.{u}) {f g : K → Space C x₀} (hf : Continuous f)
    (hg : Continuous g) : IsClosed {k | f k = g k} := by
  have key := (isQuotientMap_mk (C := C) x₀).continuous_comp_of_lift (W := PUnit.{1})
    (T := Prop) (k := 2) (fun _ z => z 0 ≠ z 1) (fun S _ a _ ha => ?_) K (fun _ => PUnit.unit)
    (fun k => ![f k, g k]) continuous_const
    (continuous_pi fun i => by
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa only [Matrix.cons_val_zero] using hf
      · rw [Fin.fin_one_eq_zero i]
        simpa only [Matrix.cons_val_succ, Matrix.cons_val_zero] using hg)
  · have h := isOpen_iff_continuous_mem.2 key
    rw [← isOpen_compl_iff]
    exact h
  · refine isOpen_iff_continuous_mem.1 (isOpen_iff_mem_nhds.2 fun s₀ hs₀ => ?_)
    obtain ⟨r, hr, hev⟩ := exists_continuous_sigma_lift ha s₀
    have h0 := hev.self_of_nhds
    have hcl := isClosed_setOf_mk_eq_mk x₀ hX hC S
      ((Summand.continuous_fst _).comp (hr 0)) ((Summand.continuous_snd _).comp (hr 0))
      ((Summand.continuous_fst _).comp (hr 1)) ((Summand.continuous_snd _).comp (hr 1))
    have hs₀' : s₀ ∈ {s | mk x₀ (r 0 s).1 (r 0 s).2 = mk x₀ (r 1 s).1 (r 1 s).2}ᶜ := by
      intro h
      refine hs₀ ?_
      show mk x₀ (a s₀ 0).2.1 (a s₀ 0).2.2 = mk x₀ (a s₀ 1).2.1 (a s₀ 1).2.2
      rw [h0 0, h0 1]
      exact h
    filter_upwards [hev, hcl.isOpen_compl.mem_nhds hs₀'] with s hs hs' h
    refine hs' ?_
    have h' : mk x₀ (a s 0).2.1 (a s 0).2.2 = mk x₀ (a s 1).2.1 (a s 1).2.2 := h
    rw [hs 0, hs 1] at h'
    exact h'

omit hX hC in
/-- `CX` is weak Hausdorff when `X` and the spaces `C(j)` are: the image of every continuous map
from a compact Hausdorff space to `CX` is closed. -/
theorem isClosed_range_compHaus
    (hX : ∀ (K : CompHaus.{u}) (f : K → X), Continuous f → IsClosed (Set.range f))
    (hC : ∀ (n : ℕ) (K : CompHaus.{u}) (f : K → C.ops n), Continuous f →
      IsClosed (Set.range f))
    (K : CompHaus.{u}) (f : K → Space C x₀) (hf : Continuous f) : IsClosed (Set.range f) := by
  rw [← (isQuotientMap_mk x₀).isClosed_preimage, isClosed_sigma_iff]
  intro j
  refine UCompactlyGeneratedSpace.isClosed.{u} fun L v => ?_
  have hW : IsClosed {p : L × K | mk x₀ (v p.1).1 (v p.1).2 = f p.2} :=
    isClosed_setOf_eq x₀ (fun K _ _ hf hg => isClosed_eq_of_isClosed_range hX K hf hg)
      (fun n K _ _ hf hg => isClosed_eq_of_isClosed_range (hC n) K hf hg) (CompHaus.of (L × K))
      ((isQuotientMap_mk x₀).continuous.comp
        ((continuous_sigmaMk (σ := fun j => Summand C X j) (i := j)).comp
          (v.continuous.comp continuous_fst)))
      (hf.comp continuous_snd)
  have h := isClosedMap_fst_of_compactSpace _ hW
  convert h using 1
  ext l
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨(l, k), hk.symm, rfl⟩
  · rintro ⟨⟨l', k⟩, hk, rfl⟩
    exact ⟨k, hk.symm⟩

end monad

end Operad
