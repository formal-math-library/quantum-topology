/-
The values of closed diagrams of states.
-/
import Canon.Bridge.Proofs.TQFT.Reconstruction.Families
import Canon.Bridge.Proofs.TQFT.Reconstruction.Gram

/-!
# The values of closed diagrams of states

The value of a family of generators with a matching of its legs is the form of its product with
the pairing state.  It respects the relations of the tensors of matchings, and a diagram with open
legs enters a closed one through the state which it cuts out.

## Main definitions

* `TensorReconstruction.Seed.closedValue`, `TensorReconstruction.Seed.ClosesTo`,
  `TensorReconstruction.Seed.Vanishes`.

## Main results

* `TensorReconstruction.Seed.isInvariant_closedValue`, `TensorReconstruction.Seed.closesTo`,
  `TensorReconstruction.Seed.isNegligible_of_vanishes`.
-/

open CategoryTheory MonoidalCategory
open scoped ComplexConjugate

noncomputable section

namespace TensorReconstruction

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {G : Type} {X : G → C}

/-- A diagram of generators. -/
abbrev GenDiagram (X : G → C) {K : Type} (κ : K → G) :=
  Diagram (Generator.arity (X := X)) Generator.colour κ

namespace Seed

variable (S : Seed X)

/-- The number is the form of the product of the family with the pairing state. -/
def IsClosedValue (ι : Type) (f : ι → Generator X) (π : GenLegs f → GenLegs f) (z : ℂ) : Prop :=
  ∃ (_ : Fintype ι) (x δ : State X (genColour f)),
    IsFamily f x ∧ S.IsPairing (genColour f) π δ ∧ z = S.pair x δ

/-- A closed diagram has at most one value. -/
theorem IsClosedValue.unique {ι : Type} {f : ι → Generator X} {π : GenLegs f → GenLegs f}
    {z z' : ℂ} (h : S.IsClosedValue ι f π z) (h' : S.IsClosedValue ι f π z') : z = z' := by
  obtain ⟨i, x, δ, hx, hδ, rfl⟩ := h
  obtain ⟨i', x', δ', hx', hδ', rfl⟩ := h'
  obtain rfl := Subsingleton.elim i i'
  rw [hx.unique hx', hδ.unique hδ']

open Classical in
/-- The value of a closed diagram of generators. -/
def closedValue (ι : Type) (f : ι → Generator X) (π : GenLegs f → GenLegs f) : ℂ :=
  if h : ∃ z, S.IsClosedValue ι f π z then h.choose else 0

variable {S}

/-- The value is the form of the product with the pairing state. -/
theorem closedValue_eq {ι : Type} [inst : Fintype ι] {f : ι → Generator X}
    {π : GenLegs f → GenLegs f} {x δ : State X (genColour f)} (hx : IsFamily f x)
    (hδ : S.IsPairing (genColour f) π δ) : S.closedValue ι f π = S.pair x δ := by
  have h : S.IsClosedValue ι f π (S.pair x δ) := ⟨inst, x, δ, hx, hδ, rfl⟩
  rw [closedValue, dif_pos ⟨_, h⟩]
  exact IsClosedValue.unique S (Exists.choose_spec (⟨_, h⟩ : ∃ z, S.IsClosedValue ι f π z)) h

/-- The state with no legs pairs with itself to `1`. -/
theorem pair_emptyState {L : Type} [Fintype L] [IsEmpty L] (c : L → G) :
    S.pair (emptyState (X := X) c) (emptyState c) = 1 := by
  rw [pair, emptyState, Reversal.IsUnitary.dag_inv (S.isUnitary_emptyIso c), Iso.inv_hom_id,
    S.value_id]

/-- The values respect the relations of the tensors of matchings. -/
theorem isInvariant_closedValue :
    IsInvariant (Generator.arity (X := X)) Generator.colour S.dim S.closedValue where
  congr ι ι' _ _ σ f π hπ := by
    classical
    obtain ⟨x, hx⟩ := exists_isFamily (f ∘ σ)
    obtain ⟨δ, hδ⟩ := S.exists_isPairing (genColour f) hπ
    have hσ : ∀ l, genColour (f ∘ σ) ((legsCongr σ f).symm l) = genColour f l := fun l =>
      (genColour_legsCongr σ f _).symm.trans
        (congrArg (genColour f) ((legsCongr σ f).apply_symm_apply l))
    have hδ' := hδ.relabel (legsCongr σ f).symm hσ
      (ρ := (legsCongr σ f).symm ∘ π ∘ legsCongr σ f) fun l => by simp
    rw [closedValue_eq hx hδ', closedValue_eq (hx.congr σ f) hδ]
    refine (S.pair_relabel (legsCongr σ f) (genColour_legsCongr σ f) _ _).symm.trans ?_
    refine congrArg (S.pair _) ((Category.assoc _ _ _).trans ?_)
    rw [relabel_trans]
    exact (congrArg (δ ≫ ·)
      (relabel_hom_eq_id (fun l => (legsCongr σ f).apply_symm_apply l) _)).trans
      (Category.comp_id δ)
  empty ι _ f π := by
    let : Fintype ι := Fintype.ofFinite ι
    rw [closedValue_eq (IsFamily.nil f) (IsPairing.nil (genColour f) π), pair_emptyState]
  respects ι _ f s α hs h0 := by
    classical
    obtain ⟨x, hx⟩ := exists_isFamily f
    choose δ hδ using fun p : s => S.exists_isPairing (genColour f) (hs p.1 p.2)
    let m : Index S.dim (genColour f) → ℂ := ∑ p : s, α p.1 • matchTensor S.dim (genColour f) p.1
    have hm : m = 0 :=
      (Finset.sum_coe_sort s fun π => α π • matchTensor S.dim (genColour f) π).trans h0
    have hnull : ∑ p : s, ∑ q : s, conj (α p.1) * conj (conj (α q.1)) * S.pair (δ p) (δ q) = 0 := by
      calc _ = ∑ p : s, conj (α p.1) * pairing S.dim (genColour f)
            (matchTensor S.dim (genColour f) p.1) m := by
            simp only [m, map_sum, map_smul, smul_eq_mul, Finset.mul_sum, Complex.conj_conj]
            exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
              rw [pair_eq_pairing (hδ p) (hδ q)]
              ring
        _ = 0 := by simp [hm]
    have h := congrArg conj (S.eq_zero_of_null δ (fun p : s => conj (α p.1)) hnull x)
    rw [map_sum, map_zero] at h
    refine ((Finset.sum_coe_sort s fun π => α π * S.closedValue ι f π).symm).trans
      ((Finset.sum_congr rfl fun p _ => ?_).trans h)
    rw [map_mul, Complex.conj_conj, S.conj_pair, closedValue_eq hx (hδ p)]

variable (S)

/-- The state which a diagram puts into every closed diagram containing it. -/
def ClosesTo {K : Type} [Fintype K] {κ : K → G}
    (D : GenDiagram X κ) (x : State X κ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (g : ι → Generator X) (y : State X (genColour g)), IsFamily g y →
    ∀ (ρ : K ⊕ GenLegs g → K ⊕ GenLegs g) (δ : State X (Sum.elim κ (genColour g))),
      S.IsPairing (Sum.elim κ (genColour g)) ρ δ →
        S.closedValue (D.ι ⊕ ι) (Sum.elim D.state g) (D.close ρ) = S.pair (mulState x y) δ

/-- A combination of states which pairs to zero with every state. -/
def Vanishes {L : Type} [Fintype L] {c : L → G} {t : ℕ} (x : Fin t → State X c) (β : Fin t → ℂ) :
    Prop :=
  ∀ z : State X c, ∑ j, β j * S.pair (x j) z = 0

variable {S}

/-- The paired legs of a diagram cut its product by their pairing state. -/
theorem closesTo {K P : Type} [Fintype K] [Fintype P] {κ : K → G}
    (D : GenDiagram X κ) (φ : P ⊕ K ≃ GenLegs D.state)
    (hφ : ∀ k, φ (Sum.inr k) = D.open' k) {p : P → G}
    (hp : ∀ q, Sum.elim p κ (φ.symm q) = genColour D.state q) {π : P → P}
    (hπ : ∀ q, D.pair (φ (Sum.inl q)) = φ (Sum.inl (π q))) {δ₀ : State X p}
    (hδ₀ : S.IsPairing p π δ₀) {x₀ : State X (genColour D.state)} (hx₀ : IsFamily D.state x₀) :
    S.ClosesTo D ((x₀ ≫ (TensorReconstruction.relabel φ.symm hp).hom) ≫ cutLeft (S.dag δ₀)) := by
  intro ι _ g y hy ρ δ hδ
  have ha : ∀ l, Sum.elim p (Sum.elim κ (genColour g)) (Equiv.sumAssoc P K (GenLegs g) l) =
      Sum.elim (Sum.elim p κ) (genColour g) l := by rintro ((_ | _) | _) <;> rfl
  have hs : ∀ l, Sum.elim (Sum.elim p κ) (genColour g)
      (φ.symm.sumCongr (Equiv.refl (GenLegs g)) l) =
      Sum.elim (genColour D.state) (genColour g) l := by
    rintro (l | l)
    exacts [hp l, rfl]
  let σ : P ⊕ (K ⊕ GenLegs g) ≃ GenLegs (Sum.elim D.state g) :=
    ((Equiv.sumAssoc P K (GenLegs g)).symm.trans (φ.sumCongr (Equiv.refl _))).trans
      (legsSum D.state g)
  have hσ : ∀ l, genColour (Sum.elim D.state g) (σ l) =
      Sum.elim p (Sum.elim κ (genColour g)) l := by
    rintro (q | k | l)
    · exact (hp (φ (Sum.inl q))).symm.trans
        (congrArg (Sum.elim p κ) (φ.symm_apply_apply (Sum.inl q)))
    · exact (hp (φ (Sum.inr k))).symm.trans
        (congrArg (Sum.elim p κ) (φ.symm_apply_apply (Sum.inr k)))
    · rfl
  have hopen : ∀ k, σ (Sum.inr k) = D.openSum k := by
    rintro (k | l)
    · exact congrArg inLeft (hφ k)
    · rfl
  have hclose : ∀ l, D.close ρ (σ l) = σ (Sum.map π ρ l) := by
    rintro (q | k)
    · have h : D.pairSum (σ (Sum.inl q)) = σ (Sum.inl (π q)) := congrArg inLeft (hπ q)
      refine (D.close_of_notMem ρ fun hmem => hδ₀.isMatching.apply_ne q ?_).trans h
      exact Sum.inl_injective (σ.injective (h.symm.trans ((D.pairSum_eq_iff _).2 hmem)))
    · rw [hopen, D.close_openSum]
      exact (hopen (ρ k)).symm
  rw [closedValue_eq (hx₀.mul hy) ((hδ₀.mul hδ).relabel σ hσ hclose)]
  have hσ' : ∀ l, Sum.elim p (Sum.elim κ (genColour g)) (σ.symm l) =
      genColour (Sum.elim D.state g) l := fun l =>
    (hσ (σ.symm l)).symm.trans (congrArg _ (σ.apply_symm_apply l))
  rw [← S.pair_relabel σ.symm hσ', Category.assoc (mulState δ₀ δ), relabel_trans]
  refine Eq.trans (congrArg (S.pair _) ((congrArg (mulState δ₀ δ ≫ ·) (relabel_hom_eq_id
    (σ := σ.trans σ.symm) (fun l => σ.symm_apply_apply l) _)).trans (Category.comp_id _))) ?_
  rw [pair, pair,
    Reversal.dag_mulState, ← mulState_assoc_cutLeft _ y _ ha,
    ← mulState_relabel_left x₀ y φ.symm hp hs]
  simp only [Category.assoc, relabel_trans]
  refine congrArg (fun m => S.value (mulState x₀ y ≫ m)) ?_
  congr 1
  refine relabel_hom_congr ?_ _ _
  rintro (l | l) <;> rfl

/-- A state times another one pairs as the state alone with some state. -/
theorem exists_pair_mulState {K L : Type} [Fintype K] [Fintype L] {κ : K → G} {c : L → G}
    (y : State X c) (δ : State X (Sum.elim κ c)) :
    ∃ z : State X κ, ∀ x : State X κ, S.pair (mulState x y) δ = S.pair x z := by
  refine ⟨S.dag ((ρ_ (prodObj X κ)).inv ≫ prodObj X κ ◁ y ≫ (mulIso κ c).hom ≫ S.dag δ),
    fun x => ?_⟩
  rw [pair, pair, S.dag_dag, mulState, tensorHom_def, unitors_inv_equal]
  simp only [Category.assoc]
  rw [← rightUnitor_inv_naturality_assoc]

/-- A combination of diagrams whose states vanish is negligible. -/
theorem isNegligible_of_vanishes {K : Type} [Fintype K] {κ : K → G} {t : ℕ}
    {D : Fin t → GenDiagram X κ} {x : Fin t → State X κ}
    (hD : ∀ j, S.ClosesTo (D j) (x j)) {β : Fin t → ℂ} (hx : S.Vanishes x β) :
    IsNegligible S.closedValue D β := by
  intro ι _ g ρ hρ
  obtain ⟨y, hy⟩ := exists_isFamily g
  obtain ⟨δ, hδ⟩ := S.exists_isPairing _ hρ
  obtain ⟨z, hz⟩ := exists_pair_mulState (κ := κ) y δ
  refine (Finset.sum_congr rfl fun j _ => ?_).trans (hx z)
  rw [hD j ι g y hy ρ δ hδ, hz]

end Seed

end TensorReconstruction
