/-
The two-chart complex of a unimodular bundle on a curve.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Euler.ChartModule

/-!
# Two charts of a unimodular bundle

Let `t` be a non-constant element of a curve field, `E₀` and `E₁` modules with trivialised
determinant on the parts where `t` and `t⁻¹` are finite, with one localisation `E`. Their stalks
form a lattice family with `H⁰ = E₀ ∩ E₁` and `H¹ = E / (E₀ + E₁)`, so the difference of the
dimensions is `n (1 - g)`.

## Main results

* `CurveField.finrank_inf_sub_finrank_quotient`.
-/

open Module AlgebraicSet Function

namespace CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsCurveField k K]
  {V : Type*} [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]
  [FiniteDimensional K V]

/-- **The Euler characteristic of a unimodular bundle given on two charts.** -/
theorem finrank_inf_sub_finrank_quotient {n : ℕ} (hn : finrank K V = n) {t : K}
    (ht : Transcendental k t) {ω : V [⋀^Fin n]→ₗ[K] K} {E₀ E₁ E : Submodule k V}
    (h₀ : IsUnimodular t ω E₀) (h₁ : IsUnimodular t⁻¹ ω E₁)
    (hE₀ : ∀ e, e ∈ E ↔ ∃ N : ℕ, t ^ N • e ∈ E₀)
    (hE₁ : ∀ e, e ∈ E ↔ ∃ N : ℕ, t⁻¹ ^ N • e ∈ E₁) :
    (finrank k ↥(E₀ ⊓ E₁) : ℤ) - finrank k (E ⧸ (E₀ ⊔ E₁).comap E.subtype) =
      n * (1 - genus k K : ℤ) := by
  classical
  subst hn
  have ht0 : t ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  have ht' : Transcendental k t⁻¹ := fun h => ht (inv_inv t ▸ h.inv)
  have hinv : ∀ x : Place k K, t ∉ x.ring → t⁻¹ ∈ x.ring := fun x hx =>
    (x.ring.mem_or_inv_mem t).resolve_left hx
  have hsub₀ : E₀ ≤ E := fun e he => (hE₀ e).2 ⟨0, by simpa using he⟩
  have hsub₁ : E₁ ≤ E := fun e he => (hE₁ e).2 ⟨0, by simpa using he⟩
  let std := Module.finBasis K V
  have hch₀ : ∀ x : Place k K, ∃ b : Basis (Fin (finrank K V)) K V, t ∈ x.ring →
      (∀ i, b i ∈ E₀) ∧ ω b ≠ 0 ∧ ω b ∈ x.ring ∧ (ω b)⁻¹ ∈ x.ring := fun x => by
    by_cases hx : t ∈ x.ring
    · obtain ⟨b, hb⟩ := h₀.exists_basis rfl x hx
      exact ⟨b, fun _ => hb⟩
    · exact ⟨std, fun h => absurd h hx⟩
  have hch₁ : ∀ x : Place k K, ∃ b : Basis (Fin (finrank K V)) K V, t⁻¹ ∈ x.ring →
      (∀ i, b i ∈ E₁) ∧ ω b ≠ 0 ∧ ω b ∈ x.ring ∧ (ω b)⁻¹ ∈ x.ring := fun x => by
    by_cases hx : t⁻¹ ∈ x.ring
    · obtain ⟨b, hb⟩ := h₁.exists_basis rfl x hx
      exact ⟨b, fun _ => hb⟩
    · exact ⟨std, fun h => absurd h hx⟩
  choose b₀ hb₀ using hch₀
  choose b₁ hb₁ using hch₁
  let bx : Place k K → Basis (Fin (finrank K V)) K V := fun x =>
    if t ∈ x.ring then b₀ x else b₁ x
  let L : Place k K → Submodule k V := fun x => basisLattice (bx x) x
  have hLt : ∀ x, t ∈ x.ring → L x = basisLattice (b₀ x) x := fun x hx => by
    simp only [L, bx, if_pos hx]
  have hA : ∀ x, t ∈ x.ring → ∀ w ∈ E₀, w ∈ L x := fun x hx w hw => by
    obtain ⟨h, h', -, h''⟩ := hb₀ x hx
    rw [hLt x hx]
    exact h₀.mem_basisLattice h hx h' h'' hw
  have hA₁ : ∀ x, t⁻¹ ∈ x.ring → ∀ w ∈ E₁, w ∈ basisLattice (b₁ x) x := fun x hx w hw => by
    obtain ⟨h, h', -, h''⟩ := hb₁ x hx
    exact h₁.mem_basisLattice h hx h' h'' hw
  have hB : ∀ x, t ∈ x.ring → t⁻¹ ∈ x.ring → ∀ e ∈ E,
      e ∈ L x ∧ e ∈ basisLattice (b₁ x) x := fun x hx hx' e he => by
    obtain ⟨N, hN⟩ := (hE₀ e).1 he
    obtain ⟨M, hM⟩ := (hE₁ e).1 he
    constructor
    · rw [show e = t⁻¹ ^ N • t ^ N • e by
        rw [smul_smul, ← mul_pow, inv_mul_cancel₀ ht0, one_pow, one_smul]]
      exact smul_mem_basisLattice _ (pow_mem hx' N) (hA x hx _ hN)
    · rw [show e = t ^ M • t⁻¹ ^ M • e by
        rw [smul_smul, ← mul_pow, mul_inv_cancel₀ ht0, one_pow, one_smul]]
      exact smul_mem_basisLattice _ (pow_mem hx M) (hA₁ x hx' _ hM)
  have hle : ∀ (b : Basis (Fin (finrank K V)) K V) (x : Place k K) (M : Submodule k V),
      (∀ f ∈ x.ring, ∀ v ∈ M, f • v ∈ M) → (∀ i, b i ∈ M) → basisLattice b x ≤ M :=
    fun b x M h h' => basisLattice_le b x h h'
  have hstable : ∀ (b : Basis (Fin (finrank K V)) K V) (x : Place k K),
      ∀ f ∈ x.ring, ∀ v ∈ basisLattice b x, f • v ∈ basisLattice b x :=
    fun b x f hf v hv => smul_mem_basisLattice b hf hv
  have hLs : ∀ x, t⁻¹ ∈ x.ring → L x = basisLattice (b₁ x) x := fun x hx' => by
    by_cases hx : t ∈ x.ring
    · rw [hLt x hx]
      refine le_antisymm ?_ ?_
      · exact hle _ x _ (hstable _ x) fun i => (hB x hx hx' _ (hsub₀ ((hb₀ x hx).1 i))).2
      · refine hle _ x _ (hstable _ x) fun i => ?_
        rw [← hLt x hx]
        exact (hB x hx hx' _ (hsub₁ ((hb₁ x hx').1 i))).1
    · simp only [L, bx, if_neg hx]
  have hD : ∀ w, (∀ x, t ∈ x.ring → w ∈ L x) → w ∈ E₀ := fun w hw =>
    h₀.mem_of_forall rfl fun x hx b hb hb0 _ hbi =>
      hle _ x _ (hstable b x) (fun i => h₀.mem_basisLattice hb hx hb0 hbi ((hb₀ x hx).1 i))
        (hLt x hx ▸ hw x hx)
  have hD₁ : ∀ w, (∀ x, t⁻¹ ∈ x.ring → w ∈ L x) → w ∈ E₁ := fun w hw =>
    h₁.mem_of_forall rfl fun x hx b hb hb0 _ hbi =>
      hle _ x _ (hstable b x) (fun i => h₁.mem_basisLattice hb hx hb0 hbi ((hb₁ x hx).1 i))
        (hLs x hx ▸ hw x hx)
  -- the family and its Euler characteristic
  have hpoles := finite_setOf_notMem (k := k) t
  obtain ⟨bg, hbgM, hbg0⟩ : ∃ b : Basis (Fin (finrank K V)) K V,
      (∀ i, b i ∈ E₀) ∧ ω b ≠ 0 := by
    obtain ⟨m, c, v, -, hv, hsum⟩ := h₀.exists_sum
    obtain ⟨j, hj⟩ : ∃ j, ω (v j) ≠ 0 := by
      by_contra! hne
      simp [hne] at hsum
    obtain ⟨b, hb⟩ := exists_basis_of_volume_ne_zero rfl ω hj
    exact ⟨b, fun i => hb ▸ hv j i, hb ▸ hj⟩
  have hL : IsLatticeFamily L := by
    refine ⟨fun x => ⟨bx x, rfl⟩, bg,
      (hpoles.union (finite_setOf_ord_ne_zero (k := k) (ω bg))).subset fun x hx => ?_⟩
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn
    obtain ⟨hxt, hxo⟩ := hn
    have hbgi : (ω bg)⁻¹ ∈ x.ring := mem_ring_of_ord_nonneg x (by rw [ord_inv, hxo, neg_zero])
    apply hx
    rw [hLt x hxt]
    refine le_antisymm ?_ ?_
    · exact hle _ x _ (hstable _ x) fun i =>
        h₀.mem_basisLattice hbgM hxt hbg0 hbgi ((hb₀ x hxt).1 i)
    · refine hle _ x _ (hstable _ x) fun i => ?_
      rw [← hLt x hxt]
      exact hA x hxt _ (hbgM i)
  have hω : ω ≠ 0 := fun h => hbg0 (by rw [h]; rfl)
  have hchi : chi L = (finrank K V : ℤ) * (1 - genus k K : ℤ) := by
    have h := chi_eq_of_forall_ord_eq_zero hL bg ω hω bx (fun _ => rfl) fun x => by
      simp only [bx]
      split_ifs with hx
      · obtain ⟨-, h, h', h''⟩ := hb₀ x hx
        exact ord_eq_zero_of_mem x h h' h''
      · obtain ⟨-, h, h', h''⟩ := hb₁ x (hinv x hx)
        exact ord_eq_zero_of_mem x h h' h''
    rwa [Fintype.card_fin] at h
  have hH0 : H0 L = E₀ ⊓ E₁ := by
    ext w
    rw [mem_H0, Submodule.mem_inf]
    refine ⟨fun h => ⟨hD w fun x _ => h x, hD₁ w fun x _ => h x⟩, fun h x => ?_⟩
    by_cases hx : t ∈ x.ring
    · exact hA x hx w h.1
    · exact hLs x (hinv x hx) ▸ hA₁ x (hinv x hx) w h.2
  -- the adele of an element of the overlap
  let Φ : V →ₗ[k] Place k K → V :=
    LinearMap.pi fun x => if t ∈ x.ring then 0 else LinearMap.id
  have hΦt : ∀ x, t ∈ x.ring → ∀ a, Φ a x = 0 := fun x hx a => by simp [Φ, hx]
  have hΦs : ∀ x, t ∉ x.ring → ∀ a, Φ a x = a := fun x hx a => by simp [Φ, hx]
  have hΦ : ∀ a, Φ a ∈ adeles L := fun a => mem_adeles.2 <| hpoles.subset fun x hx hxt => hx (by
    rw [hΦt x hxt]; exact zero_mem _)
  let ψ : E →ₗ[k] H1 L :=
    Submodule.mkQ _ ∘ₗ (Φ.codRestrict (adeles L) hΦ).comp E.subtype
  have hker : LinearMap.ker ψ = (E₀ ⊔ E₁).comap E.subtype := by
    ext ⟨e, he⟩
    rw [LinearMap.mem_ker, Submodule.mem_comap]
    refine (Submodule.Quotient.mk_eq_zero _).trans ?_
    change Φ e ∈ principalPart L ↔ e ∈ E₀ ⊔ E₁
    constructor
    · intro h
      obtain ⟨β, hβ, _, ⟨v, rfl⟩, hsum⟩ := Submodule.mem_sup.1 h
      have hβx : ∀ x, β x = Φ e x - v := fun x =>
        eq_sub_of_add_eq (congrFun hsum x)
      have hv : v ∈ E₀ := hD v fun x hx => by
        have := mem_boundedAdeles.1 hβ x
        rw [hβx, hΦt x hx, zero_sub] at this
        exact neg_mem_iff.1 this
      refine Submodule.mem_sup.2 ⟨v, hv, e - v, hD₁ _ fun x hx' => ?_, add_sub_cancel _ _⟩
      by_cases hx : t ∈ x.ring
      · exact sub_mem (hB x hx hx' e he).1 (hA x hx v hv)
      · have := mem_boundedAdeles.1 hβ x
        rwa [hβx, hΦs x hx] at this
    · intro h
      obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 h
      refine Submodule.mem_sup.2 ⟨Φ (u + w) - diag k K V u, mem_boundedAdeles.2 fun x => ?_,
        _, ⟨u, rfl⟩, sub_add_cancel _ _⟩
      rw [Pi.sub_apply, diag_apply]
      by_cases hx : t ∈ x.ring
      · rw [hΦt x hx, zero_sub]
        exact neg_mem (hA x hx u hu)
      · rw [hΦs x hx, add_sub_cancel_left, hLs x (hinv x hx)]
        exact hA₁ x (hinv x hx) w hw
  have hsurj : Function.Surjective ψ := fun q => by
    obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨v, hv⟩ := exists_forall_sub_mem_lattice hL ht ha
    let a' : Place k K → V := fun x => if t ∈ x.ring then 0 else a x - v
    have ha' : a' ∈ adeles L := mem_adeles.2 <| hpoles.subset fun x hx hxt => hx (by
      simp only [a', if_pos hxt]; exact zero_mem _)
    obtain ⟨e, he⟩ := exists_forall_sub_mem_lattice hL ht' ha'
    let Z := (finite_setOf_notMem (k := k) t⁻¹).toFinset
    let N : ℕ := ∑ x ∈ Z, ∑ i, (ord x ((bx x).repr e i)).natAbs
    have heE : e ∈ E := (hE₀ e).2 ⟨N, hD _ fun x hx => by
      by_cases hx' : t⁻¹ ∈ x.ring
      · have := he x hx'
        simp only [a', if_pos hx, sub_zero] at this
        exact smul_mem_basisLattice _ (pow_mem hx N) this
      · intro i
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
        refine mul_mem_ring_of_le x (N := N) ?_ (Or.inr ?_)
        · have h₁ := Finset.single_le_sum (f := fun i => (ord x ((bx x).repr e i)).natAbs)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          have h₂ := Finset.single_le_sum
            (f := fun x => ∑ i, (ord x ((bx x).repr e i)).natAbs)
            (fun _ _ => Nat.zero_le _) ((Set.Finite.mem_toFinset _).2 hx' : x ∈ Z)
          simp only [N, Z] at *
          omega
        · have h := ord_neg_of_notMem x hx'
          rw [ord_inv] at h
          rw [ord_pow]
          exact le_mul_of_one_le_right (by positivity) (by omega)⟩
    refine ⟨⟨e, heE⟩, (Submodule.Quotient.eq _).2 (Submodule.mem_comap.2 ?_)⟩
    change Φ e - a ∈ principalPart L
    refine Submodule.mem_sup.2 ⟨Φ e - a + diag k K V v, mem_boundedAdeles.2 fun x => ?_,
      -diag k K V v, neg_mem ⟨v, rfl⟩, add_neg_cancel_right _ _⟩
    simp only [Pi.add_apply, Pi.sub_apply, diag_apply]
    by_cases hx : t ∈ x.ring
    · rw [hΦt x hx, zero_sub, ← sub_eq_neg_add]
      exact hv x hx
    · have := he x (hinv x hx)
      simp only [a', if_neg hx] at this
      rw [hΦs x hx]
      convert this using 1
      abel
  let e₁ : (E ⧸ (E₀ ⊔ E₁).comap E.subtype) ≃ₗ[k] H1 L :=
    Submodule.quotEquivOfEq _ _ hker.symm ≪≫ₗ ψ.quotKerEquivOfSurjective hsurj
  rw [e₁.finrank_eq, ← hH0, ← hchi, chi]

end CurveField
