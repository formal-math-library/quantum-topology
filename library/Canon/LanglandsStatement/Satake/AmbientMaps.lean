/-
Maps between the lattice ambient varieties.
-/
import Canon.ClassicalLanglands.JetScheme
import Canon.LanglandsStatement.Satake.LatticeAmbient
import Canon.Lemmas.AlgebraicGeometry.Grassmannian.Extend

/-!
# Maps of lattice ambient varieties

The inclusion of the ambient variety of level `N` in that of level `N + 1`, and the two maps to
the ambient of level `N` from the ambient over the coordinate ring of the jets of order `2N` of
`G`: the projection and the action.  A slot `(a, s)` of level `N` is `(a, s + 1)` in level `N + 1`,
the new top slots being added to every subspace.

## Main definitions

* `MatrixRealisation.ambientInclusion`, `ambientAction`, `ambientProjection`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace LanglandsStatement

/-- A map of rings and a matrix with a right inverse act on the disjoint union of the
Grassmannians by `M ↦ M * C` on spans of rows. -/
def latticeFactorMap {K K' : Type u} [CommRing K] [CommRing K'] {ι : Type u} [Fintype ι]
    [DecidableEq ι] (φ : K →+* K') (C : Matrix ι ι K') (hC : ∃ D : Matrix ι ι K', C * D = 1) :
    (Over.map (Spec.map (CommRingCat.ofHom φ))).obj (latticeFactor K' ι) ⟶ latticeFactor K ι :=
  Over.homMk (Sigma.desc fun d : Fin (Fintype.card ι + 1) =>
      Grassmannian.substitution d.1 φ C hC ≫
        Sigma.ι (fun d : Fin (Fintype.card ι + 1) => (grassmannianScheme K ι d).left) d)
    (Sigma.hom_ext _ _ fun d => by
      dsimp only [latticeFactor, grassmannianScheme, Over.map_obj_hom, Over.mk_left, Over.mk_hom]
      erw [Sigma.ι_desc_assoc, Sigma.ι_desc_assoc, Category.assoc, Sigma.ι_desc]
      exact Grassmannian.substitution_toBase _ _ _ _)

namespace MatrixRealisation

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)

/-- A slot of level `N`, or one of the new top slots, as a slot of level `N + 1`. -/
def slotInclusion (j : Fin ρ.count) (N : ℕ) :
    ρ.Slots j N ⊕ Fin (ρ.size j) → ρ.Slots j (N + 1) :=
  Sum.elim (fun p => ⟨p.down.1, ⟨p.down.2.1 + 1, by omega⟩⟩)
    (fun a => ⟨a, ⟨2 * N + 1, by omega⟩⟩)

theorem slotInclusion_injective (j : Fin ρ.count) (N : ℕ) :
    Function.Injective (ρ.slotInclusion j N) := by
  rintro (⟨a, s⟩ | a) (⟨b, s'⟩ | b) h <;>
    simp only [slotInclusion, Sum.elim_inl, Sum.elim_inr, ULift.up_inj, Prod.mk.injEq,
      Fin.mk.injEq] at h
  · obtain ⟨rfl, hs⟩ := h
    simp [Fin.ext_iff.2 (Nat.succ_injective hs)]
  · omega
  · omega
  · simp [h.1]

/-- The matrix of the inclusion of slots. -/
def slotMatrix (j : Fin ρ.count) (N : ℕ) (K : Type u) [CommRing K] :
    Matrix (ρ.Slots j N ⊕ Fin (ρ.size j)) (ρ.Slots j (N + 1)) K :=
  Matrix.of fun x y => if ρ.slotInclusion j N x = y then 1 else 0

theorem slotMatrix_rightInverse (j : Fin ρ.count) (N : ℕ) (K : Type u) [CommRing K] :
    ∃ D : Matrix (ρ.Slots j (N + 1)) (ρ.Slots j N ⊕ Fin (ρ.size j)) K,
      ρ.slotMatrix j N K * D = 1 := by
  refine ⟨(ρ.slotMatrix j N K).transpose, ?_⟩
  ext x y
  simp [slotMatrix, Matrix.mul_apply, Matrix.one_apply,
    (ρ.slotInclusion_injective j N).eq_iff, eq_comm]

/-- One factor of `ambientInclusion`: a subspace goes to its sum with the new top slots. -/
def factorInclusion (j : Fin ρ.count) (N : ℕ) (K : Type u) [CommRing K] :
    latticeFactor K (ρ.Slots j N) ⟶ latticeFactor K (ρ.Slots j (N + 1)) :=
  Over.homMk (Sigma.desc fun d : Fin (Fintype.card (ρ.Slots j N) + 1) =>
      Grassmannian.extend K (ρ.Slots j N) d.1 (ρ.size j) ≫
        Grassmannian.substitution (d.1 + ρ.size j) (RingHom.id K) (ρ.slotMatrix j N K)
          (ρ.slotMatrix_rightInverse j N K) ≫
        Sigma.ι (fun d : Fin (Fintype.card (ρ.Slots j (N + 1)) + 1) =>
            (grassmannianScheme K (ρ.Slots j (N + 1)) d).left)
          ⟨d.1 + ρ.size j, by
            have h := d.2
            simp only [Fintype.card_ulift, Fintype.card_prod, Fintype.card_fin] at h ⊢
            have : ρ.size j * (2 * (N + 1)) = ρ.size j * (2 * N) + 2 * ρ.size j := by ring
            omega⟩)
    (Sigma.hom_ext _ _ fun d => by
      dsimp only [latticeFactor, grassmannianScheme, Over.mk_left, Over.mk_hom]
      erw [Sigma.ι_desc_assoc, Category.assoc, Category.assoc, Sigma.ι_desc, Sigma.ι_desc]
      refine (congrArg (Grassmannian.extend K _ d.1 (ρ.size j) ≫ ·)
        (Grassmannian.substitution_toBase (d.1 + ρ.size j) (RingHom.id K) _ _)).trans ?_
      simp [Grassmannian.extend_toBase])

/-- The inclusion of the ambient of level `N` in that of level `N + 1`: a lattice between
`tᴺ Λ₀` and `t⁻ᴺ Λ₀` is one between `tᴺ⁺¹ Λ₀` and `t⁻ᴺ⁻¹ Λ₀`.

See more: zhu-intro-affine-grassmannians p.8 -/
def ambientInclusion (N : ℕ) (K : Type u) [CommRing K] :
    ρ.latticeAmbient N K ⟶ ρ.latticeAmbient (N + 1) K :=
  Limits.Pi.map fun j => ρ.factorInclusion j N K

/-- The matrix of the universal jet of order `2N` of `G` on the slots: the coefficient of
`t^{s - s'}` of the universal `ρ(g)_{ab}` in the place `((b, s'), (a, s))`. -/
def jetMatrix (j : Fin ρ.count) (N : ℕ) :
    Matrix (ρ.Slots j N) (ρ.Slots j N) (JetAlgebra k H (2 * N)) :=
  Matrix.of fun p q => if p.down.2 ≤ q.down.2 then
    JetAlgebra.coordinate (ρ.coeff j q.down.1 p.down.1) (q.down.2.1 - p.down.2.1) else 0

theorem jetMatrix_rightInverse (j : Fin ρ.count) (N : ℕ) :
    ∃ D, ρ.jetMatrix j N * D = 1 := by
  classical
  refine ⟨Matrix.of fun p q => if p.down.2 ≤ q.down.2 then
    JetAlgebra.coordinate (HopfAlgebra.antipode k (ρ.coeff j q.down.1 p.down.1))
      (q.down.2.1 - p.down.2.1) else 0, ?_⟩
  ext ⟨b, s'⟩ ⟨c, u⟩
  simp only [Matrix.mul_apply, jetMatrix, Matrix.of_apply]
  rw [← Equiv.ulift.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.ulift_symm_apply]
  by_cases hle : s' ≤ u
  swap
  · rw [Matrix.one_apply_ne (fun h => hle (by simp only [ULift.up_inj, Prod.mk.injEq] at h; rw [h.2]))]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun s _ => ?_
    by_cases h1 : s' ≤ s
    · rw [if_neg (fun h2 => hle (h1.trans h2)), mul_zero]
    · rw [if_neg h1, zero_mul]
  have hlt : u.1 - s'.1 < 2 * N := by omega
  have hsum : ∀ a, ∑ s : Fin (2 * N),
      (if s' ≤ s then JetAlgebra.coordinate (ρ.coeff j a b) (s.1 - s'.1) else 0) *
        (if s ≤ u then JetAlgebra.coordinate (HopfAlgebra.antipode k (ρ.coeff j c a))
          (u.1 - s.1) else 0) =
      JetAlgebra.coordinate (k := k) (m := 2 * N)
        (HopfAlgebra.antipode k (ρ.coeff j c a) * ρ.coeff j a b) (u.1 - s'.1) := by
    intro a
    rw [mul_comm (HopfAlgebra.antipode k _), JetAlgebra.coordinate_mul _ _ hlt]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s => s' ≤ s ∧ s ≤ u)]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter fun s => ¬(s' ≤ s ∧ s ≤ u)) fun s hs => ?_,
      add_zero]
    swap
    · rw [Finset.mem_filter] at hs
      by_cases h1 : s' ≤ s
      · rw [if_neg (fun h2 => hs.2 ⟨h1, h2⟩), mul_zero]
      · rw [if_neg h1, zero_mul]
    refine Finset.sum_bij' (fun s _ => (s.1 - s'.1, u.1 - s.1))
      (fun q hq => ⟨s'.1 + q.1, by
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq; omega⟩)
      (fun s hs => ?_) (fun q hq => ?_) (fun s hs => ?_) (fun q hq => ?_) (fun s hs => ?_)
    · rw [Finset.mem_filter, Fin.le_def, Fin.le_def] at hs
      rw [Finset.HasAntidiagonal.mem_antidiagonal]; omega
    · rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega
    · rw [Finset.mem_filter, Fin.le_def, Fin.le_def] at hs
      ext; simp only; omega
    · rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      ext <;> simp only <;> omega
    · rw [Finset.mem_filter] at hs
      rw [if_pos hs.2.1, if_pos hs.2.2]
  rw [Finset.sum_congr rfl fun a _ => hsum a]
  let f : H →+ JetAlgebra k H (2 * N) :=
    AddMonoidHom.mk' (fun h => JetAlgebra.coordinate h (u.1 - s'.1))
      fun x y => JetAlgebra.coordinate_add x y _
  change ∑ a, f _ = _
  rw [← map_sum]
  have hanti := LinearMap.congr_fun (HopfAlgebra.mul_antipode_rTensor_comul (R := k) (A := H))
    (ρ.coeff j c b)
  simp only [LinearMap.comp_apply, (ρ.isComatrix j).1, map_sum, LinearMap.rTensor_tmul,
    LinearMap.mul'_apply, Algebra.linearMap_apply, (ρ.isComatrix j).2] at hanti
  rw [hanti]
  change JetAlgebra.coordinate _ _ = _
  rw [apply_ite (algebraMap k H), map_one, map_zero, Matrix.one_apply]
  by_cases hcb : c = b
  · subst hcb
    rw [if_pos rfl, JetAlgebra.coordinate_one hlt]
    refine if_congr ?_ rfl rfl
    simp only [ULift.up_inj, Prod.mk.injEq, true_and, Fin.ext_iff]
    omega
  · rw [if_neg hcb, if_neg (fun h => hcb (by simp only [ULift.up_inj, Prod.mk.injEq] at h; exact h.1.symm))]
    exact (map_zero f)

/-- The action of the jets of order `2N` of `G` on the ambient of level `N`, as a map from the
ambient over the coordinate ring of the jets. -/
def ambientAction (N : ℕ) :
    (Over.map (Spec.map (CommRingCat.ofHom (algebraMap k (JetAlgebra k H (2 * N)))))).obj
      (ρ.latticeAmbient N (JetAlgebra k H (2 * N))) ⟶ ρ.latticeAmbient N k :=
  Pi.lift fun j => (Over.map _).map (Pi.π _ j) ≫
    latticeFactorMap _ (ρ.jetMatrix j N) (ρ.jetMatrix_rightInverse j N)

/-- The projection to the ambient of level `N` from the same ambient over a `k`-algebra. -/
def ambientProjection (N : ℕ) (K : Type u) [CommRing K] [Algebra k K] :
    (Over.map (Spec.map (CommRingCat.ofHom (algebraMap k K)))).obj (ρ.latticeAmbient N K) ⟶
      ρ.latticeAmbient N k :=
  Pi.lift fun j => (Over.map _).map (Pi.π _ j) ≫
    latticeFactorMap _ (1 : Matrix (ρ.Slots j N) (ρ.Slots j N) K) ⟨1, one_mul 1⟩

end MatrixRealisation

end LanglandsStatement

end
