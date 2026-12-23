/-
Conformal blocks of integrable highest weight modules of affine `sl_N` are finite-dimensional.
-/
import Canon.Lemmas.ConformalBlock.Finiteness.Coinvariants
import Canon.Lemmas.ConformalBlock.Integrable.SpecialLinear

/-!
# Conformal blocks of integrable modules of affine `sl_N`

An integrable highest weight module of the affine Lie algebra of traceless matrices is generated
by a finite-dimensional space stable under the loops without poles, and the traceless matrices
are spanned by nilpotent ones whose loops act locally nilpotently.  So the conformal blocks of
these modules on a compact Riemann surface with insertion points are finite-dimensional
(Tsuchiya, Ueno and Yamada).

## Main results

* `LieAlgebra.AffineLaurent.exists_fg_stable`, `exists_fg_stable_sl`: the finite-dimensional
  generating space.
* `CFT.finiteDimensional_conformalBlocks_sl`: finite-dimensionality for `sl_N`.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.AffineLaurent

open SpecialLinear

section General

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {κ : LinearMap.BilinForm ℂ g}
  {hκ : κ.lieInvariant g} {hκs : κ.IsSymm} {ℓ : ℂ} {M : Type*} [AddCommGroup M] [Module ℂ M]
  (ρ : LevelModule hκ hκs ℓ M)

/-- A subspace stable under all loops is stable under the whole affine algebra. -/
theorem apply_mem_of_loop_apply_mem {S : Submodule ℂ M}
    (h : ∀ (f : LaurentSeries ℂ) (x : g), ∀ w ∈ S, ρ.toLieHom (loop hκ hκs (f ⊗ₜ x)) w ∈ S)
    (u : AffineLaurent κ hκ hκs) {w : M} (hw : w ∈ S) : ρ.toLieHom u w ∈ S := by
  suffices (Submodule.compatibleMaps S S).comap ρ.toLieHom.toLinearMap = ⊤ from
    (this ▸ Submodule.mem_top : u ∈ (Submodule.compatibleMaps S S).comap _) hw
  exact eq_top_of_loop_mem (fun f x => h f x) fun w hw => by simpa [ρ.map_center] using S.smul_mem ℓ hw

/-- A highest weight vector lies in a finite-dimensional subspace stable under the loops without
poles when `g` is, up to elements which multiply the vector, spanned by finitely many elements
whose constant loops act locally nilpotently. -/
theorem exists_fg_stable {v : M}
    (hpos : ∀ (f : LaurentSeries ℂ) (x : g), (∀ k ≤ 0, f.coeff k = 0) →
      ρ.toLieHom (loop hκ hκs (f ⊗ₜ x)) v = 0)
    {b : Submodule ℂ g} (hb : ∀ x ∈ b, ∃ c : ℂ, ρ.toLieHom (loop hκ hκs (1 ⊗ₜ x)) v = c • v)
    {σ : Type*} [Fintype σ] (y : σ → g) (htop : b ⊔ Submodule.span ℂ (Set.range y) = ⊤)
    (hnil : ∀ p w, ∃ n, (ρ.toLieHom (loop hκ hκs (1 ⊗ₜ y p)) ^ n) w = 0) :
    ∃ V : Submodule ℂ M, V.FG ∧ v ∈ V ∧
      ∀ c : LaurentSeries ℂ, (∀ n < 0, c.coeff n = 0) → ∀ x : g, ∀ w ∈ V,
        ρ.toLieHom (loop hκ hκs (c ⊗ₜ x)) w ∈ V := by
  let const : g →ₗ[ℂ] Module.End ℂ M :=
    (ρ.toLieHom.toLinearMap.comp (loop hκ hκs)).comp (TensorProduct.mk ℂ (LaurentSeries ℂ) g 1)
  let L := LinearMap.range const
  let V₀ := Submodule.span ℂ {v}
  have hcomm : ∀ s ∈ L, ∀ t ∈ L, s * t - t * s ∈ L := by
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
    refine ⟨⁅s, t⁆, ?_⟩
    simp only [const, LinearMap.comp_apply, TensorProduct.mk_apply, LieHom.coe_toLinearMap]
    rw [← loop_one_lie_loop, LieHom.map_lie, LieRing.of_associative_ring_bracket]
  have hBV : ∀ s ∈ b.map const, ∀ w ∈ V₀, s w ∈ V₀ := by
    rintro _ ⟨x, hx, rfl⟩ w hw
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw
    obtain ⟨c, hc⟩ := hb x hx
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton.2 ⟨c, hc.symm⟩)
  have hdec : L ≤ ⊥ ⊔ Submodule.span ℂ (Set.range fun p => const (y p)) ⊔ b.map const := by
    show LinearMap.range const ≤ _
    rw [bot_sup_eq, sup_comm, LinearMap.range_eq_map, ← htop, Submodule.map_sup,
      Submodule.map_span, ← Set.range_comp]
    exact le_rfl
  have hle : (⨆ d, Module.End.degreeLE L V₀ d) ≤
      Module.End.orderedSpan (fun p => const (y p)) V₀ (Finset.univ : Finset σ).toList := by
    refine iSup_le fun d => (Module.End.degreeLE_le_sup hcomm bot_le
      (LinearMap.map_le_range) (fun p => LinearMap.mem_range_self _ _) hdec hBV d).trans ?_
    simp
  have hfg := Module.End.fg_orderedSpan (e := fun p => const (y p)) hnil
    (Submodule.fg_span_singleton v) (Finset.univ : Finset σ).toList
  have hkill : ∀ d, ∀ w ∈ Module.End.degreeLE L V₀ d, ∀ (f : LaurentSeries ℂ) (x : g),
      (∀ k ≤ 0, f.coeff k = 0) → ρ.toLieHom (loop hκ hκs (f ⊗ₜ x)) w = 0 := by
    intro d
    induction d with
    | zero =>
      intro w hw f x hf
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw
      rw [map_smul, hpos f x hf, smul_zero]
    | succ d ih =>
      intro w hw f x hf
      refine LinearMap.mem_ker.1 ((?_ : Module.End.degreeLE L V₀ (d + 1) ≤
        LinearMap.ker (ρ.toLieHom (loop hκ hκs (f ⊗ₜ x)))) hw)
      refine sup_le (fun u hu => LinearMap.mem_ker.2 (ih u hu f x hf))
        (Submodule.map₂_le.2 ?_)
      rintro _ ⟨s, rfl⟩ u hu
      have h := rep_lie_apply ρ.toLieHom (loop hκ hκs (1 ⊗ₜ s)) (loop hκ hκs (f ⊗ₜ x)) u
      rw [loop_one_lie_loop, ih u hu f _ hf, ih u hu f x hf, map_zero, zero_sub, eq_comm,
        neg_eq_zero] at h
      exact LinearMap.mem_ker.2 h
  have : FiniteDimensional ℂ
      (Module.End.orderedSpan (fun p => const (y p)) V₀ (Finset.univ : Finset σ).toList) :=
    Module.Finite.iff_fg.2 hfg
  refine ⟨⨆ d, Module.End.degreeLE L V₀ d,
    Module.Finite.iff_fg.1 (Submodule.finiteDimensional_of_le hle),
    Submodule.mem_iSup_of_mem 0 (Submodule.mem_span_singleton_self v), fun c hc x w hw => ?_⟩
  obtain ⟨d, hd⟩ := (Submodule.mem_iSup_of_directed _
    Module.End.degreeLE_mono.directed_le).1 hw
  have h0 : ρ.toLieHom (loop hκ hκs ((c - c.coeff 0 • 1) ⊗ₜ x)) w = 0 := hkill d w hd _ x
    fun k hk => by
      rcases hk.lt_or_eq with hk | rfl
      · simp [HahnSeries.coeff_one, hk.ne, hc k hk]
      · simp
  rw [← sub_add_cancel c (c.coeff 0 • 1), TensorProduct.add_tmul, map_add, map_add,
    LinearMap.add_apply, h0, zero_add, ← TensorProduct.smul_tmul', map_smul, map_smul,
    LinearMap.smul_apply]
  exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (d + 1)
    (Module.End.apply_mem_degreeLE_succ (LinearMap.mem_range_self const x) hd))

end General

section Span

variable {N : ℕ}

/-- A root matrix plus the opposite coroot minus the opposite root matrix: a nilpotent matrix with a
component on the diagonal. -/
def mixedMatrix (i j : Fin N) (h : i ≠ j) : sl (Fin N) ℂ :=
  single i j h (1 : ℂ) + singleSubSingle j i (1 : ℂ) - single j i h.symm (1 : ℂ)

/-- Root and mixed matrices span. -/
theorem span_single_union_mixedMatrix_eq_top {n : ℕ} :
    Submodule.span ℂ ({x | ∃ (i j : Fin (n + 1)) (h : i ≠ j), x = single i j h (1 : ℂ)} ∪
      {x | ∃ (i j : Fin (n + 1)) (h : i ≠ j), x = mixedMatrix i j h}) = ⊤ := by
  refine eq_top_iff.2 (diagonalPart_sup_span_single_eq_top.ge.trans (sup_le
    (diagonalPart_le_span_singleSubSingle.trans (Submodule.span_le.2 ?_))
    (Submodule.span_le.2 ?_)))
  · rintro _ ⟨i, rfl⟩
    rcases eq_or_ne (Fin.last n) i with rfl | hi
    · show singleSubSingle (Fin.last n) (Fin.last n) (1 : ℂ) ∈ Submodule.span ℂ _
      rw [show singleSubSingle (Fin.last n) (Fin.last n) (1 : ℂ) = 0 by ext1; simp]
      exact zero_mem _
    · show singleSubSingle i (Fin.last n) (1 : ℂ) ∈ Submodule.span ℂ _
      rw [show singleSubSingle i (Fin.last n) (1 : ℂ) = mixedMatrix (Fin.last n) i hi -
        single (Fin.last n) i hi (1 : ℂ) + single i (Fin.last n) hi.symm (1 : ℂ) by
          rw [mixedMatrix]; abel]
      exact add_mem (sub_mem (Submodule.subset_span (Or.inr ⟨_, _, hi, rfl⟩))
        (Submodule.subset_span (Or.inl ⟨_, _, hi, rfl⟩)))
        (Submodule.subset_span (Or.inl ⟨_, _, hi.symm, rfl⟩))
  · rintro _ ⟨p, rfl⟩
    exact Submodule.subset_span (Or.inl ⟨_, _, p.2, rfl⟩)

end Span

section SpecialLinear

variable {N : ℕ} {κ : LinearMap.BilinForm ℂ (sl (Fin N) ℂ)}
  {hκ : κ.lieInvariant (sl (Fin N) ℂ)} {hκs : κ.IsSymm} {ℓ : ℂ}
  {M : Type*} [AddCommGroup M] [Module ℂ M] (ρ : LevelModule hκ hκs ℓ M)
  (htr : ∀ X Y : sl (Fin N) ℂ, κ X Y = (X.1 * Y.1).trace)
  (hnil : ∀ (i j : Fin N) (h : i ≠ j) (m : ℤ) (w : M),
    ∃ k, (ρ.toLieHom (rootLoop hκ hκs i j h m) ^ k) w = 0)

include htr hnil

/-- The loops of mixed matrices act locally nilpotently. -/
theorem exists_pow_mixedMatrix_apply_eq_zero (i j : Fin N) (h : i ≠ j) (m : ℤ) (w : M) :
    ∃ k, (ρ.toLieHom (loop hκ hκs (HahnSeries.single m (1 : ℂ) ⊗ₜ mixedMatrix i j h)) ^ k) w
      = 0 := by
  have hy : ⁅rootLoop hκ hκs j i h.symm 0, rootLoop hκ hκs i j h m⁆ =
      corootLoop hκ hκs j i m := by
    rw [rootLoop_lie_rootLoop_symm htr h.symm, zero_add, Int.cast_zero, ite_self, zero_smul,
      add_zero]
  have hz : ⁅rootLoop hκ hκs j i h.symm 0, corootLoop hκ hκs j i m⁆ =
      -((2 : ℂ) • rootLoop hκ hκs j i h.symm m) := by
    rw [← lie_skew, corootLoop_lie_rootLoop htr h.symm, add_zero]
  have h0 : ⁅rootLoop hκ hκs j i h.symm 0, -((2 : ℂ) • rootLoop hκ hκs j i h.symm m)⁆ = 0 := by
    rw [lie_neg, lie_smul, rootLoop_lie_rootLoop_of_ne htr h.symm h.symm h h, smul_zero, neg_zero]
  obtain ⟨k, hk⟩ := exists_pow_apply_eq_zero_conj ρ.toLieHom hy hz h0
    (hnil j i h.symm 0) (hnil i j h m) w
  refine ⟨k, ?_⟩
  rw [show loop hκ hκs (HahnSeries.single m (1 : ℂ) ⊗ₜ mixedMatrix i j h) =
    rootLoop hκ hκs i j h m + corootLoop hκ hκs j i m +
      (2 : ℂ)⁻¹ • -((2 : ℂ) • rootLoop hκ hκs j i h.symm m) by
    rw [smul_neg, inv_smul_smul₀ (two_ne_zero' ℂ), mixedMatrix, rootLoop, corootLoop, rootLoop,
      TensorProduct.tmul_sub, TensorProduct.tmul_add, map_sub, map_add, sub_eq_add_neg]]
  exact hk

end SpecialLinear

/-- The highest weight vector of an integrable module lies in a finite-dimensional subspace
stable under the loops without poles. -/
theorem exists_fg_stable_sl {n : ℕ} {κ : LinearMap.BilinForm ℂ (sl (Fin (n + 2)) ℂ)}
    {hκ : κ.lieInvariant (sl (Fin (n + 2)) ℂ)} {hκs : κ.IsSymm} {ℓ : ℂ}
    {M : Type*} [AddCommGroup M] [Module ℂ M] (ρ : LevelModule hκ hκs ℓ M) {v : M}
    (hpos : ∀ (f : LaurentSeries ℂ) (x : sl (Fin (n + 2)) ℂ), (∀ k ≤ 0, f.coeff k = 0) →
      ρ.toLieHom (loop hκ hκs (f ⊗ₜ x)) v = 0)
    (hupper : ∀ (a b : Fin (n + 2)) (h : a ≠ b), a < b →
      ρ.toLieHom (loop hκ hκs (1 ⊗ₜ single a b h (1 : ℂ))) v = 0)
    (hweight : ∀ a : Fin (n + 1), ∃ c : ℂ, ρ.toLieHom
      (loop hκ hκs (1 ⊗ₜ singleSubSingle a.castSucc a.succ (1 : ℂ))) v = c • v)
    (hnil : ∀ (a b : Fin (n + 2)) (h : a ≠ b) (m : ℤ) (w : M),
      ∃ k, (ρ.toLieHom (rootLoop hκ hκs a b h m) ^ k) w = 0) :
    ∃ V : Submodule ℂ M, V.FG ∧ v ∈ V ∧
      ∀ c : LaurentSeries ℂ, (∀ k < 0, c.coeff k = 0) → ∀ x, ∀ w ∈ V,
        ρ.toLieHom (loop hκ hκs (c ⊗ₜ x)) w ∈ V := by
  let b : Submodule ℂ (sl (Fin (n + 2)) ℂ) := (Submodule.span ℂ {v}).comap
    ((LinearMap.applyₗ v).comp ((ρ.toLieHom.toLinearMap.comp (loop hκ hκs)).comp
      (TensorProduct.mk ℂ (LaurentSeries ℂ) (sl (Fin (n + 2)) ℂ) 1)))
  refine exists_fg_stable ρ hpos (b := b)
    (fun x hx => (Submodule.mem_span_singleton.1 hx).imp fun c hc => hc.symm)
    (fun p : {p : Fin (n + 2) × Fin (n + 2) // p.2 < p.1} =>
      single p.1.1 p.1.2 p.2.ne' (1 : ℂ)) ?_ fun p w => ?_
  · refine eq_top_iff.2 (diagonalPart_sup_span_single_eq_top.ge.trans (sup_le
      (le_sup_of_le_left (diagonalPart_le_span_coroot.trans (Submodule.span_le.2 ?_)))
      (Submodule.span_le.2 ?_)))
    · rintro _ ⟨a, rfl⟩
      obtain ⟨c, hc⟩ := hweight a
      exact Submodule.mem_span_singleton.2 ⟨c, hc.symm⟩
    · rintro _ ⟨⟨⟨a, c⟩, h⟩, rfl⟩
      rcases lt_or_gt_of_ne h with hlt | hgt
      · refine Submodule.mem_sup_left (?_ : _ ∈ Submodule.span ℂ {v})
        simp [hupper a c h hlt]
      · exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨(a, c), hgt⟩, rfl⟩)
  · have h := hnil p.1.1 p.1.2 p.2.ne' 0 w
    rwa [rootLoop_zero] at h

end LieAlgebra.AffineLaurent

namespace CFT

open LieAlgebra LieAlgebra.AffineLaurent LieAlgebra.SpecialLinear

variable {n : ℕ} {κ : LinearMap.BilinForm ℂ (sl (Fin (n + 2)) ℂ)}
  {hκ : κ.lieInvariant (sl (Fin (n + 2)) ℂ)} {hκs : κ.IsSymm} {ℓ : ℂ}
  {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {H : ι → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
  {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X]

/-- **Conformal blocks of integrable highest weight modules of affine `sl_N` are
finite-dimensional**: each module is generated by a vector killed by the positive loops and the
upper triangular matrices which is an eigenvector of the coroots, and all root vectors act locally
nilpotently.  `exists_integrable_highestWeight_sl` gives such modules. -/
theorem finiteDimensional_conformalBlocks_sl (P : InsertionData X ι)
    (ρ : ∀ i, LevelModule hκ hκs ℓ (H i))
    (htr : ∀ A B : sl (Fin (n + 2)) ℂ, κ A B = (A.1 * B.1).trace) (v : ∀ i, H i)
    (hpos : ∀ i (f : LaurentSeries ℂ) (x : sl (Fin (n + 2)) ℂ), (∀ k ≤ 0, f.coeff k = 0) →
      (ρ i).toLieHom (loop hκ hκs (f ⊗ₜ x)) (v i) = 0)
    (hupper : ∀ i (a b : Fin (n + 2)) (h : a ≠ b), a < b →
      (ρ i).toLieHom (loop hκ hκs (1 ⊗ₜ single a b h (1 : ℂ))) (v i) = 0)
    (hweight : ∀ i (a : Fin (n + 1)), ∃ c : ℂ, (ρ i).toLieHom
      (loop hκ hκs (1 ⊗ₜ singleSubSingle a.castSucc a.succ (1 : ℂ))) (v i) = c • v i)
    (hgen : ∀ i (S : Submodule ℂ (H i)), v i ∈ S →
      (∀ u, ∀ w ∈ S, (ρ i).toLieHom u w ∈ S) → S = ⊤)
    (hnil : ∀ i (a b : Fin (n + 2)) (h : a ≠ b) (m : ℤ) (w : H i),
      ∃ k, ((ρ i).toLieHom (rootLoop hκ hκs a b h m) ^ k) w = 0) :
    FiniteDimensional ℂ (conformalBlocks P ρ) := by
  have hV := fun i => exists_fg_stable_sl (ρ i) (hpos i) (hupper i) (hweight i) (hnil i)
  choose V hfg hvV hstab using hV
  refine finiteDimensional_conformalBlocks ρ P hfg hstab
    (fun i S hS hloop => hgen i S (hS (hvV i)) fun u w hw =>
      apply_mem_of_loop_apply_mem (ρ i) hloop u hw)
    span_single_union_mixedMatrix_eq_top fun i x hx m w => ?_
  rcases hx with ⟨a, c, h, rfl⟩ | ⟨a, c, h, rfl⟩
  · exact hnil i a c h _ w
  · exact exists_pow_mixedMatrix_apply_eq_zero (ρ i) htr (hnil i) a c h _ w

end CFT
