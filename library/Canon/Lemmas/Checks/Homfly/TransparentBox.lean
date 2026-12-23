/-
Blanchet's category at level one with a parameter for which it is not modular.
-/
import Canon.Lemmas.Homfly.SUNSkein.Descent
import Canon.Lemmas.Homfly.SUNSkein.YoungImage
import Canon.Lemmas.TensorCat.RibbonDimSum
import Canon.Lemmas.TensorCat.RibbonTracePairing
import Canon.Lemmas.VerlindeSL.ModularTransport
import Canon.Lemmas.VerlindeSL.SkeinFunctorFull

/-!
# A parameter for which `H^{N,1}` is not modular

Let `N ≥ 3` be odd and `s` a primitive `2(N + 1)`-th root of unity.  Then `x = -s` satisfies
`x ^ N = s⁻¹`; for `N = 3` it is `s⁻³`.  The order of `x` is not `2N(N + 1)`, and the category
`H^{N,1}` of these parameters is not modular: the box, a non-trivial simple object, is transparent.

## Main results

* `VerlindeSL.Ver.centralize_vectorObj`: at level one the double braiding with the vector object is
  trivial for such parameters.
* `Homfly.SUNSkeinCategory.det_hopfInvariant_eq_zero`: the matrix of the invariants of the Hopf link
  is not invertible.
-/

open CategoryTheory MonoidalCategory KazhdanWenzl YoungDiagram

noncomputable section

namespace VerlindeSL

variable {n m : ℕ}

/-- At level one, the cell added to a column has the content `-m`, `m` the number of its cells. -/
theorem addedContent_of_rowLen_le_one {μ : Alc n (n + 1) m} {ν : Alc n (n + 1) (m + 1)}
    (h : Alc.edge n (n + 1) m μ ν) (h0 : μ.1.1.colLen 0 < n) (h1 : μ.1.1.rowLen 0 ≤ 1) :
    addedContent n μ ν = -m := by
  have hc := Alc.covBy_of_edge h
  have hmem : ∀ c, c ∈ ν.1.1 → c ≠ newCell hc → c ∈ μ.1.1 := fun c hν hne => by
    by_contra hμ
    exact hne (eq_newCell hc hν hμ)
  have hcol : ∀ {i j : ℕ}, (i, j) ∈ μ.1.1 ↔ i < μ.1.1.colLen 0 ∧ j = 0 := by
    refine ⟨fun hij =>
      ⟨mem_iff_lt_colLen.1 (μ.1.1.up_left_mem le_rfl (Nat.zero_le _) hij), ?_⟩, ?_⟩
    · have := mem_iff_lt_rowLen.1 (μ.1.1.up_left_mem (Nat.zero_le _) le_rfl hij)
      omega
    · rintro ⟨hi, rfl⟩
      exact mem_iff_lt_colLen.2 hi
  have hm : μ.1.1.colLen 0 = m := by
    have hcells : μ.1.1.cells = Finset.range (μ.1.1.colLen 0) ×ˢ {0} := by
      ext ⟨i, j⟩
      rw [mem_cells, hcol, Finset.mem_product, Finset.mem_range, Finset.mem_singleton]
    have := μ.1.2.1
    rwa [YoungDiagram.card, hcells, Finset.card_product, Finset.card_range, Finset.card_singleton,
      mul_one] at this
  rcases hx : newCell hc with ⟨i, j⟩
  have hν : (i, j) ∈ ν.1.1 := hx ▸ newCell_mem hc
  have hμ : (i, j) ∉ μ.1.1 := hx ▸ newCell_notMem hc
  have hj : j = 0 := by
    by_contra hj
    have h2 := hcol.1 (hmem (i, j - 1) (ν.1.1.up_left_mem le_rfl (Nat.sub_le j 1) hν)
      (by rw [hx, Ne, Prod.ext_iff]; omega))
    have h3 : (0, 1) ∈ ν.1.1 := ν.1.1.up_left_mem (Nat.zero_le i) (by omega) hν
    have h4 : (n - 1, 0) ∈ ν.1.1 := ν.mem_of_mem (c := 0) (by simpa using h3)
    have h5 := hcol.1 (hmem _ h4 (by rw [hx, Ne, Prod.ext_iff]; omega))
    omega
  subst hj
  have hi : i = m := by
    rw [hcol, hm] at hμ
    rcases i with _ | i
    · omega
    · have h2 := hcol.1 (hmem (i, 0) (ν.1.1.up_left_mem (Nat.le_succ i) le_rfl hν)
        (by rw [hx, Ne, Prod.ext_iff]; omega))
      omega
  rw [addedContent_eq h, hx, hi]
  simp

/-- **At level one the vector object is transparent** if its braiding with itself is `γ` times the
generator of the Hecke algebra, with `γ ^ 2 = 1`: its double braiding with the simple objects is
trivial. -/
theorem Ver.centralize_vectorObj {q : ℂˣ} [BraidedCategory (Ver q n).1]
    {P : PieriSystem ℂ (Ver.vectorObj q n) (Alc n (n + 1)) (Alc.edge n (n + 1))} (hn : 2 ≤ n)
    (hl : orderOf (q ^ 2) = n + 1)
    (hidem : ∀ m μ (s : PieriPath (Alc.edge n (n + 1)) m μ),
      P.proj m μ s ≫ P.incl m μ s = Ver.wordEnd q n m (alcoveIdem q n (n + 1) m μ s))
    {γ : ℂ} (hγ : γ ^ 2 = 1) (hβ : (β_ (Ver.vectorObj q n) (Ver.vectorObj q n)).hom =
      γ • ((q : ℂ) ^ 2 • 𝟙 (Ver.vectorObj q n ⊗ Ver.vectorObj q n) -
        (1 + (q : ℂ) ^ 2) • Ver.squareAntisym q n)) (μ : Reduced n (n + 1)) :
    TensorCat.Centralize (Ver.reducedObj P μ) (Ver.vectorObj q n) := by
  have h1 : μ.1.rowLen 0 ≤ 1 := by simpa using μ.2.2
  rw [TensorCat.Centralize, ← Category.comp_id ((β_ _ _).hom ≫ (β_ _ _).hom), Ver.reducedObj,
    ← P.sum_projR_inclR, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  by_cases h : Alc.edge n (n + 1) _ (Alc.ofReduced μ.1 μ.2.1 μ.2.2) ν
  · have h2 := Ver.doubleBraiding_comp_projR hn hl (Nat.lt_succ_self n) hidem γ hβ h
    rw [addedContent_of_rowLen_le_one h μ.2.1 h1, add_neg_cancel, zpow_zero, mul_one, pow_mul, hγ,
      one_pow, one_smul] at h2
    rw [Category.assoc, reassoc_of% h2]
  · rw [P.projR_eq_zero _ _ h, Limits.zero_comp, Limits.comp_zero]

end VerlindeSL

namespace KazhdanWenzl.PieriSystem

variable {C : Type*} [Category C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C] {X : C}
  {n l : ℕ}

/-- The object of the box is the object whose powers a Pieri system decomposes. -/
theorem nonempty_box_iso (P : PieriSystem ℂ X (Alc n l) (Alc.edge n l)) (μ : Alc n l 1) :
    Nonempty (P.T 1 μ ≅ X) := by
  have hbox : ∀ ν : Alc n l 1, ν.1.1 = colDiagram 1 := fun ν => by
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 ν.1.2.1
    have h0 : (0, 0) ∈ ν.1.1.cells := (mem_cells _).2 (ν.1.1.up_left_mem (Nat.zero_le a.1)
      (Nat.zero_le a.2) ((mem_cells _).1 (ha ▸ Finset.mem_singleton_self a)))
    rw [ha, Finset.mem_singleton] at h0
    exact YoungDiagram.ext (by rw [ha, ← h0]; rfl)
  have hs : Subsingleton (Alc n l 1) := ⟨fun a b => Alc.ext ((hbox a).trans (hbox b).symm)⟩
  have he : Alc.edge n l 0 P.root μ := fun a ha => by
    have := P.root.1.2.1
    rw [YoungDiagram.card, Finset.card_eq_zero] at this
    exact absurd ((mem_cells _).2 ha) (this ▸ Finset.notMem_empty a)
  have h := P.sum_projR_inclR P.root
  rw [Fintype.sum_subsingleton _ μ] at h
  exact ⟨⟨P.inclR P.root μ, P.projR P.root μ, P.inclR_projR _ _ he, h⟩ ≪≫
    whiskerRightIso P.unitIso X ≪≫ λ_ X⟩

end KazhdanWenzl.PieriSystem

namespace Homfly.SUNSkeinCategory

open VerlindeSL

/-- **The category `H^{N,1}` is not modular** if `N` is odd, `s` a primitive `2(N + 1)`-th root of
unity and `x = -s`: although `x ^ N = s⁻¹`, the matrix of the invariants of the Hopf link is not
invertible. -/
theorem det_hopfInvariant_eq_zero {N : ℕ} (hN : 3 ≤ N) (hodd : Odd N) {s : ℂˣ}
    (hs : IsPrimitiveRoot s (2 * (N + 1))) :
    (-s) ^ N = s⁻¹ ∧ ∀ Γ : Finset YoungDiagram, (∀ μ, μ ∈ Γ ↔ μ ∈ admissible N 1) →
      open scoped Classical in
      (Matrix.of fun μ ν : Γ => hopfInvariant (k := ℂ) (N := N) (-s) s μ.1 ν.1).det = 0 := by
  have hsN : s ^ (N + 1) = -1 := Units.ext ((IsPrimitiveRoot.coe_units_iff.2
    (hs.pow (by omega) (mul_comm 2 (N + 1)))).eq_neg_one_of_two_right)
  have hx : (-s) ^ N = s⁻¹ := by
    rw [hodd.neg_pow, eq_inv_iff_mul_eq_one, neg_mul, ← pow_succ, hsN, neg_neg]
  refine ⟨hx, fun Γ hΓ => ?_⟩
  have hc : ((-s : ℂˣ) : ℂ) ^ N * (s : ℂ) = 1 := by
    rw [← Units.val_pow_eq_pow_val, hx, Units.inv_mul]
  have hl : orderOf (s ^ 2) = N + 1 := (hs.pow (by omega) rfl).eq_orderOf.symm
  have hF : TensorCat.IsFusion ℂ (Ver s N).1 := Ver.isFusion s N (by omega) (by omega)
  obtain ⟨hRig⟩ := hF.rigid
  let _ := Ver.braided hc
  let _ : RightRigidCategory (Ver s N).1 := hRig.toRightRigidCategory
  have := Ver.isIdempotentComplete s N
  obtain ⟨P, -, hidem, -⟩ :=
    Ver.exists_alcovePieri_idem s N (by omega) hl (show N < N + 1 by omega)
  obtain ⟨G, hGb, hGa, hGl, hGt, ⟨e⟩⟩ :=
    Ver.exists_couponSkeinFunctor hc (by omega) (by omega) hRig.toRightRigidCategory
  have : G.Full :=
    ⟨fun {A B} => Ver.map_surjective_of_braided hc (by omega) (by omega) G e A B⟩
  obtain ⟨H, hHb, hHa, hHl, hHf, hHF, hHt, hHy⟩ :=
    exists_lift (-s) s (by omega) G hGt
      (fun h => (hF.unit_end.1.ne (one_ne_zero (α := ℂ))) (by rw [map_one, map_zero]; exact h))
      (fun f hf => by
        by_contra h0
        obtain ⟨g, hg⟩ := TensorCat.exists_ribbonTrace_comp_ne_zero ℂ (Ver.twist hc) h0
        exact hg (hf g))
  have hV : ∀ μ (h : μ ∈ admissible N 1), Nonempty (H.obj (young (-s) s μ) ≅
      Ver.reducedObj P ⟨μ, mem_reduced_of_admissible h⟩) := fun μ h => by
    obtain ⟨hidem', i, r, hir, hri⟩ :=
      CouponSkeinCategory.exists_retract_map_youngMorphism hc (by omega) hl (by omega) P hidem G e
        ⟨μ, mem_reduced_of_admissible h⟩
    obtain ⟨i', r', hir', hri'⟩ := hHy μ (mem_completionLabels_of_reduced hl h.2
      (by rw [Nat.add_sub_cancel_left]; exact h.1)) hidem'
    exact ⟨{ hom := i' ≫ r
             inv := i ≫ r'
             hom_inv_id := by
               rw [Category.assoc, ← Category.assoc r i, hri, ← hri', Category.assoc,
                 reassoc_of% hir', hir']
             inv_hom_id := by
               rw [Category.assoc, ← Category.assoc r' i', hri', ← hri, Category.assoc,
                 reassoc_of% hir, hir] }⟩
  have hpair : ∀ μ ν : YoungDiagram, hopfInvariant (k := ℂ) (N := N) (-s) s μ ν =
      TensorCat.endScalar ℂ (TensorCat.sPairing (Ver.twist hc) (H.obj (young (-s) s μ))
        (H.obj (young (-s) s ν))) := fun μ ν =>
    (TensorCat.endScalar_sPairing_map ℂ H hHt _ _).symm
  let d : YoungDiagram → ℂ := fun μ => TensorCat.ribbonScalarDim ℂ (Ver.twist hc)
    (H.obj (young (-s) s μ))
  have hrow : ∀ j ≤ 1, colDiagram j ∈ admissible N 1 := fun j hj => by
    have h1 := mt (mem_iff_lt_rowLen (μ := colDiagram j) (i := 0) (j := 1)).2
      (by simp [mem_colDiagram])
    have h2 := mt (mem_iff_lt_colLen (μ := colDiagram j) (i := 1) (j := 0)).2
      (by rw [mem_colDiagram]; omega)
    exact ⟨not_lt.1 h1, by omega⟩
  have h1 : ∀ μ : YoungDiagram, hopfInvariant (k := ℂ) (N := N) (-s) s μ (colDiagram 0) = d μ :=
    fun μ => by
    obtain ⟨a⟩ := hV _ (hrow 0 zero_le_one)
    obtain ⟨b⟩ := Ver.nonempty_reducedObj_iso_unit P
      ⟨_, mem_reduced_of_admissible (hrow 0 zero_le_one)⟩ (YoungDiagram.ext (by simp [colDiagram]))
    rw [hpair, TensorCat.sPairing_congr _ (Iso.refl _) (a ≪≫ b), TensorCat.sPairing_unit_right]
    rfl
  have h2 : ∀ μ ∈ admissible N 1, hopfInvariant (k := ℂ) (N := N) (-s) s μ (colDiagram 1) =
      d μ * d (colDiagram 1) := fun μ hμ => by
    obtain ⟨a⟩ := hV μ hμ
    obtain ⟨b⟩ := hV _ (hrow 1 le_rfl)
    obtain ⟨c⟩ := P.nonempty_box_iso
      (Alc.ofReduced (colDiagram 1) (hrow 1 le_rfl).2 (mem_reduced_of_admissible (hrow 1 le_rfl)).2)
    have h3 := Ver.centralize_vectorObj (show 2 ≤ N by omega) hl hidem
      (by rw [Units.val_neg, neg_mul, Units.mul_inv, neg_one_sq])
      (Ver.braiding_vectorObj hc (one_add_sq_ne_zero_of_orderOf hl (by omega)))
      ⟨μ, mem_reduced_of_admissible hμ⟩
    rw [hpair, TensorCat.sPairing_congr _ a (b ≪≫ c), TensorCat.sPairing, h3]
    refine (TensorCat.IsTwist.ribbonScalarDim_tensor ℂ hF.unit_end (Ver.isTwist_twist hc)
      _ _).trans ?_
    rw [← TensorCat.ribbonScalarDim_eq_of_iso ℂ _ a,
      ← TensorCat.ribbonScalarDim_eq_of_iso ℂ _ (b ≪≫ c)]
  classical
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨Pi.single ⟨_, (hΓ _).2 (hrow 1 le_rfl)⟩ 1 -
    d (colDiagram 1) • Pi.single ⟨_, (hΓ _).2 (hrow 0 zero_le_one)⟩ 1, fun h => ?_, ?_⟩
  · have hne : colDiagram 1 ≠ colDiagram 0 := fun e => by
      simpa [card_colDiagram] using congrArg YoungDiagram.card e
    simpa [hne] using congrFun h ⟨_, (hΓ _).2 (hrow 1 le_rfl)⟩
  · ext μ
    simp [Matrix.mulVec_sub, Matrix.mulVec_smul, h1, h2 μ.1 ((hΓ _).1 μ.2), mul_comm]

end Homfly.SUNSkeinCategory
