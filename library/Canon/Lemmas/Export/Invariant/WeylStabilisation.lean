import Canon.Lemmas.Export.Invariant.CrossingNaturality
import Canon.Lemmas.Export.Invariant.WeylKink

/-!
# The trace of a coloured stabilised braid

The crossing of a product of Weyl modules acts on the tensor powers as the braid group. Against the
maps that project every place onto the module of its colour and act there by `K_{2ρ}`, a last
strand of the colour of the one before it, with one more crossing, multiplies the trace by `s` to
the power of plus or minus `L * (x, x + 2ρ)`.

## Main results

* `Export.exists_braidHom_weylCrossing`: the braid action.
* `Export.trace_weylStabilisation`: the trace of a stabilisation.
-/

noncomputable section

open TensorProduct Module QuantumGroup QuantumGroup.RestrictedUq YangBaxter

namespace Export

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {J : Type*} [Fintype J]
  [DecidableEq J] (g : J → I → ℤ) (B : Type*) [CommRing B] (ζ : Bˣ)

/-- The map of a place of colour `j`: the action of `K_{2ρ}` on the module of `j`, and zero on the
others. -/
def weylPivot (j : J) : Module.End B (∀ i, Tilting.WeylModule C B ζ (g i)) :=
  LinearMap.single B (fun i => Tilting.WeylModule C B ζ (g i)) j ∘ₗ
    Tilting.WeylModule.action C B ζ (g j) (K (RootDatum.rootLattice C) B ζ C.twoRho) ∘ₗ
      LinearMap.proj j

variable {C g B ζ}

omit [DecidableEq I] [DecidableEq J] in
/-- The products of Weyl modules of dominant weights are free of finite rank. -/
theorem free_finite_weylProduct (hC : C.IsFiniteType) (hg : ∀ j i, 0 ≤ g j i) :
    Module.Free B (∀ j, Tilting.WeylModule C B ζ (g j)) ∧
      Module.Finite B (∀ j, Tilting.WeylModule C B ζ (g j)) := by
  obtain ⟨n, ⟨b⟩⟩ := exists_latticeBases hC hg
  exact ⟨Module.Free.of_basis (piBasis B ζ g b), Module.Finite.of_basis (piBasis B ζ g b)⟩

/-- The crossing is the underlying map of a unit. -/
theorem isUnit_weylCrossing (hC : C.IsFiniteType) (hg : ∀ j i, 0 ≤ g j i) {s : Bˣ}
    (hs : s ^ C.formDenominator = ζ) (w : List I) : IsUnit (weylCrossing C g B ζ s w) := by
  obtain ⟨n, ⟨b⟩⟩ := exists_latticeBases hC hg
  exact (Module.End.isUnit_iff _).2 (bijective_weylCrossing b hC hs w)

/-- The crossing acts as the braid group on every tensor power. -/
theorem exists_braidHom_weylCrossing [Module.Free B (∀ j, Tilting.WeylModule C B ζ (g j))]
    [Module.Finite B (∀ j, Tilting.WeylModule C B ζ (g j))]
    (hC : C.IsFiniteType) (hg : ∀ j i, 0 ≤ g j i) {s : Bˣ}
    (hs : s ^ C.formDenominator = ζ) {w : List I} (hw : C.IsLongestWord w) (n : ℕ) :
    ∃ ρ : Braid.BraidGroup n →*
        (Module.End B (⨂[B]^n (∀ j, Tilting.WeylModule C B ζ (g j))))ˣ,
      ∀ i, (ρ (Braid.BraidGroup.σ i)).val =
        adjacentSite B _ n i (weylCrossing C g B ζ s w) := by
  obtain ⟨m, ⟨b⟩⟩ := exists_latticeBases hC hg
  exact exists_braidHom_adjacentSite (isUnit_weylCrossing hC hg hs w).unit
    (braid_weylCrossing b hC hs hw) n

/-- Over every ring the divided powers vanish on a product of Weyl modules from some order on, and
there are finitely many weights. -/
theorem exists_bound_weylAction' (hC : C.IsFiniteType) (hg : ∀ j i, 0 ≤ g j i) {s : Bˣ}
    (hs : s ^ C.formDenominator = ζ) :
    (∃ N : ℕ, ∀ i t, N ≤ t →
      weylAction C g B ζ (E (RootDatum.rootLattice C) B ζ i t) = 0 ∧
        weylAction C g B ζ (F (RootDatum.rootLattice C) B ζ i t) = 0) ∧
      (Function.support (weightProj (weylAction C g B ζ))).Finite := by
  obtain ⟨n, ⟨b⟩⟩ := exists_latticeBases hC hg
  obtain ⟨⟨N, hN⟩, hf⟩ := exists_bound_weylAction b hC
  have hζ : Units.map (rootEval s : LaurentPolynomial ℤ →* B) (rootUnit ^ C.formDenominator) =
      ζ := by
    rw [map_pow, map_rootUnit, hs]
  have h := toMatrixAlgEquiv_weylAction b _ hζ
  refine ⟨⟨N, fun i t ht => ⟨?_, ?_⟩⟩, hf.subset fun y hy h0 => hy ?_⟩
  · refine (LinearMap.toMatrixAlgEquiv (piBasis B ζ g b)).injective ?_
    rw [map_zero]
    refine (h ⟨_, Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, t, rfl⟩))⟩).trans ?_
    exact (congrArg (fun a => (LinearMap.toMatrixAlgEquiv
      (piBasis (LaurentPolynomial ℤ) (rootUnit ^ C.formDenominator) g b) a).map (rootEval s))
      (hN i t ht).1).trans (by rw [map_zero, Matrix.map_zero _ (map_zero _)])
  · refine (LinearMap.toMatrixAlgEquiv (piBasis B ζ g b)).injective ?_
    rw [map_zero]
    refine (h ⟨_, Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, t, rfl⟩))⟩).trans ?_
    exact (congrArg (fun a => (LinearMap.toMatrixAlgEquiv
      (piBasis (LaurentPolynomial ℤ) (rootUnit ^ C.formDenominator) g b) a).map (rootEval s))
      (hN i t ht).2).trans (by rw [map_zero, Matrix.map_zero _ (map_zero _)])
  · refine (LinearMap.toMatrixAlgEquiv (piBasis B ζ g b)).injective ?_
    rw [map_zero, toMatrixAlgEquiv_weightProj_of_baseChange hζ h (isTypeOne_weylAction _ _) y, h0,
      map_zero, Matrix.map_zero _ (map_zero _)]

/-- The kinks of a product of Weyl modules through the map of one colour. -/
theorem exists_kinks_weylPivot [Module.Free B (∀ j, Tilting.WeylModule C B ζ (g j))]
    [Module.Finite B (∀ j, Tilting.WeylModule C B ζ (g j))]
    (hC : C.IsFiniteType) (hg : ∀ j i, 0 ≤ g j i) {s : Bˣ}
    (hs : s ^ C.formDenominator = ζ) {w : List I} (hw : C.IsLongestWord w) (j : J)
    (u : (Module.End B
      ((∀ i, Tilting.WeylModule C B ζ (g i)) ⊗[B] (∀ i, Tilting.WeylModule C B ζ (g i))))ˣ)
    (hu : u.val = weylCrossing C g B ζ s w) :
    partialTraceRight B _ _ (u.val ∘ₗ LinearMap.lTensor _ (weylPivot C g B ζ j)) *
        weylPivot C g B ζ j =
      ((s ^ twistExponent C (g j) : Bˣ) : B) • weylPivot C g B ζ j ∧
    partialTraceRight B _ _ ((u⁻¹).val ∘ₗ LinearMap.lTensor _ (weylPivot C g B ζ j)) *
        weylPivot C g B ζ j =
      ((s ^ (-twistExponent C (g j)) : Bˣ) : B) • weylPivot C g B ζ j := by
  let g' : Unit → I → ℤ := fun _ => g j
  obtain ⟨m, ⟨b⟩⟩ := exists_latticeBases (g := g') hC fun _ => hg j
  let b' : ∀ _ : Unit, Basis (Fin (m ())) (laurentSubalgebra ℤ ℚ)
      (Tilting.WeylModule.IntegralForm C (g j)) := fun _ => b ()
  obtain ⟨hfree', hfin'⟩ := free_finite_weylProduct (g := g') (B := B) (ζ := ζ) hC fun _ => hg j
  obtain ⟨hfree₀, hfin₀⟩ := free_finite_weylProduct (g := g') (B := LaurentPolynomial ℤ)
    (ζ := rootUnit ^ C.formDenominator) hC fun _ => hg j
  obtain ⟨d₀, hd₀, hd₀', hpos₀, hneg₀⟩ :=
    exists_kinks_weylCrossing_laurent hC (g j) (b ()) hw
  -- the kinks of the module of the colour
  have hc := isBaseChangeAlong_weylCrossing (g := g') b' hC hs w
  obtain ⟨u', hu'⟩ := isUnit_weylCrossing (g := g') hC (fun _ => hg j) hs w
  have hd : LinearMap.IsBaseChangeAlong (rootEval s) _ _ _ _ d₀ (u'⁻¹).val :=
    IsBaseChangeAlong.of_inverse hc hd₀ (by rw [← hu', Units.inv_mul])
  have hζ : Units.map (rootEval s : LaurentPolynomial ℤ →* B) (rootUnit ^ C.formDenominator) =
      ζ := by
    rw [map_pow, map_rootUnit, hs]
  have hK := (LinearMap.isBaseChangeAlong_id (rootEval s)
      (piBasis (LaurentPolynomial ℤ) (rootUnit ^ C.formDenominator) g' b')
      (piBasis B ζ g' b')).tensorMap
    (show LinearMap.IsBaseChangeAlong (rootEval s) _ _ _ _ _ _ from
      toMatrixAlgEquiv_weylAction b' _ hζ
        ⟨_, Algebra.subset_adjoin (Or.inr ⟨C.twoRho, rfl⟩)⟩)
  have hsmul : ∀ z : ℤ, rootEval s ((rootUnit ^ z : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) =
      ((s ^ z : Bˣ) : B) := fun z => by rw [map_val_zpow, map_rootUnit]
  have hpos : partialTraceRight B _ _ (u'.val ∘ₗ LinearMap.lTensor _ (weylAction C g' B ζ
      (K (RootDatum.rootLattice C) B ζ C.twoRho))) = ((s ^ twistExponent C (g j) : Bˣ) : B) • 1 :=
    (IsBaseChangeAlong.partialTraceRight ((hu' ▸ hc).comp hK)).eq (by
      rw [← hsmul]
      exact hpos₀.symm ▸ IsBaseChangeAlong.smul_one _)
  have hneg : partialTraceRight B _ _ ((u'⁻¹).val ∘ₗ LinearMap.lTensor _ (weylAction C g' B ζ
      (K (RootDatum.rootLattice C) B ζ C.twoRho))) =
      ((s ^ (-twistExponent C (g j)) : Bˣ) : B) • 1 :=
    (IsBaseChangeAlong.partialTraceRight (hd.comp hK)).eq (by
      rw [← hsmul]
      exact hneg₀.symm ▸ IsBaseChangeAlong.smul_one _)
  -- the inclusion of the module of the colour
  let f : (∀ _ : Unit, Tilting.WeylModule C B ζ (g j)) →ₗ[B]
      ∀ i, Tilting.WeylModule C B ζ (g i) :=
    LinearMap.single B _ j ∘ₗ LinearMap.proj ()
  let h : (∀ i, Tilting.WeylModule C B ζ (g i)) →ₗ[B]
      ∀ _ : Unit, Tilting.WeylModule C B ζ (g j) :=
    LinearMap.pi fun _ => LinearMap.proj j
  have hhf : h ∘ₗ f = LinearMap.id := LinearMap.ext fun v => funext fun _ => by simp [f, h]
  have hfhom : Hopf.IsRepHom (weylAction C g' B ζ) (weylAction C g B ζ) f := fun a =>
    LinearMap.ext fun v => funext fun i => by
      show (Pi.single j (Tilting.WeylModule.action C B ζ (g j) a (v ())) :
          ∀ i, Tilting.WeylModule C B ζ (g i)) i =
        Tilting.WeylModule.action C B ζ (g i) a
          ((Pi.single j (v ()) : ∀ i, Tilting.WeylModule C B ζ (g i)) i)
      rcases eq_or_ne i j with rfl | hi
      · rw [Pi.single_eq_same, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi, map_zero]
  have hpivot : weylPivot C g B ζ j =
      f ∘ₗ weylAction C g' B ζ (K (RootDatum.rootLattice C) B ζ C.twoRho) ∘ₗ h := rfl
  obtain ⟨⟨N, hN⟩, hfs⟩ := exists_bound_weylAction' hC hg hs
  obtain ⟨⟨N', hN'⟩, hfs'⟩ := exists_bound_weylAction' (g := g') hC (fun _ => hg j) hs
  have hX : u.val ∘ₗ TensorProduct.map f f = TensorProduct.map f f ∘ₗ u'.val := by
    rw [hu, hu']
    exact crossingMap_comp_map hfhom (isTypeOne_weylAction B ζ) (isTypeOne_weylAction B ζ)
      (fun i t ht => hN' i t ((le_max_right N N').trans ht))
      (fun i t ht => hN i t ((le_max_left N N').trans ht)) hfs' hfs _ _ w
  have hX' : (u⁻¹).val ∘ₗ TensorProduct.map f f = TensorProduct.map f f ∘ₗ (u'⁻¹).val := by
    have h1 : (u⁻¹).val ∘ₗ (u.val ∘ₗ TensorProduct.map f f) ∘ₗ (u'⁻¹).val =
        (u⁻¹).val ∘ₗ (TensorProduct.map f f ∘ₗ u'.val) ∘ₗ (u'⁻¹).val := by rw [hX]
    simp only [← LinearMap.comp_assoc, ← Module.End.mul_eq_comp, Units.inv_mul] at h1
    simp only [LinearMap.comp_assoc, ← Module.End.mul_eq_comp, Units.mul_inv] at h1
    exact h1.symm
  rw [hpivot]
  exact ⟨partialTraceRight_retract hhf hhf hX _ _ hpos,
    partialTraceRight_retract hhf hhf hX' _ _ hneg⟩

omit [Fintype J] in
/-- When the `m`-th power of the crossing closed on a last strand is a scalar on the strand before
it, adding that strand and the `m`-th power of the last generator multiplies the trace by it. -/
theorem trace_inclSucc_mul_zpow [Module.Free B (∀ j, Tilting.WeylModule C B ζ (g j))]
    [Module.Finite B (∀ j, Tilting.WeylModule C B ζ (g j))] {s : Bˣ} {w : List I} {n : ℕ}
    {ρ : Braid.BraidGroup (n + 1) →*
      (Module.End B (⨂[B]^(n + 1) (∀ j, Tilting.WeylModule C B ζ (g j))))ˣ}
    {ρ' : Braid.BraidGroup (n + 1 + 1) →*
      (Module.End B (⨂[B]^(n + 1 + 1) (∀ j, Tilting.WeylModule C B ζ (g j))))ˣ}
    (hρ : ∀ i, (ρ (Braid.BraidGroup.σ i)).val =
      adjacentSite B _ (n + 1) i (weylCrossing C g B ζ s w))
    (hρ' : ∀ i, (ρ' (Braid.BraidGroup.σ i)).val =
      adjacentSite B _ (n + 1 + 1) i (weylCrossing C g B ζ s w))
    (β : Braid.BraidGroup (n + 1)) (col : Fin (n + 1 + 1) → J) (m : ℤ) {u : (Module.End B
      ((∀ i, Tilting.WeylModule C B ζ (g i)) ⊗[B] (∀ i, Tilting.WeylModule C B ζ (g i))))ˣ}
    (hu : u.val = weylCrossing C g B ζ s w) {θ : B}
    (hθ : partialTraceRight B _ _ ((u ^ m).val ∘ₗ
        LinearMap.lTensor _ (weylPivot C g B ζ (col (Fin.last (n + 1))))) *
          weylPivot C g B ζ (col (Fin.last n).castSucc) =
      θ • weylPivot C g B ζ (col (Fin.last n).castSucc)) :
    LinearMap.trace B _
        ((ρ' (Braid.BraidGroup.inclSucc (n + 1) β *
            Braid.BraidGroup.σ (n := n + 1 + 1) (Fin.last n) ^ m)).val *
          PiTensorProduct.map fun i => weylPivot C g B ζ (col i)) =
      θ * LinearMap.trace B _
        ((ρ β).val * PiTensorProduct.map fun i => weylPivot C g B ζ (col i.castSucc)) := by
  have hσ : ρ' (Braid.BraidGroup.σ (n := n + 1 + 1) (Fin.last n)) =
      Units.map (twoSite B (∀ j, Tilting.WeylModule C B ζ (g j)) (i := (Fin.last n).castSucc)
        (j := Fin.last (n + 1)) (Fin.castSucc_lt_last _).ne).toMonoidHom u := by
    refine Units.ext ((hρ' _).trans ?_)
    rw [← hu]
    rfl
  rw [MonoidHom.map_mul, MonoidHom.map_zpow, Units.val_mul, braidHom_inclSucc hρ hρ', hσ,
    ← map_zpow]
  exact trace_mul_twoSite_last_mul_map (n + 1) (Fin.last n) (ρ β).val (u ^ m).val
    (fun i => weylPivot C g B ζ (col i)) _ hθ

/-- **The trace of a stabilisation.** Adding a last strand of the colour of the one before it and
one crossing of sign `e` multiplies the trace by `s` to the power `± L * (x, x + 2ρ)`. -/
theorem trace_weylStabilisation [Module.Free B (∀ j, Tilting.WeylModule C B ζ (g j))]
    [Module.Finite B (∀ j, Tilting.WeylModule C B ζ (g j))]
    (hC : C.IsFiniteType) (hg : ∀ j i, 0 ≤ g j i) {s : Bˣ}
    (hs : s ^ C.formDenominator = ζ) {w : List I} (hw : C.IsLongestWord w) {n : ℕ}
    {ρ : Braid.BraidGroup (n + 1) →*
      (Module.End B (⨂[B]^(n + 1) (∀ j, Tilting.WeylModule C B ζ (g j))))ˣ}
    {ρ' : Braid.BraidGroup (n + 1 + 1) →*
      (Module.End B (⨂[B]^(n + 1 + 1) (∀ j, Tilting.WeylModule C B ζ (g j))))ˣ}
    (hρ : ∀ i, (ρ (Braid.BraidGroup.σ i)).val =
      adjacentSite B _ (n + 1) i (weylCrossing C g B ζ s w))
    (hρ' : ∀ i, (ρ' (Braid.BraidGroup.σ i)).val =
      adjacentSite B _ (n + 1 + 1) i (weylCrossing C g B ζ s w))
    (β : Braid.BraidGroup (n + 1)) (col : Fin (n + 1) → J) (e : ℤˣ) :
    LinearMap.trace B _
        ((ρ' (Braid.BraidGroup.inclSucc (n + 1) β *
            Braid.BraidGroup.σ (n := n + 1 + 1) (Fin.last n) ^ (e : ℤ))).val *
          PiTensorProduct.map fun i => weylPivot C g B ζ
            (Fin.snoc (α := fun _ => J) col (col (Fin.last n)) i)) =
      ((s ^ ((e : ℤ) * twistExponent C (g (col (Fin.last n)))) : Bˣ) : B) *
        LinearMap.trace B _
          ((ρ β).val * PiTensorProduct.map fun i => weylPivot C g B ζ (col i)) := by
  obtain ⟨u, hu⟩ := isUnit_weylCrossing hC hg hs w
  obtain ⟨hpos, hneg⟩ := exists_kinks_weylPivot hC hg hs hw (col (Fin.last n)) u hu
  rw [trace_inclSucc_mul_zpow hρ hρ' β _ e hu
    (θ := ((s ^ ((e : ℤ) * twistExponent C (g (col (Fin.last n)))) : Bˣ) : B))]
  · simp only [Fin.snoc_castSucc]
  · rw [Fin.snoc_last, Fin.snoc_castSucc]
    rcases Int.units_eq_one_or e with rfl | rfl
    · rw [Units.val_one, zpow_one, one_mul]
      exact hpos
    · rw [Units.val_neg, Units.val_one, zpow_neg_one, neg_one_mul]
      exact hneg

end Export
