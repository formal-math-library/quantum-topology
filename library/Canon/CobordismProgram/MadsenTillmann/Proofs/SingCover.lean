import Canon.CobordismProgram.MadsenTillmann.Proofs.Parts
import Canon.CobordismProgram.Theta.Proofs.TwoOpens
import Canon.Bridge.Proofs.InfinityCat.SingularHomotopyEquiv

/-!
# Singular simplices of the parts of a Thom space over an open cover

The singular simplices of the part of a Thom space over `T` are weakly equivalent to those in the
part over one of two open sets covering `T`.  The parts are fattened to open sets by the vectors
longer than one half, which stretching by at most two pushes to the base point, keeping the parts.

## Main results

* `CobordismProgram.MadsenTillmann.isWeakEquivalence_sup_singularIn_of_deformation`
* `CobordismProgram.MadsenTillmann.isWeakEquivalence_sup_singularIn_part`
-/

open CategoryTheory Simplicial Opposite Set Topology Canon
open scoped unitInterval

noncomputable section

namespace CobordismProgram.MadsenTillmann

section Deformation

variable {Y : TopCat.{0}}

/-- The singular simplices in a set are those of the subspace. -/
def singularInIso (S : Set Y) :
    TopCat.toSSet.obj (TopCat.of S) ≅ ((singularIn S : (TopCat.toSSet.obj Y).Subcomplex) : SSet) :=
  NatIso.ofComponents (fun L => Equiv.toIso
    { toFun := fun x => ⟨(Y.toSSetObjEquiv L).symm
          ⟨fun z => ((TopCat.of S).toSSetObjEquiv L x z).1,
            continuous_subtype_val.comp ((TopCat.of S).toSSetObjEquiv L x).continuous⟩,
        fun z => by rw [Equiv.apply_symm_apply]; exact ((TopCat.of S).toSSetObjEquiv L x z).2⟩
      invFun := fun x => ((TopCat.of S).toSSetObjEquiv L).symm
        ⟨fun z => ⟨Y.toSSetObjEquiv L x.1 z, x.2 z⟩,
          (Y.toSSetObjEquiv L x.1).continuous.subtype_mk _⟩
      left_inv := fun x => ((TopCat.of S).toSSetObjEquiv L).injective (by
        ext z
        simp)
      right_inv := fun x => Subtype.ext ((Y.toSSetObjEquiv L).injective (by
        ext z
        simp)) })
    fun θ => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext
      ((Y.toSSetObjEquiv _).injective (ContinuousMap.ext fun z => rfl))

variable (h : C(I × Y, Y)) (h₀ : ∀ y, h (0, y) = y)

include h₀ in
/-- A deformation that keeps two nested sets and ends in the smaller one makes the inclusion of
their singular simplices a weak equivalence. -/
theorem isWeakEquivalence_homOfLE_singularIn {S S' : Set Y} (hle : S ⊆ S')
    (hS : ∀ t, MapsTo (fun y => h (t, y)) S S) (hS' : ∀ t, MapsTo (fun y => h (t, y)) S' S')
    (h₁ : MapsTo (fun y => h (1, y)) S' S) :
    IsWeakEquivalence (SSet.Subcomplex.homOfLE (singularIn.mono hle)) := by
  let e : ContinuousMap.HomotopyEquiv S S' :=
    { toFun := ⟨inclusion hle, continuous_inclusion hle⟩
      invFun := ⟨fun y => ⟨h (1, y.1), h₁ y.2⟩,
        (h.continuous.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩
      left_inv := ⟨ContinuousMap.Homotopy.symm
        { toFun := fun p => ⟨h (p.1, p.2.1), hS p.1 p.2.2⟩
          continuous_toFun := (h.continuous.comp (continuous_fst.prodMk
            (continuous_subtype_val.comp continuous_snd))).subtype_mk _
          map_zero_left := fun y => Subtype.ext (h₀ y.1)
          map_one_left := fun y => rfl }⟩
      right_inv := ⟨ContinuousMap.Homotopy.symm
        { toFun := fun p => ⟨h (p.1, p.2.1), hS' p.1 p.2.2⟩
          continuous_toFun := (h.continuous.comp (continuous_fst.prodMk
            (continuous_subtype_val.comp continuous_snd))).subtype_mk _
          map_zero_left := fun y => Subtype.ext (h₀ y.1)
          map_one_left := fun y => rfl }⟩ }
  have he : SSet.Subcomplex.homOfLE (singularIn.mono hle) = (singularInIso S).inv ≫
      TopCat.toSSet.map (TopCat.ofHom e.toFun) ≫ (singularInIso S').hom := by
    rw [Iso.eq_inv_comp]
    refine SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun x => ?_
    exact Subtype.ext ((Y.toSSetObjEquiv _).injective (ContinuousMap.ext fun z => rfl))
  rw [he]
  exact (IsWeakEquivalence.of_isIso (singularInIso S).inv).comp
    ((IsWeakEquivalence.toSSet_map (X := TopCat.of S) (Y := TopCat.of S') e).comp
      (IsWeakEquivalence.of_isIso (singularInIso S').hom))

include h₀ in
/-- **Two sets that deform to open sets covering the space.** If a deformation keeps two sets and
two open neighbourhoods of them covering the space and carries the neighbourhoods into the sets,
the simplices in one of the two sets are weakly equivalent to all simplices. -/
theorem isWeakEquivalence_sup_singularIn_of_deformation {A B A' B' : Set Y} (hAA' : A ⊆ A')
    (hBB' : B ⊆ B') (hA'o : IsOpen A') (hB'o : IsOpen B') (hcov : A' ∪ B' = univ)
    (hA : ∀ t, MapsTo (fun y => h (t, y)) A A) (hB : ∀ t, MapsTo (fun y => h (t, y)) B B)
    (hA' : ∀ t, MapsTo (fun y => h (t, y)) A' A') (hB' : ∀ t, MapsTo (fun y => h (t, y)) B' B')
    (hA₁ : MapsTo (fun y => h (1, y)) A' A) (hB₁ : MapsTo (fun y => h (1, y)) B' B) :
    IsWeakEquivalence (singularIn A ⊔ singularIn B).ι := by
  have sq : SSet.Subcomplex.BicartSq (singularIn (A ∩ B)) (singularIn A) (singularIn B)
      (singularIn A ⊔ singularIn B) := ⟨rfl, (Theta.singularIn_inter A B).symm⟩
  have sq' : SSet.Subcomplex.BicartSq (singularIn (A' ∩ B')) (singularIn A') (singularIn B')
      (singularIn A' ⊔ singularIn B') := ⟨rfl, (Theta.singularIn_inter A' B').symm⟩
  have eAB := isWeakEquivalence_homOfLE_singularIn h h₀ (inter_subset_inter hAA' hBB')
    (fun t => (hA t).inter_inter (hB t)) (fun t => (hA' t).inter_inter (hB' t))
    (hA₁.inter_inter hB₁)
  have eA := isWeakEquivalence_homOfLE_singularIn h h₀ hAA' hA hA' hA₁
  have eB := isWeakEquivalence_homOfLE_singularIn h h₀ hBB' hB hB' hB₁
  have hw : IsWeakEquivalence (SSet.Subcomplex.homOfLE
      (sup_le_sup (singularIn.mono hAA') (singularIn.mono hBB'))) :=
    IsWeakEquivalence.of_isPushout_map sq.isPushout sq'.isPushout rfl rfl rfl rfl eAB eA eB
  have hι := hw.comp (Theta.isWeakEquivalence_small hA'o hB'o hcov)
  rwa [SSet.Subcomplex.homOfLE_ι] at hι

end Deformation

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d))

/-- A stretched point is the base point when its vector gets long enough. -/
theorem stretch_eq_base {n : ℕ} (l : {l : ℝ // 1 ≤ l}) {z : ThomSpace θ n}
    (hz : 1 ≤ l.1 * radius θ n z) : stretch θ (l, z) = ThomSpace.base θ n := by
  obtain ⟨p | u, rfl⟩ := Quot.exists_rep z
  · exact ThomSpace.mk_eq_base θ (norm_stretchDisc_eq_one θ l hz)
  · rfl

/-- Stretching does not shorten. -/
theorem radius_le_radius_stretch {n : ℕ} (l : {l : ℝ // 1 ≤ l}) (z : ThomSpace θ n) :
    radius θ n z ≤ radius θ n (stretch θ (l, z)) := by
  obtain ⟨p | u, rfl⟩ := Quot.exists_rep z
  · show ‖p.1.2‖ ≤ ‖(stretchDisc θ l p).1.2‖
    rw [norm_stretchDisc]
    refine le_mul_of_one_le_left (norm_nonneg _) ((one_le_div₀ ?_).2 ?_)
    · exact zero_lt_one.trans_le (le_max_left _ _)
    · exact max_le l.2 (mul_le_of_le_one_right (zero_le_one.trans l.2) p.2.2.2)
  · exact le_rfl

/-- The part over an open set with the vectors longer than one half is open. -/
theorem isOpen_part_union_long {U : Set X} (hU : IsOpen U) (n : ℕ) :
    IsOpen (part θ U n ∪ {z | 1 / 2 < radius θ n z}) := by
  refine isQuotientMap_quot_mk.isOpen_preimage.1 (isOpen_sum_iff.2 ⟨?_, isOpen_discrete _⟩)
  have e : Sum.inl ⁻¹' (Quot.mk (Rel θ n) ⁻¹' (part θ U n ∪ {z | 1 / 2 < radius θ n z})) =
      (fun p : Disc θ n => p.1.1) ⁻¹' U ∪ (fun p : Disc θ n => ‖p.1.2‖) ⁻¹' Ioi (1 / 2) := by
    ext p
    exact ⟨fun h => h.elim (fun h => Or.imp id
      (fun h' : ‖p.1.2‖ = 1 => show 1 / 2 < ‖p.1.2‖ by rw [h']; norm_num) h) Or.inr,
      fun h => h.imp Or.inl id⟩
  refine (congrArg IsOpen e).mpr ?_
  exact (hU.preimage (continuous_fst.comp continuous_subtype_val)).union
    (isOpen_Ioi.preimage (continuous_norm.comp (continuous_snd.comp continuous_subtype_val)))

/-- The space of the part over a subset. -/
abbrev partSpace (T : Set X) (n : ℕ) : TopCat.{0} := TopCat.of (part θ T n)

/-- The points of the part over `T` that lie over a set. -/
abbrev partIn (T U : Set X) (n : ℕ) : Set (partSpace θ T n) := Subtype.val ⁻¹' part θ U n

/-- **Singular simplices of parts over an open cover.** The singular simplices of the part over
`T` are weakly equivalent to those lying over one of two open sets covering `T`. -/
theorem isWeakEquivalence_sup_singularIn_part {T U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hT : T ⊆ U ∪ V) (n : ℕ) :
    IsWeakEquivalence (singularIn (partIn θ T U n) ⊔ singularIn (partIn θ T V n)).ι := by
  let L : I → {l : ℝ // 1 ≤ l} := fun t => ⟨1 + t, le_add_of_nonneg_right t.2.1⟩
  have hL : Continuous L := (continuous_const.add continuous_subtype_val).subtype_mk _
  let h : C(I × partSpace θ T n, partSpace θ T n) :=
    ⟨fun p => ⟨stretch θ (L p.1, p.2.1), stretch_mem_part θ _ p.2.2⟩,
      ((continuous_stretch θ).comp ((hL.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  let O : Set X → Set (partSpace θ T n) := fun W =>
    Subtype.val ⁻¹' (part θ W n ∪ {z | 1 / 2 < radius θ n z})
  have hO : ∀ W t, MapsTo (fun y => h (t, y)) (O W) (O W) := fun W t y hy =>
    hy.imp (stretch_mem_part θ _) fun hy => lt_of_lt_of_le hy (radius_le_radius_stretch θ _ _)
  have hO₁ : ∀ W, MapsTo (fun y => h (1, y)) (O W) (partIn θ T W n) := fun W y hy => by
    rcases hy with hy | hy
    · exact stretch_mem_part θ _ hy
    · show stretch θ (L 1, y.1) ∈ part θ W n
      rw [stretch_eq_base θ (L 1)]
      · exact base_mem_part θ W n
      · have hy' : 1 / 2 < radius θ n y.1 := hy
        show 1 ≤ (1 + ((1 : I) : ℝ)) * radius θ n y.1
        rw [Set.Icc.coe_one]
        linarith
  refine isWeakEquivalence_sup_singularIn_of_deformation h
    (fun y => Subtype.ext (?_ : stretch θ (L 0, y.1) = y.1)) (A' := O U) (B' := O V)
    (fun _ => Or.inl) (fun _ => Or.inl)
    ((isOpen_part_union_long θ hU n).preimage continuous_subtype_val)
    ((isOpen_part_union_long θ hV n).preimage continuous_subtype_val) ?_
    (fun t y hy => stretch_mem_part θ _ hy) (fun t y hy => stretch_mem_part θ _ hy)
    (hO U) (hO V) (hO₁ U) (hO₁ V)
  · rw [show L 0 = ⟨1, le_rfl⟩ from Subtype.ext (by simp [L])]
    exact stretch_one θ _
  · refine eq_univ_of_forall fun ⟨z, hz⟩ => ?_
    obtain ⟨p | u, rfl⟩ := Quot.exists_rep z
    · rcases (hz : p.1.1 ∈ T ∨ _) with h | h
      · exact (hT h).imp (fun h => Or.inl (Or.inl h)) fun h => Or.inl (Or.inl h)
      · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inl trivial)

end CobordismProgram.MadsenTillmann
