import Canon.ConformalNet.Trivial
import Canon.Lemmas.ConformalNet.Coercions
import Canon.Lemmas.ConformalNet.FusionActions
import Canon.Lemmas.ConformalNet.IntervalMaps

/-!
# Central elements of defects and of fusions of defects

For a defect to the trivial net, central elements stay central along embeddings that reach an
end; in a fusion of defects the two maps commute, so they carry the centre into the centre.

## Main results

* `ConformalNet.BicolouredNet.IsDefect.commute_map_of_hi`,
  `ConformalNet.BicolouredNet.IsDefect.commute_map_of_lo`: centres go to centres.
* `ConformalNet.BicolouredNet.Fusion.commute_left`,
`ConformalNet.BicolouredNet.Fusion.commute_right`: centres
  go to the centre of the fusion.
-/

open VonNeumannAlgebra Set

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

variable {A B C : Net}

/-- An element that commutes with a generating set closed under the adjoint is central. -/
theorem commute_of_isGeneratedBy {M : VonNeumannAlgCat.{0}} {S : Set (M.space →L[ℂ] M.space)}
    (hS : M.alg.IsGeneratedBy S) {w : M.Elements}
    (h : ∀ s ∈ S, s * w.1 = w.1 * s ∧ star s * w.1 = w.1 * star s) (u : M.Elements) :
    Commute w u := by
  have hle : M.alg ≤ ofCommutant {w.1} := by
    refine hS.2 fun s hs => mem_ofCommutant.2 ?_
    rintro v rfl
    obtain ⟨h₁, h₂⟩ := h s hs
    refine ⟨h₁.symm, ?_⟩
    simpa [star_mul] using congrArg star h₂
  exact Subtype.ext ((mem_ofCommutant.1 (hle u.2)) _ rfl).1

/-- An oriented homomorphism keeps commuting elements commuting. -/
theorem IsOrientedHom.commute {M N : VonNeumannAlgCat.{0}} {p : Prop}
    {φ : M.Elements →ₗ[ℂ] N.Elements} (hφ : IsOrientedHom p φ) {x y : M.Elements}
    (h : Commute x y) : Commute (φ x) (φ y) := by
  show _ = _
  by_cases hp : p
  · rw [← hφ.map_mul hp, ← hφ.map_mul hp, h.eq]
  · rw [← hφ.map_mul_rev hp, ← hφ.map_mul_rev hp, h.eq]

/-- The scalars of the trivial net are multiples of the unit. -/
theorem exists_eq_smul_one_scalarAlgebra (x : scalarAlgebra.Elements) : ∃ c : ℂ, x = c • 1 := by
  let f : ℂ →L[ℂ] ℂ := x.1
  refine ⟨f 1, Subtype.ext (ContinuousLinearMap.ext_ring (R₁ := ℂ) (M₁ := ℂ) ?_)⟩
  show f 1 = f 1 • (1 : ℂ)
  rw [smul_eq_mul, mul_one]

namespace BicolouredNet

variable (D : BicolouredNet A B)

/-- Going back along the identity of the coordinate. -/
def flipBack (I : BiInterval) : BiInterval.Emb I.reverse I :=
  ⟨Interval.Emb.id I.toInterval, 1, one_pos, fun _ _ => rfl⟩

/-- The map of the identity of the coordinate is onto. -/
theorem map_flip_surjective (I : BiInterval) : Function.Surjective (D.map I.flip) := fun y =>
  ⟨D.map (flipBack I) y, by
    rw [← D.map_comp, show I.flip.comp (flipBack I) = BiInterval.Emb.id I.reverse from rfl,
      D.map_id]⟩

variable {D}

/-- A central element goes to a central one along an embedding that reaches the black end, for a
defect to the trivial net. -/
theorem IsDefect.commute_map_of_hi {D : BicolouredNet A Net.trivial} (hD : D.IsDefect)
    {I K : BiInterval} (f : BiInterval.Emb I K)
    (hf : (f.toFun ⟨I.hi, I.toInterval.hi_mem⟩ : ℝ) = K.hi) {x : (D.alg I).Elements}
    (hx : ∀ y, Commute x y) (u : (D.alg K).Elements) : Commute (D.map f x) u := by
  obtain ⟨c, d, hc, hcd, hd, hr⟩ := f.toEmb.range_eq_Icc
  have hhi : K.hi ∈ Icc c d := hr ▸ ⟨_, hf⟩
  obtain rfl : d = K.hi := le_antisymm hd hhi.2
  have hmap : ∀ z, (D.map f z).1 * (D.map f x).1 = (D.map f x).1 * (D.map f z).1 ∧
      star (D.map f z).1 * (D.map f x).1 = (D.map f x).1 * star (D.map f z).1 := fun z => by
    refine ⟨congrArg Subtype.val ((D.map_oriented f).commute (hx z)).eq.symm, ?_⟩
    have h := ((D.map_oriented f).commute (hx (star z))).eq.symm
    rw [(D.map_oriented f).map_star] at h
    exact congrArg Subtype.val h
  rcases hc.eq_or_lt with hc | hc
  · refine commute_of_isGeneratedBy (hD.additivity f f ?_) ?_ u
    · rw [union_self, hr, ← hc]
      rfl
    · rintro _ (⟨z, rfl⟩ | ⟨z, rfl⟩) <;> exact hmap z
  · have h0 : c ≤ 0 := by
      obtain ⟨ε, hε, hnear⟩ := f.eq_self_near
      have h : (0 : ℝ) ∈ Icc c K.hi :=
        hr ▸ ⟨⟨0, BiInterval.Emb.zero_mem_carrier I⟩, hnear _ (by simpa using hε)⟩
      exact h.1
    have hc0 : c < 0 := by
      refine h0.lt_of_ne ?_
      rintro rfl
      have hneg := f.apply_neg (x := ⟨I.lo, I.toInterval.lo_mem⟩) I.lo_neg
      have hmem : (f.toFun ⟨I.lo, I.toInterval.lo_mem⟩ : ℝ) ∈ Icc 0 K.hi := hr ▸ ⟨_, rfl⟩
      exact hneg.not_ge hmem.1
    let g := K.initialWhite hc hc0
    have hg : g.toEmb.range = Icc K.lo c :=
      Interval.Emb.range_incl (I := K.toInterval.initial hc) (J := K.toInterval) (le_refl K.lo)
        (hc0.le.trans K.hi_pos.le)
    refine commute_of_isGeneratedBy (hD.additivity_white f g ?_) ?_ u
    · rw [hr, hg, union_comm, Icc_union_Icc_eq_Icc hc.le hcd.le]
      rfl
    · rintro _ (⟨z, rfl⟩ | ⟨z, rfl⟩)
      · exact hmap z
      · have hd : Disjoint (interior f.toEmb.range) (interior g.toEmb.range) := by
          rw [hr, hg, interior_Icc, interior_Icc]
          exact Set.disjoint_left.2 fun _ h h' => lt_asymm h.1 h'.2
        refine ⟨congrArg Subtype.val (hD.locality_white f g hd x z).symm, ?_⟩
        have h := (hD.locality_white f g hd x (star z)).symm
        rw [(D.white_oriented g).map_star] at h
        exact congrArg Subtype.val h

/-- A central element goes to a central one along an embedding that reaches the white end, for a
defect to the trivial net. -/
theorem IsDefect.commute_map_of_lo {D : BicolouredNet A Net.trivial} (hD : D.IsDefect)
    {I K : BiInterval} (f : BiInterval.Emb I K)
    (hf : (f.toFun ⟨I.lo, I.toInterval.lo_mem⟩ : ℝ) = K.lo) {x : (D.alg I).Elements}
    (hx : ∀ y, Commute x y) (u : (D.alg K).Elements) : Commute (D.map f x) u := by
  obtain ⟨c, d, hc, hcd, hd, hr⟩ := f.toEmb.range_eq_Icc
  have hlo : K.lo ∈ Icc c d := hr ▸ ⟨_, hf⟩
  obtain rfl : c = K.lo := le_antisymm hlo.1 hc
  have hmap : ∀ z, (D.map f z).1 * (D.map f x).1 = (D.map f x).1 * (D.map f z).1 ∧
      star (D.map f z).1 * (D.map f x).1 = (D.map f x).1 * star (D.map f z).1 := fun z => by
    refine ⟨congrArg Subtype.val ((D.map_oriented f).commute (hx z)).eq.symm, ?_⟩
    have h := ((D.map_oriented f).commute (hx (star z))).eq.symm
    rw [(D.map_oriented f).map_star] at h
    exact congrArg Subtype.val h
  rcases hd.eq_or_lt with hd | hd
  · refine commute_of_isGeneratedBy (hD.additivity f f ?_) ?_ u
    · rw [union_self, hr, hd]
      rfl
    · rintro _ (⟨z, rfl⟩ | ⟨z, rfl⟩) <;> exact hmap z
  · have hd0 : 0 < d := by
      have hpos := f.apply_pos (x := ⟨I.hi, I.toInterval.hi_mem⟩) I.hi_pos
      have hmem : (f.toFun ⟨I.hi, I.toInterval.hi_mem⟩ : ℝ) ∈ Icc K.lo d := hr ▸ ⟨_, rfl⟩
      exact hpos.trans_le hmem.2
    let g := K.finalBlack hd0 hd
    have hg : g.toEmb.range = Icc d K.hi :=
      Interval.Emb.range_incl (I := K.toInterval.final hd) (J := K.toInterval)
        (K.lo_neg.le.trans hd0.le) (le_refl K.hi)
    refine commute_of_isGeneratedBy (hD.additivity_black f g ?_) ?_ u
    · rw [hr, hg, Icc_union_Icc_eq_Icc hcd.le hd.le]
      rfl
    · rintro _ (⟨z, rfl⟩ | ⟨z, rfl⟩)
      · exact hmap z
      · obtain ⟨k, hk⟩ : ∃ k : ℂ, z = k • 1 := exists_eq_smul_one_scalarAlgebra z
        have hb : (D.black g z).1 = k • (1 : (D.alg K).space →L[ℂ] (D.alg K).space) := by
          rw [hk, map_smul, (D.black_oriented g).map_one]
          rfl
        show (D.black g z).1 * (D.map f x).1 = (D.map f x).1 * (D.black g z).1 ∧
          star (D.black g z).1 * (D.map f x).1 = (D.map f x).1 * star (D.black g z).1
        rw [hb]
        refine ⟨?_, ?_⟩ <;> simp

variable {E : BicolouredNet B C} {F : BicolouredNet A C} (φ : Fusion D E F)

/-- In a fusion of defects the two maps commute on the upper half. -/
theorem Fusion.commute_left_right_standard
    (x : (D.alg BiInterval.standard.leftPart).Elements)
    (y : (E.alg BiInterval.standard.rightPart).Elements) :
    Commute (φ.left BiInterval.standard x) (φ.right BiInterval.standard y) := by
  obtain ⟨H, K, -, -, G, π, hπ, -, hl, hr⟩ := φ.realised
  refine hπ ?_
  rw [map_mul, map_mul]
  exact (G.commute_actsOn (Sector.upper_comp_mem_boundedVectors G x) (hl x) (hr y)).eq

/-- A left continuation of the identity of the coordinate. -/
theorem isLeftContinuation_flip (I : BiInterval) :
    BiInterval.IsLeftContinuation I.flip I.leftPart.flip :=
  fun _ => ⟨fun _ => rfl, fun _ h _ => h.symm⟩

/-- A right continuation of the identity of the coordinate. -/
theorem isRightContinuation_flip (I : BiInterval) :
    BiInterval.IsRightContinuation I.flip I.rightPart.flip :=
  fun _ => ⟨fun _ => rfl, fun _ h _ => h.symm⟩

/-- A central element of the first defect goes into the centre of a fusion in which the two maps
commute. -/
theorem Fusion.commute_left {I : BiInterval}
    (hcomm : ∀ x y, Commute (φ.left I x) (φ.right I y)) {x : (D.alg I.leftPart).Elements}
    (hx : ∀ y, Commute x y) (u : (F.alg I).Elements) : Commute (φ.left I x) u := by
  refine commute_of_isGeneratedBy (φ.generate I) ?_ u
  rintro _ (⟨z, rfl⟩ | ⟨z, rfl⟩)
  · refine ⟨congrArg Subtype.val ((hx z).map (φ.left I).toStarAlgHom).eq.symm, ?_⟩
    have h := ((hx (star z)).map (φ.left I).toStarAlgHom).eq.symm
    rw [map_star] at h
    exact congrArg Subtype.val h
  · refine ⟨congrArg Subtype.val (hcomm x z).eq.symm, ?_⟩
    have h : φ.right I (star z) * φ.left I x = φ.left I x * φ.right I (star z) :=
      (hcomm x (star z)).eq.symm
    rw [map_star] at h
    exact congrArg Subtype.val h

/-- A central element of the second defect goes into the centre of a fusion in which the two maps
commute. -/
theorem Fusion.commute_right {I : BiInterval}
    (hcomm : ∀ x y, Commute (φ.left I x) (φ.right I y)) {y : (E.alg I.rightPart).Elements}
    (hy : ∀ z, Commute y z) (u : (F.alg I).Elements) : Commute (φ.right I y) u := by
  refine commute_of_isGeneratedBy (φ.generate I) ?_ u
  rintro _ (⟨z, rfl⟩ | ⟨z, rfl⟩)
  · refine ⟨congrArg Subtype.val (hcomm z y).eq, ?_⟩
    have h : φ.left I (star z) * φ.right I y = φ.right I y * φ.left I (star z) :=
      (hcomm (star z) y).eq
    rw [map_star] at h
    exact congrArg Subtype.val h
  · refine ⟨congrArg Subtype.val ((hy z).map (φ.right I).toStarAlgHom).eq.symm, ?_⟩
    have h := ((hy (star z)).map (φ.right I).toStarAlgHom).eq.symm
    rw [map_star] at h
    exact congrArg Subtype.val h

end BicolouredNet

end ConformalNet
