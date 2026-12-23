/-
Lemmas only: one more pair of basepoints adds one copy of all groups.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.Finger.Proofs.FingerCounts
import Canon.Lemmas.ComparisonTheorems.HatHomology.Finger.Proofs.TwoCopies
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.FilteredMaps
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.SamePaths

/-!
# The groups of a finger model

A graded part of a nice diagram gives one of a finger model over it: with the upper new point a
generator keeps its gradings, with the lower one both fall by one.  For the continued system the
signed complex near the complex structures is two copies of that of the smaller diagram.  So every
group of the part is the sum of the group of the smaller diagram and the one shifted by one in both
gradings, for generic paths.

## Main results

* `ComparisonTheorems.HatHomology.GradedPart.finger`: the graded part.
* `ComparisonTheorems.HatHomology.exists_system_finger_groups`: the groups.
-/

open Set Filter Function Manifold3 HeegaardFloer FloerAnalysis FloerAnalysis.BP
  FloerAnalysis.BP.PairData
open FarFloer.Based (NearlySymmetricData Systems IsHatClass hatSigned hatSigned_single_apply)
open FarFloer.Signs (toBasedDiagram toBasedData)
open scoped Topology Manifold ContDiff ENNReal

noncomputable section

namespace ComparisonTheorems.HatHomology

variable {D : PointedDiagram} {P : PairData D} {H V L : Set D.Surface} {j : Fin D.k}
  {x₀ y₀ zn q : D.Surface} {z : Finset D.Surface}

open Classical in
/-- **The graded part of a finger model**: the upper new point keeps the gradings, the lower one
lowers both by one. -/
def GradedPart.finger (N : GradedPart (toBasedDiagram D) z) (h : P.IsFingerModel H V L j x₀ y₀)
    (hz : P.IsFingerMarking H V L z zn q) (hd2 : 2 ≤ D.d) :
    GradedPart (toBasedDiagram P.addPair) (insert zn z) where
  gens := {g | (P.generatorEquiv.symm g).1 ∈ N.gens}
  maslov g := N.maslov (P.generatorEquiv.symm g).1 +
    (height x₀ ((P.generatorEquiv.symm g).2 : D.Surface) - 1)
  alexander g := N.alexander (P.generatorEquiv.symm g).1 +
    (height x₀ ((P.generatorEquiv.symm g).2 : D.Surface) - 1)
  mem_of_class {x y} φ hx := by
    obtain ⟨⟨t, u⟩, rfl⟩ := P.generatorEquiv.surjective x
    obtain ⟨⟨t', v⟩, rfl⟩ := P.generatorEquiv.surjective y
    obtain ⟨f, hf⟩ := exists_isDomain φ
    obtain ⟨μ, hμ, -⟩ := (hasIndexFormula P.addPair _ _ φ).1
    obtain ⟨ψ, -⟩ := h.exists_smaller_multiplicities hd2 (hasIndexFormula P.addPair) hf hμ
    simp only [mem_ofPred_eq, Equiv.symm_apply_apply] at hx ⊢
    exact N.mem_of_class ψ hx
  sub_eq {x y φ μ f} hx hμ hf := by
    obtain ⟨⟨t, u⟩, rfl⟩ := P.generatorEquiv.surjective x
    obtain ⟨⟨t', v⟩, rfl⟩ := P.generatorEquiv.surjective y
    obtain ⟨ψ, g, ν, m, hψ, hν, hgc, hgu, hgw, heq, hμeq⟩ :=
      h.exists_smaller_multiplicities hd2 (hasIndexFormula P.addPair) hf hμ
    simp only [mem_ofPred_eq, Equiv.symm_apply_apply] at hx ⊢
    obtain ⟨h1, h2⟩ := N.sub_eq hx hν hψ
    have hsum : ∑ i, f ((Fin.cons P.p D.w : Fin (D.k + 1) → D.Surface) i) =
        f P.p + ∑ i, g (D.w i) := by
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hgw]
    have hznz : zn ∉ z := fun hm => (hz.others zn hm).1 hz.new_mem
    have hznV : zn ∉ V := fun hm => disjoint_left.1 h.disjoint hz.new_mem hm
    have hzn : f zn = f P.p + m + (height x₀ u - height x₀ v) := by
      rw [heq zn hz.new_off, (h.apply_half u.2 hgc hz.new_mem).trans hgu]
      simp [fingerDomain, hz.new_mem, hznV, hz.new_notMem]
      ring
    have hr : ∀ r ∈ z, f r = g r - if r = q then m else 0 := fun r hr => by
      obtain ⟨hrH, hrL, hrV⟩ := hz.others r hr
      rw [heq r (hz.off r hr)]
      by_cases hrq : r = q
      · subst hrq
        simp [fingerDomain, hrH, hrL, hz.q_mem.2]
        ring
      · simp [fingerDomain, hrH, hrL, hrV hrq, hrq]
    have hmarks : ∑ r ∈ insert zn z, f r =
        f P.p + (height x₀ u - height x₀ v) + ∑ r ∈ z, g r := by
      rw [Finset.sum_insert hznz, hzn, Finset.sum_congr rfl hr, Finset.sum_sub_distrib,
        Finset.sum_ite_eq' z q, if_pos hz.q_mem.1]
      ring
    rw [hsum, hmarks]
    exact ⟨by linarith, by linarith⟩

/-- The marks of a finger model and of the smaller diagram are off the circles. -/
theorem notMem_circles_of_marking (hz : P.IsFingerMarking H V L z zn q) [DecidableEq D.Surface] :
    (∀ p ∈ z, p ∉ (⋃ i, range (D.lower i)) ∪ ⋃ j, range (D.upper j)) ∧
      ∀ p ∈ insert zn z, p ∉ (⋃ i, range (P.addPair.lower i)) ∪
        ⋃ j, range (P.addPair.upper j) := by
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · simpa [offCurves, curveUnion] using P.offCurves_subset (hz.off p hp)
  · rcases Finset.mem_insert.1 hp with rfl | hp
    · simpa [offCurves, curveUnion] using hz.new_off
    · simpa [offCurves, curveUnion] using hz.off p hp

/-- The homology of a part with degrees moved by a constant. -/
theorem nonempty_partHomology_equiv_add {X : Type*} (d : (X →₀ ℤ) →ₗ[ℤ] (X →₀ ℤ)) {T T' : Set X}
    (hT : T = T') {M M' : X → ℤ} {c : ℤ} (hM : ∀ x, M x = M' x + c) (n : ℤ) :
    Nonempty (partHomology d T M n ≃+ partHomology d T' M' (n - c)) := by
  subst hT
  have h : ∀ n, {x : ↥T | M x = n} = {x : ↥T | M' x = n - c} := fun n => by
    ext x
    simp only [mem_ofPred_eq, hM]
    omega
  have h' := h (n + 1)
  rw [add_sub_right_comm] at h'
  unfold partHomology
  rw [h, h']
  exact ⟨AddEquiv.refl _⟩

open Classical in
/-- **Two copies** at a pair of paths with the counts of a finger model. -/
theorem nonempty_group_finger_equiv (N : GradedPart (toBasedDiagram D) z)
    (h : P.IsFingerModel H V L j x₀ y₀) (hz : P.IsFingerMarking H V L z zn q) (hd2 : 2 ≤ D.d)
    {A : AnalyticData D} {A' : AnalyticData P.addPair} {o : Systems (toBasedData A)}
    {o' : Systems (toBasedData A')} {C : D.Generator → D.Generator → ℤ}
    {ε : ↥(range P.a ∩ range P.b) → ℤˣ} {σ : ↥(range P.a ∩ range P.b) → D.Generator → ℤˣ}
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {J' : EndomorphismPath 𝓘(ℝ, Fin P.addPair.d → ℂ)
      (SymmetricProductSpace P.addPair.Surface P.addPair.d)}
    (hJ : A.IsPath J) (hJ' : A'.IsPath J')
    (hC : ∀ t t', o.signedCount J t t' (IsHatClass (toBasedDiagram D) t t') = C t t')
    (hC' : ∀ t t' u v, o'.signedCount J' (P.generatorEquiv (t, u)) (P.generatorEquiv (t', v))
        (IsHatClass (toBasedDiagram P.addPair) (P.generatorEquiv (t, u))
          (P.generatorEquiv (t', v))) =
      if u = v then ε u * (σ u t * σ u t' : ℤˣ) * C t t' else 0) (U : Set ℤ) (m : ℤ) :
    Nonempty ((N.finger h hz hd2).group o' J' U m ≃+
      N.group o J U m × N.group o J ((· - 1) ⁻¹' U) (m + 1)) := by
  set N' := N.finger h hz hd2
  let pt : Bool → ↥(range P.a ∩ range P.b) := fun i => if i then ⟨x₀, h.mem_inter.1⟩ else
    ⟨y₀, h.mem_inter.2⟩
  let ι : Bool → ↥(univ : Set D.Generator) → ↥(univ : Set P.addPair.Generator) := fun i x =>
    ⟨P.generatorEquiv (x.1, pt i), mem_univ _⟩
  have hpt : ∀ i, pt i ≠ pt !i := fun i e => h.ne (by
    cases i
    exacts [(congrArg Subtype.val e).symm, congrArg Subtype.val e])
  have hcov : ∀ y, ∃ i x, ι i x = y := fun ⟨y, _⟩ => by
    obtain ⟨⟨t, u⟩, rfl⟩ := P.generatorEquiv.surjective y
    rcases h.range_inter.le u.2 with e | e
    · exact ⟨true, ⟨t, mem_univ _⟩, Subtype.ext
        (congrArg (fun u => P.generatorEquiv (t, u)) (Subtype.ext e.symm))⟩
    · exact ⟨false, ⟨t, mem_univ _⟩, Subtype.ext
        (congrArg (fun u => P.generatorEquiv (t, u)) (Subtype.ext e.symm))⟩
  have hinj : ∀ i, Injective (ι i) := fun i x y e => Subtype.ext
    (congrArg Prod.fst (P.generatorEquiv.injective (congrArg Subtype.val e)))
  obtain ⟨hoff, hoff'⟩ := notMem_circles_of_marking hz
  have hN := N.isFilteredMap_hatSigned hoff o hJ
  have hN' := N'.isFilteredMap_hatSigned hoff' o' hJ'
  have key := nonempty_partHomology_prod_equiv (d := hatSigned o J) (d' := hatSigned o' J')
    (ι := ι) (T := N'.levels U) (M := fun x => N'.maslov x.1) hinj
    (fun x y e => hpt true
      (congrArg Prod.snd (P.generatorEquiv.injective (congrArg Subtype.val e)))) hcov
    (fun i x => σ (pt i) x.1 * if ε (pt i) = 1 then 1 else (N.maslov x.1).negOnePow)
    (fun i x y hx hy => by
      have hxy := hN x y
      rw [hatSigned_single_apply] at hxy ⊢
      rw [hatSigned_single_apply]
      refine ((hC' _ _ _ _).trans (if_pos rfl)).trans ?_
      rw [hC] at hxy ⊢
      by_cases h0 : C x.1 y.1 = 0
      · rw [h0, mul_zero, mul_zero]
      have hm : N.maslov y.1 = N.maslov x.1 - 1 := ((hxy h0).2 (by
        have := hx.1
        simpa only [N', GradedPart.finger, ι, mem_ofPred_eq, Equiv.symm_apply_apply] using this)).1
      rcases Int.units_eq_one_or (ε (pt i)) with e | e
      · simp [e]
      · rw [e, hm, Int.negOnePow_sub, Int.negOnePow_one]
        simp only [show (-1 : ℤˣ) ≠ 1 by decide, if_false, Units.val_mul, Units.val_neg,
          Units.val_one]
        linear_combination (σ (pt i) x.1 * σ (pt i) y.1 * C x.1 y.1 : ℤ) *
          Int.isUnit_mul_self (N.maslov x.1).negOnePow.isUnit)
    (fun i x y => by
      rw [hatSigned_single_apply]
      exact (hC' _ _ _ _).trans (if_neg (hpt i)))
    (fun x hx y _ hxy => ((hN' x y hxy).2 hx.1).1) m
  obtain ⟨e⟩ := key
  obtain ⟨e₁⟩ := nonempty_partHomology_equiv_add (hatSigned o J) (T := ι true ⁻¹' N'.levels U)
    (T' := N.levels U) (M := (fun x => N'.maslov x.1) ∘ ι true) (M' := fun x => N.maslov x.1)
    (c := 0) (by
      ext x
      simp [GradedPart.levels, N', GradedPart.finger, ι, pt, h.height_eq.1])
    (fun x => by simp [N', GradedPart.finger, ι, pt, h.height_eq.1]) m
  obtain ⟨e₂⟩ := nonempty_partHomology_equiv_add (hatSigned o J) (T := ι false ⁻¹' N'.levels U)
    (T' := N.levels ((· - 1) ⁻¹' U)) (M := (fun x => N'.maslov x.1) ∘ ι false)
    (M' := fun x => N.maslov x.1) (c := -1) (by
      ext x
      simp [GradedPart.levels, N', GradedPart.finger, ι, pt, h.height_eq.2, sub_eq_add_neg])
    (fun x => by simp [N', GradedPart.finger, ι, pt, h.height_eq.2]) m
  rw [sub_zero] at e₁
  rw [sub_neg_eq_add] at e₂
  exact ⟨e.trans (AddEquiv.prodCongr e₁ e₂)⟩

/-- Data of the based diagram are data of the pointed one. -/
@[reducible] def ofBasedData (A : FarFloer.Based.AnalyticData (toBasedDiagram D)) :
    AnalyticData D where
  marked := A.marked
  nearDiagonal := A.nearDiagonal
  metric := A.metric
  isData := A.isData
  meetsEveryRegion := A.meetsEveryRegion
  disjoint_closure := A.disjoint_closure
  w_mem := A.w_mem

open Classical in
/-- **One more pair of basepoints.**  Every system of a nice diagram is continued by one of a finger
model over it such that, for generic paths, every group of a graded part of the finger model is the
sum of the group of the smaller diagram and the one shifted by one in both gradings. -/
theorem exists_system_finger_groups (h : P.IsFingerModel H V L j x₀ y₀)
    (hz : P.IsFingerMarking H V L z zn q) (hd2 : 2 ≤ D.d) (hnice : IsNiceForW D)
    (hnice' : IsNiceForW P.addPair) (hadm : D.IsAdmissible) (hadm' : P.addPair.IsAdmissible)
    (hbigon : ∀ t : D.Generator, ∀ E ∈ ({H, V} : Set (Set D.Surface)),
      IsPolygonDomain (range ∘ P.addPair.lower) (range ∘ P.addPair.upper) 1
        (appendPoint ((t : SymmetricProductSpace D.Surface D.d), x₀))
        (appendPoint ((t : SymmetricProductSpace D.Surface D.d), y₀)) (E.indicator 1))
    (hcross : FarFloer.Signs.HasStraightCrossings (range P.a) (range P.b))
    (hopp : HasOppositeBigons P H V ⟨x₀, h.mem_inter.1⟩ ⟨y₀, h.mem_inter.2⟩)
    {A : FarFloer.Based.AnalyticData (toBasedDiagram D)}
    (A' : FarFloer.Based.AnalyticData (toBasedDiagram P.addPair)) (o : Systems A) :
    ∃ o' : Systems A', ∀ N : GradedPart (toBasedDiagram D) z,
      A'.HoldsForGenericPath fun J' => A.HoldsForGenericPath fun J =>
        ∀ U : Set ℤ, U.OrdConnected → ∀ m,
          Nonempty ((N.finger h hz hd2).group o' J' U m ≃+
            N.group o J U m × N.group o J ((· - 1) ⁻¹' U) (m + 1)) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hp := Orientation.two_lt_four
  have hp' := Orientation.four_ne_top
  obtain ⟨hoff, hoff'⟩ := notMem_circles_of_marking hz
  obtain ⟨o', hcont, hop⟩ := exists_system_finger h hd2
    (FarFloer.Signs.hasAppendedSigns_of_straight h hcross _) hopp (A := ofBasedData A)
    (ofBasedData A') o
  obtain ⟨C, ε, σ, hC, hC'⟩ :=
    exists_signs_signedCount h hd2 hnice hnice' hadm' hbigon hcont hop
  obtain ⟨W, hW, hWC⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hC
  obtain ⟨W', hW', hWC'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hC'
  obtain ⟨J₀, hJ₀W, hJ₀, hr₀⟩ := A.toNearlySymmetricData.exists_generic_near_complexStructure
    (A.holdsForGenericPath_isHatRegular hp hp') hW
  obtain ⟨J₀', hJ₀W', hJ₀', hr₀'⟩ := A'.toNearlySymmetricData.exists_generic_near_complexStructure
    (A'.holdsForGenericPath_isHatRegular hp hp') hW'
  refine ⟨o', fun N => ?_⟩
  refine NearlySymmetricData.HoldsForGenericPath.mono
    (NearlySymmetricData.HoldsForGenericPath.and_isPath
      (A'.holdsForGenericPath_isHatRegular hp hp')) fun J' ⟨hr', hJ'⟩ => ?_
  refine NearlySymmetricData.HoldsForGenericPath.mono
    (NearlySymmetricData.HoldsForGenericPath.and_isPath
      (A.holdsForGenericPath_isHatRegular hp hp')) fun J ⟨hr, hJ⟩ U hU m => ?_
  have hU' : ((· - 1) ⁻¹' U : Set ℤ).OrdConnected :=
    hU.preimage_mono fun a b hab => sub_le_sub_right hab 1
  have e₁ := (N.finger h hz hd2).haveSameGroups_of_isHatRegular hoff' hadm' hp hp' o' hJ' hJ₀' hr'
    hr₀' U hU m
  have e₂ := nonempty_group_finger_equiv N h hz hd2 hJ₀ hJ₀' (hWC ⟨hJ₀W, hJ₀⟩)
    (hWC' ⟨hJ₀W', hJ₀'⟩) U m
  have e₃ := fun U hU m => N.haveSameGroups_of_isHatRegular hoff hadm hp hp' o hJ₀ hJ hr₀ hr U hU m
  exact ⟨e₁.some.toAddEquiv.trans (e₂.some.trans (AddEquiv.prodCongr (e₃ U hU m).some.toAddEquiv
    (e₃ _ hU' (m + 1)).some.toAddEquiv))⟩

end ComparisonTheorems.HatHomology

end
