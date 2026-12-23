/-
The marked value of a knot joined to a link on the other side of a plane.
-/
import Canon.Bridge.Proofs.ChordDiagram.Unframed
import Canon.Kontsevich.LoopExpansion.Proofs.NullType.CoreScalar
import Canon.Kontsevich.LoopExpansion.Proofs.NullType.KeptValue
import Canon.Kontsevich.LoopExpansion.Proofs.NullType.RelativeOneSite
import Canon.Kontsevich.LoopExpansion.Proofs.NullType.SlideValue
import Canon.Kontsevich.LoopExpansion.Proofs.NullType.SplitValue
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.SplitUnion.Links
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.IotaValue
import Canon.Other.Proofs.Lemmas.Knot.SplitUnion.Basic

/-!
# The marked value of a split link

A shear of the height puts two framed links on the two sides of a plane at disjoint heights and
makes them Morse. So with the knot among them marked, the values of `ι_n` with one circle kept are
those of the modified integral of the knot, moved up by `n` for each other component, times the
term of degree zero of the class `[ι_n Ž]` of the other components.

## Main results

* `SkeinStructure.NullType.exists_isHeightUnion_stage`: the shear.
* `SkeinStructure.NullType.isMarkedValue_join`: the value.
* `SkeinStructure.NullType.exists_isMarkedValue_keptMap_join`: its part of one degree.
-/

noncomputable section

open Jacobi Canon Canon.FiniteType Canon.FiniteType.LMO Canon.Kontsevich
open Function

namespace SkeinStructure.NullType

/-- An ambient isotopy carries a framed link to its stage, the numbering kept. -/
theorem isIsotopicVia_stage (F : SpatialFramedLink) (ψ : AmbientIsotopy) :
    F.IsIsotopicVia (F.stage ψ 1) (Equiv.refl (Fin F.numComponents)) :=
  ⟨ψ, fun _ => .id, fun _ _ => rfl, fun i => ((F.stage ψ 1).isFraming i).homotopic_refl⟩

/-- **Two sides of a plane become two levels of heights.**  Some ambient isotopy makes two framed
links on the two sides of a plane Morse, the first above the second. -/
theorem exists_isHeightUnion_stage {A B : SpatialFramedLink} (h : A.IsApart B)
    (hA : ∀ i t, A.curve i t 0 < 0) (hB : ∀ j t, 0 < B.curve j t 0) :
    ∃ (ψ : AmbientIsotopy) (h' : (A.stage ψ 1).IsApart (B.stage ψ 1)),
      (A.stage ψ 1).toLink.IsMorse ∧ (B.stage ψ 1).toLink.IsMorse ∧
      IsHeightUnion finSumFinEquiv (A.stage ψ 1).curve (B.stage ψ 1).curve
        ((A.stage ψ 1).join (B.stage ψ 1) h').curve ∧
      (A.join B h).IsIsotopicVia ((A.stage ψ 1).join (B.stage ψ 1) h')
        (Equiv.refl (Fin (A.numComponents + B.numComponents))) := by
  obtain ⟨R, hR⟩ := (A.join B h).exists_norm_curve_le
  obtain ⟨δ, hδ, hle⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ j t, δ ≤ B.curve j t 0 := by
    have hK : IsCompact (⋃ j, Set.range (B.curve j)) := isCompact_iUnion fun j =>
      Function.Periodic.compact_of_continuous (B.periodic j) one_ne_zero (B.smooth j).continuous
    obtain ⟨δ, hδ, hle⟩ := hK.exists_forall_le'
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.continuousOn (a := 0) fun x hx => by
        obtain ⟨j, t, rfl⟩ := Set.mem_iUnion.1 hx
        exact hB j t
    exact ⟨δ, hδ, fun j t => hle _ (Set.mem_iUnion.2 ⟨j, t, rfl⟩)⟩
  set M := (4 * |R| + 1) / δ with hM
  obtain ⟨⟨u, v⟩, ⟨hu, hv⟩, hMorse⟩ := HeightShear.exists_mem_isMorse_shearLink
    (A.join B h).toLink ((isOpen_Iio (a := -M)).prod (isOpen_Ioo (a := (-1 : ℝ)) (b := 1)))
    ⟨(-M - 1, 0), by simp, by simp⟩
  have h1 : ((1 : ℝ) • ((u, v) : ℝ × ℝ)) = (u, v) := one_smul ℝ _
  have hl : ∀ i, (A.join B h).curve (Fin.castAdd B.numComponents i) = A.curve i :=
    fun i => Fin.append_left ..
  have hr : ∀ j, (A.join B h).curve (Fin.natAdd A.numComponents j) = B.curve j :=
    fun j => Fin.append_right ..
  refine ⟨HeightShear.isotopy (u, v), fun i j s t e => h i j s t
    ((HeightShear.isotopy (u, v)).injective_at 1 e), fun i => ?_, fun j => ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro s
    have e : height ∘ (HeightShear.shearLink (A.join B h).toLink (u, v)).curve
        (Fin.castAdd B.numComponents i) =
        height ∘ (A.stage (HeightShear.isotopy (u, v)) 1).curve i := funext fun r => by
      simp only [comp_apply, HeightShear.shearLink, SpatialFramedLink.stage, HeightShear.isotopy,
        h1]
      exact congrArg (fun γ : ℝ → _ => height (HeightShear.shear (u, v) (γ r))) (hl i)
    exact e ▸ hMorse (Fin.castAdd B.numComponents i) s
  · intro s
    have e : height ∘ (HeightShear.shearLink (A.join B h).toLink (u, v)).curve
        (Fin.natAdd A.numComponents j) =
        height ∘ (B.stage (HeightShear.isotopy (u, v)) 1).curve j := funext fun r => by
      simp only [comp_apply, HeightShear.shearLink, SpatialFramedLink.stage, HeightShear.isotopy,
        h1]
      exact congrArg (fun γ : ℝ → _ => height (HeightShear.shear (u, v) (γ r))) (hr j)
    exact e ▸ hMorse (Fin.natAdd A.numComponents j) s
  · exact fun i => SpatialFramedLink.join_curve_left _ i
  · exact fun j => SpatialFramedLink.join_curve_right _ j
  · rintro ⟨i, s⟩ ⟨j, t⟩
    have hb : ∀ (x : EuclideanSpace ℝ (Fin 3)) (l : Fin 3), ‖x‖ ≤ R → -|R| ≤ x l ∧ x l ≤ |R| :=
      fun x l hx => abs_le.1 (le_trans (by simpa using PiLp.norm_apply_le (p := 2) x l)
        (hx.trans (le_abs_self R)))
    have hbA : ‖A.curve i s‖ ≤ R := congrFun (hl i) s ▸ hR (Fin.castAdd B.numComponents i) s
    have hbB : ‖B.curve j t‖ ≤ R := congrFun (hr j) t ▸ hR (Fin.natAdd A.numComponents j) t
    have a1 := hb _ 1 hbA
    have a2 := hb _ 2 hbA
    have b1 := hb _ 1 hbB
    have b2 := hb _ 2 hbB
    have hgap : δ * M < -u * (B.curve j t 0 - A.curve i s 0) := by
      nlinarith [hle j t, hA i s, Set.mem_Iio.1 hu, (by positivity : (0 : ℝ) < M)]
    rw [hM, mul_div_cancel₀ _ hδ.ne'] at hgap
    obtain ⟨hv1, hv2⟩ := hv
    have hv' : v * (B.curve j t 1 - A.curve i s 1) ≤ 2 * |R| := by
      rcases le_total 0 (B.curve j t 1 - A.curve i s 1) with h0 | h0
      · nlinarith [mul_le_mul_of_nonneg_right hv2.le h0]
      · nlinarith [mul_le_mul_of_nonpos_right hv1.le h0]
    simp only [heightAt, SpatialFramedLink.stage, HeightShear.isotopy, h1, height,
      HeightShear.shear_apply, Matrix.cons_val, Fin.isValue, PiLp.toLp_apply]
    nlinarith
  · refine ⟨HeightShear.isotopy (u, v), fun _ => .id, fun k t => ?_, fun k => ?_⟩
    · induction k using Fin.addCases with
      | left i =>
        simp only [SpatialFramedLink.join, CircleReparam.id]
        erw [Fin.append_left, Fin.append_left]
        rfl
      | right j =>
        simp only [SpatialFramedLink.join, CircleReparam.id]
        erw [Fin.append_right, Fin.append_right]
        rfl
    · induction k using Fin.addCases with
      | left i =>
        simp only [SpatialFramedLink.join, CircleReparam.id]
        erw [Fin.append_left, Fin.append_left, Fin.append_left, Fin.append_left]
        exact ((A.stage (HeightShear.isotopy (u, v)) 1).isFraming i).homotopic_refl
      | right j =>
        simp only [SpatialFramedLink.join, CircleReparam.id]
        erw [Fin.append_right, Fin.append_right, Fin.append_right, Fin.append_right]
        exact ((B.stage (HeightShear.isotopy (u, v)) 1).isFraming j).homotopic_refl

section Rename

variable {R : Type*} [CommRing R] {a b c a' b' c' : ℕ}

/-- Renaming the circles of a union renames those of its parts. -/
theorem mapCircles_union (π : Fin c ≃ Fin c') (α : Fin a ≃ Fin a') (β : Fin b ≃ Fin b')
    {e : Fin a ⊕ Fin b ≃ Fin c} {e' : Fin a' ⊕ Fin b' ≃ Fin c'}
    (he : ∀ z, e' (z.map α β) = π (e z)) {i j d : ℕ} (hij : i + j = d)
    (X : FramedChordSpace R (Skeleton.circles a) i)
    (Y : FramedChordSpace R (Skeleton.circles b) j) :
    FramedChordSpace.mapCircles π (FramedChordSpace.union e hij X Y) =
      FramedChordSpace.union e' hij (FramedChordSpace.mapCircles α X)
        (FramedChordSpace.mapCircles β Y) := by
  induction X using FramedChordSpace.induction_on with
  | zero => simp
  | add X X' hX hX' => simp only [map_add, LinearMap.add_apply, hX, hX']
  | smul r X hX => simp only [map_smul, LinearMap.smul_apply, hX]
  | diagram D =>
  induction Y using FramedChordSpace.induction_on with
  | zero => simp
  | add Y Y' hY hY' => simp only [map_add, hY, hY']
  | smul r Y hY => simp only [map_smul, hY]
  | diagram E =>
  obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
  obtain ⟨v, rfl⟩ := ChordDiagram.mk_surjective E
  rw [FramedChordSpace.mapCircles_ofDiagram, FramedChordSpace.mapCircles_ofDiagram,
    FramedChordSpace.union_ofDiagram, FramedChordSpace.union_ofDiagram,
    ChordDiagram.mapCircles_mk, ChordDiagram.mapCircles_mk, ChordDiagram.unionClass_mk,
    ChordDiagram.unionClass_mk,
    FramedChordSpace.mapCircles_classOf π (by simpa using hij)
      (ChordWord.count_unionWord w.count_eq_two v.count_eq_two)]
  refine congrArg _ (funext (ChordWord.forall_component e' (fun s => ?_) fun s => ?_))
  · have hs : π.symm (e' (.inl s)) = e (.inl (α.symm s)) :=
      π.symm_apply_eq.2 (by rw [← he, Sum.map_inl, α.apply_symm_apply])
    simp [ChordWord.unionWord, circlesCongr, hs]
  · have hs : π.symm (e' (.inr s)) = e (.inr (β.symm s)) :=
      π.symm_apply_eq.2 (by rw [← he, Sum.map_inr, β.apply_symm_apply])
    simp [ChordWord.unionWord, circlesCongr, hs]

/-- Renaming the circles of a union of series renames those of its parts. -/
theorem mapCircles_unionSeries (π : Fin c ≃ Fin c') (α : Fin a ≃ Fin a') (β : Fin b ≃ Fin b')
    {e : Fin a ⊕ Fin b ≃ Fin c} {e' : Fin a' ⊕ Fin b' ≃ Fin c'}
    (he : ∀ z, e' (z.map α β) = π (e z)) (X : ∀ d, FramedChordSpace R (Skeleton.circles a) d)
    (Y : ∀ d, FramedChordSpace R (Skeleton.circles b) d) (d : ℕ) :
    FramedChordSpace.mapCircles π (FramedChordSpace.unionSeries e X Y d) =
      FramedChordSpace.unionSeries e' (fun i => FramedChordSpace.mapCircles α (X i))
        (fun j => FramedChordSpace.mapCircles β (Y j)) d := by
  simp only [FramedChordSpace.unionSeries, map_sum, mapCircles_union π α β he]

end Rename

/-- **The marked value of a split link.**  With the knot `B` marked, beside `k + 1` components on
the other side of a plane, only the value of `B` is seen, times a number. -/
theorem isMarkedValue_join {k n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (G : TangleSpace ℂ (fun _ : Unit => SiteKind.circle) →ₗ[ℂ] M) {A B B' : SpatialFramedLink}
    (h : A.IsApart B) (hA : ∀ i t, A.curve i t 0 < 0) (hB : ∀ j t, 0 < B.curve j t 0)
    (a : Fin (k + 1) ≃ Fin A.numComponents) (b : Fin 1 ≃ Fin B.numComponents)
    {w : TruncatedTrivalentAlgebra ℂ n} (hw : IsIotaValue n A w)
    {e : Fin B.numComponents ≃ Fin B'.numComponents} (he : B.IsIsotopicVia B' e)
    {J : ∀ d, FramedChordSpace ℂ (Skeleton.circles B'.numComponents) d}
    (hJ : B'.IsModifiedKontsevichIntegral J) :
    IsMarkedValue (k := k) (seriesValue (G ∘ₗ relativeIota ℂ
        (fun _ : Fin (k + 1 + 1) => SiteKind.circle) 1 (-(2 * n : ℂ)) n fun _ => Or.inr rfl))
      (A.join B h) (Fin.natAdd A.numComponents (b 0))
      fun q => if n * (k + 1) ≤ q then
        trivalentWeight ℂ (TruncatedTrivalentAlgebra.component ℂ n 0 w) •
          G (ofChordSpace ℂ (ChordDiagram.Space.ofFramed 1 (q - n * (k + 1)) ℂ
            (FramedChordSpace.mapCircles (b.trans e).symm (J (q - n * (k + 1))))))
        else 0 := by
  obtain ⟨ψ, h', hMA, hMB, hH, hiso⟩ := exists_isHeightUnion_stage h hA hB
  obtain ⟨JA, hJA⟩ := (A.stage ψ 1).exists_isModifiedKontsevichIntegral hMA
  have hJB := hJ.of_isIsotopicVia (he.symm.trans (isIsotopicVia_stage B ψ)) hMB
  have hval := hJA.union (F := (A.stage ψ 1).join (B.stage ψ 1) h') (e := finSumFinEquiv) hH
    (fun i => SpatialFramedLink.join_framing_left h' i)
    (fun j => SpatialFramedLink.join_framing_right h' j) hJB
  obtain rfl : w = iotaSeries n JA :=
    hw.unique ⟨_, JA, (isIsotopicVia_stage A ψ).symm.isIsotopic, hJA, rfl⟩
  let e₀ : Fin (k + 1) ⊕ Fin 1 ≃ Fin (k + 1 + 1) :=
    ((Equiv.sumCongr (Equiv.refl _) finOneEquiv).trans (Equiv.optionEquivSumPUnit _).symm).trans
      (finSuccEquiv' 1).symm
  have he₀ : ∀ s, e₀ (.inl s) = (1 : Fin (k + 1 + 1)).succAbove s := fun s => by simp [e₀]
  have he₁ : e₀ (.inr 0) = 1 := by simp [e₀]
  let σ : Fin (k + 1 + 1) ≃ Fin (A.numComponents + B.numComponents) :=
    e₀.symm.trans ((a.sumCongr b).trans finSumFinEquiv)
  refine ⟨(A.stage ψ 1).join (B.stage ψ 1) h', Equiv.refl (Fin (A.numComponents + B.numComponents)),
    _, σ, hiso, hval, ?_, ?_⟩
  · show σ 1 = Fin.natAdd A.numComponents (b 0)
    simp only [σ, Equiv.trans_apply, ← he₁, Equiv.symm_apply_apply]
    exact finSumFinEquiv_apply_right _
  let X : ∀ d, FramedChordSpace ℂ (Skeleton.circles A.numComponents) d := JA
  let Y : ∀ d, FramedChordSpace ℂ (Skeleton.circles B.numComponents) d :=
    fun d => FramedChordSpace.mapCircles e.symm (J d)
  have hσ : ∀ z, e₀ (z.map a.symm b.symm) = σ.symm (finSumFinEquiv z) := fun z => by
    simp only [σ, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
    rcases z with z | z <;> rfl
  refine Eq.trans ?_ (congrArg (seriesValue _)
    (funext fun d => (mapCircles_unionSeries σ.symm a.symm b.symm hσ X Y d).symm))
  funext q
  rw [seriesValue, LinearMap.comp_apply, relativeIota_unionSeries 1 e₀ he₀, map_sum,
    show iotaSeries n JA = iotaSeries n X from rfl,
    trivalentWeight_component_zero_iotaSeries X,
    show iotaChord ℂ n A.numComponents (n * A.numComponents) (X (n * A.numComponents)) =
      iotaChord ℂ n (k + 1) (n * (k + 1)) (FramedChordSpace.mapCircles a.symm
        (X (n * (k + 1)))) by
      rw [iotaChord_mapCircles, Fin.equiv_iff_eq.1 ⟨a⟩]]
  have hz : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal q, p.1 ≠ n * (k + 1) →
      emptyCoefficient ℂ (TrivalentSpace.ofTrivalent (iotaChord ℂ n (k + 1) p.1
        (FramedChordSpace.mapCircles a.symm (X p.1)))) = 0 :=
    fun p _ hp => emptyCoefficient_iotaChord_eq_zero hp _
  split_ifs with hq
  · rw [Finset.sum_eq_single (n * (k + 1), q - n * (k + 1)) (fun p hp hne => ?_) fun hn =>
        absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (by omega)) hn]
    · rw [map_smul, relativeIota_circleClass, mapCircles_mapCircles]
      rfl
    · have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      rw [hz p hp fun h0 => hne (Prod.ext h0 (by simp only; omega)), zero_smul, map_zero]
  · refine (Finset.sum_eq_zero fun p hp => ?_).symm
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    rw [hz p hp (by omega), zero_smul, map_zero]

/-- The part of degree `d` of the value of a split link, read `n` degrees higher for each removed
component, is the coefficient of the removed components times the part of degree `d` of the
knot. -/
theorem exists_isMarkedValue_keptMap_join {k n d : ℕ} {A A' B B' : SpatialFramedLink}
    (h : A.IsApart B) (hA : ∀ i t, A.curve i t 0 < 0) (hB : ∀ j t, 0 < B.curve j t 0)
    (a : Fin (k + 1) ≃ Fin A.numComponents) (b : Fin 1 ≃ Fin B.numComponents)
    (hA' : A'.IsIsotopic A) {JA : ∀ i, FramedChordSpace ℂ (Skeleton.circles A'.numComponents) i}
    (hJA : A'.IsModifiedKontsevichIntegral JA) (e' : Fin A'.numComponents ≃ Fin (k + 1))
    {e : Fin B.numComponents ≃ Fin B'.numComponents} (he : B.IsIsotopicVia B' e)
    {J : ∀ i, FramedChordSpace ℂ (Skeleton.circles B'.numComponents) i}
    (hJ : B'.IsModifiedKontsevichIntegral J) :
    ∃ v, IsMarkedValue (seriesValue (keptMap k n d)) (A.join B h)
        (Fin.natAdd A.numComponents (b 0)) v ∧
      v (d + n * (k + 1)) =
        emptyCoefficient ℂ (TrivalentSpace.ofTrivalent (iotaChord ℂ n (k + 1) (n * (k + 1))
          (FramedChordSpace.mapCircles e' (JA (n * (k + 1)))))) •
        ofChordSpace ℂ (ChordDiagram.Space.ofFramed 1 d ℂ
          (FramedChordSpace.mapCircles (b.trans e).symm (J d))) := by
  refine ⟨_, isMarkedValue_join (TangleSpace.degreeComponent ℂ (fun _ : Unit => SiteKind.circle) d)
    h hA hB a b ⟨A', JA, hA', hJA, rfl⟩ he hJ, ?_⟩
  rw [if_pos (Nat.le_add_left _ _), Nat.add_sub_cancel,
    TangleSpace.degreeComponent_of_mem _ _
      (ofChordSpace_mem_degreePart ℂ d _ (ChordDiagram.Space.ofFramed_mem_degree 1 d ℂ _))]
  congr 1
  rw [← trivalentWeight_component_zero_iotaSeries fun i => FramedChordSpace.mapCircles e' (JA i),
    iotaSeries_mapCircles]

end SkeinStructure.NullType

end
