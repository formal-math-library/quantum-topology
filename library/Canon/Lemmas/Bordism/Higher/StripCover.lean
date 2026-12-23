import Canon.Lemmas.Bordism.Higher.BallCover
import Canon.Lemmas.Bordism.Higher.Trivialisation
import Canon.Lemmas.Bordism.Higher.IntSimplex
import Canon.Lemmas.IntegralTransform.Surface.Families

/-!
# Bordisms cut in one direction have finite good covers

The fibre of a simplex of bordisms cut twice in one direction is homeomorphic to its part over a
strip whose walls lie inside the two intervals: moving the outer ends of the intervals inwards is
a simplex over the extended 1-simplex, and such simplices are trivial families.  The strip is
relatively compact and the height is submersive on its walls, so small balls give it a finite
open cover with empty or contractible intersections.

## Main results

* `HigherBord.PBordSimplex.exists_shrink`: the family with moving ends.
* `HigherBord.PBordSimplex.exists_finite_contractible_cover`: the cover of the total space.
-/

open Set Topology
open scoped ContDiff

noncomputable section

namespace HigherBord

variable {r n l : ℕ}

namespace ExtSimplex

/-- A constant map of vertices gives the constant map at that vertex. -/
theorem map_fun_const {m : ℕ} (i : Fin (l + 1)) (s : ExtSimplex m) :
    map (fun _ : Fin (m + 1) => i) s = vertex i := by
  refine Subtype.ext (funext fun j => ?_)
  show pushforward (fun _ : Fin (m + 1) => i) s.1 j = (Pi.single i 1 : Fin (l + 1) → ℝ) j
  rcases eq_or_ne j i with rfl | h
  · simp [pushforward, s.2]
  · simp [pushforward, h, Ne.symm h]

/-- The extended 0-simplex is a point. -/
theorem coe_eq_one (s : ExtSimplex 0) : s.1 = fun _ => 1 := by
  refine funext fun i => ?_
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
  have h : ∑ i : Fin 1, s.1 i = 1 := s.2
  rwa [Fin.sum_univ_one] at h

/-- An extended simplex is contractible. -/
theorem contractibleSpace : ContractibleSpace (ExtSimplex l) := by
  have hc : Convex ℝ {x : Fin (l + 1) → ℝ | ∑ i, x i = 1} := by
    refine fun x hx y hy a b _ _ hab => ?_
    simp only [mem_ofPred_eq] at hx hy ⊢
    simp [Finset.sum_add_distrib, ← Finset.mul_sum, hx, hy, hab]
  exact hc.contractibleSpace ⟨(vertex 0).1, (vertex 0).2⟩

end ExtSimplex

namespace PBordSimplex

variable (ρ : PBordSimplex r n 1 (fun _ => 1) l)

/-- Two simplices of fibres are homeomorphic. -/
theorem exists_homeomorph_fibreAt (v w : ExtSimplex l) :
    Nonempty (IntegralTransform.Surface.fibreAt ρ.M w ≃ₜ
      IntegralTransform.Surface.fibreAt ρ.M v) := by
  obtain ⟨h, hh⟩ := IntegralTransform.Surface.exists_homeomorph_prod ρ v
  have hsymm : ∀ q, (h.symm q).1.2.2 = q.2 := fun q => by rw [← hh, h.apply_symm_apply]
  have hmem : ∀ z : ↥(Total.toInf '' ρ.M),
      IntegralTransform.Surface.restrictInf r z.1 ∈ ρ.M ∧
        (IntegralTransform.Surface.restrictInf r z.1).toInf = z.1 := by
    rintro ⟨_, y, hy, rfl⟩
    rw [IntegralTransform.Surface.restrictInf_toInf]
    exact ⟨hy, rfl⟩
  let up : IntegralTransform.Surface.fibreAt ρ.M w → ↥(Total.toInf '' ρ.M) :=
    fun y => ⟨Total.toInf ((y.1.1, y.1.2, w) : Total r 1 l), _, y.2, rfl⟩
  let down : IntegralTransform.Surface.fibreAt ρ.M v → IntegralTransform.Surface.fibreAt ρ.M w :=
    fun z => ⟨((IntegralTransform.Surface.restrictInf r (h.symm (z, w)).1).1,
        (IntegralTransform.Surface.restrictInf r (h.symm (z, w)).1).2.1), by
      have := (hmem (h.symm (z, w))).1
      rwa [show IntegralTransform.Surface.restrictInf r (h.symm (z, w)).1 =
        ((IntegralTransform.Surface.restrictInf r (h.symm (z, w)).1).1,
          (IntegralTransform.Surface.restrictInf r (h.symm (z, w)).1).2.1, w) from
        Prod.ext rfl (Prod.ext rfl (hsymm (z, w)))] at this⟩
  refine ⟨
    { toFun := fun y => (h (up y)).1
      invFun := down
      left_inv := fun y => ?_
      right_inv := fun z => ?_
      continuous_toFun := by
        have : Continuous up := (IntegralTransform.Surface.continuous_toInf.comp
          (continuous_subtype_val.fst.prodMk
            (continuous_subtype_val.snd.prodMk continuous_const))).subtype_mk _
        fun_prop
      continuous_invFun := by
        have := IntegralTransform.Surface.continuous_restrictInf (r := r) (d := 1) (l := l)
        exact ((this.comp (continuous_subtype_val.comp
          (h.symm.continuous.comp (continuous_id.prodMk continuous_const)))).fst.prodMk
          ((this.comp (continuous_subtype_val.comp
            (h.symm.continuous.comp (continuous_id.prodMk continuous_const)))).snd.fst)).subtype_mk
              _ }⟩
  · have e : h.symm ((h (up y)).1, w) = up y :=
      h.symm_apply_eq.2 (Prod.ext rfl (hh (up y)).symm)
    refine Subtype.ext ?_
    show ((IntegralTransform.Surface.restrictInf r (h.symm ((h (up y)).1, w)).1).1,
      (IntegralTransform.Surface.restrictInf r (h.symm ((h (up y)).1, w)).1).2.1) = y.1
    rw [e, IntegralTransform.Surface.restrictInf_toInf]
  · have e : up (down z) = h.symm (z, w) := Subtype.ext <| by
      refine Eq.trans (congrArg Total.toInf ?_) (hmem (h.symm (z, w))).2
      exact Prod.ext rfl (Prod.ext rfl (hsymm (z, w)).symm)
    show (h (up (down z))).1 = z
    rw [e, h.apply_symm_apply]

/-- **Moving the ends inwards.** A simplex over the extended 1-simplex whose fibre at the first
vertex is the fibre of `ρ` and at the second is its part over a strip with walls in the two
intervals. -/
theorem exists_shrink :
    ∃ (p q : ℝ) (τ : PBordSimplex r n 1 (fun _ => 1) 1),
      p ∈ Ioo ((ρ.I 0).a 0 (ExtSimplex.vertex 0)) ((ρ.I 0).b 0 (ExtSimplex.vertex 0)) ∧
      q ∈ Ioo ((ρ.I 0).a 1 (ExtSimplex.vertex 0)) ((ρ.I 0).b 1 (ExtSimplex.vertex 0)) ∧
      p < q ∧
      IntegralTransform.Surface.fibreAt τ.M (ExtSimplex.vertex 0) =
        IntegralTransform.Surface.fibreAt ρ.M (ExtSimplex.vertex 0) ∧
      IntegralTransform.Surface.fibreAt τ.M (ExtSimplex.vertex 1) =
        {y ∈ IntegralTransform.Surface.fibreAt ρ.M (ExtSimplex.vertex 0) | y.2 0 ∈ Ioo p q} := by
  set v : ExtSimplex l := ExtSimplex.vertex 0
  set a := (ρ.I 0).a 0 v with ha
  set b₀ := (ρ.I 0).b 0 v with hb₀
  set a₁ := (ρ.I 0).a 1 v with ha₁
  set b := (ρ.I 0).b 1 v with hb
  have h0 : a < b₀ := (ρ.I 0).lt 0 v
  have h1 : a₁ < b := (ρ.I 0).lt 1 v
  have haa : a ≤ a₁ := (ρ.I 0).a_mono 0 1 (Fin.zero_le _) v
  let ε := min (b₀ - a) (b - a₁) / 8
  have hεpos : 0 < ε := by
    have : 0 < min (b₀ - a) (b - a₁) := lt_min (by linarith) (by linarith)
    positivity
  have hε₀ : 8 * ε ≤ b₀ - a := by
    have := min_le_left (b₀ - a) (b - a₁)
    simp only [ε]
    linarith
  have hε₁ : 8 * ε ≤ b - a₁ := by
    have := min_le_right (b₀ - a) (b - a₁)
    simp only [ε]
    linarith
  -- the speed: zero at the first vertex, one at the second, below two
  let g : ℝ → ℝ := fun u => 2 * u ^ 2 / (1 + u ^ 2)
  have hg : ContDiff ℝ ∞ g :=
    (contDiff_const.mul (contDiff_id.pow 2)).div (contDiff_const.add (contDiff_id.pow 2))
      fun u => (show (0 : ℝ) < 1 + u ^ 2 by positivity).ne'
  have hg0 : ∀ u, 0 ≤ g u := fun u => by positivity
  have hg2 : ∀ u, g u < 2 := fun u => by
    simp only [g]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  let A : ExtSimplex 1 → ℝ := fun s => a + ε * g (s.1 1)
  let B : ExtSimplex 1 → ℝ := fun s => b - ε * g (s.1 1)
  have hAs : ExtSimplex.IsSmooth A :=
    (ExtSimplex.isSmooth_coord (l := 1) 1).comp_contDiff
      (φ := fun u => a + ε * g u) (contDiff_const.add (contDiff_const.mul hg))
  have hBs : ExtSimplex.IsSmooth B :=
    (ExtSimplex.isSmooth_coord (l := 1) 1).comp_contDiff
      (φ := fun u => b - ε * g u) (contDiff_const.sub (contDiff_const.mul hg))
  have hA : ∀ s, a ≤ A s ∧ A s < a + 2 * ε := fun s =>
    ⟨le_add_of_nonneg_right (mul_nonneg hεpos.le (hg0 _)), by
      simp only [A]; nlinarith [hg2 (s.1 1)]⟩
  have hB : ∀ s, B s ≤ b ∧ b - 2 * ε < B s := fun s =>
    ⟨sub_le_self _ (mul_nonneg hεpos.le (hg0 _)), by simp only [B]; nlinarith [hg2 (s.1 1)]⟩
  let J : IntSimplex 1 1 :=
    { a := fun j => ![A, fun _ => b - 3 * ε] j
      b := fun j => ![fun _ => a + 3 * ε, B] j
      smooth_a := fun j => by
        fin_cases j
        exacts [hAs, ExtSimplex.isSmooth_const _]
      smooth_b := fun j => by
        fin_cases j
        exacts [ExtSimplex.isSmooth_const _, hBs]
      lt := fun j s => by
        fin_cases j <;> simp <;> linarith [hA s, hB s]
      a_mono := fun i j hij s => by
        fin_cases i <;> fin_cases j <;> simp at hij ⊢
        all_goals linarith [hA s, hB s]
      b_mono := fun i j hij s => by
        fin_cases i <;> fin_cases j <;> simp at hij ⊢
        all_goals linarith [hA s, hB s] }
  let σ := ρ.spatial fun _ : Fin 2 => (0 : Fin (l + 1))
  have hσI : ∀ j s, (σ.I 0).a j s = (ρ.I 0).a j v ∧ (σ.I 0).b j s = (ρ.I 0).b j v := fun j s =>
    ⟨congrArg ((ρ.I 0).a j) (ExtSimplex.map_fun_const _ s),
      congrArg ((ρ.I 0).b j) (ExtSimplex.map_fun_const _ s)⟩
  have hσM : ∀ (y : (Fin r → ℝ) × (Fin 1 → ℝ)) s, ((y.1, y.2, s) : Total r 1 1) ∈ σ.M ↔
      y ∈ IntegralTransform.Surface.fibreAt ρ.M v := fun y s => by
    show (y.1, y.2, ExtSimplex.map _ s) ∈ ρ.M ↔ _
    rw [ExtSimplex.map_fun_const]
    rfl
  let I' : ∀ _ : Fin 1, IntSimplex 1 1 := fun _ => J
  have hbox : boxFamily I' ⊆ boxFamily σ.I := fun z hz i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have h : A z.2 < z.1 0 ∧ z.1 0 < B z.2 := hz 0
    rw [(hσI 0 z.2).1, (hσI (Fin.last 1) z.2).2]
    exact ⟨(hA z.2).1.trans_lt h.1, h.2.trans_le (hB z.2).1⟩
  let τ : PBordSimplex r n 1 (fun _ => 1) 1 :=
    { I := I'
      M := σ.M ∩ Prod.snd ⁻¹' boxFamily I'
      subset_box := fun x hx => hx.2
      isBounded := σ.simplicial_isBounded _
      isClosed := fun x hx hx' =>
        ⟨σ.isClosed x (closure_mono inter_subset_left hx) (hbox hx'), hx'⟩
      proper := fun K hK hKc => by
        rw [show σ.M ∩ Prod.snd ⁻¹' boxFamily I' ∩ Prod.snd ⁻¹' K = σ.M ∩ Prod.snd ⁻¹' K by
          rw [inter_assoc, ← preimage_inter, inter_eq_right.2 hK]]
        exact σ.proper K (hK.trans hbox) hKc
      submersion := fun x hx => σ.simplicial_submersion I' x hx.1 hx.2
      cut_submersive := fun i j x hx h₁ h₂ => by
        obtain rfl : i = 0 := Subsingleton.elim _ _
        obtain ⟨W, hWo, hW⟩ := exists_isOpen_ambient_box r I'
        rw [Total.image_inter_box σ.M I' hW]
        refine (σ.cut_submersive 0 j x hx.1 ?_ ?_).inter_open hWo ((hW x).2 hx.2)
        · rw [(hσI j _).1]
          refine le_trans ?_ h₁
          fin_cases j
          · exact (hA _).1
          · show a₁ ≤ b - 3 * ε
            linarith
        · rw [(hσI j _).2]
          refine h₂.trans ?_
          fin_cases j
          · show a + 3 * ε ≤ b₀
            linarith
          · exact (hB _).1 }
  have hτ : ∀ (s : ExtSimplex 1), IntegralTransform.Surface.fibreAt τ.M s =
      {y ∈ IntegralTransform.Surface.fibreAt ρ.M v | y.2 0 ∈ Ioo (A s) (B s)} := fun s => by
    ext y
    refine ⟨fun h => ⟨(hσM y s).1 h.1, h.2 0⟩, fun h => ⟨(hσM y s).2 h.1, fun i => ?_⟩⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact h.2
  have hA0 : A (ExtSimplex.vertex 0) = a ∧ B (ExtSimplex.vertex 0) = b := by
    simp [A, B, g, ExtSimplex.vertex]
  have hA1 : A (ExtSimplex.vertex 1) = a + ε ∧ B (ExtSimplex.vertex 1) = b - ε := by
    simp [A, B, g, ExtSimplex.vertex]
    norm_num
  refine ⟨a + ε, b - ε, τ, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith,
    ?_, ?_⟩
  · rw [hτ, hA0.1, hA0.2]
    exact sep_eq_self_iff_mem_true.2 fun y hy => ρ.subset_box _ hy 0
  · rw [hτ, hA1.1, hA1.2]

/-- **Good covers.** The total space of a simplex of bordisms cut twice in one direction has a
finite open cover with empty or contractible intersections. -/
theorem exists_finite_contractible_cover :
    ∃ (ι : Type) (_ : Finite ι) (U : ι → Set ↥(Total.toInf '' ρ.M)),
      (∀ i, IsOpen (U i)) ∧ ⋃ i, U i = univ ∧
        ∀ s : Set ι, s.Nonempty → IsEmpty ↥(⋂ i ∈ s, U i) ∨ ContractibleSpace ↥(⋂ i ∈ s, U i) := by
  set v : ExtSimplex l := ExtSimplex.vertex 0
  obtain ⟨p, q, τ, hp, hq, hpq, hτ0, hτ1⟩ := ρ.exists_shrink
  let σ := ρ.spatial fun _ : Fin 1 => (0 : Fin (l + 1))
  have hσ0 : ∀ s : ExtSimplex 0, ExtSimplex.map (fun _ : Fin 1 => (0 : Fin (l + 1))) s = v :=
    fun s => ExtSimplex.map_fun_const _ s
  let A : Set (Ambient r 1 0) := Total.toAmbient '' σ.M
  let T : Ambient r 1 0 →L[ℝ] ℝ :=
    ((ContinuousLinearMap.proj (0 : Fin 1)).comp
      (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin (0 + 1) → ℝ))).comp
      (ContinuousLinearMap.snd ℝ (Fin r → ℝ) ((Fin 1 → ℝ) × (Fin (0 + 1) → ℝ)))
  have hK : IsCompact (A ∩ T ⁻¹' Icc p q) := by
    have hQb : (fun t : ℝ => ((fun _ => t, ExtSimplex.vertex 0) : (Fin 1 → ℝ) × ExtSimplex 0)) ''
        Icc p q ⊆ boxFamily σ.I := by
      rintro _ ⟨t, ht, rfl⟩ i
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim _ _
      show (ρ.I 0).a 0 (ExtSimplex.map _ _) < t ∧ t < (ρ.I 0).b (Fin.last 1) (ExtSimplex.map _ _)
      rw [hσ0]
      exact ⟨hp.1.trans_le ht.1, ht.2.trans_lt hq.2⟩
    convert (σ.proper _ hQb (isCompact_Icc.image (by fun_prop))).image Total.continuous_toAmbient
      using 1
    ext e
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, ht⟩
      refine ⟨w, ⟨hw, w.2.1 0, ht, Prod.ext (funext fun i => ?_)
        (Subtype.ext ((ExtSimplex.coe_eq_one _).trans (ExtSimplex.coe_eq_one _).symm))⟩, rfl⟩
      obtain rfl : i = 0 := Subsingleton.elim _ _
      rfl
    · rintro ⟨w, ⟨hw, t, ht, htw⟩, rfl⟩
      refine ⟨⟨w, hw, rfl⟩, ?_⟩
      show w.2.1 0 ∈ Icc p q
      rw [← congrArg Prod.fst htw]
      exact ht
  obtain ⟨ι, hι, U, hU, hUc, hUg⟩ := HigherBord.exists_finite_contractible_cover T hK
    inter_subset_left (inter_subset_inter_right _ (preimage_mono Ioo_subset_Icc_self)) (fun x hx => by
      obtain ⟨⟨z, hz, rfl⟩, -⟩ := hx
      rcases em (z.2.1 0 = p ∨ z.2.1 0 = q) with hw | hw
      · obtain ⟨j, hj₁, hj₂⟩ : ∃ j : Fin (1 + 1), (σ.I 0).a j z.2.2 ≤ z.2.1 0 ∧
            z.2.1 0 ≤ (σ.I 0).b j z.2.2 := by
          rcases hw with h | h
          · exact ⟨0, by
              show (ρ.I 0).a 0 (ExtSimplex.map _ _) ≤ _ ∧ _ ≤ (ρ.I 0).b 0 (ExtSimplex.map _ _)
              rw [hσ0, h]
              exact ⟨hp.1.le, hp.2.le⟩⟩
          · exact ⟨1, by
              show (ρ.I 0).a 1 (ExtSimplex.map _ _) ≤ _ ∧ _ ≤ (ρ.I 0).b 1 (ExtSimplex.map _ _)
              rw [hσ0, h]
              exact ⟨hq.1.le, hq.2.le⟩⟩
        obtain ⟨-, c, F, -, hF, -, honto⟩ := σ.cut_submersive 0 j z hz hj₁ hj₂
        refine ⟨c, F, hF, fun _ e => ?_⟩
        obtain ⟨u, hu, hpu⟩ := honto (fun _ => T e, 0) ⟨trivial, zero_mem _⟩
        exact ⟨u, hu, congrFun (congrArg Prod.fst hpu) ⟨0, le_rfl⟩⟩
      · obtain ⟨-, c, F, -, hF, -⟩ := σ.submersion z hz
        exact ⟨c, F, hF, fun h => absurd h hw⟩)
  -- the strip is the second fibre of the family, hence the first
  let G := IntegralTransform.Surface.fibreAt τ.M (ExtSimplex.vertex 1)
  have hG : ∀ y, y ∈ G ↔ y ∈ IntegralTransform.Surface.fibreAt ρ.M v ∧ y.2 0 ∈ Ioo p q :=
    fun y => iff_of_eq (congrArg (y ∈ ·) hτ1)
  let θ : G ≃ₜ ↥(A ∩ T ⁻¹' Ioo p q) :=
    { toFun := fun y => ⟨(y.1.1, y.1.2, (ExtSimplex.vertex (0 : Fin 1)).1),
        ⟨(y.1.1, y.1.2, ExtSimplex.vertex 0), by
          show (y.1.1, y.1.2, ExtSimplex.map _ _) ∈ ρ.M
          rw [hσ0]
          exact ((hG y.1).1 y.2).1, rfl⟩, ((hG y.1).1 y.2).2⟩
      invFun := fun e => ⟨(e.1.1, e.1.2.1), (hG _).2 ⟨by
        obtain ⟨z, hz, hze⟩ := e.2.1
        have hz' : (z.1, z.2.1, v) ∈ ρ.M := by
          have : (z.1, z.2.1, ExtSimplex.map _ z.2.2) ∈ ρ.M := hz
          rwa [hσ0] at this
        rw [← hze]
        exact hz', e.2.2⟩⟩
      left_inv := fun y => rfl
      right_inv := fun e => Subtype.ext <| Prod.ext rfl <| Prod.ext rfl <| by
        obtain ⟨z, hz, hze⟩ := e.2.1
        rw [← hze]
        exact (ExtSimplex.coe_eq_one _).trans (ExtSimplex.coe_eq_one z.2.2).symm
      continuous_toFun := (continuous_subtype_val.fst.prodMk
        (continuous_subtype_val.snd.prodMk continuous_const)).subtype_mk _
      continuous_invFun := (continuous_subtype_val.fst.prodMk
        continuous_subtype_val.snd.fst).subtype_mk _ }
  obtain ⟨η⟩ := τ.exists_homeomorph_fibreAt (ExtSimplex.vertex 1) (ExtSimplex.vertex 0)
  obtain ⟨h, -⟩ := IntegralTransform.Surface.exists_homeomorph_prod ρ v
  let Θ : IntegralTransform.Surface.fibreAt ρ.M v ≃ₜ ↥(A ∩ T ⁻¹' Ioo p q) :=
    ((Homeomorph.setCongr hτ0.symm).trans η).trans θ
  refine ⟨ι, hι, fun i => (fun x => Θ (h x).1) ⁻¹' U i,
    fun i => (hU i).preimage (Θ.continuous.comp (continuous_fst.comp h.continuous)), ?_,
    fun s hs => ?_⟩
  · rw [← preimage_iUnion, hUc, preimage_univ]
  · let ψ : ↥(⋂ i ∈ s, (fun x => Θ (h x).1) ⁻¹' U i) ≃ₜ ↥(⋂ i ∈ s, U i) × ExtSimplex l :=
      { toFun := fun x => (⟨Θ (h x.1).1, mem_iInter₂.2 fun i hi => mem_iInter₂.1 x.2 i hi⟩,
          (h x.1).2)
        invFun := fun y => ⟨h.symm (Θ.symm y.1.1, y.2), mem_iInter₂.2 fun i hi => by
          simpa using mem_iInter₂.1 y.1.2 i hi⟩
        left_inv := fun x => Subtype.ext <| by simp
        right_inv := fun y => by simp
        continuous_toFun := ((Θ.continuous.comp (continuous_fst.comp
          (h.continuous.comp continuous_subtype_val))).subtype_mk _).prodMk
          (continuous_snd.comp (h.continuous.comp continuous_subtype_val))
        continuous_invFun := (h.symm.continuous.comp ((Θ.symm.continuous.comp
          (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)).subtype_mk _ }
    rcases hUg s hs with he | hc
    · exact .inl (ψ.toEquiv.isEmpty)
    · have := ExtSimplex.contractibleSpace (l := l)
      exact .inr ψ.contractibleSpace

end PBordSimplex

end HigherBord
