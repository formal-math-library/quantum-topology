/-
Shrinking disjoint unions of planes around finitely many points.
-/
import Canon.Lemmas.FactorizationHomology.PlanePoints
import Canon.Lemmas.FactorizationHomology.SurfaceExcision.DisjointCover
import Canon.Lemmas.FactorizationHomology.SurfaceExcision.PlaneIsotopy

/-!
# Shrinking disjoint unions of planes around finitely many points

A disjoint union of planes `D`, framed or oriented, has a finite set of centres, one in each
plane, such that the identity is isotopic, relative to the centres, to an embedding with image
in any given neighbourhood of the centres.  So a compact family of embeddings of `D` in a
surface that send the centres into an open subset is moved, by precomposition with such an
isotopy, to a family with images in it.  The finite disjoint unions of open coordinate boxes
form a basis for the finite subsets of `D` that is closed under intersection and consists of
images of disjoint unions of planes.

## Main results

* `FactorizationHomology.Surface.IsDiskUnion.exists_shrinking`: the isotopies.
* `FactorizationHomology.Surface.exists_deformation_of_shrinking`: compact families of embeddings.
* `FactorizationHomology.Surface.IsDiskUnion.exists_box_family`: the basis of boxes.
* `FactorizationHomology.Surface.exists_isDiskUnion_of_finite`: disks through finitely many points.
-/

universe u

open CategoryTheory Set Topology TopologicalSpace InfinityCat

noncomputable section

namespace FactorizationHomology.Surface

variable {s : Bool}

/-! ### Shrinking -/

/-- A neighbourhood of the origin of the plane contains the image of the end of an isotopy of
the identity that fixes the origin. -/
theorem exists_planeShrinking {O : Set (plane.{u} s)} (hO : IsOpen O)
    (h0 : (ModelDisk.ofPlane 0 : plane.{u} s) ∈ O) :
    ∃ σ : C(unitInterval, plane.{u} s ⟶ plane.{u} s), σ 0 = 𝟙 _ ∧
      (∀ t, Hom.toContinuousMap (σ t) (ModelDisk.ofPlane 0) = ModelDisk.ofPlane 0) ∧
        range (Hom.toContinuousMap (σ 1)) ⊆ O := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hO.preimage ModelDisk.continuous_ofPlane.{u})
    0 h0
  have hr : 0 < ε / 4 := by positivity
  refine ⟨⟨_, continuous_planeProdHom_mix (IncreasingMap.arctanBox 0 hr)
    (IncreasingMap.arctanBox 0 hr)⟩, ?_, fun t => ?_, ?_⟩
  · simp only [ContinuousMap.coe_mk, IncreasingMap.mix_zero, planeProdHom_id]
  · refine (toContinuousMap_planeProdHom s _ _ _).trans (congrArg ModelDisk.ofPlane ?_)
    refine PiLp.ext fun i => ?_
    fin_cases i <;>
      simp [PlaneMap.prod, IncreasingMap.mix, IncreasingMap.id, IncreasingMap.arctanBox,
        ModelDisk.toPlane_ofPlane]
  · rintro _ ⟨y, rfl⟩
    simp only [ContinuousMap.coe_mk, IncreasingMap.mix_one]
    rw [toContinuousMap_planeProdHom]
    refine hball ?_
    have h : ∀ i, |IncreasingMap.arctanBox 0 hr (ModelDisk.toPlane y i)| < ε / 2 := fun i => by
      have := IncreasingMap.abs_arctanBox_sub_lt 0 hr (ModelDisk.toPlane y i)
      rw [sub_zero] at this
      linarith
    rw [mem_ball_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_lt' hε]
    calc _ ≤ (ε / 2) ^ 2 + (ε / 2) ^ 2 := add_le_add
          (pow_le_pow_left₀ (abs_nonneg _) (h 0).le 2) (pow_le_pow_left₀ (abs_nonneg _) (h 1).le 2)
      _ < ε ^ 2 := by nlinarith

/-- A disjoint union of planes has finitely many centres into whose neighbourhoods it shrinks by
isotopies of the identity that fix them. -/
theorem IsDiskUnion.exists_shrinking {D : Surface.{u} s} (hD : D.IsDiskUnion false) :
    ∃ C : Set D, C.Finite ∧ ∀ W : Set D, IsOpen W → C ⊆ W →
      ∃ φ : C(unitInterval, D ⟶ D), φ 0 = 𝟙 D ∧
        (∀ t, ∀ x ∈ C, Hom.toContinuousMap (φ t) x = x) ∧
          range (Hom.toContinuousMap (φ 1)) ⊆ W := by
  obtain ⟨k, φ, hS⟩ := hD.exists_isDisjointUnion
  refine ⟨range fun a => Hom.toContinuousMap (φ a) (ModelDisk.ofPlane 0), finite_range _,
    fun W hW hCW => ?_⟩
  choose σ hσ₀ hσc hσ₁ using fun a => exists_planeShrinking
    (hW.preimage (Hom.toContinuousMap (φ a)).continuous) (hCW (mem_range_self a))
  have hrange : ∀ t a, range ((forget s).map (σ a t ≫ φ a)) ⊆ range ((forget s).map (φ a)) :=
    fun t a => by
      rw [range_map_comp']
      exact image_subset_range _ _
  choose Φ hΦ using fun t => hS.2.2.2.2 D (fun a => σ a t ≫ φ a)
    (fun a => injective_forget_map _)
    fun a a' h => (hS.2.1 h).mono (hrange t a) (hrange t a')
  have hc : Continuous Φ := by
    refine (hS.2.2.2.1 D).isInducing.continuous_iff.2 (continuous_pi fun a => ?_)
    simp only [Function.comp_def, hΦ]
    exact (continuous_comp s _ _ _).comp ((σ a).continuous.prodMk continuous_const)
  refine ⟨⟨Φ, hc⟩, hS.hom_ext fun a => ?_, ?_, ?_⟩
  · simp only [ContinuousMap.coe_mk, hΦ, hσ₀, Category.id_comp, Category.comp_id]
  · rintro t _ ⟨a, rfl⟩
    have key : ∀ x : plane.{u} s, Hom.toContinuousMap (Φ t) (Hom.toContinuousMap (φ a) x) =
        Hom.toContinuousMap (φ a) (Hom.toContinuousMap (σ a t) x) := fun x => by
      rw [← ContinuousMap.comp_apply, ← Hom.toContinuousMap_comp, hΦ, Hom.toContinuousMap_comp,
        ContinuousMap.comp_apply]
    exact (key _).trans (congrArg _ (hσc a t))
  · rw [← range_forget_map, IsDisjointUnion.range_eq_iUnion hS.2.2.1]
    refine iUnion_subset fun a => ?_
    rw [ContinuousMap.coe_mk, range_forget_map, hΦ, Hom.toContinuousMap_comp]
    rintro _ ⟨y, rfl⟩
    exact hσ₁ a ⟨y, rfl⟩

/-- Composing with a path of embeddings is continuous in the path parameter and the embedding. -/
theorem continuous_path_comp {L D M : Surface.{u} s} (φ : C(unitInterval, L ⟶ D)) :
    Continuous fun p : unitInterval × (D ⟶ M) => φ p.1 ≫ p.2 :=
  (continuous_comp s L D M).comp ((φ.continuous.comp continuous_fst).prodMk continuous_snd)

/-- The underlying map of an embedding depends continuously on the embedding. -/
theorem continuous_hom_toContinuousMap : {s : Bool} → (D M : Surface.{u} s) →
    Continuous fun e : D ⟶ M => Hom.toContinuousMap e
  | true, D, M => FramedEmbedding.continuous_toContinuousMap D M
  | false, _, _ => continuous_subtype_val

/-- The image of a composite lies in the image of the second embedding. -/
theorem range_toContinuousMap_comp_subset {L D M : Surface.{u} s} (f : L ⟶ D) (g : D ⟶ M) :
    range (Hom.toContinuousMap (f ≫ g)) ⊆ range (Hom.toContinuousMap g) := by
  rw [Hom.toContinuousMap_comp, ContinuousMap.coe_comp]
  exact range_comp_subset_range _ _

/-- If a surface shrinks into the neighbourhoods of a subset, then a compact family of embeddings
that send the subset into an open subset is moved into it by such a shrinking. -/
theorem exists_deformation_of_shrinking {D : Surface.{u} s} {C : Set D}
    (hC : ∀ W : Set D, IsOpen W → C ⊆ W →
      ∃ φ : C(unitInterval, D ⟶ D), φ 0 = 𝟙 D ∧
        (∀ t, ∀ x ∈ C, Hom.toContinuousMap (φ t) x = x) ∧
          range (Hom.toContinuousMap (φ 1)) ⊆ W)
    {M : Surface.{u} s} {U : Set M} (hU : IsOpen U) {K : Set (D ⟶ M)} (hK : IsCompact K)
    (h : ∀ e ∈ K, MapsTo (Hom.toContinuousMap e) C U) :
    ∃ φ : C(unitInterval, D ⟶ D), φ 0 = 𝟙 D ∧
      (∀ t, ∀ x ∈ C, Hom.toContinuousMap (φ t) x = x) ∧
        ∀ e ∈ K, range (Hom.toContinuousMap (φ 1 ≫ e)) ⊆ U := by
  have hev : Continuous fun p : D × (D ⟶ M) => Hom.toContinuousMap p.2 p.1 :=
    continuous_eval.comp
      (((continuous_hom_toContinuousMap D M).comp continuous_snd).prodMk continuous_fst)
  have hW : IsOpen {x : D | ∀ e ∈ K, Hom.toContinuousMap e x ∈ U} := by
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    exact hK.eventually_forall_of_forall_eventually fun e he =>
      (hU.preimage hev).mem_nhds (hx e he)
  obtain ⟨φ, h₀, hfix, h₁⟩ := hC _ hW fun x hx e he => h e he hx
  refine ⟨φ, h₀, hfix, fun e he => ?_⟩
  rintro _ ⟨x, rfl⟩
  rw [Hom.toContinuousMap_comp]
  exact h₁ ⟨x, rfl⟩ e he

/-! ### Boxes -/

/-- The open coordinate rectangle in the plane with corners `l` and `r`. -/
def planeBox (l r : Fin 2 → ℝ) : Set (plane.{u} s) :=
  {x | ∀ i, ModelDisk.toPlane x i ∈ Ioo (l i) (r i)}

theorem mem_planeBox {l r : Fin 2 → ℝ} {x : plane.{u} s} :
    x ∈ planeBox l r ↔ ∀ i, ModelDisk.toPlane x i ∈ Ioo (l i) (r i) :=
  Iff.rfl

theorem planeBox_inter (l r l' r' : Fin 2 → ℝ) :
    planeBox.{u} (s := s) l r ∩ planeBox l' r' =
      planeBox (fun i => max (l i) (l' i)) fun i => min (r i) (r' i) := by
  ext x
  simp only [mem_inter_iff, mem_planeBox, mem_Ioo, max_lt_iff, lt_min_iff, ← forall_and]
  exact forall_congr' fun i => by tauto

theorem isOpen_planeBox (l r : Fin 2 → ℝ) : IsOpen (planeBox.{u} (s := s) l r) := by
  have hc : ∀ i, Continuous fun x : plane.{u} s => ModelDisk.toPlane x i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp
      ModelDisk.continuous_toPlane
  simp only [planeBox, ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (hc i)

/-- The image of `x ↦ c + r arctan x` is the interval of radius `r π / 2` around `c`. -/
theorem range_arctanBox (c : ℝ) {r : ℝ} (hr : 0 < r) :
    range (IncreasingMap.arctanBox c hr : ℝ → ℝ) =
      Ioo (c - r * (Real.pi / 2)) (c + r * (Real.pi / 2)) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    change c + r * Real.arctan x ∈ _
    have := mul_lt_mul_of_pos_left (Real.arctan_lt_pi_div_two x) hr
    have := mul_lt_mul_of_pos_left (Real.neg_pi_div_two_lt_arctan x) hr
    constructor <;> linarith
  · rintro ⟨h₁, h₂⟩
    refine ⟨Real.tan ((y - c) / r), ?_⟩
    change c + r * Real.arctan (Real.tan ((y - c) / r)) = y
    rw [Real.arctan_tan]
    · field_simp
      ring
    · rw [lt_div_iff₀ hr]
      linarith
    · rw [div_lt_iff₀ hr]
      linarith

/-- A non-empty box of the plane is the image of the plane. -/
theorem exists_hom_range_eq_planeBox {l r : Fin 2 → ℝ}
    (h : (planeBox.{u} (s := s) l r).Nonempty) :
    ∃ j : plane.{u} s ⟶ plane.{u} s, range (Hom.toContinuousMap j) = planeBox l r := by
  obtain ⟨x, hx⟩ := h
  have hpos : ∀ i, 0 < (r i - l i) / Real.pi := fun i =>
    div_pos (sub_pos.2 ((hx i).1.trans (hx i).2)) Real.pi_pos
  let a : Fin 2 → IncreasingMap := fun i => IncreasingMap.arctanBox ((l i + r i) / 2) (hpos i)
  have hval : ∀ i, range (a i : ℝ → ℝ) = Ioo (l i) (r i) := fun i => by
    refine (range_arctanBox _ _).trans ?_
    have hπ : (r i - l i) / Real.pi * (Real.pi / 2) = (r i - l i) / 2 := by
      field_simp
    rw [hπ]
    congr 1 <;> ring
  have hj : ∀ y i, ModelDisk.toPlane (Hom.toContinuousMap (planeProdHom.{u} s (a 0) (a 1)) y) i =
      a i (ModelDisk.toPlane y i) := fun y i => by
    rw [toContinuousMap_planeProdHom, ModelDisk.toPlane_ofPlane]
    fin_cases i <;> simp [PlaneMap.prod]
  refine ⟨planeProdHom s (a 0) (a 1), Set.ext fun p => ⟨?_, fun hp => ?_⟩⟩
  · rintro ⟨y, rfl⟩ i
    rw [hj, ← hval i]
    exact mem_range_self _
  · choose q hq using fun i =>
      ((hval i).symm ▸ hp i : ModelDisk.toPlane p i ∈ range (a i : ℝ → ℝ))
    refine ⟨ModelDisk.ofPlane ((EuclideanSpace.equiv (Fin 2) ℝ).symm q), ?_⟩
    refine (ModelDisk.ofPlane_toPlane _).symm.trans
      ((congrArg ModelDisk.ofPlane (PiLp.ext fun i => ?_)).trans (ModelDisk.ofPlane_toPlane _))
    exact (hj _ i).trans (hq i)

/-- A point of an open subset of the plane lies in a box in it. -/
theorem exists_mem_planeBox_subset {O : Set (plane.{u} s)} (hO : IsOpen O) {x : plane.{u} s}
    (hx : x ∈ O) : ∃ l r : Fin 2 → ℝ, x ∈ planeBox l r ∧ planeBox l r ⊆ O := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hO.preimage ModelDisk.continuous_ofPlane.{u})
    (ModelDisk.toPlane x) hx
  refine ⟨fun i => ModelDisk.toPlane x i - ε / 2, fun i => ModelDisk.toPlane x i + ε / 2,
    fun i => ⟨by linarith, by linarith⟩, fun y hy => ?_⟩
  have hy' : ∀ i, |ModelDisk.toPlane y i - ModelDisk.toPlane x i| ≤ ε / 2 := fun i =>
    abs_le.2 ⟨by linarith [(hy i).1], by linarith [(hy i).2]⟩
  rw [← ModelDisk.ofPlane_toPlane y]
  refine hball ?_
  rw [Metric.mem_ball, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq,
    Real.sqrt_lt' hε]
  calc _ ≤ (ε / 2) ^ 2 + (ε / 2) ^ 2 := add_le_add
        (pow_le_pow_left₀ (abs_nonneg _) (hy' 0) 2) (pow_le_pow_left₀ (abs_nonneg _) (hy' 1) 2)
    _ < ε ^ 2 := by nlinarith

/-- A disjoint union of planes has a family of open subsets that is closed under intersection,
consists of images of disjoint unions of planes and is a basis for the finite subsets. -/
theorem IsDiskUnion.exists_box_family {D : Surface.{u} s} (hD : D.IsDiskUnion false) :
    ∃ B : Set (Opens D), (∀ V ∈ B, ∀ V' ∈ B, V ⊓ V' ∈ B) ∧
      (∀ V ∈ B, ∃ (D' : Surface.{u} s) (j : D' ⟶ D),
        D'.IsDiskUnion false ∧ range (Hom.toContinuousMap j) = V) ∧
      ∀ O : Set D, IsOpen O → ∀ P : Set D, P.Finite → P ⊆ O →
        ∃ V ∈ B, P ⊆ (V : Set D) ∧ (V : Set D) ⊆ O := by
  obtain ⟨k, φ, hS⟩ := hD.exists_isDisjointUnion
  have hdisj : Pairwise fun a a' => Disjoint (range (Hom.toContinuousMap (φ a)))
      (range (Hom.toContinuousMap (φ a'))) := hS.2.1
  have hinj := fun a => Hom.injective (φ a)
  let IsBox : Set D → Prop := fun b =>
    ∃ (a : Fin k) (l r : Fin 2 → ℝ), b = Hom.toContinuousMap (φ a) '' planeBox l r
  have hinter : ∀ b b', IsBox b → IsBox b' → (b ∩ b').Nonempty → IsBox (b ∩ b') := by
    rintro _ _ ⟨a, l, r, rfl⟩ ⟨a', l', r', rfl⟩ ⟨x, ⟨y, -, rfl⟩, ⟨y', -, hy'⟩⟩
    obtain rfl : a' = a := by
      by_contra h
      exact disjoint_left.1 (hdisj h) ⟨y', rfl⟩ ⟨y, hy'.symm⟩
    exact ⟨a', _, _, by rw [← image_inter (hinj a'), planeBox_inter]⟩
  refine ⟨{V | ∃ T : Set (Set D), T.Finite ∧ (∀ b ∈ T, IsBox b ∧ b.Nonempty) ∧
    T.PairwiseDisjoint id ∧ (V : Set D) = ⋃₀ T}, ?_, ?_, ?_⟩
  · rintro V ⟨T, hT, hTb, hTd, hV⟩ V' ⟨T', hT', hTb', hTd', hV'⟩
    refine ⟨{c ∈ image2 (· ∩ ·) T T' | c.Nonempty}, (hT.image2 _ hT').subset (sep_subset _ _),
      ?_, ?_, ?_⟩
    · rintro _ ⟨⟨b, hb, b', hb', rfl⟩, hne⟩
      exact ⟨hinter b b' (hTb b hb).1 (hTb' b' hb').1 hne, hne⟩
    · rintro _ ⟨⟨b, hb, b', hb', rfl⟩, -⟩ _ ⟨⟨c, hc, c', hc', rfl⟩, -⟩ hne
      rcases eq_or_ne b c with rfl | h
      · exact (hTd' hb' hc' fun e => hne (congrArg (b ∩ ·) e)).mono inter_subset_right
          inter_subset_right
      · exact (hTd hb hc h).mono inter_subset_left inter_subset_left
    · rw [Opens.coe_inf, hV, hV', sUnion_inter_sUnion]
      ext x
      simp only [mem_iUnion, mem_sUnion, mem_image2, exists_prop, Prod.exists,
        mem_prod, mem_inter_iff]
      constructor
      · rintro ⟨b, b', ⟨hb, hb'⟩, hxb, hxb'⟩
        exact ⟨b ∩ b', ⟨⟨b, hb, b', hb', rfl⟩, x, hxb, hxb'⟩, hxb, hxb'⟩
      · rintro ⟨_, ⟨⟨b, hb, b', hb', rfl⟩, -⟩, hxb, hxb'⟩
        exact ⟨b, b', ⟨hb, hb'⟩, hxb, hxb'⟩
  · rintro V ⟨T, hT, hTb, hTd, hV⟩
    obtain ⟨n, t, ht, hrange⟩ := hT.fin_param
    have hb : ∀ i, ∃ f : plane.{u} s ⟶ D, range (Hom.toContinuousMap f) = t i := fun i => by
      obtain ⟨⟨a, l, r, he⟩, hne⟩ := hTb (t i) (hrange ▸ mem_range_self i)
      obtain ⟨j, hj⟩ := exists_hom_range_eq_planeBox (l := l) (r := r)
        (image_nonempty.1 (he ▸ hne))
      refine ⟨j ≫ φ a, ?_⟩
      rw [Hom.toContinuousMap_comp, ContinuousMap.coe_comp, range_comp, hj, he]
    choose f hf using hb
    obtain ⟨D', j, hD', hj⟩ := exists_isDiskUnion_range_eq false f fun i i' hii' => by
      simp only [hf]
      exact hTd (hrange ▸ mem_range_self i) (hrange ▸ mem_range_self i') (ht.ne hii')
    refine ⟨D', j, hD', hj.trans ?_⟩
    simp only [hf, hV, ← hrange, sUnion_range]
  · intro O hO P hP hPO
    obtain ⟨W, hW, hWd⟩ := hP.t2_separation
    have hbox : ∀ p : P, ∃ b, IsBox b ∧ (p : D) ∈ b ∧ b ⊆ W p ∩ O := by
      rintro ⟨p, hp⟩
      obtain ⟨a, y, rfl⟩ := mem_iUnion.1
        (hS.2.2.1.symm ▸ mem_univ p : p ∈ ⋃ a, range ((forget s).map (φ a)))
      obtain ⟨l, r, hy, hsub⟩ := exists_mem_planeBox_subset
        (((hW _).2.inter hO).preimage (Hom.toContinuousMap (φ a)).continuous)
        (x := y) ⟨(hW _).1, hPO hp⟩
      exact ⟨_, ⟨a, l, r, rfl⟩, ⟨y, hy, rfl⟩, image_subset_iff.2 hsub⟩
    choose b hb hpb hbO using hbox
    have := hP.to_subtype
    have hopen : IsOpen (⋃₀ range b) := isOpen_sUnion <| by
      rintro _ ⟨p, rfl⟩
      obtain ⟨a, l, r, he⟩ := hb p
      exact he ▸ (Hom.isOpenEmbedding (φ a)).isOpenMap _ (isOpen_planeBox l r)
    refine ⟨⟨_, hopen⟩, ⟨range b, finite_range b, ?_, ?_, rfl⟩, fun p hp => ?_, ?_⟩
    · rintro _ ⟨p, rfl⟩
      exact ⟨hb p, p, hpb p⟩
    · rintro _ ⟨p, rfl⟩ _ ⟨p', rfl⟩ hne
      exact (hWd p.2 p'.2 fun e => hne (congrArg b (Subtype.ext e))).mono
        ((hbO p).trans inter_subset_left) ((hbO p').trans inter_subset_left)
    · exact ⟨_, ⟨⟨p, hp⟩, rfl⟩, hpb ⟨p, hp⟩⟩
    · rintro x ⟨_, ⟨p, rfl⟩, hx⟩
      exact (hbO p hx).2

/-- Finitely many points of an open subset of a surface that lie in embedded planes lie in a
disjoint union of planes embedded in the open subset. -/
theorem exists_isDiskUnion_of_finite {M : Surface.{u} s} {O : Set M} (hO : IsOpen O) {P : Set M}
    (hP : P.Finite) (hPO : P ⊆ O)
    (hplane : ∀ x ∈ P, ∃ f : plane.{u} s ⟶ M, x ∈ range (Hom.toContinuousMap f)) :
    ∃ (D : Surface.{u} s) (g : D ⟶ M), D.IsDiskUnion false ∧
      P ⊆ range (Hom.toContinuousMap g) ∧ range (Hom.toContinuousMap g) ⊆ O := by
  have hP' : (Subtype.val ⁻¹' P : Set M.planePoints).Finite :=
    hP.preimage Subtype.val_injective.injOn
  obtain ⟨D, κ, hD, hpts, hκ, hmem⟩ := exists_isDiskUnion_range_subset false
    (hO.preimage continuous_subtype_val : IsOpen (Subtype.val ⁻¹' O : Set M.planePoints))
    hP'.toFinset (by simpa using preimage_mono hPO)
  refine ⟨D, κ, hD, fun x hx => ?_, ?_⟩
  · obtain ⟨f, hf⟩ := hplane x hx
    obtain ⟨y, rfl⟩ := hf
    obtain ⟨ψ, z, hz⟩ := hmem ⟨Hom.toContinuousMap f y, mem_planePoints_iff.2 ⟨f, y, rfl⟩⟩
      (hP'.mem_toFinset.2 hx)
    refine ⟨Hom.toContinuousMap ψ z, ?_⟩
    rw [← ContinuousMap.comp_apply, ← Hom.toContinuousMap_comp]
    exact congrArg Subtype.val hz
  · rintro _ ⟨z, rfl⟩
    exact hκ ⟨⟨z, hpts z⟩, rfl⟩

end FactorizationHomology.Surface

end
