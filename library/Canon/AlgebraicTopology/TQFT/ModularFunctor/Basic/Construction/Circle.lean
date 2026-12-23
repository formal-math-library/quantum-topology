import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Defs
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

noncomputable section
open CategoryTheory Geometry Geometry.SimplicialComplex Set Topology TensorProduct
open ExtendedSurface ModularFunctor.LabelSet

namespace DijkgraafWitten

variable (n : ℕ) [NeZero n]

namespace Circle

lemma circ_fact (x : stdPLCircle) :
    (∀ j, 0 ≤ (x : Fin (2 + 1) →₀ ℝ) j) ∧
      (x : Fin (2 + 1) →₀ ℝ) 0 + (x : Fin (2 + 1) →₀ ℝ) 1 + (x : Fin (2 + 1) →₀ ℝ) 2 = 1 ∧
      ∃ k, (x : Fin (2 + 1) →₀ ℝ) k = 0 := by
  obtain ⟨s, hs, hx⟩ := mem_space_iff.1 x.2
  obtain ⟨t, ⟨htne, htu⟩, rfl⟩ := hs
  obtain ⟨k, hk⟩ : ∃ k, k ∉ t := by
    by_contra h
    push Not at h
    exact htu (Finset.eq_univ_iff_forall.2 h)
  let C : Set (Fin (2 + 1) →₀ ℝ) := {v | (∀ j, 0 ≤ v j) ∧ v 0 + v 1 + v 2 = 1 ∧ v k = 0}
  have hC : Convex ℝ C := by
    intro v hv w hw a b ha hb hab
    refine ⟨fun j => ?_, ?_, ?_⟩
    · simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hv.1 j)) (mul_nonneg hb (hw.1 j))
    · simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination a * hv.2.1 + b * hw.2.1 + hab
    · simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hv.2.2, hw.2.2, mul_zero, add_zero]
  have hsub : ((t.image fun i => Finsupp.single i (1 : ℝ) : Finset _) : Set _) ⊆ C := by
    intro v hv
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hv
    obtain ⟨i, hi, rfl⟩ := hv
    refine ⟨fun j => ?_, ?_, ?_⟩
    · simp only [Finsupp.single_apply]; split_ifs <;> norm_num
    · fin_cases i <;> simp
    · rw [Finsupp.single_apply, if_neg]; rintro rfl; exact hk hi
  obtain ⟨h1, h2, h3⟩ := convexHull_min hsub hC hx
  exact ⟨h1, h2, k, h3⟩

lemma mem_circ (v : Fin (2 + 1) →₀ ℝ) (h0 : ∀ j, 0 ≤ v j) (h1 : v 0 + v 1 + v 2 = 1) (k : Fin 3)
    (hk : v k = 0) : v ∈ (stdSimplexBoundary 2).space := by
  fin_cases k
  · have := lineMap_mem 1 2 (by decide) ⟨v 2, h0 2, by linarith [h0 0, h0 1]⟩
    convert this using 1
    ext i; fin_cases i <;> simp_all [AffineMap.lineMap_apply_module]; linarith
  · have := lineMap_mem 0 2 (by decide) ⟨v 2, h0 2, by linarith [h0 0, h0 1]⟩
    convert this using 1
    ext i; fin_cases i <;> simp_all [AffineMap.lineMap_apply_module]; linarith
  · have := lineMap_mem 0 1 (by decide) ⟨v 1, h0 1, by linarith [h0 0, h0 2]⟩
    convert this using 1
    ext i; fin_cases i <;> simp_all [AffineMap.lineMap_apply_module]; linarith

lemma continuous_crd (j : Fin (2 + 1)) :
    Continuous fun x : stdPLCircle => (x : Fin (2 + 1) →₀ ℝ) j :=
  (continuous_apply j).comp continuous_induced_dom

lemma continuous_circ {Z : Type} [TopologicalSpace Z] {f : Z → stdPLCircle}
    (hf : ∀ j, Continuous fun z => (f z : Fin (2 + 1) →₀ ℝ) j) : Continuous f :=
  continuous_induced_rng.2 (continuous_pi hf)

/-- the open star of the vertex j -/
def S (j : Fin (2 + 1)) : Set stdPLCircle := {x | 0 < (x : Fin (2 + 1) →₀ ℝ) j}

lemma isOpen_S (j : Fin (2 + 1)) : IsOpen (S j) := isOpen_lt continuous_const (continuous_crd j)

lemma iUnion_S : (⋃ j, S j) = univ := by
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨h0, h1, -⟩ := circ_fact x
  simp only [mem_iUnion, S, Set.mem_ofPred_eq]
  by_contra h
  push Not at h
  linarith [h 0, h 1, h 2]

lemma edge_apply (j k : Fin (2 + 1)) (h : j ≠ k) (t : unitInterval) :
    ((edge j k h t : stdPLCircle) : Fin (2 + 1) →₀ ℝ) =
      AffineMap.lineMap (Finsupp.single j (1 : ℝ)) (Finsupp.single k (1 : ℝ)) (t : ℝ) := rfl

lemma edge_symm (j k : Fin (2 + 1)) (h : j ≠ k) : edge k j h.symm = (edge j k h).symm := by
  refine Path.ext (funext fun t => Subtype.ext ?_)
  show _ = AffineMap.lineMap (Finsupp.single j (1 : ℝ)) (Finsupp.single k (1 : ℝ))
    ((unitInterval.symm t : unitInterval) : ℝ)
  rw [edge_apply, unitInterval.coe_symm_eq, AffineMap.lineMap_apply_one_sub]

lemma ev_edge_symm {A : Type} [AddCommGroup A] (ρ : Coc A stdPLCircle) (j k : Fin (2 + 1))
    (h : j ≠ k) : ev ρ (edge k j h.symm) = - ev ρ (edge j k h) := by
  rw [edge_symm, ev_symm]

lemma reflect_vtx (j : Fin (2 + 1)) : stdPLCircle.reflect (vtx j) = vtx (Equiv.swap 1 2 j) :=
  Subtype.ext (stdPLCircle.reflectLinear_single j)

lemma map_edge (j k : Fin (2 + 1)) (h : j ≠ k) :
    (edge j k h).map continuous_reflect = ((edge (Equiv.swap 1 2 j) (Equiv.swap 1 2 k)
      ((Equiv.swap 1 2).injective.ne h)).cast (reflect_vtx j) (reflect_vtx k)) := by
  refine Path.ext (funext fun t => Subtype.ext ?_)
  show stdPLCircle.reflectLinear (AffineMap.lineMap (Finsupp.single j (1 : ℝ))
    (Finsupp.single k (1 : ℝ)) (t : ℝ)) = _
  simp only [Path.cast_coe, edge_apply, AffineMap.lineMap_apply_module, map_add, map_smul,
    stdPLCircle.reflectLinear_single]

lemma ev_map_edge {A : Type} [AddCommGroup A] (ρ : Coc A stdPLCircle) (j k j' k' : Fin (2 + 1))
    (h : j ≠ k) (h' : j' ≠ k') (hj : Equiv.swap 1 2 j = j') (hk : Equiv.swap 1 2 k = k') :
    ev ρ ((edge j k h).map continuous_reflect) = ev ρ (edge j' k' h') := by
  subst hj hk
  rw [map_edge, ev_cast]

lemma edge_crd (j k : Fin (2 + 1)) (h : j ≠ k) (t : unitInterval) (i : Fin (2 + 1)) :
    ((edge j k h t : stdPLCircle) : Fin (2 + 1) →₀ ℝ) i =
      if i = j then 1 - (t : ℝ) else if i = k then (t : ℝ) else 0 := by
  rw [edge_apply, AffineMap.lineMap_apply_module]
  simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finsupp.single_apply]
  by_cases hj : i = j
  · subst hj; simp [Ne.symm h]
  · by_cases hk : i = k
    · subst hk; simp [hj, h]
    · simp [hj, hk, Ne.symm hj, Ne.symm hk]

lemma affine_mem (a b t : unitInterval) : (a : ℝ) + ((b : ℝ) - a) * t ∈ unitInterval := by
  obtain ⟨a, ha0, ha1⟩ := a
  obtain ⟨b, hb0, hb1⟩ := b
  obtain ⟨t, ht0, ht1⟩ := t
  constructor <;> simp only <;> nlinarith

/-- the piece of the edge j k between the parameters a and b -/
def sub (j k : Fin (2 + 1)) (h : j ≠ k) (a b : unitInterval) :
    Path (edge j k h a) (edge j k h b) where
  toFun t := edge j k h ⟨_, affine_mem a b t⟩
  continuous_toFun := (edge j k h).continuous.comp (by fun_prop)
  source' := by simp
  target' := by simp

/-- the parameter 1/2 -/
def hlf : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

lemma edge_split (j k : Fin (2 + 1)) (h : j ≠ k) :
    edge j k h = ((sub j k h 0 hlf).trans (sub j k h hlf 1)).cast (edge j k h).source.symm
      (edge j k h).target.symm := by
  refine Path.ext (funext fun t => ?_)
  rw [Path.cast_coe, Path.trans_apply]
  split_ifs with ht
  · show _ = edge j k h _
    congr 1; apply Subtype.ext; simp [hlf]
  · show _ = edge j k h _
    congr 1; apply Subtype.ext; simp [hlf]; ring

lemma ev_edge_split {A : Type} [AddCommGroup A] (ρ : Coc A stdPLCircle) (j k : Fin (2 + 1))
    (h : j ≠ k) : ev ρ (edge j k h) = ev ρ (sub j k h 0 hlf) + ev ρ (sub j k h hlf 1) := by
  conv_lhs => rw [edge_split]
  rw [ev_cast, ev_trans]

lemma range_sub_fst (j k : Fin (2 + 1)) (h : j ≠ k) : range (sub j k h 0 hlf) ⊆ S j := by
  rintro _ ⟨t, rfl⟩
  show 0 < ((edge j k h _ : stdPLCircle) : Fin (2 + 1) →₀ ℝ) j
  rw [edge_crd, if_pos rfl]
  simp only [hlf, Set.Icc.coe_zero, sub_zero, zero_add]
  nlinarith [t.2.2]

lemma range_sub_snd (j k : Fin (2 + 1)) (h : j ≠ k) : range (sub j k h hlf 1) ⊆ S k := by
  rintro _ ⟨t, rfl⟩
  show 0 < ((edge j k h _ : stdPLCircle) : Fin (2 + 1) →₀ ℝ) k
  rw [edge_crd, if_neg (Ne.symm h), if_pos rfl]
  simp only [hlf, Set.Icc.coe_one]
  nlinarith [t.2.1]

lemma S_inter (i j : Fin (2 + 1)) (hij : i ≠ j) (y : stdPLCircle) (hy : y ∈ S i ∩ S j) :
    (0 < (y : Fin (2 + 1) →₀ ℝ) 0 ↔ i = 0 ∨ j = 0) := by
  obtain ⟨-, -, k, hk⟩ := circ_fact y
  obtain ⟨hi, hj⟩ := hy
  simp only [S, Set.mem_ofPred_eq] at hi hj
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

/-- the local potentials of the cocycle with holonomy a -/
def pot {A : Type} [AddCommGroup A] (a : A) (i : Fin (2 + 1)) (x : stdPLCircle) : A :=
  if i = 2 ∧ 0 < (x : Fin (2 + 1) →₀ ℝ) 0 then a else 0

lemma locPot {A : Type} [AddCommGroup A] (a : A) : LocPot S (pot a) := by
  refine ⟨isOpen_S, iUnion_S, fun i j x hx => ⟨S i ∩ S j,
    ((isOpen_S i).inter (isOpen_S j)).mem_nhds hx, fun y hy => ?_⟩⟩
  by_cases hij : i = j
  · subst hij; simp
  · simp only [pot, S_inter i j hij y hy, S_inter i j hij x hx]

/-- the point (1 - u) x + u e_j -/
def cvec (j : Fin (2 + 1)) (u : ℝ) (x : stdPLCircle) : Fin (2 + 1) →₀ ℝ :=
  (1 - u) • (x : Fin (2 + 1) →₀ ℝ) + u • Finsupp.single j 1

lemma cvec_apply (j : Fin (2 + 1)) (u : ℝ) (x : stdPLCircle) (i : Fin (2 + 1)) :
    cvec j u x i = (1 - u) * (x : Fin (2 + 1) →₀ ℝ) i + u * (if j = i then 1 else 0) := by
  simp [cvec, Finsupp.single_apply]

lemma cvec_mem (j : Fin (2 + 1)) (u : ℝ) (hu : u ∈ unitInterval) (x : stdPLCircle)
    (hx : ∃ k, k ≠ j ∧ (x : Fin (2 + 1) →₀ ℝ) k = 0) :
    cvec j u x ∈ (stdSimplexBoundary 2).space := by
  obtain ⟨k, hkj, hk⟩ := hx
  obtain ⟨h0, h1, -⟩ := circ_fact x
  obtain ⟨hu0, hu1⟩ := hu
  refine mem_circ _ (fun i => ?_) ?_ k ?_
  · rw [cvec_apply]
    have := h0 i
    have : (0 : ℝ) ≤ if j = i then 1 else 0 := by split_ifs <;> norm_num
    nlinarith
  · simp only [cvec_apply]
    fin_cases j <;> simp <;> linear_combination (1 - u) * h1
  · rw [cvec_apply, hk, if_neg (Ne.symm hkj)]; ring

/-- any two paths in a set which is stable under the radial contraction to a vertex are
homotopic -/
lemma homotopic_of_cone (T : Set stdPLCircle) (j : Fin (2 + 1)) (hv : vtx j ∈ T)
    (hN : ∀ x ∈ T, ∃ k, k ≠ j ∧ (x : Fin (2 + 1) →₀ ℝ) k = 0)
    (hC : ∀ x ∈ T, ∀ u ∈ unitInterval, ∀ y : stdPLCircle,
      (y : Fin (2 + 1) →₀ ℝ) = cvec j u x → y ∈ T)
    {a b : stdPLCircle} (γ δ : Path a b) (hγ : range γ ⊆ T) (hδ : range δ ⊆ T) :
    γ.Homotopic δ := by
  let H : C(unitInterval × T, T) :=
    { toFun := fun p => ⟨⟨cvec j p.1 p.2, cvec_mem j p.1 p.1.2 p.2 (hN _ p.2.2)⟩,
        hC _ p.2.2 _ p.1.2 _ rfl⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_circ fun i => ?_) _
        simp only [cvec_apply]
        have := (continuous_crd i).comp (continuous_subtype_val.comp
          (continuous_snd (X := unitInterval) (Y := T)))
        fun_prop }
  have hH : (ContinuousMap.id T).Homotopic (ContinuousMap.const T ⟨vtx j, hv⟩) :=
    ⟨{ toContinuousMap := H
       map_zero_left := fun x => Subtype.ext (Subtype.ext (by simp [H, cvec]))
       map_one_left := fun x => Subtype.ext (Subtype.ext (by simp [H, cvec, vtx])) }⟩
  have : ContractibleSpace T :=
    (contractible_iff_id_nullhomotopic T).2 ⟨_, hH⟩
  have ha : a ∈ T := hγ ⟨0, γ.source⟩
  have hb : b ∈ T := hγ ⟨1, γ.target⟩
  let lift : ∀ (γ : Path a b), range γ ⊆ T → Path (⟨a, ha⟩ : T) ⟨b, hb⟩ := fun γ h =>
    { toFun := fun t => ⟨γ t, h ⟨t, rfl⟩⟩
      continuous_toFun := γ.continuous.subtype_mk _
      source' := Subtype.ext γ.source
      target' := Subtype.ext γ.target }
  have := (SimplyConnectedSpace.paths_homotopic (lift γ hγ) (lift δ hδ)).map
    ⟨Subtype.val, continuous_subtype_val⟩
  exact this

lemma crd_le_one (x : stdPLCircle) (i : Fin (2 + 1)) : (x : Fin (2 + 1) →₀ ℝ) i ≤ 1 := by
  obtain ⟨h0, h1, -⟩ := circ_fact x
  fin_cases i <;> simp <;> linarith [h0 0, h0 1, h0 2]

/-- some coordinate of x other than the j-th vanishes -/
def Near (j : Fin (2 + 1)) (x : stdPLCircle) : Prop := ∃ k, k ≠ j ∧ (x : Fin (2 + 1) →₀ ℝ) k = 0

lemma near_of_S {j : Fin (2 + 1)} {x : stdPLCircle} (hx : x ∈ S j) : Near j x := by
  obtain ⟨-, -, k, hk⟩ := circ_fact x
  refine ⟨k, fun h => ?_, hk⟩
  subst h
  exact (ne_of_gt hx) hk

lemma one_sub_mem (t : unitInterval) : 1 - (t : ℝ) ∈ unitInterval :=
  ⟨by linarith [t.2.2], by linarith [t.2.1]⟩

/-- the segment from the vertex j to y -/
def seg (j : Fin (2 + 1)) (y : stdPLCircle) (hy : Near j y) : Path (vtx j) y where
  toFun t := ⟨cvec j (1 - t) y, cvec_mem j _ (one_sub_mem t) y hy⟩
  continuous_toFun := continuous_circ fun i => by
    simp only [cvec_apply]
    fun_prop
  source' := Subtype.ext (by simp [cvec, vtx])
  target' := Subtype.ext (by simp [cvec])

/-- stability under the radial contraction to the vertex j -/
def Cone (T : Set stdPLCircle) (j : Fin (2 + 1)) : Prop :=
  ∀ x ∈ T, ∀ u ∈ unitInterval, ∀ y : stdPLCircle, (y : Fin (2 + 1) →₀ ℝ) = cvec j u x → y ∈ T

lemma range_seg {T : Set stdPLCircle} {j : Fin (2 + 1)} (hC : Cone T j) {y : stdPLCircle}
    (hyT : y ∈ T) (hy : Near j y) : range (seg j y hy) ⊆ T := by
  rintro _ ⟨t, rfl⟩
  exact hC y hyT _ (one_sub_mem t) _ rfl

lemma vtx_S (j : Fin (2 + 1)) : vtx j ∈ S j := by
  show 0 < (Finsupp.single j (1 : ℝ)) j
  simp

lemma cone_S (j : Fin (2 + 1)) : Cone (S j) j := by
  intro x hx u hu y hy
  show 0 < (y : Fin (2 + 1) →₀ ℝ) j
  rw [hy, cvec_apply, if_pos rfl]
  have := crd_le_one x j
  have hx' : 0 < (x : Fin (2 + 1) →₀ ℝ) j := hx
  nlinarith [hu.1, hu.2]

/-- the closed edge jk -/
def E (j k : Fin (2 + 1)) : Set stdPLCircle :=
  {x | ∀ i, i ≠ j → i ≠ k → (x : Fin (2 + 1) →₀ ℝ) i = 0}

lemma cone_E (j k m : Fin (2 + 1)) (hm : m = j ∨ m = k) : Cone (E j k) m := by
  intro x hx u hu y hy i hij hik
  rw [hy, cvec_apply, hx i hij hik, if_neg]
  · ring
  · rcases hm with rfl | rfl
    exacts [Ne.symm hij, Ne.symm hik]

lemma vtx_E (j k m : Fin (2 + 1)) (hm : m = j ∨ m = k) : vtx m ∈ E j k := by
  intro i hij hik
  show (Finsupp.single m (1 : ℝ)) i = 0
  rw [Finsupp.single_apply, if_neg]
  rcases hm with rfl | rfl
  exacts [Ne.symm hij, Ne.symm hik]

lemma third (j k : Fin (2 + 1)) (h : j ≠ k) : ∃ l, l ≠ j ∧ l ≠ k := by
  revert j k; decide

lemma near_E (j k m : Fin (2 + 1)) (h : j ≠ k) (hm : m = j ∨ m = k) (x : stdPLCircle)
    (hx : x ∈ E j k) : Near m x := by
  obtain ⟨l, hlj, hlk⟩ := third j k h
  refine ⟨l, ?_, hx l hlj hlk⟩
  rcases hm with rfl | rfl
  exacts [hlj, hlk]

lemma fin3_eq (i j k l : Fin (2 + 1)) (hij : i ≠ j) (hik : i ≠ k) (hlj : l ≠ j) (hlk : l ≠ k)
    (hjk : j ≠ k) : i = l := by
  revert i j k l; decide

lemma S_inter_E (j k : Fin (2 + 1)) (h : j ≠ k) (y : stdPLCircle) (hj : y ∈ S j)
    (hk : y ∈ S k) : y ∈ E j k := by
  intro i hij hik
  obtain ⟨-, -, l, hl⟩ := circ_fact y
  have hlj : l ≠ j := by rintro rfl; exact (ne_of_gt hj) hl
  have hlk : l ≠ k := by rintro rfl; exact (ne_of_gt hk) hl
  rwa [fin3_eq i j k l hij hik hlj hlk h]

lemma range_edge (j k : Fin (2 + 1)) (h : j ≠ k) : range (edge j k h) ⊆ E j k := by
  rintro _ ⟨t, rfl⟩ i hij hik
  rw [edge_crd, if_neg hij, if_neg hik]

variable {A : Type} [AddCommGroup A]

open scoped Classical in
/-- the potential on the star of j -/
def gs (ρ : Coc A stdPLCircle) (c : Fin (2 + 1) → A) (j : Fin (2 + 1)) (y : stdPLCircle) : A :=
  if h : y ∈ S j then c j + ev ρ (seg j y (near_of_S h)) else 0

lemma gs_path (ρ : Coc A stdPLCircle) (c : Fin (2 + 1) → A) (j : Fin (2 + 1))
    {a b : stdPLCircle} (γ : Path a b) (hγ : range γ ⊆ S j) :
    ev ρ γ = gs ρ c j b - gs ρ c j a := by
  have ha : a ∈ S j := hγ ⟨0, γ.source⟩
  have hb : b ∈ S j := hγ ⟨1, γ.target⟩
  have := ev_homotopic ρ (homotopic_of_cone (S j) j (vtx_S j) (fun x hx => near_of_S hx)
    (cone_S j) ((seg j a (near_of_S ha)).trans γ) (seg j b (near_of_S hb))
    (by rw [Path.trans_range]; exact union_subset (range_seg (cone_S j) ha _) hγ)
    (range_seg (cone_S j) hb _))
  rw [ev_trans] at this
  unfold gs
  rw [dif_pos ha, dif_pos hb, ← this]
  abel

lemma gs_eq (ρ : Coc A stdPLCircle) (c : Fin (2 + 1) → A)
    (hc : ∀ j k (h : j ≠ k), c k = c j + ev ρ (edge j k h)) {j k : Fin (2 + 1)}
    {y : stdPLCircle} (hj : y ∈ S j) (hk : y ∈ S k) : gs ρ c j y = gs ρ c k y := by
  by_cases h : j = k
  · subst h; rfl
  have hyE := S_inter_E j k h y hj hk
  have := ev_homotopic ρ (homotopic_of_cone (E j k) j (vtx_E j k j (Or.inl rfl))
    (near_E j k j h (Or.inl rfl)) (cone_E j k j (Or.inl rfl)) (seg j y (near_of_S hj))
    ((edge j k h).trans (seg k y (near_of_S hk))) (range_seg (cone_E j k j (Or.inl rfl)) hyE _)
    (by
      rw [Path.trans_range]
      exact union_subset (range_edge j k h) (range_seg (cone_E j k k (Or.inr rfl)) hyE _)))
  rw [ev_trans] at this
  unfold gs
  rw [dif_pos hj, dif_pos hk, this, hc j k h]
  abel

open scoped Classical in
/-- a star containing x -/
def jx (x : stdPLCircle) : Fin (2 + 1) := if x ∈ S 0 then 0 else if x ∈ S 1 then 1 else 2

lemma mem_jx (x : stdPLCircle) : x ∈ S (jx x) := by
  have : x ∈ ⋃ j, S j := by rw [iUnion_S]; trivial
  obtain ⟨j, hj⟩ := mem_iUnion.1 this
  unfold jx
  split_ifs with h0 h1
  · exact h0
  · exact h1
  · fin_cases j
    exacts [absurd hj h0, absurd hj h1, hj]

lemma ev_seg_vtx (ρ : Coc A stdPLCircle) (j : Fin (2 + 1)) (h : Near j (vtx j)) :
    ev ρ (seg j (vtx j) h) = 0 :=
  ev_const ρ _ fun t => Subtype.ext (by
    show cvec j (1 - t) (vtx j) = Finsupp.single j 1
    rw [cvec, vtx, ← add_smul]
    simp)

end Circle

namespace Circle
theorem circleGen (A : Type) [AddCommGroup A] (h : SubordEq A) : CircleGen A := by
  intro ρ hρ
  simp only [stdLoop, ev_trans] at hρ
  have h20 := eq_neg_of_add_eq_zero_right hρ
  have h10 := ev_edge_symm ρ 0 1 (by decide)
  have h21 := ev_edge_symm ρ 1 2 (by decide)
  have h02 := ev_edge_symm ρ 2 0 (by decide)
  let c : Fin (2 + 1) → A := ![0, ev ρ (edge 0 1 (by decide)),
    ev ρ (edge 0 1 (by decide)) + ev ρ (edge 1 2 (by decide))]
  have hc : ∀ j k (h : j ≠ k), c k = c j + ev ρ (edge j k h) := by
    intro j k hjk
    fin_cases j <;> fin_cases k <;> simp [c]
    all_goals first
      | exact absurd rfl hjk
      | (simp only [h02, h10, h21, h20]; abel)
  let g : stdPLCircle → A := fun x => gs ρ c (jx x) x
  refine ⟨g, ?_, ?_⟩
  · have h0 : jx (vtx 0) = 0 := by simp [jx, vtx_S 0]
    show gs ρ c (jx (vtx 0)) (vtx 0) = 0
    rw [h0]
    unfold gs
    rw [dif_pos (vtx_S 0), ev_seg_vtx]
    simp [c]
  · refine h stdPLCircle ρ (cob g) fun x => ⟨S (jx x),
      (isOpen_S _).mem_nhds (mem_jx x), fun a b γ hγ => ?_⟩
    rw [ev_cob, gs_path ρ c _ γ hγ]
    simp only [g, gs_eq ρ c hc (mem_jx a) (hγ ⟨0, γ.source⟩),
      gs_eq ρ c hc (mem_jx b) (hγ ⟨1, γ.target⟩)]
end Circle

namespace Circle
theorem circleEx (A : Type) [AddCommGroup A] (h : Integrate A) : CircleEx A := by
  intro a
  obtain ⟨ρ, hρ⟩ := h stdPLCircle (Fin (2 + 1)) S (pot a) (locPot a)
  refine ⟨ρ, ?_⟩
  simp only [stdLoop, ev_trans, ev_edge_split,
    hρ _ _ _ _ (range_sub_fst _ _ _), hρ _ _ _ _ (range_sub_snd _ _ _)]
  simp [pot, edge_crd, hlf]
end Circle

theorem loopReflect (A : Type) [AddCommGroup A] : LoopReflect A := by
  intro ρ
  show ev ρ (stdLoop.map continuous_reflect) = _
  simp only [stdLoop, Path.map_trans, ev_trans]
  rw [Circle.ev_map_edge ρ 0 1 0 2 (by decide) (by decide) rfl rfl,
    Circle.ev_map_edge ρ 1 2 2 1 (by decide) (by decide) rfl rfl,
    Circle.ev_map_edge ρ 2 0 1 0 (by decide) (by decide) rfl rfl,
    Circle.ev_edge_symm ρ 2 0 (by decide),
    Circle.ev_edge_symm ρ 1 2 (by decide), Circle.ev_edge_symm ρ 0 1 (by decide)]
  abel

end DijkgraafWitten
