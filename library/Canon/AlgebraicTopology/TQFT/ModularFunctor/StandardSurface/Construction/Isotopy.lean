import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Base
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.TotallySplit


noncomputable section
open Set Topology Complex ComplexConjugate ExtendedSurface ModularFunctor
open ModularFunctor.LabelSet
open scoped Real unitInterval Classical

namespace StandardSurfaceConstruction

open Raw

namespace Isotopy

theorem affInd {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : Fin 3 → E)
    (hv : Function.Injective v) (s : Finset E) (hs : ∀ i, v i ∈ s)
    (h1 : AffineIndependent ℝ (Subtype.val : ↥(s : Set E) → E)) : AffineIndependent ℝ v :=
  let e : Fin 3 ↪ ↥(s : Set E) :=
    ⟨fun i => ⟨v i, hs i⟩, fun _ _ hij => hv (congrArg Subtype.val hij)⟩
  h1.comp_embedding e

theorem chart_inj (Y : ExtendedSurface) (c : C(stdPLTriangle, Y.carrier))
    (hc : Y.IsPositiveChart c) : Function.Injective c := by
  obtain ⟨v, hv, hcv⟩ := hc
  have hf : Y.pl.complex.IsOrderedFace v := by
    by_contra h
    rw [Y.orientation.toFun_eq_zero v h] at hv
    exact absurd hv (by decide)
  have hai : AffineIndependent ℝ v := affInd v hf.1 _
    (fun i => Finset.mem_image_of_mem v (Finset.mem_univ i)) (Y.pl.complex.indep hf.2)
  intro x y hxy
  have h := congrArg (fun z => (Y.pl.homeo.symm z : EuclideanSpace ℝ (Fin Y.pl.N))) hxy
  simp only [hcv] at h
  have hx : ∑ i, (x : Fin (2 + 1) → ℝ) i = 1 := x.2.2
  have hy : ∑ i, (y : Fin (2 + 1) → ℝ) i = 1 := y.2.2
  have hw := (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ v).1 hai _ _ hx hy (by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hx,
      Finset.affineCombination_eq_linear_combination _ _ _ hy]
    exact h)
  exact Subtype.ext hw

end Isotopy


example : (Kn 1).pos ![vI 0 1, vS 0, vF] := Or.inl (Gen.s2 0)

example (n : ℕ) (j : Fin n) (θ : ℝ) :
    Pol n j θ 0 = modelParam n j (Circle.exp (π / 2 * θ)) := by
  unfold Pol modelParam; split_ifs <;> simp

theorem g0.pol_add_four (n : ℕ) (j : Fin n) (θ s : ℝ) : Pol n j (θ + 4) s = Pol n j θ s := by
  have h1 : Circle.exp (π / 2 * (θ + 4 + s)) = Circle.exp (π / 2 * (θ + s)) := by
    rw [show π / 2 * (θ + 4 + s) = π / 2 * (θ + s) + 2 * π by ring, Circle.exp_add,
      Circle.exp_two_pi, mul_one]
  have h2 : Circle.exp (π / 2 * (θ + 4 - s)) = Circle.exp (π / 2 * (θ - s)) := by
    rw [show π / 2 * (θ + 4 - s) = π / 2 * (θ - s) + 2 * π by ring, Circle.exp_add,
      Circle.exp_two_pi, mul_one]
  unfold Pol; rw [h1, h2]

example : Pol 3 0 1 1 = -(1 - dlt 3) := by
  have h : (Circle.exp (π / 2 * (1 + 1)) : ℂ) = -1 := by
    rw [show π / 2 * (1 + 1) = π by ring, Circle.coe_exp]; simp
  simp only [Pol, Fin.isValue, Fin.val_zero, if_true, h]; push_cast; ring

example : Pol 3 1 3 1 = modelCentre 3 1 - (modelRadius 3 + dlt 3) := by
  have h : (Circle.exp (π / 2 * (3 - 1)) : ℂ) = -1 := by
    rw [show π / 2 * (3 - 1) = π by ring, Circle.coe_exp]; simp
  have h1 : ((1 : Fin 3) : ℕ) ≠ 0 := by decide
  simp only [Pol, h1, if_false, h]; push_cast; simp; ring

example : Pol 3 2 1 1 = modelCentre 3 2 + (modelRadius 3 + dlt 3) ∧ (Pol 3 2 1 1).im = 0 := by
  have : Pol 3 2 1 1 = modelCentre 3 2 + (modelRadius 3 + dlt 3) := by
    have h1 : ((2 : Fin 3) : ℕ) ≠ 0 := by decide
    simp only [Pol, h1, if_false]; push_cast; simp
  refine ⟨this, ?_⟩
  rw [this]; simp [modelCentre]

example : Pol 3 0 3 1 = 1 - dlt 3 ∧ (Pol 3 0 3 1).im = 0 := by
  have h : Circle.exp (π / 2 * (3 + 1)) = 1 := by
    rw [show π / 2 * (3 + 1) = 2 * π by ring, Circle.exp_two_pi]
  have : Pol 3 0 3 1 = 1 - dlt 3 := by
    simp only [Pol, Fin.isValue, Fin.val_zero, if_true, h]; push_cast; simp
  refine ⟨this, ?_⟩
  rw [this]; simp

example (x : stdPLCircle) (hx : (x : Fin (2 + 1) →₀ ℝ) =
    (1 / 4 : ℝ) • Finsupp.single 0 1 + (3 / 4 : ℝ) • Finsupp.single 1 1) :
    circ x = Circle.exp (π / 2) := by
  have h2 : (x : Fin (2 + 1) →₀ ℝ) 2 = 0 := by rw [hx]; simp
  have h1 : (x : Fin (2 + 1) →₀ ℝ) 1 = 3 / 4 := by rw [hx]; simp
  unfold circ ang; rw [if_pos h2, h1]; congr 1; ring

theorem mapCrit (hL : IsoLaws) (hS : Shrink) : MapCrit := by
  rintro Y Z g hconn hinj ⟨c₀, c₀', hc₀, hc₀i, hc₀', hiso₀⟩ c hc hcinj
  obtain ⟨c₁, hc₁, hc₁i, hcc₁⟩ := (hS Y).2.1 c hc
  have : T2Space Z.carrier := (hL.2.2.2 Z).2
  have hinjc : InjOn g (range c) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
    exact congrArg c (hcinj hxy)
  have h1 : Iso (g.comp c) (g.comp c₁) :=
    hL.2.2.1 Y.carrier Z.carrier (range c) g c c₁ hinjc hcc₁
  have h2 : Iso (g.comp c₁) (g.comp c₀) :=
    hL.2.2.1 Y.carrier Z.carrier (intr Y) g c₁ c₀ hinj (hconn c₁ c₀ hc₁ hc₀ hc₁i hc₀i)
  exact ⟨c₀', hc₀', h1.trans (h2.trans hiso₀)⟩

theorem clauseOP (hS : Shrink) : ClauseOP := by
  intro Y Z g hg hcl c hc
  exact hcl c ((hS Y).1 c hc) (hg.comp (Isotopy.chart_inj Y c hc))

theorem idIso (hL : IsoLaws) : IdIso := by
  intro Y H hH h0 c hc
  have : T2Space Y.carrier := (hL.2.2.2 Y).2
  refine ⟨c, hc, Relation.ReflTransGen.single ⟨⟨fun p => H (σ p.1, c p.2),
    H.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
      (c.continuous.comp continuous_snd))⟩, fun t => ?_, fun x => ?_, fun x => ?_⟩⟩
  · exact (Continuous.isClosedEmbedding (f := fun x => H (σ t, c x)) (by fun_prop)
      ((hH _).comp (Isotopy.chart_inj Y c hc))).isEmbedding
  · simp
  · simp [h0]

namespace Affine

lemma chart_indep {Y : ExtendedSurface} {v : Fin (2 + 1) → EuclideanSpace ℝ (Fin Y.pl.N)}
    (hv : Y.orientation.toFun v = 1) :
    Function.Injective v ∧ Finset.univ.image v ∈ Y.pl.complex.faces ∧ AffineIndependent ℝ v := by
  have hf : Y.pl.complex.IsOrderedFace v := by
    by_contra h; rw [Y.orientation.toFun_eq_zero v h] at hv; exact absurd hv (by decide)
  refine ⟨hf.1, hf.2, ?_⟩
  have hi := Y.pl.complex.indep hf.2
  let e : Fin (2 + 1) ↪ (Finset.univ.image v : Set _) :=
    ⟨fun i => ⟨v i, by simp⟩, fun i j h => hf.1 (congrArg Subtype.val h)⟩
  exact hi.comp_embedding e

lemma bary_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v : Fin (2 + 1) → E}
    (hv : AffineIndependent ℝ v) {w w' : Fin (2 + 1) → ℝ} (hw : ∑ i, w i = 1)
    (hw' : ∑ i, w' i = 1) (h : ∑ i, w i • v i = ∑ i, w' i • v i) : w = w' := by
  rw [affineIndependent_iff_eq_of_fintype_affineCombination_eq] at hv
  apply hv w w' hw hw'
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw,
    Finset.affineCombination_eq_linear_combination _ _ _ hw', h]

lemma chart_inj {Y : ExtendedSurface} {c₀ : C(stdPLTriangle, Y.carrier)}
    (h : Y.IsPositiveChart c₀) : Function.Injective c₀ := by
  obtain ⟨v, hv, hc⟩ := h
  intro x y hxy
  have h1 := hc x; have h2 := hc y
  rw [hxy, h2] at h1
  exact Subtype.ext (bary_eq (chart_indep hv).2.2 y.2.2 x.2.2 h1).symm

lemma chart_intr {Y : ExtendedSurface} {c₀ : C(stdPLTriangle, Y.carrier)}
    (h : Y.IsPositiveChart c₀) (y : stdPLTriangle) (hy : ∀ j, 0 < (y : Fin (2 + 1) → ℝ) j) :
    c₀ y ∈ intr Y := by
  obtain ⟨v, hv, hc⟩ := h
  obtain ⟨-, hs, hind⟩ := chart_indep hv
  intro hmem
  rw [Y.iUnion_range_param] at hmem
  obtain ⟨x, hx, hxe⟩ := hmem
  have hxv : (x : EuclideanSpace ℝ (Fin Y.pl.N)) = ∑ i, (y : Fin (2 + 1) → ℝ) i • v i := by
    rw [← hc y, ← hxe, Homeomorph.symm_apply_apply]
  obtain ⟨t, ht, hxt⟩ := (Geometry.SimplicialComplex.mem_space_iff).1 hx
  obtain ⟨ht0, u, -, htu, hu, -⟩ := ht
  have hxs : (x : EuclideanSpace ℝ (Fin Y.pl.N)) ∈
      convexHull ℝ ((Finset.univ.image v : Finset _) : Set _) := by
    rw [hxv]
    refine (convex_convexHull ℝ _).sum_mem (fun i _ => y.2.1 i) y.2.2 fun i _ => ?_
    exact subset_convexHull ℝ _ (by simp)
  have hin := Y.pl.complex.inter_subset_convexHull hs ht0 ⟨hxs, hxt⟩
  obtain ⟨k, hk⟩ : ∃ k, v k ∉ t := by
    by_contra hall; simp only [not_exists, not_not] at hall
    have : (Finset.univ.image v).card ≤ t.card :=
      Finset.card_le_card fun z hz => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz; exact hall i
    rw [Finset.card_image_of_injective _ (chart_indep hv).1] at this
    have := Finset.card_le_card htu
    simp at *; omega
  have hsub : ((Finset.univ.image v ∩ t : Finset _) : Set _) ⊆ v '' {i | i ≠ k} := by
    intro z hz
    simp only [Finset.coe_inter, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_inter_iff, Set.mem_range, Finset.mem_coe] at hz
    obtain ⟨⟨i, rfl⟩, hzt⟩ := hz
    exact ⟨i, fun hik => hk (hik ▸ hzt), rfl⟩
  have hm := (convexHull_subset_affineSpan _).trans (affineSpan_mono ℝ hsub)
    (by rw [Finset.coe_inter]; exact hin)
  rw [hxv] at hm
  have hy2 : ∑ i, (y : Fin (2 + 1) → ℝ) i = 1 := stdSimplex.sum_eq_one y
  have hm2 : Finset.univ.affineCombination ℝ v (y : Fin (2 + 1) → ℝ) ∈
      affineSpan ℝ (v '' {i | i ≠ k}) := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hy2]; exact hm
  have := hind.eq_zero_of_affineCombination_mem_affineSpan hy2 hm2 (Finset.mem_univ k)
    (by simp)
  exact (hy k).ne' this

def Good (Q : (Fin 3 → Fin 3 → ℝ)) : Prop :=
  (∀ i j, 0 < Q i j) ∧ (∀ i, ∑ j, Q i j = 1) ∧ 0 < Matrix.det Q

lemma sum_smul_apply (Q : (Fin 3 → Fin 3 → ℝ)) (z : Fin 3 → ℝ) (j : Fin 3) :
    (∑ i, z i • Q i) j = ∑ i, z i * Q i j := by
  rw [Finset.sum_apply]; simp only [Pi.smul_apply, smul_eq_mul]

lemma affPt_mem (Q : (Fin 3 → Fin 3 → ℝ)) (hQ : Good Q) (x : stdPLTriangle) :
    (∑ i, (x : Fin 3 → ℝ) i • Q i) ∈ stdSimplex ℝ (Fin 3) := by
  refine ⟨fun j => ?_, ?_⟩
  · rw [sum_smul_apply]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (x.2.1 i) (hQ.1 i j).le
  · show ∑ j, (∑ i, (x : Fin 3 → ℝ) i • Q i) j = 1
    calc ∑ j, (∑ i, (x : Fin 3 → ℝ) i • Q i) j = ∑ j, ∑ i, (x : Fin 3 → ℝ) i * Q i j :=
          Finset.sum_congr rfl fun j _ => sum_smul_apply Q _ j
      _ = ∑ i, ∑ j, (x : Fin 3 → ℝ) i * Q i j := Finset.sum_comm
      _ = ∑ i, (x : Fin 3 → ℝ) i :=
          Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, hQ.2.1, mul_one]
      _ = 1 := stdSimplex.sum_eq_one x

def affPt (Q : (Fin 3 → Fin 3 → ℝ)) (hQ : Good Q) (x : stdPLTriangle) : stdPLTriangle :=
  ⟨∑ i, (x : Fin 3 → ℝ) i • Q i, affPt_mem Q hQ x⟩

lemma affPt_pos (Q : (Fin 3 → Fin 3 → ℝ)) (hQ : Good Q) (x : stdPLTriangle) (j : Fin 3) :
    0 < (affPt Q hQ x : Fin 3 → ℝ) j := by
  change 0 < (∑ i, (x : Fin 3 → ℝ) i • Q i) j
  rw [sum_smul_apply]
  obtain ⟨i, hi⟩ : ∃ i, 0 < (x : Fin 3 → ℝ) i := by
    by_contra h; simp only [not_exists, not_lt] at h
    have := stdSimplex.sum_eq_one x
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two] at this
    linarith [h 0, h 1, h 2]
  exact Finset.sum_pos' (fun i _ => mul_nonneg (x.2.1 i) (hQ.1 i j).le)
    ⟨i, Finset.mem_univ _, mul_pos hi (hQ.1 i j)⟩

lemma affPt_inj (Q : (Fin 3 → Fin 3 → ℝ)) (hQ : Good Q) :
    Function.Injective (affPt Q hQ) := by
  intro x x' h
  have hu : IsUnit (show Matrix (Fin 3) (Fin 3) ℝ from Q) :=
    (Matrix.isUnit_iff_isUnit_det _).2 hQ.2.2.ne'.isUnit
  have hv := Matrix.vecMul_injective_iff_isUnit.2 hu
  have e : ∀ z : Fin 3 → ℝ, (∑ i, z i • Q i) = Matrix.vecMul z Q := fun z => by
    ext j; rw [sum_smul_apply]; simp [Matrix.vecMul, dotProduct]
  apply Subtype.ext; apply hv
  have h2 := congrArg Subtype.val h
  simp only [affPt] at h2
  rw [e, e] at h2; exact h2

lemma affPt_cont (M : ℝ → (Fin 3 → Fin 3 → ℝ)) (hM : Continuous M) :
    Continuous fun p : unitInterval × stdPLTriangle =>
      ∑ i, (p.2 : Fin 3 → ℝ) i • M (p.1 : ℝ) i := by
  have hcoe : Continuous fun s : stdPLTriangle => (s : Fin 3 → ℝ) := continuous_subtype_val
  refine continuous_finsetSum _ fun i _ => ?_
  refine Continuous.smul (f := fun p : unitInterval × stdPLTriangle => (p.2 : Fin 3 → ℝ) i)
    (g := fun p : unitInterval × stdPLTriangle => M (p.1 : ℝ) i) ?_ ?_
  · exact (continuous_apply i).comp (hcoe.comp continuous_snd)
  · exact (continuous_apply i).comp (hM.comp (continuous_subtype_val.comp continuous_fst))

lemma step {Y : ExtendedSurface} [T2Space Y.carrier] {c₀ : C(stdPLTriangle, Y.carrier)}
    (h₀ : Y.IsPositiveChart c₀) (M : ℝ → (Fin 3 → Fin 3 → ℝ)) (hM : Continuous M)
    (hG : ∀ t ∈ Icc (0 : ℝ) 1, Good (M t)) (c c' : C(stdPLTriangle, Y.carrier))
    (hc : ∀ x y : stdPLTriangle, (y : Fin 3 → ℝ) = ∑ i, (x : Fin 3 → ℝ) i • M 0 i → c x = c₀ y)
    (hc' : ∀ x y : stdPLTriangle, (y : Fin 3 → ℝ) = ∑ i, (x : Fin 3 → ℝ) i • M 1 i →
      c' x = c₀ y) :
    IsoStep (intr Y) c c' := by
  let F : unitInterval × stdPLTriangle → stdPLTriangle := fun p =>
    affPt (M p.1) (hG p.1 p.1.2) p.2
  have hF : Continuous F := (affPt_cont M hM).subtype_mk _
  refine ⟨⟨fun p => c₀ (F p), c₀.continuous.comp hF⟩, fun t => ?_, fun x => ?_, fun x => ?_,
    fun t x => chart_intr h₀ _ (affPt_pos _ _ _)⟩
  · have hinj : Function.Injective fun x => c₀ (F (t, x)) := fun x x' h =>
      affPt_inj _ _ (chart_inj h₀ h)
    exact (Continuous.isClosedEmbedding (by fun_prop) hinj).isEmbedding
  · exact (hc x _ rfl).symm
  · exact (hc' x _ rfl).symm

def Jn (Y : ExtendedSurface) (c₀ : C(stdPLTriangle, Y.carrier))
    (Q Q' : (Fin 3 → Fin 3 → ℝ)) : Prop :=
  ∀ c c' : C(stdPLTriangle, Y.carrier),
    (∀ x y : stdPLTriangle, (y : Fin 3 → ℝ) = ∑ i, (x : Fin 3 → ℝ) i • Q i → c x = c₀ y) →
    (∀ x y : stdPLTriangle, (y : Fin 3 → ℝ) = ∑ i, (x : Fin 3 → ℝ) i • Q' i → c' x = c₀ y) →
    IsoIn (intr Y) c c'

lemma jn_path {Y : ExtendedSurface} [T2Space Y.carrier] {c₀ : C(stdPLTriangle, Y.carrier)}
    (h₀ : Y.IsPositiveChart c₀) (M : ℝ → (Fin 3 → Fin 3 → ℝ)) (hM : Continuous M)
    (hG : ∀ t ∈ Icc (0 : ℝ) 1, Good (M t)) : Jn Y c₀ (M 0) (M 1) :=
  fun c c' hc hc' => Relation.ReflTransGen.single (step h₀ M hM hG c c' hc hc')

lemma jn_trans {Y : ExtendedSurface} {c₀ : C(stdPLTriangle, Y.carrier)}
    {Q Q' Q'' : (Fin 3 → Fin 3 → ℝ)} (hQ' : Good Q') (h1 : Jn Y c₀ Q Q')
    (h2 : Jn Y c₀ Q' Q'') : Jn Y c₀ Q Q'' := by
  intro c c'' hc hc''
  let m : C(stdPLTriangle, Y.carrier) :=
    c₀.comp ⟨affPt Q' hQ', ((affPt_cont (fun _ => Q') continuous_const).comp
      (Continuous.prodMk_right (0 : unitInterval))).subtype_mk _⟩
  have hm : ∀ x y : stdPLTriangle, (y : Fin 3 → ℝ) = ∑ i, (x : Fin 3 → ℝ) i • Q' i →
      m x = c₀ y := fun x y h => by
    change c₀ (affPt Q' hQ' x) = c₀ y
    congr 1; exact Subtype.ext h.symm
  exact (h1 c m hc hm).trans (h2 m c'' hm hc'')

lemma jn_symm (hL : IsoLaws) {Y : ExtendedSurface} {c₀ : C(stdPLTriangle, Y.carrier)}
    {Q Q' : (Fin 3 → Fin 3 → ℝ)} (h : Jn Y c₀ Q Q') : Jn Y c₀ Q' Q :=
  fun c c' hc hc' => (hL.1 _ _ _ _ (h c' c hc' hc)).1

lemma jn_path' {Y : ExtendedSurface} [T2Space Y.carrier] {c₀ : C(stdPLTriangle, Y.carrier)}
    (h₀ : Y.IsPositiveChart c₀) (M : ℝ → Fin 3 → Fin 3 → ℝ) (hM : Continuous M)
    (hG : ∀ t ∈ Icc (0 : ℝ) 1, Good (M t)) (Q Q' : Fin 3 → Fin 3 → ℝ) (e0 : M 0 = Q)
    (e1 : M 1 = Q') : Jn Y c₀ Q Q' ∧ Good Q' := by
  subst e0 e1
  exact ⟨jn_path h₀ M hM hG, hG 1 ⟨zero_le_one, le_rfl⟩⟩

def tri (G : Fin 3 → ℝ) (a b c d : ℝ) : Fin 3 → Fin 3 → ℝ :=
  fun i j => G j + ![![-(a + c), -(b + d), a + b + c + d], ![a, b, -a - b], ![c, d, -c - d]] i j

lemma tri_det (G : Fin 3 → ℝ) (a b c d : ℝ) (hG : G 0 + G 1 + G 2 = 1) :
    Matrix.det (tri G a b c d) = 3 * (a * d - b * c) := by
  have h2 : G 2 = 1 - G 0 - G 1 := by linarith
  rw [show Matrix.det (tri G a b c d) = Matrix.det (Matrix.of (tri G a b c d)) from rfl,
    Matrix.det_fin_three]
  simp [tri, h2]; ring

lemma tri_good (G : Fin 3 → ℝ) (a b c d : ℝ) (hG : G 0 + G 1 + G 2 = 1)
    (hd : 0 < a * d - b * c) (hp : ∀ i j, 0 < tri G a b c d i j) : Good (tri G a b c d) := by
  refine ⟨hp, fun i => ?_, by rw [tri_det _ _ _ _ _ hG]; linarith⟩
  fin_cases i <;> simp [tri, Fin.sum_univ_three] <;> linarith

lemma tri_cont {G : ℝ → Fin 3 → ℝ} {a b c d : ℝ → ℝ} (hG : Continuous G) (ha : Continuous a)
    (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) :
    Continuous fun t => tri (G t) (a t) (b t) (c t) (d t) := by
  have hG' : ∀ j, Continuous fun t => G t j := fun j => (continuous_apply j).comp hG
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [tri] <;> fun_prop

def ctr : Fin 3 → ℝ := fun _ => 1 / 3

lemma small_pos (a b c d : ℝ) (ha : |a| ≤ 1 / 20) (hb : |b| ≤ 1 / 20) (hc : |c| ≤ 1 / 20)
    (hd : |d| ≤ 1 / 20) (i j : Fin 3) : 0 < tri ctr a b c d i j := by
  rw [abs_le] at ha hb hc hd
  fin_cases i <;> fin_cases j <;> simp [tri, ctr] <;> linarith

lemma conv_le {x y t : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    |(1 - t) * x + t * y| ≤ 1 := by
  rw [abs_le] at *; obtain ⟨h0, h1⟩ := ht
  constructor <;> nlinarith

lemma eps_le {x : ℝ} (hx : |x| ≤ 1) : |1 / 20 * x| ≤ 1 / 20 := by
  rw [abs_mul]; norm_num; linarith

def R (u v : ℝ) : Fin 3 → Fin 3 → ℝ := tri ctr (1 / 20 * u) (1 / 20 * v) (1 / 20 * -v) (1 / 20 * u)

lemma ctr_sum : ctr 0 + ctr 1 + ctr 2 = 1 := by simp [ctr]; norm_num

lemma seg4 {Y : ExtendedSurface} [T2Space Y.carrier] {c₀ : C(stdPLTriangle, Y.carrier)}
    (h₀ : Y.IsPositiveChart c₀) (u v u' v' : ℝ) (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hu' : |u'| ≤ 1)
    (hv' : |v'| ≤ 1)
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, 0 < ((1 - t) * u + t * u') ^ 2 + ((1 - t) * v + t * v') ^ 2) :
    Jn Y c₀ (R u v) (R u' v') ∧ Good (R u' v') := by
  have hM : Continuous fun t : ℝ => R ((1 - t) * u + t * u') ((1 - t) * v + t * v') := by
    unfold R
    exact tri_cont continuous_const (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  refine jn_path' h₀ _ hM (fun t ht => ?_) _ _ (by simp) (by simp)
  have h1 := conv_le hu hu' ht
  have h2 := conv_le hv hv' ht
  refine tri_good _ _ _ _ _ ctr_sum ?_ (small_pos _ _ _ _ (eps_le h1) (eps_le h2)
    (eps_le (by rw [abs_neg]; exact h2)) (eps_le h1))
  have := hne t ht
  nlinarith

lemma pos_sq {X Y : ℝ} (h : X ≠ 0 ∨ Y ≠ 0) : 0 < X ^ 2 + Y ^ 2 := by
  rcases h with h | h
  · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; positivity
  · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; positivity

lemma toR10 {Y : ExtendedSurface} [T2Space Y.carrier] {c₀ : C(stdPLTriangle, Y.carrier)}
    (h₀ : Y.IsPositiveChart c₀) (u v : ℝ) (hu : |u| ≤ 1) (hv : |v| ≤ 1) (h : u ≠ 0 ∨ v ≠ 0) :
    Jn Y c₀ (R u v) (R 1 0) := by
  have h1 : |(1 : ℝ)| ≤ 1 := by simp
  have h0 : |(0 : ℝ)| ≤ 1 := by simp
  by_cases hc : v ≠ 0 ∨ 0 < u
  · refine (seg4 h₀ u v 1 0 hu hv h1 h0 fun t ht => pos_sq ?_).1
    obtain ⟨t0, t1⟩ := ht
    rcases hc with hc | hc
    · by_cases ht1 : t = 1
      · left; subst ht1; simp
      · right; simp only [mul_zero, add_zero]
        exact mul_ne_zero (sub_ne_zero.2 (Ne.symm ht1)) hc
    · left; rcases t0.lt_or_eq with t0 | t0
      · nlinarith
      · subst t0; simpa using hc.ne'
  · simp only [not_or, not_lt, not_not] at hc
    have hu0 : u ≠ 0 := by rcases h with h | h; exact h; exact absurd hc.1 h
    have a := seg4 h₀ u v 0 1 hu hv h0 h1 fun t ht => pos_sq (by
      rcases ht.1.lt_or_eq with t0 | t0
      · right; rw [hc.1]; simp; exact t0.ne'
      · left; subst t0; simpa using hu0)
    have b := seg4 h₀ 0 1 1 0 h0 h1 h1 h0 fun t ht => pos_sq (by
      rcases ht.1.lt_or_eq with t0 | t0
      · left; simp; exact t0.ne'
      · right; subst t0; simp)
    exact jn_trans a.2 a.1 b.1

def cen (P : Fin 3 → Fin 3 → ℝ) : Fin 3 → ℝ := fun j => (P 0 j + P 1 j + P 2 j) / 3

lemma tri_decomp (P : Fin 3 → Fin 3 → ℝ) (hP : ∀ i, ∑ j, P i j = 1) :
    P = tri (cen P) (P 1 0 - cen P 0) (P 1 1 - cen P 1) (P 2 0 - cen P 0) (P 2 1 - cen P 1) := by
  have h0 := hP 0; have h1 := hP 1; have h2 := hP 2
  simp only [Fin.sum_univ_three] at h0 h1 h2
  funext i j; fin_cases i <;> fin_cases j <;> simp [tri, cen] <;> linarith

lemma cvx_pos {A B t : ℝ} (hA : 0 < A) (hB : 0 < B) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < (1 - t) * A + t * B := by
  obtain ⟨h0, h1⟩ := ht
  rcases le_total A B with h | h <;>
    nlinarith [mul_nonneg h0 (sub_nonneg.2 h), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h)]

lemma toStd' {Y : ExtendedSurface} [T2Space Y.carrier] {c₀ : C(stdPLTriangle, Y.carrier)}
    (h₀ : Y.IsPositiveChart c₀) (G : Fin 3 → ℝ) (a b c d : ℝ) (hGs : G 0 + G 1 + G 2 = 1)
    (hGp : ∀ j, 0 < G j) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) (hd : |d| ≤ 1)
    (hdet : 0 < a * d - b * c) (hp : ∀ i j, 0 < tri G a b c d i j) :
    Jn Y c₀ (tri G a b c d) (R 1 0) := by
  have e1 : ∀ s i j, tri G (s * a) (s * b) (s * c) (s * d) i j =
      (1 - s) * G j + s * tri G a b c d i j := by
    intro s i j; fin_cases i <;> fin_cases j <;> simp [tri] <;> ring
  have p1 : ∀ s, 0 ≤ 1 - s → 0 < s → ∀ i j, 0 < tri G (s * a) (s * b) (s * c) (s * d) i j :=
    fun s h1 h2 i j => by
      rw [e1]; exact add_pos_of_nonneg_of_pos (mul_nonneg h1 (hGp j).le) (mul_pos h2 (hp i j))
  have S1 := jn_path' h₀ (fun t => tri G ((1 - t * (19 / 20)) * a) ((1 - t * (19 / 20)) * b)
      ((1 - t * (19 / 20)) * c) ((1 - t * (19 / 20)) * d))
    (tri_cont continuous_const (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
    (fun t ht => tri_good _ _ _ _ _ hGs
      (by
        rw [show (1 - t * (19 / 20)) * a * ((1 - t * (19 / 20)) * d) -
          (1 - t * (19 / 20)) * b * ((1 - t * (19 / 20)) * c) =
          (1 - t * (19 / 20)) ^ 2 * (a * d - b * c) by ring]
        exact mul_pos (pow_pos (by nlinarith [ht.2]) 2) hdet)
      (p1 _ (by nlinarith [ht.1]) (by nlinarith [ht.2])))
    (tri G a b c d) (tri G (1 / 20 * a) (1 / 20 * b) (1 / 20 * c) (1 / 20 * d))
    (by simp) (by norm_num)
  have e2 : ∀ (t x y z w : ℝ) i j, tri (fun j => (1 - t) * G j + t * ctr j) x y z w i j =
      (1 - t) * tri G x y z w i j + t * tri ctr x y z w i j := by
    intro t x y z w i j; fin_cases i <;> fin_cases j <;> simp [tri] <;> ring
  have hab := eps_le ha; have hbb := eps_le hb; have hcb := eps_le hc; have hdb := eps_le hd
  have S2 := jn_path' h₀ (fun t => tri (fun j => (1 - t) * G j + t * ctr j)
      (1 / 20 * a) (1 / 20 * b) (1 / 20 * c) (1 / 20 * d))
    (tri_cont (by fun_prop) continuous_const continuous_const continuous_const continuous_const)
    (fun t ht => tri_good _ _ _ _ _
      (by simp only [ctr]; linear_combination (1 - t) * hGs)
      (by nlinarith)
      (fun i j => by
        rw [e2]
        exact cvx_pos (p1 _ (by norm_num) (by norm_num) i j)
          (small_pos _ _ _ _ hab hbb hcb hdb i j) ht))
    (tri G (1 / 20 * a) (1 / 20 * b) (1 / 20 * c) (1 / 20 * d))
    (tri ctr (1 / 20 * a) (1 / 20 * b) (1 / 20 * c) (1 / 20 * d)) (by simp) (by simp)
  have hα₁ : |(a + d) / 2| ≤ 1 := by rw [abs_le] at *; constructor <;> linarith
  have hα₂ : |(b - c) / 2| ≤ 1 := by rw [abs_le] at *; constructor <;> linarith
  have hα₂' : |-((b - c) / 2)| ≤ 1 := by rwa [abs_neg]
  have S3 := jn_path' h₀ (fun t => tri ctr (1 / 20 * ((1 - t) * a + t * ((a + d) / 2)))
      (1 / 20 * ((1 - t) * b + t * ((b - c) / 2))) (1 / 20 * ((1 - t) * c + t * -((b - c) / 2)))
      (1 / 20 * ((1 - t) * d + t * ((a + d) / 2))))
    (tri_cont continuous_const (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
    (fun t ht => tri_good _ _ _ _ _ ctr_sum
      (by
        have key : ((1 - t) * a + t * ((a + d) / 2)) * ((1 - t) * d + t * ((a + d) / 2)) -
            ((1 - t) * b + t * ((b - c) / 2)) * ((1 - t) * c + t * -((b - c) / 2)) =
            (a * d - b * c) + (1 - (1 - t) ^ 2) * (((a - d) / 2) ^ 2 + ((b + c) / 2) ^ 2) := by
          ring
        have hk : 0 ≤ 1 - (1 - t) ^ 2 := by nlinarith [ht.1, ht.2]
        have hq : 0 ≤ ((a - d) / 2) ^ 2 + ((b + c) / 2) ^ 2 := by positivity
        nlinarith [mul_nonneg hk hq, key])
      (small_pos _ _ _ _ (eps_le (conv_le ha hα₁ ht)) (eps_le (conv_le hb hα₂ ht))
        (eps_le (conv_le hc hα₂' ht)) (eps_le (conv_le hd hα₁ ht))))
    (tri ctr (1 / 20 * a) (1 / 20 * b) (1 / 20 * c) (1 / 20 * d))
    (R ((a + d) / 2) ((b - c) / 2)) (by simp) (by simp [R])
  have hne : (a + d) / 2 ≠ 0 ∨ (b - c) / 2 ≠ 0 := by
    by_contra hh; simp only [not_or, not_not] at hh
    have : ((a + d) / 2) ^ 2 + ((b - c) / 2) ^ 2 =
        (a * d - b * c) + ((a - d) / 2) ^ 2 + ((b + c) / 2) ^ 2 := by ring
    rw [hh.1, hh.2] at this
    nlinarith [sq_nonneg ((a - d) / 2), sq_nonneg ((b + c) / 2)]
  have S4 := toR10 h₀ _ _ hα₁ hα₂ hne
  exact jn_trans S1.2 S1.1 (jn_trans S2.2 S2.1 (jn_trans S3.2 S3.1 S4))

lemma toStd {Y : ExtendedSurface} [T2Space Y.carrier] {c₀ : C(stdPLTriangle, Y.carrier)}
    (h₀ : Y.IsPositiveChart c₀) (P : Fin 3 → Fin 3 → ℝ) (hP : Good P) :
    Jn Y c₀ P (R 1 0) := by
  have hdec := tri_decomp P hP.2.1
  have h0 := hP.2.1 0; have h1 := hP.2.1 1; have h2 := hP.2.1 2
  simp only [Fin.sum_univ_three] at h0 h1 h2
  have q := hP.1
  have hGs : cen P 0 + cen P 1 + cen P 2 = 1 := by simp only [cen]; linarith
  have hGp : ∀ j, 0 < cen P j := fun j => by
    simp only [cen]; linarith [q 0 j, q 1 j, q 2 j]
  have hdet : 0 < (P 1 0 - cen P 0) * (P 2 1 - cen P 1) -
      (P 1 1 - cen P 1) * (P 2 0 - cen P 0) := by
    have := hP.2.2; rw [hdec, tri_det _ _ _ _ _ hGs] at this; linarith
  rw [hdec]
  refine toStd' h₀ _ _ _ _ _ hGs hGp ?_ ?_ ?_ ?_ hdet (fun i j => ?_)
  · simp only [cen, abs_le]; constructor <;>
      linarith [q 0 0, q 0 1, q 0 2, q 1 0, q 1 1, q 1 2, q 2 0, q 2 1, q 2 2]
  · simp only [cen, abs_le]; constructor <;>
      linarith [q 0 0, q 0 1, q 0 2, q 1 0, q 1 1, q 1 2, q 2 0, q 2 1, q 2 2]
  · simp only [cen, abs_le]; constructor <;>
      linarith [q 0 0, q 0 1, q 0 2, q 1 0, q 1 1, q 1 2, q 2 0, q 2 1, q 2 2]
  · simp only [cen, abs_le]; constructor <;>
      linarith [q 0 0, q 0 1, q 0 2, q 1 0, q 1 1, q 1 2, q 2 0, q 2 1, q 2 2]
  · rw [← hdec]; exact q i j

end Affine

open StandardSurfaceConstruction.Affine in
theorem affIso : IsoLaws → Shrink → AffIso := by
  intro hL _ Y c₀ c c' P P' h₀ hP hP' hd hd' hc hc'
  have := (hL.2.2.2 Y).2
  have hQ : Good fun i j => (P i : Fin 3 → ℝ) j :=
    ⟨hP, fun i => stdSimplex.sum_eq_one (P i), hd⟩
  have hQ' : Good fun i j => (P' i : Fin 3 → ℝ) j :=
    ⟨hP', fun i => stdSimplex.sum_eq_one (P' i), hd'⟩
  have hT : Good (R 1 0) :=
    (seg4 h₀ 1 0 1 0 (by simp) (by simp) (by simp) (by simp) fun t _ => by simp).2
  exact jn_trans hT (toStd h₀ _ hQ) (jn_symm hL (toStd h₀ _ hQ')) c c' hc hc'

namespace Gluing

variable {Y₁ Y₂ Y₃ : ExtendedSurface}

theorem iso_refl (f : Homeo Y₁ Y₂) : Isotopic f f :=
  ⟨ContinuousMap.Homotopy.refl _, fun _ => ⟨f, fun _ => rfl⟩⟩

theorem iso_symm {f g : Homeo Y₁ Y₂} (h : Isotopic f g) : Isotopic g f := by
  obtain ⟨H, hH⟩ := h
  exact ⟨H.symm, fun t => by
    obtain ⟨k, hk⟩ := hH (unitInterval.symm t)
    exact ⟨k, fun x => by rw [ContinuousMap.Homotopy.symm_apply, hk]⟩⟩

theorem iso_trans {f g h : Homeo Y₁ Y₂} (h₁ : Isotopic f g) (h₂ : Isotopic g h) :
    Isotopic f h := by
  obtain ⟨F, hF⟩ := h₁
  obtain ⟨G, hG⟩ := h₂
  refine ⟨F.trans G, fun t => ?_⟩
  by_cases ht : (t : ℝ) ≤ 1 / 2
  · obtain ⟨k, hk⟩ := hF ⟨2 * t, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, ht⟩⟩
    exact ⟨k, fun x => by rw [ContinuousMap.Homotopy.trans_apply, dif_pos ht, hk]⟩
  · obtain ⟨k, hk⟩ := hG ⟨2 * t - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 ht).le,
      t.2.2⟩⟩
    exact ⟨k, fun x => by rw [ContinuousMap.Homotopy.trans_apply, dif_neg ht, hk]⟩

theorem iso_equiv : Equivalence (Isotopic (Y₁ := Y₁) (Y₂ := Y₂)) :=
  ⟨iso_refl, iso_symm, iso_trans⟩

theorem iso_of_eq {f g : Homeo Y₁ Y₂} (h : ∀ x, f.toHomeomorph x = g.toHomeomorph x) :
    Isotopic f g := by
  exact ⟨⟨⟨fun p => f.toHomeomorph p.2, by fun_prop⟩, fun _ => rfl, fun x => h x⟩,
    fun _ => ⟨f, fun _ => rfl⟩⟩

theorem iso_left {f f' : Homeo Y₁ Y₂} (g : Homeo Y₂ Y₃) (h : Isotopic f f') :
    Isotopic (f.trans g) (f'.trans g) := by
  obtain ⟨H, hH⟩ := h
  refine ⟨⟨⟨fun p => g.toHomeomorph (H p), by fun_prop⟩, fun x => ?_, fun x => ?_⟩,
    fun t => ?_⟩
  · simp [Homeo.trans]
  · simp [Homeo.trans]
  · obtain ⟨k, hk⟩ := hH t
    exact ⟨k.trans g, fun x => by
      show g.toHomeomorph (H (t, x)) = _
      rw [hk]; rfl⟩

theorem iso_right (f : Homeo Y₁ Y₂) {g g' : Homeo Y₂ Y₃} (h : Isotopic g g') :
    Isotopic (f.trans g) (f.trans g') := by
  obtain ⟨H, hH⟩ := h
  refine ⟨⟨⟨fun p => H (p.1, f.toHomeomorph p.2), by fun_prop⟩, fun x => ?_, fun x => ?_⟩,
    fun t => ?_⟩
  · simp [Homeo.trans]
  · simp [Homeo.trans]
  · obtain ⟨k, hk⟩ := hH t
    exact ⟨f.trans k, fun x => by
      show H (t, f.toHomeomorph x) = _
      rw [hk]; rfl⟩

end Gluing

theorem isotopyLaws : IsotopyLaws := by
  refine ⟨fun _ _ => Gluing.iso_equiv, fun _ _ _ _ h => Gluing.iso_of_eq h,
    fun _ _ _ _ _ _ _ h₁ h₂ => Gluing.iso_trans (Gluing.iso_left _ h₁) (Gluing.iso_right _ h₂), ?_⟩
  intro Y₁ Y₂ Y₃ f g
  unfold MappingClass.trans
  apply Quot.sound
  have hf : Isotopic (Quot.out (Quot.mk _ f : MappingClass Y₁ Y₂)) f :=
    (Equivalence.eqvGen_iff Gluing.iso_equiv).1 (Quot.eqvGen_exact (Quot.out_eq _))
  have hg : Isotopic (Quot.out (Quot.mk _ g : MappingClass Y₂ Y₃)) g :=
    (Equivalence.eqvGen_iff Gluing.iso_equiv).1 (Quot.eqvGen_exact (Quot.out_eq _))
  exact Gluing.iso_trans (Gluing.iso_left _ hf) (Gluing.iso_right _ hg)

theorem glueOfMap : IsoLaws → GlueOfMap := by
  intro hL Y Z τ g hs hg
  have := (hL.2.2.2 Y).1
  have := (hL.2.2.2 Z).2
  let φ : Y.GluedSpace τ → Z.carrier :=
    Quot.lift g (fun x y h => (hg x y).2 (Relation.EqvGen.rel _ _ h))
  have hc : Continuous φ := continuous_quot_lift _ g.continuous
  have hb : Function.Bijective φ := by
    refine ⟨fun a b => ?_, fun z => ?_⟩
    · induction a using Quot.ind with | _ x => ?_
      induction b using Quot.ind with | _ y => ?_
      intro h
      exact Quot.eqvGen_sound ((hg x y).1 h)
    · obtain ⟨y, rfl⟩ := hs z
      exact ⟨Quot.mk _ y, rfl⟩
  refine ⟨(hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ hb)).symm, fun y => ?_⟩
  rw [Homeomorph.symm_apply_eq]
  rfl

namespace Shrinking

local instance : CompactSpace stdPLTriangle :=
  isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ (Fin (2 + 1)))

lemma emb {X : Type} [TopologicalSpace X] [T2Space X] (f : stdPLTriangle → X) (hf : Continuous f)
    (hi : Function.Injective f) : IsEmbedding f :=
  (hf.isClosedEmbedding hi).isEmbedding

lemma rt_symm {α : Type} {r : α → α → Prop} (hr : ∀ a b, r a b → r b a) {a b : α}
    (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen r b a := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact .head (hr _ _ hbc) ih

lemma step_symm {X : Type} [TopologicalSpace X] {U : Set X} {c c' : C(stdPLTriangle, X)} :
    IsoStep U c c' → IsoStep U c' c := by
  rintro ⟨H, he, h0, h1, hU⟩
  refine ⟨H.comp ⟨fun q => (σ q.1, q.2), by fun_prop⟩, fun t => he (σ t), fun x => ?_,
    fun x => ?_, fun t x => hU _ _⟩
  · simpa using h1 x
  · simpa using h0 x

lemma ite_symm {X : Type} [TopologicalSpace X] {c c' : C(stdPLTriangle, X)} :
    IsotopicThroughEmbeddings c c' → IsotopicThroughEmbeddings c' c := by
  rintro ⟨H, he, h0, h1⟩
  refine ⟨H.comp ⟨fun q => (σ q.1, q.2), by fun_prop⟩, fun t => he (σ t), fun x => ?_,
    fun x => ?_⟩
  · simpa using h1 x
  · simpa using h0 x

lemma cpt (Y : ExtendedSurface) : CompactSpace Y.carrier ∧ T2Space Y.carrier := by
  have hfin := Y.pl.isCombinatorialManifoldWithBoundary.1
  have : IsCompact Y.pl.complex.space := by
    rw [Geometry.SimplicialComplex.space]
    exact hfin.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have := isCompact_iff_compactSpace.mp this
  exact ⟨Y.pl.homeo.compactSpace, Y.pl.homeo.symm.isEmbedding.t2Space⟩

def hom (p : stdPLTriangle) (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    C(stdPLTriangle, stdPLTriangle) :=
  ⟨fun x => ⟨(1 - s) • (p : Fin (2 + 1) → ℝ) + s • (x : Fin (2 + 1) → ℝ),
    convex_stdSimplex ℝ (Fin (2 + 1)) p.2 x.2 (by linarith) h0 (by ring)⟩,
    (by fun_prop : Continuous fun x : stdPLTriangle =>
      (1 - s) • (p : Fin (2 + 1) → ℝ) + s • (x : Fin (2 + 1) → ℝ)).subtype_mk _⟩

def homF (p : stdPLTriangle) (S : C(I, ℝ)) (hS : ∀ u, 0 ≤ S u ∧ S u ≤ 1) :
    C(I × stdPLTriangle, stdPLTriangle) :=
  ⟨fun q => hom p (S q.1) (hS q.1).1 (hS q.1).2 q.2,
    (by fun_prop : Continuous fun q : I × stdPLTriangle =>
      (1 - S q.1) • (p : Fin (2 + 1) → ℝ) + S q.1 • (q.2 : Fin (2 + 1) → ℝ)).subtype_mk _⟩

lemma homF_apply (p : stdPLTriangle) (S : C(I, ℝ)) (hS : ∀ u, 0 ≤ S u ∧ S u ≤ 1) (u : I)
    (x : stdPLTriangle) : homF p S hS (u, x) = hom p (S u) (hS u).1 (hS u).2 x := rfl

@[simp] lemma hom_coe (p : stdPLTriangle) (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) (x : stdPLTriangle) :
    ⇑(hom p s h0 h1 x) = (1 - s) • (p : Fin (2 + 1) → ℝ) + s • (x : Fin (2 + 1) → ℝ) := rfl

lemma hom_inj {p : stdPLTriangle} {s : ℝ} (hs : 0 < s) (h1 : s ≤ 1) :
    Function.Injective (hom p s hs.le h1) := by
  intro x y h
  have h' := congrArg (fun z : stdPLTriangle => (z : Fin (2 + 1) → ℝ)) h
  simp only [hom_coe, add_right_inj] at h'
  exact stdSimplex.ext (smul_right_injective _ hs.ne' h')

def bc : stdPLTriangle :=
  ⟨fun _ => 1 / 3, fun _ => by norm_num, by simp⟩

@[simp] lemma bc_apply (i : Fin (2 + 1)) : Shrinking.bc i = 1 / 3 := rfl

@[simp] lemma coe_mk' (f : Fin (2 + 1) → ℝ) (h : f ∈ stdSimplex ℝ (Fin (2 + 1))) :
    ⇑(⟨f, h⟩ : stdPLTriangle) = f := rfl

lemma bary_inj {F : Type*} [AddCommGroup F] [Module ℝ F] {v : Fin (2 + 1) → F}
    (hv : AffineIndependent ℝ v) {w w' : Fin (2 + 1) → ℝ} (hw : ∑ i, w i = 1)
    (hw' : ∑ i, w' i = 1) (h : ∑ i, w i • v i = ∑ i, w' i • v i) : w = w' := by
  refine (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ v).1 hv w w' hw hw' ?_
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw,
    Finset.affineCombination_eq_linear_combination _ _ _ hw']
  exact h

lemma indep_of_orient {Y : ExtendedSurface} {v : Fin (2 + 1) → EuclideanSpace ℝ (Fin Y.pl.N)}
    (hv : Y.orientation.toFun v = 1) : AffineIndependent ℝ v ∧ Function.Injective v ∧
      Finset.univ.image v ∈ Y.pl.complex.faces := by
  have hf : Y.pl.complex.IsOrderedFace v := by
    by_contra h
    have := Y.orientation.toFun_eq_zero v h
    rw [hv] at this
    exact one_ne_zero this
  obtain ⟨hi, hm⟩ := hf
  refine ⟨?_, hi, hm⟩
  let f : Fin (2 + 1) ↪ (Finset.univ.image v : Finset _) :=
    ⟨fun i => ⟨v i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩,
      fun i j h => hi (congrArg Subtype.val h)⟩
  have := (Y.pl.complex.indep hm).comp_embedding f
  exact this

lemma chart_inj {Y : ExtendedSurface} {c₀ : C(stdPLTriangle, Y.carrier)}
    (h : Y.IsPositiveChart c₀) : Function.Injective c₀ := by
  obtain ⟨v, hv, hc⟩ := h
  have hai := (indep_of_orient hv).1
  intro x y hxy
  have := congrArg (fun z => (Y.pl.homeo.symm z : EuclideanSpace ℝ (Fin Y.pl.N))) hxy
  simp only [hc] at this
  exact stdSimplex.ext (bary_inj hai (stdSimplex.sum_eq_one x) (stdSimplex.sum_eq_one y) this)

lemma sub_dec {Y : ExtendedSurface} {c : C(stdPLTriangle, Y.carrier)}
    (h : Y.IsPositiveSubchart c) : ∃ c₀ p s, ∃ (h0 : 0 < s) (h1 : s ≤ 1),
      Y.IsPositiveChart c₀ ∧ ∀ x, c x = c₀ (hom p s h0.le h1 x) := by
  obtain ⟨c₀, hc₀, p, s, h0, h1, hc⟩ := h
  exact ⟨c₀, p, s, h0, h1, hc₀, fun x => hc x _ rfl⟩

lemma chart_intr {Y : ExtendedSurface} {c₀ : C(stdPLTriangle, Y.carrier)}
    (h : Y.IsPositiveChart c₀) (z : stdPLTriangle) (hz : ∀ i, 0 < (z : Fin (2 + 1) → ℝ) i) :
    c₀ z ∈ intr Y := by
  obtain ⟨v, hv, hc⟩ := h
  obtain ⟨hai, hi, hm⟩ := indep_of_orient hv
  intro hmem
  rw [Y.iUnion_range_param] at hmem
  obtain ⟨a, ha, hae⟩ := hmem
  have ha' : (a : EuclideanSpace ℝ (Fin Y.pl.N)) = ∑ i, (z : Fin (2 + 1) → ℝ) i • v i := by
    rw [← hc, ← hae, Homeomorph.symm_apply_apply]
  obtain ⟨t, ht, hat⟩ := Geometry.SimplicialComplex.mem_space_iff.1 ha
  obtain ⟨htK, u, -, htu, hu2, -⟩ := ht
  obtain ⟨k, hk⟩ : ∃ k, v k ∉ t := by
    by_contra hall
    push Not at hall
    have h1 : Finset.univ.image v ⊆ t := by
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact hall i
    have h2 := Finset.card_le_card (h1.trans htu)
    rw [Finset.card_image_of_injective _ hi, hu2] at h2
    simp at h2
  have hmemv : (a : EuclideanSpace ℝ (Fin Y.pl.N)) ∈
      convexHull ℝ ((Finset.univ.image v : Finset _) : Set (EuclideanSpace ℝ (Fin Y.pl.N))) := by
    rw [ha', ← Finset.centerMass_eq_of_sum_1 _ _ (stdSimplex.sum_eq_one z)]
    exact Finset.centerMass_mem_convexHull _ (fun i _ => stdSimplex.zero_le z i)
      (by rw [stdSimplex.sum_eq_one z]; norm_num)
      fun i _ => Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hint := Y.pl.complex.inter_subset_convexHull htK hm ⟨hat, hmemv⟩
  let A : Set (EuclideanSpace ℝ (Fin Y.pl.N)) := {x | ∃ w : Fin (2 + 1) → ℝ, (∀ i, 0 ≤ w i) ∧
    ∑ i, w i = 1 ∧ w k = 0 ∧ x = ∑ i, w i • v i}
  have hA : convexHull ℝ ((t : Set _) ∩ ((Finset.univ.image v : Finset _) : Set _)) ⊆ A := by
    refine convexHull_min ?_ ?_
    · rintro x ⟨hxt, hxv⟩
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hxv)
      have hjk : j ≠ k := by rintro rfl; exact hk hxt
      refine ⟨Pi.single j 1, fun i => ?_, by simp, by simp [hjk.symm], ?_⟩
      · by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      · simp [Pi.single_apply]
    · rintro x ⟨w, hw0, hw1, hwk, rfl⟩ y ⟨w', hw0', hw1', hwk', rfl⟩ a b ha hb hab
      refine ⟨a • w + b • w', fun i => ?_, ?_, ?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg ha (hw0 i)) (mul_nonneg hb (hw0' i))
      · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hw1, hw1', hab]
      · simp [hwk, hwk']
      · simp [Finset.smul_sum, add_smul, mul_smul, Finset.sum_add_distrib]
  obtain ⟨w, -, hw1, hwk, hwa⟩ := hA hint
  have hzw := bary_inj hai (stdSimplex.sum_eq_one z) hw1 (ha'.symm.trans hwa)
  have := hz k
  rw [hzw, hwk] at this
  exact lt_irrefl _ this

end Shrinking

theorem isoLaws : IsoLaws := by
  refine ⟨fun X _ U c c' h => ⟨?_, ?_⟩, fun X _ c c' h => ?_,
    fun X X' _ _ _ U g c c' hg h => ?_, fun Y => Shrinking.cpt Y⟩
  · exact Shrinking.rt_symm (fun a b => Shrinking.step_symm) h
  · exact h.lift id fun a b ⟨H, he, h0, h1, _⟩ => ⟨H, he, h0, h1⟩
  · exact Shrinking.rt_symm (fun a b => Shrinking.ite_symm) h
  · refine h.lift (fun c => g.comp c) fun a b ⟨H, he, h0, h1, hU⟩ => ⟨g.comp H, fun t => ?_,
      fun x => by simp [h0], fun x => by simp [h1]⟩
    exact Shrinking.emb (fun x => g (H (t, x))) (by fun_prop)
      fun x y hxy => (he t).injective (hg (hU t x) (hU t y) hxy)

theorem shrink : Shrink := by
  intro Y
  have := (Shrinking.cpt Y).2
  refine ⟨fun c hc => ?_, fun c hc => ?_, fun c hc => ?_⟩
  · refine ⟨c, hc, Shrinking.bc, 1, one_pos, le_rfl, fun x y hy => congrArg c (stdSimplex.ext ?_)⟩
    rw [hy]
    simp
  · obtain ⟨c₀, p, s, h0, h1, hc₀, hc⟩ := Shrinking.sub_dec hc
    have hci : Function.Injective c := by
      intro x y h
      rw [hc, hc] at h
      exact Shrinking.hom_inj h0 h1 (Shrinking.chart_inj hc₀ h)
    have hs2 : 0 < 1 - s / 2 := by linarith
    let q : stdPLTriangle := ⟨((1 - s) / (1 - s / 2)) • (p : Fin (2 + 1) → ℝ) +
      ((s / 2) / (1 - s / 2)) • (Shrinking.bc : Fin (2 + 1) → ℝ),
      convex_stdSimplex ℝ (Fin (2 + 1)) p.2 Shrinking.bc.2 (div_nonneg (by linarith) hs2.le)
        (div_nonneg (by linarith) hs2.le) (by rw [← add_div, div_eq_one_iff_eq hs2.ne']; ring)⟩
    refine ⟨c.comp (Shrinking.hom Shrinking.bc (1 / 2) (by norm_num) (by norm_num)),
      ⟨c₀, hc₀, q, s / 2,
      by linarith, by linarith, fun x y hy => ?_⟩, ?_, .single ⟨c.comp (Shrinking.homF Shrinking.bc
        ⟨fun u => 1 - (u : ℝ) / 2, by fun_prop⟩ fun u => ⟨?_, ?_⟩), fun t => ?_, fun x => ?_,
        fun x => ?_, fun t x => ⟨_, rfl⟩⟩⟩
    · rw [ContinuousMap.comp_apply, hc]
      congr 1
      apply stdSimplex.ext
      rw [hy]
      ext i
      simp only [Shrinking.hom_coe, Pi.add_apply, Pi.smul_apply, smul_eq_mul, q, Shrinking.coe_mk']
      have h2s : (2 : ℝ) - s ≠ 0 := ne_of_gt (by linarith)
      field_simp
      ring
    · rintro _ ⟨x, rfl⟩
      rw [ContinuousMap.comp_apply, hc]
      refine Shrinking.chart_intr hc₀ _ fun i => ?_
      simp only [Shrinking.hom_coe, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Shrinking.bc_apply]
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (stdSimplex.zero_le p i),
        mul_nonneg h0.le (stdSimplex.zero_le x i)]
    · simp only [ContinuousMap.coe_mk]
      linarith [u.2.2]
    · simp only [ContinuousMap.coe_mk]
      linarith [u.2.1]
    · refine Shrinking.emb _ (by fun_prop) fun x y hxy => ?_
      simp only [ContinuousMap.comp_apply, Shrinking.homF_apply] at hxy
      exact Shrinking.hom_inj (by simp only [ContinuousMap.coe_mk]; linarith [t.2.2]) _ (hci hxy)
    · simp only [ContinuousMap.comp_apply, Shrinking.homF_apply]
      congr 1
      apply stdSimplex.ext
      simp
    · simp only [ContinuousMap.comp_apply, Shrinking.homF_apply]
      congr 1
      apply stdSimplex.ext
      simp only [Shrinking.hom_coe, ContinuousMap.coe_mk, Set.Icc.coe_one]
      norm_num
  · obtain ⟨c₀, p, s, h0, h1, hc₀, hc⟩ := Shrinking.sub_dec hc
    refine ⟨c₀, hc₀, .single ⟨c₀.comp
      (Shrinking.homF p ⟨fun u => s + (u : ℝ) * (1 - s), by fun_prop⟩
      fun u => ⟨?_, ?_⟩), fun t => ?_, fun x => ?_, fun x => ?_⟩⟩
    · simp only [ContinuousMap.coe_mk]
      nlinarith [u.2.1, u.2.2]
    · simp only [ContinuousMap.coe_mk]
      nlinarith [u.2.1, u.2.2]
    · refine Shrinking.emb _ (by fun_prop) fun x y hxy => ?_
      simp only [ContinuousMap.comp_apply, Shrinking.homF_apply] at hxy
      exact Shrinking.hom_inj (by simp only [ContinuousMap.coe_mk]; nlinarith [t.2.1, t.2.2]) _
        (Shrinking.chart_inj hc₀ hxy)
    · simp only [ContinuousMap.comp_apply, Shrinking.homF_apply, hc]
      congr 1
      apply stdSimplex.ext
      simp
    · simp only [ContinuousMap.comp_apply, Shrinking.homF_apply]
      congr 1
      apply stdSimplex.ext
      simp


end StandardSurfaceConstruction

end
