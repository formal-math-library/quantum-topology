/-
Decorated spheres between two diagrams exist.
-/
import Canon.DefectTQFT.Bord.Bordism
import Canon.Lemmas.DefectTQFT.Gray.Engine.SphereNormal
import Canon.Lemmas.DefectTQFT.Gray.Realise.DrawingSemilinear
import Canon.Lemmas.DefectTQFT.Gray.Realise.SphereModels
import Canon.Lemmas.DefectTQFT.Gray.Realise.StratumDimension
import Canon.Lemmas.DefectTQFT.Gray.Realise.Triangulation
import Canon.Lemmas.Topology.PiecewiseLinear.PolytopeCut

/-!
# Spheres between two diagrams

The picture of a sphere between two sequences of lines and bends is semilinear, so the boundary of
the cube has a triangulation subordinate to it and through any given point. It gives a decorated
object with a linear chart on the sphere, modelled at each vertex.

## Main results

* `DefectTQFT.IsRegularPicture.card_le_of_hull_cubeBoundary`: simplices of the boundary inside
  strata.
* `DefectTQFT.exists_sphere_of_triangulation`: the decorated sphere of a triangulation.
* `DefectTQFT.exists_sphere`: the decorated sphere, with a vertex at a given point.
-/

open Set

noncomputable section

universe u

namespace DefectTQFT

open StratifiedComplex

variable {L : Fin 4 → Type u} {μ : (Fin 3 → ℝ) → Mark L}

/-- Independent points of the boundary of the cube whose open hull lies in one stratum of a
picture that is continued regularly beyond the faces number at most the index of the stratum. -/
theorem IsRegularPicture.card_le_of_hull_cubeBoundary
    (h : IsRegularPicture (fun r => μ (cubeClamp r)) {r | ∃ i, r i ≤ 0 ∨ 1 ≤ r i}) {σ : Σ i, L i}
    {k : ℕ} (q : Fin (k + 1) → Fin 3 → ℝ) (hmem : ∀ a, q a ∈ cubeBoundary)
    (hq : ∀ w ∈ stdSimplex ℝ (Fin (k + 1)), (∀ a, 0 < w a) →
      ∑ a, w a • q a ∈ cubeBoundary ∧ (μ (∑ a, w a • q a)).stratum = σ)
    (hind : ∀ b : Fin (k + 1) → ℝ, ∑ a, b a = 0 → ∑ a, b a • q a = 0 → b = 0) :
    k + 1 ≤ σ.1 := by
  set e : Fin (k + 1) → ℝ := fun _ => ((k : ℝ) + 1)⁻¹
  have he : e ∈ stdSimplex ℝ (Fin (k + 1)) := ⟨fun _ => by positivity, by simp [e]; field_simp⟩
  have he0 : ∀ a, 0 < e a := fun _ => by simp only [e]; positivity
  obtain ⟨hx, -⟩ := hq e he he0
  obtain ⟨i, one, hi, -⟩ := exists_facet_of_cubeBoundary hx
  set c : ℝ := if one then 1 else 0 with hc
  have hall : ∀ a, q a i = c := eq_of_mean_eq (x := fun a => q a i) he0 he.2 one
    (fun a => (hmem a).1 i) (by simpa [Finset.sum_apply] using hi)
  -- one more point, pushed out of the face
  set d : ℝ := if one then 1 else -1 with hd
  have hd0 : d ≠ 0 := by cases one <;> norm_num [d]
  set q' : Fin (k + 2) → Fin 3 → ℝ := Fin.snoc q (∑ a, e a • q a + Pi.single i d) with hq'
  have key : ∀ w ∈ stdSimplex ℝ (Fin (k + 2)), (∀ a, 0 < w a) →
      ∑ a, w a • q' a ∈ {r : Fin 3 → ℝ | ∃ i, r i ≤ 0 ∨ 1 ≤ r i} ∧
        (μ (cubeClamp (∑ a, w a • q' a))).stratum = σ := by
    intro w hw hw0
    set t := w (Fin.last (k + 1))
    set w' : Fin (k + 1) → ℝ := fun a => w a.castSucc + t * e a
    have hw' : w' ∈ stdSimplex ℝ (Fin (k + 1)) := by
      refine ⟨fun a => add_nonneg (hw.1 _) (mul_nonneg (hw0 _).le (he0 a).le), ?_⟩
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, he.2, mul_one, ← hw.2,
        Fin.sum_univ_castSucc (n := k + 1)]
    have ht : 0 ≤ t := hw.1 _
    obtain ⟨hy, hyσ⟩ := hq w' hw' fun a => add_pos (hw0 _) (mul_pos (hw0 _) (he0 a))
    have hsum : ∑ a, w a • q' a = ∑ a, w' a • q a + Pi.single i (t * d) := by
      rw [Fin.sum_univ_castSucc, ← smul_eq_mul t d, Pi.single_smul']
      simp [q', w', t, add_smul, Finset.sum_add_distrib, mul_smul, Finset.smul_sum, add_assoc]
    have hyi : (∑ a, w' a • q a) i = c := by
      simp [Finset.sum_apply, hall, ← Finset.sum_mul, hw'.2]
    have hclamp : cubeClamp (∑ a, w a • q' a) = ∑ a, w' a • q a := by
      funext j
      rw [hsum]
      rcases eq_or_ne j i with rfl | hj
      · rw [hyi]
        cases one
        · rw [cubeClamp_apply_of_le_zero] <;> simp [hyi, c, d, ht]
        · rw [cubeClamp_apply_of_one_le] <;> simp [hyi, c, d, ht]
      · rw [cubeClamp_apply_of_mem] <;>
          simp only [Pi.add_apply, Pi.single_eq_of_ne hj, add_zero]
        exacts [(hy.1 j).1, (hy.1 j).2]
    refine ⟨⟨i, ?_⟩, by rw [hclamp]; exact hyσ⟩
    rw [hsum, Pi.add_apply, hyi, Pi.single_eq_same]
    cases one
    · left; simp [c, d, ht]
    · right; simp [c, d, ht]
  have hind' : ∀ b : Fin (k + 2) → ℝ, ∑ a, b a = 0 → ∑ a, b a • q' a = 0 → b = 0 := by
    intro b hb hbq
    rw [Fin.sum_univ_castSucc] at hb hbq
    simp only [q', Fin.snoc_castSucc, Fin.snoc_last] at hbq
    have hlast : b (Fin.last (k + 1)) = 0 := by
      have h1 := congrFun hbq i
      simp [Finset.sum_apply, hall, ← Finset.sum_mul, show ∀ x, e x = e 0 from fun _ => rfl] at h1
      have he1 : ((k : ℝ) + 1) * e 0 = 1 := by simp only [e]; field_simp
      have h2 : b (Fin.last (k + 1)) * d = 0 := by
        linear_combination h1 - c * hb - b (Fin.last (k + 1)) * c * he1
      exact (mul_eq_zero.1 h2).resolve_right hd0
    rw [hlast, add_zero] at hb
    rw [hlast, zero_smul, add_zero] at hbq
    have h0 := hind _ hb hbq
    funext a
    induction a using Fin.lastCases with
    | last => simpa using hlast
    | cast a => exact congrFun h0 a
  have := h.card_le_of_hull q' key hind'
  omega

/-- Being on the boundary of the cube is semilinear. -/
theorem isSemilinear_mem_cubeBoundary : IsSemilinear fun q : Fin 3 → ℝ => q ∈ cubeBoundary := by
  have hcoord : ∀ (i : Fin 3) (c : ℝ), IsSemilinear fun q : Fin 3 → ℝ => q i = c := fun i c =>
    (IsPiecewiseAffine.id.apply i).isSemilinear_eq (IsPiecewiseAffine.const c)
  have hle : ∀ (i : Fin 3), IsSemilinear fun q : Fin 3 → ℝ => q i ∈ Icc (0 : ℝ) 1 := fun i =>
    ((IsPiecewiseAffine.const (E := Fin 3 → ℝ) (0 : ℝ)).isSemilinear_le
      (IsPiecewiseAffine.id.apply i)).and
      ((IsPiecewiseAffine.id.apply i).isSemilinear_le (IsPiecewiseAffine.const 1))
  have hor : ∀ i, IsSemilinear fun q : Fin 3 → ℝ => q i = 0 ∨ q i = 1 := fun i =>
    (hcoord i 0).map₂ (hcoord i 1) Or
  simpa only [cubeBoundary, mem_ofPred_eq, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true,
    Fin.exists_fin_succ, Fin.exists_fin_zero, or_false, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two] using
    ((hle 0).and ((hle 1).and (hle 2))).and
      ((hor 0).map₂ ((hor 1).map₂ (hor 2) Or) Or)

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : D.Label 3}
  {f g : SurfaceWord A.data a b}

/-- A triangulation of the boundary of the cube on whose open simplices the picture of two
sequences of lines and bends is constant gives a decorated sphere with a linear chart on it. -/
theorem exists_sphere_of_triangulation
    {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
    {glyph : Glyph A G} (hglyph : glyph.IsLineOrFold) (X X' : StepSequence G f g)
    (T : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)) (hfin : T.faces.Finite)
    (hspace : T.space = cubeBoundary)
    (hconst : ∀ σ ∈ T.faces, ∀ w w' : (Fin 3 → ℝ) → ℝ, (∀ v ∈ σ, 0 < w v) →
      (∀ v ∈ σ, 0 < w' v) → ∑ v ∈ σ, w v = 1 → ∑ v ∈ σ, w' v = 1 →
      sphereMark glyph X X' (∑ v ∈ σ, w v • v) = sphereMark glyph X X' (∑ v ∈ σ, w' v • v) ∧
        cubeOutward (∑ v ∈ σ, w v • v) = cubeOutward (∑ v ∈ σ, w' v • v)) :
    ∃ (N : DefectObj D)
      (φ : N.complex.PictureIso cubeBoundary (sphereMark glyph X X')
        fun q => [cubeOutward q]) (gP : ℕ → Fin 3 → ℝ),
      (∀ s ∈ N.complex.faces, s.image gP ∈ T.faces) ∧
        (∀ σ ∈ T.faces, ∃ s ∈ N.complex.faces, s.image gP = σ) ∧
          ∀ x, (φ.toHomeomorph x).1 = evalAt N.complex gP x := by
  classical
  set μ := sphereMark glyph X X'
  -- the simplices as tuples
  have hull : ∀ σ ∈ T.faces, ∀ (k : ℕ) (q : Fin k → Fin 3 → ℝ), Function.Injective q →
      Finset.univ.image q = σ →
      (∀ a, q a ∈ cubeBoundary) ∧
      (∀ w ∈ stdSimplex ℝ (Fin k), (∀ a, 0 < w a) → ∑ a, w a • q a ∈ cubeBoundary ∧
        (μ (∑ a, w a • q a)).stratum = (μ (∑ v ∈ σ, (σ.card : ℝ)⁻¹ • v)).stratum) ∧
      ∀ b : Fin k → ℝ, ∑ a, b a = 0 → ∑ a, b a • q a = 0 → b = 0 := by
    intro σ hσ k q hq himg
    subst himg
    have hT : ∀ x ∈ convexHull ℝ (↑(Finset.univ.image q) : Set (Fin 3 → ℝ)), x ∈ cubeBoundary :=
      fun x hx => hspace ▸ T.convexHull_subset_space hσ hx
    refine ⟨fun a => hT _ (subset_convexHull ℝ _ (by simp)), fun w hw hw0 => ?_,
      fun b hb hbq => ?_⟩
    · have hcomb : ∑ a, w a • q a ∈ convexHull ℝ (↑(Finset.univ.image q) : Set (Fin 3 → ℝ)) :=
        (convex_convexHull ℝ _).sum_mem (fun a _ => hw.1 a) hw.2
          fun a _ => subset_convexHull ℝ _ (by simp)
      refine ⟨hT _ hcomb, ?_⟩
      have : Nonempty (Fin k) := by
        obtain ⟨v, hv⟩ := T.nonempty_of_mem_faces hσ
        obtain ⟨a, -, -⟩ := Finset.mem_image.1 hv
        exact ⟨a⟩
      have hinv : ∀ a, Function.invFun q (q a) = a := Function.leftInverse_invFun hq
      have hcard : 0 < ((Finset.univ.image q).card : ℝ) := by
        exact_mod_cast Finset.card_pos.2 (T.nonempty_of_mem_faces hσ)
      have h := hconst _ hσ (fun v => w (Function.invFun q v))
        (fun _ => ((Finset.univ.image q).card : ℝ)⁻¹) (fun v _ => hw0 _)
        (fun _ _ => inv_pos.2 hcard)
        (by rw [Finset.sum_image fun a _ c _ h => hq h]; simpa only [hinv] using hw.2)
        (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne'])
      rw [Finset.sum_image fun a _ c _ h => hq h] at h
      simp only [hinv] at h
      exact congrArg Mark.stratum h.1
    · have hindep : AffineIndependent ℝ q :=
        (affineIndependent_equiv (Equiv.ofBijective (fun a => (⟨q a, by simp⟩ :
          ↥(↑(Finset.univ.image q) : Set (Fin 3 → ℝ))))
          ⟨fun x y h => hq (congrArg Subtype.val h), fun ⟨x, hx⟩ => by
            obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
            exact ⟨a, rfl⟩⟩)).2 (T.indep hσ)
      exact funext fun a =>
        affineIndependent_iff.1 hindep Finset.univ b hb hbq a (Finset.mem_univ a)
  have hlist : ∀ σ ∈ T.faces, ∃ k, σ.card = k + 1 ∧ ∃ q : Fin (k + 1) → Fin 3 → ℝ,
      Function.Injective q ∧ Finset.univ.image q = σ := fun σ hσ => by
    have hpos := Finset.card_pos.2 (T.nonempty_of_mem_faces hσ)
    refine ⟨σ.card - 1, by omega, fun a => (σ.equivFinOfCardEq
      (show σ.card = σ.card - 1 + 1 by omega)).symm a,
      fun x y h => Equiv.injective _ (Subtype.ext h), ?_⟩
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨a, ha⟩ => ha ▸ Subtype.coe_prop _, fun hx => ⟨σ.equivFinOfCardEq
      (show σ.card = σ.card - 1 + 1 by omega) ⟨x, hx⟩, by simp⟩⟩
  have htame := isTame_sphereMark glyph hglyph.isLineOrTurn X X'
  obtain ⟨P, gP, φ, hinjg, honto, hφ, -⟩ := exists_chart_of_triangulation (c := 1) T hfin μ
    (fun q => [cubeOutward q])
    (fun σ hσ w w' hw hw' h1 h1' => by
      have h := hconst σ hσ w w' hw hw' h1 h1'
      exact ⟨h.1, congrArg (fun v => [v]) h.2⟩)
    (fun σ hσ => by
      obtain ⟨k, hk, q, hq, himg⟩ := hlist σ hσ
      obtain ⟨h1, h2, h3⟩ := hull σ hσ _ q hq himg
      have := IsRegularPicture.card_le_of_hull_cubeBoundary
        (μ := μ) (isRegularPicture_sphereCell glyph hglyph.isLineOrTurn X X') q h1 h2 h3
      omega)
    (fun σ hσ k q hq himg hc => by
      obtain ⟨-, h2, h3⟩ := hull σ hσ k q hq himg
      refine htame.ne_zero _ k q ?_ hc h2 h3
      obtain ⟨v, hv⟩ := T.nonempty_of_mem_faces hσ
      rw [← himg] at hv
      obtain ⟨a, -, -⟩ := Finset.mem_image.1 hv
      exact a.pos)
  revert φ
  rw [hspace]
  intro φ hφ
  have hmodel : ∀ v ∈ P.vertices, IsModelledAt D.adjacency P v := fun v hv =>
    isModelledAt_of_sphereChart hglyph X X' φ hφ hv
  exact ⟨⟨P, hmodel⟩, φ, gP, fun s hs => (hinjg s hs).2, honto, hφ⟩

/-- For two parallel sequences of lines and bends and a point of the boundary of the cube there is a
decorated sphere with a linear chart on the sphere between their diagrams that has a vertex at
this point. -/
theorem exists_sphere
    {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
    {glyph : Glyph A G} (hglyph : glyph.IsLineOrFold) (X X' : StepSequence G f g) {p : Fin 3 → ℝ}
    (hp : p ∈ cubeBoundary) :
    ∃ (N : DefectObj D)
      (φ : N.complex.PictureIso cubeBoundary (sphereMark glyph X X')
        fun q => [cubeOutward q]) (gP : ℕ → Fin 3 → ℝ),
      (∀ x, (φ.toHomeomorph x).1 = evalAt N.complex gP x) ∧
        ∃ v ∈ N.complex.vertices, gP v = p := by
  classical
  set μ := sphereMark glyph X X'
  -- a triangulation of the boundary subordinate to the picture and the point
  have hcoord : ∀ (i : Fin 3) (c : ℝ), IsSemilinear fun q : Fin 3 → ℝ => q i = c := fun i c =>
    (IsPiecewiseAffine.id.apply i).isSemilinear_eq (IsPiecewiseAffine.const c)
  have hpt : IsSemilinear fun q : Fin 3 → ℝ => q = p := by
    simpa only [funext_iff, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two] using
      (hcoord 0 (p 0)).and ((hcoord 1 (p 1)).and (hcoord 2 (p 2)))
  have hS := isSemilinear_mem_cubeBoundary
  have hclosed : IsClosed (cubeBoundary : Set (Fin 3 → ℝ)) := by
    simp only [cubeBoundary, ofPred_and, ofPred_forall, ofPred_exists, ofPred_or]
    exact (isClosed_iInter fun i => isClosed_Icc.preimage (continuous_apply i)).inter
      (isClosed_iUnion_of_finite fun i => (isClosed_eq (continuous_apply i) continuous_const).union
        (isClosed_eq (continuous_apply i) continuous_const))
  obtain ⟨K, hK, hKS⟩ := Geometry.SimplicialComplex.exists_simplex_superset_box 3 1
  obtain ⟨T, hfin, hspace, hconst⟩ := exists_subcomplex_of_isSemilinear
    (((isSemilinear_sphereMark glyph X X').map₂ isSemilinear_cubeOutward Prod.mk).map₂
      hpt Prod.mk) hS hclosed K hK fun q hq => hKS ⟨fun i => by
        simpa using le_trans (by norm_num) (hq.1 i).1, fun i => by simpa using (hq.1 i).2⟩
  obtain ⟨N, φ, gP, -, honto, hφ⟩ := exists_sphere_of_triangulation hglyph X X' T hfin hspace
    fun σ hσ w w' hw hw' h1 h1' =>
      ⟨congrArg (fun z => z.1.1) (hconst σ hσ w w' hw hw' h1 h1'),
        congrArg (fun z => z.1.2) (hconst σ hσ w w' hw hw' h1 h1')⟩
  refine ⟨N, φ, gP, hφ, ?_⟩
  -- the point is a vertex
  have hp' : p ∈ T.space := hspace.symm ▸ hp
  obtain ⟨σ₀, hσ₀, hpσ⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hp'
  obtain ⟨w₀, hw₀, hw₁, hwp⟩ := (Finset.mem_convexHull' (R := ℝ)).1 hpσ
  set τ := σ₀.filter fun v => w₀ v ≠ 0
  have hτsum : ∑ v ∈ τ, w₀ v = 1 := by rwa [Finset.sum_filter_ne_zero]
  have hτne : τ.Nonempty := by
    by_contra h
    simp [Finset.not_nonempty_iff_eq_empty.1 h] at hτsum
  have hτ : τ ∈ T.faces := T.down_closed hσ₀ (Finset.filter_subset _ _) hτne
  have hτp : ∑ v ∈ τ, w₀ v • v = p := by
    rw [← hwp]
    exact Finset.sum_filter_of_ne fun v _ hv h => hv (by rw [h, zero_smul])
  have hpos : ∀ v ∈ τ, 0 < w₀ v := fun v hv =>
    (hw₀ v (Finset.mem_filter.1 hv).1).lt_of_ne' (Finset.mem_filter.1 hv).2
  have hsingle : ∀ v ∈ τ, ∀ v' ∈ τ, v = v' := by
    intro v hv v' hv'
    by_contra hne
    -- moving the weights between two vertices would keep the point
    obtain ⟨ε, hε, hlt⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < w₀ v' :=
      ⟨w₀ v' / 2, half_pos (hpos v' hv'), half_lt_self (hpos v' hv')⟩
    set w' : (Fin 3 → ℝ) → ℝ := fun x =>
      w₀ x + ((if x = v then ε else 0) - if x = v' then ε else 0)
    have h := hconst τ hτ w₀ w' hpos (fun x hx => by
      simp only [w']
      have := hpos x hx
      split_ifs with e e' e'
      exacts [absurd (e.symm.trans e') hne, by linarith, by subst e'; linarith, by linarith])
      hτsum (by simp [w', Finset.sum_add_distrib, Finset.sum_sub_distrib, hτsum, hv, hv'])
    have he := (congrArg Prod.snd h).mp hτp
    simp only [w', add_smul, sub_smul, ite_smul, zero_smul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', hv, hv', if_true, hτp] at he
    exact hne (smul_right_injective _ hε.ne' (sub_eq_zero.1 (add_eq_left.1 he)))
  obtain ⟨v₀, hv₀⟩ := hτne
  have hτeq : τ = {v₀} := Finset.eq_singleton_iff_unique_mem.2
    ⟨hv₀, fun x hx => hsingle x hx v₀ hv₀⟩
  have hv₀p : v₀ = p := by
    rw [hτeq, Finset.sum_singleton] at hτsum hτp
    rwa [hτsum, one_smul] at hτp
  obtain ⟨s, hs, himg⟩ := honto τ hτ
  obtain ⟨v, hv⟩ := nonempty_of_mem_faces hs
  refine ⟨v, coe_subset_vertices hs hv, ?_⟩
  have : gP v ∈ τ := himg ▸ Finset.mem_image_of_mem gP hv
  rw [hτeq, Finset.mem_singleton] at this
  rw [this, hv₀p]

end DefectTQFT

end
