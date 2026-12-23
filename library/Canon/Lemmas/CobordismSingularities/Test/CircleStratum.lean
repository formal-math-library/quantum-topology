import Canon.Lemmas.Bordism.Higher.StrHomeomorph
import Canon.Lemmas.CobordismSingularities.MoveBody
import Canon.Lemmas.CobordismSingularities.Test.Forget

/-!
# A circle for every singular point

In dimension one the singular points of a point link are families of isolated points, none of
them over an interval.  Forgetting the stratum, moved to the even positions, together with a
small framed circle at height `1` for every singular point is again a natural map to the framed
bordisms with free boundary.  Its target is that of forgetting the stratum, its 1-morphisms have
more components.

## Main definitions

* `CobordismSingularities.Test.circleGraph`: the circles over a set of points.
* `CobordismSingularities.Test.addCircles`: a tuple with free boundary with circles added.
* `CobordismSingularities.Test.forgetWithCircles`: the natural map.
-/

open CategoryTheory Bundle HigherBord CobordismProgram CobordismProgram.Fold
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Test

variable {m m' l l' r : ℕ} {K K' : Fin 1 → ℕ}

/-- The framed circles of radius one around `2` in the positions `1` and `2`, at height `1`, one
for each point of a set, the other positions shifted by three. -/
def circleGraph (S : Set (TotalInf 1 l)) : Set (FrGraph 0 1 l) :=
  {z | ∃ y ∈ S, ∃ u v a : ℝ, (u - 2) ^ 2 + v ^ 2 = 1 ∧
    z.1.1 = (shiftInf 1 (shiftInf u (shiftInf v y.1)), y.2) ∧
    z.1.2 = (shiftInf 0 (shiftInf (-a * v) (shiftInf (a * (u - 2)) 0)), 0) ∧
    z.2 = ⟨PUnit.unit, WithLp.toLp 2 fun _ => a⟩}

/-- The circles commute with changes of parameters. -/
theorem circleGraph_preimage (f : Fin (l' + 1) → Fin (l + 1)) (S : Set (TotalInf 1 l)) :
    circleGraph (TotalInf.map f ⁻¹' S) = GraphInf.map f ⁻¹' circleGraph S := by
  ext z
  constructor
  · rintro ⟨y, hy, u, v, a, hc, h1, h2, h3⟩
    exact ⟨TotalInf.map f y, hy, u, v, a, hc, congrArg (TotalInf.map f) h1, h2, h3⟩
  · rintro ⟨y, hy, u, v, a, hc, h1, h2, h3⟩
    have ht : (z.1.1.2.1, ExtSimplex.map f z.1.1.2.2) = y.2 :=
      congrArg (fun w : TotalInf 1 l => w.2) h1
    refine ⟨(y.1, z.1.1.2), ?_, u, v, a, hc,
      Prod.ext (congrArg (fun w : TotalInf 1 l => w.1) h1) rfl, h2, h3⟩
    show TotalInf.map f (y.1, z.1.1.2) ∈ S
    rw [show TotalInf.map f (y.1, z.1.1.2) = y from Prod.ext rfl ht]
    exact hy

/-- The circles commute with cutting down in the times. -/
theorem circleGraph_inter (B : Set ((Fin 1 → ℝ) × ExtSimplex l)) (S : Set (TotalInf 1 l)) :
    circleGraph (S ∩ {y | y.2 ∈ B}) = circleGraph S ∩ {z | z.1.1.2 ∈ B} := by
  ext z
  constructor
  · rintro ⟨y, ⟨hy, hB⟩, u, v, a, hc, h1, h⟩
    refine ⟨⟨y, hy, u, v, a, hc, h1, h⟩, ?_⟩
    show z.1.1.2 ∈ B
    rw [show z.1.1.2 = y.2 from (congrArg Prod.snd h1 :)]
    exact hB
  · rintro ⟨⟨y, hy, u, v, a, hc, h1, h⟩, hB⟩
    refine ⟨y, ⟨hy, ?_⟩, u, v, a, hc, h1, h⟩
    show y.2 ∈ B
    rw [← show z.1.1.2 = y.2 from (congrArg Prod.snd h1 :)]
    exact hB

/-- The circles commute with unions. -/
theorem circleGraph_iUnion {ι : Sort*} (S : ι → Set (TotalInf 1 l)) :
    circleGraph (⋃ b, S b) = ⋃ b, circleGraph (S b) := by
  ext z
  simp only [circleGraph, Set.mem_iUnion, Set.mem_ofPred_eq]
  exact ⟨fun ⟨y, ⟨b, hy⟩, h⟩ => ⟨b, y, hy, h⟩, fun ⟨b, y, hy, h⟩ => ⟨y, ⟨b, hy⟩, h⟩⟩

/-! ### The circles of a family of points -/

/-- A family of isolated points has no point over an interval. -/
theorem not_mem_interval (σ : PBordSimplex r 0 1 K l) {x : Total r 1 l} (hx : x ∈ σ.M)
    (j : Fin (K 0 + 1)) : ¬ ((σ.I 0).a j x.2.2 ≤ x.2.1 0 ∧ x.2.1 0 ≤ (σ.I 0).b j x.2.2) := by
  rintro ⟨h1, h2⟩
  obtain ⟨-, c, G, -, hG, -, hT⟩ := σ.cut_submersive 0 j x hx h1 h2
  obtain ⟨e, he, hpe⟩ := hT (fun _ => 1, 0) ⟨trivial, Submodule.zero_mem _⟩
  have he2 : e.2.2 = 0 := congrArg Prod.snd hpe
  have he1 : e.2.1 0 = 1 := congrFun (congrArg Prod.fst hpe) ⟨0, le_rfl⟩
  have hw : ((e.1, e.2.1) : (Fin r → ℝ) × (Fin 1 → ℝ)) ∈ verticalSpace σ.M x := by
    show ((e.1, e.2.1, 0) : Ambient r 1 l) ∈ tangentSpace _ _
    rw [tangentSpace_eq_ker hG ⟨_, hx, rfl⟩, ← he2]
    exact he
  rw [Submodule.finrank_eq_zero.1 (σ.finrank_verticalSpace hx), Submodule.mem_bot] at hw
  have := congrFun (congrArg Prod.snd hw) 0
  simp [he1] at this

/-- The circles over a family of isolated points form a framed family of curves. -/
theorem exists_circles (σ : PBordSimplex r 0 1 K l) :
    ∃ τ : StrSimplex (EuclideanSpace ℝ (Fin 1))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) (r + 3) 1 1 K l,
      τ.I = σ.I ∧ τ.graphInf = circleGraph (Total.toInf '' σ.M) := by
  let idx : Fin r → Fin (r + 3) := fun q => ⟨3 + q, by omega⟩
  have hidx : ∀ q : Fin r, (idx q : ℕ) = 3 + q := fun q => rfl
  have h012 : ∀ i : Fin (r + 3), i = 0 ∨ i = 1 ∨ i = 2 ∨ ∃ q, i = idx q := by
    intro i
    by_cases h : (i : ℕ) < 3
    · have e1 : ((1 : Fin (r + 3)) : ℕ) = 1 := rfl
      have e2 : ((2 : Fin (r + 3)) : ℕ) = 2 := rfl
      have e0 : ((0 : Fin (r + 3)) : ℕ) = 0 := rfl
      interval_cases hi : (i : ℕ)
      · exact Or.inl (Fin.ext (hi.trans e0.symm))
      · exact Or.inr (Or.inl (Fin.ext (hi.trans e1.symm)))
      · exact Or.inr (Or.inr (Or.inl (Fin.ext (hi.trans e2.symm))))
    · exact Or.inr (Or.inr (Or.inr ⟨⟨(i : ℕ) - 3, by omega⟩, Fin.ext (by rw [hidx]; simp; omega)⟩))
  have hsep : ∀ q, idx q ≠ 0 ∧ idx q ≠ 1 ∧ idx q ≠ 2 := fun q =>
    ⟨fun h => by simpa [hidx] using congrArg Fin.val h,
      fun h => by
        have := (show (idx q : ℕ) = 1 from congrArg Fin.val h)
        rw [hidx] at this
        omega,
      fun h => by
        have := (show (idx q : ℕ) = 2 from congrArg Fin.val h)
        rw [hidx] at this
        omega⟩
  have h01 : (1 : Fin (r + 3)) ≠ 0 ∧ (2 : Fin (r + 3)) ≠ 0 ∧ (2 : Fin (r + 3)) ≠ 1 :=
    ⟨fun h => absurd (show (1 : ℕ) = 0 from congrArg Fin.val h) one_ne_zero,
      fun h => absurd (show (2 : ℕ) = 0 from congrArg Fin.val h) two_ne_zero,
      fun h => absurd (show (2 : ℕ) = 1 from congrArg Fin.val h) (by omega)⟩
  let Lr : (Fin (r + 3) → ℝ) →L[ℝ] (Fin r → ℝ) :=
    ContinuousLinearMap.pi fun q => ContinuousLinearMap.proj (idx q)
  let L : Ambient (r + 3) 1 l →L[ℝ] Ambient r 1 l := Lr.prodMap (ContinuousLinearMap.id ℝ _)
  let put : ℝ → ℝ → ℝ → (Fin r → ℝ) → Fin (r + 3) → ℝ := fun a b c w i =>
    if i = 0 then a else if i = 1 then b else if i = 2 then c else
      if h : ∃ q, i = idx q then w h.choose else 0
  have hput : ∀ a b c w, put a b c w 0 = a ∧ put a b c w 1 = b ∧ put a b c w 2 = c ∧
      ∀ q, put a b c w (idx q) = w q := by
    intro a b c w
    refine ⟨if_pos rfl, by simp [put, h01.1], by simp [put, h01.2.1, h01.2.2], fun q => ?_⟩
    have h : ∃ q', idx q = idx q' := ⟨q, rfl⟩
    simp only [put, (hsep q).1, (hsep q).2.1, (hsep q).2.2, if_false, dif_pos h]
    exact congrArg w (Fin.ext (by
      have := congrArg Fin.val h.choose_spec
      simp only [hidx] at this
      omega))
  have hLput : ∀ a b c (e : Ambient r 1 l), L ((put a b c e.1, e.2) : Ambient (r + 3) 1 l) = e :=
    fun a b c e => Prod.ext (funext fun q => (hput a b c e.1).2.2.2 q) rfl
  let M : Set (Total (r + 3) 1 l) := {x | x.1 0 = 1 ∧ (x.1 1 - 2) ^ 2 + x.1 2 ^ 2 = 1 ∧
    ((fun q : Fin r => x.1 (idx q)), x.2) ∈ σ.M}
  let p0 : Ambient (r + 3) 1 l →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.fst ℝ _ _)
  let p1 : Ambient (r + 3) 1 l →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj 1).comp (ContinuousLinearMap.fst ℝ _ _)
  let p2 : Ambient (r + 3) 1 l →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj 2).comp (ContinuousLinearMap.fst ℝ _ _)
  -- the equations at a point
  have eqn : ∀ x ∈ M, ∀ {G : Type} [AddCommGroup G] [Module ℝ G]
      (p : Ambient r 1 l →ₗ[ℝ] G) (T : Submodule ℝ G),
      IsSubmersiveOnAt l (Total.toAmbient '' σ.M) p T (L x.toAmbient) →
        ∃ (c : ℕ) (F : Ambient (r + 3) 1 l → Fin c → ℝ),
          c + (1 + l) = Module.finrank ℝ (Ambient (r + 3) 1 l) ∧
          IsLocalEquation (Total.toAmbient '' M) x.toAmbient F ∧
          (∀ e, fderiv ℝ F x.toAmbient e = 0 → p (L e) ∈ T) ∧
          (∀ w ∈ T, ∃ e, fderiv ℝ F x.toAmbient e = 0 ∧ p (L e) = w) ∧
          ∀ e, fderiv ℝ F x.toAmbient e = 0 ↔ L e ∈ tangentSpace (Total.toAmbient '' σ.M)
            (L x.toAmbient) ∧ e.1 0 = 0 ∧ (x.1 1 - 2) * e.1 1 + x.1 2 * e.1 2 = 0 := by
    intro x hx G _ _ p T h
    obtain ⟨hxM, c, F, hc, hF, hmaps, hT⟩ := h
    obtain ⟨hFs, hsurj, U, hU, hxU, hMU⟩ := id hF
    have hd : HasFDerivAt
        (fun e => (Fin.cons (p0 e - 1) (Fin.cons ((p1 e - 2) * (p1 e - 2) + p2 e * p2 e - 1)
          (F (L e))) : Fin (c + 1 + 1) → ℝ))
        (p0.finCons (ContinuousLinearMap.finCons
          ((p1 x.toAmbient - 2) • p1 + (p1 x.toAmbient - 2) • p1 +
            (p2 x.toAmbient • p2 + p2 x.toAmbient • p2))
          ((fderiv ℝ F (L x.toAmbient)).comp L))) x.toAmbient :=
      HasFDerivAt.finCons (p0.hasFDerivAt.sub_const 1) (HasFDerivAt.finCons
        (((((p1.hasFDerivAt.sub_const 2).mul (p1.hasFDerivAt.sub_const 2))).add
          (p2.hasFDerivAt.mul p2.hasFDerivAt)).sub_const 1)
        (((hFs.differentiable (by simp) _).hasFDerivAt).comp x.toAmbient L.hasFDerivAt))
    have hker : ∀ e, fderiv ℝ (fun e => (Fin.cons (p0 e - 1)
        (Fin.cons ((p1 e - 2) * (p1 e - 2) + p2 e * p2 e - 1) (F (L e))) : Fin (c + 1 + 1) → ℝ))
        x.toAmbient e = 0 ↔ fderiv ℝ F (L x.toAmbient) (L e) = 0 ∧ e.1 0 = 0 ∧
          (x.1 1 - 2) * e.1 1 + x.1 2 * e.1 2 = 0 := by
      intro e
      rw [hd.fderiv, funext_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, funext_iff]
      simp [p0, p1, p2, Total.toAmbient]
      constructor
      · rintro ⟨h0, h1, h2⟩
        exact ⟨h2, h0, by linarith⟩
      · rintro ⟨h2, h0, h1⟩
        exact ⟨h0, by linarith, h2⟩
    refine ⟨c + 1 + 1, _, ?_, ⟨?_, ?_, L ⁻¹' U, hU.preimage L.continuous, hxU, ?_⟩,
      fun e he => hmaps _ ((hker e).1 he).1, fun w hw => ?_, fun e => ?_⟩
    · simp only [finrank_ambient] at hc ⊢
      omega
    · rw [contDiff_pi]
      intro i
      refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
      · simpa using p0.contDiff.sub contDiff_const
      · simpa using (((p1.contDiff.sub contDiff_const).mul (p1.contDiff.sub contDiff_const)).add
          (p2.contDiff.mul p2.contDiff)).sub contDiff_const
      · simpa using (contDiff_pi.1 (hFs.comp L.contDiff)) i
    · rw [hd.fderiv]
      intro w
      obtain ⟨e, he⟩ := hsurj (Fin.tail (Fin.tail w))
      obtain ⟨-, hq, -⟩ := hx
      refine ⟨((put (w 0) (w 1 / 2 * (x.1 1 - 2)) (w 1 / 2 * x.1 2) e.1, e.2) :
        Ambient (r + 3) 1 l), funext fun i => ?_⟩
      obtain ⟨hp0, hp1, hp2, -⟩ := hput (w 0) (w 1 / 2 * (x.1 1 - 2)) (w 1 / 2 * x.1 2) e.1
      refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
      · simpa [p0] using hp0
      · simp [p1, p2, hp1, hp2, Total.toAmbient]
        linear_combination (w 1) * hq
      · simpa [hLput, Fin.tail] using congrFun he i
    · ext e
      have hz : e ∈ (fun e => (Fin.cons (p0 e - 1)
          (Fin.cons ((p1 e - 2) * (p1 e - 2) + p2 e * p2 e - 1) (F (L e))) :
            Fin (c + 1 + 1) → ℝ)) ⁻¹' {0} ↔
          e.1 0 = 1 ∧ (e.1 1 - 2) ^ 2 + e.1 2 ^ 2 = 1 ∧ F (L e) = 0 := by
        rw [Set.mem_preimage, Set.mem_singleton_iff, finCons_eq_zero_iff, finCons_eq_zero_iff,
          sub_eq_zero, sub_eq_zero]
        simp [p0, p1, p2, sq]
      simp only [Set.mem_inter_iff, Set.mem_preimage (f := L)]
      rw [hz]
      constructor
      · rintro ⟨⟨y, ⟨h0, h1, hy⟩, rfl⟩, hyU⟩
        exact ⟨⟨h0, h1, ((Set.ext_iff.1 hMU _).1 ⟨⟨_, hy, rfl⟩, hyU⟩).1⟩, hyU⟩
      · rintro ⟨⟨h0, h1, hFe⟩, heU⟩
        obtain ⟨⟨y, hy, hye⟩, -⟩ := (Set.ext_iff.1 hMU (L e)).2 ⟨hFe, heU⟩
        refine ⟨⟨(e.1, y.2), ⟨h0, h1, ?_⟩, ?_⟩, heU⟩
        · have : (fun q : Fin r => e.1 (idx q)) = y.1 := (congrArg Prod.fst hye).symm
          exact (Prod.ext this rfl : ((fun q : Fin r => e.1 (idx q)), y.2) = y) ▸ hy
        · exact Prod.ext rfl (congrArg Prod.snd hye :)
    · obtain ⟨e, he, hpe⟩ := hT w hw
      refine ⟨((put 0 0 0 e.1, e.2) : Ambient (r + 3) 1 l), (hker _).2 ?_, by rw [hLput, hpe]⟩
      obtain ⟨hp0, hp1, hp2, -⟩ := hput 0 0 0 e.1
      exact ⟨by rw [hLput]; exact he, hp0, by simp [hp1, hp2]⟩
    · rw [hker e, tangentSpace_eq_ker hF hxM]
      rfl
  have hbase : ∀ x ∈ M, ((fun q : Fin r => x.1 (idx q)), x.2) ∈ σ.M := fun x hx => hx.2.2
  have hsub : ∀ x ∈ M, x.2 ∈ boxFamily σ.I := fun x hx =>
    σ.subset_box _ (hbase x hx)
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 σ.isBounded
  have hbdd : ∀ x ∈ M, x.1 ∈ Metric.closedBall (0 : Fin (r + 3) → ℝ) (max R 3) := by
    intro x hx
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (le_max_of_le_right (by norm_num))]
    intro i
    obtain ⟨h0, h1, h2⟩ := hx
    rcases h012 i with rfl | rfl | rfl | ⟨q, rfl⟩
    · exact le_max_of_le_right (by rw [h0]; norm_num)
    · refine le_max_of_le_right (abs_le.2 ⟨?_, ?_⟩) <;> nlinarith [sq_nonneg (x.1 2)]
    · refine le_max_of_le_right (abs_le.2 ⟨?_, ?_⟩) <;> nlinarith [sq_nonneg (x.1 1 - 2)]
    · have := hR (Set.mem_image_of_mem Prod.fst h2)
      rw [mem_closedBall_zero_iff] at this
      exact ((norm_le_pi_norm _ q).trans this).trans (le_max_left _ _)
  have hclosed : ∀ x ∈ closure M, x.2 ∈ boxFamily σ.I → x ∈ M := by
    intro x hx hbox
    refine ⟨?_, ?_, σ.isClosed _ ?_ hbox⟩
    · exact (isClosed_eq (by fun_prop) continuous_const).closure_subset_iff.2
        (fun y (hy : y ∈ M) => hy.1) hx
    · exact (isClosed_eq (show Continuous fun y : Total (r + 3) 1 l =>
        (y.1 1 - 2) ^ 2 + y.1 2 ^ 2 by fun_prop) continuous_const).closure_subset_iff.2
        (fun y (hy : y ∈ M) => hy.2.1) hx
    · exact map_mem_closure (f := fun y : Total (r + 3) 1 l =>
        (((fun q : Fin r => y.1 (idx q)), y.2) : Total r 1 l)) (by fun_prop) hx
          fun y hy => hbase y hy
  let τ : PBordSimplex (r + 3) 1 1 K l :=
    { I := σ.I
      M := M
      subset_box := hsub
      isBounded := Metric.isBounded_closedBall.subset (Set.image_subset_iff.2 hbdd)
      isClosed := hclosed
      proper := fun C hC hCc => by
        refine (((isCompact_closedBall (0 : Fin (r + 3) → ℝ) (max R 3)).prod
          hCc)).of_isClosed_subset
          ?_ fun x hx => ⟨hbdd x hx.1, hx.2⟩
        refine isClosed_of_closure_subset fun x hx => ?_
        have hxC : x.2 ∈ C := (hCc.isClosed.preimage continuous_snd).closure_subset_iff.2
          Set.inter_subset_right hx
        exact ⟨hclosed x (closure_mono Set.inter_subset_left hx) (hC hxC), hxC⟩
      submersion := fun x hx => by
        have h := σ.submersion _ (hbase x hx)
        rw [zero_add] at h
        obtain ⟨c, F, hc, hF, h1, h2, -⟩ := eqn x hx (simplexProj r 1 l) (simplexDirection l) h
        exact ⟨⟨x, hx, rfl⟩, c, F, hc, hF, h1, h2⟩
      cut_submersive := fun i j x hx h1 h2 => by
        obtain rfl : i = 0 := Subsingleton.elim _ _
        exact absurd (And.intro h1 h2) (not_mem_interval σ (hbase x hx) j) }
  have hV : ∀ x ∈ M, ∀ v : (Fin (r + 3) → ℝ) × (Fin 1 → ℝ), v ∈ verticalSpace M x ↔
      ∃ a : ℝ, v.1 0 = 0 ∧ v.1 1 = -a * x.1 2 ∧ v.1 2 = a * (x.1 1 - 2) ∧
        (∀ q, v.1 (idx q) = 0) ∧ v.2 = 0 := by
    intro x hx v
    have h := σ.submersion _ (hbase x hx)
    rw [zero_add] at h
    obtain ⟨c, F, -, hF, -, -, hk⟩ := eqn x hx (simplexProj r 1 l) (simplexDirection l) h
    have hbot : ((fun q => v.1 (idx q)), v.2) ∈ verticalSpace σ.M ((fun q => x.1 (idx q)), x.2) ↔
        (fun q => v.1 (idx q)) = 0 ∧ v.2 = 0 := by
      rw [Submodule.finrank_eq_zero.1 (σ.finrank_verticalSpace (hbase x hx)), Submodule.mem_bot,
        Prod.ext_iff]
      rfl
    show ((v.1, v.2, 0) : Ambient (r + 3) 1 l) ∈ tangentSpace (Total.toAmbient '' M) _ ↔ _
    rw [tangentSpace_eq_ker hF ⟨x, hx, rfl⟩]
    refine (hk _).trans ⟨fun ⟨h1, h0, h2⟩ => ?_, fun ⟨a, h0, h1, h2, h3, h4⟩ => ?_⟩
    · obtain ⟨h3, h4⟩ := hbot.1 h1
      refine ⟨-x.1 2 * v.1 1 + (x.1 1 - 2) * v.1 2, h0, ?_, ?_, congrFun h3, h4⟩
      · linear_combination (x.1 1 - 2) * h2 - v.1 1 * hx.2.1
      · linear_combination x.1 2 * h2 - v.1 2 * hx.2.1
    · refine ⟨hbot.2 ⟨funext h3, h4⟩, h0, ?_⟩
      show (x.1 1 - 2) * v.1 1 + x.1 2 * v.1 2 = 0
      rw [h1, h2]
      ring
  let T : ∀ x : τ.M, verticalSpace τ.M x.1 ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1) := fun x =>
    { toFun := fun v => WithLp.toLp 2 fun _ => -x.1.1 2 * v.1.1 1 + (x.1.1 1 - 2) * v.1.1 2
      map_add' := fun v w => by
        ext i
        simp
        ring
      map_smul' := fun c v => by
        ext i
        simp
        ring
      invFun := fun w => ⟨(put 0 (-w 0 * x.1.1 2) (w 0 * (x.1.1 1 - 2)) 0, 0),
        (hV x.1 x.2 _).2 ⟨w 0, by
          obtain ⟨h0, h1, h2, h3⟩ := hput 0 (-w 0 * x.1.1 2) (w 0 * (x.1.1 1 - 2)) 0
          exact ⟨h0, h1, h2, fun q => (h3 q).trans rfl, rfl⟩⟩⟩
      left_inv := fun v => by
        obtain ⟨a, h0, h1, h2, h3, h4⟩ := (hV x.1 x.2 _).1 v.2
        obtain ⟨-, hq, -⟩ := x.2
        refine Subtype.ext (Prod.ext (funext fun i => ?_) h4.symm)
        have ha : -x.1.1 2 * v.1.1 1 + (x.1.1 1 - 2) * v.1.1 2 = a := by
          rw [h1, h2]
          linear_combination a * hq
        obtain ⟨q0, q1, q2, q3⟩ := hput 0 (-a * x.1.1 2) (a * (x.1.1 1 - 2)) 0
        show put 0 (-(-x.1.1 2 * v.1.1 1 + (x.1.1 1 - 2) * v.1.1 2) * x.1.1 2)
          ((-x.1.1 2 * v.1.1 1 + (x.1.1 1 - 2) * v.1.1 2) * (x.1.1 1 - 2)) 0 i = v.1.1 i
        rw [ha]
        rcases h012 i with rfl | rfl | rfl | ⟨q, rfl⟩
        · exact q0.trans h0.symm
        · exact q1.trans h1.symm
        · exact q2.trans h2.symm
        · exact (q3 q).trans (h3 q).symm
      right_inv := fun w => by
        obtain ⟨-, hq, -⟩ := x.2
        ext i
        obtain rfl : i = 0 := Subsingleton.elim _ _
        obtain ⟨-, q1, q2, -⟩ := hput 0 (-w 0 * x.1.1 2) (w 0 * (x.1.1 1 - 2)) 0
        show -x.1.1 2 * put 0 (-w 0 * x.1.1 2) (w 0 * (x.1.1 1 - 2)) 0 1 +
          (x.1.1 1 - 2) * put 0 (-w 0 * x.1.1 2) (w 0 * (x.1.1 1 - 2)) 0 2 = w 0
        rw [q1, q2]
        linear_combination w 0 * hq }
  refine ⟨StrSimplex.ofContinuous τ (fun _ => PUnit.unit) continuous_const T
    ((FiberBundle.continuous_totalSpaceMk (EuclideanSpace ℝ (Fin 1))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) PUnit.unit).comp
        ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => by fun_prop))), rfl, ?_⟩
  have hinf : ∀ a b c : ℝ, ∀ w : Fin r → ℝ, extendZero (r + 3) (put a b c w) =
      shiftInf a (shiftInf b (shiftInf c (extendZero r w))) := by
    intro a b c w
    funext i
    obtain ⟨hp0, hp1, hp2, hp3⟩ := hput a b c w
    match i with
    | 0 => exact (dif_pos (Nat.succ_pos _)).trans hp0
    | 1 => exact (dif_pos (by omega)).trans hp1
    | 2 => exact (dif_pos (by omega)).trans hp2
    | i + 3 =>
      by_cases hi : i < r
      · show _ = extendZero r w i
        rw [extendZero, extendZero, dif_pos (by omega), dif_pos hi]
        exact (congrArg (put a b c w) (Fin.ext (by rw [hidx]; simp [Nat.add_comm]))).trans
          (hp3 ⟨i, hi⟩)
      · show _ = extendZero r w i
        rw [extendZero, extendZero, dif_neg (by omega), dif_neg hi]
  have hsplit : ∀ v : Fin (r + 3) → ℝ, extendZero (r + 3) v =
      shiftInf (v 0) (shiftInf (v 1) (shiftInf (v 2) (extendZero r fun q => v (idx q)))) := by
    intro v
    rw [← hinf]
    refine congrArg _ (funext fun i => ?_)
    obtain ⟨q0, q1, q2, q3⟩ := hput (v 0) (v 1) (v 2) fun q => v (idx q)
    rcases h012 i with rfl | rfl | rfl | ⟨q, rfl⟩
    · exact q0.symm
    · exact q1.symm
    · exact q2.symm
    · exact (q3 q).symm
  ext z
  constructor
  · rintro ⟨⟨⟨x, v⟩, hx, hv⟩, rfl⟩
    obtain ⟨a, h0, h1, h2, h3, h4⟩ := (hV x hx v).1 hv
    obtain ⟨e0, e1, e2⟩ := id hx
    have ha : -x.1 2 * v.1 1 + (x.1 1 - 2) * v.1 2 = a := by
      rw [h1, h2]
      linear_combination a * e1
    refine ⟨_, ⟨_, e2, rfl⟩, x.1 1, x.1 2, a, e1, Prod.ext ?_ rfl, Prod.ext ?_ h4, ?_⟩
    · show extendZero _ x.1 = _
      rw [hsplit, e0]
      rfl
    · show extendZero _ v.1 = _
      rw [hsplit, h0, h1, h2, show (fun q => v.1 (idx q)) = 0 from funext h3]
      congr 3
      funext i
      simp [extendZero]
    · show (⟨PUnit.unit, WithLp.toLp 2 fun _ => -x.1 2 * v.1 1 + (x.1 1 - 2) * v.1 2⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin 1)) (Bundle.Trivial PUnit _)) = _
      rw [ha]
  · rintro ⟨_, ⟨y, hy, rfl⟩, u, v, a, hc, h1, h2, h3⟩
    obtain ⟨hp0, hp1, hp2, hp3⟩ := hput 1 u v y.1
    obtain ⟨hq0, hq1, hq2, hq3⟩ := hput 0 (-a * v) (a * (u - 2)) 0
    have hx : ((put 1 u v y.1, y.2) : Total (r + 3) 1 l) ∈ M := by
      refine ⟨hp0, ?_, ?_⟩
      · show (put 1 u v y.1 1 - 2) ^ 2 + put 1 u v y.1 2 ^ 2 = 1
        rw [hp1, hp2]
        exact hc
      · show ((fun q => put 1 u v y.1 (idx q)), y.2) ∈ σ.M
        rw [funext hp3]
        exact hy
    refine ⟨⟨((put 1 u v y.1, y.2), (put 0 (-a * v) (a * (u - 2)) 0, 0)), hx,
      (hV _ hx _).2 ⟨a, hq0, hq1.trans (show _ = -a * put 1 u v y.1 2 by rw [hp2]),
        hq2.trans (show _ = a * (put 1 u v y.1 1 - 2) by rw [hp1]), hq3, rfl⟩⟩,
      Prod.ext (Prod.ext ?_ ?_) ?_⟩
    · rw [h1]
      exact Prod.ext (hinf 1 u v y.1) rfl
    · rw [h2]
      refine Prod.ext ((hinf _ _ _ _).trans ?_) rfl
      congr 3
      funext i
      simp [extendZero]
    · rw [h3]
      show (⟨PUnit.unit, WithLp.toLp 2 fun _ =>
        -put 1 u v y.1 2 * put 0 (-a * v) (a * (u - 2)) 0 1 +
          (put 1 u v y.1 1 - 2) * put 0 (-a * v) (a * (u - 2)) 0 2⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin 1)) (Bundle.Trivial PUnit _)) = _
      rw [hp1, hp2, hq1, hq2, show -v * (-a * v) + (u - 2) * (a * (u - 2)) = a by
        linear_combination a * hc]

/-! ### Adding the circles -/

/-- The spread to the even positions keeps the height. -/
theorem bodyEmb_zero_apply_zero (v : ℕ → ℝ) : bodyEmb 0 v 0 = v 0 := by
  have h0 : linkBody 0 0 = 0 := by simp [linkBody]
  have h := (linkBody_injective 0).extend_apply v (0 : ℕ → ℝ) 0
  rwa [h0] at h

/-- The spread commutes with changes of parameters. -/
theorem moveBody_preimage (f : Fin (l' + 1) → Fin (l + 1)) (G : Set (FrGraph 0 1 l)) :
    moveBody 0 '' (GraphInf.map f ⁻¹' G) = GraphInf.map f ⁻¹' (moveBody 0 '' G) := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨GraphInf.map f w, hw, rfl⟩
  · rintro ⟨w, hw, e⟩
    have h1 : bodyEmb 0 w.1.1.1 = z.1.1.1 := congrArg (fun q => q.1.1.1) e
    have h2 : bodyEmb 0 w.1.2.1 = z.1.2.1 := congrArg (fun q => q.1.2.1) e
    have h3 : w.1.1.2 = (z.1.1.2.1, ExtSimplex.map f z.1.1.2.2) :=
      congrArg (fun q => q.1.1.2) e
    have h4 : w.1.2.2 = z.1.2.2 := congrArg (fun q => q.1.2.2) e
    refine ⟨(((w.1.1.1, z.1.1.2), w.1.2), w.2), ?_,
      Prod.ext (Prod.ext (Prod.ext h1 rfl) (Prod.ext h2 h4)) (congrArg Prod.snd e :)⟩
    show GraphInf.map f _ ∈ G
    rwa [show GraphInf.map f (((w.1.1.1, z.1.1.2), w.1.2), w.2) = w from
      Prod.ext (Prod.ext (Prod.ext rfl h3.symm) rfl) rfl]

/-- The spread to the even positions leaves the position `1` empty. -/
theorem bodyEmb_zero_apply_one (v : ℕ → ℝ) : bodyEmb 0 v 1 = 0 :=
  Function.extend_apply' _ _ _ fun ⟨q, hq⟩ => by
    simp [linkBody] at hq
    omega

/-- The graph spread to the even positions, with circles over a set of points. -/
def withCircles (G : Set (FrGraph 0 1 l)) (S : Set (TotalInf 1 l)) : Set (FrGraph 0 1 l) :=
  moveBody 0 '' G ∪ circleGraph S

/-- A spread graph does not meet circles. -/
theorem disjoint_moveBody_circleGraph (G : Set (FrGraph 0 1 l)) (S : Set (TotalInf 1 l)) :
    Disjoint ((fun z => z.1.1) '' (moveBody 0 '' G))
      ((fun z : FrGraph 0 1 l => z.1.1) '' circleGraph S) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨_, ⟨z, -, rfl⟩, rfl⟩ ⟨w, ⟨y, -, u, v, a, hc, h1, -, -⟩, hw⟩
  have h : u = bodyEmb 0 z.1.1.1 1 :=
    ((congrArg (fun q : TotalInf 1 l => q.1 1) h1).symm.trans
      (congrArg (fun q : TotalInf 1 l => q.1 1) hw) :)
  rw [bodyEmb_zero_apply_one] at h
  subst h
  nlinarith [sq_nonneg v]

/-- Spreading a tuple with free boundary and adding the circles over disjoint families of points
gives a tuple with free boundary. -/
theorem addCircles_property (P : StableFrBdryTuple 0 1 m K l) (S : Fin m → Set (TotalInf 1 l))
    (hS : ∃ (r : ℕ) (σ : Fin m → PBordSimplex r 0 1 K l),
      Pairwise (Function.onFun Disjoint fun β => (σ β).M) ∧
        ∀ β, (σ β).I = P.1.1.1 ∧ Total.toInf '' (σ β).M = S β) :
    (∃ q : StableStrTuple (EuclideanSpace ℝ (Fin 1))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 1 m K l, q.1.1 = P.1.1.1 ∧
      (∀ β, GraphInf.IsTransverse P.1.1.1 (q.1.2 β)) ∧
        ∀ β, withCircles (P.1.1.2 β) (S β) = q.1.2 β ∩
          GraphInf.halfSpace (EuclideanSpace ℝ (Fin 1))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 l) ∧
      ∀ β, GraphInf.IsInwardFramed (withCircles (P.1.1.2 β) (S β)) := by
  obtain ⟨q₀, hI₀, htr, hG⟩ := P.1.2
  obtain ⟨⟨rA, hA⟩, hAd⟩ := tuple_moveBody 0 q₀
  obtain ⟨rS, σ, hSd, hσ⟩ := hS
  have hC : ∀ β, ∃ τ : StrSimplex (EuclideanSpace ℝ (Fin 1))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) (rS + 3) 1 1 K l,
      τ.I = P.1.1.1 ∧ τ.graphInf = circleGraph (S β) := fun β => by
    obtain ⟨τ, h1, h2⟩ := exists_circles (σ β)
    exact ⟨τ, h1.trans (hσ β).1, by rw [h2, (hσ β).2]⟩
  let G : Fin (m + m) → Set (FrGraph 0 1 l) :=
    Fin.append (fun β => moveBody 0 '' q₀.1.2 β) fun β => circleGraph (S β)
  have hGL : ∀ β, G (β.castAdd m) = moveBody 0 '' q₀.1.2 β := fun β => Fin.append_left _ _ β
  have hGR : ∀ β, G (β.natAdd m) = circleGraph (S β) := fun β => Fin.append_right _ _ β
  have hGp : (∃ R : ℕ, ∀ b : Fin (m + m), ∃ τ : StrSimplex (EuclideanSpace ℝ (Fin 1))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) R 1 1 K l,
      τ.I = P.1.1.1 ∧ τ.graphInf = G b) ∧
      Pairwise (Function.onFun Disjoint fun b => GraphInf.support (EuclideanSpace ℝ (Fin 1))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) (G b)) := by
    refine ⟨⟨rA + (rS + 3), fun b => ?_⟩, ?_⟩
    · refine Fin.addCases (fun β => ?_) (fun β => ?_) b
      · obtain ⟨τ, h1, h2⟩ := hA β
        obtain ⟨τ', h1', h2'⟩ := τ.exists_graphInf_eq (Nat.le_add_right rA (rS + 3))
        exact ⟨τ', h1'.trans (h1.trans hI₀), by rw [h2', h2, hGL]⟩
      · obtain ⟨τ, h1, h2⟩ := hC β
        obtain ⟨τ', h1', h2'⟩ := τ.exists_graphInf_eq (Nat.le_add_left (rS + 3) rA)
        exact ⟨τ', h1'.trans h1, by rw [h2', h2, hGR]⟩
    · intro b b' hne
      refine Fin.addCases (fun β => ?_) (fun β => ?_) b
        (motive := fun b => b ≠ b' → Disjoint (GraphInf.support _ _ (G b))
          (GraphInf.support _ _ (G b'))) hne
      · refine Fin.addCases (fun β' hne => ?_) (fun β' _ => ?_) b'
        · rw [hGL, hGL]
          exact hAd fun h => hne (congrArg (Fin.castAdd m) h)
        · rw [hGL, hGR]
          exact disjoint_moveBody_circleGraph (q₀.1.2 β) (S β')
      · refine Fin.addCases (fun β' _ => ?_) (fun β' hne => ?_) b'
        · rw [hGL, hGR]
          exact (disjoint_moveBody_circleGraph (q₀.1.2 β') (S β)).symm
        · rw [hGR, hGR]
          refine Set.disjoint_left.2 ?_
          rintro _ ⟨z, ⟨y, hy, u, v, a, hc, h1, -, -⟩, rfl⟩ ⟨w,
            ⟨y', hy', u', v', a', -, h1', -, -⟩, hw⟩
          have hyy : y = y' := by
            have e := ((h1'.symm.trans hw).trans h1 :)
            exact Prod.ext (funext fun p => (congrFun (congrArg Prod.fst e) (p + 3)).symm)
              (congrArg Prod.snd e).symm
          rw [← (hσ β).2] at hy
          rw [← (hσ β').2, ← hyy] at hy'
          obtain ⟨x, hx, rfl⟩ := hy
          obtain ⟨x', hx', e⟩ := hy'
          exact Set.disjoint_left.1 (hSd fun h => hne (congrArg (Fin.natAdd m) h)) hx
            (Total.toInf_injective e ▸ hx')
  let Q : StableStrTuple (EuclideanSpace ℝ (Fin 1))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 1 (m + m) K l :=
    ⟨(P.1.1.1, G), hGp⟩
  let f : Fin (m + m + 1) → Fin (m + 1) :=
    Fin.cases 0 fun b => (Fin.append id id b).succ
  have hfL : ∀ β : Fin m, f (β.castAdd m).succ = β.succ := fun β =>
    congrArg Fin.succ (Fin.append_left id id β)
  have hfR : ∀ β : Fin m, f (β.natAdd m).succ = β.succ := fun β =>
    congrArg Fin.succ (Fin.append_right id id β)
  have hq : ∀ β, (Q.gamma f).1.2 β = moveBody 0 '' q₀.1.2 β ∪ circleGraph (S β) := by
    intro β
    show (⋃ b : Fin (m + m), ⋃ (_ : f b.succ = β.succ), G b) = _
    ext z
    simp only [Set.mem_iUnion, exists_prop, Set.mem_union]
    constructor
    · rintro ⟨b, hb, hz⟩
      induction b using Fin.addCases with
      | left b =>
        rw [hfL] at hb
        rw [hGL, Fin.succ_injective _ hb] at hz
        exact Or.inl hz
      | right b =>
        rw [hfR] at hb
        rw [hGR, Fin.succ_injective _ hb] at hz
        exact Or.inr hz
    · rintro (hz | hz)
      · exact ⟨β.castAdd m, hfL β, by rwa [hGL]⟩
      · exact ⟨β.natAdd m, hfR β, by rwa [hGR]⟩
  have hcirc : ∀ β, ∀ z ∈ circleGraph (S β), z.1.1.1 0 = 1 := by
    rintro β z ⟨y, -, u, v, a, -, h1, -, -⟩
    rw [h1]
    rfl
  refine ⟨⟨Q.gamma f, rfl, fun β => ?_, fun β => ?_⟩, fun β => ?_⟩
  · rw [hq]
    refine ⟨?_, ?_⟩
    · rintro _ (⟨w, hw, rfl⟩ | hz) h0
      · obtain ⟨w', hw', hpt, hne⟩ := (htr β).1 w hw ((bodyEmb_zero_apply_zero _).symm.trans h0)
        exact ⟨moveBody 0 w', Or.inl ⟨w', hw', rfl⟩,
          congrArg (fun y : TotalInf 1 l => ((bodyEmb 0 y.1, y.2) : TotalInf 1 l)) hpt,
          fun h => hne ((bodyEmb_zero_apply_zero _).symm.trans h)⟩
      · rw [hcirc β _ hz] at h0
        exact absurd h0 one_ne_zero
    · rintro i j _ (⟨w, hw, rfl⟩ | hz) h0 h1 h2
      · obtain ⟨w', hw', hpt, hne, hbox⟩ :=
          (htr β).2 i j w hw ((bodyEmb_zero_apply_zero _).symm.trans h0) h1 h2
        exact ⟨moveBody 0 w', Or.inl ⟨w', hw', rfl⟩,
          congrArg (fun y : TotalInf 1 l => ((bodyEmb 0 y.1, y.2) : TotalInf 1 l)) hpt,
          fun h => hne ((bodyEmb_zero_apply_zero _).symm.trans h), hbox⟩
      · rw [hcirc β _ hz] at h0
        exact absurd h0 one_ne_zero
  · rw [hq, hG β]
    ext z
    constructor
    · rintro (⟨w, ⟨hw, hh⟩, rfl⟩ | hz)
      · exact ⟨Or.inl ⟨w, hw, rfl⟩, hh.trans_eq (bodyEmb_zero_apply_zero _).symm⟩
      · exact ⟨Or.inr hz, show 0 ≤ z.1.1.1 0 from (hcirc β _ hz).symm ▸ zero_le_one⟩
    · rintro ⟨⟨w, hw, rfl⟩ | hz, hh⟩
      · exact Or.inl ⟨w, ⟨hw, hh.trans_eq (bodyEmb_zero_apply_zero _)⟩, rfl⟩
      · exact Or.inr hz
  · rintro _ (⟨w, hw, rfl⟩ | hz) h0
    · show SignType.sign (GraphInf.lastCoord w) = SignType.sign (bodyEmb 0 w.1.2.1 0)
      rw [bodyEmb_zero_apply_zero]
      exact P.2 β w hw ((bodyEmb_zero_apply_zero _).symm.trans h0)
    · rw [hcirc β _ hz] at h0
      exact absurd h0 one_ne_zero

/-- A tuple with free boundary spread to the even positions, with circles over disjoint families
of points added. -/
def addCircles (P : StableFrBdryTuple 0 1 m K l) (S : Fin m → Set (TotalInf 1 l))
    (hS : ∃ (r : ℕ) (σ : Fin m → PBordSimplex r 0 1 K l),
      Pairwise (Function.onFun Disjoint fun β => (σ β).M) ∧
        ∀ β, (σ β).I = P.1.1.1 ∧ Total.toInf '' (σ β).M = S β) :
    StableFrBdryTuple 0 1 m K l :=
  ⟨⟨(P.1.1.1, fun β => withCircles (P.1.1.2 β) (S β)), (addCircles_property P S hS).1⟩,
    (addCircles_property P S hS).2⟩

/-! ### The natural map -/

variable {X : SingularityShape 1 1} (hX : IsPointLink X) [Unique (X.Label 0)]
  [Unique (X.Label (0 : Fin 1).succ)]

/-- The singular points of a tuple. -/
def singularPoints (p : X.Tuple m K l) (β : Fin m) : Set (TotalInf 1 l) :=
  (fun z => z.1.1) '' p.1.2 (0 : Fin 1).succ β

omit [Unique (X.Label 0)] [Unique (X.Label (0 : Fin 1).succ)] in
/-- The singular points of a tuple form disjoint families. -/
theorem exists_singularPoints (p : X.Tuple m K l) :
    ∃ (r : ℕ) (σ : Fin m → PBordSimplex r 0 1 K l),
      Pairwise (Function.onFun Disjoint fun β => (σ β).M) ∧
        ∀ β, (σ β).I = p.1.1 ∧ Total.toInf '' (σ β).M = singularPoints p β := by
  obtain ⟨r, σ, hd, hσ⟩ := p.2.1 (0 : Fin 1).succ
  refine ⟨r, σ, hd, fun β => ⟨(hσ β).1, ?_⟩⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨F, -, -, hFG⟩ := (hσ β).2.2
    let q : cornerBundle (σ β).M (1 - ((0 : Fin 1).succ : ℕ)) := ⟨(x, 0),
      ⟨hx, Submodule.zero_mem _⟩, fun _ hq => absurd hq (Nat.not_lt_zero _)⟩
    exact ⟨_, hFG.symm.subset (Set.mem_range_self q), rfl⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x, hx, e⟩ := (hσ β).2.2.exists_mem hz
    exact ⟨x, hx, e.symm⟩

/-- The forgotten tuple with a circle for every singular point. -/
def circledTuple (p : X.Tuple m K l) : StableFrBdryTuple 0 1 m K l :=
  addCircles (forgetTuple hX p) (singularPoints p) (exists_singularPoints p)

/-- The circled tuple commutes with the spatial structure maps. -/
theorem circledTuple_spatial (f : Fin (l' + 1) → Fin (l + 1)) (p : X.Tuple m K l) :
    circledTuple hX (p.spatial f) = (circledTuple hX p).spatial f := by
  refine Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun β => ?_)))
  show withCircles ((forgetTuple hX (p.spatial f)).1.1.2 β) _ =
    GraphInf.map f ⁻¹' withCircles ((forgetTuple hX p).1.1.2 β) _
  rw [forgetTuple_spatial, withCircles, withCircles, Set.preimage_union, ← circleGraph_preimage]
  refine congrArg₂ _ (moveBody_preimage f _) (congrArg _ ?_)
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨GraphInf.map f z, hz, rfl⟩
  · rintro ⟨z, hz, e⟩
    refine ⟨((y, z.1.2), z.2), ?_, rfl⟩
    show GraphInf.map f _ ∈ p.1.2 (0 : Fin 1).succ β
    rwa [show GraphInf.map f ((y, z.1.2), z.2) = z from Prod.ext (Prod.ext e.symm rfl) rfl]

/-- The circled tuple commutes with the simplicial structure maps. -/
theorem circledTuple_reindex (g : ∀ d : Fin 1, Fin (K' d + 1) →o Fin (K d + 1))
    (p : X.Tuple m K l) : circledTuple hX (p.reindex g) = (circledTuple hX p).reindex g := by
  refine Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun β => ?_)))
  let B := boxFamily fun d => (p.1.1 d).reindex (g d)
  show withCircles ((forgetTuple hX (p.reindex g)).1.1.2 β) _ =
    withCircles ((forgetTuple hX p).1.1.2 β) _ ∩ {z | z.1.1.2 ∈ B}
  rw [forgetTuple_reindex, withCircles, withCircles, Set.union_inter_distrib_right,
    ← circleGraph_inter]
  exact congrArg₂ _ (Set.image_inter_preimage (moveBody 0) _ {z | z.1.1.2 ∈ B})
    (congrArg _ (Set.image_inter_preimage (fun z : X.Graph (0 : Fin 1).succ l => z.1.1)
      (p.1.2 (0 : Fin 1).succ β) {y : TotalInf 1 l | y.2 ∈ B}))

/-- The circled tuple commutes with pointed maps. -/
theorem circledTuple_gamma (f : Fin (m + 1) → Fin (m' + 1)) (p : X.Tuple m K l) :
    circledTuple hX (p.gamma f) = (circledTuple hX p).gamma f := by
  refine Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun b => ?_)))
  show withCircles ((forgetTuple hX (p.gamma f)).1.1.2 b) _ =
    ⋃ β : Fin m, ⋃ (_ : f β.succ = b.succ), withCircles ((forgetTuple hX p).1.1.2 β) _
  rw [forgetTuple_gamma]
  simp only [withCircles, singularPoints, Set.iUnion_union_distrib, ← circleGraph_iUnion]
  exact congrArg₂ _ (Set.image_iUnion₂ _ _) (congrArg _ (Set.image_iUnion₂ _ _))

/-- **Forgetting the stratum with a circle for every singular point**: a natural map to the framed
bordisms with free boundary. -/
def forgetWithCircles : X.bord ⟶ PBordFrBdryGamma 0 1 where
  app _ :=
    { app := fun _ =>
        { app := fun _ => TypeCat.ofHom (circledTuple hX)
          naturality := fun _ _ f => by
            ext p : 3
            exact circledTuple_spatial hX f.unop.toOrderHom p }
      naturality := fun _ _ g => by
        ext L p : 4
        exact circledTuple_reindex hX (fun d => (g.unop d).toOrderHom) p }
  naturality _ _ f := by
    ext K L p : 6
    exact circledTuple_gamma hX f.hom.toFun p

end CobordismSingularities.Test
