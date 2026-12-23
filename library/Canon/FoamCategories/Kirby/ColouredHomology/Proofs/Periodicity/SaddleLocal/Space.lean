/-
The saddle relation for tubes in space, from that among alternating parallels.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Periodicity.SaddleLocal.SubBirth
import Canon.Lasagna.SphereProduct.Proofs.Shapes.Operators

/-!
# The saddle relation for tubes in space

About the strands of a cable lie narrow tubes, one each, running along them.  In the cable with
one parallel of each the saddle relation is that among three alternating parallels.  The motion
to the cable of the tube carries the bare annuli and the dots to one another, and the exchange of
the two like parallels to a braid of that permutation, so the relation holds in the tube.

## Main results

* `FoamCat.KirbyColour.hasSaddleRelation_toSphere`: the relation for a tube in space.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set

noncomputable section

namespace FoamCat.KirbyColour

open Lasagna (Strand CableBraid cable)
open Lasagna.SubTube (place birthImage)

variable {F : Type} [Field F] {n : ℕ}
  {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {A : Lasagna.Theory.{0} F 2}
  {x : A.space Lasagna.roundUnknot (0, ((2 : ℕ) : ℤ) - 1)}

/-- One parallel of each narrow tube, all positive. -/
private def onePair (N : ℕ) : (Fin N → ℕ) × (Fin N → ℕ) := (fun _ => 1, fun _ => 0)

/-- The strands of `onePair` are the narrow tubes. -/
private def onePairEquiv (N : ℕ) : Strand (onePair N) ≃ Fin N where
  toFun a := a.1
  invFun j := ⟨j, .inl ⟨0, Nat.one_pos⟩⟩
  left_inv := by
    rintro ⟨j, ⟨x, hx⟩ | ⟨x, hx⟩⟩
    · obtain rfl : x = 0 := Nat.lt_one_iff.1 hx
      rfl
    · exact absurd hx (Nat.not_lt_zero x)
  right_inv _ := rfl

/-- The parallels of the alternating cable with one parallel each are the narrow tubes. -/
private def oneParallelEquiv (N : ℕ) : Parallel (fun _ : Fin N => 1) ≃ Fin N where
  toFun a := a.1
  invFun j := ⟨j, 0⟩
  left_inv := by
    rintro ⟨j, x⟩
    exact congrArg (Sigma.mk j) (Subsingleton.elim 0 x)
  right_inv _ := rfl

/-- Places in narrow discs stay close to their middles. -/
private theorem abs_re_place_le {ε δ p : ℝ} (hε : 0 < ε) (hδ : δ * δ = 1) (z : ℂ) :
    |(place ε δ p z).re| ≤ |p| + 2 * ε := by
  have h : |Real.arctan z.re| ≤ 2 :=
    (abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩).trans
      (by linarith [Real.pi_le_four])
  have hd : |δ| = 1 := by
    rcases mul_self_eq_one_iff.1 hδ with e | e <;> simp [e]
  rw [Lasagna.SubTube.re_place]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul, hd, one_mul, abs_mul, abs_of_pos hε, mul_comm 2 ε]
  exact mul_le_mul_of_nonneg_left h hε.le

/-- **The saddle relation for a tube in space**, given for all tubes in space that fields swept in
the layers are ignored, unique generators, the action of braids and the neck of two parallels. -/
theorem hasSaddleRelation_toSphere
    (hF : ∀ {M : ℕ} {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) M} (S : Knot.Tube K),
      A.IgnoresSweptFields S.toSphere)
    (hU : ∀ {M : ℕ} {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) M} (S : Knot.Tube K),
      HasUniqueGeneratorShells A S)
    (hfac : ∀ {M : ℕ} {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) M} (S : Knot.Tube K) l,
      A.FactorsThroughSymmetricGroups S.toSphere l)
    (hneck : ∀ {M : ℕ} {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) M} (S : Knot.Tube K)
      (m : Fin M → ℕ) (i : Fin M) (a : ℕ) (ha : a < m i),
      parallelDot S A (pairParallel ha.le false) x + parallelDot S A (pairParallel ha.le true) x =
        (birthMap A S ha.le rfl ∘ₗ deathMap A S ha.le rfl) ∘ₗ
            parallelDot S A (pairParallel ha.le false) x +
          parallelDot S A (pairParallel ha.le false) x ∘ₗ
            (birthMap A S ha.le rfl ∘ₗ deathMap A S ha.le rfl))
    (T : Knot.Tube L) : Lasagna.HasSaddleRelation A T.toSphere x := by
  intro k R s β E hRs hE hβ
  -- one narrow tube about each strand
  set N := Fintype.card (Strand k)
  let u := Fintype.equivFin (Strand k)
  let c : Fin N → Fin n := fun j => (u.symm j).1
  let δ : Fin N → ℝ := fun j => (u.symm j).direction
  let p : Fin N → ℝ := fun j => (u.symm j).point.re
  let j₀ := u R
  let k₀ := onePair N
  let α : Strand k₀ ≃ Strand k := (onePairEquiv N).trans u.symm
  let r₀ : Strand k₀ := (onePairEquiv N).symm j₀
  let f₀ : Parallel (fun _ : Fin N => 1) ≃ Strand k₀ :=
    (oneParallelEquiv N).trans (onePairEquiv N).symm
  obtain ⟨C, hC, hCle⟩ := Lasagna.exists_norm_point_le (k := Lasagna.addPair k R.1)
  obtain ⟨C', hC', hCle'⟩ := Lasagna.exists_norm_point_le (k := Lasagna.addPair k₀ j₀)
  obtain ⟨ε, hε, L', T', hT'⟩ := Lasagna.SubTube.exists_subTube T c δ p
    (fun j => (Lasagna.Shape.isPlaced_cable T.toSphere k).dir_sq _)
    (fun j j' h h' => u.symm.injective (Strand.point_injective h
      (Complex.ext h' (by rw [Lasagna.Shape.point_im, Lasagna.Shape.point_im]))))
    (η := (1 - C) / 4) (by linarith)
  have hα : ∀ a : Strand k₀, (α a).1 = c a.1 ∧ (α a).direction = δ a.1 * a.direction := fun a => by
    refine ⟨rfl, ?_⟩
    obtain ⟨j, rfl⟩ := (onePairEquiv N).symm.surjective a
    exact (mul_one _).symm
  have hαR : α r₀ = R := by simp [α, r₀, j₀]
  have hj₀ : c j₀ = R.1 := by simp [c, j₀]
  have hs : δ j₀ = if s then 1 else -1 := by
    simp only [δ, j₀, Equiv.symm_apply_apply, hRs, Strand.direction_born]
  have hp : ∀ a : Strand (Lasagna.addPair k₀ j₀),
      |(place ε (δ a.1) (p a.1) a.point).re| ≤ (1 + C) / 2 := fun a => by
    have hsq := (Lasagna.Shape.isPlaced_cable T.toSphere k).dir_sq (u.symm a.1)
    refine (abs_re_place_le hT'.pos hsq _).trans ?_
    have h₀ := (Complex.abs_re_le_norm _).trans (hCle (Strand.old R.1 (u.symm a.1)))
    rw [Strand.point_old] at h₀
    linarith
  obtain ⟨P, e, e₁, hP, hP0, hP1, hball, he, hsq, hd⟩ :=
    Lasagna.SubTube.exists_birth_square hT' (hF T) α hα hj₀ hs (C := (1 + C) / 2) (by linarith)
      hp (fun a => (Complex.abs_re_le_norm _).trans ((hCle a).trans (by linarith))) (x := x)
  set G := birthImage α j₀ R.1 s
  have hGR : G (Strand.old j₀ r₀) = Strand.old R.1 R := by
    rw [Lasagna.SubTube.birthImage_old, hαR]
  have hGs : G (Strand.born k₀ j₀ true) = Strand.born k R.1 s := by
    rw [Lasagna.SubTube.birthImage_born]
    cases s <;> rfl
  set a₀ := Strand.old j₀ r₀
  set b₀ := Strand.born k₀ j₀ true
  set π : Strand (Lasagna.addPair k₀ j₀) ≃ Strand (Lasagna.addPair k₀ j₀) := Equiv.swap a₀ b₀
  have hπ : ∀ a, (π a).1 = a.1 ∧ (π a).direction = a.direction := fun a => by
    have h1 : a₀.1 = b₀.1 := by simp [a₀, b₀, r₀, onePairEquiv]
    have h2 : a₀.direction = b₀.direction := by
      rw [Strand.direction_old, Strand.direction_born]
      rfl
    rcases eq_or_ne a a₀ with rfl | ha
    · rw [Equiv.swap_apply_left]; exact ⟨h1.symm, h2.symm⟩
    rcases eq_or_ne a b₀ with rfl | hb
    · rw [Equiv.swap_apply_right]; exact ⟨h1, h2⟩
    · rw [Equiv.swap_apply_of_ne_of_ne ha hb]; exact ⟨rfl, rfl⟩
  -- the exchange of the two like parallels in the narrow tube
  have hpl := Lasagna.Shape.isPlaced_cable T'.toSphere (Lasagna.addPair k₀ j₀)
  obtain ⟨lam, hlam, hlam'⟩ := Lasagna.Shape.exists_bends
    (σ := Strand (Lasagna.addPair k₀ j₀)) (η := min ((1 - C) / 4) ((1 - C') / 4))
    (lt_min (by linarith) (by linarith))
  let Q := Lasagna.Shape.linePath (fun a : Strand (Lasagna.addPair k₀ j₀) => a.point.re)
    (fun a => (π a).point.re) lam
  have hreal : ∀ a : Strand (Lasagna.addPair k₀ j₀), (a.point.re : ℂ) = a.point := fun a =>
    Complex.ext rfl (by simp [Lasagna.Shape.point_im])
  have Q0 : ∀ a, Q a 0 = a.point := fun a =>
    (Lasagna.Shape.linePath_zero _ _ _ a).trans (hreal a)
  have Q1 : ∀ a, Q a 1 = (π a).point := fun a =>
    (Lasagna.Shape.linePath_one _ _ _ a).trans (hreal _)
  have hQ : Lasagna.Shape.IsMotion (fun a : Strand (Lasagna.addPair k₀ j₀) => a.1)
      Strand.direction Q := by
    refine Lasagna.Shape.isMotion_linePath hpl.dir_sq hlam (fun a b h e => ?_) fun a b h e => ?_
    · exact Strand.point_injective h ((hreal a).symm.trans ((congrArg _ e).trans (hreal b)))
    · exact π.injective (Strand.point_injective (((hπ a).1.trans h).trans (hπ b).1.symm)
        ((hreal _).symm.trans ((congrArg _ e).trans (hreal _))))
  have hQball : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, ‖Q a t‖ < 1 := fun a t ht =>
    Lasagna.Shape.norm_linePath_lt a (C := C') (η := (1 - C') / 4)
      ((Complex.abs_re_le_norm _).trans (hCle' a))
      ((Complex.abs_re_le_norm _).trans (hCle' _)) (hlam' a).1
      ((hlam' a).2.trans (min_le_right _ _)) (by linarith) ht
  have hQ₀ : Lasagna.Shape.IsPlaced T'.toSphere (cable T'.toSphere (Lasagna.addPair k₀ j₀))
      (fun a : Strand (Lasagna.addPair k₀ j₀) => a.1) (fun a => Q a 0) Strand.direction := by
    simpa only [Q0] using hpl
  have hQ₁ : Lasagna.Shape.IsPlaced T'.toSphere (cable T'.toSphere (Lasagna.addPair k₀ j₀))
      (fun a : Strand (Lasagna.addPair k₀ j₀) => a.1) (fun a => Q a 1) Strand.direction :=
    hpl.reindex π (fun a => (hπ a).1.symm) Q1 fun a => (hπ a).2.symm
  obtain ⟨q, hq, -⟩ := A.exists_motionEquiv hQ hQ₀ hQ₁
  obtain ⟨hstill, hid⟩ := A.isMotionMap_still hpl.dir_sq
    (fun a b h e => Strand.point_injective h e) hpl
  obtain ⟨β', E', hE', hβ', hmapE'⟩ := A.exists_braid_motionMap hQ hstill Q0
    (fun a t ht => ⟨hQball a t ht, (hCle' a).trans_lt hC'⟩) hQ₀ π (Equiv.refl _)
    (fun a => ⟨⟨(hπ a).1, (hπ a).2, Q1 a⟩, rfl, rfl, rfl⟩) hq hid
  rw [LinearMap.comp_id] at hmapE'
  have hy' := saddleRelation_of_alternating (F := F) (hF T') (hU T') (fun l => hfac T' l)
    (x := x) (f := f₀) (fun q => ⟨rfl, by
      obtain ⟨j, rfl⟩ := (oneParallelEquiv N).symm.surjective q
      exact (pow_zero _).symm⟩) (i := j₀) (a := 0) Nat.one_pos
    (hneck T' (fun _ => 1) j₀ 0 Nat.one_pos) true
    (by rw [Strand.direction_born]; exact (pow_zero _).symm) β' E' hE' (Equiv.ext hβ')
  rw [hmapE'] at hy'
  -- the exchange in the tube
  let Qb : Strand (Lasagna.addPair k₀ j₀) → ℝ → ℂ := fun a t =>
    place ε (δ a.1) (p a.1) (Q a t)
  have hQb : Lasagna.Shape.IsMotion (fun a : Strand (Lasagna.addPair k₀ j₀) => c a.1)
      (fun a => δ a.1 * a.direction) Qb := Lasagna.SubTube.isMotion_push hT' hQ
  have hqb : A.IsMotionMap (fun a : Strand (Lasagna.addPair k₀ j₀) => c a.1)
      (fun a => δ a.1 * a.direction) Qb T.toSphere 0 1 q.toLinearMap :=
    Lasagna.SubTube.isMotionMap_push hT' hQ hQ₀ hQ₁ hq
  have hc : (fun a => c (π a).1) = fun a : Strand (Lasagna.addPair k₀ j₀) => c a.1 :=
    funext fun a => by rw [(hπ a).1]
  have hdir : (fun a => δ (π a).1 * (π a).direction) =
      fun a : Strand (Lasagna.addPair k₀ j₀) => δ a.1 * a.direction :=
    funext fun a => by rw [(hπ a).1, (hπ a).2]
  have hPπ : Lasagna.Shape.IsMotion (fun a : Strand (Lasagna.addPair k₀ j₀) => c a.1)
      (fun a => δ a.1 * a.direction) fun a => P (π a) := by
    have := hP.reindex π
    simp only [Function.comp_def, hc, hdir] at this
    exact this
  have heπ : A.IsMotionMap (fun a : Strand (Lasagna.addPair k₀ j₀) => c a.1)
      (fun a => δ a.1 * a.direction) (fun a => P (π a)) T.toSphere 0 1 e := by
    have := he.reindex π
    simp only [Function.comp_def, hc, hdir] at this
    exact this
  have hKs : Lasagna.Shape.IsPlaced T.toSphere (cable T'.toSphere (Lasagna.addPair k₀ j₀))
      (fun a : Strand (Lasagna.addPair k₀ j₀) => c a.1) (fun a => P a 0)
      fun a => δ a.1 * a.direction := by
    simpa only [hP0] using Lasagna.SubTube.isPlaced_push hT' hpl
  have hQbball : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, ‖Qb a t‖ < 1 := fun a t ht => by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    have h1 := abs_re_place_le (p := p a.1) hT'.pos
      ((Lasagna.Shape.isPlaced_cable T.toSphere k).dir_sq (u.symm a.1)) (Q a t)
    have h0 := (Complex.abs_re_le_norm _).trans (hCle (Strand.old R.1 (u.symm a.1)))
    rw [Strand.point_old] at h0
    have h2 : |(Qb a t).im| ≤ (1 - C) / 4 := by
      rw [Lasagna.SubTube.im_place]
      show |-(lam a * (t * (1 - t)))| ≤ _
      rw [abs_neg, abs_of_nonneg (mul_nonneg (hlam' a).1.le (mul_nonneg ht.1 (by linarith [ht.2])))]
      exact (mul_le_of_le_one_right (hlam' a).1.le (by nlinarith [ht.1, ht.2])).trans
        ((hlam' a).2.trans (min_le_left _ _))
    linarith
  obtain ⟨P₂, hP₂, hP₂0, hP₂1, hP₂ball, he₂⟩ := A.exists_glued_motionMap hQb hPπ
    (fun a => by simp only [Qb, Q1, hP0, (hπ a).1])
    (fun a t ht => ⟨hQbball a t ht, hball _ t ht⟩)
    (Lasagna.SubTube.isPlaced_push hT' hQ₀)
    (hKs.reindex π (fun a => by rw [(hπ a).1]) (fun _ => rfl) fun a => by rw [(hπ a).1, (hπ a).2])
    (K'' := cable T.toSphere (Lasagna.addPair k R.1))
    ((Lasagna.Shape.isPlaced_cable T.toSphere _).reindex (π.trans G)
      (fun a => by rw [Equiv.trans_apply, (hP1 _).1, (hπ a).1])
      (fun a => (hP1 _).2.2) fun a => by rw [Equiv.trans_apply, (hP1 _).2.1, (hπ a).1, (hπ a).2])
    hqb heπ
  have h₀ : ∀ a, P₂ a 0 = P a 0 := fun a => by
    rw [hP₂0, hP0]
    simp only [Qb, Q0]
  obtain ⟨β₂, E₂, hE₂, hβ₂, hmap₂⟩ := A.exists_braid_motionMap hP₂ hP h₀
    (fun a t ht => ⟨hP₂ball a t ht, hball a t ht⟩) (by simpa only [h₀] using hKs) (π.trans G) G
    (fun a => ⟨⟨by rw [Equiv.trans_apply, (hP1 _).1, (hπ a).1],
      by rw [Equiv.trans_apply, (hP1 _).2.1, (hπ a).1, (hπ a).2],
      (hP₂1 a).trans (hP1 _).2.2⟩, hP1 a⟩) he₂ he
  have hperm : β.perm = β₂.perm := Lasagna.CablePerm.ext_onStrands fun b => by
    obtain ⟨a, rfl⟩ := G.surjective b
    rw [hβ₂, Equiv.trans_apply, hβ, ← hGR, ← hGs]
    exact (Function.Injective.map_swap G.injective a₀ b₀ a).symm
  show A.totalMap E ∘ₗ _ = _
  rw [A.totalMap_eq_of_perm (hfac T _) hE hE₂ hperm]
  refine LinearMap.ext fun v => ?_
  obtain ⟨w, rfl⟩ := e₁.surjective v
  -- the relation at the narrow tube, pushed
  have hy : ((A.strandDot T.toSphere (Strand.born k R.1 s) x +
      A.strandDot T.toSphere (Strand.old R.1 R) x) ∘ₗ A.bareMap T.toSphere k R.1) ∘ₗ
        e₁.toLinearMap =
      e ∘ₗ ((A.strandDot T'.toSphere b₀ x + A.strandDot T'.toSphere a₀ x) ∘ₗ
        A.bareMap T'.toSphere k₀ j₀) := by
    rw [LinearMap.comp_assoc, ← hsq, ← LinearMap.comp_assoc _ e, LinearMap.add_comp, ← hGR,
      ← hGs, ← hd, ← hd, ← LinearMap.comp_add, LinearMap.comp_assoc]
  have key : A.totalMap E₂ ∘ₗ (e ∘ₗ ((A.strandDot T'.toSphere b₀ x +
      A.strandDot T'.toSphere a₀ x) ∘ₗ A.bareMap T'.toSphere k₀ j₀)) =
      e ∘ₗ ((A.strandDot T'.toSphere b₀ x + A.strandDot T'.toSphere a₀ x) ∘ₗ
        A.bareMap T'.toSphere k₀ j₀) := by
    rw [← LinearMap.comp_assoc, hmap₂, LinearMap.comp_assoc]
    exact congrArg (e ∘ₗ ·) hy'
  exact (congrArg (A.totalMap E₂) (LinearMap.congr_fun hy w)).trans
    ((LinearMap.congr_fun key w).trans (LinearMap.congr_fun hy w).symm)

end FoamCat.KirbyColour

end
