/-
The dot of a born annulus, slid on the straightened annulus.
-/
import Canon.Lasagna.CabledHomology.Proofs.CoreSlide.Braid
import Canon.Lemmas.Lasagna.CableBraid.Reduction.FixedPush
import Canon.Lasagna.SphereProduct.Proofs.DotSlide.Frames
import Canon.Lemmas.Lasagna.TwoHandle.Neck.Born.Twist

/-!
# Dotted annuli on the straightened annulus

A born annulus with a dot ball has the value of a diagram dotted, at a prescribed place near the
middle of the straightened annulus, on any diagram that consists of the old cylinders and that
annulus.

## Main results

* `Lasagna.Diagram.IsDottedAnnulus.exists_dottedOn`: **the slid dot**.
-/

open scoped Manifold ContDiff DirectSum
open Set Metric

noncomputable section

namespace Lasagna.Diagram.IsDottedAnnulus

open BornSphere

universe v w

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {k : (Fin m → ℕ) × (Fin m → ℕ)} {i : Fin m}

/-- **The slid dot.**  A dotted annulus has the value of a diagram dotted near the middle of the
straightened annulus. -/
theorem exists_dottedOn {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N)
    {E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k)
      (cable T (addPair k i))}
    (hE : E.IsDottedAnnulus T i) (D : Diagram (fun _ : Unit => cable T k) (cable T (addPair k i)))
    (hball : IsHalfBall (D.ball ()))
    (hcar : D.surface.carrier = strandCylinders T (fun (a : Strand k) _ => a.point) ∪
      straightAnnulus T k i)
    (hnor : D.surface.normal = strandCylinderField T (fun (a : Strand k) _ => a.point) ∪
      straightField T k i)
    {O : Set (EuclideanSpace ℝ (Fin 4))} (hO : IsOpen O)
    (hp : (3 / 4 : ℝ) • (T i (0, bornArc k i (1 / 2)) : EuclideanSpace ℝ (Fin 4)) ∈ O) :
    ∃ E' : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k)
        (cable T (addPair k i)),
      D.IsDottedOn E' ∧ (E'.ball none).image ⊆ O ∧
      letI := optionOrder Unit
      ∀ (d : Option Unit → ℤ × ℤ)
        (lab : ∀ b : Option Unit, A.space (b.elim roundUnknot fun _ => cable T k) (d b)),
        DirectSum.of (fun p => A.space (cable T (addPair k i)) p) (E'.surface.degree N d)
            (A.evaluate E' d lab) =
          DirectSum.of (fun p => A.space (cable T (addPair k i)) p) (E.surface.degree N d)
            (A.evaluate E d lab) := by
  obtain ⟨hEh, hEi, hEd, hEc, hEn⟩ := hE
  obtain ⟨f, hfo, hfn, hfs, hfc, hfa, hfv⟩ := exists_bornTwist T k i
  set cyl := strandCylinders T fun (a : Strand k) _ => a.point
  set cylF := strandCylinderField T fun (a : Strand k) _ => a.point
  set ann : Set (EuclideanSpace ℝ (Fin 4)) := {x | ∃ t : ℝ, ∃ s ∈ Icc (0 : ℝ) 1,
    x = bornRadius s • (T i (t, bornArc k i s) : EuclideanSpace ℝ (Fin 4))}
  set dot := (E.ball none).toFun
  have hsn : ∀ x, ‖f.symm x‖ = ‖x‖ := fun x => by rw [← hfn, f.apply_symm_apply]
  have hss : ∀ x, ‖x‖ = 1 / 2 ∨ ‖x‖ = 1 → f.symm x = x := fun x hx =>
    (congrArg f.symm (hfs x hx).symm).trans (f.symm_apply_apply x)
  have hcyl : ∀ x ∈ cyl, f x = x := by
    rintro _ ⟨a, t, ρ, hρ, rfl⟩
    exact (hfc a t ρ hρ).1
  have hcylF : ∀ x ∈ cylF, tangentMap (𝓡 4) (𝓡 4) f x = x := by
    rintro _ ⟨a, t, ρ, hρ, rfl⟩
    exact (hfc a t ρ hρ).2
  -- the inverse undoes the straightening
  have hcyl' : f.symm '' cyl = cyl := by
    refine (image_congr fun x hx => ?_).trans (image_id cyl)
    exact (congrArg f.symm (hcyl x hx).symm).trans (f.symm_apply_apply x)
  have hann : f.symm '' ann = straightAnnulus T k i := by
    rw [← hfa, image_image]
    simp
  obtain ⟨E₁, hE₁n, hE₁s, hE₁S, hE₁v⟩ :=
    Diagram.exists_fixedPush A E hEh hfo.diffeomorph_symm hsn hss
  have hdot : (E₁.ball none).toFun = f.symm ∘ dot := by rw [hE₁n]; rfl
  have hdot' : ∀ s : Set (EuclideanSpace ℝ (Fin 4)),
      (E₁.ball none).toFun '' s = f.symm '' (dot '' s) := fun s => by rw [hdot, image_comp]
  have hrest : f.symm '' (cyl ∪ ann) = D.surface.carrier := by
    rw [image_union, hcyl', hann, hcar]
  have hone : ∀ y ∈ D.surface.carrier, ‖y‖ = 1 → y ∈ D.surface.boundary := fun y hy hy1 => by
    obtain ⟨q, hq, e⟩ := D.crosses_standard'.1.subset
      ⟨hy, ⟨y, mem_sphere_zero_iff_norm.2 hy1⟩, rfl⟩
    rw [D.boundary_eq']
    exact Or.inl ⟨q, hq, e⟩
  set γ : ℝ × ℝ → EuclideanSpace ℝ (Fin 4) := fun q =>
    f.symm (bornRadius q.2 • (T i (q.1, bornArc k i q.2) : EuclideanSpace ℝ (Fin 4)))
  have hγ : Continuous γ := by
    have h1 : Continuous fun q : ℝ × ℝ => bornRadius q.2 := by
      unfold bornRadius
      fun_prop
    exact f.symm.continuous.comp (h1.smul ((T.contDiff_coe i).continuous.comp
      (continuous_fst.prodMk ((contDiff_bornArc k i).continuous.comp continuous_snd))))
  have hγmem : ∀ q : ℝ × ℝ, q.2 ∈ Icc (0 : ℝ) 1 → γ q ∈ D.surface.carrier := fun q hq =>
    hrest.subset (mem_image_of_mem _ (Or.inr ⟨q.1, q.2, hq, rfl⟩))
  have hγn : ∀ q : ℝ × ℝ, q.2 ∈ Icc (0 : ℝ) 1 → ‖γ q‖ = bornRadius q.2 := fun q hq => by
    have := Real.sin_le_one (Real.pi * q.2)
    rw [hsn, norm_smul, norm_eq_of_mem_sphere, mul_one,
      Real.norm_of_nonneg (by unfold bornRadius; linarith)]
  -- the moved diagram is dotted on `D`
  have hE₁ : D.IsDottedOn E₁ := by
    refine Diagram.isDottedOn_of_components (fun _ p hp => ?_) ?_ ?_ ?_ fun x hx => ?_
    · rw [hE₁s]
      exact (hEh p hp).trans (hball p hp).symm
    · rw [hdot', hdot', ← hrest, ← image_inter (f := ⇑f.symm) f.symm.injective, hEi]
    · rw [hE₁S]
      show f.symm '' E.surface.carrier = _
      rw [hdot', hEc, image_sdiff (f := ⇑f.symm) f.symm.injective, hrest]
    · rw [hE₁S, hdot', hnor]
      show tangentMap (𝓡 4) (𝓡 4) f.symm '' E.surface.normal = _
      rw [hEn]
      ext v
      constructor
      · rintro ⟨w, ⟨hw, hw'⟩, rfl⟩
        refine ⟨?_, fun ⟨z, hz, e⟩ => hw (f.symm.injective e ▸ hz)⟩
        rcases hw' with hw' | hw'
        · refine Or.inl ?_
          have e := congrArg (tangentMap (𝓡 4) (𝓡 4) f.symm) (hcylF w hw')
          rw [tangentMap_symm_tangentMap f w] at e
          rwa [← e]
        · obtain ⟨u, hu, rfl⟩ := hfv.superset hw'
          exact Or.inr (by rwa [tangentMap_symm_tangentMap f u])
      · rintro ⟨hv, hvd⟩
        refine ⟨tangentMap (𝓡 4) (𝓡 4) f v, ⟨?_, ?_⟩, tangentMap_symm_tangentMap f v⟩
        · exact fun h => hvd ⟨_, h, f.symm_apply_apply v.proj⟩
        · rcases hv with hv | hv
          · exact Or.inl (by rwa [hcylF v hv])
          · exact Or.inr (hfv.subset (mem_image_of_mem _ hv))
    · rw [hcar] at hx
      rcases hx with ⟨a, t, ρ, hρ, rfl⟩ | hx
      · set c : ℝ → EuclideanSpace ℝ (Fin 4) := fun σ =>
          σ • (T a.1 (t, a.point) : EuclideanSpace ℝ (Fin 4))
        have hsub : c '' Icc (1 / 2) 1 ⊆ D.surface.carrier := by
          rw [hcar]
          rintro _ ⟨σ, hσ, rfl⟩
          exact Or.inl ⟨a, t, σ, hσ, rfl⟩
        have h1 : c 1 ∈ c '' Icc (1 / 2) 1 := mem_image_of_mem _ (by norm_num)
        exact ⟨c 1, (isPreconnected_Icc.image c (by fun_prop)).subset_connectedComponentIn
          (mem_image_of_mem c hρ) hsub h1, hone _ (hsub h1) (by
            simp [c, norm_eq_of_mem_sphere])⟩
      · obtain ⟨_, ⟨t, s, hs, rfl⟩, rfl⟩ := hann.superset hx
        have hsub : γ '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆ D.surface.carrier := by
          rintro _ ⟨q, hq, rfl⟩
          exact hγmem q hq.2
        have h0 : γ (t, 0) ∈ γ '' (univ ×ˢ Icc (0 : ℝ) 1) :=
          mem_image_of_mem _ ⟨trivial, by norm_num⟩
        exact ⟨γ (t, 0), ((isPreconnected_univ.prod isPreconnected_Icc).image γ
            hγ.continuousOn).subset_connectedComponentIn ⟨(t, s), ⟨trivial, hs⟩, rfl⟩ hsub h0,
          hone _ (hsub h0) (by simp [hγn (t, 0) (by norm_num), bornRadius])⟩
  -- the middle of the straightened annulus
  set p : EuclideanSpace ℝ (Fin 4) := (3 / 4 : ℝ) • (T i (0, bornArc k i (1 / 2)) : _)
  have hpn : ‖p‖ = 3 / 4 := by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (by norm_num)]
  have hps : p ∈ straightAnnulus T k i :=
    ⟨0, 3 / 4, by norm_num, 1 / 2, by norm_num, by
      rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two,
        show (4 : ℝ) * (1 - 3 / 4) = 1 by norm_num, bornBend_eq_self (by norm_num)], rfl⟩
  set Z := γ '' (univ ×ˢ Ioo (0 : ℝ) 1)
  have hin : ∀ q : ℝ × ℝ, q.2 ∈ Icc (0 : ℝ) 1 → ‖γ q‖ < 1 → γ q ∈ Z := fun q hq hlt => by
    refine mem_image_of_mem γ ⟨trivial, ?_⟩
    rw [hγn q hq] at hlt
    refine ⟨hq.1.lt_of_ne ?_, hq.2.lt_of_ne ?_⟩ <;> intro e
    · rw [← e] at hlt
      simp [bornRadius] at hlt
    · rw [e] at hlt
      simp [bornRadius] at hlt
  have hZS : Z ⊆ D.surface.carrier \ D.surface.boundary := by
    rintro _ ⟨q, ⟨-, hq⟩, rfl⟩
    have hq' := Ioo_subset_Icc_self hq
    refine ⟨hγmem q hq', fun hb => ?_⟩
    have h1 : 0 < Real.sin (Real.pi * q.2) := Real.sin_pos_of_pos_of_lt_pi
      (mul_pos Real.pi_pos hq.1) (mul_lt_of_lt_one_right Real.pi_pos hq.2)
    have h2 := Real.sin_le_one (Real.pi * q.2)
    have hn := hγn q hq'
    unfold bornRadius at hn
    rw [D.boundary_eq'] at hb
    rcases hb with ⟨z, -, e⟩ | hb
    · have : ‖Ball.standard.sphereMap z‖ = 1 := norm_eq_of_mem_sphere z
      rw [e] at this
      linarith
    · obtain ⟨_, z, -, e⟩ := mem_iUnion.1 hb
      have : ‖(D.ball ()).sphereMap z‖ = 1 / 2 := by
        rw [show (D.ball ()).sphereMap z = (1 / 2 : ℝ) • (z : EuclideanSpace ℝ (Fin 4)) from
          hball z (sphere_subset_closedBall z.2), norm_smul, norm_eq_of_mem_sphere, mul_one,
          Real.norm_of_nonneg (by norm_num)]
      rw [e] at this
      linarith
  obtain ⟨q, ⟨t, s, hs, rfl⟩, hq⟩ := hann.superset hps
  have hpZ : p ∈ Z := by
    rw [← hq]
    exact hin (t, s) hs (by rw [show γ (t, s) = p from hq, hpn]; norm_num)
  obtain ⟨E₂, hE₂, hE₂O, hE₂p, -⟩ := D.exists_isDottedOn (hZS hpZ).1 (hZS hpZ).2 hO hp
  refine ⟨E₂, hE₂, hE₂O, ?_⟩
  let _ := optionOrder Unit
  intro d lab
  have hdot0 : (E₁.ball none).toFun 0 ∈ Z := by
    have h0 : (0 : EuclideanSpace ℝ (Fin 4)) ∈ flatDisc := ⟨by simp, by simp, by simp⟩
    obtain ⟨t', s', hs', e⟩ := hEd (mem_image_of_mem dot h0)
    have e' : (E₁.ball none).toFun 0 = γ (t', s') := by
      rw [hdot]
      exact congrArg f.symm e
    rw [e']
    refine hin (t', s') hs' ?_
    rw [← e', ← mem_ball_zero_iff]
    exact E₁.image_subset' none (mem_image_of_mem _ (mem_closedBall_self zero_le_one))
  exact (A.of_evaluate_eq_of_slide hE₁ hE₂ ((isPreconnected_univ.prod isPreconnected_Ioo).image γ
    hγ.continuousOn) hZS hdot0 (by rwa [hE₂p]) d lab).trans (hE₁v d lab)

end Lasagna.Diagram.IsDottedAnnulus

end
