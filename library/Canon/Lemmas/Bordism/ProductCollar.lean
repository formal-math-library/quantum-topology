/-
Charts of a bordism in which its two collars are the collars of the cylinder.
-/
import Canon.Lemmas.Bordism.Cylinder
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Manifold.LocalHomeomorph

/-!
# Bordisms with the collars of a cylinder

Let `S` be a bordism from `M` to `N`, let `c : [0, 1] × M ≃ S` be a diffeomorphism and `f : M → N`
a map.  The results of this file assume that the collars of `S` are the collars of the cylinder,
read in the chart `c`, the outgoing end being read through `f`:

* `hin : ∀ p, S.inCollar p = c (cylinderInCollar M.carrier p)`;
* `hout : ∀ t x, S.outCollar (t, f x) = c (cylinderOutCollar M.carrier (t, x))`.

## Main results

* `BordismB.productChart_apply_of_lt`, `BordismB.productChart_apply_of_gt`: the chart on the two
  halves `u < 1/2` and `1/2 < u` is given by the collars.
* `BordismB.productChart_unique`: the bordism determines the chart `c` and the map `f`.
* `BordismB.productChart_bijective`, `BordismB.productChart_exists_diffeomorph`: the map `f` is
  a bijection from the points of `M` to the points of `N`, and a diffeomorphism.
* `BordismB.productChart_equiv_cylinder`: if `f` is the identity, the bordism is equivalent to
  the cylinder.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m} {S : BordismB M N}
  {f f' : M.carrier → N.carrier}
  {c c' : (Set.Icc (0 : ℝ) 1 × M.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 m), 𝓡∂ (m + 1)⟯ S.carrier}

/-- The points `(u, x)` with `u < 1/2` are the points of the incoming collar:
`c (u, x) = inCollar (u / (1 - 2 u), x)`. -/
theorem productChart_apply_of_lt (hin : ∀ p, S.inCollar p = c (cylinderInCollar M.carrier p))
    (u : Set.Icc (0 : ℝ) 1) (x : M.carrier) (hu : (u : ℝ) < 1 / 2) :
    c (u, x) = S.inCollar (Manifold.halfLineMk ((u : ℝ) / (1 - 2 * (u : ℝ))), x) := by
  rw [hin]
  refine congrArg c (Prod.ext (Subtype.ext ?_) rfl)
  rw [cylinderInCollar_fst]
  have h1 : Manifold.halfLineCoord (Manifold.halfLineMk ((u : ℝ) / (1 - 2 * (u : ℝ)))) =
      collarProfileInv (u : ℝ) :=
    Manifold.halfLineCoord_mk_of_nonneg (collarProfileInv_nonneg u.2.1 hu)
  rw [h1]
  exact (collarProfile_collarProfileInv hu).symm

/-- The points `(u, x)` with `1/2 < u` are the points of the outgoing collar:
`c (u, x) = outCollar ((1 - u) / (1 - 2 (1 - u)), f x)`. -/
theorem productChart_apply_of_gt
    (hout : ∀ t x, S.outCollar (t, f x) = c (cylinderOutCollar M.carrier (t, x)))
    (u : Set.Icc (0 : ℝ) 1) (x : M.carrier) (hu : 1 / 2 < (u : ℝ)) :
    c (u, x) =
      S.outCollar (Manifold.halfLineMk ((1 - (u : ℝ)) / (1 - 2 * (1 - (u : ℝ)))), f x) := by
  rw [hout]
  refine congrArg c (Prod.ext (Subtype.ext ?_) rfl)
  rw [cylinderOutCollar_fst]
  have hu' : 1 - (u : ℝ) < 1 / 2 := by linarith
  have h1 : Manifold.halfLineCoord
      (Manifold.halfLineMk ((1 - (u : ℝ)) / (1 - 2 * (1 - (u : ℝ))))) =
      collarProfileInv (1 - (u : ℝ)) :=
    Manifold.halfLineCoord_mk_of_nonneg (collarProfileInv_nonneg (by linarith [u.2.2]) hu')
  rw [h1, collarProfile_collarProfileInv hu']
  ring

/-- Two charts in which the incoming collar is that of the cylinder agree on the incoming half
`u ≤ 1/2`. -/
theorem productChart_apply_eq_of_le (hin : ∀ p, S.inCollar p = c (cylinderInCollar M.carrier p))
    (hin' : ∀ p, S.inCollar p = c' (cylinderInCollar M.carrier p))
    (u : Set.Icc (0 : ℝ) 1) (x : M.carrier) (hu : (u : ℝ) ≤ 1 / 2) : c (u, x) = c' (u, x) := by
  have hg : Continuous fun r : ℝ => c (Set.projIcc 0 1 zero_le_one r, x) :=
    c.continuous.comp (continuous_projIcc.prodMk continuous_const)
  have hg' : Continuous fun r : ℝ => c' (Set.projIcc 0 1 zero_le_one r, x) :=
    c'.continuous.comp (continuous_projIcc.prodMk continuous_const)
  have heq : Set.EqOn (fun r : ℝ => c (Set.projIcc 0 1 zero_le_one r, x))
      (fun r : ℝ => c' (Set.projIcc 0 1 zero_le_one r, x)) (Set.Ico 0 (1 / 2)) := by
    intro r hr
    have hr1 : ((Set.projIcc (0 : ℝ) 1 zero_le_one r : Set.Icc (0 : ℝ) 1) : ℝ) = r :=
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hr.1, by linarith [hr.2]⟩)
    show c (_, x) = c' (_, x)
    rw [productChart_apply_of_lt hin _ x (by rw [hr1]; exact hr.2),
      productChart_apply_of_lt hin' _ x (by rw [hr1]; exact hr.2)]
  have hcl := heq.closure hg hg'
  rw [closure_Ico (by norm_num : (0 : ℝ) ≠ 1 / 2)] at hcl
  have := hcl ⟨u.2.1, hu⟩
  simpa [Set.projIcc_val] using this

/-- The map through which the outgoing end is read is injective. -/
theorem productChart_injective
    (hout : ∀ t x, S.outCollar (t, f x) = c (cylinderOutCollar M.carrier (t, x))) :
    Function.Injective f := by
  intro x₁ x₂ hx
  have h2 : c (cylinderOutCollar M.carrier (Manifold.halfLineMk 0, x₁)) =
      c (cylinderOutCollar M.carrier (Manifold.halfLineMk 0, x₂)) := by
    rw [← hout, ← hout, hx]
  exact congrArg Prod.snd (c.injective h2)

/-- The bordism determines the chart: the diffeomorphism `c` from `[0, 1] × M` and the map `f`
through which the outgoing end is read are the only ones for which the collars of the bordism
are those of the cylinder. -/
theorem productChart_unique (hin : ∀ p, S.inCollar p = c (cylinderInCollar M.carrier p))
    (hout : ∀ t x, S.outCollar (t, f x) = c (cylinderOutCollar M.carrier (t, x)))
    (hin' : ∀ p, S.inCollar p = c' (cylinderInCollar M.carrier p))
    (hout' : ∀ t x, S.outCollar (t, f' x) = c' (cylinderOutCollar M.carrier (t, x))) :
    f = f' ∧ c = c' := by
  have key : ∀ (u : Set.Icc (0 : ℝ) 1) (x : M.carrier), 1 / 2 < (u : ℝ) →
      ∃ x', c (u, x) = c' (u, x') ∧ f' x' = f x := by
    intro u x hu
    obtain ⟨v, x', hvx⟩ : ∃ v x', c' (v, x') = c (u, x) :=
      ⟨(c'.symm (c (u, x))).1, (c'.symm (c (u, x))).2, c'.apply_symm_apply _⟩
    rcases lt_trichotomy (v : ℝ) (1 / 2) with hv | hv | hv
    · exfalso
      rw [productChart_apply_of_lt hin' v x' hv, productChart_apply_of_gt hout u x hu] at hvx
      exact Set.disjoint_left.1 S.disjoint_range ⟨_, hvx⟩ ⟨_, rfl⟩
    · exfalso
      rw [← productChart_apply_eq_of_le hin hin' v x' hv.le] at hvx
      have hvu : v = u := congrArg Prod.fst (c.injective hvx)
      rw [← hvu, hv] at hu
      exact lt_irrefl _ hu
    · rw [productChart_apply_of_gt hout' v x' hv, productChart_apply_of_gt hout u x hu] at hvx
      have h2 := S.injective_outCollar hvx
      have hv' : 1 - (v : ℝ) < 1 / 2 := by linarith
      have hu' : 1 - (u : ℝ) < 1 / 2 := by linarith
      have ht := congrArg Manifold.halfLineCoord (congrArg Prod.fst h2)
      rw [show (1 - (v : ℝ)) / (1 - 2 * (1 - (v : ℝ))) = collarProfileInv (1 - (v : ℝ)) from rfl,
        show (1 - (u : ℝ)) / (1 - 2 * (1 - (u : ℝ))) = collarProfileInv (1 - (u : ℝ)) from rfl,
        Manifold.halfLineCoord_mk_of_nonneg (collarProfileInv_nonneg (by linarith [v.2.2]) hv'),
        Manifold.halfLineCoord_mk_of_nonneg (collarProfileInv_nonneg (by linarith [u.2.2]) hu')]
        at ht
      have ht' := congrArg collarProfile ht
      rw [collarProfile_collarProfileInv hv', collarProfile_collarProfileInv hu'] at ht'
      have hvu : v = u := Subtype.ext (by linarith)
      subst hvu
      refine ⟨x', ?_, congrArg Prod.snd h2⟩
      rw [productChart_apply_of_gt hout' v x' hv, productChart_apply_of_gt hout v x hu]
      exact hvx.symm
  have hinj' := productChart_injective hout'
  have hx : ∀ x, f' x = f x ∧ ∀ u : Set.Icc (0 : ℝ) 1, 1 / 2 < (u : ℝ) → c (u, x) = c' (u, x) := by
    intro x
    obtain ⟨x', -, hx'⟩ := key ⟨1, zero_le_one, le_rfl⟩ x (by norm_num)
    have hall : ∀ u : Set.Icc (0 : ℝ) 1, 1 / 2 < (u : ℝ) → c (u, x) = c' (u, x') := by
      intro u hu
      obtain ⟨x'', h1, h2⟩ := key u x hu
      rw [h1, hinj' (h2.trans hx'.symm)]
    have hg : Continuous fun r : ℝ => c (Set.projIcc 0 1 zero_le_one r, x) :=
      c.continuous.comp (continuous_projIcc.prodMk continuous_const)
    have hg' : Continuous fun r : ℝ => c' (Set.projIcc 0 1 zero_le_one r, x') :=
      c'.continuous.comp (continuous_projIcc.prodMk continuous_const)
    have heq : Set.EqOn (fun r : ℝ => c (Set.projIcc 0 1 zero_le_one r, x))
        (fun r : ℝ => c' (Set.projIcc 0 1 zero_le_one r, x')) (Set.Ioc (1 / 2) 1) := by
      intro r hr
      have hr1 : ((Set.projIcc (0 : ℝ) 1 zero_le_one r : Set.Icc (0 : ℝ) 1) : ℝ) = r :=
        congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨by linarith [hr.1], hr.2⟩)
      exact hall _ (by rw [hr1]; exact hr.1)
    have hcl := heq.closure hg hg'
    rw [closure_Ioc (by norm_num : (1 / 2 : ℝ) ≠ 1)] at hcl
    have hhalf : c (⟨1 / 2, by norm_num, by norm_num⟩, x) =
        c' (⟨1 / 2, by norm_num, by norm_num⟩, x') := by
      have := hcl (show (1 / 2 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 1 from ⟨le_rfl, by norm_num⟩)
      have hp : Set.projIcc (0 : ℝ) 1 zero_le_one (1 / 2) = ⟨1 / 2, by norm_num, by norm_num⟩ :=
        Set.projIcc_of_mem zero_le_one ⟨by norm_num, by norm_num⟩
      simp only [hp] at this
      exact this
    have hxx : x' = x := by
      have h3 := (productChart_apply_eq_of_le hin hin' ⟨1 / 2, by norm_num, by norm_num⟩ x
        le_rfl).symm.trans hhalf
      exact (congrArg Prod.snd (c'.injective h3)).symm
    rw [hxx] at hx' hall
    exact ⟨hx', hall⟩
  refine ⟨funext fun x => (hx x).1.symm, Diffeomorph.ext fun p => ?_⟩
  obtain ⟨u, x⟩ := p
  rcases le_or_gt (u : ℝ) (1 / 2) with hu | hu
  · exact productChart_apply_eq_of_le hin hin' u x hu
  · exact (hx x).2 u hu

/-- The map through which the outgoing end is read is surjective: a point of the outgoing
boundary is a boundary point of `[0, 1] × M` in the chart, and it is not a point of the
incoming boundary. -/
theorem productChart_surjective (hin : ∀ p, S.inCollar p = c (cylinderInCollar M.carrier p))
    (hout : ∀ t x, S.outCollar (t, f x) = c (cylinderOutCollar M.carrier (t, x))) :
    Function.Surjective f := by
  intro y
  have h0 : (Manifold.halfLineMk 0).1 0 = 0 := by
    show Manifold.halfLineCoord (Manifold.halfLineMk 0) = 0
    simp
  have hb : S.outCollar (Manifold.halfLineMk 0, y) ∈ (𝓡∂ (m + 1)).boundary S.carrier := by
    rw [S.boundary_eq]
    exact Or.inr ⟨(Manifold.halfLineMk 0, y), h0, rfl⟩
  have himg : c '' ((𝓡∂ 1).prod (𝓡 m)).boundary (Set.Icc (0 : ℝ) 1 × M.carrier) =
      (𝓡∂ (m + 1)).boundary S.carrier :=
    c.isLocalDiffeomorph.image_boundary (by simp) c.surjective
  rw [← himg, boundary_cylinder] at hb
  obtain ⟨q, hq, hqe⟩ := hb
  rcases hq with ⟨p, -, rfl⟩ | ⟨p, -, rfl⟩
  · rw [← hin p] at hqe
    exact (Set.disjoint_left.1 S.disjoint_range ⟨p, rfl⟩ ⟨_, hqe.symm⟩).elim
  · obtain ⟨t, x⟩ := p
    rw [← hout t x] at hqe
    exact ⟨x, congrArg Prod.snd (S.injective_outCollar hqe)⟩

/-- The map through which the outgoing end is read is a bijection from the points of the source
to the points of the target. -/
theorem productChart_bijective (hin : ∀ p, S.inCollar p = c (cylinderInCollar M.carrier p))
    (hout : ∀ t x, S.outCollar (t, f x) = c (cylinderOutCollar M.carrier (t, x))) :
    Function.Bijective f :=
  ⟨productChart_injective hout, productChart_surjective hin hout⟩

/-- The map through which the outgoing end is read is continuous. -/
theorem productChart_continuous
    (hout : ∀ t x, S.outCollar (t, f x) = c (cylinderOutCollar M.carrier (t, x))) :
    Continuous f := by
  have hemb : Topology.IsOpenEmbedding S.outCollar :=
    S.isLocalDiffeomorph_outCollar.isLocalHomeomorph.isOpenEmbedding_of_injective
      S.injective_outCollar
  have h1 : Continuous (S.outCollar ∘ fun x : M.carrier => (Manifold.halfLineMk 0, f x)) := by
    have h : (S.outCollar ∘ fun x : M.carrier => (Manifold.halfLineMk 0, f x)) =
        fun x => c (cylinderOutCollar M.carrier (Manifold.halfLineMk 0, x)) :=
      funext fun x => hout _ x
    rw [h]
    exact c.continuous.comp (show Continuous fun x : M.carrier =>
      (Set.projIcc (0 : ℝ) 1 zero_le_one
        (1 - collarProfile (Manifold.halfLineCoord (Manifold.halfLineMk 0))), x) from
      continuous_const.prodMk continuous_id)
  exact continuous_snd.comp (hemb.toIsEmbedding.continuous_iff.2 h1)

/-- The map through which the outgoing end is read is smooth. -/
theorem productChart_contMDiff
    (hout : ∀ t x, S.outCollar (t, f x) = c (cylinderOutCollar M.carrier (t, x))) :
    ContMDiff (𝓡 m) (𝓡 m) ∞ f := by
  have hcont : Continuous fun x : M.carrier =>
      ((Manifold.halfLineMk 0, f x) : EuclideanHalfSpace 1 × N.carrier) :=
    continuous_const.prodMk (productChart_continuous hout)
  have h1 : ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞
      (S.outCollar ∘ fun x : M.carrier => (Manifold.halfLineMk 0, f x)) := by
    have h : (S.outCollar ∘ fun x : M.carrier => (Manifold.halfLineMk 0, f x)) =
        fun x => c (cylinderOutCollar M.carrier (Manifold.halfLineMk 0, x)) :=
      funext fun x => hout _ x
    rw [h]
    exact c.contMDiff.comp (show ContMDiff (𝓡 m) ((𝓡∂ 1).prod (𝓡 m)) ∞ fun x : M.carrier =>
      (Set.projIcc (0 : ℝ) 1 zero_le_one
        (1 - collarProfile (Manifold.halfLineCoord (Manifold.halfLineMk 0))), x) from
      contMDiff_const.prodMk contMDiff_id)
  exact contMDiff_snd.comp
    ((S.isLocalDiffeomorph_outCollar.contMDiff_comp_iff_left hcont).1 h1)

/-- The map through which the outgoing end is read is a diffeomorphism from `M` to `N`: its
inverse sends `y` to the point `x` with `c (1, x) = outCollar (0, y)`. -/
theorem productChart_exists_diffeomorph
    (hin : ∀ p, S.inCollar p = c (cylinderInCollar M.carrier p))
    (hout : ∀ t x, S.outCollar (t, f x) = c (cylinderOutCollar M.carrier (t, x))) :
    ∃ φ : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier, ⇑φ = f := by
  have hleft : ∀ x, (c.symm (S.outCollar (Manifold.halfLineMk 0, f x))).2 = x := fun x => by
    rw [hout, c.symm_apply_apply]
    rfl
  refine ⟨{ toFun := f
            invFun := fun y => (c.symm (S.outCollar (Manifold.halfLineMk 0, y))).2
            left_inv := hleft
            right_inv := fun y => ?_
            contMDiff_toFun := productChart_contMDiff hout
            contMDiff_invFun := contMDiff_snd.comp (c.symm.contMDiff.comp
              (S.isLocalDiffeomorph_outCollar.contMDiff.comp
                (contMDiff_const.prodMk contMDiff_id))) }, rfl⟩
  obtain ⟨x, rfl⟩ := productChart_surjective hin hout y
  exact congrArg f (hleft x)

/-- A bordism from `M` to `M` whose collars are those of the cylinder in a chart, the outgoing
end being read through the identity, is equivalent to the cylinder over `M`. -/
theorem productChart_equiv_cylinder {S : BordismB M M}
    {c : (Set.Icc (0 : ℝ) 1 × M.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 m), 𝓡∂ (m + 1)⟯ S.carrier}
    (hin : ∀ p, S.inCollar p = c (cylinderInCollar M.carrier p))
    (hout : ∀ t x, S.outCollar (t, x) = c (cylinderOutCollar M.carrier (t, x))) :
    S.Equiv (cylinder M) := by
  refine equiv_cylinder_of_diffeomorph S c.symm (fun p => ?_) (fun p => ?_)
  · rw [hin p]
    exact c.symm_apply_apply _
  · rw [hout p.1 p.2]
    exact c.symm_apply_apply _

end BordismB
