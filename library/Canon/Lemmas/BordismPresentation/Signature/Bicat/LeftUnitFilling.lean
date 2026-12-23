/-
The left unit diffeomorphism extends over the bounding 3-manifolds.
-/
import Canon.Lemmas.Bordism.BordismBicatCells
import Canon.Lemmas.BordismPresentation.Signature.Bicat.CollarHomotopy
import Canon.Lemmas.BordismPresentation.Signature.Bicat.Operations
import Canon.Lemmas.BordismPresentation.Signature.Model.BoundingGluing

/-!
# The left unit diffeomorphism extends over the bounding 3-manifolds

The bounding 3-manifold of the composite of a product and a 1-morphism collapses onto that of
the 1-morphism, and the latter includes in the former.  On the surfaces these maps differ from
the unit diffeomorphism and its inverse by motions along the collar, and the homotopies extend.

## Main results

* `BordismPresentation.Signature.extendsOverBounding_leftUnitDiffeo`.
-/

open scoped Manifold ContDiff
open Set Function Topology

noncomputable section

namespace BordismPresentation.Signature

open Manifold BordismB BordismB.CSig
open Unoriented.BordismB.TwoBordism (halfLineMk_zero_lt)

variable {A B : Obj}

/-- **The left unit diffeomorphism extends over the bounding 3-manifolds**, where the first
factor is a product over the identity and the composite is a gluing. -/
theorem extendsOverBounding_leftUnitDiffeo {i : HomOver A A (BordismB.cylinder A.manifold)}
    (hi : i.toHom.IsProductOver id) (f : CSig.Hom A B)
    {d : HomOver A B (glue (BordismB.cylinder A.manifold) f.bordism)}
    {k₁ : i.bounding.carrier → d.bounding.carrier} {k₂ : f.bounding.carrier → d.bounding.carrier}
    (hd : i.toHom.IsGluing f d.toHom (glueL (BordismB.cylinder A.manifold) f.bordism)
      (glueR (BordismB.cylinder A.manifold) f.bordism) k₁ k₂) :
    ExtendsOverBounding (f := d.toHom) (g := f) (leftUnitDiffeo f.bordism 1 one_pos) := by
  obtain ⟨φ, c, e, hc, -, e0, e1, eS⟩ := hi
  obtain ⟨rfl, rfl⟩ := hc.unique (isProduct_cylinderChart A.manifold)
  set ψ := leftUnitDiffeo f.bordism 1 one_pos with hψ
  set ch := cylinderDiffeomorph A.manifold
  have hG := isGluing_glueL_glueR (BordismB.cylinder A.manifold) f.bordism
  obtain ⟨σ, β, hL, hR, hoff⟩ := exists_leftUnitDiffeo_form f.bordism (δ := 1) one_pos
  have hψc : Continuous ψ := ψ.toDiffeomorph.continuous
  have hcol : IsOpenEmbedding f.bordism.inCollar := f.bordism.isOpenEmbedding_inCollar
  -- the coordinates of the motion are continuous
  have hβ : Continuous fun q : Icc (0 : ℝ) 1 × A.manifold.carrier => β q.1 :=
    continuous_fst.comp (f := fun q : Icc (0 : ℝ) 1 × A.manifold.carrier => (β q.1, q.2))
      (hcol.isEmbedding.continuous_iff.2
        ((hψc.comp (hG.continuous_left.comp ch.symm.continuous)).congr fun q => by
          simp [hψ, hL, ch]))
  have hσ : Continuous fun q : Icc (0 : ℝ) 1 × A.manifold.carrier =>
      σ (halfLineMk (q.1 : ℝ)) :=
    continuous_fst.comp (f := fun q : Icc (0 : ℝ) 1 × A.manifold.carrier =>
      (σ (halfLineMk (q.1 : ℝ)), q.2))
      (hcol.isEmbedding.continuous_iff.2
        ((hψc.comp (hG.continuous_right.comp (hcol.continuous.comp
          ((continuous_halfLineMk.comp (continuous_subtype_val.comp continuous_fst)).prodMk
            continuous_snd)))).congr fun q => by simp [hψ, hR]))
  have hch0 : ∀ y, (BordismB.cylinder A.manifold).inEnd y = ch.symm (0, y) := fun y =>
    (hc.collars_eq.1 _).trans (congrArg ch.symm (cylinderInCollar_zero y))
  have hch1 : ∀ y, (BordismB.cylinder A.manifold).outEnd y = ch.symm (1, y) := fun y =>
    (hc.collars_eq.2 _ y).trans (congrArg ch.symm (cylinderOutCollar_zero y))
  have hψin : ∀ y, ψ ((glue (BordismB.cylinder A.manifold) f.bordism).inEnd y) =
      f.bordism.inEnd y := fun y => by
    obtain ⟨ε, hε, h⟩ := ψ.inCollar
    exact h _ (halfLineMk_zero_lt hε y)
  have hψout : ∀ y, ψ ((glue (BordismB.cylinder A.manifold) f.bordism).outEnd y) =
      f.bordism.outEnd y := fun y => by
    obtain ⟨ε, hε, h⟩ := ψ.outCollar
    exact h _ (halfLineMk_zero_lt hε y)
  have hglin : ∀ y, glueL _ f.bordism ((BordismB.cylinder A.manifold).inEnd y) =
      (glue (BordismB.cylinder A.manifold) f.bordism).inEnd y := fun y => by
    obtain ⟨ε, hε, h⟩ := hG.exists_inCollar
    exact h _ (halfLineMk_zero_lt hε y)
  have hgrout : ∀ y, glueR (BordismB.cylinder A.manifold) f.bordism (f.bordism.outEnd y) =
      (glue (BordismB.cylinder A.manifold) f.bordism).outEnd y := fun y => by
    obtain ⟨ε, hε, h⟩ := hG.exists_outCollar
    exact h _ (halfLineMk_zero_lt hε y)
  have hψL : ∀ u y, ψ (glueL _ f.bordism (ch.symm (u, y))) = f.bordism.inCollar (β u, y) :=
    fun u y => (hL _).trans (by simp [ch])
  have hβ0 : ∀ y : A.manifold.carrier, β 0 = halfLineMk 0 := fun y =>
    (Prod.ext_iff.1 (hcol.injective ((hψL 0 y).symm.trans
      (((congrArg ψ (by rw [← hch0, hglin])).trans (hψin y)))))).1
  have hmeet : ∀ y, glueL _ f.bordism (ch.symm (1, y)) =
      glueR (BordismB.cylinder A.manifold) f.bordism (f.bordism.inEnd y) := fun y => by
    rw [← hch1]
    exact (hG.eq_iff _ _).2 ⟨y, rfl, rfl⟩
  have hβ1 : ∀ y : A.manifold.carrier, β 1 = σ (halfLineMk 0) := fun y =>
    (Prod.ext_iff.1 (hcol.injective ((hψL 1 y).symm.trans
      ((congrArg ψ (hmeet y)).trans (hR (halfLineMk 0) y))))).1
  have hσ1 : ∀ y : A.manifold.carrier, σ (halfLineMk 1) = halfLineMk 1 := fun y =>
    (Prod.ext_iff.1 (hcol.injective ((hR (halfLineMk 1) y).symm.trans (hoff _ fun ⟨q, hq, h⟩ => by
      obtain rfl := hcol.injective h
      have : halfLineCoord (halfLineMk 1) < 1 := hq
      simp at this)))).1
  have hout_notMem : ∀ y, f.bordism.outEnd y ∉
      f.bordism.inCollar '' {p | halfLineCoord p.1 < 1} := fun y ⟨q, _, hq⟩ =>
    Set.disjoint_left.1 f.bordism.disjoint_range ⟨q, rfl⟩ ⟨_, hq.symm⟩
  have hbf := f.continuous_incl
  have hbd := d.toHom.continuous_incl
  have glue' : ∀ p, k₁ (i.toHom.boundaryIncl (i.toHom.inclOut p)) =
      k₂ (f.boundaryIncl (f.inclIn p)) := fun p => (hd.2.1.2.2.1.2 _ _).2 ⟨p, rfl, rfl⟩
  have hd' := hd
  obtain ⟨-, ⟨⟨hk₁, hk₂⟩, -⟩, dI, dS₁, dS₂, dO⟩ := hd
  refine ⟨?_, ?_⟩
  · -- the collapse, moved along the collar
    obtain ⟨K, hK, hK₁, hK₂⟩ := exists_collar_motion hcol
      (κ := fun q => halfLineMk ((1 - (q.1 : ℝ)) * (q.2.1 : ℝ) +
        (q.1 : ℝ) * halfLineCoord (σ (halfLineMk (q.2.1 : ℝ)))))
      (continuous_halfLineMk.comp (((by fun_prop : Continuous fun q : Icc (0 : ℝ) 1 ×
        Icc (0 : ℝ) 1 × A.manifold.carrier => (1 - (q.1 : ℝ)) * (q.2.1 : ℝ))).add
          ((continuous_subtype_val.comp continuous_fst).mul
            (continuous_halfLineCoord.comp (hσ.comp continuous_snd)))))
      fun s y => by simp [hσ1 y]
    have cl : ∀ {X : Type} [TopologicalSpace X] [CompactSpace X]
        {j : X → (glue (BordismB.cylinder A.manifold) f.bordism).carrier}, Continuous j →
        Injective j → IsClosedEmbedding (Prod.map (id : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) j) :=
      fun hj hi => IsClosedEmbedding.id.prodMap (hj.isClosedEmbedding hi)
    obtain ⟨G, hGc, hG₁, hG₂⟩ := exists_continuous_of_images
      (cl hG.continuous_left hG.injective_left) (cl hG.continuous_right hG.injective_right)
      continuous_id
      (fun x => by
        rcases hG.range_union.ge (mem_univ x.2) with ⟨q, hq⟩ | ⟨q, hq⟩
        · exact Or.inl ⟨(x.1, q), Prod.ext rfl hq⟩
        · exact Or.inr ⟨(x.1, q), Prod.ext rfl hq⟩)
      (u := fun p => f.bordism.inCollar
        (halfLineMk ((p.1 : ℝ) * halfLineCoord (β (ch p.2).1)), (ch p.2).2))
      (hcol.continuous.comp ((continuous_halfLineMk.comp
        ((continuous_subtype_val.comp continuous_fst).mul
          (continuous_halfLineCoord.comp (hβ.comp (ch.continuous.comp continuous_snd))))).prodMk
            (continuous_snd.comp (ch.continuous.comp continuous_snd))))
      hK fun p q hpq => by
        obtain ⟨s, w⟩ := p
        obtain ⟨s', w'⟩ := q
        obtain ⟨rfl, h⟩ := Prod.ext_iff.1 hpq
        obtain ⟨y, rfl, rfl⟩ := (hG.eq_iff _ _).1 h
        rw [show (BordismB.cylinder A.manifold).outCollar (halfLineMk 0, y) = ch.symm (1, y) from
          hch1 y]
        simpa [hβ1 y] using (hK₁ s 0 y).symm
    have hGL : ∀ (s : Icc (0 : ℝ) 1) w, G (s, glueL _ f.bordism w) = f.bordism.inCollar
        (halfLineMk ((s : ℝ) * halfLineCoord (β (ch w).1)), (ch w).2) := fun s w =>
      hG₁ _ (s, w) rfl
    have hGR : ∀ (s : Icc (0 : ℝ) 1) w, G (s, glueR (BordismB.cylinder A.manifold) f.bordism w) =
        K (s, w) := fun s w => hG₂ _ (s, w) rfl
    obtain ⟨H, hH, hHI, hHS, hHO⟩ := d.toHom.exists_map_prod
      (φI := fun q : Icc (0 : ℝ) 1 × A.bounding.carrier => f.boundaryIncl (f.inclIn q.2))
      (φS := fun q => f.boundaryIncl (f.inclBordism (G q)))
      (φO := fun q => f.boundaryIncl (f.inclOut q.2))
      (hbf.2.comp (hbf.1.2.1.comp continuous_snd)) (hbf.2.comp (hbf.1.1.comp hGc))
      (hbf.2.comp (hbf.1.2.2.comp continuous_snd))
      (fun s y => by
        refine congrArg f.boundaryIncl ((f.inclIn_outEnd y).trans (congrArg f.inclBordism ?_))
        rw [← hglin, hGL, hch0]
        simp [hβ0 y]
        rfl)
      fun s y => by
        refine congrArg f.boundaryIncl
          ((congrArg f.inclBordism ?_).trans (f.inclOut_outEnd y).symm)
        rw [← hgrout, hGR, hK₂ _ _ (hout_notMem y)]
    obtain ⟨r₀, hr₀, hr₁, hr₂⟩ := exists_boundingMap_of_isGluing (hh := hd')
      (u := fun w => f.boundaryIncl (f.inclIn (e.symm w).2)) (v := id)
      (hbf.2.comp (hbf.1.2.1.comp (continuous_snd.comp e.symm.continuous))) continuous_id
      fun p => by
        show _ = f.boundaryIncl (f.inclIn p)
        rw [← (show e (1, p) = i.toHom.boundaryIncl (i.toHom.inclOut p) from e1 p),
          e.symm_apply_apply]
    obtain ⟨Φ, hΦ, hΦ₁⟩ := exists_extension_of_homotopy d.toHom.isOpenEmbedding_targetCollar
      hr₀ hH fun z => by
        show _ = r₀ (d.toHom.boundaryIncl z)
        rcases d.toHom.eq_cases z with ⟨p, rfl⟩ | ⟨w, rfl⟩ | ⟨p, rfl⟩
        · rw [hHI, dI, hr₁, ← e0, e.symm_apply_apply]
        · rw [hHS]
          rcases hG.range_union.ge (mem_univ w) with ⟨w, rfl⟩ | ⟨w, rfl⟩
          · obtain ⟨u, y, rfl⟩ : ∃ u y, ch.symm (u, y) = w := ⟨_, _, ch.symm_apply_apply w⟩
            rw [hGL, dS₁, hr₁, ← eS, e.symm_apply_apply,
              f.inclIn_outEnd]
            simp
            rfl
          · rw [hGR, dS₂, hr₂]
            refine congrArg (fun v => f.boundaryIncl (f.inclBordism v)) ?_
            by_cases hw : w ∈ f.bordism.inCollar '' {p | halfLineCoord p.1 < 1}
            · obtain ⟨⟨t, y⟩, ht, rfl⟩ := hw
              simpa using hK₁ 0 ⟨halfLineCoord t, halfLineCoord_nonneg t, le_of_lt ht⟩ y
            · exact hK₂ _ _ hw
        · rw [hHO, dO, hr₂]
          rfl
    refine ⟨Φ, hΦ, fun p => (hΦ₁ _).trans (hHI 1 p), fun p => (hΦ₁ _).trans ((hHS 1 p).trans ?_),
      fun p => (hΦ₁ _).trans (hHO 1 p)⟩
    refine congrArg (fun v => f.boundaryIncl (f.inclBordism v)) ?_
    rcases hG.range_union.ge (mem_univ p) with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · rw [hGL, hL]
      simp [ch]
    · rw [hGR]
      by_cases hw : w ∈ f.bordism.inCollar '' {p | halfLineCoord p.1 < 1}
      · obtain ⟨⟨t, y⟩, ht, rfl⟩ := hw
        rw [hR]
        simpa using hK₁ 1 ⟨halfLineCoord t, halfLineCoord_nonneg t, le_of_lt ht⟩ y
      · rw [hK₂ _ _ hw, hoff _ hw]
  · -- the inclusion, moved back along the collar
    obtain ⟨K, hK, hK₁, hK₂⟩ := exists_collar_motion hcol
      (κ := fun q => halfLineMk ((1 - (q.1 : ℝ)) * halfLineCoord (σ (halfLineMk (q.2.1 : ℝ))) +
        (q.1 : ℝ) * (q.2.1 : ℝ) + (halfLineCoord (β (unitInterval.symm q.1)) -
          (1 - (q.1 : ℝ)) * halfLineCoord (β 1)) * (1 - (q.2.1 : ℝ))))
      (continuous_halfLineMk.comp (by
        have h₁ := continuous_halfLineCoord.comp (hσ.comp (continuous_snd (X := Icc (0 : ℝ) 1)))
        have h₂ := continuous_halfLineCoord.comp (hβ.comp
          ((unitInterval.continuous_symm.comp continuous_fst).prodMk
            (continuous_snd.comp (continuous_snd (X := Icc (0 : ℝ) 1)
              (Y := Icc (0 : ℝ) 1 × A.manifold.carrier)))))
        simp only [Function.comp_def] at h₁ h₂
        fun_prop))
      fun s y => by simp [hσ1 y]
    obtain ⟨H, hH, hHI, hHS, hHO⟩ := f.exists_map_prod
      (φI := fun q : Icc (0 : ℝ) 1 × A.bounding.carrier => k₁ (e (unitInterval.symm q.1, q.2)))
      (φS := fun q => d.toHom.boundaryIncl (d.inclBordism (ψ.toDiffeomorph.symm (K q))))
      (φO := fun q => d.toHom.boundaryIncl (d.inclOut q.2))
      (hk₁.comp (e.continuous.comp
        ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)))
      (hbd.2.comp (hbd.1.1.comp (ψ.toDiffeomorph.symm.continuous.comp hK)))
      (hbd.2.comp (hbd.1.2.2.comp continuous_snd))
      (fun s y => by
        simp only [eS, ← dS₁]
        refine congrArg (fun v => d.toHom.boundaryIncl (d.inclBordism v)) ?_
        refine (ψ.toDiffeomorph.symm_apply_apply _).symm.trans
          (congrArg ψ.toDiffeomorph.symm ?_)
        refine (hψL _ y).trans (Eq.trans ?_ (hK₁ s 0 y).symm |>.trans (by simp; rfl))
        simp [hβ1 y])
      fun s y => by
        refine congrArg d.toHom.boundaryIncl
          ((congrArg d.inclBordism ?_).trans (d.toHom.inclOut_outEnd y).symm)
        rw [hK₂ _ _ (hout_notMem y), ← hψout]
        exact ψ.toDiffeomorph.symm_apply_apply _
    obtain ⟨Φ, hΦ, hΦ₁⟩ := exists_extension_of_homotopy f.isOpenEmbedding_targetCollar
      hk₂ hH fun z => by
        show _ = k₂ (f.boundaryIncl z)
        rcases f.eq_cases z with ⟨p, rfl⟩ | ⟨w, rfl⟩ | ⟨p, rfl⟩
        · rw [hHI, unitInterval.symm_zero, e1]
          exact glue' p
        · rw [hHS, ← dS₂]
          refine congrArg (fun v => d.toHom.boundaryIncl (d.inclBordism v)) ?_
          refine Eq.trans (congrArg ψ.toDiffeomorph.symm ?_) (ψ.toDiffeomorph.symm_apply_apply _)
          by_cases hw : w ∈ f.bordism.inCollar '' {p | halfLineCoord p.1 < 1}
          · obtain ⟨⟨t, y⟩, ht, rfl⟩ := hw
            refine Eq.trans ?_ (hR t y).symm
            simpa [hβ1 y] using
              hK₁ 0 ⟨halfLineCoord t, halfLineCoord_nonneg t, le_of_lt ht⟩ y
          · exact (hK₂ _ _ hw).trans (hoff _ hw).symm
        · rw [hHO]
          exact dO p
    refine ⟨Φ, hΦ, fun p => (hΦ₁ _).trans ((hHI 1 p).trans ?_),
      fun p => (hΦ₁ _).trans ((hHS 1 _).trans ?_), fun p => (hΦ₁ _).trans (hHO 1 p)⟩
    · rw [unitInterval.symm_one, e0, dI]
    · refine congrArg (fun v => d.toHom.boundaryIncl (d.inclBordism v)) ?_
      refine Eq.trans (congrArg ψ.toDiffeomorph.symm ?_) (ψ.toDiffeomorph.symm_apply_apply _)
      by_cases hw : ψ p ∈ f.bordism.inCollar '' {q | halfLineCoord q.1 < 1}
      · obtain ⟨⟨t, y⟩, ht, e'⟩ := hw
        rw [← e']
        simpa [hβ0 y] using hK₁ 1 ⟨halfLineCoord t, halfLineCoord_nonneg t, le_of_lt ht⟩ y
      · exact hK₂ _ _ hw

end BordismPresentation.Signature

end
