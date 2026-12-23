/-
The right unit diffeomorphism extends over the bounding 3-manifolds.
-/
import Canon.Lemmas.Bordism.BordismBicatCells
import Canon.Lemmas.BordismPresentation.Signature.Bicat.CollarHomotopy
import Canon.Lemmas.BordismPresentation.Signature.Bicat.Operations
import Canon.Lemmas.BordismPresentation.Signature.Model.BoundingGluing

/-!
# The right unit diffeomorphism extends over the bounding 3-manifolds

The bounding 3-manifold of the composite of a 1-morphism and a product collapses onto that of
the 1-morphism, and the latter includes in the former.  On the surfaces these maps differ from
the unit diffeomorphism and its inverse by motions along the collar, and the homotopies extend.

## Main results

* `BordismPresentation.Signature.extendsOverBounding_rightUnitDiffeo`.
-/

open scoped Manifold ContDiff
open Set Function Topology

noncomputable section

namespace BordismPresentation.Signature

open Manifold BordismB BordismB.CSig
open Unoriented.BordismB.TwoBordism (halfLineMk_zero_lt)

variable {A B : Obj}

/-- **The right unit diffeomorphism extends over the bounding 3-manifolds**, where the second
factor is a product over the identity and the composite is a gluing. -/
theorem extendsOverBounding_rightUnitDiffeo {i : HomOver B B (BordismB.cylinder B.manifold)}
    (hi : i.toHom.IsProductOver id) (f : CSig.Hom A B)
    {d : HomOver A B (glue f.bordism (BordismB.cylinder B.manifold))}
    {k₁ : f.bounding.carrier → d.bounding.carrier} {k₂ : i.bounding.carrier → d.bounding.carrier}
    (hd : f.IsGluing i.toHom d.toHom (glueL f.bordism (BordismB.cylinder B.manifold))
      (glueR f.bordism (BordismB.cylinder B.manifold)) k₁ k₂) :
    ExtendsOverBounding (f := d.toHom) (g := f) (rightUnitDiffeo f.bordism 1 one_pos) := by
  obtain ⟨φ, c, e, hc, -, e0, e1, eS⟩ := hi
  obtain ⟨rfl, rfl⟩ := hc.unique (isProduct_cylinderChart B.manifold)
  set ψ := rightUnitDiffeo f.bordism 1 one_pos with hψ
  set ch := cylinderDiffeomorph B.manifold
  have hG := isGluing_glueL_glueR f.bordism (BordismB.cylinder B.manifold)
  obtain ⟨σ, β, hR, hL, hoff⟩ := exists_rightUnitDiffeo_form f.bordism (δ := 1) one_pos
  have hψc : Continuous ψ := ψ.toDiffeomorph.continuous
  have hcol : IsOpenEmbedding f.bordism.outCollar := f.bordism.isOpenEmbedding_outCollar
  -- the coordinates of the motion are continuous
  have hβ : Continuous fun q : Icc (0 : ℝ) 1 × B.manifold.carrier => β q.1 :=
    continuous_fst.comp (f := fun q : Icc (0 : ℝ) 1 × B.manifold.carrier => (β q.1, q.2))
      (hcol.isEmbedding.continuous_iff.2
        ((hψc.comp (hG.continuous_right.comp ch.symm.continuous)).congr fun q => by
          simp [hψ, hR, ch]))
  have hσ : Continuous fun q : Icc (0 : ℝ) 1 × B.manifold.carrier =>
      σ (halfLineMk (q.1 : ℝ)) :=
    continuous_fst.comp (f := fun q : Icc (0 : ℝ) 1 × B.manifold.carrier =>
      (σ (halfLineMk (q.1 : ℝ)), q.2))
      (hcol.isEmbedding.continuous_iff.2
        ((hψc.comp (hG.continuous_left.comp (hcol.continuous.comp
          ((continuous_halfLineMk.comp (continuous_subtype_val.comp continuous_fst)).prodMk
            continuous_snd)))).congr fun q => by simp [hψ, hL]))
  have hch0 : ∀ y, (BordismB.cylinder B.manifold).inEnd y = ch.symm (0, y) := fun y =>
    (hc.collars_eq.1 _).trans (congrArg ch.symm (cylinderInCollar_zero y))
  have hch1 : ∀ y, (BordismB.cylinder B.manifold).outEnd y = ch.symm (1, y) := fun y =>
    (hc.collars_eq.2 _ y).trans (congrArg ch.symm (cylinderOutCollar_zero y))
  have hψin : ∀ y, ψ ((glue f.bordism (BordismB.cylinder B.manifold)).inEnd y) =
      f.bordism.inEnd y := fun y => by
    obtain ⟨ε, hε, h⟩ := ψ.inCollar
    exact h _ (halfLineMk_zero_lt hε y)
  have hψout : ∀ y, ψ ((glue f.bordism (BordismB.cylinder B.manifold)).outEnd y) =
      f.bordism.outEnd y := fun y => by
    obtain ⟨ε, hε, h⟩ := ψ.outCollar
    exact h _ (halfLineMk_zero_lt hε y)
  have hglin : ∀ y, glueL f.bordism (BordismB.cylinder B.manifold) (f.bordism.inEnd y) =
      (glue f.bordism (BordismB.cylinder B.manifold)).inEnd y := fun y => by
    obtain ⟨ε, hε, h⟩ := hG.exists_inCollar
    exact h _ (halfLineMk_zero_lt hε y)
  have hgrout : ∀ y, glueR f.bordism _ ((BordismB.cylinder B.manifold).outEnd y) =
      (glue f.bordism (BordismB.cylinder B.manifold)).outEnd y := fun y => by
    obtain ⟨ε, hε, h⟩ := hG.exists_outCollar
    exact h _ (halfLineMk_zero_lt hε y)
  have hψR : ∀ u y, ψ (glueR f.bordism _ (ch.symm (u, y))) = f.bordism.outCollar (β u, y) :=
    fun u y => (hR _).trans (by simp [ch])
  have hβ1 : ∀ y : B.manifold.carrier, β 1 = halfLineMk 0 := fun y =>
    (Prod.ext_iff.1 (hcol.injective ((hψR 1 y).symm.trans
      (((congrArg ψ (by rw [← hch1, hgrout])).trans (hψout y)))))).1
  have hmeet : ∀ y, glueL f.bordism (BordismB.cylinder B.manifold) (f.bordism.outEnd y) =
      glueR f.bordism _ (ch.symm (0, y)) := fun y => by
    rw [← hch0]
    exact (hG.eq_iff _ _).2 ⟨y, rfl, rfl⟩
  have hβ0 : ∀ y : B.manifold.carrier, β 0 = σ (halfLineMk 0) := fun y =>
    (Prod.ext_iff.1 (hcol.injective ((hψR 0 y).symm.trans
      ((congrArg ψ (hmeet y).symm).trans (hL (halfLineMk 0) y))))).1
  have hσ1 : ∀ y : B.manifold.carrier, σ (halfLineMk 1) = halfLineMk 1 := fun y =>
    (Prod.ext_iff.1 (hcol.injective ((hL (halfLineMk 1) y).symm.trans (hoff _ fun ⟨q, hq, h⟩ => by
      obtain rfl := hcol.injective h
      have : halfLineCoord (halfLineMk 1) < 1 := hq
      simp at this)))).1
  have hin_notMem : ∀ y, f.bordism.inEnd y ∉
      f.bordism.outCollar '' {p | halfLineCoord p.1 < 1} := fun y ⟨q, _, hq⟩ =>
    Set.disjoint_left.1 f.bordism.disjoint_range ⟨_, hq.symm⟩ ⟨q, rfl⟩
  have hbf := f.continuous_incl
  have hbd := d.toHom.continuous_incl
  have glue' : ∀ p, k₁ (f.boundaryIncl (f.inclOut p)) =
      k₂ (i.toHom.boundaryIncl (i.toHom.inclIn p)) := fun p =>
    (hd.2.1.2.2.1.2 _ _).2 ⟨p, rfl, rfl⟩
  have hd' := hd
  obtain ⟨-, ⟨⟨hk₁, hk₂⟩, -⟩, dI, dS₁, dS₂, dO⟩ := hd
  refine ⟨?_, ?_⟩
  · -- the collapse, moved along the collar
    obtain ⟨K, hK, hK₁, hK₂⟩ := exists_collar_motion hcol
      (κ := fun q => halfLineMk ((1 - (q.1 : ℝ)) * (q.2.1 : ℝ) +
        (q.1 : ℝ) * halfLineCoord (σ (halfLineMk (q.2.1 : ℝ)))))
      (continuous_halfLineMk.comp (((by fun_prop : Continuous fun q : Icc (0 : ℝ) 1 ×
        Icc (0 : ℝ) 1 × B.manifold.carrier => (1 - (q.1 : ℝ)) * (q.2.1 : ℝ))).add
          ((continuous_subtype_val.comp continuous_fst).mul
            (continuous_halfLineCoord.comp (hσ.comp continuous_snd)))))
      fun s y => by simp [hσ1 y]
    have cl : ∀ {X : Type} [TopologicalSpace X] [CompactSpace X]
        {j : X → (glue f.bordism (BordismB.cylinder B.manifold)).carrier}, Continuous j →
        Injective j → IsClosedEmbedding (Prod.map (id : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) j) :=
      fun hj hi => IsClosedEmbedding.id.prodMap (hj.isClosedEmbedding hi)
    obtain ⟨G, hGc, hG₁, hG₂⟩ := exists_continuous_of_images
      (cl hG.continuous_left hG.injective_left) (cl hG.continuous_right hG.injective_right)
      continuous_id
      (fun x => by
        rcases hG.range_union.ge (mem_univ x.2) with ⟨q, hq⟩ | ⟨q, hq⟩
        · exact Or.inl ⟨(x.1, q), Prod.ext rfl hq⟩
        · exact Or.inr ⟨(x.1, q), Prod.ext rfl hq⟩)
      hK
      (v := fun p => f.bordism.outCollar
        (halfLineMk ((p.1 : ℝ) * halfLineCoord (β (ch p.2).1)), (ch p.2).2))
      (hcol.continuous.comp ((continuous_halfLineMk.comp
        ((continuous_subtype_val.comp continuous_fst).mul
          (continuous_halfLineCoord.comp (hβ.comp (ch.continuous.comp continuous_snd))))).prodMk
            (continuous_snd.comp (ch.continuous.comp continuous_snd))))
      fun p q hpq => by
        obtain ⟨s, w⟩ := p
        obtain ⟨s', w'⟩ := q
        obtain ⟨rfl, h⟩ := Prod.ext_iff.1 hpq
        obtain ⟨y, rfl, rfl⟩ := (hG.eq_iff _ _).1 h
        rw [show (BordismB.cylinder B.manifold).inCollar (halfLineMk 0, y) = ch.symm (0, y) from
          hch0 y]
        simpa [hβ0 y] using hK₁ s 0 y
    have hGL : ∀ (s : Icc (0 : ℝ) 1) w, G (s, glueL f.bordism (BordismB.cylinder B.manifold) w) =
        K (s, w) := fun s w => hG₁ _ (s, w) rfl
    have hGR : ∀ (s : Icc (0 : ℝ) 1) w, G (s, glueR f.bordism _ w) = f.bordism.outCollar
        (halfLineMk ((s : ℝ) * halfLineCoord (β (ch w).1)), (ch w).2) := fun s w =>
      hG₂ _ (s, w) rfl
    obtain ⟨H, hH, hHI, hHS, hHO⟩ := d.toHom.exists_map_prod
      (φI := fun q : Icc (0 : ℝ) 1 × A.bounding.carrier => f.boundaryIncl (f.inclIn q.2))
      (φS := fun q => f.boundaryIncl (f.inclBordism (G q)))
      (φO := fun q => f.boundaryIncl (f.inclOut q.2))
      (hbf.2.comp (hbf.1.2.1.comp continuous_snd)) (hbf.2.comp (hbf.1.1.comp hGc))
      (hbf.2.comp (hbf.1.2.2.comp continuous_snd))
      (fun s y => by
        refine congrArg f.boundaryIncl ((f.inclIn_outEnd y).trans (congrArg f.inclBordism ?_))
        rw [← hglin, hGL, hK₂ _ _ (hin_notMem y)])
      fun s y => by
        refine congrArg f.boundaryIncl
          ((congrArg f.inclBordism ?_).trans (f.inclOut_outEnd y).symm)
        rw [← hgrout, hGR, hch1]
        simp [hβ1 y]
        rfl
    obtain ⟨r₀, hr₀, hr₁, hr₂⟩ := exists_boundingMap_of_isGluing (hh := hd')
      (u := id) (v := fun w => f.boundaryIncl (f.inclOut (e.symm w).2)) continuous_id
      (hbf.2.comp (hbf.1.2.2.comp (continuous_snd.comp e.symm.continuous)))
      fun p => by
        show f.boundaryIncl (f.inclOut p) = f.boundaryIncl (f.inclOut (e.symm _).2)
        exact (congrArg (fun q => f.boundaryIncl (f.inclOut q.2))
          ((congrArg e.symm (e0 p).symm).trans (e.symm_apply_apply _))).symm
    obtain ⟨Φ, hΦ, hΦ₁⟩ := exists_extension_of_homotopy d.toHom.isOpenEmbedding_targetCollar
      hr₀ hH fun z => by
        show _ = r₀ (d.toHom.boundaryIncl z)
        rcases d.toHom.eq_cases z with ⟨p, rfl⟩ | ⟨w, rfl⟩ | ⟨p, rfl⟩
        · rw [hHI, dI, hr₁]
          rfl
        · rw [hHS]
          rcases hG.range_union.ge (mem_univ w) with ⟨w, rfl⟩ | ⟨w, rfl⟩
          · rw [hGL, dS₁, hr₁]
            refine congrArg (fun v => f.boundaryIncl (f.inclBordism v)) ?_
            by_cases hw : w ∈ f.bordism.outCollar '' {p | halfLineCoord p.1 < 1}
            · obtain ⟨⟨t, y⟩, ht, rfl⟩ := hw
              simpa using hK₁ 0 ⟨halfLineCoord t, halfLineCoord_nonneg t, le_of_lt ht⟩ y
            · exact hK₂ _ _ hw
          · obtain ⟨u, y, rfl⟩ : ∃ u y, ch.symm (u, y) = w := ⟨_, _, ch.symm_apply_apply w⟩
            rw [hGR, dS₂, hr₂, ← eS, e.symm_apply_apply, f.inclOut_outEnd]
            simp
            rfl
        · rw [hHO, dO, hr₂, ← (show e (1, p) = i.toHom.boundaryIncl (i.toHom.inclOut p) from e1 p),
            e.symm_apply_apply]
    refine ⟨Φ, hΦ, fun p => (hΦ₁ _).trans (hHI 1 p), fun p => (hΦ₁ _).trans ((hHS 1 p).trans ?_),
      fun p => (hΦ₁ _).trans (hHO 1 p)⟩
    refine congrArg (fun v => f.boundaryIncl (f.inclBordism v)) ?_
    rcases hG.range_union.ge (mem_univ p) with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · rw [hGL]
      by_cases hw : w ∈ f.bordism.outCollar '' {p | halfLineCoord p.1 < 1}
      · obtain ⟨⟨t, y⟩, ht, rfl⟩ := hw
        rw [hL]
        simpa using hK₁ 1 ⟨halfLineCoord t, halfLineCoord_nonneg t, le_of_lt ht⟩ y
      · rw [hK₂ _ _ hw, hoff _ hw]
    · rw [hGR, hR]
      simp [ch]
  · -- the inclusion, moved back along the collar
    obtain ⟨K, hK, hK₁, hK₂⟩ := exists_collar_motion hcol
      (κ := fun q => halfLineMk ((1 - (q.1 : ℝ)) * halfLineCoord (σ (halfLineMk (q.2.1 : ℝ))) +
        (q.1 : ℝ) * (q.2.1 : ℝ) + (halfLineCoord (β q.1) -
          (1 - (q.1 : ℝ)) * halfLineCoord (β 0)) * (1 - (q.2.1 : ℝ))))
      (continuous_halfLineMk.comp (by
        have h₁ := continuous_halfLineCoord.comp (hσ.comp (continuous_snd (X := Icc (0 : ℝ) 1)))
        have h₂ := continuous_halfLineCoord.comp (hβ.comp
          ((continuous_fst).prodMk
            (continuous_snd.comp (continuous_snd (X := Icc (0 : ℝ) 1)
              (Y := Icc (0 : ℝ) 1 × B.manifold.carrier)))))
        simp only [Function.comp_def] at h₁ h₂
        fun_prop))
      fun s y => by simp [hσ1 y]
    obtain ⟨H, hH, hHI, hHS, hHO⟩ := f.exists_map_prod
      (φI := fun q : Icc (0 : ℝ) 1 × A.bounding.carrier => d.toHom.boundaryIncl (d.inclIn q.2))
      (φS := fun q => d.toHom.boundaryIncl (d.inclBordism (ψ.toDiffeomorph.symm (K q))))
      (φO := fun q => k₂ (e q))
      (hbd.2.comp (hbd.1.2.1.comp continuous_snd))
      (hbd.2.comp (hbd.1.1.comp (ψ.toDiffeomorph.symm.continuous.comp hK)))
      (hk₂.comp e.continuous)
      (fun s y => by
        refine congrArg d.toHom.boundaryIncl
          ((d.toHom.inclIn_outEnd y).trans (congrArg d.inclBordism ?_))
        rw [hK₂ _ _ (hin_notMem y), ← hψin]
        exact (ψ.toDiffeomorph.symm_apply_apply _).symm)
      fun s y => by
        simp only [eS, ← dS₂]
        refine congrArg (fun v => d.toHom.boundaryIncl (d.inclBordism v)) ?_
        refine Eq.trans (congrArg ψ.toDiffeomorph.symm ?_) (ψ.toDiffeomorph.symm_apply_apply _)
        refine Eq.trans ?_ (hψR _ y).symm
        refine Eq.trans (Eq.trans (by simp; rfl) (hK₁ s 0 y)) ?_
        simp [hβ0 y]
    obtain ⟨Φ, hΦ, hΦ₁⟩ := exists_extension_of_homotopy f.isOpenEmbedding_targetCollar
      hk₁ hH fun z => by
        show _ = k₁ (f.boundaryIncl z)
        rcases f.eq_cases z with ⟨p, rfl⟩ | ⟨w, rfl⟩ | ⟨p, rfl⟩
        · rw [hHI]
          exact dI p
        · rw [hHS, ← dS₁]
          refine congrArg (fun v => d.toHom.boundaryIncl (d.inclBordism v)) ?_
          refine Eq.trans (congrArg ψ.toDiffeomorph.symm ?_) (ψ.toDiffeomorph.symm_apply_apply _)
          by_cases hw : w ∈ f.bordism.outCollar '' {p | halfLineCoord p.1 < 1}
          · obtain ⟨⟨t, y⟩, ht, rfl⟩ := hw
            refine Eq.trans ?_ (hL t y).symm
            simpa [hβ0 y] using
              hK₁ 0 ⟨halfLineCoord t, halfLineCoord_nonneg t, le_of_lt ht⟩ y
          · exact (hK₂ _ _ hw).trans (hoff _ hw).symm
        · exact (hHO 0 p).trans ((congrArg k₂ (e0 p)).trans (glue' p).symm)
    refine ⟨Φ, hΦ, fun p => (hΦ₁ _).trans (hHI 1 p),
      fun p => (hΦ₁ _).trans ((hHS 1 _).trans ?_), fun p => (hΦ₁ _).trans ((hHO 1 p).trans ?_)⟩
    · refine congrArg (fun v => d.toHom.boundaryIncl (d.inclBordism v)) ?_
      refine Eq.trans (congrArg ψ.toDiffeomorph.symm ?_) (ψ.toDiffeomorph.symm_apply_apply _)
      by_cases hw : ψ p ∈ f.bordism.outCollar '' {q | halfLineCoord q.1 < 1}
      · obtain ⟨⟨t, y⟩, ht, e'⟩ := hw
        rw [← e']
        simpa [hβ1 y] using hK₁ 1 ⟨halfLineCoord t, halfLineCoord_nonneg t, le_of_lt ht⟩ y
      · exact hK₂ _ _ hw
    · rw [show e (1, p) = i.toHom.boundaryIncl (i.toHom.inclOut p) from e1 p]
      exact (dO p).symm

end BordismPresentation.Signature

end
