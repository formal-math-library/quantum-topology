/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.Transport
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.Union
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.LensSystem

/-!
# Degrees with collars pushed in

A map of a bordism keeps the holonomies along what has moved up the collar of the incoming end
when the closing paths there first go back along the motion.  At the outer ends of pinched collars
other closing paths may be chosen.  A path in such a collar between points of its two ends then has
the holonomy of its projection to the incoming end, so a side from an inner copy of a point to the
outer copy has the degree from the old to the new closing path.

## Main results

* `FurtherProofs.HQFTComparison.exists_paths_shrink`: the closing paths and the three facts.
-/

open Set Function Manifold Topology DefectTQFT DefectTQFT.SurgeryHQFT
open FieldTheoryResults.RimSystem FieldTheoryResults.PinchCollar
open scoped Manifold unitInterval

universe w' v'

noncomputable section

namespace FurtherProofs.HQFTComparison

/-- A path after the reverse of a track before it is the path. -/
theorem trans_symm_trans_homotopic {Y : Type*} [TopologicalSpace Y] {a b c : Y} (p : Path a b)
    (q : Path a c) : q.Homotopic (p.trans (p.symm.trans q)) :=
  Path.Homotopic.Quotient.eq.1 (by simp [Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.trans_assoc])

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {Y₀ Y₁ : BordismB.ClosedOrientedManifold 2}
  {V : BordismB Y₀ Y₁} {ι : Type} {D : ι → Type} [∀ c, TopologicalSpace (D c)]
  [∀ c, T2Space (D c)] {Pt : ∀ c, Pattern (D c)} {j : ∀ c, C(D c, Y₀.carrier)}
  [T2Space V.carrier] {Z : Set Y₀.carrier} {δ : C(Y₀.carrier, ℝ)}

/-- **Closing paths with the collars pushed in**: along the moved bordism and at points that stay
they give the holonomies of before, on the incoming end they are given, and along a collar between
points of its ends they give the holonomies of the projection to the incoming end. -/
theorem exists_paths_shrink (hj : IsLensCover Pt j Z) (hδ : IsLensDepth Pt j Z δ)
    (g : C(V.carrier, X)) (η ζ : ∀ p, Path (g p) x)
    (hζ : ∀ y, δ y = 0 → (ζ (V.inEnd y)).Homotopic (η (V.inEnd y))) :
    ∃ η' : ∀ p, Path (g p) x,
      (∀ {a b : V.carrier} (p : Path a b), (holonomyDegree φ g η).deg p =
        (holonomyDegree φ g η').deg
          (p.map (FieldTheoryResults.CollarShrink.shrink V.isOpenEmbedding_inCollar δ).continuous)) ∧
      (∀ y, (η' (V.inEnd y)).Homotopic (ζ (V.inEnd y))) ∧
      (∀ p ∉ range V.inCollar, (η' p).Homotopic (η p)) ∧
      ∀ (c : ι) (f : C((Pt c).Space, V.carrier)), (∀ z, f z = V.inEnd (j c z.1.1)) →
        ∀ β : ∀ z, Path (g (f z)) x, (∀ z, z.1.2 = 0 → (β z).Homotopic (η (f z))) →
          (∀ z, z.1.2 = (Pt c).moved z.1.1 → (β z).Homotopic (ζ (f z))) →
            ∀ {a b : (Pt c).Space}, a ∈ (Pt c).ends → b ∈ (Pt c).ends → ∀ p : Path a b,
              (holonomyDegree φ g η').deg (p.map (lensMap V Pt j c).continuous) =
                (holonomyDegree φ (g.comp f) β).deg p := by
  classical
  have hc := V.isOpenEmbedding_inCollar
  set shr := FieldTheoryResults.CollarShrink.shrink hc δ with hshr
  have h0 := hj.depth_mem hδ
  have hinj : Injective shr :=
    FieldTheoryResults.CollarShrink.injective_shrink hc δ (fun y => (h0 y).1) fun y => (h0 y).2
  let tr : ∀ w, Path (g w) (g (shr w)) := fun w =>
    (FieldTheoryResults.CollarShrink.trackPath hc δ w).map g.continuous
  let η' : ∀ p, Path (g p) x := fun p => if h : ∃ w, shr w = p then
    ((tr h.choose).symm.trans (η h.choose)).cast (congrArg g h.choose_spec.symm) rfl else ζ p
  have hmoved : ∀ w, (η' (shr w)).Homotopic ((tr w).symm.trans (η w)) := fun w => by
    have hw : ∃ w', shr w' = shr w := ⟨w, rfl⟩
    have key : ∀ w' (e : shr w' = shr w), (((tr w').symm.trans (η w')).cast
        (congrArg g e.symm) rfl).Homotopic ((tr w).symm.trans (η w)) := fun w' e => by
      obtain rfl := hinj e
      exact Path.Homotopic.refl _
    simp only [η', dif_pos hw]
    exact key _ hw.choose_spec
  -- a point that stays
  have hstay : ∀ w, (∀ l, FieldTheoryResults.CollarShrink.trackPath hc δ w l = w) →
      (η' w).Homotopic (η w) := fun w hw => by
    have e : shr w = w := ((FieldTheoryResults.CollarShrink.trackPath hc δ w).target.symm).trans (hw 1)
    have key : ∀ w' (e' : shr w' = w), w' = w →
        (((tr w').symm.trans (η w')).cast (congrArg g e'.symm) rfl).Homotopic (η w) := by
      rintro w' e' rfl
      refine Path.Homotopic.trans ?_ (Path.Homotopic.refl (η w'))
      have htr : (tr w').symm.cast (congrArg g e'.symm) rfl = Path.refl (g w') :=
        Path.ext (funext fun l => by
          show g (FieldTheoryResults.CollarShrink.trackPath hc δ w' (σ l)) = g w'
          rw [hw])
      rw [show ((tr w').symm.trans (η w')).cast (congrArg g e'.symm) rfl =
        ((tr w').symm.cast (congrArg g e'.symm) rfl).trans (η w') from
          Path.ext rfl, htr]
      exact ⟨Path.Homotopy.reflTrans _⟩
    have hex : ∃ w', shr w' = w := ⟨w, e⟩
    simp only [η', dif_pos hex]
    exact key _ hex.choose_spec (hinj (hex.choose_spec.trans e.symm))
  have hend : ∀ y, (η' (V.inEnd y)).Homotopic (ζ (V.inEnd y)) := fun y => by
    by_cases hd : δ y = 0
    · exact (hstay _ fun l => FieldTheoryResults.CollarShrink.trackPath_apply_of_eq_zero hc δ
        (p := (halfLineMk 0, y)) hd l).trans (hζ y hd).symm
    · have hno : ¬∃ w, shr w = V.inEnd y := fun ⟨w, hw⟩ => hd (le_antisymm
        (((FieldTheoryResults.CollarShrink.mem_range_shrink hc δ (fun y => (h0 y).1)
          (fun y => (h0 y).2) (halfLineMk 0, y)).1 ⟨w, hw⟩).trans_eq
            (halfLineCoord_mk_of_nonneg le_rfl)) (h0 y).1)
      simp only [η', dif_neg hno]
      exact Path.Homotopic.refl _
  refine ⟨η', fun {a b} p => ?_, hend,
    fun p hp => hstay p fun l => FieldTheoryResults.CollarShrink.trackFun_of_notMem δ hp l, ?_⟩
  · let H : g.Homotopy (g.comp shr) :=
      { toFun := fun z => g (FieldTheoryResults.CollarShrink.track hc δ z)
        continuous_toFun := g.continuous.comp (FieldTheoryResults.CollarShrink.track hc δ).continuous
        map_zero_left := fun w => congrArg g (FieldTheoryResults.CollarShrink.trackPath hc δ w).source
        map_one_left := fun w => rfl }
    refine Eq.trans ?_ (deg_holonomyDegree_map shr g (g.comp shr) (fun _ => rfl) η'
      (fun w => (tr w).symm.trans (η w)) hmoved p)
    refine holonomy_eq_of_homotopy H ?_ ?_ p <;>
      exact trans_symm_trans_homotopic (tr _) (η _)
  · intro c f hf β hβ hβ' a b ha hb p
    let H : (g.comp (lensMap V Pt j c)).Homotopy (g.comp f) :=
      { toFun := fun z => g (V.inCollar
          (halfLineMk ((1 - (z.1 : ℝ)) * lensHeight Pt c z.2), j c z.2.1.1))
        continuous_toFun := by
          have hx : Continuous fun z : I × (Pt c).Space => z.2.1.1 :=
            continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
          have hm : Continuous fun z : I × (Pt c).Space => (Pt c).moved z.2.1.1 :=
            (Pt c).moved.continuous.comp hx
          have hh : Continuous fun z : I × (Pt c).Space => lensHeight Pt c z.2 :=
            (hm.sub (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))).div
              (hm.add continuous_const)
              fun z => (add_pos_of_nonneg_of_pos ((Pt c).moved_mem _).1 one_pos).ne'
          exact g.continuous.comp (hc.continuous.comp ((continuous_halfLineMk.comp
            ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul hh)).prodMk
              ((j c).continuous.comp hx)))
        map_zero_left := fun z => by
          simp only [Set.Icc.coe_zero, sub_zero, one_mul]
          rfl
        map_one_left := fun z => by
          simp only [Set.Icc.coe_one, sub_self, zero_mul]
          exact congrArg g (hf z).symm }
    have hends : ∀ {z : (Pt c).Space}, z ∈ (Pt c).ends →
        (η' (lensMap V Pt j c z)).Homotopic ((H.evalAt z).trans (β z)) := by
      intro z hz
      rcases (Pt c).mem_ends_iff.1 hz with h | h
      · -- an inner point
        refine Path.Homotopic.trans ?_ ((Path.Homotopic.refl _).hcomp (hβ z h).symm)
        have key : ∀ {p q' q : V.carrier}, p = shr q' → q = q' →
            ∀ t : Path (g p) (g q), (∀ l, t l = tr q' (σ l)) →
              (η' p).Homotopic (t.trans (η q)) := by
          intro p q' q e₁ e₂ t ht
          subst e₁
          subst q'
          rw [show t = (tr q).symm from Path.ext (funext ht)]
          exact hmoved q
        have hz' : z = (Pt c).inner z.1.1 := Subtype.ext (Prod.ext rfl h)
        refine key ((congrArg _ hz').trans (IsLensCover.lensMap_inner_outer hδ c z.1.1).1) (hf z) _
          fun l => ?_
        show g (V.inCollar (halfLineMk ((1 - (l : ℝ)) * lensHeight Pt c z), j c z.1.1)) =
          g (FieldTheoryResults.CollarShrink.trackFun V.inCollar δ
            (σ l, V.inCollar (halfLineMk 0, j c z.1.1)))
        rw [FieldTheoryResults.CollarShrink.trackFun_apply hc]
        simp [FieldTheoryResults.CollarShrink.raisePoint, FieldTheoryResults.CollarShrink.raise, lensHeight, h, hδ.eq]
      · -- an outer point
        refine Path.Homotopic.trans ?_ ((Path.Homotopic.refl _).hcomp (hβ' z h).symm)
        have hz' : z = (Pt c).outer z.1.1 := Subtype.ext (Prod.ext rfl h)
        have hp : lensMap V Pt j c z = V.inEnd (j c z.1.1) :=
          (congrArg _ hz').trans (IsLensCover.lensMap_inner_outer hδ c z.1.1).2
        have key : ∀ {p q : V.carrier} (_ : p = q) (_ : (η' p).Homotopic (ζ p))
            (h : Path (g p) (g q)), (∀ l, h l = g p) →
            (η' p).Homotopic (h.trans (ζ q)) := by
          rintro p _ rfl hp h hh
          obtain rfl : h = Path.refl (g p) := Path.ext (funext hh)
          exact hp.trans (Path.Homotopic.symm ⟨Path.Homotopy.reflTrans _⟩)
        refine key (hp.trans (hf z).symm) (hp ▸ hend _) (H.evalAt z) fun l => ?_
        show g _ = g (lensMap V Pt j c z)
        refine congrArg g (congrArg V.inCollar (Prod.ext (congrArg halfLineMk ?_) rfl))
        simp [lensHeight, h]
    refine (deg_holonomyDegree_map (lensMap V Pt j c) g (g.comp (lensMap V Pt j c))
      (fun _ => rfl) η' (fun z => η' (lensMap V Pt j c z)) (fun _ => Path.Homotopic.refl _)
        p).symm.trans ?_
    exact holonomy_eq_of_homotopy H (hends ha) (hends hb) p

end FurtherProofs.HQFTComparison

end
