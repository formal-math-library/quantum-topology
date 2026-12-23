import Canon.Bridge.Proofs.SpinModular.Pair.Algebra
import Canon.Bridge.Proofs.SpinModular.Pair.Bundle
import Canon.Bridge.Proofs.SpinModular.Pair.Encircled
import Canon.Bridge.Proofs.SpinModular.Pair.Turn
import Canon.Other.Proofs.QuantumInvariant.StateSum.FusionCategory

/-!
# Blowing down a circle round coloured strands

In a modular category a circle on the horizontal unit circle, framed `±1` and coloured by the
Kirby colour, goes away from beside any closed coloured graph, leaving the graph with the opposite
full twist and the Gauss sum of its sign as a factor.

## Main results

* `Canon.RibbonValue.sum_mul_value_encircling`
* `Canon.RibbonValue.valueWithLoops_blowDown`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function Real
open scoped Manifold ContDiff

namespace Canon.RibbonValue

open Skein Skein.Encircled Skein.RibbonLevel
open CylinderProfile (flat)

universe w v u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsModularCategory k C] [HasScalarEnd_o k (𝟙_ C)]
  [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] [Fintype (SimpleClass C)]

/-- The Gauss sum that a circle of framing `ε` leaves. -/
def circleFactor (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] [RibbonCategory C]
    [HasScalarEnd_o k (𝟙_ C)] [∀ s : SimpleClass C, HasScalarEnd_o k s.rep]
    [Finite (SimpleClass C)] (ε : ℤ) : k :=
  if ε = 1 then gaussSum k C else gaussSumInv k C

/-- **Substituting the twist for a circle of Kirby colour.** Let the graphs `G U` show in the chart
a circle of colour `U` round the bundle of `T`. Weighted by dimensions and by the twist scalars of
a circle of framing `±1`, their values give the Gauss sum times the value of the bundle given the
opposite full twist. -/
theorem sum_mul_value_encircling (o : Bool) {T T' : ClosedGraph C} {s : List (TangleEnd C)}
    (h : T.1.IsDiscBundle 2 s)
    (hu : ∀ a, ∀ u ∈ T.1.domain a, T.1.curve a u ∈ bundleCylinder 2 →
      ∃ b : ℝ, |b| = 1 ∧
        ((T.1.band a u).2 : E3) = b • EuclideanSpace.single 0 1)
    (hc : EmbeddedRibbonGraph.IsCarriedBy (fullTwist (bif o then -1 else 1)) T.1 T'.1)
    (G : SimpleClass C → ClosedGraph C)
    (hout : ∀ U, (RibbonPicture.ofGraph (G U).1).restrict modelBoxᶜ =
      (RibbonPicture.ofGraph T.bundleCharted.1).restrict modelBoxᶜ)
    (hin : ∀ U, IsDrawing ((RibbonPicture.ofGraph (G U).1).restrict closedBox)
      (SlicedTangle.encircling true s U.rep : SlicedTangle C (CouponColour C) s s))
    (hrows : ∀ U, ∀ a b : ℝ, -(4 / 3) ≤ a → b ≤ 4 / 3 → b ≤ -1 ∨ 1 ≤ a →
      IsStraightRow (RibbonPicture.ofGraph (G U).1) s (lane s.length) a b) :
    ∑ U, qdim k U.rep * (bif o then twistScalar k U.rep else (twistScalar k U.rep)⁻¹) *
        value k (G U) =
      (bif o then gaussSum k C else gaussSumInv k C) * value k T' := by
  classical
  have hc' : EmbeddedRibbonGraph.IsCarriedBy (fullTwist (bif (!o) then 1 else -1)) T.1 T'.1 := by
    cases o <;> exact hc
  obtain ⟨S, d, hiso, hsame, -, hd, hword, hrow⟩ :=
    ClosedEmbeddedRibbonGraph.exists_twist_drawing (!o) h hu hc'
  set D : k := bif o then gaussSum k C else gaussSumInv k C
  let dd : Option (SimpleClass C) → SlicedTangle C (CouponColour C) s s
    | none => d
    | some U => SlicedTangle.encircling true s U.rep
  let GG : Option (SimpleClass C) → ClosedGraph C
    | none => S
    | some U => G U
  let a : Option (SimpleClass C) → k
    | none => -D
    | some U => qdim k U.rep * (bif o then twistScalar k U.rep else (twistScalar k U.rep)⁻¹)
  have heval : ∑ U : SimpleClass C,
      a (some U) • (dd (some U)).eval _root_.id (fun _ _ f => f) =
        D • d.eval _root_.id (fun _ _ f => f) := by
    rw [eval_eq_of_wordIsotopic_fullTurnWord (!o) d hword]
    simp only [a, dd, SlicedTangle.eval_encircling, overUnder]
    cases o
    · simp only [D, cond_false, Bool.not_false, SlicedTangle.eval_fullTurn_pos]
      simp only [fun U : SimpleClass C => mul_comm (qdim k U.rep) (twistScalar k U.rep)⁻¹]
      exact sum_twist_inv_qdim_smul_monodromyTrace _
    · simp only [D, cond_true, Bool.not_true, SlicedTangle.eval_fullTurn_neg]
      simp only [fun U : SimpleClass C => mul_comm (qdim k U.rep) (twistScalar k U.rep)]
      exact sum_twist_qdim_smul_monodromyTrace _
  have hco : ∀ x, (RibbonPicture.ofGraph (GG x).1).restrict closedBoxᶜ =
      (RibbonPicture.ofGraph T.bundleCharted.1).restrict closedBoxᶜ := by
    rintro (_ | U)
    exacts [restrict_closedBox_compl_congr hsame, restrict_closedBox_compl_congr (hout U)]
  have key := sum_mul_value_eq_zero_of_substitution (k := k) GG a dd
    (fun x y => (hco x).trans (hco y).symm) (by rintro (_ | U); exacts [hd, hin U])
    (δ := 1 / 3) (by norm_num) (x := lane s.length) (x' := lane s.length)
    (by
      rw [show -(1 + 1 / 3 : ℝ) = -(4 / 3) by norm_num, show (1 + 1 / 3 : ℝ) = 4 / 3 by norm_num]
      rintro (_ | U)
      · exact ⟨(hrow _ (-1) le_rfl (by norm_num) (.inl le_rfl)).2,
          (hrow 1 _ (by norm_num) le_rfl (.inr le_rfl)).2⟩
      · exact ⟨hrows U _ _ le_rfl (by norm_num) (.inl le_rfl),
          hrows U _ _ (by norm_num) le_rfl (.inr le_rfl)⟩)
    (by
      rw [Fintype.sum_option, heval]
      show (-D) • _ + D • _ = 0
      rw [neg_smul]
      exact neg_add_cancel _)
  rw [Fintype.sum_option] at key
  rw [value_eq_of_isIsotopic (k := k) hiso]
  simp only [GG, a] at key
  linear_combination key

/-- **Blowing down a circle that runs anticlockwise.** A circle of framing `ε = ±1` on the
horizontal unit circle with the Kirby colour gives the Gauss sum of `ε` times the value of the
graph with `-ε` full twists. -/
theorem valueWithLoops_blowDown_of_directed (o : Bool) (R R' : ClosedGraph C)
    (K : SpatialFramedLink) (hK : K.numComponents = 1)
    (hcirc : ∀ i, range (K.curve i) = horizontalUnitCircle) (g : CircleReparam)
    (hflat : ∀ (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ)
      (hn : ∀ t, θ (t + 1) = θ t + (bif o then -1 else 1 : ℤ) * (2 * π))
      (i : Fin K.numComponents),
      (∀ t, K.curve i t = (flat θ _ hθ hn).curve true (g.toFun t)) ∧
        AreFramingsHomotopic (K.curve i) (K.framing i)
          (fun t => (flat θ _ hθ hn).field true (g.toFun t)))
    (hwall : Disjoint R.1.image twistWall)
    (hR' : EmbeddedRibbonGraph.IsCarriedBy (fullTwist (bif o then -1 else 1)) R.1 R'.1) :
    valueWithLoops k R K.toFramedLink (fun s : SimpleClass C => s.rep)
        (fun _ s => qdim k s.rep) =
      (bif o then gaussSum k C else gaussSumInv k C) * value k R' := by
  classical
  obtain ⟨s, T, T', hT, hu, hcT, hR'T, -, hmove⟩ := exists_unit_bundle hwall _ hR'
  have hwT : Disjoint T.1.image twistWall := hT.disjoint_twistWall
  have hKimg : K.toFramedLink.image ⊆ horizontalUnitCircle := by
    rw [K.toFramedLink_image_eq]
    exact iUnion_subset fun i => (hcirc i).le
  have hKW : K.toFramedLink.image ⊆ twistWall := fun x hx =>
    ⟨(hKimg hx).1, by rw [(hKimg hx).2, abs_zero]; exact zero_le_one⟩
  have hdR : Disjoint K.toFramedLink.image R.1.image := hwall.symm.mono_left hKW
  have hdT : Disjoint K.toFramedLink.image T.1.image := hwT.symm.mono_left hKW
  -- the two flat circles
  set m : ℤ := bif o then -1 else 1 with hm
  set P := flat (fun _ => π) 0 contDiff_const (by simp)
  have hn : ∀ t : ℝ, (fun t : ℝ => (m : ℝ) * (2 * π) * t) (t + 1) =
      (m : ℝ) * (2 * π) * t + (m : ℤ) * (2 * π) := fun t => by ring
  set Q := flat (fun t : ℝ => (m : ℝ) * (2 * π) * t) m (by fun_prop) hn
  have hPh : ∀ t, |P.height t| ≤ 1 := fun t => by simp [P, flat]
  have hQh : ∀ t, |Q.height t| ≤ 1 := fun t => by simp [Q, flat]
  have hdP := disjoint_of_wall true P hPh hwT
  have hdQ := disjoint_of_wall true Q hQh hwT
  -- for each colour, the twisted circle costs a scalar and leaves the circle of the drawing
  have key : ∀ U : SimpleClass C, ∃ S : ClosedGraph C,
      value k (withLoops R K.toFramedLink (fun _ => U.rep) hdR) =
        (bif o then twistScalar k U.rep else (twistScalar k U.rep)⁻¹) * value k S ∧
      (RibbonPicture.ofGraph S.1).restrict modelBoxᶜ =
        (RibbonPicture.ofGraph T.bundleCharted.1).restrict modelBoxᶜ ∧
      IsDrawing ((RibbonPicture.ofGraph S.1).restrict closedBox)
        (SlicedTangle.encircling true s U.rep) ∧
      ∀ a b : ℝ, -(4 / 3) ≤ a → b ≤ 4 / 3 → b ≤ -1 ∨ 1 ≤ a →
        IsStraightRow (RibbonPicture.ofGraph S.1) s (lane s.length) a b := fun U => by
    obtain ⟨S, hS, hout, hin, hrow⟩ := exists_encircled_drawing true T hT hu U.rep hdP
    obtain ⟨T₁, T₂, hT₁, hu₁, hc₁, hiso₁, hiso₂⟩ := exists_kink_bundle true T hwT U.rep
      (bif o then 1 else -1) P Q (fun t => by simp [P, flat, pi_pos])
      (fun t => by simp [Q, flat, pi_pos]) rfl (by cases o <;> rfl) hPh hQh
    refine ⟨S, ?_, hout, hin, hrow⟩
    have h₁ := hmove K.toFramedLink hKimg (fun _ => U.rep) hdR hdT
    have h₂ : (withLoops T K.toFramedLink (fun _ => U.rep) hdT).IsIsotopic
        (withLoops T (Q.toLink true).toFramedLink (fun _ => U.rep) hdQ) := by
      refine withLoops_isIsotopic_of_motion K (Q.toLink true) (finCongr hK) .refl (fun i => ?_)
        (.of_tangentMap_eq (f := fun y => y) (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
          (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun i t => congrFun tangentMap_id _)
          (fun i t _ => congrFun tangentMap_id _) fun _ _ _ => rfl) (fun _ => U.rep) hdT hdQ
      obtain ⟨hc, hf⟩ := hflat _ (by fun_prop) hn i
      refine ⟨g, hc, ?_⟩
      have hid : (fun t => fderiv ℝ (AmbientIsotopy.refl.toFun 1) (K.curve i t)
          (K.framing i t)) = K.framing i := funext fun t => by
        show fderiv ℝ (fun y : E3 => y) _ _ = _
        simp
      rw [hid]
      exact (funext fun t => hc t : K.curve i = _) ▸ hf
    rw [value_eq_of_isIsotopic (k := k) (Relation.EqvGen.trans _ _ _ h₁
        (Relation.EqvGen.trans _ _ _ h₂ hiso₂)),
      value_fullTwist_single o hT₁ hu₁ hc₁ (twist_eq_smul (k := k) U.rep)
        (twistScalar_ne_zero _), ← value_eq_of_isIsotopic (k := k) hiso₁,
      value_eq_of_isIsotopic (k := k) hS]
  choose S hval hout hin hrow using key
  have : Subsingleton (Fin K.numComponents) := by rw [hK]; infer_instance
  let i₀ : Fin K.numComponents := ⟨0, by omega⟩
  have hsum : valueWithLoops k R K.toFramedLink (fun s : SimpleClass C => s.rep)
      (fun _ s => qdim k s.rep) = ∑ U : SimpleClass C,
        qdim k U.rep * value k (withLoops R K.toFramedLink (fun _ => U.rep) hdR) := by
    rw [valueWithLoops_of_disjoint hdR]
    have : Unique (Fin K.toFramedLink.numComponents) :=
      { default := i₀, uniq := fun i => Subsingleton.elim (α := Fin K.numComponents) i i₀ }
    refine Fintype.sum_equiv (Equiv.funUnique _ _) _ _ fun f => ?_
    rw [Fintype.prod_unique]
    refine congrArg (fun c => _ * value k (withLoops R K.toFramedLink c hdR)) ?_
    exact funext fun i => congrArg (fun j => (f j).rep) (Unique.eq_default i)
  rw [hsum, value_eq_of_isIsotopic (k := k) hR'T,
    ← sum_mul_value_encircling o hT hu hcT S hout hin hrow]
  exact Finset.sum_congr rfl fun U _ => by rw [hval U, mul_assoc]

/-- **The blow-down.** A circle of framing `ε = ±1` on the horizontal unit circle with the Kirby
colour, beside a graph that misses the wall of the cylinder over it, gives the Gauss sum of `ε`
times the value of the graph with `-ε` full twists. -/
theorem valueWithLoops_blowDown (R R' : ClosedGraph C) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (K : SpatialFramedLink) (hK : K.numComponents = 1)
    (hcirc : ∀ i, range (K.curve i) = horizontalUnitCircle) (hf : ∀ i, K.framingNumber i = ε)
    (hwall : Disjoint R.1.image twistWall)
    (hR' : EmbeddedRibbonGraph.IsCarriedBy (fullTwist (-ε)) R.1 R'.1) :
    valueWithLoops k R K.toFramedLink (fun s : SimpleClass C => s.rep)
        (fun _ s => qdim k s.rep) =
      circleFactor k C ε * value k R' := by
  classical
  obtain ⟨Φ, K', e, g, hcur, hfr, hW, hcomm, hcirc', hflat⟩ := exists_turned_circle K hK hcirc hf
  have hKimg : ∀ (L : SpatialFramedLink), (∀ i, range (L.curve i) = horizontalUnitCircle) →
      L.toFramedLink.image ⊆ twistWall := fun L hL x hx => by
    rw [L.toFramedLink_image_eq] at hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    rw [hL i] at hi
    exact ⟨hi.1, by rw [hi.2, abs_zero]; exact zero_le_one⟩
  have hd : Disjoint K.toFramedLink.image R.1.image := hwall.symm.mono_left (hKimg K hcirc)
  have hwall' : Disjoint (moved R Φ).1.image twistWall := by
    rw [image_moved]
    refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ hxW
    exact disjoint_left.1 hwall hx ((hW x).1 hxW)
  have hd' : Disjoint K'.toFramedLink.image (moved R Φ).1.image :=
    hwall'.symm.mono_left (hKimg K' hcirc')
  have hΦd : ∀ x : E3, MDifferentiableAt (𝓡 3) (𝓡 3) (Φ.toFun 1) x := fun x =>
    (((Φ.smooth_at 1).differentiable (by simp)) x).mdifferentiableAt
  have hclosed : IsClosed twistWall :=
    (isClosed_eq (f := fun p : E3 => p 0 ^ 2 + p 1 ^ 2) (by fun_prop) continuous_const).inter
      (isClosed_le (f := fun p : E3 => |p 2|) (by fun_prop) continuous_const)
  have htw : ∀ x ∉ twistWall, MDifferentiableAt (𝓡 3) (𝓡 3) (fullTwist (-ε)) x := fun x hx =>
    (((contDiffAt_fullTwist (-ε) hx).differentiableAt (by simp))).mdifferentiableAt
  have hcar : EmbeddedRibbonGraph.IsCarriedBy (fullTwist (-ε)) (moved R Φ).1 (moved R' Φ).1 := by
    refine EmbeddedRibbonGraph.IsCarriedBy.map_source (Φ.smooth_at 1).contMDiff (Φ.injective_at 1)
      (injective_mfderiv_end Φ) (fun x hx => htw _ fun hm => disjoint_left.1 hwall hx ((hW x).1 hm))
      ?_
    refine (hR'.comp_map (Φ.smooth_at 1).contMDiff (Φ.injective_at 1) (injective_mfderiv_end Φ)
      fun x hx => htw x (disjoint_left.1 hwall hx)).congr fun x hx => ?_
    exact Filter.Eventually.of_forall fun y => (hcomm (-ε) y).symm
  have hw : ((fun (_ : Fin K.numComponents) (s : SimpleClass C) => qdim k s.rep) ∘ e.symm :
      Fin K'.numComponents → SimpleClass C → k) = fun _ s => qdim k s.rep := rfl
  refine (valueWithLoops_of_motion K K' e Φ (fun i => ⟨.id, fun t => congrFun (hcur i) t, ?_⟩)
    (isCarriedBy_moved R Φ) hd hd' _ _).trans ?_
  · have h : (fun t => fderiv ℝ (Φ.toFun 1) (K.curve i t) (K.framing i t)) = K'.framing (e i) :=
      funext fun t => (hfr i t).symm
    rw [h]
    exact (K'.isFraming (e i)).homotopic_refl
  have hK' : K'.numComponents = 1 := by
    have h := Fintype.card_congr e
    simp only [Fintype.card_fin] at h
    omega
  obtain ⟨o, rfl⟩ : ∃ o : Bool, ε = bif o then 1 else -1 :=
    hε.elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩
  refine (valueWithLoops_blowDown_of_directed (k := k) o (moved R Φ) (moved R' Φ) K' hK' hcirc' g
      (fun θ hθ hn i => by cases o <;> exact hflat θ hθ hn i) hwall'
      (by cases o <;> exact hcar)).trans ?_
  rw [← value_eq_of_isIsotopic (k := k) (isIsotopic_moved R' Φ)]
  cases o <;> simp [circleFactor]

end Canon.RibbonValue

end
