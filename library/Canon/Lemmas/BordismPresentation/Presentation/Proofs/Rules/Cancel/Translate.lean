/-
A birth followed by a handle of index one which cancels it, up to translation.
-/
import Canon.Lemmas.Bordism.FundamentalCycleGluing
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.PieceValue.Feet
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Cancel.Born
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Extension
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Natural.Translation
import Mathlib.Topology.Separation.Connected

/-!
# A birth and the handle which cancels it

When a birth followed by a handle of index one is the class of a diffeomorphism, exactly one
foot of the handle is born: otherwise the new component would survive apart from the incoming
end, onto which the composite retracts.  The other foot lies over the component which the
diffeomorphism carries to that of the belt.  So two such pairs are translates with one middle
diffeomorphism as soon as those components correspond; reversed, so are two pairs of a handle of
index two and the death which cancels it.

## Main results

* `BordismPresentation.Surgery.exists_born_foot`: exactly one foot is born.
* `BordismPresentation.Surgery.exists_isTranslate_birth_pair`,
  `exists_isTranslate_death_pair`: the translations.
-/

open scoped Manifold ContDiff unitInterval Topology
open Set Function Metric Topology CategoryTheory BordismB
open BordismPresentation.Handle

noncomputable section

namespace BordismPresentation.Surgery

variable {L M N L₀ M₀ N₀ : ClosedOrientedManifold 2}

/-- The born points of a birth form one component. -/
theorem IsBirth.isBorn_iff_mem_connectedComponent {x : L ⟶ M} (hx : IsBirth x) {y₀ : M.carrier}
    (h₀ : IsBorn x y₀) (y : M.carrier) : IsBorn x y ↔ y ∈ connectedComponent y₀ := by
  obtain ⟨W, rfl, c, b, hc, hb, hbi, hcb⟩ := hx
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨S, -⟩ := exists_sphereHomeomorph hc hb hbi hcb
    have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      isPreconnected_iff_preconnectedSpace.1 (isPathConnected_sphere
        (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0
          zero_le_one).isConnected.isPreconnected
    refine (isPreconnected_range (f := fun v => (S v : M.carrier))
      (continuous_subtype_val.comp S.continuous)).subset_connectedComponent ?_ ?_
    · exact ⟨S.symm ⟨y₀, h₀⟩, congrArg Subtype.val (S.apply_symm_apply _)⟩
    · exact ⟨S.symm ⟨y, h⟩, congrArg Subtype.val (S.apply_symm_apply _)⟩
  · have hS : {y : M.carrier | IsBorn (Hom.mk W : L ⟶ M) y} = W.outEnd ⁻¹' range b :=
      Set.ext fun y => isBorn_mk_iff_mem_ball hc hb hcb y
    have hcl : IsClopen {y : M.carrier | IsBorn (Hom.mk W : L ⟶ M) y} :=
      hS ▸ (isClopen_range_ball hc hb hcb).preimage W.outEnd.continuous
    exact hcl.connectedComponent_subset h₀ h

/-- Two points of the outgoing surface of a birth over one component of the incoming one lie in
one component. -/
theorem mem_connectedComponent_of_track {W : BordismB L M} (hW : IsZeroHandle W)
    {y y' : M.carrier} {z z' : L.carrier}
    (hy : W.inEnd z ∈ connectedComponent (W.outEnd y))
    (hy' : W.inEnd z' ∈ connectedComponent (W.outEnd y')) (hz : z' ∈ connectedComponent z) :
    y' ∈ connectedComponent y := by
  obtain ⟨c, b, hc, hb, hbi, hcb⟩ := hW
  obtain ⟨T, hT⟩ := exists_topHomeomorph hc hb hcb
  have hclc : IsClopen (range c) := by
    rw [hcb.eq_compl]
    exact (isClopen_range_ball hc hb hcb).compl
  have key : ∀ {u : M.carrier} {w : L.carrier}, W.inEnd w ∈ connectedComponent (W.outEnd u) →
      ∃ s, (T s : M.carrier) = u ∧ w ∈ connectedComponent s := fun {u w} h => by
    obtain ⟨s, hs⟩ := T.surjective ⟨u, fun hb' => (isBorn_mk_iff W u).1 hb' w h⟩
    have hu : (T s : M.carrier) = u := congrArg Subtype.val hs
    refine ⟨s, hu, ?_⟩
    rw [← hu, hT] at h
    have hpre : IsPreconnected (c ⁻¹' connectedComponent (c (s, 1))) :=
      isPreconnected_connectedComponent.preimage_of_isClosedMap hc.injective
        (hc.continuous.isClosedEmbedding hc.injective).isClosedMap
        (hclc.connectedComponent_subset (mem_range_self _))
    exact (hpre.image Prod.fst continuous_fst.continuousOn).subset_connectedComponent
      ⟨(s, 1), mem_connectedComponent, rfl⟩ ⟨(w, 0), by rwa [mem_preimage, hc.apply_zero], rfl⟩
  obtain ⟨s, rfl, hs⟩ := key hy
  obtain ⟨s', rfl, hs'⟩ := key hy'
  have hss : s' ∈ connectedComponent s := by
    rw [connectedComponent_eq hs, connectedComponent_eq hz, ← connectedComponent_eq hs']
    exact mem_connectedComponent
  exact (continuous_subtype_val.comp T.continuous).image_connectedComponent_subset s
    ⟨s', hss, rfl⟩

/-- **Exactly one foot is born**, when a birth and a handle of index one make the class of a
diffeomorphism `χ`; the other lies over the component which `χ` carries to that of the belt. -/
theorem exists_born_foot {W₁ : BordismB L M} (hW₁ : IsZeroHandle W₁) {W₂ : BordismB M N}
    {d : Bool → EuclideanSpace ℝ (Fin 2) → M.carrier} {γ : C(Circle, N.carrier)}
    (hW₂ : IsBeltAt W₂ d γ) {χ : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N.carrier}
    {hχ : L.orientation.Preserves N.orientation χ}
    (h : CategoryStruct.comp (X := L) (Y := M) (Z := N) (Hom.mk W₁) (Hom.mk W₂) =
      Hom.ofDiffeo χ hχ) :
    ∃ (d' : Bool → EuclideanSpace ℝ (Fin 2) → M.carrier) (z : L.carrier),
      IsBeltAt W₂ d' γ ∧ IsBorn (Hom.mk W₁ : L ⟶ M) (d' false 0) ∧
      W₁.inEnd z ∈ connectedComponent (W₁.outEnd (d' true 0)) ∧
      z ∈ connectedComponent (χ.symm (γ 1)) := by
  obtain ⟨c, b, hc, hb, hbi, hcb⟩ := id hW₁
  let X := glue W₁ W₂
  have hX := isGluing_glue W₁ W₂
  obtain ⟨Q, hQin, hQout, hQ⟩ := exists_retraction_of_eq_ofDiffeo (W := X)
    ((Hom.mk_comp_mk W₁ W₂).symm.trans h)
  let j₁ : C(W₁.carrier, X.carrier) := ⟨_, hX.continuous_left⟩
  let j₂ : C(W₂.carrier, X.carrier) := ⟨_, hX.continuous_right⟩
  have hone : ¬(IsBorn (Hom.mk W₁ : L ⟶ M) (d false 0) ↔
      IsBorn (Hom.mk W₁ : L ⟶ M) (d true 0)) := fun hboth => by
    have hB : IsClopen (range b) := isClopen_range_ball hc hb hcb
    obtain ⟨K, hK, hKS⟩ := Surgery.IsBeltAt.exists_isClopen_inEnd_mem_iff hW₂
      (hB.preimage W₁.outEnd.continuous)
      (by rw [mem_preimage, mem_preimage, ← isBorn_mk_iff_mem_ball hc hb hcb,
        ← isBorn_mk_iff_mem_ball hc hb hcb]; exact hboth)
    classical
    let U₁ : C(W₁.carrier, Bool) :=
      ⟨(range b).boolIndicator, (continuous_boolIndicator_iff_isClopen _).2 hB⟩
    let U₂ : C(W₂.carrier, Bool) :=
      ⟨K.boolIndicator, (continuous_boolIndicator_iff_isClopen _).2 hK⟩
    obtain ⟨U, hU₁, -⟩ := exists_glue_map hX U₁ U₂ (ContinuousMap.ext fun y =>
      Bool.eq_iff_iff.2 ((mem_iff_boolIndicator _ _).symm.trans
        ((hKS y).symm.trans (mem_iff_boolIndicator _ _))))
    let n : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
    have hsub := (isPreconnected_connectedComponent.image U U.continuous.continuousOn).subsingleton
      ⟨j₁ (b n), hQ _, rfl⟩ ⟨X.inEnd (Q (j₁ (b n))), mem_connectedComponent, rfl⟩
    rw [← DFunLike.congr_fun hX.comp_inEnd_eq] at hsub
    have hsub' : U₁ (b n) = U₁ (W₁.inEnd (Q (j₁ (b n)))) :=
      (hU₁ (b n)).symm.trans (hsub.trans (hU₁ _))
    have ht : U₁ (b n) = true := (mem_iff_boolIndicator _ _).1 (mem_range_self n)
    have hf : ∀ z, U₁ (W₁.inEnd z) = false := fun z =>
      (notMem_iff_boolIndicator _ _).1 fun hz =>
        disjoint_left.1 hcb.disjoint ⟨(z, 0), hc.apply_zero z⟩ hz
    exact Bool.false_ne_true ((hf _).symm.trans (hsub'.symm.trans ht))
  obtain ⟨d', hd', hborn, hnot⟩ : ∃ d', IsBeltAt W₂ d' γ ∧
      IsBorn (Hom.mk W₁ : L ⟶ M) (d' false 0) ∧
        ¬IsBorn (Hom.mk W₁ : L ⟶ M) (d' true 0) := by
    by_cases hf : IsBorn (Hom.mk W₁ : L ⟶ M) (d false 0)
    · exact ⟨d, hW₂, hf, fun ht => hone (iff_of_true hf ht)⟩
    · exact ⟨_, hW₂.swap, not_not.1 fun ht => hone (iff_of_false hf ht), hf⟩
  obtain ⟨z, hz⟩ := not_forall_not.1 fun hall => hnot ((isBorn_mk_iff W₁ _).2 hall)
  refine ⟨d', z, hd', hborn, hz, ?_⟩
  -- carried into the composite and retracted
  have h1 := j₁.continuous.image_connectedComponent_subset _ ⟨_, hz, rfl⟩
  have h2 := j₂.continuous.image_connectedComponent_subset _
    ⟨_, Surgery.IsBeltAt.inEnd_foot_mem_connectedComponent hd' true 1, rfl⟩
  have e₁ : j₁ (W₁.inEnd z) = X.inEnd z := DFunLike.congr_fun hX.comp_inEnd_eq z
  have e₂ : j₁ (W₁.outEnd (d' true 0)) = j₂ (W₂.inEnd (d' true 0)) :=
    DFunLike.congr_fun hX.comp_outEnd_eq_comp_inEnd _
  have e₃ : j₂ (W₂.outEnd (γ 1)) = X.outEnd (γ 1) := DFunLike.congr_fun hX.comp_outEnd_eq _
  rw [e₁, e₂] at h1
  rw [e₃] at h2
  rw [← connectedComponent_eq h2] at h1
  have h3 := Q.continuous.image_connectedComponent_subset _ ⟨_, h1, rfl⟩
  rwa [hQin, hQout] at h3

/-- **Two cancelling pairs of a birth and a handle of index one are translates** with one middle
diffeomorphism, if `f` carries the component of the one belt, pulled back to the incoming surface,
to that of the other. -/
theorem exists_isTranslate_birth_pair {x : L ⟶ M} {y : M ⟶ N} {x₀ : L₀ ⟶ M₀} {y₀ : M₀ ⟶ N₀}
    (hx : IsBirth x) (hx₀ : IsBirth x₀) {γ : C(Circle, N.carrier)} {γ₀ : C(Circle, N₀.carrier)}
    (hy : IsBelt y γ) (hy₀ : IsBelt y₀ γ₀) {χ : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N.carrier}
    {hχ : L.orientation.Preserves N.orientation χ} (hxy : x ≫ y = Hom.ofDiffeo χ hχ)
    {χ₀ : L₀.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N₀.carrier}
    {hχ₀ : L₀.orientation.Preserves N₀.orientation χ₀} (hxy₀ : x₀ ≫ y₀ = Hom.ofDiffeo χ₀ hχ₀)
    (f : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L₀.carrier) (hf : L.orientation.Preserves L₀.orientation f)
    (hcomp : χ₀.symm (γ₀ 1) ∈ connectedComponent (f (χ.symm (γ 1)))) :
    ∃ a ha g hg b hb, (Piece.zero hx).IsTranslate a ha g hg (Piece.zero hx₀) ∧
      (Piece.one γ hy).IsTranslate g hg b hb (Piece.one γ₀ hy₀) := by
  obtain ⟨g₁, hg₁, htr⟩ := exists_isTranslate_zero hx hx₀ f hf
  have hbg := isBorn_iff_of_comm htr.comm
  obtain ⟨W₁, rfl, hW₁⟩ := id hx
  obtain ⟨V₁, rfl, hV₁⟩ := id hx₀
  obtain ⟨W₂, d, rfl, hW₂⟩ := exists_isBeltAt hy
  obtain ⟨V₂, d₀, rfl, hV₂⟩ := exists_isBeltAt hy₀
  obtain ⟨d, z, hW, hdb, hdz, hz⟩ := exists_born_foot hW₁ hW₂ hxy
  obtain ⟨d₀, z₀, hV, hdb₀, hdz₀, hz₀⟩ := exists_born_foot hV₁ hV₂ hxy₀
  obtain ⟨ψ, hin, hout⟩ := exists_homeomorph_of_comm htr.comm
  have hfeet : ∀ i, d₀ i 0 ∈ connectedComponent (g₁ (d i 0)) := by
    refine Bool.forall_bool.2 ⟨(hx₀.isBorn_iff_mem_connectedComponent ((hbg _).2 hdb) _).1 hdb₀,
      mem_connectedComponent_of_track hV₁ (z := f z) (z' := z₀) ?_ hdz₀ ?_⟩
    · rw [← hin, ← hout]
      exact mem_connectedComponent_image ψ.continuous hdz
    · have hz' := mem_connectedComponent_image f.continuous hz
      rw [← connectedComponent_eq hz', connectedComponent_eq hcomp]
      exact hz₀
  obtain ⟨g, hg, b, hb, h₂, hd⟩ :=
    exists_isTranslate_one_centres hy hy₀ rfl hW rfl hV g₁ hg₁ hfeet
  obtain ⟨a, ha, h₁⟩ := exists_isTranslate_zero_of_born hx hx₀ g hg fun w => by
    rw [hx.isBorn_iff_mem_connectedComponent hdb, hx₀.isBorn_iff_mem_connectedComponent hdb₀,
      ← hd false]
    exact apply_mem_connectedComponent g.toHomeomorph
  exact ⟨a, ha, g, hg, b, hb, h₁, h₂⟩

/-- **Two cancelling pairs of a handle of index two and a death are translates** with one middle
diffeomorphism, under the same condition on the outgoing surfaces. -/
theorem exists_isTranslate_death_pair {x : L ⟶ M} {y : M ⟶ N} {x₀ : L₀ ⟶ M₀} {y₀ : M₀ ⟶ N₀}
    {γ : C(Circle, L.carrier)} {γ₀ : C(Circle, L₀.carrier)}
    (hx : IsBelt (Hom.reverse x : M ⟶ L) γ) (hx₀ : IsBelt (Hom.reverse x₀ : M₀ ⟶ L₀) γ₀)
    (hy : IsBirth (Hom.reverse y : N ⟶ M)) (hy₀ : IsBirth (Hom.reverse y₀ : N₀ ⟶ M₀))
    {χ : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N.carrier}
    {hχ : L.orientation.Preserves N.orientation χ} (hxy : x ≫ y = Hom.ofDiffeo χ hχ)
    {χ₀ : L₀.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N₀.carrier}
    {hχ₀ : L₀.orientation.Preserves N₀.orientation χ₀} (hxy₀ : x₀ ≫ y₀ = Hom.ofDiffeo χ₀ hχ₀)
    (h : N.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N₀.carrier) (hh : N.orientation.Preserves N₀.orientation h)
    (hcomp : χ₀ (γ₀ 1) ∈ connectedComponent (h (χ (γ 1)))) :
    ∃ a ha g hg b hb, (Piece.two γ hx).IsTranslate a ha g hg (Piece.two γ₀ hx₀) ∧
      (Piece.three hy).IsTranslate g hg b hb (Piece.three hy₀) := by
  have hrev : ∀ {A B C : ClosedOrientedManifold 2} {u : A ⟶ B} {v : B ⟶ C}
      {ζ : A.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ C.carrier} {hζ : A.orientation.Preserves C.orientation ζ},
      u ≫ v = Hom.ofDiffeo ζ hζ →
      CategoryStruct.comp (X := C) (Y := B) (Z := A) (Hom.reverse v) (Hom.reverse u) =
        Hom.ofDiffeo ζ.symm (preserves_symm ζ hζ) := fun {A B C u v ζ hζ} e => by
    have e' := congrArg (fun w : A ⟶ C => (Hom.reverse w : C ⟶ A)) e
    simp only [Hom.reverse_comp_eq, Hom.reverse_ofDiffeo] at e'
    exact e'
  obtain ⟨b, hb, g, hg, a, ha, h₁, h₂⟩ :=
    exists_isTranslate_birth_pair hy hy₀ hx hx₀ (hrev hxy) (hrev hxy₀) h hh hcomp
  exact ⟨a, ha, g, hg, b, hb, Piece.IsTranslate.isTranslate_reverse.2 h₂,
    ⟨comm_of_reverse h₁.comm, rfl, .none, .none⟩⟩

end BordismPresentation.Surgery
