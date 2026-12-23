/-
Components which a bordism creates, and births determined by them.
-/
import Canon.Lemmas.BordismPresentation.Generation.Handle.BeltTube
import Canon.Lemmas.BordismPresentation.Generation.Handle.Match
import Canon.Lemmas.BordismPresentation.Generation.Handle.ZeroBall
import Canon.Lemmas.BordismPresentation.Generation.Proofs.HandleEnds
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.HandleTrack
import Canon.Lemmas.BordismPresentation.Presentation.Rules.Translate
import Canon.Lemmas.Bordism.Category
import Canon.Lemmas.Bordism.Cospan
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.Bordism.Dagger
import Canon.Lemmas.Topology.RadialExtension

/-!
# Born components

A point of the outgoing surface is born in a morphism when its component in a bordism of the
class misses the incoming end.  In a birth the born points form one sphere and the others the
top of the cylinder, so a diffeomorphism of the outgoing surfaces of two births which carries born
points to born points makes the one a translate of the other.  A class of a diffeomorphism keeps
the components apart, as a bordism of the class retracts onto its incoming end.

## Main definitions

* `BordismPresentation.Surgery.IsBorn x y`: the point `y` is born in `x`.

## Main results

* `BordismPresentation.Surgery.isBorn_iff_of_comm`: translations carry born points to born points.
* `BordismPresentation.Surgery.exists_retraction_of_eq_ofDiffeo`: the retraction.
* `BordismPresentation.Handle.isBorn_mk_iff_mem_ball`: the born points of a birth.
* `BordismPresentation.Surgery.exists_isTranslate_zero_of_born`: births from the outgoing end.
-/

open scoped Manifold ContDiff unitInterval
open Set Function Metric CategoryTheory BordismB
open BordismPresentation.Handle

noncomputable section

namespace BordismPresentation.Surgery

variable {L M L' M' : ClosedOrientedManifold 2}

/-- The point `y` of the outgoing surface is born in `x`: in the bordisms of the class its
component misses the incoming end. -/
def IsBorn (x : L ⟶ M) (y : M.carrier) : Prop :=
  ∀ W : BordismB L M, x = Hom.mk W → ∀ z, W.inEnd z ∉ connectedComponent (W.outEnd y)

/-- Classes which commute with diffeomorphisms of the ends are joined by homeomorphisms which
respect the ends. -/
theorem exists_homeomorph_of_comm {W : BordismB L M} {W' : BordismB L' M'}
    {f : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L'.carrier} {hf : L.orientation.Preserves L'.orientation f}
    {g : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M'.carrier} {hg : M.orientation.Preserves M'.orientation g}
    (h : CategoryStruct.comp (X := L) (Y := M) (Z := M') (Hom.mk W) (Hom.ofDiffeo g hg) =
      CategoryStruct.comp (X := L) (Y := L') (Z := M') (Hom.ofDiffeo f hf) (Hom.mk W')) :
    ∃ ψ : W.carrier ≃ₜ W'.carrier, (∀ z, ψ (W.inEnd z) = W'.inEnd (f z)) ∧
      ∀ y, ψ (W.outEnd y) = W'.outEnd (g y) := by
  have h' : Hom.mk (W.relabelOut g hg) = Hom.mk (W'.relabelIn f hf) :=
    (Hom.mk_comp_ofDiffeo W g hg).symm.trans (h.trans (Hom.ofDiffeo_comp_mk W' f hf))
  obtain ⟨ψ, hin, hout⟩ := (Hom.mk_eq_mk_iff.1 h').exists_homeomorph
  refine ⟨ψ, hin, fun y => ?_⟩
  have e : ψ (W.outEnd (g.symm (g y))) = W'.outEnd (g y) := hout (g y)
  rwa [g.symm_apply_apply] at e

/-- A homeomorphism respects components. -/
theorem mem_connectedComponent_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {ψ : X → Y} (hψ : Continuous ψ) {a b : X} (h : a ∈ connectedComponent b) :
    ψ a ∈ connectedComponent (ψ b) :=
  hψ.image_connectedComponent_subset b ⟨a, h, rfl⟩

/-- Being born is read off any bordism of the class. -/
theorem isBorn_mk_iff (W : BordismB L M) (y : M.carrier) :
    IsBorn (Hom.mk W : L ⟶ M) y ↔ ∀ z, W.inEnd z ∉ connectedComponent (W.outEnd y) := by
  refine ⟨fun h => h W rfl, fun h W' e z hz => ?_⟩
  obtain ⟨ψ, hin, hout⟩ := (Hom.mk_eq_mk_iff.1 e.symm).exists_homeomorph
  have := mem_connectedComponent_image ψ.continuous hz
  rw [show ψ (W'.inEnd z) = W.inEnd z from hin z,
    show ψ (W'.outEnd y) = W.outEnd y from hout y] at this
  exact h z this

/-- **Translations carry born points to born points.** -/
theorem isBorn_iff_of_comm {x : L ⟶ M} {x' : L' ⟶ M'}
    {f : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L'.carrier} {hf : L.orientation.Preserves L'.orientation f}
    {g : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M'.carrier} {hg : M.orientation.Preserves M'.orientation g}
    (h : x ≫ Hom.ofDiffeo g hg = Hom.ofDiffeo f hf ≫ x') (y : M.carrier) :
    IsBorn x' (g y) ↔ IsBorn x y := by
  obtain ⟨W, rfl⟩ := Hom.exists_rep x
  obtain ⟨W', rfl⟩ := Hom.exists_rep x'
  obtain ⟨ψ, hin, hout⟩ := exists_homeomorph_of_comm h
  rw [isBorn_mk_iff, isBorn_mk_iff]
  refine ⟨fun hb z hz => hb (f z) ?_, fun hb z hz => hb (f.symm z) ?_⟩
  · have := mem_connectedComponent_image ψ.continuous hz
    rwa [hin, hout] at this
  · have := mem_connectedComponent_image ψ.symm.continuous hz
    rwa [show z = f (f.symm z) from (f.apply_symm_apply z).symm, ← hin, ← hout,
      ψ.symm_apply_apply, ψ.symm_apply_apply] at this

/-- **A class of a diffeomorphism retracts onto its incoming end**, each point staying in its
component, and the outgoing end is retracted by the inverse diffeomorphism. -/
theorem exists_retraction_of_eq_ofDiffeo {N : ClosedOrientedManifold 2} {W : BordismB L N}
    {χ : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N.carrier} {hχ : L.orientation.Preserves N.orientation χ}
    (e : (Hom.mk W : L ⟶ N) = Hom.ofDiffeo χ hχ) :
    ∃ Q : C(W.carrier, L.carrier), (∀ z, Q (W.inEnd z) = z) ∧
      (∀ n, Q (W.outEnd n) = χ.symm n) ∧ ∀ w, w ∈ connectedComponent (W.inEnd (Q w)) := by
  obtain ⟨ψ₀, hin₀, hout₀⟩ := (Quotient.exact e.symm :
    ((cylinder L).relabelOut χ hχ).Equiv W).exists_homeomorph
  obtain ⟨ψ, hin', hout'⟩ : ∃ ψ : (cylinder L).carrier ≃ₜ W.carrier,
      (∀ z, ψ ((cylinder L).inEnd z) = W.inEnd z) ∧
        ∀ n, ψ ((cylinder L).outEnd (χ.symm n)) = W.outEnd n := ⟨ψ₀, hin₀, hout₀⟩
  refine ⟨(cylinderProj L).comp ⟨ψ.symm, ψ.symm.continuous⟩, fun z => ?_, fun n => ?_, fun w => ?_⟩
  · show cylinderProj L (ψ.symm (W.inEnd z)) = z
    rw [← hin', ψ.symm_apply_apply]
    exact DFunLike.congr_fun (cylinderProj_comp_inEnd L) z
  · show cylinderProj L (ψ.symm (W.outEnd n)) = χ.symm n
    rw [← hout', ψ.symm_apply_apply]
    exact DFunLike.congr_fun (cylinderProj_comp_outEnd L) (χ.symm n)
  · obtain ⟨p, rfl⟩ : ∃ p, ψ p = w := ⟨ψ.symm w, ψ.apply_symm_apply w⟩
    show _ ∈ connectedComponent (W.inEnd (cylinderProj L (ψ.symm (ψ p))))
    rw [ψ.symm_apply_apply, ← hin', inEnd_cylinder_apply]
    obtain ⟨t, z⟩ := p
    refine mem_connectedComponent_image ψ.continuous ?_
    exact (isPreconnected_range (f := fun s : I => ((s, z) : Icc (0 : ℝ) 1 × L.carrier))
      (by fun_prop)).subset_connectedComponent ⟨_, rfl⟩ ⟨t, rfl⟩

end BordismPresentation.Surgery

namespace BordismPresentation.Handle

open Surgery

variable {L M : ClosedOrientedManifold 2} {W : BordismB L M} {c : L.carrier × I → W.carrier}
  {b : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → W.carrier}

/-- The born points of a birth are those of the boundary of its ball. -/
theorem isBorn_mk_iff_mem_ball (hc : IsEndCylinder W c) (hb : Continuous b)
    (hcb : IsCompl (range c) (range b)) (y : M.carrier) :
    IsBorn (Hom.mk W : L ⟶ M) y ↔ W.outEnd y ∈ range b := by
  rw [isBorn_mk_iff]
  refine ⟨fun h => ?_, fun h z hz => ?_⟩
  · rcases (hcb.sup_eq_top.ge (mem_univ (W.outEnd y)) : W.outEnd y ∈ range c ∪ range b) with
      ⟨⟨z, t⟩, e⟩ | hy
    · refine absurd ?_ (h z)
      rw [← hc.apply_zero, ← e]
      exact (isPreconnected_range (f := fun s : I => c (z, s))
        (hc.continuous.comp (by fun_prop))).subset_connectedComponent ⟨t, rfl⟩ ⟨0, rfl⟩
    · exact hy
  · exact disjoint_right.1 hcb.disjoint
      ((isClopen_range_ball hc hb hcb).connectedComponent_subset h hz)
      ⟨(z, 0), hc.apply_zero z⟩

/-- The top of the cylinder of a birth is the part of the outgoing surface which is not born. -/
theorem exists_topHomeomorph (hc : IsEndCylinder W c) (hb : Continuous b)
    (hcb : IsCompl (range c) (range b)) :
    ∃ e : L.carrier ≃ₜ {y // ¬IsBorn (Hom.mk W : L ⟶ M) y},
      ∀ z, W.outEnd (e z : M.carrier) = c (z, 1) := by
  have hB : ∀ p, c p ∉ range b := fun p => disjoint_left.1 hcb.disjoint ⟨p, rfl⟩
  choose T hT using fun z => exists_outEnd_eq_top hc (isCompact_range hb).isClosed
    hcb.sup_eq_top (hB (z, 1))
  have hTc : Continuous T := (W.outEnd.continuous.isClosedEmbedding
    (injective_outEnd W)).isEmbedding.continuous_iff.2
      ((hc.continuous.comp (by fun_prop : Continuous fun z : L.carrier => (z, (1 : I)))).congr
        fun z => (hT z).symm)
  have hnb : ∀ z, ¬IsBorn (Hom.mk W : L ⟶ M) (T z) := fun z h =>
    hB (z, 1) (hT z ▸ (isBorn_mk_iff_mem_ball hc hb hcb _).1 h)
  let T' : L.carrier → {y // ¬IsBorn (Hom.mk W : L ⟶ M) y} := fun z => ⟨T z, hnb z⟩
  have hinj : Injective T' := fun z z' e => congrArg Prod.fst
    (hc.injective ((hT z).symm.trans ((congrArg W.outEnd (congrArg Subtype.val e)).trans (hT z'))))
  have hsurj : Surjective T' := by
    rintro ⟨y, hy⟩
    rw [isBorn_mk_iff_mem_ball hc hb hcb] at hy
    obtain ⟨⟨z, t⟩, e⟩ :=
      (hcb.sup_eq_top.ge (mem_univ (W.outEnd y)) : W.outEnd y ∈ range c ∪ range b).resolve_right hy
    have h0 : t ≠ 0 := by
      rintro rfl
      exact disjoint_left.1 W.disjoint_range ⟨(Manifold.halfLineMk 0, z), rfl⟩
        ⟨(Manifold.halfLineMk 0, y), ((hc.apply_zero z).symm.trans e).symm⟩
    obtain rfl : t = 1 := by
      by_contra h1
      exact IsHandlePieces.not_isInteriorPoint_outEnd y (e ▸ hc.isInteriorPoint h0 h1)
    exact ⟨z, Subtype.ext (injective_outEnd W ((hT z).trans e))⟩
  exact ⟨(hTc.subtype_mk hnb).homeoOfEquivCompactToT2 (f := Equiv.ofBijective T' ⟨hinj, hsurj⟩),
    hT⟩

/-- The boundary sphere of the ball of a birth is the born part of the outgoing surface. -/
theorem exists_sphereHomeomorph (hc : IsEndCylinder W c) (hb : Continuous b) (hbi : Injective b)
    (hcb : IsCompl (range c) (range b)) :
    ∃ e : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ {y // IsBorn (Hom.mk W : L ⟶ M) y},
      ∀ v, W.outEnd (e v : M.carrier) = b ⟨v, sphere_subset_closedBall v.2⟩ := by
  have hin : ∀ v z, W.inEnd z ≠ b v := fun v z e =>
    disjoint_right.1 hcb.disjoint ⟨v, rfl⟩ ⟨(z, 0), (hc.apply_zero z).trans e⟩
  have hS : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      b ⟨v, sphere_subset_closedBall v.2⟩ ∈ range W.outEnd := fun v =>
    IsHandlePieces.mem_range_outEnd_of_isBoundaryPoint
      ((ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).2 fun h =>
        ((isInteriorPoint_ball_iff hc hb hbi hcb _).1 h).ne (mem_sphere_zero_iff_norm.1 v.2))
      (hin _)
  choose S hS using hS
  have hSc : Continuous S := (W.outEnd.continuous.isClosedEmbedding
    (injective_outEnd W)).isEmbedding.continuous_iff.2
      ((hb.comp (continuous_subtype_val.subtype_mk fun v => sphere_subset_closedBall v.2)).congr
        fun v => (hS v).symm)
  have hborn : ∀ v, IsBorn (Hom.mk W : L ⟶ M) (S v) := fun v =>
    (isBorn_mk_iff_mem_ball hc hb hcb _).2 ⟨_, (hS v).symm⟩
  let S' : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → {y // IsBorn (Hom.mk W : L ⟶ M) y} :=
    fun v => ⟨S v, hborn v⟩
  have hinj : Injective S' := fun v v' e => by
    have := hbi ((hS v).symm.trans ((congrArg W.outEnd (congrArg Subtype.val e)).trans (hS v')))
    exact Subtype.ext (congrArg (fun q : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 => q.1) this)
  have hsurj : Surjective S' := by
    rintro ⟨y, hy⟩
    obtain ⟨v, hv⟩ := (isBorn_mk_iff_mem_ball hc hb hcb _).1 hy
    have hn : ‖(v : EuclideanSpace ℝ (Fin 3))‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.1 v.2) (not_lt.1 fun h =>
        IsHandlePieces.not_isInteriorPoint_outEnd y
          (hv ▸ (isInteriorPoint_ball_iff hc hb hbi hcb v).2 h))
    refine ⟨⟨v, mem_sphere_zero_iff_norm.2 hn⟩, Subtype.ext (injective_outEnd W ?_)⟩
    exact (hS _).trans hv
  exact ⟨(hSc.subtype_mk hborn).homeoOfEquivCompactToT2 (f := Equiv.ofBijective S' ⟨hinj, hsurj⟩),
    hS⟩

end BordismPresentation.Handle

namespace BordismPresentation.Surgery

variable {L M L' M' : ClosedOrientedManifold 2}

/-- **Births from the outgoing end.**  A diffeomorphism of the outgoing surfaces of two births
which carries born points to born points makes them translates of each other. -/
theorem exists_isTranslate_zero_of_born {x : L ⟶ M} {x' : L' ⟶ M'} (hx : IsBirth x)
    (hx' : IsBirth x') (g : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M'.carrier)
    (hg : M.orientation.Preserves M'.orientation g) (hborn : ∀ y, IsBorn x' (g y) ↔ IsBorn x y) :
    ∃ f hf, (Piece.zero hx).IsTranslate f hf g hg (Piece.zero hx') := by
  obtain ⟨W, rfl, c, b, hc, hb, hbi, hcb⟩ := hx
  obtain ⟨W', rfl, c', b', hc', hb', hbi', hcb'⟩ := hx'
  obtain ⟨T, hT⟩ := exists_topHomeomorph hc hb hcb
  obtain ⟨T', hT'⟩ := exists_topHomeomorph hc' hb' hcb'
  obtain ⟨S, hS⟩ := exists_sphereHomeomorph hc hb hbi hcb
  obtain ⟨S', hS'⟩ := exists_sphereHomeomorph hc' hb' hbi' hcb'
  let φ : L.carrier ≃ₜ L'.carrier :=
    T.trans ((g.toHomeomorph.subtype fun y => not_congr (hborn y).symm).trans T'.symm)
  let τ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    S.trans ((g.toHomeomorph.subtype fun y => (hborn y).symm).trans S'.symm)
  have hφ : ∀ z, W'.outEnd (g (T z)) = c' (φ z, 1) := fun z => by
    rw [← hT']
    simp only [φ, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
    rfl
  have hτ : ∀ v, W'.outEnd (g (S v)) = b' ⟨τ v, sphere_subset_closedBall (τ v).2⟩ := fun v => by
    rw [← hS']
    simp only [τ, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
    rfl
  let r := Homeomorph.radialExtensionClosedBall τ
  have hr : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      r ⟨v, sphere_subset_closedBall v.2⟩ = ⟨τ v, sphere_subset_closedBall (τ v).2⟩ := fun v =>
    Subtype.ext (Homeomorph.radialExtension_of_mem_sphere τ v)
  -- the births correspond over the outgoing ends
  obtain ⟨ψ, hψc, hψb⟩ := exists_homeomorph_of_pieces hc.continuous hb
    (c' := fun p => c' (φ p.1, p.2)) (h' := b' ∘ r)
    (hc'.continuous.comp (φ.continuous.comp continuous_fst |>.prodMk continuous_snd))
    (hb'.comp r.continuous) hc.injective hbi
    (hc'.injective.comp (φ.injective.prodMap injective_id)) (hbi'.comp r.injective)
    hcb.sup_eq_top
    (by
      rw [r.surjective.range_comp,
        show (fun p : L.carrier × I => c' (φ p.1, p.2)) = c' ∘ Prod.map φ id from rfl,
        (φ.surjective.prodMap surjective_id).range_comp]
      exact hcb'.sup_eq_top)
    fun p q => iff_of_false (fun e => disjoint_left.1 hcb.disjoint ⟨p, rfl⟩ ⟨q, e.symm⟩)
      fun e => disjoint_left.1 hcb'.disjoint ⟨(φ p.1, p.2), rfl⟩ ⟨r q, e.symm⟩
  have hout : ∀ y, ψ (W.outEnd y) = W'.outEnd (g y) := fun y => by
    by_cases hy : IsBorn (Hom.mk W : L ⟶ M) y
    · obtain ⟨v, hv⟩ := S.surjective ⟨y, hy⟩
      obtain rfl : (S v : M.carrier) = y := congrArg Subtype.val hv
      rw [hτ, hS, hψb]
      exact congrArg b' (hr v)
    · obtain ⟨z, hz⟩ := T.surjective ⟨y, hy⟩
      obtain rfl : (T z : M.carrier) = y := congrArg Subtype.val hz
      rw [hφ, hT, hψc]
  have hmeet : ∀ w : W'.carrier, ∃ y, W'.outEnd y ∈ connectedComponent w := fun w => by
    rcases (hcb'.sup_eq_top.ge (mem_univ w) : w ∈ range c' ∪ range b') with ⟨⟨z, t⟩, rfl⟩ | ⟨v, rfl⟩
    · exact ⟨T' z, hT' z ▸ (isPreconnected_range (f := fun s : I => c' (z, s))
        (hc'.continuous.comp (by fun_prop))).subset_connectedComponent ⟨t, rfl⟩ ⟨1, rfl⟩⟩
    · have : PreconnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
        isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
      let n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
      exact ⟨S' n, hS' n ▸
        (isPreconnected_range hb').subset_connectedComponent ⟨v, rfl⟩ ⟨_, rfl⟩⟩
  -- smoothed, read backwards
  let W₁ := W.relabelOut g hg
  have hψ₁ : ∀ y, ψ.symm (W'.outEnd y) = W₁.outEnd y := fun y => by
    show ψ.symm (W'.outEnd y) = W.outEnd (g.symm y)
    rw [ψ.symm_apply_eq, hout, g.apply_symm_apply]
  obtain ⟨q, hq, hqe⟩ := exists_eq_comp_of_homeomorph (W := W'.reverse) (W' := W₁.reverse)
    ψ.symm hψ₁ hmeet
  obtain ⟨f, hf, rfl⟩ : ∃ f hf, q = Hom.ofDiffeo f hf := by
    obtain ⟨f, hf, rfl⟩ := hq
    exact ⟨f, hf, rfl⟩
  refine ⟨f.symm, preserves_symm f hf, ⟨?_, rfl, .none, .none⟩⟩
  have e : Hom.reverse (Hom.mk W₁.reverse : M' ⟶ L) =
      Hom.reverse (M := M') (N := L) (CategoryStruct.comp (X := M') (Y := L') (Z := L)
        (Hom.mk W'.reverse) (Hom.ofDiffeo f hf)) :=
    (congrArg Hom.reverse hqe :)
  rw [Hom.reverse_comp_eq, Hom.reverse_ofDiffeo, Hom.reverse_mk, Hom.reverse_mk,
    BordismB.reverse_reverse, BordismB.reverse_reverse] at e
  exact (Hom.mk_comp_ofDiffeo W g hg).trans e

end BordismPresentation.Surgery
