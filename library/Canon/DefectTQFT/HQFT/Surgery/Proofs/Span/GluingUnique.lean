/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Spanning.Avoid
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Span.ClosedInvariance
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Span.GluingUnique.Collars
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.ClosedValue

/-!
# Closed gluings of the same pieces have one scalar

Two fillings glued from one filling and one cobordism differ by a diffeomorphism that carries
graph to graph and by a homotopy of the map.  A closed filling and its image under a diffeomorphism
both split off an empty filling, so they have one scalar.

## Main results

* `ShortProofs.SurgeryHQFT.exists_graphImage_factor`: images factor through a bijective one.
* `ShortProofs.SurgeryHQFT.KeepsFillings.closedScalar_of_diffeomorph`: diffeomorphic fillings.
* `ShortProofs.SurgeryHQFT.KeepsFillings.closedScalar_glued_unique`: one scalar for all gluings.
-/

open Set Topology Function CategoryTheory TensorCat HQFT DefectTQFT FieldTheoryResults.SurgeryHQFT
  AlgebraicTopology
open scoped TensorProduct Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- **An image of a graph factors through a bijective one** along a map that matches the boxes and
the maps. -/
theorem exists_graphImage_factor {P Q' : Filling S φ} {Q : ExtendedFilling S φ}
    {j : P.bare.W → Q.toFilling.bare.W} {J : P.bare.W → Q'.bare.W}
    (F : P.GraphImage Q.toFilling j) (hF : Bijective F.index) (F' : P.GraphImage Q' J)
    (g : C(↥Q.toFilling.graph.supportᶜ, X))
    (hg : ∀ z, z.1 ∈ boxSet Q.toFilling.graph ∪
      (𝓡∂ (2 + 1)).boundary Q.toFilling.bare.W → g z = Q.toFilling.map z)
    {K : Q.toFilling.bare.W → Q'.bare.W} (hK : ∀ p ∈ boxSet P.graph, K (j p) = J p)
    (hmap : ∀ w h h', Q'.map ⟨K w, h'⟩ = g ⟨w, h⟩) :
    ∃ H : (withMap Q g hg).toFilling.GraphImage Q' K, range H.index = range F'.index := by
  let e := Equiv.ofBijective _ hF
  obtain ⟨idx, hinj, hidx, hrange⟩ : ∃ idx : Fin Q.toFilling.graph.coupons → Fin Q'.graph.coupons,
      Function.Injective idx ∧ (∀ c, idx (F.index c) = F'.index c) ∧ range idx = range F'.index :=
    ⟨F'.index ∘ e.symm, F'.index_injective.comp e.symm.injective,
      fun c => congrArg F'.index (e.symm_apply_apply c), e.symm.surjective.range_comp _⟩
  have hsize : ∀ c, Q.toFilling.graph.size c = Q'.graph.size (idx c) := fun c => by
    obtain ⟨d, rfl⟩ := hF.2 c
    exact (F.size_eq d).symm.trans ((F'.size_eq d).trans (congrArg Q'.graph.size (hidx d).symm))
  have harc : ∀ a : Q.toFilling.graph.Arc, ∃ b : P.graph.Arc,
      a = ⟨F.index b.1, Fin.cast (F.size_eq b.1) b.2⟩ ∧
      (⟨idx a.1, Fin.cast (hsize a.1) a.2⟩ : Q'.graph.Arc) =
        ⟨F'.index b.1, Fin.cast (F'.size_eq b.1) b.2⟩ := by
    rintro ⟨c, l⟩
    obtain ⟨d, rfl⟩ := hF.2 c
    exact ⟨⟨d, Fin.cast (F.size_eq d).symm l⟩, arc_ext rfl rfl, arc_ext (hidx d) rfl⟩
  refine ⟨{ index := idx
            index_injective := hinj
            size_eq := hsize
            perm_eq := fun a => ?_
            coupon_eq := fun c p hp => ?_
            arc_eq := fun a p hp => ?_
            map_eq := hmap
            arcTrack_eq := fun a s => ?_
            couponTrack_eq := fun c s => ?_
            colour_eq := fun a => ?_
            hom_eq := fun c => ?_ }, hrange⟩
  · obtain ⟨b, rfl, e⟩ := harc a
    rw [e, F'.perm_eq b]
    refine (arc_ext ?_ ?_).symm
    · rw [F.perm_eq b]; exact hidx _
    · show ((Q.toFilling.graph.perm _).2 : ℕ) = _
      rw [F.perm_eq b]; rfl
  · obtain ⟨d, rfl⟩ := hF.2 c
    show Q'.graph.coupon (idx (F.index d)) p = K (Q.toFilling.graph.coupon (F.index d) p)
    rw [hidx, F'.coupon_eq d p hp, F.coupon_eq d p hp, hK _ (coupon_mem_boxSet d hp)]
  · obtain ⟨b, rfl, e⟩ := harc a
    rw [e, F'.arc_eq b p hp, F.arc_eq b p hp, hK _ (arc_mem_boxSet b hp)]
  · obtain ⟨b, rfl, e⟩ := harc a
    refine Eq.trans ?_ ((F'.arcTrack_eq b s).trans (F.arcTrack_eq b s).symm)
    exact congrArg (fun d => (Q'.colouring.arcTrack d s : X)) e
  · obtain ⟨d, rfl⟩ := hF.2 c
    exact (congrArg (fun e => (Q'.colouring.couponTrack e s : X)) (hidx d)).trans
      ((F'.couponTrack_eq d s).trans (F.couponTrack_eq d s).symm)
  · obtain ⟨b, rfl, e⟩ := harc a
    exact (congrArg Q'.colouring.colour e).trans ((F'.colour_eq b).trans (F.colour_eq b).symm)
  · obtain ⟨d, rfl⟩ := hF.2 c
    show ∃ h h', Q'.colouring.hom (idx (F.index d)) =
      eqToHom h ≫ Q.toFilling.colouring.hom (F.index d) ≫ eqToHom h'
    obtain ⟨f, f', hf⟩ := F.hom_eq d
    obtain ⟨g, g', hg⟩ := F'.hom_eq d
    generalize idx (F.index d) = c', hidx d = hc
    subst hc
    refine ⟨g.trans f.symm, f'.symm.trans g', ?_⟩
    rw [hf, hg]
    simp

/-- A union of X-surfaces without points. -/
def emptySurfacesUnion {Y : Type*} [TopologicalSpace Y] {y : Y} (M N L : XManifold.{0} Y y 2)
    (hM : IsEmpty M.M) (hN : IsEmpty N.M) (hL : IsEmpty L.M) : M.DisjointUnion N L where
  i := fun m => isEmptyElim m
  j := fun m => isEmptyElim m
  isLocalDiffeomorph_i := fun m => isEmptyElim m
  isLocalDiffeomorph_j := fun m => isEmptyElim m
  injective_i := fun m => isEmptyElim m
  injective_j := fun m => isEmptyElim m
  isPreserving_i := fun m => isEmptyElim m
  isPreserving_j := fun m => isEmptyElim m
  isCompl_range := by
    rw [range_eq_empty, range_eq_empty, eq_empty_of_isEmpty (∅ : Set L.M)]
    exact ⟨disjoint_empty _, codisjoint_iff_le_sup.2 fun m _ => isEmptyElim m⟩
  basepoints := ext fun m => isEmptyElim m
  charMap_i := fun m => isEmptyElim m
  charMap_j := fun m => isEmptyElim m

variable {V H : ExtendedHQFT X x k}
  {Φ : ∀ P : ExtendedFilling S φ, V.space P.surface →ₗ[k] H.space P.surface}

/-- **A closed filling and its image under a diffeomorphism have one scalar.** -/
theorem KeepsFillings.closedScalar_of_diffeomorph (hK : KeepsFillings Φ)
    {Z Z' : ExtendedFilling S φ} (h : IsEmpty Z.surface.toXManifold.M)
    (h' : IsEmpty Z'.surface.toXManifold.M)
    (Ψ : Z.toFilling.bare.W ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ Z'.toFilling.bare.W)
    (hΨ : Z.toFilling.bare.orientation.IsPreserving Z'.toFilling.bare.orientation Ψ)
    (F : Z.toFilling.GraphImage Z'.toFilling Ψ) (hF : Surjective F.index)
    (hw : Z'.weight = Z.weight) :
    closedScalar Φ Z' h' = closedScalar Φ Z h := by
  let E : ExtendedFilling S φ :=
    ⟨unitFilling S φ, ⊥,
      haveI : IsEmpty (toClosedSurface (unitFilling S φ).surface).carrier :=
        inferInstanceAs (IsEmpty (unitFilling S φ).surface.M)
      BordismB.ClosedOrientedManifold.isLagrangian_of_isEmpty _ _, 0⟩
  have hE : IsEmpty E.surface.toXManifold.M := inferInstanceAs (IsEmpty (unitFilling S φ).surface.M)
  -- a closed filling and an image of it add the empty filling
  have key : ∀ (Z Z' : ExtendedFilling S φ) (h : IsEmpty Z.surface.toXManifold.M)
      (h' : IsEmpty Z'.surface.toXManifold.M)
      (Ψ : Z.toFilling.bare.W ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ Z'.toFilling.bare.W),
      Z.toFilling.bare.orientation.IsPreserving Z'.toFilling.bare.orientation Ψ →
      ∀ F : Z.toFilling.GraphImage Z'.toFilling Ψ, Surjective F.index → Z'.weight = Z.weight →
      closedScalar Φ Z' h' = closedScalar Φ Z h * closedScalar Φ E hE := by
    intro Z Z' h h' Ψ hΨ F hF hw
    have : IsEmpty Z.toFilling.bare.base₁.M := h
    have : IsEmpty Z'.toFilling.bare.base₁.M := h'
    have : IsEmpty E.toFilling.bare.base₁.M := hE
    have : IsEmpty Z.toFilling.bare.base₀.M := Z.toFilling.isEmpty₀
    have : IsEmpty Z'.toFilling.bare.base₀.M := Z'.toFilling.isEmpty₀
    have : IsEmpty E.toFilling.bare.base₀.M := E.toFilling.isEmpty₀
    have hEW : IsEmpty E.toFilling.bare.W := inferInstanceAs (IsEmpty (unitFilling S φ).bare.W)
    have hEc : IsEmpty (Fin E.toFilling.graph.coupons) := inferInstanceAs (IsEmpty (Fin 0))
    let D₀ : XCobordism.DisjointUnion Z.toFilling.bare E.toFilling.bare Z'.toFilling.bare :=
      { i := Ψ
        j := fun m => isEmptyElim m
        isLocalDiffeomorph_i := Ψ.isLocalDiffeomorph
        isLocalDiffeomorph_j := fun m => isEmptyElim m
        injective_i := Ψ.injective
        injective_j := fun m => isEmptyElim m
        isPreserving_i := hΨ
        isPreserving_j := fun m => isEmptyElim m
        isCompl_range := by
          rw [show range Ψ = univ from range_eq_univ.2 Ψ.surjective, range_eq_empty]
          exact isCompl_top_bot
        charMap_i := fun _ => Subsingleton.elim _ _
        charMap_j := fun _ => Subsingleton.elim _ _
        base₀ := emptySurfacesUnion _ _ _ Z.toFilling.isEmpty₀ E.toFilling.isEmpty₀
          Z'.toFilling.isEmpty₀
        base₁ := emptySurfacesUnion _ _ _ h hE h'
        incl₀_i := fun m => isEmptyElim m
        incl₀_j := fun m => isEmptyElim m
        incl₁_i := fun m => isEmptyElim m
        incl₁_j := fun m => isEmptyElim m }
    have : IsEmpty (toClosedSurface Z'.surface.toXManifold).carrier := h'
    have : Subsingleton (singularCohomologyB ℝ Z'.surface.toXManifold.M ℝ 1) :=
      subsingleton_singularCohomology_of_subsingleton ℝ Z'.surface.toXManifold.M ℝ one_ne_zero
    let D₁ : Z.surface.DisjointUnion E.surface Z'.surface :=
      ⟨emptySurfacesUnion _ _ _ h hE h', Subsingleton.elim _ _⟩
    let FE : E.toFilling.GraphImage Z'.toFilling D₀.j :=
      { index := fun c => isEmptyElim c
        index_injective := fun c => isEmptyElim c
        size_eq := fun c => isEmptyElim c
        perm_eq := fun a => isEmptyElim a.1
        coupon_eq := fun c => isEmptyElim c
        arc_eq := fun a => isEmptyElim a.1
        map_eq := fun m => isEmptyElim m
        arcTrack_eq := fun a => isEmptyElim a.1
        couponTrack_eq := fun c => isEmptyElim c
        colour_eq := fun a => isEmptyElim a.1
        hom_eq := fun c => isEmptyElim c }
    refine hK.closedScalar_union D₀ D₁ F FE (fun m => isEmptyElim m) (fun m => isEmptyElim m) ?_
      (hw.trans (add_zero _).symm) h hE h'
    rw [hF.range_eq, range_eq_empty]
    exact isCompl_top_bot
  let FI : Z.toFilling.GraphImage Z.toFilling
      (Diffeomorph.refl (𝓡∂ (2 + 1)) Z.toFilling.bare.W ∞) :=
    { index := id
      index_injective := injective_id
      size_eq := fun _ => rfl
      perm_eq := fun _ => rfl
      coupon_eq := fun _ _ _ => rfl
      arc_eq := fun _ _ _ => rfl
      map_eq := fun _ _ _ => rfl
      arcTrack_eq := fun _ _ => rfl
      couponTrack_eq := fun _ _ => rfl
      colour_eq := fun _ => rfl
      hom_eq := fun _ => ⟨rfl, rfl, by simp⟩ }
  exact (key Z Z' h h' Ψ hΨ F hF hw).trans
    (key Z Z h h _ Z.toFilling.bare.orientation.isPreserving_id FI surjective_id rfl).symm

/-- **Closed gluings of the same pieces have one scalar**, if scalars do not change under
homotopies of the map. -/
theorem KeepsFillings.closedScalar_glued_unique (hK : KeepsFillings Φ)
    (hinv : ∀ (Z : ExtendedFilling S φ) (g : C(↥Z.toFilling.graph.supportᶜ, X))
      (h : ∀ z, z.1 ∈ boxSet Z.toFilling.graph ∪
        (𝓡∂ (2 + 1)).boundary Z.toFilling.bare.W → g z = Z.toFilling.map z),
      Z.toFilling.map.HomotopicRel g
        {z | z.1 ∈ boxSet Z.toFilling.graph ∪ (𝓡∂ (2 + 1)).boundary Z.toFilling.bare.W} →
      ∀ hZ : IsEmpty Z.surface.toXManifold.M,
        closedScalar Φ (withMap Z g h) hZ = closedScalar Φ Z hZ)
    (W : WeightedXCobordism X x) (P : ExtendedFilling S φ) (f : P.surface.Iso W.base₀)
    (Z Z' : ExtendedFilling S φ) (a : W.base₁.Iso Z.surface) (a' : W.base₁.Iso Z'.surface)
    (h : IsEmpty Z.surface.toXManifold.M) (h' : IsEmpty Z'.surface.toXManifold.M)
    (hg : IsGlued P W f Z a) (hg' : IsGlued P W f Z' a') :
    closedScalar Φ Z h = closedScalar Φ Z' h' := by
  obtain ⟨g, F, -, hF, hmap, -, -, β, hβ, hw⟩ := hg
  obtain ⟨g', F', -, hF', hmap', -, -, β', hβ', hw'⟩ := hg'
  obtain rfl : β' = β := BordismB.ClosedOrientedManifold.IsCupPairing.eq
    (M := toClosedSurface P.bare.toXCobordism.xBase₁) (k := 1) hβ' hβ
  obtain ⟨Ψ, F₀, F₁, hΨ, h₀0, h₁0, hΨ₀, hΨ₁, h₀rel, h₁rel, h₀off⟩ :=
    exists_diffeomorph_gluings g g' (isCompact_boxSet P.toFilling.graph).isClosed
      (boxSet_subset_interior P.toFilling.graph)
  have hoff : ∀ t, ∀ p ∈ P.toFilling.graph.supportᶜ, F₀ (t, p) ∈ P.toFilling.graph.supportᶜ :=
    fun t p hp => by
      by_cases hb : p ∈ boxSet P.toFilling.graph
      · rwa [h₀rel t p (Or.inl hb)]
      · exact fun hs => h₀off t p hb (support_subset_boxSet hs)
  let sub : C(↥P.toFilling.graph.supportᶜ, P.toFilling.bare.W) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  let off : C(I × ↥P.toFilling.graph.supportᶜ, ↥P.toFilling.graph.supportᶜ) :=
    ⟨fun z => ⟨F₀ (z.1, z.2.1), hoff z.1 z.2.1 z.2.2⟩, (F₀.continuous.comp
      (continuous_fst.prodMk (sub.continuous.comp continuous_snd))).subtype_mk _⟩
  let gP : C(↥P.toFilling.graph.supportᶜ, X) := P.toFilling.map.comp
    (off.comp ⟨fun p => ((1 : I), p), continuous_const.prodMk continuous_id⟩)
  let gW : C(W.toXCobordism.W, X) := W.toXCobordism.charMap.comp
    (F₁.comp ⟨fun p => ((1 : I), p), continuous_const.prodMk continuous_id⟩)
  have HP : P.toFilling.map.HomotopicRel gP
      {z | z.1 ∈ boxSet P.toFilling.graph ∪ (𝓡∂ (2 + 1)).boundary P.toFilling.bare.W} :=
    ⟨{ toFun := P.toFilling.map.comp off
       continuous_toFun := (P.toFilling.map.comp off).continuous
       map_zero_left := fun p => congrArg P.toFilling.map (Subtype.ext (h₀0 p.1))
       map_one_left := fun _ => rfl
       prop' := fun t p hp => congrArg P.toFilling.map (Subtype.ext (h₀rel t p.1 hp)) }⟩
  have HW : W.toXCobordism.charMap.HomotopicRel gW
      ((𝓡∂ (2 + 1)).boundary W.toXCobordism.W) :=
    ⟨{ toFun := W.toXCobordism.charMap.comp F₁
       continuous_toFun := (W.toXCobordism.charMap.comp F₁).continuous
       map_zero_left := fun p => congrArg W.toXCobordism.charMap (h₁0 p)
       map_one_left := fun _ => rfl
       prop' := fun t p hp => congrArg W.toXCobordism.charMap (h₁rel t p hp) }⟩
  obtain ⟨gZ, hgZ, HZ, hZ₀, hZ₁⟩ := exists_pastedMap P gP g F hF hmap HP gW HW
  have hK' : ∀ p ∈ boxSet P.toFilling.graph, Ψ (g.j₀ p) = g'.j₀ p := fun p hp =>
    (hΨ₀ p).trans (congrArg g'.j₀ (h₀rel 1 p (Or.inl hp)))
  have hmapΨ : ∀ w hw hw', Z'.toFilling.map ⟨Ψ w, hw'⟩ = gZ ⟨w, hw⟩ := fun w hw hw' => by
    rcases (g.range_union.symm ▸ mem_univ w : w ∈ range g.j₀ ∪ range g.j₁) with
      ⟨p, rfl⟩ | ⟨q, rfl⟩
    · have hp : p ∈ P.toFilling.graph.supportᶜ := notMem_support_of_graphImage F hw
      have h₁ : g'.j₀ (F₀ (1, p)) ∈ Z'.toFilling.graph.supportᶜ := hΨ₀ p ▸ hw'
      exact ((congrArg Z'.toFilling.map (Subtype.ext (hΨ₀ p) :
        (⟨_, hw'⟩ : ↥Z'.toFilling.graph.supportᶜ) = ⟨_, h₁⟩)).trans
          (F'.map_eq _ (hoff 1 p hp) h₁)).trans (hZ₀ p hp hw).symm
    · have h₁ : g'.j₁ (F₁ (1, q)) ∈ Z'.toFilling.graph.supportᶜ := hΨ₁ q ▸ hw'
      exact ((congrArg Z'.toFilling.map (Subtype.ext (hΨ₁ q) :
        (⟨_, hw'⟩ : ↥Z'.toFilling.graph.supportᶜ) = ⟨_, h₁⟩)).trans (hmap' _ h₁)).trans
          (hZ₁ q hw).symm
  obtain ⟨F'', hF''⟩ := exists_graphImage_factor (K := Ψ) F hF F' gZ hgZ hK' hmapΨ
  exact (hinv Z gZ hgZ HZ h).symm.trans (hK.closedScalar_of_diffeomorph
    (Z := withMap Z gZ hgZ) (Z' := Z') h h' Ψ hΨ F''
    (range_eq_univ.1 (hF''.trans hF'.2.range_eq)) (hw'.trans hw.symm)).symm

end ShortProofs.SurgeryHQFT

end
