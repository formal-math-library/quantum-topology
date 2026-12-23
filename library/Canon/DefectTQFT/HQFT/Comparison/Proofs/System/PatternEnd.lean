/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.HeightAttach
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.FillingGlued
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.TriangulatedEnds
import Canon.DefectTQFT.Orbifold.Proofs.Family.States
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.Collar
import Canon.Lemmas.Triangulation.OrientationCycle

/-!
# A closed pattern at the incoming end of a bordism bounds a glued system

Every closed pattern on the incoming end of a bordism and every triangulation of class `C¹` of
the outgoing end, read backwards, are the free faces of a glued oriented system of the bordism.
The pieces of the pattern are a flag pattern, whose flags become a triangulation of class `C¹`
after a motion; that extends over the bordism, the cylinder of the flags and the collar of the
pattern are put on it, and their signs are changed on whole components of the end to fit.

Route: the end is not assumed triangulated smoothly; `FlagComplex.exists_orderedTriangulation`
smooths the flags and `DefectTQFT.exists_bordismTriangulation` extends them.

## Main definitions

* `FieldTheoryResults.RimSystem.flipSystem`: a system with signs changed on a clopen set.

## Main results

* `FieldTheoryResults.Orbifold.FlagComplex.VertexNumbering.sign_adj`: neighbouring flags have opposite
  signs in the orientation.
* `FieldTheoryResults.RimSystem.exists_system_of_closedPattern`: the system.
-/

open Set Function Topology
open DefectTQFT DefectTQFT.TetraSystem
open Relation (EqvGen)
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FieldTheoryResults.Orbifold.FlagComplex

variable {S : BordismB.ClosedOrientedManifold 2} {F : Type} {K : FlagComplex S.carrier F}

/-- **Neighbouring flags have opposite signs.** -/
theorem VertexNumbering.sign_adj [Finite F] (N : K.VertexNumbering) (hK : K.HasSmoothTriangles)
    (c₀ : Fin 3) (f : F) : (N.orderedTriangulation hK).sign (N.flagSimplex (K.adj c₀ f)) =
      -(N.orderedTriangulation hK).sign (N.flagSimplex f) := by
  classical
  cases nonempty_fintype F
  let sg : N.triangulation.Simplex (1 + 1) → ℤˣ := (N.orderedTriangulation hK).sign
  show sg (N.flagSimplex (K.adj c₀ f)) = -sg (N.flagSimplex f)
  set t : N.triangulation.Simplex 1 := (N.flagSimplex f).face c₀.rev
  have hz : AlgebraicTopology.singularChainBoundary S.carrier (1 + 1)
      (N.triangulation.signedChain sg) = 0 :=
    (N.orderedTriangulation hK).isFundamentalCycle.boundary_eq_zero
  rw [TriangulationB.singularChainBoundary_signedChain] at hz
  have h₀ := DFunLike.congr_fun hz t.toSSet
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single t (fun t' _ ht => Finsupp.single_eq_of_ne ?_)
    (fun h => absurd (Finset.mem_univ t) h), Finsupp.single_eq_same, Finsupp.zero_apply] at h₀
  swap
  · intro e
    have e' := DFunLike.congr_fun (congrArg SingularSimplex.toMap e)
      (stdSimplex.barycenter : stdSimplex ℝ (Fin 2))
    rw [TriangulationB.Simplex.toMap_toSSet, TriangulationB.Simplex.toMap_toSSet] at e'
    exact ht (TriangulationB.Simplex.eq_of_toSingular_eq
      (fun _ => inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)) e'.symm)
  -- the edge as a set of vertices
  have herase : ∀ g, (N.flagVertices g).erase (N.number g c₀) =
      (Finset.univ.erase c₀).image (N.number g) := fun g =>
    (Finset.image_erase (N.number_injective g) Finset.univ c₀).symm
  have hvertex : ∀ g i, (N.flagSimplex g).vertex i = N.number g i.rev := N.flagSimplex_vertex
  have ht : t.1 = (Finset.univ.erase c₀).image (N.number f) := by
    show (N.flagVertices f).erase _ = _
    rw [hvertex, Fin.rev_rev, herase]
  have hsame : ∀ c, c ≠ c₀ → N.number (K.adj c₀ f) c = N.number f c := fun c hc =>
    (N.number_eq_iff _ _ _ _).2 (((K.eq_iff f (K.adj c₀ f) _ _).2 ⟨rfl,
      EqvGen.rel _ _ ⟨c₀, by simp [stdSimplex.vertex_coe, hc.symm], rfl⟩⟩).symm)
  have hne : K.adj c₀ f ≠ f := fun e => by
    have := K.positive_adj c₀ f
    rw [e] at this
    exact Bool.not_ne_self _ this.symm
  have hiff : ∀ g (i : Fin 3), (N.flagSimplex g).1.erase ((N.flagSimplex g).vertex i) = t.1 ↔
      (g = f ∨ g = K.adj c₀ f) ∧ i = c₀.rev := by
    intro g i
    constructor
    · intro e
      have hmem : ∀ c, c ≠ c₀ → N.number g c = N.number f c ∧ i.rev ≠ c := fun c hc => by
        have hc' : N.number f c ∈ (N.flagVertices g).erase (N.number g i.rev) := by
          rw [← hvertex]
          show _ ∈ (N.flagSimplex g).1.erase _
          rw [e, ht]
          exact Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hc, Finset.mem_univ c⟩)
        obtain ⟨hne', hm⟩ := Finset.mem_erase.1 hc'
        obtain ⟨c', -, hc''⟩ := Finset.mem_image.1 hm
        obtain rfl : c' = c := K.colour_eq_of_tri_vertex_eq ((N.number_eq_iff g f c' c).1 hc'')
        exact ⟨hc'', fun e' => hne' (by rw [← e'] at hc'' ⊢; exact hc''.symm)⟩
      have hi : i.rev = c₀ := by
        by_contra hne'
        exact (hmem _ hne').2 rfl
      refine ⟨?_, (Fin.rev_rev i).symm.trans (congrArg Fin.rev hi)⟩
      set y : stdSimplex ℝ (Fin 3) :=
        stdSimplex.map c₀.succAbove (stdSimplex.barycenter : stdSimplex ℝ (Fin 2))
      have hy : ∀ r, y r = 0 → r = c₀ := fun r hr => by
        by_contra hne'
        obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hne'
        exact inv_ne_zero (Nat.cast_ne_zero.2 (Fintype.card_ne_zero (α := Fin 2)))
          ((stdSimplex.map_succAbove_apply _ _ l).symm.trans hr)
      have hy₀ : y c₀ = 0 := stdSimplex.map_succAbove_apply_self c₀ _
      have heq : K.tri f y = K.tri g y := K.simplicial f g y fun a ha =>
        ((N.number_eq_iff g f a a).1 (hmem a fun e' => ha (by rw [e']; exact hy₀)).1).symm
      have key : ∀ a b, EqvGen (fun a b => ∃ r, (y : Fin 3 → ℝ) r = 0 ∧ K.adj r a = b) a b →
          b = a ∨ b = K.adj c₀ a := by
        intro a b hab
        induction hab with
        | rel a b hab =>
          obtain ⟨r, hr, rfl⟩ := hab
          exact .inr (by rw [hy r hr])
        | refl a => exact .inl rfl
        | symm a b _ ih =>
          rcases ih with rfl | rfl
          exacts [.inl rfl, .inr (K.adj_adj c₀ a).symm]
        | trans a b c _ _ ih ih' =>
          rcases ih with rfl | rfl <;> rcases ih' with rfl | rfl
          exacts [.inl rfl, .inr rfl, .inr rfl, .inl (K.adj_adj c₀ a)]
      exact key f g ((K.eq_iff f g y y).1 heq).2
    · rintro ⟨hg, rfl⟩
      show (N.flagVertices g).erase _ = _
      rw [hvertex, Fin.rev_rev, herase, ht]
      rcases hg with rfl | rfl
      · rfl
      · exact Finset.image_congr fun c hc => hsame c (Finset.mem_erase.1 hc).1
  rw [← N.simplexEquiv.sum_comp, ← Fintype.sum_prod_type' (fun g i =>
    if (N.simplexEquiv g).1.erase ((N.simplexEquiv g).vertex i) = t.1 then
      (-1 : ℤ) ^ (i : ℕ) * ((sg (N.simplexEquiv g) : ℤˣ) : ℤ) else 0),
    Finset.sum_eq_add (f, c₀.rev) (K.adj c₀ f, c₀.rev)
      (fun e => hne (congrArg Prod.fst e).symm)
      (fun z _ hz' => if_neg fun e => ?_) (fun h => absurd (Finset.mem_univ _) h)
      (fun h => absurd (Finset.mem_univ _) h)] at h₀
  swap
  · obtain ⟨hg, hi⟩ := (hiff z.1 z.2).1 e
    rcases hg with hg | hg
    exacts [hz'.1 (Prod.ext hg hi), hz'.2 (Prod.ext hg hi)]
  simp only [show N.simplexEquiv = Equiv.ofBijective _ N.bijective_flagSimplex from rfl,
    Equiv.ofBijective_apply] at h₀
  rw [if_pos ((hiff _ _).2 ⟨.inl rfl, rfl⟩), if_pos ((hiff _ _).2 ⟨.inr rfl, rfl⟩),
    ← mul_add, mul_eq_zero] at h₀
  refine Units.ext ?_
  rw [Units.val_neg]
  linarith [h₀.resolve_left (pow_ne_zero _ (by norm_num))]

/-- A function of the flags that agrees on neighbours is a locally constant function of the
point. -/
theorem exists_isLocallyConstant [Finite F] {X : Type} [TopologicalSpace X] [T2Space X]
    (K : FlagComplex X F) (δ : F → Bool) (hδ : ∀ j f, δ (K.adj j f) = δ f) :
    ∃ κ : X → Bool, IsLocallyConstant κ ∧ ∀ f y, κ (K.tri f y) = δ f := by
  classical
  choose g y hy using K.surjective
  have hκ : ∀ f z, δ (g (K.tri f z)) = δ f := fun f z => by
    have key : ∀ {a b}, EqvGen (fun a b => ∃ r, (y (K.tri f z) : Fin 3 → ℝ) r = 0 ∧ K.adj r a = b)
        a b → δ a = δ b := fun hab => by
      induction hab with
      | rel a b hab =>
        obtain ⟨r, -, rfl⟩ := hab
        exact (hδ r a).symm
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    exact key ((K.eq_iff _ _ _ _).1 (hy (K.tri f z))).2
  refine ⟨fun x => δ (g x), IsLocallyConstant.iff_continuous _ |>.2 ?_, hκ⟩
  refine continuous_iff_isClosed.2 fun s _ => ?_
  have e : (fun x => δ (g x)) ⁻¹' s = ⋃ f ∈ {f | δ f ∈ s}, range (K.tri f) := by
    refine Set.ext fun x => ⟨fun hx => mem_biUnion hx ⟨y x, hy x⟩, fun hx => ?_⟩
    obtain ⟨f, hf, z, rfl⟩ := mem_iUnion₂.1 hx
    show δ (g (K.tri f z)) ∈ s
    rwa [hκ]
  rw [e]
  exact (Set.toFinite _).isClosed_biUnion fun f _ =>
    (isCompact_range (K.tri f).continuous).isClosed

end FieldTheoryResults.Orbifold.FlagComplex

namespace FieldTheoryResults.RimSystem

open FieldTheoryResults.Orbifold (faceMapping freeFaces)

section Flip

variable {W : Type} [TopologicalSpace W] {B : Set W}

/-- A system with the signs changed where a locally constant function is true. -/
def flipSystem (T : TetraSystem W B) (κ : W → Bool) (hκ : IsLocallyConstant κ) :
    TetraSystem W B where
  card := T.card
  cell := T.cell
  positive t := xor (T.positive t) (κ (T.cell t TetraSystem.centre))
  mate := T.mate
  mate_symm := T.mate_symm
  mate_ne := T.mate_ne
  cell_face := T.cell_face
  direction a b hab := by
    have hconst : ∀ t (y : stdSimplex ℝ (Fin 4)),
        κ (T.cell t y) = κ (T.cell t TetraSystem.centre) :=
      fun t y => hκ.apply_eq_of_isPreconnected
        (isPreconnected_range (T.cell t).continuous) (mem_range_self y) (mem_range_self _)
    have e := T.direction a b hab
    have e' : κ (T.cell a.1 TetraSystem.centre) = κ (T.cell b.1 TetraSystem.centre) := by
      rw [← hconst a.1 (stdSimplex.map a.2.succAbove stdSimplex.barycenter),
        T.cell_face a b hab, hconst]
    rw [e']
    revert e
    generalize κ (T.cell b.1 TetraSystem.centre) = u
    generalize T.positive a.1 = p
    generalize T.positive b.1 = p'
    generalize DualModel.isUpper a.2 = i
    generalize DualModel.isUpper b.2 = i'
    revert u p p' i i'
    decide
  cell_injective := T.cell_injective
  cell_surjective := T.cell_surjective
  mem_boundary := T.mem_boundary

variable {T : TetraSystem W B} {κ : W → Bool} {hκ : IsLocallyConstant κ}

/-- The flipped system is glued. -/
theorem isGlued_flipSystem (hT : T.IsGlued) : (flipSystem T κ hκ).IsGlued :=
  hT

/-- A strand of the flipped system. -/
theorem outgoing_flipSystem (a : Fin T.card × Fin 4) (q : stdSimplex ℝ (Fin 3)) :
    (flipSystem T κ hκ).outgoing a = xor (T.outgoing a) (κ (faceMapping T a q)) := by
  have e : κ (T.cell a.1 TetraSystem.centre) = κ (faceMapping T a q) :=
    hκ.apply_eq_of_isPreconnected (isPreconnected_range (T.cell a.1).continuous)
      (mem_range_self _) (mem_range_self _)
  show (xor (T.positive a.1) (κ (T.cell a.1 TetraSystem.centre)) == DualModel.isUpper a.2) =
    xor (T.positive a.1 == DualModel.isUpper a.2) (κ (faceMapping T a q))
  rw [e]
  generalize κ (faceMapping T a q) = u
  generalize T.positive a.1 = p
  generalize DualModel.isUpper a.2 = i
  revert u p i
  decide

end Flip

variable {Y₀ Y₁ : BordismB.ClosedOrientedManifold 2} (V : BordismB Y₀ Y₁)

/-- The free faces at the outgoing end. -/
def outFaces (τ' : OrderedTriangulation Y₁) : Set (stdSimplex ℝ (Fin 3) → V.carrier) :=
  range fun r : (Orbifold.reversed τ'.toTriangulation).Simplex 2 => V.outEnd ∘ r.toSingular

/-- The two ends are disjoint. -/
theorem inEnd_ne_outEnd (y : Y₀.carrier) (z : Y₁.carrier) : V.inEnd y ≠ V.outEnd z :=
  fun e => disjoint_left.1 V.disjoint_range (mem_range_self _) ⟨_, e.symm⟩

/-- **A pattern with distinct corners bounds a system**, with a sign in each component of the
end. -/
theorem exists_system_of_surfacePattern (P : Orbifold.SurfacePattern Y₀)
    (τ' : OrderedTriangulation Y₁) :
    ∃ (T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)) (κ : Y₀.carrier → Bool),
      IsLocallyConstant κ ∧ T.IsGlued ∧ T.IsOriented V.orientation ∧
      (∀ i, ∃ b, T.mate b = none ∧ (∀ q, faceMapping T b q = V.inEnd (P.tri i q)) ∧
        ∀ q, T.outgoing b = xor (P.positive i) (κ (P.tri i q))) ∧
      freeFaces T = range (fun i q => V.inEnd (P.tri i q)) ∪ outFaces V τ' := by
  classical
  obtain ⟨H, h, h0, hH, h1, hK, ⟨N⟩⟩ := P.flagComplex.exists_orderedTriangulation
  set τ := N.orderedTriangulation hK with hτ
  obtain ⟨t, -⟩ := exists_bordismTriangulation V τ τ'
  set T₀ := Orbifold.orbifoldSystem t
  have hT₀ : T₀.IsGlued := isGlued_ofTriangulation _ _
  have hfree₀ := freeFaces_of_bordismTriangulation t
  let neg : _ → Bool := fun f => decide (τ.sign (N.flagSimplex f) = -1)
  let δ : _ → Bool := fun f => xor (!P.flagComplex.positive f) (neg f)
  obtain ⟨κ, hκ, hκδ⟩ := (P.flagComplex.map h).exists_isLocallyConstant δ fun c f => by
    show xor (!P.flagComplex.positive (P.flagComplex.adj c f)) _ = xor (!P.flagComplex.positive f) _
    rw [P.flagComplex.positive_adj]
    simp only [neg, show τ.sign (N.flagSimplex ((P.flagComplex.map h).adj c f)) =
      -τ.sign (N.flagSimplex f) from N.sign_adj hK c f]
    rcases Int.units_eq_one_or (τ.sign (N.flagSimplex f)) with e | e <;>
      cases P.flagComplex.positive f <;> simp [e]
  let d := BordismB.cylinderDiffeomorph Y₀
  let j : C((BordismB.cylinder Y₀).carrier, Y₀.carrier × ℝ) :=
    ⟨fun w => ((d w).2, 1 - ((d w).1 : ℝ)), (continuous_snd.comp d.continuous).prodMk
      (continuous_const.sub (continuous_subtype_val.comp (continuous_fst.comp d.continuous)))⟩
  have hjl : ∀ z, j (Orbifold.cylinderLevel Y₀ z) = (z.2, 1 - (z.1 : ℝ)) := fun z => by
    show ((d _).2, 1 - ((d _).1 : ℝ)) = _
    rw [Orbifold.SurfacePattern.cylinderDiffeomorph_level]
  let A₀ := P.flagCylinder.map (Orbifold.pushCylinder H hH)
    (Orbifold.pushCylinder_image_boundary H hH)
  have htop := P.isTop_flagCylinder.map_push H hH h0
  have hbot := P.isBottom_flagCylinder.map_push H hH h h1
  have hκj : IsLocallyConstant fun w => κ (j w).1 :=
    hκ.comp_continuous (continuous_fst.comp j.continuous)
  set A := flipSystem A₀ _ hκj
  have hcases : ∀ a, A.mate a = none →
      (∃ i, P.flagTopFace i = a ∧ ∀ q, j (faceMapping A a q) = (P.tri i q, 0)) ∨
      ∃ f, P.flagBottomFace f = a ∧
        ∀ q, j (faceMapping A a q) = ((P.flagComplex.map h).tri f q, 1) := fun a ha => by
    rcases htop.eq_face_or a ha with ⟨i, rfl⟩ | h0'
    · refine .inl ⟨i, rfl, fun q => ?_⟩
      show j (A₀.cell _ _) = _
      rw [htop.cell_apply, hjl]
      exact Prod.ext rfl (sub_self _)
    · obtain ⟨f, rfl⟩ := hbot.exists_of_height a ha h0'
      refine .inr ⟨f, rfl, fun q => ?_⟩
      show j (A₀.cell _ _) = _
      rw [hbot.cell_apply, hjl]
      exact Prod.ext rfl (sub_zero _)
  have hfl : ∀ f, (∀ q, j (faceMapping A (P.flagBottomFace f) q) =
      ((P.flagComplex.map h).tri f q, 1)) := fun f q => by
    show j (A₀.cell _ _) = _
    rw [hbot.cell_apply, hjl]
    exact Prod.ext rfl (sub_zero _)
  have hA : IsUnderHeight A j (fun _ => 1) T₀ := {
    isGlued := isGlued_flipSystem fun x x' e =>
      P.isGlued_flagCylinder x x' ((Orbifold.pushCylinder H hH).injective e)
    injective := fun w w' e => by
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
      exact d.injective (Prod.ext (Subtype.ext (sub_right_injective e₂)) e₁)
    continuous := continuous_const
    nonneg := fun _ => zero_le_one
    range_eq := by
      refine Set.ext fun z => ⟨?_, fun hz => ?_⟩
      · rintro ⟨w, rfl⟩
        exact ⟨sub_nonneg.2 (d w).1.2.2, sub_le_self _ (d w).1.2.1⟩
      · refine ⟨Orbifold.cylinderLevel Y₀ (⟨1 - z.2, sub_nonneg.2 hz.2, sub_le_self _ hz.1⟩, z.1),
          ?_⟩
        rw [hjl]
        exact Prod.ext rfl (sub_sub_cancel _ _)
    mem_ends := fun w => by
      obtain ⟨⟨s, x⟩, rfl⟩ := Orbifold.bijective_cylinderLevel.surjective w
      rw [Orbifold.cylinderLevel_mem_boundary_iff, hjl]
      constructor
      · rintro (e | e)
        exacts [.inr (by simp [e]), .inl (by simp [e])]
      · rintro (e | e) <;> simp only at e
        exacts [.inr (by linarith), .inl (by linarith)]
    bottom_or_top := fun a ha => by
      rcases hcases a ha with ⟨i, -, e⟩ | ⟨f, -, e⟩
      exacts [.inl fun q => congrArg Prod.snd (e q), .inr fun q => congrArg Prod.snd (e q)]
    pos := fun _ _ _ _ => one_pos
    exists_eq := fun a ha ht => by
      rcases hcases a ha with ⟨i, -, e⟩ | ⟨f, rfl, e⟩
      · exact absurd ((congrArg Prod.snd (e stdSimplex.barycenter)).symm.trans
          (ht stdSimplex.barycenter)) zero_ne_one
      have hinEnd : ∀ q, (V.inEnd ((Orbifold.reversedSimplex (N.flagSimplex f)).toSingular q)) =
          V.inEnd ((P.flagComplex.map h).tri f q) := fun q => by
        rw [Orbifold.reversedSimplex_toSingular, N.flagSimplex_toSingular,
          stdSimplex.map_comp_apply, Fin.rev_involutive.comp_self, stdSimplex.map_id_apply]
      obtain ⟨b, hb, hr⟩ := Orbifold.exists_free_face t
        (q := (N.flagSimplex f).1.image t.inVertex)
        (Or.inl ⟨_, (N.flagSimplex f).2.1, rfl⟩)
        ((Finset.card_image_of_injective _ t.strictMono_inVertex.injective).trans
          (N.flagSimplex f).2.2)
      refine ⟨b, hb, fun q => ?_, ?_⟩
      · rw [faceMapping_of_end t (incl := fun x => V.inEnd x) t.strictMono_inVertex
          (fun y y' hy =>
            t.inVertex_apply y y' _ (Manifold.halfLineCoord_mk_of_nonneg le_rfl) hy) hr, e q]
        exact hinEnd q
      · refine (outgoing_flipSystem (T := A₀) (hκ := hκj) (P.flagBottomFace f)
          stdSimplex.barycenter).trans ?_
        show xor (A₀.outgoing _) (κ (j (faceMapping A _ _)).1) = _
        rw [hbot.outgoing_eq, congrArg Prod.fst (e stdSimplex.barycenter), hκδ]
        have ho : neg f = !T₀.outgoing b := Orbifold.outgoing_inVertex t hr
        show xor (!P.flagComplex.positive f) (xor (!P.flagComplex.positive f) (neg f)) = _
        rw [ho]
        cases P.flagComplex.positive f <;> cases T₀.outgoing b <;> rfl
    cover := fun y => by
      obtain ⟨f, q, hq⟩ := (P.flagComplex.map h).surjective y
      exact ⟨P.flagBottomFace f, q, hbot.mate_eq_none f, fun q' => congrArg Prod.snd (hfl f q'),
        (congrArg Prod.fst (hfl f q)).trans hq⟩ }
  have hends : ∀ g ∈ freeFaces T₀,
      (∀ q, g q ∈ range V.inEnd) ∨ ∀ q, g q ∈ range V.outEnd := fun g hg => by
    rw [hfree₀] at hg
    rcases hg with ⟨r, rfl⟩ | ⟨r, rfl⟩
    exacts [.inl fun q => mem_range_self _, .inr fun q => mem_range_self _]
  obtain ⟨U, hU, hUo, hUb, hUf⟩ :=
    hA.exists_attach hT₀ (Orbifold.isOriented_orbifoldSystem t) hends
  have htopj : ∀ i q, j (faceMapping A (P.flagTopFace i) q) = (P.tri i q, 0) := fun i q => by
    show j (A₀.cell _ _) = _
    rw [htop.cell_apply, hjl]
    exact Prod.ext rfl (sub_self _)
  refine ⟨U, κ, hκ, hU, hUo, fun i => ?_, ?_⟩
  · obtain ⟨b, hb, hbq, hbo⟩ := hUb (P.flagTopFace i) (htop.mate_eq_none i)
      fun q => congrArg Prod.snd (htopj i q)
    refine ⟨b, hb, fun q => (hbq q).trans (congrArg (fun z => V.inEnd z.1) (htopj i q)),
      fun q => ?_⟩
    refine hbo.trans ((outgoing_flipSystem (T := A₀) (hκ := hκj) (P.flagTopFace i) q).trans ?_)
    show xor (A₀.outgoing _) (κ (j (faceMapping A _ _)).1) = _
    rw [htop.outgoing_eq, congrArg Prod.fst (htopj i q)]
  · rw [hUf]
    refine congrArg₂ (· ∪ ·) (Set.ext fun g => ⟨?_, ?_⟩) (Set.ext fun g => ⟨?_, ?_⟩)
    · rintro ⟨a, ha, hb, rfl⟩
      rcases hcases a ha with ⟨i, -, e⟩ | ⟨f, -, e⟩
      · exact ⟨i, funext fun q => by rw [e q]⟩
      · exact absurd ((congrArg Prod.snd (e stdSimplex.barycenter)).symm.trans
          (hb stdSimplex.barycenter)) one_ne_zero
    · rintro ⟨i, rfl⟩
      exact ⟨P.flagTopFace i, htop.mate_eq_none i, fun q => congrArg Prod.snd (htopj i q),
        funext fun q => by rw [htopj i q]⟩
    · rintro ⟨hg, ho⟩
      rw [hfree₀] at hg
      rcases hg with ⟨r, rfl⟩ | hg
      · obtain ⟨z, hz⟩ := ho stdSimplex.barycenter
        exact absurd hz.symm (inEnd_ne_outEnd V _ z)
      · exact hg
    · rintro ⟨r, rfl⟩
      exact ⟨hfree₀ ▸ .inr ⟨r, rfl⟩, fun q => mem_range_self _⟩

open FieldTheoryResults.DeltaSurface in
/-- **A closed pattern bounds a glued oriented system**, with any triangulation of class `C¹` of
the outgoing end read backwards. -/
theorem exists_system_of_closedPattern {n : ℕ} {tri : Fin n → C(stdSimplex ℝ (Fin 3), Y₀.carrier)}
    {positive : Fin n → Bool} {mate : Fin n × Fin 3 → Fin n × Fin 3}
    (h : IsClosedPattern tri positive mate) (τ' : OrderedTriangulation Y₁) :
    ∃ U : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier), U.IsGlued ∧
      U.IsOriented V.orientation ∧
      freeFaces U = range (fun i q => V.inEnd (tri i q)) ∪ outFaces V τ' := by
  classical
  let P : Orbifold.SurfacePattern Y₀ :=
    { card := n * 6
      tri := pieceTri tri
      positive := piecePositive positive
      mate := pieceMate mate
      mate_mate := h.pieces.mate_mate
      mate_ne := h.pieces.mate_ne
      tri_edge := h.pieces.tri_edge
      direction := fun a => h.pieces.direction a
      glued := fun z z' e => h.pieces.glued z z' e
      surjective := h.pieces.surjective
      vertex_injective := injective_pieceTri_vertex h }
  obtain ⟨T, κ, hκ, hT, hTo, hTb, hTf⟩ := exists_system_of_surfacePattern V P τ'
  let j : C(collarSpace tri, Y₀.carrier × ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  have hκj : IsLocallyConstant fun w => κ (j w).1 :=
    hκ.comp_continuous (continuous_fst.comp j.continuous)
  set A := flipSystem (subdivisionCollar h) _ hκj
  have hbotj : ∀ i q, j (faceMapping A (bottomIndex h i) q) = (tri i q, 0) := fun i q => by
    show (faceMapping (subdivisionCollar h) (bottomIndex h i) q).1 = _
    rw [faceMapping_bottomIndex]
    exact collarCell_bottom i q
  have htopj : ∀ a q, j (faceMapping A (topIndex h a) q) =
      (tri a.1 (pieceMap a.2 q), collarTop (pieceMap a.2 q)) := fun a q => by
    show (faceMapping (subdivisionCollar h) (topIndex h a) q).1 = _
    rw [faceMapping_topIndex]
    exact fst_topFace a q
  have htopt : ∀ a q, (j (faceMapping A (topIndex h a) q)).2 =
      topAt tri (j (faceMapping A (topIndex h a) q)).1 := fun a q => by
    rw [htopj, topAt_tri h]
  have hpiece : ∀ a q, tri a.1 (pieceMap a.2 q) = P.tri ((pieceIndex n).symm a) q := fun a q => by
    show _ = pieceTri tri _ q
    simp only [pieceTri, Equiv.apply_symm_apply, ContinuousMap.comp_apply]
  have hA : IsUnderHeight A j (topAt tri) T := {
    isGlued := isGlued_flipSystem (isGlued_subdivisionCollar h)
    injective := Subtype.val_injective
    continuous := continuous_topAt h
    nonneg := topAt_nonneg h
    range_eq := by
      refine Set.ext fun z => ⟨?_, fun hz => ⟨⟨z, (mem_collarSpace_iff h z).2 hz⟩, rfl⟩⟩
      rintro ⟨w, rfl⟩
      exact (mem_collarSpace_iff h w.1).1 w.2
    mem_ends := fun w => by
      refine or_congr Iff.rfl ⟨?_, fun e => ?_⟩
      · rintro ⟨i, x, hx, e⟩
        show w.1.2 = topAt tri w.1.1
        rw [← hx, topAt_tri h, e]
      · obtain ⟨i, x, hx⟩ := h.surjective w.1.1
        refine ⟨i, x, hx, ?_⟩
        rw [← topAt_tri h i, hx]
        exact e
    bottom_or_top := fun a ha => by
      rcases (mate_eq_none_iff h a).1 ha with ⟨i, rfl⟩ | ⟨c, rfl⟩
      exacts [.inl fun q => congrArg Prod.snd (hbotj i q), .inr (htopt c)]
    pos := fun a ha q hq => by
      rcases (mate_eq_none_iff h a).1 ha with ⟨i, rfl⟩ | ⟨c, rfl⟩
      · rw [hbotj, topAt_tri h]
        exact collarTop_pos hq
      · rw [htopj, topAt_tri h]
        exact collarTop_pos (pieceMap_ne_zero hq)
    exists_eq := fun a ha ht => by
      rcases (mate_eq_none_iff h a).1 ha with ⟨i, rfl⟩ | ⟨c, rfl⟩
      · have e := ht stdSimplex.barycenter
        rw [hbotj, topAt_tri h] at e
        exact absurd e (collarTop_pos barycenter_ne_zero).ne
      obtain ⟨b, hb, hbq, hbo⟩ := hTb ((pieceIndex n).symm c)
      refine ⟨b, hb, fun q => ?_, ?_⟩
      · rw [hbq, htopj]
        exact congrArg V.inEnd (hpiece c q).symm
      · rw [outgoing_flipSystem (κ := fun w => κ (j w).1) _ stdSimplex.barycenter,
          hbo stdSimplex.barycenter]
        show xor ((subdivisionCollar h).outgoing (topIndex h c))
          (κ (j (faceMapping A _ _)).1) = _
        rw [htopj, ← hpiece]
        have e := (isSeam_twiceCollar h).outgoing_eq _ _ (isMatched_topIndex h c)
        have e' : (subdivisionCollar h.pieces).outgoing
            (bottomIndex h.pieces ((pieceIndex n).symm c)) =
            piecePositive positive ((pieceIndex n).symm c) := by
          simp [TetraSystem.outgoing, subdivisionCollar, Orbifold.systemOfGluing, bottomIndex,
            collarPositive, DualModel.isUpper]
        rw [e, e']
        show xor (!piecePositive positive _) (κ _) = !(xor (piecePositive positive _) (κ _))
        generalize piecePositive positive ((pieceIndex n).symm c) = p
        generalize κ (tri c.1 (pieceMap c.2 stdSimplex.barycenter)) = u
        revert p u
        decide
    cover := fun y => by
      obtain ⟨t, q, hq⟩ := h.pieces.surjective y
      refine ⟨topIndex h (pieceIndex n t), q, (mate_eq_none_iff h _).2 (.inr ⟨_, rfl⟩), htopt _, ?_⟩
      rw [htopj]
      exact hq }
  have hends : ∀ g ∈ freeFaces T,
      (∀ q, g q ∈ range V.inEnd) ∨ ∀ q, g q ∈ range V.outEnd := fun g hg => by
    rw [hTf] at hg
    rcases hg with ⟨i, rfl⟩ | ⟨r, rfl⟩
    exacts [.inl fun q => mem_range_self _, .inr fun q => mem_range_self _]
  obtain ⟨U, hU, hUo, -, hUf⟩ := hA.exists_attach hT hTo hends
  refine ⟨U, hU, hUo, ?_⟩
  rw [hUf]
  refine congrArg₂ (· ∪ ·) (Set.ext fun g => ⟨?_, ?_⟩) (Set.ext fun g => ⟨?_, ?_⟩)
  · rintro ⟨a, ha, hb, rfl⟩
    rcases (mate_eq_none_iff h a).1 ha with ⟨i, rfl⟩ | ⟨c, rfl⟩
    · exact ⟨i, funext fun q => by rw [hbotj]⟩
    · have e := hb stdSimplex.barycenter
      rw [htopj] at e
      exact absurd e (collarTop_pos (pieceMap_ne_zero barycenter_ne_zero)).ne'
  · rintro ⟨i, rfl⟩
    exact ⟨bottomIndex h i, (mate_eq_none_iff h _).2 (.inl ⟨i, rfl⟩),
      fun q => congrArg Prod.snd (hbotj i q), funext fun q => by rw [hbotj]⟩
  · rintro ⟨hg, ho⟩
    rw [hTf] at hg
    rcases hg with ⟨i, rfl⟩ | hg
    · obtain ⟨z, hz⟩ := ho stdSimplex.barycenter
      exact absurd hz.symm (inEnd_ne_outEnd V _ z)
    · exact hg
  · rintro ⟨r, rfl⟩
    exact ⟨hTf ▸ .inr ⟨r, rfl⟩, fun q => mem_range_self _⟩

end FieldTheoryResults.RimSystem

end
