import Canon.FiniteTypeFoundations.JacobiCategory.Gluing
import Canon.FiniteTypeFoundations.LMOFunctor.OpenDiagrams
import Canon.Lemmas.FiniteTypeFoundations.Join.JoinPlain
import Canon.Lemmas.Jacobi.GlueLegCount

/-!
# Gluing into a kernel is the pairing of coloured diagrams

When every vertex of a mixed diagram is linked to a leg on the skeleton side, gluing an open
diagram into it neither closes a circle nor leaves a component without a leg, so it agrees with
the pairing of coloured diagrams along the glued colours.

## Main definitions and results

* `FiniteTypeFoundations.LeadsTo`: what a chain of a gluing reaches in the glued graph.
* `FiniteTypeFoundations.glueAdmissible_of_skeletonReach`.
* `FiniteTypeFoundations.ofOpenSpace_kernelGluing_of_of`: the comparison.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi Jacobi.Diagram Jacobi.TangleDiagram

section glued

variable {V L : Type*} [DecidableEq V] [DecidableEq L] [Fintype L]
  {G : Diagram V L} {m : L → L} {h : G.GlueValid m} {t : V ⊕ {l // m l = l}}

/-- From every half-edge at `a` a chain leads to a half-edge of the glued graph in the component
of `t`. -/
def LeadsTo (G : Diagram V L) (h : G.GlueValid m) (t : V ⊕ {l // m l = l}) (a : V ⊕ L) : Prop :=
  ∀ x, vertexOf x = a →
    ∃ z, G.Reach m x (glueIncl m z) ∧ (G.glue m h).Linked (vertexOf z) t

/-- A leg that is left leads to itself. -/
theorem leadsTo_left (l : {l // m l = l}) : LeadsTo G h (Sum.inr l) (Sum.inr l.1) := by
  intro x hx
  rcases x with a | l'
  · cases hx
  · obtain rfl : l' = l.1 := Sum.inr_injective hx
    exact ⟨Sum.inr l, Reach.refl _ _ _, Linked.refl _ _⟩

/-- A glued leg leads to what its partner leads to. -/
theorem LeadsTo.of_glued {l : L} (hl : LeadsTo G h t (Sum.inr (m l))) :
    LeadsTo G h t (Sum.inr l) := by
  intro x hx
  rcases x with a | l'
  · cases hx
  · obtain rfl : l' = l := Sum.inr_injective hx
    obtain ⟨z, hz, hzt⟩ := hl (Sum.inr (m l')) rfl
    exact ⟨z, (reach_legMap G m _).trans hz, hzt⟩

variable [Finite V]

/-- Joined half-edges of the glued graph are linked in it. -/
theorem linked_glue_of_reach (hm : ∀ l, m (m l) = l) {z z' : HalfEdge V {l // m l = l}}
    (hr : G.Reach m (glueIncl m z) (glueIncl m z')) :
    (G.glue m h).Linked (vertexOf z) (vertexOf z') := by
  by_cases e : z' = z
  · rw [e]
    exact Linked.refl _ _
  · have h1 := G.glueEnd_eq_of_reach hm (legMap_glueIncl m z) (legMap_glueIncl m z')
      (fun e' => e (glueIncl_injective m e')) hr
    have h2 : (G.glue m h).pair z = z' :=
      glueIncl_injective m ((glueIncl_glue_pair G h z).trans h1)
    have h3 := (G.glue m h).linked_pair z
    rwa [h2] at h3

/-- Linked vertices lead to the same. -/
theorem LeadsTo.of_linked (hm : ∀ l, m (m l) = l) {a b : V ⊕ L} (hab : G.Linked a b)
    (hb : LeadsTo G h t b) : LeadsTo G h t a := by
  induction hab using Relation.ReflTransGen.head_induction_on with
  | refl => exact hb
  | head hac _ ih =>
    obtain ⟨x, rfl, rfl⟩ := hac
    intro x' hx'
    obtain ⟨z, hz, hzt⟩ := ih (G.pair x) rfl
    have hxz : G.Reach m x (glueIncl m z) := (reach_pair G m x).trans hz
    rcases x with ⟨v, i⟩ | l
    · rcases x' with ⟨v', i'⟩ | l'
      · obtain rfl : v' = v := Sum.inl_injective hx'
        exact ⟨Sum.inl (v', i'), Reach.refl _ _ _,
          (linked_glue_of_reach (z := Sum.inl (v', i)) hm hxz).trans hzt⟩
      · cases hx'
    · rcases x' with ⟨v', i'⟩ | l'
      · cases hx'
      · obtain rfl : l' = l := Sum.inr_injective hx'
        exact ⟨z, hxz, hzt⟩

/-- A vertex is linked in the glued graph to what it leads to. -/
theorem LeadsTo.linked (hm : ∀ l, m (m l) = l) {v : V} (hv : LeadsTo G h t (Sum.inl v)) :
    (G.glue m h).Linked (Sum.inl v) t := by
  obtain ⟨z, hz, hzt⟩ := hv (Sum.inl (v, 0)) rfl
  exact (linked_glue_of_reach (z := Sum.inl (v, 0)) hm hz).trans hzt

end glued

variable {S Y : Type} {E : TangleDiagram (S ⊕ Y)} {D : TangleDiagram Y} {φ : D.L ↪ E.L}

/-- Everything leads to a leg that is left on the skeleton. -/
theorem exists_leadsTo (hE : SkeletonReach E)
    (hmem : ∀ y, ∀ l ∈ D.legs y, φ l ∈ E.legs (Sum.inr y))
    (hv : (D.graph.sum E.graph).GlueValid (matching φ)) (a : (D.V ⊕ E.V) ⊕ (D.L ⊕ E.L)) :
    ∃ l, LeadsTo (D.graph.sum E.graph) hv (Sum.inr l) a := by
  have hm := matching_matching φ
  have hright : ∀ b : E.V ⊕ E.L,
      ∃ l, LeadsTo (D.graph.sum E.graph) hv (Sum.inr l) (Sum.map Sum.inr Sum.inr b) := fun b => by
    obtain ⟨s, l, hl, hlink⟩ := hE b
    have hfix : matching φ (Sum.inr l) = Sum.inr l :=
      matching_inr_of_isLeft hmem (by rw [E.site_eq_of_mem hl]; rfl)
    exact ⟨⟨Sum.inr l, hfix⟩,
      (leadsTo_left ⟨Sum.inr l, hfix⟩).of_linked hm (Linked.sum_inr D.graph hlink)⟩
  have hleg : ∀ x : D.L,
      ∃ l, LeadsTo (D.graph.sum E.graph) hv (Sum.inr l) (Sum.inr (Sum.inl x)) := fun x => by
    obtain ⟨l, hl⟩ := hright (Sum.inr (φ x))
    exact ⟨l, LeadsTo.of_glued hl⟩
  rcases a with (v | v) | (x | x)
  · obtain ⟨x, hx⟩ := D.linked_leg v
    obtain ⟨l, hl⟩ := hleg x
    exact ⟨l, hl.of_linked hm (hx.sum_inl E.graph)⟩
  · exact hright (Sum.inl v)
  · exact hleg x
  · exact hright (Sum.inr x)

/-- Gluing into a diagram that reaches the skeleton everywhere always gives a diagram. -/
theorem glueAdmissible_of_skeletonReach (hE : SkeletonReach E)
    (hmem : ∀ y, ∀ l ∈ D.legs y, φ l ∈ E.legs (Sum.inr y)) :
    D.forgetColours.GlueAdmissible E φ := by
  have hm := matching_matching φ
  have hv := (D.graph.sum E.graph).glueValid_of_involutive hm
  refine ⟨hv, (glueProper_iff_reach _ hm).mpr fun l => ?_, fun v => ?_⟩
  · obtain ⟨_, hl⟩ := exists_leadsTo hE hmem hv (Sum.inr l)
    obtain ⟨z, hz, -⟩ := hl (Sum.inr l) rfl
    exact ⟨_, legMap_glueIncl _ z, hz⟩
  · obtain ⟨l, hl⟩ := exists_leadsTo hE hmem hv (Sum.inl v)
    exact ⟨l, hl.linked hm⟩

/-- The colours of an open diagram, as colours to be glued. -/
abbrev gluedSite (D : TangleDiagram Y) : D.L → Empty ⊕ Y :=
  Sum.inr ∘ D.site

/-- The gluing named by a bijection of the legs to be glued. -/
def bijectionEmb (ψ : DiagramSpace.ColourBijection E.site (gluedSite D)) : D.L ↪ E.L where
  toFun l := (ψ.1.symm ⟨l, rfl⟩).1
  inj' _ _ e := congrArg Subtype.val (ψ.1.symm.injective (Subtype.ext e))

theorem site_bijectionEmb (ψ : DiagramSpace.ColourBijection E.site (gluedSite D)) (l : D.L) :
    E.site (bijectionEmb ψ l) = Sum.inr (D.site l) := by
  have h := ψ.2 (ψ.1.symm ⟨l, rfl⟩)
  rw [Equiv.apply_symm_apply] at h
  exact Sum.getRight?_eq_some_iff.mp h.symm

theorem mem_bijectionEmb (ψ : DiagramSpace.ColourBijection E.site (gluedSite D)) :
    ∀ y, ∀ l ∈ D.legs y, bijectionEmb ψ l ∈ E.legs (Sum.inr y) := fun y l hl => by
  have h := E.mem_legs_site (bijectionEmb ψ l)
  rwa [site_bijectionEmb, D.site_eq_of_mem hl] at h

theorem bijectionEmb_injective :
    Function.Injective (bijectionEmb (E := E) (D := D)) := fun _ _ e =>
  Subtype.ext (Equiv.symm_bijective.injective
    (Equiv.ext fun a => Subtype.ext (DFunLike.congr_fun e a.1)))

/-- A leg to be glued is in the image of the gluing. -/
theorem exists_bijectionEmb_eq (ψ : DiagramSpace.ColourBijection E.site (gluedSite D)) {z : E.L}
    (hz : (E.site z).isRight) : bijectionEmb ψ (ψ.1 ⟨z, hz⟩).1 = z :=
  congrArg Subtype.val (ψ.1.symm_apply_apply ⟨z, hz⟩)

/-- No labelled leg is left. -/
theorem numLegs_glueInto_bijectionEmb (ψ : DiagramSpace.ColourBijection E.site (gluedSite D))
    (h : D.forgetColours.GlueAdmissible E (bijectionEmb ψ)) (y : Y) :
    (D.forgetColours.glueInto E (bijectionEmb ψ) h).numLegs (Sum.inr y) = 0 := by
  refine List.length_eq_zero_iff.mpr (List.filterMap_eq_nil_iff.mpr fun z hz => dif_neg fun e => ?_)
  have hr : (E.site z).isRight := by rw [E.site_eq_of_mem hz]; rfl
  rw [← exists_bijectionEmb_eq ψ hr] at e
  exact Sum.inl_ne_inr ((matching_inr_apply _ _).symm.trans e)

/-- A gluing that uses every labelled leg comes from a bijection. -/
theorem exists_bijection_of_joining {φ : D.L ↪ E.L} (hφ : D.IsJoining E φ)
    (h0 : ∀ y, (D.forgetColours.glueInto E φ hφ.2).numLegs (Sum.inr y) = 0) :
    ∃ ψ, bijectionEmb ψ = φ := by
  have hsite : ∀ l, E.site (φ l) = Sum.inr (D.site l) := fun l =>
    E.site_eq_of_mem (hφ.1 _ l (D.mem_legs_site l))
  have hsurj : ∀ z : DiagramSpace.GlueLeg E.site, ∃ l, φ l = z.1 := fun ⟨z, hz⟩ => by
    by_contra hc
    obtain ⟨y, hy⟩ := Sum.isRight_iff.mp hz
    have hfix := matching_inr_of_not_exists φ hc
    exact absurd (List.filterMap_eq_nil_iff.mp (List.length_eq_zero_iff.mp (h0 y)) z
      (hy ▸ E.mem_legs_site z)) (by rw [dif_pos hfix]; exact fun e => Option.some_ne_none _ e)
  let f : DiagramSpace.GlueLeg (gluedSite D) → DiagramSpace.GlueLeg E.site := fun l =>
    ⟨φ l.1, by rw [hsite]; rfl⟩
  have hf : Function.Bijective f :=
    ⟨fun a b e => Subtype.ext (φ.injective (congrArg Subtype.val e)),
      fun z => (hsurj z).elim fun l hl => ⟨⟨l, rfl⟩, Subtype.ext hl⟩⟩
  refine ⟨⟨(Equiv.ofBijective f hf).symm, fun a => ?_⟩, DFunLike.ext _ _ fun l => rfl⟩
  obtain ⟨l, rfl⟩ := hf.2 a
  rw [show (Equiv.ofBijective f hf).symm (f l) = l from (Equiv.ofBijective f hf).symm_apply_apply l]
  change _ = (E.site (φ l.1)).getRight?
  rw [hsite]
  rfl

/-- The two matchings agree after the summands are exchanged. -/
theorem matching_sumComm (ψ : DiagramSpace.ColourBijection E.site (gluedSite D))
    (x : D.L ⊕ E.L) :
    ψ.matching (Equiv.sumComm D.L E.L x) =
      Equiv.sumComm D.L E.L (matching (bijectionEmb ψ) x) := by
  rcases x with l | z
  · rfl
  · by_cases hz : (E.site z).isRight
    · conv_rhs => rw [← exists_bijectionEmb_eq ψ hz, matching_inr_apply]
      exact dif_pos hz
    · rw [matching_inr_of_not_exists _ (by
        rintro ⟨l, rfl⟩
        exact hz (by rw [site_bijectionEmb]; rfl))]
      exact dif_neg hz

open Classical in
/-- **Gluing into a diagram that reaches the skeleton everywhere is the pairing of coloured
diagrams.** -/
theorem ofOpenSpace_kernelGluing_of_of (hE : SkeletonReach E) (D : TangleDiagram Y) :
    ofOpenSpace S (kernelGluing Y (fun _ : S => SiteKind.asterisk)
        (TangleSpace.of ℚ _ E) (TangleSpace.of ℚ _ D)) =
      DiagramSpace.recolour ℚ (Sum.elim id Empty.elim)
        (DiagramSpace.pairing ℚ S Empty Y (DiagramSpace.of ℚ E.graph E.site)
          (DiagramSpace.of ℚ D.graph (gluedSite D))) := by
  have := Fintype.ofFinite (DiagramSpace.ColourBijection E.site (gluedSite D))
  rw [DiagramSpace.pairing_of_of, kernelGluing_of_of_eq_sum]
  refine (map_sum (ofOpenSpace S) _ _).trans (Eq.trans ?_ (map_sum _ _ _).symm)
  symm
  refine Fintype.sum_of_injective bijectionEmb bijectionEmb_injective _ _ (fun φ hφ => ?_)
    fun ψ => ?_
  · by_cases h : D.IsJoining E φ
    · rw [dif_pos h]
      unfold TangleDiagram.skeletonClass
      rw [dif_neg fun h0 => hφ (exists_bijection_of_joining h h0)]
      exact map_zero _
    · rw [dif_neg h]
      exact map_zero _
  · have hadm := glueAdmissible_of_skeletonReach hE (mem_bijectionEmb ψ)
    have h0 := numLegs_glueInto_bijectionEmb ψ hadm
    have hg := fun x => matching_sumComm ψ x
    have hsum : E.graph.sum D.graph = (D.graph.sum E.graph).map (Equiv.sumCongr
        (Equiv.prodCongr (Equiv.sumComm D.V E.V) (Equiv.refl (Fin 3)))
        (Equiv.sumComm D.L E.L)) := Diagram.sum_comm D.graph E.graph
    obtain ⟨hv', hp, -⟩ := (glue_map_sumCongr_iff (Equiv.sumComm D.V E.V) (Equiv.sumComm D.L E.L)
      hg (D.graph.sum E.graph) (E.graph.sum D.graph) hsum).mpr hadm
    rw [Diagram.glueLoops_eq_zero_of_glueProper hp, pow_zero, one_smul, DiagramSpace.recolour_of,
      glue_congr hsum hv' (hsum ▸ hv'),
      glue_map_sumCongr _ _ hg _ hadm.fst, dif_pos ⟨mem_bijectionEmb ψ, hadm⟩]
    unfold TangleDiagram.skeletonClass
    rw [dif_pos h0]
    refine Eq.trans ?_ (ofOpenSpace_of _).symm
    refine DiagramSpace.of_map _ _ _ _ _ fun x => ?_
    obtain ⟨z, hz, hl⟩ := exists_eq_inr_isLeft hadm h0 x
    obtain ⟨x, hx⟩ := x
    obtain rfl : x = Sum.inr z := hz
    obtain ⟨s, hs⟩ := Sum.isLeft_iff.mp hl
    refine Eq.trans ?_ (TangleDiagram.site_eq_of_mem _ (s := s)
      (List.mem_filterMap.mpr ⟨z, hs ▸ E.mem_legs_site z, dif_pos hx⟩)).symm
    change (E.site z).getLeft _ = s
    exact (Sum.getLeft_eq_iff _).mpr hs

end FiniteTypeFoundations

end
