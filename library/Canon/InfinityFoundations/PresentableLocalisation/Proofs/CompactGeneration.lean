import Canon.Bridge.Proofs.InfinityCat.IndCompletion.ColimitsOfCompact
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.FullyFaithfulTransport
import Canon.Bridge.Proofs.InfinityCat.Presheaves.AccessiblePresentable
import Canon.InfinityFoundations.CardinalAccessible
import Canon.InfinityFoundations.PresentableLocalisation.Proofs.CardinalShapes
import Canon.Lemmas.InfinityCat.HomotopyLocallySmall
import Canon.Lemmas.InfinityCat.CompactRetract
import Canon.Lemmas.InfinityCat.CompactObjects.Components

/-!
# Presentability from colimits of compact objects

In `Ind_κ(D)` every `κ`-compact object is a retract of a representable one, so there is only a
small set of them up to equivalence.  If they have colimits of diagrams with fewer than `κ`
cells, or if `D` has, then `Ind_κ(D)` is cocomplete, and what is equivalent to it is presentable.

See more: Lurie, *Higher topos theory*, Lemma 5.4.2.4 and proof of Theorem 5.5.1.1.

## Main results

* `InfinityCat.exists_small_compact_closure`: the small set of compact objects.
* `InfinityFoundations.isPresentable_of_cardinalColimits_small`: colimits in `D`.
* `InfinityFoundations.isPresentable_of_cardinalColimits_compact`: colimits of compact objects.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityFoundations (IsYonedaEmbedding isRepresentable_app_of_isYonedaEmbedding)

noncomputable section

namespace InfinityCat

variable {D : SSet.{w + 1}} [Quasicategory D] [∀ n, Small.{w} (D.obj n)] {κ : Cardinal.{w}}

/-- Representable presheaves are Ind-objects. -/
theorem mem_indCategory_of_isRepresentable {hκ : κ.IsRegular} {G : (presheaves.{w} D) _⦋0⦌}
    (hG : presheaves.IsRepresentable G) : G ∈ (indCategory D κ hκ).obj (op ⦋0⦌) :=
  fun q R hR _ => by
    rw [Subsingleton.elim q (𝟙 _), op_id, Functor.map_id_apply]
    exact hR _ hG

/-- `Ind_κ(D)` is the least full part of the presheaves that contains the representable ones and is
closed under small `κ`-filtered colimits. -/
theorem exists_indCategory_eq_least (hκ : κ.IsRegular) :
    ∃ Q : Set ((presheaves.{w} D) _⦋0⦌),
      indCategory D κ hκ = fullSubcomplex (presheaves.{w} D) Q ∧
      (∀ G, presheaves.IsRepresentable G → G ∈ Q) ∧
      (∀ (K : SSet.{w + 1}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ presheaves.{w} D)
        (c : (coconeSpace p) _⦋0⦌), SSet.IsCardinalFiltered κ K → SSet.IsColimitCocone c →
          (∀ k : K _⦋0⦌, p.app _ k ∈ Q) → coconeApex c ∈ Q) ∧
      ∀ x ∈ Q, ∀ R : (presheaves.{w} D) _⦋0⦌ → Prop,
        (∀ G, presheaves.IsRepresentable G → R G) →
        (∀ (K : SSet.{w + 1}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ presheaves.{w} D)
          (c : (coconeSpace p) _⦋0⦌), SSet.IsCardinalFiltered κ K → SSet.IsColimitCocone c →
            (∀ k : K _⦋0⦌, R (p.app _ k)) → R (coconeApex c)) → R x :=
  ⟨fun X => ∀ R : (presheaves.{w} D) _⦋0⦌ → Prop, (∀ G, presheaves.IsRepresentable G → R G) →
      (∀ (K : SSet.{w + 1}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ presheaves.{w} D)
        (c : (coconeSpace p) _⦋0⦌), SSet.IsCardinalFiltered κ K → SSet.IsColimitCocone c →
          (∀ k : K _⦋0⦌, R (p.app _ k)) → R (coconeApex c)) → R X,
    rfl, fun G hG R hR _ => hR G hG,
    fun K hK p c hKf hc hk R hR hcl => hcl K hK p c hKf hc fun k => hk k R hR hcl,
    fun _ hx => hx⟩

/-- **Only a small set of compact objects.**  In the least full part of the presheaves with the
representable ones that is closed under small `κ`-filtered colimits the `κ`-compact objects form
a small set up to equivalence; in presheaves they are still `κ`-compact. -/
theorem exists_small_compact_closure [Quasicategory (presheaves.{w} D)] (hκ : κ.IsRegular)
    {Q : Set ((presheaves.{w} D) _⦋0⦌)} (hrep : ∀ G, presheaves.IsRepresentable G → G ∈ Q)
    (hclosed : ∀ (K : SSet.{w + 1}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ presheaves.{w} D)
      (c : (coconeSpace p) _⦋0⦌), SSet.IsCardinalFiltered κ K → SSet.IsColimitCocone c →
        (∀ k : K _⦋0⦌, p.app _ k ∈ Q) → coconeApex c ∈ Q)
    (hleast : ∀ x ∈ Q, ∀ R : (presheaves.{w} D) _⦋0⦌ → Prop,
      (∀ G, presheaves.IsRepresentable G → R G) →
      (∀ (K : SSet.{w + 1}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ presheaves.{w} D)
        (c : (coconeSpace p) _⦋0⦌), SSet.IsCardinalFiltered κ K → SSet.IsColimitCocone c →
          (∀ k : K _⦋0⦌, R (p.app _ k)) → R (coconeApex c)) → R x)
    [Quasicategory (fullSubcomplex (presheaves.{w} D) Q : SSet.{w + 1})] :
    ∃ S : Set ((fullSubcomplex (presheaves.{w} D) Q : SSet.{w + 1}) _⦋0⦌), Small.{w} S ∧
      (∀ s ∈ S, SSet.IsCardinalCompact.{w} κ s ∧ SSet.IsCardinalCompact.{w} κ s.1) ∧
      ∀ x, SSet.IsCardinalCompact.{w} κ x →
        ∃ s ∈ S, (fullSubcomplex (presheaves.{w} D) Q : SSet.{w + 1}).VertexIso x s := by
  classical
  let P := presheaves.{w} D
  let I : SSet.{w + 1} := (fullSubcomplex P Q : SSet.{w + 1})
  have hfull : IsFullInclusion (fullSubcomplex P Q).ι :=
    isFullInclusion_infinityCat_fullSubcomplex (X := P) Q
  obtain ⟨j, hj⟩ := InfinityFoundations.exists_isYonedaEmbedding D
  let J : D _⦋0⦌ → I _⦋0⦌ := fun d =>
    ⟨j.app _ d, (vertex_mem_fullSubcomplex_iff _).2
      (hrep _ (isRepresentable_app_of_isYonedaEmbedding hj d))⟩
  -- compact objects are retracts of representable ones
  have hret : ∀ x : I _⦋0⦌, SSet.IsCardinalCompact.{w} κ x → ∃ d, Nonempty (Retract
      (Truncated.HomotopyCategory.mk (V := (truncation 2).obj I) x)
      (Truncated.HomotopyCategory.mk (J d))) := by
    intro x hx
    let R : P _⦋0⦌ → Prop := fun z => z ∈ Q ∧ ∀ (hz : z ∈ (fullSubcomplex P Q).obj (op ⦋0⦌))
      (γ : Truncated.HomotopyCategory.mk (V := (truncation 2).obj I) x ⟶
        Truncated.HomotopyCategory.mk ⟨z, hz⟩),
      ∃ (d : D _⦋0⦌) (α : Truncated.HomotopyCategory.mk (V := (truncation 2).obj I) x ⟶
        Truncated.HomotopyCategory.mk (J d))
        (β : Truncated.HomotopyCategory.mk (V := (truncation 2).obj I) (J d) ⟶
          Truncated.HomotopyCategory.mk ⟨z, hz⟩), α ≫ β = γ
    have hR : R x.1 := by
      refine hleast _ ((vertex_mem_fullSubcomplex_iff (P := Q) _).1 x.2) R (fun G hG => ?_)
        fun K hK p c hKf hc hk => ?_
      · refine ⟨hrep G hG, fun hz γ => ?_⟩
        obtain ⟨d, g, hg⟩ := exists_isInvertibleEdge_of_isRepresentable hj hG
        let e : Edge (J d) ⟨G, hz⟩ := Edge.mk
          ⟨g.edge, mem_fullSubcomplex_of_edge g
            ((vertex_mem_fullSubcomplex_iff (P := Q) _).1 (J d).2)
            ((vertex_mem_fullSubcomplex_iff (P := Q) _).1 hz)⟩
          (Subtype.ext g.src_eq) (Subtype.ext g.tgt_eq)
        have he : IsInvertibleEdge e := (isInvertibleEdge_iff_edge e).2
          ((isInvertibleEdge_iff_edge (Edge.mk' e.edge)).1
            (isInvertibleEdge_fullSubcomplex e.edge ((isInvertibleEdge_iff_edge (Edge.mk' e.edge.1)).2
              ((isInvertibleEdge_iff_edge g).1 hg))))
        have := (isInvertibleEdge_iff_isIso_class e).1 he
        exact ⟨d, γ ≫ inv (Truncated.HomotopyCategory.homMk e.toTruncated),
          Truncated.HomotopyCategory.homMk e.toTruncated, by simp⟩
      · have hm : coconeApex c ∈ Q := hclosed K hK p c hKf hc fun k => (hk k).1
        refine ⟨hm, fun hz γ => ?_⟩
        obtain ⟨q, rfl⟩ : ∃ q : K ⟶ I, q ≫ (fullSubcomplex P Q).ι = p :=
          ⟨Subcomplex.lift p (range_le_fullSubcomplex (P := Q) p fun k => (hk k).1),
            Subcomplex.lift_ι _ _⟩
        obtain ⟨c', -, hx', hc'⟩ := hfull.exists_isColimitCocone q hc (x := ⟨coconeApex c, hz⟩) rfl
        revert γ
        rw [← hx']
        intro γ
        obtain ⟨k₀⟩ := IsCardinalFiltered.nonempty_vertex hκ.aleph0_le hKf
        obtain ⟨k, α, rfl⟩ := hx.exists_coconeLeg_factor hKf hc' k₀ γ
        obtain ⟨d, α', β', rfl⟩ := (hk k).2 (q.app _ k).2 α
        exact ⟨d, α', β' ≫ edgeClass (coconeLeg c' k), (Category.assoc _ _ _).symm⟩
    obtain ⟨d, α, β, h⟩ := hR.2 x.2 (𝟙 _)
    exact ⟨d, ⟨⟨α, β, h⟩⟩⟩
  -- one object for each idempotent
  have hfillI : HasSmallFillers.{w} I :=
    hasSmallFillers_presheaves.fullSubcomplex (X := P) Q
  let Id := Σ d : D _⦋0⦌, (Truncated.HomotopyCategory.mk (V := (truncation 2).obj I) (J d) ⟶
    Truncated.HomotopyCategory.mk (J d))
  have : ∀ d, Small.{w} (Truncated.HomotopyCategory.mk (V := (truncation 2).obj I) (J d) ⟶
      Truncated.HomotopyCategory.mk (J d)) := fun d => hfillI.small_hom _ _
  let T : Set Id := {a | ∃ x : I _⦋0⦌, SSet.IsCardinalCompact.{w} κ x ∧
    ∃ r : Retract (Truncated.HomotopyCategory.mk (V := (truncation 2).obj I) x)
      (Truncated.HomotopyCategory.mk (J a.1)), r.r ≫ r.i = a.2}
  choose pick hpick rpick hrpick using fun a : T => a.2
  refine ⟨Set.range pick, small_range _, ?_, fun x hx => ?_⟩
  · rintro _ ⟨a, rfl⟩
    refine ⟨hpick a, ?_⟩
    exact isCardinalCompact_of_retract ((rpick a).map (HoCat.functor
      (ObjectProperty.homMk (fullSubcomplex P Q).ι :
        (⟨I, inferInstance⟩ : SSet.QCat.{w + 1}) ⟶ ⟨P, inferInstance⟩)))
      (isCardinalCompact_app_of_isYonedaEmbedding hj hκ.aleph0_le a.1.1)
  · obtain ⟨d, ⟨r⟩⟩ := hret x hx
    let a : T := ⟨⟨d, r.r ≫ r.i⟩, x, hx, r, rfl⟩
    refine ⟨_, ⟨a, rfl⟩, ⟨⟨r.i ≫ (rpick a).r, (rpick a).i ≫ r.r, ?_, ?_⟩⟩⟩
    · have h : (rpick a).r ≫ (rpick a).i = r.r ≫ r.i := hrpick a
      exact (by rw [Category.assoc, reassoc_of% h, r.retract_assoc, r.retract] :
        (r.i ≫ (rpick a).r) ≫ (rpick a).i ≫ r.r = 𝟙 _)
    · have h : (rpick a).r ≫ (rpick a).i = r.r ≫ r.i := hrpick a
      exact (by rw [Category.assoc, reassoc_of% h.symm, (rpick a).retract_assoc,
          (rpick a).retract] : ((rpick a).i ≫ r.r) ≫ r.i ≫ (rpick a).r = 𝟙 _)

end InfinityCat

namespace InfinityFoundations

open InfinityCat

/-- An infinity-category equivalent to `Ind_κ(D)` is presentable if the small `D` has colimits of
diagrams with fewer than `κ` cells. -/
theorem isPresentable_of_cardinalColimits_small {C : SSet.{max u (w + 1)}} [C.Quasicategory]
    {κ : Cardinal.{w}} (hκ : κ.IsRegular) {D : SSet.{w + 1}} [D.Quasicategory]
    [∀ n, Small.{w} (D.obj n)] (hD : HasCardinalColimits.{w} κ D)
    (he : IsEquivalentTo C (SSet.indCategory D κ hκ : SSet.{w + 1})) :
    InfinityCat.IsPresentable.{w} C := by
  have : kanComplexNerve.{w}.Quasicategory := SSet.kanComplexNerve_isQuasicategory.{w}
  have : Quasicategory D.op := JoyalHorn.quasicategory_op
  have : Quasicategory (presheaves.{w} D) := inferInstance
  have : Quasicategory (SSet.indCategory D κ hκ : SSet.{w + 1}) :=
    quasicategory_fullSubcomplex (X := presheaves.{w} D) fun F =>
      ∀ P : (presheaves.{w} D) _⦋0⦌ → Prop, (∀ G, presheaves.IsRepresentable G → P G) →
      (∀ (K : SSet.{w + 1}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ presheaves.{w} D)
        (c : (coconeSpace p) _⦋0⦌), SSet.IsCardinalFiltered κ K → SSet.IsColimitCocone c →
          (∀ k : K _⦋0⦌, P (p.app _ k)) → P (coconeApex c)) → P F
  obtain ⟨j, hj⟩ := exists_isYonedaEmbedding D
  refine InfinityCat.isPresentable_of_isAccessible.{w, u}
    ⟨κ, hκ, D, inferInstance, inferInstance, he⟩
    ((IsEquivalentTo.hasSmallColimits_iff.{w, w + 1, max u (w + 1)} he).2 ?_)
  refine hasSmallColimits_indCategory_of_compact hκ (isFullyFaithful_of_isYonedaEmbedding_small hj)
    (fun d => isCardinalCompact_app_of_isYonedaEmbedding hj hκ.aleph0_le d)
    (fun d => mem_indCategory_of_isRepresentable (isRepresentable_app_of_isYonedaEmbedding hj d))
    (fun G hG => ?_) (hasCardinalColimits_iff_hasColimitsOfShape.1 hD)
  obtain ⟨d, g, hg⟩ := exists_isInvertibleEdge_of_isRepresentable hj hG
  have := (isInvertibleEdge_iff_isIso_class g).1 hg
  exact ⟨d, ⟨(@asIso _ _ _ _ (Truncated.HomotopyCategory.homMk g.toTruncated) this).symm⟩⟩

/-- A `κ`-accessible infinity-category is presentable if its `κ`-compact objects have colimits of
diagrams with fewer than `κ` cells. -/
theorem isPresentable_of_cardinalColimits_compact {C : SSet.{max u (w + 1)}} [C.Quasicategory]
    {κ : Cardinal.{w}} {hκ : κ.IsRegular} (hA : IsCardinalAccessible.{w} κ hκ C)
    (hC : HasCardinalColimits.{w} κ
      (InfinityCat.fullSubcomplex C {x | SSet.IsCardinalCompact.{w} κ x} :
        SSet.{max u (w + 1)})) :
    InfinityCat.IsPresentable.{w} C := by
  obtain ⟨D, hD, hDs, he⟩ := hA
  have : kanComplexNerve.{w}.Quasicategory := SSet.kanComplexNerve_isQuasicategory.{w}
  have : Quasicategory D.op := JoyalHorn.quasicategory_op
  have : Quasicategory (presheaves.{w} D) := inferInstance
  obtain ⟨Q, hQ, hQrep, hQclosed, hQleast⟩ := exists_indCategory_eq_least (D := D) hκ
  have : Quasicategory (InfinityCat.fullSubcomplex (presheaves.{w} D) Q : SSet.{w + 1}) :=
    quasicategory_fullSubcomplex Q
  have : Quasicategory (SSet.indCategory D κ hκ : SSet.{w + 1}) := by rw [hQ]; infer_instance
  refine InfinityCat.isPresentable_of_isAccessible.{w, u}
    ⟨κ, hκ, D, hD, hDs, he⟩
    ((IsEquivalentTo.hasSmallColimits_iff.{w, w + 1, max u (w + 1)} he).2 ?_)
  let I : SSet.{w + 1} := (InfinityCat.fullSubcomplex (presheaves.{w} D) Q : SSet.{w + 1})
  obtain ⟨S, hS, hScpt, hSall⟩ := exists_small_compact_closure hκ hQrep hQclosed hQleast
  obtain ⟨E, hE, hEs, i₀, hi₀, hi₀S, hSi₀⟩ := HasSmallFillers.exists_small_fullyFaithful.{w, 0}
    (C := I) (hasSmallFillers_presheaves.fullSubcomplex (X := presheaves.{w} D) Q) S
  let e : SSet.uliftFunctor.{0, w + 1}.obj E ≅ E :=
    NatIso.ofComponents (fun _ => Equiv.ulift.toIso) fun _ => rfl
  let i : E ⟶ I := e.inv ≫ i₀
  have hi : InfinityCat.IsFullyFaithful i := isFullyFaithful_comp_of_quasicategory
    ((isEquivalence_of_isIso e.inv).isFullyFaithful_mapSpace) hi₀
  have hall : ∀ x : I _⦋0⦌, SSet.IsCardinalCompact.{w} κ x → ∃ d, I.VertexIso x (i.app _ d) :=
    fun x hx => by
      obtain ⟨s, hs, ⟨m⟩⟩ := hSall x hx
      obtain ⟨d, ⟨m'⟩⟩ := hSi₀ s hs
      exact ⟨d.down, ⟨m ≪≫ m'⟩⟩
  obtain ⟨j, hj⟩ := exists_isYonedaEmbedding D
  refine hasSmallColimits_indCategory_of_compact hκ (i := i ≫ (InfinityCat.fullSubcomplex (presheaves.{w} D) Q).ι)
    (isFullyFaithful_comp_of_quasicategory hi (isFullyFaithful_fullSubcomplex_ι _))
    (fun d => (hScpt _ (hi₀S _)).2) (fun d => by rw [hQ]; exact (i.app _ d).2) (fun G hG => ?_) ?_
  · let x : I _⦋0⦌ := ⟨G, (vertex_mem_fullSubcomplex_iff _).2 (hQrep G hG)⟩
    obtain ⟨c, g, hg⟩ := exists_isInvertibleEdge_of_isRepresentable hj hG
    have hxP : SSet.IsCardinalCompact.{w} κ G := by
      have := (isInvertibleEdge_iff_isIso_class g).1 hg
      exact isCardinalCompact_of_vertexIso
        ⟨(@asIso _ _ _ _ (Truncated.HomotopyCategory.homMk g.toTruncated) this).symm⟩
        (isCardinalCompact_app_of_isYonedaEmbedding hj hκ.aleph0_le c)
    have hx : SSet.IsCardinalCompact.{w} κ x :=
      isCardinalCompact_fullSubcomplex_of_closed (X := presheaves.{w} D)
        (hasSmallColimits_presheaves D)
        hQclosed x hxP
    obtain ⟨d, ⟨m⟩⟩ := hall x hx
    exact ⟨d, ⟨(HoCat.functor (ObjectProperty.homMk (InfinityCat.fullSubcomplex (presheaves.{w} D) Q).ι :
      (⟨I, inferInstance⟩ : SSet.QCat.{w + 1}) ⟶ ⟨presheaves.{w} D, inferInstance⟩)).mapIso m⟩⟩
  · refine hasCardinalColimits_iff_hasColimitsOfShape.1
      (hasCardinalColimits_of_ulift.{w, u, w + 1} ?_)
    -- the small model is the category of compact objects of `C`
    rw [hQ] at he
    obtain ⟨F, hF⟩ := he
    obtain ⟨hUC, hUI, R, hFR, hRF⟩ := id hF
    let a : SSet.uliftFunctor.{w + 1, max u (w + 1)}.obj C ≅ C :=
      NatIso.ofComponents (fun _ => Equiv.ulift.toIso) fun _ => rfl
    have hR : IsEquivalence R := ⟨hUI, hUC, F, hRF.symm, hFR.symm⟩
    let H : SSet.uliftFunctor.{u}.obj E ⟶ C :=
      SSet.uliftFunctor.{u}.map i ≫
        (NatIso.ofComponents (fun _ => (Equiv.ulift.trans Equiv.ulift.symm).toIso) fun _ => rfl :
          SSet.uliftFunctor.{u}.obj I ≅ SSet.uliftFunctor.{max u (w + 1)}.obj I).hom ≫ R ≫ a.hom
    have : Quasicategory (SSet.uliftFunctor.{u}.obj E) :=
      (Ulift.quasicategory_iff _).2 inferInstance
    have : Quasicategory (SSet.uliftFunctor.{u}.obj I) :=
      (Ulift.quasicategory_iff _).2 inferInstance
    let b : SSet.uliftFunctor.{u}.obj I ≅ SSet.uliftFunctor.{max u (w + 1)}.obj I :=
      NatIso.ofComponents (fun _ => (Equiv.ulift.trans Equiv.ulift.symm).toIso) fun _ => rfl
    let R' : SSet.uliftFunctor.{u}.obj I ⟶ C := b.hom ≫ R ≫ a.hom
    have hR' : IsEquivalence R' :=
      (isEquivalence_of_isIso b.hom).comp (hR.comp (isEquivalence_of_isIso a.hom))
    have hH : InfinityCat.IsFullyFaithful H :=
      isFullyFaithful_comp_of_quasicategory (isFullyFaithful_ulift hi) hR'.isFullyFaithful_mapSpace
    let B : Set (C _⦋0⦌) :=
      {x | ∃ (d : _) (f : Edge (H.app _ d) x), InfinityCat.IsInvertibleEdge f}
    have hBC : B = {x | SSet.IsCardinalCompact.{w} κ x} := by
      refine Set.ext fun x => ⟨fun ⟨d, f, hf⟩ => ?_, fun hx => ?_⟩
      · have := (isInvertibleEdge_iff_isIso_class f).1 hf
        refine isCardinalCompact_of_vertexIso
          ⟨(@asIso _ _ _ _ (Truncated.HomotopyCategory.homMk f.toTruncated) this).symm⟩ ?_
        exact (hR'.isCardinalCompact_iff κ _).2
          ((isCardinalCompact_ulift_iff.{w, u, w + 1} κ _).2 (hScpt _ (hi₀S _)).1)
      · obtain ⟨-, -, T, -, hTR⟩ := id hR'
        obtain ⟨m⟩ := vertexIso_app_of_areNaturallyEquivalent hTR x
        have hy : SSet.IsCardinalCompact.{w} κ (T.app _ x) :=
          (hR'.isCardinalCompact_iff κ _).1 (isCardinalCompact_of_vertexIso ⟨m⟩ hx)
        obtain ⟨d, ⟨n⟩⟩ := hall (T.app _ x).down
          ((isCardinalCompact_ulift_iff.{w, u, w + 1} κ _).1 hy)
        obtain ⟨f, hf⟩ := exists_isInvertibleEdge_of_iso n.symm
        have hf' : InfinityCat.IsInvertibleEdge
            ((Edge.mk (ULift.up f.edge) (congrArg ULift.up f.src_eq)
              (congrArg ULift.up f.tgt_eq) : Edge (X := SSet.uliftFunctor.{u}.obj I)
                (ULift.up (i.app _ d)) (T.app _ x))) := by
          let up {y z : I _⦋0⦌} (g : Edge y z) :
              Edge (X := SSet.uliftFunctor.{u}.obj I) (ULift.up y) (ULift.up z) :=
            Edge.mk (ULift.up g.edge) (congrArg ULift.up g.src_eq) (congrArg ULift.up g.tgt_eq)
          have upId (y : I _⦋0⦌) : up (Edge.id y) = Edge.id (X := SSet.uliftFunctor.{u}.obj I)
              (ULift.up y) := Edge.ext rfl
          obtain ⟨p, q, ⟨s⟩, ⟨t⟩⟩ := hf
          exact ⟨up p, up q,
            ⟨upId _ ▸ Edge.CompStruct.mk (ULift.up s.simplex) (congrArg ULift.up s.d₂)
              (congrArg ULift.up s.d₀) (congrArg ULift.up s.d₁)⟩,
            ⟨upId _ ▸ Edge.CompStruct.mk (ULift.up t.simplex) (congrArg ULift.up t.d₂)
              (congrArg ULift.up t.d₀) (congrArg ULift.up t.d₁)⟩⟩
        have := (isInvertibleEdge_iff_isIso_class _).1 (hf'.map R')
        exact ⟨ULift.up d, exists_isInvertibleEdge_of_iso
          (@asIso _ _ _ _ _ this ≪≫ m)⟩
    obtain ⟨g, -, hg⟩ := exists_isEquivalence_lift hH
    refine hg.hasCardinalColimits ?_
    rw [show {x | ∃ (d : _) (f : Edge (H.app _ d) x), InfinityCat.IsInvertibleEdge f} = _ from hBC]
    exact hC

end InfinityFoundations

end
