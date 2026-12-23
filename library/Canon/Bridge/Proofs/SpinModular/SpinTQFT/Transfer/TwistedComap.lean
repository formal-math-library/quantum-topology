/-
Twisted points under changes of marks and exact pull-backs.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Twisted
import Canon.Lemmas.SpinTQFT.Rigid.Relative

/-!
# Changes of marks and pull-backs of twisted structures

A change of marks changes no transport around a loop, so it keeps twisted points.  The exact
pull-back along a closed embedding is twisted at a point when the structure is twisted at its
image and the image has a neighbourhood inside the range.

## Main results

* `Manifold.RigidSpinStructure.IsTwistedAt.gauge`, `IsTwistedAt.comap`.
* `Manifold.RigidSpinStructure.isPullback_id_symm`, `isPullback_id_trans`.
-/

open scoped Manifold ContDiff
open Module TopologicalSpace Set Function Topology

noncomputable section

namespace Manifold.RigidSpinStructure

open OrientedFrameBundle

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type u} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type v} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {M' : Type v} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I 1 M']
  {o : Orientation I M} {o' : Orientation I M'} {V : Opens M} {V' : Opens M'}

/-- Changes of marks compose. -/
theorem gauge_gauge (q : RigidSpinStructure o) (h k : OrientedFrameBundle o → ℤˣ) :
    (q.gauge h).gauge k = q.gauge fun p => h p * k p :=
  transport_injective (PathTransport.gauge_gauge _ h k)

/-- Changing no mark changes nothing. -/
theorem gauge_one (q : RigidSpinStructure o) : q.gauge (fun _ => 1) = q :=
  transport_injective (PathTransport.gauge_one _)

/-- The exact pull-back of a change of marks is a change of marks of the exact pull-back. -/
theorem comap_gauge {f : M → M'} (hf : o.Preserves o' f) (hc : ContMDiff I I 1 f)
    (q : RigidSpinStructure o') (k : OrientedFrameBundle o' → ℤˣ) :
    comap hf hc (q.gauge k) = (comap hf hc q).gauge (k ∘ push hf hc) :=
  rfl

/-- Being related by marks that fix a set is symmetric. -/
theorem isPullback_id_symm {q q' : RigidSpinStructure o} {A : Set (OrientedFrameBundle o)}
    (h : q.IsPullback id q' A) : q'.IsPullback id q A := by
  obtain ⟨k, hk, rfl⟩ := isPullback_id_iff.1 h
  refine isPullback_id_iff.2 ⟨k, hk, ?_⟩
  simp only [gauge_gauge, Int.units_mul_self, gauge_one]

/-- Being related by marks that fix a set is transitive. -/
theorem isPullback_id_trans {q q' q'' : RigidSpinStructure o} {A : Set (OrientedFrameBundle o)}
    (h : q.IsPullback id q' A) (h' : q'.IsPullback id q'' A) : q.IsPullback id q'' A := by
  obtain ⟨k, hk, rfl⟩ := isPullback_id_iff.1 h
  obtain ⟨k', hk', rfl⟩ := isPullback_id_iff.1 h'
  exact isPullback_id_iff.2 ⟨fun p => k' p * k p, fun p hp => by simp [hk p hp, hk' p hp],
    gauge_gauge _ _ _⟩

/-- A change of marks keeps twisted points. -/
theorem IsTwistedAt.gauge {q : RigidSpinStructure (o.restrictOpens V)} {x : M}
    (hx : q.IsTwistedAt x) (k : OrientedFrameBundle (o.restrictOpens V) → ℤˣ) :
    (q.gauge k).IsTwistedAt x := by
  intro U hU hxU
  obtain ⟨p, γ, F, hF, hval⟩ := hx U hU hxU
  refine ⟨p, γ, F, hF, ?_⟩
  show (k p)⁻¹ * q.toFun γ * k p = -1
  rw [mul_comm, ← mul_assoc, mul_inv_cancel, one_mul, hval]

/-- The exact pull-back along a closed embedding is twisted at the points with twisted images
inside an open set of the range. -/
theorem IsTwistedAt.comap [FiniteDimensional ℝ E] {q' : RigidSpinStructure (o'.restrictOpens V')}
    {f : M → M'} (hf : o.Preserves o' f) (hc : ContMDiff I I 1 f) (he : IsClosedEmbedding f)
    (hV : ∀ y, f y ∈ V' ↔ y ∈ V) {x : M} (hx : q'.IsTwistedAt (f x)) {W : Set M'}
    (hW : IsOpen W) (hxW : f x ∈ W) (hWf : W ⊆ range f) :
    (RigidSpinStructure.comap (o := o.restrictOpens V) (o' := o'.restrictOpens V')
      (Orientation.Preserves.opensMap hc (fun y => (hV y).2) fun y _ => hf y)
      (contMDiff_opensMap hc fun y => (hV y).2) q').IsTwistedAt x := by
  intro U hU hxU
  have hU' : IsOpen (W ∩ (f '' Uᶜ)ᶜ) := hW.inter (he.isClosedMap _ hU.isClosed_compl).isOpen_compl
  obtain ⟨p', γ', F', hF', hval⟩ := hx _ hU'
    ⟨hxW, fun ⟨y, hy, he'⟩ => hy (he.injective he' ▸ hxU)⟩
  have hover : ∀ st, ∃ a ∈ U, f a = proj (F' st) := fun st => by
    obtain ⟨a, ha⟩ := hWf (hF' st).1
    exact ⟨a, by_contra fun h => (hF' st).2 ⟨a, h, ha⟩, ha⟩
  have hpres : (o.restrictOpens V).Preserves (o'.restrictOpens V')
      (opensMap f fun y => (hV y).2) :=
    Orientation.Preserves.opensMap hc (fun y => (hV y).2) fun y _ => hf y
  have hemb : IsEmbedding (opensMap f fun y (hy : y ∈ V) => (hV y).2 hy) :=
    he.isEmbedding.restrict fun y hy => (hV y).2 hy
  let P := push hpres (contMDiff_opensMap hc fun y => (hV y).2)
  have hP : IsEmbedding P := isEmbedding_push _ _ hemb
  let G := push hf hc
  have hG : IsEmbedding G := isEmbedding_push _ _ he.isEmbedding
  let val := push (o.restrictOpens_preserves V) (contMDiff_subtype_val (I := I) (n := 1) (U := V))
  let val' := push (o'.restrictOpens_preserves V')
    (contMDiff_subtype_val (I := I) (n := 1) (U := V'))
  have hsq : ∀ a, val' (P a) = G (val a) := fun a =>
    push_val_push_opensMap hc (fun y => (hV y).2) hf a
  have hγr : ∀ t, γ' t ∈ range P := fun t => mem_range_push _ _ _ <| by
    obtain ⟨a, -, ha⟩ := hover (0, t)
    rw [F'.apply_zero] at ha
    have ha' : f a = (proj (γ' t) : V').1 := ha
    exact ⟨⟨a, (hV a).1 (ha' ▸ (proj (γ' t) : V').2)⟩, Subtype.ext ha'⟩
  let γl := γ'.toContinuousMap.liftOfEmbedding hP hγr
  have hγl : ∀ t, P (γl t) = γ' t := fun t =>
    ContinuousMap.apply_liftOfEmbedding hP γ'.toContinuousMap _ t
  let γ : Path (γl 0) (γl 0) :=
    { toFun := γl
      continuous_toFun := γl.continuous
      source' := rfl
      target' := hP.injective (by rw [hγl, hγl, γ'.target, γ'.source]) }
  have hFr : ∀ st, F' st ∈ range G := fun st => mem_range_push _ _ _ <| by
    obtain ⟨a, -, ha⟩ := hover st
    exact ⟨a, ha⟩
  let Fl := F'.toContinuousMap.liftOfEmbedding hG hFr
  have hFl : ∀ st, G (Fl st) = F' st := fun st =>
    ContinuousMap.apply_liftOfEmbedding hG F'.toContinuousMap _ st
  have hp : G (val (γl 0)) = val' p' := by rw [← hsq, hγl, γ'.source]
  let F : Path.Homotopy (γ.map val.continuous) (Path.refl _) :=
    { toContinuousMap := Fl
      map_zero_left := fun t => hG.injective <| by
        rw [ContinuousMap.toFun_eq_coe, hFl, F'.apply_zero]
        exact ((hsq (γl t)).symm.trans (congrArg val' (hγl t))).symm
      map_one_left := fun t => hG.injective <| by
        rw [ContinuousMap.toFun_eq_coe, hFl, F'.apply_one]
        exact hp.symm
      prop' := fun s t ht => hG.injective <| by
        show G (Fl (s, t)) = G (val (γl t))
        rw [hFl, ← hsq, hγl]
        exact F'.eq_fst s ht }
  refine ⟨γl 0, γ, F, fun st => ?_, ?_⟩
  · obtain ⟨a, haU, ha⟩ := hover st
    have : f (proj (Fl st)) = f a := (congrArg proj (hFl st)).trans ha.symm
    exact he.injective this ▸ haU
  · exact (q'.transport.toFun_congr (γ.map P.continuous) γ' hγl).trans hval

end Manifold.RigidSpinStructure

end
