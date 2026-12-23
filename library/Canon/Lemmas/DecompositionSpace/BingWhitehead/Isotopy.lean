import Canon.Lemmas.DecompositionSpace.BingWhitehead.Glue
import Mathlib.Topology.UnitInterval

/-!
# Supported isotopies from the identity

An isotopy of `W` supported in a set `O` is a homeomorphism of `[0,1] × W` over `[0,1]` which is
the identity at time `0` and outside `O`. We compose such isotopies and glue them along disjoint
embedded pieces.
-/

open Set Function Topology
open scoped unitInterval

namespace DecompositionSpace

variable {ι W X : Type*} [TopologicalSpace W] [TopologicalSpace X]

/-- An isotopy of `W` from the identity, supported in `O`. -/
structure SupportedIsotopy (W : Type*) [TopologicalSpace W] (O : Set W) where
  /-- The track of the isotopy. -/
  track : I × W ≃ₜ I × W
  fst_track : ∀ q, (track q).1 = q.1
  track_zero : ∀ w, track (0, w) = (0, w)
  track_of_notMem : ∀ τ, ∀ w ∉ O, track (τ, w) = (τ, w)

namespace SupportedIsotopy

variable {O : Set W} (Φ : SupportedIsotopy W O)

theorem fst_track_symm (q : I × W) : (Φ.track.symm q).1 = q.1 := by
  conv_rhs => rw [← Φ.track.apply_symm_apply q]
  exact (Φ.fst_track _).symm

theorem track_eq (τ : I) (w : W) : Φ.track (τ, w) = (τ, (Φ.track (τ, w)).2) :=
  Prod.ext (Φ.fst_track _) rfl

/-- The homeomorphism at time `τ`. -/
def slice (τ : I) : W ≃ₜ W where
  toFun w := (Φ.track (τ, w)).2
  invFun w := (Φ.track.symm (τ, w)).2
  left_inv w := by
    show (Φ.track.symm (τ, (Φ.track (τ, w)).2)).2 = w
    rw [← Φ.track_eq, Homeomorph.symm_apply_apply]
  right_inv w := by
    have h : Φ.track.symm (τ, w) = (τ, (Φ.track.symm (τ, w)).2) :=
      Prod.ext (Φ.fst_track_symm _) rfl
    show (Φ.track (τ, (Φ.track.symm (τ, w)).2)).2 = w
    rw [← h, Homeomorph.apply_symm_apply]
  continuous_toFun := (Φ.track.continuous.comp (Continuous.prodMk_right τ)).snd
  continuous_invFun := (Φ.track.symm.continuous.comp (Continuous.prodMk_right τ)).snd

theorem slice_apply (τ : I) (w : W) : Φ.slice τ w = (Φ.track (τ, w)).2 := rfl

theorem slice_of_notMem (τ : I) {w : W} (hw : w ∉ O) : Φ.slice τ w = w :=
  congrArg Prod.snd (Φ.track_of_notMem τ w hw)

theorem slice_zero (w : W) : Φ.slice 0 w = w :=
  congrArg Prod.snd (Φ.track_zero w)

/-- The constant isotopy. -/
def refl : SupportedIsotopy W O where
  track := Homeomorph.refl _
  fst_track _ := rfl
  track_zero _ := rfl
  track_of_notMem _ _ _ := rfl

/-- Two isotopies composed time by time. -/
def trans (Ψ : SupportedIsotopy W O) : SupportedIsotopy W O where
  track := Φ.track.trans Ψ.track
  fst_track q := (Ψ.fst_track _).trans (Φ.fst_track q)
  track_zero w := by rw [Homeomorph.trans_apply, Φ.track_zero, Ψ.track_zero]
  track_of_notMem τ w hw := by
    rw [Homeomorph.trans_apply, Φ.track_of_notMem τ w hw, Ψ.track_of_notMem τ w hw]

theorem trans_slice (Ψ : SupportedIsotopy W O) (τ : I) (w : W) :
    (Φ.trans Ψ).slice τ w = Ψ.slice τ (Φ.slice τ w) := by
  show (Ψ.track (Φ.track (τ, w))).2 = _
  rw [Φ.track_eq]
  rfl

variable [CompactSpace W] [T2Space X] [Finite ι] {e : ι → W → X}

/-- Supported isotopies of `W` glue along disjoint embedded pieces to a supported isotopy. -/
theorem exists_glue (hc : ∀ j, Continuous (e j)) (he : ∀ j, Injective (e j))
    (hd : Pairwise fun i j => Disjoint (range (e i)) (range (e j)))
    (ho : ∀ j, IsOpen (e j '' O)) (Φ : ι → SupportedIsotopy W O) {P : Set X}
    (hP : ∀ j, e j '' O ⊆ P) :
    ∃ Ψ : SupportedIsotopy X P, (∀ j τ w, Ψ.slice τ (e j w) = e j ((Φ j).slice τ w)) ∧
      ∀ τ x, (∀ j, x ∉ e j '' O) → Ψ.slice τ x = x := by
  obtain ⟨G, hG, hG0⟩ := DecompositionSpace.exists_glue_homeomorph
    (e := fun j => Prod.map (id : I → I) (e j)) (fun j => continuous_id.prodMap (hc j))
    (fun j => injective_id.prodMap (he j))
    (fun i j hij => disjoint_left.2 fun q ⟨a, ha⟩ ⟨b, hb⟩ =>
      disjoint_left.1 (hd hij) ⟨a.2, congrArg Prod.snd ha⟩ ⟨b.2, congrArg Prod.snd hb⟩)
    (O := univ ×ˢ O) (fun j => by
      rw [prodMap_image_prod, image_id]
      exact isOpen_univ.prod (ho j))
    (fun j => (Φ j).track) (fun j q hq => (Φ j).track_of_notMem q.1 q.2 fun h => hq ⟨trivial, h⟩)
  have hon : ∀ (j : ι) (τ : I) (w : W), G (τ, e j w) = (τ, e j ((Φ j).slice τ w)) := by
    intro j τ w
    have h := hG j (τ, w)
    rw [(Φ j).track_eq] at h
    exact h
  have hoff : ∀ (τ : I) (x : X), (∀ j, x ∉ e j '' O) → G (τ, x) = (τ, x) := by
    intro τ x hx
    refine hG0 _ fun j => ?_
    rintro ⟨q, hq, heq⟩
    exact hx j ⟨q.2, hq.2, congrArg Prod.snd heq⟩
  have hval : ∀ q, (G q).1 = q.1 := by
    rintro ⟨τ, x⟩
    by_cases h : ∃ j, x ∈ e j '' O
    · obtain ⟨j, w, -, rfl⟩ := h
      rw [hon]
    · rw [hoff τ x (not_exists.1 h)]
  refine ⟨⟨G, hval, fun x => ?_, fun τ x hx => hoff τ x fun j h => hx (hP j h)⟩,
    fun j τ w => congrArg Prod.snd (hon j τ w), fun τ x hx => congrArg Prod.snd (hoff τ x hx)⟩
  by_cases h : ∃ j, x ∈ e j '' O
  · obtain ⟨j, w, -, rfl⟩ := h
    rw [hon, (Φ j).slice_zero]
  · exact hoff 0 x (not_exists.1 h)

end SupportedIsotopy

end DecompositionSpace
