/-
Transformations of excisive functors at a collar-gluing.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Uniqueness.Tracks
import Canon.FactorizationHomology.DiskOperad
import Canon.FactorizationHomology.Excision
import Canon.Lemmas.FactorizationHomology.MfldOperad
import Canon.Lemmas.InfinityCat.FullSubcomplex

/-!
# Transformations of excisive functors at a collar-gluing

At a collar-gluing of a finitary manifold, both ends of a transformation between excisive functors
send the cocone of the preimages of the disc-like sets to colimit cocones.  So the transformation
is invertible at the manifold as soon as it is invertible at these preimages, in particular when
they are disjoint unions of Euclidean spaces and it is invertible at the disks.

## Main results

* `HomologyTheories.isEquivalenceEdge_track_pt_of_preimages`
* `HomologyTheories.isEquivalenceEdge_track_pt_of_diskPreimages`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat FactorizationHomology

noncomputable section

namespace HomologyTheories

variable {n : ℕ}

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} [hq : IsSymmetricMonoidal q]
  {F G : MfldOp.{u} n ⟶ V} {h : MfldOp.{u} n ⊗ Δ[1] ⟶ V}

/-- A transformation over finite pointed sets between excisive functors that is invertible at the
preimages of the disc-like sets under a collar-gluing with finitary pieces is invertible at the
manifold. -/
theorem isEquivalenceEdge_track_pt_of_preimages (hF : IsExcisive n q F) (hG : IsExcisive n q G)
    (h₀ : ι₀ ≫ h = F) (h₁ : ι₁ ≫ h = G) (hb : h ≫ q = fst _ _ ≫ MfldOp.proj n)
    {M : Mfld.{u} n} (f : C(M, ℝ)) (hf : IsCollarGluing n f)
    (hl : IsFinitaryManifold n (f ⁻¹' Set.Ico (-1 : ℝ) 1))
    (hr : IsFinitaryManifold n (f ⁻¹' Set.Ioc (-1 : ℝ) 1))
    (hc : IsFinitaryManifold n ((f ⁻¹' {(0 : ℝ)}) × ℝ))
    (H : ∀ U : IsExcisive.DiscLikeIndex n f,
      IsEquivalenceEdge_o (Edge.mk' (track h
        (MfldOp.pt ((IsExcisive.preimageFunctor n f).obj U))))) :
    IsEquivalenceEdge_o (Edge.mk' (track h (MfldOp.pt M))) := by
  obtain ⟨k₀, x₀, e₀, hk₀⟩ := hF.2 M f hf hl hr hc
  obtain ⟨k₁, x₁, e₁, hk₁⟩ := hG.2 M f hf hl hr hc
  let c := nerveCocone (IsExcisive.preimageCocone n f) ≫ MfldOp.ofNerve n
  have hc₁ : ι₁ ≫ c = SSet.const (MfldOp.pt M) := by
    simp only [c, ← Category.assoc, ι₁_nerveCocone]
    exact SSet.const_comp _ _
  have hcq : c ≫ MfldOp.proj n = SSet.const (NFin.pt 1) := by
    simp only [c, Category.assoc, MfldOp.ofNerve_comp_proj]
    exact SSet.comp_const _ _
  have hM : (MfldOp.proj n).app _ (MfldOp.pt M) = NFin.pt 1 :=
    congrArg (fun φ : nerve (Mfld.{u} n) ⟶ NFin.{u + 1} => φ.app (op ⦋0⦌) (nerveEquiv.symm M))
      (MfldOp.ofNerve_comp_proj n)
  -- one index, to read off the vertices of the two colimit cocones
  let U₀ : IsExcisive.DiscLikeIndex n f :=
    ⟨⟨Set.Ico (-1) 1, ⟨1, fun _ => Set.Ico (-1) 1,
      fun _ => Or.inl ⟨1, by norm_num, le_rfl, rfl⟩,
      fun i j hij => (hij (Subsingleton.elim i j)).elim, (Set.iUnion_const _).symm⟩, hl⟩⟩
  have hvert : ∀ {K : MfldOp.{u} n ⟶ V} {k : nerve (IsExcisive.DiscLikeIndex n f) ⊗ Δ[1] ⟶
      (underlying q : SSet.{u + 1})} {x : (underlying q : SSet.{u + 1}) _⦋0⦌},
      k ≫ (underlying q).ι = c ≫ K → IsColimitCocone k x →
        x.1 = K.app _ (MfldOp.pt M) := by
    intro K k x e hk
    obtain ⟨hx, -⟩ := hk
    have e' : (SSet.const x : nerve (IsExcisive.DiscLikeIndex n f) ⟶ _) ≫ (underlying q).ι =
        SSet.const (MfldOp.pt M) ≫ K := by
      rw [← hx, ← hc₁, Category.assoc, Category.assoc, e]
    simpa [SSet.const_app] using congrArg (fun φ : nerve (IsExcisive.DiscLikeIndex n f) ⟶ V =>
      φ.app (op ⦋0⦌) (nerveEquiv.symm U₀)) e'
  subst h₀ h₁
  have e₀' : k₀ ≫ (underlying q).ι = c ≫ ι₀ ≫ h := by
    simpa only [c, Category.assoc] using e₀
  have e₁' : k₁ ≫ (underlying q).ι = c ≫ ι₁ ≫ h := by
    simpa only [c, Category.assoc] using e₁
  refine isEquivalenceEdge_track_of_isColimitCocone hb c hcq hM hc₁ hk₀ hk₁ e₀' e₁'
    (hvert e₀' hk₀) (hvert e₁' hk₁) fun a => ?_
  obtain ⟨U, rfl⟩ := nerveEquiv.symm.surjective a
  refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) (congrArg (track h) ?_) (H U)
  rfl

/-- A transformation over finite pointed sets between excisive functors that is invertible at the
disks is invertible at a manifold with a collar-gluing with finitary pieces whose disc-like sets
all pull back to disjoint unions of Euclidean spaces. -/
theorem isEquivalenceEdge_track_pt_of_diskPreimages (hF : IsExcisive n q F)
    (hG : IsExcisive n q G) (h₀ : ι₀ ≫ h = F) (h₁ : ι₁ ≫ h = G)
    (hb : h ≫ q = fst _ _ ≫ MfldOp.proj n)
    (hdisk : ∀ x ∈ (DiskOp.{u} n).obj (op ⦋0⦌), IsEquivalenceEdge_o (Edge.mk' (track h x)))
    {M : Mfld.{u} n} (f : C(M, ℝ)) (hf : IsCollarGluing n f)
    (hl : IsFinitaryManifold n (f ⁻¹' Set.Ico (-1 : ℝ) 1))
    (hr : IsFinitaryManifold n (f ⁻¹' Set.Ioc (-1 : ℝ) 1))
    (hc : IsFinitaryManifold n ((f ⁻¹' {(0 : ℝ)}) × ℝ))
    (hU : ∀ U : Set ℝ, IsExcisive.IsDiscLike U →
      ∃ m : ℕ, Nonempty ((f ⁻¹' U) ≃ₜ Fin m × EuclideanSpace ℝ (Fin n))) :
    IsEquivalenceEdge_o (Edge.mk' (track h (MfldOp.pt M))) :=
  isEquivalenceEdge_track_pt_of_preimages hF hG h₀ h₁ hb f hf hl hr hc fun U =>
    hdisk _ ((InfinityCat.vertex_mem_fullSubcomplex_iff _).2 fun _ => hU _ U.down.2.1)

end HomologyTheories

end
