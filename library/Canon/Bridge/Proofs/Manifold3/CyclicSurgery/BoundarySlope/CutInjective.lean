/-
Maps of collared sets that never turn back are injective on fundamental groups.
-/
import Canon.Other.Proofs.Lemmas.Topology.InjectiveUnion
import Canon.Other.Proofs.Manifold.ThreeManifold.Incompressible
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Map

/-!
# Maps of collared sets without turns

A map of one space with a collared set into another gives a map of the trees of the two sets.
When no path off the first set from a side of it back to the same side becomes, in the second
space, a path in the second set without already being one in the first, the map of trees has no
folds. If moreover the first set is injective in the second space, so is the whole map.

## Main results

* `CyclicSurgery.injective_map_of_noTurn`: such a map is injective on fundamental groups.
-/

open Set Topology
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk

namespace CyclicSurgery

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]

/-- The map of pieces commutes with loops. -/
theorem piece_map_smul {A : Set X} {B : Set M} (f : C(X, M)) (hf : MapsTo f A B) {x₀ : X}
    (g : FundamentalGroup X x₀) (v : Canon.Piece x₀ A) :
    Canon.Piece.map f hf (g • v) =
      FundamentalGroup.map f x₀ g • Canon.Piece.map f hf v := by
  obtain ⟨x, hx, p, rfl⟩ := v.exists_of
  rw [Canon.Piece.smul_of, Canon.Piece.map_of, Canon.Piece.map_of, Canon.Piece.smul_of,
    Canon.quotient_map_trans, ← map_inv]
  rfl

/-- A map of collared sets is injective on fundamental groups when the first set is not empty and
is injective in the second space, and no path off the first set between points on one side of it
turns back in the second set unless it does so in the first. -/
theorem injective_map_of_noTurn [T2Space X] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    [T2Space M] [PathConnectedSpace M] [LocallyPathConnectedSpace M]
    (hlocX : ∀ x : X, ∃ N ∈ 𝓝 x, ∀ (a : X) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a))
    (hlocM : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a))
    (D : Canon.TwoSidedCut X) (C : Canon.TwoSidedCut M) (f : C(X, M))
    (hne : D.surface.Nonempty)
    (hS : MapsTo f D.surface C.surface) (hc : MapsTo f D.surfaceᶜ C.surfaceᶜ)
    (hcol : ∀ (s : D.surface) t, f (D.collar (s, t)) = C.collar (⟨f s, hS s.2⟩, t))
    (hcirc : ∀ s : D.surface, Function.Injective
      (FundamentalGroup.map (f.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(D.surface, X))) s))
    (hturn : ∀ a : ℝ, a = 1 ∨ a = -1 → ∀ (s s' : D.surface)
      (η : Path (D.collar (s, a)) (D.collar (s', a))), (∀ t, η t ∉ D.surface) →
      ∀ ζ : Path (f s) (f s'), (∀ t, ζ t ∈ C.surface) →
        qmk ζ = ((D.out s a).trans ((qmk η).trans (D.out s' a).symm)).map f →
        ∃ ξ : Path (s : X) s', (∀ t, ξ t ∈ D.surface) ∧
          qmk ξ = (D.out s a).trans ((qmk η).trans (D.out s' a).symm))
    (x₀ : X) : Function.Injective (FundamentalGroup.map f x₀) := by
  have key : ∀ (a : ℝ) (ha : a ≠ 0), (a = 1 ∨ a = -1) → ∀ e e' : Canon.Piece x₀ D.surface,
      Canon.Piece.map f hS e = Canon.Piece.map f hS e' → D.side ha e = D.side ha e' → e = e' := by
    intro a ha ha1 e e' hmap hside
    obtain ⟨s, hs, p, rfl⟩ := e.exists_of
    obtain ⟨s', hs', p', rfl⟩ := e'.exists_of
    rw [D.side_of, D.side_of, Canon.Piece.of_eq_of_iff] at hside
    obtain ⟨η, hη, hη'⟩ := hside
    rw [Canon.Piece.map_of, Canon.Piece.map_of, Canon.Piece.of_eq_of_iff] at hmap
    obtain ⟨ζ, hζ, hζ'⟩ := hmap
    have hp : p' = p.trans ((D.out ⟨s, hs⟩ a).trans
        ((qmk η).trans (D.out ⟨s', hs'⟩ a).symm)) := by
      have h := congrArg (fun r => r.trans (D.out ⟨s', hs'⟩ a).symm) hη'
      simpa [Path.Homotopic.Quotient.trans_assoc] using h
    obtain ⟨ξ, hξ, hξ'⟩ := hturn a ha1 ⟨s, hs⟩ ⟨s', hs'⟩ η hη ζ hζ (by
      rw [hp, Canon.quotient_map_trans] at hζ'
      have h := congrArg (fun r => ((p.map f).symm).trans r) hζ'
      simpa [← Path.Homotopic.Quotient.trans_assoc] using h.symm)
    exact Canon.Piece.of_eq_of_iff.2 ⟨ξ, hξ, by rw [hξ']; exact hp⟩
  have hinj : ∀ u v : Canon.Piece x₀ D.surfaceᶜ,
      Canon.Piece.map f hc u = Canon.Piece.map f hc v → u = v := by
    intro u v h
    refine D.apply_eq_of_map_compl_eq C f hlocX hlocM hS hc hcol id (fun _ _ h => congrArg _ h)
      (fun e e' he hor => ?_) h
    have hee : e = e' := hor.elim
      (fun hm => key (-1) (neg_ne_zero.2 one_ne_zero) (.inr rfl) e e' he hm)
      (fun hp => key 1 one_ne_zero (.inl rfl) e e' he hp)
    subst hee
    exact ⟨rfl, rfl⟩
  rw [injective_iff_map_eq_one]
  intro g hg
  have hfix : ∀ u : Canon.Piece x₀ D.surfaceᶜ, g • u = u := fun u =>
    hinj _ _ (by rw [piece_map_smul, hg, one_smul])
  obtain ⟨x, hx⟩ := hne
  let p : Quotient x₀ x := qmk (PathConnectedSpace.somePath x₀ x)
  have he : g • Canon.Piece.of hx p = Canon.Piece.of hx p :=
    D.ends_injective hlocX (by rw [D.minus_smul, hfix]) (by rw [D.plus_smul, hfix])
  rw [Canon.Piece.smul_of, Canon.Piece.of_eq_of_iff] at he
  obtain ⟨η, hη, hη'⟩ := he
  let l : Path (⟨x, hx⟩ : D.surface) ⟨x, hx⟩ :=
    ⟨⟨fun t => ⟨η t, hη t⟩, η.continuous.subtype_mk _⟩, Subtype.ext η.source,
      Subtype.ext η.target⟩
  have hg' : (g⁻¹.toPath : Quotient x₀ x₀).map f = .refl (f x₀) := by
    have : FundamentalGroup.map f x₀ g⁻¹ = 1 := by rw [map_inv, hg, inv_one]
    exact this
  have hηf : (qmk η).map f = .refl (f x) := by
    have h := congrArg (fun r => r.map f) hη'
    simp only [Canon.quotient_map_trans, hg', Path.Homotopic.Quotient.refl_trans] at h
    have h' := congrArg (fun r => ((p.map f).symm).trans r) h
    simpa [← Path.Homotopic.Quotient.trans_assoc] using h'.symm
  have hl : qmk l = .refl (⟨x, hx⟩ : D.surface) :=
    (Canon.fundamentalGroup_map_injective_iff _ _).1 (hcirc ⟨x, hx⟩) _ (by
      rw [← Path.Homotopic.Quotient.mk_map]
      exact hηf)
  have hη1 : qmk η = .refl x := by
    have := congrArg (fun r => r.map (⟨Subtype.val, continuous_subtype_val⟩ : C(D.surface, X))) hl
    exact this
  rw [hη1, Path.Homotopic.Quotient.trans_refl] at hη'
  have hgi : g⁻¹ = 1 := by
    have h := congrArg (fun r => r.trans p.symm) hη'
    simp [Path.Homotopic.Quotient.trans_assoc] at h
    exact h.symm
  exact inv_eq_one.1 hgi


/-- A path in the collar at one height is, with the fibres at its ends, the path in the set below
it. -/
theorem out_trans_push (C : Canon.TwoSidedCut M) {s s' : C.surface} (ζ : Path s s') (a : ℝ) :
    (C.out s a).trans ((qmk ((ζ.prod (Path.refl a)).map C.isOpenEmbedding.continuous)).trans
        (C.out s' a).symm) = qmk (ζ.map continuous_subtype_val) := by
  rw [← Path.Homotopic.Quotient.trans_assoc, C.out_trans_collar,
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl]
  rfl

/-- The image of the fibre from a point of the first set is the fibre from its image. -/
theorem map_out (D : Canon.TwoSidedCut X) (C : Canon.TwoSidedCut M) (f : C(X, M))
    (hS : MapsTo f D.surface C.surface)
    (hcol : ∀ (s : D.surface) t, f (D.collar (s, t)) = C.collar (⟨f s, hS s.2⟩, t))
    (s : D.surface) (a : ℝ) :
    (D.out s a).map f = (C.out ⟨f s, hS s.2⟩ a).cast rfl (hcol s a) := by
  rw [D.out_eq, C.out_eq, ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  exact congrArg qmk (Path.ext (funext fun u => by
    simp [Canon.TwoSidedCut.fibrePath_apply, hcol]))

/-- A map of collared sets is injective on fundamental groups when the first set is not empty and
is injective in the second space, what is off the second set is injective in its space, and a
path off the first set between points on one side of it is a path of the first set whenever its
image, off the second set, is a path along that set at the same height. -/
theorem injective_map_of_noTurn_compl [T2Space X] [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] [T2Space M] [PathConnectedSpace M] [LocallyPathConnectedSpace M]
    (hlocX : ∀ x : X, ∃ N ∈ 𝓝 x, ∀ (a : X) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a))
    (hlocM : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a))
    (D : Canon.TwoSidedCut X) (C : Canon.TwoSidedCut M) (f : C(X, M))
    (hne : D.surface.Nonempty)
    (hS : MapsTo f D.surface C.surface) (hc : MapsTo f D.surfaceᶜ C.surfaceᶜ)
    (hcol : ∀ (s : D.surface) t, f (D.collar (s, t)) = C.collar (⟨f s, hS s.2⟩, t))
    (hcompl : Canon.IsPi1Injective C.surfaceᶜ)
    (hcirc : ∀ s : D.surface, Function.Injective
      (FundamentalGroup.map (f.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(D.surface, X))) s))
    (hturn : ∀ a : ℝ, a = 1 ∨ a = -1 → ∀ (s s' : D.surface)
      (η : Path (D.collar (s, a)) (D.collar (s', a))), (∀ t, η t ∉ D.surface) →
      ∀ ζ : Path (⟨f s, hS s.2⟩ : C.surface) ⟨f s', hS s'.2⟩,
        (∃ h : Path.Homotopy ((η.map f.continuous).cast (hcol s a).symm (hcol s' a).symm)
            ((ζ.prod (Path.refl a)).map C.isOpenEmbedding.continuous), ∀ q, h q ∉ C.surface) →
        ∃ ξ : Path (s : X) s', (∀ t, ξ t ∈ D.surface) ∧
          qmk ξ = (D.out s a).trans ((qmk η).trans (D.out s' a).symm))
    (x₀ : X) : Function.Injective (FundamentalGroup.map f x₀) := by
  refine injective_map_of_noTurn hlocX hlocM D C f hne hS hc hcol hcirc ?_ x₀
  intro a ha s s' η hη ζ hζ heq
  let ζ₀ : Path (⟨f s, hS s.2⟩ : C.surface) ⟨f s', hS s'.2⟩ :=
    ⟨⟨fun t => ⟨ζ t, hζ t⟩, ζ.continuous.subtype_mk _⟩, Subtype.ext ζ.source,
      Subtype.ext ζ.target⟩
  have ha0 : a ≠ 0 := by rcases ha with rfl | rfl <;> norm_num
  let P := (η.map f.continuous).cast (hcol s a).symm (hcol s' a).symm
  let Q := (ζ₀.prod (Path.refl a)).map C.isOpenEmbedding.continuous
  have hP : ∀ t, P t ∈ C.surfaceᶜ := fun t => hc (hη t)
  have hQ : ∀ t, Q t ∈ C.surfaceᶜ := fun t h => ha0 (C.collar_mem_surface_iff.1 h)
  have hPQ : qmk P = qmk Q := by
    have h1 : qmk ζ = (C.out ⟨f s, hS s.2⟩ a).trans
        ((qmk Q).trans (C.out ⟨f s', hS s'.2⟩ a).symm) := (out_trans_push C ζ₀ a).symm
    have h2 : ((D.out s a).trans ((qmk η).trans (D.out s' a).symm)).map f =
        (C.out ⟨f s, hS s.2⟩ a).trans ((qmk P).trans (C.out ⟨f s', hS s'.2⟩ a).symm) := by
      rw [Canon.quotient_map_trans, Canon.quotient_map_trans, map_out D C f hS hcol]
      have hsym : (D.out s' a).symm.map f = ((D.out s' a).map f).symm := by
        induction (D.out s' a) using Path.Homotopic.Quotient.ind with | mk r => ?_
        rfl
      rw [hsym, map_out D C f hS hcol, ← Path.Homotopic.Quotient.mk_map]
      generalize (C.out ⟨f s, hS s.2⟩ a) = o
      generalize (C.out ⟨f s', hS s'.2⟩ a) = o'
      induction o using Path.Homotopic.Quotient.ind with | mk o => ?_
      induction o' using Path.Homotopic.Quotient.ind with | mk o' => ?_
      simp only [← Path.Homotopic.Quotient.mk_cast, ← Path.Homotopic.Quotient.mk_symm,
        ← Path.Homotopic.Quotient.mk_trans]
      exact congrArg qmk (Path.ext (funext fun u => by
        simp only [Path.trans_apply, Path.symm_apply, Path.cast_coe, Path.map_coe, P,
          Function.comp_apply]))
    rw [h1, h2] at heq
    have h := congrArg (fun r => ((C.out ⟨f s, hS s.2⟩ a).symm.trans r).trans
      (C.out ⟨f s', hS s'.2⟩ a)) heq
    simp only [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans] at h
    simpa [Path.Homotopic.Quotient.trans_assoc] using h.symm
  let p₀ : Path (⟨_, hP 0⟩ : ↥C.surfaceᶜ) ⟨_, hP 1⟩ :=
    ⟨⟨fun t => ⟨P t, hP t⟩, P.continuous.subtype_mk _⟩, rfl, rfl⟩
  let q₀ : Path (⟨_, hP 0⟩ : ↥C.surfaceᶜ) ⟨_, hP 1⟩ :=
    ⟨⟨fun t => ⟨Q t, hQ t⟩, Q.continuous.subtype_mk _⟩,
      Subtype.ext (Q.source.trans P.source.symm), Subtype.ext (Q.target.trans P.target.symm)⟩
  have hloop : (p₀.trans q₀.symm).Homotopic (Path.refl _) := by
    refine Path.Homotopic.Quotient.eq.1 ((Canon.fundamentalGroup_map_injective_iff _ _).1
      (hcompl _) (qmk (p₀.trans q₀.symm)) ?_)
    rw [← Path.Homotopic.Quotient.mk_map, Path.map_trans, Path.Homotopic.Quotient.mk_trans]
    have e : qmk (p₀.map continuous_subtype_val) = qmk (q₀.map continuous_subtype_val) := by
      have hp : p₀.map continuous_subtype_val = P.cast P.source P.target :=
        Path.ext rfl
      have hq : q₀.map continuous_subtype_val = Q.cast P.source P.target :=
        Path.ext rfl
      rw [hp, hq]
      exact (Path.Homotopic.Quotient.mk_cast P _ _).trans
        ((congrArg (fun r => Path.Homotopic.Quotient.cast r P.source P.target) hPQ).trans
          (Path.Homotopic.Quotient.mk_cast Q _ _).symm)
    have hs : qmk ((q₀.symm).map continuous_subtype_val) =
        (qmk (q₀.map continuous_subtype_val)).symm := rfl
    erw [e, hs, Path.Homotopic.Quotient.trans_symm]
  have hpq : p₀.Homotopic q₀ := by
    have h := congrArg (fun r => r.trans (qmk q₀)) (Path.Homotopic.Quotient.eq.2 hloop)
    simp [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc] at h
    exact Path.Homotopic.Quotient.eq.1 h
  obtain ⟨H⟩ := hpq
  exact hturn a ha s s' η hη ζ₀ ⟨
    { toContinuousMap := ⟨fun q => (H q : M), continuous_subtype_val.comp H.continuous⟩
      map_zero_left := fun t => congrArg Subtype.val (H.apply_zero t)
      map_one_left := fun t => congrArg Subtype.val (H.apply_one t)
      prop' := fun u t ht => congrArg Subtype.val (H.prop' u t ht) },
    fun q => (H q).2⟩

end CyclicSurgery
