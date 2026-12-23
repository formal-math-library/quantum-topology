import Canon.DerivedGeometry.Descent
import Canon.Lemmas.FoundationalLemmas.Cofinal.Basic
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.HigherCat.KanEdge
import Canon.Lemmas.InfinityCat.LocalFibrewise
import Canon.Lemmas.InfinityCat.RightAnodyne
import Canon.Lemmas.InfinityCat.UniversalMapRestriction

/-!
# Locality along an empty diagram

A right fibration that is local along a map from an empty diagram to a diagram with a last vertex
has exactly one point over this vertex, up to a path.

## Main results

* `ComplementaryLemmas.exists_edge_of_isLocalAlong_of_isEmpty`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat

noncomputable section

namespace ComplementaryLemmas

variable {B X : SSet.{u}} {q : X ⟶ B}

/-- Let a right fibration be local along a map from an empty diagram to a diagram `T'`, and let `T'`
have a cone to the point `b` that is constant at the vertex `k`.  Then there is a point over `b`,
and any two such points are connected by a path over `b`. -/
theorem exists_edge_of_isLocalAlong_of_isEmpty (hr : InfinityCat.IsRightFibration q) {T T' : Over B}
    (g : T ⟶ T') (hT : IsEmpty (T.left _⦋0⦌)) (hg : SSet.IsLocalAlong g (Over.mk q)) {b : B _⦋0⦌}
    (H : T'.left ⊗ Δ[1] ⟶ B) (h₀ : ι₀ ≫ H = T'.hom) (h₁ : ι₁ ≫ H = SSet.const b)
    (k : T'.left _⦋0⦌) (hk : lift (SSet.const k) (𝟙 Δ[1]) ≫ H = SSet.const b) :
    (∃ x, q.app _ x = b) ∧ ∀ x y, q.app _ x = b → q.app _ y = b →
      ∃ e : Edge x y, q.app _ e.edge = B.σ 0 b := by
  have := FoundationalLemmas.Cofinal.kanComplex_mapOver hr T'.hom
  have := FoundationalLemmas.Cofinal.kanComplex_mapOver hr T.hom
  have hE : InfinityCat.IsEquivalence (mapOver.precomp g.left (Over.w g) q) :=
    (isLocalAlong_iff_isEquivalence_precomp g (Over.mk q)).1 hg
  have hπ := ((isEquivalence_iff_isWeakEquivalence _).1 hE).bijective_mapπ₀
  let v₀ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hb : T'.hom.app _ k = b :=
    (congrArg (fun φ => φ.app _ k) h₀).symm.trans
      ((congrArg (fun z => H.app (op ⦋0⦌) (z, v₀)) (InfinityCat.const_app_vertex k v₀).symm).trans
        ((congrArg (fun φ : Δ[1] ⟶ B => φ.app (op ⦋0⦌) v₀) hk).trans
          (InfinityCat.const_app_vertex b v₀)))
  refine ⟨?_, fun x y hx hy => ?_⟩
  · -- the empty family comes from a family over the whole diagram
    have : IsEmpty ((T.left ⊗ Δ[0] : SSet.{u}) _⦋0⦌) := ⟨fun z => isEmptyElim z.1⟩
    obtain ⟨o⟩ := nonempty_hom_of_isEmpty (X := T.left ⊗ Δ[0]) X
    obtain ⟨z, -⟩ := hπ.2 (π₀.mk ⟨o, hom_ext_of_isEmpty_vertex _ _⟩)
    obtain ⟨m, rfl⟩ := π₀.mk_surjective z
    refine ⟨m.1.app (op ⦋0⦌) (k, stdSimplex.obj₀Equiv.symm 0), ?_⟩
    exact (congrArg (fun φ => φ.app (op ⦋0⦌) (k, stdSimplex.obj₀Equiv.symm 0)) m.2).trans hb
  · -- lift the cone so that it is constant at `k`
    have lft (x : X _⦋0⦌) (hx : q.app _ x = b) : ∃ f : T'.left ⟶ X, f ≫ q = T'.hom ∧
        f.app _ k = x := by
      have : Mono (SSet.const k : (Δ[0] : SSet.{u}) ⟶ T'.left) :=
        stdSimplex.isTerminalObj₀.mono_from _
      obtain ⟨L, hL, hLk, -⟩ := InfinityCat.exists_homotopy_lift hr
        (SSet.const k : (Δ[0] : SSet.{u}) ⟶ T'.left) H (SSet.const x) (SSet.const x) (by
          have e : (SSet.const k : (Δ[0] : SSet.{u}) ⟶ T'.left) ▷ Δ[1] =
              snd _ _ ≫ lift (SSet.const k) (𝟙 Δ[1]) := by
            rw [comp_lift, Category.comp_id, comp_const]
            exact CartesianMonoidalCategory.hom_ext _ _ ((whiskerRight_fst _ _).trans
              ((comp_const _ _).trans (lift_fst _ _).symm)) ((whiskerRight_snd _ _).trans
                (lift_snd _ _).symm)
          rw [e, Category.assoc, hk, SSet.const_comp, hx, comp_const])
        (by rw [SSet.const_comp, hx, h₁]) (by rw [comp_const, comp_const])
      refine ⟨ι₀ ≫ L, by rw [Category.assoc, hL, h₀], ?_⟩
      let u₀ : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
      let w : (Δ[0] ⊗ Δ[1] : SSet.{u}) _⦋0⦌ := (u₀, v₀)
      exact (congrArg (fun z => L.app (op ⦋0⦌) (z, v₀))
        (InfinityCat.const_app_vertex k u₀).symm).trans
          ((congrArg (fun φ => φ.app (op ⦋0⦌) w) hLk).trans (InfinityCat.const_app_vertex x w))
    obtain ⟨f, hf, hfk⟩ := lft x hx
    obtain ⟨f', hf', hfk'⟩ := lft y hy
    let v (f : T'.left ⟶ X) (hf : f ≫ q = T'.hom) : (mapOver T'.hom q) _⦋0⦌ :=
      ⟨fst _ _ ≫ f, by rw [Category.assoc, hf]⟩
    have hv : π₀.mk (v f hf) = π₀.mk (v f' hf') := hπ.1 (congrArg π₀.mk (Subtype.ext (by
      have : IsEmpty ((T.left ⊗ stdSimplex.obj ⦋0⦌ : SSet.{u}) _⦋0⦌) := ⟨fun z => isEmptyElim z.1⟩
      exact hom_ext_of_isEmpty_vertex _ _)))
    obtain ⟨E⟩ := HigherCat.nonempty_edge_of_π₀_mk_eq _ hv
    let h : T'.left ⊗ Δ[1] ⟶ X := E.edge.1
    refine ⟨Edge.mk (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h)) ?_ ?_, ?_⟩
    · refine (δ_one_component h k).trans (Eq.trans ?_ hfk)
      exact congrArg (fun φ => φ.app (op ⦋0⦌) (k, stdSimplex.obj₀Equiv.symm 0))
        (congrArg Subtype.val E.src_eq)
    · refine (δ_zero_component h k).trans (Eq.trans ?_ hfk')
      exact congrArg (fun φ => φ.app (op ⦋0⦌) (k, stdSimplex.obj₀Equiv.symm 0))
        (congrArg Subtype.val E.tgt_eq)
    · change q.app _ (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h)) = _
      rw [← SSet.yonedaEquiv_comp, Category.assoc, E.edge.2, lift_fst_assoc, SSet.const_comp, hb]
      exact congrArg (fun a : ⦋1⦌ ⟶ ⦋0⦌ => B.map a.op b) (Subsingleton.elim _ _)

end ComplementaryLemmas
