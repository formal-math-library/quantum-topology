import Canon.Lemmas.DerivedGeometry.AffineMorphism.LeftFibration
import Canon.Lemmas.DerivedGeometry.AffineStack.EtaleDescent
import Canon.Lemmas.DerivedGeometry.LocallyTrivialPoints
import Canon.Lemmas.DerivedGeometry.Sieves.EtaleCobaseChange
import Canon.Lemmas.DerivedGeometry.Sieves.EtaleDescent
import Canon.Lemmas.InfinityCat.ColimitSkeleta.LeftFibrationSlices
import Canon.Lemmas.InfinityCat.Filtered.LeftKan
import Canon.Lemmas.InfinityCat.LeftFibrationWeakPushout
import Canon.Lemmas.InfinityCat.LocallyContractibleFibres
import Canon.Lemmas.InfinityCat.RestrictsPullback

/-!
# Strong initiality is étale local on an affine base

Let `x` be a strongly initial vertex of a left fibration `L` over animated algebras, `x ⟶ B` an
edge over an étale covering and `T` a left fibration over `L` with étale descent.  A vertex `t` of
`T` is strongly initial if the mapping spaces out of it to the points under `B` are contractible:
every point has an étale covering by such points, and the mapping spaces satisfy descent.

## Main results

* `DerivedGeometry.isStronglyInitial_of_locally`: the criterion.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial MonoidalCategory CartesianMonoidalCategory
  Opposite SSet InfinityCat
open InfinityCat.LeftLocalization hiding edgeClass

noncomputable section

namespace SSet.Edge.CompStruct

variable {S : SSet.{u}}

/-- A triangle stays one when its last vertex is replaced by an equal one. -/
theorem nonempty_ofEq {a b c c' : S _⦋0⦌} (hc : c = c') {f : Edge a b} {g : Edge b c}
    {h : Edge a c} (s : CompStruct f g h) :
    Nonempty (CompStruct f (g.ofEq rfl hc) (h.ofEq rfl hc)) := by
  subst hc
  exact ⟨s⟩

end SSet.Edge.CompStruct

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **Strong initiality is étale local.**  A vertex of a left fibration with étale descent over an
affine is strongly initial if the mapping spaces out of it to the points under an étale covering
of the affine are contractible. -/
theorem isStronglyInitial_of_locally (hE : InfinityCat.IsEquivalence (toAnimated k))
    {L : SSet.{u + 1}} {π : L ⟶ animatedAlgebras k} (hπ : leftFibrations π) {x : L _⦋0⦌}
    (hx : IsStronglyInitial x) {T : SSet.{u + 1}} {q : T ⟶ L} (hq : leftFibrations q)
    (hT : HasEtaleDescent (Over.mk (q ≫ π))) {B : L _⦋0⦌} (e : SSet.Edge x B)
    (he : π.app _ e.edge ∈ etaleCoverings k) {t : T _⦋0⦌}
    (h : ∀ y : T _⦋0⦌, Nonempty (SSet.Edge B (q.app _ y)) →
      (MorphismProperty.monomorphisms SSet.{u + 1}).rlp
        (pullback.snd (altSlice.forget (SSet.const t : Δ[0] ⟶ T))
          (SSet.const y : Δ[0] ⟶ T))) :
    IsStronglyInitial t := by
  have := animatedAlgebras.quasicategory k
  have := hπ.innerFibration
  have : Quasicategory L := quasicategory_of_innerFibration π
  have hqπ : leftFibrations (q ≫ π) :=
    MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hq hπ
  have := hq.innerFibration
  have : Quasicategory T := quasicategory_of_innerFibration q
  let σ := altSlice.forget (SSet.const t : Δ[0] ⟶ T)
  have hσ : leftFibrations σ := altSlice.leftFibrations_forget _
  let W : Over (animatedAlgebras k : SSet.{u + 1}) := Over.mk (σ ≫ q ≫ π)
  let M : Over (animatedAlgebras k : SSet.{u + 1}) := Over.mk (q ≫ π)
  -- the slice under `t` is the stack of points of an algebra
  have hx' : (SSet.const t : Δ[0] ⟶ T) ≫ q ≫ π = SSet.const ((q ≫ π).app _ t) :=
    SSet.const_comp _ _
  let r : W ⟶ (Prestack.Spec ((q ≫ π).app _ t)).obj :=
    Over.homMk (altSlice.postcomp (q ≫ π) hx') (altSlice.postcomp_forget (q ≫ π) hx')
  have hr := altSlice.trivialFibrations_postcomp_vertex hqπ t hx'
  have htriv : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp σ := by
    refine leftFibrations.rlp_monomorphisms_of_locally (W := W) (M := M)
      (MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hσ hqπ) hqπ
      (Over.homMk σ rfl) hσ fun y => ?_
    let ζ := (q ≫ π).app _ y
    obtain ⟨a⟩ := hx.nonempty_edge (q.app _ y)
    obtain ⟨d, α', hα, hα', ⟨β, hβ⟩, -⟩ :=
      exists_isEtale_cobaseChange hE (e.map π) (a.map π) he.1 he.2
    obtain ⟨v, hv, hvα⟩ := exists_sliceEdge_eq (s := ζ) α'
    subst hv
    obtain rfl : α' = sliceEdge v := SSet.Edge.ext hvα.symm
    have hid := isStronglyInitial_identityArrow ζ
    obtain ⟨b, hb, hby⟩ := leftFibrations.exists_map_of_isStronglyInitial hqπ (sliceEnd ζ) hid y
      (sliceEnd_identityArrow ζ).symm
    refine ⟨_, _, subι (sliceEnd ζ) (sieve fun _ : Unit => v),
      inferInstanceAs (Mono (Subcomplex.ι _)), Over.homMk b hb, identityArrow ζ,
      Restricts.of_trivialFibration r (leftFibrations_of_trivialFibrations hr) hr
        (HasEtaleDescent.restricts_sieve hE (altSlice.leftFibrations_forget _)
          (Prestack.hasEtaleDescent_spec hE _) v hα hα'),
      HasEtaleDescent.restricts_sieve hE hqπ hT v hα hα',
      SSet.yonedaEquiv_symm_zero (identityArrow ζ) ▸ hid.leftAnodyne, hby, fun s => ?_⟩
    -- the image of `v` is under `B`
    obtain ⟨ε⟩ := hid.nonempty_edge v
    obtain ⟨h₁⟩ := nonempty_compStruct_upper ε
    obtain ⟨h₂⟩ := nonempty_compStruct_lower ε
    have hz : π.app _ (q.app _ (b.app _ v)) = (sliceEnd ζ).app _ v :=
      congrArg (fun φ => φ.app _ v) hb
    let γ : SSet.Edge (q.app _ y) (q.app _ (b.app _ v)) :=
      ((ε.map b).map q).ofEq (congrArg (q.app _) hby) rfl
    obtain ⟨c, ⟨hc⟩⟩ := InfinityCat.exists_compStruct a γ
    obtain ⟨hc'⟩ := (hc.map π).nonempty_ofEq hz
    have hγ : SSet.Truncated.HomotopyCategory.homMk ((γ.map π).ofEq rfl hz).toTruncated =
        SSet.Truncated.HomotopyCategory.homMk (sliceEdge v).toTruncated := by
      have hu := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨h₁⟩
      have hl := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨h₂⟩
      replace hl := ((congrArg (· ≫ _) (SSet.Truncated.HomotopyCategory.homMk_id _)).trans
        (Category.id_comp _)).symm.trans hl
      have hi := edgeClass_comp_eqToHom (sliceEdge (identityArrow ζ)) (SSet.Edge.id ζ)
        (sliceEdge_identityArrow ζ) rfl (sliceEnd_identityArrow ζ)
      have hg := edgeClass_comp_eqToHom (ε.map (sliceEnd ζ)) ((γ.map π).ofEq rfl hz)
        (congrArg (fun φ => φ.app _ ε.edge) hb).symm (sliceEnd_identityArrow ζ) rfl
      simp only [eqToHom_refl] at hi hg
      rw [hl, ← hu]
      refine Eq.trans ?_ (congrArg (SSet.Truncated.HomotopyCategory.homMk _ ≫ ·) hg.symm)
      refine Eq.trans ?_ (Category.assoc _ _ _)
      exact ((congrArg (· ≫ _) (hi.trans (SSet.Truncated.HomotopyCategory.homMk_id _))).trans
        (Category.id_comp _)).symm
    obtain ⟨β', rfl⟩ := TwoCells.exists_homMk_eq β
    obtain ⟨hs⟩ := (TwoCells.nonempty_compStruct_iff (e.map π) β' ((c.map π).ofEq rfl hz)).2
      (hβ.trans ((congrArg (SSet.Truncated.HomotopyCategory.homMk _ ≫ ·) hγ.symm).trans
        ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨hc'⟩)))
    obtain ⟨τ, hτ₂, hτ₁, -⟩ :=
      hπ.exists_triangle e.edge c.edge hs.simplex (e.src_eq.trans c.src_eq.symm) hs.d₂ hs.d₁
    let d₁ : SSet.Edge B (q.app _ (b.app _ v)) := SSet.Edge.mk (L.δ 0 τ)
      ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) τ).symm.trans
        ((congrArg (L.δ 0) hτ₂).trans e.tgt_eq))
      ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ).symm.trans
        ((congrArg (L.δ 0) hτ₁).trans c.tgt_eq))
    obtain ⟨_, ⟨d₂⟩⟩ := (vertex_mem_fullSubcomplex_iff _).1 s.2
    exact h _ ⟨(InfinityCat.exists_compStruct d₁ ((d₂.map b).map q)).choose⟩
  have hid := (isStronglyInitial_app_iff_of_trivialFibration htriv _).2
    (HomInitial.isStronglyInitial_identity t)
  rwa [show σ.app (op ⦋0⦌) _ = t from SSet.yonedaEquiv_const t] at hid

end DerivedGeometry

end
