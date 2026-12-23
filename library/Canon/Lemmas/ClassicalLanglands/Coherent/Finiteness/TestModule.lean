import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.Devissage
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Qcqs

/-!
# Test modules as direct images from integral schemes

Let `g : Y ⟶ X` be a quasi-compact and quasi-separated morphism from a reduced scheme into the
closure of a point `η`. A direct image along `g` vanishes outside the closure of `η` and is killed
by the prime of `η`; it is nonzero at `η` as soon as some section near `η` restricts to zero on no
nonempty open set.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isTestModule_pushforward`.
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (g : Y ⟶ X) (L : Y.Modules)

/-- A direct image vanishes at the points outside a closed set containing the image. -/
theorem supportedIn_pushforward {W : Set X} (hW : IsClosed W) (hg : Set.range g ⊆ W) :
    SupportedIn ((pushforward g).obj L) W := by
  intro x hx a
  obtain ⟨U, hxU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq _ a
  let U' : X.Opens := U ⊓ ⟨Wᶜ, hW.isOpen_compl⟩
  have hxU' : x ∈ U' := ⟨hxU, hx⟩
  rw [← TopCat.Presheaf.germ_res_apply _ (homOfLE (inf_le_left : U' ≤ U)) x hxU' s]
  convert map_zero (TopCat.Presheaf.germ ((pushforward g).obj L).presheaf U' x hxU').hom
  refine TopCat.Presheaf.section_ext ⟨L.presheaf, L.isSheaf⟩ (g ⁻¹ᵁ U') _ 0 fun y hy => ?_
  exact absurd (hg ⟨y, rfl⟩) hy.2

/-- A function in the prime of a point kills a direct image from a reduced scheme that lies over
the closure of the point. -/
theorem smul_pushforward_eq_zero [IsReduced Y] {η : X} (hg : Set.range g ⊆ closure {η})
    {V : X.Opens} (hV : IsAffineOpen V) (hη : η ∈ V) {h : Γ(X, V)}
    (hh : h ∈ (hV.primeIdealOf ⟨η, hη⟩).asIdeal) (n : Γ((pushforward g).obj L, V)) :
    h • n = 0 := by
  have h0 : g.app V h = 0 := by
    refine eq_zero_of_basicOpen_eq_bot _ (eq_bot_iff.mpr fun y hy => ?_)
    rw [← Scheme.preimage_basicOpen] at hy
    have hsp : η ⤳ g y := specializes_iff_mem_closure.mpr (hg ⟨y, rfl⟩)
    exact absurd (hsp.mem_open (X.basicOpen h).isOpen hy)
      fun hη' => (notMem_primeIdealOf_iff hV hη h).mpr hη' hh
  change g.app V h • (show Γ(L, g ⁻¹ᵁ V) from n) = 0
  rw [h0, zero_smul]

/-- A direct image from a reduced scheme over the closure of `η` is a test module at `η` if its
sections over affine opens are finitely generated, it has the property, and over some
neighbourhood of `η` it has a section that restricts to zero on no nonempty open set. -/
theorem isTestModule_pushforward [IsReduced Y] [QuasiCompact g] [QuasiSeparated g]
    [L.IsQuasicoherent] (P : ObjectProperty X.Modules) {η : X}
    (hrange : Set.range g ⊆ closure {η}) (hη : η ∈ Set.range g)
    (hfin : HasFiniteSections ((pushforward g).obj L)) (hP : P ((pushforward g).obj L))
    {V : X.Opens} (hηV : η ∈ V) {W : Y.Opens} (hW : g ⁻¹ᵁ V ≤ W) (e : Γ(L, W))
    (he : ∀ (W' : Y.Opens) (h : W' ≤ W), W' ≠ ⊥ → L.res h e ≠ 0) :
    IsTestModule P ((pushforward g).obj L) η where
  coherent := ⟨isQuasicoherent_pushforward_obj g, hfin⟩
  prop := hP
  supported := supportedIn_pushforward g L isClosed_closure hrange
  not_isZeroAt h := by
    let n : Γ((pushforward g).obj L, V) := L.res hW e
    obtain ⟨V', hηV', i, _, hn⟩ := TopCat.Presheaf.germ_eq _ η hηV hηV n 0
      ((h _).trans (map_zero (TopCat.Presheaf.germ ((pushforward g).obj L).presheaf V η hηV).hom).symm)
    have hz : L.res ((Opens.map g.base).monotone i.le) (L.res hW e) = 0 :=
      hn.trans (map_zero _)
    rw [res_res] at hz
    refine he _ _ (fun hbot => ?_) hz
    obtain ⟨y, rfl⟩ := hη
    have hy : y ∈ g ⁻¹ᵁ V' := hηV'
    rw [hbot] at hy
    exact hy.elim
  exists_killed := by
    obtain ⟨U, hU, hηU⟩ := exists_isAffineOpen_mem η
    exact ⟨U, hU, hηU, fun h hh n => smul_pushforward_eq_zero g L hrange hU hηU hh n⟩

end AlgebraicGeometry.Scheme.Modules
