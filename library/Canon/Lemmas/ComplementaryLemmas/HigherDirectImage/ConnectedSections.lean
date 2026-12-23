import Canon.Lemmas.ComplementaryLemmas.HigherDirectImage.LeastNeighbourhood

/-!
# Constant sheaves over connected open sets

## Main results

* `ComplementaryLemmas.bijective_frame_sec`: over a connected open set the sections of a constant sheaf are
  its values.
* `ComplementaryLemmas.isConstant_pushforward`: the direct image of a constant sheaf is constant if the
  preimages of the least neighbourhoods are connected.
* `ComplementaryLemmas.not_exact_of_disjoint`: a constant sheaf has first cohomology on the union of two
  connected open sets with disconnected intersection.
-/

universe u

open CategoryTheory Limits Opposite TopologicalSpace Topology TopCat.Sheaf TopCat.Sheaf.Microlocal

noncomputable section

namespace ComplementaryLemmas

variable {k : Type u} [Field k] {X Y : TopCat.{u}}

/-- A section of a constant sheaf over a connected open set has the same value at all points. -/
theorem frame_value_eq {F : X.Sheaf (ModuleCat.{u} k)} (φ : Frame F ⊤) {V : Opens X}
    (hV : IsPreconnected (V : Set X)) (s : F.presheaf.obj (op V)) {x y : X} (hx : x ∈ V)
    (hy : y ∈ V) : (φ.equiv x trivial).symm (F.presheaf.germ V x hx s) =
      (φ.equiv y trivial).symm (F.presheaf.germ V y hy s) := by
  have := isPreconnected_iff_preconnectedSpace.1 hV
  let f : V → φ.fiber := fun z ↦ (φ.equiv z trivial).symm (F.presheaf.germ V z z.2 s)
  have hf : IsLocallyConstant f := (IsLocallyConstant.iff_exists_open f).2 fun z ↦ by
    obtain ⟨N, hN, hN', hz, a, ha⟩ := φ.exists_germ_eq_sec s z z.2 trivial
    have hfa (w : V) (hw : w.1 ∈ N) : f w = a := by
      rw [LinearEquiv.symm_apply_eq]
      exact ha w hw
    exact ⟨Subtype.val ⁻¹' N, N.isOpen.preimage continuous_subtype_val, hz, fun w hw ↦
      (hfa w hw).trans (hfa z hz).symm⟩
  exact hf.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩

/-- Over a nonempty connected open set the sections of a constant sheaf are its values. -/
theorem bijective_frame_sec {F : X.Sheaf (ModuleCat.{u} k)} (φ : Frame F ⊤) {V : Opens X}
    (hV : IsConnected (V : Set X)) :
    Function.Bijective (φ.sec ≫ F.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op) := by
  obtain ⟨⟨x, hx⟩, hV⟩ := hV
  have hgerm (a : φ.fiber) (y : X) (hy : y ∈ V) :
      F.presheaf.germ V y hy ((φ.sec ≫ F.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op) a) =
        φ.equiv y trivial a :=
    F.presheaf.germ_res_apply (homOfLE (le_top : V ≤ ⊤)) y hy (φ.sec a)
  refine ⟨fun a b h ↦ (φ.equiv x trivial).injective ?_, fun s ↦
    ⟨(φ.equiv x trivial).symm (F.presheaf.germ V x hx s), TopCat.Presheaf.section_ext F _ _ _
      fun y hy ↦ ?_⟩⟩
  · rw [← hgerm a x hx, h, hgerm]
  · rw [hgerm, frame_value_eq φ hV s hx hy, LinearEquiv.apply_symm_apply]

/-- If every point has a least neighbourhood and the preimages of these are connected, then the
direct image of a constant sheaf is constant. -/
theorem isConstant_pushforward (f : X ⟶ Y) {F : X.Sheaf (ModuleCat.{u} k)} (φ : Frame F ⊤)
    (h : ∀ y : Y, ∃ V : Opens Y, y ∈ V ∧ (∀ W : Opens Y, y ∈ W → V ≤ W) ∧
      IsConnected (f ⁻¹' V)) :
    ((pushforward (ModuleCat.{u} k) f).obj F).IsConstant (Opens.grothendieckTopology Y) := by
  let G := (pushforward (ModuleCat.{u} k) f).obj F
  let σ : φ.fiber ⟶ G.presheaf.obj (op ⊤) := φ.sec
  refine isConstant_of_frame_top ⟨φ.fiber, σ, fun y _ ↦ ?_⟩
  obtain ⟨V, hy, hV, hc⟩ := h y
  have h1 : IsIso (σ ≫ G.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (bijective_frame_sec φ hc)
  have h2 := isIso_germ hy hV G
  rw [← G.presheaf.germ_res (homOfLE (le_top : V ≤ ⊤)) y hy, ← Category.assoc]
  exact IsIso.comp_isIso

/-- A constant sheaf has first cohomology on the union of two connected open sets whose intersection
is disconnected. -/
theorem not_exact_of_disjoint {F : X.Sheaf (ModuleCat.{u} k)} (φ : Frame F ⊤) [Nontrivial φ.fiber]
    (I : InjectiveResolution F) {V W A B : Opens X} (hV : IsPreconnected (V : Set X))
    (hW : IsPreconnected (W : Set X)) (hAB : V ⊓ W = A ⊔ B) (hd : A ⊓ B = ⊥) {p q : X} (hp : p ∈ A)
    (hq : q ∈ B) : ¬ ((I.cocomplex.sc' 0 1 2).map (sectionsOver k (V ⊔ W))).Exact := fun h ↦ by
  obtain ⟨a, ha⟩ := exists_ne (0 : φ.fiber)
  let s : F.obj.obj (op A) := F.presheaf.map (homOfLE (le_top : A ≤ ⊤)).op (φ.sec a)
  obtain ⟨σ, hσ, hσ'⟩ := exists_resSection_eq F s (0 : F.obj.obj (op B))
    (TopCat.Presheaf.section_ext F _ _ _ fun x hx ↦ (hd.le hx).elim)
  obtain ⟨x, y, hxy⟩ := exists_resSection_sub_eq I h (F.resSection hAB.le σ)
  have hres {U U' : Opens X} (i : U' ≤ U) (z : X) (hz : z ∈ U') (t : F.obj.obj (op U)) :
      F.presheaf.germ U' z hz (F.resSection i t) = F.presheaf.germ U z (i hz) t :=
    F.presheaf.germ_res_apply (homOfLE i) z hz t
  have hval (z : X) (hz : z ∈ V ⊓ W) : (φ.equiv z trivial).symm (F.presheaf.germ V z hz.1 x) -
      (φ.equiv z trivial).symm (F.presheaf.germ W z hz.2 y) =
        (φ.equiv z trivial).symm (F.presheaf.germ (A ⊔ B) z (hAB.le hz) σ) := by
    rw [← hres hAB.le z hz σ, ← hxy, map_sub, map_sub, hres, hres]
  have hpa := hval p (hAB.ge (Or.inl hp))
  have hqa := hval q (hAB.ge (Or.inr hq))
  rw [← hres le_sup_left p hp, hσ, show F.presheaf.germ A p hp s = φ.equiv p trivial a from
    F.presheaf.germ_res_apply _ p hp _, LinearEquiv.symm_apply_apply] at hpa
  rw [← hres le_sup_right q hq, hσ', map_zero, map_zero] at hqa
  refine ha (hpa.symm.trans (Eq.trans ?_ hqa))
  rw [frame_value_eq φ hV x (hAB.ge (Or.inl hp)).1 (hAB.ge (Or.inr hq)).1,
    frame_value_eq φ hW y (hAB.ge (Or.inl hp)).2 (hAB.ge (Or.inr hq)).2]

end ComplementaryLemmas
