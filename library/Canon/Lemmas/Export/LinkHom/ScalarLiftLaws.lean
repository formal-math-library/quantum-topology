/-
Identities, composites and the scalars of lifts of formal chain maps.
-/
import Canon.Export.LinkHom.ScalarLift
import Canon.Lemmas.BarNatan.MovieCompEntry
import Canon.Lemmas.Export.LinkHom.BracketEntries
import Canon.Lemmas.Export.LinkHom.ClosedCurlScalars
import Canon.Lemmas.Export.LinkHom.ConjEntry

/-!
# Lifts up to a given scalar compose

The identity is one times the lift of the identity and the scalars of composable lifts multiply.
On the closed curl over the Gaussian integers the scalar is determined.

## Main results

* `Export.isScalarLift_id`, `Export.IsScalarLift.comp`
* `Export.ClosedCurl.isScalarLift_id_iff`
-/

set_option backward.isDefEq.respectTransparency false

open CategoryTheory BarNatan ClarkMorrisonWalker

namespace Export

variable {R : Type} [CommRing R] {ω : Rˣ} {X Y Z : OrientedTangleDiagram []}

variable {κ : FormalComparison R ω X} {κ' : FormalComparison R ω Y} {κ'' : FormalComparison R ω Z}

/-- **Lifts of entries compose**, and their scalars multiply. -/
theorem IsEntryLift.comp {c d : R} {φ : recordComplex R ω X ⟶ recordComplex R ω Y}
    {ψ : recordComplex R ω Y ⟶ recordComplex R ω Z}
    {f : ∀ (a : X.State) (b : Y.State), Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing b)}
    {g : ∀ (b : Y.State) (e : Z.State), Cob3l.of (Y.smoothing b) ⟶ Cob3l.of (Z.smoothing e)}
    (h : IsEntryLift κ κ' c φ f) (h' : IsEntryLift κ' κ'' d ψ g) :
    IsEntryLift κ κ'' (c * d) (φ ≫ ψ) (compEntry f g) := fun a b => by
  have e : ∀ t, chainEntry φ a t ≫ chainEntry ψ t b =
      (c * d) • conjEntry κ κ'' a b (f a t ≫ g t b) := fun t => by
    rw [h, h', conjEntry_comp κ κ' κ'']
    exact (Linear.smul_comp _ _ _ _ _ _).trans
      ((congrArg (c • ·) (Linear.comp_smul _ _ _ _ _ _)).trans (smul_smul _ _ _))
  rw [chainEntry_comp_eq_sum]
  refine Eq.trans ?_ (congrArg ((c * d) • ·) (map_sum (conjEntry κ κ'' a b) _ _)).symm
  rw [Finset.smul_sum]
  refine ((Finset.sum_congr rfl fun t _ => (e t).symm).trans
    (Finset.sum_subset (Finset.subset_univ _) fun t _ ht => ?_)).symm
  rw [chainEntry_eq_zero φ fun h => ht ((mem_cubeLayer_iff _ _ _).2 (by
    rw [stateHeight_toCode, stateHeight_toCode] at h
    omega)), Limits.zero_comp]

/-- **Lifts of chain maps compose**, and their scalars multiply. -/
theorem IsScalarLift.comp {so : LinearOrder X.State} {so' : LinearOrder Y.State}
    {so'' : LinearOrder Z.State} {c d : R} {φ : recordComplex R ω X ⟶ recordComplex R ω Y}
    {ψ : recordComplex R ω Y ⟶ recordComplex R ω Z}
    {p : (toKob 0).obj (khovanovBracket X Fin.instLinearOrder so) ⟶
      (toKob 0).obj (khovanovBracket Y Fin.instLinearOrder so')}
    {q : (toKob 0).obj (khovanovBracket Y Fin.instLinearOrder so') ⟶
      (toKob 0).obj (khovanovBracket Z Fin.instLinearOrder so'')}
    (h : IsScalarLift κ κ' c φ p) (h' : IsScalarLift κ' κ'' d ψ q) :
    IsScalarLift κ κ'' (c * d) (φ ≫ ψ) (p ≫ q) := by
  obtain ⟨f, hf, rfl, hφ⟩ := h
  obtain ⟨g, hg, rfl, hψ⟩ := h'
  exact ⟨_, _, bracketMap_comp hf hg so so' so'', hφ.comp hψ⟩

/-- Carried through a comparison and its multiple by `v`, a formal identity is `v` times the
identity. -/
theorem conjEntry_cubeDelta_self {κ κ' : FormalComparison R ω X} {v : R} {a : X.State}
    (hκ : (κ'.iso a).hom = v • (κ.iso a).hom) :
    conjEntry κ κ' a a (cubeDelta (fun u => Cob3l.of (X.smoothing u)) a a) = v • 𝟙 _ := by
  have e : (Cob3l.toDotted R 0 ⋙ alternatingFunctor R ω).map
      (cubeDelta (fun u => Cob3l.of (X.smoothing u)) a a) = 𝟙 _ :=
    (congrArg (Cob3l.toDotted R 0 ⋙ alternatingFunctor R ω).map (cubeDelta_self _ a)).trans
      ((Cob3l.toDotted R 0 ⋙ alternatingFunctor R ω).map_id _)
  refine (congrArg ((κ.iso a).inv ≫ ·) ((congrArg₂ (· ≫ ·) e hκ).trans
    (Category.id_comp _))).trans ((Linear.comp_smul _ _ _ _ _ _).trans ?_)
  exact congrArg (v • ·) (Iso.inv_hom_id _)

/-- Between a comparison and its multiple by `v` the identity is `c` times the lift of the
identity entries if `c` is inverse to `v`. -/
theorem isEntryLift_id {κ κ' : FormalComparison R ω X} {v c : R}
    (hκ : ∀ s, (κ'.iso s).hom = v • (κ.iso s).hom) (hc : c * v = 1) :
    IsEntryLift κ κ' c (𝟙 _) (cubeDelta fun u => Cob3l.of (X.smoothing u)) := by
  intro a b
  by_cases h : a = b
  · subst h
    refine (chainEntry_id_self a).trans (Eq.trans ?_ (congrArg (c • ·)
      (conjEntry_cubeDelta_self (hκ a))).symm)
    exact ((smul_smul c v _).trans (by rw [hc, one_smul])).symm
  · refine (chainEntry_id_of_ne h).trans (Eq.trans ?_ (congrArg (c • conjEntry κ κ' a b ·)
      (cubeDelta_of_ne _ h)).symm)
    rw [map_zero, smul_zero]

/-- Between a comparison and its multiple by `v` the identity is `c` times the lift of the
identity if `c` is inverse to `v`. -/
theorem isScalarLift_id {κ κ' : FormalComparison R ω X} {so : LinearOrder X.State} {v c : R}
    (hκ : ∀ s, (κ'.iso s).hom = v • (κ.iso s).hom) (hc : c * v = 1) :
    IsScalarLift κ κ' (so := so) (so' := so) c (𝟙 _) (𝟙 _) :=
  ⟨_, isChainMap_cubeDelta_self X, (bracketMap_cubeDelta so _).symm, isEntryLift_id hκ hc⟩

namespace ClosedCurl

/-- **The scalar of a lift is determined** on the closed curl over the Gaussian integers: between a
comparison and its multiple by `v` the identity is `c` times the lift of the identity exactly for
`c` inverse to `v`. -/
theorem isScalarLift_id_iff {κ κ' : FormalComparison GaussianInt gaussianI curl} {v c : GaussianInt}
    {so : LinearOrder curl.State} (hκ : ∀ s, (κ'.iso s).hom = v • (κ.iso s).hom) :
    IsScalarLift κ κ' (so := so) (so' := so) c (𝟙 _) (𝟙 _) ↔ c * v = 1 := by
  refine ⟨fun ⟨f, hf, e, h⟩ => ?_, isScalarLift_id hκ⟩
  let s := curlState false
  have hs : f s s = cubeDelta (fun u => Cob3l.of (curl.smoothing u)) s s :=
    entry_eq_of_bracketMap_eq (e.symm.trans (bracketMap_cubeDelta so
      (isChainMap_cubeDelta_self curl)).symm) rfl
  have e := (chainEntry_id_self s).symm.trans ((h s s).trans (congrArg (c • ·)
    ((congrArg (conjEntry κ κ' s s) hs).trans (conjEntry_cubeDelta_self (hκ s)))))
  refine (sub_eq_zero.1 (eq_zero_of_smul_id_state s (c := 1 - c * v) ?_)).symm
  have e' := congrArg (fun z => (κ.iso s).hom ≫ z ≫ (κ.iso s).inv) e
  simp only [smul_smul, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
    Iso.hom_inv_id] at e'
  rw [sub_smul, one_smul, sub_eq_zero]
  exact e'

end ClosedCurl

end Export
