import Canon.Lemmas.Topology.CofibredCube
import Canon.Lemmas.Topology.PairHomotopy
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.Homotopy.Path

/-!
# Homotopy equivalences between spaces with cofibred base points

A homotopy equivalence between path-connected spaces whose base points are cofibred is homotopic to
a homotopy equivalence of pointed spaces.

## Main results

* `Checks.ClassifyingSpace.exists_comp_basedHomotopic_id`: a based map that is freely homotopic to
  the identity has a left inverse up to based homotopy.
* `Checks.ClassifyingSpace.nonempty_basedHomotopyEquiv_of_homotopyEquiv`: the statement above.
-/

open ContinuousMap Set Topology unitInterval

namespace Checks.ClassifyingSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A map can be moved along a path that starts at its value at a cofibred point. -/
theorem exists_homotopic_apply_eq {x₀ : X} (hx : Cofibred ({x₀} : Set X)) (f : C(X, Y)) {y : Y}
    (γ : Path (f x₀) y) : ∃ F : C(X × I, Y), (∀ x, F (x, 0) = f x) ∧ ∀ t, F (x₀, t) = γ t := by
  obtain ⟨F, h0, hA, -⟩ := hx.exists_extension f
    (⟨fun p => γ p.2, by fun_prop⟩ : C(({x₀} : Set X) × I, Y)) fun ⟨a, ha⟩ => by
      obtain rfl : a = x₀ := ha
      exact γ.source
  exact ⟨F, h0, fun t => hA ⟨x₀, rfl⟩ t⟩

/-- The end of a homotopy is homotopic to its start. -/
theorem homotopic_of_cylinder {f g : C(X, Y)} (F : C(X × I, Y)) (h0 : ∀ x, F (x, 0) = f x)
    (h1 : ∀ x, F (x, 1) = g x) : f.Homotopic g :=
  ⟨⟨F.comp prodSwap, h0, h1⟩⟩

/-- A based map that is freely homotopic to the identity has a left inverse up to based homotopy,
when the base point is cofibred. -/
theorem exists_comp_basedHomotopic_id {x₀ : X} (hx : Cofibred ({x₀} : Set X)) {k : C(X, X)}
    (hk : k x₀ = x₀) (h : k.Homotopic (.id X)) :
    ∃ k' : C(X, X), k' x₀ = x₀ ∧ k'.Homotopic (.id X) ∧
      BasedHomotopic (k'.comp k) (.id X) x₀ x₀ := by
  obtain ⟨F⟩ := h
  let α : Path x₀ x₀ := ⟨⟨fun t => F (t, x₀), by fun_prop⟩, (F.apply_zero x₀).trans hk,
    F.apply_one x₀⟩
  obtain ⟨K, hK0, hKα⟩ := exists_homotopic_apply_eq hx (.id X) α
  let k' : C(X, X) := ⟨fun x => K (x, 1), by fun_prop⟩
  have hk' : k' x₀ = x₀ := (hKα 1).trans α.target
  refine ⟨k', hk', (homotopic_of_cylinder K hK0 fun _ => rfl).symm, ?_⟩
  -- the homotopy back along the extension and forward along the given one
  let B : Homotopy (k'.comp k) k := ⟨⟨fun p => K (k p.2, σ p.1), by fun_prop⟩,
    fun x => congrArg (fun t => K (k x, t)) symm_zero,
    fun x => (congrArg (fun t => K (k x, t)) symm_one).trans (hK0 _)⟩
  let J := B.trans F
  have hJ : ∀ s, J (s, x₀) = (α.symm.trans α) s := fun s => by
    rw [Homotopy.trans_apply, Path.trans_apply]
    split_ifs
    · change K (k x₀, _) = _
      rw [hk]
      exact hKα _
    · rfl
  -- at the base point it is a path followed by its reverse, which contracts
  let N := (Path.Homotopy.reflSymmTrans α).symm
  let A : Set (X × I) := univ ×ˢ {0, 1} ∪ {x₀} ×ˢ univ
  have hA : Cofibred A := hx.prod cofibred_endpoints
  classical
  let G : (X × I) × I → X := fun q => if q.1.1 = x₀ then N (q.2, q.1.2) else J (q.1.2, q.1.1)
  have hG₀ : ∀ q : (X × I) × I, q.1.1 ∈ ({x₀} : Set X) → G q = N (q.2, q.1.2) := fun q hq =>
    if_pos hq
  have hG₁ : ∀ q : (X × I) × I, q.1.2 ∈ ({0, 1} : Set I) → G q = J (q.1.2, q.1.1) := by
    rintro ⟨⟨x, s⟩, t⟩ hs
    by_cases hxx : x = x₀
    · subst hxx
      refine (if_pos rfl).trans (Eq.trans ?_ (hJ s).symm)
      rcases hs with rfl | rfl
      · exact (N.source t).trans (Path.source _).symm
      · exact (N.target t).trans (Path.target _).symm
    · exact if_neg hxx
  have hG : ContinuousOn G (A ×ˢ univ) := by
    rw [union_prod]
    have h1 : Continuous fun q : (X × I) × I => J (q.1.2, q.1.1) := by fun_prop
    have h2 : Continuous fun q : (X × I) × I => N (q.2, q.1.2) := by fun_prop
    exact ContinuousOn.union_of_isClosed (h1.continuousOn.congr fun q hq => hG₁ q hq.1.2)
      (h2.continuousOn.congr fun q hq => hG₀ q hq.1.1)
      ((isClosed_univ.prod cofibred_endpoints.isClosed).prod isClosed_univ)
      ((hx.isClosed.prod isClosed_univ).prod isClosed_univ)
  obtain ⟨L, -, hLA, -⟩ := hA.exists_extension (J.toContinuousMap.comp prodSwap)
    (⟨fun q => G (q.1.1, q.2), hG.comp_continuous (by fun_prop) fun q => ⟨q.1.2, mem_univ _⟩⟩)
    fun a => by
      obtain ⟨⟨x, s⟩, ha⟩ := a
      by_cases hxx : x = x₀
      · subst hxx
        exact (hG₀ _ (mem_singleton _)).trans ((N.apply_zero s).trans (hJ s).symm)
      · exact if_neg hxx
  refine homotopicOfPairs_of_map ⟨fun p => L ((p.2, p.1), 1), by fun_prop⟩ (fun x => ?_)
    (fun x => ?_) ?_
  · exact (hLA ⟨(x, 0), Or.inl ⟨mem_univ _, Or.inl rfl⟩⟩ 1).trans
      ((hG₁ _ (Or.inl rfl)).trans (J.apply_zero x))
  · exact (hLA ⟨(x, 1), Or.inl ⟨mem_univ _, Or.inr rfl⟩⟩ 1).trans
      ((hG₁ _ (Or.inr (mem_singleton _))).trans (J.apply_one x))
  · rintro t x rfl
    exact (hLA ⟨(x, t), Or.inr ⟨rfl, mem_univ _⟩⟩ 1).trans
      ((hG₀ _ (mem_singleton _)).trans (N.apply_one t))

/-- A based map that is a homotopy equivalence is a homotopy equivalence of pointed spaces, when
the base points are cofibred. -/
theorem exists_basedHomotopyEquiv_of_map {x₀ : X} {y₀ : Y} (hx : Cofibred ({x₀} : Set X))
    (hy : Cofibred ({y₀} : Set Y)) (f : C(X, Y)) (hf : f x₀ = y₀) (g : C(Y, X))
    (hgf : (g.comp f).Homotopic (.id X)) (hfg : (f.comp g).Homotopic (.id Y)) :
    ∃ e : BasedHomotopyEquiv x₀ y₀, e.toFun.1 = f := by
  subst hf
  obtain ⟨F⟩ := id hgf
  obtain ⟨K, hK0, hKα⟩ := exists_homotopic_apply_eq hy g
    (⟨⟨fun t => F (t, x₀), by fun_prop⟩, F.apply_zero x₀, F.apply_one x₀⟩ : Path (g (f x₀)) x₀)
  let g' : C(Y, X) := ⟨fun y => K (y, 1), by fun_prop⟩
  have hg' : g' (f x₀) = x₀ := (hKα 1).trans (F.apply_one x₀)
  have hgg' : g'.Homotopic g := (homotopic_of_cylinder K hK0 fun _ => rfl).symm
  obtain ⟨k₁, hk₁, hk₁', h₁⟩ := exists_comp_basedHomotopic_id hx (k := g'.comp f) hg'
    ((hgg'.comp (.refl f)).trans hgf)
  let g₁ : C(Y, X) := k₁.comp g'
  have hg₁ : g₁ (f x₀) = x₀ := (congrArg k₁ hg').trans hk₁
  obtain ⟨k₂, hk₂, -, h₂⟩ := exists_comp_basedHomotopic_id hy (k := f.comp g₁) (congrArg f hg₁)
    ((Homotopic.comp (.refl f) ((hk₁'.comp (.refl g')).trans hgg')).trans hfg)
  refine ⟨⟨⟨f, rfl⟩, ⟨g₁, hg₁⟩, h₁, ?_⟩, rfl⟩
  have ha : MapsTo (f.comp g₁) {f x₀} {f x₀} := by
    rintro _ rfl
    exact congrArg f hg₁
  have hg : MapsTo g₁ {f x₀} {x₀} := by
    rintro _ rfl
    exact hg₁
  have hk : MapsTo (k₂.comp f) {x₀} {f x₀} := by
    rintro _ rfl
    exact hk₂
  have e₁ : BasedHomotopic (f.comp g₁) ((k₂.comp (f.comp g₁)).comp (f.comp g₁)) (f x₀) (f x₀) :=
    homotopicOfPairs_comp_right _ ha h₂.symm
  have e₂ : BasedHomotopic ((k₂.comp (f.comp g₁)).comp (f.comp g₁)) (k₂.comp (f.comp g₁))
      (f x₀) (f x₀) :=
    homotopicOfPairs_comp_left _ hk (homotopicOfPairs_comp_right _ hg h₁)
  exact e₁.trans (e₂.trans h₂)

/-- **Homotopy equivalent spaces are homotopy equivalent as pointed spaces**, when they are
path-connected and the base points are cofibred. -/
theorem nonempty_basedHomotopyEquiv_of_homotopyEquiv [PathConnectedSpace Y] {x₀ : X} {y₀ : Y}
    (hx : Cofibred ({x₀} : Set X)) (hy : Cofibred ({y₀} : Set Y)) (e : HomotopyEquiv X Y) :
    Nonempty (BasedHomotopyEquiv x₀ y₀) := by
  obtain ⟨F, hF0, hF⟩ := exists_homotopic_apply_eq hx e.toFun
    (PathConnectedSpace.somePath (e.toFun x₀) y₀)
  let f : C(X, Y) := ⟨fun x => F (x, 1), by fun_prop⟩
  have hf : f.Homotopic e.toFun := (homotopic_of_cylinder F hF0 fun _ => rfl).symm
  obtain ⟨e', -⟩ := exists_basedHomotopyEquiv_of_map hx hy f ((hF 1).trans (Path.target _)) e.invFun
    ((Homotopic.comp (.refl e.invFun) hf).trans e.left_inv)
    ((hf.comp (.refl e.invFun)).trans e.right_inv)
  exact ⟨e'⟩

end Checks.ClassifyingSpace
