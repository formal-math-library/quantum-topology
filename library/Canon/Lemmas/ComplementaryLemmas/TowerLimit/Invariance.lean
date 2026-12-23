import Canon.Lemmas.ComplementaryLemmas.TowerLimit.HomotopyEqualizer
import Canon.Topology.Category.TopCat.Limits.GraphDiagram
import Mathlib.Topology.Homotopy.Contractible

/-!
# Homotopy invariance of homotopy limits over graphs

Natural maps between two diagrams of spaces over a graph induce a map of the homotopy limits.  It is
a homotopy equivalence if each of the natural maps is one.  So the homotopy limit of a diagram of
contractible spaces is contractible.
-/

universe u u₁ v₁

open CategoryTheory ContinuousMap unitInterval

namespace ComplementaryLemmas

variable {Γ : Type u₁} [Quiver.{v₁} Γ] {X Y : Γ ⥤q TopCat.{u}} {Z : Type*} [TopologicalSpace Z]

/-- A map into the homotopy limit is continuous if its points are and its paths are jointly
continuous in the parameter and the time. -/
theorem continuous_homotopyLimit {h : Z → TopCat.HomotopyLimit X}
    (hpt : ∀ v, Continuous fun z => (h z).pt v)
    (hpath : ∀ ⦃v w : Γ⦄ (e : v ⟶ w), Continuous fun q : Z × I => (h q.1).path e q.2) :
    Continuous h :=
  continuous_induced_rng.2 ((continuous_pi hpt).prodMk (continuous_pi fun _ => continuous_pi
    fun _ => continuous_pi fun e => (ContinuousMap.mk _ (hpath e.down)).curry.continuous))

theorem continuous_homotopyLimit_data :
    Continuous fun p : TopCat.HomotopyLimit X =>
      ((p.pt, fun _ _ e => (p.path e.down).toContinuousMap) :
        (∀ v, X.obj v) × ∀ (v w : Γ) (_ : PLift (v ⟶ w)), C(I, X.obj w)) :=
  continuous_induced_dom

theorem continuous_homotopyLimit_pt (v : Γ) :
    Continuous fun p : TopCat.HomotopyLimit X => p.pt v :=
  (continuous_apply v).comp (continuous_fst.comp continuous_homotopyLimit_data)

theorem continuous_homotopyLimit_path {v w : Γ} (e : v ⟶ w) :
    Continuous fun q : TopCat.HomotopyLimit X × I => q.1.path e q.2 := by
  have h := continuous_pi_iff.1 (continuous_pi_iff.1 (continuous_pi_iff.1 (continuous_snd.comp
    (continuous_homotopyLimit_data (X := X))) v) w) ⟨e⟩
  exact (h.comp continuous_fst).eval continuous_snd

/-- Points of the homotopy limit are equal if their points and their paths are. -/
theorem homotopyLimit_ext {p q : TopCat.HomotopyLimit X} (hpt : ∀ v, p.pt v = q.pt v)
    (hpath : ∀ ⦃v w : Γ⦄ (e : v ⟶ w) (t : I), p.path e t = q.path e t) : p = q := by
  obtain ⟨a, γ⟩ := p
  obtain ⟨b, δ⟩ := q
  obtain rfl : a = b := funext hpt
  congr
  funext v w e
  exact Path.ext (funext (hpath e))

section HomotopyEqualizer

variable (X)

/-- The images of the points of the vertices along the edges. -/
def edgeSource : C(∀ v, X.obj v, ∀ e : Σ v w : Γ, PLift (v ⟶ w), X.obj e.2.1) where
  toFun x e := (X.map e.2.2.down).hom (x e.1)
  continuous_toFun := continuous_pi fun e =>
    (X.map e.2.2.down).hom.continuous.comp (continuous_apply e.1)

/-- The points of the targets of the edges. -/
def edgeTarget : C(∀ v, X.obj v, ∀ e : Σ v w : Γ, PLift (v ⟶ w), X.obj e.2.1) where
  toFun x e := x e.2.1
  continuous_toFun := continuous_pi fun e => continuous_apply e.2.1

/-- The homotopy limit over a graph is the homotopy equaliser of the two maps from the product over
the vertices to the product over the edges. -/
def homotopyLimitHomeomorph :
    TopCat.HomotopyLimit X ≃ₜ HomotopyEqualizer (edgeSource X) (edgeTarget X) where
  toFun p := ⟨p.pt, ⟨fun t e => p.path e.2.2.down t, continuous_pi fun e =>
    (p.path e.2.2.down).continuous⟩, funext fun e => (p.path e.2.2.down).source,
    funext fun e => (p.path e.2.2.down).target⟩
  invFun p := ⟨p.pt, fun v w e => ⟨⟨fun t => p.path t ⟨v, w, ⟨e⟩⟩,
    (continuous_apply _).comp p.path.continuous⟩, congrFun p.source _, congrFun p.target _⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (HomotopyEqualizer.lift (f := edgeSource X) (g := edgeTarget X)
    ⟨fun p : TopCat.HomotopyLimit X => p.pt, continuous_pi continuous_homotopyLimit_pt⟩
    ⟨fun q e => q.1.path e.2.2.down q.2, continuous_pi fun _ => continuous_homotopyLimit_path _⟩
    (fun p => funext fun e => (p.path e.2.2.down).source)
    fun p => funext fun e => (p.path e.2.2.down).target).continuous
  continuous_invFun := continuous_homotopyLimit
    (fun v => (continuous_apply v).comp HomotopyEqualizer.continuous_pt)
    fun _ _ _ => (continuous_apply _).comp
      (HomotopyEqualizer.continuous_eval continuous_fst continuous_snd)

end HomotopyEqualizer

/-- The map of homotopy limits over a graph that natural maps of the diagrams induce. -/
def homotopyLimitMap (φ : ∀ v, C(X.obj v, Y.obj v))
    (hφ : ∀ ⦃v w : Γ⦄ (e : v ⟶ w) (x : X.obj v),
      φ w ((X.map e).hom x) = (Y.map e).hom (φ v x)) :
    C(TopCat.HomotopyLimit X, TopCat.HomotopyLimit Y) where
  toFun p := ⟨fun v => φ v (p.pt v), fun _ w e =>
    ((p.path e).map (φ w).continuous).cast (hφ e _).symm rfl⟩
  continuous_toFun := continuous_homotopyLimit
    (fun v => (φ v).continuous.comp (continuous_homotopyLimit_pt v))
    fun _ w e => (φ w).continuous.comp (continuous_homotopyLimit_path e)

theorem isHomotopyEquiv_homeomorph {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    (e : P ≃ₜ Q) : IsHomotopyEquiv (e : C(P, Q)) :=
  ⟨e.symm, homotopic_of_eq e.symm_apply_apply, homotopic_of_eq e.apply_symm_apply⟩

theorem isHomotopyEquiv_piMap {ι : Type*} {P Q : ι → Type*} [∀ i, TopologicalSpace (P i)]
    [∀ i, TopologicalSpace (Q i)] {f : ∀ i, C(P i, Q i)} (hf : ∀ i, IsHomotopyEquiv (f i)) :
    IsHomotopyEquiv (ContinuousMap.piMap f) := by
  choose g h₁ h₂ using hf
  exact ⟨.piMap g, .piMap h₁, .piMap h₂⟩

/-- **Homotopy limits over graphs are homotopy invariant.**  Natural homotopy equivalences of two
diagrams induce a homotopy equivalence of the homotopy limits. -/
theorem isHomotopyEquiv_homotopyLimitMap {φ : ∀ v, C(X.obj v, Y.obj v)}
    (hφ : ∀ ⦃v w : Γ⦄ (e : v ⟶ w) (x : X.obj v), φ w ((X.map e).hom x) = (Y.map e).hom (φ v x))
    (h : ∀ v, IsHomotopyEquiv (φ v)) : IsHomotopyEquiv (homotopyLimitMap φ hφ) := by
  have H := HomotopyEqualizer.isHomotopyEquiv_map (f := edgeSource X) (g := edgeTarget X)
    (f' := edgeSource Y) (g' := edgeTarget Y) (α := .piMap φ)
    (β := .piMap fun e : Σ v w : Γ, PLift (v ⟶ w) => φ e.2.1)
    (fun x => funext fun e => hφ e.2.2.down (x e.1)) (fun _ => rfl) (isHomotopyEquiv_piMap h)
    (isHomotopyEquiv_piMap fun e => h e.2.1)
  exact isHomotopyEquiv_of_homotopic (isHomotopyEquiv_comp
    (isHomotopyEquiv_homeomorph (homotopyLimitHomeomorph Y).symm)
    (isHomotopyEquiv_comp H (isHomotopyEquiv_homeomorph (homotopyLimitHomeomorph X))))
    (homotopic_of_eq fun _ => rfl)

/-- The homotopy limit over a graph of a diagram of contractible spaces is contractible. -/
theorem contractibleSpace_homotopyLimit [∀ v, ContractibleSpace (X.obj v)] :
    ContractibleSpace (TopCat.HomotopyLimit X) := by
  let P : Γ ⥤q TopCat.{u} := { obj := fun _ => TopCat.of PUnit, map := fun _ => 𝟙 _ }
  have h : ∀ v, IsHomotopyEquiv (.const _ PUnit.unit : C(X.obj v, P.obj v)) := by
    intro v
    obtain ⟨e⟩ := ContractibleSpace.hequiv (X.obj v) PUnit.{u + 1}
    exact ⟨e.invFun, e.left_inv, e.right_inv⟩
  obtain ⟨g, h₁, h₂⟩ := isHomotopyEquiv_homotopyLimitMap (Y := P) (fun _ _ _ _ => rfl) h
  have : Unique (TopCat.HomotopyLimit P) :=
    { default := ⟨fun _ => PUnit.unit, fun _ _ _ => Path.refl _⟩
      uniq := fun p => homotopyLimit_ext (fun _ => rfl) fun _ _ _ _ => rfl }
  exact HomotopyEquiv.contractibleSpace ⟨_, g, h₁, h₂⟩

end ComplementaryLemmas
