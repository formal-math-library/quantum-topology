/-
Equivariant gluing of two oriented spaces.
-/
import Canon.Lemmas.Duality.OrientationGluing
import Canon.Lemmas.Duality.OrientationSign
import Canon.Lemmas.Duality.Oriented.OpenEmbedding
import Canon.Lemmas.Manifold.OpenGluingDesc
import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Equivariant gluing of two oriented spaces

If a gluing of two spaces commutes with actions of a group, the group acts on the glued space;
if orientations agree on the overlap and are kept by the group, so is the glued orientation.
Whether two orientations agree on an overlap is decided on a connected set which meets every
orbit, so one of them can always be changed by a sign so as to agree.

## Main definitions and results

* `CassonGordon.IsEquivariantGluing`, `CassonGordon.gluedAction`: the action.
* `CassonGordon.exists_units_agree`: the sign which makes two orientations agree.
* `CassonGordon.exists_orientation_glued`: the orientation of the glued space.
-/

open Set Function Topology Manifold AlgebraicTopology

noncomputable section

namespace CassonGordon

section Action

variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {G : Type} [Group G]
  [MulAction G A] [MulAction G B] {D : OpenGluing A B}

/-- The gluing commutes with the actions. -/
structure IsEquivariantGluing (G : Type) [Group G] [MulAction G A] [MulAction G B]
    (D : OpenGluing A B) : Prop where
  /-- The overlap is invariant. -/
  smul_mem : ∀ (g : G), ∀ x ∈ D.U, g • x ∈ D.U
  /-- The gluing map is equivariant. -/
  σ_smul : ∀ (g : G), ∀ x ∈ D.U, D.σ (g • x) = g • D.σ x

/-- An element on the glued space. -/
def gluedSMul (D : OpenGluing A B) (g : G) : D.Space → D.Space :=
  D.desc (fun x => D.inl (g • x)) fun y => D.inr (g • y)

/-- An element on the first space. -/
theorem gluedSMul_inl (g : G) (x : A) : gluedSMul D g (D.inl x) = D.inl (g • x) := rfl

/-- An element on the second space. -/
theorem gluedSMul_inr (h : IsEquivariantGluing G D) (g : G) (y : B) :
    gluedSMul D g (D.inr y) = D.inr (g • y) :=
  D.desc_inr (f := fun x => D.inl (g • x)) (g := fun y => D.inr (g • y))
    (fun x hx => D.inl_eq_inr_iff.2 ⟨h.smul_mem g x hx, h.σ_smul g x hx⟩) y

/-- The action on the glued space. -/
@[reducible]
def gluedAction (h : IsEquivariantGluing G D) : MulAction G D.Space where
  smul := gluedSMul D
  one_smul q := by
    obtain ⟨x | y, rfl⟩ := D.surjective_proj q
    · exact (gluedSMul_inl 1 x).trans (congrArg D.inl (one_smul G x))
    · exact (gluedSMul_inr h 1 y).trans (congrArg D.inr (one_smul G y))
  mul_smul g g' q := by
    obtain ⟨x | y, rfl⟩ := D.surjective_proj q
    · show gluedSMul D (g * g') (D.inl x) = gluedSMul D g (gluedSMul D g' (D.inl x))
      rw [gluedSMul_inl, gluedSMul_inl, gluedSMul_inl, mul_smul]
    · show gluedSMul D (g * g') (D.inr y) = gluedSMul D g (gluedSMul D g' (D.inr y))
      rw [gluedSMul_inr h, gluedSMul_inr h, gluedSMul_inr h, mul_smul]

/-- The action is continuous. -/
theorem continuous_gluedSMul [ContinuousConstSMul G A] [ContinuousConstSMul G B]
    (h : IsEquivariantGluing G D) (g : G) : Continuous (gluedSMul D g) :=
  continuous_iff_continuousAt.2 fun q => by
    obtain ⟨x | y, rfl⟩ := D.surjective_proj q
    · exact (D.isOpenEmbedding_inl.continuousAt_iff (x := x)).1
        (D.continuous_inl.comp (continuous_const_smul g)).continuousAt
    · refine (D.isOpenEmbedding_inr.continuousAt_iff (x := y)).1 (Continuous.continuousAt ?_)
      exact (D.continuous_inr.comp (continuous_const_smul g)).congr fun y =>
        (gluedSMul_inr h g y).symm

/-- An element with no fixed point on the two spaces has none on the glued space. -/
theorem gluedSMul_ne (h : IsEquivariantGluing G D) {g : G} (hA : ∀ x : A, g • x ≠ x)
    (hB : ∀ y : B, g • y ≠ y) (q : D.Space) : gluedSMul D g q ≠ q := by
  obtain ⟨x | y, rfl⟩ := D.surjective_proj q
  · exact fun e => hA x (D.inl_injective ((gluedSMul_inl g x).symm.trans e))
  · exact fun e => hB y (D.inr_injective ((gluedSMul_inr h g y).symm.trans e))

end Action

/-- The two spaces of a pair, by a Boolean. -/
abbrev PairSpace (A B : Type) : Bool → Type
  | true => A
  | false => B

instance {A B : Type} [TopologicalSpace A] [TopologicalSpace B] :
    ∀ i, TopologicalSpace (PairSpace A B i)
  | true => ‹TopologicalSpace A›
  | false => ‹TopologicalSpace B›

/-- Two maps into one space, by a Boolean. -/
def pairFamily {A B X : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]
    (f : C(A, X)) (g : C(B, X)) : ∀ i, C(PairSpace A B i, X)
  | true => f
  | false => g

/-- Two relations on chains, by a Boolean. -/
def pairRelation {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {n : ℕ}
    (P : singularChain A n → A → Prop) (Q : singularChain B n → B → Prop) :
    ∀ i, singularChain (PairSpace A B i) n → PairSpace A B i → Prop
  | true => P
  | false => Q

section Orientation

variable {E A B X : Type} [TopologicalSpace E] [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace X] {n : ℕ} {OA : singularChain A n → A → Prop}
  {OB : singularChain B n → B → Prop}

/-- A map over a map which keeps an orientation keeps the pull-back. -/
theorem mapsOrientation_pullbackOrientation_of_commute {act : C(E, E)} (hact : Injective act)
    (hact' : IsOpenMap act) {a : C(E, A)} {gA : C(A, A)} (hgA : Injective gA)
    (hcomm : ∀ p, a (act p) = gA (a p)) (hO : MapsOrientation gA OA OA) :
    MapsOrientation act (pullbackOrientation a OA) (pullbackOrientation a OA) := by
  refine mapsOrientation_pullbackOrientation_of_forall hact hact'
    (fun x x' e => hgA (by rw [← hcomm, ← hcomm, e])) fun z p hz => ?_
  have e : a.comp act = gA.comp a := ContinuousMap.ext hcomm
  rw [← singularChainPush_comp, e, singularChainPush_comp, hcomm]
  exact hO _ _ hz

/-- **Agreement up to one sign.**  Orientations of two spaces, pulled back to an overlap, differ
by a sign if every point of the overlap is carried into a connected set by maps which keep
both. -/
theorem exists_units_agree [T2Space E] [Nonempty E] [T2Space A] [T2Space B] (hn : n ≠ 0)
    (hOA : IsOrientation OA) (hOB : IsOrientation OB) {a : C(E, A)} {b : C(E, B)}
    (ha : IsOpenEmbedding a) (hb : IsOpenEmbedding b) {S : Set E} (hS : IsPreconnected S)
    (hmove : ∀ p, ∃ f : C(E, E), f p ∈ S ∧
      MapsOrientation f (pullbackOrientation a OA) (pullbackOrientation a OA) ∧
      MapsOrientation f (pullbackOrientation b OB) (pullbackOrientation b OB)) :
    ∃ u : ℤˣ, MapsOrientation b (pullbackOrientation a OA) (signedOrientation u OB) := by
  obtain ⟨u, hu⟩ := exists_eq_signedOrientation (hOA.pullback ha.isLocalHomeomorph)
    (hOB.pullback hb.isLocalHomeomorph) hn hS hmove
  exact ⟨u, hu ▸ (mapsOrientation_pullbackOrientation_self hOB hb.injective).signed u⟩

/-- **The orientation of a union of two open pieces.** -/
theorem exists_orientation_pair {fA : C(A, X)} {fB : C(B, X)} (hfA : IsOpenEmbedding fA)
    (hfB : IsOpenEmbedding fB) (hcov : range fA ∪ range fB = univ) (hOA : IsOrientation OA)
    (hOB : IsOrientation OB)
    (hagree : ∀ x y z z', fA x = fB y → OA z x → OB z' y →
      HomologousRel {fA x}ᶜ (singularChainPush n fA z) (singularChainPush n fB z')) :
    ∃ OX : singularChain X n → X → Prop, IsOrientation OX ∧ MapsOrientation fA OA OX ∧
      MapsOrientation fB OB OX ∧
      ∀ h : C(X, X), Injective h → ∀ (hA : C(A, A)) (hB : C(B, B)), h.comp fA = fA.comp hA →
        h.comp fB = fB.comp hB → MapsOrientation hA OA OA → MapsOrientation hB OB OB →
          MapsOrientation h OX OX := by
  let f := pairFamily fA fB
  let P := pairRelation OA OB
  have hP : ∀ i, IsOrientation (P i) := by rintro (_ | _); exacts [hOB, hOA]
  have hf : ∀ i, IsOpenEmbedding (f i) := by rintro (_ | _); exacts [hfB, hfA]
  have hc : OrientationsAgree f P := by
    rintro (_ | _) (_ | _) x y z z' e hz hz'
    · have e' : fB x = fB y := e
      obtain rfl := hfB.injective e'
      have h := (hOB.homologousRel hz hz').singularChainPush_compl (f := fB) hfB.injective
      rwa [image_singleton] at h
    · have e' : fB x = fA y := e
      have h := hagree y x z' z e'.symm hz' hz
      rw [← e'] at h
      exact h.symm
    · exact hagree x y z z' e hz hz'
    · have e' : fA x = fA y := e
      obtain rfl := hfA.injective e'
      have h := (hOA.homologousRel hz hz').singularChainPush_compl (f := fA) hfA.injective
      rwa [image_singleton] at h
  have hOX : IsOrientation (gluedOrientation f P) := isOrientation_gluedOrientation hf
    (fun q => (hcov.ge (mem_univ q)).elim (fun ⟨x, e⟩ => ⟨true, x, e⟩) fun ⟨y, e⟩ => ⟨false, y, e⟩)
    hP hc
  have hA' : MapsOrientation fA OA (gluedOrientation f P) :=
    mapsOrientation_gluedOrientation (f := f) (O := P) true
  have hB' : MapsOrientation fB OB (gluedOrientation f P) :=
    mapsOrientation_gluedOrientation (f := f) (O := P) false
  refine ⟨_, hOX, hA', hB', fun h hh hA hB eA eB hgA hgB => ?_⟩
  refine mapsOrientation_gluedOrientation_of_forall hh hOX fun i => ?_
  rcases i with _ | _
  · intro z x hz
    show gluedOrientation f P (singularChainPush n (h.comp fB) z) (h.comp fB x)
    rw [eB, singularChainPush_comp]
    exact hB' _ _ (hgB z x hz)
  · intro z x hz
    show gluedOrientation f P (singularChainPush n (h.comp fA) z) (h.comp fA x)
    rw [eA, singularChainPush_comp]
    exact hA' _ _ (hgA z x hz)

/-- **The orientation of a glued space.**  The orientations of the two spaces, which agree on the
overlap parametrised by `a`, give one of the glued space, kept by every element which keeps
both. -/
theorem exists_orientation_glued {G : Type} [Group G] [MulAction G A] [MulAction G B]
    [ContinuousConstSMul G A] [ContinuousConstSMul G B] {D : OpenGluing A B}
    (hD : IsEquivariantGluing G D) (hOA : IsOrientation OA) (hOB : IsOrientation OB)
    {O : singularChain E n → E → Prop} (hO : IsOrientation O) {a : C(E, A)} {b : C(E, B)}
    (hUa : (D.U : Set A) ⊆ range a) (hab : ∀ p, D.inl (a p) = D.inr (b p))
    (haO : MapsOrientation a O OA) (hbO : MapsOrientation b O OB) :
    ∃ OX : singularChain D.Space n → D.Space → Prop, IsOrientation OX ∧
      MapsOrientation ⟨D.inl, D.continuous_inl⟩ OA OX ∧
      MapsOrientation ⟨D.inr, D.continuous_inr⟩ OB OX ∧
      ∀ g : G, MapsOrientation ((Homeomorph.smul g : A ≃ₜ A) : C(A, A)) OA OA →
        MapsOrientation ((Homeomorph.smul g : B ≃ₜ B) : C(B, B)) OB OB →
          MapsOrientation ⟨gluedSMul D g, continuous_gluedSMul hD g⟩ OX OX := by
  obtain ⟨OX, hOX, hA, hB, hsmul⟩ := exists_orientation_pair (fA := ⟨D.inl, D.continuous_inl⟩)
    (fB := ⟨D.inr, D.continuous_inr⟩) D.isOpenEmbedding_inl D.isOpenEmbedding_inr
    (eq_univ_of_forall fun q => by
      obtain ⟨x | y, rfl⟩ := D.surjective_proj q
      exacts [Or.inl ⟨x, rfl⟩, Or.inr ⟨y, rfl⟩]) hOA hOB fun x y z z' e hz hz' => by
    obtain ⟨p, rfl⟩ := hUa (D.inl_eq_inr_iff.1 e).1
    obtain rfl : b p = y := D.inr_injective ((hab p).symm.trans e)
    exact homologousRel_push_of_agree hOA hOB hO haO hbO D.inl_injective D.inr_injective hab
      p hz hz'
  refine ⟨OX, hOX, hA, hB, fun g hgA hgB => hsmul _ ?_ _ _ ?_ ?_ hgA hgB⟩
  · intro q q' e
    have e' : gluedSMul D g q = gluedSMul D g q' := e
    let := gluedAction hD
    exact MulAction.injective g e'
  · exact ContinuousMap.ext fun x => gluedSMul_inl g x
  · exact ContinuousMap.ext fun y => gluedSMul_inr hD g y

end Orientation

end CassonGordon
