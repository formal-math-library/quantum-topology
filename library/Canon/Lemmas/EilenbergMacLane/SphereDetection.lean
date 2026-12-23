import Canon.AlgebraicTopology.LoopSpace.Recognition
import Canon.Lemmas.ComplementaryLemmas.HomotopyProduct.Transport
import Canon.Lemmas.HomotopyGroup.CollapseOrder

/-!
# Weak homotopy equivalences of spaces with one homotopy group

Let `X` and `Y` be spaces whose homotopy groups are trivial in all dimensions but one dimension
`n ≥ 2`. A map from `X` to `Y` that gives a bijection of the homotopy classes of maps from the
`n`-sphere is a weak homotopy equivalence.

## Main results

* `EilenbergMacLane.homotopic_of_sphere`: in a simply connected space loops are homotopic relative
  to the boundary of the cube when their maps from the sphere are homotopic.
* `EilenbergMacLane.isWeakHomotopyEquiv_of_sphere`: the weak homotopy equivalence.
-/

open Metric SphereCollapse DeltaGeneratedQuillen
open scoped unitInterval Topology Topology.Homotopy

namespace EilenbergMacLane

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

/-- A family of maps of the cube that are constant on the boundary is a family of maps of the
sphere. -/
theorem exists_eq_comp_collapse (hn : 0 < n) {Z : Type*} [TopologicalSpace Z]
    (F : C(Z × (Fin n → I), X)) (f : Z → X)
    (hF : ∀ z, ∀ u ∈ Cube.boundary (Fin n), F (z, u) = f z) :
    ∃ G : C(Z × sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, X),
      ∀ z u, G (z, collapse n u) = F (z, u) := by
  let Q : C(Z × (Fin n → I), Z × sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    (ContinuousMap.id Z).prodMap (collapse n).1
  have hQ : Topology.IsQuotientMap Q :=
    (isProperMap_id.prodMap (collapse n).1.continuous.isProperMap).isClosedMap.isQuotientMap
      Q.continuous (Function.surjective_id.prodMap (collapse_surjective hn))
  have hfac : Function.FactorsThrough F Q := by
    rintro ⟨z, u⟩ ⟨z', u'⟩ h
    obtain rfl : z = z' := congrArg Prod.fst h
    rcases eq_of_collapse_eq (congrArg Prod.snd h) with ⟨hu, hu'⟩ | rfl
    exacts [(hF z u hu).trans (hF z u' hu').symm, rfl]
  exact ⟨hQ.lift F hfac, fun z u => congrArg (fun f : C(_, X) => f (z, u)) (hQ.lift_comp F hfac)⟩

/-- A generalized loop is a map from the sphere. -/
theorem exists_sphereMap (hn : 0 < n) {x : X} (p : Ω^ (Fin n) X x) :
    ∃ a : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, X), ∀ u, a (collapse n u) = p u := by
  obtain ⟨G, hG⟩ := exists_eq_comp_collapse hn (Z := Unit) (p.1.comp .snd) (fun _ => x)
    fun _ u hu => p.2 u hu
  exact ⟨G.comp (.prodMk (.const _ ()) (.id _)), fun u => hG () u⟩

/-- In a simply connected space generalized loops are homotopic relative to the boundary of the
cube when their maps from the sphere are homotopic. -/
theorem homotopic_of_sphere (hn : 0 < n) [SimplyConnectedSpace X] {x : X} {p q : Ω^ (Fin n) X x}
    {a b : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, X)} (ha : ∀ u, a (collapse n u) = p u)
    (hb : ∀ u, b (collapse n u) = q u) (h : a.Homotopic b) : GenLoop.Homotopic p q := by
  obtain ⟨H⟩ := h
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h₀ : (fun _ => 0 : Fin n → I) ∈ Cube.boundary (Fin n) := Cube.zero_mem_boundary
  have hN (u) (hu : u ∈ Cube.boundary (Fin n)) : collapse n u = northPole n := (collapse n).2 u hu
  let γ : Path x x := (H.evalAt (northPole n)).cast
    ((p.2 _ h₀).symm.trans ((ha _).symm.trans (congrArg a (hN _ h₀))))
    ((q.2 _ h₀).symm.trans ((hb _).symm.trans (congrArg b (hN _ h₀))))
  have h₁ : AlongPath γ p q :=
    ⟨H.toContinuousMap.comp (ContinuousMap.fst.prodMk ((collapse n).1.comp .snd)),
      fun u => (H.apply_zero _).trans (ha u), fun u => (H.apply_one _).trans (hb u),
      fun t u hu => congrArg (fun v => H (t, v)) (hN u hu)⟩
  have h₂ : AlongPath (Path.refl x) q q :=
    ⟨q.1.comp .snd, fun _ => rfl, fun _ => rfl, fun _ u hu => q.2 u hu⟩
  exact Quotient.exact ((transport_eq_of_alongPath h₁).symm.trans
    ((ComplementaryLemmas.HomotopyProduct.transport_congr (SimplyConnectedSpace.paths_homotopic γ _)
      _).trans (transport_eq_of_alongPath h₂)))

/-- In a path connected space every map from the sphere is homotopic to the map of a generalized
loop at a given point. -/
theorem exists_homotopic_sphereMap (hn : 0 < n) [PathConnectedSpace X] (x : X)
    (a : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, X)) :
    ∃ (p : Ω^ (Fin n) X x) (b : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, X)),
      (∀ u, b (collapse n u) = p u) ∧ a.Homotopic b := by
  let γ : Path x (a (northPole n)) := PathConnectedSpace.somePath _ _
  let q : Ω^ (Fin n) X (a (northPole n)) :=
    ⟨a.comp (collapse n).1, fun u hu => congrArg a ((collapse n).2 u hu)⟩
  obtain ⟨H, h₀, h₁, hb⟩ := alongPath_transportLoop γ q
  obtain ⟨G, hG⟩ := exists_eq_comp_collapse hn H γ hb
  refine ⟨transportLoop γ q, G.comp (.prodMk (.const _ 0) (.id _)),
    fun u => (hG 0 u).trans (h₀ u), .symm ⟨⟨G, fun v => rfl, fun v => ?_⟩⟩⟩
  obtain ⟨u, rfl⟩ := collapse_surjective hn v
  exact (hG 1 u).trans (h₁ u)

/-- A non-empty space with trivial homotopy groups in the dimensions zero and one is simply
connected. -/
theorem simplyConnectedSpace_of_subsingleton [Nonempty X] (h₀ : ∀ x : X, Subsingleton (π_ 0 X x))
    (h₁ : ∀ x : X, Subsingleton (π_ 1 X x)) : SimplyConnectedSpace X := by
  refine simply_connected_iff_loops_nullhomotopic.2
    ⟨⟨inferInstance, fun x y => ?_⟩, fun x γ => ?_⟩
  · have := h₀ x
    have : Subsingleton (ZerothHomotopy X) :=
      (HomotopyGroup.pi0EquivZerothHomotopy (X := X) (x := x)).symm.subsingleton
    exact Quotient.exact (Subsingleton.elim (α := ZerothHomotopy X)
      (Quotient.mk (pathSetoid X) x) (Quotient.mk (pathSetoid X) y))
  · have := h₁ x
    have : Subsingleton (FundamentalGroup X x) :=
      (HomotopyGroup.pi1EquivFundamentalGroup (X := X) (x := x)).symm.subsingleton
    exact Quotient.exact (Subsingleton.elim
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl x))))

/-- **A map between spaces with one homotopy group**, in the same dimension `n ≥ 2`, is a weak
homotopy equivalence if it gives a bijection of the homotopy classes of maps from the
`n`-sphere. -/
theorem isWeakHomotopyEquiv_of_sphere (hn : 2 ≤ n) [Nonempty X] [Nonempty Y]
    (hX : ∀ m ≠ n, ∀ x : X, Subsingleton (π_ m X x))
    (hY : ∀ m ≠ n, ∀ y : Y, Subsingleton (π_ m Y y)) {f : C(X, Y)}
    (hinj : ∀ a b : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, X),
      (f.comp a).Homotopic (f.comp b) → a.Homotopic b)
    (hsurj : ∀ b : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, Y),
      ∃ a, (f.comp a).Homotopic b) : f.IsWeakHomotopyEquiv := by
  have hn₀ : 0 < n := by omega
  have := simplyConnectedSpace_of_subsingleton (hX 0 (by omega)) (hX 1 (by omega))
  have := simplyConnectedSpace_of_subsingleton (hY 0 (by omega)) (hY 1 (by omega))
  refine ⟨⟨fun a b _ => Subsingleton.elim a b, fun b => ?_⟩, fun m x => ?_⟩
  · exact ⟨Quotient.mk _ (Classical.arbitrary X), Subsingleton.elim _ b⟩
  by_cases hm : m = n
  · subst hm
    refine ⟨fun a b => ?_, fun b => ?_⟩
    · induction a using Quotient.inductionOn with
      | h p =>
        induction b using Quotient.inductionOn with
        | h q =>
          intro h
          obtain ⟨a, ha⟩ := exists_sphereMap hn₀ p
          obtain ⟨b, hb⟩ := exists_sphereMap hn₀ q
          exact Quotient.sound (homotopic_of_sphere hn₀ ha hb (hinj a b
            (homotopic_of_genLoop_homotopic hn₀ (fun u => congrArg f (ha u).symm)
              (fun u => congrArg f (hb u).symm) (Quotient.exact h))))
    · induction b using Quotient.inductionOn with
      | h q =>
        obtain ⟨b, hb⟩ := exists_sphereMap hn₀ q
        obtain ⟨a, ha⟩ := hsurj b
        obtain ⟨p, a', hp, ha'⟩ := exists_homotopic_sphereMap hn₀ x a
        exact ⟨Quotient.mk _ p, Quotient.sound (homotopic_of_sphere hn₀
          (fun u => congrArg f (hp u)) hb
          (((ContinuousMap.Homotopic.refl f).comp ha'.symm).trans ha))⟩
  · have := hX m hm x
    have := hY m hm (f x)
    exact ⟨fun a b _ => Subsingleton.elim a b, fun b =>
      ⟨Quotient.mk _ GenLoop.const, Subsingleton.elim _ b⟩⟩

end EilenbergMacLane
