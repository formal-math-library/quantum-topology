import Canon.Bridge.Proofs.Kirby.Equivalence
import Canon.Bridge.Proofs.Manifold.OrientedHomeomorph

/-!
# Invariants of manifolds and invariants of framed links

A family of framed links from which every closed connected oriented 3-manifold arises by surgery,
with a relation generating homeomorphy of the results of surgery, has as its invariant functions
exactly the invariants of manifolds. For framed links in space the relation is reached through
the presentations of period one.

## Main results

* `Kirby.exists_invariants_equiv`: the bijection between the two kinds of invariants.
* `Kirby.exists_invariants_equiv_sphere_space`: the bijections for links in the sphere and in
  space, for one kind of move.
* `Kirby.homeomorphPreserves_iff_eqvGen_space`: moves of framed links in space generate homeomorphy
  of the results of surgery, if those of the sphere do and space has enough of them.
-/

noncomputable section

open scoped Manifold ContDiff
open Metric Relation

namespace Kirby

/-- An oriented manifold is orientation-preservingly homeomorphic to itself. -/
theorem exists_homeomorphPreserves_self {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    [BoundarylessManifold (𝓡∂ 3) M] (o : Manifold.Orientation (𝓡∂ 3) M) :
    ∃ h : M ≃ₜ M, o.HomeomorphPreserves o h := by
  obtain ⟨f, hf⟩ := Canon.AreOrientedHomeomorphic.refl
    (Manifold.OverEuclidean.orientation 3 o).toOther
  let f' : M ≃ₜ M := ((Manifold.ModelChange.homeomorph _ M _).trans f).trans
    (Manifold.ModelChange.homeomorph _ M _).symm
  exact ⟨f', (Manifold.OverEuclidean.homeomorphPreserves_iff (h := f') (h' := f) fun _ => rfl).1
    (((Manifold.OverEuclidean.orientation 3 o).homeomorphPreserves_toOther_iff _ f).1 hf)⟩

/-- Let a family `X` of framed links, read in the sphere by `toS`, contain a presentation of every
manifold, and let a relation generate homeomorphy of the results of surgery on the family. Then
the functions on the family that are constant on related links have one value on the presentations
of each manifold, and they correspond bijectively to the invariants of manifolds. -/
theorem exists_invariants_equiv (k : Type*) {X : ℕ → Type}
    (toS : ∀ n, X n → Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (Iso Mv : ∀ {m n : ℕ}, X m → X n → Prop)
    (hsurj : ∀ (M : Type) [TopologicalSpace M] [T2Space M]
      [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M]
      [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M]
      [ConnectedSpace M] (o : Manifold.Orientation (𝓡∂ 3) M),
      ∃ (n : ℕ) (L : X n), IsSurgery (toS n L) M o)
    (hiff : ∀ (m n : ℕ) (L : X m) (L' : X n)
      (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
      [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M] (o : Manifold.Orientation (𝓡∂ 3) M)
      (M' : Type) [TopologicalSpace M'] [T2Space M'] [SecondCountableTopology M']
      [ChartedSpace (EuclideanHalfSpace 3) M'] [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M']
      [BoundarylessManifold (𝓡∂ 3) M'] [ConnectedSpace M'] (o' : Manifold.Orientation (𝓡∂ 3) M'),
      IsSurgery (toS m L) M o → IsSurgery (toS n L') M' o' →
        ((∃ h : M ≃ₜ M', o.HomeomorphPreserves o' h) ↔
          EqvGen (fun a b : Σ j, X j => Iso a.2 b.2 ∨ Mv a.2 b.2) ⟨m, L⟩ ⟨n, L'⟩)) :
    let Fun :=
      ∀ (M : Type) [TopologicalSpace M] [T2Space M]
        [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M]
        [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M]
        [ConnectedSpace M], Manifold.Orientation (𝓡∂ 3) M → k
    let Inv := {τ : Fun //
      ∀ (M : Type) [TopologicalSpace M] [T2Space M]
        [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M]
        [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M]
        [ConnectedSpace M] (o : Manifold.Orientation (𝓡∂ 3) M)
        (M' : Type) [TopologicalSpace M'] [T2Space M']
        [SecondCountableTopology M'] [ChartedSpace (EuclideanHalfSpace 3) M']
        [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [BoundarylessManifold (𝓡∂ 3) M']
        [ConnectedSpace M'] (o' : Manifold.Orientation (𝓡∂ 3) M') (h : M ≃ₜ M'),
        o.HomeomorphPreserves o' h → τ M o = τ M' o'}
    let Surg : (∀ n, X n → k) → Fun → Prop := fun σ τ =>
      ∀ (n : ℕ) (L : X n) (M : Type) [TopologicalSpace M] [T2Space M]
        [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M]
        [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M]
        [ConnectedSpace M] (o : Manifold.Orientation (𝓡∂ 3) M),
        IsSurgery (toS n L) M o → σ n L = τ M o
    let Const := {σ : ∀ n, X n → k //
      (∀ (m n : ℕ) (L : X m) (L' : X n), Iso L L' → σ m L = σ n L') ∧
        ∀ (m n : ℕ) (L : X m) (L' : X n), Mv L L' → σ m L = σ n L'}
    (∀ (σ : Const) (M : Type) [TopologicalSpace M] [T2Space M]
        [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M]
        [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M]
        [ConnectedSpace M] (o : Manifold.Orientation (𝓡∂ 3) M) (m n : ℕ) (L : X m) (L' : X n),
          IsSurgery (toS m L) M o → IsSurgery (toS n L') M o → σ.1 m L = σ.1 n L') ∧
      ∃ e : Inv ≃ Const, (∀ τ, Surg (e τ).1 τ.1) ∧ ∀ σ, Surg σ.1 (e.symm σ).1 := by
  intro Fun Inv Surg Const
  have hconst : ∀ (σ : Const) {a b : Σ j, X j},
      EqvGen (fun a b : Σ j, X j => Iso a.2 b.2 ∨ Mv a.2 b.2) a b →
        σ.1 a.1 a.2 = σ.1 b.1 b.2 := fun σ a b h =>
    congrArg (Quot.lift (fun x : Σ j, X j => σ.1 x.1 x.2)
      fun x y hxy => hxy.elim (σ.2.1 _ _ _ _) (σ.2.2 _ _ _ _)) (Quot.eqvGen_sound h)
  choose S iT iT2 iSC iC iM iCp iB iCn oS hS using
    fun a : Σ j, X j => exists_isSurgery_halfSpace (toS a.1 a.2)
  let value : Fun → ∀ n, X n → k := fun τ n L =>
    @τ (S ⟨n, L⟩) (iT _) (iT2 _) (iSC _) (iC _) (iM _) (iCp _) (iB _) (iCn _) (oS _)
  have heval : ∀ τ : Inv, Surg (value τ.1) τ.1 := fun τ n L M _ _ _ _ _ _ _ _ o h => by
    let := iT ⟨n, L⟩; have := iT2 ⟨n, L⟩; have := iSC ⟨n, L⟩; let := iC ⟨n, L⟩
    have := iM ⟨n, L⟩; have := iCp ⟨n, L⟩; have := iB ⟨n, L⟩; have := iCn ⟨n, L⟩
    obtain ⟨f, hf⟩ := (hiff n n L L (S ⟨n, L⟩) (oS _) M o (hS ⟨n, L⟩) h).2 (.refl _)
    exact τ.2 _ _ _ _ f hf
  choose num P hP using hsurj
  let toFun : Inv → Const := fun τ => ⟨value τ.1, by
    have hrel : ∀ {m n : ℕ} (L : X m) (L' : X n), Iso L L' ∨ Mv L L' →
        value τ.1 m L = value τ.1 n L' := fun {m n} L L' h => by
      let := iT ⟨n, L'⟩; have := iT2 ⟨n, L'⟩; have := iSC ⟨n, L'⟩; let := iC ⟨n, L'⟩
      have := iM ⟨n, L'⟩; have := iCp ⟨n, L'⟩; have := iB ⟨n, L'⟩; have := iCn ⟨n, L'⟩
      let := iT ⟨m, L⟩; have := iT2 ⟨m, L⟩; have := iSC ⟨m, L⟩; let := iC ⟨m, L⟩
      have := iM ⟨m, L⟩; have := iCp ⟨m, L⟩; have := iB ⟨m, L⟩; have := iCn ⟨m, L⟩
      obtain ⟨f, hf⟩ := (hiff m n L L' (S ⟨m, L⟩) (oS _) (S ⟨n, L'⟩) (oS _) (hS ⟨m, L⟩)
        (hS ⟨n, L'⟩)).2 (.rel _ _ h)
      exact τ.2 _ _ _ _ f hf
    exact ⟨fun m n L L' h => hrel L L' (.inl h), fun m n L L' h => hrel L L' (.inr h)⟩⟩
  have hwell : ∀ (σ : Const) (M : Type) [TopologicalSpace M] [T2Space M]
      [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M]
      [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M]
      [ConnectedSpace M] (o : Manifold.Orientation (𝓡∂ 3) M) (m n : ℕ) (L : X m) (L' : X n),
      IsSurgery (toS m L) M o → IsSurgery (toS n L') M o → σ.1 m L = σ.1 n L' :=
    fun σ M _ _ _ _ _ _ _ _ o m n L L' h h' =>
      hconst σ ((hiff m n L L' M o M o h h').1 (exists_homeomorphPreserves_self o))
  let invFun : Const → Inv := fun σ =>
    ⟨fun M _ _ _ _ _ _ _ _ o => σ.1 (num M o) (P M o),
      fun M _ _ _ _ _ _ _ _ o M' _ _ _ _ _ _ _ _ o' f hf =>
        hconst σ ((hiff _ _ _ _ M o M' o' (hP M o) (hP M' o')).1 ⟨f, hf⟩)⟩
  have hinv : ∀ σ, Surg σ.1 (invFun σ).1 := fun σ n L M _ _ _ _ _ _ _ _ o h =>
    hwell σ M o n (num M o) L (P M o) h (hP M o)
  refine ⟨hwell, ⟨toFun, invFun, fun τ => ?_, fun σ => ?_⟩, heval, hinv⟩
  · refine Subtype.ext ?_
    funext M i1 i2 i3 i4 i5 i6 i7 i8 o
    exact heval τ (num M o) (P M o) M o (hP M o)
  · refine Subtype.ext ?_
    funext n L
    let := iT ⟨n, L⟩; have := iT2 ⟨n, L⟩; have := iSC ⟨n, L⟩; let := iC ⟨n, L⟩
    have := iM ⟨n, L⟩; have := iCp ⟨n, L⟩; have := iB ⟨n, L⟩; have := iCn ⟨n, L⟩
    exact (hinv σ n L (S ⟨n, L⟩) (oS _) (hS ⟨n, L⟩)).symm

/-- Every manifold is the result of surgery on a framed link in space if it is one of surgery on
a framed link in the sphere. -/
theorem exists_isSurgery_toSphere {n : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {o : Manifold.Orientation (𝓡∂ 3) M} (h : IsSurgery L M o) :
    ∃ (m : ℕ) (L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m),
      IsSurgery L'.toSphere M o := by
  obtain ⟨F, e, hL⟩ := L.exists_isotopicB_ofPeriodOne
  exact ⟨n, _, IsSurgery.of_isotopicB h hL⟩

/-- Let isotopy and a move of framed links of the sphere generate homeomorphy of the results of
surgery, and isotopy and a move `S` of framed links of period one that of the presented manifolds,
with `S` made of moves of the sphere staying in space. Then isotopy and the moves staying in
space generate homeomorphy of the results of surgery on the framed links in space. -/
theorem homeomorphPreserves_iff_eqvGen_space
    {Mv : ∀ {m n : ℕ}, Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m →
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n → Prop}
    {S : Canon.SpatialFramedLink → Canon.SpatialFramedLink → Prop}
    (hMove : ∀ (F G : Canon.SpatialFramedLink) (N N' : Canon.ClosedOrientedManifold 3),
      F.IsSurgeryPresentation N.orientation → G.IsSurgeryPresentation N'.orientation →
      (Canon.AreOrientedHomeomorphic N.orientation N'.orientation ↔
        EqvGen (fun A B => A.IsIsotopicUnoriented B ∨ S A B) F G))
    (hS : ∀ (m n : ℕ) (F G : Canon.SpatialFramedLink) (a : Fin m ≃ Fin F.numComponents)
      (b : Fin n ≃ Fin G.numComponents), S F G →
      EqvGen (fun x y : Σ j, Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) j =>
          x.2.IsotopicB y.2 ∨ Mv x.2.toSphere y.2.toSphere)
        ⟨m, Knot.IntFramedLink.ofPeriodOne F a⟩ ⟨n, Knot.IntFramedLink.ofPeriodOne G b⟩)
    {m n : ℕ} (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
    (L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [BoundarylessManifold (𝓡∂ 3) M] {o : Manifold.Orientation (𝓡∂ 3) M}
    {M' : Type} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M']
    [IsManifold (𝓡∂ 3) ∞ M'] [BoundarylessManifold (𝓡∂ 3) M']
    {o' : Manifold.Orientation (𝓡∂ 3) M'}
    (hM : IsSurgery L.toSphere M o) (hM' : IsSurgery L'.toSphere M' o')
    (hsphere : EqvGen (fun a b : Σ j,
          Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) j =>
        a.2.IsotopicB b.2 ∨ Mv a.2 b.2) ⟨m, L.toSphere⟩ ⟨n, L'.toSphere⟩ →
      ∃ h : M ≃ₜ M', o.HomeomorphPreserves o' h) :
    (∃ h : M ≃ₜ M', o.HomeomorphPreserves o' h) ↔
      EqvGen (fun x y : Σ j, Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) j =>
        x.2.IsotopicB y.2 ∨ Mv x.2.toSphere y.2.toSphere) ⟨m, L⟩ ⟨n, L'⟩ := by
  refine ⟨fun h => ?_, fun h => hsphere (eqvGen_toSphere (Q := @Mv) h)⟩
  obtain ⟨F, a, rfl⟩ := Knot.IntFramedLink.exists_eq_ofPeriodOne L
  obtain ⟨G, b, rfl⟩ := Knot.IntFramedLink.exists_eq_ofPeriodOne L'
  obtain ⟨N, N', hN, hN', hiff⟩ :=
    IsSurgery.homeomorphPreserves_iff_areOrientedHomeomorphic hM hM'
      (isotopicB_numbering (Knot.IntFramedLink.IsotopicB.refl _) _)
      (isotopicB_numbering (Knot.IntFramedLink.IsotopicB.refl _) _)
  have hchain := (hMove F G N N' hN hN').1 (hiff.1 h)
  have key : ∀ (A B : Canon.SpatialFramedLink),
      EqvGen (fun A B => A.IsIsotopicUnoriented B ∨ S A B) A B →
      ∀ (p q : ℕ) (e : Fin p ≃ Fin A.numComponents) (e' : Fin q ≃ Fin B.numComponents),
        EqvGen (fun x y : Σ j, Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) j =>
            x.2.IsotopicB y.2 ∨ Mv x.2.toSphere y.2.toSphere)
          ⟨p, Knot.IntFramedLink.ofPeriodOne A e⟩ ⟨q, Knot.IntFramedLink.ofPeriodOne B e'⟩ := by
    intro A B hAB
    induction hAB with
    | rel A B h =>
      intro p q e e'
      exact h.elim
        (fun h => .rel _ _ (.inl (Knot.IntFramedLink.isotopicB_of_isIsotopicUnoriented h e e')))
        fun h => hS p q A B e e' h
    | refl A =>
      intro p q e e'
      exact .rel _ _ (.inl
        (Knot.IntFramedLink.isotopicB_of_isIsotopicUnoriented A.isIsotopicUnoriented_refl e e'))
    | symm A B _ ih =>
      intro p q e e'
      exact .symm _ _ (ih q p e' e)
    | trans A B C _ _ ih ih' =>
      intro p q e e'
      exact .trans _ _ _ (ih p _ e (Equiv.refl _)) (ih' _ q (Equiv.refl _) e')
  exact key F G hchain m n a b

/-- The functions of framed links of the sphere, and those of framed links in space, that are
constant under isotopy and a move correspond bijectively to the invariants of manifolds, when
every manifold is a result of surgery and the move generates homeomorphy as in
`Kirby.homeomorphPreserves_iff_eqvGen_space`. -/
theorem exists_invariants_equiv_sphere_space (k : Type*)
    {Mv : ∀ {m n : ℕ}, Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m →
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n → Prop}
    {S : Canon.SpatialFramedLink → Canon.SpatialFramedLink → Prop}
    (hMove : ∀ (F G : Canon.SpatialFramedLink) (N N' : Canon.ClosedOrientedManifold 3),
      F.IsSurgeryPresentation N.orientation → G.IsSurgeryPresentation N'.orientation →
      (Canon.AreOrientedHomeomorphic N.orientation N'.orientation ↔
        EqvGen (fun A B => A.IsIsotopicUnoriented B ∨ S A B) F G))
    (hS : ∀ (m n : ℕ) (F G : Canon.SpatialFramedLink) (a : Fin m ≃ Fin F.numComponents)
      (b : Fin n ≃ Fin G.numComponents), S F G →
      EqvGen (fun x y : Σ j, Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) j =>
          x.2.IsotopicB y.2 ∨ Mv x.2.toSphere y.2.toSphere)
        ⟨m, Knot.IntFramedLink.ofPeriodOne F a⟩ ⟨n, Knot.IntFramedLink.ofPeriodOne G b⟩)
    (hsurj : ∀ (M : Type) [TopologicalSpace M] [T2Space M]
      [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M]
      [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M]
      [ConnectedSpace M] (o : Manifold.Orientation (𝓡∂ 3) M), ∃ (n : ℕ)
        (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
        IsSurgery L M o)
    (hiff : ∀ (m n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
      (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
      [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M] (o : Manifold.Orientation (𝓡∂ 3) M)
      (M' : Type) [TopologicalSpace M'] [T2Space M'] [SecondCountableTopology M']
      [ChartedSpace (EuclideanHalfSpace 3) M'] [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M']
      [BoundarylessManifold (𝓡∂ 3) M'] [ConnectedSpace M'] (o' : Manifold.Orientation (𝓡∂ 3) M'),
      IsSurgery L M o → IsSurgery L' M' o' →
        ((∃ h : M ≃ₜ M', o.HomeomorphPreserves o' h) ↔
          EqvGen (fun a b : Σ j,
              Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) j =>
            a.2.IsotopicB b.2 ∨ Mv a.2 b.2) ⟨m, L⟩ ⟨n, L'⟩)) :
    let LinkS : ℕ → Type := fun n =>
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n
    let LinkR : ℕ → Type := fun n => Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n
    let Fun :=
      ∀ (M : Type) [TopologicalSpace M] [T2Space M]
        [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M]
        [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M]
        [ConnectedSpace M], Manifold.Orientation (𝓡∂ 3) M → k
    let Inv := {τ : Fun //
      ∀ (M : Type) [TopologicalSpace M] [T2Space M]
        [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M]
        [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M]
        [ConnectedSpace M] (o : Manifold.Orientation (𝓡∂ 3) M)
        (M' : Type) [TopologicalSpace M'] [T2Space M']
        [SecondCountableTopology M'] [ChartedSpace (EuclideanHalfSpace 3) M']
        [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [BoundarylessManifold (𝓡∂ 3) M']
        [ConnectedSpace M'] (o' : Manifold.Orientation (𝓡∂ 3) M') (h : M ≃ₜ M'),
        o.HomeomorphPreserves o' h → τ M o = τ M' o'}
    let SurgS : (∀ n, LinkS n → k) → Fun → Prop := fun σ τ =>
      ∀ (n : ℕ) (L : LinkS n) (M : Type) [TopologicalSpace M] [T2Space M]
        [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M]
        [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M]
        [ConnectedSpace M] (o : Manifold.Orientation (𝓡∂ 3) M),
        IsSurgery L M o → σ n L = τ M o
    let SurgR : (∀ n, LinkR n → k) → Fun → Prop := fun σ τ =>
      ∀ (n : ℕ) (L : LinkR n) (M : Type) [TopologicalSpace M] [T2Space M]
        [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M]
        [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M]
        [ConnectedSpace M] (o : Manifold.Orientation (𝓡∂ 3) M),
        IsSurgery L.toSphere M o → σ n L = τ M o
    let MoveS := {σ : ∀ n, LinkS n → k //
      (∀ (m n : ℕ) (L : LinkS m) (L' : LinkS n), L.IsotopicB L' → σ m L = σ n L') ∧
        ∀ (m n : ℕ) (L : LinkS m) (L' : LinkS n), Mv L L' → σ m L = σ n L'}
    let MoveR := {σ : ∀ n, LinkR n → k //
      (∀ (m n : ℕ) (L : LinkR m) (L' : LinkR n), L.IsotopicB L' → σ m L = σ n L') ∧
        ∀ (m n : ℕ) (L : LinkR m) (L' : LinkR n),
          Mv L.toSphere L'.toSphere → σ m L = σ n L'}
    (∀ (M : Type) [TopologicalSpace M] [T2Space M]
        [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M]
        [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M]
        [ConnectedSpace M] (o : Manifold.Orientation (𝓡∂ 3) M),
        (∀ (σ : MoveS) (m n : ℕ) (L : LinkS m) (L' : LinkS n),
          IsSurgery L M o → IsSurgery L' M o → σ.1 m L = σ.1 n L') ∧
        ∀ (σ : MoveR) (m n : ℕ) (L : LinkR m) (L' : LinkR n),
          IsSurgery L.toSphere M o → IsSurgery L'.toSphere M o → σ.1 m L = σ.1 n L') ∧
    (∃ e : Inv ≃ MoveS, (∀ τ, SurgS (e τ).1 τ.1) ∧ ∀ σ, SurgS σ.1 (e.symm σ).1) ∧
    ∃ e : Inv ≃ MoveR, (∀ τ, SurgR (e τ).1 τ.1) ∧ ∀ σ, SurgR σ.1 (e.symm σ).1 := by
  intro LinkS LinkR Fun Inv SurgS SurgR MoveS MoveR
  obtain ⟨hwS, heS⟩ := exists_invariants_equiv k (fun _ L => L) (fun L L' => L.IsotopicB L')
    (fun L L' => Mv L L') hsurj hiff
  obtain ⟨hwR, heR⟩ := exists_invariants_equiv k (X := LinkR) (fun _ L => L.toSphere)
    (fun L L' => L.IsotopicB L') (fun L L' => Mv L.toSphere L'.toSphere)
    (fun M _ _ _ _ _ _ _ _ o => by
      obtain ⟨n, L, hL⟩ := hsurj M o
      exact exists_isSurgery_toSphere hL)
    (fun m n L L' M _ _ _ _ _ _ _ _ o M' _ _ _ _ _ _ _ _ o' hM hM' =>
      homeomorphPreserves_iff_eqvGen_space hMove hS L L' hM hM'
        (hiff m n L.toSphere L'.toSphere M o M' o' hM hM').2)
  exact ⟨fun M _ _ _ _ _ _ _ _ o => ⟨fun σ => hwS σ M o, fun σ => hwR σ M o⟩, heS, heR⟩

end Kirby
