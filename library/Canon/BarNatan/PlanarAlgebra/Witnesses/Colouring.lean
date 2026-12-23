/-
Colourings of the regions of oriented planar arc diagrams: an oriented planar algebra that sees
the directions of the closed arcs.
-/
import Canon.BarNatan.PlanarAlgebra
import Canon.BarNatan.PlanarAlgebra.Witnesses.Visible
import Canon.Lemmas.BarNatan.OrientedCrossing

/-!
# Colourings of the regions of an oriented planar arc diagram

Let `Γ` be a relation on a set of colours.  A colouring of the regions of an oriented planar arc
diagram is admitted when the colour on the right and the colour on the left of every directed arc
and closed arc are related by `Γ`.  The colourings of the pieces of a circle with a string of in
and out symbols that are related in this way across every marked point form the sets of an
oriented planar algebra: a diagram takes sets of colourings of the boundaries of its holes to
the set of the colourings of its outer circle that extend to an admitted colouring of its
regions whose restrictions to the holes lie in the given sets.  These operations depend on the
directions of the closed arcs.

## Main definitions

* `BarNatan.OrientedPlanarArcCode.IsColouring`: admitted colourings of the regions of a record.
* `BarNatan.IsBoundaryColouring`: colourings of the pieces of a circle.
* `BarNatan.colouringAlgebra`: the oriented planar algebra of sets of boundary colourings.
-/

namespace BarNatan

open ArcDiagram

variable {V : Type} (Γ : V → V → Prop)

/-- A colouring of the pieces of a circle that carries the string `s` of in and out symbols,
the piece `some q` lying between the marked points `q` and `q + 1`, counterclockwise, and `none`
being the piece with the base point, which is the last piece when there are marked points: at
every marked point the colour on the right and the colour on the left of the strand that crosses
the circle there, entering the disk at the points labelled in, are related by `Γ`. -/
def IsBoundaryColouring (s : List Bool) (β : Option (Fin s.length) → V) : Prop :=
  (∀ q : Fin s.length, (q : ℕ) + 1 = s.length → β (some q) = β none) ∧
    ∀ q : Fin s.length,
      (s.get q = true → Γ (β (some q)) (β (some ((finRotate s.length).symm q)))) ∧
      (s.get q = false → Γ (β (some ((finRotate s.length).symm q))) (β (some q)))

namespace OrientedPlanarArcCode

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ss : ι → List Bool} {s : List Bool}

/-- A colouring of the regions of an oriented planar arc diagram is admitted when the colour on
the right and the colour on the left of every directed arc and closed arc are related by `Γ`. -/
def IsColouring (D : OrientedPlanarArcCode ι ss s) (φ : Fin D.regions → V) : Prop :=
  ∀ a b, D.Crosses a b → Γ (φ a) (φ b)

/-- An admitted colouring of the regions of a diagram restricts to a colouring of the pieces of
its outer circle. -/
theorem IsColouring.isBoundaryColouring {D : OrientedPlanarArcCode ι ss s}
    {φ : Fin D.regions → V} (hφ : D.IsColouring Γ φ) :
    IsBoundaryColouring Γ s (φ ∘ D.toPlanarArcCode.outerRegion) := by
  refine ⟨fun q hq => congrArg φ (D.toPlanarArcCode.region_base.1 q hq),
    fun q => ⟨fun hq => ?_, fun hq => ?_⟩⟩
  · have h1 := hφ _ _ (Or.inl ⟨Sum.inl q, hq, rfl, rfl⟩)
    rw [← region_rotPerm] at h1
    exact h1
  · have h0 : isStart ss s (D.toArcDiagram.pair (Sum.inl q)) = true := by
      rw [D.oriented (Sum.inl q)]
      show (!s.get q) = true
      rw [hq]
      rfl
    have h1 := hφ _ _ (Or.inl ⟨D.toArcDiagram.pair (Sum.inl q), h0, rfl, rfl⟩)
    rw [D.toArcDiagram.pair_pair, ← region_rotPerm] at h1
    exact h1

/-- A colouring of the pieces of a circle extends to an admitted colouring of the regions of
every diagram with the radial wiring diagram. -/
theorem exists_isColouring_of_radial {s : List Bool}
    (D : OrientedPlanarArcCode (Fin 1) (fun _ => s) s)
    (h : D.toArcDiagram = ArcDiagram.radial s.length) {β : Option (Fin s.length) → V}
    (hβ : IsBoundaryColouring Γ s β) :
    ∃ φ : Fin D.regions → V, D.IsColouring Γ φ ∧ φ ∘ D.toPlanarArcCode.outerRegion = β := by
  have hpair : ∀ z, D.toArcDiagram.pair z = (ArcDiagram.radial s.length).pair z :=
    fun z => by rw [← h]
  have hloops : D.toPlanarArcCode.toArcDiagram.loops = 0 := congrArg ArcDiagram.loops h
  -- the regions at the marked points, in terms of the pieces of the outer circle
  have hhole : ∀ p : Fin s.length, D.region (Sum.inr ⟨0, p⟩) =
      D.toPlanarArcCode.outerRegion (some ((finRotate s.length).symm p)) := by
    intro p
    have h1 := D.toPlanarArcCode.region_face (Sum.inr ⟨0, p⟩)
    rw [hpair] at h1
    exact h1.symm
  have hinj : ∀ q q' : Fin s.length, D.toPlanarArcCode.outerRegion (some q) =
      D.toPlanarArcCode.outerRegion (some q') → q = q' := by
    intro q q' hqq
    have h1 := hhole (finRotate s.length q)
    have h2 := hhole (finRotate s.length q')
    rw [Equiv.symm_apply_apply] at h1 h2
    exact (finRotate s.length).injective
      (PlanarArcCode.eq_of_region_eq_of_radial D.toPlanarArcCode h _ _
        (h1.trans (hqq.trans h2.symm)))
  have hsurj : Function.Surjective D.toPlanarArcCode.outerRegion := by
    intro r
    rcases Nat.eq_zero_or_pos s.length with hk | hk
    · refine ⟨none, ?_⟩
      have h3 := D.toPlanarArcCode.connected (fun r' => decide (r' = r))
        (fun z => by
          rcases z with q | ⟨i, p⟩
          · exact absurd q.2 (by omega)
          · exact absurd p.2 (by simp only; omega))
        (fun l => (Fin.cast hloops l).elim0) r (D.toPlanarArcCode.outerRegion none)
      simpa [eq_comm] using h3
    · obtain ⟨z, rfl⟩ := PlanarArcCode.region_surjective_of_loops_eq_zero
        D.toPlanarArcCode hloops (Sum.inl ⟨0, hk⟩) r
      rcases z with q | ⟨i, p⟩
      · exact ⟨some q, rfl⟩
      · obtain rfl : i = 0 := Subsingleton.elim _ _
        exact ⟨some ((finRotate s.length).symm p), (hhole p).symm⟩
  have hwd : ∀ a a', D.toPlanarArcCode.outerRegion a = D.toPlanarArcCode.outerRegion a' →
      β a = β a' := by
    have key : ∀ q : Fin s.length, D.toPlanarArcCode.outerRegion none =
        D.toPlanarArcCode.outerRegion (some q) → β none = β (some q) := by
      intro q hq
      have hk : 0 < s.length := lt_of_le_of_lt (Nat.zero_le _) q.2
      have h1 := D.toPlanarArcCode.region_base.1 ⟨s.length - 1, by omega⟩ (by simp only; omega)
      have h2 : (⟨s.length - 1, by omega⟩ : Fin s.length) = q :=
        hinj _ _ (h1.trans hq)
      rw [← h2]
      exact (hβ.1 ⟨s.length - 1, by omega⟩ (by simp only; omega)).symm
    rintro (_ | q) (_ | q') haa
    · rfl
    · exact key q' haa
    · exact (key q haa.symm).symm
    · rw [hinj q q' haa]
  refine ⟨fun r => β (Function.surjInv hsurj r), ?_, ?_⟩
  · have hval : ∀ a, β (Function.surjInv hsurj (D.toPlanarArcCode.outerRegion a)) = β a :=
      fun a => hwd _ _ (Function.surjInv_eq hsurj _)
    rintro a b (⟨x, hx, rfl, rfl⟩ | ⟨l, -, -⟩)
    · rcases x with q | ⟨i, p⟩
      · have h1 : D.region (D.toArcDiagram.pair (Sum.inl q)) =
            D.toPlanarArcCode.outerRegion (some ((finRotate s.length).symm q)) := by
          rw [← region_rotPerm]
          rfl
        show Γ (β (Function.surjInv hsurj (D.toPlanarArcCode.outerRegion (some q))))
          (β (Function.surjInv hsurj (D.region (D.toArcDiagram.pair (Sum.inl q)))))
        rw [h1, hval, hval]
        exact (hβ.2 q).1 hx
      · obtain rfl : i = 0 := Subsingleton.elim _ _
        have h1 : D.region (D.toArcDiagram.pair (Sum.inr ⟨0, p⟩)) =
            D.toPlanarArcCode.outerRegion (some p) := by
          rw [hpair]
          rfl
        rw [hhole p, h1]
        show Γ (β (Function.surjInv hsurj
            (D.toPlanarArcCode.outerRegion (some ((finRotate s.length).symm p)))))
          (β (Function.surjInv hsurj (D.toPlanarArcCode.outerRegion (some p))))
        rw [hval, hval]
        refine (hβ.2 p).2 ?_
        have h2 : (!s.get p) = true := hx
        simpa using h2
    · exact (Fin.cast hloops l).elim0
  · funext a
    exact hwd _ _ (Function.surjInv_eq hsurj _)

/-- Renaming the closed arcs and the regions of an oriented diagram carries the pairs of regions
separated by its directed arcs to such pairs. -/
theorem crosses_iff_of_isRenaming {D D' : OrientedPlanarArcCode ι ss s}
    {eL : Fin D.toArcDiagram.loops ≃ Fin D'.toArcDiagram.loops}
    {eR : Fin D.regions ≃ Fin D'.regions}
    (h : D.toPlanarArcCode.IsRenaming D'.toPlanarArcCode eL eR)
    (hl : ∀ l, D'.left (eL l) = eR (D.left l)) (a b : Fin D.regions) :
    D'.Crosses (eR a) (eR b) ↔ D.Crosses a b := by
  constructor
  · rintro (⟨x, hx, h1, h2⟩ | ⟨l', h1, h2⟩)
    · have h3 : eR (D.region x) = eR a := (h.region x).symm.trans h1
      have h4 : eR (D.region (D.toArcDiagram.pair x)) = eR b :=
        (congrArg (fun y => eR (D.region y)) (h.pair x).symm).trans
          ((h.region _).symm.trans h2)
      exact Or.inl ⟨x, hx, eR.injective h3, eR.injective h4⟩
    · have h3 : D'.sides l' = (D.sides (eL.symm l')).map eR := by
        have h5 := h.sides (eL.symm l')
        rwa [Equiv.apply_symm_apply] at h5
      have h4 : D'.left l' = eR (D.left (eL.symm l')) := by
        have h5 := hl (eL.symm l')
        rwa [Equiv.apply_symm_apply] at h5
      rw [h3, ← Sym2.map_mk] at h1
      rw [h4] at h2
      exact Or.inr ⟨eL.symm l', Sym2.map.injective eR.injective h1, eR.injective h2⟩
  · rintro (⟨x, hx, rfl, rfl⟩ | ⟨l, h1, h2⟩)
    · exact Or.inl ⟨x, hx, h.region x, (congrArg D'.region (h.pair x)).trans (h.region _)⟩
    · exact Or.inr ⟨eL l, (h.sides l).trans ((congrArg (Sym2.map eR) h1).trans
        (Sym2.map_mk _ _ _)), (hl l).trans (congrArg eR h2)⟩

/-- Two records of one oriented diagram have the same admitted colourings, up to the renaming
of the regions: the same colourings of the outer circle extend, with the same restrictions to
the boundaries of the holes. -/
theorem exists_isColouring_iff_of_iso {D D' : OrientedPlanarArcCode ι ss s} (h : D.Iso D')
    (β : Option (Fin s.length) → V) (X : ∀ i, Set (Option (Fin (ss i).length) → V)) :
    (∃ φ : Fin D.regions → V, D.IsColouring Γ φ ∧ φ ∘ D.toPlanarArcCode.outerRegion = β ∧
      ∀ i, φ ∘ D.toPlanarArcCode.holeRegion i ∈ X i) ↔
    ∃ φ : Fin D'.regions → V, D'.IsColouring Γ φ ∧ φ ∘ D'.toPlanarArcCode.outerRegion = β ∧
      ∀ i, φ ∘ D'.toPlanarArcCode.holeRegion i ∈ X i := by
  obtain ⟨eL, eR, hr, hl⟩ := h
  constructor
  · rintro ⟨φ, hφ, rfl, h2⟩
    refine ⟨φ ∘ eR.symm, fun a b hab => ?_, funext fun a => ?_, fun i => ?_⟩
    · refine hφ _ _ ((crosses_iff_of_isRenaming hr hl _ _).1 ?_)
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hab
    · show φ (eR.symm (D'.toPlanarArcCode.outerRegion a)) = φ (D.toPlanarArcCode.outerRegion a)
      rw [hr.outerRegion_eq, Equiv.symm_apply_apply]
    · have h3 : (φ ∘ eR.symm) ∘ D'.toPlanarArcCode.holeRegion i =
          φ ∘ D.toPlanarArcCode.holeRegion i := funext fun a => by
        show φ (eR.symm (D'.toPlanarArcCode.holeRegion i a)) =
          φ (D.toPlanarArcCode.holeRegion i a)
        rw [hr.holeRegion_eq, Equiv.symm_apply_apply]
      rw [h3]
      exact h2 i
  · rintro ⟨φ, hφ, rfl, h2⟩
    refine ⟨φ ∘ eR, fun a b hab => hφ _ _ ((crosses_iff_of_isRenaming hr hl _ _).2 hab),
      funext fun a => ?_, fun i => ?_⟩
    · show φ (eR (D.toPlanarArcCode.outerRegion a)) = φ (D'.toPlanarArcCode.outerRegion a)
      rw [hr.outerRegion_eq]
    · have h3 : (φ ∘ eR) ∘ D.toPlanarArcCode.holeRegion i =
          φ ∘ D'.toPlanarArcCode.holeRegion i := funext fun a => by
        show φ (eR (D.toPlanarArcCode.holeRegion i a)) = φ (D'.toPlanarArcCode.holeRegion i a)
        rw [hr.holeRegion_eq]
      rw [h3]
      exact h2 i

section Subst

variable {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
  {ts : ∀ i, κ i → List Bool} {ι' : Type} [Fintype ι'] [DecidableEq ι']

/-- The admitted colourings of the result of placing oriented diagrams into the holes of an
oriented diagram are the admitted colourings of the diagrams put together that agree along the
boundaries of the holes. -/
theorem exists_isColouring_iff_of_isGluing (D : OrientedPlanarArcCode ι ss s)
    (E : ∀ i, OrientedPlanarArcCode (κ i) (ts i) (ss i)) (τ : (Σ i, κ i) ≃ ι')
    (F : OrientedPlanarArcCode ι' (fun c => ts (τ.symm c).1 (τ.symm c).2) s)
    (hcode : F.toArcDiagram = (D.toArcDiagram.subst fun i => (E i).toArcDiagram).reindex τ)
    (K : PlanarArcCode.SubstRegion D.toPlanarArcCode (fun i => (E i).toPlanarArcCode) →
      Fin F.regions)
    (g : PlanarArcCode.IsGluing D.toPlanarArcCode (fun i => (E i).toPlanarArcCode) τ
      F.toPlanarArcCode K)
    (hl : IsLeftGluing D E τ F K) (β : Option (Fin s.length) → V)
    (X : ∀ i j, Set (Option (Fin (ts i j).length) → V)) :
    (∃ φ : Fin F.regions → V, F.IsColouring Γ φ ∧ φ ∘ F.toPlanarArcCode.outerRegion = β ∧
      ∀ c, φ ∘ F.toPlanarArcCode.holeRegion c ∈ X (τ.symm c).1 (τ.symm c).2) ↔
    ∃ φ : Fin D.regions → V, D.IsColouring Γ φ ∧ φ ∘ D.toPlanarArcCode.outerRegion = β ∧
      ∀ i, ∃ ψ : Fin (E i).regions → V, (E i).IsColouring Γ ψ ∧
        ψ ∘ (E i).toPlanarArcCode.outerRegion = φ ∘ D.toPlanarArcCode.holeRegion i ∧
        ∀ j, ψ ∘ (E i).toPlanarArcCode.holeRegion j ∈ X i j := by
  constructor
  · rintro ⟨φ, hφ, hout, hhole⟩
    refine ⟨fun r => φ (K (Sum.inl r)), fun a b hab => ?_, funext fun a => ?_, fun i =>
      ⟨fun r => φ (K (Sum.inr ⟨i, r⟩)), fun a b hab => ?_, funext fun a => ?_, ?_⟩⟩
    · exact hφ _ _ ((crosses_iff_of_isGluing D E τ F K hcode g hl _ _).2
        (Or.inl ⟨a, b, hab, rfl, rfl⟩))
    · show φ (K (Sum.inl (D.toPlanarArcCode.outerRegion a))) = β a
      rw [← g.outerRegion_eq]
      exact congrFun hout a
    · exact hφ _ _ ((crosses_iff_of_isGluing D E τ F K hcode g hl _ _).2
        (Or.inr ⟨i, a, b, hab, rfl, rfl⟩))
    · show φ (K (Sum.inr ⟨i, (E i).toPlanarArcCode.outerRegion a⟩)) =
        φ (K (Sum.inl (D.toPlanarArcCode.holeRegion i a)))
      rw [g.seam_eq]
    · have key : ∀ y : Σ i, κ i,
          (fun b => φ (K (Sum.inr ⟨y.1, (E y.1).toPlanarArcCode.holeRegion y.2 b⟩))) ∈
            X y.1 y.2 := by
        refine (τ.symm.surjective.forall).2 fun c => ?_
        have h1 := hhole c
        have h2 : φ ∘ F.toPlanarArcCode.holeRegion c = fun b =>
            φ (K (Sum.inr ⟨(τ.symm c).1,
              (E (τ.symm c).1).toPlanarArcCode.holeRegion (τ.symm c).2 b⟩)) :=
          funext fun b => congrArg φ (g.holeRegion_eq c b)
        rw [h2] at h1
        exact h1
      exact fun j => key ⟨i, j⟩
  · rintro ⟨φ, hφ, hout, hE⟩
    classical
    choose ψ hψ hψout hψhole using hE
    let f : PlanarArcCode.SubstRegion D.toPlanarArcCode
        (fun i => (E i).toPlanarArcCode) → V := Sum.elim φ fun y => ψ y.1 y.2
    have hseam : ∀ i p, f (Sum.inl (D.region (Sum.inr ⟨i, p⟩))) =
        f (Sum.inr ⟨i, (E i).region (rotPerm (κ i) (fun j => (ts i j).length) (ss i).length
          (Sum.inl p))⟩) := by
      intro i p
      have h1 := congrFun (hψout i) (some ((finRotate (ss i).length).symm p))
      have h2 : D.toPlanarArcCode.holeRegion i (some ((finRotate (ss i).length).symm p)) =
          D.region (Sum.inr ⟨i, p⟩) := by
        show D.region (Sum.inr ⟨i, finRotate (ss i).length ((finRotate (ss i).length).symm p)⟩) =
          _
        rw [Equiv.apply_symm_apply]
      have h3 : ψ i ((E i).toPlanarArcCode.outerRegion (some ((finRotate (ss i).length).symm p))) =
          φ (D.toPlanarArcCode.holeRegion i (some ((finRotate (ss i).length).symm p))) := h1
      rw [h2] at h3
      exact h3.symm
    have hbase : ∀ i, f (Sum.inl (D.toPlanarArcCode.base (some i))) =
        f (Sum.inr ⟨i, (E i).toPlanarArcCode.base none⟩) :=
      fun i => (congrFun (hψout i) none).symm
    have hfib : ∀ a b, K a = K b → f a = f b := by
      intro a b hab
      have h1 := g.exact (fun c => decide (f c = f a))
        (fun i p => by simp only [hseam i p]) (fun i => by simp only [hbase i]) a b hab
      have h2 : f b = f a := by simpa using h1.symm
      exact h2.symm
    have hφF : ∀ a, f (Function.surjInv g.surjective (K a)) = f a := fun a =>
      hfib _ _ (Function.surjInv_eq g.surjective _)
    refine ⟨fun r => f (Function.surjInv g.surjective r), fun a b hab => ?_,
      funext fun a => ?_, fun c => ?_⟩
    · rcases (crosses_iff_of_isGluing D E τ F K hcode g hl a b).1 hab with
        ⟨a', b', hc, rfl, rfl⟩ | ⟨i, a', b', hc, rfl, rfl⟩
      · show Γ (f (Function.surjInv g.surjective (K (Sum.inl a'))))
          (f (Function.surjInv g.surjective (K (Sum.inl b'))))
        rw [hφF, hφF]
        exact hφ a' b' hc
      · show Γ (f (Function.surjInv g.surjective (K (Sum.inr ⟨i, a'⟩))))
          (f (Function.surjInv g.surjective (K (Sum.inr ⟨i, b'⟩))))
        rw [hφF, hφF]
        exact hψ i a' b' hc
    · show f (Function.surjInv g.surjective (F.toPlanarArcCode.outerRegion a)) = β a
      rw [g.outerRegion_eq, hφF]
      exact congrFun hout a
    · have h2 : (fun r => f (Function.surjInv g.surjective r)) ∘ F.toPlanarArcCode.holeRegion c =
          ψ (τ.symm c).1 ∘ (E (τ.symm c).1).toPlanarArcCode.holeRegion (τ.symm c).2 :=
          funext fun b => by
        show f (Function.surjInv g.surjective (F.toPlanarArcCode.holeRegion c b)) = _
        rw [g.holeRegion_eq, hφF]
        rfl
      rw [h2]
      exact hψhole _ _

end Subst

end OrientedPlanarArcCode

/-- The sets of colourings of the pieces of a circle that carries the string `s`. -/
def BoundaryColourings (s : List Bool) : Type :=
  {x : Set (Option (Fin s.length) → V) // ∀ β ∈ x, IsBoundaryColouring Γ s β}

namespace OrientedPlanarArcCode

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ss : ι → List Bool} {s : List Bool}

/-- The operation of a record of an oriented planar arc diagram on sets of boundary colourings:
the set of the colourings of the outer circle that extend to an admitted colouring of the
regions whose restriction to the boundary of every hole lies in the given set. -/
def colourings (D : OrientedPlanarArcCode ι ss s) (x : ∀ i, BoundaryColourings Γ (ss i)) :
    BoundaryColourings Γ s :=
  ⟨{β | ∃ φ : Fin D.regions → V, D.IsColouring Γ φ ∧ φ ∘ D.toPlanarArcCode.outerRegion = β ∧
      ∀ i, φ ∘ D.toPlanarArcCode.holeRegion i ∈ (x i).1}, by
    rintro β ⟨φ, hφ, rfl, -⟩
    exact hφ.isBoundaryColouring⟩

/-- Two records of one oriented diagram have the same operation. -/
theorem colourings_iso {D D' : OrientedPlanarArcCode ι ss s} (h : D.Iso D')
    (x : ∀ i, BoundaryColourings Γ (ss i)) : D.colourings Γ x = D'.colourings Γ x :=
  Subtype.ext (Set.ext fun β => exists_isColouring_iff_of_iso Γ h β fun i => (x i).1)

/-- A record with the radial wiring diagram acts as the identity. -/
theorem colourings_radial {s : List Bool} (D : OrientedPlanarArcCode (Fin 1) (fun _ => s) s)
    (h : D.toArcDiagram = ArcDiagram.radial s.length) (x : BoundaryColourings Γ s) :
    D.colourings Γ (fun _ => x) = x := by
  have h0 : ∀ φ : Fin D.regions → V,
      φ ∘ D.toPlanarArcCode.holeRegion 0 = φ ∘ D.toPlanarArcCode.outerRegion := fun φ =>
    funext fun a => congrArg φ
      (PlanarArcCode.outerRegion_eq_holeRegion_of_radial D.toPlanarArcCode h a).symm
  refine Subtype.ext (Set.ext fun β => ⟨?_, fun hβ => ?_⟩)
  · rintro ⟨φ, -, rfl, h2⟩
    have h3 := h2 0
    rw [h0] at h3
    exact h3
  · obtain ⟨φ, hφ, rfl⟩ := exists_isColouring_of_radial Γ D h (x.2 β hβ)
    refine ⟨φ, hφ, rfl, fun i => ?_⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [h0]
    exact hβ

variable {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
  {ts : ∀ i, κ i → List Bool} {ι' : Type} [Fintype ι'] [DecidableEq ι']

/-- Placing records of oriented diagrams into the holes of a record composes the operations. -/
theorem colourings_subst {D : OrientedPlanarArcCode ι ss s}
    {E : ∀ i, OrientedPlanarArcCode (κ i) (ts i) (ss i)} {τ : (Σ i, κ i) ≃ ι'}
    {F : OrientedPlanarArcCode ι' (fun c => ts (τ.symm c).1 (τ.symm c).2) s}
    (h : D.IsSubst E τ F) (x : ∀ i j, BoundaryColourings Γ (ts i j)) :
    F.colourings Γ (fun c => x (τ.symm c).1 (τ.symm c).2) =
      D.colourings Γ fun i => (E i).colourings Γ (x i) := by
  obtain ⟨hcode, K, g, hl⟩ := h
  exact Subtype.ext (Set.ext fun β =>
    exists_isColouring_iff_of_isGluing Γ D E τ F hcode K g hl β fun i j => (x i j).1)

end OrientedPlanarArcCode

namespace OrientedPlanarArcDiagram

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ss : ι → List Bool} {s : List Bool}

/-- The operation of an oriented planar arc diagram on sets of boundary colourings: the
operation of any of its records, which does not depend on the names of the closed arcs and of
the regions. -/
def colourings (D : OrientedPlanarArcDiagram ι ss s) (x : ∀ i, BoundaryColourings Γ (ss i)) :
    BoundaryColourings Γ s :=
  Quot.lift (fun d : OrientedPlanarArcCode ι ss s => d.colourings Γ x)
    (fun _ _ h => OrientedPlanarArcCode.colourings_iso Γ h x) D

/-- The operation of the class of a record is the operation of the record. -/
@[simp]
theorem colourings_mk (d : OrientedPlanarArcCode ι ss s) (x : ∀ i, BoundaryColourings Γ (ss i)) :
    (mk d).colourings Γ x = d.colourings Γ x :=
  rfl

/-- An oriented planar arc diagram with the radial wiring diagram acts as the identity. -/
theorem colourings_radial {s : List Bool} (D : OrientedPlanarArcDiagram (Fin 1) (fun _ => s) s)
    (h : D.toArcDiagram = ArcDiagram.radial s.length) (x : BoundaryColourings Γ s) :
    D.colourings Γ (fun _ => x) = x := by
  obtain ⟨d, rfl⟩ := D.exists_mk
  exact d.colourings_radial Γ h x

variable {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
  {ts : ∀ i, κ i → List Bool} {ι' : Type} [Fintype ι'] [DecidableEq ι']

/-- Placing oriented planar arc diagrams into the holes of an oriented planar arc diagram
composes the operations. -/
theorem colourings_subst {D : OrientedPlanarArcDiagram ι ss s}
    {E : ∀ i, OrientedPlanarArcDiagram (κ i) (ts i) (ss i)} {τ : (Σ i, κ i) ≃ ι'}
    {F : OrientedPlanarArcDiagram ι' (fun c => ts (τ.symm c).1 (τ.symm c).2) s}
    (h : D.IsSubst E τ F) (x : ∀ i j, BoundaryColourings Γ (ts i j)) :
    F.colourings Γ (fun c => x (τ.symm c).1 (τ.symm c).2) =
      D.colourings Γ fun i => (E i).colourings Γ (x i) := by
  obtain ⟨d, e, f, rfl, he, rfl, h⟩ := h
  obtain rfl : (fun i => mk (e i)) = E := funext he
  exact OrientedPlanarArcCode.colourings_subst Γ h x

end OrientedPlanarArcDiagram

/-- The oriented planar algebra of the sets of boundary colourings: an oriented planar arc
diagram takes sets of colourings of the boundaries of its holes to the set of the colourings of
its outer circle that extend to an admitted colouring of its regions whose restriction to the
boundary of every hole lies in the given set. -/
def colouringAlgebra : OrientedPlanarAlgebra (BoundaryColourings Γ) where
  op D x := D.colourings Γ x
  op_radial _ D h x := D.colourings_radial Γ h x
  op_subst _ _ _ _ _ h x := OrientedPlanarArcDiagram.colourings_subst Γ h x

/-- The operation of the class of a record in the oriented planar algebra of boundary
colourings. -/
theorem mem_colouringAlgebra_op_mk {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}
    (D : OrientedPlanarArcCode (Fin d) ss s) (x : ∀ i, BoundaryColourings Γ (ss i))
    (β : Option (Fin s.length) → V) :
    β ∈ ((colouringAlgebra Γ).op (OrientedPlanarArcDiagram.mk D) x).1 ↔
      ∃ φ : Fin D.regions → V, D.IsColouring Γ φ ∧ φ ∘ D.toPlanarArcCode.outerRegion = β ∧
        ∀ i, φ ∘ D.toPlanarArcCode.holeRegion i ∈ (x i).1 :=
  Iff.rfl

/-- The closed arc in a disk without holes, directed counterclockwise when `inside` is `true`,
so that the region that it encloses, the region `1`, is on its left, and clockwise otherwise. -/
def OrientedPlanarArcCode.closedArc (inside : Bool) :
    OrientedPlanarArcCode (Fin 0) (fun i => i.elim0) [] :=
  .mk (.mk { pair := fun x => x, pair_pair := fun _ => rfl,
             pair_ne := fun x => x.elim (fun q => q.elim0) (fun y => y.1.elim0), loops := 1 }
      2 (fun _ => 0) (fun _ => 0) (fun _ => s(0, 1)))
    (fun _ => (if inside then 1 else 0 : Fin 2))
    (by cases inside <;> exact (show ∀ _ : Fin 1, (_ : Fin 2) ∈ s((0 : Fin 2), 1) by decide))
    (fun x => x.elim (fun q => q.elim0) (fun y => y.1.elim0))

/-- The oriented planar algebra of the colourings with two colours in which the colour on the
right of every directed arc is `false` and the colour on its left is `true` tells the
counterclockwise closed arc from the clockwise one, which are one diagram when the directions of
the closed arcs are forgotten. -/
theorem colouringAlgebra_op_closedArc_ne :
    (OrientedPlanarArcDiagram.mk (OrientedPlanarArcCode.closedArc true)).toPlanarArcDiagram =
        (OrientedPlanarArcDiagram.mk (OrientedPlanarArcCode.closedArc false)).toPlanarArcDiagram ∧
      (colouringAlgebra fun a b : Bool => a = false ∧ b = true).op
          (OrientedPlanarArcDiagram.mk (OrientedPlanarArcCode.closedArc true)) ≠
        (colouringAlgebra fun a b : Bool => a = false ∧ b = true).op
          (OrientedPlanarArcDiagram.mk (OrientedPlanarArcCode.closedArc false)) := by
  refine ⟨rfl, fun heq => ?_⟩
  have h1 : (fun _ => false) ∈ ((colouringAlgebra fun a b : Bool => a = false ∧ b = true).op
      (OrientedPlanarArcDiagram.mk (OrientedPlanarArcCode.closedArc true)) fun i => i.elim0).1 := by
    refine ⟨fun r : Fin 2 => decide (r = 1), ?_, ?_, fun i => i.elim0⟩
    · rintro a b (⟨x, -⟩ | ⟨l, h1, h2⟩)
      · exact x.elim (fun q => q.elim0) (fun y => y.1.elim0)
      · have h3 : (1 : Fin 2) = b := h2
        have h4 : s((0 : Fin 2), (1 : Fin 2)) = s(a, b) := h1
        subst h3
        clear h1 h2 l
        revert a
        exact (show ∀ a : Fin 2, s((0 : Fin 2), (1 : Fin 2)) = s(a, (1 : Fin 2)) →
          decide (a = 1) = false ∧ decide ((1 : Fin 2) = 1) = true by decide)
    · funext a
      cases a with
      | none => rfl
      | some q => exact q.elim0
  rw [heq] at h1
  obtain ⟨φ, hφ, h2, -⟩ := h1
  have h3 := hφ (1 : Fin 2) (0 : Fin 2) (Or.inr ⟨(0 : Fin 1), Sym2.eq_swap, rfl⟩)
  have h4 : φ (0 : Fin 2) = false := congrFun h2 none
  rw [h3.2] at h4
  exact Bool.noConfusion h4

end BarNatan
