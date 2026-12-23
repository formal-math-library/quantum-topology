/-
Forgetting the embedding is bijective on closed surfaces.
-/
import Canon.Lemmas.ComplementaryLemmas.PlanarMorphisms.Renaming
import Canon.Lemmas.BarNatan.EmbeddedLocal.Closed
import Canon.Lemmas.BarNatan.EmbeddedLocal.ClosedFunctor
import Canon.Lemmas.BarNatan.Underlying.Quotient
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.ModelDiscs

/-!
# Forgetting how closed surfaces lie in the cylinder

The functor from embedded to abstract cobordisms modulo the local relations is bijective on the
combinations of closed surfaces if it is bijective on those of surfaces with boundary.

## Main results

* `RefinedNotions.EmbeddedLocal.genus_eq_zero_of_contractible`: a contractible surface is a disc.
* `RefinedNotions.EmbeddedLocal.bijective_forget_map_of_port`: the reduction to surfaces with boundary.
-/

open CategoryTheory Set Metric BarNatan BarNatan.CylinderCobordism BarNatan.EmbeddedCob3
  BarNatan.Underlying AlgebraicTopology

noncomputable section

namespace RefinedNotions.EmbeddedLocal

variable {k : ℕ} {b : Fin k → ℂ} {hb : StrictMono fun i => (b i).arg} {S S' : Set ℂ}
  {hS : IsSmoothing (range b) S} {hS' : IsSmoothing (range b) S'}

/-- **A contractible surface** is a disc. -/
theorem genus_eq_zero_of_contractible {C : Set (ℂ × ℝ)} [ContractibleSpace C]
    (hC : IsCobordism (range b) S' S C) {X : Cobordism (smoothing hb hS) (smoothing hb hS')}
    (hX : IsUnderlying hb hS hS' C X) (x : Port (smoothing hb hS) (smoothing hb hS')) :
    X.genus x = 0 ∧ X.closed = 0 := by
  have hconn : IsPreconnected C := isPreconnected_iff_preconnectedSpace.2 inferInstance
  obtain ⟨p, hp⟩ := (isConnected_edge hb hS hS' x).nonempty
  have hx : component C (edge hb hS hS' x) = C := by
    rw [component_eq (isConnected_edge hb hS hS' x).isPreconnected (edge_subset hb _ hC x) hp,
      hconn.connectedComponentIn (edge_subset hb _ hC x hp)]
  constructor
  · have h := hX.euler_eq x
    rw [hx, Geometry.SimplicialComplex.eulerCharacteristic_eq_one_of_contractibleSpace] at h
    omega
  · have h2 : closedPieces C = ∅ := eq_empty_of_forall_notMem fun P hP => by
      obtain ⟨p, hp, rfl⟩ := hP.1
      have h3 := component_edge_notMem_closedPieces (hS' := hS') hb hS hC x
      rw [hx] at h3
      rw [hconn.connectedComponentIn hp] at hP
      exact h3 hP
    refine Multiset.eq_zero_of_forall_notMem fun g hg => ?_
    have h := hX.count_closed g
    rw [h2] at h
    simp only [mem_empty_iff_false, false_and, ofPred_false, ncard_empty] at h
    exact (Multiset.count_eq_zero.1 h) hg

/-- Two cobordisms with at most one port. -/
theorem eq_of_subsingleton {O O' : Smoothing k} [Subsingleton (Port O O')] {X Y : Cobordism O O'}
    (hg : ∀ x, X.genus x = Y.genus x) (hc : X.closed = Y.closed) : X = Y :=
  Cobordism.ext' (fun x y => by
    rw [Subsingleton.elim y x]
    exact iff_of_true (X.rel.refl x) (Y.rel.refl x)) hg hc

/-- A surface between an empty smoothing and one loop has one port. -/
theorem subsingleton_port {O : Smoothing k} [IsEmpty (Port O O)] :
    Subsingleton (Port O (O.addLoops 1)) ∧ Subsingleton (Port (O.addLoops 1) O) := by
  have h : ∀ x : Port O (O.addLoops 1), x = Sum.inr (Sum.inr (O.newLoop 0)) := fun x => by
    rcases Cobordism.capPort_cases x with ⟨i, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨j, rfl⟩
    · exact isEmptyElim (Sum.inl i : Port O O)
    · exact isEmptyElim (Sum.inr (Sum.inl l) : Port O O)
    · exact isEmptyElim (Sum.inr (Sum.inl l) : Port O O)
    · rw [Subsingleton.elim j 0]
  have h' : ∀ x : Port (O.addLoops 1) O, x = Cobordism.newPort O O 0 := fun x => by
    rcases Cobordism.exists_oldPort_or_newPort x with ⟨y, rfl⟩ | ⟨j, rfl⟩
    · exact isEmptyElim y
    · rw [Subsingleton.elim j 0]
  exact ⟨⟨fun x y => (h x).trans (h y).symm⟩, ⟨fun x y => (h' x).trans (h' y).symm⟩⟩

variable (hb) in
/-- A connected curve off the circle is one loop. -/
def isoAddLoops (hS : IsSmoothing (range b) S) (hS' : IsSmoothing (range b) S') (h : S = ∅)
    (h' : IsConnected S') (hd : Disjoint S' (sphere 0 1)) :
    (smoothing hb hS').Iso ((smoothing hb hS).addLoops 1) where
  pair_eq i := absurd (mem_of_isSmoothing hS i).1 (h ▸ notMem_empty _)
  loop :=
    have : IsEmpty (smoothing hb hS).Loop := ⟨fun K => by
      obtain ⟨p, hp, -⟩ := K.2.1
      exact notMem_empty p (h ▸ hp)⟩
    { toFun := fun _ => Sum.inr 0
      invFun := fun _ => ⟨S', ⟨h'.nonempty.choose, h'.nonempty.choose_spec,
        h'.isPreconnected.connectedComponentIn h'.nonempty.choose_spec⟩, hd⟩
      left_inv := fun K => Subtype.ext (by
        obtain ⟨p, hp, h⟩ := K.2.1
        rw [← h, h'.isPreconnected.connectedComponentIn hp])
      right_inv := fun m => by
        rcases m with m | m
        · exact isEmptyElim m
        · exact congrArg Sum.inr (Subsingleton.elim _ _) }

variable (hB : range b = ∅)

/-- The round curve is a loop added to the empty curve. -/
def roundIso (hb : StrictMono fun i => (b i).arg) :
    (smoothing hb (isSmoothing_of_range_eq hB roundCurve)).Iso
      ((smoothing hb (isSmoothing_of_range_eq hB emptyCurve)).addLoops 1) :=
  isoAddLoops hb _ _ rfl
    (isConnected_sphere (by simp) (0 : ℂ) (by norm_num))
    (disjoint_left.2 fun z hz hz' => by
      have h : ‖z‖ = 1 / 2 := mem_sphere_zero_iff_norm.1 hz
      rw [mem_sphere_zero_iff_norm, h] at hz'
      norm_num at hz')

/-- The empty curve has no ports. -/
theorem isEmpty_port_emptyCurve :
    IsEmpty (Port (smoothing hb (isSmoothing_of_range_eq hB emptyCurve))
      (smoothing hb (isSmoothing_of_range_eq hB emptyCurve))) := by
  have h : IsEmpty (smoothing hb (isSmoothing_of_range_eq hB emptyCurve)).Loop := ⟨fun K => by
    obtain ⟨p, hp, -⟩ := K.2.1
    exact notMem_empty p hp⟩
  refine ⟨fun x => ?_⟩
  rcases x with i | l | l
  · exact notMem_empty _ (hB ▸ mem_range_self i)
  · exact isEmptyElim l
  · exact isEmptyElim l

/-- **The cap** is a disc above the empty smoothing. -/
theorem comp_ofIso_roundIso
    {X : Cobordism (smoothing hb (isSmoothing_of_range_eq hB emptyCurve))
      (smoothing hb (isSmoothing_of_range_eq hB roundCurve))}
    (hX : (forget hb hB).map roundCap = Cob3.homMk X) :
    X.comp (Cobordism.ofIso (roundIso hB hb)) = Cobordism.disksOn _ fun _ => 0 := by
  have := ComparisonTheorems.WehrliEmbedded.contractibleSpace_cap
  have := isEmpty_port_emptyCurve hB (hb := hb)
  have := (subsingleton_port (O := smoothing hb (isSmoothing_of_range_eq hB emptyCurve))).1
  have hX' := genus_eq_zero_of_contractible
    (isCobordism_of_range_eq hB LevelSurface.isCobordism_cap) ((forget_map_homMk_eq_iff hb hB).1 hX)
  rw [Cobordism.comp_ofIso]
  refine eq_of_subsingleton (fun x => ?_) ?_
  · rw [Subsingleton.elim x (Sum.inr (Sum.inr (Smoothing.newLoop _ 0)))]
    exact (hX' _).1
  · rw [Cobordism.transport_closed]
    exact (hX' ((portEquiv (Smoothing.Iso.refl _) (roundIso hB hb)).symm
      (Sum.inr (Sum.inr (Smoothing.newLoop _ 0))))).2

/-- **The cup** is a disc below the empty smoothing. -/
theorem eq_ofIso_roundIso_comp
    {X : Cobordism (smoothing hb (isSmoothing_of_range_eq hB roundCurve))
      (smoothing hb (isSmoothing_of_range_eq hB emptyCurve))}
    (hX : (forget hb hB).map roundCup = Cob3.homMk X) :
    X = (Cobordism.ofIso (roundIso hB hb)).comp (Cob3l.lid _ 0) := by
  have := ComparisonTheorems.WehrliEmbedded.contractibleSpace_cup
  have := isEmpty_port_emptyCurve hB (hb := hb)
  have := (subsingleton_port (O := smoothing hb (isSmoothing_of_range_eq hB emptyCurve))).2
  have hX' := genus_eq_zero_of_contractible
    (isCobordism_of_range_eq hB LevelSurface.isCobordism_cup) ((forget_map_homMk_eq_iff hb hB).1 hX)
  have : Subsingleton (Port (smoothing hb (isSmoothing_of_range_eq hB roundCurve))
      (smoothing hb (isSmoothing_of_range_eq hB emptyCurve))) :=
    (portEquiv (roundIso hB hb) (Smoothing.Iso.refl _)).subsingleton
  rw [Cobordism.ofIso_comp]
  refine eq_of_subsingleton (fun x => ?_) ?_
  · rw [Subsingleton.elim x ((portEquiv (roundIso hB hb) (Smoothing.Iso.refl _)).symm
      (Cobordism.newPort _ _ 0))]
    exact (hX' _).1
  · rw [Cobordism.transport_closed]
    exact (hX' ((portEquiv (roundIso hB hb) (Smoothing.Iso.refl _)).symm
      (Cobordism.newPort _ _ 0))).2

/-- A surface with a curve that is not empty has a port. -/
theorem nonempty_port (hS : IsSmoothing (range b) S) (hS' : IsSmoothing (range b) S')
    (h : S'.Nonempty) : Nonempty (Port (smoothing hb hS) (smoothing hb hS')) := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨i | l, -⟩ := exists_eq_part hb hS' ⟨z, hz, rfl⟩
  exacts [⟨Sum.inl i⟩, ⟨Sum.inr (Sum.inr l)⟩]

/-- **Forgetting the embedding is bijective on closed surfaces** if it is so on surfaces with
boundary. -/
theorem bijective_forget_map_emptyCurve
    (hF : ∀ S S' : EmbeddedCob3 ∅, Nonempty (Port (smoothing hb (isSmoothing_of_range_eq hB S))
      (smoothing hb (isSmoothing_of_range_eq hB S'))) → Function.Bijective
        ((EmbeddedCob3l.forget hb hB).map : (EmbeddedCob3l.of S ⟶ EmbeddedCob3l.of S') → _)) :
    Function.Bijective ((EmbeddedCob3l.forget hb hB).map :
      (EmbeddedCob3l.of emptyCurve ⟶ EmbeddedCob3l.of emptyCurve) → _) := by
  have hE := isEmpty_port_emptyCurve hB (hb := hb)
  have : IsEmpty (Port ((EmbeddedCob3l.forget hb hB).obj (EmbeddedCob3l.of emptyCurve)).smoothing
    ((EmbeddedCob3l.forget hb hB).obj (EmbeddedCob3l.of emptyCurve)).smoothing) := hE
  have hne : SphereModels.torus.Nonempty := by
    obtain ⟨e⟩ := SphereModels.nonempty_homeomorph_torus
    exact ⟨_, (e (1, 1)).2⟩
  obtain ⟨T, A, D, hT, hA, hAv, hD, hDv, h⟩ :=
    exists_isotopicIn_stack SphereModels.isCobordism_torus hne
  refine bijective_map_of_closed (EmbeddedCob3l.forget hb hB) (fun S S' h => hF S.as S'.as h)
    (X := EmbeddedCob3l.of emptyCurve) (c := EmbeddedCob3l.of roundCurve)
    (T := EmbeddedCob3l.of (EmbeddedCob3.of T hA.1))
    (a := EmbeddedCob3l.homMk roundCap) (b := EmbeddedCob3l.homMk roundCup)
    (a' := EmbeddedCob3l.homMk (homMk A hA hAv)) (b' := EmbeddedCob3l.homMk (homMk D hD hDv))
    (fun f => ?_) (ComplementaryLemmas.PlanarMorphisms.renameLoops (roundIso hB hb)) ?_ ?_ ?_ ?_ ?_ ?_
  · obtain ⟨n, hn⟩ := exists_sub_zsmul_mem_closure (S := emptyCurve) rfl f
    refine ⟨n, AddSubgroup.closure_mono ?_ hn⟩
    rintro _ ⟨S', h, a, b, rfl⟩
    exact ⟨EmbeddedCob3l.of S', nonempty_port (hb := hb) (isSmoothing_of_range_eq hB emptyCurve)
      (isSmoothing_of_range_eq hB S') h, EmbeddedCob3l.homMk a, EmbeddedCob3l.homMk b,
      EmbeddedCob3l.homMk_comp a b⟩
  · exact ⟨Sum.inr (Sum.inl ((roundIso hB hb).loop.symm (Sum.inr 0)))⟩
  · exact (congrArg (· ≫ _) (EmbeddedCob3l.forget_map_homMk' hb hB roundCap)).trans
      ((Cob3l.homMk_comp _ _).trans (congrArg Cob3l.homMk (comp_ofIso_roundIso hB rfl)))
  · exact (EmbeddedCob3l.forget_map_homMk' hb hB roundCup).trans
      ((congrArg Cob3l.homMk (eq_ofIso_roundIso_comp hB rfl)).trans (Cob3l.homMk_comp _ _).symm)
  · exact (EmbeddedCob3l.homMk_comp _ _).trans homMk_roundCap_comp_roundCup
  · exact nonempty_port (hb := hb) (isSmoothing_of_range_eq hB emptyCurve)
      (isSmoothing_of_range_eq hB (EmbeddedCob3.of T hA.1)) hT
  · exact (EmbeddedCob3l.homMk_comp _ _).trans ((congrArg EmbeddedCob3l.homMk
      (Quotient.sound h.symm.boundaryIsotopic)).trans homMk_torus)

omit hB in
/-- **Forgetting the embedding is bijective on morphisms** if it is so on the combinations of
surfaces with boundary. -/
theorem bijective_forget_map_of_port {B : Set ℂ} (hB : range b = B)
    (hF : ∀ S S' : EmbeddedCob3 B, Nonempty (Port (smoothing hb (isSmoothing_of_range_eq hB S))
      (smoothing hb (isSmoothing_of_range_eq hB S'))) → Function.Bijective
        ((EmbeddedCob3l.forget hb hB).map : (EmbeddedCob3l.of S ⟶ EmbeddedCob3l.of S') → _))
    (S S' : EmbeddedCob3 B) : Function.Bijective
      ((EmbeddedCob3l.forget hb hB).map : (EmbeddedCob3l.of S ⟶ EmbeddedCob3l.of S') → _) := by
  by_cases h : Nonempty (Port (smoothing hb (isSmoothing_of_range_eq hB S))
      (smoothing hb (isSmoothing_of_range_eq hB S')))
  · exact hF S S' h
  · have hS' : curve S' = ∅ := not_nonempty_iff_eq_empty.1 fun h' => h (nonempty_port _ _ h')
    have hS : curve S = ∅ := not_nonempty_iff_eq_empty.1 fun ⟨z, hz⟩ => h <| by
      obtain ⟨i | l, -⟩ := exists_eq_part hb (isSmoothing_of_range_eq hB S) ⟨z, hz, rfl⟩
      exacts [⟨Sum.inl i⟩, ⟨Sum.inr (Sum.inl l)⟩]
    obtain rfl : B = ∅ := by
      rw [← (show IsSmoothing B (curve S) from S.2).2.2.2.2, hS, empty_inter]
    obtain rfl : S = emptyCurve := Subtype.ext hS
    obtain rfl : S' = emptyCurve := Subtype.ext hS'
    exact bijective_forget_map_emptyCurve hB hF

end RefinedNotions.EmbeddedLocal
