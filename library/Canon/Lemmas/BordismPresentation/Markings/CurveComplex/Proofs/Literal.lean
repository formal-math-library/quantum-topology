/-
The flag complex of the essential curves of a surface is simply connected.
-/
import Canon.Lemmas.BordismPresentation.Markings.CurveComplex.Proofs.Descent
import Canon.Lemmas.BordismPresentation.Markings.CurveComplex.Proofs.Glue
import Canon.Lemmas.Surface.PuncturedType
import Canon.Lemmas.Surface.TypeCompact

/-!
# The complex of essential curves

On a surface of genus `g` with `n` punctures the graph of essential curves, disjointness being
adjacency, is connected for `3 g + n ≥ 5`, and its flag complex is simply connected for
`3 g + n ≥ 6`: it is covered by the curves whose class is near a given one, with the curve graph
of classes as nerve, and the closed walks in a piece are null by the descent on crossings with
one smooth curve of the class.

## Main results

* `BordismPresentation.CurveComplex.nil_of_near`: closed walks of curves near one class.
* `BordismPresentation.CurveComplex.exists_walk_isotopic`: walks between isotopic curves.
* `BordismPresentation.CurveComplex.literalGraph_connected`: connectedness.
* `BordismPresentation.CurveComplex.literalGraph_isSimplyConnectedWith`: simple connectivity.
-/

noncomputable section

open Set Function Filter Topology Surface SimpleGraph
open scoped Manifold ContDiff

namespace BordismPresentation.CurveComplex

open Canon (SimpleClosedCurve ManifoldOrientation)
open FlagWalks

variable {g : ℕ} {U : TopologicalSpace.Opens (standard g)} [CompactSpace (standard g)]

/-- The orientation of an open piece of the standard surface. -/
private def orientation (U : TopologicalSpace.Opens (standard g)) :
    ManifoldOrientation (𝓡 2) U :=
  Manifold.Orientation.toOther ((standardOrientation g).restrictOpens U)

/-- A curve whose class is near `a` is missed by a loop homotopic to a given smooth member of
`a`. -/
theorem exists_avoiding_of_near {a : EssentialCurveClass U} {x : Set U}
    (hx : IsEssentialCurve x) (hn : Near (curveGraph U) (EssentialCurveClass.mk x hx) a)
    {y c : SimpleClosedCurve (𝓡 2) U} (hy : y.range ∈ a)
    (hxc : IsotopicB x c.range) :
    ∃ ψ, LoopHomotopic y.toFun ψ ∧ ∀ t, ψ t ∉ c.range := by
  obtain ⟨X, Y, hX, hY, hXY⟩ : ∃ X Y : Set U,
      X ∈ EssentialCurveClass.mk x hx ∧ Y ∈ a ∧ Disjoint X Y := by
    rcases hn with rfl | ⟨-, X, Y, hX, hY, hXY⟩
    · obtain ⟨Y, -, hxY, hYe, hiso, -⟩ := exists_push (orientation U) hx isOpen_univ
        (subset_univ x) (Fin.elim0 (α := SimpleClosedCurve (𝓡 2) U))
      exact ⟨x, Y.range, ⟨hx, rfl⟩, EssentialCurveClass.mem_of_isotopicB ⟨hx, rfl⟩ hYe hiso, hxY⟩
    · exact ⟨X, Y, hX, hY, hXY⟩
  -- smooth members, still disjoint
  obtain ⟨X', hX'Y, -, hX'e, hX'iso, -⟩ := exists_push (orientation U) hX.1
    hY.1.1.isCompact.isClosed.isOpen_compl (subset_compl_iff_disjoint_right.2 hXY)
    (Fin.elim0 (α := SimpleClosedCurve (𝓡 2) U))
  obtain ⟨Y', hY'X, -, hY'e, hY'iso, -⟩ := exists_push (orientation U) hY.1
    X'.isCompact_range.isClosed.isOpen_compl
    (subset_compl_iff_disjoint_right.2 (subset_compl_iff_disjoint_right.1 hX'Y).symm)
    (Fin.elim0 (α := SimpleClosedCurve (𝓡 2) U))
  obtain ⟨ε, -, hh⟩ := exists_sign_loopHomotopic_of_isotopicB y.contMDiff_toFun.continuous
    y.periodic y.injective_mod Y'.contMDiff_toFun.continuous Y'.periodic Y'.injective_mod
    (EssentialCurveClass.isotopicB_of_mem hy (EssentialCurveClass.mem_of_isotopicB hY hY'e hY'iso))
  obtain ⟨δ, hδ, hh'⟩ := exists_sign_loopHomotopic_of_isotopicB c.contMDiff_toFun.continuous
    c.periodic c.injective_mod X'.contMDiff_toFun.continuous X'.periodic X'.injective_mod
    (hxc.symm.trans ((EssentialCurveClass.isotopicB_of_mem ⟨hx, rfl⟩ hX).trans hX'iso))
  exact exists_avoiding_of_isHomotopicTo (orientation U)
    (X'.not_loopHomotopic_const_of_not_boundsDisk (orientation U) hX'e.2.1) (c := c)
    ⟨δ, hδ, hh'⟩ hh fun t => fun h => hY'X ⟨ε * t, rfl⟩ h

/-- Finitely many essential curves have smooth copies off them, transverse to given curves, with
disjointness kept. -/
private theorem exists_copies (S : Finset {C : Set U // IsEssentialCurve C}) {κ : Type*}
    [Finite κ]
    (y : κ → SimpleClosedCurve (𝓡 2) U) :
    ∃ c : S → SimpleClosedCurve (𝓡 2) U, (∀ x, IsEssentialCurve (c x).range ∧
        IsotopicB x.1.1 (c x).range ∧ Disjoint x.1.1 (c x).range ∧ ∀ i, (c x).IsTransverse (y i)) ∧
      ∀ x z : S, Disjoint x.1.1 z.1.1 →
        Disjoint (c x).range (c z).range ∧ Disjoint x.1.1 (c z).range := by
  classical
  have hsep : ∀ q : S × S, ∃ N : Set U × Set U, IsOpen N.1 ∧ IsOpen N.2 ∧ q.1.1.1 ⊆ N.1 ∧
      q.2.1.1 ⊆ N.2 ∧ (Disjoint q.1.1.1 q.2.1.1 → Disjoint N.1 N.2) := fun q => by
    by_cases h : Disjoint q.1.1.1 q.2.1.1
    · obtain ⟨A, B, hA, hB, hqA, hqB, hAB⟩ := SeparatedNhds.of_isCompact_isCompact
        q.1.1.2.1.isCompact q.2.1.2.1.isCompact h
      exact ⟨(A, B), hA, hB, hqA, hqB, fun _ => hAB⟩
    · exact ⟨(univ, univ), isOpen_univ, isOpen_univ, subset_univ _, subset_univ _,
        fun e => absurd e h⟩
  choose N hN₁ hN₂ hN₁' hN₂' hN using hsep
  have hpush : ∀ x : S, ∃ c : SimpleClosedCurve (𝓡 2) U,
      c.range ⊆ (⋂ z, (N (x, z)).1 ∩ (N (z, x)).2) ∧ Disjoint x.1.1 c.range ∧
        IsEssentialCurve c.range ∧ IsotopicB x.1.1 c.range ∧ ∀ i, c.IsTransverse (y i) :=
    fun x => exists_push (orientation U) x.1.2
      (isOpen_iInter_of_finite fun z => (hN₁ _).inter (hN₂ _))
      (subset_iInter fun z => subset_inter (hN₁' (x, z)) (hN₂' (z, x))) y
  choose c hcN hcd hce hci hct using hpush
  refine ⟨c, fun x => ⟨hce x, hci x, hcd x, hct x⟩, fun x z h => ?_⟩
  have hz : (c z).range ⊆ (N (x, z)).2 := fun w hw => (mem_iInter.1 (hcN z hw) x).2
  exact ⟨(hN (x, z) h).mono (fun w hw => (mem_iInter.1 (hcN x hw) z).1) hz,
    (hN (x, z) h).mono (hN₁' (x, z)) hz⟩

variable [ConnectedSpace U]

/-- **Closed walks near one class.**  A closed walk of curves whose classes are near one class is
null. -/
theorem nil_of_near {a : EssentialCurveClass U} {u : {C : Set U // IsEssentialCurve C}}
    (p : (literalGraph U).Walk u u)
    (hp : ∀ x ∈ p.support, Near (curveGraph U) (classOf x) a) :
    WalkHomotopic (triangleCells (literalGraph U)) p .nil := by
  classical
  obtain ⟨Y, hY, rfl⟩ := a.exists_mk
  obtain ⟨y, -, -, hye, hyiso, -⟩ := exists_push (orientation U) hY isOpen_univ (subset_univ Y)
    (Fin.elim0 (α := SimpleClosedCurve (𝓡 2) U))
  have hya := EssentialCurveClass.mem_of_isotopicB (a := EssentialCurveClass.mk Y hY) ⟨hY, rfl⟩
    hye hyiso
  obtain ⟨c, hc, hdis⟩ := exists_copies p.support.toFinset fun _ : Unit => y
  let f : {C : Set U // IsEssentialCurve C} → {C : Set U // IsEssentialCurve C} := fun x =>
    if h : x ∈ p.support.toFinset then ⟨(c ⟨x, h⟩).range, (hc ⟨x, h⟩).1⟩ else x
  have hf : ∀ x (h : x ∈ p.support.toFinset), f x = ⟨(c ⟨x, h⟩).range, (hc ⟨x, h⟩).1⟩ :=
    fun x h => dif_pos h
  obtain ⟨p', hp', hnil⟩ := exists_rerouted {x | x ∈ p.support.toFinset} f f
    (fun x hx => by
      rw [hf x hx]; exact .inr (literalGraph_adj_of_disjoint (hc ⟨x, hx⟩).2.2.1))
    (fun x _ => .refl _)
    (fun x hx z hz hxz => by
      obtain ⟨h1, h2⟩ := hdis ⟨x, hx⟩ ⟨z, hz⟩ hxz.2
      rw [hf x hx, hf z hz]
      exact ⟨.inr (literalGraph_adj_of_disjoint h2), .inr (literalGraph_adj_of_disjoint h1),
        .inr (literalGraph_adj_of_disjoint h1), .inr (literalGraph_adj_of_disjoint h1)⟩) p
    (fun x hx => List.mem_toFinset.2 hx)
  refine hnil (nil_of_avoiding (orientation U) (c := c) (fun k => (hc k).1) hye
    (fun k => (hc k).2.2.2 ()) (fun k => exists_avoiding_of_near k.1.2
      (hp _ (List.mem_toFinset.1 k.2)) hya (hc k).2.1) p' fun x hx => ?_)
  obtain ⟨z, hz, rfl⟩ := hp' x hx
  exact ⟨⟨z, hz⟩, by rw [hf z hz]⟩

/-- Isotopic curves are joined by a walk of curves isotopic to both. -/
theorem exists_walk_isotopic {u v : {C : Set U // IsEssentialCurve C}}
    (he : classOf u = classOf v) :
    ∃ p : (literalGraph U).Walk u v, ∀ x ∈ p.support, classOf x = classOf u := by
  have h : IsotopicB u.1 v.1 := (EssentialCurveClass.mk_eq_mk_iff u.2 v.2).1 he
  obtain ⟨y, -, hvy, hye, hyiso, -⟩ := exists_push (orientation U) v.2 isOpen_univ (subset_univ _)
    (Fin.elim0 (α := SimpleClosedCurve (𝓡 2) U))
  obtain ⟨c, -, huc, hce, hciso, hct⟩ := exists_push (orientation U) u.2 isOpen_univ
    (subset_univ _) fun _ : Unit => y
  have hcy : IsotopicB c.range y.range := hciso.symm.trans (h.trans hyiso)
  have hav := exists_avoiding_of_near (a := EssentialCurveClass.mk u.1 u.2) u.2 (.refl _)
    (EssentialCurveClass.mem_of_isotopicB ⟨u.2, rfl⟩ hye (h.trans hyiso)) hciso
  obtain ⟨p, hp⟩ := exists_walk_of_avoiding (orientation U) hce hye hcy (hct ()) hav
  refine ⟨.cons (literalGraph_adj_of_disjoint (D := ⟨c.range, hce⟩) huc)
    (p.concat (literalGraph_adj_of_disjoint (C := ⟨y.range, hye⟩) hvy.symm)), fun x hx => ?_⟩
  simp only [Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append,
    List.not_mem_nil, or_false] at hx
  refine ((EssentialCurveClass.mk_eq_mk_iff u.2 x.2).2 ?_).symm
  rcases hx with rfl | hx | rfl
  exacts [IsotopicB.refl _, hciso.trans (hp x hx), h]

omit [ConnectedSpace U] in
/-- A punctured surface is homeomorphic to a connected open piece of the standard surface. -/
private theorem exists_model {S Sbar : Type} [TopologicalSpace S] [TopologicalSpace Sbar]
    {ι : S → Sbar} {g n : ℕ} (hS : IsPuncturedSurface ι g n) :
    CompactSpace (standard g) ∧ ∃ U : TopologicalSpace.Opens (standard g),
      ConnectedSpace U ∧ Nonempty (U ≃ₜ S) ∧
      ∃ ι' : U → Sbar, IsPuncturedSurface ι' g n := by
  have := hS.isOfType.connectedSpace
  obtain ⟨hbar, hι, hfin, hcard⟩ := hS
  obtain ⟨h⟩ := hbar.nonempty_homeomorph_standard
  let U : TopologicalSpace.Opens (standard g) :=
    ⟨range (h ∘ ι), (h.isOpenEmbedding.comp hι).isOpen_range⟩
  let e : S ≃ₜ U := (h.isOpenEmbedding.comp hι).toHomeomorph
  refine ⟨(isOfType_standard_iff.2 rfl).compactSpace, U,
    e.surjective.connectedSpace e.continuous, ⟨e.symm⟩, ι ∘ e.symm, hbar,
    hι.comp e.symm.isOpenEmbedding, ?_, ?_⟩ <;>
  rwa [range_comp, e.symm.surjective.range_eq, image_univ]

/-- The graph of essential curves is connected for `3 g + n ≥ 5`. -/
theorem literalGraph_connected {S Sbar : Type} [TopologicalSpace S] [TopologicalSpace Sbar]
    {ι : S → Sbar} {g n : ℕ} (hS : IsPuncturedSurface ι g n) (hgn : 5 ≤ 3 * g + n) :
    (literalGraph S).Connected := by
  obtain ⟨hcpt, U, hU, ⟨e⟩, ι', hι'⟩ := exists_model hS
  exact (literalGraphCongr e).connected_iff.1
    (literalGraph_connected_of_classes hι' hgn fun _ _ => exists_walk_isotopic)

/-- **The complex of essential curves is simply connected** for `3 g + n ≥ 6`. -/
theorem literalGraph_isSimplyConnectedWith {S Sbar : Type} [TopologicalSpace S]
    [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ} (hS : IsPuncturedSurface ι g n)
    (hgn : 6 ≤ 3 * g + n) :
    (literalGraph S).IsSimplyConnectedWith (triangleCells (literalGraph S)) := by
  obtain ⟨hcpt, U, hU, ⟨e⟩, ι', hι'⟩ := exists_model hS
  exact isSimplyConnectedWith_of_iso
    (literalGraph_isSimplyConnectedWith_of_classes hι' hgn (fun _ _ => exists_walk_isotopic)
      fun _ _ => nil_of_near) (literalGraphCongr e)

end BordismPresentation.CurveComplex
