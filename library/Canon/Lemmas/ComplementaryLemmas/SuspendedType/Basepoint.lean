/-
The suspended types of spaces with a disjoint base point.
-/
import Canon.AlgebraicTopology.HomologyTheory.EilenbergSteenrod
import Canon.Lemmas.ComplementaryLemmas.SuspendedType.TruncationMap
import Canon.Lemmas.HomotopyGroup.BasedMapCube
import Canon.Lemmas.Topology.CubeLifts
import Canon.Lemmas.Topology.CWComplex.Suspension

/-!
# Suspended types of spaces with a disjoint base point

The circle is the suspension of two points.

## Main results

* `ComplementaryLemmas.isWeakHomotopyEquiv_addBasepoint_map`: a disjoint base point preserves weak homotopy
  equivalences.
* `ComplementaryLemmas.nonempty_pi_suspension_truncation_point`: the suspended type of the point with a
  disjoint base point has an infinite cyclic fundamental group.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite Topology DeltaGeneratedQuillen CobordismProgram.Realization
open scoped unitInterval Topology.Homotopy

namespace ComplementaryLemmas

/-- A map from a connected space to a disjoint union lies in one summand. -/
theorem exists_eq_inl_or_eq_inr {K Y Z : Type*} [TopologicalSpace K] [ConnectedSpace K]
    [TopologicalSpace Y] [TopologicalSpace Z] (F : C(K, Y ⊕ Z)) :
    (∃ F' : C(K, Y), ∀ k, F k = .inl (F' k)) ∨ ∃ F' : C(K, Z), ∀ k, F k = .inr (F' k) := by
  rcases Sum.isConnected_iff.1 (isConnected_range F.continuous) with ⟨t, -, ht⟩ | ⟨t, -, ht⟩
  · choose F' hF' using fun k => ht.subset ⟨k, rfl⟩
    exact .inl ⟨⟨F', IsEmbedding.inl.continuous_iff.2 (F.continuous.congr fun k => (hF' k).2.symm)⟩,
      fun k => (hF' k).2.symm⟩
  · choose F' hF' using fun k => ht.subset ⟨k, rfl⟩
    exact .inr ⟨⟨F', IsEmbedding.inr.continuous_iff.2 (F.continuous.congr fun k => (hF' k).2.symm)⟩,
      fun k => (hF' k).2.symm⟩

/-- **A disjoint base point preserves weak homotopy equivalences.** -/
theorem isWeakHomotopyEquiv_addBasepoint_map {X Y : TopCat.{u}} {f : X ⟶ Y}
    (hf : f.hom.IsWeakHomotopyEquiv) :
    (PointedTopCat.addBasepoint.map f).right.hom.IsWeakHomotopyEquiv := by
  let S : C(X ⊕ PUnit.{u + 1}, Y ⊕ PUnit.{u + 1}) := (PointedTopCat.addBasepoint.map f).right.hom
  let j : EndPaths f.hom → EndPaths S := fun e =>
    ⟨(.inl e.1.1, (⟨.inl, continuous_inl⟩ : C(Y, Y ⊕ PUnit.{u + 1})).comp e.1.2), congrArg _ e.2⟩
  have hj : IsEmbedding j := by
    have h : IsEmbedding fun e => (j e).1 := (IsEmbedding.inl.prodMap
      (ContinuousMap.isEmbedding_postcomp _ IsEmbedding.inl)).comp IsEmbedding.subtypeVal
    exact .of_comp (h.continuous.subtype_mk _) continuous_subtype_val h
  have hI : ConnectedSpace I := inferInstance
  have key : HasCubeLifts (endPathsStart S) := by
    intro n h F hF
    rcases exists_eq_inl_or_eq_inr F with ⟨F', hF'⟩ | ⟨F', hF'⟩
    · have hh : ∀ b, ∃ e, j e = h b := fun b => by
        have hb := (hF' b).symm.trans (hF b)
        generalize h b = e at hb
        obtain ⟨⟨a, γ⟩, hγ⟩ := e
        rcases exists_eq_inl_or_eq_inr γ with ⟨γ', hγ'⟩ | ⟨γ', hγ'⟩
        · rcases a with a | a
          · exact ⟨⟨(a, γ'), Sum.inl_injective ((hγ' 1).symm.trans hγ)⟩,
              Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t => (hγ' t).symm))⟩
          · exact absurd ((hγ' 1).symm.trans hγ) Sum.inl_ne_inr
        · exact absurd (hb.trans (hγ' 0)) Sum.inl_ne_inr
      choose h' hh' using hh
      obtain ⟨L, hL, hLF⟩ := hasCubeLifts_endPathsStart hf n
        ⟨h', hj.continuous_iff.2 (h.continuous.congr fun b => (hh' b).symm)⟩ F' fun b =>
          Sum.inl_injective ((hF' b).symm.trans ((hF b).trans
            (congrArg (endPathsStart S) (hh' b)).symm))
      exact ⟨⟨fun c => j (L c), hj.continuous.comp L.continuous⟩,
        fun b => (congrArg j (hL b)).trans (hh' b), ContinuousMap.ext fun c =>
          (congrArg Sum.inl (DFunLike.congr_fun hLF c)).trans (hF' c).symm⟩
    · refine ⟨.const _ ⟨(.inr ⟨⟩, .const I (.inr ⟨⟩)), rfl⟩, fun b => ?_,
        ContinuousMap.ext fun c => (hF' c).symm⟩
      have hb := (hF' b).symm.trans (hF b)
      generalize h b = e at hb
      obtain ⟨⟨a, γ⟩, hγ⟩ := e
      rcases exists_eq_inl_or_eq_inr γ with ⟨γ', hγ'⟩ | ⟨γ', hγ'⟩
      · exact absurd (hb.trans (hγ' 0)) Sum.inr_ne_inl
      · rcases a with a | a
        · exact absurd ((hγ' 1).symm.trans hγ) Sum.inr_ne_inl
        · exact Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t => (hγ' t).symm))
  exact isPiBijective_comp (isPiBijective_constantEndPath S) (isPiBijective_of_hasCubeLifts key)

/-- The realisation of the singular set of a totally disconnected space has no further points. -/
theorem exists_eq_pointOf {T : TopCat.{u}} [TotallyDisconnectedSpace T]
    (p : SSet.toTop.obj (TopCat.toSSet.obj T)) : ∃ x : T, p = pointOf x := by
  obtain ⟨n, s, t, rfl⟩ := SSet.exists_simplexMap_eq p
  have : PathConnectedSpace (_root_.stdSimplex ℝ (Fin (n + 1))) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_stdSimplex _)
  have h : s = SSet.constSimplex (pointVertex (TopCat.toSSetObjEquiv T (op ⦋n⦌) s t)) n :=
    (TopCat.toSSetObjEquiv T (op ⦋n⦌)).injective (ContinuousMap.ext fun z =>
      (isPreconnected_range (TopCat.toSSetObjEquiv T (op ⦋n⦌) s).continuous).subsingleton
        ⟨z, rfl⟩ ⟨t, rfl⟩)
  exact ⟨_, (congrArg (fun s => SSet.simplexMap s t) h).trans (SSet.simplexMap_constSimplex _ t)⟩

open PointedTopCat in
/-- **The suspended type of the point**, with a disjoint base point: its fundamental group is
infinite cyclic. -/
theorem nonempty_pi_suspension_truncation_point {m : ℕ} (hm : 0 < m) :
    Nonempty (π_ 1 ((singularRealization ⋙ suspension ⋙ postnikovTruncation m).obj
        (addBasepoint.obj (TopCat.of PUnit.{u + 1}))).right
      ((singularRealization ⋙ suspension ⋙ postnikovTruncation m).obj
        (addBasepoint.obj (TopCat.of PUnit.{u + 1}))).pt ≃* Multiplicative ℤ) := by
  let X := singularRealization.obj (addBasepoint.obj (TopCat.of PUnit.{u + 1}))
  have : TotallyDisconnectedSpace (addBasepoint.obj (TopCat.of PUnit.{u + 1})).right :=
    inferInstanceAs (TotallyDisconnectedSpace (PUnit.{u + 1} ⊕ PUnit.{u + 1}))
  have : T2Space X.right := SSet.t2Space_toTop
  have := t2Space_suspension X
  let p : X.right := pointOf (T := (addBasepoint.obj (TopCat.of PUnit.{u + 1})).right) (.inl ⟨⟩)
  have hp : p ≠ X.pt := fun h => Sum.inl_ne_inr (((counit_pointOf _).symm.trans
    (congrArg (sSetTopAdj.counit.app _) h)).trans (counit_pointOf _))
  have hX : ∀ x : X.right, x = p ∨ x = X.pt := fun x => by
    obtain ⟨_ | _, rfl⟩ := exists_eq_pointOf x
    exacts [Or.inl rfl, Or.inr rfl]
  let c : Ω^ (Fin 1) (suspension.obj X).right (suspension.obj X).pt :=
    ⟨⟨fun t => Quot.mk _ (p, t 0), continuous_quot_mk.comp (by fun_prop)⟩, fun t ⟨i, hi⟩ =>
      (suspension_mk_eq_pt_iff X _).2 (Or.inr (Fin.eq_zero i ▸ hi))⟩
  have hc : GenLoop.IsCollapse c := by
    refine ⟨fun z => ?_, fun u u' h => ?_⟩
    · obtain ⟨⟨x, s⟩, rfl⟩ := Quot.exists_rep z
      rcases hX x with rfl | rfl
      exacts [⟨fun _ => s, rfl⟩, ⟨fun _ => 0, Quot.sound ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩⟩]
    · rcases (suspension_mk_eq_mk_iff X _ _).1 h with h | ⟨h, h'⟩
      · exact Or.inr (funext fun i => Fin.eq_zero i ▸ congrArg Prod.snd h)
      · exact Or.inl ⟨⟨0, h.resolve_left hp⟩, ⟨0, h'.resolve_left hp⟩⟩
  obtain ⟨e⟩ := nonempty_pi_postnikovTruncation_mulEquiv hm (suspension.obj X)
  have hz : Function.Bijective (zpowersHom _ (GenLoop.homotopyClass c)) := hc.bijective_zpow
  exact ⟨e.trans (MulEquiv.ofBijective _ hz).symm⟩

end ComplementaryLemmas

end
