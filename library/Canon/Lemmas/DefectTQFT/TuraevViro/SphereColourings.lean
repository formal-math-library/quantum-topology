import Canon.Lemmas.Manifold.SphereTriangulation
import Canon.Lemmas.SimplicialComplex.SingularManifold
import Canon.FiniteGauge.StateSum

/-!
# The flat colourings of the boundary of the 4-simplex

## Main statements

* `DefectTQFT.TuraevViro.natCard_flatColouring_le`: there are at most `|G| ^ 4` of them.
* `DefectTQFT.TuraevViro.isSingularManifold_sphere`: the boundary of the 4-simplex is a singular
  manifold.
-/

noncomputable section

namespace DefectTQFT.TuraevViro

/-- A flat colouring of the boundary of the 4-simplex is determined by the edges at `0`. -/
theorem natCard_flatColouring_le (G : Type) [CommGroup G] [Finite G] :
    Nat.card ((Manifold.sphereTriangulation 3).FlatColouring G) ≤ Nat.card G ^ 4 := by
  let T := Manifold.sphereTriangulation 3
  have hface : ∀ s : Finset (Fin 5), s.Nonempty → s.card < 5 → s ∈ T.complex.faces :=
    fun s h h' => ⟨h, fun e => by simp [e] at h'⟩
  have hc2 : ∀ b : Fin 4, ({(0 : Fin 5), b.succ} : Finset (Fin 5)).card = 2 := fun b =>
    Finset.card_pair (Fin.succ_ne_zero b).symm
  let E : Fin 4 → T.Simplex 1 := fun b => ⟨({(0 : Fin 5), b.succ} : Finset (Fin 5)),
    hface _ (Finset.insert_nonempty _ _) (lt_of_eq_of_lt (hc2 b) (by decide)), hc2 b⟩
  refine (Nat.card_le_card_of_injective (fun (g : T.FlatColouring G) b => g (E b))
    fun g g' h => Subtype.ext (funext fun e => ?_)).trans_eq (by rw [Nat.card_fun, Nat.card_fin])
  obtain ⟨⟨a, b⟩, hab, he⟩ : ∃ p : Fin 5 × Fin 5, p.1 < p.2 ∧ e.1 = {p.1, p.2} := by
    obtain ⟨a, b, hne, he⟩ := Finset.card_eq_two.1 e.2.2
    rcases hne.lt_or_gt with h | h
    · exact ⟨⟨a, b⟩, h, he⟩
    · exact ⟨⟨b, a⟩, h, he.trans (Finset.pair_comm a b)⟩
  rcases eq_or_ne a 0 with rfl | ha
  · obtain ⟨c, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_of_gt hab)
    obtain rfl : e = E c := Subtype.ext he
    exact congrFun h c
  obtain ⟨a, rfl⟩ := Fin.exists_succ_eq.2 ha
  obtain ⟨b, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_of_gt (lt_trans (Fin.succ_pos a) hab))
  have hcard : ({0, a.succ, b.succ} : Finset (Fin 5)).card = 3 := Finset.card_eq_three.2
    ⟨0, a.succ, b.succ, (Fin.succ_ne_zero a).symm, (Fin.succ_ne_zero b).symm, hab.ne, rfl⟩
  let t : T.Simplex 2 :=
    ⟨({(0 : Fin 5), a.succ, b.succ} : Finset (Fin 5)),
      hface _ (Finset.insert_nonempty _ _) (lt_of_eq_of_lt hcard (by decide)), hcard⟩
  have hm : ∀ i : Fin 3, (![0, a.succ, b.succ] : Fin 3 → Fin 5) i ∈
      ({(0 : Fin 5), a.succ, b.succ} : Finset (Fin 5)) := fun i => by fin_cases i <;> simp
  have hv : ∀ i : Fin 3, t.vertex i = ![0, a.succ, b.succ] i := fun i => by
    have hf : ![0, a.succ, b.succ] = ⇑(t.1.orderEmbOfFin t.2.2) :=
      Finset.orderEmbOfFin_unique t.2.2 hm (by
        intro x y hxy
        fin_cases x <;> fin_cases y <;>
          first
            | exact absurd hxy (by decide)
            | exact Fin.succ_pos _
            | exact hab)
    exact (congrFun hf i).symm
  have e₁ : t.edge 0 1 (by decide) = E a := Subtype.ext (by
    show ({t.vertex 0, t.vertex 1} : Finset (Fin 5)) = {0, a.succ}
    rw [hv, hv]; rfl)
  have e₂ : t.edge 1 2 (by decide) = e := Subtype.ext (by
    show ({t.vertex 1, t.vertex 2} : Finset (Fin 5)) = e.1
    rw [hv, hv, he]; rfl)
  have e₃ : t.edge 0 2 (by decide) = E b := Subtype.ext (by
    show ({t.vertex 0, t.vertex 2} : Finset (Fin 5)) = {0, b.succ}
    rw [hv, hv]; rfl)
  have k := g.2 t
  have k' := g'.2 t
  rw [e₁, e₂, e₃] at k k'
  have ha' : g.1 (E a) = g'.1 (E a) := congrFun h a
  have hb' : g.1 (E b) = g'.1 (E b) := congrFun h b
  exact mul_left_cancel ((k.trans hb').trans (k'.symm.trans (congrArg (· * g'.1 e) ha'.symm)))

/-- The boundary of the 4-simplex is a singular manifold. -/
theorem isSingularManifold_sphere :
    (Manifold.sphereTriangulation 3).complex.toPreAbstractSimplicialComplex.IsSingularManifold := by
  have h : (Manifold.sphereTriangulation 3).complex.toPreAbstractSimplicialComplex =
      PreAbstractSimplicialComplex.skeleton (Fin 5) 3 := by
    refine PreAbstractSimplicialComplex.ext (Set.ext fun (s : Finset (Fin 5)) => ?_)
    change s.Nonempty ∧ s ≠ Finset.univ ↔ s.Nonempty ∧ s.card ≤ 3 + 1
    refine and_congr_right fun _ => ?_
    rw [Ne, ← Finset.card_eq_iff_eq_univ, Fintype.card_fin]
    have h5 : s.card ≤ 5 := (Finset.card_le_univ s).trans (Fintype.card_fin 5).le
    omega
  exact h ▸ PreAbstractSimplicialComplex.isSingularManifold_skeleton (Fintype.card_fin 5)

end DefectTQFT.TuraevViro

end
