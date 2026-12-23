import Canon.Bridge.Proofs.MullerSkein.Gluing
import Canon.Lemmas.Surface.DartPattern.OrientationKernel
import Canon.Other.Proofs.Lemmas.Manifold.EdgeOrientation
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.BoundaryFan
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.BoundaryVertices

/-!
# Edges are separated by the orientation matrix and the marked points at their ends

For an ideal triangulation of a marked surface whose marked points all lie on the boundary, an
integer weight of the edges killed by the orientation matrix, with total zero at the ends at every
marked point, is zero. The fan at a marked point is one chain of corners that ends at a boundary
edge.

## Main results

* `Canon.IdealTriangulation.eq_zero_of_orientationMatrix_mulVec`.
-/

noncomputable section

open Matrix

namespace Canon.IdealTriangulation

open Surface Surface.DartPattern

variable {S : MarkedSurface} (T : IdealTriangulation S)

/-- The ends of an edge are the vertices at the ends of any of its sides. -/
theorem face_vertex_side (f : Fin T.numFaces) (k : Fin 3) :
    (T.face f (stdTriangleVertex k) = (T.edge (T.side f k)).toFun 0 ∧
      T.face f (stdTriangleVertex (k + 1)) = (T.edge (T.side f k)).toFun 1) ∨
    (T.face f (stdTriangleVertex k) = (T.edge (T.side f k)).toFun 1 ∧
      T.face f (stdTriangleVertex (k + 1)) = (T.edge (T.side f k)).toFun 0) := by
  have h₀ := T.edge_sideParam f k (s := 0) (by norm_num)
  have h₁ := T.edge_sideParam f k (s := 1) (by norm_num)
  have hne : k + 1 ≠ k := by simp
  have hs := T.sideEnd_succ f k
  rw [sideEnd, sideEnd, if_neg hne, if_pos rfl] at hs
  have h := T.sideEnd_eq_zero_or_one f k k
  rw [sideEnd, if_pos rfl] at h
  simp only [sidePath, sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add] at h₀ h₁
  rcases h with e | e <;> rw [e] at hs h₀ <;> norm_num at hs <;> rw [hs] at h₁
  exacts [.inl ⟨h₀.symm, h₁.symm⟩, .inr ⟨h₀.symm, h₁.symm⟩]

/-- **The orientation matrix and the marked points at the ends separate the edges.** -/
theorem eq_zero_of_orientationMatrix_mulVec (hb : S.BoundaryMarked) (x : Fin T.numEdges → ℤ)
    (hker : T.gluing.orientationMatrix *ᵥ x = 0)
    (hdeg : ∀ p : S.carrier, open Classical in ∑ i, x i *
      ((if (T.edge i).toFun 0 = p then 1 else 0) + if (T.edge i).toFun 1 = p then 1 else 0) = 0) :
    x = 0 := by
  classical
  have h0 : ∀ p q r : Fin T.numFaces × Fin 3, T.side p.1 p.2 = T.side q.1 q.2 →
      T.side q.1 q.2 = T.side r.1 r.2 → p = q ∨ q = r ∨ p = r := by
    intro p q r hpq hqr
    by_contra hne
    simp only [not_or] at hne
    have hsub : ({p, q, r} : Finset (Fin T.numFaces × Fin 3)) ≤
        Finset.univ.filter fun a => T.side a.1 a.2 = T.side r.1 r.2 := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> simp [hpq, hqr]
    have h3 := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hne.1, hne.2.2]),
      Finset.card_pair hne.2.1] at h3
    have h2 := T.gluing.ncard_incidences (T.side r.1 r.2)
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred] at h2
    change (Finset.univ.filter fun a : Fin T.numFaces × Fin 3 =>
        T.side a.1 a.2 = T.side r.1 r.2).card = 1 ∨
      (Finset.univ.filter fun a : Fin T.numFaces × Fin 3 =>
        T.side a.1 a.2 = T.side r.1 r.2).card = 2 at h2
    omega
  set P := DartPattern.ofSide T.side h0
  have hlab := isLabelling_ofSide T.side h0
  have hid : ∀ f k, Equiv.refl (Fin T.numEdges) (T.gluing.side f k) =
      T.side (Equiv.refl (Fin T.numFaces) f) k := fun _ _ => rfl
  have hrel : ∀ p q, CornerGlued T.side p q ↔ P.tw p ≠ p ∧ q = P.rot p :=
    cornerGlued_iff_rot T.side h0
  have hnext : ∀ c c', T.gluing.NextCorner c c' ↔
      CornerGlued T.side (c'.1, c'.2 + 1) (c.1, c.2 + 1) :=
    T.gluing.nextCorner_iff_cornerGlued (Equiv.refl _) (Equiv.refl _) hid
  -- every fan ends at a boundary edge
  have hlast : ∀ c, ∃ d, Relation.ReflTransGen T.gluing.NextCorner c d ∧
      ∀ e, ¬T.gluing.NextCorner d e := by
    have : IsStrictOrder _ fun a b => Relation.TransGen T.gluing.NextCorner b a :=
      { irrefl := fun a => T.not_transGen_nextCorner hb a
        trans := fun a b c hab hbc => hbc.trans hab }
    intro c
    refine WellFounded.induction (C := fun c => ∃ d, Relation.ReflTransGen T.gluing.NextCorner c d ∧
      ∀ e, ¬T.gluing.NextCorner d e) (Finite.wellFounded_of_trans_of_irrefl
        fun a b => Relation.TransGen T.gluing.NextCorner b a) c fun c ih => ?_
    by_cases h : ∃ e, T.gluing.NextCorner c e
    · obtain ⟨e, he⟩ := h
      obtain ⟨d, hd, hd'⟩ := ih e (.single he)
      exact ⟨d, hd.head he, hd'⟩
    · exact ⟨c, .refl, not_exists.1 h⟩
  have hP : P.NoPuncture := by
    refine noPuncture_ofSide T.side h0 fun c => ?_
    obtain ⟨d, hd, hd'⟩ := hlast (c.1, c.2 - 1)
    refine ⟨d.1, d.2, ⟨d, rfl, fun q hq => ?_⟩, Or.inr ?_⟩
    · by_contra hne
      refine hd' (q.1, q.2 - 1) ⟨?_, ?_⟩
      · show T.side q.1 (q.2 - 1 + 1) = T.side d.1 d.2
        rw [sub_add_cancel]
        exact hq
      · rw [sub_add_cancel]
        exact hne
    · have h := ((T.gluing.reflTransGen_nextCorner_iff (Equiv.refl _) (Equiv.refl _) hid _ _).1
        hd)
      simp only [Equiv.refl_apply, sub_add_cancel] at h
      suffices ∀ a b, Relation.ReflTransGen (fun p q => CornerGlued T.side q p) a b →
          Relation.EqvGen (CornerGlued T.side) b a from this _ _ h
      intro a b hab
      induction hab with
      | refl => exact .refl _
      | tail _ h' ih => exact .trans _ _ _ (.rel _ _ h') ih
  let g : Fin T.numFaces × Fin 3 → S.carrier := fun c => T.face c.1 (stdTriangleVertex c.2)
  have hg : ∀ q, P.tw q ≠ q → g (P.rot q) = g q := fun q hq => by
    have h := (hnext ((P.rot q).1, (P.rot q).2 - 1) (q.1, q.2 - 1)).2
      (by simpa using (hrel q (P.rot q)).2 ⟨hq, rfl⟩)
    simpa [g] using T.face_vertex_eq_of_nextCorner h
  funext e
  obtain ⟨⟨f, k⟩, rfl⟩ : ∃ p : Fin T.numFaces × Fin 3, T.side p.1 p.2 = e := by
    have := T.gluing.ncard_incidences e
    exact Set.nonempty_of_ncard_ne_zero (s := T.gluing.incidences e) (by
      show Set.ncard {p : Fin T.numFaces × Fin 3 | T.gluing.side p.1 p.2 = e} ≠ 0
      omega)
  refine hP.eq_zero_of_ori_mulVec hlab x ?_ (fun o ho => ?_) (f, k)
  · rw [ori_ofSide]
    refine (congrArg (· *ᵥ x) (Matrix.ext fun i j => ?_)).trans hker
    exact (T.gluing.orientationMatrix_eq_of_labelling (Equiv.refl _) (Equiv.refl _) hid i j).symm
  · have hsep : ∀ c, g c = g o → P.Before o c := fun c h => by
      refine before_of_eqvGen_of_bdry ho ?_
      have hfan := T.eqvGen_nextCorner_of_vertex_eq (c := (o.1, o.2 - 1)) (d := (c.1, c.2 - 1))
        (by simpa [g] using h.symm)
      suffices ∀ a b, Relation.EqvGen T.gluing.NextCorner a b →
          Relation.EqvGen (fun p q => P.tw p ≠ p ∧ q = P.rot p) (a.1, a.2 + 1) (b.1, b.2 + 1) by
        simpa using this _ _ hfan
      intro a b hab
      induction hab with
      | rel a b h' => exact .symm _ _ (.rel _ _ ((hrel _ _).1 ((hnext a b).1 h')))
      | refl => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
    rw [← hdeg (g o)]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨⟨f', k'⟩, rfl⟩ : ∃ p : Fin T.numFaces × Fin 3, T.side p.1 p.2 = i := by
      have := T.gluing.ncard_incidences i
      exact Set.nonempty_of_ncard_ne_zero (s := T.gluing.incidences i) (by
        show Set.ncard {p : Fin T.numFaces × Fin 3 | T.gluing.side p.1 p.2 = i} ≠ 0
        omega)
    refine congrArg (x (T.side f' k') * ·) ((hlab.ends_at_eq hg ho hsep (f', k')).symm.trans ?_)
    show ((if g (f', k') = g o then 1 else 0) + if g (f', k' + 1) = g o then 1 else 0 : ℤ) = _
    rcases T.face_vertex_side f' k' with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩ <;>
      simp only [g, e₀, e₁, add_comm]

end Canon.IdealTriangulation

end
