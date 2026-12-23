/-
Boundary edges are normal in the skein algebra of links.
-/
import Canon.Bridge.Proofs.MullerSkein.Injective
import Canon.Bridge.Proofs.MullerSkein.Main
import Canon.Lemmas.Skein.MullerMonomials.Scaling
import Canon.Lemmas.Surface.DartPattern.BoundaryColumn

/-!
# Boundary edges are normal in the skein algebra

The class of a boundary edge of a triangulation commutes, up to a power of the parameter, with the
class of every link: in the quantum torus of the triangulation the generator of a boundary edge
commutes with the other generators up to powers that depend only on the numbers of ends at the two
marked points at its ends, and the skein algebra is graded by these numbers. So the left multiples
of the class are its right multiples.

## Main results

* `Canon.IdealTriangulation.exists_orientationMatrix_eq_sub`;
* `Canon.IdealTriangulation.exists_mk_mul_eq_mul_mk`.
-/

namespace Canon.IdealTriangulation

open _root_.Canon.MarkedSurface BasedQuantumTorus Surface Surface.DartPattern

variable {S : MarkedSurface} (T : IdealTriangulation S) {k : Type*} [CommRing k] {v : kˣ}

open Classical in
/-- **The orientation matrix at a boundary edge** counts the ends at the one marked point of the
edge less those at the other. -/
theorem exists_orientationMatrix_eq_sub {i : Fin T.numEdges} (hi : T.gluing.IsBoundaryEdge i) :
    ∃ p q : S.marked, ∀ j, T.gluing.orientationMatrix j i =
      ((if (T.edge j).toFun 0 = p then 1 else 0) + if (T.edge j).toFun 1 = p then 1 else 0) -
        ((if (T.edge j).toFun 0 = q then 1 else 0) + if (T.edge j).toFun 1 = q then 1 else 0) := by
  have hcard : ∀ j, (T.gluing.incidences j).ncard = 1 ∨ (T.gluing.incidences j).ncard = 2 :=
    T.gluing.ncard_incidences
  have h0 : ∀ p q r : Fin T.numFaces × Fin 3, T.side p.1 p.2 = T.side q.1 q.2 →
      T.side q.1 q.2 = T.side r.1 r.2 → p = q ∨ q = r ∨ p = r := by
    intro p q r hpq hqr
    by_contra! h
    have h3 : 2 < (T.gluing.incidences (T.side r.1 r.2)).ncard :=
      (Set.two_lt_ncard_iff (Set.toFinite _)).2
        ⟨p, q, r, hpq.trans hqr, hqr, rfl, h.1, h.2.2, h.2.1⟩
    have := hcard (T.side r.1 r.2)
    omega
  have hid : ∀ f k, Equiv.refl (Fin T.numEdges) (T.gluing.side f k) =
      T.side (Equiv.refl (Fin T.numFaces) f) k := fun _ _ => rfl
  set P := DartPattern.ofSide T.side h0
  have hrel : ∀ a b, T.gluing.NextCorner a b → P.tw (b.1, b.2 + 1) ≠ (b.1, b.2 + 1) ∧
      (a.1, a.2 + 1) = P.rot (b.1, b.2 + 1) := fun a b h =>
    (cornerGlued_iff_rot T.side h0 _ _).1
      ((T.gluing.nextCorner_iff_cornerGlued (Equiv.refl _) (Equiv.refl _) hid a b).1 h)
  let g : Fin T.numFaces × Fin 3 → S.carrier := fun c => T.face c.1 (stdTriangleVertex c.2)
  have hg : ∀ q, P.tw q ≠ q → g (P.rot q) = g q := fun q hq => by
    have h := (T.gluing.nextCorner_iff_cornerGlued (Equiv.refl _) (Equiv.refl _) hid
      ((P.rot q).1, (P.rot q).2 - 1) (q.1, q.2 - 1)).2
        (by simpa using (cornerGlued_iff_rot T.side h0 q (P.rot q)).2 ⟨hq, rfl⟩)
    simpa [g] using T.face_vertex_eq_of_nextCorner h
  -- corners at one marked point follow one another
  have hfan : ∀ a b, g a = g b →
      Relation.EqvGen (fun p q => P.tw p ≠ p ∧ q = P.rot p) a b := fun a b h => by
    have h1 := T.eqvGen_nextCorner_of_vertex_eq (c := (a.1, a.2 - 1)) (d := (b.1, b.2 - 1))
      (by simpa [g] using h)
    suffices ∀ a b, Relation.EqvGen T.gluing.NextCorner a b →
        Relation.EqvGen (fun p q => P.tw p ≠ p ∧ q = P.rot p) (a.1, a.2 + 1) (b.1, b.2 + 1) by
      simpa using this _ _ h1
    intro a b hab
    induction hab with
    | rel a b h' => exact .symm _ _ (.rel _ _ (hrel a b h'))
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
  obtain ⟨o, ho, huniq⟩ :=
    (T.gluing.isBoundaryEdge_iff_existsUnique (Equiv.refl _) (Equiv.refl _) hid i).1 hi
  obtain rfl : T.side o.1 o.2 = i := ho
  have hbd : P.tw o = o := (sideTwin_eq_self_iff T.side o).2 ⟨o, rfl, huniq⟩
  refine ⟨⟨g (P.nx o), T.face_vertex_mem_marked _ _⟩, ⟨g o, T.face_vertex_mem_marked _ _⟩,
    fun j => ?_⟩
  obtain ⟨⟨f, n⟩, rfl⟩ : ∃ p : Fin T.numFaces × Fin 3, T.side p.1 p.2 = j :=
    Set.nonempty_of_ncard_ne_zero (s := T.gluing.incidences j) (by have := hcard j; omega)
  have h := (isLabelling_ofSide T.side h0).ori_apply_lab_of_bdry hg hbd
    (fun c hc => before_of_eqvGen_of_bdry hbd (hfan _ _ hc.symm))
    (fun c hc => before_nx_of_eqvGen_of_bdry hbd (hfan _ _ hc.symm)) (f, n)
  rw [ori_ofSide] at h
  refine (T.gluing.orientationMatrix_eq_of_labelling (Equiv.refl _) (Equiv.refl _) hid _ _).trans
    (h.trans ?_)
  show ((if g (f, n) = _ then 1 else 0) + if g (f, n + 1) = _ then 1 else 0 : ℤ) -
    ((if g (f, n) = _ then 1 else 0) + if g (f, n + 1) = _ then 1 else 0) = _
  rcases T.face_vertex_side f n with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩ <;>
    simp only [g, e₀, e₁, add_comm] <;> rfl

/-- **Boundary edges are normal in the skein algebra**: the left multiples of the class of a link on
a boundary edge are its right multiples. -/
theorem exists_mk_mul_eq_mul_mk {φ : MullerAlgebra S k v →ₐ[k]
      BasedQuantumTorus v T.gluing.orientationMatrix}
    (hb : S.BoundaryMarked) (hφ : Function.Injective φ)
    (hval : ∀ i L, T.IsEdgeLink i L →
      φ (MullerAlgebra.mk k v L) = gen v T.gluing.orientationMatrix i)
    {i : Fin T.numEdges} (hi : T.gluing.IsBoundaryEdge i) {L : MarkedSurface.Link S}
    (hL : T.IsEdgeLink i L) (a : MullerAlgebra S k v) :
    ∃ a', MullerAlgebra.mk k v L * a = a' * MullerAlgebra.mk k v L := by
  classical
  obtain ⟨p, q, hpq⟩ := T.exists_orientationMatrix_eq_sub hi
  obtain ⟨ψ, hψ, hψv⟩ := T.exists_bijective_algHom_liftValue hb v
  choose N hN using fun j => T.exists_isEdgeLink hb j
  have hsep : ∀ x ∈ S.marked, ∀ y ∈ S.marked,
      y ∈ connectedComponentIn (S.marked : Set S.carrier) x → y = x := fun x hx y _ h =>
    by_contra fun hne => isPreconnected_connectedComponentIn.infinite_of_nontrivial
      ⟨y, h, x, mem_connectedComponentIn hx, hne⟩
        (S.marked.finite_toSet.subset (connectedComponentIn_subset _ _))
  -- scaling by the numbers of ends at the two marked points of the edge
  let w : (S.marked → ℕ) →+ ℤ :=
    { toFun := fun d => 2 * ((d q : ℤ) - d p), map_zero' := by simp
      map_add' := fun d e => by simp; ring }
  obtain ⟨δ, hδ⟩ := _root_.Skein.MullerSkein.exists_algHom_smul
    (_root_.Manifold.Orientation.ofOther S.orientation) (v ^ 2)
    (C := fun p : S.marked => connectedComponentIn (S.marked : Set S.carrier) (p : S.carrier))
    (fun p x hx hxp => (connectedComponentIn_eq hxp).ge)
    ((Units.coeHom k).comp ((zpowersHom kˣ v).comp w.toMultiplicative))
  let ε := AlgEquiv.ofBijective ψ hψ
  let D : MullerAlgebra S k v →ₐ[k] MullerAlgebra S k v := ε.symm.toAlgHom.comp (δ.comp ψ)
  have hD : ∀ z ∈ Algebra.adjoin k (Set.range fun j => MullerAlgebra.mk k v (N j)),
      gen v T.gluing.orientationMatrix i * φ z = φ (D z) * gen v T.gluing.orientationMatrix i :=
    fun z hz => by
      induction hz using Algebra.adjoin_induction with
      | mem z hz =>
        obtain ⟨j, rfl⟩ := hz
        have hj := hδ _ _ ((hN j).isHomogeneous_liftValue hb _ subset_rfl hsep (AlgHom.id k _)
          fun U₀ U h => by rw [AlgHom.id_apply, _root_.Skein.StatedTangle.ext_of_fst_eq h])
        have hDj : D (MullerAlgebra.mk k v (N j)) = ((v ^ (T.gluing.orientationMatrix i j -
            T.gluing.orientationMatrix j i) : kˣ) : k) • MullerAlgebra.mk k v (N j) := by
          refine ε.symm_apply_eq.2 ?_
          rw [map_smul]
          show δ (ψ _) = _ • ψ _
          rw [hψv]
          refine hj.trans (congrArg (fun n : ℤ => ((v ^ n : kˣ) : k) • _) ?_)
          have hskew : T.gluing.orientationMatrix i j = -T.gluing.orientationMatrix j i :=
            (neg_sub _ _).symm
          rw [hskew, hpq j]
          show 2 * (((((if (T.edge j).toFun 0 = q then 1 else 0) +
              if (T.edge j).toFun 1 = q then 1 else 0 : ℕ) : ℤ)) -
            ((((if (T.edge j).toFun 0 = p then 1 else 0) +
              if (T.edge j).toFun 1 = p then 1 else 0 : ℕ) : ℤ))) = _
          push_cast
          ring
        rw [hDj, map_smul, hval j _ (hN j), smul_mul_assoc, gen_mul_gen]
      | algebraMap r => rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, Algebra.commutes]
      | add x y _ _ hx hy => simp only [map_add, mul_add, add_mul, hx, hy]
      | mul x y _ _ hx hy =>
        rw [map_mul, ← mul_assoc, hx, mul_assoc, hy, map_mul, map_mul, mul_assoc]
  obtain ⟨b, m, z, hm, hz, hmb, hzb⟩ :=
    exists_apply_eq_monomial_mul (fun j => hval j _ (hN j)) (φ a)
  obtain rfl : z = m * a := hφ (by rw [hzb, map_mul, hmb])
  refine ⟨D a, hφ ?_⟩
  rw [map_mul, map_mul, hval i L hL]
  have hu : IsUnit (φ (D m)) := by
    obtain ⟨u, hu⟩ : IsUnit (gen v T.gluing.orientationMatrix i) := isUnit_monomial _ _ _
    have h := hD m hm
    rw [← hu, hmb] at h
    exact (Units.isUnit_mul_units _ u).1 (h ▸ u.isUnit.mul (isUnit_monomial _ _ _))
  refine hu.mul_left_cancel ?_
  have h := hD _ hz
  rw [map_mul, ← mul_assoc, hD m hm, map_mul, map_mul] at h
  rw [← mul_assoc, h, mul_assoc]

end Canon.IdealTriangulation
