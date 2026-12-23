/-
Glued tetrahedra and partially ideal triangulations.
-/
import Canon.Lemmas.ComparisonTheorems.IdealTriangulation.Boundary
import Canon.Lemmas.TopManifold.Boundary
import Canon.Topology.Triangulation.Ideal

/-!
# Glued tetrahedra and partially ideal triangulations

The library has two ways to write down how truncated tetrahedra are glued.  `GluedTetrahedra` lists
the pairs of sides that are glued, and the two sides of a pair have an order.
`TruncatedTetrahedralGluing` says for each side to which side it is glued.  Both give the same
space, and the same triangulations of 3-manifolds with all vertices cut off.

## Main results

* `ComparisonTheorems.IdealTriangulation.exists_homeomorph_glued`: the spaces are the same.
* `ComparisonTheorems.IdealTriangulation.exists_partiallyIdealTriangulation`: from glued tetrahedra to a
  partially ideal triangulation.
* `ComparisonTheorems.IdealTriangulation.exists_gluedTetrahedra_of_truncated`: the way back.
-/

open Set Topology TuraevViro
open scoped Manifold

namespace ComparisonTheorems.IdealTriangulation

/-- **The same gluings give the same space.**  The pairs of sides are listed by `side`, and the
gluing `G` takes the first side of each pair to the second by `perm`. -/
theorem exists_homeomorph_glued (G : TruncatedTetrahedralGluing) {Face : Type}
    (side : Face × Bool ≃ G.ι × Fin 4) (perm : Face → Equiv.Perm (Fin 4))
    (hp : ∀ f, G.toTetrahedralGluing.partner (side (f, false)) = side (f, true))
    (hv : ∀ f, G.toTetrahedralGluing.vertexMap (side (f, false)) = perm f) :
    ∃ e : GluedSpace side perm G.truncated ≃ₜ G.Glued, ∀ p, e (Quot.mk _ p) = Quot.mk _ p := by
  have h1 : ∀ p q, GlueStep side perm G.truncated p q → G.rel p q := by
    rintro ⟨t, p⟩ ⟨t', q⟩ ⟨f, h, h0, h', hq⟩
    dsimp only at h h0 h' hq
    have hs : (t, (side (f, false)).2) = side (f, false) := Prod.ext h rfl
    refine ⟨(side (f, false)).2, h0, ?_, fun k => ?_⟩
    · dsimp only
      rw [hs, hp, h']
    · dsimp only
      rw [hs, hv, hq, Function.comp_apply, Equiv.symm_apply_apply]
  have h2 : ∀ p q, G.rel p q → GlueStep side perm G.truncated p q ∨
      GlueStep side perm G.truncated q p := by
    rintro ⟨t, p⟩ ⟨t', q⟩ ⟨j, h0, h', hq⟩
    dsimp only at h0 h' hq
    obtain ⟨⟨f, b⟩, hf⟩ := side.surjective (t, j)
    cases b
    · refine .inl ⟨f, ?_, ?_, ?_, funext fun k => ?_⟩
      · rw [hf]
      · rw [hf]; exact h0
      · rw [← hp, hf, h']
      · rw [← hv, hf, Function.comp_apply, ← hq, Equiv.apply_symm_apply]
    · have hb : G.toTetrahedralGluing.partner (t, j) = side (f, false) := by
        rw [← hf, ← hp, G.toTetrahedralGluing.partner_partner]
      have hw : G.toTetrahedralGluing.vertexMap (t, j) = (perm f)⁻¹ := by
        rw [← hf, ← hp, G.toTetrahedralGluing.vertexMap_partner, hv]
      refine .inr ⟨f, ?_, ?_, ?_, funext fun k => ?_⟩
      · rw [← hb, h']
      · rw [← hb, ← G.toTetrahedralGluing.vertexMap_self, hq, h0]
      · rw [hf]
      · rw [Function.comp_apply, ← hq, hw]
        rfl
  let e : GluedSpace side perm G.truncated ≃ G.Glued :=
    { toFun := Quot.map id h1
      invFun := Quot.lift (Quot.mk _) fun p q h =>
        (h2 p q h).elim (fun h => Quot.sound h) fun h => (Quot.sound h).symm
      left_inv := by rintro ⟨p⟩; rfl
      right_inv := by rintro ⟨p⟩; rfl }
  exact ⟨{ e with
    continuous_toFun := continuous_quot_lift _ continuous_quot_mk
    continuous_invFun := continuous_quot_lift _ continuous_quot_mk }, fun p => rfl⟩

variable {M : Type*} [TopologicalSpace M]

/-- The gluing of truncated tetrahedra that a triangulation gives when the order of the two sides of
each face is forgotten. -/
def toTruncatedGluing (T : GluedTetrahedra M) : TruncatedTetrahedralGluing where
  ι := T.Tet
  finite := inferInstance
  toTetrahedralGluing :=
    { partner := fun s => T.side ((T.side.symm s).1, !(T.side.symm s).2)
      vertexMap := fun s =>
        if (T.side.symm s).2 then (T.perm (T.side.symm s).1)⁻¹ else T.perm (T.side.symm s).1
      partner_partner := fun s => by simp
      partner_ne := fun s => by
        obtain ⟨⟨f, b⟩, rfl⟩ := T.side.surjective s
        cases b <;> simp
      vertexMap_self := fun s => by
        obtain ⟨⟨f, b⟩, rfl⟩ := T.side.surjective s
        cases b
        · simpa using T.perm_apex f
        · simpa [Equiv.symm_apply_eq] using (T.perm_apex f).symm
      vertexMap_partner := fun s => by
        obtain ⟨⟨f, b⟩, rfl⟩ := T.side.surjective s
        cases b <;> simp }
  truncated := T.ideal
  truncated_glue := fun s k hk => by
    obtain ⟨⟨f, b⟩, rfl⟩ := T.side.surjective s
    cases b
    · simpa using (T.ideal_perm f k hk).symm
    · have h : (T.perm f).symm k ≠ (T.side (f, false)).2 := fun h => hk <| by
        rw [← T.perm_apex, ← h, Equiv.apply_symm_apply]
      simpa using T.ideal_perm f _ h

/-- **From glued tetrahedra to a partially ideal triangulation.**  A 3-manifold glued from
tetrahedra with all vertices cut off, without a reversed edge, has a partially ideal triangulation
with the same number of tetrahedra that truncates every vertex. -/
theorem exists_partiallyIdealTriangulation [ChartedSpace (EuclideanHalfSpace 3) M]
    {T : GluedTetrahedra M} (h : T.IsIdeal) :
    ∃ P : PartiallyIdealTriangulation M, (∀ t a, P.gluing.truncated t a) ∧
      Nat.card P.gluing.ι = Nat.card T.Tet := by
  obtain ⟨e, he⟩ : ∃ e : GluedSpace T.side T.perm T.ideal ≃ₜ (toTruncatedGluing T).Glued,
      ∀ p, e (Quot.mk _ p) = Quot.mk _ p := by
    refine exists_homeomorph_glued (toTruncatedGluing T) T.side T.perm (fun f => ?_) fun f => ?_
    · change T.side ((T.side.symm (T.side (f, false))).1, !(T.side.symm (T.side (f, false))).2) = _
      rw [Equiv.symm_apply_apply]
      rfl
    · change (if (T.side.symm (T.side (f, false))).2 then (T.perm (T.side.symm _).1)⁻¹
        else T.perm (T.side.symm (T.side (f, false))).1) = _
      simp
  have key (p : (toTruncatedGluing T).Pieces) :
      T.homeo (e.symm (Quot.mk _ p)) ∈ TopManifold.boundary 3 M ↔ ∃ a, p.2.1 a = 2 / 3 :=
    (iff_of_eq (congrArg (fun z => T.homeo z ∈ TopManifold.boundary 3 M)
      (e.symm_apply_eq.2 (he p).symm))).trans <| mem_boundary_iff_of_forall_not_eqvGen T h.1
        (fun t b c hbc h' => h.2 ⟨t, b, c, hbc, h'⟩) p.2
  refine ⟨⟨toTruncatedGluing T, e.symm.trans T.homeo, ?_⟩, h.1, rfl⟩
  rw [← TopManifold.boundary_eq_modelBoundary]
  ext q
  constructor
  · rintro ⟨p, ⟨a, -, ha⟩, rfl⟩
    exact (key p).2 ⟨a, ha⟩
  · intro hq
    obtain ⟨p, rfl⟩ := ((e.symm.trans T.homeo).surjective.comp Quot.mk_surjective) q
    obtain ⟨a, ha⟩ := (key p).1 hq
    exact ⟨p, ⟨a, h.1 _ a, ha⟩, rfl⟩

/-- **The way back.**  If `M` is glued from truncated tetrahedra as `G` says, one side of each pair
can be chosen as the first one. -/
theorem exists_gluedTetrahedra_of_truncated (G : TruncatedTetrahedralGluing) (e : G.Glued ≃ₜ M) :
    ∃ T : GluedTetrahedra M, ((∀ t a, G.truncated t a) → ∀ t a, T.ideal t a) ∧
      Nat.card T.Tet = Nat.card G.ι := by
  classical
  have := G.finite
  have := Fintype.ofFinite G.ι
  let o := Fintype.equivFin (G.ι × Fin 4)
  let g := G.toTetrahedralGluing
  have hne : ∀ s, o s ≠ o (g.partner s) := fun s h => g.partner_ne s (o.injective h).symm
  let side : {s // o s < o (g.partner s)} × Bool ≃ G.ι × Fin 4 :=
    { toFun := fun z => if z.2 then g.partner z.1.1 else z.1.1
      invFun := fun s => if h : o s < o (g.partner s) then (⟨s, h⟩, false)
        else (⟨g.partner s, by
          rw [g.partner_partner]; exact lt_of_le_of_ne (not_lt.1 h) (hne s).symm⟩, true)
      left_inv := fun ⟨⟨s, hs⟩, b⟩ => by
        cases b
        · simp [hs]
        · simp [g.partner_partner, not_lt.2 hs.le]
      right_inv := fun s => by
        dsimp only
        by_cases h : o s < o (g.partner s) <;> simp [h, g.partner_partner] }
  obtain ⟨e', -⟩ := exists_homeomorph_glued G side (fun f => g.vertexMap f.1) (fun _ => rfl)
    fun _ => rfl
  exact ⟨{
    Tet := G.ι
    Face := {s // o s < o (g.partner s)}
    side := side
    perm := fun f => g.vertexMap f.1
    perm_apex := fun f => g.vertexMap_self f.1
    ideal := G.truncated
    ideal_perm := fun f b hb => (G.truncated_glue f.1 b hb).symm
    homeo := e'.trans e }, id, rfl⟩

end ComparisonTheorems.IdealTriangulation
