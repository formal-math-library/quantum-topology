import Canon.Jacobi.Union
import Canon.Jacobi.Truncation
import Canon.Other.Proofs.Lemmas.FiniteType.Legged.Union

/-!
# Uni-trivalent graphs with named legs in the two parts of the library

A `Jacobi.Diagram V L` and a `Canon.FiniteType.LeggedGraph V L` are the same data: a pairing
without fixed points of the half-edges at the vertices `V` and at the legs `L`. The spaces of
these graphs modulo AS and IHX are therefore isomorphic, and the isomorphism respects the
renaming of legs and the disjoint union.

## Main definitions and results

* `Jacobi.Space.legged R L`: the isomorphism `Space R L ≃ₗ[R] LeggedSpace R L`.
* `Jacobi.Space.legged_cls`: it carries a graph to the same graph.
* `Jacobi.Space.legged_relabelLegs`, `Jacobi.Space.legged_union`: it respects the renaming of
  legs and the disjoint union.
-/

noncomputable section

open Canon.FiniteType Canon.FiniteType.LeggedGraph

namespace Jacobi

namespace Diagram

variable {V W L M : Type}

/-- A graph as a pairing of ports of the other part of the library. -/
def toLegged (D : Diagram V L) : LeggedGraph V L where
  mate := D.pair
  mate_mate := D.pair_pair
  mate_ne := D.pair_ne

/-- A pairing of finitely many ports as a graph. -/
def ofLegged [Finite V] [Finite L] (G : LeggedGraph V L) : Diagram V L where
  pair := G.mate
  pair_pair := G.mate_mate
  pair_ne := G.mate_ne

@[simp]
theorem toLegged_ofLegged [Finite V] [Finite L] (G : LeggedGraph V L) :
    (ofLegged G).toLegged = G := rfl

/-- Transport along a bijection of half-edges is the same in both parts of the library. -/
theorem toLegged_map (e : HalfEdge V L ≃ HalfEdge W M) (D : Diagram V L) :
    (D.map e).toLegged = D.toLegged.map e :=
  LeggedGraph.eq_of_mate fun _ => rfl

/-- Transport of a pairing along a bijection of ports, read as graphs. -/
theorem ofLegged_map [Finite V] [Finite L] [Finite W] [Finite M]
    (e : HalfEdge V L ≃ HalfEdge W M) (G : LeggedGraph V L) :
    ofLegged (G.map e) = (ofLegged G).map e :=
  ext fun _ => rfl

/-- Renaming of vertices is the same in both parts of the library. -/
theorem toLegged_relabel (f : V ≃ W) (D : Diagram V L) :
    (D.relabel f).toLegged = D.toLegged.mapVertices f :=
  toLegged_map _ D

/-- Renaming of vertices of a pairing, read as graphs. -/
theorem ofLegged_mapVertices [Finite V] [Finite L] [Finite W] (f : V ≃ W) (G : LeggedGraph V L) :
    ofLegged (G.mapVertices f) = (ofLegged G).relabel f :=
  ofLegged_map _ G

/-- Renaming of legs is the same in both parts of the library. -/
theorem toLegged_relabelLegs (e : L ≃ M) (D : Diagram V L) :
    (D.relabelLegs e).toLegged = D.toLegged.mapLegs e :=
  toLegged_map _ D

/-- The bijections that describe the half-edges of a disjoint union agree. -/
theorem sumEquiv_eq_unionPorts (x : HalfEdge V L ⊕ HalfEdge W M) :
    sumEquiv V W L M x = unionPorts x := by
  rcases x with (⟨v, i⟩ | l) | (⟨w, i⟩ | m) <;> rfl

/-- The disjoint union is the same in both parts of the library. -/
theorem toLegged_sum (D : Diagram V L) (E : Diagram W M) :
    (D.sum E).toLegged = D.toLegged.union E.toLegged := by
  refine LeggedGraph.eq_of_mate fun p => ?_
  obtain ⟨p, rfl⟩ := (sumEquiv V W L M).surjective p
  show (D.sum E).pair (sumEquiv V W L M p) = _
  rw [sumEquiv_eq_unionPorts]
  rcases p with p | p
  · rw [union_mate_inl, ← sumEquiv_eq_unionPorts, sum_pair_inl, sumEquiv_eq_unionPorts]; rfl
  · rw [union_mate_inr, ← sumEquiv_eq_unionPorts, sum_pair_inr, sumEquiv_eq_unionPorts]; rfl

variable [DecidableEq V] [DecidableEq L]

/-- A transposition of half-edges at the vertices, extended by the identity on the legs. -/
private theorem sumCongr_swap_refl (p q : V × Fin 3) :
    Equiv.sumCongr (Equiv.swap p q) (Equiv.refl L) =
      Equiv.swap (Sum.inl p) (Sum.inl q : HalfEdge V L) :=
  Equiv.Perm.sumCongr_swap_refl p q

/-- An exchange of two half-edges at vertices is the same in both parts of the library. -/
theorem toLegged_conj_swap (p q : V × Fin 3) (D : Diagram V L) :
    (D.conj (Equiv.swap (Sum.inl p) (Sum.inl q))).toLegged =
      D.toLegged.rewire (Equiv.swap p q) := by
  rw [conj, toLegged_map, LeggedGraph.rewire, sumCongr_swap_refl]

/-- An exchange of two ports at vertices of a pairing, read as graphs. -/
theorem ofLegged_rewire_swap [Finite V] [Finite L] (p q : V × Fin 3) (G : LeggedGraph V L) :
    ofLegged (G.rewire (Equiv.swap p q)) =
      (ofLegged G).conj (Equiv.swap (Sum.inl p) (Sum.inl q)) := by
  rw [LeggedGraph.rewire, sumCongr_swap_refl, ofLegged_map]

end Diagram

section Slots

variable {V L : Type} [DecidableEq V]

/-- A transposition of the ports at one vertex is a transposition of ports. -/
theorem atVertex_swap (v : V) (i j : Fin 3) :
    atVertex v (Equiv.swap i j) = Equiv.swap (v, i) (v, j) := by
  refine Equiv.ext fun ⟨x, k⟩ => ?_
  by_cases hx : x = v
  · subst hx
    rcases eq_or_ne k i with rfl | hi
    · simp [atVertex]
    rcases eq_or_ne k j with rfl | hj
    · simp [atVertex]
    simp [atVertex, Equiv.swap_apply_of_ne_of_ne hi hj, Equiv.swap_apply_of_ne_of_ne,
      hi, hj]
  · simp [atVertex, hx, Equiv.swap_apply_of_ne_of_ne]

/-- Exchanging the two ends of one edge changes nothing. -/
theorem rewire_swap_mate (G : LeggedGraph V L) (p q : V × Fin 3)
    (h : G.mate (.inl p) = .inl q) : G.rewire (Equiv.swap p q) = G := by
  classical
  have hq : G.mate (.inl q) = .inl p := by rw [← h, G.mate_mate]
  refine LeggedGraph.eq_of_mate fun x => ?_
  rw [LeggedGraph.rewire, Diagram.sumCongr_swap_refl, LeggedGraph.map_mate_apply,
    Equiv.symm_swap]
  by_cases hp' : x = Sum.inl p
  · subst hp'; rw [Equiv.swap_apply_left, hq, Equiv.swap_apply_left, h]
  by_cases hq' : x = Sum.inl q
  · subst hq'; rw [Equiv.swap_apply_right, h, Equiv.swap_apply_right, hq]
  rw [Equiv.swap_apply_of_ne_of_ne hp' hq']
  refine Equiv.swap_apply_of_ne_of_ne (fun e => hq' ?_) (fun e => hp' ?_)
  · rw [← G.mate_mate x, e, h]
  · rw [← G.mate_mate x, e, hq]

/-- For vertices `v` and `w` joined from `(v, 0)` to `(w, 0)`, exchanging `(v, 1)` with `(w, 1)`
and exchanging `(v, 2)` with `(w, 2)` give the same graph up to a renaming of the two vertices. -/
theorem rewire_swap_one_eq (G : LeggedGraph V L) (v w : V)
    (h : G.mate (.inl (v, 0)) = .inl (w, 0)) :
    G.rewire (Equiv.swap (v, 1) (w, 1)) =
      (G.rewire (Equiv.swap (v, 2) (w, 2))).mapVertices (Equiv.swap v w) := by
  conv_lhs => rw [← rewire_swap_mate G _ _ h]
  rw [LeggedGraph.mapVertices, LeggedGraph.rewire_rewire, LeggedGraph.rewire_rewire]
  congr 1
  refine Equiv.ext fun ⟨x, i⟩ => ?_
  by_cases hv : x = v
  · subst hv; fin_cases i <;> simp [Equiv.swap_apply_def]
  by_cases hw : x = w
  · subst hw; fin_cases i <;> simp [Equiv.swap_apply_def]
  simp [Equiv.swap_apply_def, hv, hw]

end Slots

namespace Space

variable (R : Type*) [CommRing R] (L : Type) [DecidableEq L] [Fintype L]

/-- A graph of this library as a class of the other part of the library. -/
def toLeggedSpace : Space R L →ₗ[R] LeggedSpace R L :=
  Space.lift (fun _ D => LeggedGraph.cls R D.toLegged)
    (fun n D f => by rw [Diagram.toLegged_relabel, LeggedGraph.cls_mapVertices])
    (fun n D v i j hij => by
      rw [Diagram.toLegged_conj_swap, ← atVertex_swap, LeggedGraph.cls_atVertex,
        Equiv.Perm.sign_swap hij]
      simp)
    (fun n D v w hvw h => by
      rw [Diagram.toLegged_conj_swap, Diagram.toLegged_conj_swap]
      have key := LeggedGraph.cls_ihx_at (R := R) D.toLegged v 0 w 0 hvw h
      simp only [zero_add] at key
      have hs : ∀ G : LeggedGraph (Fin n) L,
          LeggedGraph.cls R (G.rewire (Equiv.swap (v, 1) (v, 2))) = -LeggedGraph.cls R G :=
        fun G => by
          rw [← atVertex_swap, LeggedGraph.cls_atVertex, Equiv.Perm.sign_swap (by decide)]
          simp
      set G := D.toLegged with hG
      set c : Equiv.Perm (Fin n × Fin 3) :=
        Equiv.swap (v, 1) (v, 2) * Equiv.swap (v, 2) (w, 1) with hc
      have h₁ : G.rewire c =
          (G.rewire (Equiv.swap (v, 2) (w, 1))).rewire (Equiv.swap (v, 1) (v, 2)) := by
        rw [LeggedGraph.rewire_rewire]; rfl
      have h₂ : (G.rewire c).rewire c =
          (G.rewire (Equiv.swap (v, 1) (w, 1))).rewire (Equiv.swap (v, 1) (v, 2)) := by
        rw [LeggedGraph.rewire_rewire, LeggedGraph.rewire_rewire]
        congr 1
        refine Equiv.ext fun ⟨x, i⟩ => ?_
        simp only [hc, Equiv.trans_apply, Equiv.Perm.mul_apply]
        by_cases hv : x = v
        · subst hv; fin_cases i <;> simp [Equiv.swap_apply_def, hvw, hvw.symm]
        by_cases hw : x = w
        · subst hw; fin_cases i <;> simp [Equiv.swap_apply_def, hvw, hvw.symm]
        simp [Equiv.swap_apply_def, hv, hw]
      rw [h₂, h₁, hs, hs, rewire_swap_one_eq G v w h, LeggedGraph.cls_mapVertices] at key
      rw [← sub_eq_zero, ← key]; abel)

theorem toLeggedSpace_cls {V : Type} [Fintype V] (D : Diagram V L) :
    toLeggedSpace R L (D.cls R) = LeggedGraph.cls R D.toLegged := by
  rw [Diagram.cls, toLeggedSpace, Space.lift_of, Diagram.toLegged_relabel,
    LeggedGraph.cls_mapVertices]

/-- Permuting the half-edges at one vertex multiplies a class by the sign. -/
theorem of_ofLegged_atVertex {n : ℕ} (G : LeggedGraph (Fin n) L) (v : Fin n)
    (π : Equiv.Perm (Fin 3)) :
    Space.of R n (Diagram.ofLegged (G.rewire (atVertex v π))) =
      ((Equiv.Perm.sign π : ℤ) : R) • Space.of R n (Diagram.ofLegged G) := by
  induction π using Equiv.Perm.swap_induction_on generalizing G with
  | one =>
    have : atVertex v (1 : Equiv.Perm (Fin 3)) = Equiv.refl _ :=
      Equiv.ext fun ⟨x, k⟩ => by by_cases hx : x = v <;> simp [atVertex, hx]
    rw [this, LeggedGraph.rewire_refl]
    simp
  | swap_mul π i j hij ih =>
    have : G.rewire (atVertex v (Equiv.swap i j * π)) =
        (G.rewire (atVertex v π)).rewire (atVertex v (Equiv.swap i j)) := by
      rw [LeggedGraph.rewire_rewire]
      congr 1
      exact Equiv.ext fun ⟨x, k⟩ => by by_cases hx : x = v <;> simp [atVertex, hx]
    rw [this, atVertex_swap, Diagram.ofLegged_rewire_swap, Space.of_swap_slots _ _ _ hij, ih,
      map_mul, Equiv.Perm.sign_swap hij]
    simp

/-- A class of the other part of the library as a class of this library. -/
def ofLeggedSpace : LeggedSpace R L →ₗ[R] Space R L :=
  LeggedGraph.liftSpace R (fun n G => Space.of R n (Diagram.ofLegged G))
    (fun n m G σ => by
      rw [Diagram.ofLegged_mapVertices, ← Diagram.cls_fin, Diagram.cls_relabel, Diagram.cls_fin])
    (fun n G v π => of_ofLegged_atVertex R L G v π)
    (fun n G v w hne he => by
      set r : Equiv.Perm (Fin n × Fin 3) := atVertex v (Equiv.addRight 1)
      have hr : ∀ G : LeggedGraph (Fin n) L,
          Space.of R n (Diagram.ofLegged (G.rewire r)) = Space.of R n (Diagram.ofLegged G) :=
        fun G => by
          rw [of_ofLegged_atVertex, LeggedGraph.sign_addRight]
          simp
      set G' := G.rewire r with hG'
      have he' : G'.mate (.inl (v, 0)) = .inl (w, 0) := by
        have := LeggedGraph.map_mate (r.sumCongr (Equiv.refl L)) G (.inl (v, 2))
        rw [he] at this
        simpa [r, G', atVertex, LeggedGraph.rewire, hne.symm] using this
      have hs : ∀ G : LeggedGraph (Fin n) L,
          Space.of R n (Diagram.ofLegged (G.rewire (Equiv.swap (v, 1) (v, 2)))) =
            -Space.of R n (Diagram.ofLegged G) := fun G => by
        rw [Diagram.ofLegged_rewire_swap, Space.of_swap_slots _ _ _ (by decide)]
      have h₁ : (G.rewire (ihxPerm v w)).rewire r =
          (G'.rewire (Equiv.swap (v, 2) (w, 1))).rewire (Equiv.swap (v, 1) (v, 2)) := by
        rw [hG', LeggedGraph.rewire_rewire, LeggedGraph.rewire_rewire, LeggedGraph.rewire_rewire]
        congr 1
        refine Equiv.ext fun ⟨x, i⟩ => ?_
        simp only [r, ihxPerm, Equiv.trans_apply, Equiv.Perm.mul_apply]
        by_cases hv : x = v
        · subst hv; fin_cases i <;> simp [Equiv.swap_apply_def, atVertex, hne, hne.symm]
        by_cases hw : x = w
        · subst hw; fin_cases i <;> simp [Equiv.swap_apply_def, atVertex, hne.symm]
        simp [Equiv.swap_apply_def, atVertex, hv, hw]
      have h₂ : ((G.rewire (ihxPerm v w)).rewire (ihxPerm v w)).rewire r =
          (G'.rewire (Equiv.swap (v, 1) (w, 1))).rewire (Equiv.swap (v, 1) (v, 2)) := by
        rw [hG']
        simp only [LeggedGraph.rewire_rewire]
        congr 1
        refine Equiv.ext fun ⟨x, i⟩ => ?_
        simp only [r, ihxPerm, Equiv.trans_apply, Equiv.Perm.mul_apply]
        by_cases hv : x = v
        · subst hv; fin_cases i <;> simp [Equiv.swap_apply_def, atVertex, hne, hne.symm]
        by_cases hw : x = w
        · subst hw; fin_cases i <;> simp [Equiv.swap_apply_def, atVertex, hne, hne.symm]
        simp [Equiv.swap_apply_def, atVertex, hv, hw]
      have hY := Space.of_ihx (R := R) n (Diagram.ofLegged G') hne he'
      rw [← Diagram.ofLegged_rewire_swap, ← Diagram.ofLegged_rewire_swap] at hY
      rw [← hr G, ← hr (G.rewire (ihxPerm v w)),
        ← hr ((G.rewire (ihxPerm v w)).rewire (ihxPerm v w)), h₁, h₂, hs, hs,
        rewire_swap_one_eq G' v w he', Diagram.ofLegged_mapVertices, Space.of_relabel, hY]
      abel)

theorem ofLeggedSpace_cls {V : Type} [Fintype V] (G : LeggedGraph V L) :
    ofLeggedSpace R L (LeggedGraph.cls R G) = (Diagram.ofLegged G).cls R := by
  rw [ofLeggedSpace, LeggedGraph.liftSpace_cls _ _ _ _ G (Fintype.equivFin V),
    Diagram.ofLegged_mapVertices]
  rfl

/-- The spaces of graphs with legs `L` modulo AS and IHX of the two parts of the library. -/
def legged : Space R L ≃ₗ[R] LeggedSpace R L :=
  LinearEquiv.ofLinearMap (toLeggedSpace R L) (ofLeggedSpace R L)
    (LeggedGraph.hom_ext fun n G => by
      rw [LinearMap.comp_apply, LinearMap.id_apply, ofLeggedSpace_cls, toLeggedSpace_cls]
      rfl)
    (Space.hom_ext fun n D => by
      rw [LinearMap.comp_apply, LinearMap.id_apply, ← Diagram.cls_fin, toLeggedSpace_cls,
        ofLeggedSpace_cls]
      rfl)

variable {R L}

/-- The isomorphism carries a graph to the same graph. -/
@[simp]
theorem legged_cls {V : Type} [Fintype V] (D : Diagram V L) :
    legged R L (D.cls R) = LeggedGraph.cls R D.toLegged :=
  toLeggedSpace_cls R L D

@[simp]
theorem legged_symm_cls {V : Type} [Fintype V] (G : LeggedGraph V L) :
    (legged R L).symm (LeggedGraph.cls R G) = (Diagram.ofLegged G).cls R :=
  ofLeggedSpace_cls R L G

variable {M : Type} [DecidableEq M] [Fintype M]

/-- The isomorphism respects the renaming of legs. -/
theorem legged_relabelLegs (e : L ≃ M) (x : Space R L) :
    legged R M (Space.relabelLegs R e x) = mapLegsCls R e (legged R L x) := by
  refine LinearMap.congr_fun (f := (legged R M).toLinearMap ∘ₗ Space.relabelLegs R e)
    (g := mapLegsCls R e ∘ₗ (legged R L).toLinearMap) (Space.hom_ext fun n D => ?_) x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ← Diagram.cls_fin]
  rw [Space.relabelLegs_cls, legged_cls, legged_cls, mapLegsCls_cls,
    Diagram.toLegged_relabelLegs]

/-- The isomorphism respects the disjoint union. -/
theorem legged_union (x : Space R L) (y : Space R M) :
    legged R (L ⊕ M) (Space.union R x y) = unionCls R (legged R L x) (legged R M y) := by
  refine LinearMap.congr_fun₂ (f := (Space.union R).compr₂ (legged R (L ⊕ M)).toLinearMap)
    (g := (unionCls R).compl₁₂ (legged R L).toLinearMap (legged R M).toLinearMap)
    (Space.hom_ext fun n D => Space.hom_ext fun m E => ?_) x y
  simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearEquiv.coe_coe,
    ← Diagram.cls_fin]
  rw [Space.union_cls_cls, legged_cls, legged_cls, legged_cls, unionCls_cls,
    Diagram.toLegged_sum]

end Space

end Jacobi

end
