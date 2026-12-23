import Canon.Jacobi.Glue
import Canon.Jacobi.Connected
import Canon.Lemmas.Jacobi.GlueMap

/-!
# Contraction of the legs of Jacobi diagrams

Gluing the legs of a uni-trivalent graph in pairs, along an involution of the legs, may close up
chains of edges that contain no trivalent vertex into circles. The contraction map on the spaces
of diagrams glues the legs and multiplies by a fixed scalar for every such circle.

## Main definitions

* `Jacobi.Diagram.glueLoops D m`: the number of circles without vertices that arise when the legs
  of `D` are glued along `m`.
* `Jacobi.Space.contract δ m hm`: gluing along the involution `m`, every circle counting `δ`.
-/

noncomputable section

namespace Jacobi

namespace Diagram

variable {V W L : Type*}

/-- A bijection of the half-edges at the trivalent vertices commutes with every matching of the
legs. -/
theorem legMap_vertices (e : V × Fin 3 ≃ W × Fin 3) (m : L → L) (x : HalfEdge V L) :
    legMap m (Equiv.sumCongr e (Equiv.refl L) x) = Equiv.sumCongr e (Equiv.refl L) (legMap m x) :=
  legMap_sumCongr (m := m) (m' := m) e (Equiv.refl L) (fun _ => rfl) x

variable [DecidableEq V] [DecidableEq W] [DecidableEq L] [Fintype L]

omit [DecidableEq V] [DecidableEq W] [DecidableEq L] [Fintype L] in
theorem glueIncl_vertices (e : V × Fin 3 ≃ W × Fin 3) (m : L → L)
    (x : HalfEdge V {l : L // m l = l}) :
    glueIncl m (Equiv.sumCongr e (Equiv.refl _) x) =
      Equiv.sumCongr e (Equiv.refl L) (glueIncl m x) := by
  rcases x with a | l <;> rfl

/-- Gluing commutes with a bijection of the half-edges at the trivalent vertices. -/
theorem glue_map_vertices (D : Diagram V L) (e : V × Fin 3 ≃ W × Fin 3) (m : L → L)
    (h : D.GlueValid m) (h' : (D.map (Equiv.sumCongr e (Equiv.refl L))).GlueValid m) :
    (D.map (Equiv.sumCongr e (Equiv.refl L))).glue m h' =
      (D.glue m h).map (Equiv.sumCongr e (Equiv.refl _)) := by
  ext x
  apply glueIncl_injective m
  rw [glueIncl_glue_pair, map_pair, glueIncl_vertices, glueIncl_glue_pair,
    ← D.glueEnd_map _ (legMap_vertices e m) rfl, ← glueIncl_vertices, Equiv.apply_symm_apply]

theorem glue_pair_of_pair_inl (D : Diagram V L) (m : L → L) (h : D.GlueValid m)
    {a b : V × Fin 3} (hab : D.pair (Sum.inl a) = Sum.inl b) :
    (D.glue m h).pair (Sum.inl a) = Sum.inl b := by
  apply glueIncl_injective m
  change glueIncl m (gluePair D m h (Sum.inl a)) = _
  rw [gluePair, glueIncl_glueRestrict]
  change D.chase m (Fintype.card L) (D.pair (Sum.inl a)) = Sum.inl b
  rw [hab]
  exact D.chase_of_fixed m _ rfl

/-- The legs on the chain of glued edges through the leg `l`, followed in both directions for as
many steps as there are legs. When the chain closes up, these are the legs on its circle. -/
def chainLegs (D : Diagram V L) (m : L → L) (l : L) : Finset L :=
  Finset.univ.filter fun l' => ∃ i ∈ Finset.range (Fintype.card L),
    (fun z => D.pair (legMap m z))^[i] (Sum.inr l) = Sum.inr l' ∨
      (fun z => D.pair (legMap m z))^[i] (Sum.inr l) = Sum.inr (m l')

/-- The number of closed circles without trivalent vertices that arise when the legs of `D` are
glued along `m`: the number of different sets of legs lying on one chain of glued edges that
never reaches a half-edge other than a glued leg. -/
def glueLoops (D : Diagram V L) (m : L → L) : ℕ :=
  ((Finset.univ.filter fun l : L =>
      legMap m (D.chase m (Fintype.card L) (Sum.inr l)) ≠
        D.chase m (Fintype.card L) (Sum.inr l)).image (D.chainLegs m)).card

omit [DecidableEq V] [DecidableEq W] [DecidableEq L] [Fintype L] in
theorem iterate_map (D : Diagram V L) (e : V × Fin 3 ≃ W × Fin 3) (m : L → L) (i : ℕ)
    (y : HalfEdge V L) :
    (fun z => (D.map (Equiv.sumCongr e (Equiv.refl L))).pair (legMap m z))^[i]
        (Equiv.sumCongr e (Equiv.refl L) y) =
      Equiv.sumCongr e (Equiv.refl L) ((fun z => D.pair (legMap m z))^[i] y) := by
  induction i generalizing y with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, legMap_vertices,
      map_pair_apply, ih]

theorem chainLegs_map (D : Diagram V L) (e : V × Fin 3 ≃ W × Fin 3) (m : L → L) (l : L) :
    (D.map (Equiv.sumCongr e (Equiv.refl L))).chainLegs m l = D.chainLegs m l := by
  ext l'
  simp only [chainLegs, Finset.mem_filter, Finset.mem_univ, true_and]
  have key : ∀ (i : ℕ) (l'' : L),
      (fun z => (D.map (Equiv.sumCongr e (Equiv.refl L))).pair (legMap m z))^[i] (Sum.inr l) =
        Sum.inr l'' ↔ (fun z => D.pair (legMap m z))^[i] (Sum.inr l) = Sum.inr l'' := by
    intro i l''
    have h := iterate_map D e m i (Sum.inr l)
    rw [show Equiv.sumCongr e (Equiv.refl L) (Sum.inr l) = Sum.inr l from rfl] at h
    rw [h, show (Sum.inr l'' : HalfEdge W L) = Equiv.sumCongr e (Equiv.refl L) (Sum.inr l'')
      from rfl, (Equiv.injective _).eq_iff]
  simp only [key]

theorem glueLoops_map (D : Diagram V L) (e : V × Fin 3 ≃ W × Fin 3) (m : L → L) :
    (D.map (Equiv.sumCongr e (Equiv.refl L))).glueLoops m = D.glueLoops m := by
  have key : ∀ l : L,
      (legMap m ((D.map (Equiv.sumCongr e (Equiv.refl L))).chase m (Fintype.card L)
          (Sum.inr l)) ≠
        (D.map (Equiv.sumCongr e (Equiv.refl L))).chase m (Fintype.card L) (Sum.inr l)) ↔
      (legMap m (D.chase m (Fintype.card L) (Sum.inr l)) ≠
        D.chase m (Fintype.card L) (Sum.inr l)) := by
    intro l
    have h := D.chase_map _ (legMap_vertices e m) (Fintype.card L) (Sum.inr l)
    rw [show Equiv.sumCongr e (Equiv.refl L) (Sum.inr l) = Sum.inr l from rfl] at h
    rw [h, legMap_vertices, Ne, (Equiv.injective _).eq_iff]
  unfold glueLoops
  simp only [key]
  congr 2
  funext l
  exact chainLegs_map D e m l

end Diagram

variable (R : Type*) [CommRing R] {L : Type*} [DecidableEq L] [Fintype L]

/-- The contraction of the legs of uni-trivalent graphs along an involution `m` of the legs, as a
linear map on the spaces of diagrams: in the class of a graph each leg `l` is glued to the leg
`m l`, the legs that `m` fixes remain, and every closed circle without trivalent vertices that
arises is removed and replaced by the scalar factor `δ`.

This is the single gluing from which the operations of the literature are built: the pairings of
spaces of diagrams are sums of such gluings, and the map `ι_n` of Le, Murakami and Ohtsuki glues
the legs of the elements `T_m^n` along the chords of a chord diagram (`LMO.iota`).

See more: standard textbooks
Convention: a closed circle without vertices, which is no diagram, counts as the factor `δ`, a parameter (`-2n` in Le, Murakami and Ohtsuki, their relation `O_n`); no sign is attached to a glued pair; `Jacobi.Diagram.glue` is the glued graph without its circles, `Jacobi.Diagram.glueLoops` their number. -/
def Space.contract (δ : R) (m : L → L) (hm : ∀ l, m (m l) = l) :
    Space R L →ₗ[R] Space R {l : L // m l = l} :=
  Space.lift
    (fun _ D => δ ^ D.glueLoops m • (D.glue m (D.glueValid_of_involutive hm)).cls R)
    (fun n D f => by
      change δ ^ (D.map (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3)))
          (Equiv.refl L))).glueLoops m •
        ((D.map (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3)))
          (Equiv.refl L))).glue m (Diagram.glueValid_of_involutive _ hm)).cls R = _
      rw [Diagram.glueLoops_map, Diagram.glue_map_vertices D _ m (D.glueValid_of_involutive hm)]
      exact congrArg _ (Diagram.cls_relabel (D.glue m (D.glueValid_of_involutive hm)) f))
    (fun n D v i j hij => by
      have hs : Equiv.swap (Sum.inl (v, i) : HalfEdge (Fin n) L) (Sum.inl (v, j)) =
          Equiv.sumCongr (Equiv.swap (v, i) (v, j)) (Equiv.refl L) :=
        (Equiv.Perm.sumCongr_swap_refl (v, i) (v, j)).symm
      have hs' : Equiv.swap (Sum.inl (v, i) : HalfEdge (Fin n) {l : L // m l = l})
          (Sum.inl (v, j)) = Equiv.sumCongr (Equiv.swap (v, i) (v, j)) (Equiv.refl _) :=
        (Equiv.Perm.sumCongr_swap_refl (v, i) (v, j)).symm
      simp only [Diagram.conj, hs]
      rw [Diagram.glueLoops_map, Diagram.glue_map_vertices D _ m (D.glueValid_of_involutive hm), ← hs',
        Diagram.cls_swap_slots _ _ hij, smul_neg])
    (fun n D v w hvw h => by
      have hs : ∀ a b : Fin n × Fin 3,
          Equiv.swap (Sum.inl a : HalfEdge (Fin n) L) (Sum.inl b) =
            Equiv.sumCongr (Equiv.swap a b) (Equiv.refl L) :=
        fun a b => (Equiv.Perm.sumCongr_swap_refl a b).symm
      have hs' : ∀ a b : Fin n × Fin 3,
          Equiv.swap (Sum.inl a : HalfEdge (Fin n) {l : L // m l = l}) (Sum.inl b) =
            Equiv.sumCongr (Equiv.swap a b) (Equiv.refl _) :=
        fun a b => (Equiv.Perm.sumCongr_swap_refl a b).symm
      simp only [Diagram.conj, hs]
      rw [Diagram.glueLoops_map, Diagram.glueLoops_map,
        Diagram.glue_map_vertices D _ m (D.glueValid_of_involutive hm),
        Diagram.glue_map_vertices D _ m (D.glueValid_of_involutive hm), ← hs', ← hs', ← smul_add]
      exact congrArg _ (Diagram.cls_ihx _ hvw
        (Diagram.glue_pair_of_pair_inl D m _ h)))

theorem Space.contract_of (δ : R) (m : L → L) (hm : ∀ l, m (m l) = l) (n : ℕ)
    (D : Diagram (Fin n) L) :
    Space.contract R δ m hm (Space.of R n D) =
      δ ^ D.glueLoops m • (D.glue m (D.glueValid_of_involutive hm)).cls R :=
  Space.lift_of _ _ _ _ n D

/-- The contraction of the class of a graph on any finite set of vertices: the class of the glued
graph, times `δ` for every circle. -/
theorem Space.contract_cls (δ : R) (m : L → L) (hm : ∀ l, m (m l) = l) {V : Type*} [Fintype V]
    [DecidableEq V] (D : Diagram V L) :
    Space.contract R δ m hm (D.cls R) =
      δ ^ D.glueLoops m • (D.glue m (D.glueValid_of_involutive hm)).cls R := by
  rw [Diagram.cls, Space.contract_of]
  change δ ^ (D.map (Equiv.sumCongr (Equiv.prodCongr (Fintype.equivFin V) (Equiv.refl (Fin 3)))
      (Equiv.refl L))).glueLoops m •
    ((D.map (Equiv.sumCongr (Equiv.prodCongr (Fintype.equivFin V) (Equiv.refl (Fin 3)))
      (Equiv.refl L))).glue m (Diagram.glueValid_of_involutive _ hm)).cls R = _
  rw [Diagram.glueLoops_map, Diagram.glue_map_vertices D _ m (D.glueValid_of_involutive hm)]
  exact congrArg _ (Diagram.cls_relabel (D.glue m (D.glueValid_of_involutive hm))
    (Fintype.equivFin V))

end Jacobi

end
