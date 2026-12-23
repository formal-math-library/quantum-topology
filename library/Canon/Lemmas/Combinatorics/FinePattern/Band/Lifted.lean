/-
The band of a lifted surface.
-/
import Canon.Lemmas.Combinatorics.FinePattern.Band.Shrink
import Canon.Lemmas.Combinatorics.FinePattern.LiftedSurfaceComplex

/-!
# Lifting the band

A collar of a flag surface lifts along a cocycle: the fan at a lifted boundary vertex is the fan
below, each member in the one place that makes it a neighbour, with the same member chosen.  All
the weights of a square then go down to those of the square below, so the push off the boundary
commutes with the projection, and it commutes with the group for the same reason.

## Main definitions and results

* `FinePattern.liftGraph`, `FinePattern.cliques_liftGraph`: the lifted graph.
* `FinePattern.Collar.lift`: the lifted collar.
* `FinePattern.shadowWeight`, `FinePattern.Collar.shadow_shrink_lift`: the projection.
* `FinePattern.translateWeight`, `FinePattern.Collar.translate_shrink_lift`: the group.
-/

universe u

noncomputable section

open Set

namespace FinePattern

variable {V : Type} [DecidableEq V] {π : Type} [Group π] [DecidableEq π] {G : SimpleGraph V}
  {ω : V → V → π}

omit [DecidableEq π] in
/-- Along an edge and back the labels cancel. -/
theorem IsCocycle.mul_symm_of_adj (hω : IsCocycle (cliques G) ω) {a c : V} (h : G.Adj a c) :
    ω a c * ω c a = 1 :=
  hω.mul_symm a c h.ne (pair_mem_cliques h)

omit [DecidableEq π] in
/-- Two sides of a triangle give the third. -/
theorem IsCocycle.mul_of_adj (hω : IsCocycle (cliques G) ω) {a c d : V} (hac : G.Adj a c)
    (hcd : G.Adj c d) (had : G.Adj a d) : ω a c * ω c d = ω a d := by
  have h := hω.triangle a c d hac.ne hcd.ne had.ne ⟨Finset.card_le_three, by
    simp [SimpleGraph.isClique_insert, hac, hcd, had]⟩
  rw [mul_eq_one_iff_eq_inv.1 h]
  exact inv_eq_of_mul_eq_one_right (hω.mul_symm_of_adj had.symm)

omit [DecidableEq π] in
/-- The lift of a graph along a cocycle. -/
def liftGraph (hω : IsCocycle (cliques G) ω) : SimpleGraph (π × V) where
  Adj a c := G.Adj a.2 c.2 ∧ c.1 = a.1 * ω a.2 c.2
  symm := ⟨fun a c h => ⟨h.1.symm, by rw [h.2, mul_assoc, hω.mul_symm_of_adj h.1, mul_one]⟩⟩
  loopless := ⟨fun a h => G.irrefl h.1⟩

variable (hω : IsCocycle (cliques G) ω)

/-- The lifted complex is that of the lifted graph. -/
theorem cliques_liftGraph : cliques (liftGraph hω) = liftFaces (cliques G) ω := by
  ext s
  constructor
  · rintro ⟨h3, hs⟩
    have hinj : InjOn Prod.snd (s : Set (π × V)) := fun a ha c hc e => by
      by_contra hne
      exact (hs ha hc hne).1.ne e
    refine ⟨⟨(Finset.card_image_le).trans h3, ?_⟩, hinj, fun a ha c hc hne => (hs ha hc hne).2⟩
    rw [Finset.coe_image]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨c, hc, rfl⟩ hne
    exact (hs ha hc fun e => hne (congrArg Prod.snd e)).1
  · rintro ⟨⟨h3, hs⟩, hinj, hrel⟩
    refine ⟨(Finset.card_image_of_injOn hinj).symm.trans_le h3,
      fun a ha c hc hne => ⟨?_, hrel a ha c hc hne⟩⟩
    exact hs (Finset.mem_coe.2 (Finset.mem_image_of_mem _ ha))
      (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hc)) fun e => hne (hinj ha hc e)

variable {X : Type} {b : X → V} {σ : Equiv.Perm X}

namespace Collar

variable (B : Collar G b σ)

/-- The successor of a lifted position. -/
abbrev liftedNext : Equiv.Perm (π × X) := liftNext B.induced.toIsBoundary_cliques hω

/-- The lifted fan. -/
def liftedFan (y : π × X) :
    Fan (liftGraph hω) (fun p : π × X => (p.1, b p.2)) (B.liftedNext hω) y where
  len := (B.fan y.2).len
  vertex i := (y.1 * ω (b y.2) ((B.fan y.2).vertex i), (B.fan y.2).vertex i)
  first := by
    simp only [(B.fan y.2).first]
    rfl
  last := by
    simp only [(B.fan y.2).last]
    rfl
  injOn i hi j hj h := (B.fan y.2).injOn hi hj (congrArg Prod.snd h)
  adj i hi := ⟨(B.fan y.2).adj i hi, by
    rw [mul_assoc, hω.mul_of_adj ((B.fan y.2).adj_center hi.le) ((B.fan y.2).adj i hi)
      ((B.fan y.2).adj_center hi)]⟩
  mem_iff v := by
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨i, hi, e⟩ := ((B.fan y.2).mem_iff _).1 h.1
      exact ⟨i, hi, Prod.ext (by rw [h.2, e]) e⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨(B.fan y.2).adj_center hi, rfl⟩
  adj_imp i hi j hj h := (B.fan y.2).adj_imp i hi j hj h.1

/-- **The lifted collar**, with the same members chosen. -/
def lift : Collar (liftGraph hω) (fun p : π × X => (p.1, b p.2)) (B.liftedNext hω) where
  induced :=
    { injective := fun p q h => by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1 (B.induced.injective h.2)
      apply_ne := fun p h => B.induced.apply_ne p.2 (congrArg Prod.snd h)
      apply_apply_ne := fun p h => B.induced.apply_apply_ne p.2 (congrArg Prod.snd h)
      apply_apply_apply_ne := fun p h => B.induced.apply_apply_apply_ne p.2 (congrArg Prod.snd h)
      adj_iff := fun p q => by
        constructor
        · rintro ⟨h, e⟩
          rcases (B.induced.adj_iff _ _).1 h with e' | e'
          · exact .inl (Prod.ext (by rw [e, e']; rfl) e')
          · refine .inr (Prod.ext ?_ e')
            show p.1 = q.1 * ω (b q.2) (b (σ q.2))
            rw [← e', e, mul_assoc, hω.mul_symm_of_adj h, mul_one]
        · have hstep : ∀ r, (liftGraph hω).Adj (r.1, b r.2)
              ((B.liftedNext hω r).1, b (B.liftedNext hω r).2) := fun r =>
            ⟨(B.induced.adj_iff _ _).2 (.inl rfl), rfl⟩
          rintro (rfl | rfl)
          exacts [hstep p, (hstep q).symm] }
  surface := by
    rw [cliques_liftGraph]
    exact isSurfaceComplex_lift B.induced.toIsBoundary_cliques hω B.surface
  fan := B.liftedFan hω
  start y := B.start y.2
  start_mem y := B.start_mem y.2

end Collar

/-- The weight below a weight on lifted vertices. -/
def shadowWeight (x : π × V → ℝ) (i : V) : ℝ := ∑ᶠ g, x (g, i)

/-- The weight moved by a group element. -/
def translateWeight (g : π) (x : π × V → ℝ) : π × V → ℝ := fun v => x (g⁻¹ * v.1, v.2)

omit [Group π] in
/-- The shadow of a combination of vertices. -/
theorem shadowWeight_sum {κ : Type*} (A : Finset κ) (c : κ → ℝ) (q : κ → π × V) :
    shadowWeight (∑ a ∈ A, c a • Pi.single (q a) (1 : ℝ)) =
      ∑ a ∈ A, c a • Pi.single (q a).2 (1 : ℝ) := by
  funext i
  simp only [shadowWeight, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  rw [finsum_sum_comm _ _ fun a _ => ?_]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [finsum_eq_single _ (q a).1 fun g hg => by
      rw [if_neg fun h => hg (congrArg Prod.fst h), mul_zero]]
    by_cases hi : i = (q a).2
    · have e : ((q a).1, i) = q a := Prod.ext rfl hi
      rw [if_pos e, if_pos hi]
    · rw [if_neg hi, if_neg fun h => hi (congrArg Prod.snd h)]
  · refine (Set.finite_singleton (q a).1).subset fun g hg => ?_
    by_contra h
    exact hg (by
      show c a * _ = 0
      rw [if_neg fun e : (g, i) = q a => h (congrArg Prod.fst e), mul_zero])

omit [DecidableEq V] [Group π] [DecidableEq π] in
/-- On a simplex of a lift the shadow at a vertex below is the weight. -/
theorem shadowWeight_snd {t : Finset (π × V)} (ht : InjOn Prod.snd (t : Set (π × V)))
    {x : π × V → ℝ} (hx : x ∈ weights t) {v : π × V} (hv : v ∈ t) :
    shadowWeight x v.2 = x v :=
  finsum_eq_single _ v.1 fun _ hg => hx.2.1 _ fun h =>
    hg (congrArg Prod.fst (ht h hv rfl))

omit [Group π] [DecidableEq π] in
/-- The shadow of a weight on a lifted simplex is a weight on the simplex below. -/
theorem shadowWeight_mem {t : Finset (π × V)} (ht : InjOn Prod.snd (t : Set (π × V)))
    {x : π × V → ℝ} (hx : x ∈ weights t) : shadowWeight x ∈ weights (t.image Prod.snd) := by
  refine ⟨fun i => finsum_nonneg fun g => hx.1 _, fun i hi => finsum_eq_zero_of_forall_eq_zero
    fun g => hx.2.1 _ fun h => hi (Finset.mem_image_of_mem Prod.snd h), ?_⟩
  rw [Finset.sum_image ht, ← hx.2.2]
  exact Finset.sum_congr rfl fun v hv => shadowWeight_snd ht hx hv

namespace Collar

variable (B : Collar G b σ)

/-- The point of the lifted band at a time and level, as a combination of vertices. -/
theorem cellPoint_eq_sum {W : Type} [DecidableEq W] {H : SimpleGraph W} {Y : Type} {c : Y → W}
    {τ : Equiv.Perm Y} (C : Collar H c τ) (y : Y) (a : ℝ × ℝ) :
    C.cellPoint y a = ∑ i ∈ Finset.range (C.topSteps y + 3),
      (if i = 0 then (1 - a.2 / 2) * (1 - C.turn y a.1) else
        if i = 1 then (1 - a.2 / 2) * C.turn y a.1 else
          a.2 / 2 * max 0 (1 - |a.1 - C.turn y a.1 - ((i - 2 : ℕ) : ℝ)|)) •
        Pi.single (if i = 0 then c y else if i = 1 then c (τ y) else C.topVertex y (i - 2))
          (1 : ℝ) := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ', cellPoint, polygon, Finset.smul_sum,
    smul_add, smul_smul, smul_smul]
  simp [smul_smul, add_comm, add_assoc, add_left_comm]

/-- The top of a lifted square lies over that of the square below. -/
theorem topVertex_lift (y : π × X) (i : ℕ) :
    ((B.lift hω).topVertex y i).2 = B.topVertex y.2 i :=
  apply_ite Prod.snd _ _ _

/-- The top moves with the group. -/
theorem topVertex_lift_mul (g : π) (y : π × X) (i : ℕ) :
    (B.lift hω).topVertex (g * y.1, y.2) i =
      (g * ((B.lift hω).topVertex y i).1, ((B.lift hω).topVertex y i).2) := by
  by_cases h : i ≤ B.turnStep y.2
  · rw [show (B.lift hω).topVertex (g * y.1, y.2) i = _ from if_pos h,
      show (B.lift hω).topVertex y i = _ from if_pos h]
    exact Prod.ext (mul_assoc g y.1 _) rfl
  · rw [show (B.lift hω).topVertex (g * y.1, y.2) i = _ from if_neg h,
      show (B.lift hω).topVertex y i = _ from if_neg h]
    refine Prod.ext ?_ rfl
    show g * y.1 * _ * _ = g * (y.1 * _ * _)
    simp only [mul_assoc]
    rfl

/-- A point of a lifted square goes down to that of the square below. -/
theorem shadow_cellPoint_lift (y : π × X) (a : ℝ × ℝ) :
    shadowWeight ((B.lift hω).cellPoint y a) = B.cellPoint y.2 a := by
  rw [cellPoint_eq_sum, cellPoint_eq_sum, shadowWeight_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  split_ifs
  · rfl
  · rfl
  · exact B.topVertex_lift hω y _

/-- **A lifted square goes down to the square below.** -/
theorem shadow_square_lift (y : π × X) {z : ℝ × ℝ} (hz : z ∈ Icc 0 1 ×ˢ Icc (0 : ℝ) 1) :
    shadowWeight ((B.lift hω).square y z) = B.square y.2 z := by
  obtain ⟨a, ha, hc, -, h⟩ := (B.lift hω).exists_coord y hz
  rw [h, shadow_cellPoint_lift]
  subst hc
  exact (B.square_coord y.2 (show a ∈ B.domain y.2 from ha)).symm

/-- The lifted band lies over the band below. -/
theorem boundaryWeight_shadow {x : π × V → ℝ} (hx : x ∈ body (cliques (liftGraph hω))) :
    boundaryWeight b (shadowWeight x) = boundaryWeight (fun p : π × X => (p.1, b p.2)) x := by
  classical
  obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 hx
  have hinj : InjOn Prod.snd (t : Set (π × V)) := by
    rcases ht with ht | ht
    · exact ((cliques_liftGraph hω).subset ht).2.1
    · exact fun a ha c hc _ => Finset.card_le_one.1 ht.le a ha c hc
  rw [boundaryWeight_eq_sum b (shadowWeight_mem hinj hxt), boundaryWeight_eq_sum _ hxt,
    Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [indicator_apply, indicator_apply, shadowWeight_snd hinj hxt hv]
  congr 1
  exact propext ⟨fun ⟨y, hy⟩ => ⟨(v.1, y), Prod.ext rfl hy⟩,
    fun ⟨p, hp⟩ => ⟨p.2, congrArg Prod.snd hp⟩⟩

/-- **The push commutes with the projection.** -/
theorem shadow_shrink_lift {x : π × V → ℝ} (hx : x ∈ body (cliques (liftGraph hω))) :
    shadowWeight ((B.lift hω).shrink x) = B.shrink (shadowWeight x) := by
  rcases (B.lift hω).shrink_cases hx with ⟨y, z, hz, rfl, e⟩ | ⟨hlt, e⟩
  · rw [e, B.shadow_square_lift hω y (pushLevel_mem hz), B.shadow_square_lift hω y hz,
      B.shrink_square hz]
  · rw [e, B.shrink_of_le (by rw [boundaryWeight_shadow hω hx]; exact hlt.le)]

/-- The group moves the squares. -/
theorem translate_square_lift (g : π) (y : π × X) {z : ℝ × ℝ}
    (hz : z ∈ Icc 0 1 ×ˢ Icc (0 : ℝ) 1) :
    translateWeight g ((B.lift hω).square y z) = (B.lift hω).square (g * y.1, y.2) z := by
  obtain ⟨a, ha, hc, -, h⟩ := (B.lift hω).exists_coord y hz
  subst hc
  rw [h]
  refine Eq.trans ?_ ((B.lift hω).square_coord (g * y.1, y.2) (show a ∈ _ from ha)).symm
  rw [cellPoint_eq_sum, cellPoint_eq_sum]
  funext v
  simp only [translateWeight, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  have hmv : ∀ u : π × V, ((g⁻¹ * v.1, v.2) = u) = (v = (g * u.1, u.2)) := fun u =>
    propext ⟨fun e => e ▸ by simp, fun e => by rw [e]; simp⟩
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  simp only [hmv]
  congr 2
  split_ifs
  · rfl
  · exact Prod.ext (mul_assoc _ _ _).symm rfl
  · exact (B.topVertex_lift_mul hω g y _).symm

omit [DecidableEq V] [DecidableEq π] in
/-- The group keeps the level. -/
theorem boundaryWeight_translate (g : π) (x : π × V → ℝ) :
    boundaryWeight (fun p : π × X => (p.1, b p.2)) (translateWeight g x) =
      boundaryWeight (fun p : π × X => (p.1, b p.2)) x := by
  classical
  unfold boundaryWeight
  rw [← finsum_comp_equiv ((Equiv.mulLeft g).prodCongr (Equiv.refl V))]
  refine finsum_congr fun v => ?_
  simp only [indicator_apply, translateWeight, Equiv.prodCongr_apply, Prod.map,
    Equiv.coe_mulLeft, Equiv.refl_apply, inv_mul_cancel_left]
  congr 1
  exact propext ⟨fun ⟨p, hp⟩ => ⟨(v.1, p.2), Prod.ext rfl (congrArg Prod.snd hp :)⟩,
    fun ⟨p, hp⟩ => ⟨(g * v.1, p.2), Prod.ext rfl (congrArg Prod.snd hp :)⟩⟩

/-- **The push commutes with the group.** -/
theorem translate_shrink_lift (g : π) {x : π × V → ℝ} (hx : x ∈ body (cliques (liftGraph hω))) :
    translateWeight g ((B.lift hω).shrink x) = (B.lift hω).shrink (translateWeight g x) := by
  rcases (B.lift hω).shrink_cases hx with ⟨y, z, hz, rfl, e⟩ | ⟨hlt, e⟩
  · rw [e, B.translate_square_lift hω g y (pushLevel_mem hz), B.translate_square_lift hω g y hz,
      (B.lift hω).shrink_square hz]
  · rw [e, (B.lift hω).shrink_of_le (by rw [boundaryWeight_translate]; exact hlt.le)]

end Collar

end FinePattern

end
