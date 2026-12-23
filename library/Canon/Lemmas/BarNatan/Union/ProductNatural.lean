/-
Chain maps and the pairing of the complexes of the parts of a union.
-/
import Canon.Lemmas.BarNatan.Union.Product
import Canon.Lemmas.BarNatan.Union.ProductSymmetry

/-!
# The pairing of a union is natural and symmetric

Chain maps given by entries carry the pairing of a union to a multiple of that of another when
their matrices do.  This holds for a map beside a still part;
the pairing is commutative up to the Koszul sign and associative, and an empty part is a unit.

## Main results

* `BarNatan.OrientedTangleDiagram.Union.pairing_natural`, `pairing_natural_still`;
* `BarNatan.OrientedTangleDiagram.Union.pairing_mem_homogeneousChainsOver`: degrees add;
* `BarNatan.OrientedTangleDiagram.Union.pairing_swap`, `pairing_assoc`,
  `pairing_of_empty`.
-/

open CategoryTheory

noncomputable section

namespace BarNatan

variable (R : Type) [CommRing R]

namespace OrientedTangleDiagram

variable {X Y Z X' Y' Z' : OrientedTangleDiagram []}

/-- A basis vector depends only on the state and the loops. -/
theorem stateBasis_congr {D : OrientedTangleDiagram []} (so : LinearOrder D.State) (p : ℤ)
    {a b : D.EnhancedLayer p}
    (h : (⟨a.1.1, a.2⟩ : Σ w : D.State, Finset (D.smoothing w).Loop) = ⟨b.1.1, b.2⟩) :
    stateBasis R so p a = stateBasis R so p b := by
  obtain ⟨⟨s, hs⟩, S⟩ := a
  obtain ⟨⟨t, ht⟩, T⟩ := b
  obtain ⟨rfl, h⟩ := Sigma.mk.inj h
  cases eq_of_heq h
  rfl

open Classical in
/-- The matrix of an entry of a relabelling: the sign at the renamed state and loops. -/
theorem khovanovCoeff_relabelEntry {e : Fin X.numCrossings ≃ Fin X'.numCrossings}
    {r : Fin X.numCrossings → Fin 4} {π : Fin X.arcs.loops ≃ Fin X'.arcs.loops}
    (h : X.IsRelabelling X' e r π) (s : X.State) (S : Finset (X.smoothing s).Loop)
    (s' : X'.State) (S' : Finset (X'.smoothing s').Loop) :
    Cob3l.khovanovCoeff (relabelEntry e r π s s') S S' =
      if (⟨s', S'⟩ : Σ w : X'.State, Finset (X'.smoothing w).Loop) =
          ⟨cubeReindex e s,
            S.map (TangleDiagram.relabelStateIso π e r h.1 h.2.1 s).loop.toEmbedding⟩ then
        cubeInvSign inferInstance (LinearOrder.lift' e e.injective) s else 0 := by
  by_cases hs : s' = cubeReindex e s
  · subst hs
    obtain ⟨W, hW⟩ : ∃ W, W.map
        (TangleDiagram.relabelStateIso π e r h.1 h.2.1 s).loop.toEmbedding = S' :=
      ⟨S'.map (TangleDiagram.relabelStateIso π e r h.1 h.2.1 s).loop.symm.toEmbedding,
        Finset.ext fun l => ⟨fun hl => by
          obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hl
          obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 ha
          exact (congrArg (fun l => l ∈ S') (Equiv.apply_symm_apply _ b)).mpr hb,
        fun hl => Finset.mem_map.2 ⟨_, Finset.mem_map.2 ⟨l, hl, rfl⟩,
          Equiv.apply_symm_apply _ l⟩⟩⟩
    subst hW
    have hentry : Cobordism.khovanovEntry
        (Cobordism.ofIso (TangleDiagram.relabelStateIso π e r h.1 h.2.1 s)) S
        (W.map (TangleDiagram.relabelStateIso π e r h.1 h.2.1 s).loop.toEmbedding) =
          if S = W then 1 else 0 := by
      have := Cobordism.khovanovEntry_transport (Smoothing.Iso.refl (X.smoothing s))
        (TangleDiagram.relabelStateIso π e r h.1 h.2.1 s) (Cobordism.id (X.smoothing s)) S W
      rw [Cobordism.khovanovEntry_id] at this
      refine Eq.trans (congrArg (fun V => Cobordism.khovanovEntry _ V _) ?_) this
      ext l
      simp [Smoothing.Iso.refl]
    rw [relabelEntry_cubeReindex e r π h.1 h.2.1, Cob3l.khovanovCoeff_zsmul]
    erw [Cob3l.khovanovCoeff_homMk]
    erw [hentry]
    by_cases hSW : S = W
    · subst hSW
      rw [if_pos rfl, if_pos rfl, mul_one]
    · rw [if_neg hSW]
      refine (mul_zero _).trans ?_
      split_ifs with hh
      · exact absurd (Finset.map_injective _ (eq_of_heq (Sigma.mk.inj hh).2)).symm hSW
      · rfl
  · rw [relabelEntry_eq_zero e r π hs, Cob3l.khovanovCoeff_zero,
      if_neg fun hh => hs (congrArg Sigma.fst hh)]

/-- **A relabelling takes a basis vector to a signed basis vector.** -/
theorem mapOver_relabel_stateBasis (soX : LinearOrder X.State) (soX' : LinearOrder X'.State)
    {e : Fin X.numCrossings ≃ Fin X'.numCrossings} {r : Fin X.numCrossings → Fin 4}
    {π : Fin X.arcs.loops ≃ Fin X'.arcs.loops} (h : X.IsRelabelling X' e r π) (p : ℤ)
    (a : X.EnhancedLayer p) :
    ((mapOver R soX soX' (bracketMap X X' soX soX' (relabelEntry e r π)
        (isChainMap_relabelEntry e r π h.1 h.2.1))).f p).hom (stateBasis R soX p a) =
      (cubeInvSign inferInstance (LinearOrder.lift' e e.injective) a.1.1 : R) •
        stateBasis R soX' p ⟨⟨cubeReindex e a.1.1, by
          rw [cubeHeight_cubeReindex, a.1.2, h.numNegative_eq.1]⟩,
          a.2.map (TangleDiagram.relabelStateIso π e r h.1 h.2.1 a.1.1).loop.toEmbedding⟩ := by
  classical
  obtain ⟨⟨s, hs⟩, S⟩ := a
  refine (stateBasis R soX' p).repr.injective (Finsupp.ext fun z => ?_)
  obtain ⟨⟨s', hs'⟩, S'⟩ := z
  rw [repr_bracketMap_stateBasis, map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
    Finsupp.single_apply, khovanovCoeff_relabelEntry h]
  by_cases hz : (⟨s', S'⟩ : Σ w : X'.State, Finset (X'.smoothing w).Loop) =
      ⟨cubeReindex e s, S.map (TangleDiagram.relabelStateIso π e r h.1 h.2.1 s).loop.toEmbedding⟩
  · rw [if_pos hz, if_pos ?_, smul_eq_mul, mul_one]
    obtain ⟨rfl, hS⟩ := Sigma.mk.inj hz
    cases eq_of_heq hS
    rfl
  · rw [if_neg hz, if_neg fun hh => hz
      (congrArg (fun z : X'.EnhancedLayer p =>
        (⟨z.1.1, z.2⟩ : Σ w : X'.State, Finset (X'.smoothing w).Loop)) hh.symm),
      smul_zero, Int.cast_zero]

namespace Union

variable (u : Union X Y Z) (v : Union X' Y' Z')
  (soX : LinearOrder X.State) (soY : LinearOrder Y.State) (soZ : LinearOrder Z.State)
  (soX' : LinearOrder X'.State) (soY' : LinearOrder Y'.State) (soZ' : LinearOrder Z'.State)

/-- **Chain maps with multiplicative matrices carry one pairing to a multiple of the other.**
The entries between the second parts vanish between states of different degrees. -/
theorem pairing_natural
    {f : ∀ (a : X.State) (b : X'.State), Cob3l.of (X.smoothing a) ⟶ Cob3l.of (X'.smoothing b)}
    (hf : IsChainMap X X' f)
    {g : ∀ (a : Y.State) (b : Y'.State), Cob3l.of (Y.smoothing a) ⟶ Cob3l.of (Y'.smoothing b)}
    (hg : IsChainMap Y Y' g)
    {k : ∀ (a : Z.State) (b : Z'.State), Cob3l.of (Z.smoothing a) ⟶ Cob3l.of (Z'.smoothing b)}
    (hk : IsChainMap Z Z' k) (c : ℤ)
    (hdeg : ∀ t t', (cubeHeight t : ℤ) - Y.numNegative ≠ (cubeHeight t' : ℤ) - Y'.numNegative →
      g t t' = 0)
    (hcoeff : ∀ s t s' t', ((cubeHeight s : ℤ) - X.numNegative) +
          ((cubeHeight t : ℤ) - Y.numNegative) =
        ((cubeHeight s' : ℤ) - X'.numNegative) + ((cubeHeight t' : ℤ) - Y'.numNegative) →
      ∀ S T S' T', u.productSign s t *
          Cob3l.khovanovCoeff (k (u.state s t) (v.state s' t')) (u.loops S T) (v.loops S' T') =
        c * v.productSign s' t' *
          (Cob3l.khovanovCoeff (f s s') S S' * Cob3l.khovanovCoeff (g t t') T T'))
    (p q n : ℤ) (h : p + q = n) (x : (X.chainsOver R soX).X p) (y : (Y.chainsOver R soY).X q) :
    ((mapOver R soZ soZ' (bracketMap Z Z' soZ soZ' k hk)).f n).hom
        (u.pairing R soX soY soZ p q n h x y) =
      (c : R) • v.pairing R soX' soY' soZ' p q n h
        (((mapOver R soX soX' (bracketMap X X' soX soX' f hf)).f p).hom x)
        (((mapOver R soY soY' (bracketMap Y Y' soY soY' g hg)).f q).hom y) := by
  refine CochainComplex.IsPairing.natural_of_basis (stateBasis R soX p) (stateBasis R soY q)
    (fun a b => (stateBasis R soZ' n).repr.injective (Finsupp.ext fun z => ?_)) x y
  obtain ⟨⟨s, hs⟩, S⟩ := a
  obtain ⟨⟨t, ht⟩, T⟩ := b
  obtain ⟨⟨⟨⟨p', q'⟩, h'⟩, ⟨⟨s', hs'⟩, S'⟩, ⟨⟨t', ht'⟩, T'⟩⟩, rfl⟩ :=
    (v.bijective_pairIndex n).2 z
  simp only at h' hs' ht' ⊢
  rw [pairing_stateBasis, map_smul, map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply,
    smul_eq_mul, smul_eq_mul]
  refine (congrArg (_ * ·) (repr_bracketMap_stateBasis R soZ soZ' k hk n
    (u.pairIndex p q n h ⟨⟨s, hs⟩, S⟩ ⟨⟨t, ht⟩, T⟩).1 (u.loops S T)
    (v.pairIndex p' q' n h' ⟨⟨s', hs'⟩, S'⟩ ⟨⟨t', ht'⟩, T'⟩).1 (v.loops S' T'))).trans ?_
  rw [← Int.cast_mul]
  refine (congrArg (Int.cast : ℤ → R) (hcoeff s t s' t' (by omega) S T S' T')).trans ?_
  by_cases hp : p = p'
  · subst hp
    obtain rfl : q' = q := by omega
    erw [v.repr_pairing R soX' soY' soZ' p q' n h' _ _ ⟨⟨s', hs'⟩, S'⟩ ⟨⟨t', ht'⟩, T'⟩]
    rw [repr_bracketMap_stateBasis, repr_bracketMap_stateBasis]
    push_cast
    ring
  · rw [v.repr_pairing_of_ne R soX' soY' soZ' p q n _ p' q' h' hp, mul_zero,
      hdeg t t' (by omega), Cob3l.khovanovCoeff_zero]
    simp

variable {u}

/-- **A map beside a still part**: the entries of the union are those of the first part beside
the identity, with the sign of an interaction and the signs of the states. -/
theorem pairing_natural_still (w : Union X' Y Z')
    {f : ∀ (a : X.State) (b : X'.State), Cob3l.of (X.smoothing a) ⟶ Cob3l.of (X'.smoothing b)}
    (hf : IsChainMap X X' f)
    {k : ∀ (a : Z.State) (b : Z'.State), Cob3l.of (Z.smoothing a) ⟶ Cob3l.of (Z'.smoothing b)}
    (hk : IsChainMap Z Z' k)
    (hne : ∀ s t s' t', t ≠ t' → ∀ S T S' T',
      Cob3l.khovanovCoeff (k (u.state s t) (w.state s' t')) (u.loops S T) (w.loops S' T') = 0)
    (heq : ∀ s t s' S T S' T',
      Cob3l.khovanovCoeff (k (u.state s t) (w.state s' t)) (u.loops S T) (w.loops S' T') =
        (-1) ^ ((X.numNegative + X'.numNegative) * cubeHeight t) * u.stateSign s t *
          w.stateSign s' t * Cob3l.khovanovCoeff (f s s') S S' * if T = T' then 1 else 0)
    (p q n : ℤ) (h : p + q = n) (x : (X.chainsOver R soX).X p) (y : (Y.chainsOver R soY).X q) :
    ((mapOver R soZ soZ' (bracketMap Z Z' soZ soZ' k hk)).f n).hom
        (u.pairing R soX soY soZ p q n h x y) =
      (((-1) ^ ((X.numNegative + X'.numNegative) * Y.numNegative) * u.orientedSign *
          w.orientedSign : ℤ) : R) • w.pairing R soX' soY soZ' p q n h
        (((mapOver R soX soX' (bracketMap X X' soX soX' f hf)).f p).hom x) y := by
  have hid : ((mapOver R soY soY (bracketMap Y Y soY soY
      (cubeDelta fun v => Cob3l.of (Y.smoothing v)) (isChainMap_cubeDelta_self Y))).f q).hom y =
      y := by
    rw [bracketMap_cubeDelta]
    simp [mapOver]
    rfl
  refine (u.pairing_natural R w soX soY soZ soX' soY soZ' hf (isChainMap_cubeDelta_self Y) hk _
    (fun t t' ht => cubeDelta_of_ne _ fun e => ht (e ▸ rfl))
    (fun s t s' t' _ S T S' T' => ?_) p q n h x y).trans
      (congrArg (fun z => _ • w.pairing R soX' soY soZ' p q n h _ z) hid)
  by_cases ht : t = t'
  · subst ht
    rw [heq, cubeDelta_self, Cob3l.khovanovCoeff_id]
    linear_combination (Cob3l.khovanovCoeff (f s s') S S' * if T = T' then 1 else 0) *
      (u.productSign_mul_stillSign w s s' t)
  · rw [hne s t s' t' ht, cubeDelta_of_ne _ ht, Cob3l.khovanovCoeff_zero]
    ring

variable (u)

/-- **Exchanging the parts** multiplies the pairing by the Koszul sign. -/
theorem pairing_swap (p q n : ℤ) (h : p + q = n) (h' : q + p = n)
    (x : (X.chainsOver R soX).X p) (y : (Y.chainsOver R soY).X q) :
    u.pairing R soX soY soZ p q n h x y =
      ((p * q).negOnePow : R) • u.swap.pairing R soY soX soZ q p n h' y x := by
  refine LinearMap.congr_fun (LinearMap.congr_fun (show u.pairing R soX soY soZ p q n h =
    ((p * q).negOnePow : R) • (u.swap.pairing R soY soX soZ q p n h').flip from
      (stateBasis R soX p).ext fun a => (stateBasis R soY q).ext fun b => ?_) x) y
  obtain ⟨⟨s, hs⟩, S⟩ := a
  obtain ⟨⟨t, ht⟩, T⟩ := b
  rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.flip_apply, pairing_stateBasis,
    pairing_stateBasis, smul_smul]
  refine congrArg₂ (fun c e => c • e) ?_ (stateBasis_congr R soZ n (u.swap_loops S T).symm)
  rw [u.swap_productSign s t p q hs ht, Int.cast_mul]

/-- **The pairing is associative.** -/
theorem pairing_assoc {U V W : OrientedTangleDiagram []} (v : Union U W Z) (u₀ : Union X Y U)
    (u' : Union Y W V) (soU : LinearOrder U.State) (soW : LinearOrder W.State)
    (soV : LinearOrder V.State) (p q t pq qt n : ℤ) (h₁ : p + q = pq) (h₂ : pq + t = n)
    (h₃ : q + t = qt) (h₄ : p + qt = n) (x : (X.chainsOver R soX).X p)
    (y : (Y.chainsOver R soY).X q) (z : (W.chainsOver R soW).X t) :
    v.pairing R soU soW soZ pq t n h₂ (u₀.pairing R soX soY soU p q pq h₁ x y) z =
      (assoc v u₀ u').pairing R soX soV soZ p qt n h₄ x
        (u'.pairing R soY soW soV q t qt h₃ y z) := by
  have hb : ∀ a b c,
      v.pairing R soU soW soZ pq t n h₂ (u₀.pairing R soX soY soU p q pq h₁
          (stateBasis R soX p a) (stateBasis R soY q b)) (stateBasis R soW t c) =
        (assoc v u₀ u').pairing R soX soV soZ p qt n h₄ (stateBasis R soX p a)
          (u'.pairing R soY soW soV q t qt h₃ (stateBasis R soY q b)
            (stateBasis R soW t c)) := fun a b c => by
    rw [pairing_stateBasis, pairing_stateBasis, map_smul, LinearMap.smul_apply, map_smul,
      pairing_stateBasis, pairing_stateBasis, smul_smul, smul_smul]
    refine congrArg₂ (fun c e => c • e) ?_
      (stateBasis_congr R soZ n (assoc_loops v u₀ u' a.2 b.2 c.2).symm)
    rw [← Int.cast_mul, ← Int.cast_mul]
    exact congrArg Int.cast (assoc_productSign v u₀ u' a.1.1 b.1.1 c.1.1)
  have hx : ∀ b c, (((v.pairing R soU soW soZ pq t n h₂).comp
      ((u₀.pairing R soX soY soU p q pq h₁).flip b)).flip c) =
      ((assoc v u₀ u').pairing R soX soV soZ p qt n h₄).flip
        (u'.pairing R soY soW soV q t qt h₃ b c) := fun b c => by
    refine (stateBasis R soX p).ext fun a => ?_
    exact LinearMap.congr_fun (LinearMap.congr_fun (show
      ((v.pairing R soU soW soZ pq t n h₂).comp (u₀.pairing R soX soY soU p q pq h₁
        (stateBasis R soX p a))) =
      (u'.pairing R soY soW soV q t qt h₃).compr₂
        ((assoc v u₀ u').pairing R soX soV soZ p qt n h₄ (stateBasis R soX p a)) from
        (stateBasis R soY q).ext fun b => (stateBasis R soW t).ext fun c => hb a b c) b) c
  exact LinearMap.congr_fun (hx y z) x

/-- **An empty first part is a unit**: the product with the class of its state is the relabelling,
up to the sign of the records. -/
theorem pairing_of_empty (hn : X.numCrossings = 0) (hl : X.arcs.loops = 0)
    (a : X.EnhancedLayer 0) (q : ℤ) (h : 0 + q = q)
    (y : (Y.chainsOver R soY).X q) :
    u.pairing R soX soY soZ 0 q q h (stateBasis R soX 0 a) y =
      (u.orientedSign : R) • ((mapOver R soY soZ (bracketMap Y Z soY soZ
        (relabelEntry (u.crossingOfEmpty hn) (fun _ => 0) (u.loopOfEmpty hl))
        (isChainMap_relabelEntry _ _ _ (u.isRelabelling_of_empty hn hl).1
          (u.isRelabelling_of_empty hn hl).2.1))).f q).hom y := by
  refine LinearMap.congr_fun (show u.pairing R soX soY soZ 0 q q h (stateBasis R soX 0 a) =
    (u.orientedSign : R) • ((mapOver R soY soZ (bracketMap Y Z soY soZ _ _)).f q).hom from
      (stateBasis R soY q).ext fun b => ?_) y
  obtain ⟨⟨s, hs⟩, S⟩ := a
  obtain ⟨⟨t, ht⟩, T⟩ := b
  have : IsEmpty (X.smoothing s).Loop := isEmpty_loop_of_empty hn hl s
  obtain rfl : S = ∅ := Finset.eq_empty_of_isEmpty S
  rw [pairing_stateBasis, LinearMap.smul_apply,
    mapOver_relabel_stateBasis R soY soZ (u.isRelabelling_of_empty hn hl), smul_smul]
  refine congrArg₂ (fun c e => c • e) ?_
    (stateBasis_congr R soZ q (u.loops_of_empty hn hl s T).symm)
  have hX : X.numNegative = 0 :=
    Nat.eq_zero_of_le_zero ((Finset.card_le_univ _).trans (by simp [hn]))
  rw [← Int.cast_mul, u.reorderSign_of_empty hn s t]
  refine congrArg Int.cast ?_
  show (((X.numNegative : ℤ) * ((cubeHeight t : ℤ) - Y.numNegative)).negOnePow : ℤ) *
      u.stateSign s t * u.orientedSign = u.orientedSign * u.stateSign s t
  rw [show ((X.numNegative : ℤ)) = 0 by exact_mod_cast hX, zero_mul, Int.negOnePow_zero,
    Units.val_one, one_mul, mul_comm]

/-- The degrees of the enhanced states add. -/
theorem stateDegree_loops (s : X.State) (t : Y.State) (S : Finset (X.smoothing s).Loop)
    (T : Finset (Y.smoothing t).Loop) :
    (Z.smoothing (u.state s t)).stateDegree (u.loops S T) =
      (X.smoothing s).stateDegree S + (Y.smoothing t).stateDegree T := by
  simp only [Smoothing.stateDegree, u.card_loops, u.card_loop]
  push_cast
  ring

/-- **Degrees add** under the pairing. -/
theorem pairing_mem_homogeneousChainsOver (p q n : ℤ) (h : p + q = n) (i j : ℤ)
    (x : (X.chainsOver R soX).X p)
    (hx : x ∈ homogeneousChainsOver R ((toKob 0).obj (khovanovBracket X Fin.instLinearOrder soX)) p i)
    (y : (Y.chainsOver R soY).X q)
    (hy : y ∈ homogeneousChainsOver R
      ((toKob 0).obj (khovanovBracket Y Fin.instLinearOrder soY)) q j) :
    u.pairing R soX soY soZ p q n h x y ∈ homogeneousChainsOver R
      ((toKob 0).obj (khovanovBracket Z Fin.instLinearOrder soZ)) n (i + j) := by
  rw [homogeneousChainsOver_eq_span] at hx hy
  have hmap := Submodule.apply_mem_map₂ (u.pairing R soX soY soZ p q n h) hx hy
  rw [Submodule.map₂_span_span] at hmap
  refine Submodule.span_le.2 ?_ hmap
  rintro _ ⟨_, ⟨⟨s, S⟩, hS, rfl⟩, _, ⟨⟨t, T⟩, hT, rfl⟩, rfl⟩
  simp only [SetLike.mem_coe, pairing_stateBasis]
  refine Submodule.smul_mem _ _ ?_
  have hd := u.stateDegree_loops s.1 t.1 S T
  rw [show (X.smoothing s.1).stateDegree S = i from hS,
    show (Y.smoothing t.1).stateDegree T = j from hT] at hd
  exact hd ▸ stateBasis_mem_homogeneousChainsOver R soZ n
    (u.pairIndex p q n h ⟨s, S⟩ ⟨t, T⟩).1 (u.loops S T)

end Union

end OrientedTangleDiagram

end BarNatan
