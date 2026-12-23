import Canon.Lemmas.Jacobi.UnionAt
import Canon.Other.Proofs.Lemmas.FiniteType.Legged.PartialPairing

/-!
# Fusing legs and pairing some of the legs

Pairing with some of the legs of a legged graph whose other legs stay commutes with putting two of
the staying legs on a new vertex. Putting two of the paired legs on a new vertex is adjoint to
attaching a leg to the other factor.

## Main results

* `SkeinStructure.NullType.joinLegs_relGraph_fuse_inr`,
  `SkeinStructure.NullType.joinLegs_relGraph_fuse_inl`: fusing and pairing on graphs.
* `SkeinStructure.NullType.partialPairCls_fuseLegsCls`,
  `SkeinStructure.NullType.fuseLegsCls_partialPairCls`: the same on classes.
-/

noncomputable section

namespace SkeinStructure.NullType

open Canon.FiniteType Canon.FiniteType.LeggedGraph
open Jacobi.TangleDiagram (subtypeSumLeft subtypeSumRight)

section Components

variable {V V' J J' L L' : Type} [Fintype V] [Fintype J] [Fintype L] [Fintype V'] [Fintype J']
  [Fintype L'] {G : LeggedGraph V (J ⊕ L)} {G' : LeggedGraph V' (J' ⊕ L')} {σ : Equiv.Perm J}
  {σ' : Equiv.Perm J'}

/-- A bijection of the paths that matches the free ports identifies the results of joining, circles
included. -/
theorem joinLegs_eq_of_components (hσ : Function.Involutive σ) (hne : ∀ j, σ j ≠ j)
    (hσ' : Function.Involutive σ') (hne' : ∀ j, σ' j ≠ j)
    (g : LeggedPort V L ≃ LeggedPort V' L')
    (E : ArcComponent G.mate (legGluing σ) ≃ ArcComponent G'.mate (legGluing σ'))
    (hE : ∀ p, E (Quot.mk _ (freePort p)) = Quot.mk _ (freePort (g p))) :
    joinLegs G' σ' hσ' hne' = (joinLegs G σ hσ hne).map g ∧
      numJoinCircles G' σ' = numJoinCircles G σ := by
  refine ⟨eq_of_mate fun p => ?_, (Nat.card_congr (E.subtypeEquiv fun x => ?_)).symm⟩
  · obtain ⟨p, rfl⟩ := g.surjective p
    rw [map_mate]
    refine joinLegs_mate_eq _ _ _ _ ?_ (g.injective.ne ((joinLegs G σ hσ hne).mate_ne p))
    rw [← hE, ← hE, mk_joinLegs_mate]
  · constructor <;> intro hx y hy hfix
    · obtain ⟨q, hq⟩ := (freePorts σ' hne').surjective ⟨y, hfix⟩
      obtain ⟨p, rfl⟩ := g.surjective q
      rw [← show (freePort (g p) : LeggedPort V' (J' ⊕ L')) = y from congrArg Subtype.val hq,
        ← hE] at hy
      exact hx _ (E.injective hy) (legGluing_freePort σ p)
    · obtain ⟨p, hp⟩ := (freePorts σ hne).surjective ⟨y, hfix⟩
      rw [← show (freePort p : LeggedPort V (J ⊕ L)) = y from congrArg Subtype.val hp] at hy
      exact hx _ ((hE p).symm.trans (congrArg E hy)) (legGluing_freePort σ' (g p))

end Components

section Graphs

variable {V W A B C L M : Type}

/-- The graph whose joining is the pairing on the legs `A`. -/
def relGraph (P : LeggedGraph W A) (G : LeggedGraph V (A ⊕ L)) :
    LeggedGraph (W ⊕ V) ((A ⊕ A) ⊕ L) :=
  (P.union G).mapLegs (Equiv.sumAssoc A A L).symm

/-- The ports of the two factors among those of the pairing. -/
def relPorts : LeggedPort W A ⊕ LeggedPort V (A ⊕ L) ≃ LeggedPort (W ⊕ V) ((A ⊕ A) ⊕ L) :=
  unionPorts.trans ((Equiv.refl _).sumCongr (Equiv.sumAssoc A A L).symm)

/-- The edges of the two factors in the pairing. -/
theorem relGraph_mate (P : LeggedGraph W A) (G : LeggedGraph V (A ⊕ L))
    (x : LeggedPort W A ⊕ LeggedPort V (A ⊕ L)) :
    (relGraph P G).mate (relPorts x) = relPorts (x.map P.mate G.mate) := by
  refine (map_mate _ _ _).trans (congrArg ((Equiv.refl _).sumCongr _) ?_)
  rcases x with x | x
  exacts [union_mate_inl P G x, union_mate_inr P G x]

variable [DecidableEq L] {a b : L}

/-- The ports of a graph and of a further edge as those of the graph with two legs on a new
vertex, its legs renamed. -/
def fusedPorts (h : a ≠ b) (e : {l : L // l ≠ a} ≃ M) :
    LeggedPort V L ⊕ Fin 2 ≃ LeggedPort (V ⊕ Fin 1) M :=
  ((Equiv.sumAssoc _ _ _).trans (joinPorts h)).trans ((Equiv.refl _).sumCongr e)

/-- The edges after fusing, on these ports. -/
theorem fuseLegs_mapLegs_mate (G : LeggedGraph V L) (h : a ≠ b) (e : {l : L // l ≠ a} ≃ M)
    (x : LeggedPort V L ⊕ Fin 2) :
    ((G.fuseLegs h).mapLegs e).mate (fusedPorts h e x) =
      fusedPorts h e (x.map G.mate Fin.rev) := by
  have hk : ∀ q : LeggedPort V L, Equiv.sumAssoc _ _ (Fin 2) (.inl q) = keptPort q := by
    rintro (q | q) <;> rfl
  simp only [fusedPorts, Equiv.trans_apply, mapLegs, fuseLegs, map_mate]
  rcases x with q | k
  · rw [Sum.map_inl, hk, hk, addEdge_mate_kept]
  · exact congrArg _ (congrArg _ (addEdge_mate_new G k))

end Graphs

variable {A B V W : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

variable [Fintype V] [Fintype W]

/-- Pairing commutes with a new vertex on two staying legs, circles included. -/
theorem joinLegs_relGraph_fuse_inr (P : LeggedGraph W A) (G : LeggedGraph V (A ⊕ B)) {a b : B}
    (h : a ≠ b) :
    joinLegs (relGraph P ((G.fuseLegs (Sum.inr_injective.ne h)).mapLegs (subtypeSumRight _ a)))
        (Equiv.sumComm A A) sumComm_involutive sumComm_ne =
      ((joinLegs (relGraph P G) (Equiv.sumComm A A) sumComm_involutive sumComm_ne).fuseLegs
        h).mapVertices (Equiv.sumAssoc W V (Fin 1)) ∧
    numJoinCircles
        (relGraph P ((G.fuseLegs (Sum.inr_injective.ne h)).mapLegs (subtypeSumRight _ a)))
        (Equiv.sumComm A A) = numJoinCircles (relGraph P G) (Equiv.sumComm A A) := by
  classical
  set K := relGraph P G
  set K' := relGraph P ((G.fuseLegs (Sum.inr_injective.ne h)).mapLegs (subtypeSumRight _ a))
  set ψ := fusedPorts (V := V) (Sum.inr_injective.ne h : (Sum.inr a : A ⊕ B) ≠ Sum.inr b)
    (subtypeSumRight _ a)
  set φ : LeggedPort (W ⊕ V) ((A ⊕ A) ⊕ B) ⊕ Fin 2 ≃
      LeggedPort (W ⊕ (V ⊕ Fin 1)) ((A ⊕ A) ⊕ {l : B // l ≠ a}) :=
    (relPorts.symm.sumCongr (Equiv.refl _)).trans
      ((Equiv.sumAssoc _ _ _).trans (((Equiv.refl _).sumCongr ψ).trans relPorts))
  have hψ := fuseLegs_mapLegs_mate G
    (Sum.inr_injective.ne h : (Sum.inr a : A ⊕ B) ≠ Sum.inr b) (subtypeSumRight _ a)
  have hm : ∀ x, φ (K.mate.sumCongr Fin.revPerm x) = K'.mate (φ x) := by
    rintro (x | k)
    · obtain ⟨q | q, rfl⟩ := relPorts.surjective x
      · simp [φ, K, K', relGraph_mate]
      · simp [φ, K, K', relGraph_mate, ψ, hψ]
    · simp [φ, K', relGraph_mate, ψ, hψ]
  have hg : ∀ x, φ ((legGluing (Equiv.sumComm A A)).sumCongr (Equiv.refl _) x) =
      legGluing (Equiv.sumComm A A) (φ x) := by
    rintro ((⟨v | v, i⟩ | (l | l) | y) | k)
    · rfl
    · rfl
    · simp [φ, ψ, relPorts, unionPorts, fusedPorts, joinPorts, subtypeSumRight, legGluing]
    · simp [φ, ψ, relPorts, unionPorts, fusedPorts, joinPorts, subtypeSumRight, legGluing]
    · by_cases ha : y = a
      · simp [φ, ψ, relPorts, unionPorts, fusedPorts, joinPorts, legGluing, ha]
      · by_cases hb : y = b <;>
          simp [φ, ψ, relPorts, unionPorts, fusedPorts, joinPorts, subtypeSumRight, legGluing, ha,
            hb, h.symm]
    · fin_cases k <;>
        simp [φ, ψ, relPorts, unionPorts, fusedPorts, joinPorts, subtypeSumRight, legGluing]
  refine ⟨eq_of_mate fun p => ?_, (numCircles_congr φ hm hg).symm.trans (numCircles_sum _ _ _)⟩
  set μ := ((Equiv.sumAssoc W V (Fin 1)).prodCongr (Equiv.refl (Fin 3))).sumCongr
    (Equiv.refl {l : B // l ≠ a})
  obtain ⟨p, rfl⟩ := μ.surjective p
  obtain ⟨y, rfl⟩ := (joinPorts h).surjective p
  rw [mapVertices, rewire, map_mate, fuseLegs, map_mate]
  obtain ⟨q | k, rfl⟩ := (Equiv.sumAssoc ((W ⊕ V) × Fin 3) B (Fin 2)).surjective y
  · have hfree : ∀ q, freePort (μ (joinPorts h (keptPort q))) = φ (.inl (freePort q)) := by
      rintro (⟨v | v, i⟩ | y)
      · rfl
      · rfl
      · by_cases ha : y = a
        · simp [μ, φ, ψ, relPorts, unionPorts, fusedPorts, joinPorts, keptPort, ha]
        · by_cases hb : y = b <;>
            simp [μ, φ, ψ, relPorts, unionPorts, fusedPorts, joinPorts, keptPort, subtypeSumRight,
              ha, hb, h.symm]
    rw [show Equiv.sumAssoc ((W ⊕ V) × Fin 3) B (Fin 2) (.inl q) = keptPort q by
      rcases q with q | q <;> rfl, addEdge_mate_kept]
    refine joinLegs_mate_eq _ _ _ _ ?_
      ((μ.injective.comp (joinPorts h).injective).ne ?_)
    · rw [hfree, hfree]
      exact congrArg (Quot.map (fun x => φ (.inl x)) fun x y hxy => by
        rcases hxy with rfl | rfl
        · exact Or.inl (hm (.inl x))
        · exact Or.inr (hg (.inl x))) (mk_joinLegs_mate K _ _ _ q)
    · rw [← addEdge_mate_kept]
      exact LeggedGraph.mate_ne _ _
  · have hfree : ∀ k, freePort (μ (joinPorts h (.inr (.inr k)))) = φ (.inr k) := by
      intro k
      fin_cases k <;>
        simp [μ, φ, ψ, relPorts, unionPorts, fusedPorts, joinPorts, subtypeSumRight]
    rw [show Equiv.sumAssoc ((W ⊕ V) × Fin 3) B (Fin 2) (.inr k) = .inr (.inr k) from rfl,
      addEdge_mate_new]
    refine joinLegs_mate_of_mate _ _ _ _ ?_
    rw [hfree, hfree]
    exact (hm (.inr k)).symm

variable [DecidableEq W]

/-- Pairing with a new vertex on two paired legs is pairing with a leg attached, circles
included. -/
theorem joinLegs_relGraph_fuse_inl {a b : A} (h : a ≠ b) (P : LeggedGraph W {l : A // l ≠ a})
    (G : LeggedGraph V (A ⊕ B)) :
    joinLegs (relGraph ((attach P (.inr ⟨b, h.symm⟩)).mapLegs (addBack a)) G)
        (Equiv.sumComm A A) sumComm_involutive sumComm_ne =
      (joinLegs (relGraph P ((G.fuseLegs (Sum.inl_injective.ne h)).mapLegs (subtypeSumLeft _ a)))
        (Equiv.sumComm _ _) sumComm_involutive sumComm_ne).mapVertices
        (((Equiv.refl W).sumCongr (Equiv.sumComm V (Fin 1))).trans
          (Equiv.sumAssoc W (Fin 1) V).symm) ∧
    numJoinCircles (relGraph ((attach P (.inr ⟨b, h.symm⟩)).mapLegs (addBack a)) G)
        (Equiv.sumComm A A) =
      numJoinCircles
          (relGraph P ((G.fuseLegs (Sum.inl_injective.ne h)).mapLegs (subtypeSumLeft _ a)))
        (Equiv.sumComm _ _) := by
  classical
  set hb : {l : A // l ≠ a} := ⟨b, h.symm⟩
  set P' := (attach P (.inr hb)).mapLegs (addBack a)
  set ψ := fusedPorts (V := V) (Sum.inl_injective.ne h : (Sum.inl a : A ⊕ B) ≠ Sum.inl b)
    (subtypeSumLeft _ a)
  set Q := (G.fuseLegs (Sum.inl_injective.ne h)).mapLegs (subtypeSumLeft _ a)
  set K₁ := relGraph P Q
  set K₂ := relGraph P' G
  -- the paths through the ports of the factors
  let s₁ : LeggedPort W {l : A // l ≠ a} →
      ArcComponent K₁.mate (legGluing (Equiv.sumComm _ _)) :=
    fun q => Quot.mk _ (relPorts (.inl q))
  let t₁ : LeggedPort V (A ⊕ B) ⊕ Fin 2 →
      ArcComponent K₁.mate (legGluing (Equiv.sumComm _ _)) :=
    fun x => Quot.mk _ (relPorts (.inr (ψ x)))
  let s₂ : LeggedPort (W ⊕ Fin 1) A → ArcComponent K₂.mate (legGluing (Equiv.sumComm A A)) :=
    fun q => Quot.mk _ (relPorts (.inl q))
  let t₂ : LeggedPort V (A ⊕ B) → ArcComponent K₂.mate (legGluing (Equiv.sumComm A A)) :=
    fun x => Quot.mk _ (relPorts (.inr x))
  have s₁m : ∀ q, s₁ (P.mate q) = s₁ q := fun q =>
    (congrArg _ (relGraph_mate P Q (.inl q)).symm).trans (mk_arc _)
  have t₁m : ∀ x, t₁ (x.map G.mate Fin.rev) = t₁ x := fun x =>
    (congrArg _ ((relGraph_mate P Q (.inr (ψ x))).trans
      (congrArg (fun y => relPorts (.inr y)) (fuseLegs_mapLegs_mate G _ _ x))).symm).trans
      (mk_arc _)
  have s₂m : ∀ q, s₂ (P'.mate q) = s₂ q := fun q =>
    (congrArg _ (relGraph_mate P' G (.inl q)).symm).trans (mk_arc _)
  have t₂m : ∀ x, t₂ (G.mate x) = t₂ x := fun x =>
    (congrArg _ (relGraph_mate P' G (.inr x)).symm).trans (mk_arc _)
  have g₂ : ∀ l, s₂ (.inr l) = t₂ (.inr (.inl l)) := fun l => (mk_glue _).symm
  have ψl : ∀ l : {l : A // l ≠ a}, l ≠ hb →
      ψ (.inl (.inr (.inl l.1))) = .inr (.inl l) := by
    intro l hl
    have : l.1 ≠ b := fun e => hl (Subtype.ext e)
    simp [ψ, fusedPorts, joinPorts, subtypeSumLeft, l.2, this]
  have ψb : ψ (.inr 1) = .inr (.inl hb) := by simp [ψ, fusedPorts, joinPorts, subtypeSumLeft, hb]
  have ψ0 : ψ (.inr 0) = .inl (.inr 0, 0) := by simp [ψ, fusedPorts, joinPorts]
  have ψ1 : ψ (.inl (.inr (.inl b))) = .inl (.inr 0, 1) := by
    simp [ψ, fusedPorts, joinPorts, h.symm]
  have ψ2 : ψ (.inl (.inr (.inl a))) = .inl (.inr 0, 2) := by simp [ψ, fusedPorts, joinPorts]
  have ψv : ∀ x, ψ (.inl (.inl x)) = .inl (.inl x.1, x.2) := fun _ => rfl
  have ψy : ∀ y, ψ (.inl (.inr (.inr y))) = .inr (.inr y) := by
    intro y
    simp [ψ, fusedPorts, joinPorts, subtypeSumLeft]
  have g₁ : ∀ l : {l : A // l ≠ a}, l ≠ hb → s₁ (.inr l) = t₁ (.inl (.inr (.inl l.1))) := by
    intro l hl
    refine (mk_glue _).symm.trans ?_
    simp only [t₁, ψl l hl]
    rfl
  have g₁b : s₁ (.inr hb) = t₁ (.inr 1) := by
    refine (mk_glue _).symm.trans ?_
    simp only [t₁, ψb]
    rfl
  have e₁ : t₁ (.inr 1) = t₁ (.inr 0) := by simpa using t₁m (.inr 0)
  -- the ends of the attached graph
  let new : Fin 3 → LeggedPort (W ⊕ Fin 1) A := fun i => .inl (.inr 0, i)
  let old : LeggedPort W {l : A // l ≠ a} → LeggedPort (W ⊕ Fin 1) A :=
    Sum.map (fun x => (.inl x.1, x.2)) Subtype.val
  have hold : ∀ q, (Equiv.refl _).sumCongr (addBack a) (oldEnd q) = old q := by
    rintro (q | q) <;> rfl
  obtain ⟨n0, n1, n2, n3⟩ := attach_mate_newEnd P hb
  have hP' : ∀ x, P'.mate ((Equiv.refl _).sumCongr (addBack a) x) =
      (Equiv.refl _).sumCongr (addBack a) ((attach P (.inr hb)).mate x) := fun x => map_mate _ _ x
  have hnew : ∀ i, (Equiv.refl _).sumCongr (addBack a) (newEnd (W := W) i) = new i :=
    fun _ => rfl
  have m1 : s₂ (new 1) = s₂ (.inr b) := by
    rw [← s₂m (new 1), ← hnew, hP', n1, hold]
    rfl
  have m2 : s₂ (new 2) = s₂ (.inr a) := by
    rw [← s₂m (new 2), ← hnew, hP', n2]
    simp
  let ρ : LeggedPort W {l : A // l ≠ a} → LeggedPort (W ⊕ Fin 1) A :=
    fun q => if q = .inr hb then new 0 else old q
  have hρ : ∀ q, s₂ (ρ (P.mate q)) = s₂ (ρ q) := by
    intro q
    by_cases hq : q = .inr hb
    · subst hq
      simp only [ρ, if_pos, if_neg (P.mate_ne _)]
      rw [← s₂m (new 0), ← hnew, hP', n0, hold]
    · simp only [ρ, if_neg hq]
      conv_rhs => rw [← s₂m (old q), ← hold, hP', attach_mate_oldEnd, if_neg hq]
      split_ifs with hq'
      · rw [hnew]
      · rw [hold]
  -- from the fused pairing to the attached one
  let Fq : LeggedPort V (A ⊕ B) ⊕ Fin 2 → ArcComponent K₂.mate (legGluing (Equiv.sumComm A A)) :=
    Sum.elim t₂ fun _ => s₂ (new 0)
  let F : LeggedPort (W ⊕ (V ⊕ Fin 1)) (({l : A // l ≠ a} ⊕ {l : A // l ≠ a}) ⊕ B) →
      ArcComponent K₂.mate (legGluing (Equiv.sumComm A A)) :=
    fun x => Sum.elim (fun q => s₂ (ρ q)) (fun y => Fq (ψ.symm y)) (relPorts.symm x)
  have Fl : ∀ q, F (relPorts (.inl q)) = s₂ (ρ q) := fun q => by simp [F]
  have Fr : ∀ x, F (relPorts (.inr (ψ x))) = Fq x := fun x => by simp [F]
  have Fg : ∀ l, F (relPorts (.inl (.inr l))) = F (relPorts (.inr (.inr (.inl l)))) := by
    intro l
    rw [Fl]
    by_cases hl : l = hb
    · subst hl
      rw [← ψb, Fr]
      simp [ρ, Fq]
    · rw [← ψl l hl, Fr]
      simp only [ρ, if_neg (Sum.inr_injective.ne hl)]
      exact g₂ l.1
  have hFstep : ∀ x y, ArcStep K₁.mate (legGluing (Equiv.sumComm _ _)) x y → F x = F y := by
    rintro x y (rfl | rfl)
    · obtain ⟨q | r, rfl⟩ := relPorts.surjective x
      · rw [relGraph_mate, Sum.map_inl, Fl, Fl, hρ]
      · obtain ⟨z, rfl⟩ := ψ.surjective r
        rw [relGraph_mate, Sum.map_inr, fuseLegs_mapLegs_mate, Fr, Fr]
        rcases z with z | k
        · exact (t₂m z).symm
        · rfl
    · obtain ⟨(p | l) | (p | l | y), rfl⟩ := relPorts.surjective x
      · rfl
      · exact Fg l
      · rfl
      · exact (Fg l).symm
      · rfl
  -- and backwards
  let Bl : LeggedPort (W ⊕ Fin 1) A → ArcComponent K₁.mate (legGluing (Equiv.sumComm _ _)) :=
    Sum.elim
      (fun x => x.1.elim (fun w => s₁ (.inl (w, x.2))) fun _ =>
        ![t₁ (.inr 0), t₁ (.inl (.inr (.inl b))), t₁ (.inl (.inr (.inl a)))] x.2)
      fun l => t₁ (.inl (.inr (.inl l)))
  let Bc : LeggedPort ((W ⊕ Fin 1) ⊕ V) ((A ⊕ A) ⊕ B) →
      ArcComponent K₁.mate (legGluing (Equiv.sumComm _ _)) :=
    fun x => Sum.elim Bl (fun y => t₁ (.inl y)) (relPorts.symm x)
  have Bold : ∀ q, q ≠ .inr hb → Bl (old q) = s₁ q := by
    rintro (x | l) hq
    · rfl
    · exact (g₁ l (fun e => hq (congrArg Sum.inr e))).symm
  have Bm : ∀ q, Bl (P'.mate q) = Bl q := by
    intro q
    obtain ⟨q, rfl⟩ := ((Equiv.refl _).sumCongr (addBack a)).surjective q
    rw [hP']
    induction q using oldEnd_cases with
    | old q =>
      rw [attach_mate_oldEnd, hold]
      split_ifs with hq hq'
      · subst hq; rfl
      · rw [hnew, Bold q hq, ← s₁m q, hq', g₁b, e₁]
        rfl
      · rw [hold, Bold q hq, Bold _ hq', s₁m]
    | new i =>
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
      · rw [n0, hold, hnew, Bold _ (P.mate_ne _), s₁m, g₁b, e₁]
        rfl
      · rw [n1, hold, hnew]
        rfl
      · rw [n2, hnew]
        simp [Bl, new]
    | leg =>
      rw [n3, hnew]
      simp [Bl, new]
  have hBstep : ∀ x y, ArcStep K₂.mate (legGluing (Equiv.sumComm A A)) x y → Bc x = Bc y := by
    rintro x y (rfl | rfl)
    · obtain ⟨q | r, rfl⟩ := relPorts.surjective x
      · rw [relGraph_mate]; simp [Bc, Bm]
      · rw [relGraph_mate]
        simpa [Bc] using (t₁m (.inl r)).symm
    · obtain ⟨(p | l) | (p | l | y), rfl⟩ := relPorts.surjective x <;> rfl
  let E : ArcComponent K₁.mate (legGluing (Equiv.sumComm _ _)) ≃
      ArcComponent K₂.mate (legGluing (Equiv.sumComm A A)) :=
    { toFun := Quot.lift F hFstep
      invFun := Quot.lift Bc hBstep
      left_inv := fun x => Quot.inductionOn x fun x => by
        obtain ⟨q | r, rfl⟩ := relPorts.surjective x
        · simp only [Fl]
          by_cases hq : q = .inr hb
          · subst hq
            simp only [ρ, if_pos]
            simpa [s₂, Bc, Bl, new] using (g₁b.trans e₁).symm
          · simp only [ρ, if_neg hq]
            simpa [s₂, Bc] using Bold q hq
        · obtain ⟨z, rfl⟩ := ψ.surjective r
          simp only [Fr]
          rcases z with z | k
          · simp [Fq, t₂, Bc, t₁]
          · simp only [Fq, s₂, Bc, Bl, new, t₁, Sum.elim_inr, Equiv.symm_apply_apply]
            fin_cases k
            · rfl
            · exact e₁.symm
      right_inv := fun x => Quot.inductionOn x fun x => by
        obtain ⟨q | r, rfl⟩ := relPorts.surjective x
        · simp only [Bc, Equiv.symm_apply_apply, Sum.elim_inl]
          rcases q with ⟨w | w, i⟩ | l
          · exact Fl (.inl (w, i))
          · obtain rfl : w = 0 := Subsingleton.elim _ _
            fin_cases i
            · exact Fr (.inr 0)
            · exact ((Fr (.inl (.inr (.inl b)))).trans (g₂ b).symm).trans m1.symm
            · exact ((Fr (.inl (.inr (.inl a)))).trans (g₂ a).symm).trans m2.symm
          · exact (Fr (.inl (.inr (.inl l)))).trans (g₂ l).symm
        · simp only [Bc, Equiv.symm_apply_apply, Sum.elim_inr]
          exact Fr _ }
  refine joinLegs_eq_of_components sumComm_involutive sumComm_ne sumComm_involutive sumComm_ne
    _ E ?_
  rintro (⟨w | v | i, k⟩ | y)
  · exact Fl (.inl (w, k))
  · refine Eq.trans ?_ (Fr (.inl (.inl (v, k))))
    rw [ψv]
    rfl
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    fin_cases k
    · refine Eq.trans ?_ (Fr (.inr 0)) |>.trans rfl
      rw [ψ0]
      rfl
    · refine Eq.trans ?_ ((Fr (.inl (.inr (.inl b)))).trans ((g₂ b).symm.trans m1.symm))
      rw [ψ1]
      rfl
    · refine Eq.trans ?_ ((Fr (.inl (.inr (.inl a)))).trans ((g₂ a).symm.trans m2.symm))
      rw [ψ2]
      rfl
  · refine Eq.trans ?_ (Fr (.inl (.inr (.inr y))))
    rw [ψy]
    rfl

variable {R : Type} [CommRing R]

omit [DecidableEq W] [DecidableEq A] [DecidableEq B] in
/-- The pairing of two graphs on some of the legs. -/
theorem partialPairCls_cls (c : R) (P : LeggedGraph W A) (G : LeggedGraph V (A ⊕ B)) :
    partialPairCls c (cls R P) (cls R G) =
      joinValue c (relGraph P G) (Equiv.sumComm A A) sumComm_involutive sumComm_ne := by
  simp only [partialPairCls, LinearMap.compr₂_apply, unionCls_cls, mapLegsCls_cls, joinLegsCls_cls,
    relGraph]

omit [Fintype V] [Fintype W] [DecidableEq W] in
/-- Pairing with two paired legs on a new vertex is pairing with a leg attached. -/
theorem partialPairCls_fuseLegsCls (c : R) {a b : A} (h : a ≠ b)
    (v : LeggedSpace R {l : A // l ≠ a}) (u : LeggedSpace R (A ⊕ B)) :
    partialPairCls c v (mapLegsCls R (subtypeSumLeft _ a)
        (fuseLegsCls R (Sum.inl_injective.ne h) u)) =
      partialPairCls c (mapLegsCls R (addBack a) (attachCls R ⟨b, h.symm⟩ v)) u := by
  refine LinearMap.congr_fun₂
    (f := (partialPairCls c).compl₂
      (mapLegsCls R (subtypeSumLeft _ a) ∘ₗ fuseLegsCls R (Sum.inl_injective.ne h)))
    (g := (partialPairCls c).comp (mapLegsCls R (addBack a) ∘ₗ attachCls R ⟨b, h.symm⟩))
    (hom_ext fun m P => hom_ext fun n G => ?_) v u
  simp only [LinearMap.comp_apply, LinearMap.compl₂_apply, fuseLegsCls_cls, attachCls_cls,
    attachValue, mapLegsCls_cls, partialPairCls_cls, joinValue]
  obtain ⟨h₁, h₂⟩ := joinLegs_relGraph_fuse_inl h P G
  rw [h₁, h₂]
  exact congrArg _ (cls_mapVertices _ _).symm

omit [Fintype V] [Fintype W] [DecidableEq W] in
/-- Pairing commutes with a new vertex on two staying legs. -/
theorem fuseLegsCls_partialPairCls (c : R) {a b : B} (h : a ≠ b) (v : LeggedSpace R A)
    (u : LeggedSpace R (A ⊕ B)) :
    fuseLegsCls R h (partialPairCls c v u) =
      partialPairCls c v (mapLegsCls R (subtypeSumRight _ a)
        (fuseLegsCls R (Sum.inr_injective.ne h) u)) := by
  refine LinearMap.congr_fun₂ (f := (partialPairCls c).compr₂ (fuseLegsCls R h))
    (g := (partialPairCls c).compl₂
      (mapLegsCls R (subtypeSumRight _ a) ∘ₗ fuseLegsCls R (Sum.inr_injective.ne h)))
    (hom_ext fun m P => hom_ext fun n G => ?_) v u
  simp only [LinearMap.comp_apply, LinearMap.compl₂_apply, LinearMap.compr₂_apply, fuseLegsCls_cls,
    mapLegsCls_cls, partialPairCls_cls, joinValue, map_smul]
  obtain ⟨h₁, h₂⟩ := joinLegs_relGraph_fuse_inr P G h
  rw [h₁, h₂]
  exact congrArg _ (cls_mapVertices _ _).symm

end SkeinStructure.NullType
