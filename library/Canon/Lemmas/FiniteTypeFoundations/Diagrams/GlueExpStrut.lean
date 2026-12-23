import Canon.Lemmas.FiniteTypeFoundations.Diagrams.GlueExp
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.ContractStruts

/-!
# Gluing against a strut

When the colour `c` takes no part in a weighted gluing, a strut with ends `a` and `c` either
stays or is glued by its end `a` to a leg, which then takes the colour `c`. So the gluing
operator commutes with the product by the strut up to the derivation that moves one leg to the
colour `c`.

## Main definitions and results

* `DiagramSpace.ofSpace_union`: a disjoint union of graphs with named legs is a product.
* `DiagramSpace.legMove f c`: the derivation that gives one leg the colour `c`, weighted by `f` at
  its old colour.
* `DiagramSpace.glueExp_mul_strut`: the commutation.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi Jacobi.GaussianParts

namespace DiagramSpace

universe u

variable {k : Type u} [CommRing k] {C : Type}

/-- A disjoint union of graphs with named legs is the product of the two coloured classes. -/
theorem ofSpace_union {L M : Type} [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M]
    (col : L → C) (col' : M → C) (x : Space k L) (y : Space k M) :
    ofSpace k (Sum.elim col col') (Space.union k x y) =
      ofSpace k col x * ofSpace k col' y := by
  induction x using Space.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, add_mul, ha, hb]
  | hsmul r a ha => simp only [map_smul, LinearMap.smul_apply, smul_mul_assoc, ha]
  | hof n G =>
    induction y using Space.induction_on with
    | h0 => simp
    | hadd a b ha hb => simp only [map_add, mul_add, ha, hb]
    | hsmul r a ha => simp only [map_smul, mul_smul_comm, ha]
    | hof m H =>
      rw [Space.union_of_of, ofSpace_cls, ofSpace_of, ofSpace_of, of_mul_of]

/-- The colours `a` and `c` of the two ends of a strut. -/
def strutColours (a c : C) : Unit ⊕ Unit → C :=
  Sum.elim (fun _ => a) fun _ => c

/-- The strut as the graph of one strut with named ends. -/
theorem strut_eq (a c : C) : strut k a c = of k (strutsGraph Unit) (strutColours a c) := by
  rw [strut]
  let g : Fin 2 ≃ Unit ⊕ Unit :=
    ⟨![Sum.inl (), Sum.inr ()], Sum.elim (fun _ => 0) fun _ => 1,
      fun i => by fin_cases i <;> rfl, by rintro (u | u) <;> rfl⟩
  refine Eq.trans (of_map SmallDiagram.strut.graph (Equiv.equivOfIsEmpty Empty (Fin 0)) g ![a, c]
    (strutColours a c) fun i => ?_).symm (congrArg (fun D => of k D (strutColours a c)) ?_)
  · fin_cases i <;> rfl
  · refine Diagram.ext fun z => ?_
    rcases z with ⟨v, i⟩ | u | u
    · exact v.elim0
    · rfl
    · rfl

/-! ### The derivation that moves one leg -/

open Classical in
/-- One leg of a graph with named legs given the colour `c`, weighted by `f` at its old colour,
summed over the legs. -/
def legMoveAt (f : C → k) (c : C) {L : Type} [Fintype L] [DecidableEq L] (col : L → C) :
    Space k L →ₗ[k] DiagramSpace k C :=
  ∑ l : L, f (col l) • ofSpace k (Function.update col l c)

/-- The value of the sum over the legs. -/
theorem legMoveAt_apply (f : C → k) (c : C) {L : Type} [Fintype L] [DecidableEq L] (col : L → C)
    (x : Space k L) :
    legMoveAt f c col x = ∑ l : L, f (col l) • ofSpace k (Function.update col l c) x := by
  simp only [legMoveAt, LinearMap.sum_apply, LinearMap.smul_apply]

/-- Giving one leg the colour `c`, weighted by `f` at its old colour, as a linear map. -/
def legMoveHom (f : C → k) (c : C) : DiagramSpace k C →ₗ[k] DiagramSpace k C :=
  lift (fun _ _ _ col => legMoveAt f c col) fun L L' _ _ _ _ e col x => by
    rw [legMoveAt_apply, legMoveAt_apply]
    refine (Fintype.sum_equiv e _ _ fun l => ?_).symm
    rw [ofSpace_relabelLegs, Function.update_comp_equiv, Equiv.symm_apply_apply,
      Function.comp_apply]

/-- The value on a coloured graph. -/
theorem legMoveHom_of (f : C → k) (c : C) {V L : Type} [Fintype V] [Fintype L] [DecidableEq L]
    (G : Diagram V L) (col : L → C) :
    legMoveHom f c (of k G col) = ∑ l : L, f (col l) • of k G (Function.update col l c) := by
  rw [legMoveHom, lift_of, legMoveAt_apply]
  simp only [ofSpace_cls]

/-- Moving a leg of a product moves a leg of one of the factors. -/
theorem legMoveHom_mul (f : C → k) (c : C) (x y : DiagramSpace k C) :
    legMoveHom f c (x * y) = x * legMoveHom f c y + legMoveHom f c x * y := by
  have h : (mulHom k C).compr₂ (legMoveHom f c) =
      (mulHom k C).compl₂ (legMoveHom f c) + (mulHom k C).comp (legMoveHom f c) := by
    refine hom_ext fun n L _ _ G col => hom_ext fun m M _ _ H col' => ?_
    simp only [LinearMap.compr₂_apply, LinearMap.add_apply, LinearMap.compl₂_apply,
      LinearMap.comp_apply, mulHom_of_of, legMoveHom_of, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [add_comm]
    congr 1 <;> refine Finset.sum_congr rfl fun l _ => ?_ <;> congr 2 <;>
      · funext z
        rcases z with z | z <;> simp [Function.update_apply]
  exact LinearMap.congr_fun (LinearMap.congr_fun h x) y

/-- The derivation of `A(C)` that gives one leg the colour `c`, weighted by `f` at its old
colour. -/
def legMove (f : C → k) (c : C) : Derivation k (DiagramSpace k C) (DiagramSpace k C) :=
  Derivation.mk' (legMoveHom f c) fun x y => by
    rw [legMoveHom_mul, smul_eq_mul, smul_eq_mul, mul_comm (legMoveHom f c x) y]

theorem legMove_apply (f : C → k) (c : C) (x : DiagramSpace k C) :
    legMove f c x = legMoveHom f c x := rfl

/-! ### Gluing against one strut -/

section strut

variable {L : Type} [DecidableEq L]

/-- The pairing that glues the first end of the strut to the leg `l`. -/
def strutPair (l : L) : LegPairs (L ⊕ (Unit ⊕ Unit)) :=
  ⟨strutMatching ⟨fun _ => l, fun _ _ _ => rfl⟩, strutMatching_strutMatching _⟩

/-- The names of the legs after the first end of the strut is glued to `l`. -/
def strutRename (l : L) : L ≃ {z : L ⊕ (Unit ⊕ Unit) // (strutPair l).1 z = z} :=
  Equiv.ofBijective _ (strutLeg_bijective ⟨fun _ => l, fun _ _ _ => rfl⟩)

/-- The second end of the strut stands for the leg `l`. -/
theorem strutRename_self (l : L) : (strutRename l l).1 = Sum.inr (Sum.inr ()) :=
  strutLeg_apply ⟨fun _ => l, fun _ _ _ => rfl⟩ ()

/-- The other legs keep their names. -/
theorem strutRename_of_ne {l l' : L} (h : l' ≠ l) : (strutRename l l').1 = Sum.inl l' :=
  strutLeg_of_not_exists ⟨fun _ => l, fun _ _ _ => rfl⟩ fun ⟨_, hk⟩ => h hk.symm

/-- The first end of the strut is glued to `l`. -/
theorem strutPair_inr (l : L) : (strutPair l).1 (Sum.inr (Sum.inl ())) = Sum.inl l := rfl

/-- The leg `l` is glued to the first end of the strut. -/
theorem strutPair_inl (l : L) : (strutPair l).1 (Sum.inl l) = Sum.inr (Sum.inl ()) :=
  strutMatching_inl_apply ⟨fun _ => l, fun _ _ _ => rfl⟩ ()

/-- A leg other than `l` is not glued. -/
theorem strutPair_inl_of_ne {l l' : L} (h : l' ≠ l) :
    (strutPair l).1 (Sum.inl l') = Sum.inl l' :=
  strutMatching_inl_of_not_exists ⟨fun _ => l, fun _ _ _ => rfl⟩ fun ⟨_, hk⟩ => h hk.symm

variable [Fintype L]

/-- The pairing of the first end of the strut with `l`, followed by a pairing of the legs. -/
def strutJoin (l : L) (m : LegPairs L) : LegPairs (L ⊕ (Unit ⊕ Unit)) :=
  joinPairs (strutPair l) (legPairsCongr (strutRename l) m)

omit [Fintype L] in
/-- In the joined pairing the first end of the strut is glued to `l`. -/
theorem strutJoin_inr (l : L) (m : LegPairs L) :
    (strutJoin l m).1 (Sum.inr (Sum.inl ())) = Sum.inl l :=
  joinPairs_of_ne _ _ (by rw [strutPair_inr]; exact Sum.inl_ne_inr)

omit [Fintype L] in
/-- The joined pairing at a leg that is left. -/
theorem strutJoin_rename (l : L) (m : LegPairs L) (x : L) :
    (strutJoin l m).1 (strutRename l x).1 = (strutRename l (m.1 x)).1 := by
  rw [strutJoin, joinPairs_of_fixed, legPairsCongr_apply]

/-- All pairings of the legs and the strut in which the second end is free. -/
def strutPairings : LegPairs L ⊕ L × LegPairs L → LegPairs (L ⊕ (Unit ⊕ Unit)) :=
  Sum.elim (fun m => sumPairs m ⟨id, fun _ => rfl⟩) fun p => strutJoin p.1 p.2

omit [Fintype L] in
/-- These pairings are all different. -/
theorem strutPairings_injective : Function.Injective (strutPairings (L := L)) := by
  rintro (m | ⟨l, m⟩) (m' | ⟨l', m'⟩) h
  · exact congrArg Sum.inl (Subtype.ext (funext fun x =>
      Sum.inl_injective (congrFun (congrArg Subtype.val h) (Sum.inl x))))
  · have := congrFun (congrArg Subtype.val h) (Sum.inr (Sum.inl ()))
    simp only [strutPairings, Sum.elim_inl, Sum.elim_inr, strutJoin_inr] at this
    exact absurd this Sum.inr_ne_inl
  · have := congrFun (congrArg Subtype.val h) (Sum.inr (Sum.inl ()))
    simp only [strutPairings, Sum.elim_inl, Sum.elim_inr, strutJoin_inr] at this
    exact absurd this Sum.inl_ne_inr
  · have hl := congrFun (congrArg Subtype.val h) (Sum.inr (Sum.inl ()))
    simp only [strutPairings, Sum.elim_inr, strutJoin_inr, Sum.inl.injEq] at hl
    subst hl
    refine congrArg (fun q => Sum.inr (l, q)) (Subtype.ext (funext fun x => ?_))
    have := congrFun (congrArg Subtype.val h) (strutRename l x).1
    simp only [strutPairings, Sum.elim_inr, strutJoin_rename] at this
    exact (strutRename l).injective (Subtype.ext this)

omit [Fintype L] in
/-- A pairing in which the second end of the strut is free is one of them. -/
theorem exists_strutPairings (u : LegPairs (L ⊕ (Unit ⊕ Unit)))
    (hu : u.1 (Sum.inr (Sum.inr ())) = Sum.inr (Sum.inr ())) :
    ∃ x, strutPairings x = u := by
  rcases ha : u.1 (Sum.inr (Sum.inl ())) with l | ⟨⟩ | ⟨⟩
  · have hl : u.1 (Sum.inl l) = Sum.inr (Sum.inl ()) := by rw [← ha, u.2]
    have hfix : ∀ z, (strutPair l).1 z = z → (strutPair l).1 (u.1 z) = u.1 z := by
      intro z hz
      rcases hz' : u.1 z with l' | ⟨⟩ | ⟨⟩
      · refine strutPair_inl_of_ne fun e => ?_
        rw [e, ← u.2 (Sum.inl l), hl] at hz'
        obtain rfl : z = Sum.inr (Sum.inl ()) :=
          Function.LeftInverse.injective u.2 hz'
        exact Sum.inl_ne_inr hz
      · rw [← u.2 (Sum.inr (Sum.inl ())), ha] at hz'
        obtain rfl : z = Sum.inl l := Function.LeftInverse.injective u.2 hz'
        rw [strutPair_inl] at hz
        exact absurd hz Sum.inr_ne_inl
      · rfl
    let q : LegPairs {z : L ⊕ (Unit ⊕ Unit) // (strutPair l).1 z = z} :=
      ⟨fun z => ⟨u.1 z.1, hfix z.1 z.2⟩, fun z => Subtype.ext (u.2 z.1)⟩
    refine ⟨Sum.inr (l, (legPairsCongr (strutRename l)).symm q), ?_⟩
    refine Subtype.ext (funext fun z => ?_)
    simp only [strutPairings, Sum.elim_inr, strutJoin, Equiv.apply_symm_apply]
    by_cases hz : (strutPair l).1 z = z
    · exact joinPairs_of_fixed (strutPair l) q ⟨z, hz⟩
    · rw [joinPairs_of_ne _ _ hz]
      rcases z with l' | ⟨⟩ | ⟨⟩
      · obtain rfl : l' = l := by
          by_contra e
          exact hz (strutPair_inl_of_ne e)
        rw [strutPair_inl, hl]
      · rw [strutPair_inr, ha]
      · exact absurd rfl hz
  · have hleft : ∀ x, ∃ y, u.1 (Sum.inl x) = Sum.inl y := by
      intro x
      rcases hx : u.1 (Sum.inl x) with y | ⟨⟩ | ⟨⟩
      · exact ⟨y, rfl⟩
      · exact absurd (Function.LeftInverse.injective u.2 (hx.trans ha.symm)) Sum.inl_ne_inr
      · exact absurd (Function.LeftInverse.injective u.2 (hx.trans hu.symm)) Sum.inl_ne_inr
    choose m hm using hleft
    refine ⟨Sum.inl ⟨m, fun x => Sum.inl_injective (β := Unit ⊕ Unit) ?_⟩, ?_⟩
    · rw [← hm, ← hm, u.2]
    · refine Subtype.ext (funext fun z => ?_)
      rcases z with x | ⟨⟩ | ⟨⟩
      · exact (hm x).symm
      · exact ha.symm
      · exact hu.symm
  · exact absurd (Function.LeftInverse.injective u.2 (hu.trans ha.symm))
      (fun e => Sum.inr_ne_inl (Sum.inr_injective e))

end strut

variable (δ : k)

section terms

variable {δ} {L : Type} [Fintype L] [DecidableEq L] (col : L → C) (a c : C) (x : Space k L)

/-- The term in which the strut is left alone. -/
theorem ofSpace_contract_beside (m : LegPairs L) :
    ofSpace k (fun y => Sum.elim col (strutColours a c) y.1)
        (Space.contract k δ (sumPairs m (⟨id, fun _ => rfl⟩ : LegPairs (Unit ⊕ Unit))).1
          (sumPairs m ⟨id, fun _ => rfl⟩).2 (Space.union k x ((strutsGraph Unit).cls k))) =
      ofSpace k (fun y : {l : L // m.1 l = l} => col y.1) (Space.contract k δ m.1 m.2 x) *
        of k (strutsGraph Unit) (strutColours a c) := by
  have h := congrArg (ofSpace k fun y => Sum.elim col (strutColours a c) y.1)
    (contract_union (n := (id : Unit ⊕ Unit → Unit ⊕ Unit)) δ m.2 (fun _ => rfl) x
      ((strutsGraph Unit).cls k))
  refine h.trans ?_
  rw [ofSpace_relabelLegs]
  have hc : ((fun y : {z // Sum.map m.1 (id : Unit ⊕ Unit → Unit ⊕ Unit) z = z} =>
      Sum.elim col (strutColours a c) y.1) ∘ sumInvFixed) =
      Sum.elim (fun y => col y.1) fun y => strutColours a c y.1 := by
    funext z
    rcases z with z | z <;> rfl
  rw [hc, ofSpace_union, contract_id, ofSpace_relabelLegs, ofSpace_cls]
  rfl

omit [Fintype L] in
/-- The colours after the first end of the strut is glued to `l`. -/
theorem strutColours_rename (l z : L) :
    Sum.elim col (strutColours a c) (strutRename l z).1 = Function.update col l c z := by
  by_cases hz : z = l
  · subst hz
    rw [strutRename_self, Function.update_self]
    rfl
  · rw [strutRename_of_ne hz, Function.update_of_ne hz]
    rfl

/-- The term in which the strut is glued to the leg `l`. -/
theorem ofSpace_contract_joined (l : L) (m : LegPairs L) :
    ofSpace k (fun y => Sum.elim col (strutColours a c) y.1)
        (Space.contract k δ (strutJoin l m).1 (strutJoin l m).2
          (Space.union k x ((strutsGraph Unit).cls k))) =
      ofSpace k (fun y : {z : L // m.1 z = z} => Function.update col l c y.1)
        (Space.contract k δ m.1 m.2 x) := by
  set q := legPairsCongr (strutRename l) m with hq
  have hu : Space.contract k δ (strutPair l).1 (strutPair l).2
      (Space.union k x ((strutsGraph Unit).cls k)) = Space.relabelLegs k (strutRename l) x :=
    contract_union_struts (R := k) ⟨fun _ : Unit => l, fun _ _ _ => rfl⟩ δ x
  have key := congrArg (ofSpace k fun y : {z // q.1 z = z} =>
      Sum.elim col (strutColours a c) y.1.1)
    (contract_contract δ (strutPair l).2 q.2 (Space.union k x ((strutsGraph Unit).cls k)))
  rw [hu, Space.contract_relabelLegs k δ (strutRename l) m.2 q.2 (legPairsCongr_apply _ m),
    ofSpace_relabelLegs, ofSpace_relabelLegs] at key
  refine Eq.trans ?_ (key.symm.trans ?_)
  · rfl
  · exact congrArg (fun c' => ofSpace k c' _)
      (funext fun y => strutColours_rename col a c l y.1)

/-- The weight of the pairing in which the strut is glued to the leg `l`. -/
theorem pairWeight_strutJoin (w : Sym2 C → k) (l : L) (m : LegPairs L) :
    pairWeight (fun z => w (z.map (Sum.elim col (strutColours a c)))) (strutJoin l m).1 =
      w s(a, col l) * pairWeight (fun z => w (z.map (Function.update col l c))) m.1 := by
  have h1 : movedPairs (strutPair l).1 =
      {s((Sum.inl l : L ⊕ (Unit ⊕ Unit)), Sum.inr (Sum.inl ()))} := by
    ext z
    induction z using Sym2.ind with
    | _ p q =>
      rw [mk_mem_movedPairs_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl, hne⟩
        rcases p with l' | ⟨⟩ | ⟨⟩
        · obtain rfl : l' = l := by
            by_contra e
            exact hne (strutPair_inl_of_ne e).symm
          rw [strutPair_inl]
        · rw [strutPair_inr, Sym2.eq_swap]
        · exact absurd rfl hne
      · intro e
        rcases Sym2.eq_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨strutPair_inl l, Sum.inl_ne_inr⟩
        · exact ⟨strutPair_inr l, Sum.inr_ne_inl⟩
  rw [strutJoin, pairWeight, movedPairs_joinPairs,
    Finset.prod_union (disjoint_movedPairs_joinPairs _ _), h1, Finset.prod_singleton,
    Finset.prod_image fun _ _ _ _ e => Sym2.map.injective Subtype.val_injective e]
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [Sym2.map_mk, Sym2.eq_swap]
    rfl
  · refine pairWeight_congr (strutRename l) (fun z => w (z.map (Function.update col l c)))
      (fun z => w ((z.map Subtype.val).map (Sum.elim col (strutColours a c))))
      (fun z => ?_) m (legPairsCongr (strutRename l) m) (legPairsCongr_apply _ m)
    simp only [Sym2.map_map]
    exact congrArg (fun f => w (z.map f)) (funext fun y => strutColours_rename col a c l y)

end terms

/-- **Gluing against a strut.** If the weight vanishes at the colour `c`, gluing a product with
the strut from `a` to `c` is the glued factor times the strut plus the gluing of the factor with
one leg moved to `c`. -/
theorem glueExp_mul_strut (w : Sym2 C → k) (a c : C) (hw : ∀ j, w s(c, j) = 0)
    (x : DiagramSpace k C) :
    glueExp δ w (x * strut k a c) =
      glueExp δ w x * strut k a c + glueExp δ w (legMove (fun j => w s(a, j)) c x) := by
  classical
  refine LinearMap.congr_fun
    (f := (glueExp δ w).comp ((mulHom k C).flip (strut k a c)))
    (g := ((mulHom k C).flip (strut k a c)).comp (glueExp δ w) +
      (glueExp δ w).comp (legMoveHom (fun j => w s(a, j)) c))
    (hom_ext fun n L _ _ G col => ?_) x
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.flip_apply]
  change glueExp δ w (of k G col * strut k a c) = glueExp δ w (of k G col) * strut k a c +
    glueExp δ w (legMoveHom _ c (of k G col))
  rw [strut_eq, of_mul_of, glueExp_of, ← Space.union_cls_cls, legMoveHom_of, map_sum, glueExp_of,
    glueExpAt_apply, glueExpAt_apply, Finset.sum_mul]
  simp only [map_smul, glueExp_of, glueExpAt_apply, Finset.smul_sum, smul_mul_assoc]
  rw [← Fintype.sum_prod_type']
  refine Eq.trans (Eq.symm ?_) (Fintype.sum_sum_type (Sum.elim _ _))
  refine Fintype.sum_of_injective strutPairings strutPairings_injective _ _ (fun u hu => ?_)
    fun p => ?_
  · have hne : u.1 (Sum.inr (Sum.inr ())) ≠ Sum.inr (Sum.inr ()) := fun e =>
      hu (exists_strutPairings u e)
    rw [pairWeight, Finset.prod_eq_zero (mk_mem_movedPairs hne) (by
      simp [strutColours, hw]), zero_smul]
  · rcases p with m | ⟨l, m⟩
    · simp only [strutPairings, Sum.elim_inl, pairWeight_sumPairs, Sym2.map_map]
      have hid : movedPairs (id : Unit ⊕ Unit → Unit ⊕ Unit) = ∅ := by simp [movedPairs]
      rw [show pairWeight (fun z => w (z.map (Sum.elim col (strutColours a c) ∘ Sum.inr)))
          (id : Unit ⊕ Unit → Unit ⊕ Unit) = 1 by rw [pairWeight, hid, Finset.prod_empty],
        mul_one]
      exact congrArg _ (ofSpace_contract_beside col a c (G.cls k) m).symm
    · simp only [strutPairings, Sum.elim_inr]
      rw [pairWeight_strutJoin col a c w l m, mul_smul]
      exact congrArg _ (congrArg _ (ofSpace_contract_joined col a c (G.cls k) l m).symm)

end DiagramSpace

end FiniteTypeFoundations

end
