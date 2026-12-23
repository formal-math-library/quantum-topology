/-
Composition of cobordisms is associative.
-/
import Canon.Lemmas.BarNatan.CompId
import Canon.Lemmas.BarNatan.TwoStage

/-!
# Associativity of the composition of cobordisms

Three abstract cobordisms `C : O₀ → O₁`, `C' : O₁ → O₂` and `C'' : O₂ → O₃` can be composed in two
orders.  Both composites are the surface glued from all three at once:
`BarNatan.Cobordism.comp_assoc`.

## Outline

* `Relation.IsHub` describes a gluing in two stages together with its hub, the union of the two
  stages along the ports of the piece glued first.  The components of the second stage are those
  of the hub (`Relation.IsHub.eqvGen_left_iff`), the masses of corresponding components agree
  (`Relation.IsHub.sum_left_eq`, `Relation.IsHub.sum_right_eq`), and the components of the hub
  that avoid the kept points are the components without ports of the first stage together with
  the components of the second stage that avoid them (`Relation.IsHub.map_classes_add`).
* The weight of a component of a cobordism is spread over its ports as a mass
  (`BarNatan.Cobordism.mass`), so that the weight of a glued component is a sum over its ports
  (`BarNatan.Cobordism.glueWeight_eq_sum`).
* The stack of three cobordisms (`BarNatan.Cobordism.Hub`) is the hub of both orders of
  composition (`BarNatan.Cobordism.isHub_left`, `BarNatan.Cobordism.isHub_right`).  Hence the two
  composites have the same components, the same weights, and so the same genera, and the same
  closed components.
-/

namespace Relation

/-- A map that collapses a relation onto another one identifies the two generated equivalence
relations: if related points have equivalent images, every related pair of the target lifts to an
equivalent pair, points with the same image are equivalent and the map is onto, then two points
are equivalent exactly when their images are. -/
theorem eqvGen_iff_of_collapse {U B : Type*} {S : U → U → Prop} {A : B → B → Prop} (π : U → B)
    (hπ : Function.Surjective π) (h1 : ∀ u v, S u v → EqvGen A (π u) (π v))
    (h2 : ∀ b b', A b b' → ∃ u v, π u = b ∧ π v = b' ∧ EqvGen S u v)
    (h3 : ∀ u v, π u = π v → EqvGen S u v) (u v : U) :
    EqvGen S u v ↔ EqvGen A (π u) (π v) := by
  refine ⟨EqvGen.map_of_forall π h1, fun h => ?_⟩
  have key : ∀ b b', EqvGen A b b' → ∀ u v, π u = b → π v = b' → EqvGen S u v := by
    intro b b' hbb
    induction hbb with
    | rel b b' hA =>
      intro u v hu hv
      obtain ⟨u', v', hu', hv', huv⟩ := h2 b b' hA
      exact EqvGen.trans _ _ _ (h3 u u' (hu.trans hu'.symm))
        (EqvGen.trans _ _ _ huv (h3 v' v (hv'.trans hv.symm)))
    | refl b =>
      intro u v hu hv
      exact h3 u v (hu.trans hv.symm)
    | symm b b' _ ih =>
      intro u v hu hv
      exact EqvGen.symm _ _ (ih v u hv hu)
    | trans b b' b'' _ _ ih₁ ih₂ =>
      intro u v hu hv
      obtain ⟨w, hw⟩ := hπ b'
      exact EqvGen.trans _ _ _ (ih₁ u w hu hw) (ih₂ w v hw hv)
  exact key _ _ h u v rfl rfl

section Hub

variable {V W Q B : Type*}

/-- The hub of a gluing in two stages.  The second stage takes place on `V`, with the adjacency
`T` and one larger piece glued beforehand on `W` with the adjacency `R`; the ports `Q` of the
larger piece sit in `W` through `κ` and in `V` through `ι`.  The hub `B` is the union of `V` and
`W` along the ports, and its adjacency `A` consists of `T` and of `R`. -/
structure IsHub (T : V → V → Prop) (R : W → W → Prop) (κ : Q → W) (ι : Q → V) (e : V → B)
    (m : W → B) (A : B → B → Prop) : Prop where
  /-- The second stage sits in the hub. -/
  inj_left : Function.Injective e
  /-- The first stage sits in the hub. -/
  inj_right : Function.Injective m
  /-- A port has one place in the hub. -/
  comm : ∀ q, e (ι q) = m (κ q)
  /-- The two stages cover the hub. -/
  cover : ∀ u, (∃ x, e x = u) ∨ ∃ w, m w = u
  /-- The two stages meet in the ports only. -/
  inter : ∀ x w, e x = m w → ∃ q, ι q = x ∧ κ q = w
  /-- The adjacency of the hub consists of the adjacencies of the two stages. -/
  adj : ∀ u v, A u v ↔
    (∃ x y, u = e x ∧ v = e y ∧ T x y) ∨ ∃ w w', u = m w ∧ v = m w' ∧ R w w'

variable {T : V → V → Prop} {R : W → W → Prop} {κ : Q → W} {ι : Q → V} {e : V → B} {m : W → B}
  {A : B → B → Prop}

/-- Gluing everything at once, on the disjoint union of the two stages, gives the components of
the hub. -/
theorem IsHub.eqvGen_totalRel_iff (h : IsHub T R κ ι e m A) (u v : V ⊕ Σ _ : Unit, W) :
    EqvGen (totalRel T (fun _ : Unit => R) (fun _ => κ) (fun _ => ι)) u v ↔
      EqvGen A (Sum.elim e (fun w => m w.2) u) (Sum.elim e (fun w => m w.2) v) := by
  refine eqvGen_iff_of_collapse (Sum.elim e fun w => m w.2) ?_ ?_ ?_ ?_ u v
  · intro b
    rcases h.cover b with ⟨x, rfl⟩ | ⟨w, rfl⟩
    · exact ⟨Sum.inl x, rfl⟩
    · exact ⟨Sum.inr ⟨(), w⟩, rfl⟩
  · rintro u v (⟨x, y, rfl, rfl, hT⟩ | ⟨j, w, w', rfl, rfl, hR⟩ | ⟨j, p, rfl, rfl⟩)
    · exact EqvGen.rel _ _ ((h.adj _ _).2 (Or.inl ⟨x, y, rfl, rfl, hT⟩))
    · exact EqvGen.rel _ _ ((h.adj _ _).2 (Or.inr ⟨w, w', rfl, rfl, hR⟩))
    · change EqvGen A (e (ι p)) (m (κ p))
      rw [h.comm]
      exact EqvGen.refl _
  · intro b b' hA
    rcases (h.adj b b').1 hA with ⟨x, y, rfl, rfl, hT⟩ | ⟨w, w', rfl, rfl, hR⟩
    · exact ⟨Sum.inl x, Sum.inl y, rfl, rfl, EqvGen.rel _ _ (totalRel_inl T _ _ _ hT)⟩
    · exact ⟨Sum.inr ⟨(), w⟩, Sum.inr ⟨(), w'⟩, rfl, rfl,
        EqvGen.rel _ _ (totalRel_inr T (fun _ : Unit => R) _ _ hR)⟩
  · rintro (x | ⟨⟨⟩, w⟩) (y | ⟨⟨⟩, w'⟩) huv
    · rw [h.inj_left huv]
      exact EqvGen.refl _
    · obtain ⟨q, rfl, rfl⟩ := h.inter x w' huv
      exact EqvGen.rel _ _ (totalRel_port T (fun _ : Unit => R) (fun _ => κ) (fun _ => ι) () q)
    · obtain ⟨q, rfl, rfl⟩ := h.inter y w huv.symm
      exact EqvGen.symm _ _
        (EqvGen.rel _ _ (totalRel_port T (fun _ : Unit => R) (fun _ => κ) (fun _ => ι) () q))
    · obtain rfl : w = w' := h.inj_right huv
      exact EqvGen.refl _

/-- Two points of the second stage are connected there exactly when they are connected in the
hub. -/
theorem IsHub.eqvGen_left_iff (h : IsHub T R κ ι e m A) (a b : V) :
    EqvGen (stageRel T (fun _ : Unit => R) (fun _ => κ) (fun _ => ι)) a b ↔
      EqvGen A (e a) (e b) :=
  (eqvGen_twoStage_iff T _ _ _ a b).trans (h.eqvGen_totalRel_iff (Sum.inl a) (Sum.inl b))

/-- A point of the first stage is connected in the hub to a point of the second stage exactly
when the first stage connects it to a port that the second stage connects to that point. -/
theorem IsHub.eqvGen_right_left_iff (h : IsHub T R κ ι e m A) (w : W) (a : V) :
    EqvGen A (m w) (e a) ↔ ∃ q, EqvGen R (κ q) w ∧
      EqvGen (stageRel T (fun _ : Unit => R) (fun _ => κ) (fun _ => ι)) (ι q) a :=
  (h.eqvGen_totalRel_iff (Sum.inr ⟨(), w⟩) (Sum.inl a)).symm.trans
    (eqvGen_totalRel_inr_inl_iff T (fun _ : Unit => R) (fun _ => κ) (fun _ => ι) w a)

/-- A point of the first stage that is connected to no port there is connected to no point of the
second stage in the hub. -/
theorem IsHub.not_eqvGen_right_left (h : IsHub T R κ ι e m A) {w : W}
    (hw : ¬ ∃ q, EqvGen R (κ q) w) (a : V) : ¬ EqvGen A (m w) (e a) := fun h' =>
  hw (((h.eqvGen_right_left_iff w a).1 h').imp fun _ hq => hq.1)

/-- A point of the first stage that is connected to no port there has the same component in the
hub as in the first stage. -/
theorem IsHub.eqvGen_right_right_iff (h : IsHub T R κ ι e m A) {w : W}
    (hw : ¬ ∃ q, EqvGen R (κ q) w) (w' : W) : EqvGen A (m w) (m w') ↔ EqvGen R w w' := by
  constructor
  · intro h'
    have h1 := EqvGen.eq_of_forall_eq
      (stageLabel T (fun _ : Unit => R) (fun _ => κ) (fun _ => ι))
      (fun _ _ => stageLabel_eq_of_totalRel T _ _ _)
      ((h.eqvGen_totalRel_iff (Sum.inr ⟨(), w⟩) (Sum.inr ⟨(), w'⟩)).2 h')
    by_cases hw2 : ∃ p, EqvGen R (κ p) w'
    · obtain ⟨p, hp⟩ := hw2
      rw [stageLabel_inr_of_port T (fun _ : Unit => R) (fun _ => κ) (fun _ => ι) hp] at h1
      simp only [stageLabel, dif_neg hw] at h1
      exact absurd h1 Sum.inr_ne_inl
    · simp only [stageLabel, dif_neg hw, dif_neg hw2] at h1
      have h2 := Sum.inr_injective h1
      simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h2
      exact Quotient.exact h2
  · intro h'
    exact EqvGen.map_of_forall m
      (fun x y hxy => EqvGen.rel _ _ ((h.adj _ _).2 (Or.inr ⟨x, y, rfl, rfl, hxy⟩))) h'

end Hub

end Relation

namespace BarNatan

/-- The sum of the values of `μ` over the fibre of `f` at a point: the mass that `f` carries to
that point. -/
def fibreSum {P X : Type*} [Fintype P] [DecidableEq X] (f : P → X) (μ : P → ℤ) (x : X) : ℤ :=
  ∑ p ∈ Finset.univ.filter (fun p => f p = x), μ p

/-- The masses carried to the points of a set add up to the mass of its preimage. -/
theorem sum_fibreSum {P X : Type*} [Fintype P] [DecidableEq X] (f : P → X) (μ : P → ℤ)
    (S : Finset X) :
    ∑ x ∈ S, fibreSum f μ x = ∑ p ∈ Finset.univ.filter (fun p => f p ∈ S), μ p := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun p => f p ∈ S) (t := S)
    (g := f) (fun p hp => (Finset.mem_filter.1 hp).2) μ]
  refine Finset.sum_congr rfl fun x hx => ?_
  unfold fibreSum
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => ⟨h ▸ hx, h⟩, fun h => h.2⟩

/-- Carrying a mass along two maps in turn carries it along their composite. -/
theorem fibreSum_fibreSum {P X Y : Type*} [Fintype P] [Fintype X] [DecidableEq X] [DecidableEq Y]
    (f : P → X) (g : X → Y) (μ : P → ℤ) (y : Y) :
    fibreSum g (fibreSum f μ) y = fibreSum (fun p => g (f p)) μ y := by
  change ∑ x ∈ Finset.univ.filter (fun x => g x = y), fibreSum f μ x = _
  rw [sum_fibreSum]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Carrying a sum of two masses. -/
theorem fibreSum_add {P X : Type*} [Fintype P] [DecidableEq X] (f : P → X) (μ ν : P → ℤ)
    (x : X) : fibreSum f (fun p => μ p + ν p) x = fibreSum f μ x + fibreSum f ν x :=
  Finset.sum_add_distrib

/-- The class of the chosen representative of the class of a point is the class of the point. -/
theorem filter_rel_mk_out {X : Type*} [Fintype X] (s : Setoid X) [DecidableRel s.r] (x : X) :
    Finset.univ.filter (s.r (Quotient.mk s x).out) = Finset.univ.filter (s.r x) := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hx : s.r (Quotient.mk s x).out x := Quotient.mk_out x
  exact ⟨fun hy => s.trans (s.symm hx) hy, fun hy => s.trans hx hy⟩

/-- The values of a function on the classes of an equivalence relation that satisfy a condition,
listed class by class. -/
theorem map_classes_eq_sum {X : Type*} [Fintype X] [DecidableEq X] (s : Setoid X)
    [DecidableRel s.r] (P : Finset X → Prop) [DecidablePred P] (g : Finset X → ℕ) :
    (((Finset.univ.image fun x => Finset.univ.filter (s.r x)).filter P).val.map g) =
      ∑ c : Quotient s, if P (Finset.univ.filter (s.r c.out)) then
        ({g (Finset.univ.filter (s.r c.out))} : Multiset ℕ) else 0 := by
  classical
  have himg : (Finset.univ.image fun x => Finset.univ.filter (s.r x)) =
      Finset.univ.image fun c : Quotient s => Finset.univ.filter (s.r c.out) := by
    ext K
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨Quotient.mk s x, filter_rel_mk_out s x⟩
    · rintro ⟨c, rfl⟩
      exact ⟨c.out, rfl⟩
  have hval : ∀ S : Finset (Finset X), S.val.map g = ∑ K ∈ S, ({g K} : Multiset ℕ) := by
    intro S
    rw [Finset.sum_eq_multiset_sum,
      show (fun K => ({g K} : Multiset ℕ)) = (fun b => ({b} : Multiset ℕ)) ∘ g from rfl,
      ← Multiset.map_map, Multiset.sum_map_singleton]
  rw [hval, Finset.sum_filter, himg, Finset.sum_image]
  intro c _ c' _ hcc
  have hcc' : Finset.univ.filter (s.r c.out) = Finset.univ.filter (s.r c'.out) := hcc
  have h1 : c.out ∈ Finset.univ.filter (s.r c'.out) := by
    rw [← hcc']
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact s.refl _
  have h2 : s.r c'.out c.out := (Finset.mem_filter.1 h1).2
  exact (Quotient.out_equiv_out.1 h2).symm

end BarNatan

namespace Relation

open BarNatan

section HubSum

variable {V W Q B : Type*} [Fintype V] [Fintype W] [Fintype Q] [Fintype B] [DecidableEq V]
  [DecidableEq B] {T : V → V → Prop} {R : W → W → Prop} {κ : Q → W} {ι : Q → V} {e : V → B}
  {m : W → B} {A : B → B → Prop} {sV : Setoid V} {sW : Setoid W} {sB : Setoid B}
  [DecidableRel sV.r] [DecidableRel sW.r] [DecidableRel sB.r]

/-- **Masses in a gluing in two stages.**  Let the points of the two stages carry masses, the
mass of a component being the sum of the masses of its points, and let the ports of the larger
piece carry masses that add up, over the ports of each component of the first stage, to the mass
of that component.  Then a component of the second stage, where the ports count with these
masses, has the same mass as its component in the hub, where the points of the first stage count
with theirs. -/
theorem IsHub.sum_left_eq (h : IsHub T R κ ι e m A)
    (hV : ∀ x y, sV.r x y ↔ EqvGen (stageRel T (fun _ : Unit => R) (fun _ => κ) fun _ => ι) x y)
    (hW : ∀ w w', sW.r w w' ↔ EqvGen R w w') (hB : ∀ u v, sB.r u v ↔ EqvGen A u v)
    (νT : V → ℤ) (νW : W → ℤ) (μQ : Q → ℤ)
    (hμ : ∀ q, ∑ q' ∈ Finset.univ.filter (fun q' => sW.r (κ q) (κ q')), μQ q' =
      ∑ w ∈ Finset.univ.filter (sW.r (κ q)), νW w) (a : V) :
    ∑ x ∈ Finset.univ.filter (sV.r a), (νT x + fibreSum ι μQ x) =
      ∑ u ∈ Finset.univ.filter (sB.r (e a)), (fibreSum e νT u + fibreSum m νW u) := by
  classical
  have hVB : ∀ x y, sV.r x y ↔ sB.r (e x) (e y) := fun x y =>
    (hV x y).trans ((h.eqvGen_left_iff x y).trans (hB _ _).symm)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_fibreSum, sum_fibreSum, sum_fibreSum]
  congr 1
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hVB]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← Finset.sum_fiberwise (Finset.univ.filter fun q => sV.r a (ι q))
        (fun q => Quotient.mk (EqvGen.setoid R) (κ q)) μQ,
      ← Finset.sum_fiberwise (Finset.univ.filter fun w => sB.r (e a) (m w))
        (fun w => Quotient.mk (EqvGen.setoid R) w) νW]
    refine Finset.sum_congr rfl fun d _ => ?_
    obtain ⟨w₀, rfl⟩ := Quotient.exists_rep d
    by_cases hex : ∃ q₀, sV.r a (ι q₀) ∧ EqvGen R (κ q₀) w₀
    · obtain ⟨q₀, hq₀, hq₀w⟩ := hex
      have e1 : (Finset.univ.filter fun q => sV.r a (ι q)).filter
          (fun q => Quotient.mk (EqvGen.setoid R) (κ q) = Quotient.mk (EqvGen.setoid R) w₀) =
          Finset.univ.filter (fun q' => sW.r (κ q₀) (κ q')) := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨-, hq⟩
          exact (hW _ _).2 (EqvGen.trans _ _ _ hq₀w (EqvGen.symm _ _ (Quotient.exact hq)))
        · intro hq
          have hq' := (hW _ _).1 hq
          exact ⟨(hV _ _).2 (EqvGen.trans _ _ _ ((hV _ _).1 hq₀)
            (EqvGen.rel _ _ (Or.inr ⟨(), q₀, q, rfl, rfl, hq'⟩))),
            Quotient.sound (EqvGen.trans _ _ _ (EqvGen.symm _ _ hq') hq₀w)⟩
      have e2 : (Finset.univ.filter fun w => sB.r (e a) (m w)).filter
          (fun w => Quotient.mk (EqvGen.setoid R) w = Quotient.mk (EqvGen.setoid R) w₀) =
          Finset.univ.filter (sW.r (κ q₀)) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨-, hw⟩
          exact (hW _ _).2 (EqvGen.trans _ _ _ hq₀w (EqvGen.symm _ _ (Quotient.exact hw)))
        · intro hw
          have hw' := (hW _ _).1 hw
          refine ⟨(hB _ _).2 ?_, Quotient.sound (EqvGen.trans _ _ _ (EqvGen.symm _ _ hw') hq₀w)⟩
          have h1 : EqvGen A (e a) (e (ι q₀)) := (hB _ _).1 ((hVB _ _).1 hq₀)
          rw [h.comm] at h1
          exact EqvGen.trans _ _ _ h1 (EqvGen.map_of_forall m
            (fun x y hxy => EqvGen.rel _ _ ((h.adj _ _).2 (Or.inr ⟨x, y, rfl, rfl, hxy⟩))) hw')
      rw [e1, e2]
      exact hμ q₀
    · have e1 : (Finset.univ.filter fun q => sV.r a (ι q)).filter
          (fun q => Quotient.mk (EqvGen.setoid R) (κ q) = Quotient.mk (EqvGen.setoid R) w₀) =
          ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun q hq hq' => hex ⟨q, ?_, Quotient.exact hq'⟩
        exact (Finset.mem_filter.1 hq).2
      have e2 : (Finset.univ.filter fun w => sB.r (e a) (m w)).filter
          (fun w => Quotient.mk (EqvGen.setoid R) w = Quotient.mk (EqvGen.setoid R) w₀) =
          ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun w hw hw' => ?_
        have h1 : EqvGen A (m w) (e a) :=
          EqvGen.symm _ _ ((hB _ _).1 (Finset.mem_filter.1 hw).2)
        obtain ⟨q, hq, hqa⟩ := (h.eqvGen_right_left_iff w a).1 h1
        exact hex ⟨q, (hV _ _).2 (EqvGen.symm _ _ hqa),
          EqvGen.trans _ _ _ hq (Quotient.exact hw')⟩
      rw [e1, e2, Finset.sum_empty, Finset.sum_empty]

omit [Fintype Q] [DecidableEq V] in
/-- In a gluing in two stages, a component of the first stage without ports has the same mass
as its component in the hub. -/
theorem IsHub.sum_right_eq (h : IsHub T R κ ι e m A)
    (hW : ∀ w w', sW.r w w' ↔ EqvGen R w w') (hB : ∀ u v, sB.r u v ↔ EqvGen A u v)
    (νT : V → ℤ) (νW : W → ℤ) {w₀ : W} (hw₀ : ¬ ∃ q, EqvGen R (κ q) w₀) :
    ∑ w ∈ Finset.univ.filter (sW.r w₀), νW w =
      ∑ u ∈ Finset.univ.filter (sB.r (m w₀)), (fibreSum e νT u + fibreSum m νW u) := by
  rw [Finset.sum_add_distrib, sum_fibreSum, sum_fibreSum]
  have e1 : (Finset.univ.filter fun x => e x ∈ Finset.univ.filter (sB.r (m w₀))) = ∅ := by
    refine Finset.filter_eq_empty_iff.2 fun x _ hx => ?_
    exact h.not_eqvGen_right_left hw₀ x ((hB _ _).1 (Finset.mem_filter.1 hx).2)
  rw [e1, Finset.sum_empty, zero_add]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (hW _ _).trans ((h.eqvGen_right_right_iff hw₀ w).symm.trans (hB _ _).symm)

/-- **Closed components in a gluing in two stages.**  Listing a value for every component of the
first stage without ports, and for every component of the second stage that avoids a set of kept
points, amounts to listing a value for every component of the hub that avoids the kept points,
provided that the values agree on corresponding components. -/
theorem IsHub.map_classes_add (h : IsHub T R κ ι e m A) [DecidableEq W]
    (hV : ∀ x y, sV.r x y ↔ EqvGen (stageRel T (fun _ : Unit => R) (fun _ => κ) fun _ => ι) x y)
    (hW : ∀ w w', sW.r w w' ↔ EqvGen R w w') (hB : ∀ u v, sB.r u v ↔ EqvGen A u v)
    {Out : Type*} [Fintype Out] (keep : Out → V)
    (gV : Finset V → ℕ) (gW : Finset W → ℕ) (gB : Finset B → ℕ)
    (hgV : ∀ a, (∀ o, keep o ∉ Finset.univ.filter (sV.r a)) →
      gV (Finset.univ.filter (sV.r a)) = gB (Finset.univ.filter (sB.r (e a))))
    (hgW : ∀ w, (∀ q, κ q ∉ Finset.univ.filter (sW.r w)) →
      gW (Finset.univ.filter (sW.r w)) = gB (Finset.univ.filter (sB.r (m w)))) :
    (((Finset.univ.image fun w => Finset.univ.filter (sW.r w)).filter
        fun K => ∀ q, κ q ∉ K).val.map gW) +
      (((Finset.univ.image fun a => Finset.univ.filter (sV.r a)).filter
        fun K => ∀ o, keep o ∉ K).val.map gV) =
    (((Finset.univ.image fun u => Finset.univ.filter (sB.r u)).filter
        fun K => ∀ o, e (keep o) ∉ K).val.map gB) := by
  classical
  have hVB : ∀ x y, sV.r x y ↔ sB.r (e x) (e y) := fun x y =>
    (hV x y).trans ((h.eqvGen_left_iff x y).trans (hB _ _).symm)
  have hWB : ∀ w w', sW.r w w' → sB.r (m w) (m w') := fun w w' hww =>
    (hB _ _).2 (EqvGen.map_of_forall m
      (fun x y hxy => EqvGen.rel _ _ ((h.adj _ _).2 (Or.inr ⟨x, y, rfl, rfl, hxy⟩)))
      ((hW _ _).1 hww))
  have hport : ∀ w, (∀ q, κ q ∉ Finset.univ.filter (sW.r w)) → ¬ ∃ q, EqvGen R (κ q) w := by
    rintro w hw ⟨q, hq⟩
    exact hw q (Finset.mem_filter.2 ⟨Finset.mem_univ _, sW.symm ((hW _ _).2 hq)⟩)
  rw [map_classes_eq_sum sW, map_classes_eq_sum sV, map_classes_eq_sum sB]
  let φ : Quotient sV ⊕ {c : Quotient sW // ∀ q, κ q ∉ Finset.univ.filter (sW.r c.out)} →
      Quotient sB :=
    Sum.elim (fun c => Quotient.mk sB (e c.out)) (fun c => Quotient.mk sB (m c.1.out))
  have hφ : Function.Bijective φ := by
    constructor
    · rintro (c | c) (c' | c') hcc
      · have h1 : sB.r (e c.out) (e c'.out) := Quotient.exact hcc
        exact congrArg Sum.inl (Quotient.out_equiv_out.1 ((hVB _ _).2 h1))
      · have h1 : sB.r (e c.out) (m c'.1.out) := Quotient.exact hcc
        exact absurd ((hB _ _).1 (sB.symm h1)) (h.not_eqvGen_right_left (hport _ c'.2) _)
      · have h1 : sB.r (m c.1.out) (e c'.out) := Quotient.exact hcc
        exact absurd ((hB _ _).1 h1) (h.not_eqvGen_right_left (hport _ c.2) _)
      · have h1 : sB.r (m c.1.out) (m c'.1.out) := Quotient.exact hcc
        have h2 := (hW _ _).2 ((h.eqvGen_right_right_iff (hport _ c.2) _).1 ((hB _ _).1 h1))
        exact congrArg Sum.inr (Subtype.ext (Quotient.out_equiv_out.1 h2))
    · intro b
      obtain ⟨u, rfl⟩ := Quotient.exists_rep b
      rcases h.cover u with ⟨x, rfl⟩ | ⟨w, rfl⟩
      · exact ⟨Sum.inl (Quotient.mk sV x), Quotient.sound ((hVB _ _).1 (Quotient.mk_out x))⟩
      · by_cases hw : ∃ q, EqvGen R (κ q) w
        · obtain ⟨q, hq⟩ := hw
          refine ⟨Sum.inl (Quotient.mk sV (ι q)), Quotient.sound ?_⟩
          have h1 : sB.r (e (Quotient.mk sV (ι q)).out) (e (ι q)) :=
            (hVB _ _).1 (Quotient.mk_out (ι q))
          rw [h.comm] at h1
          exact sB.trans h1 (hWB _ _ ((hW _ _).2 hq))
        · have hw' : ∀ q, κ q ∉ Finset.univ.filter (sW.r (Quotient.mk sW w).out) := by
            intro q hq
            have h1 : sW.r (Quotient.mk sW w).out (κ q) := (Finset.mem_filter.1 hq).2
            have h2 : sW.r (Quotient.mk sW w).out w := Quotient.mk_out w
            exact hw ⟨q, (hW _ _).1 (sW.trans (sW.symm h1) h2)⟩
          exact ⟨Sum.inr ⟨Quotient.mk sW w, hw'⟩, Quotient.sound (hWB _ _ (Quotient.mk_out w))⟩
  rw [← hφ.sum_comp, Fintype.sum_sum_type, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun c _ => ?_
    change _ = if ∀ o, e (keep o) ∉ Finset.univ.filter
        (sB.r (Quotient.mk sB (e c.out)).out) then
      ({gB (Finset.univ.filter (sB.r (Quotient.mk sB (e c.out)).out))} : Multiset ℕ) else 0
    rw [filter_rel_mk_out]
    have hiff : (∀ o, keep o ∉ Finset.univ.filter (sV.r c.out)) ↔
        ∀ o, e (keep o) ∉ Finset.univ.filter (sB.r (e c.out)) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hVB]
    by_cases hc : ∀ o, keep o ∉ Finset.univ.filter (sV.r c.out)
    · rw [if_pos hc, if_pos (hiff.1 hc), hgV _ hc]
    · rw [if_neg hc, if_neg (fun hc' => hc (hiff.2 hc'))]
  · rw [← Finset.sum_filter, Finset.sum_subtype
      (p := fun c : Quotient sW => ∀ q, κ q ∉ Finset.univ.filter (sW.r c.out))
      (Finset.univ.filter fun c : Quotient sW => ∀ q, κ q ∉ Finset.univ.filter (sW.r c.out))
      (fun c => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])]
    refine Finset.sum_congr rfl fun c _ => ?_
    change _ = if ∀ o, e (keep o) ∉ Finset.univ.filter
        (sB.r (Quotient.mk sB (m c.1.out)).out) then
      ({gB (Finset.univ.filter (sB.r (Quotient.mk sB (m c.1.out)).out))} : Multiset ℕ) else 0
    rw [filter_rel_mk_out, if_pos, hgW _ c.2]
    intro o ho
    exact h.not_eqvGen_right_left (hport _ c.2) _ ((hB _ _).1 (Finset.mem_filter.1 ho).2)

end HubSum

end Relation

namespace BarNatan

namespace Cobordism

open Relation

variable {k : ℕ}

section Mass

variable {O O' O'' : Smoothing k}

/-- Ports on one component have the same weight. -/
theorem weight_congr (C : Cobordism O O') {p q : Port O O'} (h : C.rel.r p q) :
    C.weight p = C.weight q := by
  unfold weight
  rw [C.genus_congr p q h, C.cls_eq_of_rel h]

/-- A mass on the ports of a cobordism that adds up, over the ports of each component, to the
weight of the component: the weight sits on one chosen port. -/
noncomputable def mass (C : Cobordism O O') (p : Port O O') : ℤ :=
  if (Quotient.mk C.rel p).out = p then C.weight p else 0

/-- The masses of the ports of a component add up to its weight. -/
theorem sum_mass_cls (C : Cobordism O O') (p : Port O O') :
    ∑ q ∈ C.cls p, C.mass q = C.weight p := by
  have hout : C.rel.r p (Quotient.mk C.rel p).out := C.rel.symm (Quotient.mk_out p)
  rw [Finset.sum_eq_single_of_mem (Quotient.mk C.rel p).out (C.mem_cls.2 hout)]
  · unfold mass
    rw [Quotient.out_eq, if_pos rfl]
    exact (C.weight_congr hout).symm
  · intro q hq hne
    unfold mass
    rw [if_neg]
    intro h
    apply hne
    rw [← h, Quotient.sound (C.mem_cls.1 hq)]

/-- The weights of the components of a cobordism inside a union of components add up to the mass
of the union. -/
theorem sum_partWeight_eq_sum_mass (C : Cobordism O O') (S : Finset (Port O O'))
    (hS : ∀ x ∈ S, ∀ y, C.rel.r x y → y ∈ S) :
    ∑ r ∈ S.image C.cls, partWeight O O' (r.sup C.genus) r = ∑ p ∈ S, C.mass p := by
  refine Finset.sum_image' _ fun p hp => ?_
  have hfil : S.filter (fun q => C.cls q = C.cls p) = C.cls p := by
    ext q
    simp only [Finset.mem_filter, mem_cls]
    constructor
    · rintro ⟨-, hq⟩
      have hq' : q ∈ C.cls p := hq ▸ C.mem_cls.2 (C.rel.refl q)
      exact C.mem_cls.1 hq'
    · intro hq
      exact ⟨hS p hp q hq, (C.cls_eq_of_rel hq).symm⟩
  rw [hfil, sum_mass_cls, sup_genus_cls]
  rfl

/-- The weight of a glued component is the sum, over its ports, of the masses that the two
cobordisms carry there. -/
theorem glueWeight_eq_sum (C : Cobordism O O') (C' : Cobordism O' O'')
    (K : Finset (Mid O O' O'')) (hK : ∀ x ∈ K, ∀ y, (C.glue C').r x y → y ∈ K) :
    C.glueWeight C' K =
      ∑ z ∈ K, (fibreSum (lowPort O'') C.mass z + fibreSum (upPort O) C'.mass z) := by
  have h1 := C.sum_partWeight_eq_sum_mass (Finset.univ.filter fun p => lowPort O'' p ∈ K)
    (fun x hx y hxy => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hK _ hx _ (C.glue_lowPort C' hxy))
  have h2 := C'.sum_partWeight_eq_sum_mass (Finset.univ.filter fun p => upPort O p ∈ K)
    (fun x hx y hxy => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hK _ hx _ (C.glue_upPort C' hxy))
  unfold glueWeight
  rw [Finset.sum_add_distrib, sum_fibreSum, sum_fibreSum, h1, h2]

/-- The genus of a glued component without kept ports, in terms of its weight. -/
theorem glueGenus_of_forall_keepPort_notMem (C : Cobordism O O') (C' : Cobordism O' O'')
    (K : Finset (Mid O O' O'')) (hK : ∀ x, keepPort O' x ∉ K) :
    C.glueGenus C' K = (1 - C.glueWeight C' K / 2).toNat := by
  have h1 : pointCount K = 0 := by
    unfold pointCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ hi
    exact hK (Sum.inl i) hi
  have h2 : (Finset.univ.filter fun x => keepPort O' x ∈ K) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun x _ hx => hK x hx
  have h3 : circleCount O O'' (∅ : Finset (Port O O'')) = 0 := by
    unfold circleCount
    simp
  unfold glueGenus
  rw [h1, h2, h3]
  simp

end Mass

section Hub

variable {O₀ O₁ O₂ O₃ : Smoothing k}

/-- The ports of three cobordisms `O₀ → O₁ → O₂ → O₃` placed atop each other: the boundary
points, then the loops of the four smoothings. -/
def Hub (O₀ O₁ O₂ O₃ : Smoothing k) : Type :=
  Fin k ⊕ O₀.Loop ⊕ O₁.Loop ⊕ O₂.Loop ⊕ O₃.Loop

/-- Equality of ports of the stack of three is decidable. -/
instance Hub.instDecidableEq (O₀ O₁ O₂ O₃ : Smoothing k) : DecidableEq (Hub O₀ O₁ O₂ O₃) :=
  inferInstanceAs (DecidableEq (Fin k ⊕ O₀.Loop ⊕ O₁.Loop ⊕ O₂.Loop ⊕ O₃.Loop))

/-- The stack of three has finitely many ports. -/
instance Hub.instFintype (O₀ O₁ O₂ O₃ : Smoothing k) : Fintype (Hub O₀ O₁ O₂ O₃) :=
  inferInstanceAs (Fintype (Fin k ⊕ O₀.Loop ⊕ O₁.Loop ⊕ O₂.Loop ⊕ O₃.Loop))

/-- A port of the stack of the two lower cobordisms among the ports of the stack of three. -/
def hubLow (O₃ : Smoothing k) : Mid O₀ O₁ O₂ → Hub O₀ O₁ O₂ O₃
  | Sum.inl i => Sum.inl i
  | Sum.inr (Sum.inl l) => Sum.inr (Sum.inl l)
  | Sum.inr (Sum.inr (Sum.inl l)) => Sum.inr (Sum.inr (Sum.inl l))
  | Sum.inr (Sum.inr (Sum.inr l)) => Sum.inr (Sum.inr (Sum.inr (Sum.inl l)))

/-- A port of the stack of the two upper cobordisms among the ports of the stack of three. -/
def hubUp (O₀ : Smoothing k) : Mid O₁ O₂ O₃ → Hub O₀ O₁ O₂ O₃
  | Sum.inl i => Sum.inl i
  | Sum.inr (Sum.inl l) => Sum.inr (Sum.inr (Sum.inl l))
  | Sum.inr (Sum.inr (Sum.inl l)) => Sum.inr (Sum.inr (Sum.inr (Sum.inl l)))
  | Sum.inr (Sum.inr (Sum.inr l)) => Sum.inr (Sum.inr (Sum.inr (Sum.inr l)))

/-- A port of the stack of the composite of the two lower cobordisms and the third one, among
the ports of the stack of three. -/
def hubLeft (O₁ : Smoothing k) : Mid O₀ O₂ O₃ → Hub O₀ O₁ O₂ O₃
  | Sum.inl i => Sum.inl i
  | Sum.inr (Sum.inl l) => Sum.inr (Sum.inl l)
  | Sum.inr (Sum.inr (Sum.inl l)) => Sum.inr (Sum.inr (Sum.inr (Sum.inl l)))
  | Sum.inr (Sum.inr (Sum.inr l)) => Sum.inr (Sum.inr (Sum.inr (Sum.inr l)))

/-- A port of the stack of the first cobordism and the composite of the two upper ones, among
the ports of the stack of three. -/
def hubRight (O₂ : Smoothing k) : Mid O₀ O₁ O₃ → Hub O₀ O₁ O₂ O₃
  | Sum.inl i => Sum.inl i
  | Sum.inr (Sum.inl l) => Sum.inr (Sum.inl l)
  | Sum.inr (Sum.inr (Sum.inl l)) => Sum.inr (Sum.inr (Sum.inl l))
  | Sum.inr (Sum.inr (Sum.inr l)) => Sum.inr (Sum.inr (Sum.inr (Sum.inr l)))

/-- A port of the composite of the two lower cobordisms has one place in the stack of three. -/
theorem hubLeft_lowPort (q : Port O₀ O₂) :
    hubLeft O₁ (lowPort O₃ q) = hubLow O₃ (keepPort O₁ q) := by
  rcases q with i | l | l <;> rfl

/-- A port of the third cobordism has one place in the stack of three. -/
theorem hubLeft_upPort (p : Port O₂ O₃) :
    hubLeft O₁ (upPort O₀ p) = hubUp O₀ (upPort O₁ p) := by
  rcases p with i | l | l <;> rfl

/-- A port of the composite of the two upper cobordisms has one place in the stack of three. -/
theorem hubRight_upPort (q : Port O₁ O₃) :
    hubRight O₂ (upPort O₀ q) = hubUp O₀ (keepPort O₂ q) := by
  rcases q with i | l | l <;> rfl

/-- A port of the first cobordism has one place in the stack of three. -/
theorem hubRight_lowPort (p : Port O₀ O₁) :
    hubRight O₂ (lowPort O₃ p) = hubLow O₃ (lowPort O₂ p) := by
  rcases p with i | l | l <;> rfl

/-- A port of the second cobordism has one place in the stack of three. -/
theorem hubUp_lowPort (p : Port O₁ O₂) :
    hubUp O₀ (lowPort O₃ p) = hubLow O₃ (upPort O₀ p) := by
  rcases p with i | l | l <;> rfl

/-- A port of the composite of all three has one place in the stack of three. -/
theorem hubRight_keepPort (x : Port O₀ O₃) :
    hubRight O₂ (keepPort O₁ x) = hubLeft O₁ (keepPort O₂ x) := by
  rcases x with i | l | l <;> rfl

/-- Two ports of the stack of three cobordisms lie on the same component of one of them. -/
def hubAdj (C : Cobordism O₀ O₁) (C' : Cobordism O₁ O₂) (C'' : Cobordism O₂ O₃)
    (u v : Hub O₀ O₁ O₂ O₃) : Prop :=
  (∃ p q, u = hubLow O₃ (lowPort O₂ p) ∧ v = hubLow O₃ (lowPort O₂ q) ∧ C.rel.r p q) ∨
    (∃ p q, u = hubLow O₃ (upPort O₀ p) ∧ v = hubLow O₃ (upPort O₀ q) ∧ C'.rel.r p q) ∨
    ∃ p q, u = hubUp O₀ (upPort O₁ p) ∧ v = hubUp O₀ (upPort O₁ q) ∧ C''.rel.r p q

/-- Two ports of the stack of three cobordisms are related when they lie on the same component
of the surface glued from all three. -/
def hubGlue (C : Cobordism O₀ O₁) (C' : Cobordism O₁ O₂) (C'' : Cobordism O₂ O₃) :
    Setoid (Hub O₀ O₁ O₂ O₃) :=
  Relation.EqvGen.setoid (hubAdj C C' C'')

/-- The mass that the three cobordisms carry to a port of the stack of three. -/
noncomputable def hubMass (C : Cobordism O₀ O₁) (C' : Cobordism O₁ O₂) (C'' : Cobordism O₂ O₃)
    (u : Hub O₀ O₁ O₂ O₃) : ℤ :=
  fibreSum (fun p => hubLow O₃ (lowPort O₂ p)) C.mass u +
    fibreSum (fun p => hubLow O₃ (upPort O₀ p)) C'.mass u +
    fibreSum (fun p => hubUp O₀ (upPort O₁ p)) C''.mass u

/-- Composing the two lower cobordisms first is a gluing in two stages with the stack of three
as its hub. -/
theorem isHub_left (C : Cobordism O₀ O₁) (C' : Cobordism O₁ O₂) (C'' : Cobordism O₂ O₃) :
    IsHub (fun x y : Mid O₀ O₂ O₃ => ∃ p ∈ asUp x, ∃ q ∈ asUp y, C''.rel.r p q)
      (C.glueAdj C') (keepPort O₁) (lowPort O₃) (hubLeft O₁) (hubLow O₃) (hubAdj C C' C'') where
  inj_left := by
    rintro (i | l | l | l) (j | l' | l' | l') h <;> first | (cases h; rfl) | cases h
  inj_right := by
    rintro (i | l | l | l) (j | l' | l' | l') h <;> first | (cases h; rfl) | cases h
  comm := hubLeft_lowPort
  cover := by
    rintro (i | l | l | l | l)
    · exact Or.inl ⟨Sum.inl i, rfl⟩
    · exact Or.inl ⟨Sum.inr (Sum.inl l), rfl⟩
    · exact Or.inr ⟨Sum.inr (Sum.inr (Sum.inl l)), rfl⟩
    · exact Or.inl ⟨Sum.inr (Sum.inr (Sum.inl l)), rfl⟩
    · exact Or.inl ⟨Sum.inr (Sum.inr (Sum.inr l)), rfl⟩
  inter := by
    rintro (i | l | l | l) (j | l' | l' | l') h <;>
      first
        | (cases h; exact ⟨Sum.inl _, rfl, rfl⟩)
        | (cases h; exact ⟨Sum.inr (Sum.inl _), rfl, rfl⟩)
        | (cases h; exact ⟨Sum.inr (Sum.inr _), rfl, rfl⟩)
        | cases h
  adj := by
    intro u v
    constructor
    · rintro (⟨p, q, rfl, rfl, h⟩ | ⟨p, q, rfl, rfl, h⟩ | ⟨p, q, rfl, rfl, h⟩)
      · exact Or.inr ⟨_, _, rfl, rfl, Or.inl ⟨p, asLow_lowPort p, q, asLow_lowPort q, h⟩⟩
      · exact Or.inr ⟨_, _, rfl, rfl, Or.inr ⟨p, asUp_upPort p, q, asUp_upPort q, h⟩⟩
      · exact Or.inl ⟨_, _, (hubLeft_upPort p).symm, (hubLeft_upPort q).symm, p, asUp_upPort p,
          q, asUp_upPort q, h⟩
    · rintro (⟨x, y, rfl, rfl, p, hp, q, hq, h⟩ |
        ⟨w, w', rfl, rfl, ⟨p, hp, q, hq, h⟩ | ⟨p, hp, q, hq, h⟩⟩)
      · rw [eq_upPort_of_mem_asUp hp, eq_upPort_of_mem_asUp hq]
        exact Or.inr (Or.inr ⟨p, q, hubLeft_upPort p, hubLeft_upPort q, h⟩)
      · rw [eq_lowPort_of_mem_asLow hp, eq_lowPort_of_mem_asLow hq]
        exact Or.inl ⟨p, q, rfl, rfl, h⟩
      · rw [eq_upPort_of_mem_asUp hp, eq_upPort_of_mem_asUp hq]
        exact Or.inr (Or.inl ⟨p, q, rfl, rfl, h⟩)

/-- Composing the two upper cobordisms first is a gluing in two stages with the stack of three
as its hub. -/
theorem isHub_right (C : Cobordism O₀ O₁) (C' : Cobordism O₁ O₂) (C'' : Cobordism O₂ O₃) :
    IsHub (fun x y : Mid O₀ O₁ O₃ => ∃ p ∈ asLow x, ∃ q ∈ asLow y, C.rel.r p q)
      (C'.glueAdj C'') (keepPort O₂) (upPort O₀) (hubRight O₂) (hubUp O₀) (hubAdj C C' C'') where
  inj_left := by
    rintro (i | l | l | l) (j | l' | l' | l') h <;> first | (cases h; rfl) | cases h
  inj_right := by
    rintro (i | l | l | l) (j | l' | l' | l') h <;> first | (cases h; rfl) | cases h
  comm := hubRight_upPort
  cover := by
    rintro (i | l | l | l | l)
    · exact Or.inl ⟨Sum.inl i, rfl⟩
    · exact Or.inl ⟨Sum.inr (Sum.inl l), rfl⟩
    · exact Or.inl ⟨Sum.inr (Sum.inr (Sum.inl l)), rfl⟩
    · exact Or.inr ⟨Sum.inr (Sum.inr (Sum.inl l)), rfl⟩
    · exact Or.inl ⟨Sum.inr (Sum.inr (Sum.inr l)), rfl⟩
  inter := by
    rintro (i | l | l | l) (j | l' | l' | l') h <;>
      first
        | (cases h; exact ⟨Sum.inl _, rfl, rfl⟩)
        | (cases h; exact ⟨Sum.inr (Sum.inl _), rfl, rfl⟩)
        | (cases h; exact ⟨Sum.inr (Sum.inr _), rfl, rfl⟩)
        | cases h
  adj := by
    intro u v
    constructor
    · rintro (⟨p, q, rfl, rfl, h⟩ | ⟨p, q, rfl, rfl, h⟩ | ⟨p, q, rfl, rfl, h⟩)
      · exact Or.inl ⟨_, _, (hubRight_lowPort p).symm, (hubRight_lowPort q).symm, p,
          asLow_lowPort p, q, asLow_lowPort q, h⟩
      · exact Or.inr ⟨_, _, (hubUp_lowPort p).symm, (hubUp_lowPort q).symm,
          Or.inl ⟨p, asLow_lowPort p, q, asLow_lowPort q, h⟩⟩
      · exact Or.inr ⟨_, _, rfl, rfl, Or.inr ⟨p, asUp_upPort p, q, asUp_upPort q, h⟩⟩
    · rintro (⟨x, y, rfl, rfl, p, hp, q, hq, h⟩ |
        ⟨w, w', rfl, rfl, ⟨p, hp, q, hq, h⟩ | ⟨p, hp, q, hq, h⟩⟩)
      · rw [eq_lowPort_of_mem_asLow hp, eq_lowPort_of_mem_asLow hq]
        exact Or.inl ⟨p, q, hubRight_lowPort p, hubRight_lowPort q, h⟩
      · rw [eq_lowPort_of_mem_asLow hp, eq_lowPort_of_mem_asLow hq]
        exact Or.inr (Or.inl ⟨p, q, hubUp_lowPort p, hubUp_lowPort q, h⟩)
      · rw [eq_upPort_of_mem_asUp hp, eq_upPort_of_mem_asUp hq]
        exact Or.inr (Or.inr ⟨p, q, rfl, rfl, h⟩)

/-- A glued component is a union of classes of the gluing relation. -/
theorem mem_glueCls_of_glue {O O' O'' : Smoothing k} (C : Cobordism O O') (C' : Cobordism O' O'')
    (z : Mid O O' O'') :
    ∀ x ∈ C.glueCls C' z, ∀ y, (C.glue C').r x y → y ∈ C.glueCls C' z := fun _ hx _ hxy =>
  (C.mem_glueCls C').2 ((C.glue C').trans ((C.mem_glueCls C').1 hx) hxy)

variable (C : Cobordism O₀ O₁) (C' : Cobordism O₁ O₂) (C'' : Cobordism O₂ O₃)

/-! ### Composing the two lower cobordisms first -/

/-- The gluing relation of the composite of the two lower cobordisms with the third one is the
second stage of a gluing in two stages. -/
theorem glue_comp_left_iff (x y : Mid O₀ O₂ O₃) :
    ((C.comp C').glue C'').r x y ↔
      EqvGen (stageRel (fun x y : Mid O₀ O₂ O₃ => ∃ p ∈ asUp x, ∃ q ∈ asUp y, C''.rel.r p q)
        (fun _ : Unit => C.glueAdj C') (fun _ => keepPort O₁) fun _ => lowPort O₃) x y := by
  constructor
  · refine EqvGen.mono ?_ x y
    rintro a b (⟨p, hp, q, hq, h⟩ | h)
    · exact Or.inr ⟨(), p, q, eq_lowPort_of_mem_asLow hp, eq_lowPort_of_mem_asLow hq, h⟩
    · exact Or.inl h
  · refine EqvGen.mono ?_ x y
    rintro a b (h | ⟨_, p, q, rfl, rfl, h⟩)
    · exact Or.inr h
    · exact Or.inl ⟨p, asLow_lowPort p, q, asLow_lowPort q, h⟩

/-- The components of the composite, the two lower cobordisms being composed first, are those of
the surface glued from all three. -/
theorem rel_comp_comp_iff (x y : Port O₀ O₃) :
    ((C.comp C').comp C'').rel.r x y ↔
      (hubGlue C C' C'').r (hubLeft O₁ (keepPort O₂ x)) (hubLeft O₁ (keepPort O₂ y)) :=
  (glue_comp_left_iff C C' C'' _ _).trans ((isHub_left C C' C'').eqvGen_left_iff _ _)

/-- The mass on the stack of three, split as for the composition of the two lower cobordisms
first. -/
theorem hubMass_eq_left (u : Hub O₀ O₁ O₂ O₃) :
    hubMass C C' C'' u = fibreSum (hubLeft O₁) (fibreSum (upPort O₀) C''.mass) u +
      fibreSum (hubLow O₃)
        (fun w => fibreSum (lowPort O₂) C.mass w + fibreSum (upPort O₀) C'.mass w) u := by
  rw [fibreSum_add, fibreSum_fibreSum, fibreSum_fibreSum, fibreSum_fibreSum,
    funext (hubLeft_upPort (O₀ := O₀) (O₁ := O₁) (O₂ := O₂) (O₃ := O₃))]
  unfold hubMass
  ring

variable [DecidableRel (hubGlue C C' C'').r]

/-- The mass of a component of the stack of the composite of the two lower cobordisms and the
third one is the mass of its component in the stack of three. -/
theorem sum_glue_comp_left (a : Mid O₀ O₂ O₃) :
    ∑ z ∈ Finset.univ.filter (((C.comp C').glue C'').r a),
        (fibreSum (lowPort O₃) (C.comp C').mass z + fibreSum (upPort O₀) C''.mass z) =
      ∑ u ∈ Finset.univ.filter ((hubGlue C C' C'').r (hubLeft O₁ a)), hubMass C C' C'' u := by
  have hμ : ∀ q : Port O₀ O₂,
      ∑ q' ∈ Finset.univ.filter (fun q' => (C.glue C').r (keepPort O₁ q) (keepPort O₁ q')),
          (C.comp C').mass q' =
        ∑ w ∈ Finset.univ.filter ((C.glue C').r (keepPort O₁ q)),
          (fibreSum (lowPort O₂) C.mass w + fibreSum (upPort O₀) C'.mass w) := by
    intro q
    have h1 := (C.comp C').sum_mass_cls q
    rw [weight_comp, glueWeight_eq_sum _ _ _ (mem_glueCls_of_glue C C' _)] at h1
    exact h1
  have key := (isHub_left C C' C'').sum_left_eq (sV := (C.comp C').glue C'') (sW := C.glue C')
    (sB := hubGlue C C' C'') (glue_comp_left_iff C C' C'') (fun _ _ => Iff.rfl)
    (fun _ _ => Iff.rfl) (fibreSum (upPort O₀) C''.mass)
    (fun w => fibreSum (lowPort O₂) C.mass w + fibreSum (upPort O₀) C'.mass w)
    (C.comp C').mass hμ a
  rw [Finset.sum_congr rfl fun z _ => add_comm (fibreSum (lowPort O₃) (C.comp C').mass z) _, key]
  exact Finset.sum_congr rfl fun u _ => (hubMass_eq_left C C' C'' u).symm

/-- The weight of a component of the composite, the two lower cobordisms being composed first,
is the mass of its component in the stack of three. -/
theorem weight_comp_comp (x : Port O₀ O₃) :
    ((C.comp C').comp C'').weight x =
      ∑ u ∈ Finset.univ.filter ((hubGlue C C' C'').r (hubLeft O₁ (keepPort O₂ x))),
        hubMass C C' C'' u := by
  rw [weight_comp, glueWeight_eq_sum _ _ _ (mem_glueCls_of_glue (C.comp C') C'' _)]
  exact sum_glue_comp_left C C' C'' _

/-- The closed components of the composite, the two lower cobordisms being composed first: those
of the three cobordisms, and the components of the surface glued from all three that meet neither
the bottom nor the top smoothing nor a vertical line. -/
theorem closed_comp_comp :
    ((C.comp C').comp C'').closed = C.closed + C'.closed + C''.closed +
      (((Finset.univ.image fun u => Finset.univ.filter ((hubGlue C C' C'').r u)).filter
        fun K => ∀ o, hubLeft O₁ (keepPort O₂ o) ∉ K).val.map
        fun K => (1 - (∑ u ∈ K, hubMass C C' C'' u) / 2).toNat) := by
  have key := (isHub_left C C' C'').map_classes_add (sV := (C.comp C').glue C'')
    (sW := C.glue C') (sB := hubGlue C C' C'') (glue_comp_left_iff C C' C'') (fun _ _ => Iff.rfl)
    (fun _ _ => Iff.rfl) (keepPort O₂) ((C.comp C').glueGenus C'') (C.glueGenus C')
    (fun K => (1 - (∑ u ∈ K, hubMass C C' C'' u) / 2).toNat)
    (fun a ha => by
      rw [glueGenus_of_forall_keepPort_notMem _ _ _ ha,
        glueWeight_eq_sum (C.comp C') C'' (Finset.univ.filter (((C.comp C').glue C'').r a))
          (mem_glueCls_of_glue (C.comp C') C'' a),
        sum_glue_comp_left C C' C'' a])
    (fun w hw => by
      have hw₀ : ¬ ∃ q, EqvGen (C.glueAdj C') (keepPort O₁ q) w := by
        rintro ⟨q, hq⟩
        exact hw q (Finset.mem_filter.2 ⟨Finset.mem_univ _, (C.glue C').symm hq⟩)
      have h1 := (isHub_left C C' C'').sum_right_eq (sW := C.glue C') (sB := hubGlue C C' C'')
        (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fibreSum (upPort O₀) C''.mass)
        (fun w => fibreSum (lowPort O₂) C.mass w + fibreSum (upPort O₀) C'.mass w) hw₀
      rw [glueGenus_of_forall_keepPort_notMem _ _ _ hw,
        glueWeight_eq_sum C C' (Finset.univ.filter ((C.glue C').r w))
          (mem_glueCls_of_glue C C' w), h1]
      exact congrArg (fun t : ℤ => (1 - t / 2).toNat)
        (Finset.sum_congr rfl fun u _ => (hubMass_eq_left C C' C'' u).symm))
  have h5 : ∀ a b c nw nv : Multiset ℕ, a + b + nw + c + nv = a + b + c + (nw + nv) :=
    fun a b c nw nv => by rw [add_right_comm (a + b) nw c, add_assoc]
  rw [← key]
  exact h5 _ _ _ _ _

/-! ### Composing the two upper cobordisms first -/

omit [DecidableRel (hubGlue C C' C'').r] in
/-- The gluing relation of the first cobordism with the composite of the two upper ones is the
second stage of a gluing in two stages. -/
theorem glue_comp_right_iff (x y : Mid O₀ O₁ O₃) :
    (C.glue (C'.comp C'')).r x y ↔
      EqvGen (stageRel (fun x y : Mid O₀ O₁ O₃ => ∃ p ∈ asLow x, ∃ q ∈ asLow y, C.rel.r p q)
        (fun _ : Unit => C'.glueAdj C'') (fun _ => keepPort O₂) fun _ => upPort O₀) x y := by
  constructor
  · refine EqvGen.mono ?_ x y
    rintro a b (h | ⟨p, hp, q, hq, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨(), p, q, eq_upPort_of_mem_asUp hp, eq_upPort_of_mem_asUp hq, h⟩
  · refine EqvGen.mono ?_ x y
    rintro a b (h | ⟨_, p, q, rfl, rfl, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨p, asUp_upPort p, q, asUp_upPort q, h⟩

omit [DecidableRel (hubGlue C C' C'').r] in
/-- The components of the composite, the two upper cobordisms being composed first, are those of
the surface glued from all three. -/
theorem rel_comp_comp_iff' (x y : Port O₀ O₃) :
    (C.comp (C'.comp C'')).rel.r x y ↔
      (hubGlue C C' C'').r (hubLeft O₁ (keepPort O₂ x)) (hubLeft O₁ (keepPort O₂ y)) := by
  rw [← hubRight_keepPort, ← hubRight_keepPort]
  exact (glue_comp_right_iff C C' C'' _ _).trans ((isHub_right C C' C'').eqvGen_left_iff _ _)

omit [DecidableRel (hubGlue C C' C'').r] in
/-- The mass on the stack of three, split as for the composition of the two upper cobordisms
first. -/
theorem hubMass_eq_right (u : Hub O₀ O₁ O₂ O₃) :
    hubMass C C' C'' u = fibreSum (hubRight O₂) (fibreSum (lowPort O₃) C.mass) u +
      fibreSum (hubUp O₀)
        (fun w => fibreSum (lowPort O₃) C'.mass w + fibreSum (upPort O₁) C''.mass w) u := by
  rw [fibreSum_add, fibreSum_fibreSum, fibreSum_fibreSum, fibreSum_fibreSum,
    funext (hubRight_lowPort (O₀ := O₀) (O₁ := O₁) (O₂ := O₂) (O₃ := O₃)),
    funext (hubUp_lowPort (O₀ := O₀) (O₁ := O₁) (O₂ := O₂) (O₃ := O₃))]
  unfold hubMass
  ring

/-- The mass of a component of the stack of the first cobordism and the composite of the two
upper ones is the mass of its component in the stack of three. -/
theorem sum_glue_comp_right (a : Mid O₀ O₁ O₃) :
    ∑ z ∈ Finset.univ.filter ((C.glue (C'.comp C'')).r a),
        (fibreSum (lowPort O₃) C.mass z + fibreSum (upPort O₀) (C'.comp C'').mass z) =
      ∑ u ∈ Finset.univ.filter ((hubGlue C C' C'').r (hubRight O₂ a)), hubMass C C' C'' u := by
  have hμ : ∀ q : Port O₁ O₃,
      ∑ q' ∈ Finset.univ.filter (fun q' => (C'.glue C'').r (keepPort O₂ q) (keepPort O₂ q')),
          (C'.comp C'').mass q' =
        ∑ w ∈ Finset.univ.filter ((C'.glue C'').r (keepPort O₂ q)),
          (fibreSum (lowPort O₃) C'.mass w + fibreSum (upPort O₁) C''.mass w) := by
    intro q
    have h1 := (C'.comp C'').sum_mass_cls q
    rw [weight_comp, glueWeight_eq_sum _ _ _ (mem_glueCls_of_glue C' C'' _)] at h1
    exact h1
  have key := (isHub_right C C' C'').sum_left_eq (sV := C.glue (C'.comp C''))
    (sW := C'.glue C'') (sB := hubGlue C C' C'') (glue_comp_right_iff C C' C'')
    (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fibreSum (lowPort O₃) C.mass)
    (fun w => fibreSum (lowPort O₃) C'.mass w + fibreSum (upPort O₁) C''.mass w)
    (C'.comp C'').mass hμ a
  rw [key]
  exact Finset.sum_congr rfl fun u _ => (hubMass_eq_right C C' C'' u).symm

/-- The weight of a component of the composite, the two upper cobordisms being composed first,
is the mass of its component in the stack of three. -/
theorem weight_comp_comp' (x : Port O₀ O₃) :
    (C.comp (C'.comp C'')).weight x =
      ∑ u ∈ Finset.univ.filter ((hubGlue C C' C'').r (hubLeft O₁ (keepPort O₂ x))),
        hubMass C C' C'' u := by
  rw [weight_comp, glueWeight_eq_sum _ _ _ (mem_glueCls_of_glue C (C'.comp C'') _),
    ← hubRight_keepPort]
  exact sum_glue_comp_right C C' C'' _

/-- The closed components of the composite, the two upper cobordisms being composed first: those
of the three cobordisms, and the components of the surface glued from all three that meet neither
the bottom nor the top smoothing nor a vertical line. -/
theorem closed_comp_comp' :
    (C.comp (C'.comp C'')).closed = C.closed + C'.closed + C''.closed +
      (((Finset.univ.image fun u => Finset.univ.filter ((hubGlue C C' C'').r u)).filter
        fun K => ∀ o, hubLeft O₁ (keepPort O₂ o) ∉ K).val.map
        fun K => (1 - (∑ u ∈ K, hubMass C C' C'' u) / 2).toNat) := by
  have key := (isHub_right C C' C'').map_classes_add (sV := C.glue (C'.comp C''))
    (sW := C'.glue C'') (sB := hubGlue C C' C'') (glue_comp_right_iff C C' C'')
    (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (keepPort O₁) (C.glueGenus (C'.comp C''))
    (C'.glueGenus C'') (fun K => (1 - (∑ u ∈ K, hubMass C C' C'' u) / 2).toNat)
    (fun a ha => by
      rw [glueGenus_of_forall_keepPort_notMem _ _ _ ha,
        glueWeight_eq_sum C (C'.comp C'') (Finset.univ.filter ((C.glue (C'.comp C'')).r a))
          (mem_glueCls_of_glue C (C'.comp C'') a),
        sum_glue_comp_right C C' C'' a])
    (fun w hw => by
      have hw₀ : ¬ ∃ q, EqvGen (C'.glueAdj C'') (keepPort O₂ q) w := by
        rintro ⟨q, hq⟩
        exact hw q (Finset.mem_filter.2 ⟨Finset.mem_univ _, (C'.glue C'').symm hq⟩)
      have h1 := (isHub_right C C' C'').sum_right_eq (sW := C'.glue C'')
        (sB := hubGlue C C' C'') (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
        (fibreSum (lowPort O₃) C.mass)
        (fun w => fibreSum (lowPort O₃) C'.mass w + fibreSum (upPort O₁) C''.mass w) hw₀
      rw [glueGenus_of_forall_keepPort_notMem _ _ _ hw,
        glueWeight_eq_sum C' C'' (Finset.univ.filter ((C'.glue C'').r w))
          (mem_glueCls_of_glue C' C'' w), h1]
      exact congrArg (fun t : ℤ => (1 - t / 2).toNat)
        (Finset.sum_congr rfl fun u _ => (hubMass_eq_right C C' C'' u).symm))
  simp only [hubRight_keepPort] at key
  have h5 : ∀ a b c nw nv : Multiset ℕ, a + (b + c + nw) + nv = a + b + c + (nw + nv) :=
    fun a b c nw nv => by
      rw [← add_assoc a (b + c) nw, ← add_assoc a b c, add_assoc (a + b + c) nw nv]
  rw [← key]
  exact h5 _ _ _ _ _

omit [DecidableRel (hubGlue C C' C'').r] in
/-- **Composition of cobordisms is associative.**  Both composites are the surface glued from
all three cobordisms at once: they have its components, their genera are read off from the same
weights, and their closed components are those of the three cobordisms together with the
components of the glued surface that meet neither the bottom nor the top smoothing nor a
vertical line. -/
theorem comp_assoc : (C.comp C').comp C'' = C.comp (C'.comp C'') := by
  classical
  have hrel : ∀ x y, ((C.comp C').comp C'').rel.r x y ↔ (C.comp (C'.comp C'')).rel.r x y :=
    fun x y => (rel_comp_comp_iff C C' C'' x y).trans (rel_comp_comp_iff' C C' C'' x y).symm
  refine ext_of_weight hrel (fun x => ?_) ?_
  · rw [weight_comp_comp, weight_comp_comp']
  · rw [closed_comp_comp, closed_comp_comp']

end Hub

end Cobordism

end BarNatan
