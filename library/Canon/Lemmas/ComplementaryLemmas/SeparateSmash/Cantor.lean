import Canon.Lemmas.ComplementaryLemmas.SeparateSmash.Modules
import Canon.Lemmas.ComplementaryLemmas.SpectrumEquivalence

/-!
# A relative smash product that does not keep weak equivalences

In the model of separate continuity let `A` be the discrete monoid `{0, 1, s, s², …}`. The shift
makes the Cantor space `T` of sequences of bits a left module over `A`, and likewise the discrete
space `Tᵈ` of the same sequences. The identity `Tᵈ → T` is a weak equivalence, because both spaces
are totally disconnected. Let `E = S⁰` be the right module on which `s` acts trivially. Then no path
joins the classes of the two constant sequences in `E ∧_A Tᵈ`, while `E ∧_A T` is indiscrete,
because all classes are dense. So `E ∧_A −` does not keep this weak equivalence.

## Main results

* `ComplementaryLemmas.SeparateSmash.Cantor.isWeakEquivalence_fromDiscrete`
* `ComplementaryLemmas.SeparateSmash.Cantor.not_isWeakEquivalence_relSmashMap`
* `ComplementaryLemmas.SeparateSmash.Cantor.Q_map_ne`: two maps of modules `Tᵈ → S⁰` with different images
  in the derived category.
-/

universe u v

open CategoryTheory CategoryTheory.Limits CoordinateFree Topology DeltaGeneratedQuillen
open scoped Topology.Homotopy

namespace ComplementaryLemmas.SeparateSmash

/-- A continuous map from a connected space to a totally disconnected one is constant. -/
theorem eq_of_totallyDisconnectedSpace {Z : Type u} {X : Type v} [TopologicalSpace Z]
    [PreconnectedSpace Z] [TopologicalSpace X] [TotallyDisconnectedSpace X] (g : C(Z, X))
    (a b : Z) : g a = g b :=
  (isPreconnected_range g.continuous).subsingleton ⟨a, rfl⟩ ⟨b, rfl⟩

/-- A continuous bijection of totally disconnected spaces is bijective on path components and on all
homotopy groups. -/
theorem isPiBijective_of_totallyDisconnectedSpace {X Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] [TotallyDisconnectedSpace X] [TotallyDisconnectedSpace Y] [Nonempty X]
    {f : C(X, Y)} (hf : Function.Bijective f) : IsPiBijective f := by
  refine SpectrumEquivalence.isPiBijective_of_forall_piMap fun n x => ⟨fun p q => ?_, fun r => ?_⟩
  · induction p using Quotient.inductionOn' with | _ p
    induction q using Quotient.inductionOn' with | _ q
    intro h
    obtain ⟨H⟩ := Quotient.exact' h
    refine congrArg Quotient.mk'' (Subtype.ext (ContinuousMap.ext fun t => hf.1 ?_))
    have := eq_of_totallyDisconnectedSpace H.toContinuousMap (0, t) (1, t)
    exact (H.apply_zero t).symm.trans (this.trans (H.apply_one t))
  · induction r using Quotient.inductionOn' with | _ r
    obtain ⟨c, hc⟩ := hf.2 (r 0)
    refine ⟨Quotient.mk'' ⟨.const _ c, fun t ht => hf.1 ?_⟩, congrArg Quotient.mk''
      (Subtype.ext (ContinuousMap.ext fun t => ?_))⟩
    · exact hc.trans ((eq_of_totallyDisconnectedSpace r.1 0 t).trans (r.2 t ht))
    · exact hc.trans (eq_of_totallyDisconnectedSpace r.1 0 t)

noncomputable section

namespace Cantor

/-- The discrete monoid `{0, 1, s, s², …}`. -/
def Shifts : Type := WithZero (Multiplicative ℕ)

instance : MonoidWithZero Shifts := inferInstanceAs (MonoidWithZero (WithZero (Multiplicative ℕ)))

instance : TopologicalSpace Shifts := ⊥

instance : DiscreteTopology Shifts := ⟨rfl⟩

/-- The power `sⁿ` of the shift. -/
def shift (n : ℕ) : Shifts := some (Multiplicative.ofAdd n)

/-- Every element is `0` or a power of the shift. -/
theorem Shifts.ind {p : Shifts → Prop} (h₀ : p 0) (h : ∀ n, p (shift n)) : ∀ a, p a
  | none => h₀
  | some n => h n.toAdd

/-- The case distinction between `0` and the powers of the shift. -/
def Shifts.cases {Z : Type} (z : Z) (f : ℕ → Z) (a : Shifts) : Z :=
  Option.elim a z fun n => f n.toAdd

/-- The element `sⁿ` shifts a sequence by `n` places, `0` sends it to the constant sequence. -/
def act (a : Shifts) (x : ℕ → Bool) : ℕ → Bool :=
  a.cases (fun _ => false) fun n i => x (i + n)

/-- The shifts act. -/
theorem act_mul (a b : Shifts) (x : ℕ → Bool) : act (a * b) x = act a (act b x) := by
  induction a using Shifts.ind with
  | h₀ => exact congrArg (fun c => act c x) (zero_mul b)
  | h m =>
    induction b using Shifts.ind with
    | h₀ => exact congrArg (fun c => act c x) (mul_zero (shift m))
    | h n => exact funext fun i => congrArg x (add_assoc i m n).symm

/-- The Cantor space of sequences of bits, with the shift, as a left module. -/
def cantor : (alg Shifts).Mod :=
  lmod (X := ℕ → Bool) (x₀ := fun _ => false) act
    (Shifts.ind continuous_const fun n => continuous_pi fun i => continuous_apply (i + n))
    (fun _ => rfl) (fun _ => rfl) (Shifts.ind rfl fun _ => rfl) act_mul

/-- The sequences of bits as a discrete space. -/
def Seq : Type := ℕ → Bool

instance : TopologicalSpace Seq := ⊥

instance : DiscreteTopology Seq := ⟨rfl⟩

instance : Inhabited Seq := ⟨fun _ => false⟩

/-- The discrete space of sequences of bits, with the shift, as a left module. -/
def discreteCantor : (alg Shifts).Mod :=
  lmod (X := Seq) (x₀ := fun _ => false) act (fun _ => continuous_of_discreteTopology)
    (fun _ => rfl) (fun _ => rfl) (Shifts.ind rfl fun _ => rfl) act_mul

/-- The identity from the discrete space of sequences to the Cantor space, a map of modules. -/
def fromDiscrete : discreteCantor ⟶ cantor :=
  ObjectProperty.homMk
    { hom := homMk (M := spc Seq fun _ => false) (N := spc (ℕ → Bool) fun _ => false) id
        continuous_of_discreteTopology rfl
      comm := hom_ext_sm (M := monObj Shifts) (N := spc Seq fun _ => false) fun _ _ => rfl }

/-- The identity from the discrete space of sequences to the Cantor space is a weak equivalence. -/
theorem isWeakEquivalence_fromDiscrete :
    LSmashStructure.SAlgebra.Mod.weakEquivalences (alg Shifts) fromDiscrete :=
  (SpectrumEquivalence.isWeakEquivalence_iff _).2 fun V => by
    obtain rfl : V = BasedSetModel.V0 := Subsingleton.elim _ _
    exact isPiBijective_of_totallyDisconnectedSpace (X := Seq) (Y := ℕ → Bool)
      Function.bijective_id

/-! ### The smash product over the monoid -/

section RelSmash

open LSmashStructure.SAlgebra

variable {A : Type} [MonoidWithZero A] [TopologicalSpace A] [DiscreteTopology A]

/-- Every point of `E ∧_A N` comes from `E ∧ N`. -/
theorem surjective_relSmashπ (E : (alg A).RightMod) (N : (alg A).Mod) :
    Function.Surjective (fn (relSmashπ E N)) := by
  intro y
  let c := coeqCofork ((separateSmash.smash.map E.ract).app N.obj.carrier)
    ((separateSmash.assoc E.carrier (alg A).carrier.obj N.obj.carrier).hom ≫
      (separateSmash.smash.obj E.carrier).map N.obj.act)
  let e : relSmash E N ⟶ c.pt := coequalizer.desc c.π c.condition
  let e' : c.pt ⟶ relSmash E N := Cofork.IsColimit.desc (coeqIsColimit _ _) (relSmashπ E N)
    (relSmashπ_condition E N)
  have hπ : c.π ≫ e' = relSmashπ E N := Cofork.IsColimit.π_desc' _ _ _
  have h : e ≫ e' = 𝟙 _ := relSmash_hom_ext (by
    have h₁ : relSmashπ E N ≫ e = c.π := coequalizer.π_desc _ _
    rw [← Category.assoc, h₁, Category.comp_id, hπ])
  obtain ⟨z, hz⟩ := Quot.exists_rep (fn e y)
  refine ⟨z, ?_⟩
  have h₁ : fn (relSmashπ E N) z = fn e' (fn e y) :=
    (congrArg (fun k => fn k z) hπ).symm.trans (congrArg (fn e') hz)
  exact h₁.trans (congrArg (fun k => fn k y) h)

/-- The element `1` for the powers of the shift, and `0` for `0`. -/
def Shifts.isShift (a : Shifts) : Bool := a.cases false fun _ => true

/-- Products of powers of the shift are powers of the shift, all others are `0`. -/
theorem Shifts.isShift_mul (a b : Shifts) : (a * b).isShift = (a.isShift && b.isShift) := by
  induction a using Shifts.ind with
  | h₀ => exact congrArg Shifts.isShift (zero_mul b)
  | h m =>
    induction b using Shifts.ind with
    | h₀ => exact congrArg Shifts.isShift (mul_zero (shift m))
    | h n => rfl

/-- The right module `S⁰` on which the shift acts trivially. -/
def trivialRight : (alg Shifts).RightMod :=
  rmod (X := Bool) (x₀ := false) (fun b a => b && a.isShift)
    (fun _ => continuous_of_discreteTopology) (fun b => b.and_false) (fun b => b.and_true)
    (fun _ => rfl) fun x a b => by rw [Shifts.isShift_mul, Bool.and_assoc]

/-- The class of `1 ∧ x` in `S⁰ ∧_A N`. -/
def cls (N : (alg Shifts).Mod) (x : car N.obj.carrier) : car (relSmash trivialRight N) :=
  fn (relSmashπ trivialRight N) (sm (M := sphere) true x)

/-- The class of `1 ∧ x` depends continuously on `x`. -/
theorem continuous_cls (N : (alg Shifts).Mod) : Continuous (cls N) :=
  (continuous_fn (relSmashπ trivialRight N)).comp (continuous_sm_right (M := sphere) true)

/-- Every point of `S⁰ ∧_A N` is the class of `1 ∧ x` for some `x`. -/
theorem surjective_cls (N : (alg Shifts).Mod) : Function.Surjective (cls N) := by
  intro y
  obtain ⟨z, rfl⟩ := surjective_relSmashπ trivialRight N y
  induction z using SmPt.ind (M := sphere) (N := N.obj.carrier) with | h b x
  cases b with
  | true => exact ⟨x, rfl⟩
  | false =>
    exact ⟨pt N.obj.carrier, congrArg (fn (relSmashπ trivialRight N))
      ((sm_pt_right (M := sphere) true).trans (sm_pt_left (M := sphere) x).symm)⟩

/-- Shifted points have the same class. -/
theorem cls_act (N : (alg Shifts).Mod) (n : ℕ) (x : car N.obj.carrier) :
    cls N (fn N.obj.act (sm (M := monObj Shifts) (shift n) x)) = cls N x :=
  (congrArg (fun k : smObj (smObj sphere (monObj Shifts)) N.obj.carrier ⟶ relSmash trivialRight N =>
    fn k (sm (M := smObj sphere (monObj Shifts)) (sm (M := sphere) true (shift n)) x))
      (relSmashπ_condition trivialRight N)).symm

/-- All classes of sequences in `S⁰ ∧_A T` are inseparable, since shifting reaches every sequence
from every open set. -/
theorem inseparable_cls (x y : ℕ → Bool) : Inseparable (cls cantor x) (cls cantor y) := by
  have key : ∀ (x y : ℕ → Bool) (U : Set (car (relSmash trivialRight cantor))), IsOpen U →
      cls cantor x ∈ U → cls cantor y ∈ U := by
    intro x y U hU hx
    have hW : IsOpen (X := ℕ → Bool) (cls cantor ⁻¹' U) := hU.preimage (continuous_cls cantor)
    obtain ⟨I, u, hu, hI⟩ := isOpen_pi_iff.1 hW x hx
    obtain ⟨n, hn⟩ := I.bddAbove
    let z : ℕ → Bool := fun i => if i ≤ n then x i else y (i - (n + 1))
    have hz : cls cantor z ∈ U := hI fun i hi => by
      have : z i = x i := if_pos (hn hi)
      rw [this]
      exact (hu i hi).2
    have hy : act (shift (n + 1)) z = y := funext fun i => by
      have : ¬ i + (n + 1) ≤ n := by omega
      exact (if_neg this).trans (congrArg y (Nat.add_sub_cancel i (n + 1)))
    have := cls_act cantor (n + 1) z
    rw [← hy]
    exact this ▸ hz
  exact inseparable_iff_forall_isOpen.2 fun U hU => ⟨key x y U hU, key y x U hU⟩

/-- `S⁰ ∧_A T` is indiscrete. -/
theorem indiscreteTopology_relSmash_cantor :
    IndiscreteTopology (car (relSmash trivialRight cantor)) :=
  .of_forall_inseparable fun a b => by
    obtain ⟨x, rfl⟩ := surjective_cls cantor a
    obtain ⟨y, rfl⟩ := surjective_cls cantor b
    exact inseparable_cls x y

open Classical in
/-- The function that tells whether a sequence is true from some place on. -/
def eventuallyTrue (x : ℕ → Bool) : Bool := decide (∃ n, ∀ i ≥ n, x i = true)

open Classical in
/-- Shifting a sequence does not change whether it is true from some place on. -/
theorem eventuallyTrue_act (a : Shifts) (x : ℕ → Bool) :
    eventuallyTrue (act a x) = (a.isShift && eventuallyTrue x) := by
  induction a using Shifts.ind with
  | h₀ => exact decide_eq_false fun ⟨n, hn⟩ => Bool.noConfusion (hn n le_rfl)
  | h n =>
    refine (decide_eq_decide.2 ⟨fun ⟨m, hm⟩ => ⟨m + n, fun i hi => ?_⟩, fun ⟨m, hm⟩ =>
      ⟨m, fun i hi => hm (i + n) (by omega)⟩⟩).trans (Bool.true_and _).symm
    have h : x (i - n + n) = true := hm (i - n) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at h

/-- The map `S⁰ ∧_A Tᵈ → S⁰` that tells whether a sequence is true from some place on. -/
def relSmashEventually : relSmash trivialRight discreteCantor ⟶ sphere :=
  coequalizer.desc (smDescHom (M := sphere) (N := spc Seq fun _ => false) (P := sphere)
    (fun b x => b && eventuallyTrue x) (fun _ => rfl)
    (fun b => (congrArg (b && ·) (eventuallyTrue_act 0 fun _ => false)).trans b.and_false)
    (fun _ => continuous_of_discreteTopology) fun _ => continuous_of_discreteTopology)
    (hom_ext_sm (M := smObj sphere (monObj Shifts)) (N := spc Seq fun _ => false)
      (SmPt.ind fun b a x => (Bool.and_assoc b (Shifts.isShift a) (eventuallyTrue x)).trans
        (congrArg (b && ·) (eventuallyTrue_act a x).symm)))

/-- The value of `relSmashEventually` at the class of a sequence. -/
theorem relSmashEventually_cls (x : Seq) :
    fn relSmashEventually (cls discreteCantor x) = eventuallyTrue x :=
  congrArg (fun k : smObj sphere (spc Seq fun _ => false) ⟶ sphere =>
    fn k (sm (M := sphere) true x)) (coequalizer.π_desc _ _)

open Classical in
/-- A constant sequence is true from some place on exactly if it is true. -/
theorem eventuallyTrue_const (b : Bool) : eventuallyTrue (fun _ => b) = b := by
  cases b
  · exact decide_eq_false fun ⟨n, hn⟩ => Bool.noConfusion (hn n le_rfl)
  · exact decide_eq_true ⟨0, fun _ _ => rfl⟩

/-- Points of the discrete space `S⁰` that are joined by a path are equal. -/
theorem eq_of_joined {a b : Bool} (h : Joined a b) : a = b := by
  obtain ⟨p⟩ := h
  exact p.source.symm.trans ((eq_of_totallyDisconnectedSpace p.toContinuousMap 0 1).trans p.target)

/-- `(E ∧_A g)[e ∧ x] = [e ∧ g(x)]`, for points of `E ∧ M`. -/
theorem fn_relSmashMap (E : (alg A).RightMod) {M N : (alg A).Mod} (g : M ⟶ N)
    (z : car ((separateSmash.smash.obj E.carrier).obj M.obj.carrier)) :
    fn (relSmashMap E g) (fn (relSmashπ E M) z) =
      fn (relSmashπ E N) (fn ((separateSmash.smash.obj E.carrier).map g.hom.hom) z) := by
  rw [← fn_comp, relSmashπ_relSmashMap, fn_comp]

/-- `(E ∧ g)(e ∧ x) = e ∧ g(x)`. -/
theorem fn_smash_map (E M N : Space) (g : M ⟶ N) (b : car E) (x : car M) :
    fn ((separateSmash.smash.obj E).map g) (sm b x) = sm b (fn g x) := rfl

/-- `(S⁰ ∧_A g)[1 ∧ x] = [1 ∧ g(x)]`. -/
theorem relSmashMap_cls {M N : (alg Shifts).Mod} (g : M ⟶ N) (x : car M.obj.carrier) :
    fn (relSmashMap trivialRight g) (cls M x) = cls N (fn g.hom.hom x) :=
  (fn_relSmashMap trivialRight g _).trans
    (congrArg (fn (relSmashπ trivialRight N)) (fn_smash_map sphere _ _ g.hom.hom true x))

/-- In `S⁰ ∧_A Tᵈ` no path joins the classes of the two constant sequences. -/
theorem not_joined_cls :
    ¬ Joined (cls discreteCantor fun _ => true) (cls discreteCantor fun _ => false) := by
  intro h
  have h₁ := eq_of_joined (h.map (continuous_fn relSmashEventually))
  rw [relSmashEventually_cls fun _ => true, relSmashEventually_cls fun _ => false,
    eventuallyTrue_const, eventuallyTrue_const] at h₁
  exact Bool.noConfusion h₁

/-- In `S⁰ ∧_A T` a path joins the images of these classes. -/
theorem joined_map_cls :
    Joined (fn (relSmashMap trivialRight fromDiscrete) (cls discreteCantor fun _ => true))
      (fn (relSmashMap trivialRight fromDiscrete) (cls discreteCantor fun _ => false)) := by
  rw [relSmashMap_cls fromDiscrete fun _ => true, relSmashMap_cls fromDiscrete fun _ => false]
  exact ((inseparable_cls (fun _ => true) fun _ => false).joinedIn (Set.mem_univ _)
    (Set.mem_univ _)).joined

/-- The map `S⁰ ∧_A Tᵈ → S⁰ ∧_A T` that the identity of the sequences induces is no weak
equivalence, although the identity is one. -/
theorem not_isWeakEquivalence_relSmashMap :
    ¬ Spectrum.IsWeakEquivalence (relSmashMap trivialRight fromDiscrete).f := fun h =>
  not_joined_cls (Quotient.exact (((SpectrumEquivalence.isWeakEquivalence_iff _).1 h
    BasedSetModel.V0).1.1 (Quotient.sound joined_map_cls)))

end RelSmash

/-! ### Path components in the derived category -/

section Pi0

open LSmashStructure.SAlgebra

variable (A : Type) [MonoidWithZero A] [TopologicalSpace A] [DiscreteTopology A]

/-- The set of path components of a module. -/
def pi0 : (alg A).Mod ⥤ Type where
  obj M := ZerothHomotopy (car M.obj.carrier)
  map f := TypeCat.ofHom (pi0Map ⟨fn f.hom.hom, continuous_fn _⟩)
  map_id _ := ConcreteCategory.ext (TypeCat.Fun.ext (funext (ZerothHomotopy.rec fun _ => rfl)))
  map_comp _ _ := ConcreteCategory.ext (TypeCat.Fun.ext (funext (ZerothHomotopy.rec fun _ => rfl)))

/-- Weak equivalences are bijective on path components. -/
theorem pi0_isInvertedBy : (Mod.weakEquivalences (alg A)).IsInvertedBy (pi0 A) := fun _ _ _ h =>
  (isIso_iff_bijective _).2 ((SpectrumEquivalence.isWeakEquivalence_iff _).1 h BasedSetModel.V0).1

variable {A}

/-- Maps of modules with the same image in the derived category agree on path components. -/
theorem pi0_map_eq {M N : (alg A).Mod} {f g : M ⟶ N}
    (h : (Mod.weakEquivalences (alg A)).Q.map f = (Mod.weakEquivalences (alg A)).Q.map g) :
    (pi0 A).map f = (pi0 A).map g := by
  let e := Localization.fac (pi0 A) (pi0_isInvertedBy A) (Mod.weakEquivalences (alg A)).Q
  rw [← NatIso.naturality_1 e f, ← NatIso.naturality_1 e g]
  simp only [Functor.comp_map, h]

end Pi0

/-- The left module `S⁰` on which the shift acts trivially. -/
def trivialLeft : (alg Shifts).Mod :=
  lmod (X := Bool) (x₀ := false) (fun a b => a.isShift && b)
    (fun _ => continuous_of_discreteTopology) (fun _ => rfl) (fun _ => rfl)
    (fun a => a.isShift.and_false) fun a b x => by rw [Shifts.isShift_mul, Bool.and_assoc]

/-- The map of modules `Tᵈ → S⁰` that tells whether a sequence is true from some place on. -/
def eventually : discreteCantor ⟶ trivialLeft :=
  ObjectProperty.homMk
    { hom := homMk (M := spc Seq fun _ => false) (N := sphere) eventuallyTrue
        continuous_of_discreteTopology (eventuallyTrue_const false)
      comm := hom_ext_sm (M := monObj Shifts) (N := spc Seq fun _ => false) fun a x =>
        (eventuallyTrue_act a x).symm }

/-- The map of modules `Tᵈ → S⁰` that sends all sequences to the base point. -/
def zeroMap : discreteCantor ⟶ trivialLeft :=
  ObjectProperty.homMk
    { hom := homMk (M := spc Seq fun _ => false) (N := sphere) (fun _ => false)
        continuous_of_discreteTopology rfl
      comm := hom_ext_sm (M := monObj Shifts) (N := spc Seq fun _ => false) fun a _ =>
        a.isShift.and_false }

/-- The two maps of modules `Tᵈ → S⁰` have different images in the derived category. -/
theorem Q_map_ne : (LSmashStructure.SAlgebra.Mod.weakEquivalences (alg Shifts)).Q.map eventually ≠
    (LSmashStructure.SAlgebra.Mod.weakEquivalences (alg Shifts)).Q.map zeroMap := by
  intro h
  have h₁ : ZerothHomotopy.mk (eventuallyTrue fun _ => true) = ZerothHomotopy.mk false :=
    congrArg (fun k : (pi0 Shifts).obj discreteCantor ⟶ (pi0 Shifts).obj trivialLeft =>
      k (ZerothHomotopy.mk fun _ => true)) (pi0_map_eq h)
  rw [eventuallyTrue_const] at h₁
  exact Bool.noConfusion (eq_of_joined (Quotient.exact h₁))

end Cantor

end

end ComplementaryLemmas.SeparateSmash
