import Canon.BarNatan.Cob3
import Canon.Lemmas.BarNatan.KhovanovMatrix
import Canon.Lemmas.BarNatan.LoopIso
import Canon.Lemmas.BarNatan.OddSurface
import Canon.Lemmas.BarNatan.Underlying.SpherePairs
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for the cobordism categories

Composition in `Cob3 k` on disks, tubes and spheres, and with boundary points: two saddles make
two curtains joined by a tube, two such tubes make a handle, a loop that splits off an arc and
merges back leaves a handle on the curtain; the morphisms of `Cob3 k` are exactly the cobordisms;
smoothings with the same arcs and equally many loops are isomorphic, a loop and the empty
smoothing are not.

The functor `Cob3Sanity.forget` from the category `EmbeddedCob3` of the surfaces in the cylinder,
up to isotopy, to `Cob3 k` keeps the components and the genera of a surface.  It forgets how the
surface lies in the cylinder: two spheres side by side and two nested ones have the same image.

The relations `S`, `T` and `4Tu` in `Cob3l k` and some of their consequences: a closed torus is
twice the empty cobordism, the neck cutting relation between two loops and between two curtains,
twice a closed surface of genus two is zero; the morphisms of `Cob3l k` are the formal combinations
of cobordisms.  The local relations do not collapse `Cob3l 0`: Khovanov's topological field theory
respects them, so no nonzero multiple of the identity of the empty smoothing vanishes, and a closed
torus is not zero.  They do not kill the closed surfaces of genus above one either: no nonzero
multiple of a closed surface of genus three vanishes.

The functor `BarNatan.toKob` keeps the formal sums of smoothings of a formal complex and takes
every entry of its differentials and of its chain maps modulo the local relations.  On the
complex with the empty smoothing in two consecutive degrees, a closed torus as differential
becomes twice the identity and does not vanish, and a closed sphere as differential, which is
not zero before, vanishes; so does twice a closed surface of genus two.  On the two-term complex
of any smoothing, the combination of the four cobordisms of the relation `4Tu` as differential
vanishes within `Kob`, and a cobordism with one more closed torus as differential becomes twice
the class of the cobordism.  On a complex with two summands in one degree, the two entries of
the differential are taken modulo the local relations each in its own place.
-/

namespace BarNatan

namespace Cob3Sanity

open CategoryTheory

/-- The smoothing without boundary points made of `n` loops. -/
def loops (n : ℕ) : Smoothing 0 :=
  ⟨fun i => i, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, Fin n⟩

/-- The cobordism between two collections of loops whose components are the fibres of the label
`f`, the component with label `c` having genus `g c`, without closed component. -/
def ofLoops {O O' : Smoothing 0} (f : Port O O' → ℕ) (g : ℕ → ℕ) : Cobordism O O' where
  rel := Setoid.ker f
  decRel := fun x y => inferInstanceAs (Decidable (f x = f y))
  rel_pair := fun i => i.elim0
  rel_pair' := fun i => i.elim0
  genus := fun x => g (f x)
  genus_congr := fun _ _ h => congrArg g h
  closed := 0

/-- The disk bounded by a loop, as a cobordism from the empty smoothing. -/
def cup : Cobordism (loops 0) (loops 1) := ofLoops (fun _ => 0) fun _ => 0

/-- The disk bounded by a loop, as a cobordism to the empty smoothing. -/
def cap : Cobordism (loops 1) (loops 0) := ofLoops (fun _ => 0) fun _ => 0

/-- The closed connected surface of genus `g`, as a cobordism from the empty smoothing to
itself. -/
def closedSurface (g : ℕ) : Cobordism (loops 0) (loops 0) := (Cobordism.id (loops 0)).addClosed g

/-- The connected surface of genus `g` bounded by two loops, as a cobordism from the empty
smoothing. -/
def annulus (g : ℕ) : Cobordism (loops 0) (loops 2) := ofLoops (fun _ => 0) fun _ => g

/-- Two surfaces of genus `a` and `b`, each bounded by one of two loops, as a cobordism from the
empty smoothing. -/
def twoDisks (a b : ℕ) : Cobordism (loops 0) (loops 2) :=
  ofLoops (fun x => Sum.elim (fun i => i.elim0) (Sum.elim (fun l => l.elim0) fun t => t.val) x)
    fun c => if c = 0 then a else b

/-- Two pairs of pants of genus `g`: the first is bounded by the new loops `0`, `1` and the first
top loop, the second by the new loops `2`, `3` and the second top loop. -/
def twoPants (g : ℕ) : Cobordism ((loops 0).addLoops 4) (loops 2) :=
  ofLoops (fun x => Sum.elim (fun i => i.elim0)
    (Sum.elim (Sum.elim (fun l => l.elim0) fun j => j.val / 2) fun t => t.val) x) fun _ => g

/-- A smoothing of a crossing: the arcs join the boundary points `0, 1` and `2, 3`. -/
def sideways : Smoothing 4 := ⟨![1, 0, 3, 2], by decide, by decide, by decide, Fin 0⟩

/-- The other smoothing of a crossing: the arcs join the boundary points `0, 3` and `1, 2`. -/
def upright : Smoothing 4 := ⟨![3, 2, 1, 0], by decide, by decide, by decide, Fin 0⟩

/-- An arc between two boundary points, together with `n` loops. -/
def arc (n : ℕ) : Smoothing 2 := ⟨![1, 0], by decide, by decide, by decide, Fin n⟩

/-- The connected cobordism of genus `g` between two smoothings. -/
def connected {k : ℕ} (O O' : Smoothing k) (g : ℕ) : Cobordism O O' where
  rel := ⊤
  decRel := fun _ _ => isTrue trivial
  rel_pair := fun _ => trivial
  rel_pair' := fun _ => trivial
  genus := fun _ => g
  genus_congr := fun _ _ _ => rfl
  closed := 0

/-- The cobordism without closed component whose components are the fibres of the label `f`,
the component with label `c` having genus `g c`. -/
def ofLabels {k : ℕ} {O O' : Smoothing k} (f : Port O O' → ℕ) (g : ℕ → ℕ)
    (h : ∀ i, f (Sum.inl i) = f (Sum.inl (O.pair i)))
    (h' : ∀ i, f (Sum.inl i) = f (Sum.inl (O'.pair i))) : Cobordism O O' where
  rel := Setoid.ker f
  decRel := fun x y => inferInstanceAs (Decidable (f x = f y))
  rel_pair := h
  rel_pair' := h'
  genus := fun x => g (f x)
  genus_congr := fun _ _ h => congrArg g h
  closed := 0

/-- Two curtains of genus `a` and `b` over the two arcs of the smoothing `sideways`. -/
def curtains (a b : ℕ) : Cobordism sideways sideways :=
  ofLabels (fun x => Sum.elim (fun i : Fin 4 => i.val / 2) (fun _ => 0) x)
    (fun c => if c = 0 then a else b) (by decide) (by decide)

/-- A curtain of genus `g` over the arc and, when there are loops, one surface of genus `0`
bounded by all of them. -/
def apart (m n : ℕ) (g : ℕ) : Cobordism (arc m) (arc n) :=
  ofLabels (fun x => Sum.elim (fun _ => 0) (fun _ => 1) x) (fun c => if c = 0 then g else 0)
    (fun _ => rfl) (fun _ => rfl)

/-- Two curtains over the arcs of the smoothing `sideways`, each with two disks removed: the
first is bounded below by the new loops `0` and `1`, the second by the new loops `2` and `3`. -/
def holedCurtains : Cobordism (sideways.addLoops 4) sideways :=
  ofLabels (fun x => Sum.elim (fun i : Fin 4 => i.val / 2)
    (Sum.elim (Sum.elim (fun _ => 0) fun j : Fin 4 => j.val / 2) fun _ => 0) x) (fun _ => 0)
    (by decide) (by decide)

/-- Two surfaces of genus one, each bounded by one of two loops, as a cobordism to the empty
smoothing. -/
def twoCaps : Cobordism (loops 2) (loops 0) :=
  ofLoops (fun x => Sum.elim (fun i => i.elim0) (Sum.elim (fun b => b.val) fun l => l.elim0) x)
    fun _ => 1

/-! ### The category `Cob3 k` -/

/-- Composition in `Cob3 k` places one cobordism atop the other. -/
theorem homMk_comp_eq {k : ℕ} {O O' O'' : Smoothing k} (C : Cobordism O O')
    (C' : Cobordism O' O'') : Cob3.homMk C ≫ Cob3.homMk C' = Cob3.homMk (C.comp C') :=
  Cob3.homMk_comp C C'

/-- The identity of a smoothing is its product cobordism. -/
theorem homMk_id_eq {k : ℕ} (O : Smoothing k) : Cob3.homMk (Cobordism.id O) = 𝟙 (Cob3.of O) :=
  Cob3.homMk_id O

/-- Two disks glued along their boundary make a sphere. -/
theorem cup_comp_cap : Cob3.homMk cup ≫ Cob3.homMk cap = Cob3.homMk (closedSurface 0) := by
  rw [Cob3.homMk_comp]
  exact congrArg Cob3.homMk (by decide)

/-- A disk atop a disk, then a tube glued to the two loops, then a disk: in both orders of
composition the result is a sphere. -/
theorem cap_cup_annulus : Cob3.homMk cup ≫ Cob3.homMk cap ≫ Cob3.homMk (annulus 0) =
    Cob3.homMk ((annulus 0).addClosed 0) := by
  rw [Cob3.homMk_comp, Cob3.homMk_comp]
  exact congrArg Cob3.homMk (by decide)

/-- Two saddles, one atop the other, make the two curtains joined by a tube, which is not the
identity of the smoothing. -/
theorem saddle_comp_saddle : Cob3.homMk (connected sideways upright 0) ≫
    Cob3.homMk (connected upright sideways 0) = Cob3.homMk (connected sideways sideways 0) ∧
    Cob3.homMk (connected sideways upright 0) ≫ Cob3.homMk (connected upright sideways 0) ≠
      𝟙 (Cob3.of sideways) := by
  rw [Cob3.homMk_comp, ← Cob3.homMk_id]
  exact ⟨congrArg Cob3.homMk (by decide), fun h => absurd (congrArg Cob3.cob h) (by decide)⟩

/-- Two curtains joined by a tube, twice: the two tubes make a handle. -/
theorem tube_comp_tube : Cob3.homMk (connected sideways sideways 0) ≫
    Cob3.homMk (connected sideways sideways 0) = Cob3.homMk (connected sideways sideways 1) := by
  rw [Cob3.homMk_comp]
  exact congrArg Cob3.homMk (by decide)

/-- Curtains glued along their arcs: the genera add up, and the curtains of genus `0` are the
identity. -/
theorem curtains_comp_curtains : Cob3.homMk (curtains 1 0) ≫ Cob3.homMk (curtains 1 2) =
    Cob3.homMk (curtains 2 2) ∧ Cob3.homMk (curtains 0 0) = 𝟙 (Cob3.of sideways) := by
  rw [Cob3.homMk_comp, ← Cob3.homMk_id]
  exact ⟨congrArg Cob3.homMk (by decide), congrArg Cob3.homMk (by decide)⟩

/-- Curtains of genus `1` and `2` below two curtains joined by a tube: one surface of genus
`3`. -/
theorem curtains_comp_tube : Cob3.homMk (curtains 1 2) ≫
    Cob3.homMk (connected sideways sideways 0) = Cob3.homMk (connected sideways sideways 3) := by
  rw [Cob3.homMk_comp]
  exact congrArg Cob3.homMk (by decide)

/-- A disk born beside a curtain and merged into it leaves the curtain; a loop that splits off
the curtain and merges back leaves a handle on it. -/
theorem split_comp_merge : Cob3.homMk (apart 0 1 0) ≫ Cob3.homMk (connected (arc 1) (arc 0) 0) =
    𝟙 (Cob3.of (arc 0)) ∧ Cob3.homMk (connected (arc 0) (arc 1) 0) ≫
      Cob3.homMk (connected (arc 1) (arc 0) 0) = Cob3.homMk (apart 0 0 1) := by
  rw [Cob3.homMk_comp, Cob3.homMk_comp, ← Cob3.homMk_id]
  exact ⟨congrArg Cob3.homMk (by decide), congrArg Cob3.homMk (by decide)⟩

/-- A disk born beside a curtain and capped off: the curtain and a sphere. -/
theorem birth_comp_death : Cob3.homMk (apart 0 1 0) ≫ Cob3.homMk (apart 1 0 0) =
    Cob3.homMk ((Cobordism.id (arc 0)).addClosed 0) := by
  rw [Cob3.homMk_comp]
  exact congrArg Cob3.homMk (by decide)

/-- Every morphism of `Cob3 k` is a cobordism. -/
theorem exists_eq_homMk {k : ℕ} {O O' : Smoothing k} (f : Cob3.of O ⟶ Cob3.of O') :
    ∃ C : Cobordism O O', f = Cob3.homMk C :=
  ⟨Cob3.cob f, rfl⟩

/-- Different cobordisms are different morphisms of `Cob3 k`. -/
theorem homMk_injective {k : ℕ} {O O' : Smoothing k} :
    Function.Injective (Cob3.homMk : Cobordism O O' → (Cob3.of O ⟶ Cob3.of O')) :=
  fun C C' h => (Cob3.cob_homMk C).symm.trans ((congrArg Cob3.cob h).trans (Cob3.cob_homMk C'))

/-- The disk and the surface of genus one bounded by a loop are different morphisms. -/
theorem homMk_cup_ne : Cob3.homMk cup ≠ Cob3.homMk (ofLoops (fun _ => 0) fun _ => 1) :=
  fun h => absurd (homMk_injective h) (by decide)

/-- An object of `Cob3 k` is a smoothing, and a morphism is a cobordism. -/
theorem of_smoothing {k : ℕ} (X : Cob3 k) : Cob3.of (Cob3.smoothing X) = X ∧
    ∀ (Y : Cob3 k) (f : X ⟶ Y), Cob3.homMk (Cob3.cob f) = f :=
  ⟨rfl, fun _ _ => rfl⟩

/-- Smoothings with the same arcs and equally many loops are isomorphic in `Cob3 k`: the
positions of the loops play no role. -/
theorem nonempty_iso {k : ℕ} {O O' : Smoothing k} (h : O.pair = O'.pair) (e : O.Loop ≃ O'.Loop) :
    Nonempty (Cob3.of O ≅ Cob3.of O') :=
  ⟨⟨Cob3.homMk (Cobordism.ofIso ⟨fun q => congrFun h q, e⟩),
    Cob3.homMk (Cobordism.ofIso (Smoothing.Iso.symm ⟨fun q => congrFun h q, e⟩)),
    congrArg Cob3.homMk (Cobordism.ofIso_comp_ofIso_symm _),
    congrArg Cob3.homMk (Cobordism.ofIso_symm_comp_ofIso _)⟩⟩

/-- A loop is not isomorphic to the empty smoothing. -/
theorem not_nonempty_iso : ¬ Nonempty (Cob3.of (loops 0) ≅ Cob3.of (loops 1)) := by
  rintro ⟨e⟩
  obtain ⟨C, hC⟩ : ∃ C : Cobordism (loops 0) (loops 1), e.hom = Cob3.homMk C := ⟨_, rfl⟩
  obtain ⟨C', hC'⟩ : ∃ C' : Cobordism (loops 1) (loops 0), e.inv = Cob3.homMk C' := ⟨_, rfl⟩
  have h : C'.comp C = Cobordism.id (loops 1) := by
    have h0 := e.inv_hom_id
    rw [hC, hC', Cob3.homMk_comp, ← Cob3.homMk_id] at h0
    exact h0
  have key : ∀ S S' : Finset (loops 1).Loop,
      Cobordism.khovanovEntry C' S ∅ * Cobordism.khovanovEntry C ∅ S' =
        if S = S' then 1 else 0 := by
    intro S S'
    have h1 := Cobordism.khovanovEntry_comp C' C S S'
    rw [h, Cobordism.khovanovEntry_id] at h1
    rw [h1]
    symm
    refine Finset.sum_eq_single (∅ : Finset (loops 0).Loop) (fun T _ hT => absurd ?_ hT)
      (fun hT => absurd (Finset.mem_univ _) hT)
    exact Finset.eq_empty_of_forall_notMem fun l => l.elim0
  have h00 := key ∅ ∅
  have h11 := key Finset.univ Finset.univ
  have h01 := key ∅ Finset.univ
  rw [if_pos rfl] at h00 h11
  rw [if_neg (by decide)] at h01
  rcases mul_eq_zero.1 h01 with h0 | h0
  · rw [h0, zero_mul] at h00
    exact absurd h00 (by decide)
  · rw [h0, mul_zero] at h11
    exact absurd h11 (by decide)

/-! ### Surfaces in the cylinder -/

section Embedded

open Set Metric EmbeddedCob3 CylinderCobordism AlgebraicTopology

variable {k : ℕ} {b : Fin k → ℂ} (hb : StrictMono fun i => (b i).arg)

/-- **Forgetting how a surface lies in the cylinder**, for boundary points `b 0, …, b (k - 1)` in
counterclockwise order on the circle: a functor to `Cob3 k` from the category of the curves in the
disc and of the surfaces in the cylinder between them, up to isotopy. -/
noncomputable def forget : EmbeddedCob3 (range b) ⥤ Cob3 k :=
  Underlying.forget hb rfl

/-- The functor `forget` maps a curve to the smoothing with its arcs and its loops: it pairs two
boundary points exactly when an arc of the curve joins them, and the loops are the components of the
curve off the circle. -/
theorem forget_obj (S : EmbeddedCob3 (range b)) :
    (∀ i j, (Cob3.smoothing ((forget hb).obj S)).pair i = j ↔
      i ≠ j ∧ b j ∈ connectedComponentIn (curve S) (b i)) ∧
    Fintype.card (Cob3.smoothing ((forget hb).obj S)).Loop =
      {K | (∃ z ∈ curve S, connectedComponentIn (curve S) z = K) ∧
        Disjoint K (sphere 0 1)}.ncard := by
  have hS := Underlying.isSmoothing_of_range_eq rfl S
  have hi := Underlying.injective_of_strictMono_arg hb
  refine ⟨fun i j => ⟨?_, fun h => ?_⟩, ?_⟩
  · rintro rfl
    exact ⟨(Underlying.otherEnd_ne hi hS i).symm,
      (Underlying.mem_component_iff hi hS).2 (Or.inr rfl)⟩
  · exact (((Underlying.mem_component_iff hi hS).1 h.2).resolve_left h.1.symm).symm
  · rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
    rfl

/-- The functor `forget` maps a surface `C` to a cobordism with the components and the genera of
`C`.  Two boundary points lie on one component of the cobordism exactly when the vertical lines over
them lie on one component of `C`; the Euler characteristic of this component is `2 - 2 g - n` for
its genus `g` and the number `n` of its boundary circles; and the closed components of the
cobordism are those of `C`, with the genus `g` for the Euler characteristic `2 - 2 g`. -/
theorem forget_map {S S' : EmbeddedCob3 (range b)} {C : Set (ℂ × ℝ)}
    (hC : IsCobordism (range b) (curve S') (curve S) C) (hv : IsVertical C)
    {X : Cobordism (Cob3.smoothing ((forget hb).obj S)) (Cob3.smoothing ((forget hb).obj S'))}
    (hX : (forget hb).map (homMk C hC hv) = Cob3.homMk X) :
    (∀ i j : Fin k, X.rel.r (Sum.inl i) (Sum.inl j) ↔
      (b j, (0 : ℝ)) ∈ connectedComponentIn C (b i, 0)) ∧
    (∀ i : Fin k, eulerCharacteristic ↥(connectedComponentIn C (b i, 0)) =
      2 - 2 * X.genus (Sum.inl i) - circleCount _ _ (X.cls (Sum.inl i))) ∧
    ∀ g : ℕ, X.closed.count g = {P | (∃ p ∈ C, connectedComponentIn C p = P) ∧
      P ⊆ ball 0 1 ×ˢ Ioo 0 1 ∧ eulerCharacteristic P = 2 - 2 * (g : ℤ)}.ncard := by
  have h := (Underlying.forget_map_homMk_eq_iff hb rfl).1 hX
  have hS := Underlying.isSmoothing_of_range_eq rfl S
  have hS' := Underlying.isSmoothing_of_range_eq rfl S'
  have h0 : ∀ i : Fin k, (b i, (0 : ℝ)) ∈ Underlying.edge hb hS hS' (Sum.inl i) :=
    fun i => ⟨rfl, left_mem_Icc.2 zero_le_one⟩
  have key : ∀ i : Fin k, Underlying.component C (Underlying.edge hb hS hS' (Sum.inl i)) =
      connectedComponentIn C (b i, 0) := fun i =>
    Underlying.component_eq (Underlying.isConnected_edge hb hS hS' _).isPreconnected
      (Underlying.edge_subset hb hS hC _) (h0 i)
  refine ⟨fun i j => (h.rel_iff (Sum.inl i) (Sum.inl j)).trans ?_, fun i => ?_, fun g => ?_⟩
  · rw [key, key]
    exact ⟨fun e => e ▸ mem_connectedComponentIn (Underlying.edge_subset hb hS hC _ (h0 j)),
      connectedComponentIn_eq⟩
  · rw [← key]
    exact h.euler_eq (Sum.inl i)
  · exact (h.count_closed g).trans (congrArg ncard (ext fun P => and_assoc))

/-- There are more surfaces in the cylinder than cobordisms: without boundary points, two round
spheres side by side and two nested ones are different morphisms, but the functor `forget` maps both
pairs to two closed components of genus `0`. -/
theorem not_faithful_forget {b : Fin 0 → ℂ} (hb : StrictMono fun i => (b i).arg) :
    ¬ (forget hb).Faithful :=
  Underlying.not_faithful_forget hb rfl

end Embedded

/-! ### The local relations -/

/-- Each of the four disks of the `4Tu` relation is an end of exactly one tube on each side of
the relation. -/
theorem fourTuTerms_ends (i : Fin 4) :
    ((fourTuTerms.filter fun t => t.1 = 1 ∧ (t.2.1 = i ∨ t.2.2 = i)).length = 1) ∧
      (fourTuTerms.filter fun t => t.1 = -1 ∧ (t.2.1 = i ∨ t.2.2 = i)).length = 1 := by
  revert i
  decide

/-- A tube never joins a disk to itself, and no tube occurs twice. -/
theorem fourTuTerms_distinct : (∀ t ∈ fourTuTerms, t.2.1 ≠ t.2.2) ∧
    (fourTuTerms.map fun t => t.2).Nodup ∧ (fourTuTerms.map Prod.fst).sum = 0 := by
  decide

/-- A formal combination of cobordisms listed in `localGen` vanishes in `Cob3l k`. -/
theorem map_eq_zero_of_mem_localGen {k : ℕ} {O O' : Smoothing k}
    {x : Cob3.freeOf O ⟶ Cob3.freeOf O'} (hx : x ∈ localGen O O') :
    (CategoryTheory.Quotient.functor (localRel k)).map x = 0 := by
  have : (CategoryTheory.Quotient.functor (localRel k)).Additive :=
    CategoryTheory.Quotient.functor_additive (localRel k) localRel_add
  have h : localRel k x 0 := by
    refine AddSubgroup.subset_closure ⟨O, O', 𝟙 _, x, 𝟙 _, hx, ?_⟩
    rw [sub_zero, Category.comp_id, Category.id_comp]
  exact (CategoryTheory.Quotient.sound (localRel k) h).trans
    ((CategoryTheory.Quotient.functor (localRel k)).map_zero _ _)

/-- The relation `S`: a cobordism with a closed sphere is zero. -/
theorem homMk_eq_zero_of_sphere {k : ℕ} {O O' : Smoothing k} (C : Cobordism O O')
    (h : 0 ∈ C.closed) : Cob3l.homMk C = 0 :=
  map_eq_zero_of_mem_localGen (Or.inl ⟨C, h, rfl⟩)

/-- The relation `T`: a closed torus may be traded for a factor of two. -/
theorem homMk_addClosed_one {k : ℕ} {O O' : Smoothing k} (C : Cobordism O O') :
    Cob3l.homMk (C.addClosed 1) = 2 • Cob3l.homMk C := by
  have : (CategoryTheory.Quotient.functor (localRel k)).Additive :=
    CategoryTheory.Quotient.functor_additive (localRel k) localRel_add
  have h := map_eq_zero_of_mem_localGen (k := k) (O := O) (O' := O') (Or.inr (Or.inl ⟨C, rfl⟩))
  rw [Functor.map_sub, Functor.map_add, sub_eq_zero] at h
  rw [two_nsmul]
  exact h

/-- The relation `4Tu`. -/
theorem fourTu {k : ℕ} {O O' : Smoothing k} (D : Cobordism (O.addLoops 4) O') :
    Cob3l.homMk ((Cobordism.tube O 0 1).comp D) + Cob3l.homMk ((Cobordism.tube O 2 3).comp D) =
      Cob3l.homMk ((Cobordism.tube O 0 2).comp D) +
        Cob3l.homMk ((Cobordism.tube O 1 3).comp D) := by
  have : (CategoryTheory.Quotient.functor (localRel k)).Additive :=
    CategoryTheory.Quotient.functor_additive (localRel k) localRel_add
  have h := map_eq_zero_of_mem_localGen (k := k) (O := O) (O' := O') (Or.inr (Or.inr ⟨D, rfl⟩))
  simp only [fourTuTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    one_smul, neg_smul, Functor.map_add, Functor.map_neg] at h
  have h' : Cob3l.homMk ((Cobordism.tube O 0 1).comp D) +
      (Cob3l.homMk ((Cobordism.tube O 2 3).comp D) +
        (-Cob3l.homMk ((Cobordism.tube O 0 2).comp D) +
          -Cob3l.homMk ((Cobordism.tube O 1 3).comp D))) = 0 := h
  rw [← sub_eq_zero]
  rw [← h']
  abel

/-- Composition in `Cob3l k` is the composition of cobordisms, extended bilinearly. -/
theorem homMk_add_comp {k : ℕ} {O O' O'' : Smoothing k} (C D : Cobordism O O')
    (C' : Cobordism O' O'') (n : ℤ) :
    (Cob3l.homMk C + n • Cob3l.homMk D) ≫ Cob3l.homMk C' =
      Cob3l.homMk (C.comp C') + n • Cob3l.homMk (D.comp C') := by
  rw [Preadditive.add_comp, Preadditive.zsmul_comp, Cob3l.homMk_comp, Cob3l.homMk_comp]

/-- Every morphism of `Cob3l k` is a formal `ℤ`-linear combination of cobordisms. -/
theorem exists_eq_sum {k : ℕ} {O O' : Smoothing k} (f : Cob3l.of O ⟶ Cob3l.of O') :
    ∃ s : Cobordism O O' →₀ ℤ, f = s.sum fun C n => n • Cob3l.homMk C := by
  have : (CategoryTheory.Quotient.functor (localRel k)).Additive :=
    CategoryTheory.Quotient.functor_additive (localRel k) localRel_add
  obtain ⟨g, rfl⟩ := (CategoryTheory.Quotient.functor (localRel k)).map_surjective f
  refine Finsupp.induction_linear (motive := fun g : Cobordism O O' →₀ ℤ =>
    ∃ s : Cobordism O O' →₀ ℤ, (CategoryTheory.Quotient.functor (localRel k)).map
      (show Cob3.freeOf O ⟶ Cob3.freeOf O' from g) = s.sum fun C n => n • Cob3l.homMk C) g ?_ ?_ ?_
  · exact ⟨0, ((CategoryTheory.Quotient.functor (localRel k)).map_zero _ _).trans
      Finsupp.sum_zero_index.symm⟩
  · rintro g₁ g₂ ⟨s₁, h₁⟩ ⟨s₂, h₂⟩
    refine ⟨s₁ + s₂, ?_⟩
    rw [Finsupp.sum_add_index' (h := fun C n => n • Cob3l.homMk C) (fun _ => zero_smul ℤ _)
      (fun _ _ _ => add_smul _ _ _), ← h₁, ← h₂]
    exact (CategoryTheory.Quotient.functor (localRel k)).map_add
  · intro C n
    refine ⟨Finsupp.single C n, Eq.trans ?_ (Finsupp.sum_single_index
      (h := fun C n => n • Cob3l.homMk C) (zero_smul ℤ _)).symm⟩
    have e : (show Cob3.freeOf O ⟶ Cob3.freeOf O' from Finsupp.single C n) =
        n • Cob3.freeMk C := by
      change Finsupp.single C n = n • Finsupp.single C (1 : ℤ)
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    exact (congrArg (CategoryTheory.Quotient.functor (localRel k)).map e).trans
      (CategoryTheory.Quotient.functor (localRel k)).map_zsmul

/-- A closed torus is twice the identity of the empty smoothing. -/
theorem torus_eq_two : Cob3l.homMk (closedSurface 1) = 2 • 𝟙 (Cob3l.of (loops 0)) := by
  rw [← Cob3l.homMk_id]
  exact homMk_addClosed_one _

/-- A sphere and a torus side by side are zero. -/
theorem sphere_torus_eq_zero : Cob3l.homMk ((closedSurface 0).addClosed 1) = 0 :=
  homMk_eq_zero_of_sphere _ (by decide)

/-- Neck cutting: twice a tube is the sum of the two ways of cutting it into two disks and
adding a handle to one of them. -/
theorem neck_cutting : 2 • Cob3l.homMk (annulus 0) =
    Cob3l.homMk (twoDisks 1 0) + Cob3l.homMk (twoDisks 0 1) := by
  have h := fourTu (twoPants 0)
  have h01 : (Cobordism.tube (loops 0) 0 1).comp (twoPants 0) = twoDisks 1 0 := by decide
  have h23 : (Cobordism.tube (loops 0) 2 3).comp (twoPants 0) = twoDisks 0 1 := by decide
  have h02 : (Cobordism.tube (loops 0) 0 2).comp (twoPants 0) = annulus 0 := by decide
  have h13 : (Cobordism.tube (loops 0) 1 3).comp (twoPants 0) = annulus 0 := by decide
  rw [h01, h23, h02, h13] at h
  rw [two_nsmul]
  exact h.symm

/-- Neck cutting between two curtains: twice the two curtains joined by a tube is the sum of the
two ways of adding a handle to one of the curtains. -/
theorem neck_cutting_curtains : 2 • Cob3l.homMk (connected sideways sideways 0) =
    Cob3l.homMk (curtains 1 0) + Cob3l.homMk (curtains 0 1) := by
  have h := fourTu holedCurtains
  have h01 : (Cobordism.tube sideways 0 1).comp holedCurtains = curtains 1 0 := by decide
  have h23 : (Cobordism.tube sideways 2 3).comp holedCurtains = curtains 0 1 := by decide
  have h02 : (Cobordism.tube sideways 0 2).comp holedCurtains = connected sideways sideways 0 := by
    decide
  have h13 : (Cobordism.tube sideways 1 3).comp holedCurtains = connected sideways sideways 0 := by
    decide
  rw [h01, h23, h02, h13] at h
  rw [two_nsmul]
  exact h.symm

/-- The two morphisms from the empty smoothing to two loops that come from the two sides of a
movie of a circle being born and twisted, each a disk with a handle beside a disk minus a tube,
add up to zero. -/
theorem handle_sub_tube_add_loops :
    (Cob3l.homMk (twoDisks 1 0) - Cob3l.homMk (annulus 0)) +
      (Cob3l.homMk (twoDisks 0 1) - Cob3l.homMk (annulus 0)) = 0 := by
  rw [sub_add_sub_comm, ← neck_cutting, two_nsmul, sub_self]

/-- The same between two curtains: a curtain with a handle beside a curtain, minus the two
curtains joined by a tube, taken on both sides, add up to zero. -/
theorem handle_sub_tube_add_curtains :
    (Cob3l.homMk (curtains 1 0) - Cob3l.homMk (connected sideways sideways 0)) +
      (Cob3l.homMk (curtains 0 1) - Cob3l.homMk (connected sideways sideways 0)) = 0 := by
  rw [sub_add_sub_comm, ← neck_cutting_curtains, two_nsmul, sub_self]

/-- Twice a closed surface of genus two is zero: cut its neck and trade the two tori for factors
of two. -/
theorem two_nsmul_genus_two : 2 • Cob3l.homMk (closedSurface 2) = 0 := by
  have h := congrArg (fun f => f ≫ Cob3l.homMk twoCaps) neck_cutting
  simp only [Preadditive.nsmul_comp, Preadditive.add_comp, Cob3l.homMk_comp] at h
  have h0 : (annulus 0).comp twoCaps = closedSurface 2 := by decide
  have h1 : (twoDisks 1 0).comp twoCaps = (closedSurface 2).addClosed 1 := by decide
  have h2 : (twoDisks 0 1).comp twoCaps = (closedSurface 2).addClosed 1 := by decide
  rw [h0, h1, h2, homMk_addClosed_one] at h
  exact (add_eq_left.1 h.symm)

/-! ### The local relations do not collapse the category -/

/-- The matrix of Khovanov's topological field theory on a formal combination of cobordisms
between two smoothings without boundary points. -/
noncomputable def khovanov (O O' : Smoothing 0) :
    (Cob3.freeOf O ⟶ Cob3.freeOf O') →+ Matrix (Finset O.Loop) (Finset O'.Loop) ℤ :=
  Cobordism.khovanovMatrix O O'

/-- The matrix of a cobordism has Khovanov's entries. -/
theorem khovanov_freeMk {O O' : Smoothing 0} (C : Cobordism O O') (S : Finset O.Loop)
    (S' : Finset O'.Loop) : khovanov O O' (Cob3.freeMk C) S S' = Cobordism.khovanovEntry C S S' :=
  (Cobordism.khovanovMatrix_single_apply C 1 S S').trans (one_mul _)

/-- Khovanov's matrices are functorial. -/
theorem khovanov_comp {O O' O'' : Smoothing 0} (f : Cob3.freeOf O ⟶ Cob3.freeOf O')
    (g : Cob3.freeOf O' ⟶ Cob3.freeOf O'') :
    khovanov O O'' (f ≫ g) = khovanov O O' f * khovanov O' O'' g :=
  Cobordism.khovanovMatrix_comp f g

/-- The labelling that defines `Cobordism.tube` is the labelling of the tubes in the matrix
computation. -/
theorem tubeLabel_eq {O : Smoothing 0} (a b : Fin 4) (x : Port O (O.addLoops 4)) :
    tubeLabel O a b x = Sum.inr (Cobordism.tubeLab (Equiv.refl (O.Loop ⊕ Fin 4)) a b x) := by
  rcases x with i | l | l | j
  · exact i.elim0
  · rfl
  · rfl
  · rfl

/-- Khovanov's matrices vanish on the combinations of cobordisms listed in `localGen`. -/
theorem khovanov_eq_zero_of_mem_localGen {O O' : Smoothing 0}
    {x : Cob3.freeOf O ⟶ Cob3.freeOf O'} (hx : x ∈ localGen O O') : khovanov O O' x = 0 := by
  rcases hx with ⟨C, hC, rfl⟩ | ⟨C, rfl⟩ | ⟨D, rfl⟩
  · ext S S'
    rw [khovanov_freeMk]
    exact Cobordism.khovanovEntry_eq_zero_of_zero_mem_closed C hC S S'
  · ext S S'
    rw [map_sub, map_add, Matrix.sub_apply, Matrix.add_apply, khovanov_freeMk, khovanov_freeMk,
      show Cobordism.khovanovEntry (C.addClosed 1) S S' =
        Cobordism.markFactor 1 0 * Cobordism.khovanovEntry C S S' from
        Cobordism.khovanovEntry_cons_closed C 1 S S']
    change (2 : ℤ) * _ - _ = 0
    ring
  · ext S S'
    simp only [fourTuTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      one_smul, neg_smul, map_add, map_neg, Matrix.add_apply, Matrix.neg_apply, khovanov_freeMk,
      Matrix.zero_apply]
    have h := Cobordism.khovanovEntry_fourTu_comp (Equiv.refl (O.Loop ⊕ Fin 4))
      (fun a b => Cobordism.tube O a b)
      (fun a b x y => by
        change tubeLabel O a b x = tubeLabel O a b y ↔ _
        rw [tubeLabel_eq, tubeLabel_eq]
        exact Sum.inr_injective.eq_iff)
      (fun _ _ _ => rfl) (fun _ _ => rfl) D S S'
    omega

/-- Formal combinations of cobordisms related by the local relations have the same matrix. -/
theorem khovanov_eq_of_localRel {O O' : Smoothing 0} (f g : Cob3.freeOf O ⟶ Cob3.freeOf O')
    (h : localRel 0 f g) : khovanov O O' f = khovanov O O' g := by
  rw [← sub_eq_zero, ← map_sub]
  refine AddSubgroup.closure_induction (p := fun y _ => khovanov O O' y = 0) ?_ ?_ ?_ ?_ h
  · rintro y ⟨P, P', a, x, b, hx, rfl⟩
    have h1 : khovanov O O' (a ≫ x ≫ b) =
        khovanov O P a * (khovanov P P' x * khovanov P' O' b) := by
      rw [khovanov_comp, khovanov_comp]
    rw [h1, khovanov_eq_zero_of_mem_localGen hx, Matrix.zero_mul, Matrix.mul_zero]
  · exact map_zero _
  · intro y z _ _ hy hz
    rw [map_add, hy, hz, add_zero]
  · intro y _ hy
    rw [map_neg, hy, neg_zero]

/-- The identity of the empty smoothing is not a torsion element of `Cob3l 0`: the local
relations do not collapse the category. -/
theorem zsmul_id_eq_zero_iff (n : ℤ) : n • 𝟙 (Cob3l.of (loops 0)) = 0 ↔ n = 0 := by
  have : (CategoryTheory.Quotient.functor (localRel 0)).Additive :=
    CategoryTheory.Quotient.functor_additive (localRel 0) localRel_add
  refine ⟨fun h => ?_, fun h => by rw [h, zero_smul]⟩
  have h1 : (CategoryTheory.Quotient.functor (localRel 0)).map
      (n • Cob3.freeMk (Cobordism.id (loops 0))) =
      (CategoryTheory.Quotient.functor (localRel 0)).map 0 := by
    rw [Functor.map_zsmul, Functor.map_zero]
    exact (congrArg (n • ·) (Cob3l.homMk_id (loops 0))).trans h
  have h2 := khovanov_eq_of_localRel _ _
    ((CategoryTheory.Quotient.functor_map_eq_iff (localRel 0) _ _).1 h1)
  have h3 := congrFun (congrFun h2 ∅) ∅
  rw [map_zsmul, map_zero, Matrix.smul_apply, khovanov_freeMk, Cobordism.khovanovEntry_id,
    if_pos rfl, Matrix.zero_apply, smul_eq_mul, mul_one] at h3
  exact h3

/-- A closed torus is not zero in `Cob3l 0`. -/
theorem torus_ne_zero : Cob3l.homMk (closedSurface 1) ≠ 0 := fun h =>
  absurd ((zsmul_id_eq_zero_iff 2).1 ((ofNat_zsmul _ 2).trans (torus_eq_two.symm.trans h)))
    (by decide)

/-- A closed surface of genus three is not a torsion element of `Cob3l 0`: among the closed
components the relation `S` kills the spheres alone. -/
theorem zsmul_genus_three_eq_zero_iff (n : ℤ) :
    n • Cob3l.homMk (closedSurface 3) = 0 ↔ n = 0 :=
  Cob3l.zsmul_addClosed_eq_zero_iff (loops 0) (by decide) n

/-! ### Formal complexes regarded within `Kob` -/

/-- A cobordism is not zero as a formal combination of cobordisms. -/
theorem freeMk_ne_zero {k : ℕ} {O O' : Smoothing k} (C : Cobordism O O') : Cob3.freeMk C ≠ 0 :=
  Finsupp.single_ne_zero.2 one_ne_zero

/-- The quotient functor is the identity on smoothings and sends a cobordism to its class. -/
theorem quotient_map_freeMk {k : ℕ} {O O' : Smoothing k} (C : Cobordism O O') :
    (Cob3l.quotient k).obj (Cob3.freeOf O) = Cob3l.of O ∧
      (Cob3l.quotient k).map (Cob3.freeMk C) = Cob3l.homMk C :=
  ⟨rfl, rfl⟩

/-- The quotient functor kills a cobordism with a closed sphere, which is not zero as a formal
combination of cobordisms: the functor is not faithful. -/
theorem quotient_map_sphere {k : ℕ} {O O' : Smoothing k} (C : Cobordism O O')
    (h : 0 ∈ C.closed) : (Cob3l.quotient k).map (Cob3.freeMk C) = 0 ∧ Cob3.freeMk C ≠ 0 :=
  ⟨homMk_eq_zero_of_sphere C h, freeMk_ne_zero C⟩

/-- Regarded within `Kob`, a formal complex keeps its formal direct sums of smoothings. -/
theorem toKob_obj_X {k : ℕ} (K : Kom (Mat_ (Free ℤ (Cob3 k)))) (i : ℤ) :
    ((toKob k).obj K).obj.X i =
      ⟨(K.obj.X i).ι, fun a => (Cob3l.quotient k).obj ((K.obj.X i).X a)⟩ :=
  rfl

/-- Regarded within `Kob`, a formal complex has as entries of its differentials the classes of
the entries of its differentials. -/
theorem toKob_obj_d {k : ℕ} (K : Kom (Mat_ (Free ℤ (Cob3 k)))) (i j : ℤ) (a : (K.obj.X i).ι)
    (b : (K.obj.X j).ι) :
    ((toKob k).obj K).obj.d i j a b = (Cob3l.quotient k).map (K.obj.d i j a b) :=
  rfl

/-- Regarded within `Kob`, a chain map has as entries the classes of its entries. -/
theorem toKob_map_f {k : ℕ} {K L : Kom (Mat_ (Free ℤ (Cob3 k)))} (f : K ⟶ L) (i : ℤ)
    (a : (K.obj.X i).ι) (b : (L.obj.X i).ι) :
    ((toKob k).map f).hom.f i a b = (Cob3l.quotient k).map (f.hom.f i a b) :=
  rfl

/-- The formal direct sum with the smoothing `O` as its only summand in the degrees `0` and `1`,
and without summands in the other degrees. -/
noncomputable def twoTermX {k : ℕ} (O : Smoothing k) (i : ℤ) : Mat_ (Free ℤ (Cob3 k)) :=
  ⟨Fin (if i = 0 ∨ i = 1 then 1 else 0), fun _ => Cob3.freeOf O⟩

/-- The formal complex with the smoothing `O` in the degrees `0` and `1` and nothing in the other
degrees, whose differential from the degree `0` to the degree `1` is the formal combination of
cobordisms `c`. -/
noncomputable def twoTerm {k : ℕ} (O : Smoothing k) (c : Cob3.freeOf O ⟶ Cob3.freeOf O) :
    Kom (Mat_ (Free ℤ (Cob3 k))) :=
  ⟨{ X := twoTermX O
     d := fun i j => (fun _ _ => if i + 1 = j then c else 0 : twoTermX O i ⟶ twoTermX O j)
     shape := fun i j h => by
       ext a b
       exact if_neg h
     d_comp_d' := fun i j l hij hjl => by
       ext a b
       have ha : a.val < if i = 0 ∨ i = 1 then 1 else 0 := a.isLt
       have hb : b.val < if l = 0 ∨ l = 1 then 1 else 0 := b.isLt
       have h1 : i + 1 = j := hij
       have h2 : j + 1 = l := hjl
       by_cases h : i = 0 ∨ i = 1
       · exact absurd (hb.trans_eq (if_neg (by omega))) (Nat.not_lt_zero _)
       · exact absurd (ha.trans_eq (if_neg h)) (Nat.not_lt_zero _) },
    0, 1, fun i hi => by
      have : IsEmpty (twoTermX O i).ι := by
        change IsEmpty (Fin (if i = 0 ∨ i = 1 then 1 else 0))
        rw [if_neg (by omega)]
        infer_instance
      exact ⟨fun _ => ⟨⟨⟨fun a => isEmptyElim a⟩, fun _ => by ext a; exact isEmptyElim a⟩⟩,
        fun _ => ⟨⟨⟨fun _ b => isEmptyElim b⟩, fun _ => by ext _ b; exact isEmptyElim b⟩⟩⟩⟩

/-- Regarded within `Kob`, the two-term complex still has one summand in each of the degrees `0`
and `1`, and none in the degrees `-1` and `2`. -/
theorem card_toKob_twoTerm {k : ℕ} (O : Smoothing k) (c : Cob3.freeOf O ⟶ Cob3.freeOf O) :
    Fintype.card (((toKob k).obj (twoTerm O c)).obj.X (-1)).ι = 0 ∧
      Fintype.card (((toKob k).obj (twoTerm O c)).obj.X 0).ι = 1 ∧
      Fintype.card (((toKob k).obj (twoTerm O c)).obj.X 1).ι = 1 ∧
      Fintype.card (((toKob k).obj (twoTerm O c)).obj.X 2).ι = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Regarded within `Kob`, the differential of the two-term complex is the class of its
differential modulo the local relations. -/
theorem toKob_twoTerm_d {k : ℕ} (O : Smoothing k) (c : Cob3.freeOf O ⟶ Cob3.freeOf O)
    (a : (((toKob k).obj (twoTerm O c)).obj.X 0).ι)
    (b : (((toKob k).obj (twoTerm O c)).obj.X 1).ι) :
    (twoTerm O c).obj.d 0 1 a b = c ∧
      ((toKob k).obj (twoTerm O c)).obj.d 0 1 a b = (Cob3l.quotient k).map c := by
  have h : (twoTerm O c).obj.d 0 1 a b = c :=
    show (if (0 : ℤ) + 1 = 1 then c else 0) = c from if_pos rfl
  exact ⟨h, congrArg (Cob3l.quotient k).map h⟩

/-- A closed torus as the differential of a two-term complex on the empty smoothing becomes
twice the identity within `Kob`, and does not vanish there. -/
theorem toKob_twoTerm_torus
    (a : (((toKob 0).obj (twoTerm (loops 0) (Cob3.freeMk (closedSurface 1)))).obj.X 0).ι)
    (b : (((toKob 0).obj (twoTerm (loops 0) (Cob3.freeMk (closedSurface 1)))).obj.X 1).ι) :
    ((toKob 0).obj (twoTerm (loops 0) (Cob3.freeMk (closedSurface 1)))).obj.d 0 1 a b =
        2 • 𝟙 (Cob3l.of (loops 0)) ∧
      ((toKob 0).obj (twoTerm (loops 0) (Cob3.freeMk (closedSurface 1)))).obj.d 0 1 a b ≠ 0 := by
  have h := (toKob_twoTerm_d (loops 0) (Cob3.freeMk (closedSurface 1)) a b).2
  exact ⟨h.trans torus_eq_two, fun h0 => torus_ne_zero (h.symm.trans h0)⟩

/-- A closed sphere as the differential of a two-term complex on the empty smoothing is not zero
as a formal combination of cobordisms, but vanishes within `Kob`. -/
theorem toKob_twoTerm_sphere
    (a : (((toKob 0).obj (twoTerm (loops 0) (Cob3.freeMk (closedSurface 0)))).obj.X 0).ι)
    (b : (((toKob 0).obj (twoTerm (loops 0) (Cob3.freeMk (closedSurface 0)))).obj.X 1).ι) :
    ((toKob 0).obj (twoTerm (loops 0) (Cob3.freeMk (closedSurface 0)))).obj.d 0 1 a b = 0 ∧
      (twoTerm (loops 0) (Cob3.freeMk (closedSurface 0))).obj.d 0 1 a b ≠ 0 := by
  have h := toKob_twoTerm_d (loops 0) (Cob3.freeMk (closedSurface 0)) a b
  exact ⟨h.2.trans (homMk_eq_zero_of_sphere (closedSurface 0) (by decide)),
    fun h0 => freeMk_ne_zero (closedSurface 0) (h.1.symm.trans h0)⟩

/-- The formal combination of the four cobordisms of the relation `4Tu`, for a cobordism `D`
out of a smoothing with four more loops: the two with the tubes `01` and `23`, minus the two with
the tubes `02` and `13`. -/
noncomputable abbrev fourTuSum {k : ℕ} {O : Smoothing k} (D : Cobordism (O.addLoops 4) O) :
    Cob3.freeOf O ⟶ Cob3.freeOf O :=
  Cob3.freeMk ((Cobordism.tube O 0 1).comp D) + Cob3.freeMk ((Cobordism.tube O 2 3).comp D) -
    Cob3.freeMk ((Cobordism.tube O 0 2).comp D) - Cob3.freeMk ((Cobordism.tube O 1 3).comp D)

/-- The relation `4Tu` within `Kob`: the two-term complex whose differential is the formal
combination of the four cobordisms of the relation, two with the sign `+` and two with the sign
`-`, has differential zero when it is regarded within `Kob`. -/
theorem toKob_twoTerm_fourTu {k : ℕ} {O : Smoothing k} (D : Cobordism (O.addLoops 4) O) :
    ∀ a b, ((toKob k).obj (twoTerm O (fourTuSum D))).obj.d 0 1 a b = 0 := by
  intro a b
  have h : (Cob3l.quotient k).map
      (Cob3.freeMk ((Cobordism.tube O 0 1).comp D) + Cob3.freeMk ((Cobordism.tube O 2 3).comp D) -
        Cob3.freeMk ((Cobordism.tube O 0 2).comp D) -
        Cob3.freeMk ((Cobordism.tube O 1 3).comp D)) = 0 := by
    rw [Functor.map_sub, Functor.map_sub, Functor.map_add, sub_sub, sub_eq_zero]
    exact fourTu D
  exact (toKob_twoTerm_d O _ a b).2.trans h

/-- The relation `T` within `Kob`: the two-term complex whose differential is a cobordism with
one more closed torus has, regarded within `Kob`, twice the class of the cobordism as its
differential. -/
theorem toKob_twoTerm_addClosed_one {k : ℕ} {O : Smoothing k} (C : Cobordism O O) :
    ∀ a b, ((toKob k).obj (twoTerm O (Cob3.freeMk (C.addClosed 1)))).obj.d 0 1 a b =
      2 • Cob3l.homMk C := fun a b =>
  (toKob_twoTerm_d O _ a b).2.trans (homMk_addClosed_one C)

/-- Twice a closed surface of genus two as the differential of a two-term complex on the empty
smoothing is not zero as a formal combination of cobordisms, but vanishes within `Kob`. -/
theorem toKob_twoTerm_genus_two :
    (2 • Cob3.freeMk (closedSurface 2) : Cob3.freeOf (loops 0) ⟶ Cob3.freeOf (loops 0)) ≠ 0 ∧
      ∀ a b, ((toKob 0).obj (twoTerm (loops 0) (2 • Cob3.freeMk (closedSurface 2)))).obj.d
        0 1 a b = 0 := by
  refine ⟨fun h0 => ?_, fun a b => ?_⟩
  · rw [two_nsmul] at h0
    have h1 := DFunLike.congr_fun (show (Finsupp.single (closedSurface 2) (1 : ℤ) +
      Finsupp.single (closedSurface 2) (1 : ℤ) : Cobordism (loops 0) (loops 0) →₀ ℤ) = 0 from h0)
      (closedSurface 2)
    rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.zero_apply] at h1
    exact absurd h1 (by decide)
  · have h : (Cob3l.quotient 0).map (2 • Cob3.freeMk (closedSurface 2)) = 0 := by
      rw [Functor.map_nsmul]
      exact two_nsmul_genus_two
    exact (toKob_twoTerm_d (loops 0) _ a b).2.trans h

/-- Within `Kob` no multiple of the identity of the empty smoothing dies, except the zero
multiple: the two-term complex on the empty smoothing whose differential is `n` times the
product cobordism has differential zero, regarded within `Kob`, only for `n = 0`.  So the
functor kills no more than the local relations do. -/
theorem toKob_twoTerm_zsmul_id (n : ℤ) :
    (∀ a b, ((toKob 0).obj (twoTerm (loops 0) (n • Cob3.freeMk (Cobordism.id (loops 0))))).obj.d
      0 1 a b = 0) ↔ n = 0 := by
  have hq : (Cob3l.quotient 0).map (n • Cob3.freeMk (Cobordism.id (loops 0))) =
      n • 𝟙 (Cob3l.of (loops 0)) :=
    (Cob3l.quotient 0).map_zsmul.trans (congrArg (n • ·) (Cob3l.homMk_id (loops 0)))
  refine ⟨fun h => (zsmul_id_eq_zero_iff n).1 (hq.symm.trans
    ((toKob_twoTerm_d (loops 0) _ ⟨0, Nat.one_pos⟩ ⟨0, Nat.one_pos⟩).2.symm.trans (h _ _))),
    fun h a b => ?_⟩
  exact (toKob_twoTerm_d (loops 0) _ a b).2.trans (hq.trans ((zsmul_id_eq_zero_iff n).2 h))

/-- Within `Kob` a closed surface of genus three does not die: the two-term complex on the empty
smoothing whose differential is `n` times that surface has differential zero, regarded within
`Kob`, only for `n = 0`. -/
theorem toKob_twoTerm_zsmul_genus_three (n : ℤ) :
    (∀ a b, ((toKob 0).obj (twoTerm (loops 0) (n • Cob3.freeMk (closedSurface 3)))).obj.d
      0 1 a b = 0) ↔ n = 0 := by
  have hq : (Cob3l.quotient 0).map (n • Cob3.freeMk (closedSurface 3)) =
      n • Cob3l.homMk (closedSurface 3) := (Cob3l.quotient 0).map_zsmul
  refine ⟨fun h => (zsmul_genus_three_eq_zero_iff n).1 (hq.symm.trans
    ((toKob_twoTerm_d (loops 0) _ ⟨0, Nat.one_pos⟩ ⟨0, Nat.one_pos⟩).2.symm.trans (h _ _))),
    fun h a b => ?_⟩
  exact (toKob_twoTerm_d (loops 0) _ a b).2.trans (hq.trans ((zsmul_genus_three_eq_zero_iff n).2 h))

/-- Twice the two curtains joined by a tube, as a formal combination of cobordisms. -/
noncomputable abbrev tubeTwice : Cob3.freeOf sideways ⟶ Cob3.freeOf sideways :=
  2 • Cob3.freeMk (connected sideways sideways 0)

/-- The sum of the two ways of adding a handle to one of two curtains, as a formal combination
of cobordisms. -/
noncomputable abbrev handleSum : Cob3.freeOf sideways ⟶ Cob3.freeOf sideways :=
  Cob3.freeMk (curtains 1 0) + Cob3.freeMk (curtains 0 1)

/-- Neck cutting within `Kob`, between two curtains: twice the two curtains joined by a tube,
and the sum of the two ways of adding a handle to one of the curtains, are different formal
combinations of cobordisms, but the two-term complexes with these differentials have the same
differential when they are regarded within `Kob`. -/
theorem toKob_twoTerm_neck_cutting :
    tubeTwice ≠ handleSum ∧
      ∀ a b, ((toKob 4).obj (twoTerm sideways tubeTwice)).obj.d 0 1 a b =
        ((toKob 4).obj (twoTerm sideways handleSum)).obj.d 0 1 a b := by
  refine ⟨fun h0 => ?_, fun a b => ?_⟩
  · have h1 := DFunLike.congr_fun (show (Finsupp.single (connected sideways sideways 0) (1 : ℤ) +
        Finsupp.single (connected sideways sideways 0) (1 : ℤ) :
          Cobordism sideways sideways →₀ ℤ) =
        Finsupp.single (curtains 1 0) (1 : ℤ) + Finsupp.single (curtains 0 1) (1 : ℤ) from
        (two_nsmul _).symm.trans h0)
      (connected sideways sideways 0)
    rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide), Finsupp.single_eq_of_ne (by decide)] at h1
    exact absurd h1 (by decide)
  · have h1 := (toKob_twoTerm_d sideways tubeTwice a b).2
    have h2 := (toKob_twoTerm_d sideways handleSum a b).2
    have h3 : (Cob3l.quotient 4).map (2 • Cob3.freeMk (connected sideways sideways 0)) =
        (Cob3l.quotient 4).map (Cob3.freeMk (curtains 1 0) + Cob3.freeMk (curtains 0 1)) := by
      rw [Functor.map_nsmul, Functor.map_add]
      exact neck_cutting_curtains
    exact h1.trans (h3.trans h2.symm)

/-- Regarded within `Kob`, the two-term complex depends only on the class of its differential
modulo the local relations: by the relation `T`, the complex whose differential is a cobordism
with one more closed torus and the complex whose differential is twice that cobordism, which
differ as formal combinations of cobordisms, are the same complex within `Kob`. -/
theorem toKob_obj_twoTerm_addClosed_one {k : ℕ} {O : Smoothing k} (C : Cobordism O O) :
    Cob3.freeMk (C.addClosed 1) ≠ 2 • Cob3.freeMk C ∧
      (toKob k).obj (twoTerm O (Cob3.freeMk (C.addClosed 1))) =
        (toKob k).obj (twoTerm O (2 • Cob3.freeMk C)) := by
  refine ⟨fun h0 => ?_, ?_⟩
  · have h1 := DFunLike.congr_fun (show (Finsupp.single (C.addClosed 1) (1 : ℤ) :
        Cobordism O O →₀ ℤ) = 2 • Finsupp.single C (1 : ℤ) from h0) (C.addClosed 1)
    rw [Finsupp.single_eq_same, Finsupp.smul_apply, Finsupp.single_apply] at h1
    split_ifs at h1 <;> simp at h1
  · have h : (Cob3l.quotient k).map (Cob3.freeMk (C.addClosed 1)) =
        (Cob3l.quotient k).map (2 • Cob3.freeMk C) := by
      rw [Functor.map_nsmul]
      exact homMk_addClosed_one C
    refine ObjectProperty.FullSubcategory.ext ?_
    refine HomologicalComplex.ext rfl fun i j _ => ?_
    erw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
    funext a b
    change (Cob3l.quotient k).map (if i + 1 = j then Cob3.freeMk (C.addClosed 1) else 0) =
      (Cob3l.quotient k).map (if i + 1 = j then 2 • Cob3.freeMk C else 0)
    split_ifs
    · exact h
    · rfl

/-- The chain map of the two-term complex with zero differential to itself that is the formal
combination of cobordisms `u` in the degrees `0` and `1`. -/
noncomputable def twoTermMap {k : ℕ} (O : Smoothing k) (u : Cob3.freeOf O ⟶ Cob3.freeOf O) :
    twoTerm O 0 ⟶ twoTerm O 0 :=
  ObjectProperty.homMk
    { f := fun i => (fun _ _ => u : twoTermX O i ⟶ twoTermX O i)
      comm' := fun i j _ => by
        ext a b
        change (∑ _ : (twoTermX O i).ι, u ≫ (if i + 1 = j then (0 : Cob3.freeOf O ⟶ _) else 0)) =
          ∑ _ : (twoTermX O j).ι, (if i + 1 = j then (0 : Cob3.freeOf O ⟶ _) else 0) ≫ u
        simp }

/-- On chain maps the functor is not faithful: the chain map of the two-term complex with zero
differential given by a cobordism with a closed sphere is not zero, but it becomes zero when it
is regarded within `Kob`; the chain map given by a cobordism with one more closed torus becomes
twice the class of the cobordism. -/
theorem toKob_map_twoTermMap {k : ℕ} {O : Smoothing k} (C : Cobordism O O) :
    (∀ a b, (twoTermMap O (Cob3.freeMk (C.addClosed 0))).hom.f 0 a b ≠ 0 ∧
      ((toKob k).map (twoTermMap O (Cob3.freeMk (C.addClosed 0)))).hom.f 0 a b = 0) ∧
      ∀ a b, ((toKob k).map (twoTermMap O (Cob3.freeMk (C.addClosed 1)))).hom.f 0 a b =
        2 • Cob3l.homMk C :=
  ⟨fun _ _ => ⟨freeMk_ne_zero _, homMk_eq_zero_of_sphere _ (by
      simp [Cobordism.addClosed])⟩, fun _ _ => homMk_addClosed_one C⟩

/-- The formal direct sum with the smoothing `O` once in the degree `0`, twice in the degree `1`,
and without summands in the other degrees. -/
noncomputable def forkX {k : ℕ} (O : Smoothing k) (i : ℤ) : Mat_ (Free ℤ (Cob3 k)) :=
  ⟨Fin (if i = 0 then 1 else if i = 1 then 2 else 0), fun _ => Cob3.freeOf O⟩

/-- The formal complex with the smoothing `O` in the degree `0` and two copies of `O` in the
degree `1`, whose differential has the entry `c₀` to the first copy and the entry `c₁` to the
second. -/
noncomputable def fork {k : ℕ} (O : Smoothing k) (c₀ c₁ : Cob3.freeOf O ⟶ Cob3.freeOf O) :
    Kom (Mat_ (Free ℤ (Cob3 k))) :=
  ⟨{ X := forkX O
     d := fun i j => (fun _ b => if i + 1 = j then (if b.val = 0 then c₀ else c₁) else 0 :
       forkX O i ⟶ forkX O j)
     shape := fun i j h => by
       ext a b
       exact if_neg h
     d_comp_d' := fun i j l hij hjl => by
       ext a b
       have ha : a.val < if i = 0 then 1 else if i = 1 then 2 else 0 := a.isLt
       have hb : b.val < if l = 0 then 1 else if l = 1 then 2 else 0 := b.isLt
       have h1 : i + 1 = j := hij
       have h2 : j + 1 = l := hjl
       by_cases hl : l = 0 ∨ l = 1
       · exact absurd (ha.trans_eq ((if_neg (by omega)).trans (if_neg (by omega))))
           (Nat.not_lt_zero _)
       · exact absurd (hb.trans_eq ((if_neg (by omega)).trans (if_neg (by omega))))
           (Nat.not_lt_zero _) },
    0, 1, fun i hi => by
      have : IsEmpty (forkX O i).ι := by
        change IsEmpty (Fin (if i = 0 then 1 else if i = 1 then 2 else 0))
        rw [if_neg (by omega), if_neg (by omega)]
        infer_instance
      exact ⟨fun _ => ⟨⟨⟨fun a => isEmptyElim a⟩, fun _ => by ext a; exact isEmptyElim a⟩⟩,
        fun _ => ⟨⟨⟨fun _ b => isEmptyElim b⟩, fun _ => by ext _ b; exact isEmptyElim b⟩⟩⟩⟩

/-- The entries of a differential are taken modulo the local relations one by one, each in its
own place: for the complex with `O` in the degree `0` and two copies of `O` in the degree `1`,
whose differential has as entries a cobordism `C` with one more closed torus, to the first copy,
and `C` with one more closed sphere, to the second, the entries of the differential within `Kob`
are twice the class of `C` and zero. -/
theorem toKob_fork_d {k : ℕ} {O : Smoothing k} (C : Cobordism O O) (a : Fin 1) (b : Fin 2) :
    ((toKob k).obj (fork O (Cob3.freeMk (C.addClosed 1)) (Cob3.freeMk (C.addClosed 0)))).obj.d
      0 1 a b = if b = 0 then 2 • Cob3l.homMk C else 0 := by
  have h : (fork O (Cob3.freeMk (C.addClosed 1)) (Cob3.freeMk (C.addClosed 0))).obj.d 0 1 a b =
      if b.val = 0 then Cob3.freeMk (C.addClosed 1) else Cob3.freeMk (C.addClosed 0) :=
    show (if (0 : ℤ) + 1 = 1 then (if b.val = 0 then Cob3.freeMk (C.addClosed 1) else
      Cob3.freeMk (C.addClosed 0)) else 0) = _ from if_pos (by norm_num)
  by_cases hb : b = 0
  · exact ((congrArg (Cob3l.quotient k).map (h.trans (if_pos (congrArg Fin.val hb)))).trans
      (homMk_addClosed_one C)).trans (if_pos hb).symm
  · exact ((congrArg (Cob3l.quotient k).map (h.trans (if_neg fun h0 => hb (Fin.ext h0)))).trans
      (homMk_eq_zero_of_sphere (C.addClosed 0)
        (show (0 : ℕ) ∈ 0 ::ₘ C.closed from Multiset.mem_cons_self 0 _))).trans (if_neg hb).symm

end Cob3Sanity

end BarNatan
