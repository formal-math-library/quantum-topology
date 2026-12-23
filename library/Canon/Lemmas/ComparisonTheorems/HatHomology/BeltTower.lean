/-
The nonnegative classes of a diagram with several belt pairs.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.BeltClasses

/-!
# The classes of a diagram with several belt pairs

Let belt pairs be added to a diagram one after the other.  A generator of the last diagram is one of
the first with a choice of a common point on every pair of new circles.  A nonnegative class of the
last diagram that vanishes at the basepoints either keeps the choice, and then comes from a class of
the first diagram, or lowers it, and then does not vanish at all further points of the belts.  From
any choice to any other there is a class that only passes new basepoints.

## Main definitions

* `ComparisonTheorems.HatHomology.BeltStep`: a belt pair is added.
* `ComparisonTheorems.HatHomology.BeltTower`: the generators and classes of the larger diagram.

## Main result

* `ComparisonTheorems.HatHomology.exists_beltTower`: belt steps give such a correspondence.
-/

open Set Filter Topology Metric Manifold3 HeegaardFloer SymmetricProductSpace

noncomputable section

namespace ComparisonTheorems.HatHomology

open FloerAnalysis FloerAnalysis.BP FloerAnalysis.BP.PairData

/-- The diagram `Y` is the diagram `X` with a belt pair added, next to one of the same old
basepoints and with the same further points. -/
def BeltStep (X Y : (D : PointedDiagram) × Set D.Surface × Set D.Surface) : Prop :=
  ∃ P : PairData X.1, IsBeltPair P X.2.1 X.2.2 ∧ Y = ⟨P.addPair, X.2⟩

/-- The generators and the classes of a diagram `R` that comes from `E` by adding belt pairs with
fingers to the points of `Z`. -/
structure BeltTower (E R : PointedDiagram) (Z : Set R.Surface) where
  /-- The two diagrams have one surface. -/
  surface : E.Surface ≃ₜ R.Surface
  /-- The number of belts. -/
  belts : ℕ
  d_eq : R.d = E.d + belts
  /-- The height of a choice of common points: the belts with the first of their two points. -/
  height : Finset (Fin belts) → ℕ
  /-- A generator of the larger diagram is one of the smaller with a choice. -/
  gen : E.Generator × Finset (Fin belts) ≃ R.Generator
  two_le : 2 ≤ R.d
  w_mem : ∀ m, surface (E.w m) ∈ range R.w
  subset_offCurves : Z ⊆ offCurves (range ∘ R.lower) (range ∘ R.upper)
  up : ∀ (e : Finset (Fin belts)) {t t' : E.Generator} {g : E.Surface → ℤ} {μ : ℤ},
    HasClass E t.1 t'.1 g μ → (∀ m, g (E.w m) = 0) →
      HasClass R (gen (t, e)).1 (gen (t', e)).1 (g ∘ surface.symm) μ ∧
        (∀ m, g (surface.symm (R.w m)) = 0) ∧
        (Cells.HasNoFlatDomainsBelow E g → Cells.HasNoFlatDomainsBelow R (g ∘ surface.symm)) ∧
        ∀ n, IsPolygonDomain (range ∘ E.lower) (range ∘ E.upper) n t.1 t'.1 g →
          IsPolygonDomain (range ∘ R.lower) (range ∘ R.upper) n (gen (t, e)).1 (gen (t', e)).1
            (g ∘ surface.symm)
  down : ∀ {t t' : E.Generator} {e e' : Finset (Fin belts)} {f : R.Surface → ℤ} {μ : ℤ},
    HasClass R (gen (t, e)).1 (gen (t', e')).1 f μ →
      (∀ x ∈ offCurves (range ∘ R.lower) (range ∘ R.upper), 0 ≤ f x) → (∀ m, f (R.w m) = 0) →
        (e = e' ∧ ∃ g, HasClass E t.1 t'.1 g μ ∧
          (∀ x ∈ offCurves (range ∘ E.lower) (range ∘ E.upper), 0 ≤ g x) ∧ (∀ m, g (E.w m) = 0) ∧
          EqOn f (g ∘ surface.symm) (offCurves (range ∘ R.lower) (range ∘ R.upper))) ∨
        height e' < height e ∧ ∃ z ∈ Z, f z ≠ 0
  change : ∀ (t : E.Generator) (e e' : Finset (Fin belts)), ∃ f,
    HasClass R (gen (t, e)).1 (gen (t, e')).1 f (e.card - e'.card) ∧
      ∑ m, f (R.w m) = e.card - e'.card ∧ (∀ z ∈ Z, f z = 0) ∧ ∀ m, f (surface (E.w m)) = 0

namespace BeltTower

/-- The constant class. -/
theorem hasClass_self {E : PointedDiagram} (hd : 2 ≤ E.d) (t : E.Generator) :
    HasClass E t.1 t.1 0 0 := by
  obtain ⟨φ, -⟩ := E.exists_isDomain_const hd t 0
  obtain ⟨f, μ, h⟩ := BP.exists_hasClass φ
  exact HasClass.refl t.2 ⟨f, μ, φ, h⟩ t.2

/-- A diagram over itself. -/
def refl (E : PointedDiagram) {Z : Set E.Surface} (hd : 2 ≤ E.d)
    (hZ : Z ⊆ offCurves (range ∘ E.lower) (range ∘ E.upper)) : BeltTower E E Z where
  surface := Homeomorph.refl _
  belts := 0
  d_eq := rfl
  height := 0
  gen := Equiv.prodUnique _ _
  two_le := hd
  w_mem := mem_range_self
  subset_offCurves := hZ
  up _ _ _ _ _ hg hw := ⟨hg, hw, id, fun _ => id⟩
  down hf h0 hw := Or.inl ⟨Subsingleton.elim _ _, _, hf, h0, hw, fun _ _ => rfl⟩
  change t e e' := ⟨0, by simpa [Subsingleton.elim e e'] using hasClass_self hd t,
    by simp [Subsingleton.elim e e'], fun _ _ => rfl, fun _ => rfl⟩

variable {E D : PointedDiagram} {Z : Set D.Surface}

/-- A set of numbers below `r + 1` is one of numbers below `r`, with one more element or not. -/
theorem exists_finset_equiv (r : ℕ) : ∃ c : Finset (Fin r) × Bool ≃ Finset (Fin (r + 1)),
    ∀ s b, (c (s, b)).card = s.card + b.toNat := by
  refine ⟨⟨fun p => bif p.2 then insert 0 (p.1.map (Fin.succEmb r)) else p.1.map (Fin.succEmb r),
    fun t => (t.preimage Fin.succ (Fin.succ_injective r).injOn, decide (0 ∈ t)), ?_, ?_⟩, ?_⟩
  · rintro ⟨s, _ | _⟩ <;> ext <;> simp
  · intro t
    ext i
    by_cases h : 0 ∈ t <;> refine Fin.cases ?_ (fun i => ?_) i <;> simp [h]
  · rintro s (_ | _) <;> simp

/-- One more belt pair. -/
theorem exists_step (T : BeltTower E D Z) {P : PairData D}
    (h : IsBeltPair P Z (T.surface '' range E.w)) :
    ∃ T' : BeltTower E P.addPair Z, T'.surface = T.surface := by
  obtain ⟨height, hheight⟩ := h.exists_height
  obtain ⟨pt, hpt⟩ := h.exists_points
  obtain ⟨c, hc⟩ := exists_finset_equiv T.belts
  obtain ⟨M, hM⟩ := (finite_range T.height).bddAbove
  have hZ : ∀ z ∈ Z, z ∈ offCurves (range ∘ P.addPair.lower) (range ∘ P.addPair.upper) := by
    intro z hz
    show z ∉ circleSet P.addPair.lower ∪ circleSet P.addPair.upper
    rw [P.union_circleSet]
    exact fun hm => hm.elim (h.z_notMem z hz) (T.subset_offCurves hz)
  obtain ⟨gen, hgen⟩ : ∃ gen : E.Generator × Finset (Fin (T.belts + 1)) ≃ P.addPair.Generator,
      ∀ t s b, gen (t, c (s, b)) = P.generatorEquiv (T.gen (t, s), pt b) :=
    ⟨((Equiv.refl _).prodCongr c.symm).trans ((Equiv.prodAssoc _ _ _).symm.trans
      ((T.gen.prodCongr pt).trans P.generatorEquiv)), fun t s b => by simp⟩
  refine ⟨{
    surface := T.surface
    belts := T.belts + 1
    d_eq := congrArg (· + 1) T.d_eq
    height := fun e => height (pt (c.symm e).2) * (M + 1) + T.height (c.symm e).1
    gen := gen
    two_le := T.two_le.trans D.d.le_succ
    w_mem := fun m => let ⟨n, hn⟩ := T.w_mem m; ⟨n.succ, hn⟩
    subset_offCurves := hZ
    up := fun e t t' g μ hg hw => ?_
    down := fun {t t' e e' f μ} hf h0 hw => ?_
    change := fun t e e' => ?_ }, rfl⟩
  · obtain ⟨⟨s, b⟩, rfl⟩ := c.surjective e
    obtain ⟨hg', hw', hflat, hpoly⟩ := T.up s hg hw
    obtain ⟨hup, -, hwup⟩ := h.hasClass_up (pt b).2 hg' hw'
    obtain ⟨φ, hφ, -⟩ := id hg'
    rw [hgen, hgen]
    exact ⟨hup, hwup, fun hE => h.hasNoFlatDomainsBelow T.two_le (eventually_domain_eq D hφ) hw'
      (hflat hE), fun n hn => h.isPolygonDomain_up (pt b).2 hg' hw' (hpoly n hn)⟩
  · obtain ⟨⟨s, b⟩, rfl⟩ := c.surjective e
    obtain ⟨⟨s', b'⟩, rfl⟩ := c.surjective e'
    rw [hgen, hgen] at hf
    simp only [Equiv.symm_apply_apply]
    rcases eq_or_ne b b' with rfl | hb
    · obtain ⟨g, hg, hg0, hgw, hfg⟩ := h.hasClass_down T.two_le (pt b).2 hf h0 hw
      refine (T.down hg hg0 hgw).imp ?_ ?_
      · rintro ⟨rfl, g', hg', hg0', hgw', heq⟩
        exact ⟨rfl, g', hg', hg0', hgw', hfg.trans (heq.mono P.offCurves_subset)⟩
      · rintro ⟨hlt, z, hz, hne⟩
        exact ⟨by simpa using hlt, z, hz, by rwa [hfg (hZ z hz)]⟩
    · have hne : (pt b : D.Surface) ≠ pt b' := fun e => hb (pt.injective (Subtype.ext e))
      refine Or.inr ⟨?_, ?_⟩
      · have hlt := hheight _ _ _ _ _ _ (pt b).2 (pt b').2 hne hf h0 hw
        have := hM (mem_range_self s')
        nlinarith
      · by_contra! hall
        obtain ⟨ψ, hψ, -⟩ := hf
        refine hne (h.eq_of_isDomain (pt b).2 (pt b').2 hψ h0 ?_)
        rintro q (⟨m, rfl⟩ | hq)
        exacts [hw m, hall q hq]
  · obtain ⟨⟨s, b⟩, rfl⟩ := c.surjective e
    obtain ⟨⟨s', b'⟩, rfl⟩ := c.surjective e'
    obtain ⟨f, hf, hfw, hfZ, hfE⟩ := T.change t s s'
    obtain ⟨hup, -, hp⟩ := h.hasClass_append (pt b).2 hf fun m hm => by
      obtain ⟨-, ⟨n, rfl⟩, hn⟩ := hm
      rw [← hn, hfE]
    obtain ⟨f', hf', hp', hfw', hfZ'⟩ := hpt (T.gen (t, s')) b b'
    rw [hgen, hgen, hc, hc]
    refine ⟨f + f', ?_, ?_, fun z hz => ?_, fun m => ?_⟩
    · convert hup.trans (P.generatorEquiv (T.gen (t, s), pt b)).2
        (P.generatorEquiv (T.gen (t, s'), pt b)).2 (P.generatorEquiv (T.gen (t, s'), pt b')).2 hf'
        using 1
      push_cast
      ring
    · have : ∑ m, (f + f') (P.addPair.w m) = (f + f') P.p + ∑ m, (f + f') (D.w m) :=
        Fin.sum_univ_succ _
      rw [this]
      simp only [Pi.add_apply, hp, hp', hfw', add_zero, hfw]
      push_cast
      ring
    · rw [Pi.add_apply, hfZ z hz, hfZ' z hz, add_zero]
    · obtain ⟨n, hn⟩ := T.w_mem m
      rw [Pi.add_apply, hfE, ← hn, hfw', add_zero]

end BeltTower

/-- **Belt steps.**  Adding belt pairs next to basepoints of `E` one after the other gives a belt
tower. -/
theorem exists_beltTower {E : PointedDiagram} {Z : Set E.Surface} (hd : 2 ≤ E.d)
    (hZ : Z ⊆ offCurves (range ∘ E.lower) (range ∘ E.upper))
    {Y : (D : PointedDiagram) × Set D.Surface × Set D.Surface}
    (h : Relation.ReflTransGen BeltStep ⟨E, Z, range E.w⟩ Y) :
    ∃ T : BeltTower E Y.1 Y.2.1, T.surface '' Z = Y.2.1 ∧ T.surface '' range E.w = Y.2.2 := by
  induction h with
  | refl => exact ⟨BeltTower.refl E hd hZ, image_id _, image_id _⟩
  | tail _ hs ih =>
    obtain ⟨P, hP, rfl⟩ := hs
    obtain ⟨T, hT, hw⟩ := ih
    obtain ⟨T', hT'⟩ := T.exists_step (hw ▸ hP)
    exact ⟨T', (congrArg (fun s : E.Surface ≃ₜ _ => s '' Z) hT').trans hT,
      (congrArg (fun s : E.Surface ≃ₜ _ => s '' range E.w) hT').trans hw⟩

end ComparisonTheorems.HatHomology
