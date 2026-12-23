/-
A functor to Cob³/l that is bijective on surfaces with boundary is bijective on closed surfaces.
-/
import Canon.Lemmas.BarNatan.EmbeddedLocal.ClosedValues

/-!
# Closed surfaces under a functor to `Cob³/l`

Let `F` be an additive functor to `Cob³/l` that is bijective on the morphisms between two objects
unless both are empty.  Let every endomorphism of an empty object be a multiple of the identity, up
to morphisms that factor through other objects, let there be a torus, which is twice the identity,
and a sphere, which is zero.  Then `F` is bijective on the endomorphisms of the empty object too.

Indeed these are the combinations of the identity and of closed connected surfaces, and one that `F`
takes to zero is divisible by two.  Composing with the torus multiplies by two and factors through
an object that is not empty, so the combination is zero.

## Main results

* `BarNatan.Cob3l.exists_eq_disksOn_comp`: morphisms factor through a disc.
* `BarNatan.Cob3l.exists_eq_sum_lid`: the morphisms from a loop to nothing.
* `BarNatan.Cob3l.dvd_of_sum_eq_zero`, `BarNatan.Cob3l.exists_eq_sum_closed`: closed surfaces.
* `RefinedNotions.EmbeddedLocal.bijective_map_of_closed`: the statement about `F`.
-/

open CategoryTheory Finset

noncomputable section

namespace BarNatan.Cob3l

open Cobordism

variable {k : ℕ} {O O' : Smoothing k}

/-- Morphisms factor through a disc if there is a port. -/
theorem exists_eq_disksOn_comp (s : Port O O') (f : Cob3l.of O ⟶ Cob3l.of O') :
    ∃ g : Cob3l.of (O.addLoops 1) ⟶ Cob3l.of O',
      f = Cob3l.homMk (disksOn O fun _ : Fin 1 => 0) ≫ g := by
  induction f using Cob3l.hom_induction with
  | zero => exact ⟨0, Limits.comp_zero.symm⟩
  | homMk C => exact ⟨Cob3l.homMk (C.puncture fun _ => s), by
      rw [Cob3l.homMk_comp, disksOn_comp, capOff_puncture]⟩
  | add f g hf hg =>
    obtain ⟨f', rfl⟩ := hf
    obtain ⟨g', rfl⟩ := hg
    exact ⟨f' + g', (Preadditive.comp_add _ _ _ _ _ _).symm⟩
  | neg f hf =>
    obtain ⟨f', rfl⟩ := hf
    exact ⟨-f', (Preadditive.comp_neg _ _).symm⟩

/-- A connected surface of genus `g` bounded by one further loop of the bottom. -/
def lid (O : Smoothing k) (g : ℕ) : Cobordism (O.addLoops 1) O :=
  (Cobordism.id O).withLoops fun _ => g

/-- A disc and a lid form a connected closed surface. -/
theorem disksOn_comp_lid (O : Smoothing k) (g : ℕ) :
    (disksOn O fun _ : Fin 1 => 0).comp (lid O g) = (Cobordism.id O).withClosed {g} := by
  rw [disksOn_comp, lid, capOff_withLoops]
  rfl

/-- **The morphisms from a loop to nothing** are the combinations of the connected surfaces. -/
theorem exists_eq_sum_lid [IsEmpty (Port O O)] (f : Cob3l.of (O.addLoops 1) ⟶ Cob3l.of O) :
    ∃ m : ℕ →₀ ℤ, f = m.sum fun g r => r • Cob3l.homMk (lid O g) := by
  have hf : f ∈ Submodule.span ℤ (Set.range fun g => Cob3l.homMk (lid O g)) := by
    have h := (starSpan_eq_top (newPort O O (0 : Fin 1))).ge (Submodule.mem_top (x := f))
    refine Submodule.span_mono ?_ h
    rintro _ ⟨C, hC, rfl⟩
    have hport : ∀ p : Port (O.addLoops 1) O, p = newPort O O 0 := fun p => by
      rcases exists_oldPort_or_newPort p with ⟨x, -⟩ | ⟨i, rfl⟩
      · exact isEmptyElim x
      · rw [Subsingleton.elim i 0]
    refine ⟨C.genus (newPort O O 0), congrArg Cob3l.homMk (ext' (fun x y => ?_) (fun x => ?_) ?_)⟩
    · rw [hport x, hport y]
      exact iff_of_true ((lid O _).rel.refl _) (C.rel.refl _)
    · rw [hport x]
      exact portExt_newPort (Cobordism.id O).genus (fun _ : Fin 1 => C.genus (newPort O O 0)) 0
    · exact hC.closed.symm
  obtain ⟨m, hm⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hf
  exact ⟨m, hm.symm⟩

/-- The first two terms of a combination. -/
theorem sum_eq_add_add_sum {M : Type*} [AddCommGroup M] (m : ℕ →₀ ℤ) (y : ℕ → M) :
    (m.sum fun g r => r • y g) =
      m 0 • y 0 + m 1 • y 1 + ∑ g ∈ m.support.filter (2 ≤ ·), m g • y g := by
  rw [Finsupp.sum, ← sum_filter_not_add_sum_filter (p := (2 ≤ ·))]
  refine congrArg (· + _) ?_
  have h : m 0 • y 0 + m 1 • y 1 = ∑ g ∈ range 2, m g • y g := by simp [sum_range_succ]
  rw [h]
  refine sum_subset (fun g hg => mem_range.2 (not_le.1 (mem_filter.1 hg).2)) fun g hg hg' => ?_
  rw [Finsupp.notMem_support_iff.1 fun h => hg' (mem_filter.2 ⟨h, not_le.2 (mem_range.1 hg)⟩),
    zero_smul]

/-- The first closed surfaces are zero and twice the identity. -/
theorem sum_closed_eq (O : Smoothing k) (n : ℤ) (m : ℕ →₀ ℤ) :
    (n • 𝟙 (Cob3l.of O) + m.sum fun g r => r • Cob3l.homMk ((Cobordism.id O).withClosed {g})) =
      (n + 2 * m 1) • Cob3l.homMk ((Cobordism.id O).withClosed 0) +
        ∑ g ∈ m.support.filter (2 ≤ ·), m g • Cob3l.homMk ((Cobordism.id O).withClosed {g}) := by
  have h : (Cobordism.id O).withClosed 0 = Cobordism.id O := rfl
  have h1 : Cob3l.homMk ((Cobordism.id O).withClosed {1}) =
      Cob3l.homMk (Cobordism.id O) + Cob3l.homMk (Cobordism.id O) := homMk_addClosed_one _
  rw [sum_eq_add_add_sum, homMk_eq_zero_of_sphere _ (Multiset.mem_singleton_self 0), h1, h,
    Cob3l.homMk_id]
  module

/-- **The relations between closed surfaces.** -/
theorem dvd_of_sum_eq_zero [IsEmpty (Port O O)] {n : ℤ} {m : ℕ →₀ ℤ}
    (h : (n • 𝟙 (Cob3l.of O) +
      m.sum fun g r => r • Cob3l.homMk ((Cobordism.id O).withClosed {g})) = 0) :
    n + 2 * m 1 = 0 ∧ ∀ g, 2 ≤ g → 2 ∣ m g := by
  rw [sum_closed_eq] at h
  obtain ⟨h1, h2⟩ := dvd_of_sum_closed_eq_zero (Cobordism.id O) (fun g hg => (mem_filter.1 hg).2) h
  refine ⟨h1, fun g hg => ?_⟩
  by_cases h0 : m g = 0
  · exact h0 ▸ dvd_zero 2
  · exact (h2 g (mem_filter.2 ⟨Finsupp.mem_support_iff.2 h0, hg⟩)).1

/-- The endomorphisms of an object without ports are the combinations of closed surfaces. -/
theorem exists_eq_sum_closed [IsEmpty (Port O O)] (f : Cob3l.of O ⟶ Cob3l.of O) :
    ∃ (n : ℤ) (m : ℕ →₀ ℤ), f = n • 𝟙 (Cob3l.of O) +
      m.sum fun g r => r • Cob3l.homMk ((Cobordism.id O).withClosed {g}) := by
  have hC : ∀ C : Cobordism O O, C = (Cobordism.id O).withClosed C.closed := fun C =>
    ext' (fun x => isEmptyElim x) (fun x => isEmptyElim x) rfl
  have hf : f ∈ Submodule.span ℤ {𝟙 (Cob3l.of O)} ⊔
      Submodule.span ℤ (Set.range fun g => Cob3l.homMk ((Cobordism.id O).withClosed {g})) := by
    have h := (span_closed_eq_top (O := O) (O' := O)).ge (Submodule.mem_top (x := f))
    refine (Submodule.span_le.2 ?_) h
    rintro _ ⟨C, hC' | ⟨g, -, hC'⟩, rfl⟩ <;> rw [hC C, hC']
    · refine Submodule.mem_sup_left (Submodule.mem_span_singleton.2 ⟨1, ?_⟩)
      rw [one_smul, ← Cob3l.homMk_id]
      rfl
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨g, rfl⟩)
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hf
  obtain ⟨n, rfl⟩ := Submodule.mem_span_singleton.1 hx
  obtain ⟨m, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hy
  exact ⟨n, m, rfl⟩

/-- Twice a morphism with a port is zero only if the morphism is. -/
theorem eq_zero_of_two_smul (s : Port O O') {f : Cob3l.of O ⟶ Cob3l.of O'} (h : (2 : ℤ) • f = 0) :
    f = 0 :=
  ((starBasis s).smul_eq_zero.1 h).resolve_left two_ne_zero

end BarNatan.Cob3l

namespace RefinedNotions.EmbeddedLocal

open BarNatan BarNatan.Cob3l

/-- **Endomorphisms of an empty object.**  Let the endomorphisms of `X` be generated by the identity
and by morphisms through objects in `P`, and let twice the identity be one of the latter.  If the
functor `F` is bijective on the morphisms to objects in `P`, and if between the images of the
endomorphisms through the object `c` there are the same relations as between closed surfaces, then
`F` is bijective on the endomorphisms of `X`. -/
theorem bijective_map_end {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
    (F : C ⥤ D) [F.Additive] {P : C → Prop} {X c T : C}
    (hX : ∀ S, P S → Function.Injective (F.map : (X ⟶ S) → (F.obj X ⟶ F.obj S)))
    (hc : ∀ S, P S → Function.Surjective (F.map : (c ⟶ S) → (F.obj c ⟶ F.obj S)))
    (hcX : Function.Bijective (F.map : (c ⟶ X) → (F.obj c ⟶ F.obj X))) {a : X ⟶ c}
    (hfac : ∀ S, P S → ∀ f : F.obj X ⟶ F.obj S, ∃ g : F.obj c ⟶ F.obj S, f = F.map a ≫ g)
    (htwo : ∀ S, P S → ∀ f : F.obj X ⟶ F.obj S, (2 : ℤ) • f = 0 → f = 0)
    {l : ℕ → (F.obj c ⟶ F.obj X)}
    (hl : ∀ f : F.obj c ⟶ F.obj X, ∃ m : ℕ →₀ ℤ, f = m.sum fun g r => r • l g)
    (hrel : ∀ (n : ℤ) (m : ℕ →₀ ℤ), n • 𝟙 (F.obj X) + (m.sum fun g r => r • (F.map a ≫ l g)) = 0 →
      n + 2 * m 1 = 0 ∧ ∀ g, 2 ≤ g → 2 ∣ m g)
    (hend : ∀ f : F.obj X ⟶ F.obj X, ∃ (n : ℤ) (m : ℕ →₀ ℤ),
      f = n • 𝟙 (F.obj X) + m.sum fun g r => r • (F.map a ≫ l g))
    (hgen : ∀ f : X ⟶ X, ∃ n : ℤ, f - n • 𝟙 X ∈ AddSubgroup.closure
      {g | ∃ S, P S ∧ ∃ (a : X ⟶ S) (b : S ⟶ X), a ≫ b = g})
    {b : c ⟶ X} (hb : F.map b = l 0) (hab : a ≫ b = 0) (hT : P T) {a' : X ⟶ T} {b' : T ⟶ X}
    (hab' : a' ≫ b' = (2 : ℤ) • 𝟙 X) :
    Function.Bijective (F.map : (X ⟶ X) → (F.obj X ⟶ F.obj X)) := by
  choose w hw using fun g => hcX.2 (l g)
  have hw0 : a ≫ w 0 = 0 := by
    rw [hcX.1 ((hw 0).trans hb.symm), hab]
  have hsum : ∀ m : ℕ →₀ ℤ, F.map (m.sum fun g r => r • (a ≫ w g)) =
      m.sum fun g r => r • (F.map a ≫ l g) := fun m => by
    rw [Finsupp.sum, F.map_sum]
    exact sum_congr rfl fun g _ => by rw [F.map_zsmul, F.map_comp, hw]
  -- morphisms through other objects
  have hS : ∀ S, P S → ∀ (a' : X ⟶ S) (b' : S ⟶ X),
      ∃ m : ℕ →₀ ℤ, a' ≫ b' = m.sum fun g r => r • (a ≫ w g) := fun S h a' b' => by
    obtain ⟨g, hg⟩ := hfac S h (F.map a')
    obtain ⟨g, rfl⟩ := hc S h g
    obtain ⟨m, hm⟩ := hl (F.map (g ≫ b'))
    refine ⟨m, ?_⟩
    rw [hX S h (hg.trans (F.map_comp a g).symm), Category.assoc,
      hcX.1 (a₁ := g ≫ b') (a₂ := m.sum fun g r => r • w g) (by
        rw [hm, Finsupp.sum, Finsupp.sum, F.map_sum]
        exact sum_congr rfl fun g _ => by rw [F.map_zsmul, hw]), Finsupp.sum, Preadditive.comp_sum]
    exact sum_congr rfl fun g _ => Preadditive.comp_zsmul _ _ _ 
  have hXX : ∀ f : X ⟶ X, ∃ (n : ℤ) (m : ℕ →₀ ℤ), f = n • 𝟙 X + m.sum fun g r => r • (a ≫ w g) := by
    intro f
    obtain ⟨n, hn⟩ := hgen f
    have h : f - n • 𝟙 X ∈ (Submodule.span ℤ (Set.range fun g => a ≫ w g)).toAddSubgroup := by
      refine (AddSubgroup.closure_le _).2 ?_ hn
      rintro _ ⟨S, h, a', b', rfl⟩
      obtain ⟨m, hm⟩ := hS S h a' b'
      exact (Finsupp.mem_span_range_iff_exists_finsupp).2 ⟨m, hm.symm⟩
    obtain ⟨m, hm⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 h
    exact ⟨n, m, by rw [hm, add_sub_cancel]⟩
  -- twice an endomorphism factors through `T`
  have htwo' : ∀ f : X ⟶ X, F.map ((2 : ℤ) • f) = 0 → (2 : ℤ) • f = 0 := fun f hf => by
    have h1 : f ≫ a' = 0 := hX T hT (by
      rw [F.map_zero]
      refine htwo T hT _ ?_
      rw [F.map_comp, ← Preadditive.zsmul_comp, ← F.map_zsmul, hf, Limits.zero_comp])
    rw [← Category.comp_id ((2 : ℤ) • f), Preadditive.zsmul_comp, ← Preadditive.comp_zsmul, ← hab',
      ← Category.assoc, h1, Limits.zero_comp]
  have heven : ∀ (m : ℕ →₀ ℤ), (∀ g, 2 ≤ g → 2 ∣ m g) →
      ∃ y, ∑ g ∈ m.support.filter (2 ≤ ·), m g • (a ≫ w g) = (2 : ℤ) • y := fun m hm => by
    choose! r hr using hm
    refine ⟨∑ g ∈ m.support.filter (2 ≤ ·), r g • (a ≫ w g), ?_⟩
    rw [smul_sum]
    exact sum_congr rfl fun g hg => by rw [← mul_smul, ← hr g (mem_filter.1 hg).2]
  -- the torus
  obtain ⟨y, hy⟩ : ∃ y, a ≫ w 1 - (2 : ℤ) • 𝟙 X = (2 : ℤ) • y := by
    obtain ⟨m, hm⟩ := hS T hT a' b'
    obtain ⟨h1, h2⟩ := hrel (-2) m (by
      rw [← hsum, ← hm, hab', F.map_zsmul, F.map_id, ← add_smul]
      simp)
    obtain ⟨y, hy⟩ := heven m h2
    refine ⟨-y, ?_⟩
    rw [hab', sum_eq_add_add_sum, hw0, hy, show m 1 = 1 by omega] at hm
    rw [hm]
    simp
  refine ⟨(injective_iff_map_eq_zero F.mapAddHom).2 fun f hf => ?_, fun f => ?_⟩
  · obtain ⟨n, m, rfl⟩ := hXX f
    obtain ⟨h1, h2⟩ := hrel n m (by
      rw [← hsum, ← F.map_id, ← F.map_zsmul, ← F.map_add]
      exact hf)
    obtain ⟨y', hy'⟩ := heven m h2
    obtain ⟨z, hz⟩ : ∃ z, n • 𝟙 X + (m.sum fun g r => r • (a ≫ w g)) = (2 : ℤ) • z := by
      refine ⟨m 1 • y + y', ?_⟩
      rw [sum_eq_add_add_sum, hw0, hy', smul_add, smul_comm, ← hy, show n = -2 * m 1 by omega]
      module
    rw [hz]
    exact htwo' z (by rw [← hz]; exact hf)
  · obtain ⟨n, m, rfl⟩ := hend f
    exact ⟨n • 𝟙 X + m.sum fun g r => r • (a ≫ w g), by
      rw [F.map_add, hsum, F.map_zsmul, F.map_id]⟩

/-- **Closed surfaces.**  An additive functor to `Cob³/l` that is bijective on morphisms with a port
is bijective on the endomorphisms of an object without ports, if these are generated by the identity
and by morphisms through other objects, and if there are a sphere, which is zero, and a torus, which
is twice the identity. -/
theorem bijective_map_of_closed {C : Type*} [Category C] [Preadditive C] {k : ℕ} (F : C ⥤ Cob3l k)
    [F.Additive]
    (hF : ∀ S S' : C, Nonempty (Port (F.obj S).smoothing (F.obj S').smoothing) →
      Function.Bijective (F.map : (S ⟶ S') → (F.obj S ⟶ F.obj S')))
    {X c T : C} [IsEmpty (Port (F.obj X).smoothing (F.obj X).smoothing)]
    (hgen : ∀ f : X ⟶ X, ∃ n : ℤ, f - n • 𝟙 X ∈ AddSubgroup.closure
      {g | ∃ S, Nonempty (Port (F.obj X).smoothing (F.obj S).smoothing) ∧
        ∃ (a : X ⟶ S) (b : S ⟶ X), a ≫ b = g})
    (e : F.obj c ≅ Cob3l.of ((F.obj X).smoothing.addLoops 1))
    (hc : Nonempty (Port (F.obj c).smoothing (F.obj X).smoothing)) {a : X ⟶ c} {b : c ⟶ X}
    (ha : F.map a ≫ e.hom = Cob3l.homMk (Cobordism.disksOn (F.obj X).smoothing fun _ => 0))
    (hb : F.map b = e.hom ≫ Cob3l.homMk (lid (F.obj X).smoothing 0)) (hab : a ≫ b = 0)
    (hT : Nonempty (Port (F.obj X).smoothing (F.obj T).smoothing)) {a' : X ⟶ T} {b' : T ⟶ X}
    (hab' : a' ≫ b' = (2 : ℤ) • 𝟙 X) :
    Function.Bijective (F.map : (X ⟶ X) → (F.obj X ⟶ F.obj X)) := by
  have hcl : ∀ g, F.map a ≫ e.hom ≫ Cob3l.homMk (lid (F.obj X).smoothing g) =
      Cob3l.homMk ((Cobordism.id (F.obj X).smoothing).withClosed {g}) := fun g =>
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Cob3l.homMk (lid (F.obj X).smoothing g))
      ha).trans ((Cob3l.homMk_comp _ _).trans (congrArg _ (disksOn_comp_lid _ g))))
  refine bijective_map_end F (P := fun S => Nonempty (Port (F.obj X).smoothing (F.obj S).smoothing))
    (fun S h => (hF X S h).1) (fun S h => (hF c S ?_).2) (hF c X hc) (a := a) ?_ ?_
    (l := fun g => e.hom ≫ Cob3l.homMk (lid (F.obj X).smoothing g)) ?_ ?_ ?_ hgen hb hab hT hab'
  · rcases hc with ⟨i | l | l⟩
    exacts [⟨Sum.inl i⟩, ⟨Sum.inr (Sum.inl l)⟩,
      isEmptyElim (Sum.inr (Sum.inl l) : Port (F.obj X).smoothing (F.obj X).smoothing)]
  · rintro S ⟨s⟩ f
    obtain ⟨g, hg⟩ := exists_eq_disksOn_comp s f
    exact ⟨e.hom ≫ g, hg.trans ((congrArg (· ≫ g) ha.symm).trans (Category.assoc _ _ _))⟩
  · exact fun S ⟨s⟩ f hf => eq_zero_of_two_smul s hf
  · intro f
    obtain ⟨m, hm⟩ := exists_eq_sum_lid (O := (F.obj X).smoothing) (e.inv ≫ f)
    refine ⟨m, ?_⟩
    rw [← e.hom_inv_id_assoc f]
    exact (congrArg (e.hom ≫ ·) hm).trans ((Preadditive.comp_sum _ _ _).trans
      (sum_congr rfl fun g _ => Preadditive.comp_zsmul _ _ _))
  · intro n m h
    exact dvd_of_sum_eq_zero (O := (F.obj X).smoothing) (n := n) (m := m) (Eq.trans
      (congrArg (n • 𝟙 (F.obj X) + ·) (sum_congr rfl fun g _ => congrArg (m g • ·) (hcl g).symm)) h)
  · intro f
    obtain ⟨n, m, hf⟩ := exists_eq_sum_closed (O := (F.obj X).smoothing) f
    exact ⟨n, m, hf.trans
      (congrArg (n • 𝟙 (F.obj X) + ·) (sum_congr rfl fun g _ => congrArg (m g • ·) (hcl g).symm))⟩

end RefinedNotions.EmbeddedLocal
